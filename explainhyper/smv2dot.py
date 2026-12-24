"""Generate the Moore-machine DOT file (`-stateMachine`) from an SMV model.

The explainer's candidate-cause step reads the system a second time, as an
explicit state machine in DOT: one node per reachable latch valuation, one edge
per transition, guarded by the inputs that take it. Until now these files were
written by hand or by an external tool; this derives them from the same model the
explainer executes (smv.py), so the two cannot disagree.

Format, exactly as highlighter.py parses it:

    "'state0' = 0; 'state1' = 1;" [label="lo\\nho"]       node: a latch valuation;
                                                         label: outputs true there
    "<src>" -> "<dst>" [label="a ∧ ¬b"]                  edge guard

An edge guard is read as a LEFT-TO-RIGHT chain of literals joined by ∧/∨ with no
parentheses, so a guard is emitted in that shape (e.g. ``¬a ∨ ¬b ∨ ¬c``); a guard
that cannot be written that way is refused rather than approximated. An
always-true guard is written ``x ∨ ¬x``, which highlighter.py recognises as a
tautology (a ``*`` label would be read as a fresh atom named ``*``).

The model must be a Moore machine -- outputs a function of the latches only --
because a node carries one output label. A model whose outputs read the current
inputs is refused with that reason.

Usage:
    python explainhyper/smv2dot.py model.smv            # writes model.dot
    python explainhyper/smv2dot.py model.smv -o out.dot
"""

import argparse
import itertools
import os
import sys

import smv
from smv import SmvError, SmvUnsupportedError

TAUTOLOGY = "taut"


MAX_STATES = 20000


def _classify(model):
    """(pure inputs, state variables). A variable free at every step is an input;
    one with a free *initial* value only is state with several initial states.
    A variable whose next() is a free choice but whose init() is fixed has no
    input to name that choice, so it is refused."""
    pure, latches = [], []
    for name in model.program.var_order:
        init_free, next_free = model._init_free[name], model._next_free[name]
        if init_free and next_free:
            pure.append(name)
        elif next_free:
            raise SmvUnsupportedError(
                "%r is nondeterministic at next() but not at init(); that choice has "
                "no input name in the state machine" % name)
        else:
            latches.append(name)
    return pure, latches


def _initial_states(model, latches):
    """Every initial valuation of the state variables: one per combination of the
    values the free-init variables may start at."""
    free = [n for n in latches if model._init_free[n]]
    choices = []
    for name in free:
        expr = model.program.init.get(name)
        lo, hi = model.program.ranges[name]
        if expr is None:
            values = list(range(lo, hi + 1))
        else:
            value = smv.evaluate(expr, {})
            values = sorted(value) if isinstance(value, set) else [value]
        choices.append(values)
    states = []
    for combo in itertools.product(*choices):
        picked = dict(zip(free, combo))
        full = model.initial_state(lambda n: picked.get(n, 0))
        states.append({n: full[n] for n in latches})
    return states


def _step(model, state, inputs, latches):
    """(outputs, next_state) for one transition; inputs maps var -> int."""
    env = model._env(dict(state, **inputs))
    outputs = {name: bool(smv.evaluate(expr, env)) for name, expr in model.program.defines}
    nxt = {}
    for name in latches:
        value = smv.evaluate(model.program.next[name], env)
        lo, hi = model.program.ranges[name]
        if isinstance(value, set) or not lo <= value <= hi:
            raise SmvError("next(%s) leaves its range %d..%d (value %r)" % (name, lo, hi, value))
        nxt[name] = value
    return outputs, nxt


def _input_assignments(model, pure):
    """Every raw bit pattern of the input APs, with the value smv.py decodes it to."""
    bit_names = [ap for name in pure for ap in model._aps(name)]
    for bits in itertools.product((False, True), repeat=len(bit_names)):
        supplied = dict(zip(bit_names, bits))
        yield bits, {name: model._decode(name, supplied) for name in pure}, bit_names


# -- guards as left-to-right literal chains -------------------------------------

def _chain(points, variables):
    """A left-to-right chain [(op, literal), ...] equal to the partial function
    `points` (bit tuple -> bool; missing tuples are don't-care), or None."""
    values = set(points.values())
    if not values:
        return TAUTOLOGY
    if values == {True}:
        return TAUTOLOGY
    if values == {False}:
        return None
    for v in variables:
        for positive in (True, False):
            literal = (v, positive)
            if all((key[v] == positive) == val for key, val in points.items()):
                return [(None, literal)]
    for v in variables:
        rest = [u for u in variables if u != v]
        for positive in (True, False):
            literal = (v, positive)
            holds = lambda key: key[v] == positive
            # f = g AND literal: wherever the literal fails, f must be 0.
            if all(not val for key, val in points.items() if not holds(key)):
                g = _chain({k: val for k, val in points.items() if holds(k)}, rest)
                if g is not None and g != TAUTOLOGY:
                    return g + [("∧", literal)]
            # f = g OR literal: wherever the literal holds, f must be 1.
            if all(val for key, val in points.items() if holds(key)):
                g = _chain({k: val for k, val in points.items() if not holds(k)}, rest)
                if g is not None and g != TAUTOLOGY:
                    return g + [("∨", literal)]
    return None


def _render(chain, names):
    def lit(literal):
        v, positive = literal
        return names[v] if positive else "¬" + names[v]
    if chain == TAUTOLOGY:
        return "%s ∨ ¬%s" % (names[0], names[0])
    text = lit(chain[0][1])
    for op, literal in chain[1:]:
        text += " %s %s" % (op, lit(literal))
    return text


# -- the machine ----------------------------------------------------------------

def build(model):
    """(nodes, edges, initial) with nodes: key -> output names, edges: (src, dst) -> guard."""
    pure, latches = _classify(model)
    if not pure:
        raise SmvUnsupportedError("the model has no inputs, so it has nothing to explain")
    assignments = list(_input_assignments(model, pure))
    bit_names = assignments[0][2]
    latch_aps = [(name, ap, b) for name in latches for b, ap in enumerate(model._aps(name))]

    def key(state):
        return tuple((ap, (state[name] >> b) & 1) for name, ap, b in latch_aps)

    initials = _initial_states(model, latches)
    if len(assignments) * len(initials) > 4 * MAX_STATES:
        raise SmvUnsupportedError("too many input/initial combinations to enumerate")
    frontier = list(initials)
    seen = {key(s) for s in initials}
    nodes, edges = {}, {}
    while frontier:
        if len(seen) > MAX_STATES:
            raise SmvUnsupportedError("more than %d reachable states" % MAX_STATES)
        state = frontier.pop()
        out_label, targets = None, {}
        for bits, inputs, _ in assignments:
            outputs, nxt = _step(model, state, inputs, latches)
            label = tuple(n for n in model._define_names if outputs[n])
            if out_label is None:
                out_label = label
            elif label != out_label:
                raise SmvUnsupportedError(
                    "outputs depend on the current inputs (in state %s), so this is not "
                    "a Moore machine and has no DOT state machine; register the outputs "
                    "in a latch" % dict(key(state)))
            targets.setdefault(key(nxt), {})[bits] = True
            if key(nxt) not in seen:
                seen.add(key(nxt))
                frontier.append(nxt)
        nodes[key(state)] = out_label
        for dst, taken in targets.items():
            points = {bits: bits in taken for bits, _, _ in assignments}
            chain = _chain(points, list(range(len(bit_names))))
            if chain is None:
                raise SmvUnsupportedError(
                    "the guard from %s to %s cannot be written as a left-to-right "
                    "∧/∨ chain of literals, which is all the DOT parser reads"
                    % (dict(key(state)), dict(dst)))
            edges[(key(state), dst)] = _render(chain, bit_names)
    return nodes, edges, {key(s) for s in initials}


def to_dot(model):
    nodes, edges, initials = build(model)

    def name(k):
        return " ".join("'%s' = %d;" % (ap, v) for ap, v in k)

    def label(k):
        outs = "\\n".join(nodes[k])
        return ("initial\\n" + outs) if k in initials else outs

    order = sorted(initials) + sorted(k for k in nodes if k not in initials)
    lines = ["digraph moore {"]
    lines += ['    "%s" [label="%s"]' % (name(k), label(k)) for k in order]
    for src in order:
        for (s, d), guard in sorted(edges.items()):
            if s == src:
                lines.append('    "%s" -> "%s" [label="%s"]' % (name(s), name(d), guard))
    lines.append("}")
    return "\n".join(lines) + "\n"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("smv", help="the SMV model")
    parser.add_argument("-o", "--out", help="output path (default: alongside, .dot)")
    args = parser.parse_args(argv)
    try:
        text = to_dot(smv.load(args.smv))
    except SmvError as exc:
        print("%s: %s" % (args.smv, exc), file=sys.stderr)
        return 1
    out = args.out or os.path.splitext(args.smv)[0] + ".dot"
    with open(out, "w", encoding="utf-8") as handle:
        handle.write(text)
    print("%s -> %s" % (args.smv, out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
