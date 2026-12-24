"""Compile an SMV model to an AIGER (.aag) circuit -- for MCHyper, and only for MCHyper.

The user supplies one system file, an SMV model. AutoHyper and HyperQB read it
as is, and the explainer executes it with smv.py. MCHyper alone insists on an
AIGER circuit, so this module produces one behind the scenes.

Why not an existing tool? nuXmv's ``write_aiger_model`` and Biere's ``smvtoaig``
both target single-trace property checking: they drop the DEFINE signals a
HyperLTL formula observes, rename or add signals, and (for smvtoaig) accept only
plain booleans. Here the circuit has to expose exactly the names the formula and
the explanation use, so it is compiled directly from smv.py's own model.

Mapping (mirrors smv.SmvModel, which is the specification):

    variable free at every step   -> AIGER input   (one per bit)
    any other variable            -> AIGER latch   (one per bit, reset 0)
    DEFINE                        -> AIGER output  (non-zero test of its value)

Values are signed two's-complement bit vectors, so ``+``/``-`` and the
comparisons are exact. A latch keeps the low ``width`` bits of its next value,
which is what SmvModel._encode reports.

AIGER latches reset to 0, so a variable that starts non-zero is read through a
hidden latch ``L:started`` (0 at the first step, 1 afterwards): the variable's
value is its latch OR NOT started, i.e. its init value at step 0.

Unsupported shapes raise SmvUnsupportedError rather than yielding a wrong
circuit: a nondeterministic init on a non-input, a variable that is free at
``next`` only, a nondeterministic set inside an expression.

``build_aag`` always cross-checks the result against the interpreter by random
simulation and refuses to return a circuit that disagrees.
"""

import random

import smv
from smv import SmvError, SmvUnsupportedError

FALSE, TRUE = 0, 1


class _Aig(object):
    """AND-inverter graph. Literal = 2 * variable + negation bit; 0/1 are constants."""

    def __init__(self, first_gate_variable):
        self.next_variable = first_gate_variable
        self.ands = []                  # (lhs, rhs0, rhs1) with rhs0 >= rhs1
        self._seen = {}

    def AND(self, a, b):
        if a == FALSE or b == FALSE or a == (b ^ 1):
            return FALSE
        if a == TRUE or a == b:
            return b
        if b == TRUE:
            return a
        if a < b:
            a, b = b, a
        key = (a, b)
        if key not in self._seen:
            lhs = 2 * self.next_variable
            self.next_variable += 1
            self.ands.append((lhs, a, b))
            self._seen[key] = lhs
        return self._seen[key]

    def OR(self, a, b):
        return self.AND(a ^ 1, b ^ 1) ^ 1

    def XOR(self, a, b):
        return self.OR(self.AND(a, b ^ 1), self.AND(a ^ 1, b))

    def MUX(self, c, a, b):
        return self.OR(self.AND(c, a), self.AND(c ^ 1, b))

    # -- signed bit vectors, least significant bit first ---------------------
    @staticmethod
    def extend(v, n):
        return v + [v[-1]] * (n - len(v))

    def constant(self, n):
        bits = [(n >> i) & 1 for i in range(max(1, n.bit_length()))]
        return bits + [FALSE]               # sign bit: non-negative

    def nonzero(self, v):
        result = FALSE
        for bit in v:
            result = self.OR(result, bit)
        return result

    def boolean(self, bit):
        return [bit, FALSE]

    def add(self, x, y, subtract=False):
        n = max(len(x), len(y)) + 1         # one spare bit: the result cannot overflow
        x, y = self.extend(x, n), self.extend(y, n)
        carry = TRUE if subtract else FALSE
        if subtract:
            y = [bit ^ 1 for bit in y]
        out = []
        for a, b in zip(x, y):
            half = self.XOR(a, b)
            out.append(self.XOR(half, carry))
            carry = self.OR(self.AND(a, b), self.AND(carry, half))
        return out

    def equal(self, x, y):
        n = max(len(x), len(y))
        x, y = self.extend(x, n), self.extend(y, n)
        result = TRUE
        for a, b in zip(x, y):
            result = self.AND(result, self.XOR(a, b) ^ 1)
        return result

    def less(self, x, y):
        return self.add(x, y, subtract=True)[-1]          # sign of x - y

    def mux_vector(self, c, x, y):
        n = max(len(x), len(y))
        x, y = self.extend(x, n), self.extend(y, n)
        return [self.MUX(c, a, b) for a, b in zip(x, y)]


class _Compiler(object):
    def __init__(self, aig, model, variable_bits):
        self.aig = aig
        self.model = model
        self.variable_bits = variable_bits          # name -> [literal], unsigned
        self._define_values = {}
        self._defines = dict(model.program.defines)
        self._in_progress = set()

    def value(self, name):
        if name in self.variable_bits:
            return self.variable_bits[name] + [FALSE]
        if name in self._defines:
            if name in self._define_values:
                return self._define_values[name]
            if name in self._in_progress:
                raise SmvError("DEFINE %r depends on itself" % name)
            self._in_progress.add(name)
            self._define_values[name] = self.expression(self._defines[name])
            self._in_progress.discard(name)
            return self._define_values[name]
        raise SmvError("undefined identifier %r" % name)

    def expression(self, node):
        aig, kind = self.aig, node[0]
        if kind == "num":
            return aig.constant(node[1])
        if kind == "id":
            return self.value(node[1])
        if kind == "not":
            return aig.boolean(aig.nonzero(self.expression(node[1])) ^ 1)
        if kind == "set":
            raise SmvUnsupportedError("a nondeterministic set inside an expression")
        if kind == "case":
            result = aig.constant(0)           # smv.py raises when nothing matches; 0 is the safe stand-in
            for condition, value in reversed(node[1]):
                result = aig.mux_vector(aig.nonzero(self.expression(condition)),
                                        self.expression(value), result)
            return result
        op, left, right = node[1], self.expression(node[2]), self.expression(node[3])
        if op == "&":  return aig.boolean(aig.AND(aig.nonzero(left), aig.nonzero(right)))
        if op == "|":  return aig.boolean(aig.OR(aig.nonzero(left), aig.nonzero(right)))
        if op == "=":  return aig.boolean(aig.equal(left, right))
        if op == "!=": return aig.boolean(aig.equal(left, right) ^ 1)
        if op == "<":  return aig.boolean(aig.less(left, right))
        if op == ">":  return aig.boolean(aig.less(right, left))
        if op == "<=": return aig.boolean(aig.less(right, left) ^ 1)
        if op == ">=": return aig.boolean(aig.less(left, right) ^ 1)
        if op == "+":  return aig.add(left, right)
        if op == "-":  return aig.add(left, right, subtract=True)
        if op == "->": return aig.boolean(aig.OR(aig.nonzero(left) ^ 1, aig.nonzero(right)))
        if op == "<->": return aig.boolean(aig.XOR(aig.nonzero(left), aig.nonzero(right)) ^ 1)
        raise SmvUnsupportedError("operator %r" % op)


def _classify(model):
    """Split the variables into pure inputs and plain latches, or refuse.

    Returns (pure_inputs, latches, init_values) where init_values maps a latch
    to its non-zero initial value.
    """
    program, pure, latches, inits = model.program, [], [], {}
    for name in program.var_order:
        init_free, next_free = model._init_free[name], model._next_free[name]
        if init_free and next_free:
            pure.append(name)
            continue
        if init_free:
            raise SmvUnsupportedError(
                "%r has a nondeterministic init but a deterministic next; MCHyper's "
                "circuit has no way to express a free initial value" % name)
        if next_free:
            raise SmvUnsupportedError(
                "%r is nondeterministic at next() only (or has no next()); it would "
                "be both an input and a latch under the same name" % name)
        latches.append(name)
    initial = model.initial_state(lambda n: 0)          # all free ones are pure inputs
    inits = {n: initial[n] for n in latches if initial[n]}
    return pure, latches, inits


def build_aag(model, path, trials=60, steps=24, seed=0):
    """Write ``model`` as an ASCII AIGER file at ``path`` and verify it.

    Raises SmvUnsupportedError if the model cannot be expressed, SmvError if the
    circuit disagrees with the interpreter.
    """
    pure, latches, inits = _classify(model)
    bits = lambda name: model._aps(name)
    widths = model._widths

    n_inputs = sum(widths[n] for n in pure)
    n_latches = sum(widths[n] for n in latches) + (1 if inits else 0)
    aig = _Aig(first_gate_variable=n_inputs + n_latches + 1)

    variable, variable_bits, input_literals, latch_literals = 1, {}, [], []
    symbols_in, symbols_latch = [], []
    for name in pure:
        literals = []
        for ap in bits(name):
            literals.append(2 * variable)
            input_literals.append(2 * variable)
            symbols_in.append(ap)
            variable += 1
        variable_bits[name] = literals
    for name in latches:
        literals = []
        for ap in bits(name):
            literals.append(2 * variable)
            latch_literals.append(2 * variable)
            symbols_latch.append(ap)
            variable += 1
        variable_bits[name] = literals
    started = None
    if inits:                                   # hidden "has the first step passed" latch
        started = 2 * variable
        latch_literals.append(started)
        symbols_latch.append("L:started")
        variable += 1
    for name, value in inits.items():           # value = latch OR NOT started, per set bit
        variable_bits[name] = [
            aig.OR(lit, started ^ 1) if (value >> b) & 1 else lit
            for b, lit in enumerate(variable_bits[name])]

    # A free variable is clamped into its declared range, as SmvModel._decode does.
    for name in pure:
        lo, hi = model.program.ranges[name]
        width = widths[name]
        if hi < (1 << width) - 1:
            raw = variable_bits[name] + [FALSE]
            over = aig.less(aig.constant(hi), raw)
            clamped = aig.mux_vector(over, aig.constant(hi), raw)
            variable_bits[name] = aig.extend(clamped, width + 1)[:width]

    compiler = _Compiler(aig, model, variable_bits)
    next_literals = []
    for name in latches:
        value = compiler.expression(model.program.next[name])
        width = widths[name]
        next_literals.extend(aig.extend(value, max(len(value), width))[:width])
    if inits:
        next_literals.append(TRUE)              # `started` becomes 1 after step 0

    output_literals, output_names = [], []
    for name in model._define_names:
        output_literals.append(aig.nonzero(compiler.value(name)))
        output_names.append(name)

    lines = ["aag %d %d %d %d %d" % (
        n_inputs + n_latches + len(aig.ands), n_inputs, n_latches,
        len(output_literals), len(aig.ands))]
    lines += [str(lit) for lit in input_literals]
    lines += ["%d %d" % (cur, nxt) for cur, nxt in zip(latch_literals, next_literals)]
    lines += [str(lit) for lit in output_literals]
    lines += ["%d %d %d" % gate for gate in aig.ands]
    lines += ["i%d %s" % (i, ap) for i, ap in enumerate(symbols_in)]
    lines += ["l%d %s" % (i, ap) for i, ap in enumerate(symbols_latch)]
    lines += ["o%d %s" % (i, nm) for i, nm in enumerate(output_names)]
    lines += ["c", "Generated by explainhyper/smv2aag.py"]
    with open(path, "w") as handle:
        handle.write("\n".join(lines) + "\n")

    check_equivalence(model, path, trials, steps, seed)


def check_equivalence(model, path, trials=60, steps=24, seed=0):
    """Random-simulate the circuit and the interpreter side by side."""
    import aiger

    circuit = aiger.load(path)
    names, rng = sorted(model.inputs), random.Random(seed)
    for trial in range(trials):
        sequence = [{n: rng.random() < 0.5 for n in names} for _ in range(steps)]
        from_circuit, from_model = circuit.simulator(), model.simulator()
        next(from_circuit)
        next(from_model)
        for step, inputs in enumerate(sequence):
            circuit_out, circuit_latches = from_circuit.send(inputs)
            model_out, model_latches = from_model.send(inputs)
            for signal, expected in list(model_out.items()) + list(model_latches.items()):
                actual = circuit_out.get(signal, circuit_latches.get(signal))
                if actual is None or bool(actual) != bool(expected):
                    raise SmvError(
                        "the generated circuit disagrees with the SMV model on %r at "
                        "step %d of trial %d (circuit %s, model %s); refusing to run "
                        "MCHyper on it. The usual cause is a value leaving its "
                        "variable's declared range, which a bit-level circuit wraps "
                        "around" % (signal, step, trial, actual, bool(expected)))
