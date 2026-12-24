"""The DOT state machine generated from the SMV model.

The hand-made .dot files are the reference: the generator must reproduce their
behaviour exactly -- same states, same output labels, and for every state and
every input valuation the same successor, with guards read the way
highlighter.py reads them (a left-to-right ∧/∨ chain).
"""

import itertools
import os
import re
import sys

import pytest

TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(TESTS_DIR)
sys.path.insert(0, os.path.join(REPO, "explainhyper"))

import smv
import smv2dot

EXAMPLES = os.path.join(REPO, "benchmarks", "examples")
NODE = re.compile(r'^\s*"([^"]*)"\s*\[label="([^"]*)"\]', re.M)
EDGE = re.compile(r'^\s*"([^"]*)"\s*->\s*"([^"]*)"\s*\[label="([^"]*)"\]', re.M)
MOORE = ["asymmetric_arbiter", "asymmetric_arbiter_19", "drone_example_1",
         "drone_example_2", "running_example", "security_in_and_out",
         "simple_buffer", "triple_forall"]


def state(name):
    return frozenset((re.sub(r"[\[\]]", "", a), int(v))
                     for a, v in re.findall(r"'([^']+)'\s*=\s*(\d)", name))


def guard_holds(label, env):
    label = label.replace(" ", "")
    if label == "*":
        return True
    parts, ops = re.split("∧|∨", label), re.findall("∧|∨", label)
    lit = lambda p: (not env[p[1:]]) if p.startswith("¬") else env[p]
    value = lit(parts[0])
    for op, part in zip(ops, parts[1:]):
        value = (value and lit(part)) if op == "∧" else (value or lit(part))
    return value


def parse(text):
    nodes = {state(n): frozenset(x for x in l.split("\\n") if x and x != "initial")
             for n, l in NODE.findall(text)}
    edges = [(state(s), state(d), l) for s, d, l in EDGE.findall(text)]
    return nodes, edges


@pytest.mark.parametrize("name", MOORE)
def test_generated_dot_behaves_like_the_hand_made_one(name):
    model = smv.load(os.path.join(EXAMPLES, name, name + ".smv"))
    with open(os.path.join(EXAMPLES, name, name + ".dot"), encoding="utf-8") as handle:
        ref_nodes, ref_edges = parse(handle.read())
    gen_nodes, gen_edges = parse(smv2dot.to_dot(model))
    assert gen_nodes == ref_nodes
    inputs = sorted(model.inputs)
    for bits in itertools.product((False, True), repeat=len(inputs)):
        env = dict(zip(inputs, bits))
        for src in ref_nodes:
            succ = lambda edges: {d for s, d, l in edges if s == src and guard_holds(l, env)}
            assert succ(gen_edges) == succ(ref_edges), (src, env)


def test_every_generated_state_has_exactly_one_successor_per_input():
    model = smv.load(os.path.join(EXAMPLES, "triple_cause", "triple_cause.smv"))
    nodes, edges = parse(smv2dot.to_dot(model))
    inputs = sorted(model.inputs)
    for bits in itertools.product((False, True), repeat=len(inputs)):
        env = dict(zip(inputs, bits))
        for src in nodes:
            assert len([d for s, d, l in edges if s == src and guard_holds(l, env)]) == 1


def test_shipped_triple_cause_dot_is_the_generated_one():
    path = os.path.join(EXAMPLES, "triple_cause", "triple_cause")
    with open(path + ".dot", encoding="utf-8") as handle:
        assert handle.read() == smv2dot.to_dot(smv.load(path + ".smv"))


def test_an_always_true_guard_is_a_recognised_tautology():
    model = smv.SmvModel(smv.parse_smv(
        "MODULE main\nVAR\n  s : boolean;\n  i : boolean;\nASSIGN\n  init(s) := FALSE;\n"
        "  next(s) := TRUE;\n  init(i) := {TRUE, FALSE};\n  next(i) := {TRUE, FALSE};\n"
        "DEFINE\n  o := s;\n"), "")
    assert "i ∨ ¬i" in smv2dot.to_dot(model)


def test_outputs_reading_the_current_inputs_are_refused():
    """leaky_mux's `out` reads the inputs directly: not a Moore machine."""
    model = smv.load(os.path.join(EXAMPLES, "leaky_mux", "leaky_mux.smv"))
    with pytest.raises(smv.SmvUnsupportedError, match="not a Moore machine"):
        smv2dot.to_dot(model)


# ---------------------------------------------------------------------------
# The tool generates the state machine itself when -stateMachine is omitted
# ---------------------------------------------------------------------------

def _causes(capsys):
    out = capsys.readouterr().out
    found = re.search(r"All minimal causes \(forall C\): (.*)", out)
    assert found, out[-500:]
    # each cause is "[(..), (..)]"; compare as an order-insensitive set
    return sorted(re.findall(r"\[\([^\[\]]*\)\]", found.group(1)))


@pytest.mark.parametrize("name", MOORE)
def test_generated_state_machine_gives_the_same_causes(name, tmp_path, capsys):
    """Same recorded counterexample, hand-made .dot vs. generated: same causes."""
    import explain_hyper
    from types import SimpleNamespace
    sys.path.insert(0, TESTS_DIR)
    from conftest import FORMULAS
    d = os.path.join(EXAMPLES, name)
    base = dict(smv=os.path.join(d, name + ".smv"), cex=os.path.join(d, name + ".cex"),
                f=FORMULAS[name], frontend="mchyper", maxCauseSize=None)
    explain_hyper.actual_causality(SimpleNamespace(
        stateMachine=os.path.join(d, name + ".dot"), outName=str(tmp_path / "hand"), **base))
    hand = _causes(capsys)
    explain_hyper.actual_causality(SimpleNamespace(
        stateMachine=None, outName=str(tmp_path / "auto"), **base))
    assert _causes(capsys) == hand
    assert os.path.exists(str(tmp_path / "auto") + ".statemachine.dot")


def test_only_smv_and_formula_are_needed(tmp_path):
    """The command line needs nothing but -smv and -f."""
    import shutil
    import subprocess
    shutil.copy(os.path.join(EXAMPLES, "triple_cause", "triple_cause.smv"), tmp_path)
    sys.path.insert(0, TESTS_DIR)
    from conftest import FORMULAS
    import frontends.mchyper as mc
    if mc.locate_mchyper() is None:
        pytest.skip("MCHyper not installed")
    done = subprocess.run(
        [sys.executable, os.path.join(REPO, "explainhyper", "explain_hyper.py"),
         "-smv", "triple_cause.smv", "-f", FORMULAS["triple_cause"],
         "-formulaFormat", "mchyper"],
        cwd=tmp_path, capture_output=True, text=True)
    assert "Number of minimal causes (# C): 9" in done.stdout, done.stdout + done.stderr
    assert (tmp_path / "explain_out" / "triple_cause.statemachine.dot").exists()


def test_a_model_without_a_state_machine_is_an_error_not_zero_causes(tmp_path):
    import explain_hyper
    import frontends
    from types import SimpleNamespace
    with pytest.raises(frontends.FrontEndError, match="not a Moore machine"):
        explain_hyper.state_machine_for(SimpleNamespace(
            stateMachine=None, outName=str(tmp_path / "x"),
            smv=os.path.join(EXAMPLES, "leaky_mux", "leaky_mux.smv")))


def test_free_initial_value_gives_several_initial_states():
    """A secret chosen at the start and then kept: one initial state per value."""
    model = smv.SmvModel(smv.parse_smv(
        "MODULE main\nVAR\n  secret : boolean;\n  out_r : boolean;\n  i : boolean;\nASSIGN\n"
        "  next(secret) := secret;\n  init(out_r) := FALSE;\n  next(out_r) := secret & i;\n"
        "  init(i) := {TRUE, FALSE};\n  next(i) := {TRUE, FALSE};\nDEFINE\n  out := out_r;\n"), "")
    nodes, edges = parse(smv2dot.to_dot(model))
    text = smv2dot.to_dot(model)
    assert text.count("initial") == 2
    assert len(nodes) == 3          # secret=0 can never raise out_r
