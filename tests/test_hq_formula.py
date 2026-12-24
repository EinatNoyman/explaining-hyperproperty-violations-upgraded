"""-f in hq syntax (the default) -> the MCHyper s-expression the engine uses.

The guarantee that matters: an hq formula reaches the algorithm exactly as the
MCHyper formula it replaces. That is checked as a round trip -- every formula
of the test suite is rendered to both hq dialects, parsed back, and must give
the identical tree -- and end to end on a real example.
"""

import os
import re
import subprocess
import sys

import pytest

TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(TESTS_DIR)
sys.path.insert(0, os.path.join(REPO, "explainhyper"))

from conftest import FORMULAS, EXAMPLES_DIR
from frontends import _formula as F


@pytest.mark.parametrize("name", sorted(FORMULAS))
@pytest.mark.parametrize("renderer", [F.AutoHyperRenderer, F.HyperQbRenderer])
def test_round_trip_through_hq(name, renderer):
    mchyper = FORMULAS[name]
    hq = renderer().render(mchyper)
    assert F.parse_hq(hq) == F.parse(mchyper)
    assert F.parse(F.to_mchyper(hq)) == F.parse(mchyper)


def test_both_dialects_give_the_same_formula():
    expected = 'Forall (Forall (G (Eq (AP "out" 0) (AP "out" 1))))'
    assert F.to_mchyper('forall A. forall B. G({"out"_A} <-> {"out"_B})') == expected
    assert F.to_mchyper('Forall A . Forall B . G(out[A] = out[B])') == expected
    assert F.to_mchyper('forall A. forall B. G("out"_A <-> *out*_B)') == expected
    assert F.to_mchyper('forall A. forall B. G({out}_A <-> {"out"}_B)') == expected
    assert F.to_mchyper('forall A. forall B. G({"out"_A = "out"_B})') == expected


def test_trace_variables_are_numbered_by_quantifier_order():
    text = F.to_mchyper("forall pi. forall rho. forall tau. G(~(v[pi] & v[rho] & v[tau]))")
    assert re.findall(r'AP "v" (\d)', text) == ["0", "1", "2"]


@pytest.mark.parametrize("text, tree", [
    # & binds tighter than |, | tighter than ->, -> tighter than <->
    ("forall A. a[A] | b[A] & c[A]",
     ("Or", [("ap", "a", "0"), ("And", [("ap", "b", "0"), ("ap", "c", "0")])])),
    ("forall A. a[A] -> b[A] -> c[A]",                       # -> is right-associative
     ("Implies", [("ap", "a", "0"), ("Implies", [("ap", "b", "0"), ("ap", "c", "0")])])),
    ("forall A. a[A] -> b[A] <-> c[A]",
     ("Eq", [("Implies", [("ap", "a", "0"), ("ap", "b", "0")]), ("ap", "c", "0")])),
    # unary operators bind tighter than binary ones; U tighter than &
    ("forall A. G a[A] & b[A]",
     ("And", [("G", [("ap", "a", "0")]), ("ap", "b", "0")])),
    ("forall A. a[A] & b[A] U c[A]",
     ("And", [("ap", "a", "0"), ("Until", [("ap", "b", "0"), ("ap", "c", "0")])])),
    # = compares two propositions, inside the unary operators
    ("forall A. forall B. G a[A] = a[B]",
     ("G", [("Eq", [("ap", "a", "0"), ("ap", "a", "1")])])),
    ("forall A. ~a[A] W !b[A]",
     ("WUntil", [("Neg", [("ap", "a", "0")]), ("Neg", [("ap", "b", "0")])])),
    ("forall A. X[A] -> X true",                            # X[A] is a proposition
     ("Implies", [("ap", "X", "0"), ("X", [("const", 1)])])),
    ("forall A. s[A] = #b1 R FALSE",
     ("Release", [("Eq", [("ap", "s", "0"), ("const", 1)]), ("const", 0)])),
])
def test_precedence(text, tree):
    assert F.parse_hq(text)[1] == tree


@pytest.mark.parametrize("text, message", [
    ("forall A. G(x[A] = 3)", "only Boolean"),
    ('forall A. G({"x"_A=0})', "only Boolean"),
    ("forall A. G(*act=1*_A)", "only Boolean"),
    ("Forall A . E t . G(x[A][t])", "asynchronous"),
    ("forall A. G(x[B])", "no quantifier binds"),
    ("forall A. forall A. G(x[A])", "quantified twice"),
    ("G(x[A])", "starts with its quantifiers"),
    ("forall A. G(x[A]", "unexpected end"),
    ("forall A. G(x[A]) )", "unexpected"),
])
def test_refused_with_a_reason(text, message):
    with pytest.raises(F.FormulaError, match=re.escape(message)):
        F.to_mchyper(text)


class _NoSignals:
    inputs = outputs = latches = ()


def _ltl(mchyper):
    from translator import Translator
    return Translator.mchyper_pipeline(mchyper, _NoSignals)[1].to_str()


@pytest.mark.parametrize("text, reference", [
    # WUntil used to become "WU" (Until was replaced first) and crash spot; past
    # spot, no stage handled W. It is now rewritten as b R (a | b).
    ('Forall (WUntil (AP "a" 0) (AP "b" 0))',
     'Forall (Or (Until (AP "a" 0) (AP "b" 0)) (G (AP "a" 0)))'),
    ('Forall (G (WUntil (Neg (AP "a" 0)) (And (AP "b" 0) (X (AP "a" 0)))))',
     'Forall (G (Or (Until (Neg (AP "a" 0)) (And (AP "b" 0) (X (AP "a" 0)))) (G (Neg (AP "a" 0)))))'),
    ('Forall (Forall (G (Neq (AP "a" 0) (AP "a" 1))))',
     'Forall (Forall (G (Neg (Eq (AP "a" 0) (AP "a" 1)))))'),
])
def test_translation_is_equivalent(text, reference):
    import spot
    assert spot.are_equivalent(spot.formula(_ltl(text)), spot.formula(_ltl(reference)))


def test_weak_until_from_hq():
    import spot
    hq = _ltl(F.to_mchyper("forall A. a[A] W b[A]"))
    ref = _ltl('Forall (Or (Until (AP "a" 0) (AP "b" 0)) (G (AP "a" 0)))')
    assert spot.are_equivalent(spot.formula(hq), spot.formula(ref))


def test_mchyper_format_is_passed_through():
    assert F.to_mchyper("  " + FORMULAS["running_example"] + "\n", "mchyper") == \
        FORMULAS["running_example"]


def test_formula_from_a_file(tmp_path):
    path = tmp_path / "phi.hq"
    path.write_text("Forall A . Forall B .\nG(out[A] = out[B])\n")
    assert F.to_mchyper(str(path)) == 'Forall (Forall (G (Eq (AP "out" 0) (AP "out" 1))))'


def _causes(argv, cwd):
    done = subprocess.run([sys.executable, os.path.join(REPO, "explainhyper", "explain_hyper.py")]
                          + argv, cwd=cwd, capture_output=True, text=True)
    match = re.search(r"All minimal causes \(forall C\): (.*)", done.stdout)
    assert match, done.stdout + done.stderr
    return match.group(1)


def test_hq_and_mchyper_input_give_the_same_causes(tmp_path):
    import frontends.mchyper as mc
    if mc.locate_mchyper() is None:
        pytest.skip("MCHyper not installed")
    smv = os.path.join(EXAMPLES_DIR, "running_example", "running_example.smv")
    mchyper = FORMULAS["running_example"]
    hq = F.HyperQbRenderer().render(mchyper)
    old = _causes(["-smv", smv, "-f", mchyper, "-formulaFormat", "mchyper",
                   "-outName", "old"], tmp_path)
    new = _causes(["-smv", smv, "-f", hq, "-outName", "new"], tmp_path)
    assert new == old


def test_a_bad_formula_is_a_usage_error(tmp_path):
    smv = os.path.join(EXAMPLES_DIR, "running_example", "running_example.smv")
    done = subprocess.run([sys.executable, os.path.join(REPO, "explainhyper", "explain_hyper.py"),
                           "-smv", smv, "-f", "forall A. G(x[A] = 3)", "-outName", "o",
                           "-cex", os.path.join(EXAMPLES_DIR, "running_example",
                                                "running_example.cex")],
                          cwd=tmp_path, capture_output=True, text=True)
    assert done.returncode == 2
    assert "only Boolean" in done.stderr
