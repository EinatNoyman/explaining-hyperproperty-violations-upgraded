"""SMV as the single input, the SMV -> AIGER compiler, and MCHyper run live.

Offline tests need no external tool. The live tests are skipped unless MCHyper
is installed (tools/install_mchyper.sh).
"""

import glob
import os
import random
import re
import sys
from types import SimpleNamespace

import pytest

TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(TESTS_DIR)
for _d in (os.path.join(REPO, "explainhyper"), TESTS_DIR):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import aiger
import frontends
import parser as cli
import smv
import smv2aag
from conftest import FORMULAS
from frontends.base import FrontEndError
from frontends.mchyper import locate_mchyper

EXAMPLES = os.path.join(REPO, "benchmarks", "examples")
ARBITER = os.path.join(EXAMPLES, "asymmetric_arbiter")
HAVE_MCHYPER = locate_mchyper() is not None
live = pytest.mark.skipif(not HAVE_MCHYPER, reason="MCHyper not installed (tools/install_mchyper.sh)")

EXAMPLE_NAMES = sorted(
    os.path.basename(p)[:-4] for p in glob.glob(os.path.join(EXAMPLES, "*", "*.smv"))
    if "test_output" not in p)


def model_from(text):
    return smv.SmvModel(smv.parse_smv(text), text)


def args_for(tmp_path, **extra):
    base = dict(smv=os.path.join(ARBITER, "asymmetric_arbiter.smv"),
                f=FORMULAS["asymmetric_arbiter"],
                outName=str(tmp_path / "out"),
                stateMachine=os.path.join(ARBITER, "asymmetric_arbiter.dot"),
                finiteSemantics="strong", maxCauseSize=None)
    base.update(extra)
    return SimpleNamespace(**base)


# ---------------------------------------------------------------------------
# One input for every checker
# ---------------------------------------------------------------------------

class TestSingleInput:
    def test_aag_is_not_an_option_any_more(self):
        with pytest.raises(SystemExit):
            cli.parse_arguments(["-aag", "x.aag", "-f", "F", "-outName", "o"])

    def test_every_front_end_asks_for_smv_only(self):
        for name in ("mchyper", "autohyper", "hyperqb"):
            assert frontends.get(name).requires == ("smv",)

    def test_no_checker_specific_model_flags_remain(self):
        flags = {o.flag for _, o in frontends.all_options()}
        assert not flags & {"-autohyperSystem", "-hyperqbModel", "-hyperqbVerilog",
                            "-hyperqbTop", "-aag"}

    def test_mchyper_needs_cex_or_an_install(self, tmp_path, monkeypatch):
        monkeypatch.setenv("MCHYPER_HOME", str(tmp_path / "nowhere"))
        monkeypatch.setenv("HOME", str(tmp_path))      # hide ~/opt/MCHyper
        with pytest.raises(FrontEndError, match="-cex"):
            frontends.get("mchyper").validate(SimpleNamespace(smv="x"))

    def test_recorded_cex_needs_no_install(self, tmp_path, monkeypatch):
        monkeypatch.setenv("MCHYPER_HOME", str(tmp_path / "nowhere"))
        monkeypatch.setenv("HOME", str(tmp_path))
        frontends.get("mchyper").validate(SimpleNamespace(smv="x", cex="y"))

    def test_locate_prefers_explicit_path_then_env(self, tmp_path, monkeypatch):
        explicit, via_env = tmp_path / "a" / "mchyper.py", tmp_path / "b" / "mchyper.py"
        for p in (explicit, via_env):
            p.parent.mkdir()
            p.write_text("")
        monkeypatch.setenv("MCHYPER_HOME", str(via_env.parent))
        assert locate_mchyper(str(explicit)) == str(explicit)
        assert locate_mchyper() == str(via_env)

    def test_unreadable_smv_is_a_front_end_error(self, tmp_path):
        with pytest.raises(FrontEndError, match="cannot read"):
            frontends._system.load_system(SimpleNamespace(smv=str(tmp_path / "missing.smv")))


# ---------------------------------------------------------------------------
# The SMV -> AIGER compiler
# ---------------------------------------------------------------------------

class TestFiniteSemanticsDefault:
    def test_auto_means_weak_for_a_finite_trace(self):
        import trace as tr
        from frontends.base import finite_semantics
        assert finite_semantics(SimpleNamespace(finiteSemantics="auto")) == tr.TraceSemantics.FINITE_WEAK
        assert finite_semantics(SimpleNamespace(finiteSemantics="weak")) == tr.TraceSemantics.FINITE_WEAK

    def test_strong_stays_available_and_is_the_default_without_the_flag(self):
        import trace as tr
        from frontends.base import finite_semantics
        assert finite_semantics(SimpleNamespace(finiteSemantics="strong")) == tr.TraceSemantics.FINITE_STRONG
        assert finite_semantics(SimpleNamespace()) == tr.TraceSemantics.FINITE_STRONG

    def test_cli_default_is_auto(self):
        args = cli.parse_arguments(["-smv", "x.smv", "-f", "F", "-outName", "o", "-cex", "c"])
        assert args.finiteSemantics == "auto"


class TestCompiler:
    @pytest.mark.parametrize("name", EXAMPLE_NAMES)
    def test_example_matches_its_original_circuit(self, name, tmp_path):
        """The compiled circuit behaves like the hand-made .aag it descends from."""
        out = str(tmp_path / "gen.aag")
        smv2aag.build_aag(smv.load(os.path.join(EXAMPLES, name, name + ".smv")), out)
        original = aiger.load(os.path.join(EXAMPLES, name, name + ".aag"))
        generated, rng = aiger.load(out), random.Random(7)
        names = sorted(original.inputs)
        assert set(generated.inputs) == set(original.inputs)
        assert set(generated.outputs) == set(original.outputs)
        for _ in range(30):
            a, b = original.simulator(), generated.simulator()
            next(a), next(b)
            for _ in range(16):
                step = {n: rng.random() < 0.5 for n in names}
                assert ({k: bool(v) for k, v in a.send(step)[0].items()}
                        == {k: bool(v) for k, v in b.send(step)[0].items()})

    def test_word_level_arithmetic_and_comparisons(self, tmp_path):
        model = model_from(
            "MODULE main\nVAR\n  c : 0..5;\n  go : boolean;\n  pause : boolean;\n"
            "ASSIGN\n  init(c) := 0;\n"
            "  next(c) := case\n    pause : c;\n    c >= 5 : 0;\n    go : c + 1;\n    c >= 1 : c - 1;\n    TRUE : 0;\n  esac;\n"
            "  init(go) := {TRUE, FALSE};\n  next(go) := {TRUE, FALSE};\n"
            "  init(pause) := {TRUE, FALSE};\n  next(pause) := {TRUE, FALSE};\n"
            "DEFINE\n  zero := c = 0;\n  high := c > 2;\n  small := c + 1 < 4;\n")
        smv2aag.build_aag(model, str(tmp_path / "w.aag"))     # raises on any disagreement

    def test_nonzero_init_uses_a_hidden_latch(self, tmp_path):
        model = model_from(
            "MODULE main\nVAR\n  x : boolean;\n  i : boolean;\nASSIGN\n"
            "  init(x) := TRUE;\n  next(x) := !x;\n"
            "  init(i) := {TRUE, FALSE};\n  next(i) := {TRUE, FALSE};\n"
            "DEFINE\n  out := x & i;\n")
        path = str(tmp_path / "n.aag")
        smv2aag.build_aag(model, path)
        assert "L:started" in open(path).read()

    def test_a_value_leaving_its_range_is_caught_not_papered_over(self, tmp_path):
        """c - 1 at c = 0 leaves 0..5: the interpreter keeps -1, a 3-bit latch wraps."""
        model = model_from(
            "MODULE main\nVAR\n  c : 0..5;\n  go : boolean;\nASSIGN\n  init(c) := 0;\n"
            "  next(c) := case\n    go : c + 1;\n    TRUE : c - 1;\n  esac;\n"
            "  init(go) := {TRUE, FALSE};\n  next(go) := {TRUE, FALSE};\n"
            "DEFINE\n  high := c > 2;\n")
        with pytest.raises(smv.SmvError, match="declared range"):
            smv2aag.build_aag(model, str(tmp_path / "o.aag"))

    def test_out_of_range_input_is_clamped_like_the_interpreter(self, tmp_path):
        model = model_from(
            "MODULE main\nVAR\n  v : 0..2;\nASSIGN\n"
            "  init(v) := {0, 1, 2};\n  next(v) := {0, 1, 2};\nDEFINE\n  big := v = 2;\n")
        smv2aag.build_aag(model, str(tmp_path / "c.aag"))

    @pytest.mark.parametrize("text,reason", [
        ("MODULE main\nVAR\n  a : boolean;\n  b : boolean;\nASSIGN\n"
         "  init(a) := {TRUE, FALSE};\n  next(a) := b;\n  init(b) := FALSE;\n  next(b) := !b;\n"
         "DEFINE\n  o := a;\n", "nondeterministic init"),
        ("MODULE main\nVAR\n  a : boolean;\nASSIGN\n  init(a) := FALSE;\n  next(a) := {TRUE, FALSE};\n"
         "DEFINE\n  o := a;\n", "next() only"),
        ("MODULE main\nVAR\n  a : boolean;\n  b : boolean;\nASSIGN\n  init(a) := FALSE;\n"
         "  next(a) := b | {TRUE, FALSE};\n  init(b) := {TRUE, FALSE};\n  next(b) := {TRUE, FALSE};\n"
         "DEFINE\n  o := a;\n", "set inside an expression"),
    ])
    def test_unsupported_shapes_are_refused_not_guessed(self, text, reason, tmp_path):
        with pytest.raises(smv.SmvUnsupportedError):
            smv2aag.build_aag(model_from(text), str(tmp_path / "x.aag"))

    def test_a_wrong_circuit_is_caught_by_the_equivalence_gate(self, tmp_path):
        model = smv.load(os.path.join(EXAMPLES, "running_example", "running_example.smv"))
        path = str(tmp_path / "bad.aag")
        smv2aag.build_aag(model, path)
        lines = open(path).read().split("\n")
        header = lines[0].split()
        out_line = 1 + int(header[2]) + int(header[3])          # first output literal
        lines[out_line] = str(int(lines[out_line]) ^ 1)         # negate it
        open(path, "w").write("\n".join(lines))
        with pytest.raises(smv.SmvError, match="disagrees"):
            smv2aag.check_equivalence(model, path)

    def test_signal_names_survive_so_formulas_still_resolve(self, tmp_path):
        model = smv.load(os.path.join(ARBITER, "asymmetric_arbiter.smv"))
        path = str(tmp_path / "a.aag")
        smv2aag.build_aag(model, path)
        circuit = aiger.load(path)
        assert set(circuit.inputs) == set(model.inputs)
        assert set(circuit.outputs) == set(model.outputs)
        assert set(circuit.latches) == set(model.latches)


# ---------------------------------------------------------------------------
# MCHyper run live, from the SMV model alone
# ---------------------------------------------------------------------------

@live
class TestLiveMCHyper:
    CAUSES = re.compile(r"All minimal causes \(forall C\): (.*)")

    def causes(self, capsys):
        found = self.CAUSES.search(capsys.readouterr().out)
        assert found, "no cause list printed"
        return sorted(sorted(c.split("),")) for c in re.findall(r"\[[^\[\]]*\]", found.group(1)))

    def run(self, args):
        import explain_hyper
        explain_hyper.actual_causality(args)

    def test_live_matches_recorded_counterexample(self, tmp_path, capsys):
        cex = os.path.join(ARBITER, "asymmetric_arbiter.cex")
        self.run(args_for(tmp_path, frontend="mchyper", cex=cex))
        recorded = self.causes(capsys)
        self.run(args_for(tmp_path, frontend="mchyper"))
        assert self.causes(capsys) == recorded and recorded

    def test_finite_counterexample_is_explained_with_default_flags(self, tmp_path, capsys):
        """MCHyper returns a loop-free trace for a safety violation. Under the old
        `strong` default that gave zero causes silently; the CLI default is now
        `auto` (= weak for a finite trace)."""
        buf = os.path.join(EXAMPLES, "simple_buffer")
        args = SimpleNamespace(
            smv=os.path.join(buf, "simple_buffer.smv"), f=FORMULAS["simple_buffer"],
            stateMachine=os.path.join(buf, "simple_buffer.dot"),
            outName=str(tmp_path / "sb"), finiteSemantics="auto", maxCauseSize=None,
            frontend="mchyper")
        self.run(args)
        text = capsys.readouterr().out
        assert "Number of minimal causes (# C): 2" in text
        assert "[('secret', 0, 1, 0)]" in text and "[('secret', 0, 0, 1)]" in text

    def test_output_path_with_a_space(self, tmp_path):
        """ABC splits its command string on spaces: the cex must still be written."""
        spaced = tmp_path / "with space"
        spaced.mkdir()
        path = frontends.get("mchyper")._run(args_for(tmp_path, outName=str(spaced / "out")))
        assert os.path.getsize(path) > 0 and "req_0_0@0=" in open(path).read()

    def test_live_run_leaves_no_files_in_cwd(self, tmp_path, monkeypatch):
        work = tmp_path / "cwd"
        work.mkdir()
        monkeypatch.chdir(work)
        frontends.get("mchyper")._run(args_for(tmp_path))
        assert list(work.iterdir()) == []

    def test_holding_property_raises_instead_of_inventing_a_cex(self, tmp_path):
        holds = 'Forall (Forall (G (Eq (AP "req_0" 0) (AP "req_0" 0))))'
        with pytest.raises(FrontEndError, match="no counterexample"):
            frontends.get("mchyper")._run(args_for(tmp_path, f=holds))

    def test_unknown_signal_is_reported_not_swallowed(self, tmp_path):
        bad = 'Forall (Forall (G (Eq (AP "nonexistent" 0) (AP "nonexistent" 1))))'
        with pytest.raises(FrontEndError, match="could not process"):
            frontends.get("mchyper")._run(args_for(tmp_path, f=bad))

    def test_model_outside_the_convertible_fragment_says_so(self, tmp_path):
        path = tmp_path / "free_init.smv"
        path.write_text("MODULE main\nVAR\n  a : boolean;\n  b : boolean;\nASSIGN\n"
                        "  init(a) := {TRUE, FALSE};\n  next(a) := b;\n  init(b) := FALSE;\n"
                        "  next(b) := !b;\nDEFINE\n  o := a;\n")
        with pytest.raises(FrontEndError, match="cannot be run on this model"):
            frontends.get("mchyper")._run(args_for(tmp_path, smv=str(path)))
