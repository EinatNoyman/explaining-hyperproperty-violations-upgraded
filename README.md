# Explaining Hyperproperty Violations

## Introduction

This python library computes explanations for counterexamples to hyperproperties described in the specification logic HyperLTL.
Hyperproperties relate multiple computation traces to each other. Model checkers for hyperproperties thus return, in case a system model violates the specification, a set of traces as a counterexample. Fixing the erroneous relations between traces in the system that led to the counterexample is a difficult manual effort that highly benefits from additional explanations.

## Requirements
- [Python](https://www.python.org) (tested with v3.7)
- [PyAiger](https://github.com/mvcisback/py-aiger) (tested with v6.1.23)
- [Graphviz](https://graphviz.org/) (tested with v2.42.2-5)
- [PyGraphviz](https://pygraphviz.github.io/) (tested with v1.9)
- [cvc5](https://cvc5.github.io/) (tested with v1.3.4)
- [spot](https://spot.lrde.epita.fr/) (tested with v2.10.4)

## Installation

To install the python package as well as the python requirements above, run:

```
git clone https://github.com/reactive-systems/explaining-hyperproperty-violations.git
cd explaining-hyperproperty-violations
pip install .
```

In addition to the python requirements above, the LTL, automata manipulation and model checking library [Spot](https://spot.lrde.epita.fr) is required. Please follow the [download and installation instructions](https://spot.lrde.epita.fr/install.html) on their website.

## Usage

The input is only
- the system as a NuSMV model (.smv), provided with `-smv`
- and a HyperLTL specification in **hq** syntax, provided with `-f` (as text, or the path of a `.hq` file). Both hq dialects are accepted: AutoHyper's `forall A. forall B. G({"out"_A} <-> {"out"_B})` and HyperQB's `Forall A . Forall B . G(out[A] = out[B])`. Only universal quantifiers and Boolean propositions are supported. `-formulaFormat mchyper` accepts the [MCHyper](https://github.com/reactive-systems/MCHyper) s-expression instead, e.g. `Forall (Forall (G (Eq (AP "out" 0) (AP "out" 1))))`.

Everything else is derived: the model checker (`-frontend mchyper|autohyper|hyperqb`, default mchyper) is run to obtain the counterexample, and the DOT state machine is generated from the SMV model. Optional overrides: `-cex` (a recorded MCHyper counterexample), `-stateMachine` (a hand-written .dot), `-outName` (default `explain_out/<model name>`).

The output is
- a cause explaining the hyperproperty violation
- and a set of all minimal causes.

Example systems are provided in `benchmarks/examples/<name>/` (each with `.smv`, `.aag`, `.cex`, `.dot`). The examples are taking from the CAV'22 paper of the same name. In general, any MCHyper counter example file and every Aiger file and its .dot representation work (see [aiger2dot](https://github.com/arminbiere/aiger)).
```
cd benchmarks/examples/asymmetric_arbiter
python ../../../explainhyper/explain_hyper.py -smv asymmetric_arbiter.smv -f "Forall A . Forall B . G((req_0[A] = req_0[B]) & (req_1[A] = req_1[B])) -> G((grant_0[A] = grant_0[B]) & (grant_1[A] = grant_1[B]))"
```

The command line output is structured as follows:
```
Size of the counter example:
Size of the formula:
Causes:
Time (in s) to compute this set of causes:
All minimal causes:
Number of minimal causes:
Time (in s) to compute all causes:
```
Where a cause is given as a tuple (name of AP, time step, truth value, trace belonging). For more information about notation and algorithmic details, please see the corresponding paper.

## Architecture and workflow

The tool runs in four stations (`actual_causality` in `explainhyper/explain_hyper.py`):

```
model.smv + formula
      │
 1. Γ        frontends/<checker>.py   external model checker, run ONCE → counterexample Γ
      │
 2. C̃        highlighter.dot_minimization   candidate causes (superset of every cause)
      │
 3. Alg. 1   loop in actual_causality       search subsets of C̃, smallest first
      │         └─ for every subset uses ↓
 4. Γ^f ⊨ φ  counterfactual_for + check_formula   flip, re-simulate, trace-check
      │
all minimal causes
```

| Station | Code | What it does |
|---|---|---|
| 1. Γ | `load_frontend` → `frontends/` | Runs MCHyper / AutoHyper / HyperQB once. Only the counterexample's **input** values are kept; outputs are recomputed by simulating the SMV model (`smv.py`), the same simulator used later for every counterfactual. The k traces (k = number of `Forall`s) are merged into one trace with suffixed APs (`out_0`, `out_1`, ...), so φ becomes plain LTL. |
| 2. C̃ | `highlighter.dot_minimization` | `smv2dot.py` builds the state machine; each trace's path through it is found; cvc5 unsat cores keep the inputs that decided which transition was taken. C̃ may contain non-causes but never misses one. |
| 3. Algorithm 1 | `while` loop in `actual_causality` | Tries subsets of C̃ from smallest to largest (this order makes the minimality check correct). |
| 4. Γ^f ⊨ φ | `counterfactual_for`, `check_formula` | Flips the subset's inputs, re-simulates the system, and evaluates φ on the one resulting trace with an alternating automaton (`ltl2alt.py`, `highlighter.run`). This is trace checking, not model checking: linear in the trace length. |

**Algorithm 1 (paper) → code:**

| Line | Paper | Code |
|---|---|---|
| 1–2 | for every C ⊂ C̃, by increasing size | `while size ...` + `findsubsets` |
| 3 | Γ^f = intervene(Γ, C, ∅) | `counterfactual_for` |
| 4 | if Γ^f ⊨ φ | `check_formula(phi, ...)` |
| 5 | return C | **differs:** C is recorded and the search continues, so *all* minimal causes are returned |
| 6–9 | ComputeContingency | **not implemented:** causes that need a contingency are not found |

**Cost:** about (number of subsets, up to 2^|C̃|) × (trace length). |C̃| grows with the length of Γ, so the counterexample returned by the model checker dominates the running time.

### Formats and translations

The user gives a system as a **NuSMV model** and a formula in **hq** syntax (either the AutoHyper or the HyperQB dialect; `-formulaFormat mchyper` accepts the MCHyper s-expression instead). Everything else is derived by in-house translators. The hq formula is parsed once into the **MCHyper s-expression**, the single internal form. From there it is printed back into each checker's own hq dialect when needed, and rewritten into plain **LTL** for the explainer. The SMV model is parsed and interpreted by `smv.py`, which is the one simulator behind Γ and every counterfactual; it is bit-blasted to **AIGER** only for MCHyper, and explored state by state into the **DOT** state machine that the candidate-cause step reads. From a checker's counterexample only the input values are kept, and the rest is recomputed by simulation. The candidate causes come from **cvc5** unsat cores over the DOT transition guards, and each counterfactual is checked by evaluating an **alternating automaton** backwards over the trace. The only external tools are the three checkers, Spot (formula parsing), cvc5 (solving) and pygraphviz (reading DOT).

```
  model.smv                         formula (hq)
     │                                  │ ① parse → tree → print
     │                                  ▼
     │                          MCHyper s-expression (internal form)
     │                            │                 │ ④ print in the checker's dialect
 ② parse + interpret   ③ bit-blast│                 ▼
     ▼                     ▼      │       AutoHyper / HyperQB (.hq)
  SmvModel               .aag → MCHyper
     │                            │ checker output ─⑤ parse, keep inputs only
     ├────────── ⑥ re-simulate ───┴──→ Γ (one merged trace)
     │                            │ ⑦ text rewrite → Spot → normal forms
     ⑧ explore states             ▼
     ▼                          LTL φ ──⑪ automaton, backward evaluation──→ Γ^f ⊨ φ ?
    DOT ──⑨ guards → cvc5 unsat cores──→ C̃ ──⑩ flip + re-simulate──→ Γ^f
```

| # | Translation | How | Code |
|---|---|---|---|
| ① | hq → MCHyper s-expression | regex tokenizer + recursive-descent parser (operator precedence) builds a tree, printed as an s-expression | `frontends/_formula.py` `parse_hq`, `render_mchyper` |
| ② | SMV → executable model | parses `VAR`/`ASSIGN`/`DEFINE`; every step evaluates `init`/`next`/`DEFINE` | `smv.py` |
| ③ | SMV → AIGER (MCHyper only) | bit-blasting: variables become bits, expressions become AND gates (adders, comparators, muxes); checked against `smv.py` by random simulation | `smv2aag.py` |
| ④ | s-expression → checker hq | tree walk, printing each node in the checker's dialect (`{"a"_A}` / `a[A]`) | `frontends/_formula.py` renderers |
| ⑤ | checker output → inputs | text parsing of each checker's counterexample format; reported outputs are discarded | each front end |
| ⑥ | inputs → Γ | step-by-step simulation on `smv.py`; the k runs are merged into one trace (`out_0`, `out_1`, ...) | `frontends/_sim.py`, `trace.py` |
| ⑦ | s-expression → LTL | keyword replacement (quantifiers dropped, `AP "x" i` → `x_i`, `And` → `&`, ...), then Spot parses it; `W` is rewritten as `R`, sugar is removed, negation is pushed inward | `translator.py` `mchyper_pipeline`, `formula.py` |
| ⑧ | SMV → DOT | explicit-state exploration of every reachable latch valuation × every input combination; each guard is written as a left-to-right ∧/∨ chain; Moore check | `smv2dot.py` |
| ⑨ | DOT → C̃ | guards become cvc5 Boolean terms; the trace's inputs are assumptions; repeated unsat cores pick the inputs that decided the path | `highlighter.py` `dot_minimization` |
| ⑩ | cause → Γ^f | flip the chosen input bits and re-simulate on `smv.py` | `explain_hyper.py` `counterfactual_for` |
| ⑪ | LTL + trace → true/false | one automaton node per subformula, evaluated backwards from the end of the trace | `ltl2alt.py`, `highlighter.py` `run` |

## Upgrades over the original CAV'22 artifact

This fork extends the original implementation. The changes below are ordered by
how much they affect results.

### Solver backend: SAT (PySAT/SATisPy) → SMT (cvc5)

Candidate-cause computation (the over-approximation `C~`) is the only phase that
calls a solver. It used to build propositional formulas *as text*, convert them
with `satispy.CnfFromString`, hash atomic proposition names to integer IDs by
string substitution, and feed integer clauses to PySAT's Glucose4. That pipeline
is now expressed directly against cvc5's term API in `explainhyper/highlighter.py`.

Why this matters beyond tidiness:

- **The old integer encoding was substitution-based and fragile.** AP names were
  mapped to IDs via `str.replace`, so an AP name that is a prefix of another
  (`up#1` inside `up#10`) could corrupt the clause text. cvc5 terms carry
  identity, so cores map back to `(AP, timestep, truth value, trace)` directly.
- **cvc5 is a superset of a SAT solver.** The encoding here is still purely
  propositional, so this change alone does *not* add expressiveness — but it is
  the prerequisite for representing non-Boolean (bitvector/integer) signals,
  which the AIGER-based model cannot express today.

Results are unchanged: across the nine bundled examples the computed cause sets
are identical (`asymmetric_arbiter` still yields its 24 minimal causes). Only the
*order* in which causes are reported differs, since a different solver returns
unsat cores in a different order.

### Bug fix: tautological transition guards erased all causes

A guard such as `up ∨ ¬up` (in `drone_example_1`) means "this transition accepts
any input", so it constrains nothing. The encoding asserts the *negation* of each
guard taken along the trace, and `¬(up ∨ ¬up)` is unsatisfiable on its own — it
made the whole query trivially unsat and hid every real cause. SATisPy happened to
silently drop such conjuncts; relying on that was accidental. Tautological guards
are now detected explicitly (with cvc5) and skipped. Without this fix
`drone_example_1` reports 0 causes instead of 7.

### Support for arbitrarily many trace quantifiers

The pipeline previously hard-coded two traces. Trace handling is now driven by
`num_traces` (derived from the quantifier prefix), so specifications with three or
more quantifiers work; see `benchmarks/examples/triple_forall` and `benchmarks/examples/triple_cause`.

### Cause verification and regression tests

`verify_cause` re-simulates the counterfactual for every reported minimal cause and
raises `CauseVerificationError` if flipping it does not actually resolve the
violation, so a wrong cause fails loudly instead of being printed. A pytest suite
covering formula/trace units plus end-to-end runs of every example lives in
`tests/` (`pytest tests/`; the `asymmetric_arbiter` cases are marked `slow`).

### Known issue: non-deterministic results with parallel transitions

When a state machine has **parallel edges between the same pair of states** — e.g.
`benchmarks/examples/leaky_mux`, where both `¬a∧¬sel` and `¬b∧sel` lead `state0 → state0` —
`AGraph.get_edge` returns an arbitrary one of them. The reported causes therefore
change between runs of the *same* command on the *same* input. This predates the
cvc5 migration and affects the original code identically (adding an unrelated
import to the PySAT version is enough to flip the outcome). Benchmarks whose DOT
model has parallel edges are not currently reproducible run to run.

## Further Usage

The library can be used on top of the existing Hyperproperty model checking tool MCHyper to provide meaningful explanations. The library is flexible enough to incorporate further development progress and support hyperproperty model checking tools developed in the future.

## How to cite
```
@inproceedings{explaining-hyperproperty-violations,
    title     = {Explaining Hyperproperty violations},
    author    = {Norine Coenen, Raimund Dachselt, Bernd Finkbeiner, Hadar Frenkel, Christopher Hahn, Tom Horak, Niklas Metzger, and Julian Siber},
    booktitle = {34th International Conference on Computer Aided Verification (CAV 2022), to appear},
    year      = {2022}
}
```
