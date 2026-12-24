# Running the three model-checker front ends

Every command here has been run and produced the output shown.

## Setup (once per shell)

```bash
conda activate hyper
cd benchmarks/examples/running_example
```

All three commands below use the **same** system, the **same** `-f`, and the
same DOT. Only `-frontend` changes.

```bash
F='Forall A . Forall B . G(lo[A] = lo[B])'
```

Observational determinism: the low output `lo` must agree on any two runs. It
fails, because `lo` follows the high input `hi`.

---

## One input, any checker

You give the tool **one system, as an SMV model (`-smv`), and one formula (`-f`,
hq syntax, either dialect; `-formulaFormat mchyper` for the MCHyper s-expression)** -- nothing else is required. The tool runs the checker, gets the counterexample, and
explains it. There is no `.aag` input, and you never write a counterexample or a
checker-syntax formula:

| | MCHyper | AutoHyper | HyperQB |
|---|---|---|---|
| system | AIGER circuit **compiled from `-smv` automatically** and checked against the interpreter | `-smv` as is | `-smv` as is |
| formula | `-f` as is | `-f` rendered to AutoHyper syntax | `-f` rendered to HyperQB syntax |
| counterexample | produced by the run | produced by the run | produced by the run |
| explainer | simulates `-smv` | simulates `-smv` | simulates `-smv` |

```bash
python ../../../explainhyper/explain_hyper.py -smv X.smv -f "$F"        # MCHyper, all defaults
python ../../../explainhyper/explain_hyper.py -smv X.smv -f "$F" -frontend {autohyper|hyperqb} ...
```

Only knobs that are genuinely checker-specific remain: `-hyperqbK` (HyperQB is
bounded and needs a bound), `-mchyperEngine` (`pdr` is complete, `bmc*` are
bounded), and where each binary lives (`-mchyperBin` / `-autohyperBin` /
`-hyperqbBin`). `-cex`, `-autohyperWitness` and `-hyperqbOutput` replay a
recorded run instead of invoking the checker.

The DOT state machine (`-stateMachine`) is generated from the SMV model
(`explainhyper/smv2dot.py`) and written as `<outName>.statemachine.dot`; pass
`-stateMachine` only to override it. It exists only for a Moore machine (outputs
depend on the latches only); otherwise the run stops with that reason.
Outputs go to `explain_out/<model name>.*` unless `-outName` is given.

### What the MCHyper compiler accepts

`explainhyper/smv2aag.py` compiles the model the interpreter (`smv.py`) already
understands: booleans and `0..N` variables, `case`, `+ - = != < <= > >=`, and
DEFINEs (which become the circuit's outputs, so formulas can observe them). It
never guesses: a model it cannot express exactly is refused with the reason.

| refused | why |
|---|---|
| nondeterministic `init` on a non-input | an AIGER latch cannot start at a free value |
| nondeterministic at `next()` only (or no `next()`) | would be an input and a latch under one name |
| a `{..}` set inside an expression | the choice is not a free input |
| a value that leaves its variable's declared range | the interpreter keeps it, a bit-level latch wraps it |

Before MCHyper runs, the circuit is simulated side by side with the interpreter
on random inputs, and any difference stops the run. All 9 bundled examples
compile. On the HyperQB corpus (`benchmarks/hyperqb`, 152 SMV models) 77 parse
with `smv.py` and 8 of those also compile for MCHyper; the rest are refused for
the reasons above or use constructs `smv.py` does not read (symbolic constants,
`mod`, offset ranges). AutoHyper and HyperQB read the file themselves and have
no such restriction. To use an existing AIGER circuit, lift it with
`tools/aag2smv.py`.

**Installing MCHyper:** `tools/install_mchyper.sh` (needs `ghc`, `gcc`, `make`,
`git`, `curl`). It builds ABC and the Aiger tools, ports MCHyper's Python 2
driver to Python 3, and runs a smoke test.

---

## 1. MCHyper — the original path

```bash
python ../../../explainhyper/explain_hyper.py \
  -frontend mchyper \
  -smv running_example.smv \
  -cex running_example.cex \
  -f "$F" \
  -outName /tmp/re_mc \
  -stateMachine running_example.dot
```

```
All minimal causes (forall C): [[('hi', 0, 0, 0)], [('hi', 0, 1, 1)]]
Number of minimal causes (# C): 2
```

`-frontend mchyper` is the default and can be omitted.

---

## 2. AutoHyper — lasso-shaped counterexample

Offline, against the recorded witness checked into the repo:

```bash
python ../../../explainhyper/explain_hyper.py \
  -frontend autohyper \
  -smv running_example.smv \
  -autohyperWitness ../../../tests/fixtures/autohyper/running_example_od.witness.txt \
  -f "$F" \
  -outName /tmp/re_ah \
  -stateMachine running_example.dot \
  -maxCauseSize 2
```

```
All minimal causes (forall C): [[('hi', 1, 0, 0)], [('hi', 1, 1, 1)],
                                [('hi', 0, 0, 0), ('hi', 0, 0, 1)]]
Number of minimal causes (# C): 3
```

To invoke AutoHyper live instead of reading the recorded run:

```bash
export PATH="$HOME/.dotnet:$PATH"
python ../../../explainhyper/explain_hyper.py \
  -frontend autohyper \
  -smv running_example.smv \
  -autohyperBin "$HOME/opt/AutoHyper/app/AutoHyper.dll" \
  -f "$F" -outName /tmp/re_ah -stateMachine running_example.dot -maxCauseSize 2
```

The same `-smv` file is used for every quantifier.

---

## 3. HyperQB 2.0 — bounded, flat counterexample

```bash
python ../../../explainhyper/explain_hyper.py \
  -frontend hyperqb \
  -smv running_example.smv \
  -hyperqbOutput ../../../tests/fixtures/hyperqb/running_example_od.txt \
  -f "$F" \
  -outName /tmp/re_hq \
  -stateMachine running_example.dot \
  -finiteSemantics weak
```

```
All minimal causes (forall C): [[('hi', 0, 0, 1)], [('hi', 0, 1, 0), ('hi', 1, 1, 1)]]
Number of minimal causes (# C): 2
```

**`-finiteSemantics weak` matters here, and is now the default (`auto`).** HyperQB's traces are flat (no lasso).
Under the default `strong`, `G` is false at the horizon and the counterexample
is not recognised as a violation at all -- see STAGE0-FINDING.md. The front end
warns if you forget.

Live invocation:

```bash
export LD_LIBRARY_PATH=/tmp/z3-4.12.2-x64-glibc-2.31/bin:$LD_LIBRARY_PATH
python ../../../explainhyper/explain_hyper.py \
  -frontend hyperqb \
  -smv running_example.smv \
  -hyperqbBin "$HOME/opt/HyperRUSTY/target/release/HyperRUSTY" \
  -hyperqbK 4 -hyperqbSemantics pes \
  -f "$F" -outName /tmp/re_hq -stateMachine running_example.dot -finiteSemantics weak
```

---

## The same three on simple_buffer

`simple_buffer` is the smallest example (1 input, 1 latch, 1 output) and shows
the checker-dependence effect most clearly.

```bash
cd ../simple_buffer
F='Forall A . Forall B . G(out[A] = out[B])'

python ../../../explainhyper/explain_hyper.py -frontend mchyper \
  -smv simple_buffer.smv \
  -f "$F" -outName /tmp/sb_mc -stateMachine simple_buffer.dot

python ../../../explainhyper/explain_hyper.py -frontend hyperqb \
  -smv simple_buffer.smv \
  -hyperqbOutput ../../../tests/fixtures/hyperqb/simple_buffer_od.txt \
  -f "$F" -outName /tmp/sb_hq -stateMachine simple_buffer.dot -finiteSemantics weak

python ../../../explainhyper/explain_hyper.py -frontend autohyper \
  -smv simple_buffer.smv \
  -autohyperWitness ../../../tests/fixtures/autohyper/simple_buffer_od.witness.txt \
  -f "$F" -outName /tmp/sb_ah -stateMachine simple_buffer.dot -maxCauseSize 2
```

| front end | counterexample | causes |
|---|---|---|
| MCHyper (live) | 2 steps, finite (no loop) | 2, each **1 event** |
| HyperQB | 5 steps, flat | 2, each **4 events** |
| AutoHyper | 15 steps, lasso | none of size <= 2 |

(Replaying the recorded `simple_buffer.cex` instead, a longer counterexample with a loop, gives no
causes; the original code did the same, and I have not diagnosed why.) Same system, same property. The cause is the same story at three resolutions:
its size tracks the length of the counterexample, which is a property of the
model checker. See the discussion in STAGE0-FINDING.md.

---

## Toolchain (only needed for live invocation)

| tool | where | note |
|---|---|---|
| .NET 8 | `~/.dotnet` | `dotnet-install.sh --channel 8.0` |
| AutoHyper | `~/opt/AutoHyper/app` | needs `git submodule update --init`; `paths.json` points at conda spot |
| Rust | `~/.cargo` | rustup |
| HyperQB | `~/opt/HyperRUSTY/target/release/HyperRUSTY` | needs `LIBCLANG_PATH`, `Z3_SYS_Z3_HEADER`, and **Z3 built for glibc 2.31** (4.13's glibc-2.35 build will not link on Ubuntu 20.04) |

## Writing the SMV model for a new example

The SMV model is the only system input. Two things to know:

- A **nondeterministic assignment is an input**: `init(hi) := {TRUE, FALSE};`
  with the same for `next`. AutoHyper requires `{TRUE,FALSE}`, not `{0,1}`.
- Prefer `case ... esac` with explicit `(x = TRUE)` comparisons over
  `!(a & b & c)`. HyperQB's dialect evaluated the negated-conjunction form
  differently from the interpreter; the front end's consistency check caught
  it, but it is easier to avoid.

The consistency check compares every value the checker reports against
simulating the `-smv` model, and warns on the first disagreement. A clean run
means the two models agree step for step.
