# Benchmarks

Everything the tool is tested and measured on lives here.

| folder | what | size | origin |
|---|---|---|---|
| [`examples/`](examples) | 10 small systems, one folder each: `<name>.smv` (**the tool's input**), `.dot` (state machine), `.cex` (a recorded MCHyper counterexample), `.aag` (the AIGER circuit, kept for the independent oracle `tools/verify_cause.py`) | 256 KB | Six are the **CAV'22 artifact** (`running_example`, `security_in_and_out`, `drone_example_1/2`, `asymmetric_arbiter`, `asymmetric_arbiter_19`). `triple_forall`, `triple_cause`, `leaky_mux`, `simple_buffer` were added for this work. Every `.smv` is generated from its `.aag` by `tools/aag2smv.py`. |
| [`hyperqb/`](hyperqb) | The **HyperQB 2.0 benchmark suite**: SMV models (`.smv`), formulas (`.hq`), Verilog (`.v`, `.ys`) | 5.6 MB | Copied from the HyperQB 2.0 artifact (see below) |
| [`hyperqb_playground/`](hyperqb_playground) | Three tiny reference examples from the HyperQB playground (`infoflow`, `noninterference`, `verilog-divider`) | 48 KB | Same upstream, fetched when HyperQB was first evaluated |

Measured results are in [`../results/`](../results/README.md).

## `examples/`

`triple_cause` has only `.aag` and `.cex` (no `.dot`/`.smv`), so it is used by a
parser test only. `running_example`'s formula in `tests/conftest.py` mentions an
atom `li` that the circuit does not have; `drone_example_2`'s recorded
counterexample does not violate the test formula under MCHyper. Both are quirks of
the shipped data, not of the tool.

The tests write `*_test_output*` files into these folders; they are gitignored.

## `hyperqb/`

- source: <https://github.com/HyperQB/HyperRUSTY> (`benchmarks/`)
- paper: Hsu, Rabizadeh, Rogale, Filippov, de Oliveira Batista, Bonakdarpour.
  *HyperQB 2.0: A Bounded Model Checker for Hyperproperties.* CAV 2026,
  LNCS 16682, pp. 511-525. <https://doi.org/10.1007/978-3-032-32519-8_26>
- Zenodo archive: <https://zenodo.org/records/20085800>
- licence: MIT, (c) 2025 Borzoo Bonakdarpour, Tzu-Han Hsu (see `hyperqb/LICENSE`)

Modified from the original copy only by **deleting**: the scratch folder `temp/`
(duplicates of some `sync/` cases, not referenced by the paper) and 41 MB of
derived Verilog artifacts (every file over 500 KB: `.mv`, `.blif`, `.aig`,
`.pdf`, `.doc`). They are recoverable from git history or the Zenodo archive.

| directory | paper | contents |
|---|---|---|
| `sync/` | **Table 1** (HyperLTL) | 24 case studies, `0_infoflow` .. `23_lazy_list`, plus `AH_formulas` (the same properties in AutoHyper syntax) |
| `async/` | **Table 2** (A-HLTL) | `1_acdb` .. `5_cache`; asynchronous semantics, not supported by this tool |
| `loop_conditions/` | **Table 3** | programs with loops |
| `verilog/` | **Table 4** | hardware security (`LED`, `SPI`, `divider`, `bakery`, `ethernet`); Verilog input is not supported, since the tool takes SMV only |

### What this tool can use from it

The explainer handles **universal** formulas only (`forall ... forall`), so a
case is usable when its `.hq` has no `exists` **and** its `.smv` is in the
fragment `smv.py` reads. Of the 80 synchronous `.hq` files, 16 are
universal-only. Of the 152 SMV models, 77 parse; unsupported constructs are
listed in the table below and always raise `SmvUnsupportedError` (never a silent
wrong answer).

| missing in `smv.py` | models | difficulty |
|---|---|---|
| `mod` operator | ~26 | easy |
| ranges not starting at 0 (`1..3`) | ~20 | easy |
| `*` | ~8 | easy |
| symbolic constants / enums | ~10 | medium |
| arrays | ~5 | harder |

## Test one benchmark by hand

Take `examples/asymmetric_arbiter`: a two-client arbiter that must grant
identically whenever both clients request identically. It does not, and the tool
explains why. Replace `$REPO` with the repository root.

```bash
cd $REPO/benchmarks/examples/asymmetric_arbiter
PY=~/miniconda/envs/hyper/bin/python
OUT=/tmp/arb && mkdir -p $OUT
F='Forall A . Forall B . G((req_0[A] = req_0[B]) & (req_1[A] = req_1[B])) -> G((grant_0[A] = grant_0[B]) & (grant_1[A] = grant_1[B]))'
```

**1. Look at the system.** The SMV says which signals are inputs (free
choices), state, and outputs:

```bash
sed -n '/^-- inputs/,/^-- latches/p' asymmetric_arbiter.smv
#   inputs : req_0, req_1, tb_secret      latches: state0, state1, state2, delay
```

**2. Run the model checker alone** (no explanation). The tool does this for you
in step 3, but you can run it by hand to see the verdict and the raw
counterexample:

```bash
cd $OUT && python3 ~/opt/MCHyper/mchyper.py -f "$F" $REPO/benchmarks/examples/asymmetric_arbiter/asymmetric_arbiter.aag -pdr -cex --cex_file $OUT/mc.cex
#   Counterexample found. Liveness involved.      (= the property is violated)
head -4 $OUT/mc.cex     # lines look like  req_0_0@0=1  =  <signal>_<trace>@<step>=<value>
```

(Run it from a scratch directory: MCHyper writes `tmp.aig` into the current one.)

**3. Run the explainer** (this runs MCHyper itself, from the `.smv`):

```bash
cd $REPO/benchmarks/examples/asymmetric_arbiter
$PY ../../../explainhyper/explain_hyper.py -smv asymmetric_arbiter.smv -f "$F" -outName $OUT/arb
# only -smv and -f are required; -outName just puts the outputs in $OUT
#   Size of the counter example (|Gamma|) is: 72
#   Number of minimal causes (# C): 22
```

Each cause is `(signal, time step, value, trace index)`, for example
`('req_0', 0, 1, 0)`: "`req_0` being 1 at step 0 on trace 0 caused the violation".

**4. Look at what it wrote** in `$OUT`: `arb.json` (the full explanation tree),
`arb.cex` (the counterexample with simulated outputs), `arb.mchyper.cex` /
`arb.mchyper.log` (MCHyper's raw output), `arb.mchyper.aag` (the circuit compiled
from the SMV), `arb.statemachine.dot` (the state machine generated from the SMV),
`arb-model.smv` (the model the explainer simulated).

**5. Cross-check with a second checker.** Same files, only `-frontend` changes:

```bash
$PY ../../../explainhyper/explain_hyper.py -frontend hyperqb -smv asymmetric_arbiter.smv \
    -f "$F" -hyperqbBin ~/opt/HyperRUSTY/target/release/HyperRUSTY \
    -hyperqbK 8 -finiteSemantics weak -maxCauseSize 2 -outName $OUT/arb_hq
cat $OUT/arb_hq.hq        # the formula, rendered in HyperQB syntax, ready to feed to the checker
#   Forall A . Forall B . (G (...) -> G (...))
export LD_LIBRARY_PATH=/tmp/z3-4.12.2-x64-glibc-2.31/bin:$LD_LIBRARY_PATH
~/opt/HyperRUSTY/target/release/HyperRUSTY -n asymmetric_arbiter.smv asymmetric_arbiter.smv -f $OUT/arb_hq.hq -k 8 -s pes
#   result: unsat.        (= violated, agreeing with MCHyper)
```

The two checkers agree on the verdict. The cause sets differ (HyperQB gives a
different, flat counterexample), as `results/causality/` documents.
