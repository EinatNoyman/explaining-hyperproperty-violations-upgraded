# Results

Measured results, kept in git. Everything else the tools write (per-run `.cex`,
`.json`, `.log` ...) is regenerable output and is gitignored.

| folder | what it is | produced by |
|---|---|---|
| `model_checkers/21_cases_2026-10-21/` | **The main comparison**: HyperQB-SMT vs AutoHyper on 21 HyperQB-suite cases (`hltl_1` + `hltl_2`), median of 3 runs, 60 s timeout. `checkers.csv` = one row per case and checker, `comparison.csv` = side by side, `table_checkers.tex` = the LaTeX table. | `tools/run_benchmarks.py` |
| `model_checkers/full_2026-09-24/` | An earlier, larger run (150 rows) that also includes the causality table. | `tools/run_benchmarks.py` |
| `model_checkers/earlier_runs/` | Smaller proof-of-concept runs, superseded by the two above. | `tools/run_benchmarks.py` |
| `causality/six_way_2026-10-25/` | Causes from each front end x each solver (cvc5 / pysat) on the bundled examples. | `tools/run_benchmarks.py` |
| `causality/cause_comparison_2026-10-07/` | Whether MCHyper, AutoHyper and HyperQB give the same causes on the same example. | `tools/compare_causes.py` |
| `causality/verification_2026-10-07/` | Independent re-check of those causes (`auto` / `weak` finite semantics). | `tools/verify_cause.py` |
| `causality/running_example_check/` | One hand-checked run of the running example. | manual |

Column meanings for `checkers.csv`: `result` is `sat` (property holds) or
`unsat` (violated); `time_s` is the median over `runs`; `t_min_s` / `t_max_s` are
the fastest and slowest run; `status` is `ok` or `skipped`.

To regenerate: `python tools/run_benchmarks.py --help`.
