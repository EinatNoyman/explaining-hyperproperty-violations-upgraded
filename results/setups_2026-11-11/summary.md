# Setup comparison: which checker is the best partner for the explainer

Bundled examples, every checker run live, 3 repetition(s) (median), timeout 300 s, unbounded cause search, HyperQB bound k=8. Causes re-checked by the independent oracle tools/verify_cause.py (max contingency 2).

Excluded: leaky_mux (not a Moore machine: outputs read the current inputs)

| example | setup | result | \|Γ\| | preprocessing s | (checker s) | algorithm s | total s | causes | sizes | oracle valid | note |
|---|---|---|---|---|---|---|---|---|---|---|---|
| asymmetric_arbiter | mchyper | violated | 72 | 0.8654 | 0.0865 | 2.5859 | 3.4513 | 22 | 22×1 | 22/22 |  |
| asymmetric_arbiter | autohyper | error | 1404 | 1.307 | 1.2432 |  |  |  | – | – | explainer crashed (RecursionError) on the huge counterexampl |
| asymmetric_arbiter | hyperqb | violated | 81 | 0.083 | 0.0623 | 1.7231 | 1.8193 | 27 | 27×1 | 27/27 |  |
| asymmetric_arbiter_19 | mchyper | violated | 28 | 0.7149 | 0.071 | 0.3128 | 1.0181 | 10 | 10×1 | 10/10 |  |
| asymmetric_arbiter_19 | autohyper | violated | 224 | 0.5113 | 0.4838 | 125.6204 | 126.226 | 113 | 113×1 | 113/113 |  |
| asymmetric_arbiter_19 | hyperqb | violated | 63 | 0.2043 | 0.148 | 1.6467 | 1.9062 | 23 | 23×1 | 23/23 |  |
| drone_example_1 | mchyper | violated | 42 | 0.488 | 0.0962 | 2.3206 | 2.8039 | 10 | 10×1 | 10/10 |  |
| drone_example_1 | autohyper | TIMEOUT | 456 | 0.8678 | 0.8197 |  |  |  | – | – | checker finished; explainer timed out in the cause search |
| drone_example_1 | hyperqb | violated | 54 | 0.1808 | 0.1294 | 2.2838 | 2.4646 | 18 | 14×1, 4×2 | 18/18 |  |
| drone_example_2 | mchyper | holds |  |  |  |  |  |  | – | – |  |
| drone_example_2 | autohyper | holds |  |  |  |  |  |  | – | – |  |
| drone_example_2 | hyperqb | holds |  |  |  |  |  |  | – | – |  |
| running_example | mchyper | violated | 10 | 0.4566 | 0.0928 | 0.0844 | 0.541 | 2 | 2×1 | 2/2 |  |
| running_example | autohyper | violated | 50 | 0.8243 | 0.7664 | 0.3109 | 1.0952 | 3 | 2×1, 1×2 | 3/3 |  |
| running_example | hyperqb | violated | 45 | 0.2073 | 0.1474 | 0.1831 | 0.3964 | 3 | 2×1, 1×2 | 3/3 |  |
| security_in_and_out | mchyper | violated | 35 | 0.6329 | 0.1013 | 1.727 | 2.3747 | 4 | 3×2, 1×4 | 3/4 |  |
| security_in_and_out | autohyper | TIMEOUT | 329 | 0.8018 | 0.7463 |  |  |  | – | – | checker finished; explainer timed out in the cause search |
| security_in_and_out | hyperqb | TIMEOUT | 63 | 0.2304 | 0.1752 |  |  |  | – | – | checker finished; explainer timed out in the cause search |
| simple_buffer | mchyper | violated | 6 | 1.0783 | 0.5283 | 0.1766 | 1.2549 | 2 | 2×1 | 2/2 |  |
| simple_buffer | autohyper | TIMEOUT | 45 | 1.8134 | 1.7566 |  |  |  | – | – | checker finished; explainer timed out in the cause search |
| simple_buffer | hyperqb | TIMEOUT | 27 | 0.5663 | 0.5421 |  |  |  | – | – | checker finished; explainer timed out in the cause search |
| triple_cause | mchyper | violated | 10 | 0.5797 | 0.3362 | 0.0745 | 0.6375 | 9 | 9×1 | 9/9 |  |
| triple_cause | autohyper | TIMEOUT | 7105 |  |  |  |  |  | – | – | checker finished; explainer timed out computing candidate ca |
| triple_cause | hyperqb | TIMEOUT | 45 | 0.5979 | 0.5393 |  |  |  | – | – | checker finished; explainer timed out in the cause search |
| triple_forall | mchyper | violated | 6 | 1.0192 | 0.6051 | 0.1623 | 1.0888 | 1 | 1×1 | 1/1 |  |
| triple_forall | autohyper | TIMEOUT | 93 | 7.9661 | 7.9157 |  |  |  | – | – | checker finished; explainer timed out in the cause search |
| triple_forall | hyperqb | TIMEOUT | 27 | 7.3455 | 7.2154 |  |  |  | – | – | checker finished; explainer timed out in the cause search |

## Summary (8 examples with a violation; `drone_example_2` holds and all three checkers agree)

| | MCHyper | HyperQB (k=8) | AutoHyper |
|---|---|---|---|
| Verdict agrees with the other two | 9/9 | 9/9 | 9/9 |
| Explained (causes found within 300 s) | **8/8** | 4/8 | 2/8 |
| Causes confirmed by the independent oracle | 59/60 | 71/71 | 116/116 |
| Counterexample size \|Γ\| (median of explained runs) | **≈ 20** | ≈ 60 | 50 and 224 |
| Total time when explained | 0.5 – 3.5 s | 0.4 – 2.5 s | 1.1 s and 126 s |
| Failures | – | 4 timeouts, all in the cause search | 5 timeouts, 1 crash; the checker itself finished every time |

## Conclusions

1. **Correctness.** All three checkers agree on every verdict. Every cause the oracle
   checked is valid except one: a 4-event cause for `security_in_and_out` (MCHyper) that
   is not minimal -- two of its events already suffice with a contingency. The original
   tool reports the same cause on the recorded CAV'22 counterexample, so this is a
   limitation of the explainer's contingency search, not of the checker.
2. **Performance is decided by the counterexample, not by the checker's speed.** Every
   checker answers in well under 10 s. What differs is the length of the counterexample
   it returns: MCHyper's are the shortest (6 – 72), AutoHyper's the longest (up to
   7 105). The explainer's candidate set grows with that length and its search is
   exponential in it, so long counterexamples time out.
3. **MCHyper is the best partner for the explainer on these examples**: the only setup
   that explains all eight, at 0.5 – 3.5 s each. HyperQB is competitive where it finishes
   (and often faster), but a fixed bound k=8 pads every counterexample to 8 steps.
   AutoHyper is the least suitable: complete, but its witnesses are long.
4. **Where the time goes.** For MCHyper, preprocessing (checker + compiling the circuit
   from the SMV + checking it) is 0.5 – 1 s, the checker itself 0.07 – 0.6 s; the
   algorithm takes 0.07 – 2.6 s. For HyperQB and AutoHyper, the algorithm dominates or
   never finishes.

## Limitations

Nine small examples, one bound for HyperQB (k = 8), one timeout (300 s), oracle
contingency bound 2. Causes differ between checkers because the counterexamples differ;
each set is correct for its own counterexample, so cause sets are not compared across
checkers.
