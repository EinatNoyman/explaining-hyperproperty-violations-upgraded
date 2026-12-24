#!/usr/bin/env python3
"""Which model checker is the best partner for the explainer?

The experiment
--------------
A *setup* is the model checker that produces the counterexample: MCHyper,
AutoHyper or HyperQB. Everything else is fixed -- same SMV model, same formula,
same explainer, same settings -- so differences come from the checker alone.
Every checker is run LIVE (nothing is replayed), on the bundled examples.

Per (example, setup) the explainer runs up to --repeats times (median times are
reported); a run that does not finish within --timeout is recorded as a timeout
and not repeated. The cause search is unbounded (no -maxCauseSize).

Measured
--------
Time, split as the explainer itself reports it:
  preprocessing  obtaining the counterexample: running the checker, parsing its
                 output, re-simulating the model (time(Gamma)); the checker's own
                 share is reported separately as `checker_s`
  algorithm      everything after that: candidate causes (C~) and the
                 minimality search
  total          the whole run (time(forall C))
Result: the verdict, |Gamma| (counterexample size), the minimal causes, their
number and sizes.
Correctness: every reported cause is re-checked by the independent oracle
tools/verify_cause.py (SAT, CF, MIN of the CAV'22 definition; no shared code).

Output (in --out): runs.csv (one row per repetition), summary.csv (one row per
example and setup), verification.csv (one row per cause), summary.md (tables).

Usage:
    python tools/compare_setups.py
    python tools/compare_setups.py --only running_example --repeats 1
"""

import argparse
import csv
import datetime
import os
import re
import statistics
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(REPO, "explainhyper"))

import compare_causes as cc          # noqa: E402  (output parsers)
import verify_cause as vc            # noqa: E402  (the independent oracle)
from conftest_formulas import FORMULAS   # noqa: E402

SETUPS = ("mchyper", "autohyper", "hyperqb")
EXAMPLES = os.path.join(REPO, "benchmarks", "examples")


def discover(only):
    import smv
    import smv2dot
    found, excluded = [], []
    for name in sorted(os.listdir(EXAMPLES)):
        path = os.path.join(EXAMPLES, name, name + ".smv")
        if not os.path.exists(path) or (only and name not in only):
            continue
        if name not in FORMULAS:
            excluded.append((name, "no formula"))
            continue
        try:
            smv2dot.to_dot(smv.load(path))
        except smv.SmvError as exc:
            excluded.append((name, str(exc).split(";")[0]))
            continue
        found.append(name)
    return found, excluded


def argv_for(args, name, setup, out_name):
    # -u: unbuffered, so a run killed at the timeout still shows how far it got
    # (whether the checker had finished is read from its partial output)
    argv = [sys.executable, "-u", os.path.join(REPO, "explainhyper", "explain_hyper.py"),
            "-frontend", setup, "-smv", name + ".smv", "-f", FORMULAS[name], "-formulaFormat", "mchyper",
            "-outName", out_name]
    if setup == "autohyper":
        argv += ["-autohyperBin", args.autohyper_bin]
    if setup == "hyperqb":
        argv += ["-hyperqbBin", args.hyperqb_bin, "-hyperqbK", str(args.k)]
    return argv


def one_run(args, name, setup, rep, env):
    out_name = os.path.join(args.out, "runs", "%s_%s_r%d" % (name, setup, rep))
    try:
        done = subprocess.run(argv_for(args, name, setup, out_name),
                              cwd=os.path.join(EXAMPLES, name), env=env,
                              capture_output=True, text=True, timeout=args.timeout)
        output = done.stdout + done.stderr
        status = "ok"
    except subprocess.TimeoutExpired as exc:
        partial = exc.stdout or b""
        output = partial.decode(errors="replace") if isinstance(partial, bytes) else partial
        status = "timeout"
    with open(out_name + ".log", "w", encoding="utf-8") as handle:
        handle.write(output)

    get = lambda rx: (lambda m: float(m.group(1)) if m else None)(rx.search(output))
    causes = cc.CAUSE_LINE.search(output)
    row = dict(example=name, setup=setup, rep=rep, status=status,
               gamma_size=(lambda m: int(m.group(1)) if m else "")(cc.GAMMA_LINE.search(output)),
               preprocessing_s=get(cc.TIME_GAMMA), checker_s=get(cc.TIME_CHECKER),
               ctilde_s=get(cc.TIME_CTILDE), search_s=get(cc.TIME_SEARCH),
               total_s=get(cc.TIME_CAUSES), causes=causes.group(1) if causes else "",
               verdict="violated", note="", out_name=out_name)
    if status == "ok" and not causes:
        error = cc.first_error_line(output) or "no result"
        row["status"] = "holds" if ("holds" in error or "no counterexample" in error) else "error"
        row["verdict"] = "holds" if row["status"] == "holds" else ""
        row["note"] = error[:200]
    if status == "timeout":
        # "Size of the counter example" is printed when the explainer starts on
        # the candidate causes; time(Gamma) only after that step completes.
        if row["preprocessing_s"] is not None:
            row["note"] = "checker finished; explainer timed out in the cause search"
        elif row["gamma_size"] != "":
            row["note"] = "checker finished; explainer timed out computing candidate causes"
        else:
            row["note"] = "checker did not finish"
    if row["total_s"] is not None and row["preprocessing_s"] is not None:
        row["algorithm_s"] = row["total_s"] - row["preprocessing_s"]
    else:
        row["algorithm_s"] = None
    return row


def verify(row, args):
    """Oracle verdict for every cause of one run; returns rows for verification.csv."""
    import ast
    causes = ast.literal_eval(row["causes"]) if row["causes"] else []
    if not causes:
        return []
    candidates = []
    try:
        _, candidates = vc.parse_log(row["out_name"] + ".log")
    except vc.VerifierError:
        pass
    with open(os.devnull, "w") as quiet:
        rows, _, _ = vc.run_one(
            row["out_name"] + ".json",
            os.path.join(EXAMPLES, row["example"], row["example"] + ".aag"),
            row["out_name"] + ".cex", causes, candidates, "weak", args.max_contingency,
            example=row["example"], frontend=row["setup"], out=quiet)
    return rows


def canonical(causes_text):
    """A cause list as an order-insensitive value (repetitions print causes in
    different orders)."""
    import ast
    if not causes_text:
        return frozenset()
    return frozenset(frozenset(c) for c in ast.literal_eval(causes_text))


def median(values):
    values = [v for v in values if v is not None]
    return round(statistics.median(values), 4) if values else ""


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    stamp = datetime.date.today().isoformat()
    p.add_argument("--out", default=os.path.join(REPO, "results", "setups_" + stamp))
    p.add_argument("--only", type=lambda s: s.split(","), default=None)
    p.add_argument("--setups", type=lambda s: s.split(","), default=list(SETUPS))
    p.add_argument("--repeats", type=int, default=3)
    p.add_argument("--timeout", type=int, default=300)
    p.add_argument("--k", type=int, default=8, help="HyperQB unrolling bound")
    p.add_argument("--max-contingency", type=int, default=2,
                   help="oracle: largest contingency it searches")
    p.add_argument("--autohyper-bin",
                   default=os.path.expanduser("~/opt/AutoHyper/app/AutoHyper.dll"))
    p.add_argument("--hyperqb-bin",
                   default=os.path.expanduser("~/opt/HyperRUSTY/target/release/HyperRUSTY"))
    p.add_argument("--z3-lib", default="/tmp/z3-4.12.2-x64-glibc-2.31/bin")
    args = p.parse_args(argv)
    os.makedirs(os.path.join(args.out, "runs"), exist_ok=True)

    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.dotnet") + os.pathsep + env.get("PATH", "")
    env["LD_LIBRARY_PATH"] = args.z3_lib + os.pathsep + env.get("LD_LIBRARY_PATH", "")

    examples, excluded = discover(args.only)
    for name, why in excluded:
        print("excluded %-22s %s" % (name, why), flush=True)

    all_runs, summary, checks = [], [], []
    for name in examples:
        for setup in args.setups:
            reps = []
            for rep in range(1, args.repeats + 1):
                row = one_run(args, name, setup, rep, env)
                reps.append(row)
                all_runs.append(row)
                print("%-22s %-10s rep %d  %-8s total=%s causes=%s %s" % (
                    name, setup, rep, row["status"], row["total_s"],
                    row["causes"][:60], row["note"][:60]), flush=True)
                if row["status"] != "ok":
                    break                 # a timeout / error / holds is not repeated
            first = reps[0]
            cause_list = eval(first["causes"]) if first["causes"] else []
            verdicts = verify(first, args) if first["status"] == "ok" else []
            checks.extend(verdicts)
            counts = {}
            for v in verdicts:
                counts[v["verdict"]] = counts.get(v["verdict"], 0) + 1
            summary.append(dict(
                example=name, setup=setup, status=first["status"], verdict=first["verdict"],
                runs=len(reps), gamma_size=first["gamma_size"],
                preprocessing_s=median(r["preprocessing_s"] for r in reps),
                checker_s=median(r["checker_s"] for r in reps),
                algorithm_s=median(r["algorithm_s"] for r in reps),
                total_s=median(r["total_s"] for r in reps),
                num_causes=len(cause_list) if first["status"] == "ok" else "",
                cause_sizes=",".join(str(len(c)) for c in cause_list),
                causes_same_across_reps="yes" if len({canonical(r["causes"]) for r in reps}) == 1 else "NO",
                oracle_valid=counts.get("VALID", 0) if verdicts else "",
                oracle_checked=len(verdicts) if verdicts else "",
                oracle_other=";".join("%s=%d" % kv for kv in sorted(counts.items()) if kv[0] != "VALID"),
                causes=first["causes"], note=first["note"]))

    def write(path, rows, fields):
        with open(path, "w", newline="", encoding="utf-8") as handle:
            w = csv.DictWriter(handle, fieldnames=fields, extrasaction="ignore")
            w.writeheader()
            w.writerows(rows)

    write(os.path.join(args.out, "runs.csv"), all_runs,
          ["example", "setup", "rep", "status", "verdict", "gamma_size", "preprocessing_s",
           "checker_s", "ctilde_s", "search_s", "algorithm_s", "total_s", "causes", "note"])
    write(os.path.join(args.out, "summary.csv"), summary, list(summary[0]) if summary else [])
    write(os.path.join(args.out, "verification.csv"), checks, vc.FIELDS)
    write_markdown(args, summary, excluded)
    print("\nwritten to %s" % args.out)


def write_markdown(args, summary, excluded):
    lines = ["# Setup comparison: which checker is the best partner for the explainer",
             "",
             "Bundled examples, every checker run live, %d repetition(s) (median), timeout %d s, "
             "unbounded cause search, HyperQB bound k=%d. Causes re-checked by the independent "
             "oracle tools/verify_cause.py (max contingency %d)." % (
                 args.repeats, args.timeout, args.k, args.max_contingency), ""]
    if excluded:
        lines += ["Excluded: " + "; ".join("%s (%s)" % e for e in excluded), ""]
    lines += ["| example | setup | result | \\|Γ\\| | preprocessing s | (checker s) | algorithm s | total s | causes | sizes | oracle valid | note |",
              "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for s in summary:
        result = {"ok": "violated", "holds": "holds", "timeout": "TIMEOUT", "error": "error"}[s["status"]]
        valid = "%s/%s" % (s["oracle_valid"], s["oracle_checked"]) if s["oracle_checked"] else "–"
        sizes = ", ".join("%d×%s" % (n, size) for size, n in sorted(
            __import__("collections").Counter(s["cause_sizes"].split(",")).items())) \
            if s["cause_sizes"] else "–"
        note = s["note"] if s["status"] in ("timeout", "error") else ""
        lines.append("| %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |" % (
            s["example"], s["setup"], result, s["gamma_size"], s["preprocessing_s"],
            s["checker_s"], s["algorithm_s"], s["total_s"],
            s["num_causes"], sizes, valid, note[:60]))
    with open(os.path.join(args.out, "summary.md"), "w", encoding="utf-8") as handle:
        handle.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
