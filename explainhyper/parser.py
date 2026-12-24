import argparse
import os

import frontends


def parse_arguments(argv=None):
    parser = argparse.ArgumentParser(
        description="Compute actual causes for a HyperLTL counterexample.")

    parser.add_argument('-frontend', required=False, default='mchyper',
                        choices=frontends.names(),
                        help="which model checker produced the counterexample "
                             "(default: mchyper)")

    # Common arguments. -smv is the one system input for every checker; it is
    # enforced by FrontEnd.validate() (exit code 2, usage banner kept) rather than
    # required=True, so each front end states its own requirements.
    parser.add_argument('-smv', required=False,
                        help='the system, as a NuSMV model. AutoHyper and HyperQB read it '
                             'as is, the explainer executes it for counterfactual '
                             'simulation, and MCHyper gets an AIGER circuit compiled '
                             'from it automatically')
    parser.add_argument('-f', required=True,
                        help='the HyperLTL formula (universal quantifiers only), as text '
                             'or as the path of a file holding it. By default in hq syntax, '
                             'either dialect: "forall A. forall B. G({\\"out\\"_A} <-> '
                             '{\\"out\\"_B})" (AutoHyper) or "Forall A . Forall B . '
                             'G(out[A] = out[B])" (HyperQB)')
    parser.add_argument('-formulaFormat', required=False, default='hq',
                        choices=['hq', 'mchyper'],
                        help="syntax of -f: 'hq' (default) or 'mchyper' for the MCHyper "
                             "s-expression, e.g. Forall (Forall (G (Eq (AP \"out\" 0) "
                             "(AP \"out\" 1))))")
    parser.add_argument('-outName', required=False,
                        help='prefix for the output files (default: explain_out/<model name> '
                             'in the current directory)')
    parser.add_argument('-stateMachine', required=False,
                        help='optional: a DOT state machine of the system to use instead of the '
                             'one generated from -smv automatically')
    parser.add_argument('-maxCauseSize', required=False, default=None, type=int,
                        help="Stop the minimality search at causes of this size. The "
                             "search is exponential in |C~|, which grows with the length "
                             "of the counterexample; different model checkers return very "
                             "different lengths for the same property. Default: unbounded.")
    parser.add_argument('-finiteSemantics', required=False, default='auto', choices=['auto', 'strong', 'weak'],
                        help="How to treat the end of a counterexample that has no detected loop "
                             "(a finite trace, as MCHyper gives for safety violations and HyperQB "
                             "always gives). 'weak' reads the horizon as 'nothing further observed' "
                             "and lets G hold. 'strong' is the historical behaviour, under which G is "
                             "false at the horizon, so such a counterexample is not even recognised as "
                             "a violation. 'auto' (default) means weak. A counterexample with a loop "
                             "is unaffected. See STAGE0-FINDING.md.")
    parser.add_argument('-solver', required=False, default='cvc5', choices=['cvc5', 'pysat'],
                        help="backend for candidate-cause unsat-core extraction and DOT "
                             "minimization. 'cvc5' (default) is the current backend. 'pysat' is a "
                             "verbatim port of the tool's original PySAT/SATisPy backend (predates "
                             "the cvc5 refactor), kept for before/after comparison; it needs "
                             "python-sat and satispy installed and reproduces that backend's "
                             "behaviour exactly, including its lack of the tautological-guard fix.")

    # Front ends contribute their own flags, grouped so --help stays readable.
    groups = {}
    for owner, option in frontends.all_options():
        if owner not in groups:
            summary = dict(frontends.summaries()).get(owner, "")
            groups[owner] = parser.add_argument_group("%s front end" % owner, summary)
        kwargs = {'dest': option.dest, 'default': option.default, 'help': option.help}
        if option.choices is not None:
            kwargs['choices'] = list(option.choices)
        if option.nargs is not None:
            kwargs['nargs'] = option.nargs
        groups[owner].add_argument(option.flag, **kwargs)

    args = parser.parse_args(argv)

    # Only -smv and -f are needed: outputs default to explain_out/<model name>.
    if not args.outName and getattr(args, "smv", None):
        args.outName = os.path.join("explain_out", os.path.splitext(os.path.basename(args.smv))[0])
    if not args.outName:
        parser.error("-outName is required when no -smv is given")
    directory = os.path.dirname(args.outName)
    if directory:
        os.makedirs(directory, exist_ok=True)

    # Per-front-end requirements. parser.error() keeps the usage banner and the
    # exit code 2 that argparse's own required=True produced.
    try:
        frontends.get(args.frontend).validate(args)
    except frontends.FrontEndError as exc:
        parser.error(str(exc))
    return args
