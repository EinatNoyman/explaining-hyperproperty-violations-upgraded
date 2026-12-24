"""Load the one system file every front end shares: an SMV model.

The causality pipeline needs an *executable* system (it re-simulates after
flipping inputs), so the SMV model is loaded with smv.py once, here, and handed
to the front end. Checkers that read SMV (AutoHyper, HyperQB) are given the very
same file; MCHyper alone needs an AIGER circuit, which smv2aag.py compiles from
this model behind the scenes.
"""

import smv

from .base import FrontEndError


def load_system(args):
    """The SmvModel for ``-smv``; FrontEndError with a readable message on failure."""
    path = getattr(args, "smv", None)
    try:
        return smv.load(path)
    except OSError as exc:
        raise FrontEndError("cannot read the SMV model %s: %s" % (path, exc))
    except smv.SmvError as exc:
        raise FrontEndError("%s: %s" % (path, exc))
