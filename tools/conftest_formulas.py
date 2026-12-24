"""MCHyper formulas for the bundled examples, for scripts under tools/.

The single source of truth is FORMULAS in tests/conftest.py; this module loads
it from there instead of keeping a copy (an earlier copy drifted and kept a
formula over a signal the circuit does not have).
"""

import importlib.util
import os

_PATH = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                     "tests", "conftest.py")
_spec = importlib.util.spec_from_file_location("_explainhyper_tests_conftest", _PATH)
_module = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_module)

FORMULAS = _module.FORMULAS
