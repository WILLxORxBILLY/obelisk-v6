"""Whether a proved theorem's hypotheses can be met.

  python3 -m tools.obelisk sat

For each theorem of the two live packages, Lean is asked for a proof that some instantiation
meets the hypotheses, or for a proof that none does. A theorem whose hypotheses cannot be met
is kernel-checked and says nothing. The pass prints one line for each such theorem, then a count
of met, impossible and not decided. Exit 0 always: an impossible hypothesis is a finding, not a
failure of the tool. The Lean script is `tools/hypotheses/Sat.lean`.
"""
import subprocess

from . import config


def run(_args):
    r = subprocess.run(
        ["lake", "env", "lean", "--run", "tools/hypotheses/Sat.lean"],
        cwd=str(config.REPO))
    return r.returncode
