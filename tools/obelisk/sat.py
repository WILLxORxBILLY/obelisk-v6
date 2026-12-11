"""Whether a proved theorem's hypotheses can be met.

  python3 -m tools.obelisk sat

For each theorem of the two live packages, Lean is asked for a kernel-checked proof that some
instantiation meets the hypotheses (`met`), or a bounded `decide` / 2,500-heartbeat `grind` proof
that none does (`impossible`). Undecided theorems (including number-theoretic descent obstructions
over `ℚ` such as `Games.CHSH.optimum_anticommute`, refuted separately by `CHSHDefect`) are counted
in `open-prop` / `open-data`, so `impossible=0` does not certify the `open-*` bucket. Exit 0 always:
an impossible hypothesis is a finding, not a failure of the tool. The Lean script is
`tools/hypotheses/Sat.lean`.
"""
import subprocess

from . import config


def run(_args):
    r = subprocess.run(
        ["lake", "env", "lean", "--run", "tools/hypotheses/Sat.lean"],
        cwd=str(config.REPO))
    return r.returncode
