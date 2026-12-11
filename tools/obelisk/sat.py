"""Whether a proved theorem's hypotheses can be met.

  python3 -m tools.obelisk sat            report `met`, `impossible`, `open-prop`, `open-data`
  python3 -m tools.obelisk sat --check    fail (exit 2) if `impossible > 0` or the pass fails

For each theorem of the two live packages, Lean is asked for a kernel-checked proof that some
instantiation meets the hypotheses (`met`), or a bounded `decide` / 2,500-heartbeat `grind` proof
that none does (`impossible`). Undecided theorems (including number-theoretic descent obstructions
over `ℚ` such as `Games.CHSH.optimum_anticommute`, refuted separately by `CHSHDefect`) are counted
in `open-prop` / `open-data`, so `impossible=0` does not certify the `open-*` bucket. The Lean
script is `tools/hypotheses/Sat.lean`.
"""
import re, subprocess, sys

from . import config

SUMMARY = re.compile(r"^sat:\s+met=(\d+)\s+impossible=(\d+)\s+open-prop=(\d+)\s+open-data=(\d+)\s+theorems=(\d+)", re.M)


def run(args=()):
    check = "--check" in args
    p = subprocess.Popen(
        ["lake", "env", "lean", "--run", "tools/hypotheses/Sat.lean"],
        cwd=str(config.REPO),
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    lines = []
    for line in p.stdout:
        sys.stdout.write(line)
        sys.stdout.flush()
        lines.append(line)
    rc = p.wait()
    if rc != 0:
        return rc
    if not check:
        return 0
    out = "".join(lines)
    m = SUMMARY.search(out)
    if not m:
        print("sat: FAILED (no summary line produced)")
        return 2
    impossible = int(m.group(2))
    if impossible > 0:
        print(f"sat: FAILED ({impossible} theorem(s) have kernel-refuted impossible hypotheses)")
        return 2
    print("sat: CLEAN (0 bounded-refuted impossible hypotheses)")
    return 0
