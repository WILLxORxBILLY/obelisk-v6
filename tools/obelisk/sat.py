"""Whether a proved theorem's hypotheses can be met, plus the Bridges inhabited-witness ratchet.

  python3 -m tools.obelisk sat                        report all live theorems (`Obelisk` + `ObeliskV6`)
  python3 -m tools.obelisk sat --check                fail (exit 2) if `impossible > 0`
  python3 -m tools.obelisk sat --bridges [--check]    fast core-only Bridges pass + witness ratchet
  python3 -m tools.obelisk sat --bridges --write      write shrinking `open_prop_bridges.baseline`
  python3 -m tools.obelisk sat --bridges-witness      advisory static scan of Bridges/*.lean for Rat/Int constraint hypotheses vs witnesses

For each theorem, Lean looks for a kernel-checked proof (`Meta.check`) that some instantiation
meets the hypotheses (`met`), or a bounded `decide` / 2,500-heartbeat `grind` proof that none does
(`impossible`). Undecided propositional theorems (including number-theoretic obstructions over `ℚ`
such as `Games.CHSH.optimum_anticommute`, refuted separately by `CHSHDefect`) fall into `open-prop`.

Under `--bridges --check` (run in `tools/check.sh` right after `cd core && lake build`), no
`ObeliskV6.Bridges.*` module may exceed its legacy `open-prop` public-theorem count in
`tools/obelisk/data/open_prop_bridges.baseline` unless that module also contains a kernel-verified
`sat` witness/attainment theorem (`witness`, `inhabited`, `nonempty`, `attains`, `attained`,
`realize`, `realise`, `exists`, `consistent`, `instance`, `sample`, `example`).
"""
import collections, re, subprocess, sys

from . import config
from .guardgen import PROVED, decls
from .source import strip

SUMMARY = re.compile(
    r"^sat(?:-bridges)?:\s+met=(\d+)\s+impossible=(\d+)\s+open-prop=(\d+)\s+open-data=(\d+)\s+theorems=(\d+)",
    re.M,
)
WITNESS_NAME_RE = re.compile(
    r"(?:^|[._])(?:witness(?:es)?|inhabited|nonempty|attains?|attained|realize[ds]?|realise[ds]?|"
    r"exists|consistent|instance|sample|example)(?:$|[._0-9])",
    re.I,
)


def _public_bridge_theorems():
    """Return `{module: set_of_public_theorem_full_names}` across `core/ObeliskV6/Bridges/`."""
    out = collections.defaultdict(set)
    root = config.REPO / config.CORE_DIR / config.LAYERED_LIB / "Bridges"
    if not root.is_dir():
        return out
    for f in sorted(root.rglob("*.lean")):
        if not f.is_file():
            continue
        rel = f.relative_to(config.REPO).as_posix()
        mod = config.module_of(rel)
        if config.source_of(mod) != rel:
            continue
        found, _ = decls(f)
        for kind, full in found:
            if kind in PROVED:
                out[mod].add(full)
    return out


def _read_baseline():
    p = config.REPO / config.OPEN_PROP_BRIDGES_BASELINE
    if not p.is_file():
        return None
    out = {}
    for line in p.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        mod, cnt = line.split("\t", 1)
        out[mod.strip()] = int(cnt.strip())
    return out


def _run_bridges(check=False, write=False):
    pub = _public_bridge_theorems()
    p = subprocess.Popen(
        ["lake", "env", "lean", "--run", "../tools/hypotheses/SatBridges.lean"],
        cwd=str(config.REPO / config.CORE_DIR),
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    sat_by_mod = collections.defaultdict(set)
    open_by_mod = collections.defaultdict(set)
    unsat = []
    lines = []
    for line in p.stdout:
        lines.append(line)
        if line.startswith("sat-thm "):
            _, mod, thm = line.strip().split(" ", 2)
            if thm in pub.get(mod, ()):
                sat_by_mod[mod].add(thm)
        elif line.startswith("open-prop "):
            _, mod, thm = line.strip().split(" ", 2)
            if thm in pub.get(mod, ()):
                open_by_mod[mod].add(thm)
        elif line.startswith("unsat "):
            _, mod, thm = line.strip().split(" ", 2)
            unsat.append((mod, thm))
            sys.stdout.write(line)
        elif line.startswith("sat-bridges:"):
            sys.stdout.write(line)
    rc = p.wait()
    if rc != 0:
        sys.stdout.write("".join(lines[-30:]))
        return rc

    out = "".join(lines)
    m = SUMMARY.search(out)
    if not m:
        print("sat --bridges: FAILED (no summary line produced)")
        return 2
    impossible = int(m.group(2))
    if impossible > 0 or unsat:
        print(f"sat --bridges: FAILED ({max(impossible, len(unsat))} theorem(s) have impossible hypotheses)")
        return 2

    if write:
        bp = config.REPO / config.OPEN_PROP_BRIDGES_BASELINE
        bp.parent.mkdir(parents=True, exist_ok=True)
        rows = "".join(
            f"{mod}\t{len(thms)}\n"
            for mod, thms in sorted(open_by_mod.items())
            if len(thms) > 0
        )
        bp.write_text(
            "# Written by `python3 -m tools.obelisk sat --bridges --write`. Shrinking baseline: do not raise counts\n"
            "# without adding a kernel-checked `sat` witness/attainment theorem in the same Bridges module.\n"
            "# <Bridges module><tab><public open-prop theorem count>\n" + rows,
            encoding="utf-8",
        )
        total_open = sum(len(v) for v in open_by_mod.values())
        print(f"sat --bridges: wrote {config.OPEN_PROP_BRIDGES_BASELINE} "
              f"({len(open_by_mod)} Bridges modules, {total_open} public open-prop theorems)")
        return 0

    if not check:
        return 0

    base = _read_baseline()
    if base is None:
        print(f"sat --bridges: missing {config.OPEN_PROP_BRIDGES_BASELINE}; "
              f"run `python3 -m tools.obelisk sat --bridges --write`")
        return 2

    bad = []
    for mod, thms in sorted(open_by_mod.items()):
        allowed = base.get(mod, 0)
        if len(thms) <= allowed:
            continue
        witnesses = [t for t in sorted(sat_by_mod.get(mod, ())) if WITNESS_NAME_RE.search(t)]
        if not witnesses:
            sample = ", ".join(sorted(thms)[:4])
            bad.append(
                f"{mod}: {len(thms)} open-prop theorem(s) (baseline {allowed}: {sample}) "
                f"with no kernel-checked `sat` witness/attainment theorem in `{mod}`"
            )

    if bad:
        for b in bad:
            print("  VIOLATION", b)
        print(f"sat --bridges: FAILED ({len(bad)} Bridges module(s) lack inhabited witnesses)")
        return 2

    total_open = sum(len(v) for v in open_by_mod.values())
    print(f"sat --bridges: CLEAN (0 impossible, {total_open} baseline-ratcheted open-prop public Bridges theorems)")
    return 0


_THM_RE = re.compile(r"(?:^|\n)\s*(?:@\[[^\]]*\]\s*)*(?:protected\s+)?theorem\s+([A-Za-z0-9_']+)(.*?):=", re.S)
_STATIC_WITNESS_RE = re.compile(r"(?:witness|exists|attains|nonempty|realizes|value_at|ground)", re.I)
_VACUOUS_RE = re.compile(r"\b(?:vacuous|empty|CHSHDefect)\b", re.I)
_RAT_INT_RE = re.compile(r"\b(?:Rat|Int|ℚ|ℤ)\b")
_EXAMPLE_RE = re.compile(r"(?:^|\n)\s*example\b")


def _split_signature(sig):
    depth = 0
    for i, ch in enumerate(sig):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            return sig[:i], sig[i + 1:]
    return None


def _top_level_paren_groups(s):
    groups = []
    depth = 0
    start = -1
    for i, ch in enumerate(s):
        if ch == "(":
            if depth == 0:
                start = i
            depth += 1
        elif ch == ")":
            if depth > 0:
                depth -= 1
                if depth == 0 and start >= 0:
                    groups.append(s[start + 1:i])
                    start = -1
    return groups


def _run_bridges_witness(repo=None):
    """Advisory static scan of Bridges/*.lean for Rat/Int constraint hypotheses without witnesses."""
    repo = config.REPO if repo is None else repo
    bridges_dir = repo / config.CORE_DIR / config.LAYERED_LIB / "Bridges"
    files = sorted(bridges_dir.rglob("*.lean")) if bridges_dir.is_dir() else []
    covered, unverified = [], []
    for f in files:
        raw = f.read_text(encoding="utf-8")
        cleaned = strip(raw)
        thms = []
        for name, sig in _THM_RE.findall(cleaned):
            parts = _split_signature(sig)
            if not parts or not _RAT_INT_RE.search(parts[0]):
                continue
            for grp in _top_level_paren_groups(parts[0]):
                if ":" in grp:
                    _, prop = grp.split(":", 1)
                    if re.search(r"[=<>≤≥]", prop) and re.search(r"[*^]", prop):
                        thms.append(name)
                        break
        if not thms:
            continue
        mod = config.module_of(f.relative_to(repo).as_posix())
        has_wit = bool(_EXAMPLE_RE.search(cleaned)) or any(
            _STATIC_WITNESS_RE.search(n) or (
                (p := _split_signature(s)) is not None and not p[0].strip()
                and re.search(r"[=<>≤≥]", p[1]) and re.search(r"\d", p[1])
            )
            for n, s in _THM_RE.findall(cleaned)
        )
        has_vac = bool(_VACUOUS_RE.search(raw))
        if has_wit or has_vac:
            reasons = [r for ok, r in ((has_wit, "witness/ground"), (has_vac, "vacuous/empty")) if ok]
            covered.append((mod, thms, "+".join(reasons)))
        else:
            unverified.append((mod, thms))
    print(f"bridges-witness (advisory): scanned {len(files)} Bridges modules; "
          f"{len(covered) + len(unverified)} with Rat/Int constraint hypotheses "
          f"({len(covered)} covered, {len(unverified)} unverified)")
    for mod, thms, reason in covered:
        print(f"  COVERED {mod} [{reason}]: {', '.join(thms)}")
    for mod, thms in unverified:
        print(f"  UNVERIFIED {mod}: {', '.join(thms)}")
    return 0


def run(args=()):
    if "--bridges-witness" in args:
        return _run_bridges_witness()
    if "--bridges" in args:
        return _run_bridges(check="--check" in args, write="--write" in args)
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
