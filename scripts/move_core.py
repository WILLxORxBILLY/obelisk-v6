#!/usr/bin/env python3
"""Move the Lean-core-only part of the repository into the core package, `core/`.

  python3 scripts/move_core.py                 do it
  python3 scripts/move_core.py --dry-run       say what it would do and write nothing
  python3 scripts/move_core.py --docs <file>   only step 6, on the documents named

The core package (`core/lakefile.toml`: package `obelisk`, no `require`) holds what needs no
Mathlib, so another repository can depend on it alone. This script puts the files there. It
reads what to move from the tree in front of it, so it can be run on any later state of `main`:
the rule is `config.moved_path` (`Obelisk.lean`, everything under `Obelisk/`, every core-only
layer of `ObeliskV6/` as `config.LAYERS` declares them, and the guard files of those under
`Guardrails/`), applied to every file git knows or sees.

What it does, in order:
  1. checks that the locked file has the bytes `scripts/primitives.sha256` records, wherever it is;
  2. copies `lean-toolchain` to `core/lean-toolchain` (same bytes);
  3. moves each file with `git mv`, bytes unchanged: no module name, import line or guard entry
     changes, because `core/` is the source folder of a package and not part of a module name;
  4. adds to `core/Obelisk.lean` the import line of every core-only layer module, so that
     `import Obelisk` gives the whole core package, and to each root file any import it lacks;
  5. writes the import block and the rules text of `Guardrails.lean` again;
  6. in the documents (every tracked `.md` file, and the `.py` files under `engine/` and
     `research/`, whose docstrings name Lean files), puts `core/` in front of each path that
     moved: a word such as `Obelisk/Pairs.lean` or `ObeliskV6/Forms/`, when the file or folder is
     now under `core/` and no longer at the root. Left alone: generated files, and `AGENTS.md`,
     `README.md` and `OPEN.md` (the first two need the owner's approval; the third is edited by
     every session, so it is done on its own, with `--docs OPEN.md`, when nobody holds an edit);
  7. writes `WALL.md`, `archive/PROVED-archive.md` and the baseline of path references again;
  8. checks the locked file's bytes again, at `core/Obelisk/Primitives.lean`.

Run twice, the second run changes nothing. The same moves for a branch that was cut before the
core package: `python3 -m tools.obelisk port` (steps 3 to 5, the same code; `Guardrails.lean`
keeps its text there). After it: the full
check (`bash scripts/check.sh`).
"""
import hashlib, pathlib, re, subprocess, sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))
from tools.obelisk import config, guardgen, port

LAYERS_NOTE = ("-- The core-only layers of ObeliskV6: with them, `import Obelisk` gives the whole "
               "core package.\n")


WORD = re.compile(r"[A-Za-z0-9_.][A-Za-z0-9_./-]*")
DOCS_LEFT_ALONE = {"AGENTS.md", "README.md", "OPEN.md", "WALL.md", config.ARCHIVE_WALL}


def with_core(text):
    """`text` with `core/` put in front of each word that is the path of a file or folder now
    under `core/` and no longer at the root. A word already under `core/` is left as it is."""
    core = REPO / config.CORE_DIR

    def fix(m):
        word = m.group(0)
        stem = word.rstrip("./")
        if not stem or ("/" not in word and not stem.endswith(".lean")):
            return word
        if stem.startswith("./") or ".." in stem.split("/"):
            return word
        if (core / stem).exists() and not (REPO / stem).exists():
            return f"{config.CORE_DIR}/{word}"
        return word

    return WORD.sub(fix, text)


def default_docs():
    out = subprocess.run(["git", "ls-files"], cwd=str(REPO), capture_output=True, text=True).stdout
    return [f for f in out.splitlines()
            if (f.endswith(".md") or (f.endswith(".py") and f.split("/")[0] in ("engine", "research")))
            and f not in DOCS_LEFT_ALONE and (REPO / f).is_file()]


def rewrite_docs(files, dry=False):
    """Returns [(file, number of lines changed)]."""
    done = []
    for f in files:
        old = (REPO / f).read_text()
        new = with_core(old)
        if new != old:
            done.append((f, sum(1 for a, b in zip(old.split("\n"), new.split("\n")) if a != b)))
            if not dry:
                (REPO / f).write_text(new)
    return done


def locked_hash_ok():
    """(ok, message): the locked file, at its new place or its old one, against the recorded hash."""
    want = (REPO / config.LOCK_HASH_FILE).read_text().split()[0]
    new = REPO / config.LOCKED_FILE
    old = REPO / config.LOCKED_FILE[len(config.CORE_DIR) + 1:]
    f = new if new.is_file() else old
    if not f.is_file():
        return False, f"the locked file is at neither {new.relative_to(REPO)} nor {old.relative_to(REPO)}"
    have = hashlib.sha256(f.read_bytes()).hexdigest()
    shown = f.relative_to(REPO)
    return have == want, f"{shown}: sha256 {have}" + ("" if have == want else f", recorded {want}")


def main(argv):
    dry = "--dry-run" in argv
    would = "would be " if dry else ""
    if "--docs" in argv:
        files = [a for a in argv if not a.startswith("--")]
        for f, n in rewrite_docs(files, dry):
            print(f"  {f}: {n} line(s) {would}changed (`{config.CORE_DIR}/` put before paths that moved)")
        print(f"move_core: --docs: {len(files)} document(s) read")
        return 0
    core = REPO / config.CORE_DIR
    for needed in ("lakefile.toml", "lake-manifest.json"):
        if not (core / needed).is_file():
            print(f"move_core: STOPPED: {config.CORE_DIR}/{needed} is missing; it is committed with "
                  f"this script (rebase the branch that holds both onto origin/main first)")
            return 2
    ok, msg = locked_hash_ok()
    print(f"move_core: before: {msg}")
    if not ok:
        print("move_core: STOPPED: the locked file does not have its recorded bytes")
        return 2

    changed = []
    tc, core_tc = REPO / "lean-toolchain", core / "lean-toolchain"
    if not core_tc.is_file() or core_tc.read_bytes() != tc.read_bytes():
        changed.append(f"{config.CORE_DIR}/lean-toolchain {would}copied from lean-toolchain")
        if not dry:
            core_tc.write_bytes(tc.read_bytes())

    moved, dropped, clashes = port.move_files(REPO, dry)
    if clashes:
        for old, new in clashes:
            print(f"  STOPPED {old} and {new} both exist, with different bytes")
        print(f"move_core: {len(clashes)} clash(es); nothing moved")
        return 2
    lean = [m for m in moved if m[0].endswith(".lean")]
    guards = [m for m in lean if m[0].split("/")[0] == config.GUARD_LIB]
    for old, new in moved if len(moved) <= 12 else moved[:6]:
        print(f"  {would}moved {old} -> {new}")
    if len(moved) > 12:
        print(f"  ... and {len(moved) - 6} more")
    for old in dropped:
        print(f"  {would}removed {old} (the same bytes are at {config.moved_path(old)})")

    base_root = REPO / config.source_of(config.BASE_LIB)
    added = port.add_root_imports(REPO, dry)
    if not dry and base_root.is_file():
        # The note stands directly before the first import of a layer.
        text = base_root.read_text()
        note = LAYERS_NOTE.rstrip("\n")
        lines = [l for l in text.split("\n") if l != note]
        first = next((i for i, l in enumerate(lines) if l.startswith(f"import {config.LAYERED_LIB}.")), None)
        if first is not None:
            lines.insert(first, note)
        if "\n".join(lines) != text:
            base_root.write_text("\n".join(lines))
    by_root = {}
    for root, mod in added:
        by_root[root] = by_root.get(root, 0) + 1
    for root, n in sorted(by_root.items()):
        print(f"  {n} import line(s) {would}added to {root}")

    agg = False if dry else guardgen.write_aggregator(REPO, standard_text=True)
    if agg:
        print(f"  {config.GUARD_AGGREGATOR}: written again (imports from the guard files; the rules text)")

    docs = rewrite_docs(default_docs(), dry)
    for f, n in docs:
        print(f"  {f}: {n} line(s) {would}changed (`{config.CORE_DIR}/` put before paths that moved)")

    if not dry:
        for cmd in (["python3", "scripts/wall.py"],
                    ["python3", "-m", "tools.obelisk", "paths", "--write"]):
            r = subprocess.run(cmd, cwd=str(REPO), capture_output=True, text=True)
            last = (r.stdout.strip().splitlines() or [""])[-1]
            print(f"  $ {' '.join(cmd)}: {last}")
            if r.returncode != 0:
                print(r.stdout + r.stderr)
                print("move_core: STOPPED: the command above failed")
                return 2
        ok, msg = locked_hash_ok()
        print(f"move_core: after:  {msg}")
        if not ok or not (REPO / config.LOCKED_FILE).is_file():
            print("move_core: STOPPED: the locked file is not at its new place with its recorded bytes")
            return 2

    status = subprocess.run(["git", "status", "--porcelain"], cwd=str(REPO),
                            capture_output=True, text=True).stdout.splitlines()
    print(f"move_core: {len(moved)} file(s) {would}moved ({len(lean)} Lean files, {len(guards)} of "
          f"them guard files), {len(dropped)} duplicate(s) {would}removed, {len(added)} import "
          f"line(s) {would}added, {len(changed)} other file(s) {would}written")
    for c in changed:
        print(f"  {c}")
    if not (moved or dropped or added or changed or agg or docs):
        print("move_core: the tree is already in the layout; nothing moved"
              + ("" if dry or status else " and nothing changed"))
    print(f"move_core: {len(status)} path(s) differ from HEAD. Next: bash scripts/check.sh")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
