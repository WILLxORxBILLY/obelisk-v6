"""Keep a list of the tracked paths that documents and scripts name, and check it.

  python3 -m tools.obelisk paths --write    write the baseline
  python3 -m tools.obelisk paths --check    fail if a listed reference no longer resolves

A reference is a word in a tracked text file (.md, .py, .sh, .yml, .toml, .lean, .tex) that is
the path of a tracked file or folder. The baseline holds one line per reference:
`<file that names it><tab><path named>`. The check fails when a file still names a path from the
baseline and that path is no longer tracked: that is what a move without its follow-up edits
looks like. References added since the baseline was written are counted and do not fail.
Generated files (WALL.md, archive/PROVED-archive.md) and the baseline itself are not read.
"""
import re, subprocess

from . import config

SUFFIXES = (".md", ".py", ".sh", ".yml", ".yaml", ".toml", ".lean", ".tex")
SKIP = {"WALL.md", config.ARCHIVE_WALL, config.PATHS_BASELINE, "lake-manifest.json",
        f"{config.CORE_DIR}/lake-manifest.json", f"{config.ARCHIVE_DIR}/lake-manifest.json"}
WORD = re.compile(r"[A-Za-z0-9_.][A-Za-z0-9_./-]*")


def tracked():
    out = subprocess.run(["git", "ls-files", "--cached", "--others", "--exclude-standard"],
                         cwd=str(config.REPO), capture_output=True, text=True, check=True).stdout
    return sorted(p for p in out.splitlines() if (config.REPO / p).is_file())


def targets(files):
    """Every tracked file and every folder that holds one."""
    known = set(files)
    for f in files:
        parts = f.split("/")
        for i in range(1, len(parts)):
            known.add("/".join(parts[:i]))
    return known


def words_of(path):
    try:
        text = (config.REPO / path).read_text(encoding="utf-8")
    except (UnicodeDecodeError, OSError):
        return set()
    out = set()
    for w in WORD.findall(text):
        w = w.rstrip("./")
        if w.startswith("./"):
            w = w[2:]
        # A bare name counts only when it has an extension; a single word like `engine` is too
        # common in prose to be read as a path.
        if "/" in w or "." in w:
            out.add(w)
    return out


def references():
    files = tracked()
    known = targets(files)
    refs = set()
    for f in files:
        if f in SKIP or not f.endswith(SUFFIXES):
            continue
        for w in words_of(f):
            if w in known and w != f:
                refs.add((f, w))
    return refs, known


def read_baseline():
    f = config.REPO / config.PATHS_BASELINE
    if not f.is_file():
        return None
    return {tuple(l.split("\t")) for l in f.read_text().splitlines() if l and not l.startswith("#")}


def write():
    refs, _ = references()
    head = ("# Written by `python3 -m tools.obelisk paths --write`. Do not edit.\n"
            "# <file that names it><tab><tracked path named>\n")
    (config.REPO / config.PATHS_BASELINE).write_text(
        head + "".join(f"{a}\t{b}\n" for a, b in sorted(refs)))
    print(f"paths: wrote {config.PATHS_BASELINE} ({len(refs)} references)")
    return 0


def check():
    base = read_baseline()
    if base is None:
        print(f"paths: no baseline at {config.PATHS_BASELINE}; run paths --write")
        return 2
    refs, known = references()
    broken = []
    for src, target in sorted(base - refs):
        if target in known or not (config.REPO / src).is_file():
            continue  # the file no longer names it, or the file itself is gone
        if target in words_of(src):
            broken.append((src, target))
    for src, target in broken:
        print(f"  VIOLATION {src}: names `{target}`, which is no longer a tracked path")
    print(f"paths: {len(refs)} references read, {len(refs - base)} not in the baseline, "
          f"{len(broken)} broken")
    print("paths: CLEAN" if not broken else "paths: FAILED")
    return 0 if not broken else 2


def run(args):
    return write() if "--write" in args else check()
