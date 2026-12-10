"""Check the Lake packages: each has its toolchain file and the option block config expects, the
toolchain files are identical, a package pins the dependencies it shares with another at the
same revisions (so the archive's Mathlib is the root's Mathlib), and the core package requires
nothing (no `[[require]]` in its lakefile.toml, no package in its lake-manifest.json)."""
import json

from . import config, tomlsub


def manifest_revs(folder):
    """{package name: revision} from a lake-manifest.json; None if the file is missing."""
    f = folder / "lake-manifest.json"
    if not f.is_file():
        return None
    return {p["name"]: p.get("rev") for p in json.loads(f.read_text()).get("packages", [])}


def check():
    bad = []
    shown = lambda p: str(p.relative_to(config.REPO))
    for pkg in config.PACKAGES:
        folder = config.REPO / pkg["dir"]
        tc = folder / "lean-toolchain"
        if not tc.is_file() or not tc.read_text().strip():
            bad.append(f"{shown(tc)}: missing or empty")
        lf = folder / "lakefile.toml"
        if not lf.is_file():
            bad.append(f"{shown(lf)}: missing")
            continue
        try:
            toml = tomlsub.load(lf)
        except ValueError as e:
            bad.append(f"{shown(lf)}: {e}")
            continue
        got = toml.get("leanOptions")
        if got != pkg["leanOptions"]:
            bad.append(f"{shown(lf)}: [leanOptions] is {got}, config expects {pkg['leanOptions']}")
        if pkg.get("no_require"):
            for req in toml.get("require", []):
                bad.append(f"{shown(lf)}: requires `{req.get('name')}`; this package requires "
                           f"nothing, so that it builds with Lean core alone")
            listed = manifest_revs(folder)
            if listed is None:
                bad.append(f"{shown(folder / 'lake-manifest.json')}: missing (it is committed, "
                           f"with an empty list of packages)")
            for name in sorted(listed or {}):
                bad.append(f"{shown(folder / 'lake-manifest.json')}: lists the package `{name}`; "
                           f"this package requires nothing")
        other = pkg.get("same_revs_as")
        if other is None:
            continue
        mine, theirs = manifest_revs(folder), manifest_revs(config.REPO / other)
        if mine is None or theirs is None:
            bad.append(f"{pkg['dir']}: lake-manifest.json is missing here or in `{other}`")
            continue
        for name in sorted(mine):
            if name not in theirs:
                bad.append(f"{shown(folder / 'lake-manifest.json')}: `{name}` is not a "
                           f"dependency of the package in `{other}`")
            elif mine[name] != theirs[name]:
                bad.append(f"{shown(folder / 'lake-manifest.json')}: `{name}` is at {mine[name]}, "
                           f"and at {theirs[name]} in `{other}`")
        for req in toml.get("require", []):
            name, rev = req.get("name"), req.get("rev")
            if rev != theirs.get(name):
                bad.append(f"{shown(lf)}: requires `{name}` at {rev}; `{other}` pins "
                           f"{theirs.get(name)}")
    files = [config.REPO / p["dir"] / "lean-toolchain" for p in config.PACKAGES]
    toolchains = {f.read_bytes() for f in files if f.is_file()}
    if len(toolchains) > 1:
        bad.append("the lean-toolchain files of the packages are not identical: "
                   + ", ".join(shown(f) for f in files))
    for b in bad:
        print("  VIOLATION", b)
    names = ", ".join(sorted(t.decode().strip() for t in toolchains)) or "none"
    print(f"packages: {len(config.PACKAGES)} package(s); toolchain {names}; "
          + ("CLEAN" if not bad else "FAILED"))
    return 0 if not bad else 2
