"""Check that each Lake package has its toolchain file and the option block config expects."""
from . import config, tomlsub


def check():
    bad = []
    for pkg in config.PACKAGES:
        folder = config.REPO / pkg["dir"]
        tc = folder / "lean-toolchain"
        if not tc.is_file() or not tc.read_text().strip():
            bad.append(f"{tc.relative_to(config.REPO)}: missing or empty")
        lf = folder / "lakefile.toml"
        if not lf.is_file():
            bad.append(f"{lf.relative_to(config.REPO)}: missing")
            continue
        try:
            got = tomlsub.load(lf).get("leanOptions")
        except ValueError as e:
            bad.append(f"{lf.relative_to(config.REPO)}: {e}")
            continue
        if got != pkg["leanOptions"]:
            bad.append(f"{lf.relative_to(config.REPO)}: [leanOptions] is {got}, "
                       f"config expects {pkg['leanOptions']}")
    toolchains = {(config.REPO / p["dir"] / "lean-toolchain").read_text().strip()
                  for p in config.PACKAGES if (config.REPO / p["dir"] / "lean-toolchain").is_file()}
    if len(toolchains) > 1:
        bad.append(f"the packages do not share one toolchain: {sorted(toolchains)}")
    for b in bad:
        print("  VIOLATION", b)
    print(f"packages: {len(config.PACKAGES)} package(s); toolchain "
          f"{', '.join(sorted(toolchains)) or 'none'}; " + ("CLEAN" if not bad else "FAILED"))
    return 0 if not bad else 2
