"""Find certificate records (`cert.toml`). Only the search is built in this stage.

TODO: read each cert.toml, run the runner it names and compare the output with the record. Until
there are such files, `engine/arena/check_certs.py` stays in the full gate.
"""
import subprocess

from . import config


def discover():
    out = subprocess.run(["git", "ls-files", "--cached", "--others", "--exclude-standard",
                          "*cert.toml"], cwd=str(config.REPO), capture_output=True, text=True).stdout
    return sorted(p for p in out.splitlines() if p.split("/")[-1] == "cert.toml")


def run(args):
    found = discover()
    for p in found:
        print(f"  {p}")
    print(f"certs: {len(found)} cert.toml file(s); checking them is not built yet "
          "(engine/arena/check_certs.py is the gate)")
    return 0
