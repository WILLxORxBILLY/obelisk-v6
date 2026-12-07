# Lean results that need Mathlib

This is a second Lean library beside the canon library in `math/lean/`. The canon library uses
no outside library and stays that way. Results that need the real numbers, matrices, measures
or sums go here, stated on the canon library's own definitions.

Nothing here is canon. Each file says in its header where its statements come from, what it
proves and what it does not cover.

## Layout

- `lakefile.toml` builds two libraries: `Obelisk`, read from `../lean` unchanged, and
  `ObeliskMathlib`, the files in this folder.
- `ObeliskMathlib/Bridge.lean` checks that the canon theorems can be read at the real numbers.
- One file per subject under `ObeliskMathlib/`, each in its own namespace
  `ObeliskMathlib.<Name>`.

## Build

Lean 4.34.0 and Mathlib v4.34.0, pinned in `lake-manifest.json`.

```sh
cd math/lean-mathlib
lake build
```

`.lake/` is not committed. On this machine it was filled by copying the already-built Mathlib
from the old repository's Lean project, so no download was needed. On a fresh clone `lake build`
fetches Mathlib and its build cache, which is a download of several gigabytes.

## Rules for a file here

1. Meaning comes from `canon/*.md` and from the canon library's definitions (`Pt`, `D`, `IsCell`,
   the two setpoints, `departure`, `swap`, `contract`, the pair coordinates, `Bloch`,
   `Represents`). Reuse those definitions; do not redefine them.
2. No law of change. The model does not say how a system moves. Leave out anything that depends
   on a chosen rule of change in time: stores, replies, switches, flows, runs, rates, steps. A
   statement that holds for an arbitrary given map, read as "any system under test", may stay if
   its docstring says so.
3. No ended pictures: no cylinder as an object, no content, no placement, no cells that turn or
   move, no local/global or input/output labels for directions.
4. No `sorry`, no `admit`, no `axiom`. Only `propext`, `Classical.choice` and `Quot.sound` may be
   used.
5. The header lists what is proved, what is not covered, and how the objects are represented,
   in plain words. A docstring claims only what its statement says.
