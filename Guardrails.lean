import Guardrails.Obelisk
import Guardrails.Sums
import Guardrails.Cocycles
import Guardrails.Forms
import Guardrails.Fusion
import Guardrails.Tables
import Guardrails.Cited
import Guardrails.Bridges
import Guardrails.Analysis
import Guardrails.Smoke

/-!
# Guardrails — the one list of results the root stands behind

`lake build` fails if anything registered here changes. Each entry is checked by `#guard_msgs`,
which compares Lean's exact output:

* `#print` of a definition: the definition itself. A theorem about `h` means nothing if `h` moves.
* `#print axioms` of a theorem: its axiom footprint. A new axiom or a `sorry` changes it.
* `#check` of a theorem: its statement, with binder and cast types shown.

Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`, and nothing else.

One file for each layer, `Guardrails/<Layer>.lean`. Each imports only its own layer, so Lean
prints a core-only layer with core notation, the same with or without Mathlib in the build.

Rules (`scripts/layers.py` checks them):
* nothing under `ObeliskV6/` imports `Guardrails`;
* `Guardrails/<Layer>.lean` imports only modules of `ObeliskV6.<Layer>`;
* every module under `ObeliskV6/` is imported by its layer's guard file.

`Guardrails/Smoke.lean` guards the dependency smoke test (`test/Smoke/`), which is not a result.
The guard entries of the archive are in its own package: `archive/ArchiveGuardrails/`.

To add a result: add its entries to the layer's file, with the output Lean prints, in the same
change that adds the result. Do not put `#print axioms` lists in the modules themselves.
-/
