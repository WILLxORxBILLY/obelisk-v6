import ArchiveGuardrails.V1
import ArchiveGuardrails.V3

/-!
# ArchiveGuardrails: the list of results the archive stands behind

`lake build` in `archive/` fails if anything registered here changes. Each entry is checked by
`#guard_msgs`, which compares Lean's exact output: `#print` of a definition, `#print axioms` of a
theorem, `#check` of a theorem. Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.

The entries were split out of the live `Guardrails/Analysis.lean` when the archive became its own
package; their text is unchanged. `ArchiveGuardrails/V1.lean` imports only `ObeliskArchive.V1`
modules and `ArchiveGuardrails/V3.lean` only `ObeliskArchive.V3` modules. Every module of the
archive is imported by one of the two (`scripts/layers.py` checks that).
-/
