import ObeliskV6.Analysis.V1.DiminishingReturns

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/FiniteSandwich.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Finite sandwich for the interior share

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* all three results (`iotaE_finset_le_sum`, `iotaE_finset_sandwich`,
`iotaE_finset_sandwich_nonempty`). *Do not rest on it:* none.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

For a finite set `S` of expression places, every singleton interior share is bounded above by the
joint share, and the joint share is bounded both by `1` and by the sum of the singleton shares.

`iotaE_finset_sandwich` includes the empty-set convention: its lower clause is vacuous when
`S = ∅`, while its upper clause specializes to `iotaE ∅ ≤ min 1 0` (with `iotaE_empty = 0`).
`iotaE_finset_sandwich_nonempty` states the requested largest-singleton form explicitly when
`S` is nonempty.

No drawing rule, empirical placement, dynamics, joint-angle relation, or formula specialization
is selected here.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1

noncomputable section

/-- The joint interior share of a finite set is at most the sum of its singleton shares. -/
theorem iotaE_finset_le_sum (S : Finset Point) :
    iotaE (↑S : Set Point) ≤ ∑ p ∈ S, iotaE {p} := by
  unfold iotaE
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold irv
  calc
    (volume (cone \ exprInterior (↑S : Set Point))).toReal ≤
        (∑ p ∈ S, volume (cone \ exprInterior {p})).toReal :=
      ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun p _ => carved_finite {p})
        (irv_le_sum S)
    _ = ∑ p ∈ S, (volume (cone \ exprInterior {p})).toReal :=
      ENNReal.toReal_sum fun p _ => carved_finite {p}

/-- **Finite sandwich, including the empty-set convention.** Every singleton share in `S` is at
most its joint share; that joint share is at most both `1` and the sum of the singleton shares. -/
theorem iotaE_finset_sandwich (S : Finset Point) :
    (∀ p ∈ S, iotaE {p} ≤ iotaE (↑S : Set Point)) ∧
      iotaE (↑S : Set Point) ≤ min 1 (∑ p ∈ S, iotaE {p}) := by
  constructor
  · intro p hp
    exact iotaE_mono (Set.singleton_subset_iff.mpr (by simpa using hp))
  · exact le_min (iotaE_mem _).2 (iotaE_finset_le_sum S)

/-- **Finite sandwich, nonempty largest-singleton form.** -/
theorem iotaE_finset_sandwich_nonempty (S : Finset Point) (hS : S.Nonempty) :
    S.sup' hS (fun p => iotaE {p}) ≤ iotaE (↑S : Set Point) ∧
      iotaE (↑S : Set Point) ≤ min 1 (∑ p ∈ S, iotaE {p}) := by
  constructor
  · exact (Finset.sup'_le_iff hS _).mpr (iotaE_finset_sandwich S).1
  · exact (iotaE_finset_sandwich S).2

end

end ObeliskV1.Interior
