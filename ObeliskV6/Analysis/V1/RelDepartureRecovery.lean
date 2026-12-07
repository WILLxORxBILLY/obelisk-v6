import ObeliskV6.Analysis.V1.RelDeparture

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/RelDepartureRecovery.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Recoverability of single-expression relative departure

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* all four results (`strictMonoOn_F`, `injOn_F`,
`relDeparture_eq_of_interior_share_eq`, `departure_eq_of_height_eq_of_interior_share_eq`), which are
stated with `F` or `iotaE`. *Do not rest on it:* none.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Reuse the existing analytic formula, derivative, continuity, and single-expression
relative-departure theorem. No configuration or cone-geometry uniqueness is asserted.
-/

namespace ObeliskV1.Interior

open Real ObeliskV1

noncomputable section

/-- The single-expression interior share is strictly increasing on nonnegative relative
 departures, including the zero endpoint. -/
theorem strictMonoOn_F : StrictMonoOn F (Set.Ici (0 : ℝ)) := by
  have hG : StrictMonoOn G (Set.Ici (0 : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) continuousOn_G
    intro ρ hρ
    have hpos : 0 < ρ := by
      simpa only [interior_Ici, Set.mem_Ioi] using hρ
    have ha0 := aOf_pos ρ hpos.le
    have ha1 := aOf_lt_one ρ hpos
    have hsq : aOf ρ ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_of_pos ha0]
      exact ha1
    have hsqrt : 0 < Real.sqrt (1 - aOf ρ ^ 2) :=
      Real.sqrt_pos.2 (sub_pos.mpr hsq)
    rw [deriv_G ρ hpos]
    positivity
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  rw [F_eq_G' ρ₁ hρ₁, F_eq_G' ρ₂ hρ₂]
  exact hG hρ₁ hρ₂ hlt

/-- The single-expression interior share is injective on nonnegative relative departures. -/
theorem injOn_F : Set.InjOn F (Set.Ici (0 : ℝ)) :=
  strictMonoOn_F.injOn

/-- Equal single-expression interior shares recover equal relative departures, without
requiring equal heights or directions. Zero departure is included. -/
theorem relDeparture_eq_of_interior_share_eq
    (p q : Place) (hp : p.Outside) (hq : q.Outside)
    (hph : p.height < 1) (hqh : q.height < 1)
    (hpd : 0 ≤ p.departure) (hqd : 0 ≤ q.departure)
    (hshare : iotaE {toPoint p} = iotaE {toPoint q}) :
    p.departure / (1 - p.height) = q.departure / (1 - q.height) := by
  apply injOn_F (div_nonneg hpd (sub_pos.mpr hph).le)
    (div_nonneg hqd (sub_pos.mpr hqh).le)
  rw [← interior_share_relDep p hp hph hpd, ← interior_share_relDep q hq hqh hqd]
  exact hshare

/-- At equal heights below one, equal single-expression interior shares recover equal
 departures. No configuration uniqueness is claimed. -/
theorem departure_eq_of_height_eq_of_interior_share_eq
    (p q : Place) (hp : p.Outside) (hq : q.Outside)
    (hph : p.height < 1) (hqh : q.height < 1)
    (hpd : 0 ≤ p.departure) (hqd : 0 ≤ q.departure)
    (hheight : p.height = q.height)
    (hshare : iotaE {toPoint p} = iotaE {toPoint q}) :
    p.departure = q.departure := by
  have hrel := relDeparture_eq_of_interior_share_eq p q hp hq hph hqh hpd hqd hshare
  rw [hheight] at hrel
  exact (div_left_inj' (sub_pos.mpr hqh).ne').mp hrel

end

end ObeliskV1.Interior
