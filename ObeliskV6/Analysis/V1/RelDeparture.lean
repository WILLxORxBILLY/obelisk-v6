import ObeliskV6.Analysis.V1.Lipschitz

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/RelDeparture.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Interior share depends only on relative departure

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* `iotaE_eq_zero_of_departure_zero` and `interior_share_relDep`. *Do not
rest on it:* `segA_eq_aOf`, `relDeparture_pos` and `toPoint_in_cone_of_departure_zero`.

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

For an expression (a `Place`) at height `h < 1` with departure `d ≥ 0`, in any direction,
its interior share equals `F (d / (1 - h))`, where `F` is the canonical height-`0` share
(`Obelisk.Interior.F`, defined in `Obelisk.Lipschitz`).

- The `d > 0` case reduces to `interior_share_single` plus the algebra
  `segA h d = aOf (d / (1 - h))`.
- The `d = 0` case is the new content: a zero-departure expression sits on the cone, so
  `exprInterior` is the whole cone (self-duality, `exprInterior_eq_cone_of_subset`) and the
  carved region is empty; `F 0 = 0` closes it.

No existing file is edited.
-/

namespace ObeliskV1.Interior

open MeasureTheory Real ObeliskV1

open scoped Pointwise Topology

noncomputable section

/-! ## 1. The reduced parameter as a function of relative departure -/

/-- `segA h d = aOf (d / (1 - h))`: the reduced parameter only depends on relative departure. -/
lemma segA_eq_aOf (h d : ℝ) (hh : h < 1) : segA h d = aOf (d / (1 - h)) := by
  unfold segA aOf
  have hne : 1 - h ≠ 0 := (sub_pos.mpr hh).ne'
  have hdenom : ((1 - h) + d) / (1 - h) = 1 + d / (1 - h) := by
    rw [add_div, div_self hne]
  rw [← hdenom]
  rw [one_div, inv_div]

/-- Relative departure is positive when departure is positive and height is below 1. -/
lemma relDeparture_pos (p : Place) (hh : p.height < 1) (hd : 0 < p.departure) :
    0 < p.departure / (1 - p.height) :=
  div_pos hd (sub_pos.mpr hh)

/-! ## 2. Zero departure: the expression sits on the cone and carves nothing -/

/-- A zero-departure expression is exactly on the cone surface. -/
lemma toPoint_in_cone_of_departure_zero (p : Place) (hd0 : p.departure = 0) : toPoint p ∈ cone := by
  unfold cone toPoint
  unfold Place.departure coneRadius at hd0
  refine ⟨p.height_mem.1, p.height_mem.2, ?_⟩
  have haxis : p.axisDist = 1 - p.height := by linarith
  have hnorm : ‖p.axisDist • dirVec p.direction‖ = 1 - p.height := by
    rw [haxis]
    rw [norm_smul, norm_dirVec, mul_one]
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.height_mem.2)]
  exact le_of_eq hnorm

/-- A zero-departure expression carves nothing: its interior share is `0`. -/
lemma iotaE_eq_zero_of_departure_zero (p : Place) (hd0 : p.departure = 0) : iotaE {toPoint p} = 0 := by
  unfold iotaE irv
  have hsubset : ({toPoint p} : Set Point) ⊆ cone := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact toPoint_in_cone_of_departure_zero p hd0
  rw [exprInterior_eq_cone_of_subset hsubset]
  have hdiff : cone \ cone = (∅ : Set Point) := by
    ext x; simp
  rw [hdiff, measure_empty]
  norm_num

/-! ## 3. The main theorem -/

/-- **Milestone 1.** For an expression at height `h < 1` with departure `d ≥ 0` in any
direction, its interior share equals `F (d / (1 - h))`, the canonical height-`0` share at
relative departure `d / (1 - h)`. -/
theorem interior_share_relDep (p : Place) (hp : p.Outside) (hh : p.height < 1) (hd : 0 ≤ p.departure) :
    iotaE {toPoint p} = F (p.departure / (1 - p.height)) := by
  by_cases hpos : 0 < p.departure
  · -- d > 0: reduce to `interior_share_single` and the `segA`/`aOf` algebra
    have hmain := interior_share_single p hp hh hpos
    have hρ : 0 < p.departure / (1 - p.height) := relDeparture_pos p hh hpos
    rw [hmain]
    rw [segA_eq_aOf p.height p.departure hh]
    rw [F_eq_G (p.departure / (1 - p.height)) hρ]
    unfold G g
    rfl
  · -- d = 0: the new case
    have hd0 : p.departure = 0 := le_antisymm (not_lt.mp hpos) hd
    rw [iotaE_eq_zero_of_departure_zero p hd0]
    rw [hd0]
    have hdiv : (0 : ℝ) / (1 - p.height) = 0 := zero_div _
    rw [hdiv, F_zero]

end

end ObeliskV1.Interior
