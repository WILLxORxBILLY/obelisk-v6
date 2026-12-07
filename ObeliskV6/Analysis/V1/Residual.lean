import ObeliskV6.Analysis.V1.Geometry
import ObeliskV6.Analysis.V1.StateLaw

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Residual.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Residual space and the cylinder candidate (G08, G11, G25)

Residual space = state space minus the cone; residual volume = vol(state space) − vol(cone)
(Will, G08: [the owner's words; kept in the source repository]).
The drawing rule for the state space stays open (§12): results hold for any state space meeting
A5, A7 and A8.

Status: approved encoding, not ratified. Will approved the formal encoding in five items (S52,
2026-10-11/12, [the owner's words; kept in the source repository]); the original header said
[the owner's words; kept in the source repository]; tracker #107) changed only
this status paragraph. The original is kept byte-for-byte at
`history/2026-10-29-canonicle-originals/Obelisk/Residual.lean`.
-/

namespace ObeliskV1

open MeasureTheory Real

noncomputable section

/-- What any state space must satisfy (A5, A7, A8). The drawing rule is not selected (§12). -/
structure StateSpace where
  carrier : Set Point
  measurable : MeasurableSet carrier
  cone_subset : cone ⊆ carrier
  slab : ∀ p ∈ carrier, 0 ≤ p.2 ∧ p.2 ≤ 1
  finite : volume carrier ≠ ⊤

namespace StateSpace

variable (S : StateSpace)

/-- The residual space (S26; G08). -/
def residual : Set Point := S.carrier \ cone

/-- The residual volume as a real number (S26; G08). -/
def residualVolume : ℝ := (volume S.carrier).toReal - π / 3

/-- **T9.** The residual volume is the volume of the residual space, and it is never negative
(G08, G25). Whether it can be zero is left open: no rule either way. -/
theorem residualVolume_eq : S.residualVolume = (volume S.residual).toReal ∧ 0 ≤ S.residualVolume := by
  have hc : volume cone ≠ ⊤ := by rw [volume_cone]; exact ENNReal.ofReal_ne_top
  have hdiff : volume S.residual = volume S.carrier - volume cone :=
    measure_sdiff S.cone_subset cone_isClosed.measurableSet.nullMeasurableSet hc
  have hle : volume cone ≤ volume S.carrier := measure_mono S.cone_subset
  have hcone : (volume cone).toReal = π / 3 := by
    rw [volume_cone, ENNReal.toReal_ofReal (by positivity)]
  have key : (volume S.residual).toReal = (volume S.carrier).toReal - π / 3 := by
    rw [hdiff, ENNReal.toReal_sub_of_le hle S.finite, hcone]
  refine ⟨by rw [key]; rfl, ?_⟩
  rw [residualVolume, ← key]; exact ENNReal.toReal_nonneg

/-- Inside Will's cylinder the residual volume is at most the room, 2π/3. [Note 2026-11-11 (agent-written, review of TC-037 #135): [the owner's words; kept in the source repository] here is the cylinder of W-088 (superseded by W-092).] -/
theorem residualVolume_le_room (h : S.carrier ⊆ cylinder) : S.residualVolume ≤ 2 * π / 3 := by
  have hmono : volume S.carrier ≤ volume cylinder := measure_mono h
  have hcyl : (volume cylinder).toReal = π := by
    rw [volume_cylinder, ENNReal.toReal_ofReal Real.pi_pos.le]
  have := ENNReal.toReal_mono (by rw [volume_cylinder]; exact ENNReal.ofReal_ne_top) hmono
  unfold residualVolume; rw [hcyl] at this; linarith

end StateSpace

/-! ## Will's cylinder as a candidate normalization (G11): not theory

Note 2026-11-11 (agent-written, review of TC-037 #135): [the owner's words; kept in the source repository] here
is the cylinder of W-088 (superseded by W-092). -/

/-- The candidate: change in gap divided by the room. -/
def cylinderNorm (x : ℝ) : ℝ := x / (2 * π / 3)

/-- **T10d.** On the changes possible inside the cylinder, the candidate gives 0 at no change,
is strictly increasing, and stays in `[−1,1]`. Outside that range it is not bounded, which is
why the cylinder is a chosen cutoff (Will) and a candidate, not theory. -/
theorem cylinderNorm_props :
    cylinderNorm 0 = 0 ∧ StrictMono cylinderNorm ∧
    ∀ x, |x| ≤ 2 * π / 3 → -1 ≤ cylinderNorm x ∧ cylinderNorm x ≤ 1 := by
  have hroom : 0 < 2 * π / 3 := by positivity
  refine ⟨by simp [cylinderNorm], fun a b h => div_lt_div_of_pos_right h hroom, ?_⟩
  intro x hx
  rw [abs_le] at hx
  unfold cylinderNorm
  constructor
  · rw [le_div_iff₀ hroom]; linarith
  · rw [div_le_iff₀ hroom]; linarith

/-- Gaps of two state spaces inside the cylinder differ by at most the room, so the candidate
applies to every change between them. -/
theorem change_within_room (S₀ S₁ : StateSpace) (h₀ : S₀.carrier ⊆ cylinder)
    (h₁ : S₁.carrier ⊆ cylinder) : |S₀.residualVolume - S₁.residualVolume| ≤ 2 * π / 3 := by
  have a₀ := (S₀.residualVolume_eq).2
  have a₁ := (S₁.residualVolume_eq).2
  have b₀ := S₀.residualVolume_le_room h₀
  have b₁ := S₁.residualVolume_le_room h₁
  rw [abs_le]; constructor <;> linarith

end

end ObeliskV1
