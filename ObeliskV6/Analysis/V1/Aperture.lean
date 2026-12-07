import ObeliskV6.Analysis.V1.Lipschitz

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Aperture.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The aperture lemma and its rescaling consequence

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* `aperture_selfDual_iff` (self-duality under the pairing) and
`interior_share_aperture` (stated with `F`). *Do not rest on it:* `apertureA`, `apertureA_eq_aOf`
and `selfDual_cone_rescaled` (despite its name, a statement about the image of a round cone, with no
pairing in it).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

For the Euclidean pairing `pair y q = ⟨y.1, q.1⟩ + y.2 * q.2` on plane-times-height, consider the
circular cones `roundCone s = {q | ‖q.1‖ ≤ s * q.2}` (the *aperture* `s` is the radius-to-height
slope; the `u ≥ 0` side condition is automatic for `s > 0`).

- **Aperture lemma** (`aperture_selfDual_iff`): such a cone is self-dual for `pair` if and only
  if `s = 1`.
- **Radius rescaling** (`selfDual_cone_rescaled`): the image of `roundCone 1` under
  `(x, u) ↦ (lam • x, u)` is `roundCone lam` for `lam > 0`.
- **Formula identity** (`interior_share_aperture`): for `h < 1` and `d ≥ 0`, the
  circle-segment expression with parameter `apertureA lam h d` equals
  `F (d / (lam * (1 - h)))`. This does not compute a rescaled cone's measure or
  establish self-duality under a rescaled pairing. The theorem names are retained.

No existing file is edited.
-/

namespace ObeliskV1.Interior

open Real ObeliskV1

noncomputable section

/-! ## 1. The aperture lemma -/

/-- **Aperture lemma.** Among the circular cones `roundCone s = {q | ‖q.1‖ ≤ s * q.2}` (for
`s > 0` the `u ≥ 0` side condition holds automatically), the cone is self-dual for the Euclidean
pairing `pair` if and only if `s = 1`. -/
theorem aperture_selfDual_iff (s : ℝ) (hs : 0 < s) :
    dual (roundCone s) = roundCone s ↔ s = 1 := by
  constructor
  · intro h
    rw [dual_roundCone s hs] at h
    have m1 : (s • e0, (1 : ℝ)) ∈ roundCone s := by
      simp [roundCone, norm_smul, norm_e0, abs_of_pos hs]
    have m2 : ((1 / s) • e0, (1 : ℝ)) ∈ roundCone (1 / s) := by
      simp [roundCone, norm_smul, norm_e0, abs_of_pos hs]
    rw [← h] at m1
    rw [h] at m2
    simp only [roundCone, Set.mem_ofPred_eq, norm_smul, norm_e0, Real.norm_eq_abs, abs_of_pos hs,
      mul_one, abs_div, abs_one] at m1 m2
    have h1 : s ≤ 1 / s := m1
    have h2 : 1 / s ≤ s := m2
    have : s = 1 / s := le_antisymm h1 h2
    have hsq : s * s = 1 := by field_simp at this; nlinarith
    nlinarith
  · rintro rfl
    exact dual_roundCone_one

/-! ## 2. The rescaled reduced parameter -/

/-- The reduced parameter `a` of the aperture-`lam` cone at height `h` with departure `d`:
`a = lam(1-h) / (lam(1-h) + d)`. For `lam = 1` this is `segA h d`. -/
def apertureA (lam h d : ℝ) : ℝ := lam * (1 - h) / (lam * (1 - h) + d)

/-- The reduced parameter of the aperture-`lam` cone equals `aOf` of the relative departure
`d / (lam(1-h))`. -/
lemma apertureA_eq_aOf (lam h d : ℝ) (hlam : 0 < lam) (hh : h < 1) :
    apertureA lam h d = aOf (d / (lam * (1 - h))) := by
  unfold apertureA aOf
  have hne : lam * (1 - h) ≠ 0 := mul_ne_zero hlam.ne' (sub_pos.mpr hh).ne'
  have hdenom : (lam * (1 - h) + d) / (lam * (1 - h)) = 1 + d / (lam * (1 - h)) := by
    rw [add_div, div_self hne]
  rw [← hdenom]
  rw [one_div, inv_div]

/-! ## 3. The rescaling consequence -/

/-- The self-dual cone `roundCone 1`, under the radius rescaling `(x, u) ↦ (lam • x, u)`, is the
aperture-`lam` cone `roundCone lam`. This is an image equality, not a duality assertion
for the image under the original or a rescaled pairing. -/
lemma selfDual_cone_rescaled (lam : ℝ) (hlam : 0 < lam) :
    (fun q : Plane × ℝ => (lam • q.1, q.2)) '' roundCone 1 = roundCone lam := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp only [roundCone, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, one_mul] at hp ⊢
    exact mul_le_mul_of_nonneg_left hp hlam.le
  · intro hq
    refine ⟨(lam⁻¹ • q.1, q.2), ?_, by ext <;> simp [smul_smul, mul_inv_cancel₀ hlam.ne']⟩
    simp only [roundCone, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hlam.le), one_mul] at hq ⊢
    have hmul := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hlam.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hmul

/-- **Formula identity.** At `lam > 0`, `h < 1`, `d ≥ 0`, the circle-segment expression
with the rescaled parameter equals the same canonical share `F` at the rescaled argument.
No new cone, pairing or measure-valued interior is defined by this statement. -/
theorem interior_share_aperture (lam h d : ℝ) (hlam : 0 < lam) (hh : h < 1) (hd : 0 ≤ d) :
    (Real.arccos (apertureA lam h d) - apertureA lam h d * Real.sqrt (1 - apertureA lam h d ^ 2)) / π =
      F (d / (lam * (1 - h))) := by
  have hρ : 0 ≤ d / (lam * (1 - h)) :=
    div_nonneg hd (mul_nonneg hlam.le (sub_nonneg.mpr hh.le))
  rw [apertureA_eq_aOf lam h d hlam hh]
  rw [F_eq_G' (d / (lam * (1 - h))) hρ]
  unfold G g
  rfl

end

end ObeliskV1.Interior
