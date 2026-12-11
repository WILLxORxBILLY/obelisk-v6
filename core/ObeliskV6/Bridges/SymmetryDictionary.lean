import ObeliskV6.Forms.QuaternionSplit
import ObeliskV6.Forms.SquareOrder

/-!
# Bridges — the dictionary derived: exchange is the port class, conjugation is `[−1]`

Lean core only. `BoundaryTwoCategory` states two identifications: the nappe as a central `ℤ/2`, and
the dictionary `x ↔ [t]`, `y ↔ [2]`. This module derives the dictionary from the one-form foundation
(`Bridges.OneForm`) and corrects its second half.

**The derivation.** Exchange `F` swaps the two ports of the form; the ports live in `k(√−det)`
(`OneForm.isotropic_iff`), so `F` is the nontrivial automorphism of the port field: **`x ↔ [−det]`**
(`[t]` for the chain's form). Conjugation `c` flips `i`; `i` generates the port field of `J`
(`SquareClass.J_port_iff`): **`y ↔ [−1]`**. (`CyclotomicCarry`: `b = [−1]` is the character that
flips `i`; `s = [2]` flips `√2`.)

**Why the chain's `y ↔ [2]` is right over `𝔽₁₁` and not in general.** `f11_two_eq_minus_one`: in
`𝔽₁₁`, `−2 = 3²`, so `[2] = [−1]`; `f11_nonsquares`: `2` and `−1` are both non-squares mod `11`. Over
`ℚ` the classes `[2]`, `[−1]` differ (`rat_two_ne_minus_one`).

**What the field must satisfy.** Witt's criterion (cited, `Cited.QuaternionEmbedding`): `k(√a, √b)`
embeds in a `Q₈`-extension iff `(a, a) + (a, b) + (b, b) = 0` in `Br(k)`. With `b = −1` and
`(a, a) = (a, −1)` this is `(−1, −1) = 0`: **Hamilton's quaternions split**, whatever `a`.
* `tt_iff_tm1`: `(t, t)` splits iff `(t, −1)` splits (the norm form: `(u, v) ↦ (v, u/t)`).
* `hamilton_iff`: `(−1, −1)` splits iff `−1 = u² + v²` (`QuaternionSplit.split_iff_norm`).
* `ordered_no_hamilton`, `rat_no_hamilton`: never in an ordered field (in a field obeying the square
  rules of `SquareOrder`, and in `ℚ`): **the Galois `Q₈` exists only over non-orderable fields**.
* `f11_hamilton`: in `𝔽₁₁`, `−1 = 3² + 1²`.

So: `x ↔ [−det]` and `y ↔ [−1]` are forced by which symmetry acts on which port field; the
realisation of `G = Q₈ × ⟨nappe⟩` as a Galois group needs `−1` to be a sum of two squares, which
`𝔽₁₁(t)` satisfies and no ordered field does. That `(a, a) = (a, −1)` in `Br`, Witt's criterion and
the Brauer reading of splitting are cited (Lam, ch. III; Jensen–Ledet–Yui, *Generic Polynomials*,
§6.1).
-/
namespace ObeliskV6.Bridges.SymmetryDictionary

open Lean.Grind
open ObeliskV6.Forms.SquareClass
open ObeliskV6.Forms.JointPorts
open ObeliskV6.Forms.SquareOrder

section Field
variable {F : Type} [Field F]

/-- **`(t, t)` splits iff `(t, −1)` splits**: `t = u² − t v²` iff `−1 = u'² − t v'²`. -/
theorem tt_iff_tm1 (t : F) (ht : t ≠ 0) :
    (∃ u v : F, t = u * u - t * (v * v)) ↔ ∃ u v : F, -1 = u * u - t * (v * v) := by
  constructor
  · rintro ⟨u, v, h⟩
    refine ⟨v, u * t⁻¹, ?_⟩
    have : t * (t⁻¹ * t⁻¹) * t = t⁻¹ * (t * t⁻¹) * t := by grind
    have hinv : t * t⁻¹ = 1 := Field.mul_inv_cancel ht
    -- `v² − t (u/t)² = (t v² − u²)/t = −t/t`
    have e : v * v - t * (u * t⁻¹ * (u * t⁻¹)) = (t * (v * v) - u * u) * t⁻¹ := by grind
    rw [e]
    have : t * (v * v) - u * u = -t := by grind
    rw [this]; grind
  · rintro ⟨u, v, h⟩
    exact ⟨v * t, u, by grind⟩

/-- **`(−1, −1)` splits iff `−1` is a sum of two squares.** -/
theorem hamilton_iff :
    (∃ B : Mat F, (Ad (-1 : F)).mul B = (B.mul (Ad (-1))).neg ∧ B.mul B = Mat.scal (-1)) ↔
      ∃ u v : F, -1 = u * u + v * v := by
  have hd : (-1 : F) ≠ 0 := by
    intro h; have : (1 : F) = 0 := by grind
    exact Field.zero_ne_one this.symm
  rw [joint_iff_norm (-1 : F) (-1) hd]
  constructor <;> rintro ⟨u, v, h⟩ <;> exact ⟨u, v, by grind⟩

/-- **Never in a field whose order is its squares.** -/
theorem ordered_no_hamilton (R : SquareRules F) : ¬ ∃ u v : F, -1 = u * u + v * v := by
  rintro ⟨u, v, h⟩
  exact R.neg_one (h ▸ R.add _ _ ⟨u, rfl⟩ ⟨v, rfl⟩)

end Field

/-- **Never in `ℚ`.** -/
theorem rat_no_hamilton : ¬ ∃ u v : Rat, -1 = u * u + v * v := by
  rintro ⟨u, v, h⟩
  have := ObeliskV6.Forms.BinaryForm.sq_nn u
  have := ObeliskV6.Forms.BinaryForm.sq_nn v
  grind

/-- **Over `ℚ`, `[2] ≠ [−1]`**: `2 · (−1) = −2` is not a square. -/
theorem rat_two_ne_minus_one : ¬ IsSquare ((2 : Rat) * (-1)) := by
  rintro ⟨q, hq⟩
  have := ObeliskV6.Forms.BinaryForm.sq_nn q
  grind

/-! ## `𝔽₁₁`, by evaluation -/

/-- **In `𝔽₁₁`, `−1 = 3² + 1²`**: Hamilton's quaternions split. -/
theorem f11_hamilton : ((3 : Fin 11) * 3 + 1 * 1) = -1 := by decide

/-- **In `𝔽₁₁`, `−2 = 3²`, so `[2] = [−1]`.** -/
theorem f11_two_eq_minus_one : ((3 : Fin 11) * 3) = (2 : Fin 11) * (-1) := by decide

/-- **`2` and `−1` are non-squares mod `11`.** -/
theorem f11_nonsquares : (∀ x : Fin 11, x * x ≠ 2) ∧ (∀ x : Fin 11, x * x ≠ -1) := by decide

end ObeliskV6.Bridges.SymmetryDictionary
