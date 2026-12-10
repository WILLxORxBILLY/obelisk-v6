import ObeliskV6.Analysis.Substrate.Harmonic
import ObeliskV6.Bridges.SignedWords
import ObeliskV6.Forms.Traceless

/-!
# The real derivation of `Harmonic` and the core derivation of `Forms` are one derivation

Mathlib. `Analysis.Substrate.Harmonic` proves the steps of the harmonic-quadruple derivation over
`ℝ` with Mathlib matrices; `Forms.HarmonicQuadruple`, `Forms.BinaryForm` and `Forms.Traceless`
prove them in core Lean over `ℚ`. This module states that the objects agree, so the core modules
are the base and the real ones read them over `ℝ`. No choice is added.

* `Z_agree`, `X_agree`: `axisOp 1 0` and `axisOp 0 1` are the matrices `Z` and `X` of
  `Forms.HarmonicQuadruple`, read in `ℝ`.
* `portForm_agree`: `Harmonic.portForm t z x` at rational arguments is `BinaryForm.Form.val` of
  `⟨t, x, z⟩`; `det_agree`: `(pairingOp (t, z, x)).det` is `Form.det`. So `Harmonic`'s port
  statements (`interior_no_port`, `boundary_one_port`, `exterior_two_ports`,
  `apex_every_port`) are, at rational points, `BinaryForm.posDef_no_root`,
  `rank_one_one_root`, `indefinite_two_roots` and `zero_iff`.
* `fixPoly_agree`: the fixed-direction quadratic of `J Q` (`Forms.Traceless.ofForm`) is the same
  real number, so ports as isotropic directions (`Harmonic`) and ports as fixed directions
  (`Forms.Traceless`) are one notion.
* `ising_is_binary_angle`: `Harmonic.ising_selects_harmonic`'s condition `d² = 2` is the binary
  case of the angle: the channel sign exchanges the other pairing's channels exactly when
  `1/d² = 1/2`, the value of `cos²` of a rank-one form against the identity at `n = 2`
  (`Bridges.SignedWords.rank_one_angle`) and of `1/d_m²` for `TY(ℤ/2)`
  (`Fusion.ty_unbiased`).
-/
namespace ObeliskV6.Analysis.Substrate.HarmonicAgree

open Matrix
open Obelisk.Substrate Obelisk.Substrate.Harmonic
open ObeliskV6.Forms.HarmonicQuadruple (M2 X Z)

/-- A core matrix of integers read as a real matrix. -/
def realOf (M : M2 Int) : Matrix (Fin 2) (Fin 2) ℝ := !![(M.a : ℝ), M.b; M.c, M.d]

theorem Z_agree : axisOp 1 0 = realOf Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [axisOp, realOf, Z]

theorem X_agree : axisOp 0 1 = realOf X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [axisOp, realOf, X]

theorem portForm_agree (t x z u v : ℚ) :
    portForm t z x u v = ((ObeliskV6.Forms.BinaryForm.Form.val ⟨t, x, z⟩ u v : ℚ) : ℝ) := by
  simp [portForm, ObeliskV6.Forms.BinaryForm.Form.val]; ring

theorem det_agree (t x z : ℚ) :
    (pairingOp ((t : ℝ), (z : ℝ), (x : ℝ))).det =
      ((ObeliskV6.Forms.BinaryForm.Form.det ⟨t, x, z⟩ : ℚ) : ℝ) := by
  simp [pairingOp, Matrix.det_fin_two, ObeliskV6.Forms.BinaryForm.Form.det]; ring

theorem fixPoly_agree (t x z u v : ℚ) :
    (((ObeliskV6.Forms.Traceless.ofForm ⟨t, x, z⟩).fixPoly u v : ℚ) : ℝ) = portForm t z x u v := by
  rw [ObeliskV6.Forms.Traceless.fixPoly_ofForm, portForm_agree]

/-- **`d² = 2` is the binary angle.** -/
theorem ising_is_binary_angle (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    (axisOp 1 0 * (recouplingOf d s * axisOp 1 0 * recouplingOf d s) * axisOp 1 0 =
        -(recouplingOf d s * axisOp 1 0 * recouplingOf d s)) ↔
      1 / d ^ 2 = (((1 : ℚ) / (ObeliskV6.Fusion.ty2.outcomes 2 2 : ℚ) : ℚ) : ℝ) := by
  rw [ising_selects_harmonic d s hd hs, ObeliskV6.Fusion.ty_unbiased.1]
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  push_cast
  constructor
  · intro h; rw [h]
  · intro h; field_simp at h; linarith

end ObeliskV6.Analysis.Substrate.HarmonicAgree
