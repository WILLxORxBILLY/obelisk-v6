import Mathlib
import ObeliskV6.Analysis.Information.HilbertDisk

/-!
# The Hilbert distance of positive forms is a distance; its value from the pencil invariants

Mathlib. On `Analysis.Information.HilbertDisk`.

Proved:
* `lamHi_mul_le`: `λ₊(A, C) ≤ λ₊(A, B) · λ₊(B, C)` (if `A ≤ λB` and `B ≤ μC` then `A ≤ λμC`), so
  `dmax_triangle`: `D_max(A ‖ C) ≤ D_max(A ‖ B) + D_max(B ‖ C)`.
* `hilbert_triangle`: `hilbert A C ≤ hilbert A B + hilbert B C`; `hilbert_symm`; `hilbert_self`:
  `hilbert A A = 0`. With `HilbertDisk.hilbert_nonneg`, the Hilbert distance is a pseudometric on the
  interior (zero exactly on proportional forms: the disk is the interior up to scale).
* `ratio_identity`: with `R = λ₊/λ₋` (so `hilbert = log R`),
  `R + R⁻¹ + 2 = 4⟨A, B⟩² / (det A · det B)`, i.e. `cosh²(hilbert/2) = ⟨A,B⟩²/(det A det B)`: the
  distance depends only on the Lorentz pairing and the two determinants.
-/

namespace ObeliskV6.Analysis.Information.HilbertDisk

open Real

noncomputable section

theorem lamHi_mul_le {A B C : F} (hA : A.Interior) (hB : B.Interior) (hC : C.Interior) :
    lamHi A C ≤ lamHi A B * lamHi B C := by
  refine (lamHi_isLeast hC).2 (fun u v => ?_)
  have h1 := le_lamHi (A := A) hB u v
  have h2 := le_lamHi (A := B) hC u v
  have hl := (lamHi_pos hA hB).le
  calc A.val u v ≤ lamHi A B * B.val u v := h1
    _ ≤ lamHi A B * (lamHi B C * C.val u v) := mul_le_mul_of_nonneg_left h2 hl
    _ = lamHi A B * lamHi B C * C.val u v := by ring

theorem dmax_triangle {A B C : F} (hA : A.Interior) (hB : B.Interior) (hC : C.Interior) :
    dmax A C ≤ dmax A B + dmax B C := by
  unfold dmax
  rw [← Real.log_mul (lamHi_pos hA hB).ne' (lamHi_pos hB hC).ne']
  exact Real.log_le_log (lamHi_pos hA hC) (lamHi_mul_le hA hB hC)

theorem hilbert_symm {A B : F} (hA : A.Interior) (hB : B.Interior) : hilbert A B = hilbert B A := by
  rw [hilbert_eq_dmax hA hB, hilbert_eq_dmax hB hA]; ring

/-- **The triangle inequality.** -/
theorem hilbert_triangle {A B C : F} (hA : A.Interior) (hB : B.Interior) (hC : C.Interior) :
    hilbert A C ≤ hilbert A B + hilbert B C := by
  rw [hilbert_eq_dmax hA hC, hilbert_eq_dmax hA hB, hilbert_eq_dmax hB hC]
  linarith [dmax_triangle hA hB hC, dmax_triangle hC hB hA]

theorem hilbert_self {A : F} (hA : A.Interior) : hilbert A A = 0 := by
  have hl : lor A A = A.det := by unfold lor F.det; ring
  have hd : disc A A = 0 := by unfold disc; rw [hl]; ring
  unfold hilbert lamHi lamLo
  rw [hd, Real.sqrt_zero, add_zero, sub_zero, div_self (div_pos (by rw [hl]; exact hA.2) hA.2).ne',
    Real.log_one]

/-- **The distance from the pencil invariants:** `R + R⁻¹ + 2 = 4⟨A,B⟩²/(det A det B)`. -/
theorem ratio_identity {A B : F} (hA : A.Interior) (hB : B.Interior) :
    lamHi A B / lamLo A B + lamLo A B / lamHi A B + 2 =
      4 * lor A B ^ 2 / (A.det * B.det) := by
  have hlo := lamLo_pos hA hB
  have hhi := lamHi_pos hA hB
  have hs := Real.sq_sqrt (disc_nonneg (A := A) hB)
  have hd := hB.2
  have hda := hA.2
  have hsum : lamHi A B + lamLo A B = 2 * lor A B / B.det := by
    unfold lamHi lamLo; field_simp; ring
  have hprod : lamHi A B * lamLo A B = A.det / B.det := by
    unfold lamHi lamLo
    rw [div_mul_div_comm, div_eq_div_iff (mul_pos hd hd).ne' hd.ne']
    have : (lor A B + √(disc A B)) * (lor A B - √(disc A B)) = A.det * B.det := by
      have e : (lor A B + √(disc A B)) * (lor A B - √(disc A B)) =
          lor A B ^ 2 - √(disc A B) ^ 2 := by ring
      rw [e, hs]; unfold disc; ring
    rw [this]; ring
  calc lamHi A B / lamLo A B + lamLo A B / lamHi A B + 2
      = (lamHi A B + lamLo A B) ^ 2 / (lamHi A B * lamLo A B) := by
        field_simp; ring
    _ = (2 * lor A B / B.det) ^ 2 / (A.det / B.det) := by rw [hsum, hprod]
    _ = 4 * lor A B ^ 2 / (A.det * B.det) := by field_simp; ring

end

end ObeliskV6.Analysis.Information.HilbertDisk
