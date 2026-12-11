import ObeliskV6.Analysis.Memory.CommonMemorySuff
import ObeliskV6.Analysis.Memory.CommonMemoryFour
import ObeliskV6.Bridges.Information.MemoryInvariant

/-!
# Three classical states exactly when the memory invariant is at most one

Mathlib, over `ℝ`. A join of BM-004's sharp common-memory boundary
(`Analysis.Memory.CommonMemorySuff.common_memory_iff`: the gates `A = aS₀`, `B = bS₁` have a common
three-state classical model exactly when `a⁻² + b⁻² ≥ 4`) to the memory invariant of BM-012,
`𝓘(A, B) = tr([A, B]²) / (2 det(B − A))` (`Bridges.Information.MemoryInvariant`, over `ℚ`).

Proved:
* `memIndex_eq`: for the real `2 × 2` gates, `𝓘(aS₀, bS₁) = 4a²b² / (a² + b²)`.
* `three_states_iff`: **for `0 < a, b ≤ 1` and `0 ≤ l ≤ 1/2`, a common three-state model exists
  exactly when `𝓘(aS₀, bS₁) ≤ 1`.** The count is read by `𝓘 = q / det(B − A)`, not by the
  holonomy `AB` or the commutator square `q` alone (`Bridges.Information.MemoryLadder.same_holonomy`).

**Join target (not stated here).** On undamped dualities `𝓘 = 2(1 + g) = 4cos²(π/m)` when `AB` is
a rotation by `2π/m`: the values `4cos²(π/m)` are the Jones indices of the `A_{m−1}` subfactors and
the squared quantum dimension of the generating object of `su(2)_{m−2}`. The threshold `𝓘 = 1` is
`m = 3`, the floor of three states. The `k`-state thresholds of damped pairs at equal damping are
the indices `4cos²(π/k)` only in the window `k ≤ m ≤ 2k` (`Analysis.Information.MemoryPolygon`);
for `m > 2k` they are higher, and at `m = 7` three states carry the pair up to `𝓘 = 1.189`. So
`three_states_iff` is an angle-specific theorem, not a law for every angle.
-/

namespace ObeliskV6.Analysis.Information.MemoryIndex

open Matrix ObeliskV6.Analysis.Memory.CommonMemorySuff

noncomputable section

/-- The memory invariant `tr([A, B]²) / (2 det(B − A))` of two real `2 × 2` matrices. -/
def memIndex (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((A * B - B * A) * (A * B - B * A)).trace / (2 * (B - A).det)

/-- **`𝓘(aS₀, bS₁) = 4a²b²/(a² + b²)`.** -/
theorem memIndex_eq (a b : ℝ) :
    memIndex !![a, 0; 0, -a] !![0, b; b, 0] = 4 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) := by
  unfold memIndex
  have hc : (!![a, 0; 0, -a] * !![0, b; b, 0] - !![0, b; b, 0] * !![a, 0; 0, -a] : Matrix (Fin 2) (Fin 2) ℝ)
      = !![0, 2 * a * b; -(2 * a * b), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hd : (!![0, b; b, 0] - !![a, 0; 0, -a] : Matrix (Fin 2) (Fin 2) ℝ) = !![-a, b; b, a] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hc, hd, Matrix.det_fin_two_of]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  by_cases h : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha hb; simp
  · have h' : -a ^ 2 - b ^ 2 ≠ 0 := fun e => h (by linarith [e])
    field_simp
    ring

/-- **Three states exactly when `𝓘 ≤ 1`.** -/
theorem three_states_iff (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) :
    CommonModel a b l ↔ memIndex !![a, 0; 0, -a] !![0, b; b, 0] ≤ 1 := by
  rw [common_memory_iff a b l ha ha1 hb hb1 hl hl1, memIndex_eq]
  have pa : 0 < a ^ 2 := by positivity
  have pb : 0 < b ^ 2 := by positivity
  rw [div_le_one (by positivity), div_add_div _ _ pa.ne' pb.ne', le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-! ## Join to `Bridges.Information.MemoryInvariant` and `CommonMemoryFour` -/

/-- Cast a rational `2 × 2` matrix `Forms.HarmonicQuadruple.M2 ℚ` to `Matrix (Fin 2) (Fin 2) ℝ`. -/
def toRealM2 (M : ObeliskV6.Forms.HarmonicQuadruple.M2 ℚ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(M.a : ℝ), (M.b : ℝ); (M.c : ℝ), (M.d : ℝ)]

/-- `memIndex` on cast rational matrices agrees identically with `MemoryInvariant.inv`. -/
theorem memIndex_eq_inv_cast (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 ℚ) :
    memIndex (toRealM2 A) (toRealM2 B) =
      ((ObeliskV6.Bridges.Information.MemoryInvariant.inv A B : ℚ) : ℝ) := by
  have hcomm : toRealM2 A * toRealM2 B - toRealM2 B * toRealM2 A =
      toRealM2 (ObeliskV6.Bridges.Information.MemoryInvariant.comm A B) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toRealM2, ObeliskV6.Bridges.Information.MemoryInvariant.comm,
        ObeliskV6.Bridges.Information.MemoryInvariant.sub,
        ObeliskV6.Forms.HarmonicQuadruple.M2.mul]
  have hsub : toRealM2 B - toRealM2 A =
      toRealM2 (ObeliskV6.Bridges.Information.MemoryInvariant.sub B A) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toRealM2, ObeliskV6.Bridges.Information.MemoryInvariant.sub]
  unfold memIndex ObeliskV6.Bridges.Information.MemoryInvariant.inv
  rw [hcomm, hsub]
  set C := ObeliskV6.Bridges.Information.MemoryInvariant.comm A B
  set D := ObeliskV6.Bridges.Information.MemoryInvariant.sub B A
  have htr : (toRealM2 C * toRealM2 C).trace =
      ((ObeliskV6.Bridges.Information.MemoryInvariant.trace (C.mul C) : ℚ) : ℝ) := by
    simp [toRealM2, ObeliskV6.Bridges.Information.MemoryInvariant.trace,
      ObeliskV6.Forms.HarmonicQuadruple.M2.mul, Matrix.trace_fin_two]
  have hdet : (toRealM2 D).det = ((ObeliskV6.Forms.HarmonicQuadruple.det D : ℚ) : ℝ) := by
    simp [toRealM2, ObeliskV6.Forms.HarmonicQuadruple.det, Matrix.det_fin_two_of]
  rw [htr, hdet]
  push_cast
  rfl

/-- **Three versus four states read by `Bridges.Information.MemoryInvariant.inv`:**
for rational damping strengths `0 < a, b ≤ 1` and `0 < l ≤ 1 / 2`, three classical states carry
both gates if and only if `MemoryInvariant.inv` does not exceed the `S₃` transposition optimum
`inv t23 t13 = 1`; above `1`, three states fail and four states (`FourModel`) suffice. -/
theorem three_or_four_iff_memoryInvariant (a b : ℚ) (l : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hl : 0 < l) (hl1 : l ≤ 1 / 2) :
    (CommonModel (a : ℝ) (b : ℝ) l ↔
      ObeliskV6.Bridges.Information.MemoryInvariant.inv ⟨a, 0, 0, -a⟩ ⟨0, b, b, 0⟩ ≤
        ObeliskV6.Bridges.Information.MemoryInvariant.inv
          ObeliskV6.Bridges.Information.MemoryInvariant.t23
          ObeliskV6.Bridges.Information.MemoryInvariant.t13) ∧
    (1 < ObeliskV6.Bridges.Information.MemoryInvariant.inv ⟨a, 0, 0, -a⟩ ⟨0, b, b, 0⟩ →
      ¬ CommonModel (a : ℝ) (b : ℝ) l ∧
        ObeliskV6.Analysis.Memory.CommonMemoryFour.FourModel (a : ℝ) (b : ℝ) l) := by
  have haR : (0 : ℝ) < (a : ℝ) := Rat.cast_pos.mpr ha
  have ha1R : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hbR : (0 : ℝ) < (b : ℝ) := Rat.cast_pos.mpr hb
  have hb1R : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
  have hcast := memIndex_eq_inv_cast ⟨a, 0, 0, -a⟩ ⟨0, b, b, 0⟩
  simp only [toRealM2, Rat.cast_zero, Rat.cast_neg] at hcast
  have ht : ObeliskV6.Bridges.Information.MemoryInvariant.inv
      ObeliskV6.Bridges.Information.MemoryInvariant.t23
      ObeliskV6.Bridges.Information.MemoryInvariant.t13 = 1 :=
    ObeliskV6.Bridges.Information.MemoryInvariant.transpositions_inv.2
  have hiff : CommonModel (a : ℝ) (b : ℝ) l ↔
      ObeliskV6.Bridges.Information.MemoryInvariant.inv ⟨a, 0, 0, -a⟩ ⟨0, b, b, 0⟩ ≤ 1 := by
    rw [three_states_iff (a : ℝ) (b : ℝ) l haR ha1R hbR hb1R hl.le hl1, hcast]
    exact_mod_cast Iff.rfl
  refine ⟨by rw [ht]; exact hiff, fun hgt => ?_⟩
  refine ⟨fun hC => not_lt_of_ge (hiff.mp hC) hgt, ?_⟩
  exact ObeliskV6.Analysis.Memory.CommonMemoryFour.four_memory_suff
    (a : ℝ) (b : ℝ) l haR.le ha1R hbR.le hb1R hl.le (hl1.trans (by norm_num))

end

end ObeliskV6.Analysis.Information.MemoryIndex
