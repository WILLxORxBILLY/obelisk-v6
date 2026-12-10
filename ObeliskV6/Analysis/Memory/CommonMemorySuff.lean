import Mathlib
import ObeliskV6.Analysis.Memory.CommonMemory

/-!
# The sharp three-state boundary for two gates is attained: three states exactly when `a⁻² + b⁻² ≥ 4`

Mathlib, over `ℝ`. Completes `ObeliskV6.Analysis.Memory.CommonMemory`, which proves necessity, with
the construction. The model (`CommonModel`): response means in the square, the rows `1, x, z` of
an invertible `W`, column-stochastic `U, V` carrying the gates `a S₀`, `b S₁`
(`W U = gateU a · W`, `W V = gateV b · W`), each the same at every use (a semigroup), and the four
diamond points at contrast `l` prepared as mixtures of the states.

**Proved.**
* `bary_carries`, `bary_col`, `means_det`, `holds_point`: on a **balanced** triangle (vertices
  summing to zero with `Σ vᵢ vᵢᵀ = (3/2) I`, a regular triangle of circumradius one) every linear
  map `M` of the means is carried by its barycentric table `(1 + 2 vᵢᵀ M vⱼ)/3`, whose columns sum
  to one; the rows `1, x, z` are independent (`det(W Wᵀ) = 27/4`); and a point `p` with every
  `vᵢ · p ≥ −1/2` is a mixture of the vertices.
* `boundary_triangle`: for `1/2 ≤ u, v` with `u² + v² = 1`, the triangle with `2θ₀` pointing at
  `(−u, −v)` has every `vᵢᵀ S₀ vⱼ ≥ −u` and every `vᵢᵀ S₁ vⱼ ≥ −v`: the products are `−u`,
  `u/2 ± (√3/2) v` and `−v`, `v/2 ± (√3/2) u`, and `u, v ≥ 1/2` is `√3 v ≤ 3u`, `√3 u ≤ 3v`.
* `common_memory_suff`: for `0 < a, b ≤ 1`, `a⁻² + b⁻² ≥ 4`, `0 ≤ l ≤ 1/2`, a common
  three-state model exists: a boundary point `(u₀, v₀)` with `2a u₀ ≤ 1`, `2b v₀ ≤ 1`, its
  triangle, and the barycentric tables of `a S₀` and `b S₁`, nonnegative because every product is
  at least `−u₀` (resp. `−v₀`); the diamond fits inside the inradius `1/2`.
* `common_memory_iff`: **for `0 < a, b ≤ 1` and `0 ≤ l ≤ 1/2`, a common three-state model exists
  exactly when `a⁻² + b⁻² ≥ 4`.** Otherwise three states do not suffice.
-/

namespace ObeliskV6.Analysis.Memory.CommonMemorySuff

open ObeliskV6.Analysis.Memory.CommonMemory

noncomputable section

/-! ## 1. A balanced triangle carries every gate by barycentric weights -/

/-- Three means `(xᵢ, zᵢ)` summing to zero with `Σ vᵢ vᵢᵀ = (3/2) I`: a regular triangle of
circumradius one centred at the origin. -/
structure Balanced (x z : Fin 3 → ℝ) : Prop where
  sx : x 0 + x 1 + x 2 = 0
  sz : z 0 + z 1 + z 2 = 0
  xx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 3 / 2
  zz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 3 / 2
  xz : x 0 * z 0 + x 1 * z 1 + x 2 * z 2 = 0

/-- The rows `1, x, z`. -/
def means (x z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; x 0, x 1, x 2; z 0, z 1, z 2]

/-- The barycentric table of the linear map with matrix `[[p, q], [r, s]]` on the means:
column `j` holds the weights of the image of state `j`'s means. -/
def bary (x z : Fin 3 → ℝ) (p q r s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (1 + 2 * (x i * (p * x j + q * z j) + z i * (r * x j + s * z j))) / 3

theorem bary_carries (x z : Fin 3 → ℝ) (hB : Balanced x z) (p q r s : ℝ) :
    means x z * bary x z p q r s = !![1, 0, 0; 0, p, q; 0, r, s] * means x z := by
  obtain ⟨sx, sz, xx, zz, xz⟩ := hB
  ext i j
  fin_cases i <;> fin_cases j <;> simp [means, bary, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination (2 / 3 * (p * x 0 + q * z 0)) * sx + (2 / 3 * (r * x 0 + s * z 0)) * sz
  · linear_combination (2 / 3 * (p * x 1 + q * z 1)) * sx + (2 / 3 * (r * x 1 + s * z 1)) * sz
  · linear_combination (2 / 3 * (p * x 2 + q * z 2)) * sx + (2 / 3 * (r * x 2 + s * z 2)) * sz
  · linear_combination (1 / 3 : ℝ) * sx + (2 / 3 * (p * x 0 + q * z 0)) * xx + (2 / 3 * (r * x 0 + s * z 0)) * xz
  · linear_combination (1 / 3 : ℝ) * sx + (2 / 3 * (p * x 1 + q * z 1)) * xx + (2 / 3 * (r * x 1 + s * z 1)) * xz
  · linear_combination (1 / 3 : ℝ) * sx + (2 / 3 * (p * x 2 + q * z 2)) * xx + (2 / 3 * (r * x 2 + s * z 2)) * xz
  · linear_combination (1 / 3 : ℝ) * sz + (2 / 3 * (p * x 0 + q * z 0)) * xz + (2 / 3 * (r * x 0 + s * z 0)) * zz
  · linear_combination (1 / 3 : ℝ) * sz + (2 / 3 * (p * x 1 + q * z 1)) * xz + (2 / 3 * (r * x 1 + s * z 1)) * zz
  · linear_combination (1 / 3 : ℝ) * sz + (2 / 3 * (p * x 2 + q * z 2)) * xz + (2 / 3 * (r * x 2 + s * z 2)) * zz

theorem bary_col (x z : Fin 3 → ℝ) (hB : Balanced x z) (p q r s : ℝ) (j : Fin 3) :
    bary x z p q r s 0 j + bary x z p q r s 1 j + bary x z p q r s 2 j = 1 := by
  obtain ⟨sx, sz, -, -, -⟩ := hB
  simp only [bary, Matrix.of_apply]
  linear_combination (2 / 3 * (p * x j + q * z j)) * sx + (2 / 3 * (r * x j + s * z j)) * sz

/-- The rows `1, x, z` of a balanced triangle are independent: `det(W Wᵀ) = 27/4`. -/
theorem means_det (x z : Fin 3 → ℝ) (hB : Balanced x z) : (means x z).det ≠ 0 := by
  obtain ⟨sx, sz, xx, zz, xz⟩ := hB
  have G : means x z * (means x z).transpose = !![3, 0, 0; 0, 3 / 2, 0; 0, 0, 3 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [means, Matrix.mul_apply, Fin.sum_univ_three] <;> (try norm_num) <;> (first | exact sx | exact sz | linear_combination sx | linear_combination sz | linear_combination xx | linear_combination zz | linear_combination xz)
  have h : (means x z * (means x z).transpose).det = 27 / 4 := by
    rw [G, Matrix.det_fin_three]; simp; norm_num
  intro h0
  rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul] at h
  norm_num at h

/-- **The diamond inside.** A balanced triangle with unit vertices holds `(p₁, p₂)` when every
`x_i p₁ + z_i p₂ ≥ −1/2`, with weights `(1 + 2 (x_i p₁ + z_i p₂))/3`. -/
theorem holds_point (x z : Fin 3 → ℝ) (hB : Balanced x z) (p1 p2 : ℝ)
    (h : ∀ i, -1 / 2 ≤ x i * p1 + z i * p2) :
    ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ w 0 + w 1 + w 2 = 1 ∧
      w 0 * x 0 + w 1 * x 1 + w 2 * x 2 = p1 ∧ w 0 * z 0 + w 1 * z 1 + w 2 * z 2 = p2 := by
  obtain ⟨sx, sz, xx, zz, xz⟩ := hB
  refine ⟨fun i => (1 + 2 * (x i * p1 + z i * p2)) / 3, fun j => by have := h j; linarith, ?_, ?_, ?_⟩
  · linear_combination (2 / 3 * p1) * sx + (2 / 3 * p2) * sz
  · linear_combination (1 / 3 : ℝ) * sx + (2 / 3 * p1) * xx + (2 / 3 * p2) * xz
  · linear_combination (1 / 3 : ℝ) * sz + (2 / 3 * p1) * xz + (2 / 3 * p2) * zz

/-! ## 2. The boundary triangle -/

/-- The six bounds the boundary triangle needs. -/
private theorem six (u v r3 : ℝ) (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) (r3p : 0 < r3)
    (k1 : r3 * v ≤ 3 * u) (k2 : r3 * u ≤ 3 * v) :
    ((1) * (-u) + (0) * (-v) ≥ -u) ∧ ((-1/2) * (-u) + (-r3/2) * (-v) ≥ -u) ∧
    ((-1/2) * (-u) + (r3/2) * (-v) ≥ -u) ∧ ((0) * (-u) + (1) * (-v) ≥ -v) ∧
    ((r3/2) * (-u) + (-1/2) * (-v) ≥ -v) ∧ ((-r3/2) * (-u) + (-1/2) * (-v) ≥ -v) := by
  have p1 := mul_nonneg r3p.le (by linarith : (0 : ℝ) ≤ v)
  have p2 := mul_nonneg r3p.le (by linarith : (0 : ℝ) ≤ u)
  refine ⟨by linarith, by nlinarith, by nlinarith, by linarith, by nlinarith, by nlinarith⟩

/-- **The boundary triangle.** For `1/2 ≤ u, v` with `u² + v² = 1` there is a balanced triangle of
unit vertices on which every `x_i x_j − z_i z_j ≥ −u` and every `x_i z_j + z_i x_j ≥ −v`. -/
theorem boundary_triangle (u v : ℝ) (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) (huv : u ^ 2 + v ^ 2 = 1) :
    ∃ xs zs : Fin 3 → ℝ, Balanced xs zs ∧ (∀ i, xs i ^ 2 + zs i ^ 2 = 1) ∧
      (∀ i j, xs i * xs j - zs i * zs j ≥ -u) ∧ (∀ i j, xs i * zs j + zs i * xs j ≥ -v) := by
  have hu1 : u ≤ 1 := by nlinarith
  set c0 := Real.sqrt ((1 - u) / 2)
  set s0 := -Real.sqrt ((1 + u) / 2)
  set r3 := Real.sqrt 3
  have hr3 : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r3p : 0 < r3 := Real.sqrt_pos.2 (by norm_num)
  have hc : c0 ^ 2 = (1 - u) / 2 := Real.sq_sqrt (by linarith)
  have hs : s0 ^ 2 = (1 + u) / 2 := by simp only [s0, neg_sq]; exact Real.sq_sqrt (by linarith)
  have c0n : 0 ≤ c0 := Real.sqrt_nonneg _
  have s0n : s0 ≤ 0 := by simp only [s0]; exact neg_nonpos.2 (Real.sqrt_nonneg _)
  have hC : c0 ^ 2 - s0 ^ 2 = -u := by rw [hc, hs]; ring
  have hS : 2 * c0 * s0 = -v := by
    have sq : (2 * c0 * s0) ^ 2 = v ^ 2 := by
      rw [show (2 * c0 * s0) ^ 2 = 4 * c0 ^ 2 * s0 ^ 2 by ring, hc, hs]; nlinarith
    have : 2 * c0 * s0 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg (2 * c0 * s0 + v)]
  have hn : c0 ^ 2 + s0 ^ 2 = 1 := by rw [hc, hs]; ring
  let xs : Fin 3 → ℝ := ![c0, -c0 / 2 - r3 * s0 / 2, -c0 / 2 + r3 * s0 / 2]
  let zs : Fin 3 → ℝ := ![s0, r3 * c0 / 2 - s0 / 2, -r3 * c0 / 2 - s0 / 2]
  refine ⟨xs, zs, ⟨?_, ?_, ?_, ?_, ?_⟩, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp [xs]; ring
  · simp [zs]; ring
  · simp [xs]; linear_combination (s0 ^ 2 / 2) * hr3 + (3 / 2 : ℝ) * hn
  · simp [zs]; linear_combination (c0 ^ 2 / 2) * hr3 + (3 / 2 : ℝ) * hn
  · simp [xs, zs]; linear_combination (-(c0 * s0) / 2) * hr3
  · fin_cases i <;> simp [xs, zs]
    · exact hn
    · linear_combination ((c0 ^ 2 + s0 ^ 2) / 4) * hr3 + hn
    · linear_combination ((c0 ^ 2 + s0 ^ 2) / 4) * hr3 + hn
  · -- `3u ≥ √3 v` and `√3 u ≥ v` follow from `u, v ≥ 1/2`
    have k1 : r3 * v ≤ 3 * u := by nlinarith [sq_nonneg (r3 * v - 3 * u)]
    have k2 : r3 * u ≤ 3 * v := by nlinarith [sq_nonneg (r3 * u - 3 * v)]
    fin_cases i <;> fin_cases j
    · show xs 0 * xs 0 - zs 0 * zs 0 ≥ -u
      have e : xs 0 * xs 0 - zs 0 * zs 0 = (1) * (-u) + (0) * (-v) := by
        simp [xs, zs]; linear_combination (0) * hr3 + (1) * hC + (0) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).1
    · show xs 0 * xs 1 - zs 0 * zs 1 ≥ -u
      have e : xs 0 * xs 1 - zs 0 * zs 1 = (-1/2) * (-u) + (-r3/2) * (-v) := by
        simp [xs, zs]; linear_combination (0) * hr3 + (-1/2) * hC + (-r3/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.1
    · show xs 0 * xs 2 - zs 0 * zs 2 ≥ -u
      have e : xs 0 * xs 2 - zs 0 * zs 2 = (-1/2) * (-u) + (r3/2) * (-v) := by
        simp [xs, zs]; linear_combination (0) * hr3 + (-1/2) * hC + (r3/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.1
    · show xs 1 * xs 0 - zs 1 * zs 0 ≥ -u
      have e : xs 1 * xs 0 - zs 1 * zs 0 = (-1/2) * (-u) + (-r3/2) * (-v) := by
        simp [xs, zs]; linear_combination (0) * hr3 + (-1/2) * hC + (-r3/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.1
    · show xs 1 * xs 1 - zs 1 * zs 1 ≥ -u
      have e : xs 1 * xs 1 - zs 1 * zs 1 = (-1/2) * (-u) + (r3/2) * (-v) := by
        simp [xs, zs]; linear_combination ((-c0 + s0)*(c0 + s0)/4) * hr3 + (-1/2) * hC + (r3/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.1
    · show xs 1 * xs 2 - zs 1 * zs 2 ≥ -u
      have e : xs 1 * xs 2 - zs 1 * zs 2 = (1) * (-u) + (0) * (-v) := by
        simp [xs, zs]; linear_combination (-((-c0 + s0)*(c0 + s0))/4) * hr3 + (1) * hC + (0) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).1
    · show xs 2 * xs 0 - zs 2 * zs 0 ≥ -u
      have e : xs 2 * xs 0 - zs 2 * zs 0 = (-1/2) * (-u) + (r3/2) * (-v) := by
        simp [xs, zs]; linear_combination (0) * hr3 + (-1/2) * hC + (r3/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.1
    · show xs 2 * xs 1 - zs 2 * zs 1 ≥ -u
      have e : xs 2 * xs 1 - zs 2 * zs 1 = (1) * (-u) + (0) * (-v) := by
        simp [xs, zs]; linear_combination (-((-c0 + s0)*(c0 + s0))/4) * hr3 + (1) * hC + (0) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).1
    · show xs 2 * xs 2 - zs 2 * zs 2 ≥ -u
      have e : xs 2 * xs 2 - zs 2 * zs 2 = (-1/2) * (-u) + (-r3/2) * (-v) := by
        simp [xs, zs]; linear_combination ((-c0 + s0)*(c0 + s0)/4) * hr3 + (-1/2) * hC + (-r3/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.1
  · have k1 : r3 * v ≤ 3 * u := by nlinarith [sq_nonneg (r3 * v - 3 * u)]
    have k2 : r3 * u ≤ 3 * v := by nlinarith [sq_nonneg (r3 * u - 3 * v)]
    fin_cases i <;> fin_cases j
    · show xs 0 * zs 0 + zs 0 * xs 0 ≥ -v
      have e : xs 0 * zs 0 + zs 0 * xs 0 = (0) * (-u) + (1) * (-v) := by
        simp [xs, zs]; linear_combination (0) * hr3 + (0) * hC + (1) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.2.1
    · show xs 0 * zs 1 + zs 0 * xs 1 ≥ -v
      have e : xs 0 * zs 1 + zs 0 * xs 1 = (r3/2) * (-u) + (-1/2) * (-v) := by
        simp [xs, zs]; linear_combination (0) * hr3 + (r3/2) * hC + (-1/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.2.2.1
    · show xs 0 * zs 2 + zs 0 * xs 2 ≥ -v
      have e : xs 0 * zs 2 + zs 0 * xs 2 = (-r3/2) * (-u) + (-1/2) * (-v) := by
        simp [xs, zs]; linear_combination (0) * hr3 + (-r3/2) * hC + (-1/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.2.2.2
    · show xs 1 * zs 0 + zs 1 * xs 0 ≥ -v
      have e : xs 1 * zs 0 + zs 1 * xs 0 = (r3/2) * (-u) + (-1/2) * (-v) := by
        simp [xs, zs]; linear_combination (0) * hr3 + (r3/2) * hC + (-1/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.2.2.1
    · show xs 1 * zs 1 + zs 1 * xs 1 ≥ -v
      have e : xs 1 * zs 1 + zs 1 * xs 1 = (-r3/2) * (-u) + (-1/2) * (-v) := by
        simp [xs, zs]; linear_combination (-(c0*s0)/2) * hr3 + (-r3/2) * hC + (-1/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.2.2.2
    · show xs 1 * zs 2 + zs 1 * xs 2 ≥ -v
      have e : xs 1 * zs 2 + zs 1 * xs 2 = (0) * (-u) + (1) * (-v) := by
        simp [xs, zs]; linear_combination ((c0*s0)/2) * hr3 + (0) * hC + (1) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.2.1
    · show xs 2 * zs 0 + zs 2 * xs 0 ≥ -v
      have e : xs 2 * zs 0 + zs 2 * xs 0 = (-r3/2) * (-u) + (-1/2) * (-v) := by
        simp [xs, zs]; linear_combination (0) * hr3 + (-r3/2) * hC + (-1/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.2.2.2
    · show xs 2 * zs 1 + zs 2 * xs 1 ≥ -v
      have e : xs 2 * zs 1 + zs 2 * xs 1 = (0) * (-u) + (1) * (-v) := by
        simp [xs, zs]; linear_combination ((c0*s0)/2) * hr3 + (0) * hC + (1) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.2.1
    · show xs 2 * zs 2 + zs 2 * xs 2 ≥ -v
      have e : xs 2 * zs 2 + zs 2 * xs 2 = (r3/2) * (-u) + (-1/2) * (-v) := by
        simp [xs, zs]; linear_combination (-(c0*s0)/2) * hr3 + (r3/2) * hC + (-1/2) * hS
      rw [e]; exact (six u v r3 hu hv r3p k1 k2).2.2.2.2.1

/-! ## 3. Three states exactly when `a⁻² + b⁻² ≥ 4` -/

/-- **A common three-state model** of the two gates at preparation contrast `l`: response means in
the square (rows `1, x, z` of an invertible `W`), column-stochastic `U, V` carrying the gates, and
the four diamond points `(±l, 0), (0, ±l)` prepared as mixtures of the states. -/
def CommonModel (a b l : ℝ) : Prop :=
  ∃ W U V : Matrix (Fin 3) (Fin 3) ℝ,
    W.det ≠ 0 ∧ W * U = gateU a * W ∧ W * V = gateV b * W ∧
    (∀ i j, 0 ≤ U i j) ∧ (∀ i j, 0 ≤ V i j) ∧
    (∀ j, U 0 j + U 1 j + U 2 j = 1) ∧ (∀ j, V 0 j + V 1 j + V 2 j = 1) ∧
    (∀ j, W 0 j = 1 ∧ |W 1 j| ≤ 1 ∧ |W 2 j| ≤ 1) ∧
    (∀ p1 p2 : ℝ, ((p1 = l ∨ p1 = -l) ∧ p2 = 0) ∨ (p1 = 0 ∧ (p2 = l ∨ p2 = -l)) →
      ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ w 0 + w 1 + w 2 = 1 ∧
        w 0 * W 1 0 + w 1 * W 1 1 + w 2 * W 1 2 = p1 ∧ w 0 * W 2 0 + w 1 * W 2 1 + w 2 * W 2 2 = p2)

/-- **Sufficiency.** For `0 < a, b ≤ 1` with `a⁻² + b⁻² ≥ 4` and `0 ≤ l ≤ 1/2`, a common
three-state model exists: the regular triangle of `boundary_triangle` at a boundary point
`(u₀, v₀)` with `a ≤ 1/(2u₀)`, `b ≤ 1/(2v₀)`, and the barycentric tables of the gates. -/
theorem common_memory_suff (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) (h4 : 4 ≤ 1 / a ^ 2 + 1 / b ^ 2) : CommonModel a b l := by
  -- a boundary point dominating `(a, b)`
  obtain ⟨u0, v0, hu0, hv0, huv, hau, hbv⟩ : ∃ u0 v0 : ℝ, 1 / 2 ≤ u0 ∧ 1 / 2 ≤ v0 ∧
      u0 ^ 2 + v0 ^ 2 = 1 ∧ 2 * a * u0 ≤ 1 ∧ 2 * b * v0 ≤ 1 := by
    by_cases hA : 1 / 3 ≤ a ^ 2
    · refine ⟨1 / (2 * a), Real.sqrt (1 - (1 / (2 * a)) ^ 2), ?_, ?_, ?_, ?_, ?_⟩
      · rw [le_div_iff₀ (by positivity)]; linarith
      · have e : (1 / (2 * a)) ^ 2 = 1 / 4 * (1 / a ^ 2) := by field_simp; ring
        have : 1 / a ^ 2 ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
        apply Real.le_sqrt_of_sq_le
        rw [e]; nlinarith
      · rw [Real.sq_sqrt]; · ring
        rw [div_pow, mul_pow, show (1 : ℝ) ^ 2 = 1 by norm_num, sub_nonneg,
          div_le_one (by positivity)]
        nlinarith
      · have : 2 * a * (1 / (2 * a)) = 1 := by field_simp
        rw [this]
      · -- `1/b² ≥ 4 − 1/a² = 4 v₀²`
        have hv2 : Real.sqrt (1 - (1 / (2 * a)) ^ 2) ^ 2 = 1 - (1 / (2 * a)) ^ 2 := by
          rw [Real.sq_sqrt]
          rw [div_pow, mul_pow, show (1 : ℝ) ^ 2 = 1 by norm_num, sub_nonneg,
            div_le_one (by positivity)]
          nlinarith
        set w := Real.sqrt (1 - (1 / (2 * a)) ^ 2)
        have hw : 0 ≤ w := Real.sqrt_nonneg _
        have e : 4 * w ^ 2 = 4 - 1 / a ^ 2 := by rw [hv2]; field_simp; ring
        have hb2 : 4 * w ^ 2 * b ^ 2 ≤ 1 := by
          rw [e]
          have : 4 - 1 / a ^ 2 ≤ 1 / b ^ 2 := by linarith
          calc (4 - 1 / a ^ 2) * b ^ 2 ≤ 1 / b ^ 2 * b ^ 2 :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = 1 := by field_simp
        nlinarith [sq_nonneg (2 * b * w - 1)]
    · push Not at hA
      refine ⟨Real.sqrt 3 / 2, 1 / 2, ?_, by norm_num, ?_, ?_, by nlinarith⟩
      · have : (1.7 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
        linarith
      · rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have : (2 * a * (Real.sqrt 3 / 2)) ^ 2 ≤ 1 := by
          rw [show (2 * a * (Real.sqrt 3 / 2)) ^ 2 = 3 * a ^ 2 by rw [mul_pow, mul_pow, div_pow, h3]; ring]
          linarith
        have hp : 0 ≤ 2 * a * (Real.sqrt 3 / 2) := by positivity
        nlinarith
  obtain ⟨xs, zs, hB, hn, hcos, hsin⟩ := boundary_triangle u0 v0 hu0 hv0 huv
  have sq : ∀ j, |xs j| ≤ 1 ∧ |zs j| ≤ 1 := fun j => by
    have := hn j
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (xs j), sq_nonneg (zs j)]
  refine ⟨means xs zs, bary xs zs a 0 0 (-a), bary xs zs 0 b b 0, means_det xs zs hB,
    by rw [bary_carries xs zs hB]; rfl, by rw [bary_carries xs zs hB]; rfl,
    fun i j => ?_, fun i j => ?_, bary_col xs zs hB _ _ _ _, bary_col xs zs hB _ _ _ _,
    fun j => ⟨by fin_cases j <;> rfl, ?_, ?_⟩, ?_⟩
  · simp only [bary, Matrix.of_apply]
    have := hcos i j
    nlinarith
  · simp only [bary, Matrix.of_apply]
    have := hsin i j
    nlinarith
  · fin_cases j <;> simp [means] <;> first | exact (sq 0).1 | exact (sq 1).1 | exact (sq 2).1
  · fin_cases j <;> simp [means] <;> first | exact (sq 0).2 | exact (sq 1).2 | exact (sq 2).2
  · intro p1 p2 hp
    have hpt : ∀ i, -1 / 2 ≤ xs i * p1 + zs i * p2 := by
      intro i
      obtain ⟨hx, hz⟩ := sq i
      rw [abs_le] at hx hz
      rcases hp with ⟨h1 | h1, rfl⟩ | ⟨rfl, h2 | h2⟩
      · rw [h1]; nlinarith
      · rw [h1]; nlinarith
      · rw [h2]; nlinarith
      · rw [h2]; nlinarith
    obtain ⟨w, hw0, hw1, hwx, hwz⟩ := holds_point xs zs hB p1 p2 hpt
    exact ⟨w, hw0, hw1, by simpa [means] using hwx, by simpa [means] using hwz⟩

/-- **The sharp boundary.** For `0 < a, b ≤ 1` and `0 < l ≤ 1/2`, a common three-state model of
the gates `a S₀`, `b S₁` holding the diamond at contrast `l` exists exactly when
`a⁻² + b⁻² ≥ 4`. -/
theorem common_memory_iff (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) : CommonModel a b l ↔ 4 ≤ 1 / a ^ 2 + 1 / b ^ 2 := by
  constructor
  · rintro ⟨W, U, V, hW, hU, hV, hU0, hV0, hU1, hV1, -, -⟩
    exact common_memory_bound a b ha hb W U V hW hU hV hU0 hV0 hU1 hV1
  · exact common_memory_suff a b l ha ha1 hb hb1 hl hl1

end

end ObeliskV6.Analysis.Memory.CommonMemorySuff
