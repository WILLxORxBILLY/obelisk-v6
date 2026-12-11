import Mathlib

/-!
# Regular `k`-gons carried by two damped reflections: the index `4cos²(π/k)` for `k ≤ m ≤ 2k`

Mathlib, over `ℝ`. A reading: it adds the plane geometry of response means (BM-002/BM-004: a
classical model with `k` states places its states at points of the response square and carries
each gate by a stochastic table, so the states' convex hull is mapped into itself by both gates).

Two damped reflections of the plane, `A = a·S₀` and `B = a·S_{π/m}` (`S_β v(φ) = v(2β − φ)`,
`v(φ) = (cos φ, sin φ)`), have holonomy `AB = a²·R(2π/m)` and memory invariant
`𝓘 = 2a²(1 + cos(2π/m))` (`Bridges.Information.MemoryInvariant`, `𝓘 = 2(1 + g)` on dualities).

Proved:
* `cos_gap_c`: for integers `n` and `0 ≤ c ≤ π/k`, `cos(c + 2πn/k) ≤ cos c`; `cos_gap` is
  `c = π/m`.
* `polygon_invariant`: the regular `k`-gon `P = {x : nₗ · x ≤ cos(π/k)}` with vertices
  `v(α + 2πj/k)`, `α = π/(2m) − π/(2k)`, edge normals `nₗ = v(α + π/k + 2πl/k)`, is mapped into
  itself by both `a·S₀` and `a·S_{π/m}` whenever `0 ≤ a ≤ cos(π/k)/cos(π/m)`, `3 ≤ k ≤ m`: each
  reflection turns it by `π/k − π/m`. `index_at_threshold`: there `𝓘 = 2a²(1 + cos(2π/m)) =
  4cos²(π/k)`, the Jones index of the `A_{k−1}` subfactor, independent of `m`.
* `polygon_invariant_bisector`: with a vertex on the bisector of the axes (`α = π/(2m)`) each
  reflection turns it by `π/m`, so it is invariant whenever `a·cos(π/k − π/m) ≤ cos(π/k)`;
  `index_bisector`: there `𝓘 = 4cos²(π/k)cos²(π/m)/cos²(π/k − π/m)`.
The better placement gives `a_k(m) = cos(π/k)/cos(max(π/m, π/k − π/m))`: the index placement for
`k ≤ m ≤ 2k`, the bisector placement for `m > 2k`. So the index ladder `𝓘 ≤ 4cos²(π/k)` is the
`k`-state threshold only in the window `k ≤ m ≤ 2k`. Beyond it, more damping is tolerated: at `m = 7`
three states carry the pair up to `𝓘 = 1.189 > 1`. Every numerical optimum found so far
(`m = 4, 5, 6, 8, 10, 12`, OPEN.md) equals `a_k(m)`; necessity above `k = 3` is not proved.
Vertices lie on the unit circle (in the response square), and the inradius `cos(π/k) ≥ ½` holds
the preparation diamond for every contrast `λ ≤ ½`.
-/

namespace ObeliskV6.Analysis.Information.MemoryPolygon

open Real

/-- **`cos(c + 2πn/k) ≤ cos c`** for integers `n` and `0 ≤ c ≤ π/k`. -/
theorem cos_gap_c (k : ℕ) (c : ℝ) (n : ℤ) (hk : 0 < k) (hc0 : 0 ≤ c) (hc : c ≤ π / k) :
    cos (c + 2 * π * n / k) ≤ cos c := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set r : ℤ := n % k
  set q : ℤ := n / k
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast (by omega : k ≠ 0))
  have hrk : r < k := Int.emod_lt_of_pos _ (by exact_mod_cast hk)
  have hn : (n : ℝ) = r + k * q := by
    have := Int.emod_add_mul_ediv n k
    exact_mod_cast (by simp only [r, q]; linarith : n = r + k * q)
  have e : c + 2 * π * n / k = (c + 2 * π * r / k) + (q : ℤ) * (2 * π) := by
    rw [hn]; field_simp; ring
  rw [e, cos_add_int_mul_two_pi]
  set t := c + 2 * π * r / k
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrk' : (r : ℝ) ≤ k - 1 := by
    have : r ≤ (k : ℤ) - 1 := by omega
    exact_mod_cast this
  have ht0 : c ≤ t := by
    have : 0 ≤ 2 * π * r / k := by have := pi_pos; positivity
    linarith
  have ht1 : t ≤ 2 * π - c := by
    have h1 : 2 * π * r / k ≤ 2 * π * (k - 1) / k := by
      apply div_le_div_of_nonneg_right _ hk0.le
      nlinarith [pi_pos]
    have h2 : 2 * π * (k - 1) / k = 2 * π - 2 * (π / k) := by field_simp
    simp only [t]; linarith
  rcases le_or_gt t π with htp | htp
  · exact cos_le_cos_of_nonneg_of_le_pi hc0 htp ht0
  · have : cos t = cos (2 * π - t) := by
      rw [cos_sub, cos_two_pi, sin_two_pi]; ring
    rw [this]
    exact cos_le_cos_of_nonneg_of_le_pi hc0 (by linarith) (by linarith)

/-- **`cos(π/m + 2πn/k) ≤ cos(π/m)`** for integers `n` and `3 ≤ k ≤ m`. -/
theorem cos_gap (m k : ℕ) (n : ℤ) (hk : 3 ≤ k) (hkm : k ≤ m) :
    cos (π / m + 2 * π * n / k) ≤ cos (π / m) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  exact cos_gap_c k (π / m) n (by omega) (by have := pi_pos; positivity)
    (div_le_div_of_nonneg_left pi_pos.le hk0 hkm')

/-- The unit vector at angle `φ`. -/
noncomputable def v (φ : ℝ) : ℝ × ℝ := (cos φ, sin φ)

/-- The reflection about the axis at angle `β`: `S_β v(φ) = v(2β − φ)`. -/
noncomputable def refl (β : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (cos (2 * β) * x.1 + sin (2 * β) * x.2, sin (2 * β) * x.1 - cos (2 * β) * x.2)

theorem refl_v (β φ : ℝ) : refl β (v φ) = v (2 * β - φ) := by
  simp only [refl, v, Prod.mk.injEq]
  rw [cos_sub, sin_sub]
  constructor <;> ring

theorem dot_v (φ ψ : ℝ) : (v φ).1 * (v ψ).1 + (v φ).2 * (v ψ).2 = cos (φ - ψ) := by
  simp only [v]; rw [cos_sub]

/-- **The regular `k`-gon is invariant under `a·S₀` and `a·S_{π/m}`** for
`0 ≤ a ≤ cos(π/k)/cos(π/m)`, `3 ≤ k ≤ m`: every image vertex `a·S v(α + 2πj/k)` satisfies every edge
inequality `nₗ · x ≤ cos(π/k)`. -/
theorem polygon_invariant (m k : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) (a : ℝ) (ha : 0 ≤ a)
    (hA : a * cos (π / m) ≤ cos (π / k)) (j l : ℤ) (β : ℝ) (hβ : β = 0 ∨ β = π / m) :
    let α := π / (2 * m) - π / (2 * k)
    let x := refl β (v (α + 2 * π * j / k))
    let n := v (α + π / k + 2 * π * l / k)
    n.1 * (a * x.1) + n.2 * (a * x.2) ≤ cos (π / k) := by
  intro α x n
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have e : n.1 * (a * x.1) + n.2 * (a * x.2) =
      a * (x.1 * n.1 + x.2 * n.2) := by ring
  rw [e]
  simp only [x, n, refl_v, dot_v]
  -- the angle is `±(π/m + 2π·n'/k)` for an integer `n'`
  have hc : cos (2 * β - (α + 2 * π * j / k) - (α + π / k + 2 * π * l / k)) ≤ cos (π / m) := by
    rcases hβ with rfl | rfl
    · have : 2 * 0 - (α + 2 * π * j / k) - (α + π / k + 2 * π * l / k) =
          -(π / m + 2 * π * ((j + l : ℤ) : ℝ) / k) := by
        simp only [α]; push_cast; field_simp; ring
      rw [this, cos_neg]; exact cos_gap m k (j + l) hk hkm
    · have : 2 * (π / m) - (α + 2 * π * j / k) - (α + π / k + 2 * π * l / k) =
          π / m + 2 * π * ((-(j + l) : ℤ) : ℝ) / k := by
        simp only [α]; push_cast; field_simp; ring
      rw [this]; exact cos_gap m k (-(j + l)) hk hkm
  calc a * cos _ ≤ a * cos (π / m) := mul_le_mul_of_nonneg_left hc ha
    _ ≤ cos (π / k) := hA

/-- **The bisector placement:** the regular `k`-gon with a vertex on the bisector of the two axes
(`α = π/(2m)`) is turned by `π/m` under each reflection, so it is invariant whenever
`a·cos(π/k − π/m) ≤ cos(π/k)`. For `m > 2k` this is the better placement. -/
theorem polygon_invariant_bisector (m k : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) (a : ℝ) (ha : 0 ≤ a)
    (hA : a * cos (π / k - π / m) ≤ cos (π / k)) (j l : ℤ) (β : ℝ) (hβ : β = 0 ∨ β = π / m) :
    let α := π / (2 * m)
    let x := refl β (v (α + 2 * π * j / k))
    let n := v (α + π / k + 2 * π * l / k)
    n.1 * (a * x.1) + n.2 * (a * x.2) ≤ cos (π / k) := by
  intro α x n
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk0' : (k : ℝ) ≠ 0 := hk0.ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hpm : π / m ≤ π / k := div_le_div_of_nonneg_left pi_pos.le hk0 hkm'
  have hc0 : 0 ≤ π / k - π / m := by linarith
  have hpm0 : 0 ≤ π / m := by have := pi_pos; positivity
  have hc1 : π / k - π / m ≤ π / k := by linarith
  have e : n.1 * (a * x.1) + n.2 * (a * x.2) = a * (x.1 * n.1 + x.2 * n.2) := by ring
  rw [e]
  simp only [x, n, refl_v, dot_v]
  have hc : cos (2 * β - (α + 2 * π * j / k) - (α + π / k + 2 * π * l / k)) ≤
      cos (π / k - π / m) := by
    rcases hβ with rfl | rfl
    · have : 2 * 0 - (α + 2 * π * j / k) - (α + π / k + 2 * π * l / k) =
          (π / k - π / m) + 2 * π * ((-(j + l + 1) : ℤ) : ℝ) / k := by
        simp only [α]; push_cast; field_simp; ring
      rw [this]; exact cos_gap_c k _ _ (by omega) hc0 hc1
    · have : 2 * (π / m) - (α + 2 * π * j / k) - (α + π / k + 2 * π * l / k) =
          -((π / k - π / m) + 2 * π * ((j + l : ℤ) : ℝ) / k) := by
        simp only [α]; push_cast; field_simp; ring
      rw [this, cos_neg]; exact cos_gap_c k _ _ (by omega) hc0 hc1
  calc a * cos _ ≤ a * cos (π / k - π / m) := mul_le_mul_of_nonneg_left hc ha
    _ ≤ cos (π / k) := hA

/-- **At the threshold the memory invariant is the index:**
`a = cos(π/k)/cos(π/m)` gives `2a²(1 + cos(2π/m)) = 4cos²(π/k)`. -/
theorem index_at_threshold (m k : ℝ) (hm : cos (π / m) ≠ 0) :
    2 * (cos (π / k) / cos (π / m)) ^ 2 * (1 + cos (2 * π / m)) = 4 * cos (π / k) ^ 2 := by
  have : cos (2 * π / m) = 2 * cos (π / m) ^ 2 - 1 := by
    rw [show 2 * π / m = 2 * (π / m) by ring, cos_two_mul]
  rw [this]; field_simp; ring

/-- **At the bisector threshold** `a = cos(π/k)/cos(π/k − π/m)`,
`2a²(1 + cos(2π/m)) = 4cos²(π/k)·cos²(π/m)/cos²(π/k − π/m)`. -/
theorem index_bisector (m k : ℝ) :
    2 * (cos (π / k) / cos (π / k - π / m)) ^ 2 * (1 + cos (2 * π / m)) =
      4 * cos (π / k) ^ 2 * cos (π / m) ^ 2 / cos (π / k - π / m) ^ 2 := by
  have : cos (2 * π / m) = 2 * cos (π / m) ^ 2 - 1 := by
    rw [show 2 * π / m = 2 * (π / m) by ring, cos_two_mul]
  rw [this]; field_simp; ring

end ObeliskV6.Analysis.Information.MemoryPolygon
