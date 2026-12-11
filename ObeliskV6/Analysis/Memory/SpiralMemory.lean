import Mathlib
import ObeliskV6.Analysis.Memory.SpiralCited

/-!
# The classical cost of a continuous spiral

Mathlib, over `ℝ`. After BM-002 (sequential memory), branch-gaps item 77 in continuous time. The
response mode `v(t) = v(0) e^{−γt} R(ωt)`, `γ > 0`, `ω ≠ 0`, is generated on the plane by
`v ↦ −γ v + ω v^⊥`. A classical model is a time-homogeneous Markov chain on `k` states: a generator
`Q` (off-diagonal rates nonnegative, rows summing to zero), so `e^{tQ}` is a semigroup of stochastic
matrices, divisible at every time.

**Proved.**
* `polygon_carries`: on the vertices `V_j = (cos jδ, sin jδ)`, `δ = 2π/k`, of the regular `k`-gon,
  the cycle generator `Q = q₊ (C − I) + q₋ (C⁻¹ − I)` with
  `q± = (γ/(1 − cos δ) ± ω/sin δ)/2` carries the spiral: `Σ_l Q_{jl} V_l = −γ V_j + ω V_j^⊥`.
* `polygon_generator`: `Q` has rows summing to zero, and its rates are nonnegative exactly when
  `|ω|/γ ≤ cot (π/k)` (`rates_nonneg_iff`).
* `cot_iff`: for `k ≥ 3`, `|ω|/γ ≤ cot (π/k)` exactly when `k ≥ π / arctan (γ/|ω|)`; so the least
  such `k ≥ 3` is `max {3, ⌈π / arctan (γ/|ω|)⌉}`, BM-002's formula (2).
* `states_ge_of_sector`: a `k`-state generator with eigenvalue `−γ + iω` has `k ≥ π / arctan (γ/|ω|)`,
  given the stochastic sector inequality `GeneratorSector k`.

**Cited, not proved.** `GeneratorSector k`: every eigenvalue `−a + ib` of a `k`-state Markov
generator has `|b| ≤ a cot (π/k)`. E. B. Davies, *Embeddable Markov Matrices*, arXiv:1001.1693v1
(2010), proof of Theorem 9, equations (5)–(6), for `C − I` with `C` stochastic, attributed there to
Dmitriev–Dynkin within Karpelevich's theory; a generator `Q` is `c (C − I)` for a stochastic `C`.
Not built here: BM-002's spectral inheritance (an exactly reproduced response exponent is an
eigenvalue of the model's generator).
-/

namespace ObeliskV6.Analysis.Memory.SpiralMemory

open Real ObeliskV6.Analysis.Memory.SpiralCited

noncomputable section

/-- The vertex `j` of the regular `k`-gon. -/
def vert (k : ℕ) (j : ℕ) : ℝ × ℝ := (cos (j * (2 * π / k)), sin (j * (2 * π / k)))

theorem vert_mod (k j : ℕ) (hk : 0 < k) : vert k (j % k) = vert k j := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hdm := Nat.mod_add_div j k
  generalize j / k = n at hdm
  have h : ((j % k : ℕ) : ℝ) = (j : ℝ) - k * n := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast hdm
  have e : ((j % k : ℕ) : ℝ) * (2 * π / k) = (j : ℝ) * (2 * π / k) - ((n : ℤ) : ℝ) * (2 * π) := by
    rw [h, Int.cast_natCast]; field_simp
  simp only [vert, e, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

/-- The cycle generator on `k` states: rate `q₊` to `j + 1`, `q₋` to `j − 1`. -/
def gen (k : ℕ) [NeZero k] (qp qm : ℝ) (j l : Fin k) : ℝ :=
  (if l = j + 1 then qp else 0) + (if l = j - 1 then qm else 0) - (if l = j then qp + qm else 0)

theorem gen_rows (k : ℕ) [NeZero k] (qp qm : ℝ) (j : Fin k) : ∑ l, gen k qp qm j l = 0 := by
  simp [gen, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem gen_offdiag (k : ℕ) [NeZero k] (qp qm : ℝ) (hp : 0 ≤ qp) (hm : 0 ≤ qm) (j l : Fin k)
    (hjl : l ≠ j) : 0 ≤ gen k qp qm j l := by
  simp only [gen, hjl, ↓reduceIte, sub_zero]
  split_ifs <;> linarith

theorem vert_fin (k : ℕ) [NeZero k] (j : Fin k) (n : ℕ) (h : (j : ℕ) = n % k) :
    vert k j = vert k n := by
  rw [h, vert_mod k n (Nat.pos_of_ne_zero (NeZero.ne k))]

/-- **The polygon carries the spiral.** -/
theorem polygon_carries (k : ℕ) [NeZero k] (hk : 3 ≤ k) (γ ω : ℝ) (j : Fin k) :
    let δ := 2 * π / k
    let qp := (γ / (1 - cos δ) + ω / sin δ) / 2
    let qm := (γ / (1 - cos δ) - ω / sin δ) / 2
    (∑ l, gen k qp qm j l * (vert k l).1, ∑ l, gen k qp qm j l * (vert k l).2) =
      (-γ * (vert k j).1 - ω * (vert k j).2, -γ * (vert k j).2 + ω * (vert k j).1) := by
  intro δ qp qm
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < π := by
    simp only [δ]; rw [div_lt_iff₀ hk0]; have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [pi_pos]
  have hs : sin δ ≠ 0 := (sin_pos_of_pos_of_lt_pi hδ0 hδ1).ne'
  have hc : 1 - cos δ ≠ 0 := by
    have : cos δ < 1 := by
      rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl hδ1.le hδ0
    linarith
  -- the three neighbours
  have hp : vert k (j + 1 : Fin k) = vert k ((j : ℕ) + 1) := vert_fin k _ _ (by simp [Fin.val_add])
  have hm : vert k (j - 1 : Fin k) = vert k ((j : ℕ) + (k - 1)) := vert_fin k _ _ (by
    simp [Fin.sub_def, Nat.add_comm]
    rcases Nat.lt_or_ge 1 k with h | h
    · rw [Nat.mod_eq_of_lt h]
    · omega)
  set θ := (j : ℝ) * δ with hθ
  have v0 : vert k (j : ℕ) = (cos θ, sin θ) := rfl
  have vp : vert k ((j : ℕ) + 1) = (cos (θ + δ), sin (θ + δ)) := by
    simp only [vert, θ, δ]; push_cast; ring_nf
  have vm : vert k ((j : ℕ) + (k - 1)) = (cos (θ - δ), sin (θ - δ)) := by
    simp only [vert]
    have e : (((j : ℕ) + (k - 1) : ℕ) : ℝ) * (2 * π / k) = (θ - δ) + 2 * π := by
      push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; simp only [θ, δ]; field_simp; ring
    rw [e, cos_add_two_pi, sin_add_two_pi]
  have sum1 : ∀ f : Fin k → ℝ, ∑ l, gen k qp qm j l * f l =
      qp * f (j + 1) + qm * f (j - 1) - (qp + qm) * f j := by
    intro f
    simp only [gen, add_mul, sub_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum1, sum1, hp, hm, vp, vm, show vert k j = vert k (j : ℕ) from rfl, v0]
  simp only [qp, qm, cos_add, cos_sub, sin_add, sin_sub]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

/-- `Q` is a generator: rows sum to zero, and off the diagonal the rates are nonnegative when
`q± ≥ 0`. -/
theorem polygon_generator (k : ℕ) [NeZero k] (qp qm : ℝ) (hp : 0 ≤ qp) (hm : 0 ≤ qm) :
    (∀ j, ∑ l, gen k qp qm j l = 0) ∧ ∀ j l, l ≠ j → 0 ≤ gen k qp qm j l :=
  ⟨gen_rows k qp qm, fun j l h => gen_offdiag k qp qm hp hm j l h⟩

/-- **The rates are nonnegative exactly in the sector.** For `k ≥ 3` and `γ > 0`:
`q± ≥ 0` exactly when `|ω| sin (π/k) ≤ γ cos (π/k)`, that is `|ω|/γ ≤ cot (π/k)`. -/
theorem rates_nonneg_iff (k : ℕ) (hk : 3 ≤ k) (γ ω : ℝ) :
    let δ := 2 * π / k
    (0 ≤ (γ / (1 - cos δ) + ω / sin δ) / 2 ∧ 0 ≤ (γ / (1 - cos δ) - ω / sin δ) / 2) ↔
      |ω| * sin (π / k) ≤ γ * cos (π / k) := by
  intro δ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set h := π / k with hh
  have hδ : δ = 2 * h := by simp only [δ, hh]; ring
  have h0 : 0 < h := by positivity
  have h1 : h < π / 2 := by
    simp only [hh]; rw [div_lt_div_iff₀ hk0 (by norm_num)]; nlinarith [pi_pos]
  have sh : 0 < sin h := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have e1 : sin δ = 2 * sin h * cos h := by rw [hδ, sin_two_mul]
  have e2 : 1 - cos δ = 2 * sin h ^ 2 := by rw [hδ, cos_two_mul]; nlinarith [sin_sq_add_cos_sq h]
  have p1 : 0 < sin δ := by rw [e1]; positivity
  have p2 : 0 < 1 - cos δ := by rw [e2]; positivity
  -- `q± ≥ 0` ⟺ `|ω|/sin δ ≤ γ/(1 − cos δ)` ⟺ `|ω| (1 − cos δ) ≤ γ sin δ`
  have key : (0 ≤ (γ / (1 - cos δ) + ω / sin δ) / 2 ∧ 0 ≤ (γ / (1 - cos δ) - ω / sin δ) / 2) ↔
      |ω| * (1 - cos δ) ≤ γ * sin δ := by
    have : |ω| / sin δ ≤ γ / (1 - cos δ) ↔ |ω| * (1 - cos δ) ≤ γ * sin δ := by
      rw [div_le_div_iff₀ p1 p2]
    rw [← this, show |ω| / sin δ = |ω / sin δ| by rw [abs_div, abs_of_pos p1]]
    constructor
    · rintro ⟨k1, k2⟩; exact abs_le.2 ⟨by linarith, by linarith⟩
    · intro hab; obtain ⟨k1, k2⟩ := abs_le.1 hab; constructor <;> linarith
  rw [key, e1, e2]
  constructor
  · intro hle
    have : 2 * sin h * (|ω| * sin h) ≤ 2 * sin h * (γ * cos h) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  · intro hle
    nlinarith

/-- **The sector condition as a count.** For `k ≥ 3`, `γ > 0`, `ω ≠ 0`:
`|ω| sin (π/k) ≤ γ cos (π/k)` (that is `|ω|/γ ≤ cot (π/k)`) exactly when `k ≥ π / arctan (γ/|ω|)`, so
the least such `k ≥ 3` is `max {3, ⌈π / arctan (γ/|ω|)⌉}`. -/
theorem cot_iff (k : ℕ) (hk : 3 ≤ k) (γ ω : ℝ) (hγ : 0 < γ) (hω : ω ≠ 0) :
    |ω| * sin (π / k) ≤ γ * cos (π / k) ↔ π / arctan (γ / |ω|) ≤ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : 0 < |ω| := abs_pos.2 hω
  set h := π / k with hh
  have h0 : 0 < h := by positivity
  have h1 : h < π / 2 := by
    simp only [hh]; rw [div_lt_div_iff₀ hk0 (by norm_num)]; nlinarith [pi_pos]
  have ch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hA : 0 < arctan (γ / |ω|) := arctan_pos.2 (div_pos hγ hw)
  -- `|ω| sin h ≤ γ cos h ⟺ tan h ≤ γ/|ω| ⟺ h ≤ arctan (γ/|ω|)`
  have step1 : |ω| * sin h ≤ γ * cos h ↔ tan h ≤ γ / |ω| := by
    rw [tan_eq_sin_div_cos, div_le_div_iff₀ ch hw]; constructor <;> intro t <;> linarith
  have step2 : tan h ≤ γ / |ω| ↔ h ≤ arctan (γ / |ω|) := by
    conv_rhs => rw [← arctan_tan (by linarith : -(π / 2) < h) h1]
    exact arctan_strictMono.le_iff_le.symm
  rw [step1, step2, hh, div_le_iff₀ hk0, div_le_iff₀ hA]
  constructor <;> intro t <;> linarith [mul_comm (arctan (γ / |ω|)) (k : ℝ)]

/-- The least `k ≥ 3` in the sector is `max {3, ⌈π / arctan (γ/|ω|)⌉}`. -/
theorem least_count (k : ℕ) (hk : 3 ≤ k) (γ ω : ℝ) (hγ : 0 < γ) (hω : ω ≠ 0) :
    |ω| * sin (π / k) ≤ γ * cos (π / k) ↔ max 3 ⌈π / arctan (γ / |ω|)⌉₊ ≤ k := by
  rw [cot_iff k hk γ ω hγ hω, max_le_iff, Nat.ceil_le]
  exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩

/-- **The lower bound, from the sector inequality.** A `k`-state generator (`k ≥ 3`) with the
spiral's exponent `−γ + iω` as an eigenvalue has `k ≥ π / arctan (γ/|ω|)`. -/
theorem states_ge_of_sector (k : ℕ) (hk : 3 ≤ k) (hsec : GeneratorSector k) (γ ω : ℝ)
    (hγ : 0 < γ) (hω : ω ≠ 0) (Q : Fin k → Fin k → ℝ) (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 0) (w : Fin k → ℂ) (hw : w ≠ 0)
    (hev : ∀ i, ∑ j, (Q i j : ℂ) * w j = ((-γ : ℂ) + ω * Complex.I) * w i) :
    π / arctan (γ / |ω|) ≤ k :=
  (cot_iff k hk γ ω hγ hω).1 (hsec Q hQ hQ1 γ ω w hw hev)

end

end ObeliskV6.Analysis.Memory.SpiralMemory
