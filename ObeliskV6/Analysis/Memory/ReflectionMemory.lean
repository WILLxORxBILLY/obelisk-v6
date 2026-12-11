import Mathlib

/-!
# Two reflections that are cheap alone and cost many states together

Mathlib, over `ℝ`. Branch-gaps item 77. The process lives on the disk `t = 1` of the cone; a
classical model has `n` states, each with a mean point in the plane, and a gate is carried by a
column-stochastic table when the mean of every column after the table is the gate applied to that
column's mean (`Carries`). Every table here is stochastic; a product of two of them is again
stochastic (`tmul_col`).

**Proved.**
* `states_ge`: if one stochastic table carries a rotation by `θ` with `cos (kθ) ≠ 1` for
  `0 < k < m`, and some state has a nonzero mean, then there are at least `m` states. A state of
  largest norm can only be sent onto states of that same norm (strict convexity of the squared
  norm, `mixture_extreme`), so its orbit under the rotation consists of states, and the first `m`
  points of the orbit are distinct.
* `refl_refl`: reflecting across the `X` axis and then across the axis at angle `φ` is the rotation
  by `2φ`.
* `two_reflections`: one model carrying the reflections across the `X` axis and across the axis at
  `π/m` has at least `m` states.
* `one_reflection_three`: either reflection alone is carried by a permutation of the three vertices
  of an inscribed triangle with a vertex on its axis.
* `polygon_carries`, `two_reflections_exact`: the regular `m`-gon carries both reflections by the
  permutations `j ↦ −j` and `j ↦ 1 − j`, so `m` states are exactly enough.

Not built here: the damped version (two reflections at `45°` damped by `√3/2`, three states each and
four together), the continuous-time law `k = min {k ≥ 3 : |ω|/γ ≤ cot (π/k)}`, and the robust
16-entry certificate.
-/

namespace ObeliskV6.Analysis.Memory.ReflectionMemory

open Real Finset

noncomputable section

/-! ## 1. A rotation of finite order on the means forces as many states as its order -/

/-- The rotation by `θ`. -/
def rot (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * cos θ - p.2 * sin θ, p.1 * sin θ + p.2 * cos θ)

def nsq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

theorem nsq_rot (θ : ℝ) (p : ℝ × ℝ) : nsq (rot θ p) = nsq p := by
  simp only [nsq, rot]; nlinarith [sin_sq_add_cos_sq θ]

theorem rot_add (θ φ : ℝ) (p : ℝ × ℝ) : rot θ (rot φ p) = rot (θ + φ) p := by
  simp only [rot, cos_add, sin_add]; ext <;> simp only <;> ring

theorem rot_zero (p : ℝ × ℝ) : rot 0 p = p := by simp [rot]

/-- A rotation by `φ` with `cos φ ≠ 1` fixes only the origin. -/
theorem rot_fix (φ : ℝ) (hφ : cos φ ≠ 1) (p : ℝ × ℝ) (h : rot φ p = p) : p = 0 := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [rot] at h1 h2
  have hd : 0 < (cos φ - 1) ^ 2 + sin φ ^ 2 := by
    have : (cos φ - 1) ^ 2 > 0 := by
      have : cos φ - 1 ≠ 0 := sub_ne_zero.2 hφ
      positivity
    nlinarith [sq_nonneg (sin φ)]
  have ex : ((cos φ - 1) ^ 2 + sin φ ^ 2) * p.1 = 0 := by linear_combination (cos φ - 1) * h1 + sin φ * h2
  have ey : ((cos φ - 1) ^ 2 + sin φ ^ 2) * p.2 = 0 := by linear_combination -(sin φ) * h1 + (cos φ - 1) * h2
  ext
  · exact (mul_eq_zero.1 ex).resolve_left hd.ne'
  · exact (mul_eq_zero.1 ey).resolve_left hd.ne'

/-- **Strict convexity of the squared norm.** A mixture of points of squared norm at most `M` that
itself has squared norm `M` equals every point it puts weight on. -/
theorem mixture_extreme {n : ℕ} (p : Fin n → ℝ × ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (M : ℝ) (hM : ∀ i, nsq (p i) ≤ M) (q : ℝ × ℝ)
    (hq : q = (∑ i, w i * (p i).1, ∑ i, w i * (p i).2)) (hqM : nsq q = M) (i : Fin n)
    (hi : 0 < w i) : p i = q := by
  -- `Σ wᵢ |pᵢ − q|² = Σ wᵢ |pᵢ|² − |q|² ≤ 0`
  have key : ∑ k, w k * nsq (p k - q) = ∑ k, w k * nsq (p k) - nsq q := by
    have e1 : ∑ k, w k * (p k).1 = q.1 := by rw [hq]
    have e2 : ∑ k, w k * (p k).2 = q.2 := by rw [hq]
    have expand : ∀ k, w k * nsq (p k - q) = w k * nsq (p k) - 2 * q.1 * (w k * (p k).1) -
        2 * q.2 * (w k * (p k).2) + (q.1 ^ 2 + q.2 ^ 2) * w k := by
      intro k; simp only [nsq, Prod.fst_sub, Prod.snd_sub]; ring
    rw [Finset.sum_congr rfl (fun k _ => expand k)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [e1, e2, h1]; simp only [nsq]; ring
  have le : ∑ k, w k * nsq (p k) ≤ M := by
    calc ∑ k, w k * nsq (p k) ≤ ∑ k, w k * M :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM k) (hw k)
      _ = M := by rw [← Finset.sum_mul, h1, one_mul]
  have nn : ∀ k, 0 ≤ w k * nsq (p k - q) := fun k =>
    mul_nonneg (hw k) (by simp only [nsq]; positivity)
  have zero : ∑ k, w k * nsq (p k - q) = 0 := le_antisymm (by rw [key, hqM]; linarith)
    (Finset.sum_nonneg fun k _ => nn k)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => nn k).1 zero i (mem_univ i)
  have : nsq (p i - q) = 0 := (mul_eq_zero.1 hz).resolve_left hi.ne'
  simp only [nsq, Prod.fst_sub, Prod.snd_sub] at this
  have a : (p i).1 - q.1 = 0 := by nlinarith [sq_nonneg ((p i).1 - q.1), sq_nonneg ((p i).2 - q.2)]
  have b : (p i).2 - q.2 = 0 := by nlinarith [sq_nonneg ((p i).1 - q.1), sq_nonneg ((p i).2 - q.2)]
  ext <;> linarith

/-- **A rotation carried by one stochastic table forces as many states as its order.** If the
means `p` of `n` states are not all zero and a column-stochastic `T` carries the rotation by `θ`
(`Σᵢ Tᵢⱼ pᵢ = rot θ (pⱼ)`), and `cos (kθ) ≠ 1` for `0 < k < m`, then `n ≥ m`. -/
theorem states_ge {n : ℕ} (m : ℕ) (θ : ℝ) (p : Fin n → ℝ × ℝ) (T : Fin n → Fin n → ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hT1 : ∀ j, ∑ i, T i j = 1)
    (hcarry : ∀ j, rot θ (p j) = (∑ i, T i j * (p i).1, ∑ i, T i j * (p i).2))
    (hθ : ∀ k : ℕ, 0 < k → k < m → cos (k * θ) ≠ 1) (hp : ∃ j, p j ≠ 0) : m ≤ n := by
  obtain ⟨j1, hj1⟩ := hp
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨j1, mem_univ _⟩
  set M := (univ : Finset (Fin n)).sup' hne (fun j => nsq (p j))
  have hM : ∀ i, nsq (p i) ≤ M := fun i => le_sup' (fun j => nsq (p j)) (mem_univ i)
  obtain ⟨j0, -, hj0⟩ := exists_mem_eq_sup' hne (fun j => nsq (p j))
  -- a point of largest norm is sent by the rotation onto a point of largest norm
  have step : ∀ j, nsq (p j) = M → ∃ i, p i = rot θ (p j) := by
    intro j hj
    obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < T i j := by
      by_contra h; push Not at h
      have : ∑ i, T i j ≤ 0 := Finset.sum_nonpos fun i _ => h i (mem_univ i)
      rw [hT1] at this; norm_num at this
    exact ⟨i, mixture_extreme p (fun i => T i j) (fun i => hT i j) (hT1 j) M hM _ (hcarry j)
      (by rw [nsq_rot]; exact hj) i hi⟩
  -- the orbit of a point of largest norm
  have orbit : ∀ k : ℕ, ∃ i, p i = rot (k * θ) (p j0) := by
    intro k
    induction k with
    | zero => exact ⟨j0, by simp [rot_zero]⟩
    | succ k ih =>
      obtain ⟨i, hi⟩ := ih
      have hiM : nsq (p i) = M := by rw [hi, nsq_rot]; exact hj0.symm
      obtain ⟨i', hi'⟩ := step i hiM
      refine ⟨i', ?_⟩
      rw [hi', hi, rot_add]; congr 1; push_cast; ring
  choose f hf using orbit
  have hp0 : p j0 ≠ 0 := by
    intro h0
    have : M = 0 := by
      have e : M = nsq (p j0) := hj0
      rw [e, h0]; simp [nsq]
    apply hj1
    have h := hM j1; rw [this] at h
    have a : (p j1).1 = 0 := by simp only [nsq] at h; nlinarith [sq_nonneg (p j1).1, sq_nonneg (p j1).2]
    have b : (p j1).2 = 0 := by simp only [nsq] at h; nlinarith [sq_nonneg (p j1).1, sq_nonneg (p j1).2]
    ext <;> simp [a, b]
  -- the first `m` points of the orbit are distinct states
  have inj : Function.Injective (fun k : Fin m => f k) := by
    intro k l hkl
    simp only at hkl
    by_contra hne'
    have hkl' : (k : ℕ) ≠ l := fun h => hne' (Fin.ext h)
    rcases lt_or_gt_of_ne hkl' with h | h
    · have e : rot ((l : ℕ) * θ) (p j0) = rot ((k : ℕ) * θ) (p j0) := by rw [← hf, ← hf, hkl]
      have e2 : rot (((l : ℕ) - (k : ℕ) : ℕ) * θ) (p j0) = p j0 := by
        have := congrArg (rot (-((k : ℕ) * θ))) e
        rw [rot_add, rot_add] at this
        rw [show (-((k : ℕ) * θ) + (k : ℕ) * θ) = 0 by ring, rot_zero] at this
        rw [← this]; congr 1; push_cast [Nat.cast_sub h.le]; ring
      exact hp0 (rot_fix _ (hθ _ (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le _ _) l.2)) _ e2)
    · have e : rot ((k : ℕ) * θ) (p j0) = rot ((l : ℕ) * θ) (p j0) := by rw [← hf, ← hf, hkl]
      have e2 : rot (((k : ℕ) - (l : ℕ) : ℕ) * θ) (p j0) = p j0 := by
        have := congrArg (rot (-((l : ℕ) * θ))) e
        rw [rot_add, rot_add] at this
        rw [show (-((l : ℕ) * θ) + (l : ℕ) * θ) = 0 by ring, rot_zero] at this
        rw [← this]; congr 1; push_cast [Nat.cast_sub h.le]; ring
      exact hp0 (rot_fix _ (hθ _ (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le _ _) k.2)) _ e2)
  simpa using Fintype.card_le_of_injective _ inj

/-! ## 2. Two reflections compose to a rotation; the composite table is still stochastic -/

/-- The linear map with matrix `[[a, b], [c, d]]`. -/
def lin (a b c d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (a * p.1 + b * p.2, c * p.1 + d * p.2)

/-- A table `T` carries the linear map `L` on the means `p`: the mean of column `j` after `T` is
`L (p j)`. -/
def Carries {n : ℕ} (p : Fin n → ℝ × ℝ) (T : Fin n → Fin n → ℝ) (L : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ j, L (p j) = (∑ i, T i j * (p i).1, ∑ i, T i j * (p i).2)

/-- The product of two tables. -/
def tmul {n : ℕ} (S T : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ := fun i j => ∑ k, S i k * T k j

theorem tmul_nonneg {n : ℕ} (S T : Fin n → Fin n → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hT : ∀ i j, 0 ≤ T i j) (i j : Fin n) : 0 ≤ tmul S T i j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hS i k) (hT k j)

theorem tmul_col {n : ℕ} (S T : Fin n → Fin n → ℝ) (hS : ∀ j, ∑ i, S i j = 1)
    (hT : ∀ j, ∑ i, T i j = 1) (j : Fin n) : ∑ i, tmul S T i j = 1 := by
  simp only [tmul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hS, one_mul, hT]

/-- Carrying composes. -/
theorem carries_comp {n : ℕ} (p : Fin n → ℝ × ℝ) (S T : Fin n → Fin n → ℝ) (a b c d : ℝ)
    (L : ℝ × ℝ → ℝ × ℝ) (hT : Carries p T L) (hS : Carries p S (lin a b c d)) :
    Carries p (tmul S T) (lin a b c d ∘ L) := by
  intro j
  have h1 : ∀ k, a * (p k).1 + b * (p k).2 = ∑ i, S i k * (p i).1 := fun k =>
    congrArg Prod.fst (hS k)
  have h2 : ∀ k, c * (p k).1 + d * (p k).2 = ∑ i, S i k * (p i).2 := fun k =>
    congrArg Prod.snd (hS k)
  have key : ∀ (x : Fin n → ℝ) (e f : ℝ), (∀ k, e * (p k).1 + f * (p k).2 = ∑ i, S i k * x i) →
      e * (∑ k, T k j * (p k).1) + f * (∑ k, T k j * (p k).2) = ∑ i, tmul S T i j * x i := by
    intro x e f hx
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have : ∀ i, tmul S T i j * x i = ∑ k, T k j * (S i k * x i) := by
      intro i; simp only [tmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← hx k]; ring
  simp only [Function.comp, hT j, lin]
  ext
  · exact key (fun i => (p i).1) a b h1
  · exact key (fun i => (p i).2) c d h2

/-! ## 3. Two reflections: each is cheap, together they cost the order of their product -/

/-- The reflection across the line through the origin at angle `φ`. -/
def refl (φ : ℝ) : ℝ × ℝ → ℝ × ℝ := lin (cos (2 * φ)) (sin (2 * φ)) (sin (2 * φ)) (-cos (2 * φ))

/-- Reflecting across the `X` axis and then across the axis at angle `φ` rotates by `2φ`. -/
theorem refl_refl (φ : ℝ) (p : ℝ × ℝ) : refl φ (refl 0 p) = rot (2 * φ) p := by
  simp only [refl, lin, rot, mul_zero, cos_zero, sin_zero]; ext <;> simp only <;> ring

theorem cos_ne_one (m k : ℕ) (hk : 0 < k) (hkm : k < m) : cos (k * (2 * π / m)) ≠ 1 := by
  intro h
  obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).1 h
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hkm)
  have e : (k : ℝ) = z * m := by
    field_simp at hz
    nlinarith [Real.pi_pos]
  have e' : (k : ℤ) = z * m := by exact_mod_cast e
  have hz0 : 0 < z := by
    by_contra h0; push Not at h0
    have : (k : ℤ) ≤ 0 := by rw [e']; exact mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
    omega
  have : (m : ℤ) ≤ k := by rw [e']; nlinarith
  omega

/-- **Two reflections whose product has order `m` cost at least `m` states together.** If one
`n`-state model carries the reflection across the `X` axis by one stochastic table and the
reflection across the axis at `π/m` by another, and some state has a nonzero mean, then `m ≤ n`. -/
theorem two_reflections {n : ℕ} (m : ℕ) (p : Fin n → ℝ × ℝ) (TA TB : Fin n → Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ TA i j) (hA1 : ∀ j, ∑ i, TA i j = 1)
    (hB : ∀ i j, 0 ≤ TB i j) (hB1 : ∀ j, ∑ i, TB i j = 1)
    (cA : Carries p TA (refl 0)) (cB : Carries p TB (refl (π / m))) (hp : ∃ j, p j ≠ 0) :
    m ≤ n := by
  have c := carries_comp p TB TA _ _ _ _ (refl 0) cA cB
  refine states_ge m (2 * π / m) p (tmul TB TA) (tmul_nonneg _ _ hB hA) (tmul_col _ _ hB1 hA1)
    (fun j => ?_) (fun k hk hkm => cos_ne_one m k hk hkm) hp
  rw [← c j]
  have := refl_refl (π / m) (p j)
  simp only [Function.comp]
  change rot (2 * π / m) (p j) = refl (π / m) (refl 0 (p j))
  rw [this]; congr 1; ring

/-- The point at angle `α` on the circle of radius `R`. -/
def vtx (R α : ℝ) : ℝ × ℝ := (R * cos α, R * sin α)

theorem refl_vtx (φ R α : ℝ) : refl φ (vtx R α) = vtx R (2 * φ - α) := by
  simp only [refl, lin, vtx, cos_sub, sin_sub]; ext <;> simp only <;> ring

theorem vtx_periodic (R α : ℝ) (z : ℤ) : vtx R (α - z * (2 * π)) = vtx R α := by
  simp only [vtx, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

/-- The permutation table that sends state `j` to state `σ j`. -/
def perm {n : ℕ} (σ : Fin n → Fin n) : Fin n → Fin n → ℝ := fun i j => if i = σ j then 1 else 0

theorem perm_nonneg {n : ℕ} (σ : Fin n → Fin n) (i j : Fin n) : 0 ≤ perm σ i j := by
  unfold perm; split_ifs <;> norm_num

theorem perm_col {n : ℕ} (σ : Fin n → Fin n) (j : Fin n) : ∑ i, perm σ i j = 1 := by
  simp [perm]

theorem perm_carries {n : ℕ} (σ : Fin n → Fin n) (p : Fin n → ℝ × ℝ) (L : ℝ × ℝ → ℝ × ℝ)
    (h : ∀ j, L (p j) = p (σ j)) : Carries p (perm σ) L := by
  intro j; rw [h j]; simp [perm]

/-- **One reflection costs three states.** The triangle inscribed in the circle of radius `R` with a
vertex on the axis at angle `φ` carries the reflection across that axis by a permutation. -/
theorem one_reflection_three (R φ : ℝ) :
    let p : Fin 3 → ℝ × ℝ := ![vtx R φ, vtx R (φ + 2 * π / 3), vtx R (φ - 2 * π / 3)]
    Carries p (perm ![0, 2, 1]) (refl φ) := by
  intro p
  apply perm_carries
  intro j
  fin_cases j <;> simp [p] <;> rw [refl_vtx] <;> congr 1 <;> ring

/-- The vertex `j` of the regular `m`-gon of radius `R`. -/
def gon (m : ℕ) (R : ℝ) (j : ℕ) : ℝ × ℝ := vtx R (2 * π * j / m)

theorem gon_neg (m : ℕ) (hm : 0 < m) (R : ℝ) (j : ℕ) (hj : j < m) :
    gon m R ((m - j) % m) = vtx R (2 * 0 - 2 * π * j / m) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; simp [gon]
  · rw [Nat.mod_eq_of_lt (by omega), gon]
    have : 2 * π * ((m - j : ℕ) : ℝ) / m = (2 * 0 - 2 * π * j / m) - (-1 : ℤ) * (2 * π) := by
      push_cast [Nat.cast_sub hj.le]; field_simp; ring
    rw [this, vtx_periodic]

theorem gon_one_sub (m : ℕ) (hm : 1 < m) (R : ℝ) (j : ℕ) (hj : j < m) :
    gon m R ((m + 1 - j) % m) = vtx R (2 * (π / m) - 2 * π * j / m) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rcases Nat.lt_or_ge 1 j with h1 | h1
  · rw [Nat.mod_eq_of_lt (by omega), gon]
    have : 2 * π * ((m + 1 - j : ℕ) : ℝ) / m =
        (2 * (π / m) - 2 * π * j / m) - (-1 : ℤ) * (2 * π) := by
      push_cast [Nat.cast_sub (show j ≤ m + 1 by omega)]; field_simp; ring
    rw [this, vtx_periodic]
  · have : (m + 1 - j) % m = 1 - j := by
      rcases Nat.lt_or_ge j 1 with h | h
      · have : j = 0 := by omega
        subst this; simp [Nat.add_mod_left, Nat.mod_eq_of_lt hm]
      · have : j = 1 := by omega
        subst this; simp
    rw [this, gon]
    congr 1
    rcases Nat.lt_or_ge j 1 with h | h
    · have : j = 0 := by omega
      subst this; simp; field_simp
    · have : j = 1 := by omega
      subst this; simp; ring

/-- **The `m`-gon attains it.** On the `m` vertices of a regular polygon, the reflection across the
`X` axis is the permutation `j ↦ −j` and the reflection across the axis at `π/m` is `j ↦ 1 − j`. -/
theorem polygon_carries (m : ℕ) (hm : 1 < m) (R : ℝ) :
    Carries (fun j : Fin m => gon m R j)
        (perm fun j => ⟨(m - j) % m, Nat.mod_lt _ (by omega)⟩) (refl 0) ∧
      Carries (fun j : Fin m => gon m R j)
        (perm fun j => ⟨(m + 1 - j) % m, Nat.mod_lt _ (by omega)⟩) (refl (π / m)) := by
  constructor
  · apply perm_carries; intro j
    simp only [gon, refl_vtx]
    exact (gon_neg m (by omega) R j j.2).symm
  · apply perm_carries; intro j
    simp only [gon, refl_vtx]
    exact (gon_one_sub m hm R j j.2).symm

/-- **Exactly `m` states.** Two reflections at angle `π/m`, carried together on a model whose
states do not all sit at the centre, need at least `m` states, and the regular `m`-gon carries both
with `m` states. -/
theorem two_reflections_exact (m : ℕ) (hm : 1 < m) (R : ℝ) (hR : R ≠ 0) :
    (∀ (n : ℕ) (p : Fin n → ℝ × ℝ) (TA TB : Fin n → Fin n → ℝ),
      (∀ i j, 0 ≤ TA i j) → (∀ j, ∑ i, TA i j = 1) → (∀ i j, 0 ≤ TB i j) →
      (∀ j, ∑ i, TB i j = 1) → Carries p TA (refl 0) → Carries p TB (refl (π / m)) →
      (∃ j, p j ≠ 0) → m ≤ n) ∧
    ∃ (p : Fin m → ℝ × ℝ) (TA TB : Fin m → Fin m → ℝ),
      (∀ i j, 0 ≤ TA i j) ∧ (∀ j, ∑ i, TA i j = 1) ∧ (∀ i j, 0 ≤ TB i j) ∧
      (∀ j, ∑ i, TB i j = 1) ∧ Carries p TA (refl 0) ∧ Carries p TB (refl (π / m)) ∧
      (∃ j, p j ≠ 0) := by
  refine ⟨fun n p TA TB a b c d e f g => two_reflections m p TA TB a b c d e f g, ?_⟩
  obtain ⟨cA, cB⟩ := polygon_carries m hm R
  refine ⟨_, _, _, perm_nonneg _, perm_col _, perm_nonneg _, perm_col _, cA, cB,
    ⟨⟨0, by omega⟩, ?_⟩⟩
  simp only [gon, vtx, Nat.cast_zero, mul_zero, zero_div, cos_zero, sin_zero, mul_one]
  intro h
  exact hR (congrArg Prod.fst h)

end

end ObeliskV6.Analysis.Memory.ReflectionMemory
