import Mathlib

/-!
# `n + 1` classical states hold `n` dualities at full contrast exactly at Hadamard orders

Mathlib, over `ℝ`. The general form of the static memory cost of `TriangleDiamond` (`n = 2`):
`n` mutually anticommuting dualities are prepared at `±eᵢ` (full contrast, `2n` preparations) and
read by `n` probes. A classical model with `k` states gives each state a vector of response means
in the cube `[−1, 1]ⁿ` and prepares each `±eᵢ` as a mixture of the states (`HoldsFull`).

**Proved.**
* `states_iff_hadamard`: `n + 1` states hold the `2n` preparations at full contrast exactly when a
  Hadamard matrix of order `n + 1` exists.
* `hadamard_of_holds`, `holds_of_hadamard`: the two directions. The states of a Hadamard matrix
  `H` are its rows, each row signed by its first entry, with the first column dropped.
* `no_hadamard_odd`: no Hadamard matrix has odd order above `1`.
* `even_needs_more`: for even `n ≥ 2`, `n + 1` states never hold the preparations at full contrast.
  At `n = 2` this is `TriangleDiamond`'s fact that three states fail at contrast `1`.

**The proof.** Let `L w = (∑ⱼ wⱼ vⱼ, ∑ⱼ wⱼ)`. The mixtures of `±eᵢ` show `L` is onto, so it is
one-to-one (`n + 1` dimensions on both sides). Half the sum and half the difference of the
mixtures for `±eᵢ` are `α` (the mixture for the centre) and `βᵢ`, and every mixture is
`α ± βᵢ`, so `|βᵢⱼ| ≤ αⱼ`. Injectivity gives `eⱼ = ∑ₖ vⱼₖ βₖ + α`; its `j`-th entry reads
`1 = ∑ₖ vⱼₖ βₖⱼ + αⱼ ≤ (n + 1) αⱼ`. The `αⱼ` sum to `1`, so every inequality is an equality:
`αⱼ = 1/(n + 1)`, `|vⱼₖ| = 1`, `βₖⱼ = αⱼ vⱼₖ`, and the off-diagonal entries of the same
identity give `vₘ · vⱼ = −1` for `m ≠ j`. So the rows `(1, vⱼ)` are pairwise orthogonal `±1`
vectors.
-/

namespace ObeliskV6.Analysis.Memory.HadamardStates

open Finset Matrix

/-- `k` states with response vectors `V j` in the cube `[−1, 1]ⁿ` prepare every `±eᵢ` as a
mixture: the `2n` preparations of `n` dualities at full contrast. -/
def HoldsFull {n k : ℕ} (V : Fin k → Fin n → ℝ) : Prop :=
  (∀ j i, |V j i| ≤ 1) ∧
    ∀ (i : Fin n) (s : ℝ), (s = 1 ∨ s = -1) →
      ∃ w : Fin k → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
        ∀ m, ∑ j, w j * V j m = if m = i then s else 0

/-- A Hadamard matrix of order `m`: entries `±1` and `H Hᵀ = m I`. -/
def IsHadamard {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- The columns of a Hadamard matrix are orthogonal too. -/
theorem transpose_mul_self {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : IsHadamard H) :
    Hᵀ * H = (m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact i.elim0
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h1 : H * ((m : ℝ)⁻¹ • Hᵀ) = 1 := by
    rw [Matrix.mul_smul, hH.2, smul_smul, inv_mul_cancel₀ hm', one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  calc Hᵀ * H = (m : ℝ) • ((m : ℝ)⁻¹ • (Hᵀ * H)) := by
        rw [smul_smul, mul_inv_cancel₀ hm', one_smul]
    _ = _ := by rw [h2]

private theorem pm_abs {a : ℝ} (h : a = 1 ∨ a = -1) : |a| = 1 := by
  rcases h with rfl | rfl <;> simp

private theorem pm_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- A Hadamard matrix of order `n + 1` gives `n + 1` states holding the `2n` preparations: row `j`
signed by its first entry, first column dropped. -/
theorem holds_of_hadamard {n : ℕ} {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hH : IsHadamard H) : HoldsFull (fun j k => H j 0 * H j k.succ) := by
  have hc := transpose_mul_self hH
  have col : ∀ a b, ∑ j, H j a * H j b = if a = b then ((n : ℝ) + 1) else 0 := by
    intro a b
    have := congrFun (congrFun hc a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at this
    rw [this]; split_ifs <;> push_cast <;> ring
  have sq : ∀ j a, H j a * H j a = 1 := fun j a => by
    rcases hH.1 j a with h | h <;> rw [h] <;> norm_num
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨fun j i => (pm_abs (pm_mul (hH.1 j 0) (hH.1 j i.succ))).le, fun i s hs => ?_⟩
  have hs1 : |s| = 1 := pm_abs hs
  refine ⟨fun j => (1 + s * (H j 0 * H j i.succ)) / ((n : ℝ) + 1), fun j => ?_, ?_, fun m => ?_⟩
  · apply div_nonneg _ hn.le
    have : |s * (H j 0 * H j i.succ)| ≤ 1 := by
      rw [abs_mul, hs1, one_mul, pm_abs (pm_mul (hH.1 j 0) (hH.1 j i.succ))]
    linarith [neg_abs_le (s * (H j 0 * H j i.succ))]
  · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, col 0 i.succ,
      ite_eq_right (Fin.succ_ne_zero i).symm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      mul_zero, add_zero]
    push_cast; field_simp
  · have e : ∀ j, (1 + s * (H j 0 * H j i.succ)) / ((n : ℝ) + 1) * (H j 0 * H j m.succ) =
        (H j 0 * H j m.succ + s * (H j i.succ * H j m.succ)) / ((n : ℝ) + 1) := by
      intro j
      rw [div_mul_eq_mul_div]
      congr 1
      linear_combination (s * H j i.succ * H j m.succ) * sq j 0
    simp_rw [e]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, col 0 m.succ,
      col i.succ m.succ, ite_eq_right (Fin.succ_ne_zero m).symm]
    simp only [Fin.succ_inj]
    by_cases h : m = i
    · subst h; simp; field_simp
    · simp [h, Ne.symm h]

/-- The response and weight of a mixture: `w ↦ (∑ⱼ wⱼ vⱼ, ∑ⱼ wⱼ)`. -/
def resp {n k : ℕ} (V : Fin k → Fin n → ℝ) : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) × ℝ where
  toFun w := (fun m => ∑ j, w j * V j m, ∑ j, w j)
  map_add' x y := by
    ext <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext <;> simp [Finset.mul_sum, mul_assoc]

@[simp] theorem resp_apply {n k : ℕ} (V : Fin k → Fin n → ℝ) (w : Fin k → ℝ) :
    resp V w = (fun m => ∑ j, w j * V j m, ∑ j, w j) := rfl

/-- `n + 1` states holding the `2n` preparations at full contrast give a Hadamard matrix of order
`n + 1`: the rows `(1, vⱼ)`. -/
theorem hadamard_of_holds {n : ℕ} {V : Fin (n + 1) → Fin n → ℝ} (hV : HoldsFull V) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsHadamard H := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun i j => ?_, ?_⟩
    · left; fin_cases i; fin_cases j; simp
    · simp
  obtain ⟨hcube, hmix⟩ := hV
  choose wp hwp0 hwp1 hwpm using fun i => hmix i 1 (Or.inl rfl)
  choose wm hwm0 hwm1 hwmm using fun i => hmix i (-1) (Or.inr rfl)
  let i0 : Fin n := ⟨0, hn⟩
  set β : Fin n → Fin (n + 1) → ℝ := fun k => (1 / 2 : ℝ) • (wp k - wm k) with hβdef
  set α : Fin (n + 1) → ℝ := (1 / 2 : ℝ) • (wp i0 + wm i0) with hαdef
  have Lwp : ∀ k, resp V (wp k) = (fun m => if m = k then 1 else 0, 1) := by
    intro k; rw [resp_apply]; ext m
    · exact hwpm k m
    · exact hwp1 k
  have Lwm : ∀ k, resp V (wm k) = (fun m => if m = k then -1 else 0, 1) := by
    intro k; rw [resp_apply]; ext m
    · exact hwmm k m
    · exact hwm1 k
  have Lβ : ∀ k, resp V (β k) = (fun m => if m = k then 1 else 0, 0) := by
    intro k
    simp only [hβdef, map_smul, map_sub, Lwp, Lwm]
    ext m
    · simp only [Prod.smul_mk, Prod.mk_sub_mk, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      split_ifs <;> norm_num
    · simp
  have Lα : resp V α = (0, 1) := by
    simp only [hαdef, map_smul, map_add, Lwp, Lwm]
    ext m
    · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.zero_apply]
      split_ifs <;> norm_num
    · norm_num
  have hsurj : Function.Surjective (resp V) := by
    rintro ⟨x, t⟩
    refine ⟨∑ k, x k • β k + t • α, ?_⟩
    rw [map_add, map_sum, map_smul]
    simp only [map_smul, Lβ, Lα]
    ext m
    · simp [Finset.sum_apply, Prod.fst_sum]
    · simp [Prod.snd_sum]
  have hinj : Function.Injective (resp V) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mpr hsurj
  -- every mixture is `α ± β`
  have E1 : ∀ k, wp k = α + β k := by
    intro k; apply hinj; rw [map_add, Lα, Lβ, Lwp]; ext m <;> simp
  have E1' : ∀ k, wm k = α - β k := by
    intro k; apply hinj; rw [map_sub, Lα, Lβ, Lwm]; ext m
    · simp only [Prod.fst_sub, Pi.sub_apply, Pi.zero_apply]; split_ifs <;> norm_num
    · simp
  -- the states expand in `α` and `β`
  have E2 : ∀ j, (Pi.single j 1 : Fin (n + 1) → ℝ) = ∑ k, V j k • β k + α := by
    intro j; apply hinj
    rw [map_add, map_sum, Lα]
    simp only [map_smul, Lβ, resp_apply]
    ext m
    · simp [Finset.sum_apply, Prod.fst_sum, Pi.single_apply]
    · simp [Prod.snd_sum, Pi.single_apply]
  have hα1 : ∑ j, α j = 1 := by
    have := congrArg Prod.snd Lα; simpa using this
  have habs : ∀ k j, |β k j| ≤ α j := by
    intro k j
    have h1 := hwp0 k j; have h2 := hwm0 k j
    rw [E1 k] at h1; rw [E1' k] at h2
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcoord : ∀ j j', (if j' = j then (1 : ℝ) else 0) = ∑ k, V j k * β k j' + α j' := by
    intro j j'
    have := congrFun (E2 j) j'
    simp only [Pi.single_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    exact this
  have hterm : ∀ j k, V j k * β k j ≤ α j := by
    intro j k
    calc V j k * β k j ≤ |V j k * β k j| := le_abs_self _
      _ = |V j k| * |β k j| := abs_mul _ _
      _ ≤ 1 * α j := mul_le_mul (hcube j k) (habs k j) (abs_nonneg _) zero_le_one
      _ = α j := one_mul _
  have hT : ∀ j, ∑ k, V j k * β k j ≤ n * α j := by
    intro j
    calc ∑ k, V j k * β k j ≤ ∑ _k : Fin n, α j := Finset.sum_le_sum fun k _ => hterm j k
      _ = n * α j := by simp
  have hge : ∀ j, 1 ≤ ((n : ℝ) + 1) * α j := by
    intro j
    have := hcoord j j; rw [ite_eq_left rfl] at this
    linarith [hT j]
  have hαeq : ∀ j, ((n : ℝ) + 1) * α j = 1 := by
    have hs : ∑ j, (((n : ℝ) + 1) * α j - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hα1]; simp
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hge j))).mp hs j
      (Finset.mem_univ _)
    linarith
  have hαpos : ∀ j, 0 < α j := by
    intro j
    have := hαeq j
    by_contra h
    have h' := not_lt.mp h
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hVβ : ∀ j k, V j k * β k j = α j := by
    intro j
    have hsum : ∑ k, (α j - V j k * β k j) = 0 := by
      have := hcoord j j; rw [ite_eq_left rfl] at this
      rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      linarith [hαeq j]
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (hterm j k))).mp hsum k
      (Finset.mem_univ _)
    linarith
  have hVabs : ∀ j k, |V j k| = 1 := by
    intro j k
    have h1 : α j ≤ |V j k| * α j :=
      calc α j = V j k * β k j := (hVβ j k).symm
        _ ≤ |V j k * β k j| := le_abs_self _
        _ = |V j k| * |β k j| := abs_mul _ _
        _ ≤ |V j k| * α j := mul_le_mul_of_nonneg_left (habs k j) (abs_nonneg _)
    have h2 : 1 ≤ |V j k| := by
      by_contra h
      have h' := not_le.mp h
      nlinarith [hαpos j]
    exact le_antisymm (hcube j k) h2
  have hVsq : ∀ j k, V j k * V j k = 1 := by
    intro j k; rw [← abs_mul_abs_self, hVabs]; norm_num
  have hβ : ∀ j k, β k j = α j * V j k := by
    intro j k
    linear_combination (-β k j) * hVsq j k + V j k * hVβ j k
  have horth : ∀ j m, j ≠ m → ∑ k, V m k * V j k = -1 := by
    intro j m hjm
    have := hcoord m j
    rw [ite_eq_right hjm] at this
    have e : ∑ k, V m k * β k j = α j * ∑ k, V m k * V j k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; rw [hβ j k]; ring
    rw [e] at this
    have h0 : α j * (∑ k, V m k * V j k + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (hαpos j).ne'
    · linarith
  refine ⟨Matrix.of fun j c => (Fin.cons (1 : ℝ) (V j) : Fin (n + 1) → ℝ) c, fun j c => ?_, ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) c
    · simp
    · simpa using (abs_eq (zero_le_one' ℝ)).mp (hVabs j k)
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab; simp [hVsq]; ring
    · rw [horth b a (Ne.symm hab)]; simp

/-- **`n + 1` classical states hold `n` anticommuting dualities at full contrast exactly when a
Hadamard matrix of order `n + 1` exists.** -/
theorem states_iff_hadamard (n : ℕ) :
    (∃ V : Fin (n + 1) → Fin n → ℝ, HoldsFull V) ↔
      ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsHadamard H :=
  ⟨fun ⟨_, hV⟩ => hadamard_of_holds hV, fun ⟨_, hH⟩ => ⟨_, holds_of_hadamard hH⟩⟩

/-- No Hadamard matrix has odd order above `1`: two distinct rows are orthogonal, and a sum of an
odd number of signs is odd. -/
theorem no_hadamard_odd (r : ℕ) (hr : 1 ≤ r) (H : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ) :
    ¬ IsHadamard H := by
  intro hH
  have h01 : (0 : Fin (2 * r + 1)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hrow := congrFun (congrFun hH.2 0) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    ite_eq_right h01, smul_eq_mul, mul_zero] at hrow
  set t : Fin (2 * r + 1) → ℝ := fun c => H 0 c * H 1 c with ht
  have hpm : ∀ c, t c = 1 - 2 * (if t c = 1 then 0 else 1) := by
    intro c
    rcases pm_mul (hH.1 0 c) (hH.1 1 c) with h | h
    · simp [ht, h]
    · simp only [ht] at h ⊢; rw [ite_eq_right (by rw [h]; norm_num), h]; norm_num
  have hsum : ∑ c, t c = (2 * r + 1 : ℕ) - 2 * ((Finset.univ.filter fun c => t c ≠ 1).card : ℝ) := by
    rw [Finset.sum_congr rfl fun c _ => hpm c, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, mul_one, zero_add]
    simp
  have key : ((2 * r + 1 : ℕ) : ℝ) = ((2 * (Finset.univ.filter fun c => t c ≠ 1).card : ℕ) : ℝ) := by
    push_cast at hsum ⊢; linarith [hsum, hrow]
  have := Nat.cast_injective key
  omega

/-- For even `n ≥ 2`, `n + 1` states never hold the `2n` preparations at full contrast. -/
theorem even_needs_more (r : ℕ) (hr : 1 ≤ r) (V : Fin (2 * r + 1) → Fin (2 * r) → ℝ) :
    ¬ HoldsFull V := by
  intro hV
  obtain ⟨H, hH⟩ := hadamard_of_holds hV
  exact no_hadamard_odd r hr H hH

end ObeliskV6.Analysis.Memory.HadamardStates
