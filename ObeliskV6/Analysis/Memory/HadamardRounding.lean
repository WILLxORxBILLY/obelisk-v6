import Mathlib
import ObeliskV6.Analysis.Memory.HadamardStates

/-!
# Near-full contrast rounds to a Hadamard matrix

Mathlib, over `ℝ`. Continues `HadamardStates` (`HoldsFull`, `IsHadamard`, `resp`), which proves
that `n + 1` states hold `n` anticommuting dualities at full contrast exactly when a Hadamard matrix
of order `n + 1` exists. This module proves that the statement is stable: contrast close to `1`
already forces the Hadamard structure, and the matrix is read off by rounding each response to its
sign.

**The setting.** `m = n + 1` states with response vectors `v₁, …, vₘ ∈ ℝⁿ`. `HoldsAt λ V` says
`conv(v₁, …, vₘ) ⊆ B_∞ⁿ` (every `|vⱼₖ| ≤ 1`) and `λ B₁ⁿ ⊆ conv(v₁, …, vₘ)` (every `±λ eᵢ` is a
mixture of the states; the cross-polytope `λ B₁ⁿ` is the hull of these `2n` points).
`holdsAt_of_hull` derives `HoldsAt λ V` from the two set inclusions.

**Proved.**
* `rounding`: for `n ≥ 1`, `λ ≥ 1 − 1/m²` and `HoldsAt λ V`, every coordinate `vⱼₖ` is nonzero,
  and the rounded matrix `H` with rows `hⱼ = (1, sgn vⱼ)` satisfies `Hᵀ H = m I`.
* `rounding_isHadamard`: the same `H` is a Hadamard matrix (`IsHadamard`, so also `H Hᵀ = m I`).
* `rounding_hull`: the statement with the two inclusions
  `λ B₁ⁿ ⊆ conv(v₁, …, vₘ) ⊆ B_∞ⁿ` written as sets.
* `no_odd_near_full`: for even `n ≥ 2` (odd `m ≥ 3`), no `n + 1` states hold the dualities at any
  contrast `λ ≥ 1 − 1/m²`.

**The proof.** As in `HadamardStates`, the mixtures give `α` (the centre) and `βₖ` with
`resp βₖ = (λ eₖ, 0)`, `resp α = (0, 1)`, `|βₖⱼ| ≤ αⱼ`, and the expansion
`λ eⱼ = ∑ₖ vⱼₖ βₖ + λ α`. The slacks `sⱼₖ = αⱼ − vⱼₖ βₖⱼ` are nonnegative, the row sums are
`(n + λ) αⱼ − λ`, and the total is `ε = n (1 − λ)`. Since `ε < αⱼ`, every `vⱼₖ βₖⱼ > 0`, so
`vⱼₖ ≠ 0` and `βₖⱼ` has the sign `σⱼₖ` of `vⱼₖ`. The column identities `∑ⱼ βₖⱼ vⱼₖ' = 0`
(`k ≠ k'`) and `∑ⱼ αⱼ vⱼₖ = 0` then give `|∑ⱼ αⱼ cⱼ| ≤ ε` for the products `cⱼ` of two distinct
columns of `H`, each term costing at most `sⱼₖ + sⱼₖ'`. Writing `αⱼ = (λ + rⱼ)/(n + λ)` with
`rⱼ` the row slack, `λ |∑ⱼ cⱼ| ≤ (n + λ + 1) ε < λ` exactly when `λ > 1 − 1/(n² + n + 1)`,
which `λ ≥ 1 − 1/m²` gives. The integer `∑ⱼ cⱼ` is then `0`.
-/

namespace ObeliskV6.Analysis.Memory.HadamardRounding

open Finset Matrix ObeliskV6.Analysis.Memory.HadamardStates

/-- `k` states with response vectors `V j` in the cube `[−1, 1]ⁿ` prepare every `±λ eᵢ` as a
mixture: `λ B₁ⁿ ⊆ conv(V) ⊆ B_∞ⁿ`. -/
def HoldsAt {n k : ℕ} (l : ℝ) (V : Fin k → Fin n → ℝ) : Prop :=
  (∀ j i, |V j i| ≤ 1) ∧
    ∀ (i : Fin n) (s : ℝ), (s = 1 ∨ s = -1) →
      ∃ w : Fin k → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
        ∀ m, ∑ j, w j * V j m = if m = i then s * l else 0

/-- At `λ = 1` this is `HoldsFull`. -/
theorem holdsAt_one_iff {n k : ℕ} (V : Fin k → Fin n → ℝ) : HoldsAt 1 V ↔ HoldsFull V := by
  simp [HoldsAt, HoldsFull]

/-- The rounded matrix: row `j` is `(1, sgn vⱼ)`. -/
noncomputable def signMatrix {n : ℕ} (V : Fin (n + 1) → Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j c => (Fin.cons (1 : ℝ) (fun k => Real.sign (V j k)) : Fin (n + 1) → ℝ) c

/-! ## Membership in the hull of finitely many points -/

/-- Membership in the convex hull of a finite family, by weights on the whole family. -/
theorem mem_hull_iff {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] (v : ι → E) (x : E) :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hx
    refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact hw0 i h
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.univ_inter, hw1]
    · rw [Finset.affineCombination_eq_linear_combination s v w hw1]
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨w, hw0, hw1, rfl⟩
    have := Finset.centerMass_mem_convexHull (Finset.univ : Finset ι) (w := w) (z := v)
      (fun i _ => hw0 i) (by rw [hw1]; exact one_pos) (fun i _ => Set.mem_range_self i)
    rwa [Finset.centerMass, hw1, inv_one, one_smul] at this

/-- The two inclusions `λ B₁ⁿ ⊆ conv(V) ⊆ B_∞ⁿ`, written as sets. -/
def HullBetween {n k : ℕ} (l : ℝ) (V : Fin k → Fin n → ℝ) : Prop :=
  (∀ x : Fin n → ℝ, ∑ i, |x i| ≤ l → x ∈ convexHull ℝ (Set.range V)) ∧
    convexHull ℝ (Set.range V) ⊆ {x | ∀ i, |x i| ≤ 1}

/-- The set form gives `HoldsAt` (for `λ ≥ 0`). -/
theorem holdsAt_of_hull {n k : ℕ} {l : ℝ} (hl : 0 ≤ l) {V : Fin k → Fin n → ℝ}
    (h : HullBetween l V) : HoldsAt l V := by
  classical
  refine ⟨fun j i => h.2 (subset_convexHull ℝ _ (Set.mem_range_self j)) i, fun i s hs => ?_⟩
  have hx : (fun m => if m = i then s * l else 0) ∈ convexHull ℝ (Set.range V) := by
    apply h.1
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp [abs_mul, hs1, abs_of_nonneg hl]
  obtain ⟨w, hw0, hw1, hw⟩ := (mem_hull_iff V _).mp hx
  refine ⟨w, hw0, hw1, fun m => ?_⟩
  have := congrFun hw m
  simpa [Finset.sum_apply, smul_eq_mul] using this

/-! ## The integer step -/

/-- If `(n + λ) αⱼ = λ + rⱼ` with slacks `rⱼ ≥ 0` summing to at most `ε`, signs `cⱼ ∈ {−1, 0, 1}`
have `|∑ⱼ αⱼ cⱼ| ≤ ε`, and `(n + λ + 1) ε < λ`, then `∑ⱼ cⱼ = 0`. -/
theorem int_sum_zero {m : ℕ} (n l ε : ℝ) (α r : Fin m → ℝ) (c : Fin m → ℤ) (hl : 0 < l)
    (hn : 0 ≤ n) (hα : ∀ j, (n + l) * α j = l + r j) (hr : ∀ j, 0 ≤ r j) (hrs : ∑ j, r j ≤ ε)
    (hc : ∀ j, |c j| ≤ 1) (hE : |∑ j, α j * (c j : ℝ)| ≤ ε) (hε : (n + l + 1) * ε < l) :
    ∑ j, c j = 0 := by
  have hc' : ∀ j, |(c j : ℝ)| ≤ 1 := fun j => by exact_mod_cast hc j
  have key : l * ∑ j, (c j : ℝ) = (n + l) * ∑ j, α j * (c j : ℝ) - ∑ j, r j * (c j : ℝ) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hα j
    linear_combination (-(c j : ℝ)) * this
  have h1 : |∑ j, r j * (c j : ℝ)| ≤ ε := by
    calc |∑ j, r j * (c j : ℝ)| ≤ ∑ j, |r j * (c j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, r j := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hr j)]
          exact mul_le_of_le_one_right (hr j) (hc' j)
      _ ≤ ε := hrs
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun j _ => hr j) hrs
  have h2 : l * |∑ j, (c j : ℝ)| ≤ (n + l) * ε + ε := by
    rw [← abs_of_pos hl, ← abs_mul, key, abs_of_pos hl]
    calc |(n + l) * ∑ j, α j * (c j : ℝ) - ∑ j, r j * (c j : ℝ)|
        ≤ |(n + l) * ∑ j, α j * (c j : ℝ)| + |∑ j, r j * (c j : ℝ)| := abs_sub _ _
      _ ≤ (n + l) * ε + ε := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          gcongr
  have h3 : |∑ j, (c j : ℝ)| < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have h4 : |((∑ j, c j : ℤ) : ℝ)| < 1 := by push_cast; exact h3
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h4
  exact h4

/-- The sign of a nonzero real as an integer. -/
noncomputable def sg (x : ℝ) : ℤ := if 0 < x then 1 else -1

theorem sign_eq_sg {x : ℝ} (hx : x ≠ 0) : Real.sign x = (sg x : ℝ) := by
  unfold sg
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Real.sign_of_neg h, ite_eq_right (not_lt.mpr h.le)]; simp
  · rw [Real.sign_of_pos h, ite_eq_left h]; simp

theorem sg_abs (x : ℝ) : |sg x| ≤ 1 := by
  unfold sg; split_ifs <;> simp

theorem sg_sq (x : ℝ) : (sg x : ℝ) * (sg x : ℝ) = 1 := by
  unfold sg; split_ifs <;> simp

/-- `sg x · x = |x|` for `x ≠ 0`. -/
theorem sg_mul_self {x : ℝ} (hx : x ≠ 0) : (sg x : ℝ) * x = |x| := by
  unfold sg
  rcases lt_or_gt_of_ne hx with h | h
  · rw [ite_eq_right (not_lt.mpr h.le), abs_of_neg h]; simp
  · rw [ite_eq_left h, abs_of_pos h]; simp

/-! ## The rounding theorem -/

/-- **Near-full contrast rounds to a Hadamard matrix.** For `n ≥ 1`, `m = n + 1` states that hold the
`2n` preparations `±λ eᵢ` with `λ ≥ 1 − 1/m²` have every response coordinate nonzero, and the
rows `hⱼ = (1, sgn vⱼ)` satisfy `Hᵀ H = m I`. -/
theorem rounding {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 1 - 1 / ((n : ℝ) + 1) ^ 2 ≤ l)
    {V : Fin (n + 1) → Fin n → ℝ} (hV : HoldsAt l V) :
    (∀ j k, V j k ≠ 0) ∧
      (signMatrix V)ᵀ * signMatrix V = ((n + 1 : ℕ) : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  obtain ⟨hcube, hmix⟩ := hV
  choose wp hwp0 hwp1 hwpm using fun i => hmix i 1 (Or.inl rfl)
  choose wm hwm0 hwm1 hwmm using fun i => hmix i (-1) (Or.inr rfl)
  let i0 : Fin n := ⟨0, hn⟩
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- `0 < λ ≤ 1`
  have hm2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hlm : (1 - l) * (((n : ℝ) + 1) ^ 2) ≤ 1 := by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    have : 1 - l ≤ 1 / ((n : ℝ) + 1) ^ 2 := by linarith
    calc (1 - l) * ((n : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hl1 : l ≤ 1 := by
    have h := hwpm i0 i0
    simp only [ite_true, one_mul] at h
    rw [← h]
    calc ∑ j, wp i0 j * V j i0 ≤ ∑ j, wp i0 j := Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (hwp0 i0 j) (le_trans (le_abs_self _) (hcube j i0))
      _ = 1 := hwp1 i0
  have hlpos : 0 < l := by nlinarith
  set β : Fin n → Fin (n + 1) → ℝ := fun k => (1 / 2 : ℝ) • (wp k - wm k) with hβdef
  set α : Fin (n + 1) → ℝ := (1 / 2 : ℝ) • (wp i0 + wm i0) with hαdef
  have Lwp : ∀ k, resp V (wp k) = (fun m => if m = k then l else 0, 1) := by
    intro k; rw [resp_apply]; ext m
    · show ∑ j, wp k j * V j m = _
      rw [hwpm k m]; simp
    · exact hwp1 k
  have Lwm : ∀ k, resp V (wm k) = (fun m => if m = k then -l else 0, 1) := by
    intro k; rw [resp_apply]; ext m
    · show ∑ j, wm k j * V j m = _
      rw [hwmm k m]; simp
    · exact hwm1 k
  have Lβ : ∀ k, resp V (β k) = (fun m => if m = k then l else 0, 0) := by
    intro k
    simp only [hβdef, map_smul, map_sub, Lwp, Lwm]
    ext m
    · simp only [Prod.smul_mk, Prod.mk_sub_mk, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      split_ifs <;> ring
    · simp
  have Lα : resp V α = (0, 1) := by
    simp only [hαdef, map_smul, map_add, Lwp, Lwm]
    ext m
    · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.zero_apply]
      split_ifs <;> ring
    · norm_num
  have hsurj : Function.Surjective (resp V) := by
    rintro ⟨x, t⟩
    refine ⟨∑ k, (x k / l) • β k + t • α, ?_⟩
    rw [map_add, map_sum, map_smul]
    simp only [map_smul, Lβ, Lα]
    ext m
    · simp [Finset.sum_apply, Prod.fst_sum, hlpos.ne']
    · simp [Prod.snd_sum]
  have hinj : Function.Injective (resp V) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mpr hsurj
  have E1 : ∀ k, wp k = α + β k := by
    intro k; apply hinj; rw [map_add, Lα, Lβ, Lwp]; ext m <;> simp
  have E1' : ∀ k, wm k = α - β k := by
    intro k; apply hinj; rw [map_sub, Lα, Lβ, Lwm]; ext m
    · simp only [Prod.fst_sub, Pi.sub_apply, Pi.zero_apply]; split_ifs <;> ring
    · simp
  have E2 : ∀ j, (Pi.single j l : Fin (n + 1) → ℝ) = ∑ k, V j k • β k + l • α := by
    intro j; apply hinj
    rw [map_add, map_sum, map_smul, Lα]
    simp only [map_smul, Lβ, resp_apply]
    ext m
    · simp [Finset.sum_apply, Prod.fst_sum, Pi.single_apply, mul_comm]
    · simp [Prod.snd_sum, Pi.single_apply]
  have hα1 : ∑ j, α j = 1 := by
    have := congrArg Prod.snd Lα; simpa using this
  have hαV : ∀ k, ∑ j, α j * V j k = 0 := by
    intro k
    have := congrFun (congrArg Prod.fst Lα) k; simpa using this
  have hβV : ∀ k k', ∑ j, β k j * V j k' = if k' = k then l else 0 := by
    intro k k'
    have := congrFun (congrArg Prod.fst (Lβ k)) k'; simpa using this
  have habs : ∀ k j, |β k j| ≤ α j := by
    intro k j
    have h1 := hwp0 k j; have h2 := hwm0 k j
    rw [E1 k] at h1; rw [E1' k] at h2
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcoord : ∀ j j', (if j' = j then l else 0) = ∑ k, V j k * β k j' + l * α j' := by
    intro j j'
    have := congrFun (E2 j) j'
    simp only [Pi.single_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    exact this
  -- the slacks
  set s : Fin (n + 1) → Fin n → ℝ := fun j k => α j - V j k * β k j with hsdef
  have hs0 : ∀ j k, 0 ≤ s j k := by
    intro j k
    simp only [hsdef]
    have : V j k * β k j ≤ α j :=
      calc V j k * β k j ≤ |V j k * β k j| := le_abs_self _
        _ = |V j k| * |β k j| := abs_mul _ _
        _ ≤ 1 * α j := mul_le_mul (hcube j k) (habs k j) (abs_nonneg _) zero_le_one
        _ = α j := one_mul _
    linarith
  set r : Fin (n + 1) → ℝ := fun j => ∑ k, s j k with hrdef
  have hr0 : ∀ j, 0 ≤ r j := fun j => Finset.sum_nonneg fun k _ => hs0 j k
  have hrow : ∀ j, ((n : ℝ) + l) * α j = l + r j := by
    intro j
    have := hcoord j j
    rw [ite_eq_left rfl] at this
    simp only [hrdef, hsdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith
  set ε : ℝ := (n : ℝ) * (1 - l) with hεdef
  have htot : ∑ j, r j = ε := by
    have : ∑ j, ((n : ℝ) + l) * α j = ∑ j, (l + r j) := Finset.sum_congr rfl fun j _ => hrow j
    rw [← Finset.mul_sum, hα1, Finset.sum_add_distrib] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    rw [hεdef]; linarith
  have hε0 : 0 ≤ ε := by rw [hεdef]; nlinarith
  -- `ε < αⱼ`
  have hαlo : ∀ j, l / ((n : ℝ) + l) ≤ α j := by
    intro j
    rw [div_le_iff₀ (by linarith)]
    linarith [hrow j, hr0 j]
  have hεα : ∀ j, ε < α j := by
    intro j
    refine lt_of_lt_of_le ?_ (hαlo j)
    rw [lt_div_iff₀ (by linarith), hεdef]
    -- `n (1 − λ)(n + λ) < λ`
    have h1 : (n : ℝ) * (1 - l) * (n + l) ≤ (n : ℝ) * (1 - l) * ((n : ℝ) + 1) := by
      have : 0 ≤ (n : ℝ) * (1 - l) := by nlinarith
      nlinarith
    have h2 : ((n : ℝ) + 1) * ((n : ℝ) * (1 - l) * ((n : ℝ) + 1)) ≤ n := by
      nlinarith
    have h3 : (n : ℝ) < ((n : ℝ) + 1) * l := by nlinarith
    nlinarith
  -- single slacks are at most `ε`
  have hsle : ∀ j k, s j k ≤ ε := by
    intro j k
    calc s j k ≤ r j := Finset.single_le_sum (fun k _ => hs0 j k) (Finset.mem_univ k)
      _ ≤ ∑ j, r j := Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_univ j)
      _ = ε := htot
  -- every product `vⱼₖ βₖⱼ` is positive
  have hpos : ∀ j k, 0 < V j k * β k j := by
    intro j k
    have := hsle j k; have := hεα j
    simp only [hsdef] at *
    linarith
  have hne : ∀ j k, V j k ≠ 0 := by
    intro j k h; have := hpos j k; rw [h, zero_mul] at this; exact lt_irrefl _ this
  refine ⟨hne, ?_⟩
  -- the signs
  set σ : Fin (n + 1) → Fin n → ℝ := fun j k => (sg (V j k) : ℝ) with hσdef
  have hσV : ∀ j k, σ j k * V j k = |V j k| := fun j k => sg_mul_self (hne j k)
  have hσσ : ∀ j k, σ j k * σ j k = 1 := fun j k => sg_sq _
  have hσβ : ∀ j k, σ j k * β k j = |β k j| := by
    intro j k
    have hp := hpos j k
    simp only [hσdef, sg]
    by_cases h : 0 < V j k
    · rw [ite_eq_left h]
      have : 0 < β k j := pos_of_mul_pos_right hp h.le
      simp [abs_of_pos this]
    · rw [ite_eq_right h]
      have hv : V j k < 0 := lt_of_le_of_ne (not_lt.mp h) (hne j k)
      have : β k j < 0 := by nlinarith
      simp [abs_of_neg this]
  -- `|αⱼ σⱼₖ − βₖⱼ| ≤ sⱼₖ`
  have hA : ∀ j k, |α j * σ j k - β k j| ≤ s j k := by
    intro j k
    have e : α j * σ j k - β k j = σ j k * (α j - |β k j|) := by
      rw [← hσβ]; linear_combination (β k j) * hσσ j k
    have hb : |β k j| ≤ α j := habs k j
    have hσ1 : |σ j k| = 1 := by
      have := sg_abs (V j k)
      simp only [hσdef]; unfold sg; split_ifs <;> simp
    rw [e, abs_mul, hσ1, one_mul, abs_of_nonneg (by linarith)]
    simp only [hsdef]
    have : V j k * β k j = |V j k| * |β k j| := by
      rw [← hσV, ← hσβ]; linear_combination (-(V j k * β k j)) * (hσσ j k)
    rw [this]
    have := hcube j k
    nlinarith [abs_nonneg (β k j)]
  -- `αⱼ |σⱼₖ − vⱼₖ| ≤ sⱼₖ`
  have hB : ∀ j k, α j * |σ j k - V j k| ≤ s j k := by
    intro j k
    have e : |σ j k - V j k| = 1 - |V j k| := by
      have : σ j k - V j k = σ j k * (1 - |V j k|) := by
        rw [← hσV]; linear_combination (V j k) * hσσ j k
      have hσ1 : |σ j k| = 1 := by simp only [hσdef]; unfold sg; split_ifs <;> simp
      rw [this, abs_mul, hσ1, one_mul, abs_of_nonneg (by linarith [hcube j k])]
    rw [e]
    simp only [hsdef]
    have : V j k * β k j = |V j k| * |β k j| := by
      rw [← hσV, ← hσβ]; linear_combination (-(V j k * β k j)) * (hσσ j k)
    rw [this]
    nlinarith [habs k j, abs_nonneg (V j k)]
  -- the threshold `(n + λ + 1) ε < λ`
  have hthr : ((n : ℝ) + l + 1) * ε < l := by
    rw [hεdef]
    rcases eq_or_lt_of_le hl1 with h | h
    · rw [h]; norm_num
    · have : 0 < 1 - l := by linarith
      nlinarith
  -- column pairs
  have pair_le : ∀ k k', k ≠ k' → ∑ j, (s j k + s j k') ≤ ε := by
    intro k k' hkk
    rw [← htot]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [hrdef]
    rw [← Finset.sum_pair (f := s j) hkk]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hs0 j k
  have col_le : ∀ k, ∑ j, s j k ≤ ε := by
    intro k
    rw [← htot]
    exact Finset.sum_le_sum fun j _ =>
      Finset.single_le_sum (fun k _ => hs0 j k) (Finset.mem_univ k)
  have ortho : ∀ k k', k ≠ k' → ∑ j, sg (V j k) * sg (V j k') = 0 := by
    intro k k' hkk
    refine int_sum_zero n l ε α r _ hlpos (by positivity) hrow hr0 htot.le
      (fun j => by
        rw [abs_mul]
        calc |sg (V j k)| * |sg (V j k')| ≤ 1 * 1 :=
              mul_le_mul (sg_abs _) (sg_abs _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1) ?_ hthr
    push_cast
    have hz : ∑ j, α j * (σ j k * σ j k') =
        ∑ j, (α j * (σ j k * σ j k') - β k j * V j k') := by
      rw [Finset.sum_sub_distrib, hβV k k', ite_eq_right (Ne.symm hkk), sub_zero]
    have := hz
    simp only [hσdef] at this
    rw [this]
    calc |∑ j, (α j * ((sg (V j k) : ℝ) * (sg (V j k') : ℝ)) - β k j * V j k')|
        ≤ ∑ j, |α j * (σ j k * σ j k') - β k j * V j k'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (s j k + s j k') := Finset.sum_le_sum fun j _ => by
          have e : α j * (σ j k * σ j k') - β k j * V j k' =
              σ j k' * (α j * σ j k - β k j) + β k j * (σ j k' - V j k') := by ring
          rw [e]
          have hσ1 : |σ j k'| = 1 := by simp only [hσdef]; unfold sg; split_ifs <;> simp
          calc |σ j k' * (α j * σ j k - β k j) + β k j * (σ j k' - V j k')|
              ≤ |σ j k' * (α j * σ j k - β k j)| + |β k j * (σ j k' - V j k')| := abs_add_le _ _
            _ = |α j * σ j k - β k j| + |β k j| * |σ j k' - V j k'| := by
                rw [abs_mul, hσ1, one_mul, abs_mul]
            _ ≤ s j k + α j * |σ j k' - V j k'| := by
                gcongr
                · exact hA j k
                · exact habs k j
            _ ≤ s j k + s j k' := by gcongr; exact hB j k'
      _ ≤ ε := pair_le k k' hkk
  have ortho0 : ∀ k, ∑ j, sg (V j k) = 0 := by
    intro k
    refine int_sum_zero n l ε α r _ hlpos (by positivity) hrow hr0 htot.le
      (fun j => sg_abs _) ?_ hthr
    have hz : ∑ j, α j * σ j k = ∑ j, α j * (σ j k - V j k) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hαV k, sub_zero]
    simp only [hσdef] at hz
    rw [hz]
    calc |∑ j, α j * ((sg (V j k) : ℝ) - V j k)| ≤ ∑ j, |α j * (σ j k - V j k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, s j k := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (le_trans hε0 (hεα j).le)]
          exact hB j k
      _ ≤ ε := col_le k
  -- assemble `Hᵀ H = m I`
  have hsM : ∀ j k, signMatrix V j k.succ = σ j k := by
    intro j k
    simp [signMatrix, hσdef, sign_eq_sg (hne j k)]
  have hsM0 : ∀ j, signMatrix V j 0 = 1 := by intro j; simp [signMatrix]
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  refine Fin.cases ?_ (fun k => ?_) a <;> refine Fin.cases ?_ (fun k' => ?_) b
  · simp [hsM0]
  · simp only [hsM0, hsM, one_mul, ite_eq_right (Fin.succ_ne_zero k').symm, mul_zero]
    have := ortho0 k'
    have : ((∑ j, sg (V j k') : ℤ) : ℝ) = 0 := by rw [this]; simp
    push_cast at this
    simpa [hσdef] using this
  · simp only [hsM0, hsM, mul_one, ite_eq_right (Fin.succ_ne_zero k), mul_zero]
    have := ortho0 k
    have : ((∑ j, sg (V j k) : ℤ) : ℝ) = 0 := by rw [this]; simp
    push_cast at this
    simpa [hσdef] using this
  · simp only [hsM, Fin.succ_inj]
    by_cases h : k = k'
    · subst h
      simp only [ite_true, mul_one, hσσ]
      simp
    · rw [ite_eq_right h, mul_zero]
      have := ortho k k' h
      have : ((∑ j, sg (V j k) * sg (V j k') : ℤ) : ℝ) = 0 := by rw [this]; simp
      push_cast at this
      simpa [hσdef] using this

/-- The rounded matrix is a Hadamard matrix. -/
theorem rounding_isHadamard {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 1 - 1 / ((n : ℝ) + 1) ^ 2 ≤ l)
    {V : Fin (n + 1) → Fin n → ℝ} (hV : HoldsAt l V) : HadamardStates.IsHadamard (signMatrix V) := by
  obtain ⟨hne, hTH⟩ := rounding hn hl hV
  have hent : ∀ i j, signMatrix V i j = 1 ∨ signMatrix V i j = -1 := by
    intro i j
    refine Fin.cases ?_ (fun k => ?_) j
    · left; simp [signMatrix]
    · simp only [signMatrix, Matrix.of_apply, Fin.cons_succ]
      rcases Real.sign_apply_eq_of_ne_zero _ (hne i k) with h | h
      · right; exact h
      · left; exact h
  have hT : HadamardStates.IsHadamard (signMatrix V)ᵀ :=
    ⟨fun i j => hent j i, by rw [Matrix.transpose_transpose]; exact_mod_cast hTH⟩
  refine ⟨hent, ?_⟩
  have := HadamardStates.transpose_mul_self hT
  rwa [Matrix.transpose_transpose] at this

/-- **The set form.** If `λ B₁ⁿ ⊆ conv(v₁, …, vₘ) ⊆ B_∞ⁿ` with `m = n + 1 ≥ 2` and
`λ ≥ 1 − 1/m²`, every coordinate `vⱼₖ` is nonzero and `hⱼ = (1, sgn vⱼ)` has `Hᵀ H = m I`. -/
theorem rounding_hull {n : ℕ} (hn : 1 ≤ n) {l : ℝ} (hl : 1 - 1 / ((n : ℝ) + 1) ^ 2 ≤ l)
    {V : Fin (n + 1) → Fin n → ℝ} (hV : HullBetween l V) :
    (∀ j k, V j k ≠ 0) ∧
      (signMatrix V)ᵀ * signMatrix V = ((n + 1 : ℕ) : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  have hl0 : 0 ≤ l := by
    have : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [(show (1 : ℝ) ≤ n by exact_mod_cast hn)]
    linarith
  exact rounding hn hl (holdsAt_of_hull hl0 hV)

/-- For even `n ≥ 2` no `n + 1` states hold the dualities at contrast `λ ≥ 1 − 1/(n + 1)²`. -/
theorem no_odd_near_full (t : ℕ) (ht : 1 ≤ t) {l : ℝ}
    (hl : 1 - 1 / (((2 * t : ℕ) : ℝ) + 1) ^ 2 ≤ l) (V : Fin (2 * t + 1) → Fin (2 * t) → ℝ) :
    ¬ HoldsAt l V := by
  intro hV
  exact HadamardStates.no_hadamard_odd t ht _ (rounding_isHadamard (by omega) hl hV)

end ObeliskV6.Analysis.Memory.HadamardRounding
