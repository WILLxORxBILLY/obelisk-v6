import Mathlib
import ObeliskV6.Analysis.Memory.HadamardStates
import ObeliskV6.Forms.Hyperbolic
import ObeliskV6.Bridges.FourStates

/-!
# The minimal classical model of three dualities is the toric code's braiding table

Mathlib, over `ℝ`. Continues `HadamardStates`. There, `n + 1` states hold the `2n` preparations
`±eᵢ` of `n` dualities at full contrast exactly when a Hadamard matrix of order `n + 1` exists.
Here the model itself is shown to be forced, and at `n = 3` it is identified with sandwich data.

**Proved.**
* `holds_structure` (every `n ≥ 1`): in an `(n + 1)`-state model at full contrast every response
  is `±1`, two distinct states have responses with dot product `−1`, and every mixture is forced:
  the preparation `s eᵢ` is `wⱼ = (1 + s Vⱼᵢ)/(n + 1)`. So the model is fixed by its response
  table, and the table by a Hadamard matrix.
* `minimal_model_is_toric` (`n = 3`): after orienting each duality by the first state
  (`εₖ = V₀ₖ`), there is a bijection `ℓ` from the four states to the four anyons `1, e, m, f` of
  the toric code (`ℓ 0 = 1`) with `Vⱼₖ εₖ = M(ℓ j, k)`, `M` the mutual braiding (double-braid
  phase) of the `ℤ/2 ⊕ ℤ/2` hyperbolic form `q(a, b) = ab/2` of `Forms.Hyperbolic`. The three
  dualities are the three nontrivial anyons, the four states are the four anyons, and every
  preparation is `wⱼ = (1 + s εₖ M(ℓ j, k))/4`: the preparation `εₖ eₖ` is the uniform mixture of
  the anyons that braid trivially with `k`, and `−εₖ eₖ` of the others.
* `lagrangian_supports`: for `k = e` and `k = m` the anyons braiding trivially with `k` form
  exactly the two Lagrangian subgroups of `Forms.Hyperbolic.lagrangians 2` (the two gapped
  boundaries); for `k = f` they form `{1, f}`, which is not Lagrangian, since `q(f) = 1/2`.
* `anyon_fourStates`: the labelling `1, e, m, f` is `Bridges.FourStates`' `neither, is, is not, both`.

**The proof.** `holds_structure` repeats the averaging argument of `HadamardStates` and adds the
mixtures: the response map is one-to-one, so a mixture is determined by its response. At `n = 3`
orient by the first row: the other rows are `±1` vectors with entry sum `−1`, so each has exactly
one `+1`; two rows with the `+1` in the same place would have dot product `3`, not `−1`, so the
places are distinct, and the labelling is a bijection.
-/

namespace ObeliskV6.Analysis.Memory.HadamardToric

open Finset Matrix ObeliskV6.Analysis.Memory.HadamardStates

/-- **The model is forced.** An `(n + 1)`-state model holding the `2n` preparations at full
contrast has `±1` responses, rows with pairwise dot product `−1`, and every mixture
`wⱼ = (1 + s Vⱼᵢ)/(n + 1)`. -/
theorem holds_structure {n : ℕ} (hn : 0 < n) {V : Fin (n + 1) → Fin n → ℝ} (hV : HoldsFull V) :
    (∀ j k, V j k = 1 ∨ V j k = -1) ∧ (∀ j m, j ≠ m → ∑ k, V m k * V j k = -1) ∧
      ∀ (i : Fin n) (s : ℝ) (w : Fin (n + 1) → ℝ), ∑ j, w j = 1 →
        (∀ m, ∑ j, w j * V j m = if m = i then s else 0) →
          ∀ j, w j = (1 + s * V j i) / ((n : ℝ) + 1) := by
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
  refine ⟨fun j k => (abs_eq (zero_le_one' ℝ)).mp (hVabs j k), horth, ?_⟩
  intro i s w hw1 hwm j
  have hw : w = α + s • β i := by
    apply hinj
    rw [map_add, Lα, map_smul, Lβ, resp_apply]
    ext m
    · simp only [hwm, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul]
      split_ifs <;> simp
    · simp [hw1]
  rw [hw]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hβ j i]
  have := hαeq j
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  linear_combination (1 + s * V j i) * this

/-- The toric code's anyons as elements of `ℤ/2 ⊕ ℤ/2`: `1 = (0, 0)`, and the three nontrivial
anyons `e = (1, 0)`, `m = (0, 1)`, `f = (1, 1)`. -/
def anyon : Option (Fin 3) → ℕ × ℕ
  | none => (0, 0)
  | some k => ![(1, 0), (0, 1), (1, 1)] k

/-- The bit of the symmetric pairing of the hyperbolic form `q(a, b) = ab/2`:
`q(x + y) − q(x) − q(y) = (x₁y₂ + x₂y₁)/2`. -/
def pairBit (x y : ℕ × ℕ) : ℕ := (x.1 * y.2 + x.2 * y.1) % 2

/-- The mutual braiding (double-braid phase) `exp(2πi · pairBit/2)`, `±1`. -/
def braid (x y : ℕ × ℕ) : ℝ := if pairBit x y = 0 then 1 else -1

theorem braid_none (k : Fin 3) : braid (anyon none) (anyon (some k)) = 1 := by
  fin_cases k <;> simp [braid, anyon, pairBit]

theorem braid_some (a k : Fin 3) :
    braid (anyon (some a)) (anyon (some k)) = if k = a then 1 else -1 := by
  fin_cases a <;> fin_cases k <;> simp [braid, anyon, pairBit]

/-- The labelling is `Bridges.FourStates`': *neither, is, is not, both* are `1, e, m, f`. -/
theorem anyon_fourStates :
    anyon none = (ObeliskV6.Bridges.FourStates.neitherS.1.toNat,
        ObeliskV6.Bridges.FourStates.neitherS.2.toNat) ∧
    anyon (some 0) = (ObeliskV6.Bridges.FourStates.isS.1.toNat,
        ObeliskV6.Bridges.FourStates.isS.2.toNat) ∧
    anyon (some 1) = (ObeliskV6.Bridges.FourStates.isNotS.1.toNat,
        ObeliskV6.Bridges.FourStates.isNotS.2.toNat) ∧
    anyon (some 2) = (ObeliskV6.Bridges.FourStates.bothS.1.toNat,
        ObeliskV6.Bridges.FourStates.bothS.2.toNat) := by
  decide

/-- The anyons of `ℤ/2 ⊕ ℤ/2` that braid trivially with `y`, in `Forms.allPairs 2` order. -/
def trivialWith (y : ℕ × ℕ) : List (ℕ × ℕ) :=
  (ObeliskV6.Forms.allPairs 2).filter fun x => pairBit x y == 0

/-- **The supports are the boundaries.** For `e` and `m` the anyons braiding trivially form the two
Lagrangian subgroups of `ℤ/2 ⊕ ℤ/2` (`Forms.Hyperbolic.lagrangians 2`); for `f` they form
`{1, f}`, which is not Lagrangian. -/
theorem lagrangian_supports :
    trivialWith (anyon (some 0)) ∈ ObeliskV6.Forms.Hyperbolic.lagrangians 2 ∧
    trivialWith (anyon (some 1)) ∈ ObeliskV6.Forms.Hyperbolic.lagrangians 2 ∧
    trivialWith (anyon (some 2)) ∉ ObeliskV6.Forms.Hyperbolic.lagrangians 2 := by
  decide +kernel

/-- A `±1` vector of length three with entry sum `−1` has its single `+1` at one place. -/
theorem one_plus (t : Fin 3 → ℝ) (ht : ∀ k, t k = 1 ∨ t k = -1) (hs : ∑ k, t k = -1) :
    ∃ p : Fin 3, ∀ k, t k = if k = p then 1 else -1 := by
  rw [Fin.sum_univ_three] at hs
  rcases ht 0 with h0 | h0 <;> rcases ht 1 with h1 | h1 <;> rcases ht 2 with h2 | h2 <;>
    rw [h0, h1, h2] at hs <;> norm_num at hs
  · exact ⟨0, fun k => by fin_cases k <;> simp [h0, h1, h2]⟩
  · exact ⟨1, fun k => by fin_cases k <;> simp [h0, h1, h2]⟩
  · exact ⟨2, fun k => by fin_cases k <;> simp [h0, h1, h2]⟩

/-- **The minimal model of three dualities is the toric code.** A four-state model holding the six
preparations `±eₖ` at full contrast, oriented by its first state (`εₖ = V₀ₖ`), is the toric code's
mutual-braiding table: a bijection `ℓ` from states to anyons with `ℓ 0 = 1` and
`Vⱼₖ εₖ = M(ℓ j, k)`, and every preparation `s eₖ` is `wⱼ = (1 + s εₖ M(ℓ j, k))/4`. -/
theorem minimal_model_is_toric {V : Fin 4 → Fin 3 → ℝ} (hV : HoldsFull V) :
    ∃ ℓ : Fin 4 → Option (Fin 3), Function.Bijective ℓ ∧ ℓ 0 = none ∧
      (∀ j k, V j k * V 0 k = braid (anyon (ℓ j)) (anyon (some k))) ∧
      ∀ (k : Fin 3) (s : ℝ) (w : Fin 4 → ℝ), ∑ j, w j = 1 →
        (∀ m, ∑ j, w j * V j m = if m = k then s else 0) →
          ∀ j, w j = (1 + s * V 0 k * braid (anyon (ℓ j)) (anyon (some k))) / 4 := by
  obtain ⟨hpm, horth, hw⟩ := holds_structure (n := 3) (by norm_num) hV
  have hsq : ∀ j k, V j k * V j k = 1 := fun j k => by
    rcases hpm j k with h | h <;> rw [h] <;> norm_num
  have hrow : ∀ j : Fin 4, j ≠ 0 → ∃ p : Fin 3, ∀ k, V j k * V 0 k = if k = p then 1 else -1 := by
    intro j hj
    refine one_plus _ (fun k => ?_) ?_
    · rcases hpm j k with h | h <;> rcases hpm 0 k with h' | h' <;> rw [h, h'] <;> norm_num
    · exact horth 0 j (Ne.symm hj)
  choose! p hp using hrow
  have hpinj : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b → p a ≠ p b := by
    intro a b ha hb hab hpab
    have h := horth a b hab
    have e : ∀ k, V b k * V a k = 1 := by
      intro k
      have h1 := hp a ha k
      have h2 := hp b hb k
      have : V b k * V a k = (V b k * V 0 k) * (V a k * V 0 k) := by
        linear_combination (V b k * V a k) * (hsq 0 k).symm
      rw [this, h1, h2, hpab]
      split_ifs <;> norm_num
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
    norm_num at h
  let ℓ : Fin 4 → Option (Fin 3) := fun j => if j = 0 then none else some (p j)
  have hℓinj : Function.Injective ℓ := by
    intro a b hab
    by_contra hne
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact hne (ha.trans hb.symm)
    · simp [ℓ, ha, hb] at hab
    · simp [ℓ, ha, hb] at hab
    · simp only [ℓ, ha, hb, ite_false, Option.some.injEq] at hab
      exact hpinj a b ha hb hne hab
  have htab : ∀ j k, V j k * V 0 k = braid (anyon (ℓ j)) (anyon (some k)) := by
    intro j k
    by_cases hj : j = 0
    · subst hj; simp only [ℓ, ite_true]; rw [hsq, braid_none]
    · simp only [ℓ, hj, ite_false]; rw [hp j hj k, braid_some]
  refine ⟨ℓ, (Fintype.bijective_iff_injective_and_card ℓ).mpr ⟨hℓinj, by simp⟩, by simp [ℓ],
    htab, ?_⟩
  intro k s w hw1 hwm j
  rw [hw k s w hw1 hwm j, ← htab j k, div_eq_div_iff (by norm_num) (by norm_num)]
  have := hsq 0 k
  push_cast
  linear_combination (-4 * s * V j k) * this

end ObeliskV6.Analysis.Memory.HadamardToric
