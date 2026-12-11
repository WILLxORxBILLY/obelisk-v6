import Mathlib
import ObeliskV6.Analysis.Memory.HadamardToric

/-!
# The minimal classical model of seven dualities is the character table of `(ℤ/2)³`

Mathlib, over `ℝ`. Continues `HadamardToric`. There, a model with `n + 1` states holding the `2n`
preparations `±eᵢ` of `n` dualities at full contrast is forced (`holds_structure`), and at `n = 3`
it is the toric code's braiding table. Here `n = 7`, the next order at which such a model exists.

**Proved.**
* `rows_closed`: in an `8 × 8` Hadamard matrix with first row and first column all `1`, the
  entrywise product of two rows is again a row. So the rows form a group under entrywise product,
  of order `8` and exponent `2`.
* `minimal_model_seven`: an eight-state model holding the fourteen preparations of seven dualities,
  oriented by its first state (`εₖ = V₀ₖ`), is the character table of `G = (ℤ/2)³`. There are a
  bijection `e` from the states onto `G` (the first state to `0`) and a labelling `σ` of the
  dualities by the seven nonzero elements of `G` (one-to-one, never `0`), with
  `Vⱼₖ εₖ = χ(e j, σ k) = (−1)^{e j · σ k}`.

**Reading.** In untwisted `(ℤ/2)³` gauge theory, `χ(u, x)` is the phase of a charge `u` taken round a
flux `x`. So the states are the eight charges and the dualities the seven nontrivial fluxes. Eight
is not a square, so the states cannot be the anyons of a two-dimensional abelian sandwich (those
number `|A|²`). At `n = 3` the same pairing on `ℤ/2 ⊕ ℤ/2`, identified with its dual by the braiding,
is the toric code (`HadamardToric`).

**The proof of `rows_closed`.** Let `r = hᵢ ∘ hⱼ` and `c_m = ⟨r, h_m⟩`. For `i, j, m` distinct and
nonzero, `∑ (1 + hᵢ)(1 + hⱼ)(1 + h_m) = 8 + c_m` and each term is `0` or `8`, so `c_m ≡ 0 (mod 8)`;
`∑ (1 − hᵢ)(1 + hⱼ)(1 + h_m) = 8 − c_m ≥ 0`. So `c_m ∈ {−8, 0, 8}`, and `c_m = 0` for
`m ∈ {0, i, j}`. The columns are orthogonal too (`HadamardStates.transpose_mul_self`), so
`∑ c_m² = 8 ‖r‖² = 64`: exactly one `c_m` is `±8`, so `h_m = ±r`, and the first column fixes the sign.
The labelling then takes three rows `a, b, c` with `c` outside the subgroup of `a` and `b`.
-/

namespace ObeliskV6.Analysis.Memory.HadamardSylvester

open Finset ObeliskV6.Analysis.Memory.HadamardStates ObeliskV6.Analysis.Memory.HadamardToric

/-- The character pairing of `(ℤ/2)³`: `χ(u, x) = (−1)^{u · x}`. -/
def chi (u x : Bool × Bool × Bool) : ℝ :=
  (if (u.1 && x.1) then -1 else 1) * (if (u.2.1 && x.2.1) then -1 else 1) *
    (if (u.2.2 && x.2.2) then -1 else 1)

section Closure

variable {h : Fin 8 → Fin 8 → ℝ}

theorem sq_one (hpm : ∀ i c, h i c = 1 ∨ h i c = -1) (i c : Fin 8) : h i c * h i c = 1 := by
  rcases hpm i c with e | e <;> rw [e] <;> norm_num

/-- Two rows that agree everywhere are the same row. -/
theorem row_inj (hpm : ∀ i c, h i c = 1 ∨ h i c = -1)
    (hrow : ∀ i j, i ≠ j → ∑ c, h i c * h j c = 0) {i j : Fin 8} (e : ∀ c, h i c = h j c) :
    i = j := by
  by_contra hne
  have := hrow i j hne
  simp only [← e, sq_one hpm] at this
  norm_num at this

/-- The triple sums of three distinct nonzero rows are `−8`, `0` or `8`. -/
theorem triple (hpm : ∀ i c, h i c = 1 ∨ h i c = -1) (h0 : ∀ c, h 0 c = 1)
    (hrow : ∀ i j, i ≠ j → ∑ c, h i c * h j c = 0) {i j m : Fin 8} (hi : i ≠ 0) (hj : j ≠ 0)
    (hm : m ≠ 0) (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    ∑ c, h i c * h j c * h m c = -8 ∨ ∑ c, h i c * h j c * h m c = 0 ∨
      ∑ c, h i c * h j c * h m c = 8 := by
  have rs : ∀ i, i ≠ 0 → ∑ c, h i c = 0 := fun i hi => by
    have := hrow i 0 hi; simpa [h0] using this
  set T := ∑ c, h i c * h j c * h m c with hT
  have e1 : ∀ c, (1 + h i c) * (1 + h j c) * (1 + h m c) =
      8 * (if h i c = 1 ∧ h j c = 1 ∧ h m c = 1 then 1 else 0) := by
    intro c
    rcases hpm i c with a | a <;> rcases hpm j c with b | b <;> rcases hpm m c with d | d <;>
      norm_num [a, b, d]
  have e2 : ∑ c, (1 + h i c) * (1 + h j c) * (1 + h m c) = 8 + T := by
    have : ∀ c, (1 + h i c) * (1 + h j c) * (1 + h m c) = 1 + h i c + h j c + h m c +
        h i c * h j c + h i c * h m c + h j c * h m c + h i c * h j c * h m c := fun c => by ring
    simp only [this, sum_add_distrib, rs i hi, rs j hj, rs m hm, hrow i j hij, hrow i m him,
      hrow j m hjm, ← hT]
    simp
  have e3 : ∑ c, (1 - h i c) * (1 + h j c) * (1 + h m c) = 8 - T := by
    have : ∀ c, (1 - h i c) * (1 + h j c) * (1 + h m c) = 1 + h j c + h m c + h j c * h m c -
        (h i c + h i c * h j c + h i c * h m c + h i c * h j c * h m c) := fun c => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, rs i hi, rs j hj, rs m hm, hrow i j hij,
      hrow i m him, hrow j m hjm, ← hT]
    simp
  have hnn : 0 ≤ ∑ c, (1 - h i c) * (1 + h j c) * (1 + h m c) := sum_nonneg fun c _ => by
    rcases hpm i c with a | a <;> rcases hpm j c with b | b <;> rcases hpm m c with d | d <;>
      norm_num [a, b, d]
  have hcount : 8 + T = 8 * ((univ.filter fun c => h i c = 1 ∧ h j c = 1 ∧ h m c = 1).card : ℝ) := by
    rw [← e2, sum_congr rfl fun c _ => e1 c, ← mul_sum, sum_boole]
  set N := (univ.filter fun c => h i c = 1 ∧ h j c = 1 ∧ h m c = 1).card with hN
  have hN2 : N ≤ 2 := by
    have : (N : ℝ) ≤ 2 := by linarith
    exact_mod_cast this
  have : N = 0 ∨ N = 1 ∨ N = 2 := by omega
  rcases this with e | e | e <;> rw [e] at hcount <;> norm_num at hcount
  · left; linarith
  · right; left; linarith
  · right; right; linarith

/-- Parseval for the rows: with orthogonal columns, `∑ₘ ⟨r, hₘ⟩² = 8 ‖r‖² = 64`. -/
theorem parseval (hpm : ∀ i c, h i c = 1 ∨ h i c = -1)
    (hcol : ∀ c d, c ≠ d → ∑ i, h i c * h i d = 0) (r : Fin 8 → ℝ) (hr : ∀ c, r c * r c = 1) :
    ∑ m, (∑ c, r c * h m c) ^ 2 = 64 := by
  have hsq : ∀ m, (∑ c, r c * h m c) ^ 2 = ∑ c, ∑ d, r c * r d * (h m c * h m d) := by
    intro m; rw [sq, sum_mul_sum]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
  have inner : ∀ c, ∑ d, ∑ m, r c * r d * (h m c * h m d) = 8 := by
    intro c
    have : ∀ d, ∑ m, r c * r d * (h m c * h m d) = if c = d then 8 else 0 := by
      intro d
      rw [← mul_sum]
      split_ifs with hcd
      · subst hcd; simp only [sq_one hpm, sum_const, card_univ, Fintype.card_fin, hr]; norm_num
      · rw [hcol c d hcd, mul_zero]
    rw [sum_congr rfl fun d _ => this d, sum_ite_eq]; simp
  rw [sum_congr rfl fun m _ => hsq m, sum_comm]
  rw [sum_congr rfl fun c _ => (sum_comm).trans (inner c)]
  simp; norm_num

/-- **The rows are closed under entrywise product.** -/
theorem rows_closed (hpm : ∀ i c, h i c = 1 ∨ h i c = -1) (h0 : ∀ c, h 0 c = 1)
    (hc0 : ∀ i, h i 0 = 1) (hrow : ∀ i j, i ≠ j → ∑ c, h i c * h j c = 0)
    (hcol : ∀ c d, c ≠ d → ∑ i, h i c * h i d = 0) (i j : Fin 8) :
    ∃ m, ∀ c, h m c = h i c * h j c := by
  by_cases hij : i = j
  · subst hij; exact ⟨0, fun c => by rw [h0, sq_one hpm]⟩
  by_cases hi : i = 0
  · subst hi; exact ⟨j, fun c => by rw [h0, one_mul]⟩
  by_cases hj : j = 0
  · subst hj; exact ⟨i, fun c => by rw [h0, mul_one]⟩
  set r : Fin 8 → ℝ := fun c => h i c * h j c with hrdef
  have hr : ∀ c, r c * r c = 1 := fun c => by
    simp only [hrdef]
    linear_combination (h j c * h j c) * sq_one hpm i c + sq_one hpm j c
  have hval : ∀ m, ∑ c, r c * h m c = -8 ∨ ∑ c, r c * h m c = 0 ∨ ∑ c, r c * h m c = 8 := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0; right; left; simpa [h0, hrdef] using hrow i j hij
    by_cases hmi : m = i
    · subst hmi; right; left
      have : ∀ c, r c * h m c = h j c * h 0 c := fun c => by
        simp only [hrdef, h0]; linear_combination h j c * sq_one hpm m c
      rw [sum_congr rfl fun c _ => this c]; exact hrow j 0 hj
    by_cases hmj : m = j
    · subst hmj; right; left
      have : ∀ c, r c * h m c = h i c * h 0 c := fun c => by
        simp only [hrdef, h0]; linear_combination h i c * sq_one hpm m c
      rw [sum_congr rfl fun c _ => this c]; exact hrow i 0 hi
    exact triple hpm h0 hrow hi hj hm0 hij (Ne.symm hmi) (Ne.symm hmj)
  have hP := parseval hpm hcol r hr
  obtain ⟨m, hm⟩ : ∃ m, ∑ c, r c * h m c ≠ 0 := by
    by_contra hno
    have hno' : ∀ m, ∑ c, r c * h m c = 0 := fun m => by
      by_contra hm; exact hno ⟨m, hm⟩
    simp [hno'] at hP
  have hprod : ∀ m c, r c * h m c = 1 ∨ r c * h m c = -1 := by
    intro m c
    have hrc : r c = 1 ∨ r c = -1 := by
      rcases hpm i c with a | a <;> rcases hpm j c with b | b <;> simp [hrdef, a, b]
    rcases hrc with a | a <;> rcases hpm m c with b | b <;> rw [a, b] <;> norm_num
  rcases hval m with e | e | e
  · exfalso
    have hle : ∀ c ∈ univ, (-1 : ℝ) ≤ r c * h m c := fun c _ => by
      rcases hprod m c with a | a <;> linarith
    have hsum : ∑ _c : Fin 8, (-1 : ℝ) = ∑ c, r c * h m c := by rw [e]; simp
    have := (sum_eq_sum_iff_of_le hle).mp hsum 0 (mem_univ _)
    simp only [hrdef, hc0] at this
    norm_num at this
  · exact absurd e hm
  · refine ⟨m, fun c => ?_⟩
    have hle : ∀ c ∈ univ, r c * h m c ≤ 1 := fun c _ => by
      rcases hprod m c with a | a <;> linarith
    have hsum : ∑ c, r c * h m c = ∑ _c : Fin 8, (1 : ℝ) := by rw [e]; simp
    have h1 := (sum_eq_sum_iff_of_le hle).mp hsum c (mem_univ _)
    show h m c = r c
    linear_combination (-h m c) * hr c + r c * h1

end Closure

private theorem sel_eq (x : Bool) {A : ℝ} (hA : A = 1 ∨ A = -1) :
    (if x then A else 1) = if (x && decide (A = -1)) then -1 else 1 := by
  rcases hA with rfl | rfl <;> cases x <;> norm_num

private theorem sel_mul (x y : Bool) {A : ℝ} (hA : A * A = 1) :
    (if x then A else 1) * (if y then A else 1) = if xor x y then A else 1 := by
  cases x <;> cases y <;> simp [hA]

set_option maxHeartbeats 2000000 in
/-- **The minimal model of seven dualities is the character table of `(ℤ/2)³`.** An eight-state
model holding the fourteen preparations `±eₖ` at full contrast, oriented by its first state
(`εₖ = V₀ₖ`), has a bijection `e` from states onto `(ℤ/2)³` (first state to `0`) and a one-to-one
labelling `σ` of the dualities by nonzero elements, with `Vⱼₖ εₖ = χ(e j, σ k)`. -/
theorem minimal_model_seven {V : Fin 8 → Fin 7 → ℝ} (hV : HoldsFull V) :
    ∃ (e : Fin 8 ≃ Bool × Bool × Bool) (σ : Fin 7 → Bool × Bool × Bool),
      Function.Injective σ ∧ (∀ k, σ k ≠ (false, false, false)) ∧
        e 0 = (false, false, false) ∧ ∀ j k, V j k * V 0 k = chi (e j) (σ k) := by
  obtain ⟨hpm, horth, -⟩ := holds_structure (n := 7) (by norm_num) hV
  have hVsq : ∀ j k, V j k * V j k = 1 := fun j k => by
    rcases hpm j k with a | a <;> rw [a] <;> norm_num
  let H : Fin 8 → Fin 8 → ℝ := fun j c => (Fin.cons (1 : ℝ) (fun k => V j k * V 0 k) : Fin 8 → ℝ) c
  have Hs : ∀ j k, H j k.succ = V j k * V 0 k := fun j k => by simp [H]
  have H0c : ∀ j, H j 0 = 1 := fun j => by simp [H]
  have hpmH : ∀ j c, H j c = 1 ∨ H j c = -1 := by
    intro j c
    refine Fin.cases (by simp [H0c]) (fun k => ?_) c
    rw [Hs]
    rcases hpm j k with a | a <;> rcases hpm 0 k with b | b <;> rw [a, b] <;> norm_num
  have h0H : ∀ c, H 0 c = 1 := fun c => Fin.cases (H0c 0) (fun k => by rw [Hs, hVsq]) c
  have hrowH : ∀ i j, i ≠ j → ∑ c, H i c * H j c = 0 := by
    intro i j hij
    rw [Fin.sum_univ_succ, H0c, H0c]
    have : ∀ k, H i k.succ * H j k.succ = V j k * V i k := fun k => by
      rw [Hs, Hs]; linear_combination (V i k * V j k) * hVsq 0 k
    rw [sum_congr rfl fun k _ => this k, horth i j hij]; norm_num
  have hIs : IsHadamard (Matrix.of H) := by
    refine ⟨fun i j => hpmH i j, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab; simp only [sq_one hpmH, sum_const, card_univ, Fintype.card_fin]; norm_num
    · rw [hrowH a b hab]; simp
  have hcolH : ∀ c d, c ≠ d → ∑ i, H i c * H i d = 0 := by
    intro c d hcd
    have := congrFun (congrFun (transpose_mul_self hIs) c) d
    simpa [Matrix.mul_apply, Matrix.one_apply, hcd] using this
  choose μ hμ using rows_closed hpmH h0H H0c hrowH hcolH
  -- three generators
  let a : Fin 8 := 1
  let b : Fin 8 := 2
  let c' : Fin 8 := if μ 1 2 = 3 then 4 else 3
  have hc'a : c' ≠ a := by simp only [c', a]; split_ifs <;> decide
  have hc'b : c' ≠ b := by simp only [c', b]; split_ifs <;> decide
  have hc'0 : c' ≠ 0 := by simp only [c']; split_ifs <;> decide
  have hc'ab : c' ≠ μ a b := by
    simp only [c', a, b]
    split_ifs with h'
    · rw [h']; decide
    · exact fun e => h' e.symm
  let P : Bool × Bool × Bool → Fin 8 → ℝ := fun u c =>
    (if u.1 then H a c else 1) * (if u.2.1 then H b c else 1) * (if u.2.2 then H c' c else 1)
  let f : Bool × Bool × Bool → Fin 8 := fun u =>
    μ (μ (if u.1 then a else 0) (if u.2.1 then b else 0)) (if u.2.2 then c' else 0)
  have hf : ∀ u c, H (f u) c = P u c := by
    intro u c
    simp only [f, P, hμ]
    split_ifs <;> simp [h0H]
  have hPsq : ∀ u c, P u c * P u c = 1 := fun u c => by rw [← hf]; exact sq_one hpmH _ _
  have hPxor : ∀ u v c, P u c * P v c =
      P (xor u.1 v.1, xor u.2.1 v.2.1, xor u.2.2 v.2.2) c := by
    intro u v c
    simp only [P, ← sel_mul _ _ (sq_one hpmH _ c)]
    ring
  have hrow_ne : ∀ {x y : Fin 8}, x ≠ y → ¬ ∀ c, H x c = H y c := fun hxy e =>
    hxy (row_inj hpmH hrowH e)
  have hone : ∀ w : Bool × Bool × Bool, (∀ c, P w c = 1) → w = (false, false, false) := by
    rintro ⟨x, y, z⟩ hw
    have mul1 : ∀ {p q : Fin 8}, (∀ c, H p c * H q c = 1) → ∀ c, H p c = H q c := by
      intro p q hpq c
      linear_combination H q c * hpq c - H p c * sq_one hpmH q c
    cases x <;> cases y <;> cases z
    · rfl
    · exact absurd (fun c => by simpa [P, h0H] using hw c) (hrow_ne hc'0)
    · exact absurd (fun c => by simpa [P, h0H] using hw c) (hrow_ne (show b ≠ 0 by decide))
    · exact absurd (mul1 fun c => by simpa [P] using hw c) (hrow_ne (show b ≠ c' from hc'b.symm))
    · exact absurd (fun c => by simpa [P, h0H] using hw c) (hrow_ne (show a ≠ 0 by decide))
    · exact absurd (mul1 fun c => by simpa [P] using hw c) (hrow_ne (show a ≠ c' from hc'a.symm))
    · exact absurd (mul1 fun c => by simpa [P] using hw c) (hrow_ne (show a ≠ b by decide))
    · refine absurd (fun c => ?_) (hrow_ne hc'ab)
      have h3 := hw c
      simp only [P, ite_true] at h3
      rw [hμ]
      linear_combination (H a c * H b c) * h3 - H c' c * (H b c * H b c) * sq_one hpmH a c -
        H c' c * sq_one hpmH b c
  have hfinj : Function.Injective f := by
    intro u v huv
    have hw := hone (xor u.1 v.1, xor u.2.1 v.2.1, xor u.2.2 v.2.2) fun c => by
      rw [← hPxor, ← hf u, huv, hf v, hPsq]
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    simp only [Prod.mk.injEq] at hw
    obtain ⟨w1, w2, w3⟩ := hw
    have xf : ∀ p q : Bool, xor p q = false → p = q := by decide
    rw [xf _ _ w1, xf _ _ w2, xf _ _ w3]
  have hfb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp⟩
  let E := Equiv.ofBijective f hfb
  have hfe : ∀ j, f (E.symm j) = j := fun j => E.apply_symm_apply j
  let σ : Fin 7 → Bool × Bool × Bool := fun k =>
    (decide (H a k.succ = -1), decide (H b k.succ = -1), decide (H c' k.succ = -1))
  have hentry : ∀ j k, H j k.succ = chi (E.symm j) (σ k) := by
    intro j k
    rw [← hfe j, hf, hfe j]
    simp only [P, chi, σ]
    rw [sel_eq _ (hpmH a _), sel_eq _ (hpmH b _), sel_eq _ (hpmH c' _)]
  have hchi0 : ∀ u, chi u (false, false, false) = 1 := fun u => by simp [chi]
  refine ⟨E.symm, σ, ?_, ?_, ?_, fun j k => by rw [← Hs, hentry]⟩
  · intro k k' hkk
    by_contra hne
    have e : ∀ j, H j k.succ = H j k'.succ := fun j => by rw [hentry, hentry, hkk]
    have := hcolH k.succ k'.succ (fun h' => hne (Fin.succ_injective _ h'))
    simp only [← e, sq_one hpmH, sum_const, card_univ, Fintype.card_fin] at this
    norm_num at this
  · intro k hk
    have e : ∀ j, H j k.succ = 1 := fun j => by rw [hentry, hk, hchi0]
    have := hcolH 0 k.succ (Fin.succ_ne_zero k).symm
    simp only [H0c, e, one_mul, sum_const, card_univ, Fintype.card_fin] at this
    norm_num at this
  · have h000 : f (false, false, false) = 0 := by
      apply row_inj hpmH hrowH
      intro c; rw [hf]; simp [P, h0H]
    rw [← h000]; exact E.symm_apply_apply _

end ObeliskV6.Analysis.Memory.HadamardSylvester
