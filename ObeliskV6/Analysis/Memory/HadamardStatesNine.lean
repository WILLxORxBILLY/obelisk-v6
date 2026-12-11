import Mathlib
import ObeliskV6.Analysis.Memory.HadamardStates

/-!
# Eleven classical states hold nine dualities at full contrast

Mathlib, over `ℝ`. Continues `HadamardStates` (`HoldsFull`).

**Proved.**
* `holdsFull_nine_eleven`: the eleven points `pts` of the cube `[−1, 1]⁹`, with entries in
  `{−1, 0, 1}`, prepare every `±eᵢ` (`i < 9`) as a mixture, so eleven states hold nine anticommuting
  dualities at full contrast (`HoldsFull`).
* `mix_int`: the integer certificate behind it. Each of the eighteen weight rows `wts r` is
  nonnegative, sums to `8`, and gives `8 · (±eᵢ)`; the mixing weights are `wts r / 8`.
* `no_hadamard_ten`: no Hadamard matrix has order `10`.
* `ten_states_fail`: ten states never hold nine dualities at full contrast.
* `holdsFull_ge`: for `n ≥ 1`, fewer than `n + 1` states never do.
* `eleven_least`: eleven states suffice for nine dualities at full contrast, and no fewer do.

**The construction.** Seven points are `(0, 0 | s)`, with `s` over seven of the eight rows of the
order-8 Sylvester Hadamard simplex in `{±1}⁷`. With `w` the row left out, the other four are
`(1, −1 | −w)`, `(−1, −1 | w)`, `(1, 1 | w)` and `(−1, 1 | −w)`.
-/

namespace ObeliskV6.Analysis.Memory.HadamardStatesNine

open Finset ObeliskV6.Analysis.Memory.HadamardStates

/-- The eleven states, as integer points of the cube. -/
def pts : Fin 11 → Fin 9 → ℤ :=
  ![![0, 0, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, -1, 1, -1, 1, -1, 1, -1],
    ![0, 0, 1, -1, -1, 1, 1, -1, -1],
    ![0, 0, -1, -1, 1, 1, -1, -1, 1],
    ![0, 0, 1, 1, 1, -1, -1, -1, -1],
    ![0, 0, -1, 1, -1, -1, 1, -1, 1],
    ![0, 0, 1, -1, -1, -1, -1, 1, 1],
    ![1, -1, 1, 1, -1, 1, -1, -1, 1],
    ![-1, -1, -1, -1, 1, -1, 1, 1, -1],
    ![1, 1, -1, -1, 1, -1, 1, 1, -1],
    ![-1, 1, 1, 1, -1, 1, -1, -1, 1]]

/-- Eighteen weight rows (times `8`). Row `2i` mixes to `+eᵢ`, row `2i + 1` to `−eᵢ`. -/
def wts : Fin 18 → Fin 11 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4],
    ![0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0],
    ![2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0],
    ![0, 2, 0, 2, 0, 2, 0, 0, 1, 1, 0],
    ![2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0],
    ![0, 0, 2, 2, 0, 0, 2, 0, 1, 1, 0],
    ![2, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0],
    ![0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0],
    ![2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 2, 2, 2, 0, 1, 1, 0],
    ![2, 0, 2, 0, 0, 2, 0, 0, 1, 1, 0],
    ![0, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0],
    ![2, 2, 0, 0, 0, 0, 2, 0, 1, 1, 0],
    ![0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0],
    ![2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0],
    ![0, 2, 2, 0, 2, 0, 0, 0, 1, 1, 0]]

/-- The target of row `r`: `+eᵢ` for `r = 2i`, `−eᵢ` for `r = 2i + 1`. -/
def target (r : Fin 18) (m : Fin 9) : ℤ :=
  if m.val = r.val / 2 then (if r.val % 2 = 0 then 1 else -1) else 0

theorem pts_bound : ∀ j m, -1 ≤ pts j m ∧ pts j m ≤ 1 := by decide

theorem wts_nonneg : ∀ r j, 0 ≤ wts r j := by decide

theorem wts_sum : ∀ r, ∑ j, wts r j = 8 := by decide

theorem mix_int : ∀ r m, ∑ j, wts r j * pts j m = 8 * target r m := by decide

/-- Eleven states hold nine anticommuting dualities at full contrast. -/
theorem holdsFull_nine_eleven : HoldsFull (fun j m => (pts j m : ℝ)) := by
  have key : ∀ r : Fin 18, ∀ m : Fin 9,
      ∑ j, ((wts r j : ℝ) / 8) * (pts j m : ℝ) = (target r m : ℝ) := by
    intro r m
    have h' : (∑ j, (wts r j : ℝ) * (pts j m : ℝ)) = 8 * (target r m : ℝ) := by
      exact_mod_cast mix_int r m
    calc ∑ j, (wts r j : ℝ) / 8 * (pts j m : ℝ)
        = (∑ j, (wts r j : ℝ) * (pts j m : ℝ)) / 8 := by
          rw [Finset.sum_div]; congr 1; ext j; ring
      _ = _ := by rw [h']; ring
  have wsum : ∀ r : Fin 18, ∑ j, (wts r j : ℝ) / 8 = 1 := by
    intro r
    have : (∑ j, (wts r j : ℝ)) = 8 := by exact_mod_cast wts_sum r
    rw [← Finset.sum_div, this]; norm_num
  refine ⟨fun j m => ?_, fun i s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := pts_bound j m
    have h1' : (-1 : ℝ) ≤ pts j m := by exact_mod_cast h1
    have h2' : (pts j m : ℝ) ≤ 1 := by exact_mod_cast h2
    exact abs_le.mpr ⟨h1', h2'⟩
  · rcases hs with rfl | rfl
    · obtain ⟨r, hr⟩ : ∃ r : Fin 18, r.val = 2 * i.val := ⟨⟨2 * i.val, by omega⟩, rfl⟩
      refine ⟨fun j => (wts r j : ℝ) / 8, fun j => ?_, wsum r, fun m => ?_⟩
      · have h0 : (0 : ℝ) ≤ wts r j := by exact_mod_cast wts_nonneg r j
        positivity
      · rw [key]
        have hdiv : r.val / 2 = i.val := by omega
        have hmod : r.val % 2 = 0 := by omega
        by_cases hm : m = i
        · subst hm; simp [target, hdiv, hmod]
        · have : m.val ≠ i.val := fun h => hm (Fin.ext h)
          simp [target, hdiv, this, hm]
    · obtain ⟨r, hr⟩ : ∃ r : Fin 18, r.val = 2 * i.val + 1 := ⟨⟨2 * i.val + 1, by omega⟩, rfl⟩
      refine ⟨fun j => (wts r j : ℝ) / 8, fun j => ?_, wsum r, fun m => ?_⟩
      · have h0 : (0 : ℝ) ≤ wts r j := by exact_mod_cast wts_nonneg r j
        positivity
      · rw [key]
        have hdiv : r.val / 2 = i.val := by omega
        have hmod : r.val % 2 = 1 := by omega
        by_cases hm : m = i
        · subst hm; simp [target, hdiv, hmod]
        · have : m.val ≠ i.val := fun h => hm (Fin.ext h)
          simp [target, hdiv, this, hm]

/-! ## Order 10 is not Hadamard -/

private theorem pm_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- No Hadamard matrix has order `10`: normalise the first row and column to `+1`, then two
further rows agree positively in `10/4` columns. -/
theorem no_hadamard_ten (H : Matrix (Fin 10) (Fin 10) ℝ) : ¬ IsHadamard H := by
  intro hH
  have sq1 : ∀ i c, H i c * H i c = 1 := by
    intro i c; rcases hH.1 i c with h | h <;> rw [h] <;> norm_num
  set S : Fin 10 → Fin 10 → ℝ := fun i c => H i c * H 0 c * H i 0 * H 0 0 with hS
  have Spm : ∀ i c, S i c = 1 ∨ S i c = -1 := by
    intro i c
    simpa only [hS] using
      pm_mul (pm_mul (pm_mul (hH.1 i c) (hH.1 0 c)) (hH.1 i 0)) (hH.1 0 0)
  have hrow : ∀ i j, ∑ c, H i c * H j c = if i = j then (10 : ℝ) else 0 := by
    intro i j
    have h := congrFun (congrFun hH.2 i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h
    simpa [mul_ite, mul_one, mul_zero] using h
  have e : ∀ i j c, S i c * S j c = (H i 0 * H j 0) * (H i c * H j c) := by
    intro i j c
    simp only [hS]
    have h0c : H 0 c * H 0 c = 1 := sq1 0 c
    have h00 : H 0 0 * H 0 0 = 1 := sq1 0 0
    calc
      H i c * H 0 c * H i 0 * H 0 0 * (H j c * H 0 c * H j 0 * H 0 0)
          = (H i 0 * H j 0) * (H i c * H j c) * (H 0 c * H 0 c) * (H 0 0 * H 0 0) := by ring
      _ = (H i 0 * H j 0) * (H i c * H j c) := by rw [h0c, h00]; ring
  have Srow : ∀ i j, ∑ c, S i c * S j c = if i = j then (10 : ℝ) else 0 := by
    intro i j
    simp_rw [e, ← Finset.mul_sum, hrow]
    split_ifs with hij
    · subst hij; rw [sq1 i 0]; norm_num
    · simp
  have S0 : ∀ c, S 0 c = 1 := by
    intro c
    simp only [hS]
    calc
      H 0 c * H 0 c * H 0 0 * H 0 0 = (H 0 c * H 0 c) * (H 0 0 * H 0 0) := by ring
      _ = 1 := by rw [sq1 0 c, sq1 0 0]; norm_num
  have h1 : (1 : Fin 10) ≠ 0 := by decide
  have h2 : (2 : Fin 10) ≠ 0 := by decide
  have h12 : (1 : Fin 10) ≠ 2 := by decide
  have Ssum0 : ∀ i, i ≠ 0 → ∑ c, S i c = 0 := by
    intro i hi
    have h := Srow i 0
    rw [ite_eq_right hi] at h
    simpa [S0] using h
  have hexp : ∑ c, (1 + S 1 c) * (1 + S 2 c) = (10 : ℝ) := by
    have e' : ∀ c, (1 + S 1 c) * (1 + S 2 c) =
        1 + S 1 c + S 2 c + S 1 c * S 2 c := fun c => by ring
    simp_rw [e', Finset.sum_add_distrib, Ssum0 1 h1, Ssum0 2 h2]
    have hdot := Srow 1 2
    rw [ite_eq_right h12] at hdot
    simp [hdot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfour : ∀ c, (1 + S 1 c) * (1 + S 2 c) =
      4 * (if S 1 c = 1 ∧ S 2 c = 1 then (1 : ℝ) else 0) := by
    intro c
    rcases Spm 1 c with a | a <;> rcases Spm 2 c with b | b <;> norm_num [a, b]
  have hcard : (10 : ℝ) =
      4 * ↑(Finset.univ.filter fun c : Fin 10 => S 1 c = 1 ∧ S 2 c = 1).card := by
    rw [← hexp, Finset.sum_congr rfl fun c _ => hfour c, ← Finset.mul_sum, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (10 : ℕ) = 4 * (Finset.univ.filter fun c : Fin 10 => S 1 c = 1 ∧ S 2 c = 1).card := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    exact hcard
  omega

/-- Ten states never hold nine dualities at full contrast. -/
theorem ten_states_fail (V : Fin 10 → Fin 9 → ℝ) : ¬ HoldsFull V := by
  intro hV
  obtain ⟨H, hH⟩ := hadamard_of_holds hV
  exact no_hadamard_ten H hH

/-! ## Eleven is least -/

/-- For `n ≥ 1`, `HoldsFull` needs at least `n + 1` states: the mixtures span `ℝⁿ × ℝ`. -/
theorem holdsFull_ge {n k : ℕ} (hn : 1 ≤ n) {V : Fin k → Fin n → ℝ} (hV : HoldsFull V) :
    n + 1 ≤ k := by
  obtain ⟨_, hmix⟩ := hV
  choose wp hwp0 hwp1 hwpm using fun i => hmix i (1 : ℝ) (Or.inl rfl)
  choose wm hwm0 hwm1 hwmm using fun i => hmix i (-1) (Or.inr rfl)
  let i0 : Fin n := ⟨0, by omega⟩
  set β : Fin n → Fin k → ℝ := fun a => (1 / 2 : ℝ) • (wp a - wm a) with hβdef
  set α : Fin k → ℝ := (1 / 2 : ℝ) • (wp i0 + wm i0) with hαdef
  have Lwp : ∀ a, resp V (wp a) = (fun m => if m = a then (1 : ℝ) else 0, 1) := by
    intro a; rw [resp_apply]; ext m
    · exact hwpm a m
    · exact hwp1 a
  have Lwm : ∀ a, resp V (wm a) = (fun m => if m = a then -1 else 0, 1) := by
    intro a; rw [resp_apply]; ext m
    · exact hwmm a m
    · exact hwm1 a
  have Lβ : ∀ a, resp V (β a) = (fun m => if m = a then 1 else 0, 0) := by
    intro a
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
    refine ⟨∑ a, x a • β a + t • α, ?_⟩
    rw [map_add, map_sum, map_smul]
    simp only [map_smul, Lβ, Lα]
    ext m
    · simp [Finset.sum_apply, Prod.fst_sum]
    · simp [Prod.snd_sum]
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] using hle

/-- Eleven is the least number of states that hold nine dualities at full contrast. -/
theorem eleven_least :
    (∃ V : Fin 11 → Fin 9 → ℝ, HoldsFull V) ∧
      ∀ k, k < 11 → ∀ V : Fin k → Fin 9 → ℝ, ¬ HoldsFull V := by
  refine ⟨⟨fun j m => (pts j m : ℝ), holdsFull_nine_eleven⟩, ?_⟩
  intro k hk V hV
  have h10 : 10 ≤ k := holdsFull_ge (by omega : 1 ≤ 9) hV
  have hk10 : k = 10 := by omega
  subst hk10
  exact ten_states_fail V hV

end ObeliskV6.Analysis.Memory.HadamardStatesNine
