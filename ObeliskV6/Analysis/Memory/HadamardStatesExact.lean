import Mathlib
import ObeliskV6.Analysis.Memory.HadamardStates
import ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4

/-!
# The least number of classical states, exactly

Mathlib, over `ℝ`. Continues `HadamardStates` and `HadamardStatesZeroMod4` (`HoldsFull`,
`IsHadamard`, `zero_mod_four`, `one_mod_four`).

**Proved.** Write `P k n` for `∃ V : Fin k → Fin n → ℝ, HoldsFull V`.
* `holds_succ`, `holds_mono`: for `n ≥ 1`, `P k n` and `k ≤ k'` give `P k' n`. The model gains a
  copy of its last state.
* `holds_dropLast`: `k` states that hold `n + 1` dualities hold `n`.
* `not_holds_of_le`: for `n ≥ 1`, no `k ≤ n` states hold `n` dualities at full contrast
  (the map from mixing weights to `(mixture, total weight)` would be onto `ℝⁿ⁺¹`).
* `holds_iff_of_two`: for `n ≥ 1`, if `n + 2` states hold and `n + 1` do not, then `P k n ↔ n + 2 ≤ k`.
* `holds_iff_of_hadamard`: for `n ≥ 1` and a Hadamard matrix of order `n + 1`,
  `P k n ↔ n + 1 ≤ k`.
* `exact_zero_mod_four`: for `t ≥ 1` and a Hadamard matrix of order `4t`, `P k (4t) ↔ 4t + 2 ≤ k`.
* `exact_one_mod_four`: for `t ≥ 1` and a Hadamard matrix of order `4t`, `P k (4t + 1) ↔ 4t + 3 ≤ k`.
* `exact_two_mod_four`: for a Hadamard matrix of order `4t + 4`, `P k (4t + 2) ↔ 4t + 4 ≤ k`
  (the Hadamard simplex with one coordinate dropped).

**Not proved here.** Nothing about the existence of Hadamard matrices, and nothing about `n`
for which no Hadamard matrix of the needed order is given.
-/

namespace ObeliskV6.Analysis.Memory.HadamardStatesExact

open Finset ObeliskV6.Analysis.Memory.HadamardStates ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4

/-- Duplicating the last state: one more state holds the same dualities. -/
theorem holds_succ {n k : ℕ} (hn : 1 ≤ n) {V : Fin k → Fin n → ℝ} (hV : HoldsFull V) :
    ∃ V' : Fin (k + 1) → Fin n → ℝ, HoldsFull V' := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · obtain ⟨w, -, hw1, -⟩ := hV.2 ⟨0, hn⟩ 1 (Or.inl rfl)
      simp at hw1
    · exact ⟨k - 1, by omega⟩
  refine ⟨Fin.snoc (α := fun _ => Fin n → ℝ) V (V (Fin.last k0)), fun j i => ?_, fun i s hs => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j <;> simpa using hV.1 _ i
  · obtain ⟨w, hw0, hw1, hwm⟩ := hV.2 i s hs
    refine ⟨Fin.snoc (α := fun _ => ℝ) w 0, fun j => ?_, ?_, fun m => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [hw0]
    · rw [Fin.sum_univ_castSucc]; simp [hw1]
    · rw [Fin.sum_univ_castSucc]; simpa using hwm m

/-- Padding: more states hold whatever fewer states hold. -/
theorem holds_mono {n k k' : ℕ} (hn : 1 ≤ n) (hk : k ≤ k') {V : Fin k → Fin n → ℝ}
    (hV : HoldsFull V) : ∃ V' : Fin k' → Fin n → ℝ, HoldsFull V' := by
  induction k', hk using Nat.le_induction generalizing V with
  | base => exact ⟨V, hV⟩
  | succ k' _ ih =>
    obtain ⟨V', hV'⟩ := ih hV
    exact holds_succ hn hV'

/-- Dropping the last coordinate. -/
theorem holds_dropLast {n k : ℕ} {V : Fin k → Fin (n + 1) → ℝ} (hV : HoldsFull V) :
    HoldsFull (fun j (m : Fin n) => V j m.castSucc) := by
  refine ⟨fun j i => hV.1 j _, fun i s hs => ?_⟩
  obtain ⟨w, hw0, hw1, hwm⟩ := hV.2 i.castSucc s hs
  exact ⟨w, hw0, hw1, fun m => by simpa using hwm m.castSucc⟩

/-- Fewer than `n + 1` states never hold `n ≥ 1` dualities at full contrast. -/
theorem not_holds_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (V : Fin k → Fin n → ℝ) :
    ¬ HoldsFull V := by
  intro hV
  have mix : ∀ (i : Fin n) (s : ℝ), (s = 1 ∨ s = -1) →
      ((fun m : Fin n => if m = i then s else 0), (1 : ℝ)) ∈ LinearMap.range (resp V) := by
    intro i s hs
    obtain ⟨w, -, hw1, hwm⟩ := hV.2 i s hs
    exact ⟨w, by rw [resp_apply]; exact Prod.ext (funext hwm) hw1⟩
  have hunit : ∀ i : Fin n, ((Pi.single i 1 : Fin n → ℝ), (0 : ℝ)) ∈ LinearMap.range (resp V) := by
    intro i
    have h := (LinearMap.range (resp V)).smul_mem (1 / 2 : ℝ)
      ((LinearMap.range (resp V)).sub_mem (mix i 1 (Or.inl rfl)) (mix i (-1) (Or.inr rfl)))
    convert h using 1
    refine Prod.ext (funext fun m => ?_) (by simp)
    by_cases hm : m = i
    · simp [hm]; norm_num
    · simp [hm]
  have hzero : ((0 : Fin n → ℝ), (1 : ℝ)) ∈ LinearMap.range (resp V) := by
    have h := (LinearMap.range (resp V)).smul_mem (1 / 2 : ℝ)
      ((LinearMap.range (resp V)).add_mem (mix ⟨0, hn⟩ 1 (Or.inl rfl))
        (mix ⟨0, hn⟩ (-1) (Or.inr rfl)))
    convert h using 1
    refine Prod.ext (funext fun m => ?_) (by simp; norm_num)
    by_cases hm : m = ⟨0, hn⟩ <;> simp [hm]
  have htop : LinearMap.range (resp V) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, c⟩ -
    have e : (x, c) = ∑ i, x i • ((Pi.single i 1 : Fin n → ℝ), (0 : ℝ)) +
        c • ((0 : Fin n → ℝ), (1 : ℝ)) := by
      refine Prod.ext (funext fun m => ?_) ?_
      · simp [Finset.sum_apply, Pi.single_apply, Prod.fst_sum]
      · simp [Prod.snd_sum]
    rw [e]
    exact (LinearMap.range (resp V)).add_mem
      ((LinearMap.range (resp V)).sum_mem fun i _ => (LinearMap.range (resp V)).smul_mem _ (hunit i))
      ((LinearMap.range (resp V)).smul_mem _ hzero)
  have h := LinearMap.finrank_range_le (resp V)
  rw [htop, finrank_top] at h
  simp at h
  omega

/-- The exact minimum from one construction and one obstruction. -/
theorem holds_iff_of_two {n : ℕ} (hn : 1 ≤ n) (hup : ∃ V : Fin (n + 2) → Fin n → ℝ, HoldsFull V)
    (hlow : ∀ V : Fin (n + 1) → Fin n → ℝ, ¬ HoldsFull V) (k : ℕ) :
    (∃ V : Fin k → Fin n → ℝ, HoldsFull V) ↔ n + 2 ≤ k := by
  constructor
  · rintro ⟨V, hV⟩
    by_contra hlt
    obtain ⟨V', hV'⟩ := holds_mono hn (show k ≤ n + 1 by omega) hV
    exact hlow V' hV'
  · intro hk
    obtain ⟨V, hV⟩ := hup
    exact holds_mono hn hk hV

/-- With a Hadamard matrix of order `n + 1`, the least number of states is exactly `n + 1`. -/
theorem holds_iff_of_hadamard {n : ℕ} (hn : 1 ≤ n) (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hH : IsHadamard H) (k : ℕ) :
    (∃ V : Fin k → Fin n → ℝ, HoldsFull V) ↔ n + 1 ≤ k := by
  constructor
  · rintro ⟨V, hV⟩
    by_contra hlt
    exact not_holds_of_le hn (by omega) V hV
  · intro hk
    exact holds_mono hn hk (holds_of_hadamard hH)

/-- `n = 4t`: with a Hadamard matrix of order `4t`, the least number of states is `4t + 2`. -/
theorem exact_zero_mod_four (t : ℕ) (ht : 1 ≤ t) (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℝ)
    (hH : IsHadamard H) (k : ℕ) :
    (∃ V : Fin k → Fin (4 * t) → ℝ, HoldsFull V) ↔ 4 * t + 2 ≤ k := by
  obtain ⟨hup, hlow⟩ := zero_mod_four t ht H hH
  exact holds_iff_of_two (by omega) hup hlow k

/-- `n = 4t + 1`: with a Hadamard matrix of order `4t`, the least number of states is `4t + 3`. -/
theorem exact_one_mod_four (t : ℕ) (ht : 1 ≤ t) (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℝ)
    (hH : IsHadamard H) (k : ℕ) :
    (∃ V : Fin k → Fin (4 * t + 1) → ℝ, HoldsFull V) ↔ 4 * t + 3 ≤ k := by
  obtain ⟨hup, hlow⟩ := one_mod_four t ht H hH
  exact holds_iff_of_two (n := 4 * t + 1) (by omega) hup hlow k

/-- `n = 4t + 2`: with a Hadamard matrix of order `4t + 4`, the least number of states is
`4t + 4`. -/
theorem exact_two_mod_four (t : ℕ) (H : Matrix (Fin (4 * t + 4)) (Fin (4 * t + 4)) ℝ)
    (hH : IsHadamard H) (k : ℕ) :
    (∃ V : Fin k → Fin (4 * t + 2) → ℝ, HoldsFull V) ↔ 4 * t + 4 ≤ k := by
  have hup : ∃ V : Fin (4 * t + 2 + 2) → Fin (4 * t + 2) → ℝ, HoldsFull V :=
    ⟨_, holds_dropLast (holds_of_hadamard (n := 4 * t + 3) hH)⟩
  have hlow : ∀ V : Fin (4 * t + 2 + 1) → Fin (4 * t + 2) → ℝ, ¬ HoldsFull V :=
    even_needs_more' ⟨2 * t + 1, by ring⟩ (by omega)
  exact holds_iff_of_two (n := 4 * t + 2) (by omega) hup hlow k

end ObeliskV6.Analysis.Memory.HadamardStatesExact

