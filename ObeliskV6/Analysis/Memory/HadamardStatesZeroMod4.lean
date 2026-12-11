import Mathlib
import ObeliskV6.Analysis.Memory.HadamardStates

/-!
# `n + 2` classical states at `n ≡ 0` and `n ≡ 1 (mod 4)`

Mathlib, over `ℝ`. Continues `HadamardStates` (`HoldsFull`, `IsHadamard`, `holds_of_hadamard`).

**Proved.**
* `holds_addAxis`: if `k` states hold `n` dualities at full contrast (`HoldsFull`), then `k + 2`
  states hold `n + 1`. Add a new first coordinate that reads `0` on every old state, plus the two
  states `±e₀` (`addAxis`).
* `holds_pairUp`: if `k + 1` states hold `n` dualities at full contrast, then `k + 4` states hold
  `n + 2`. Drop the last state `w`. Pad the others with `(0, 0)` and add `(1, −1 | −w)`,
  `(−1, −1 | w)`, `(1, 1 | w)` and `(−1, 1 | −w)` (`pairUp`).
* `holds_of_hadamard_addAxis`: from a Hadamard matrix of order `r + 1`, `r + 3` states hold
  `r + 1` dualities at full contrast.
* `holds_of_hadamard_pairUp`: from a Hadamard matrix of order `m + 1`, `m + 4` states hold `m + 2`
  dualities at full contrast.
* `even_needs_more'`: `even_needs_more` restated for any even `n ≥ 2`. `n + 1` states do not hold
  `n` dualities at full contrast.
* `no_hadamard_two_mod_four`: no Hadamard matrix has order `4r + 2` with `r ≥ 1`.
* `zero_mod_four`: for `t ≥ 1`, if a Hadamard matrix of order `4t` exists, then `4t + 2` states
  hold `4t` dualities at full contrast and `4t + 1` states do not.
* `one_mod_four`: for `t ≥ 1`, if a Hadamard matrix of order `4t` exists, then `4t + 3` states
  hold `4t + 1` dualities at full contrast and `4t + 2` states do not.

**Not proved here.** Neither theorem rules out fewer than `n + 1` states, so they do not state
`k(n) = n + 2` as a minimum over all `k`. Nothing is claimed about the existence of Hadamard
matrices.
-/

namespace ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4

open Finset ObeliskV6.Analysis.Memory.HadamardStates

/-- A new first coordinate: every old state reads `0` there, and two new states read `±1` there and
`0` everywhere else. `k` states in dimension `n` become `k + 2` states in dimension `n + 1`. -/
def addAxis {n k : ℕ} (V : Fin k → Fin n → ℝ) : Fin (k + 2) → Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => Fin (n + 1) → ℝ)
    (Fin.snoc (α := fun _ => Fin (n + 1) → ℝ)
      (fun j => (Fin.cons (0 : ℝ) (V j) : Fin (n + 1) → ℝ))
      (Fin.cons (1 : ℝ) (0 : Fin n → ℝ) : Fin (n + 1) → ℝ))
    (Fin.cons (-1 : ℝ) (0 : Fin n → ℝ) : Fin (n + 1) → ℝ)

theorem sum_two {k : ℕ} (f : Fin (k + 2) → ℝ) :
    ∑ j, f j = ∑ j : Fin k, f j.castSucc.castSucc + f (Fin.last k).castSucc + f (Fin.last (k + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]

/-- `addAxis` keeps full contrast. -/
theorem holds_addAxis {n k : ℕ} {V : Fin k → Fin n → ℝ} (hV : HoldsFull V) :
    HoldsFull (addAxis V) := by
  refine ⟨fun j i => ?_, fun i s hs => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) i <;> simp [addAxis]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp [addAxis]
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp [addAxis]
        · simpa [addAxis] using hV.1 j i
  have hs' : 0 ≤ 1 + s ∧ 0 ≤ 1 - s := by rcases hs with rfl | rfl <;> norm_num
  refine Fin.cases ?_ (fun i => ?_) i
  · refine ⟨Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (fun _ => 0) ((1 + s) / 2))
      ((1 - s) / 2), fun j => ?_, ?_, fun m => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp; linarith
      · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp; linarith
    · rw [sum_two]; simp; ring
    · rw [sum_two]
      refine Fin.cases ?_ (fun m => ?_) m
      · simp [addAxis]; ring
      · simp [addAxis]
  · obtain ⟨w, hw0, hw1, hwm⟩ := hV.2 i s hs
    refine ⟨Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) w 0) 0, fun j => ?_, ?_,
      fun m => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [hw0]
    · rw [sum_two]; simp [hw1]
    · rw [sum_two]
      refine Fin.cases ?_ (fun m => ?_) m
      · simp [addAxis, (Fin.succ_ne_zero i).symm]
      · simp [addAxis, hwm m]

/-- **Hadamard order `n` gives `n + 2` states in dimension `n`.** The Hadamard simplex of order
`r + 1` (`holds_of_hadamard`, dimension `r`) with a new axis: `r + 3` states hold the `2(r + 1)`
preparations of `r + 1` dualities at full contrast. -/
theorem holds_of_hadamard_addAxis {r : ℕ} {H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hH : IsHadamard H) : HoldsFull (addAxis (fun j k => H j 0 * H j k.succ)) :=
  holds_addAxis (holds_of_hadamard hH)

/-- No even dimension `n ≥ 2` is held by `n + 1` states (`even_needs_more`, restated for `n`). -/
theorem even_needs_more' {n : ℕ} (he : Even n) (h2 : 2 ≤ n) (V : Fin (n + 1) → Fin n → ℝ) :
    ¬ HoldsFull V := by
  obtain ⟨r, rfl⟩ := he
  revert V
  rw [← two_mul]
  exact even_needs_more r (by omega)

/-- **`n ≡ 0 (mod 4)`.** If a Hadamard matrix of order `n = 4t ≥ 4` exists, `n + 2` states hold
the `2n` preparations at full contrast, and `n + 1` states do not. -/
theorem zero_mod_four (t : ℕ) (ht : 1 ≤ t) (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℝ)
    (hH : IsHadamard H) :
    (∃ V : Fin (4 * t + 2) → Fin (4 * t) → ℝ, HoldsFull V) ∧
      ∀ V : Fin (4 * t + 1) → Fin (4 * t) → ℝ, ¬ HoldsFull V := by
  refine ⟨?_, even_needs_more' ⟨2 * t, by ring⟩ (by omega)⟩
  obtain ⟨r, hr⟩ : ∃ r, 4 * t = r + 1 := ⟨4 * t - 1, by omega⟩
  revert H
  rw [hr]
  intro H hH
  exact ⟨_, holds_of_hadamard_addAxis hH⟩

/-- Two new first coordinates. The last state `w = V (last k)` is dropped. The other states read
`(0, 0)` on the new coordinates, and four new states are added:
`(1, −1 | −w)`, `(−1, −1 | w)`, `(1, 1 | w)`, `(−1, 1 | −w)`.
`k + 1` states in dimension `n` become `k + 4` states in dimension `n + 2`. -/
def pairUp {n k : ℕ} (V : Fin (k + 1) → Fin n → ℝ) : Fin (k + 4) → Fin (n + 2) → ℝ :=
  let pt : ℝ → ℝ → (Fin n → ℝ) → Fin (n + 2) → ℝ := fun a b y =>
    Fin.cons a (Fin.cons b y : Fin (n + 1) → ℝ)
  let w := V (Fin.last k)
  Fin.snoc (α := fun _ => Fin (n + 2) → ℝ) (Fin.snoc (α := fun _ => Fin (n + 2) → ℝ)
    (Fin.snoc (α := fun _ => Fin (n + 2) → ℝ) (Fin.snoc (α := fun _ => Fin (n + 2) → ℝ)
      (fun j => pt 0 0 (V j.castSucc)) (pt 1 (-1) (-w))) (pt (-1) (-1) w)) (pt 1 1 w))
    (pt (-1) 1 (-w))

theorem sum_four {k : ℕ} (f : Fin (k + 4) → ℝ) :
    ∑ j, f j = ∑ j : Fin k, f j.castSucc.castSucc.castSucc.castSucc +
      f (Fin.last k).castSucc.castSucc.castSucc + f (Fin.last (k + 1)).castSucc.castSucc +
      f (Fin.last (k + 2)).castSucc + f (Fin.last (k + 3)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]

/-- The weights `a, b, c, d` on the four new states, `0` on the old ones. -/
def w4 {k : ℕ} (f : Fin k → ℝ) (a b c d : ℝ) : Fin (k + 4) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ)
    (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) f a) b) c) d

/-- `pairUp` keeps full contrast. -/
theorem holds_pairUp {n k : ℕ} {V : Fin (k + 1) → Fin n → ℝ} (hV : HoldsFull V) :
    HoldsFull (pairUp V) := by
  have hc := hV.1
  have hneg : ∀ j i, |-V j i| ≤ 1 := fun j i => by rw [abs_neg]; exact hc j i
  refine ⟨fun j i => ?_, fun i s hs => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [pairUp]
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp [pairUp, hc]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [pairUp]
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp [pairUp, hc]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [pairUp]
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp [pairUp, hc]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [pairUp]
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp [pairUp, hc]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [pairUp]
      · refine Fin.cases ?_ (fun i => ?_) i <;> simp [pairUp, hc]
  have h1 : ∀ m : Fin n, (m.succ.succ : Fin (n + 2)) ≠ 1 := fun m h => by
    have := congrArg Fin.val h
    rw [Fin.val_succ, Fin.val_succ, Fin.val_one] at this
    omega
  have hs' : 0 ≤ 1 + s ∧ 0 ≤ 1 - s := by rcases hs with rfl | rfl <;> norm_num
  have nn : ∀ {f : Fin k → ℝ} {a b c d : ℝ}, (∀ j, 0 ≤ f j) → 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      ∀ j, 0 ≤ w4 f a b c d j := by
    intro f a b c d hf ha hb hc hd j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [w4] using hd
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [w4] using hc
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [w4] using hb
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [w4] using ha
    · simpa [w4] using hf j
  refine Fin.cases ?_ (fun i => ?_) i
  · -- first new coordinate: halves of (1,−1|−w),(1,1|w) or of (−1,−1|w),(−1,1|−w)
    refine ⟨w4 (fun _ => 0) ((1 + s) / 4) ((1 - s) / 4) ((1 + s) / 4) ((1 - s) / 4),
      nn (fun _ => le_rfl) (by linarith) (by linarith) (by linarith) (by linarith), ?_,
      fun m => ?_⟩
    · rw [sum_four]; simp [w4]; ring
    · rw [sum_four]
      refine Fin.cases ?_ (fun m => ?_) m
      · simp [w4, pairUp]; ring
      refine Fin.cases ?_ (fun m => ?_) m
      · simp [w4, pairUp]
      · simp [w4, pairUp]
  refine Fin.cases ?_ (fun i => ?_) i
  · -- second new coordinate: halves of (1,1|w),(−1,1|−w) or of (1,−1|−w),(−1,−1|w)
    refine ⟨w4 (fun _ => 0) ((1 - s) / 4) ((1 - s) / 4) ((1 + s) / 4) ((1 + s) / 4),
      nn (fun _ => le_rfl) (by linarith) (by linarith) (by linarith) (by linarith), ?_,
      fun m => ?_⟩
    · rw [sum_four]; simp [w4]; ring
    · rw [sum_four]
      refine Fin.cases ?_ (fun m => ?_) m
      · simp [w4, pairUp]
      refine Fin.cases ?_ (fun m => ?_) m
      · simp [w4, pairUp]; ring
      · simp [w4, pairUp, h1]
  · -- old coordinate: the old mixture, with the weight of `w` split over (−1,−1|w),(1,1|w)
    obtain ⟨u, hu0, hu1, hum⟩ := hV.2 i s hs
    have hl := hu0 (Fin.last k)
    refine ⟨w4 (fun j => u j.castSucc) 0 (u (Fin.last k) / 2) (u (Fin.last k) / 2) 0,
      nn (fun j => hu0 _) le_rfl (by linarith) (by linarith) le_rfl, ?_, fun m => ?_⟩
    · rw [sum_four, ← hu1, Fin.sum_univ_castSucc]; simp [w4]; ring
    · rw [sum_four]
      refine Fin.cases ?_ (fun m => ?_) m
      · simp [w4, pairUp, (Fin.succ_ne_zero _).symm]
      refine Fin.cases ?_ (fun m => ?_) m
      · simp [w4, pairUp, (h1 i).symm]
      · have := hum m
        rw [Fin.sum_univ_castSucc] at this
        simp [w4, pairUp]
        rw [← this]; ring

/-- **Hadamard order `m + 1` gives `m + 4` states in dimension `m + 2`** (`n ≡ 1 (mod 4)` when
`m + 1 ≡ 0 (mod 4)`): `pairUp` applied to the Hadamard simplex of `holds_of_hadamard`. -/
theorem holds_of_hadamard_pairUp {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hH : IsHadamard H) : HoldsFull (pairUp (fun j k => H j 0 * H j k.succ)) :=
  holds_pairUp (holds_of_hadamard hH)

/-- No Hadamard matrix has order `4r + 2` with `r ≥ 1`: for three rows `a, b, c`, each
`(aₓ + bₓ)(aₓ + cₓ)` is `0` or `4`, and these sum to the order. -/
theorem no_hadamard_two_mod_four (r : ℕ) (hr : 1 ≤ r)
    (H : Matrix (Fin (4 * r + 2)) (Fin (4 * r + 2)) ℝ) : ¬ IsHadamard H := by
  intro hH
  have row : ∀ a b, ∑ c, H a c * H b c = if a = b then ((4 * r + 2 : ℕ) : ℝ) else 0 := by
    intro a b
    have := congrFun (congrFun hH.2 a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at this
    rw [this]; split_ifs <;> simp
  let r0 : Fin (4 * r + 2) := ⟨0, by omega⟩
  let r1 : Fin (4 * r + 2) := ⟨1, by omega⟩
  let r2 : Fin (4 * r + 2) := ⟨2, by omega⟩
  have h01 : r0 ≠ r1 := by simp [r0, r1]
  have h02 : r0 ≠ r2 := by simp [r0, r2, Fin.ext_iff]
  have h12 : r1 ≠ r2 := by simp [r1, r2, Fin.ext_iff]
  set t : Fin (4 * r + 2) → ℝ := fun c => (H r0 c + H r1 c) * (H r0 c + H r2 c) with ht
  have h04 : ∀ c, t c = 4 * (if t c = 4 then 1 else 0) := by
    intro c
    simp only [ht]
    rcases hH.1 r0 c with e0 | e0 <;> rcases hH.1 r1 c with e1 | e1 <;>
      rcases hH.1 r2 c with e2 | e2 <;> rw [e0, e1, e2] <;> norm_num
  have hexp : ∀ c, t c = H r0 c * H r0 c + H r0 c * H r2 c + H r1 c * H r0 c + H r1 c * H r2 c :=
    fun c => by simp only [ht]; ring
  have hsum : ∑ c, t c = ((4 * r + 2 : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun c _ => hexp c, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, row, row, row, row]
    simp [h02, h01.symm, h12]
  rw [Finset.sum_congr rfl fun c _ => h04 c, ← Finset.mul_sum, Finset.sum_boole] at hsum
  have key : ((4 * r + 2 : ℕ) : ℝ) = ((4 * (Finset.univ.filter fun c => t c = 4).card : ℕ) : ℝ) := by
    rw [← hsum]; push_cast; ring
  have := Nat.cast_injective key
  omega

/-- **`n ≡ 1 (mod 4)`.** If a Hadamard matrix of order `n − 1 = 4t ≥ 4` exists, `n + 2` states
hold the `2n` preparations of `n = 4t + 1` dualities at full contrast. `n + 1` states do not,
since no Hadamard matrix has order `n + 1 = 4t + 2`. -/
theorem one_mod_four (t : ℕ) (ht : 1 ≤ t) (H : Matrix (Fin (4 * t)) (Fin (4 * t)) ℝ)
    (hH : IsHadamard H) :
    (∃ V : Fin (4 * t + 3) → Fin (4 * t + 1) → ℝ, HoldsFull V) ∧
      ∀ V : Fin (4 * t + 2) → Fin (4 * t + 1) → ℝ, ¬ HoldsFull V := by
  refine ⟨?_, fun V hV => ?_⟩
  · obtain ⟨r, hr⟩ : ∃ r, 4 * t = r + 1 := ⟨4 * t - 1, by omega⟩
    revert H
    rw [hr]
    intro H hH
    exact ⟨_, holds_of_hadamard_pairUp hH⟩
  · obtain ⟨H', hH'⟩ := hadamard_of_holds hV
    exact no_hadamard_two_mod_four t ht H' hH'

end ObeliskV6.Analysis.Memory.HadamardStatesZeroMod4

