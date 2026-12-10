/-!
# The one-bit theorem: below one bit of collision entropy, a symmetric response law has harmonic
# conjugation as its majority

Lean core only. Rationals; finitely supported laws.

**Setting.** Normalise an unordered pair of ports to `{0, ∞}` and the probe to `1`. A response then
moves the probe by a nonzero multiplier `u`: `u = 1` leaves it, `u = −1` is harmonic conjugation
(the reflection fixing both ports, `Forms.Traceless`). Swapping the two ports (`x ↦ 1/x`) fixes the
probe and replaces `u` by `u⁻¹`. A **response law** is a list `atoms` of distinct nonzero
rationals and weights `w` (`w ≥ 0`, zero off `atoms`, total `1`). It is **symmetric** when
`w u = w u⁻¹` for every `u`. Its **collision probability** is `C = Σ w(u)²`; `C > ½` says the
collision entropy `−log₂ C` is below one bit (the logarithm is not needed here).

Proved:
* `collision_le_max`: if every weight is `≤ M` then `C ≤ M` (`C = Σ w² ≤ M Σ w`).
* `exists_majority`, `majority_unique`: `C > ½` gives exactly one atom of weight `> ½`.
* `self_inverse`: a nonzero rational equal to its inverse is `1` or `−1`.
* `one_bit`: **if the law is symmetric, `C > ½`, and leaving the probe is not a majority
  (`w 1 ≤ ½`), then harmonic conjugation is: `w (−1) > ½`.**
* `one_bit_sharp`: the law `½δ₂ + ½δ_{1/2}` is symmetric, has `C = ½` exactly and weight `0` at
  both `1` and `−1`: at one bit the conclusion fails.
* `one_bit_not_necessary`: `0.6 δ₋₁ + 0.2 δ₂ + 0.2 δ_{1/2}` has a harmonic majority with
  `C = 0.44 < ½`: the condition is sufficient, not necessary.
* `collision_le_two_point`: for an atom of weight `m`, `C ≤ m² + (1 − m)²`, so the majority's
  weight satisfies `(2m − 1)² ≥ 2C − 1`, i.e. `m ≥ (1 + √(2C − 1))/2`; `two_point_attains`: the
  law `m δ₋₁ + (1 − m) δ₁` attains it.
* `contraction_stays`: along `(1 − t)μ + tδ_s` toward the majority atom `s` (weight `m ≥ C`),
  the collision `(1 − t)²C + 2t(1 − t)m + t²` never drops below `C`: the law stays below one bit
  all the way to `δ_s`, so the laws below one bit with majority at `+1` and at `−1` each contract to
  their endpoint (the two classes of the derivation).

**Prior work.** Each ingredient is classical: `C ≤ max w` is collision entropy bounding min-entropy
from above, `H₂ ≥ H_∞`, an instance of the monotonicity of Rényi entropies in their order (A. Rényi,
"On measures of entropy and information", Proc. Fourth Berkeley Symp. Math. Statist. Prob., vol. 1,
1961; reviewed with the divergences in T. van Erven and P. Harremoës, IEEE Trans. Inf. Theory 60
(2014) 3797, arXiv:1206.2459); `±1` are the only self-inverse rationals; and the barrier of
`Analysis.Information.OneBitBarrier` is the intermediate value theorem. This module adds the
combined statement, which a search did not find stated elsewhere: inversion symmetry and less than
one bit of collision entropy select harmonic conjugation as the majority response, sharp at one bit.
-/
namespace ObeliskV6.Bridges.Information.OneBit

/-- `Σ_{a ∈ l} f a`. -/
def lsum (l : List Rat) (f : Rat → Rat) : Rat := (l.map f).sum

theorem lsum_cons (a : Rat) (l : List Rat) (f : Rat → Rat) : lsum (a :: l) f = f a + lsum l f := by
  simp [lsum]

theorem lsum_nil (f : Rat → Rat) : lsum [] f = 0 := rfl

theorem lsum_nonneg {l : List Rat} {f : Rat → Rat} (h : ∀ a, a ∈ l → 0 ≤ f a) : 0 ≤ lsum l f := by
  induction l with
  | nil => simp [lsum]
  | cons a t ih =>
    rw [lsum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    grind

/-- A response law. -/
structure Law where
  atoms : List Rat
  w : Rat → Rat
  nodup : atoms.Nodup
  nonneg : ∀ u, 0 ≤ w u
  support : ∀ u, u ∉ atoms → w u = 0
  nonzero : ∀ u, u ∈ atoms → u ≠ 0
  total : lsum atoms w = 1

def Law.C (μ : Law) : Rat := lsum μ.atoms (fun u => μ.w u * μ.w u)

def Law.Symmetric (μ : Law) : Prop := ∀ u, μ.w u = μ.w u⁻¹

theorem sq_le_of_le {x M : Rat} (h0 : 0 ≤ x) (h1 : x ≤ M) : x * x ≤ M * x :=
  Rat.mul_le_mul_of_nonneg_right h1 h0

theorem lsum_sq_le (l : List Rat) (f : Rat → Rat) (M : Rat) (h0 : ∀ a, a ∈ l → 0 ≤ f a)
    (h1 : ∀ a, a ∈ l → f a ≤ M) : lsum l (fun u => f u * f u) ≤ M * lsum l f := by
  induction l with
  | nil => simp [lsum]
  | cons a t ih =>
    rw [lsum_cons, lsum_cons]
    have ha := sq_le_of_le (h0 a (List.mem_cons_self ..)) (h1 a (List.mem_cons_self ..))
    have := ih (fun b hb => h0 b (List.mem_cons_of_mem _ hb)) (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
    grind

/-- `C ≤ M` when every weight is `≤ M`. -/
theorem collision_le_max (μ : Law) (M : Rat) (h : ∀ u, μ.w u ≤ M) : μ.C ≤ M := by
  have := lsum_sq_le μ.atoms μ.w M (fun a _ => μ.nonneg a) (fun a _ => h a)
  unfold Law.C; rw [μ.total] at this; grind

theorem exists_majority (μ : Law) (hC : 1 / 2 < μ.C) : ∃ u, 1 / 2 < μ.w u := by
  apply Classical.byContradiction
  intro hn
  have h : ∀ u, μ.w u ≤ 1 / 2 := fun u => by
    have : ¬ (1 / 2 < μ.w u) := fun hu => hn ⟨u, hu⟩
    grind
  have := collision_le_max μ (1 / 2) h
  grind

theorem lsum_erase (l : List Rat) (f : Rat → Rat) {a : Rat} (ha : a ∈ l) :
    lsum l f = f a + lsum (l.erase a) f := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    by_cases hab : b = a
    · subst hab; simp [lsum, List.erase_cons_head]
    · rw [List.erase_cons_tail (by simpa using hab), lsum_cons, lsum_cons]
      rcases List.mem_cons.mp ha with e | ha'
      · exact absurd e.symm hab
      · rw [ih ha']; grind

theorem le_lsum (l : List Rat) (f : Rat → Rat) (h0 : ∀ a, 0 ≤ f a) {a : Rat} (ha : a ∈ l) :
    f a ≤ lsum l f := by
  rw [lsum_erase l f ha]
  have := lsum_nonneg (l := l.erase a) (f := f) (fun x _ => h0 x)
  grind

theorem two_le (l : List Rat) (f : Rat → Rat) (hl : l.Nodup) (h0 : ∀ a, 0 ≤ f a) {a b : Rat}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : f a + f b ≤ lsum l f := by
  rw [lsum_erase l f ha]
  have hb' : b ∈ l.erase a := (List.Nodup.mem_erase_iff hl).mpr ⟨fun e => hab e.symm, hb⟩
  have := le_lsum (l.erase a) f h0 hb'
  grind

theorem mem_of_pos (μ : Law) {u : Rat} (h : 0 < μ.w u) : u ∈ μ.atoms := by
  apply Classical.byContradiction
  intro hn; have := μ.support u hn; grind

theorem majority_unique (μ : Law) {a b : Rat} (ha : 1 / 2 < μ.w a) (hb : 1 / 2 < μ.w b) : a = b := by
  apply Classical.byContradiction
  intro hab
  have := two_le μ.atoms μ.w μ.nodup μ.nonneg (mem_of_pos μ (by grind)) (mem_of_pos μ (by grind)) hab
  rw [μ.total] at this
  grind

/-- A nonzero rational equal to its own inverse is `1` or `−1`. -/
theorem self_inverse {u : Rat} (h0 : u ≠ 0) (h : u = u⁻¹) : u = 1 ∨ u = -1 := by
  have h1 : u * u = 1 := by
    have := Rat.mul_inv_cancel u h0
    rw [← h] at this; exact this
  have : (u - 1) * (u + 1) = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with e | e
  · left; grind
  · right; grind

/-- **The one-bit theorem.** -/
theorem one_bit (μ : Law) (hsym : μ.Symmetric) (hC : 1 / 2 < μ.C) (hid : μ.w 1 ≤ 1 / 2) :
    1 / 2 < μ.w (-1) := by
  obtain ⟨u, hu⟩ := exists_majority μ hC
  have hu' : 1 / 2 < μ.w u⁻¹ := by rw [← hsym u]; exact hu
  have he := majority_unique μ hu hu'
  have hne : u ≠ 0 := μ.nonzero u (mem_of_pos μ (by grind))
  rcases self_inverse hne he with e | e
  · rw [e] at hu; grind
  · rw [e] at hu; exact hu

/-! ## Sharpness -/

def sharpW (u : Rat) : Rat := if u = 2 ∨ u = 1 / 2 then 1 / 2 else 0

def sharp : Law where
  atoms := [2, 1 / 2]
  w := sharpW
  nodup := by decide +kernel
  nonneg := fun u => by unfold sharpW; split <;> decide +kernel
  support := fun u hu => by
    unfold sharpW
    have : ¬ (u = 2 ∨ u = 1 / 2) := by
      intro h; rcases h with h | h <;> (subst h; exact hu (by decide +kernel))
    simp [this]
  nonzero := by decide +kernel
  total := by simp [lsum, sharpW]; decide +kernel

/-- **At one bit the conclusion fails.** -/
theorem one_bit_sharp :
    sharp.Symmetric ∧ sharp.C = 1 / 2 ∧ sharp.w 1 = 0 ∧ sharp.w (-1) = 0 := by
  refine ⟨fun u => ?_, ?_, ?_, ?_⟩
  · show sharpW u = sharpW u⁻¹
    unfold sharpW
    by_cases h1 : u = 2
    · subst h1; decide +kernel
    · by_cases h2 : u = 1 / 2
      · subst h2; decide +kernel
      · have h3 : ¬ (u⁻¹ = 2) := by
          intro e; apply h2; rw [← Rat.inv_inv u, e]; decide +kernel
        have h4 : ¬ (u⁻¹ = 1 / 2) := by
          intro e; apply h1; rw [← Rat.inv_inv u, e]; decide +kernel
        simp [h1, h2, h3, h4]
  · show lsum [2, 1 / 2] (fun u => sharpW u * sharpW u) = 1 / 2
    simp [lsum, sharpW]; decide +kernel
  · show sharpW 1 = 0; unfold sharpW; decide +kernel
  · show sharpW (-1) = 0; unfold sharpW; decide +kernel

/-- `0.6 δ₋₁ + 0.2 δ₂ + 0.2 δ_{1/2}`: harmonic majority with `C = 0.44`. -/
theorem one_bit_not_necessary :
    let w := fun u : Rat => if u = -1 then (3 / 5 : Rat) else if u = 2 ∨ u = 1 / 2 then 1 / 5 else 0
    lsum [-1, 2, 1 / 2] (fun u => w u * w u) = 11 / 25 ∧ 1 / 2 < w (-1) := by
  simp [lsum]; decide +kernel

/-! ## The majority's weight, and the two classes -/

theorem lsum_sq_le_sq (l : List Rat) (f : Rat → Rat) (h0 : ∀ a, a ∈ l → 0 ≤ f a) :
    lsum l (fun u => f u * f u) ≤ lsum l f * lsum l f := by
  induction l with
  | nil => simp [lsum]
  | cons a t ih =>
    rw [lsum_cons, lsum_cons]
    have ha := h0 a (List.mem_cons_self ..)
    have hs := lsum_nonneg (l := t) (f := f) (fun b hb => h0 b (List.mem_cons_of_mem _ hb))
    have := ih (fun b hb => h0 b (List.mem_cons_of_mem _ hb))
    have : 0 ≤ f a * lsum t f := Rat.mul_nonneg ha hs
    grind

/-- **`C ≤ m² + (1 − m)²`** for an atom of weight `m`. -/
theorem collision_le_two_point (μ : Law) {a : Rat} (ha : a ∈ μ.atoms) :
    μ.C ≤ μ.w a * μ.w a + (1 - μ.w a) * (1 - μ.w a) := by
  unfold Law.C
  have h1 := lsum_erase μ.atoms (fun u => μ.w u * μ.w u) ha
  have h2 := lsum_erase μ.atoms μ.w ha
  rw [μ.total] at h2
  have h3 := lsum_sq_le_sq (μ.atoms.erase a) μ.w (fun b _ => μ.nonneg b)
  have h4 : lsum (μ.atoms.erase a) μ.w = 1 - μ.w a := by grind
  rw [h4] at h3
  grind

/-- The two-point law `m δ₋₁ + (1 − m) δ₁` attains the bound. -/
theorem two_point_attains (m : Rat) :
    lsum [-1, 1] (fun u => (if u = -1 then m else 1 - m) * (if u = -1 then m else 1 - m)) =
      m * m + (1 - m) * (1 - m) := by
  simp [lsum]; grind

/-- **The contraction toward the majority stays below one bit.** -/
theorem contraction_stays (C m t : Rat) (hC : C ≤ m) (hm : m ≤ 1) (hC0 : 0 ≤ C) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    C ≤ (1 - t) * (1 - t) * C + 2 * t * (1 - t) * m + t * t := by
  have a1 : 0 ≤ 2 * t * (1 - t) := by
    have := Rat.mul_nonneg ht0 (show (0 : Rat) ≤ 1 - t by grind); grind
  have a2 : 2 * t * (1 - t) * C ≤ 2 * t * (1 - t) * m := Rat.mul_le_mul_of_nonneg_left hC a1
  have a3 : t * t * C ≤ t * t := by
    have h := Rat.mul_le_mul_of_nonneg_left (show C ≤ 1 by grind) (Rat.mul_nonneg ht0 ht0)
    grind
  grind

end ObeliskV6.Bridges.Information.OneBit
