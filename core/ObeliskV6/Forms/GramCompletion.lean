import ObeliskV6.Forms.ResponseSufficiency

/-!
# Sparse data fix the geometry exactly when the Gram completion is unique

Lean core only. Builds on `Forms.ResponseSufficiency`, where a scalar relation `U_iU_j + U_jU_i =
2c_ij` between two ports is the Gram entry `c_ij = 2P(+ | +) − 1`, and the Gram matrix is the metric.
Suppose only some pairs are certified (here `c₁₂ = a`, `c₂₃ = b`) and the third, `c₁₃`, is untested.

**1. The completion.** `det_completion`: the unit-diagonal Gram matrix has
`det G = (1 − a²)(1 − b²) − (c − ab)²`. A valid completion (`Valid`: `det G ≥ 0`, which with
`|a|, |b| < 1` forces `c² ≤ 1`, `valid_c_le`) is an interval around `ab` of half-width
`√((1 − a²)(1 − b²))`. `unique_iff`: the completion is unique exactly when
`(1 − a²)(1 − b²) = 0`; otherwise `ab` and `ab + (1 − a²)(1 − b²)` are both valid.

**2. A unique completion forces the untested pair.** `forced_scalar`: if `a² = 1` (first certified
pair at the edge, central `a`), then in a ring with no nonzero square-zero element `U₁ = aU₂`, and
`U₁U₃ + U₃U₁ = 2ab`: the untested anticommutator is the scalar the completion gives. (The symmetric
edge `b² = 1` gives `U₃ = bU₂` and `U₁U₃ + U₃U₁ = 2ab`; e.g. `X, Z, Z` sits in the `b² = 1` branch,
not `U₁ = aU₂`.)

**3. A non-unique completion leaves it free.** `fair_not_enough`: `U₁ = Z ⊗ I`, `U₂ = X ⊗ I`,
`U₃ = Z ⊗ Z` have `C₁₂ = C₂₃ = 0` (fair relations, `D = 1`), but `U₁U₃ + U₃U₁ = 2(I ⊗ Z)`, not a
scalar. Fair relations alone never suffice on unrestricted carriers. In general, the direct sum of
realisations of two different completions has a non-scalar untested anticommutator.

**Not proved here.** The general statement for any pattern of certified pairs (every
finite-dimensional sharp realisation has scalar anticommutators on all pairs iff the partial
correlation matrix has a unique positive semidefinite completion with unit diagonal; positive
semidefinite completion and universal rigidity are cited in the source conversation), and the
second mechanism (an added port over an even Clifford core: `k − 1` anchors suffice, `k − 2` fail).

**Prior work.** Positive semidefinite matrix completion is classical (Grone–Johnson–Sá–Wolkowicz);
this module adds its reading for transition probabilities between ports, the forcing in any ring
at the edge, and the fair-relations witness.
-/
namespace ObeliskV6.Forms.GramCompletion

open Lean.Grind
open ObeliskV6.Forms.ResponseSufficiency (gramDet)

/-! ## 1. The completion of a unit-diagonal Gram matrix -/

/-- `det G = (1 − a²)(1 − b²) − (c − ab)²` for the unit-diagonal Gram matrix with off-diagonal
`a = g₁₂`, `b = g₂₃`, `c = g₃₁`. -/
theorem det_completion (a b c : Rat) :
    gramDet a b c = (1 - a * a) * (1 - b * b) - (c - a * b) * (c - a * b) := by
  simp only [gramDet]; grind

theorem sq_nn (x : Rat) : 0 ≤ x * x := by
  by_cases h : x < 0
  · have := Rat.mul_pos (show 0 < -x by grind) (show 0 < -x by grind); grind
  · exact Rat.mul_nonneg (by grind) (by grind)

/-- A valid completion: the missing entry `c` with `det G ≥ 0` (with `|a|, |b| < 1` this is
positive semidefiniteness: `det G = (1 − a²)(1 − c²) − (b − ac)²` then forces `c² ≤ 1`). -/
def Valid (a b c : Rat) : Prop := 0 ≤ gramDet a b c

theorem valid_c_le (a b c : Rat) (ha : a * a < 1) (h : Valid a b c) : c * c ≤ 1 := by
  simp only [Valid, gramDet] at h
  have e : 1 + 2 * a * b * c - a * a - b * b - c * c =
      (1 - a * a) * (1 - c * c) - (b - a * c) * (b - a * c) := by grind
  rw [e] at h
  have s := sq_nn (b - a * c)
  refine Classical.byContradiction fun hn => ?_
  have : (1 - a * a) * (1 - c * c) < 0 := by
    have := Rat.mul_pos (show 0 < 1 - a * a by grind) (show 0 < -(1 - c * c) by grind); grind
  grind

/-- **The completion is unique exactly when `(1 − a²)(1 − b²) = 0`.** With `|a|, |b| ≤ 1`: if the
product vanishes the only valid `c` is `ab`; if it is positive, `ab` and `ab + D` are both valid
(`D = (1 − a²)(1 − b²) ≤ 1`). -/
theorem unique_iff (a b : Rat) (ha : a * a ≤ 1) (hb : b * b ≤ 1) :
    (∀ c c', Valid a b c → Valid a b c' → c = c') ↔ (1 - a * a) * (1 - b * b) = 0 := by
  have hD : 0 ≤ (1 - a * a) * (1 - b * b) := Rat.mul_nonneg (by grind) (by grind)
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have hpos : 0 < (1 - a * a) * (1 - b * b) := by grind
    have hle : (1 - a * a) * (1 - b * b) ≤ 1 := by
      have h1 := Rat.mul_nonneg (sq_nn a) (show 0 ≤ 1 - b * b by grind)
      have h2 := sq_nn b
      grind
    have v1 : Valid a b (a * b) := by
      simp only [Valid]; rw [det_completion]; grind
    have v2 : Valid a b (a * b + (1 - a * a) * (1 - b * b)) := by
      simp only [Valid]; rw [det_completion]
      generalize (1 - a * a) * (1 - b * b) = D at hpos hle ⊢
      have : D * D ≤ D := by
        have := Rat.mul_nonneg (Rat.le_of_lt hpos) (show 0 ≤ 1 - D by grind); grind
      grind
    have := h _ _ v1 v2
    grind
  · intro h0 c c' hc hc'
    simp only [Valid] at hc hc'
    rw [det_completion, h0] at hc hc'
    have z1 : (c - a * b) * (c - a * b) = 0 := by have := sq_nn (c - a * b); grind
    have z2 : (c' - a * b) * (c' - a * b) = 0 := by have := sq_nn (c' - a * b); grind
    rcases Rat.mul_eq_zero.mp z1 with e1 | e1 <;> rcases Rat.mul_eq_zero.mp z2 with e2 | e2 <;> grind

/-! ## 2. A unique completion forces the missing anticommutator -/

section Ring
variable {R : Type} [Ring R]

theorem ma (a b c : R) : a * b * c = a * (b * c) := Semiring.mul_assoc a b c

/-- **Forward direction.** Ports `U₁, U₂, U₃` (involutions) with `U₁U₂ + U₂U₁ = 2a`,
`U₂U₃ + U₃U₂ = 2b` for central `a` with `a² = 1` (the completion is unique): in a ring with no
nonzero square-zero element, `U₁ = aU₂` and `U₁U₃ + U₃U₁ = 2ab`, a scalar. -/
theorem forced_scalar (U1 U2 U3 a b : R) (ha : ∀ x : R, a * x = x * a) (haa : a * a = 1)
    (h1 : U1 * U1 = 1) (h2 : U2 * U2 = 1)
    (h12 : U1 * U2 + U2 * U1 = a + a) (h23 : U2 * U3 + U3 * U2 = b + b)
    (reduced : ∀ x : R, x * x = 0 → x = 0) :
    U1 = a * U2 ∧ U1 * U3 + U3 * U1 = a * b + a * b := by
  have c : ∀ x y : R, x * (a * y) = a * (x * y) := fun x y => by rw [← ma, ← ha x, ma]
  have e : (U1 - a * U2) * (U1 - a * U2) = 0 := by
    simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib, Ring.neg_mul,
      Ring.mul_neg, ma, c, h1, h2]
    have : a * (a * 1) = 1 := by rw [Semiring.mul_one, haa]
    have h12' : a * (U1 * U2) + a * (U2 * U1) = a * (a + a) := by
      rw [← Semiring.left_distrib, h12]
    rw [Semiring.left_distrib, haa] at h12'
    rw [this]
    grind
  have hU : U1 = a * U2 := by
    have := reduced _ e; grind
  refine ⟨hU, ?_⟩
  rw [hU, ma, c, ← Semiring.left_distrib, h23, Semiring.left_distrib]

end Ring

/-! ## 3. A non-unique completion leaves the missing anticommutator free -/

/-- `4 × 4` integer matrices as entry functions on `ℤ² ⊗ ℤ²`, index `2i + j`. -/
def mul4 (A B : Nat → Nat → Int) (r c : Nat) : Int :=
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c

def kron (A B : Nat → Nat → Int) (r c : Nat) : Int := A (r / 2) (c / 2) * B (r % 2) (c % 2)

def Zm (r c : Nat) : Int := if r = c then (if r = 0 then 1 else -1) else 0
def Xm (r c : Nat) : Int := if r ≠ c ∧ r < 2 ∧ c < 2 then 1 else 0
def Im (r c : Nat) : Int := if r = c ∧ r < 2 then 1 else 0

def anti4 (A B : Nat → Nat → Int) (r c : Nat) : Int := mul4 A B r c + mul4 B A r c

def all4 (f : Nat → Nat → Bool) : Bool := [0, 1, 2, 3].all fun r => [0, 1, 2, 3].all fun c => f r c

/-- **Witness.** `U₁ = Z ⊗ I`, `U₂ = X ⊗ I`, `U₃ = Z ⊗ Z`: `C₁₂ = C₂₃ = 0` (the completion of
`a = b = 0` is not unique: `D = 1`), and `U₁U₃ + U₃U₁ = 2 (I ⊗ Z)`, not a scalar. -/
theorem fair_not_enough :
    all4 (fun r c => anti4 (kron Zm Im) (kron Xm Im) r c == 0) = true ∧
      all4 (fun r c => anti4 (kron Xm Im) (kron Zm Zm) r c == 0) = true ∧
      all4 (fun r c => anti4 (kron Zm Im) (kron Zm Zm) r c == 2 * kron Im Zm r c) = true ∧
      kron Im Zm 0 0 ≠ kron Im Zm 1 1 := by
  decide

end ObeliskV6.Forms.GramCompletion
