import ObeliskV6.Fusion.Crossing

/-!
# Fusion — powers of the crossing: two eigenvalues, and when a power is a reflection

Lean core only. Ring identities in any commutative ring, as in `Fusion.Crossing`: one number `A`
with inverse `B`, the loop value `d = −A² − B²`, two strands `1, e` with `e e = d e`, and the
crossing `σ = A + B e`.

**Proved.**
1. `hecke`: `(σ − A)(σ + B³) = 0`. The crossing has the two eigenvalues `A` and `−B³`; their
   ratio is `q = −B⁴`. At `A² = 1` the eigenvalues are `±1` and `σ` is an exchange
   (`Fusion.Crossing.cross_sq_eq_one_iff`); otherwise the relation is a deformation of it.
2. `crossPow_one`, `crossPow_e`: the `k`-th power is `σᵏ = Aᵏ + cₖ e` with
   `−d cₖ = Aᵏ − (−B³)ᵏ`, for every `k`.
3. `reflection_sq`: `(d − 2e)² = d²`. So `1 − 2e/d` undoes itself: it is the reflection that
   fixes the channel `e` annihilates and reverses the channel `e` turns back into.
4. **When a power of the crossing is a reflection.**
   * `ising_square`: if `B⁸ = −1` (so `q² = −1`), then `d σ² = A² (d − 2e)`.
   * `fibonacci_fifth`: if `B²⁰ = 1` (so `q⁵ = −B²⁰ = −1`), then `d σ⁵ = A⁵ (d − 2e)`.
   So at the Ising level the square of a crossing, and at the Fibonacci level its fifth power,
   is a scalar times the reflection of 3. `ising_fourth`: at the Ising level `σ⁴ = A⁴`, a scalar.
5. `three_square`: at the Ising level, on three strands, `σ₁²` and `σ₂²` are `A²` times the
   reflections `1 − 2e₁/d` and `1 − 2e₂/d`.

*Reading.* On the pairing space of four endpoints (`Analysis.Substrate.PairingSpace`) the
reflection `1 − 2e/d` is the channel sign of one pairing, and conjugation by it is a pairing
mirror (`Analysis.Substrate.PairingMirrors`). So the mirrors are powers of the braids: the square
at the Ising level, the fifth power at the Fibonacci level. That join is written, not yet
compiled clean, as `Analysis.Substrate.PairingBraid` on the branch `core/pairing-braid` (its
`STATE.md` says where it stands).
-/
namespace ObeliskV6.Fusion.CrossingPowers

open Lean.Grind ObeliskV6.Fusion.Crossing

section Two
variable {α : Type} [CommRing α]

/-- **The Hecke relation** `(σ − A)(σ + B³) = 0`: `σ² + (B³ − A) σ − B² = 0`. -/
theorem hecke {A B : α} (hAB : A * B = 1) :
    Two.mul (loop A B) (cross A B) (cross A B)
      = ⟨(A - B * B * B) * A + B * B, (A - B * B * B) * B⟩ := by
  simp only [Two.mul, cross, loop, Two.mk.injEq]; constructor <;> grind

/-- The `k`-th power of the crossing. -/
def crossPow (A B : α) : Nat → Two α
  | 0 => Two.unit
  | k + 1 => Two.mul (loop A B) (cross A B) (crossPow A B k)

/-- The coefficient of `1` in `σᵏ` is `Aᵏ`. -/
theorem crossPow_one (A B : α) (k : Nat) : (crossPow A B k).one = A ^ k := by
  induction k with
  | zero => simp only [crossPow, Two.unit]; rw [Semiring.pow_zero]
  | succ k ih =>
    simp only [crossPow, Two.mul, cross]; rw [ih, Semiring.pow_succ]; grind

/-- The coefficient of `e` in `σᵏ`: `−d cₖ = Aᵏ − (−B³)ᵏ`. -/
theorem crossPow_e {A B : α} (hAB : A * B = 1) (k : Nat) :
    -(loop A B) * (crossPow A B k).e = A ^ k - (-(B * B * B)) ^ k := by
  induction k with
  | zero => simp only [crossPow, Two.unit]; rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ k ih =>
    have h1 := crossPow_one A B k
    simp only [crossPow, Two.mul, cross] at *
    rw [Semiring.pow_succ, Semiring.pow_succ]
    simp only [loop] at *
    grind

/-- `(d − 2e)² = d²`: the element `1 − 2e/d` undoes itself. -/
theorem reflection_sq (d : α) : Two.mul d ⟨d, -2⟩ ⟨d, -2⟩ = ⟨d * d, 0⟩ := by
  simp only [Two.mul, Two.mk.injEq]; constructor <;> grind

/-- At the Ising level (`B⁸ = −1`) the square of the crossing is `A²` times the reflection:
`d σ² = A² (d − 2e)`. -/
theorem ising_square {A B : α} (hAB : A * B = 1) (h8 : B * B * B * B * B * B * B * B = -1) :
    loop A B * (crossPow A B 2).one = A * A * loop A B ∧
    loop A B * (crossPow A B 2).e = A * A * (-2) := by
  have e := crossPow_e hAB 2
  have o := crossPow_one A B 2
  rw [Semiring.pow_two] at o
  simp only [Semiring.pow_two] at e
  constructor
  · rw [o]; grind
  · grind

/-- At the Ising level the fourth power of the crossing is the scalar `A⁴`. -/
theorem ising_fourth {A B : α} (hAB : A * B = 1) (h8 : B * B * B * B * B * B * B * B = -1) :
    crossPow A B 4 = ⟨A * A * A * A, 0⟩ := by
  simp only [crossPow, Two.mul, cross, Two.unit, loop, Two.mk.injEq]
  constructor <;> grind

/-- At the Fibonacci level (`B²⁰ = 1`) the fifth power of the crossing is `A⁵` times the
reflection: `d σ⁵ = A⁵ (d − 2e)`. -/
theorem fibonacci_fifth {A B : α} (hAB : A * B = 1)
    (h20 : B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B * B = 1) :
    loop A B * (crossPow A B 5).one = A * A * A * A * A * loop A B ∧
    loop A B * (crossPow A B 5).e = A * A * A * A * A * (-2) := by
  have e := crossPow_e hAB 5
  have o := crossPow_one A B 5
  simp only [Semiring.pow_succ, Semiring.pow_zero] at e o
  constructor
  · rw [o]; grind
  · grind

end Two

section Three
variable {α : Type} [CommRing α]

/-- At the Ising level, on three strands: `d σ₁² = A² (d − 2e₁)` and `d σ₂² = A² (d − 2e₂)`. -/
theorem three_square {A B : α} (hAB : A * B = 1) (h8 : B * B * B * B * B * B * B * B = -1) :
    Three.mul (loop A B) (sigma1 A B) (sigma1 A B) = ⟨A * A, 1 - B * B * B * B, 0, 0, 0⟩ ∧
    Three.mul (loop A B) (sigma2 A B) (sigma2 A B) = ⟨A * A, 0, 1 - B * B * B * B, 0, 0⟩ ∧
    loop A B * (1 - B * B * B * B) = A * A * (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Three.mul, sigma1, loop, Three.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [Three.mul, sigma2, loop, Three.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [loop]; grind

end Three

end ObeliskV6.Fusion.CrossingPowers
