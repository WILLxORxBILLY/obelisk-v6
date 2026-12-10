/-!
# Fusion — the crossing: one number deforms the exchange of two lines, and knots appear

Lean core only. Plus, minus and times in any commutative ring; no distance, angle, square root or
step in time. Every statement is a ring identity closed by `grind`.

**What is put in.** One number `A` with an inverse `B` (`A B = 1`), and the *loop value*
`d = −A² − B²` (`loop`). Two strands have two ways to be joined without crossing: straight
through (`1`) and turned back on both sides (`e`); stacking `e` on `e` closes one loop, so
`e e = d e`. That is the whole two-strand algebra (`Two`, `Two.mul`). Three strands have five
(`Three`: `1, e₁, e₂, e₁e₂, e₂e₁`, with `eᵢ eᵢ = d eᵢ` and `eᵢ eⱼ eᵢ = eᵢ`). The *crossing* is
`σ = A·1 + B·e`; its mirror image is `B·1 + A·e`. Closing strands into loops counts each loop
as `d` (`close2`, `close3`).

**Proved.**
1. `two_assoc`, `three_assoc`: both multiplications are associative, for every `d`.
2. `cross_inv`, `sigma1_inv`, `sigma2_inv`: a crossing followed by its mirror image is straight
   through. `braid`: `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂`. So the crossings are a braid.
3. `cross_sq`: `σ² = A²·1 + (1 − B⁴)·e`. `cross_sq_eq_one_iff`: `σ² = 1` exactly when `A² = 1`;
   `cross_sq_eq_neg_one_iff`: `σ² = −1` exactly when `A² = −1`. At `A² = 1` (`d = −2`) the
   crossing is an exchange that undoes itself; at `A² = −1` (`d = 2`) it undoes itself up to the
   sign. Anywhere else, crossing twice is not a scalar: the two strands remember the turn.
4. `kink`: a crossing closed on itself is the loop times `−A³` (`⟨cl σ⟩ = −A³ d`): the price of a
   twist, which is why a knot below is compared at equal twist.
5. **The Hopf link** (two loops linked once, `σ²` closed): `hopf`:
   `⟨Hopf⟩ − ⟨two loops⟩ = −d (d + 2)(d − 1)`. `hopf_boson`: at `A² = 1` the Hopf link is two
   unlinked loops; `hopf_fermion`: at `A² = −1` it is minus two unlinked loops.
6. **The trefoil** (`σ³` closed): `trefoil`: `⟨σ³ closed⟩ − A⁶ ⟨σ closed⟩ = A d (d² − 4)(d² − 1)`.
   The trefoil and a once-twisted loop have twists 3 and 1, and `A⁶ = (−A³)²` makes up the
   difference, so the left side is zero exactly when the trefoil cannot be told from a circle.
7. **The figure-eight** (`σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` closed, no net twist): `figure_eight`:
   `⟨figure-eight⟩ − ⟨circle⟩ = d (d² − 4)(d² − 1)`, with `⟨circle⟩ = d`.
   `markov`: closing a third, untouched strand multiplies by `d`, so the two closures agree.
8. **Where a knot is invisible.** `trefoil_classical`, `figure_eight_classical`: at `A⁴ = 1`
   (`d² = 4`) both knots equal the circle. By 6 and 7 the same holds wherever `d² = 1`.
9. **The Ising level.** `ising_loop`: `A⁸ = −1` gives `d² = 2`, the squared dimension of the
   Ising line (`Fusion.Dimensions`). `trefoil_ising`, `figure_eight_ising`: there both knots are
   minus the circle.

**Reading (not proved here).**
* `e` is the line `N` turned back on itself: in `Analysis.Substrate.PairingSpace` `N` acts on the
  two-dimensional pairing space with `N N = √2 N`, which is `e e = d e` at `d = √2`; the crossing
  `A·1 + B·N` is then an element of that space's law, and its square leaves the real
  three-dimensional law unless `A² = ±1` (3).
* At `A = 1` the crossing on four ports is the third way of pairing them, and the relation
  `σ = 1 + e` is `Obelisk.ExteriorField.three_term`; that join is `Bridges.ClassicalCrossing`.
  So the exchange the invariants already have is the crossing at the one value of `A` where no
  knot can be seen (8), and `A` is the deformation that makes knots visible.
* That every knot's normalised bracket minus the circle's vanishes at `d² = 4` and `d² = 1` is a
  theorem about the Jones polynomial (`V(1) = 1`, `V'(1) = 0`, `V(e^{2πi/3}) = 1`; Jones, Bull.
  AMS 12 (1985); not cited in Lean). 6 and 7 are its first two cases, with the factor written out.
* At the Ising level the value `−1` of 9 is `(−1)^{Arf}`: the trefoil and the figure-eight both
  have Arf invariant 1 (Murakami, Math. Ann. 270 (1985), `V_K(i) = (−1)^{Arf(K)}`; not cited in
  Lean). The Arf invariant is the sign of the fermionic boundary in `Cocycles.SpinRing`'s reading.
* The two distinguished values `d² = 4` and `d² = 1` are where the two pairing mirrors of
  `Analysis.Substrate.PairingMirrors` (cosine `2/d² − 1`) meet at cosine `−1/2` and coincide.

Source of the algebra: Temperley–Lieb (1971), Kauffman, *State models and the Jones polynomial*,
Topology 26 (1987). The two- and three-strand tables and closures are written out here and checked
by the kernel; nothing is cited as a hypothesis.
-/
namespace ObeliskV6.Fusion.Crossing

open Lean.Grind

section Two
variable {α : Type} [CommRing α]

/-- The loop value `d = −A² − B²`, with `B` read as the inverse of `A`. -/
def loop (A B : α) : α := -(A * A) - B * B

/-- Two strands: `one · 1 + e · e`, where `1` is straight through and `e` turns back. -/
structure Two (α : Type) where
  one : α
  e : α
  deriving DecidableEq, Repr

/-- Stacking two-strand pictures, with `e e = d e`. -/
def Two.mul (d : α) (x y : Two α) : Two α :=
  ⟨x.one * y.one, x.one * y.e + x.e * y.one + d * x.e * y.e⟩

/-- Straight through. -/
def Two.unit : Two α := ⟨1, 0⟩

/-- The crossing `A · 1 + B · e`; `cross B A` is its mirror image. -/
def cross (A B : α) : Two α := ⟨A, B⟩

/-- Closing both strands: `1` closes to two loops, `e` to one. -/
def close2 (d : α) (x : Two α) : α := x.one * (d * d) + x.e * d

/-- Turning back twice closes a loop: `e e = d e`. -/
theorem e_sq (d : α) : Two.mul d ⟨0, 1⟩ ⟨0, 1⟩ = ⟨0, d⟩ := by
  simp only [Two.mul, Two.mk.injEq]; constructor <;> grind

/-- Stacking is associative. -/
theorem two_assoc (d : α) (x y z : Two α) :
    Two.mul d (Two.mul d x y) z = Two.mul d x (Two.mul d y z) := by
  simp only [Two.mul, Two.mk.injEq]; constructor <;> grind

/-- A crossing followed by its mirror image is straight through. -/
theorem cross_inv {A B : α} (hAB : A * B = 1) :
    Two.mul (loop A B) (cross A B) (cross B A) = Two.unit := by
  simp only [Two.mul, cross, loop, Two.unit, Two.mk.injEq]; constructor <;> grind

/-- Crossing twice: `σ² = A² · 1 + (1 − B⁴) · e`. -/
theorem cross_sq {A B : α} (hAB : A * B = 1) :
    Two.mul (loop A B) (cross A B) (cross A B) = ⟨A * A, 1 - B * B * B * B⟩ := by
  simp only [Two.mul, cross, loop, Two.mk.injEq]; constructor <;> grind

/-- Crossing twice is straight through exactly when `A² = 1`. -/
theorem cross_sq_eq_one_iff {A B : α} (hAB : A * B = 1) :
    Two.mul (loop A B) (cross A B) (cross A B) = Two.unit ↔ A * A = 1 := by
  rw [cross_sq hAB]; simp only [Two.unit, Two.mk.injEq]
  constructor
  · intro h; exact h.1
  · intro h; constructor
    · exact h
    · have hB : B * B = 1 := by grind
      grind

/-- Crossing twice is minus straight through exactly when `A² = −1`. -/
theorem cross_sq_eq_neg_one_iff {A B : α} (hAB : A * B = 1) :
    Two.mul (loop A B) (cross A B) (cross A B) = ⟨-1, 0⟩ ↔ A * A = -1 := by
  rw [cross_sq hAB]; simp only [Two.mk.injEq]
  constructor
  · intro h; exact h.1
  · intro h; constructor
    · exact h
    · have hB : B * B = -1 := by grind
      grind

/-- At `A² = 1` the loop value is `−2`. -/
theorem loop_boson {A B : α} (hAB : A * B = 1) (h : A * A = 1) : loop A B = -2 := by
  simp only [loop]; have hB : B * B = 1 := by grind
  grind

/-- At `A² = −1` the loop value is `2`. -/
theorem loop_fermion {A B : α} (hAB : A * B = 1) (h : A * A = -1) : loop A B = 2 := by
  simp only [loop]; have hB : B * B = -1 := by grind
  grind

/-- A crossing closed on itself is a loop with the factor `−A³`. -/
theorem kink {A B : α} (hAB : A * B = 1) :
    close2 (loop A B) (cross A B) = -(A * A * A) * loop A B := by
  simp only [close2, cross, loop]; grind

/-- **The Hopf link** against two unlinked loops: the difference is `−d (d + 2)(d − 1)`. -/
theorem hopf {A B : α} (hAB : A * B = 1) :
    close2 (loop A B) (Two.mul (loop A B) (cross A B) (cross A B))
      - close2 (loop A B) Two.unit
      = -(loop A B * (loop A B + 2) * (loop A B - 1)) := by
  simp only [close2, Two.mul, cross, loop, Two.unit]; grind

/-- At `A² = 1` the Hopf link is two unlinked loops. -/
theorem hopf_boson {A B : α} (hAB : A * B = 1) (h : A * A = 1) :
    close2 (loop A B) (Two.mul (loop A B) (cross A B) (cross A B))
      = close2 (loop A B) Two.unit := by
  rw [(cross_sq_eq_one_iff hAB).2 h]

/-- At `A² = −1` the Hopf link is minus two unlinked loops. -/
theorem hopf_fermion {A B : α} (hAB : A * B = 1) (h : A * A = -1) :
    close2 (loop A B) (Two.mul (loop A B) (cross A B) (cross A B))
      = -close2 (loop A B) Two.unit := by
  rw [(cross_sq_eq_neg_one_iff hAB).2 h]; simp only [close2, Two.unit]; grind

/-- Three crossings in a row. -/
def cube (A B : α) : Two α :=
  Two.mul (loop A B) (cross A B) (Two.mul (loop A B) (cross A B) (cross A B))

/-- **The trefoil** against a once-twisted loop, at equal twist:
`⟨σ³ closed⟩ − A⁶ ⟨σ closed⟩ = A d (d² − 4)(d² − 1)`. -/
theorem trefoil {A B : α} (hAB : A * B = 1) :
    close2 (loop A B) (cube A B) - A * A * A * A * A * A * close2 (loop A B) (cross A B)
      = A * loop A B * (loop A B * loop A B - 4) * (loop A B * loop A B - 1) := by
  simp only [close2, cube, Two.mul, cross, loop]; grind

/-- At `A⁴ = 1` the loop value squares to `4`. -/
theorem loop_sq_classical {A B : α} (hAB : A * B = 1) (h : A * A * A * A = 1) :
    loop A B * loop A B = 4 := by
  simp only [loop]; have hB : B * B * B * B = 1 := by grind
  grind

/-- At `A⁴ = 1` the trefoil cannot be told from a circle. -/
theorem trefoil_classical {A B : α} (hAB : A * B = 1) (h : A * A * A * A = 1) :
    close2 (loop A B) (cube A B) = A * A * A * A * A * A * close2 (loop A B) (cross A B) := by
  have t := trefoil hAB
  have s := loop_sq_classical hAB h
  rw [s] at t; grind

/-- **The Ising level.** `A⁸ = −1` gives `d² = 2`. -/
theorem ising_loop {A B : α} (hAB : A * B = 1) (h8 : A * A * A * A * A * A * A * A = -1) :
    loop A B * loop A B = 2 := by
  simp only [loop]
  have hB : B * B * B * B = -(A * A * A * A) := by
    have e : B * B * B * B = (A * A * A * A) * (B * B * B * B) * (B * B * B * B) := by grind
    grind
  grind

/-- At the Ising level the trefoil is minus the once-twisted loop at equal twist. -/
theorem trefoil_ising {A B : α} (hAB : A * B = 1) (h8 : A * A * A * A * A * A * A * A = -1) :
    close2 (loop A B) (cube A B)
      = -(A * A * A * A * A * A * close2 (loop A B) (cross A B)) := by
  have t := trefoil hAB
  have s := ising_loop hAB h8
  rw [s] at t
  have k := kink hAB
  rw [k] at t ⊢
  grind

end Two

section Three
variable {α : Type} [CommRing α]

/-- Three strands: `1, e₁, e₂, e₁e₂, e₂e₁`. -/
structure Three (α : Type) where
  one : α
  e1 : α
  e2 : α
  e12 : α
  e21 : α
  deriving DecidableEq, Repr

/-- Stacking three-strand pictures, with `eᵢ eᵢ = d eᵢ` and `eᵢ eⱼ eᵢ = eᵢ`. -/
def Three.mul (d : α) (x y : Three α) : Three α :=
  ⟨x.one * y.one,
   x.one * y.e1 + x.e1 * y.one + d * x.e1 * y.e1 + x.e1 * y.e21 + x.e12 * y.e1
     + d * x.e12 * y.e21,
   x.one * y.e2 + x.e2 * y.one + d * x.e2 * y.e2 + x.e2 * y.e12 + x.e21 * y.e2
     + d * x.e21 * y.e12,
   x.one * y.e12 + x.e12 * y.one + x.e1 * y.e2 + d * x.e1 * y.e12 + d * x.e12 * y.e2
     + x.e12 * y.e12,
   x.one * y.e21 + x.e21 * y.one + x.e2 * y.e1 + d * x.e2 * y.e21 + d * x.e21 * y.e1
     + x.e21 * y.e21⟩

/-- Straight through on three strands. -/
def Three.unit : Three α := ⟨1, 0, 0, 0, 0⟩

/-- Closing all three strands: each loop counts `d`. -/
def close3 (d : α) (x : Three α) : α :=
  x.one * (d * d * d) + (x.e1 + x.e2) * (d * d) + (x.e12 + x.e21) * d

/-- The first crossing, on strands 1 and 2. -/
def sigma1 (A B : α) : Three α := ⟨A, B, 0, 0, 0⟩
/-- The second crossing, on strands 2 and 3. -/
def sigma2 (A B : α) : Three α := ⟨A, 0, B, 0, 0⟩

/-- Stacking is associative. -/
theorem three_assoc (d : α) (x y z : Three α) :
    Three.mul d (Three.mul d x y) z = Three.mul d x (Three.mul d y z) := by
  simp only [Three.mul, Three.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The first crossing followed by its mirror image is straight through. -/
theorem sigma1_inv {A B : α} (hAB : A * B = 1) :
    Three.mul (loop A B) (sigma1 A B) (sigma1 B A) = Three.unit := by
  simp only [Three.mul, sigma1, loop, Three.unit, Three.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- The second crossing followed by its mirror image is straight through. -/
theorem sigma2_inv {A B : α} (hAB : A * B = 1) :
    Three.mul (loop A B) (sigma2 A B) (sigma2 B A) = Three.unit := by
  simp only [Three.mul, sigma2, loop, Three.unit, Three.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- **The braid relation** `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂`. -/
theorem braid {A B : α} (hAB : A * B = 1) :
    Three.mul (loop A B) (Three.mul (loop A B) (sigma1 A B) (sigma2 A B)) (sigma1 A B)
      = Three.mul (loop A B) (Three.mul (loop A B) (sigma2 A B) (sigma1 A B)) (sigma2 A B) := by
  simp only [Three.mul, sigma1, sigma2, loop, Three.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- A two-strand picture on strands 1 and 2, with strand 3 straight through. -/
def embed (x : Two α) : Three α := ⟨x.one, x.e, 0, 0, 0⟩

/-- Closing an untouched third strand multiplies by one loop. -/
theorem markov (d : α) (x : Two α) : close3 d (embed x) = d * close2 d x := by
  simp only [close3, embed, close2]; grind

/-- The figure-eight word `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹`. -/
def figureEight (A B : α) : Three α :=
  Three.mul (loop A B)
    (Three.mul (loop A B) (Three.mul (loop A B) (sigma1 A B) (sigma2 B A)) (sigma1 A B))
    (sigma2 B A)

/-- **The figure-eight** against a circle: the difference is `d (d² − 4)(d² − 1)`. -/
theorem figure_eight {A B : α} (hAB : A * B = 1) :
    close3 (loop A B) (figureEight A B) - loop A B
      = loop A B * (loop A B * loop A B - 4) * (loop A B * loop A B - 1) := by
  simp only [close3, figureEight, Three.mul, sigma1, sigma2, loop]; grind

/-- At `A⁴ = 1` the figure-eight cannot be told from a circle. -/
theorem figure_eight_classical {A B : α} (hAB : A * B = 1) (h : A * A * A * A = 1) :
    close3 (loop A B) (figureEight A B) = loop A B := by
  have t := figure_eight hAB
  rw [loop_sq_classical hAB h] at t; grind

/-- At the Ising level the figure-eight is minus a circle. -/
theorem figure_eight_ising {A B : α} (hAB : A * B = 1)
    (h8 : A * A * A * A * A * A * A * A = -1) :
    close3 (loop A B) (figureEight A B) = -loop A B := by
  have t := figure_eight hAB
  rw [ising_loop hAB h8] at t; grind

end Three

end ObeliskV6.Fusion.Crossing
