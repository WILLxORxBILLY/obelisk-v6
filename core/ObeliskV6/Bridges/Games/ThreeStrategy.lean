import ObeliskV6.Forms.TracelessThree
import Obelisk.Readings.Games.Cubic

/-!
# Games — three strategies on the plane: seven rest points, the pole line, and what is conserved

Lean core only, over `ℚ`. Join: the games of `Obelisk.Readings.Games` with the `3 × 3` matrices of
`ObeliskV6.Forms.TracelessThree` (the rung `n = 3`). A point of the plane is a nonzero triple read
up to scale; the mixes of three strategies are the triangle where the three coordinates are
positive.

**1. The rest points.** A three-strategy game is a `3 × 3` payoff table `A`. Its replicator moves
the point `x` by the quadratic map `Q_A(x) = x ∘ A x` (`quad`), read modulo `x`; the pole is the
line `x₁ + x₂ + x₃ = 0`, where the mean payoff's normalisation fails.
* `rest_iff`: at a mix (`Σ x = 1`) the replicator field `x ∘ Ax − (xᵀAx) x` vanishes exactly when
  `x × Q_A(x) = 0` (`Rest`): **the rest points are the fixed points of the quadratic map `Q_A`**,
  as an agent's ports are the fixed points of a linear one. Generically over `ℂP²` (Bézout count),
  a quadratic map of the projective plane has `1 + 2 + 4 = 7` isolated fixed points: the three
  corners (`corner_rest`), generically one on each edge (`edge_cubic`: on the edge `x₃ = 0` the
  condition is the edge game's cubic of `Obelisk.Readings.Games.Cubic`), and generically one
  interior point (`interior_rest`: `A x` a multiple of `(1, 1, 1)`). This is a generic algebraic
  count, not a universal real-simplex count (e.g. a row-constant game `[[2,2,2],[1,1,1],[0,0,0]]`
  has only the three pure vertices on the simplex, and the zero game has every state resting). For
  `n = 2` the generic projective count is `1 + 2 = 3`: two ports and one rest point.
* `shift_rest`: adding a constant to a column of `A` (`A + 1 cᵀ`) changes no rest point and no
  motion, so every game has a zero-diagonal form.

**2. The invariants.** The three corners and the pole line are a projective frame of the plane:
no projective change other than relabelling keeps them, so a game's data relative to that frame
are its invariants. With zero diagonal, a game has six entries, one scale: five numbers. They
are **the three edge cross-ratios** `χ_ij = −a_ji / a_ij` (each edge is a two-port game with
`p = −a_ji`, `q = a_ij`; `edge_cubic`) **and two more, the position of the interior rest point**
(equivalently two of its three cevian ratios, tied by Ceva's relation). The brief expected one
more; the count is two. `kernel_parallel`, `reconstruct`: given the three cross-ratios and the
interior rest point, the game is determined up to scale (its free entries lie on one line,
`r₁ × r₂`), so three plus two numbers and the sign of the scale classify three-strategy games.

**3. Rock–paper–scissors.** `rps`.
* `rps_product_rate`: along its replicator `x₁ x₂ x₃` does not change (with `Σ x = 1`, that is the
  relative entropy to the centre, `−log 3 − (1/3) log (x₁ x₂ x₃)`).
* `product_invariants`: `x₁ x₂ x₃ = m³ − m · s + d` with `m = Σx / 3`, and `s = tr(Y²)/2`,
  `d = det Y` the two invariants of the traceless part `Y = diag(x) − m I`
  (`TracelessThree.s3`, `det3`): **the conserved relative entropy is a function of the
  population's own `n = 3` invariants**, `1/27 − s/3 + d` at total one.
* `not_commutator`: a matrix `B` whose motion of points fixes the three corners and the centre is a
  multiple of the identity, so it moves nothing; the replicator of rock–paper–scissors moves the
  point `(1, 2, 0)` (`rps_moves`). **It is not a commutator flow of the rung `n = 3`**, for the
  same reason as at `n = 2`: a quadratic map has seven fixed points, a linear one at most three
  isolated ones. `constant_fitness_linear`: with a fitness that does not depend on the population
  the replicator is the linear motion of `diag(f)`, a commutator flow.

**4. Linking in the plane.** `inside_iff_linked`: a point `x` (no coordinate zero) is inside the
triangle exactly when on two edges (hence on all three) the two corners separate the foot of its
cevian from the pole point of that edge: the agent `{corners}` and the agent `{foot, pole point}`
are linked (`Obelisk.SharedPorts.Linked`). The two-port statement (`Cubic.interior_iff_linked`)
is the case of one edge.

Exact certificate: `engine/games/three_strategy.py`.
-/
namespace ObeliskV6.Bridges.Games.ThreeStrategy
open ObeliskV6.Forms.TracelessThree ObeliskV6.Forms.TracelessThree.M3

abbrev V3 := Rat × Rat × Rat

/-- The quadratic map `x ↦ x ∘ A x`. -/
def quad (A : M3) (x : V3) : V3 :=
  (x.1 * (A.app x).1, x.2.1 * (A.app x).2.1, x.2.2 * (A.app x).2.2)

/-- `x` is a rest point: a fixed point of `quad A`. -/
def Rest (A : M3) (x : V3) : Prop := cross x (quad A x) = (0, 0, 0)

/-- The mean payoff `xᵀ A x`. -/
def meanPay (A : M3) (x : V3) : Rat := (quad A x).1 + (quad A x).2.1 + (quad A x).2.2

/-- The replicator field at `x`. -/
def field (A : M3) (x : V3) : V3 :=
  ((quad A x).1 - meanPay A x * x.1, (quad A x).2.1 - meanPay A x * x.2.1,
    (quad A x).2.2 - meanPay A x * x.2.2)

/-! ## 1. The rest points -/

/-- **At a mix, the field vanishes exactly at the fixed points of `quad A`.** -/
theorem rest_iff (A : M3) (x : V3) (h1 : x.1 + x.2.1 + x.2.2 = 1) :
    field A x = (0, 0, 0) ↔ Rest A x := by
  obtain ⟨x1, x2, x3⟩ := x
  simp only [field, Rest, cross, meanPay, quad, M3.app, Prod.mk.injEq] at *
  generalize A.a11 * x1 + A.a12 * x2 + A.a13 * x3 = f1
  generalize A.a21 * x1 + A.a22 * x2 + A.a23 * x3 = f2
  generalize A.a31 * x1 + A.a32 * x2 + A.a33 * x3 = f3
  constructor
  · intro ⟨e1, e2, e3⟩; refine ⟨?_, ?_, ?_⟩ <;> grind
  · intro ⟨e1, e2, e3⟩
    refine ⟨?_, ?_, ?_⟩
    · have : x1 * f1 = x1 * f1 * (x1 + x2 + x3) := by rw [h1]; grind
      grind
    · have : x2 * f2 = x2 * f2 * (x1 + x2 + x3) := by rw [h1]; grind
      grind
    · have : x3 * f3 = x3 * f3 * (x1 + x2 + x3) := by rw [h1]; grind
      grind

theorem corner_rest (A : M3) : Rest A (1, 0, 0) ∧ Rest A (0, 1, 0) ∧ Rest A (0, 0, 1) := by
  simp only [Rest, cross, quad, M3.app, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- **Each edge is a two-port game**: on `x₃ = 0`, rest is the edge game's cubic. -/
theorem edge_cubic (A : M3) (x1 x2 : Rat) :
    Rest A (x1, x2, 0) ↔
      Obelisk.Games.cubicC (A.a11 - A.a21) (A.a12 - A.a22) x1 x2 = 0 := by
  simp only [Rest, cross, quad, M3.app, Obelisk.Games.cubicC, Prod.mk.injEq]
  constructor
  · intro ⟨_, _, h⟩; grind
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- A point where every strategy pays the same is a rest point. -/
theorem interior_rest (A : M3) (x : V3) (μ : Rat) (h : A.app x = (μ, μ, μ)) : Rest A x := by
  simp only [Rest, cross, quad, h, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Adding `c_j` to column `j` changes no rest point. -/
def shift (A : M3) (c : V3) : M3 :=
  ⟨A.a11 + c.1, A.a12 + c.2.1, A.a13 + c.2.2, A.a21 + c.1, A.a22 + c.2.1, A.a23 + c.2.2,
    A.a31 + c.1, A.a32 + c.2.1, A.a33 + c.2.2⟩

theorem shift_quad (A : M3) (c x : V3) :
    cross x (quad (shift A c) x) = cross x (quad A x) := by
  simp only [cross, quad, shift, M3.app, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

theorem shift_rest (A : M3) (c x : V3) : Rest (shift A c) x ↔ Rest A x := by
  simp only [Rest, shift_quad]

/-! ## 2. The invariants -/

def dot (u v : V3) : Rat := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- A vector orthogonal to two rows lies along their cross product. -/
theorem kernel_parallel (r1 r2 u : V3) (h1 : dot r1 u = 0) (h2 : dot r2 u = 0) :
    cross u (cross r1 r2) = (0, 0, 0) := by
  obtain ⟨a, b, c⟩ := r1; obtain ⟨d, e, f⟩ := r2; obtain ⟨x, y, z⟩ := u
  simp only [dot, cross, Prod.mk.injEq] at *; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The two rows of equations for the free entries `(a₁₂, a₂₃, a₃₁)` of a zero-diagonal game with
edge ratios `a₂₁ = −χ₁₂ a₁₂`, `a₃₂ = −χ₂₃ a₂₃`, `a₁₃ = −χ₃₁ a₃₁` and interior rest point `x`:
`(Ax)₁ = (Ax)₂` and `(Ax)₂ = (Ax)₃`. -/
def row1 (c12 _c23 c31 : Rat) (x : V3) : V3 := (x.2.1 + c12 * x.1, -x.2.2, -(c31 * x.2.2))
def row2 (c12 c23 _c31 : Rat) (x : V3) : V3 := (-(c12 * x.1), x.2.2 + c23 * x.2.1, -x.1)

/-- The zero-diagonal game with free entries `u = (a₁₂, a₂₃, a₃₁)` and the edge ratios. -/
def zdGame (c12 c23 c31 : Rat) (u : V3) : M3 :=
  ⟨0, u.1, -(c31 * u.2.2), -(c12 * u.1), 0, u.2.1, u.2.2, -(c23 * u.2.1), 0⟩

theorem rows_iff (c12 c23 c31 : Rat) (u x : V3) :
    ((zdGame c12 c23 c31 u).app x).1 = ((zdGame c12 c23 c31 u).app x).2.1 ∧
      ((zdGame c12 c23 c31 u).app x).2.1 = ((zdGame c12 c23 c31 u).app x).2.2 ↔
    dot (row1 c12 c23 c31 x) u = 0 ∧ dot (row2 c12 c23 c31 x) u = 0 := by
  simp only [zdGame, M3.app, dot, row1, row2]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> grind

/-- **Reconstruction.** The three edge cross-ratios and the interior rest point determine the game
up to scale: its free entries lie along `row1 × row2`. -/
theorem reconstruct (c12 c23 c31 : Rat) (u x : V3)
    (h : ((zdGame c12 c23 c31 u).app x).1 = ((zdGame c12 c23 c31 u).app x).2.1 ∧
      ((zdGame c12 c23 c31 u).app x).2.1 = ((zdGame c12 c23 c31 u).app x).2.2) :
    cross u (cross (row1 c12 c23 c31 x) (row2 c12 c23 c31 x)) = (0, 0, 0) := by
  obtain ⟨h1, h2⟩ := (rows_iff c12 c23 c31 u x).1 h
  exact kernel_parallel _ _ u h1 h2

/-! ## 3. Rock–paper–scissors -/

/-- Rock–paper–scissors: `2` beats `1`, `3` beats `2`, `1` beats `3`. -/
def rps : M3 := ⟨0, -1, 1, 1, 0, -1, -1, 1, 0⟩

/-- Along the replicator, the rate of `x₁ x₂ x₃` is zero. -/
theorem rps_product_rate (x : V3) :
    x.2.1 * x.2.2 * (field rps x).1 + x.1 * x.2.2 * (field rps x).2.1 +
      x.1 * x.2.1 * (field rps x).2.2 = 0 := by
  obtain ⟨x1, x2, x3⟩ := x
  simp only [field, meanPay, quad, rps, M3.app]; grind

/-- The traceless part of the population, `diag(x) − m I`. -/
def popY (x : V3) : M3 :=
  let m := (x.1 + x.2.1 + x.2.2) / 3
  ⟨x.1 - m, 0, 0, 0, x.2.1 - m, 0, 0, 0, x.2.2 - m⟩

/-- **`x₁ x₂ x₃ = m³ − m s + d`** in the `n = 3` invariants of the traceless part. -/
theorem product_invariants (x : V3) :
    x.1 * x.2.1 * x.2.2 =
      ((x.1 + x.2.1 + x.2.2) / 3) * ((x.1 + x.2.1 + x.2.2) / 3) * ((x.1 + x.2.1 + x.2.2) / 3) -
        ((x.1 + x.2.1 + x.2.2) / 3) * s3 (popY x) + det3 (popY x) := by
  obtain ⟨x1, x2, x3⟩ := x
  simp only [s3, det3, popY, M3.mul, M3.tr, M3.det]
  grind

/-- **No `B` moves the line like the replicator**: fixing the corners and the centre forces a
multiple of the identity. -/
theorem not_commutator (B : M3) (h1 : Fixes B (1, 0, 0)) (h2 : Fixes B (0, 1, 0))
    (h3 : Fixes B (0, 0, 1)) (h4 : Fixes B (1, 1, 1)) :
    B.a12 = 0 ∧ B.a13 = 0 ∧ B.a21 = 0 ∧ B.a23 = 0 ∧ B.a31 = 0 ∧ B.a32 = 0 ∧
      B.a11 = B.a22 ∧ B.a22 = B.a33 := by
  simp only [Fixes, cross, M3.app, Prod.mk.injEq] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Rock–paper–scissors moves the point `(1, 2, 0)`. -/
theorem rps_moves : ¬ Rest rps (1, 2, 0) := by
  simp only [Rest, cross, quad, rps, M3.app, Prod.mk.injEq]; intro ⟨_, _, h⟩; grind

/-- With a fitness `f` that does not depend on the population, the motion is linear: `diag(f)`. -/
theorem constant_fitness_linear (f x : V3) :
    (x.1 * f.1, x.2.1 * f.2.1, x.2.2 * f.2.2) =
      M3.app ⟨f.1, 0, 0, 0, f.2.1, 0, 0, 0, f.2.2⟩ x := by
  obtain ⟨x1, x2, x3⟩ := x; obtain ⟨f1, f2, f3⟩ := f
  simp only [M3.app, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## 4. Linking in the plane -/

/-- The agent of the two corners of an edge, and the agent `{cevian foot, pole point}`. -/
def cornersAgent : Obelisk.ExteriorField.Excitation Rat := ⟨⟨1, 0⟩, ⟨0, 1⟩⟩
def footPoleAgent (u v : Rat) : Obelisk.ExteriorField.Excitation Rat := ⟨⟨u, v⟩, ⟨1, -1⟩⟩

theorem resultant_foot (u v : Rat) :
    Obelisk.SharedPorts.resultant cornersAgent (footPoleAgent u v) = -(u * v) := by
  simp only [Obelisk.SharedPorts.resultant, Obelisk.ExteriorField.form, Obelisk.ExteriorField.bracket,
    cornersAgent, footPoleAgent]; grind

/-- **Inside the triangle exactly when linked on two edges.** -/
theorem inside_iff_linked (x : V3) :
    (0 < x.1 * x.2.1 ∧ 0 < x.2.1 * x.2.2) ↔
      Obelisk.SharedPorts.Linked cornersAgent (footPoleAgent x.1 x.2.1) ∧
        Obelisk.SharedPorts.Linked cornersAgent (footPoleAgent x.2.1 x.2.2) := by
  simp only [Obelisk.SharedPorts.Linked, resultant_foot]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> grind

/-- And then on the third edge as well. -/
theorem third_edge (x : V3) (h1 : 0 < x.1 * x.2.1) (h2 : 0 < x.2.1 * x.2.2) : 0 < x.1 * x.2.2 := by
  have := Rat.mul_pos h1 h2
  have e : x.1 * x.2.1 * (x.2.1 * x.2.2) = (x.1 * x.2.2) * (x.2.1 * x.2.1) := by grind
  rw [e] at this
  have hy : x.2.1 ≠ 0 := by intro h; rw [h] at h1; grind
  have hsq : 0 < x.2.1 * x.2.1 := by
    by_cases h : 0 < x.2.1
    · exact Rat.mul_pos h h
    · have h' : 0 < -x.2.1 := by grind
      have := Rat.mul_pos h' h'
      grind
  apply Classical.byContradiction; intro hn
  have : (x.1 * x.2.2) * (x.2.1 * x.2.1) ≤ 0 := by
    have := Rat.mul_le_mul_of_nonneg_right (show x.1 * x.2.2 ≤ 0 by grind) (Std.le_of_lt hsq)
    grind
  grind

end ObeliskV6.Bridges.Games.ThreeStrategy
