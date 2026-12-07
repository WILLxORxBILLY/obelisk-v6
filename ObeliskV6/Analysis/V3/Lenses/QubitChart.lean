/-
Obelisk research above canon: the qubit chart of a cell, order and algebra only.

Source: `2031/geometric-dynamics-investigation.md`, section 13. This is not canon. The
assignment of a qubit state to a cell, and the quantum reading of the vectors below, are
declared in that note; nothing here derives them from the geometry.

Lean 4.34.0 core, no dependencies. Representation as in `Obelisk/Geometry.lean`.

How the objects are represented, and what that leaves out:

* A qubit state is given by its Bloch vector `(x, y, z)`, the three Pauli expectations, over
  an arbitrary commutative ring `α`. Matrices and complex numbers are not used. The
  quantities `transverseSq` (read as `4|ρ₀₁|²`) and `purityTwice` (read as `2 tr ρ²`), and the
  Bloch actions of dephasing, partial dephasing, rotation and depolarizing, are DEFINITIONS
  here. The matrix identities behind those readings are taken from the note, not proved.
* The note's chart is `R(P) = (sqrt(r² - D²) cos θ, sqrt(r² - D²) sin θ, D)`. No square root
  and no trigonometric function exists here, so only its `(r, D)` part is stated, as a
  relation in squared form: `v` represents the cell `P` when `v.z = D(h)` and
  `x² + y² + z² = r²`. The relation never mentions `θ`: every vector on the circle at that
  height represents `P`, and `r` and `-r` are not told apart. So the chart as a map, its
  inverse, and its being a bijection up to the boundary angle (13.1) are NOT stated.
* The ring is arbitrary. Every theorem specializes to the real numbers, which core Lean does
  not construct; nothing here is instantiated at them. `c² + s² = 1` is the algebraic
  condition on a cosine and sine and is not an angle in a general ring.

What is proved here:

* 13.1, the `(r, D)` part: a vector representing a cell lies in the closed unit ball with
  `z > 0`. Conversely such a vector, GIVEN a radius `r ≥ 0` with `r² = |v|²` (the root is a
  hypothesis, not constructed), represents a cell at that radius, for every `θ`.
* 13.2: `z = D`, and with the definitions above `2 tr ρ² = 1 + r²` and
  `4|ρ₀₁|² = (r - D)(r + D)`.
* 13.3: full dephasing gives the state of the radial setpoint; the diagonal state of length
  `r` is the state of the vertical setpoint and has the same length; a rotation about `z`
  keeps `r` and `D`; scaling by `c` gives the state of `T_c P` and composes as `T_c` does;
  partial dephasing has the stated `(r, D)` action and, given a root of the new squared
  length, its image is a cell.
* 13.4, the `z`-coordinate part of the "if" direction: conditions under which an affine `z`
  output `a·v + b` is non-negative on the closed upper half-ball.
* Boundary remarks, outside the chart: the centre of the ball satisfies the relation at the
  apex point, which is not a cell.

Not covered, in 13.1 to 13.4:

* 13.1: that the image is exactly `S₊`; the inverse formulas; the angle.
* 13.2: the expectation formula for a general observable; the effect condition
  `|e| ≤ e₀ ≤ 1 - |e|`; the commutator `[X, Y] = 2iZ`; reconstruction of the state; the
  example showing the radius is not affine.
* 13.3: that an angle shift `θ ↦ θ + α` is the rotation by `α` (only that a rotation keeps
  `r` and `D`); that the vertical projection is not affine; the `θ`, `θ + π` mixture; the
  branch-quotient remark; the entropy identities, which use the logarithm.
* 13.4: complete positivity and trace preservation; that a channel keeps the whole ball;
  the transposition counterexample; the "only if" direction and the strict version for the
  open chart; that the admissible unitaries are exactly the rotations about `z`; amplitude
  damping; closure under composition and mixture; conditional measurements.
* 13.5 and 13.6: everything about two or more cells.
-/
import ObeliskV6.Analysis.V3.Canon.Geometry
import ObeliskV6.Analysis.V3.Canon.Contraction
import ObeliskV6.Analysis.V3.Canon.Axioms

/-! **Carried into v6** from obelisk-v3 `lean/Lenses/QubitChart.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


namespace ObeliskV3

open Lean.Grind

/-- A Bloch vector: the three Pauli expectations of a qubit state. -/
structure Bloch (α : Type) where
  x : α
  y : α
  z : α

namespace Bloch

section Definitions

variable {α : Type} [CommRing α]

/-- Squared length `x² + y² + z²`. -/
def sqNorm (v : Bloch α) : α := v.x ^ 2 + v.y ^ 2 + v.z ^ 2

/-- Squared transverse length `x² + y²`, which is `4|ρ₀₁|²`. -/
def transverseSq (v : Bloch α) : α := v.x ^ 2 + v.y ^ 2

/-- Twice the purity: `2 tr ρ² = 1 + |v|²`. -/
def purityTwice (v : Bloch α) : α := 1 + sqNorm v

/-- Full dephasing in the `z` basis: `(x, y, z) ↦ (0, 0, z)`. -/
def dephase (v : Bloch α) : Bloch α := ⟨0, 0, v.z⟩

/-- Partial dephasing `E_η`: `(x, y, z) ↦ (ηx, ηy, z)`. -/
def partialDephase (η : α) (v : Bloch α) : Bloch α := ⟨η * v.x, η * v.y, v.z⟩

/-- Rotation about `z` by an angle with cosine `c` and sine `s`. -/
def zRot (c s : α) (v : Bloch α) : Bloch α := ⟨c * v.x - s * v.y, s * v.x + c * v.y, v.z⟩

/-- Scaling toward the centre: `v ↦ c·v`, the depolarizing action. -/
def scale (c : α) (v : Bloch α) : Bloch α := ⟨c * v.x, c * v.y, c * v.z⟩

/-- The diagonal state with `z` expectation `t`. -/
def diagonal (t : α) : Bloch α := ⟨0, 0, t⟩

/-- Dot product. -/
def dot (a v : Bloch α) : α := a.x * v.x + a.y * v.y + a.z * v.z

end Definitions

end Bloch

/-- The chart relation of section 13.1 in squared form: `v` represents the cell `p`. -/
def Represents {α : Type} {Θ : Type} [CommRing α] (v : Bloch α) (p : Pt α Θ) : Prop :=
  v.z = D p.h ∧ Bloch.sqNorm v = p.r ^ 2

/-! ### Identities that use no order -/

section Algebra

variable {α : Type} {Θ : Type} [CommRing α]

/-- 13.2: the `Z` expectation of the chart state is `D`. Bookkeeping: this is the first
half of the relation. -/
theorem represents_z (v : Bloch α) (p : Pt α Θ) (hv : Represents v p) : v.z = D p.h := hv.1

/-- 13.2: `x² + y² = (r - D)(r + D)`; `x² + y²` is read as `4|ρ₀₁|²` by definition. -/
theorem represents_transverseSq (v : Bloch α) (p : Pt α Θ) (hv : Represents v p) :
    Bloch.transverseSq v = (p.r - D p.h) * (p.r + D p.h) := by
  simp only [Represents, Bloch.sqNorm, Bloch.transverseSq, D] at *; grind

/-- 13.2: the same identity through the canonical departure `d = r - D`. -/
theorem represents_transverseSq_departure (v : Bloch α) (p : Pt α Θ) (hv : Represents v p) :
    Bloch.transverseSq v = departure p * (p.r + D p.h) := by
  simp only [Represents, Bloch.sqNorm, Bloch.transverseSq, D, departure] at *; grind

/-- 13.2: `1 + |v|² = 1 + r²`; `1 + |v|²` is read as `2 tr ρ²` by definition. -/
theorem represents_purityTwice (v : Bloch α) (p : Pt α Θ) (hv : Represents v p) :
    Bloch.purityTwice v = 1 + p.r ^ 2 := by
  simp only [Represents, Bloch.purityTwice] at *; grind

/-- 13.3, radial projection: dephasing the chart state gives the chart state of `P_r`. -/
theorem dephase_represents_radialSetpoint (v : Bloch α) (p : Pt α Θ) (hv : Represents v p) :
    Represents (Bloch.dephase v) (radialSetpoint p) := by
  simp only [Represents, Bloch.sqNorm, Bloch.dephase, radialSetpoint, D] at *; grind

/-- 13.3, vertical projection: the diagonal state of length `r` is the chart state of `P_v`. -/
theorem diagonal_represents_verticalSetpoint (p : Pt α Θ) :
    Represents (Bloch.diagonal p.r) (verticalSetpoint p) := by
  simp only [Represents, Bloch.sqNorm, Bloch.diagonal, verticalSetpoint, D]; grind

/-- 13.3: the vertical projection keeps the length, hence the spectrum and the purity. -/
theorem diagonal_keeps_sqNorm (v : Bloch α) (p : Pt α Θ) (hv : Represents v p) :
    Bloch.sqNorm (Bloch.diagonal p.r) = Bloch.sqNorm v ∧
    Bloch.purityTwice (Bloch.diagonal p.r) = Bloch.purityTwice v := by
  simp only [Represents, Bloch.sqNorm, Bloch.purityTwice, Bloch.diagonal] at *; grind

/-- 13.3: the radial projection has purity `(1 + D²)/2`, with the division cleared. -/
theorem dephase_purityTwice (v : Bloch α) (p : Pt α Θ) (hv : Represents v p) :
    Bloch.purityTwice (Bloch.dephase v) = 1 + D p.h ^ 2 := by
  simp only [Represents, Bloch.sqNorm, Bloch.purityTwice, Bloch.dephase] at *; grind

/-- 13.3: the squared lengths of the two endpoints differ by the squared coherence. -/
theorem endpoints_sqNorm_gap (v : Bloch α) (p : Pt α Θ) (hv : Represents v p) :
    Bloch.sqNorm (Bloch.diagonal p.r) - Bloch.sqNorm (Bloch.dephase v) = Bloch.transverseSq v := by
  simp only [Represents, Bloch.sqNorm, Bloch.transverseSq, Bloch.diagonal, Bloch.dephase] at *
  grind

/-- 13.3: a rotation about `z` keeps `r` and `D`. The relation ignores the angle, so this
does not say that the rotation shifts `θ`; the reflection `(x, -y, z)` satisfies the same
conclusion. -/
theorem zRot_represents (c s : α) (hcs : c ^ 2 + s ^ 2 = 1) (v : Bloch α) (p : Pt α Θ)
    (hv : Represents v p) : Represents (Bloch.zRot c s v) p := by
  simp only [Represents, Bloch.sqNorm, Bloch.zRot] at *
  refine ⟨hv.1, ?_⟩
  have h : (c * v.x - s * v.y) ^ 2 + (s * v.x + c * v.y) ^ 2 + v.z ^ 2 =
      (c ^ 2 + s ^ 2) * (v.x ^ 2 + v.y ^ 2) + v.z ^ 2 := by grind
  rw [h, hcs]; grind

/-- Rotations about `z` compose by the angle-addition formulas. -/
theorem zRot_comp (c s c' s' : α) (v : Bloch α) :
    Bloch.zRot c s (Bloch.zRot c' s' v) = Bloch.zRot (c * c' - s * s') (s * c' + c * s') v := by
  simp only [Bloch.zRot, Bloch.mk.injEq]; grind

/-- The rotation by angle zero is the identity. -/
theorem zRot_one (v : Bloch α) : Bloch.zRot 1 0 v = v := by
  cases v; simp only [Bloch.zRot, Bloch.mk.injEq]; grind

/-- 13.3, apex-centred contraction: scaling by `c` gives the chart state of `T_c P`. -/
theorem scale_represents_contract (c : α) (v : Bloch α) (p : Pt α Θ) (hv : Represents v p) :
    Represents (Bloch.scale c v) (contract c p) := by
  simp only [Represents, Bloch.sqNorm, Bloch.scale, contract, D] at *
  refine ⟨by grind, ?_⟩
  have h : (c * v.x) ^ 2 + (c * v.y) ^ 2 + (c * v.z) ^ 2 =
      c ^ 2 * (v.x ^ 2 + v.y ^ 2 + v.z ^ 2) := by grind
  rw [h, hv.2]; grind

/-- 13.3: scalings compose as the contractions do, `D_c D_b = D_(cb)`. -/
theorem scale_comp (c b : α) (v : Bloch α) :
    Bloch.scale c (Bloch.scale b v) = Bloch.scale (c * b) v := by
  simp only [Bloch.scale, Bloch.mk.injEq]; grind

/-- Scaling by one is the identity. -/
theorem scale_one (v : Bloch α) : Bloch.scale 1 v = v := by
  cases v; simp only [Bloch.scale, Bloch.mk.injEq]; grind

/-- 13.3, partial dephasing: `D' = D` and `r'² = D² + η²(r² - D²)`. -/
theorem partialDephase_chart (η : α) (v : Bloch α) (p : Pt α Θ) (hv : Represents v p) :
    (Bloch.partialDephase η v).z = D p.h ∧
    Bloch.sqNorm (Bloch.partialDephase η v) = D p.h ^ 2 + η ^ 2 * (p.r ^ 2 - D p.h ^ 2) := by
  simp only [Represents, Bloch.sqNorm, Bloch.partialDephase] at *
  refine ⟨hv.1, ?_⟩
  have h : (η * v.x) ^ 2 + (η * v.y) ^ 2 + v.z ^ 2 =
      v.z ^ 2 + η ^ 2 * ((v.x ^ 2 + v.y ^ 2 + v.z ^ 2) - v.z ^ 2) := by grind
  rw [h, hv.2, hv.1]

/-- 13.3: partial dephasing at `η = 1` is the identity and at `η = 0` is full dephasing. -/
theorem partialDephase_endpoints (v : Bloch α) :
    Bloch.partialDephase 1 v = v ∧ Bloch.partialDephase 0 v = Bloch.dephase v := by
  cases v; simp only [Bloch.partialDephase, Bloch.dephase, Bloch.mk.injEq]; grind

/-- 13.3: dephasing, partial dephasing and rotation about `z` all keep the `Z` expectation.
Bookkeeping: each holds by definition. -/
theorem z_kept (η c s : α) (v : Bloch α) :
    (Bloch.dephase v).z = v.z ∧ (Bloch.partialDephase η v).z = v.z ∧ (Bloch.zRot c s v).z = v.z :=
  ⟨rfl, rfl, rfl⟩

/-- Boundary remark, outside the chart: the centre of the ball satisfies the relation at
the apex point `(0, θ, 1)`. That point is not a cell (`no_cell_at_apex_level`), and the note
places the centre outside the chart. -/
theorem centre_represents_apex (θ : Θ) :
    Represents (⟨0, 0, 0⟩ : Bloch α) (⟨0, θ, 1⟩ : Pt α Θ) := by
  simp only [Represents, Bloch.sqNorm, D]; grind

/-- 13.1: the pole `(0, 0, 1)` is the chart state of the base cell `(1, θ, 0)`. -/
theorem pole_represents_base (θ : Θ) :
    Represents (⟨0, 0, 1⟩ : Bloch α) (⟨1, θ, 0⟩ : Pt α Θ) := by
  simp only [Represents, Bloch.sqNorm, D]; grind

/-- Lagrange's identity in three dimensions, the algebra behind the Cauchy-Schwarz bound. -/
theorem lagrange_identity (a v : Bloch α) :
    Bloch.sqNorm a * Bloch.sqNorm v - Bloch.dot a v ^ 2 =
      (a.x * v.y - a.y * v.x) ^ 2 + (a.x * v.z - a.z * v.x) ^ 2 + (a.y * v.z - a.z * v.y) ^ 2 := by
  simp only [Bloch.sqNorm, Bloch.dot]; grind

end Algebra

/-! ### Statements that use the order -/

section Order

variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- A product of two non-negative elements is non-negative. -/
theorem mul_nonneg' (a b : α) (a0 : 0 ≤ a) (b0 : 0 ≤ b) : 0 ≤ a * b := by
  have h := scale_le a 0 b a0 b0
  grind

/-- A square is non-negative. -/
theorem sq_nonneg' (a : α) : 0 ≤ a ^ 2 := by
  apply Classical.byCases (p := 0 ≤ a)
  · intro h
    have := mul_nonneg' a a h h
    grind
  · intro h
    have h' : 0 ≤ -a := by grind
    have := mul_nonneg' (-a) (-a) h' h'
    grind

/-- For `b ≥ 0`, `a² ≤ b²` gives `a ≤ b`. -/
theorem le_of_sq_le_sq (a b : α) (b0 : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have hlt : b < a := by grind
  have h1 : b * b ≤ b * a := scale_le b b a b0 (by grind)
  have h2 : a * b < a * a := scale_lt a b a (by grind) hlt
  grind

/-- For `0 ≤ a ≤ 1`, `a² ≤ 1`. -/
theorem sq_le_one (a : α) (a0 : 0 ≤ a) (a1 : a ≤ 1) : a ^ 2 ≤ 1 := by
  have h := scale_le a a 1 a0 a1
  grind

/-- If `s² ≤ b²` and `b ≥ 0` then `-b ≤ s`. -/
theorem neg_le_of_sq_le_sq (s b : α) (b0 : 0 ≤ b) (h : s ^ 2 ≤ b ^ 2) : -b ≤ s := by
  apply Classical.byCases (p := 0 ≤ s)
  · intro hs; grind
  · intro hs
    have hs' : 0 ≤ -s := by grind
    have h' : (-s) ^ 2 ≤ b ^ 2 := by grind
    have := le_of_sq_le_sq (-s) b b0 h'
    grind

/-- 13.1: the chart state of a cell lies in the closed unit ball with `z > 0`, and `z ≤ r`. -/
theorem represents_cell_in_upper_half_ball (v : Bloch α) (p : Pt α Θ) (hp : IsCell p)
    (hv : Represents v p) : 0 < v.z ∧ Bloch.sqNorm v ≤ 1 ∧ v.z ≤ p.r := by
  rw [isCell_iff_inCellDomain] at hp
  simp only [InCellDomain] at hp
  have hr0 : 0 ≤ p.r := by grind
  have hsq := sq_le_one p.r hr0 hp.2.2.2
  simp only [Represents, D] at hv
  grind

/-- 13.2: for a cell the squared coherence `(r - D)(r + D)` is non-negative. -/
theorem represents_cell_transverseSq_nonneg (v : Bloch α) (p : Pt α Θ) (hp : IsCell p)
    (hv : Represents v p) : 0 ≤ Bloch.transverseSq v := by
  rw [represents_transverseSq v p hv]
  rw [isCell_iff_inCellDomain] at hp
  simp only [InCellDomain, D] at *
  exact mul_nonneg' _ _ (by grind) (by grind)

/-- 13.1, the converse for the `(r, D)` part: a vector in the closed unit ball with `z > 0`,
together with a radius `r ≥ 0` whose square is its squared length, represents a cell at that
radius. The root `r` is a hypothesis, and the conclusion holds for every `θ`. -/
theorem upper_half_ball_is_cell (v : Bloch α) (θ : Θ) (r : α) (hz : 0 < v.z)
    (hball : Bloch.sqNorm v ≤ 1) (r0 : 0 ≤ r) (hr : r ^ 2 = Bloch.sqNorm v) :
    IsCell (⟨r, θ, 1 - v.z⟩ : Pt α Θ) ∧ Represents v (⟨r, θ, 1 - v.z⟩ : Pt α Θ) := by
  have hx := sq_nonneg' v.x
  have hy := sq_nonneg' v.y
  simp only [Bloch.sqNorm] at hball hr
  have hzr : v.z ≤ r := le_of_sq_le_sq v.z r r0 (by grind)
  have hr1 : r ≤ 1 := le_of_sq_le_sq r 1 (by grind) (by grind)
  rw [isCell_iff_inCellDomain]
  simp only [InCellDomain, Represents, Bloch.sqNorm, D]
  grind

/-- 13.3: for `0 ≤ η ≤ 1` partial dephasing keeps the squared length between `D²` and `r²`. -/
theorem partialDephase_stays_in_domain (η : α) (η0 : 0 ≤ η) (η1 : η ≤ 1) (v : Bloch α)
    (p : Pt α Θ) (hp : IsCell p) (hv : Represents v p) :
    D p.h ^ 2 ≤ Bloch.sqNorm (Bloch.partialDephase η v) ∧
    Bloch.sqNorm (Bloch.partialDephase η v) ≤ p.r ^ 2 := by
  have ht := represents_cell_transverseSq_nonneg v p hp hv
  rw [represents_transverseSq v p hv] at ht
  have hchart := (partialDephase_chart η v p hv).2
  have hη2 : 0 ≤ η ^ 2 := sq_nonneg' η
  have hη1 : η ^ 2 ≤ 1 := sq_le_one η η0 η1
  have hlow := mul_nonneg' (η ^ 2) ((p.r - D p.h) * (p.r + D p.h)) hη2 ht
  have hup := mul_nonneg' (1 - η ^ 2) ((p.r - D p.h) * (p.r + D p.h)) (by grind) ht
  rw [hchart]
  constructor <;> grind

/-- 13.3: for `0 ≤ η ≤ 1`, given a radius `r' ≥ 0` whose square is the new squared length,
the partially dephased state represents a cell at the same height and angle, radius `r'`. -/
theorem partialDephase_image_is_cell (η : α) (η0 : 0 ≤ η) (η1 : η ≤ 1) (v : Bloch α)
    (p : Pt α Θ) (hp : IsCell p) (hv : Represents v p) (r' : α) (r0 : 0 ≤ r')
    (hr : r' ^ 2 = Bloch.sqNorm (Bloch.partialDephase η v)) :
    IsCell (⟨r', p.θ, p.h⟩ : Pt α Θ) ∧
    Represents (Bloch.partialDephase η v) (⟨r', p.θ, p.h⟩ : Pt α Θ) := by
  have hb := partialDephase_stays_in_domain η η0 η1 v p hp hv
  have hz := (partialDephase_chart η v p hv).1
  have hcell := hp
  rw [isCell_iff_inCellDomain] at hcell
  simp only [InCellDomain] at hcell
  have hrsq : p.r ^ 2 ≤ 1 := sq_le_one p.r (by grind) hcell.2.2.2
  have hDr : D p.h ≤ r' := le_of_sq_le_sq (D p.h) r' r0 (by grind)
  have hr1 : r' ≤ 1 := le_of_sq_le_sq r' 1 (by grind) (by grind)
  rw [isCell_iff_inCellDomain]
  simp only [InCellDomain, Represents, D] at *
  grind

/-- Cauchy-Schwarz in squared form: `(a·v)² ≤ |a|²|v|²`. -/
theorem dot_sq_le (a v : Bloch α) : Bloch.dot a v ^ 2 ≤ Bloch.sqNorm a * Bloch.sqNorm v := by
  have h := lagrange_identity a v
  have h1 := sq_nonneg' (a.x * v.y - a.y * v.x)
  have h2 := sq_nonneg' (a.x * v.z - a.z * v.x)
  have h3 := sq_nonneg' (a.y * v.z - a.z * v.y)
  grind

/-- 13.4, `z`-coordinate part, any `a.z`: if `b ≥ 0` and `|a|² ≤ b²`, the affine output
`a·v + b` is non-negative on the whole closed unit ball. -/
theorem affine_z_nonneg_of_norm_le (a v : Bloch α) (b : α) (b0 : 0 ≤ b)
    (ha : Bloch.sqNorm a ≤ b ^ 2) (hv : Bloch.sqNorm v ≤ 1) : 0 ≤ Bloch.dot a v + b := by
  have hcs := dot_sq_le a v
  have ha0 : 0 ≤ Bloch.sqNorm a := by
    have h1 := sq_nonneg' a.x
    have h2 := sq_nonneg' a.y
    have h3 := sq_nonneg' a.z
    simp only [Bloch.sqNorm]; grind
  have hstep : Bloch.sqNorm a * Bloch.sqNorm v ≤ Bloch.sqNorm a * 1 :=
    scale_le (Bloch.sqNorm a) (Bloch.sqNorm v) 1 ha0 hv
  have hsq : Bloch.dot a v ^ 2 ≤ b ^ 2 := by grind
  have := neg_le_of_sq_le_sq (Bloch.dot a v) b b0 hsq
  grind

/-- 13.4, `z`-coordinate part, `a.z ≥ 0`: if `b ≥ 0` and `a.x² + a.y² ≤ b²`, the affine
output `a·v + b` is non-negative on the closed upper half-ball. With the previous theorem
(for `a.z < 0`) this covers every case of the note's condition `b ≥ m`,
`m² = a.x² + a.y² + min(a.z, 0)²`, for the `z` output alone. No map `(T, t)` appears here,
and that the output stays in the ball is not proved. -/
theorem affine_z_nonneg_on_upper_half_ball (a v : Bloch α) (b : α) (az0 : 0 ≤ a.z)
    (b0 : 0 ≤ b) (ha : Bloch.transverseSq a ≤ b ^ 2) (hv : Bloch.sqNorm v ≤ 1)
    (hz : 0 ≤ v.z) : 0 ≤ Bloch.dot a v + b := by
  have hzz := mul_nonneg' a.z v.z az0 hz
  have hvz := sq_nonneg' v.z
  have hflat := affine_z_nonneg_of_norm_le (⟨a.x, a.y, 0⟩ : Bloch α) (⟨v.x, v.y, 0⟩ : Bloch α) b b0
    (by simp only [Bloch.sqNorm, Bloch.transverseSq] at *; grind)
    (by simp only [Bloch.sqNorm] at *; grind)
  simp only [Bloch.dot] at *
  grind

end Order

/-! ### Axiom audit of this file together with everything it imports -/

#obelisk_v3_axiom_audit

end ObeliskV3
