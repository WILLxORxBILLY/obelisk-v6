import ObeliskV6.Bridges.CycleHolonomy

/-!
# Join: the curvature of the two-port transport is exactly a boost along the cell's ports, and it adds

Lean core only, over any field. On `Bridges.CycleHolonomy`: around an even cycle of cells the
holonomy keeps both ports `a = P 0`, `b = P 1` of the base cell, scaling them by `c` and `1/c`
(`CycleHolonomy.even_cycle`).

**The boost along a cell.** `boost a b c` is the map `v ↦ c ([v,b]/[a,b]) a + c⁻¹ ([a,v]/[a,b]) b`:
it scales the port `a` by `c` and the port `b` by `1/c` (`boost_ports`), with `boost a b 1 = id`
(`boost_one`) and `boost a b c ∘ boost a b d = boost a b (c d)` (`boost_mul`): a one-parameter
group, `c = e^t` the rapidity `t` along the cell.

**Exact abelian Stokes.** `holN_linear`: the holonomy is linear; `decompose`: every port vector is
`([v,b]/[a,b]) a + ([a,v]/[a,b]) b`. So `even_cycle_is_boost`: **the holonomy of every even cycle is
exactly `boost a b c`**, with `c` the alternating bracket product of `even_cycle`: holonomy is the
exponential of the curvature `log c` exactly, with no second-order remainder. `curvature_adds`: two
even cycles based at the same cell compose to `boost a b (c c')`: their curvatures `log c` add, as
for an abelian connection, where Stokes' theorem holds exactly.

**What the two-port transport gives, and its limit** (recorded in `OPEN.md`). Every holonomy based
at a cell keeps that cell's two ports: even cycles as a boost along them (here), odd cycles as their
swap (`CycleHolonomy.odd_cycle`). So the curvature is valued in the stabiliser of the cell's two port
directions, which on the forms (`Bridges.SelfDualHolonomy`) are two null directions: a boost along
them for real ports, a boost and a rotation in their plane (`ℂ*`) for complex ports. **This is
exactly curvature whose principal null directions are the cell's ports**: the algebraic form of the
Petrov type D class, the class of the Schwarzschild and Kerr exteriors, whose Weyl tensor has two
double principal null directions (Petrov 1954; Kinnersley, J. Math. Phys. 10 (1969) 1195 for the
type D vacua). That identification of the stabiliser with type D is the reading; the theorems here
are the holonomy statements. A generic Riemann tensor needs all six directions of `so(3,1)`; for
that, each cell carries a frame of three ports and the transport is the unique map of frames (the
next module).
-/
namespace ObeliskV6.Bridges.AbelianStokes

open Obelisk.ExteriorField ObeliskV6.Bridges.PortTransport ObeliskV6.Bridges.CycleHolonomy

variable {α : Type} [Lean.Grind.Field α]

/-- The boost along the cell `{a, b}`: `a ↦ c a`, `b ↦ c⁻¹ b`. -/
def boost (a b : Port α) (c : α) (v : Port α) : Port α :=
  addP (smulP (c * (bracket v b / bracket a b)) a) (smulP (c⁻¹ * (bracket a v / bracket a b)) b)

theorem decompose (a b v : Port α) (hab : bracket a b ≠ 0) :
    v = addP (smulP (bracket v b / bracket a b) a) (smulP (bracket a v / bracket a b) b) := by
  have e : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  cases a; cases b; cases v
  simp only [addP, smulP, bracket, Port.mk.injEq] at *
  constructor <;> grind

theorem boost_ports (a b : Port α) (c : α) (hab : bracket a b ≠ 0) (hc : c ≠ 0) :
    boost a b c a = smulP c a ∧ boost a b c b = smulP c⁻¹ b := by
  have e : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  have ec : c * c⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hc
  cases a; cases b
  simp only [boost, addP, smulP, bracket, Port.mk.injEq] at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

theorem boost_one (a b v : Port α) (hab : bracket a b ≠ 0) : boost a b 1 v = v := by
  have e : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  cases a; cases b; cases v
  simp only [boost, addP, smulP, bracket, Port.mk.injEq] at *
  constructor <;> grind

/-- **A one-parameter group.** -/
theorem boost_mul (a b : Port α) (c d : α) (hab : bracket a b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (v : Port α) : boost a b c (boost a b d v) = boost a b (c * d) v := by
  have e : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  have ec : c * c⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hc
  have ed : d * d⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hd
  have hcd : c * d ≠ 0 := fun h => by
    have : c * d * (d⁻¹ * c⁻¹) = 0 := by rw [h]; grind
    grind
  have ecd : (c * d) * (c * d)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcd
  cases a; cases b; cases v
  simp only [boost, addP, smulP, bracket, Port.mk.injEq] at *
  constructor <;> grind

/-! ## Linearity of the holonomy -/

theorem transport_add (x s y v w : Port α) :
    transport x s y (addP v w) = addP (transport x s y v) (transport x s y w) := by
  cases x; cases s; cases y; cases v; cases w
  simp only [transport, addP, smulP, bracket, Port.mk.injEq]
  constructor <;> grind

theorem holN_linear (P : Nat → Port α) (n : Nat) (k l : α) (v w : Port α) :
    holN P n (addP (smulP k v) (smulP l w)) = addP (smulP k (holN P n v)) (smulP l (holN P n w)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [holN]
    rw [ih, transport_add, transport_smul, transport_smul]

/-- **Exact abelian Stokes: every even cycle's holonomy is the boost along the base cell.** -/
theorem even_cycle_is_boost (P : Nat → Port α) (hP : ∀ i, bracket (P i) (P (i + 1)) ≠ 0) (m : Nat)
    (hper : ∀ i, P (i + 2 * m) = P i) (v : Port α) :
    holN P (2 * m) v = boost (P 0) (P 1) (prodTo (fun j => rho P (2 * j)) m) v := by
  obtain ⟨h0, h1, hprod⟩ := even_cycle P hP m hper
  have hab : bracket (P 0) (P 1) ≠ 0 := hP 0
  generalize prodTo (fun j => rho P (2 * j)) m = c at h0 hprod ⊢
  generalize prodTo (fun j => rho P (2 * j + 1)) m = c' at h1 hprod
  have hc : c ≠ 0 := fun h => by rw [h] at hprod; grind
  have ec : c * c⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hc
  have hc' : c' = c⁻¹ := by
    have : c⁻¹ * (c * c') = c⁻¹ := by rw [hprod]; grind
    grind
  have hv := decompose (P 0) (P 1) v hab
  have step : holN P (2 * m) v =
      addP (smulP (bracket v (P 1) / bracket (P 0) (P 1)) (smulP c (P 0)))
        (smulP (bracket (P 0) v / bracket (P 0) (P 1)) (smulP c⁻¹ (P 1))) := by
    rw [← h0, ← hc', ← h1, ← holN_linear, ← hv]
  rw [step]
  generalize P 0 = a at *
  generalize P 1 = b at *
  cases a; cases b; cases v
  simp only [boost, addP, smulP, Port.mk.injEq]
  constructor <;> grind

/-- **Curvatures add:** two even cycles based at the same cell compose to the boost by the product
of their weights. -/
theorem curvature_adds (a b : Port α) (c c' : α) (hab : bracket a b ≠ 0) (hc : c ≠ 0)
    (hc' : c' ≠ 0) (H H' : Port α → Port α) (hH : ∀ v, H v = boost a b c v)
    (hH' : ∀ v, H' v = boost a b c' v) (v : Port α) : H (H' v) = boost a b (c * c') v := by
  rw [hH', hH, boost_mul a b c c' hab hc hc']

end ObeliskV6.Bridges.AbelianStokes
