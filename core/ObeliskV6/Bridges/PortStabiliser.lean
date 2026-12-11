import ObeliskV6.Bridges.AbelianStokes
import ObeliskV6.Forms.HarmonicQuadruple

/-!
# Join: port-to-port transport has algebraically special curvature, with the ports as its
# principal null directions

Lean core only, over any field. A linear map of port vectors is a matrix `M` (`app M v`). A
transport that carries the ports of each cell onto the ports of the next has, round a loop, a
holonomy that carries the base cell's ports onto themselves (`compose_keeps`). What that allows is
decided by the number of ports a cell carries:

* **Three or more ports: no continuous curvature.** `three_fixed_scalar`: a matrix keeping three
  pairwise independent port lines is a scalar. `cycle_three_scalar`, `swap_three_scalar`: a matrix
  permuting them cyclically has its cube scalar, and one swapping two and keeping the third has its
  square scalar. So the holonomy is flat up to a finite twist (a subgroup of the permutations of
  three points).
* **Two ports: a boost along them.** `two_fixed_diagonal`: a matrix keeping the lines of `a` and `b`
  is `v ↦ x ([v,b]/[a,b]) a + y ([a,v]/[a,b]) b`: diagonal in the cell's ports
  (`Bridges.AbelianStokes` is the case `x y = 1`).
* **One port: a triangular group.** `one_fixed_parabolic`: keeping one line allows the non-diagonal
  shear `[[1, 1], [0, 1]]`, which keeps the line of `(1, 0)` and no other: a two-parameter group,
  not a torus.

**Reading in Petrov's terms** (stated, not proved here). On the forms the port lines are null
directions (`Bridges.SelfDualHolonomy`, `LorentzCone.null_is_square`). Curvature valued in the
stabiliser of the cell's port directions has those directions as its principal null directions:
two ports give type D (two double principal null directions; Schwarzschild, Kerr), one port gives
the types with one repeated direction (II, III, N), three or more give no continuous curvature. So
port-to-port transport produces exactly the algebraically special types, with the cells' ports as
principal null directions: the shape of the Goldberg–Sachs theorem (Goldberg–Sachs, Acta Phys.
Polon. 22 (1962) 13: a vacuum metric is algebraically special exactly when it admits a shear-free
geodesic null congruence; here the ports would be that congruence). The generic type I needs a
transport that does not carry ports to ports.
-/
namespace ObeliskV6.Bridges.PortStabiliser

open Obelisk.ExteriorField
open ObeliskV6.Forms.HarmonicQuadruple (M2)

variable {α : Type} [Lean.Grind.Field α]

/-- A matrix acting on a port vector. -/
def app (M : M2 α) (v : Port α) : Port α := ⟨M.a * v.u + M.b * v.v, M.c * v.u + M.d * v.v⟩

/-- `M` keeps the line of `p`: `M p` is a multiple of `p`. -/
def Keeps (M : M2 α) (p : Port α) : Prop := bracket (app M p) p = 0

/-- `M` carries the line of `p` onto the line of `q`. -/
def Carries (M : M2 α) (p q : Port α) : Prop := bracket (app M p) q = 0

theorem app_mul (M N : M2 α) (v : Port α) : app (M.mul N) v = app M (app N v) := by
  cases v; simp only [app, M2.mul, Port.mk.injEq]; constructor <;> grind

/-- If `N` carries `p` onto the line of `q` and `M` carries `q` onto the line of `r`, then `MN`
carries `p` onto the line of `r`: port-to-port maps compose. -/
theorem compose_keeps (M N : M2 α) (p q r : Port α) (hq : q.u ≠ 0 ∨ q.v ≠ 0)
    (hN : Carries N p q) (hM : Carries M q r) : Carries (M.mul N) p r := by
  unfold Carries at *
  rw [app_mul]
  obtain ⟨u, v⟩ := q
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨p1, p2⟩ := p
  obtain ⟨r1, r2⟩ := r
  obtain ⟨e, f, g, h⟩ := N
  simp only [app, bracket] at *
  rcases hq with hu | hv
  · have ei : u * u⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hu
    -- `N p = k q` with `k = (N p).u / u`
    grind
  · have ei : v * v⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hv
    grind

/-! ## Three ports: scalar -/

/-- **A matrix keeping three pairwise independent lines is a scalar.** -/
theorem three_fixed_scalar (M : M2 α) (a b c : Port α) (hab : bracket a b ≠ 0)
    (hbc : bracket b c ≠ 0) (hca : bracket c a ≠ 0)
    (ha : Keeps M a) (hb : Keeps M b) (hc : Keeps M c) : M.b = 0 ∧ M.c = 0 ∧ M.a = M.d := by
  obtain ⟨m1, m2, m3, m4⟩ := M
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  simp only [Keeps, app, bracket] at *
  have e1 : (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  have e2 : (b1 * c2 - b2 * c1) * (b1 * c2 - b2 * c1)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hbc
  have e3 : (c1 * a2 - c2 * a1) * (c1 * a2 - c2 * a1)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hca
  -- `M` has two independent eigenvectors `a, b`; its eigenvalues on them, `x` and `y`, must agree
  -- on `c = αa + βb` with `α β ≠ 0`.
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## Two ports: diagonal in the cell's ports -/

/-- **A matrix keeping the lines of `a` and `b` is diagonal in them.** -/
theorem two_fixed_diagonal (M : M2 α) (a b : Port α) (hab : bracket a b ≠ 0)
    (ha : Keeps M a) (hb : Keeps M b) :
    ∃ x y : α, ∀ v, app M v = ⟨x * (bracket v b / bracket a b) * a.u + y * (bracket a v / bracket a b) * b.u,
      x * (bracket v b / bracket a b) * a.v + y * (bracket a v / bracket a b) * b.v⟩ := by
  obtain ⟨m1, m2, m3, m4⟩ := M
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [Keeps, app, bracket] at *
  have e1 : (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  -- the eigenvalues: `x = [M a, b]/[a, b]`, `y = [a, M b]/[a, b]`
  refine ⟨((m1 * a1 + m2 * a2) * b2 - (m3 * a1 + m4 * a2) * b1) * (a1 * b2 - a2 * b1)⁻¹,
    (a1 * (m3 * b1 + m4 * b2) - a2 * (m1 * b1 + m2 * b2)) * (a1 * b2 - a2 * b1)⁻¹, ?_⟩
  intro v
  obtain ⟨v1, v2⟩ := v
  simp only [Port.mk.injEq]
  constructor <;> grind

/-! ## One port: a shear -/

/-- **One port allows a shear:** `[[1, 1], [0, 1]]` keeps the line of `(1, 0)` and no other line. -/
theorem one_fixed_parabolic :
    Keeps (⟨1, 1, 0, 1⟩ : M2 α) ⟨1, 0⟩ ∧
      ∀ p : Port α, Keeps (⟨1, 1, 0, 1⟩ : M2 α) p → p.v = 0 := by
  constructor
  · simp only [Keeps, app, bracket]; grind
  · intro p hp
    obtain ⟨u, v⟩ := p
    simp only [Keeps, app, bracket] at hp ⊢
    -- `(u + v) v − v u = v²`
    have : v * v = 0 := by grind
    exact Classical.byContradiction fun hv => by
      have e : v * v⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hv
      have : v * v * v⁻¹ = v := by grind
      grind

/-! ## Three ports permuted: a finite twist -/

/-- A matrix permuting three independent lines cyclically has its cube keeping all three; so its
cube is a scalar. -/
theorem cycle_three_scalar (M : M2 α) (a b c : Port α) (hab : bracket a b ≠ 0)
    (hbc : bracket b c ≠ 0) (hca : bracket c a ≠ 0)
    (ha0 : a.u ≠ 0 ∨ a.v ≠ 0) (hb0 : b.u ≠ 0 ∨ b.v ≠ 0) (hc0 : c.u ≠ 0 ∨ c.v ≠ 0)
    (h1 : Carries M a b) (h2 : Carries M b c) (h3 : Carries M c a) :
    let M3 := M.mul (M.mul M)
    M3.b = 0 ∧ M3.c = 0 ∧ M3.a = M3.d := by
  have ka : Carries (M.mul (M.mul M)) a a :=
    compose_keeps M (M.mul M) a c a hc0 (compose_keeps M M a b c hb0 h1 h2) h3
  have kb : Carries (M.mul (M.mul M)) b b :=
    compose_keeps M (M.mul M) b a b ha0 (compose_keeps M M b c a hc0 h2 h3) h1
  have kc : Carries (M.mul (M.mul M)) c c :=
    compose_keeps M (M.mul M) c b c hb0 (compose_keeps M M c a b ha0 h3 h1) h2
  exact three_fixed_scalar _ a b c hab hbc hca ka kb kc

/-- A matrix swapping two independent lines and keeping a third has its square scalar. -/
theorem swap_three_scalar (M : M2 α) (a b c : Port α) (hab : bracket a b ≠ 0)
    (hbc : bracket b c ≠ 0) (hca : bracket c a ≠ 0)
    (ha0 : a.u ≠ 0 ∨ a.v ≠ 0) (hb0 : b.u ≠ 0 ∨ b.v ≠ 0) (hc0 : c.u ≠ 0 ∨ c.v ≠ 0)
    (h1 : Carries M a b) (h2 : Carries M b a) (h3 : Keeps M c) :
    let M2' := M.mul M
    M2'.b = 0 ∧ M2'.c = 0 ∧ M2'.a = M2'.d := by
  have ka : Carries (M.mul M) a a := compose_keeps M M a b a hb0 h1 h2
  have kb : Carries (M.mul M) b b := compose_keeps M M b a b ha0 h2 h1
  have kc : Carries (M.mul M) c c := compose_keeps M M c c c hc0 h3 h3
  exact three_fixed_scalar _ a b c hab hbc hca ka kb kc

end ObeliskV6.Bridges.PortStabiliser
