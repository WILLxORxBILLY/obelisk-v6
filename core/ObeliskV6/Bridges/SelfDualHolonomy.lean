import ObeliskV6.Bridges.PortTransport
import ObeliskV6.Bridges.ConeField

/-!
# Join: the holonomy of complex ports acts on the forms, keeps the light cone, and moves null rays

Lean core only, over the Gaussian rationals `ℚ(i)`. `Bridges.PortTransport` built the transport
between cells sharing a port over any field; here the field is `ℚ(i)` (complex ports, the case
with `Y`), the transports are written as matrices, and their holonomies act on the Hermitian forms
of `Forms.Hermitian` by `Q ↦ g Q g†` (`Bridges.LorentzCone.lorentz`). This is step 3 of the
transport route: the self-dual `SL(2, ℂ)` curvature of a loop of cells, joined to C16.

**The matrices.** `mat f` is the matrix of a map of ports (columns: the images of `(1, 0)` and
`(0, 1)`), `app M v` the action of a matrix. `transport_lin`: every transport is linear,
`transport x s y v = app (mat (transport x s y)) v`; `mat_comp`: composing linear maps multiplies
their matrices. `det_transport`: each transport matrix has determinant `1` (it keeps the bracket,
`PortTransport.transport_bracket`): **the transports lie in `SL(2, ℂ)`.**

**On the forms.**
* `transport_keeps_det`: each transport keeps `det Q` on the forms: it keeps the light cone
  `det Q = 0` and each causal class (`LorentzCone.lorentz_det_one`). So the cone of each cell is
  carried to the cone of the next, and the conformal metric `det Q` is the form every transport
  keeps: it is read off from the data, not put in.
* `lorentz_outer`: on a null form `w w†` (`Forms.Hermitian.outer`) the action is
  `g (w w†) g† = (g w)(g w)†`: a transport carries null rays to null rays, as it carries ports to
  ports.
* `triangle_mat_sq`: the triangle holonomy's matrix squares to `−1`; `triangle_on_forms`: so on the
  forms it is an involution, `H (H Q H†) H† = Q` (`LorentzCone.lorentz_neg`): **the curvature of a
  triangle of cells, on the forms, is a Lorentz transformation of order two.**
* `triangle_moves_null_ray`: it carries the null ray `a a†` of the base cell's port `a` to a
  multiple of the null ray `b b†` of its other port: it is not the identity on the forms.
* `square_flat_on_forms`: the harmonic square (`PortTransport.square_flat`) acts as the identity
  on the forms.

**What is cited.** On the self-dual 2-forms (the `−i` half of `J₋`) the action of `g` is
`A ↦ g A g⁻¹` (`SpinorTwoForms.penrose_rindler_minus`), so the triangle holonomy acts there as a
rotation by `π` of the complex traceless matrices. That a self-dual connection whose curvature
satisfies the Plebański constraints is equivalent to a solution of Einstein's equation (Plebański,
J. Math. Phys. 18 (1977) 2511; Capovilla–Dell–Jacobson, Phys. Rev. Lett. 63 (1989) 2325; Krasnov,
Phys. Rev. Lett. 106 (2011) 251103), with the metric read off the self-dual 2-forms (Urbantke,
J. Math. Phys. 25 (1984) 2321; here C16), is the continuum target, not stated here.
-/
namespace ObeliskV6.Bridges.SelfDualHolonomy

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (conj)
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Hermitian
open ObeliskV6.Bridges.LorentzCone
open ObeliskV6.Bridges.PortTransport
open Obelisk.ExteriorField

abbrev P := Port GQ

def e1 : P := ⟨1, 0⟩
def e2 : P := ⟨0, 1⟩

/-- The matrix of a map of ports: its columns are the images of `e₁` and `e₂`. -/
def mat (f : P → P) : MC := ⟨(f e1).u, (f e2).u, (f e1).v, (f e2).v⟩

/-- A matrix acting on a port. -/
def app (M : MC) (v : P) : P := ⟨M.a * v.u + M.b * v.v, M.c * v.u + M.d * v.v⟩

def Lin (f : P → P) : Prop := ∀ v, f v = app (mat f) v

theorem transport_lin (x s y : P) : Lin (transport x s y) := by
  intro v
  cases x; cases s; cases y; cases v
  simp only [transport, app, mat, e1, e2, addP, smulP, bracket, Port.mk.injEq]
  constructor <;> grind

theorem app_mul (M N : MC) (v : P) : app (M.mul N) v = app M (app N v) := by
  cases v; simp only [app, M2.mul, Port.mk.injEq]; constructor <;> grind

theorem mat_app (M : MC) : mat (app M) = M := by
  simp only [mat, app, e1, e2]; cases M; simp only [M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mat_comp {f g : P → P} (hf : Lin f) (hg : Lin g) :
    mat (fun v => f (g v)) = (mat f).mul (mat g) ∧ Lin (fun v => f (g v)) := by
  have e : (fun v => f (g v)) = app ((mat f).mul (mat g)) := by
    funext v; rw [hg v, hf (app (mat g) v), app_mul]
  refine ⟨by rw [e, mat_app], ?_⟩
  intro v; rw [e, mat_app]

theorem det_mat (f : P → P) : detM (mat f) = bracket (f e1) (f e2) := by
  simp only [detM, mat, bracket]; grind

/-- **Each transport is in `SL(2, ℂ)`.** -/
theorem det_transport (x s y : P) (hx : bracket x s ≠ 0) (hy : bracket y s ≠ 0) :
    detM (mat (transport x s y)) = 1 := by
  rw [det_mat, transport_bracket x s y hx hy]
  simp only [bracket, e1, e2]; grind

/-- **Each transport keeps `det Q`, hence the light cone and each causal class.** -/
theorem transport_keeps_det (x s y : P) (hx : bracket x s ≠ 0) (hy : bracket y s ≠ 0) (Q : MC) :
    detM (lorentz (mat (transport x s y)) Q) = detM Q :=
  lorentz_det_one _ Q (det_transport x s y hx hy)

/-- **A transport carries null rays to null rays:** `g (w w†) g† = (g w)(g w)†`. -/
theorem lorentz_outer (g : MC) (w : P) :
    lorentz g (outer w.u w.v) = outer (app g w).u (app g w).v := by
  obtain ⟨a, b, c, d⟩ := g; obtain ⟨u, v⟩ := w
  simp only [lorentz, outer, dagger, app, M2.mul, M2.mk.injEq]
  simp only [GQ.conj_add, GQ.conj_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## The triangle on the forms -/

def triangleMat (a b c : P) : MC := mat (triangleHol a b c)

theorem triangle_lin (a b c : P) : Lin (triangleHol a b c) := by
  have h1 := transport_lin a b c
  have h2 := transport_lin b c a
  have h3 := transport_lin c a b
  have k := (mat_comp h2 h1).2
  exact (mat_comp h3 k).2

theorem triangle_mat_sq (a b c : P) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) :
    (triangleMat a b c).mul (triangleMat a b c) = negM ObeliskV6.Bridges.ConeField.idM := by
  have hl := triangle_lin a b c
  have hm := (mat_comp hl hl).1
  rw [triangleMat, ← hm]
  have e : (fun v => triangleHol a b c (triangleHol a b c v)) = negP :=
    funext fun v => triangle_sq a b c hab hbc hca v
  rw [e]
  simp only [mat, negP, e1, e2, negM, ObeliskV6.Bridges.ConeField.idM]

/-- **On the forms the triangle's curvature is an involution.** -/
theorem triangle_on_forms (a b c : P) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) (Q : MC) :
    lorentz (triangleMat a b c) (lorentz (triangleMat a b c) Q) = Q := by
  rw [← ObeliskV6.Bridges.ConeField.lorentz_comp, triangle_mat_sq a b c hab hbc hca, lorentz_neg]
  obtain ⟨p, q, r, s⟩ := Q
  simp only [lorentz, dagger, ObeliskV6.Bridges.ConeField.idM, M2.mul, M2.mk.injEq]
  have c0 : conj (0 : GQ) = 0 := by ext <;> simp
  have c1 : conj (1 : GQ) = 1 := by ext <;> simp
  rw [c0, c1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **It moves the null ray of `a` onto the null ray of `b`.** -/
theorem triangle_moves_null_ray (a b c : P) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) :
    bracket (app (triangleMat a b c) a) b = 0 ∧
      lorentz (triangleMat a b c) (outer a.u a.v) =
        outer (app (triangleMat a b c) a).u (app (triangleMat a b c) a).v := by
  refine ⟨?_, lorentz_outer _ a⟩
  rw [triangleMat, ← triangle_lin a b c a]
  exact (triangle_flips a b c hab hbc hca).1

/-- The harmonic square acts as the identity on the forms. -/
theorem square_flat_on_forms (a b c d : P) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hcd : bracket c d ≠ 0) (hda : bracket d a ≠ 0)
    (hx : bracket a b * bracket c d = bracket a d * bracket b c) (Q : MC) :
    lorentz (mat (squareHol a b c d)) Q = Q := by
  have e : mat (squareHol a b c d) = negM ObeliskV6.Bridges.ConeField.idM := by
    have : squareHol a b c d = negP := funext fun v => square_flat a b c d hab hbc hcd hda hx v
    rw [this]
    simp only [mat, negP, e1, e2, negM, ObeliskV6.Bridges.ConeField.idM]
    try (simp only [M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind)
  rw [e, lorentz_neg]
  obtain ⟨p, q, r, s⟩ := Q
  simp only [lorentz, dagger, ObeliskV6.Bridges.ConeField.idM, M2.mul, M2.mk.injEq]
  have c0 : conj (0 : GQ) = 0 := by ext <;> simp
  have c1 : conj (1 : GQ) = 1 := by ext <;> simp
  rw [c0, c1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end ObeliskV6.Bridges.SelfDualHolonomy
