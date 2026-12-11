import Obelisk.Readings.Games.Triangle

/-!
# Join: transport between cells that share a port, and curvature as its holonomy

Lean core only, over any field (`Lean.Grind.Field`): `ℚ` for the real slice, `ℚ(i)`
(`Forms.Gauss.GQ`) with `Y`. No metric: only plus, times, inverses and the bracket
`[p, q] = p_u q_v − p_v q_u` of `Obelisk.ExteriorField` (the determinant of two port vectors).

**The cells and the transport (a join with a stated choice).** A cell is a pair of ports, given as
vectors. Two cells that share a port `s`, cell `{x, s}` and cell `{y, s}`, are joined by the linear
map `transport x s y` that
* keeps the shared port vector `s` (`transport_shared`);
* sends the other port `x` to a multiple of `y` (`transport_port`);
* keeps the bracket, `[g v, g w] = [v, w]`, so it has determinant `1` (`transport_bracket`).
`transport_forced`: these three conditions fix the multiple, `g x = ([x, s]/[y, s]) y`, so they fix
the map. **The stated choice** is the first condition: the shared port is kept as a *vector*, not
only as a projective line. Keeping only the projective line leaves one scale `μ` per link,
`s ↦ μ s`, `x ↦ ([x,s]/(μ[y,s])) y` (related to the calibration `s` of
`Obelisk.Readings.Dynamics.FrameHolonomy`). **Important caveat:** independent per-link scales `μᵢ`
are **not** in general a gauge transformation — around a star sharing `s`, scaling the links by
`μ₁, …, μₖ` multiplies `s` by `∏ μᵢ` (e.g. `μ₁ = 2, μ₂ = μ₃ = 1` gives `H s = 2 s`, breaking
`star_flat`), and similarly shifts even-cycle traces. The holonomies below are computed with the
vector-preserving choice `μ = 1` on every link (whereas odd-cycle `H² = −1` survives arbitrary
nonzero link scales; see `Bridges.TransportScale`).

**Curvature as holonomy.** Around a loop of cells, the holonomy is the composite of the transports.
* `transport_trans`, `transport_self`: along cells that all share one port `s`, transports compose,
  and a closed loop returns the identity: **a star of cells is flat** (`star_flat`), for any number of
  cells.
* `triangle_sq`: around the triangle of cells `{a, b} → {b, c} → {c, a} → {a, b}` (each consecutive
  pair sharing one port, the three ports distinct), the holonomy `H` satisfies `H (H v) = −v`:
  `H² = −1`. `triangle_flips`: `H a` is a multiple of `b` and `H b` a multiple of `a`, so `H` swaps
  the two ports of the base cell: in `FrameHolonomy`'s terms it is a reflection (`η = −1`), and on
  the internal Bloch sphere a quarter turn, as `engine/dynamics/port_loops.py` finds for a closed
  port loop (`e^{−iπZ/4}`). `triangle_curved`: `H ≠ ±1`. **A triangle of cells is curved, by a
  quarter turn, whatever its three ports**: the curvature of the smallest loop is fixed, not
  continuous.
* `square_trace`: around a square of cells `{a, b} → {b, c} → {c, d} → {d, a} → {a, b}`, with
  `x = [a,b][c,d] / ([a,d][b,c])` (a cross-ratio of the four ports), the holonomy has trace
  `−(x + 1/x)` (the trace of a map read as `[H e₁, e₂] + [e₁, H e₂]`, `trace2`). So a square carries
  a **continuous** curvature, set by the cross-ratio of its ports, unlike the triangle.
  `square_flat`: when `x = 1` (`[a,b][c,d] = [a,d][b,c]`: the opposite ports `{a, c}` and `{b, d}`
  separate harmonically, cross-ratio `−1`) the holonomy is `−1`; `square_flat_iff`: and only then:
  the holonomy is `−1` exactly when `x = 1`. **The flat square is the harmonic quadruple** of `Forms.HarmonicQuadruple`, the derivation's own four directions. (`x = −1` forces
  `[a,c][b,d] = 0`, two opposite ports equal, by the Plücker relation.)
* **The games join** (`star_triangle_games`). The same two shapes decide the games cocycle on three
  agents (`Obelisk.Games`, C56): a star of agents has triple number `ω = 0` (`triple_star`) and a
  triangle has `ω = −8 [a,b][b,c][c,a]` (`triple_triangle`). So for three cells pairwise sharing
  ports, the holonomy is flat exactly when the triple number of the three agents vanishes: **on
  three-cell loops the games cocycle condition is the flat case of the transport.** Longer loops are
  not decided by the absence of triangles: a square of four distinct ports has trace `−(x + 1/x)`
  and is flat exactly at the harmonic quadruple (`square_flat_iff`), so a graph of cells with no
  triangle can still carry curvature on its squares.

**The self-dual version.** Everything above is over any field, so it holds verbatim over `ℚ(i)`
(`GQ.instField`), for complex ports, the case with `Y`. There the transports have determinant `1` (`transport_bracket`; their matrix is not written out
here), so they lie in `SL(2, ℂ)`, act
on the Hermitian forms by `Q ↦ g Q g†` (`Bridges.LorentzCone.lorentz`), keep `det Q`
(`LorentzCone.lorentz_det_one`) and so keep the light cone, and act on the self-dual 2-forms
(the `−i` half of `J₋`) by conjugation (`Bridges.SpinorTwoForms.penrose_rindler_minus`). The
triangle holonomy, `H² = −1`, acts on the forms as an element of order two (`LorentzCone.lorentz_neg`:
`−H` and `H` act alike): a rotation by `π` of the self-dual 2-forms. The conformal metric is `det Q`, the
quadratic form every transport keeps, read off from the self-dual 2-forms as in C16
(`SpinorTwoForms.phiPlus_anticomm`, Urbantke's construction): it is not put in. The continuum
statement, that a self-dual `SL(2, ℂ)` connection whose curvature satisfies the Plebański
constraints is equivalent to a solution of Einstein's equation (Plebański, J. Math. Phys. 18 (1977)
2511; Capovilla–Dell–Jacobson, Phys. Rev. Lett. 63 (1989) 2325 and Class. Quantum Grav. 8 (1991) 59;
Krasnov, Phys. Rev. Lett. 106 (2011) 251103; Urbantke, J. Math. Phys. 25 (1984) 2321 for the metric
from the self-dual 2-forms) is not stated here; it is the cited target of this route.

**Hand-off to entanglement equilibrium.** The quantity a variation of a cut should change is the
holonomy on the loops of cells that cross the cut. Stars carry nothing. Each triangle carries one
quarter turn whatever its ports (`triangle_sq`): a fixed quantum, which no choice of ports can
change. Squares carry a continuous curvature, `tr = −(x + 1/x)` with `x` the cross-ratio of their
four ports (`square_trace`), flat exactly at the harmonic quadruple (`square_flat`). So the loop
size does give an independent continuous quantity per crossing, but only from four cells up: the
cross-ratio. Whether it sets an area per crossing word, and so turns `EntanglementEquilibrium`'s
matched coefficient (one crossing word ↔ `2 log 2` Planck areas) into a prediction, is open; the
fixed quarter turn of the triangle is the candidate for a fixed quantum of deficit per elementary
loop. Neither is proved here.
-/
namespace ObeliskV6.Bridges.PortTransport

open Obelisk.ExteriorField

variable {α : Type} [Lean.Grind.Field α]

def smulP (k : α) (p : Port α) : Port α := ⟨k * p.u, k * p.v⟩
def addP (p q : Port α) : Port α := ⟨p.u + q.u, p.v + q.v⟩
def negP (p : Port α) : Port α := ⟨-p.u, -p.v⟩

/-- The transport from cell `{x, s}` to cell `{y, s}`, keeping the shared port vector `s`:
`v ↦ ([v, s]/[y, s]) y + ([x, v]/[x, s]) s`. -/
def transport (x s y : Port α) (v : Port α) : Port α :=
  addP (smulP (bracket v s / bracket y s) y) (smulP (bracket x v / bracket x s) s)

theorem transport_shared (x s y : Port α) (hx : bracket x s ≠ 0) : transport x s y s = s := by
  have h : bracket x s * (bracket x s)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hx
  cases s; cases x; cases y
  simp only [transport, addP, smulP, bracket, Port.mk.injEq] at *
  constructor <;> grind

theorem transport_port (x s y : Port α) :
    transport x s y x = smulP (bracket x s / bracket y s) y := by
  cases s; cases x; cases y
  simp only [transport, addP, smulP, bracket, Port.mk.injEq]
  constructor <;> grind

/-- The transport keeps the bracket: determinant `1`. -/
theorem transport_bracket (x s y : Port α) (hx : bracket x s ≠ 0) (hy : bracket y s ≠ 0)
    (v w : Port α) : bracket (transport x s y v) (transport x s y w) = bracket v w := by
  have h1 : bracket x s * (bracket x s)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hx
  have h2 : bracket y s * (bracket y s)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hy
  cases s; cases x; cases y; cases v; cases w
  simp only [transport, addP, smulP, bracket] at *
  grind

/-- **The transport is forced:** keeping `s`, sending `x` to a multiple of `y`, and keeping the
bracket fix the multiple. -/
theorem transport_forced (x s y : Port α) (l : α) (hb : bracket (smulP l y) s = bracket x s) :
    l * bracket y s = bracket x s := by
  cases s; cases x; cases y; simp only [smulP, bracket] at *; grind

/-! ## A star is flat -/

theorem transport_trans (p s q r : Port α) (hp : bracket p s ≠ 0) (hq : bracket q s ≠ 0)
    (hr : bracket r s ≠ 0) (v : Port α) :
    transport q s r (transport p s q v) = transport p s r v := by
  have h1 : bracket p s * (bracket p s)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hp
  have h2 : bracket q s * (bracket q s)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hq
  have h3 : bracket r s * (bracket r s)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hr
  cases s; cases p; cases q; cases r; cases v
  simp only [transport, addP, smulP, bracket, Port.mk.injEq] at *
  constructor <;> grind

theorem transport_self (p s : Port α) (hp : bracket p s ≠ 0) (v : Port α) :
    transport p s p v = v := by
  have h1 : bracket p s * (bracket p s)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hp
  cases s; cases p; cases v
  simp only [transport, addP, smulP, bracket, Port.mk.injEq] at *
  constructor <;> grind

/-- **A star of three cells is flat.** -/
theorem star_flat (b c d s : Port α) (hb : bracket b s ≠ 0) (hc : bracket c s ≠ 0)
    (hd : bracket d s ≠ 0) (v : Port α) :
    transport d s b (transport c s d (transport b s c v)) = v := by
  rw [transport_trans b s c d hb hc hd, transport_trans b s d b hb hd hb, transport_self b s hb]

/-! ## A triangle is curved -/

/-- The holonomy round `{a, b} → {b, c} → {c, a} → {a, b}`. -/
def triangleHol (a b c : Port α) (v : Port α) : Port α :=
  transport c a b (transport b c a (transport a b c v))

theorem triangle_sq (a b c : Port α) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) (v : Port α) :
    triangleHol a b c (triangleHol a b c v) = negP v := by
  have hba : bracket b a ≠ 0 := fun h => hab (by simp only [bracket] at h ⊢; grind)
  have hcb : bracket c b ≠ 0 := fun h => hbc (by simp only [bracket] at h ⊢; grind)
  have hac : bracket a c ≠ 0 := fun h => hca (by simp only [bracket] at h ⊢; grind)
  have e1 : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  have e2 : bracket b c * (bracket b c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hbc
  have e3 : bracket c a * (bracket c a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hca
  have e4 : bracket b a * (bracket b a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hba
  have e5 : bracket c b * (bracket c b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcb
  have e6 : bracket a c * (bracket a c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hac
  cases a; cases b; cases c; cases v
  simp only [triangleHol, transport, addP, smulP, negP, bracket, Port.mk.injEq] at *
  constructor <;> grind

theorem triangle_flips (a b c : Port α) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) :
    bracket (triangleHol a b c a) b = 0 ∧ bracket (triangleHol a b c b) a = 0 := by
  have hcb : bracket c b ≠ 0 := fun h => hbc (by simp only [bracket] at h ⊢; grind)
  have hac : bracket a c ≠ 0 := fun h => hca (by simp only [bracket] at h ⊢; grind)
  have e1 : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  have e2 : bracket b c * (bracket b c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hbc
  have e3 : bracket c a * (bracket c a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hca
  have e5 : bracket c b * (bracket c b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcb
  have e6 : bracket a c * (bracket a c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hac
  cases a; cases b; cases c
  simp only [triangleHol, transport, addP, smulP, bracket] at *
  constructor <;> grind

/-- **A triangle is curved:** its holonomy is neither `1` nor `−1` (it moves `a` off its line). -/
theorem triangle_curved (a b c : Port α) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) :
    triangleHol a b c a ≠ a ∧ triangleHol a b c a ≠ negP a := by
  obtain ⟨h1, _⟩ := triangle_flips a b c hab hbc hca
  constructor
  · intro h; rw [h] at h1; exact hab h1
  · intro h; rw [h] at h1; apply hab; simp only [negP, bracket] at h1 ⊢; grind

/-! ## A square carries the cross-ratio -/

/-- The trace of a map of ports, `[H e₁, e₂] + [e₁, H e₂]`. -/
def trace2 (H : Port α → Port α) : α :=
  bracket (H ⟨1, 0⟩) ⟨0, 1⟩ + bracket ⟨1, 0⟩ (H ⟨0, 1⟩)

/-- The holonomy round `{a, b} → {b, c} → {c, d} → {d, a} → {a, b}`. -/
def squareHol (a b c d : Port α) (v : Port α) : Port α :=
  transport d a b (transport c d a (transport b c d (transport a b c v)))

theorem square_trace (a b c d : Port α) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hcd : bracket c d ≠ 0) (hda : bracket d a ≠ 0) :
    trace2 (squareHol a b c d) * (bracket a b * bracket c d * (bracket a d * bracket b c)) =
      -((bracket a b * bracket c d) * (bracket a b * bracket c d) +
        (bracket a d * bracket b c) * (bracket a d * bracket b c)) := by
  have hcb : bracket c b ≠ 0 := fun h => hbc (by simp only [bracket] at h ⊢; grind)
  have hdc : bracket d c ≠ 0 := fun h => hcd (by simp only [bracket] at h ⊢; grind)
  have had : bracket a d ≠ 0 := fun h => hda (by simp only [bracket] at h ⊢; grind)
  have hba : bracket b a ≠ 0 := fun h => hab (by simp only [bracket] at h ⊢; grind)
  have e1 : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  have e2 : bracket b c * (bracket b c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hbc
  have e3 : bracket c d * (bracket c d)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcd
  have e4 : bracket d a * (bracket d a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hda
  have e5 : bracket c b * (bracket c b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcb
  have e6 : bracket d c * (bracket d c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hdc
  have e7 : bracket a d * (bracket a d)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel had
  have e8 : bracket b a * (bracket b a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hba
  cases a; cases b; cases c; cases d
  simp only [trace2, squareHol, transport, addP, smulP, bracket] at *
  grind

/-- **The flat square is the harmonic quadruple:** when `[a,b][c,d] = [a,d][b,c]` the holonomy
is `−1`. -/
theorem square_flat (a b c d : Port α) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hcd : bracket c d ≠ 0) (hda : bracket d a ≠ 0)
    (hx : bracket a b * bracket c d = bracket a d * bracket b c) (v : Port α) :
    squareHol a b c d v = negP v := by
  have hcb : bracket c b ≠ 0 := fun h => hbc (by simp only [bracket] at h ⊢; grind)
  have hdc : bracket d c ≠ 0 := fun h => hcd (by simp only [bracket] at h ⊢; grind)
  have had : bracket a d ≠ 0 := fun h => hda (by simp only [bracket] at h ⊢; grind)
  have hba : bracket b a ≠ 0 := fun h => hab (by simp only [bracket] at h ⊢; grind)
  have e1 : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  have e2 : bracket b c * (bracket b c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hbc
  have e3 : bracket c d * (bracket c d)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcd
  have e4 : bracket d a * (bracket d a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hda
  have e5 : bracket c b * (bracket c b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcb
  have e6 : bracket d c * (bracket d c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hdc
  have e7 : bracket a d * (bracket a d)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel had
  have e8 : bracket b a * (bracket b a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hba
  cases a; cases b; cases c; cases d; cases v
  simp only [squareHol, transport, addP, smulP, negP, bracket, Port.mk.injEq] at *
  constructor <;> grind

/-- **A square is `−1` exactly at the harmonic quadruple.** -/
theorem square_flat_iff (a b c d : Port α) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hcd : bracket c d ≠ 0) (hda : bracket d a ≠ 0) :
    (∀ v, squareHol a b c d v = negP v) ↔ bracket a b * bracket c d = bracket a d * bracket b c := by
  constructor
  · intro h
    have t := square_trace a b c d hab hbc hcd hda
    have ht : trace2 (squareHol a b c d) = -2 := by
      simp only [trace2, h, negP, bracket]; grind
    rw [ht] at t
    have : (bracket a b * bracket c d - bracket a d * bracket b c) *
        (bracket a b * bracket c d - bracket a d * bracket b c) = 0 := by grind
    have hz : bracket a b * bracket c d - bracket a d * bracket b c = 0 :=
      Classical.byContradiction fun hz => by
        have e := Lean.Grind.Field.mul_inv_cancel hz
        have : (bracket a b * bracket c d - bracket a d * bracket b c) *
            (bracket a b * bracket c d - bracket a d * bracket b c) *
            (bracket a b * bracket c d - bracket a d * bracket b c)⁻¹ = 0 := by rw [this]; grind
        grind
    grind
  · intro hx v; exact square_flat a b c d hab hbc hcd hda hx v

/-! ## The games join -/

/-- **The flat case is the games cocycle.** A star of cells is flat and its three agents have
triple number `0`; a triangle of cells has `H² = −1` and triple number `−8 [a,b][b,c][c,a]`. -/
theorem star_triangle_games (a b c d s : Port α) (hb : bracket b s ≠ 0) (hc : bracket c s ≠ 0)
    (hd : bracket d s ≠ 0) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) :
    (∀ v, transport d s b (transport c s d (transport b s c v)) = v) ∧
      Obelisk.Games.triple (Obelisk.Games.el ⟨s, b⟩) (Obelisk.Games.el ⟨s, c⟩)
        (Obelisk.Games.el ⟨s, d⟩) = 0 ∧
      (∀ v, triangleHol a b c (triangleHol a b c v) = negP v) ∧
      Obelisk.Games.triple (Obelisk.Games.el ⟨a, b⟩) (Obelisk.Games.el ⟨b, c⟩)
        (Obelisk.Games.el ⟨c, a⟩) = -8 * (bracket a b * bracket b c * bracket c a) :=
  ⟨star_flat b c d s hb hc hd, Obelisk.Games.triple_star s b c d,
    triangle_sq a b c hab hbc hca, Obelisk.Games.triple_triangle a b c⟩

end ObeliskV6.Bridges.PortTransport
