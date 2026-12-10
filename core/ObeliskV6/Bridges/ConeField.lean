import ObeliskV6.Bridges.SpinorTwoForms

/-!
# Join: a field of cones, one per cell, and the scale the cones leave free

Lean core only, over `ℚ` and the Gaussian rationals. `Bridges.LorentzCone` and
`Bridges.SpinorTwoForms` give one cell its cone `det Q = 0` on the Hermitian forms, fixed by the
wedge pairing and `J₋` up to a Lorentz transformation, a positive scale and the orientation
(`SpinorTwoForms.lorentz_scalar`). Here many cells each carry their own cone, and two neighbouring
cells are joined by a matrix `g`, acting `Q ↦ g Q g†` (`LorentzCone.lorentz`). This is the first
step from one cone to a field of cones, the setting in which curvature exists.

**1. A join carries a cone to a cone, with a scale.** `scale g = |det g|²` (`scale`): the scale of
`det`, a squared length (a length scales by `|det g|`).
* `join_det`: `det (g Q g†) = scale g · det Q`; `scale_pos`: `det g ≠ 0` gives `scale g > 0`, so an
  invertible join keeps the sign of `det`: the interior, the boundary and the exterior of one cell's
  cone go to those of the next.
* `lorentz_comp`: joining along a path composes the matrices; `scale_mul`: the scales multiply.

**2. Going round a loop.** `hol` is the product of the joins along a loop.
* `hol_scale`: `scale (hol l)` is the product of the link scales; `hol_det`: going round the loop
  multiplies `det` by that product. So the loop splits into two pieces of data: the product of the
  scales (a positive rational), and, when that product is `1`, a transformation that keeps `det`,
  the Lorentz part (`hol_keeps_det`).
* Rescaling the frame of each cell by `Ω` (`Q ↦ Ω Q`) changes the scale `s` of the link from cell
  `i` to cell `j` to `Ω_j s Ω_i⁻¹` (`gaugeA`, `gaugeB`); `plaq_gauge`: both sides of every
  plaquette's equation are multiplied by the same nonzero number, so `flat_gauge`: a plaquette is
  flat after rescaling exactly when it was flat before. The product of scales round a loop is what the cells' own choices of
  scale cannot remove.

**3. Weyl's integrability, on the grid.** Links `(x, y) → (x + 1, y)` carry scales `a x y` and
`(x, y) → (x, y + 1)` carry `b x y`. The plaquette at `(x, y)` is flat when
`a x y · b (x+1) y = b x y · a x (y+1)` (`Flat`).
* `weyl_integrable`: every plaquette is flat exactly when there is a scale per cell `Ω`, nowhere
  zero, with `Ω (x+1) y = Ω x y · a x y` and `Ω x (y+1) = Ω x y · b x y`: the link scales are the
  ratios of a scale per cell.
* `potential_pos`: positive link scales give a positive `Ω`; `potential_unique`: two such `Ω`
  equal at the origin are equal everywhere: once the plaquettes are flat, `Ω` is fixed up to one
  overall constant.
* Section 3 is stated for arbitrary nonzero link scales. `joins_integrable`: when the links are
  invertible joins `gA x y`, `gB x y`, with `a = scale ∘ gA` and `b = scale ∘ gB`, the same holds:
  this is the field of cones assembled on the grid. No statement here concerns the Lorentz part of a
  loop.

**What this says about general relativity (an interpretation, not a theorem here).** The cones of
the cells fix the null directions at each cell and nothing about scale (`SpinorTwoForms` §5). A
metric adds a scale `Ω` per cell; joins that respect it have link scales `Ω_j / Ω_i`. The cones and
the Lorentz part of each loop are expected to carry the conformal class and its curvature; the scale
per cell is the conformal factor. Flat plaquettes of scale are Weyl's condition that lengths compared
round a loop return unchanged; then what remains is one overall constant, the unit, which target
(ii) of `OPEN.md` (the number of crossing words per unit area) is to fix. Tag: classical (`|det|²` is
multiplicative; §3 is the triviality of the first cohomology of the grid with multiplicative
coefficients, the discrete form of Weyl's integrability condition); the reading is the join.
-/
namespace ObeliskV6.Bridges.ConeField

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (conj)
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Hermitian
open ObeliskV6.Bridges.LorentzCone

/-! ## 1. A join carries a cone to a cone -/

/-- The scale of a join: `|det g|²`. -/
def scale (g : MC) : Rat := GQ.normSq (detM g)

theorem normSq_mul (a b : GQ) : GQ.normSq (a * b) = GQ.normSq a * GQ.normSq b := by
  simp only [GQ.normSq, GQ.mul_re, GQ.mul_im]; grind

theorem scale_mul (g h : MC) : scale (g.mul h) = scale g * scale h := by
  simp only [scale]; rw [det_mul, normSq_mul]

theorem scale_pos (g : MC) (hg : detM g ≠ 0) : 0 < scale g := by
  have hne := GQ.normSq_ne (detM g) hg
  have hnn : 0 ≤ scale g := by
    simp only [scale, GQ.normSq]
    have := GQ.sq_nn' (detM g).re; have := GQ.sq_nn' (detM g).im; grind
  simp only [scale] at hnn ⊢; grind

theorem join_det (g Q : MC) : detM (lorentz g Q) = rq (scale g) * detM Q := by
  rw [lorentz_det, GQ.mul_conj]; simp only [scale, rq]; ext <;> simp <;> grind

theorem lorentz_comp (g h Q : MC) : lorentz (g.mul h) Q = lorentz g (lorentz h Q) := by
  simp only [lorentz]; rw [dagger_mul]
  simp only [mul_assoc']

/-! ## 2. Going round a loop -/

def idM : MC := ⟨1, 0, 0, 1⟩

/-- The product of the joins along a loop. -/
def hol : List MC → MC
  | [] => idM
  | g :: l => g.mul (hol l)

/-- The product of the link scales along a loop. -/
def scaleProd : List MC → Rat
  | [] => 1
  | g :: l => scale g * scaleProd l

theorem scale_id : scale idM = 1 := by
  simp only [scale, idM, detM, GQ.normSq]; simp; grind

theorem hol_scale (l : List MC) : scale (hol l) = scaleProd l := by
  induction l with
  | nil => exact scale_id
  | cons g l ih => simp only [hol, scaleProd]; rw [scale_mul, ih]

theorem hol_det (l : List MC) (Q : MC) :
    detM (lorentz (hol l) Q) = rq (scaleProd l) * detM Q := by
  rw [join_det, hol_scale]

theorem rq_one : rq 1 = 1 := by ext <;> simp [rq]

theorem hol_keeps_det (l : List MC) (h1 : scaleProd l = 1) (Q : MC) :
    detM (lorentz (hol l) Q) = detM Q := by
  rw [hol_det, h1, rq_one]; ext <;> simp <;> grind

/-! ## 3. Weyl's integrability, on the grid -/

/-- Every plaquette has scale product `1`. -/
def Flat (a b : Nat → Nat → Rat) : Prop :=
  ∀ x y, a x y * b (x + 1) y = b x y * a x (y + 1)

/-- The link scales are the ratios of a scale per cell. -/
def Potential (a b : Nat → Nat → Rat) (Ω : Nat → Nat → Rat) : Prop :=
  (∀ x y, Ω x y ≠ 0) ∧ ∀ x y, Ω (x + 1) y = Ω x y * a x y ∧ Ω x (y + 1) = Ω x y * b x y

/-- The scale per cell built along the bottom row, then up each column. -/
def row (a : Nat → Nat → Rat) : Nat → Rat
  | 0 => 1
  | x + 1 => row a x * a x 0

def omega (a b : Nat → Nat → Rat) (x : Nat) : Nat → Rat
  | 0 => row a x
  | y + 1 => omega a b x y * b x y

theorem omega_right (a b : Nat → Nat → Rat) (hf : Flat a b) (x y : Nat) :
    omega a b (x + 1) y = omega a b x y * a x y := by
  induction y with
  | zero => simp only [omega, row]
  | succ y ih =>
    simp only [omega]; rw [ih]
    have := hf x y; grind

theorem row_ne (a : Nat → Nat → Rat) (ha : ∀ x y, a x y ≠ 0) (x : Nat) : row a x ≠ 0 := by
  induction x with
  | zero => simp [row]
  | succ x ih => simp only [row]; have := ha x 0; grind

theorem omega_ne (a b : Nat → Nat → Rat) (ha : ∀ x y, a x y ≠ 0) (hb : ∀ x y, b x y ≠ 0)
    (x y : Nat) : omega a b x y ≠ 0 := by
  induction y with
  | zero => exact row_ne a ha x
  | succ y ih => simp only [omega]; have := hb x y; grind

theorem flat_of_potential (a b Ω : Nat → Nat → Rat) (h : Potential a b Ω) : Flat a b := by
  intro x y
  obtain ⟨hne, hp⟩ := h
  have e1 := (hp (x + 1) y).2
  have e2 := (hp x (y + 1)).1
  have e3 := (hp x y).1
  have e4 := (hp x y).2
  have key : Ω x y * (a x y * b (x + 1) y) = Ω x y * (b x y * a x (y + 1)) := by
    have : Ω (x + 1) (y + 1) = Ω (x + 1) (y + 1) := rfl
    grind
  have hc := hne x y
  grind

/-- **Weyl's integrability.** Every plaquette is flat exactly when the link scales are the ratios of
a scale per cell. -/
theorem weyl_integrable (a b : Nat → Nat → Rat) (ha : ∀ x y, a x y ≠ 0) (hb : ∀ x y, b x y ≠ 0) :
    Flat a b ↔ ∃ Ω, Potential a b Ω := by
  constructor
  · intro hf
    exact ⟨omega a b, omega_ne a b ha hb, fun x y => ⟨omega_right a b hf x y, rfl⟩⟩
  · rintro ⟨Ω, h⟩; exact flat_of_potential a b Ω h

theorem potential_pos (a b : Nat → Nat → Rat) (ha : ∀ x y, 0 < a x y) (hb : ∀ x y, 0 < b x y)
    (x y : Nat) : 0 < omega a b x y := by
  have hrow : ∀ x, 0 < row a x := by
    intro x; induction x with
    | zero => simp [row]; decide
    | succ x ih => simp only [row]; exact Rat.mul_pos ih (ha x 0)
  induction y with
  | zero => exact hrow x
  | succ y ih => simp only [omega]; exact Rat.mul_pos ih (hb x y)

/-- Two scales per cell with the same link ratios and the same value at the origin agree. -/
theorem potential_unique (a b Ω Ω' : Nat → Nat → Rat) (h : Potential a b Ω) (h' : Potential a b Ω')
    (h0 : Ω 0 0 = Ω' 0 0) (x y : Nat) : Ω x y = Ω' x y := by
  have hrow : ∀ x, Ω x 0 = Ω' x 0 := by
    intro x; induction x with
    | zero => exact h0
    | succ x ih => rw [(h.2 x 0).1, (h'.2 x 0).1, ih]
  induction y with
  | zero => exact hrow x
  | succ y ih => rw [(h.2 x y).2, (h'.2 x y).2, ih]

/-- The link scales after rescaling the frame of each cell by `Ω`. -/
def gaugeA (a Ω : Nat → Nat → Rat) (x y : Nat) : Rat := Ω (x + 1) y * a x y * (Ω x y)⁻¹
def gaugeB (b Ω : Nat → Nat → Rat) (x y : Nat) : Rat := Ω x (y + 1) * b x y * (Ω x y)⁻¹

/-- Rescaling the frames of the cells by a nowhere-zero `Ω` multiplies both sides of each
plaquette's equation by `Ω (x+1) (y+1) / Ω x y`. -/
theorem plaq_gauge (a b Ω : Nat → Nat → Rat) (hΩ : ∀ x y, Ω x y ≠ 0) (x y : Nat) :
    gaugeA a Ω x y * gaugeB b Ω (x + 1) y
      = Ω (x + 1) (y + 1) * (Ω x y)⁻¹ * (a x y * b (x + 1) y) ∧
    gaugeB b Ω x y * gaugeA a Ω x (y + 1)
      = Ω (x + 1) (y + 1) * (Ω x y)⁻¹ * (b x y * a x (y + 1)) := by
  have h1 : Ω (x + 1) y * (Ω (x + 1) y)⁻¹ = 1 := Rat.mul_inv_cancel _ (hΩ (x + 1) y)
  have h2 : Ω x (y + 1) * (Ω x (y + 1))⁻¹ = 1 := Rat.mul_inv_cancel _ (hΩ x (y + 1))
  simp only [gaugeA, gaugeB]
  constructor <;> grind

/-- **The scale round a plaquette is what the cells' own choices cannot remove.** -/
theorem flat_gauge (a b Ω : Nat → Nat → Rat) (hΩ : ∀ x y, Ω x y ≠ 0) :
    Flat (gaugeA a Ω) (gaugeB b Ω) ↔ Flat a b := by
  have hk : ∀ x y, Ω (x + 1) (y + 1) * (Ω x y)⁻¹ ≠ 0 := by
    intro x y
    have h := Rat.mul_inv_cancel _ (hΩ x y)
    have := hΩ (x + 1) (y + 1)
    intro e
    have : Ω (x + 1) (y + 1) * (Ω x y)⁻¹ * Ω x y = Ω (x + 1) (y + 1) := by grind
    grind
  constructor
  · intro hf x y
    obtain ⟨e1, e2⟩ := plaq_gauge a b Ω hΩ x y
    have := hf x y; have := hk x y
    grind
  · intro hf x y
    obtain ⟨e1, e2⟩ := plaq_gauge a b Ω hΩ x y
    rw [e1, e2, hf x y]

/-- **The field of cones on the grid.** For invertible joins along the links, the plaquettes are flat
in scale exactly when the joins' scales are the ratios of one scale per cell. -/
theorem joins_integrable (gA gB : Nat → Nat → MC) (ha : ∀ x y, detM (gA x y) ≠ 0)
    (hb : ∀ x y, detM (gB x y) ≠ 0) :
    Flat (fun x y => scale (gA x y)) (fun x y => scale (gB x y)) ↔
      ∃ Ω, Potential (fun x y => scale (gA x y)) (fun x y => scale (gB x y)) Ω :=
  weyl_integrable _ _ (fun x y => Rat.ne_of_gt (scale_pos _ (ha x y)))
    (fun x y => Rat.ne_of_gt (scale_pos _ (hb x y)))

end ObeliskV6.Bridges.ConeField
