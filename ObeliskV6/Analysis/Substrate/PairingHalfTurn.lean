import ObeliskV6.Analysis.Substrate.PairingMirrors
import ObeliskV6.Analysis.Substrate.PrimitivesBridge
import Obelisk.Symmetry

/-!
# The Ising half-turn on the law, on the two channels and on the points of the primitives

Follows `PairingMirrors` and `PrimitivesBridge`. For the Ising line the product of the two
pairing mirrors is `pairRotation 0 1` (`pairRotation_ising`). Changing which endpoints pair is a
change of basis of the pairing space; the sandwich side treats that basis as a choice. This file
says what the product of the two mirrors is in three descriptions of the one boundary.

Proved
- On the law: `pairRotation_ising_eq_conj`, it is `x ↦ 2 τ(x) e − x`; and
  `mul_pairRotation_ising`, the product of an element with its image is `q(x) e`. So the image
  of an element with `q(x) ≠ 0` is `q(x)` times its inverse, and on the emergent boundary
  (`q = 0`) an element times its image is `0`.
- On the fusion channels: `pairRotation_ising_chanOne`, `pairRotation_ising_chanPsi`, it
  exchanges the projector onto the channel `1` with the projector onto the channel `ψ`;
  `pairRotation_ising_one`, `pairRotation_ising_eta`, it fixes the image of `1` and sends the
  image of `ψ` to its negative.
- On one meridian: `pairRotation_ising_meridian`, in the coordinates (depth below `A`,
  transverse) of any meridian plane it is `(x, y) ↦ (x, −y)`.
- On the points of `Obelisk/Primitives.lean`: `pairRotation_ising_relabel`, for any relabelling
  `g` of `θ` that sends each meridian direction to its opposite, it is `Obelisk.relabel g`
  (`Obelisk/Symmetry.lean`) seen through `meridianField`; `pairRotation_ising_circle`, on the
  circle of directions `θ ↦ (0, cos θ, sin θ)` that relabelling is `θ ↦ θ + π`.
- What it fixes: `pairRotation_ising_fixed_iff`, exactly the multiples of the unit `e`;
  `pairRotation_ising_fixed_meridianField`, among the points of the primitives exactly those with
  `r = 0`. `A` is the one of these that lies in neither field (`Obelisk.cone_outside_fields_eq_apex`).

Compared, not proved here: `(x, y) ↦ (x, −y)` is the formula of `Sym.act sy` in
`Obelisk/Readings/MeridianSymmetry.lean` (`act_sy`), whose subgroup `{e, sy}` is not normal in the
group of order 8 of the signed meridian. That file is a reading over `Int` and may not be
imported here, so no theorem names both.

*Reading (not proved):* the relabellings of `θ` are a symmetry of every predicate of the
primitives (`Obelisk/Symmetry.lean`), and the primitives give `θ` no structure. The recoupling of
the Ising line supplies one relabelling, the half-turn, and with it the two-element group that
goes once round the axis.
-/

namespace Obelisk.Substrate

open ObeliskV6.Fusion.Ising

noncomputable section

/-- On the law the product of the two Ising pairing mirrors is `x ↦ 2 τ(x) e − x`. -/
theorem pairRotation_ising_eq_conj (x : Spin3) :
    pairRotation 0 1 x = (2 * spin3Law.trace x) • spin3Law.e - x := by
  rw [pairRotation_ising]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [spin3Law]
  ring

/-- An element times its image is the norm times the unit. -/
theorem mul_pairRotation_ising (x : Spin3) :
    spin3Law.mul x (pairRotation 0 1 x) = spin3Law.norm x • spin3Law.e := by
  rw [pairRotation_ising]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [spin3Law]
  ring

/-- It sends the projector onto the channel `1` to the projector onto the channel `ψ`. -/
theorem pairRotation_ising_chanOne : pairRotation 0 1 chanOne = chanPsi := by
  rw [pairRotation_ising]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [chanOne, chanPsi]
  ring

/-- It sends the projector onto the channel `ψ` to the projector onto the channel `1`. -/
theorem pairRotation_ising_chanPsi : pairRotation 0 1 chanPsi = chanOne := by
  rw [pairRotation_ising]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [chanOne, chanPsi]
  ring

/-- It fixes the image of the unit line `1`. -/
theorem pairRotation_ising_one : pairRotation 0 1 (isingElt L.one) = isingElt L.one := by
  rw [pairRotation_ising]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [isingElt]

/-- It sends the image of `ψ` to its negative. -/
theorem pairRotation_ising_eta : pairRotation 0 1 (isingElt L.eta) = -isingElt L.eta := by
  rw [pairRotation_ising]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [isingElt]

/-- It fixes exactly the multiples of the unit: the axis through `A`. -/
theorem pairRotation_ising_fixed_iff (x : Spin3) :
    pairRotation 0 1 x = x ↔ x.2.1 = 0 ∧ x.2.2 = 0 := by
  rw [pairRotation_ising]
  constructor
  · intro h
    have h1 : -x.2.1 = x.2.1 := congrArg (fun y : Spin3 => y.2.1) h
    have h2 : -x.2.2 = x.2.2 := congrArg (fun y : Spin3 => y.2.2) h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [h1, h2]

variable {Θ : Type}

/-- In the coordinates (depth below `A`, transverse) of any meridian plane it is
`(x, y) ↦ (x, −y)`. -/
theorem pairRotation_ising_meridian (μ : MeridianDirections spin3Law Θ) (θ : Θ) (x y : ℝ) :
    pairRotation 0 1 (x • spin3Law.e + y • μ.dir θ) = x • spin3Law.e + (-y) • μ.dir θ := by
  have h0 : (μ.dir θ).1 = 0 := μ.trace_zero θ
  rw [pairRotation_ising]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [spin3Law, h0]

/-- On the points of the primitives it is the relabelling of `θ` that sends each meridian
direction to its opposite. -/
theorem pairRotation_ising_relabel (μ : MeridianDirections spin3Law Θ) (g : Θ → Θ)
    (hg : ∀ θ, μ.dir (g θ) = -μ.dir θ) (p : Obelisk.Pt ℝ Θ) :
    pairRotation 0 1 (meridianField spin3Law μ p) =
      meridianField spin3Law μ (Obelisk.relabel g p) := by
  unfold meridianField
  rw [pairRotation_ising_meridian]
  simp [Obelisk.relabel, hg]

/-- On the circle of directions `θ ↦ (0, cos θ, sin θ)` it is `θ ↦ θ + π`. -/
theorem pairRotation_ising_circle (p : Obelisk.Pt ℝ ℝ) :
    pairRotation 0 1 (meridianField spin3Law spin3CircleDir p) =
      meridianField spin3Law spin3CircleDir (Obelisk.relabel (fun θ => θ + Real.pi) p) := by
  refine pairRotation_ising_relabel spin3CircleDir _ (fun θ => ?_) p
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [spin3CircleDir, Real.cos_add_pi, Real.sin_add_pi]

/-- Among the points of the primitives it fixes exactly those on the axis, `r = 0`. -/
theorem pairRotation_ising_fixed_meridianField (μ : MeridianDirections spin3Law Θ)
    (p : Obelisk.Pt ℝ Θ) :
    pairRotation 0 1 (meridianField spin3Law μ p) = meridianField spin3Law μ p ↔ p.r = 0 := by
  have h0 : (μ.dir p.θ).1 = 0 := μ.trace_zero p.θ
  have hu : (μ.dir p.θ).2.1 ^ 2 + (μ.dir p.θ).2.2 ^ 2 = 1 := by
    have h := μ.unit_form p.θ
    rw [form_self] at h
    have h' : -((μ.dir p.θ).1 ^ 2 - ((μ.dir p.θ).2.1 ^ 2 + (μ.dir p.θ).2.2 ^ 2)) = 1 := h
    rw [h0] at h'
    linarith
  rw [pairRotation_ising_fixed_iff]
  constructor
  · rintro ⟨e1, e2⟩
    have e1' : p.r * (μ.dir p.θ).2.1 = 0 := by simpa [meridianField, spin3Law] using e1
    have e2' : p.r * (μ.dir p.θ).2.2 = 0 := by simpa [meridianField, spin3Law] using e2
    linear_combination (μ.dir p.θ).2.1 * e1' + (μ.dir p.θ).2.2 * e2' - p.r * hu
  · intro hr
    constructor <;> simp [meridianField, spin3Law, hr]

end

end Obelisk.Substrate
