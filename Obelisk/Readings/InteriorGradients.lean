import Obelisk.Geometry
import Obelisk.Recovery

/-! **Carried into v6** from obelisk-v5 `Obelisk/InteriorGradients.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a density: a rational change keeps the exterior and the boundary data and flips an interior gradient, so the exterior cannot fix the sign of the gradient. -/

namespace Obelisk.InteriorGradient
/-- Horner evaluation and its formal radial derivative by the product rule. -/
def jet (r : Rat) : List Rat → Rat × Rat
  | [] => (0,0)
  | a::p => let (v,d) := jet r p; (a+r*v, v+r*d)

/-- Coefficients in increasing powers of r, with D=1−h held fixed. -/
def perturbation (h : Rat) : List Rat :=
  let D := 1-h
  [-h*D^6/4, 0, 3*h*D^4/2, 0, -9*h*D^2/4, 0, h]

def density (e r h : Rat) := if r < 1-h then 1+e*(jet r (perturbation h)).1 else 1

theorem interior_jet (r h : Rat) :
    let D := 1-h
    jet r (perturbation h) =
      (h*(D^2-r^2)^2*(r^2-D^2/4), 3*h*r*(D^2-r^2)*(D^2-2*r^2)) := by
  simp only [jet, perturbation, Rat.div_def, Prod.mk.injEq]; grind

/-- An antiderivative for rψ is −h r² (D²−r²)³/8. Both endpoints vanish
at every height; the omitted common angular and normalization factors cancel. -/
def slicePrimitive (h : Rat) : List Rat :=
  let D := 1-h
  [0,0,-h*D^6/8,0,3*h*D^4/8,0,-3*h*D^2/8,0,h/8]

theorem zero_slice_change (h r : Rat) :
    (jet r (slicePrimitive h)).2 = r*(jet r (perturbation h)).1 ∧
    (jet (1-h) (slicePrimitive h)).1 - (jet 0 (slicePrimitive h)).1 = 0 := by
  simp only [jet, slicePrimitive, perturbation, Rat.div_def]; grind

theorem exterior_and_base_agree (e r h : Rat) :
    (1-h ≤ r → density e r h = 1) ∧ density e r 0 = 1 := by
  simp only [density, interior_jet]; grind

theorem interface_jet_zero (h : Rat) : jet (1-h) (perturbation h) = (0,0) := by
  rw [interior_jet]; grind

/-- Along any meridional line through the surface, the interior perturbation
has an explicit factor of the squared increment. All first derivatives match
the constant exterior trace, including the height derivative. -/
theorem interface_directional_contact (h dr dh t : Rat) :
    (jet (1-h+t*dr) (perturbation (h+t*dh))).1 =
    t^2 * ((h+t*dh)*(dr+dh)^2*(2*(1-h)+t*(dr-dh))^2*
      ((1-h+t*dr)^2-(1-h-t*dh)^2/4)) := by
  rw [interior_jet]
  have fac : (1-(h+t*dh))^2-(1-h+t*dr)^2 =
      -t*(dh+dr)*(2*(1-h)+t*(dr-dh)) := by grind
  simp only [fac]; grind

theorem density_positive (e r h : Rat) (hr : 0 ≤ r) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (lo : -1 < e) (hi : e < 1) : 0 < density e r h := by
  unfold density
  split
  · rename_i inside
    rw [interior_jet]
    let D := 1-h
    have hD : 0 ≤ D := by dsimp [D]; grind
    have d1 : D ≤ 1 := by dsimp [D]; grind
    have rD : r ≤ D := by dsimp [D]; grind
    have r2 : 0 ≤ r^2 := by grind [Rat.mul_nonneg hr hr]
    have d2 : D^2 ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_left d1 hD; grind
    have r2d : r^2 ≤ D^2 := by
      have := Rat.mul_le_mul_of_nonneg_left rD hr
      have := Rat.mul_le_mul_of_nonneg_right rD hD
      grind
    let a := D^2-r^2
    have a0 : 0 ≤ a := by dsimp [a]; grind
    have a1 : a ≤ 1 := by dsimp [a]; grind
    have aa := Rat.mul_le_mul_of_nonneg_left a1 a0
    have aa0 := Rat.mul_nonneg a0 a0
    have w0 := Rat.mul_nonneg hh aa0
    have w1 := Rat.mul_le_mul_of_nonneg_right hh1 aa0
    let b := r^2-D^2/4
    have b0 : -1 ≤ b := by dsimp [b]; grind
    have b1 : b ≤ 1 := by dsimp [b]; grind
    have q0 := Rat.mul_le_mul_of_nonneg_left b0 w0
    have q1 := Rat.mul_le_mul_of_nonneg_left b1 w0
    have bound : -1 ≤ h*a^2*b ∧ h*a^2*b ≤ 1 := by grind
    change 0 < 1 + e*(h*a^2*b)
    by_cases pos : 0 ≤ e
    · have := Rat.mul_le_mul_of_nonneg_left bound.1 pos; grind
    · have := Lean.Grind.OrderedRing.mul_le_mul_of_nonpos_left bound.2 (show e ≤ 0 by grind); grind
  · grind

theorem opposite_gradients :
    let r : Rat := 1/5
    let h : Rat := 2/5
    r < 1-h ∧ (1/2 : Rat)*(jet r (perturbation h)).2 = 168/15625 ∧
      (-1/2 : Rat)*(jet r (perturbation h)).2 = -168/15625 := by
  decide +kernel

/-- A decoder receives the entire exterior density, including the lateral
surface. The two positive half-amplitude densities supply the same input
and require opposite answers at the interior witness. -/
theorem exterior_cannot_determine_gradient_sign :
    ¬ ∃ decode : ((p : {p : Pt Rat Unit // IsCell p}) → Rat) → Bool,
      ∀ e : Rat, -1 < e → e < 1 →
        (decode (fun p => density e p.val.r p.val.h) = true ↔
          0 < e * (jet (1/5) (perturbation (2/5))).2) := by
  rintro ⟨decode, correct⟩
  let amplitude (b : Bool) : Rat := if b then 1/2 else -1/2
  let trace (b : Bool) (p : {p : Pt Rat Unit // IsCell p}) :=
    density (amplitude b) p.val.r p.val.h
  have identifies (b : Bool) : decode (trace b) = b := by
    have sign := opposite_gradients
    dsimp only at sign
    cases b <;> simp only [trace, amplitude, Bool.false_eq_true, ↓reduceIte]
    · have h := correct (-1/2) (by decide +kernel) (by decide +kernel)
      grind
    · exact (correct (1/2) (by decide +kernel) (by decide +kernel)).2 (by grind)
  have constant := (recovery_iff_constant_on_fibres trace id).1
    ⟨fun y => decode y.val, identifies⟩
  have same : trace false = trace true := by
    funext p
    unfold trace
    rw [(exterior_and_base_agree _ _ _).1 p.property.1.2.2,
        (exterior_and_base_agree _ _ _).1 p.property.1.2.2]
  exact Bool.noConfusion (constant false true same)

end Obelisk.InteriorGradient
