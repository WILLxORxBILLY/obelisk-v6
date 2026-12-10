import Obelisk.Readings.InteriorGradients

/-! # Guard entries for `Obelisk.Readings.InteriorGradients`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/InteriorGradients.lean` -/

/--
info: def Obelisk.InteriorGradient.jet : Rat → List Rat → Rat × Rat :=
fun (r : Rat) (x : List Rat) => List.brecOn x (Obelisk.InteriorGradient.jet._f r)
-/
#guard_msgs in
#print Obelisk.InteriorGradient.jet

/--
info: def Obelisk.InteriorGradient.perturbation : Rat → List Rat :=
fun (h : Rat) =>
  have D := 1 - h;
  [-h * D ^ 6 / 4, 0, 3 * h * D ^ 4 / 2, 0, -9 * h * D ^ 2 / 4, 0, h]
-/
#guard_msgs in
#print Obelisk.InteriorGradient.perturbation

/--
info: def Obelisk.InteriorGradient.density : Rat → Rat → Rat → Rat :=
fun (e r h : Rat) =>
  if r < 1 - h then 1 + e * (Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.perturbation h)).fst else 1
-/
#guard_msgs in
#print Obelisk.InteriorGradient.density

/--
info: 'Obelisk.InteriorGradient.interior_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.interior_jet

/--
info: Obelisk.InteriorGradient.interior_jet (r h : Rat) :
  have D := 1 - h;
  Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.perturbation h) =
    (h * (D ^ 2 - r ^ 2) ^ 2 * (r ^ 2 - D ^ 2 / 4), 3 * h * r * (D ^ 2 - r ^ 2) * (D ^ 2 - 2 * r ^ 2))
-/
#guard_msgs in
#check Obelisk.InteriorGradient.interior_jet

/--
info: def Obelisk.InteriorGradient.slicePrimitive : Rat → List Rat :=
fun (h : Rat) =>
  have D := 1 - h;
  [0, 0, -h * D ^ 6 / 8, 0, 3 * h * D ^ 4 / 8, 0, -3 * h * D ^ 2 / 8, 0, h / 8]
-/
#guard_msgs in
#print Obelisk.InteriorGradient.slicePrimitive

/--
info: 'Obelisk.InteriorGradient.zero_slice_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.zero_slice_change

/--
info: Obelisk.InteriorGradient.zero_slice_change (h r : Rat) :
  (Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.slicePrimitive h)).snd =
      r * (Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.perturbation h)).fst ∧
    (Obelisk.InteriorGradient.jet (1 - h) (Obelisk.InteriorGradient.slicePrimitive h)).fst -
        (Obelisk.InteriorGradient.jet 0 (Obelisk.InteriorGradient.slicePrimitive h)).fst =
      0
-/
#guard_msgs in
#check Obelisk.InteriorGradient.zero_slice_change

/--
info: 'Obelisk.InteriorGradient.exterior_and_base_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.exterior_and_base_agree

/--
info: Obelisk.InteriorGradient.exterior_and_base_agree (e r h : Rat) :
  (1 - h ≤ r → Obelisk.InteriorGradient.density e r h = 1) ∧ Obelisk.InteriorGradient.density e r 0 = 1
-/
#guard_msgs in
#check Obelisk.InteriorGradient.exterior_and_base_agree

/--
info: 'Obelisk.InteriorGradient.interface_jet_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.interface_jet_zero

/--
info: Obelisk.InteriorGradient.interface_jet_zero (h : Rat) :
  Obelisk.InteriorGradient.jet (1 - h) (Obelisk.InteriorGradient.perturbation h) = (0, 0)
-/
#guard_msgs in
#check Obelisk.InteriorGradient.interface_jet_zero

/--
info: 'Obelisk.InteriorGradient.interface_directional_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.interface_directional_contact

/--
info: Obelisk.InteriorGradient.interface_directional_contact (h dr dh t : Rat) :
  (Obelisk.InteriorGradient.jet (1 - h + t * dr) (Obelisk.InteriorGradient.perturbation (h + t * dh))).fst =
    t ^ 2 *
      ((h + t * dh) * (dr + dh) ^ 2 * (2 * (1 - h) + t * (dr - dh)) ^ 2 *
        ((1 - h + t * dr) ^ 2 - (1 - h - t * dh) ^ 2 / 4))
-/
#guard_msgs in
#check Obelisk.InteriorGradient.interface_directional_contact

/--
info: 'Obelisk.InteriorGradient.density_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.density_positive

/--
info: Obelisk.InteriorGradient.density_positive (e r h : Rat) (hr : 0 ≤ r) (hh : 0 ≤ h) (hh1 : h ≤ 1) (lo : -1 < e)
  (hi : e < 1) : 0 < Obelisk.InteriorGradient.density e r h
-/
#guard_msgs in
#check Obelisk.InteriorGradient.density_positive

/--
info: 'Obelisk.InteriorGradient.opposite_gradients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.opposite_gradients

/--
info: Obelisk.InteriorGradient.opposite_gradients :
  have r := 1 / 5;
  have h := 2 / 5;
  r < 1 - h ∧
    1 / 2 * (Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.perturbation h)).snd = 168 / 15625 ∧
      -1 / 2 * (Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.perturbation h)).snd = -168 / 15625
-/
#guard_msgs in
#check Obelisk.InteriorGradient.opposite_gradients

/--
info: 'Obelisk.InteriorGradient.exterior_cannot_determine_gradient_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.exterior_cannot_determine_gradient_sign

/--
info: Obelisk.InteriorGradient.exterior_cannot_determine_gradient_sign :
  ¬∃ (decode : ({ p : Obelisk.Pt Rat Unit // Obelisk.IsCell p } → Rat) → Bool),
      ∀ (e : Rat),
        -1 < e →
          e < 1 →
            ((decode fun (p : { p : Obelisk.Pt Rat Unit // Obelisk.IsCell p }) =>
                  Obelisk.InteriorGradient.density e p.val.r p.val.h) =
                true ↔
              0 < e * (Obelisk.InteriorGradient.jet (1 / 5) (Obelisk.InteriorGradient.perturbation (2 / 5))).snd)
-/
#guard_msgs in
#check Obelisk.InteriorGradient.exterior_cannot_determine_gradient_sign
