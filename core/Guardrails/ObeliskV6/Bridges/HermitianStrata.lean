import ObeliskV6.Bridges.HermitianStrata

/-! # Guard entries for `ObeliskV6.Bridges.HermitianStrata`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.HermitianStrata — `core/ObeliskV6/Bridges/HermitianStrata.lean` -/

/--
info: def ObeliskV6.Bridges.HermitianStrata.dT : Rat → Rat :=
fun (h : Rat) => (1 - h) / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.HermitianStrata.dT

/--
info: def ObeliskV6.Bridges.HermitianStrata.detD : Rat → Rat → Rat → Rat → Rat :=
fun (x y z h : Rat) =>
  ObeliskV6.Bridges.HermitianStrata.dT h * ObeliskV6.Bridges.HermitianStrata.dT h - x / 2 * (x / 2) - y / 2 * (y / 2) -
    z / 2 * (z / 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.HermitianStrata.detD

/--
info: 'ObeliskV6.Bridges.HermitianStrata.detD_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianStrata.detD_eq

/--
info: ObeliskV6.Bridges.HermitianStrata.detD_eq {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) :
  4 * ObeliskV6.Bridges.HermitianStrata.detD x y z p.h = (1 - p.h) * (1 - p.h) - p.r * p.r
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianStrata.detD_eq

/--
info: 'ObeliskV6.Bridges.HermitianStrata.interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianStrata.interior_iff

/--
info: ObeliskV6.Bridges.HermitianStrata.interior_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) :
  Obelisk.InInterior p ↔
    0 ≤ p.h ∧ ObeliskV6.Bridges.LorentzCone.PosDef (ObeliskV6.Bridges.HermitianStrata.dT p.h) (x / 2) (y / 2) (z / 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianStrata.interior_iff

/--
info: def ObeliskV6.Bridges.HermitianStrata.IsZeroD : Rat → Rat → Rat → Rat → Prop :=
fun (x y z h : Rat) => ObeliskV6.Bridges.HermitianStrata.dT h = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.HermitianStrata.IsZeroD

/--
info: 'ObeliskV6.Bridges.HermitianStrata.interface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianStrata.interface_iff

/--
info: ObeliskV6.Bridges.HermitianStrata.interface_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) :
  Obelisk.OnLateralInterface p ↔
    0 ≤ p.h ∧
      p.h ≤ 1 ∧
        ObeliskV6.Bridges.HermitianStrata.detD x y z p.h = 0 ∧ ¬ObeliskV6.Bridges.HermitianStrata.IsZeroD x y z p.h
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianStrata.interface_iff

/--
info: 'ObeliskV6.Bridges.HermitianStrata.interface_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianStrata.interface_square

/--
info: ObeliskV6.Bridges.HermitianStrata.interface_square {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) (hi : Obelisk.OnLateralInterface p)
  (hp : ObeliskV6.Bridges.HermitianStrata.dT p.h + z / 2 ≠ 0) :
  ObeliskV6.Forms.Hermitian.herm (ObeliskV6.Bridges.HermitianStrata.dT p.h) (x / 2) (y / 2) (z / 2) =
    ObeliskV6.Forms.Hermitian.smulM
      (ObeliskV6.Forms.Hermitian.rq (1 / (ObeliskV6.Bridges.HermitianStrata.dT p.h + z / 2)))
      (ObeliskV6.Forms.Hermitian.outer (ObeliskV6.Forms.Hermitian.rq (ObeliskV6.Bridges.HermitianStrata.dT p.h + z / 2))
        { re := x / 2, im := y / 2 })
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianStrata.interface_square

/--
info: 'ObeliskV6.Bridges.HermitianStrata.exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianStrata.exterior_iff

/--
info: ObeliskV6.Bridges.HermitianStrata.exterior_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) :
  Obelisk.IsExteriorSite p ↔ 0 ≤ p.h ∧ p.h < 1 ∧ ObeliskV6.Bridges.HermitianStrata.detD x y z p.h ≤ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianStrata.exterior_iff

/--
info: 'ObeliskV6.Bridges.HermitianStrata.strict_exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.HermitianStrata.strict_exterior_iff

/--
info: ObeliskV6.Bridges.HermitianStrata.strict_exterior_iff {Θ : Type} (p : Obelisk.Pt Rat Θ) (x y z : Rat)
  (hv : ObeliskV6.Bridges.HermitianBoundary.Reads3 p x y z) (h1 : p.h ≤ 1) :
  1 - p.h < p.r ↔
    (∃ (a : Rat),
        ∃ (b : Rat),
          ∃ (c : Rat),
            ∃ (d : Rat),
              0 <
                ObeliskV6.Forms.Hermitian.hval (ObeliskV6.Bridges.HermitianStrata.dT p.h) (x / 2) (y / 2) (z / 2) a b c
                  d) ∧
      ∃ (a : Rat),
        ∃ (b : Rat),
          ∃ (c : Rat),
            ∃ (d : Rat),
              ObeliskV6.Forms.Hermitian.hval (ObeliskV6.Bridges.HermitianStrata.dT p.h) (x / 2) (y / 2) (z / 2) a b c
                  d <
                0
-/
#guard_msgs in
#check ObeliskV6.Bridges.HermitianStrata.strict_exterior_iff
