import ObeliskV6.Bridges.DualityOrientation

/-! # Guard entries for `ObeliskV6.Bridges.DualityOrientation`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.DualityOrientation — `core/ObeliskV6/Bridges/DualityOrientation.lean` -/

/--
info: 'ObeliskV6.Bridges.DualityOrientation.other_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.other_root

/--
info: ObeliskV6.Bridges.DualityOrientation.other_root {R : Type} [Lean.Grind.CommRing R] (a b c κ κ' binv : R)
  (hb : b * binv = 1) (h : b * κ * κ + 2 * a * κ - c = 0) (h' : b * κ' = -2 * a - b * κ) :
  b * κ' * κ' + 2 * a * κ' - c = 0 ∧ b * κ' + a = -(b * κ + a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.other_root

/--
info: 'ObeliskV6.Bridges.DualityOrientation.generator_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.generator_even

/--
info: ObeliskV6.Bridges.DualityOrientation.generator_even {R : Type} [Lean.Grind.CommRing R] (a b c κ : R) :
  b * κ * κ + 2 * a * κ - c = 0 ↔ -b * κ * κ + 2 * -a * κ - -c = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.generator_even

/--
info: def ObeliskV6.Bridges.DualityOrientation.negJ : Nat → Nat → Int :=
fun (r c : Nat) => -ObeliskV6.Bridges.DualityResponse.jMinus r c
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityOrientation.negJ

/--
info: 'ObeliskV6.Bridges.DualityOrientation.both_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.both_roots

/--
info: ObeliskV6.Bridges.DualityOrientation.both_roots :
  ObeliskV6.Bridges.DualityResponse.squaresToB ObeliskV6.Bridges.DualityResponse.jMinus (-1) = true ∧
    ObeliskV6.Bridges.DualityResponse.selfAdjoint ObeliskV6.Bridges.DualityResponse.jMinus = true ∧
      ObeliskV6.Bridges.DualityResponse.squaresToB ObeliskV6.Bridges.DualityOrientation.negJ (-1) = true ∧
        ObeliskV6.Bridges.DualityResponse.selfAdjoint ObeliskV6.Bridges.DualityOrientation.negJ = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.both_roots

/--
info: def ObeliskV6.Bridges.DualityOrientation.par : Nat → Nat → Int :=
fun (r c : Nat) => if r = c then if r < 3 then -1 else 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityOrientation.par

/--
info: def ObeliskV6.Bridges.DualityOrientation.mul6 : (Nat → Nat → Int) → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (M N : Nat → Nat → Int) (r c : Nat) =>
  List.foldl (fun (s : Int) (k : Nat) => s + M r k * N k c) 0 ObeliskV6.Bridges.DualityResponse.six
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityOrientation.mul6

/--
info: 'ObeliskV6.Bridges.DualityOrientation.parity_flips_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.parity_flips_star

/--
info: ObeliskV6.Bridges.DualityOrientation.parity_flips_star :
  (ObeliskV6.Bridges.DualityResponse.six.all fun (r : Nat) =>
      ObeliskV6.Bridges.DualityResponse.six.all fun (c : Nat) =>
        ObeliskV6.Bridges.DualityOrientation.mul6
            (ObeliskV6.Bridges.DualityOrientation.mul6 ObeliskV6.Bridges.DualityOrientation.par
              ObeliskV6.Bridges.DualityResponse.jMinus)
            ObeliskV6.Bridges.DualityOrientation.par r c ==
          ObeliskV6.Bridges.DualityOrientation.negJ r c) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.parity_flips_star

/--
info: def ObeliskV6.Bridges.DualityOrientation.Sinv : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 0, b := 1, c := -1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityOrientation.Sinv

/--
info: 'ObeliskV6.Bridges.DualityOrientation.S_sq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.S_sq

/--
info: ObeliskV6.Bridges.DualityOrientation.S_sq :
  ObeliskV6.Bridges.DualityResponse.mS.mul ObeliskV6.Bridges.DualityResponse.mS =
      ObeliskV6.Forms.HarmonicQuadruple.M2.one.neg ∧
    ObeliskV6.Bridges.DualityResponse.mS.mul ObeliskV6.Bridges.DualityOrientation.Sinv =
        ObeliskV6.Forms.HarmonicQuadruple.M2.one ∧
      ObeliskV6.Bridges.DualityOrientation.Sinv = ObeliskV6.Bridges.DualityResponse.mS.neg
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.S_sq

/--
info: 'ObeliskV6.Bridges.DualityOrientation.S_on_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.S_on_halves

/--
info: ObeliskV6.Bridges.DualityOrientation.S_on_halves (F : ObeliskV6.Bridges.LorentzCone.F2) :
  (ObeliskV6.Bridges.SpinorTwoForms.phiMinus fun (k : Nat) => -ObeliskV6.Bridges.LorentzCone.applyJ F k) =
      ObeliskV6.Forms.Hermitian.smulM ObeliskV6.Forms.Gauss.GQ.I (ObeliskV6.Bridges.SpinorTwoForms.phiMinus F) ∧
    (ObeliskV6.Bridges.SpinorTwoForms.phiPlus fun (k : Nat) => -ObeliskV6.Bridges.LorentzCone.applyJ F k) =
      ObeliskV6.Forms.Hermitian.smulM (-ObeliskV6.Forms.Gauss.GQ.I) (ObeliskV6.Bridges.SpinorTwoForms.phiPlus F)
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.S_on_halves

/--
info: 'ObeliskV6.Bridges.DualityOrientation.sq_pos' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.sq_pos

/--
info: ObeliskV6.Bridges.DualityOrientation.sq_pos (x : Int) (h : x ≠ 0) : 0 < x * x
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.sq_pos

/--
info: 'ObeliskV6.Bridges.DualityOrientation.sq_nonneg' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.sq_nonneg

/--
info: ObeliskV6.Bridges.DualityOrientation.sq_nonneg (x : Int) : 0 ≤ x * x
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.sq_nonneg

/--
info: def ObeliskV6.Bridges.DualityOrientation.adjI : ObeliskV6.Forms.HarmonicQuadruple.M2 Int →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
fun (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) => { a := g.d, b := -g.b, c := -g.c, d := g.a }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityOrientation.adjI

/--
info: 'ObeliskV6.Bridges.DualityOrientation.handedness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.handedness

/--
info: ObeliskV6.Bridges.DualityOrientation.handedness (a b c p q r s : Int) (hA : a * a + b * c = -1)
  (hg : p * s - q * r = 1) :
  0 <
    c *
      (({ a := p, b := q, c := r, d := s }.mul { a := a, b := b, c := c, d := -a }).mul
          (ObeliskV6.Bridges.DualityOrientation.adjI { a := p, b := q, c := r, d := s })).c
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.handedness

/--
info: 'ObeliskV6.Bridges.DualityOrientation.S_not_conj_Sinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.S_not_conj_Sinv

/--
info: ObeliskV6.Bridges.DualityOrientation.S_not_conj_Sinv (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Int)
  (hg : g.a * g.d - g.b * g.c = 1) :
  (g.mul ObeliskV6.Bridges.DualityResponse.mS).mul (ObeliskV6.Bridges.DualityOrientation.adjI g) ≠
    ObeliskV6.Bridges.DualityOrientation.Sinv
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.S_not_conj_Sinv

/--
info: def ObeliskV6.Bridges.DualityOrientation.mZ' : ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
{ a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityOrientation.mZ'

/--
info: 'ObeliskV6.Bridges.DualityOrientation.reversal' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.reversal

/--
info: ObeliskV6.Bridges.DualityOrientation.reversal :
  (ObeliskV6.Bridges.DualityOrientation.mZ'.mul ObeliskV6.Bridges.DualityResponse.mS).mul
        ObeliskV6.Bridges.DualityOrientation.mZ' =
      ObeliskV6.Bridges.DualityOrientation.Sinv ∧
    (ObeliskV6.Bridges.DualityOrientation.mZ'.mul ObeliskV6.Bridges.DualityResponse.mT).mul
          ObeliskV6.Bridges.DualityOrientation.mZ' =
        ObeliskV6.Bridges.ModularCover.Ti ∧
      ObeliskV6.Bridges.DualityOrientation.mZ'.a * ObeliskV6.Bridges.DualityOrientation.mZ'.d -
          ObeliskV6.Bridges.DualityOrientation.mZ'.b * ObeliskV6.Bridges.DualityOrientation.mZ'.c =
        -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.reversal

/--
info: def ObeliskV6.Bridges.DualityOrientation.cube : ObeliskV6.Forms.HarmonicQuadruple.M2 Int →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) => (M.mul M).mul M
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityOrientation.cube

/--
info: 'ObeliskV6.Bridges.DualityOrientation.modular_pairs' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.modular_pairs

/--
info: ObeliskV6.Bridges.DualityOrientation.modular_pairs :
  ObeliskV6.Bridges.DualityOrientation.cube
        (ObeliskV6.Bridges.DualityResponse.mS.mul ObeliskV6.Bridges.DualityResponse.mT) =
      ObeliskV6.Bridges.DualityResponse.mS.mul ObeliskV6.Bridges.DualityResponse.mS ∧
    ObeliskV6.Bridges.DualityOrientation.cube
          (ObeliskV6.Bridges.DualityOrientation.Sinv.mul ObeliskV6.Bridges.ModularCover.Ti) =
        ObeliskV6.Bridges.DualityOrientation.Sinv.mul ObeliskV6.Bridges.DualityOrientation.Sinv ∧
      ObeliskV6.Bridges.DualityOrientation.cube
            (ObeliskV6.Bridges.DualityOrientation.Sinv.mul ObeliskV6.Bridges.DualityResponse.mT) =
          ObeliskV6.Forms.HarmonicQuadruple.M2.one ∧
        ObeliskV6.Bridges.DualityOrientation.Sinv.mul ObeliskV6.Bridges.DualityOrientation.Sinv ≠
            ObeliskV6.Forms.HarmonicQuadruple.M2.one ∧
          ObeliskV6.Bridges.DualityOrientation.cube
                (ObeliskV6.Bridges.DualityResponse.mS.mul ObeliskV6.Bridges.ModularCover.Ti) =
              ObeliskV6.Forms.HarmonicQuadruple.M2.one ∧
            ObeliskV6.Bridges.DualityResponse.mS.mul ObeliskV6.Bridges.DualityResponse.mS ≠
              ObeliskV6.Forms.HarmonicQuadruple.M2.one
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.modular_pairs

/--
info: 'ObeliskV6.Bridges.DualityOrientation.q_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.q_mirror

/--
info: ObeliskV6.Bridges.DualityOrientation.q_mirror :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      -ObeliskV6.Bridges.OneFormSandwich.qf a % 2 == ObeliskV6.Bridges.OneFormSandwich.qf a) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.q_mirror

/--
info: 'ObeliskV6.Bridges.DualityOrientation.chi_mirror' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.chi_mirror

/--
info: ObeliskV6.Bridges.DualityOrientation.chi_mirror :
  (ObeliskV6.Cocycles.Z2xZ2.allG.all fun (a : ObeliskV6.Cocycles.Z2xZ2.G) =>
      ObeliskV6.Cocycles.Z2xZ2.allG.all fun (b : ObeliskV6.Cocycles.Z2xZ2.G) =>
        -ObeliskV6.Bridges.LadderSurface.chi a b % 2 == ObeliskV6.Bridges.LadderSurface.chi a b) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.chi_mirror

/--
info: 'ObeliskV6.Bridges.DualityOrientation.gauss_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.gauss_sum

/--
info: ObeliskV6.Bridges.DualityOrientation.gauss_sum :
  (↑(List.filter (fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Bridges.OneFormSandwich.qf a == 0)
              ObeliskV6.Cocycles.Z2xZ2.allG).length :
        Int) -
      (↑(List.filter (fun (a : ObeliskV6.Cocycles.Z2xZ2.G) => ObeliskV6.Bridges.OneFormSandwich.qf a == 1)
              ObeliskV6.Cocycles.Z2xZ2.allG).length :
        Int) =
    2
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.gauss_sum

/--
info: def ObeliskV6.Bridges.DualityOrientation.mod2 : ObeliskV6.Forms.HarmonicQuadruple.M2 Int →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Int :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) => { a := M.a % 2, b := M.b % 2, c := M.c % 2, d := M.d % 2 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.DualityOrientation.mod2

/--
info: 'ObeliskV6.Bridges.DualityOrientation.mod2_collapses' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.DualityOrientation.mod2_collapses

/--
info: ObeliskV6.Bridges.DualityOrientation.mod2_collapses :
  ObeliskV6.Bridges.DualityOrientation.mod2 ObeliskV6.Bridges.DualityResponse.mS =
      ObeliskV6.Bridges.DualityOrientation.mod2 ObeliskV6.Bridges.DualityOrientation.Sinv ∧
    ObeliskV6.Bridges.DualityOrientation.mod2 ObeliskV6.Bridges.DualityResponse.mT =
      ObeliskV6.Bridges.DualityOrientation.mod2 ObeliskV6.Bridges.ModularCover.Ti
-/
#guard_msgs in
#check ObeliskV6.Bridges.DualityOrientation.mod2_collapses
