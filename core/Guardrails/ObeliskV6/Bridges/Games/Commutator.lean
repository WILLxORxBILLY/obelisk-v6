import ObeliskV6.Bridges.Games.Commutator

/-! # Guard entries for `ObeliskV6.Bridges.Games.Commutator`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.Commutator — `ObeliskV6/Bridges/Games/Commutator.lean` -/

/--
info: def ObeliskV6.Bridges.Games.Commutator.add : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → ObeliskV6.Forms.Traceless.Traceless :=
fun (A B : ObeliskV6.Forms.Traceless.Traceless) => { a := A.a + B.a, b := A.b + B.b, c := A.c + B.c }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.add

/--
info: def ObeliskV6.Bridges.Games.Commutator.sqRate : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → Rat :=
fun (A V : ObeliskV6.Forms.Traceless.Traceless) => 2 * A.a * V.a + A.b * V.c + A.c * V.b
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.sqRate

/--
info: 'ObeliskV6.Bridges.Games.Commutator.sq_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.sq_rate

/--
info: ObeliskV6.Bridges.Games.Commutator.sq_rate (A B : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Bridges.Games.Commutator.sqRate A (A.comm B) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.sq_rate

/--
info: 'ObeliskV6.Bridges.Games.Commutator.trB_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.trB_rate

/--
info: ObeliskV6.Bridges.Games.Commutator.trB_rate (A B : ObeliskV6.Forms.Traceless.Traceless) : (A.comm B).trMul B = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.trB_rate

/--
info: def ObeliskV6.Bridges.Games.Commutator.fixRate : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → Rat → Rat → Rat → Rat → Rat :=
fun (A V : ObeliskV6.Forms.Traceless.Traceless) (u w du dw : Rat) =>
  V.c * (u * u) - 2 * V.a * (u * w) - V.b * (w * w) + (2 * A.c * u - 2 * A.a * w) * du +
    (-(2 * A.a * u) - 2 * A.b * w) * dw
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.fixRate

/--
info: 'ObeliskV6.Bridges.Games.Commutator.fix_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.fix_rate

/--
info: ObeliskV6.Bridges.Games.Commutator.fix_rate (A B : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  ObeliskV6.Bridges.Games.Commutator.fixRate A (A.comm B) u w (-(B.app u w).fst) (-(B.app u w).snd) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.fix_rate

/--
info: def ObeliskV6.Bridges.Games.Commutator.bracket : Rat × Rat → Rat × Rat → Rat :=
fun (p q : Rat × Rat) => p.fst * q.snd - p.snd * q.fst
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.bracket

/--
info: def ObeliskV6.Bridges.Games.Commutator.bracketRate : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat → Rat :=
fun (p q dp dq : Rat × Rat) =>
  ObeliskV6.Bridges.Games.Commutator.bracket dp q + ObeliskV6.Bridges.Games.Commutator.bracket p dq
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.bracketRate

/--
info: def ObeliskV6.Bridges.Games.Commutator.mv : ObeliskV6.Forms.Traceless.Traceless → Rat × Rat → Rat × Rat :=
fun (B : ObeliskV6.Forms.Traceless.Traceless) (p : Rat × Rat) => (-(B.app p.fst p.snd).fst, -(B.app p.fst p.snd).snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.mv

/--
info: 'ObeliskV6.Bridges.Games.Commutator.bracket_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.bracket_rate

/--
info: ObeliskV6.Bridges.Games.Commutator.bracket_rate (B : ObeliskV6.Forms.Traceless.Traceless) (p q : Rat × Rat) :
  ObeliskV6.Bridges.Games.Commutator.bracketRate p q (ObeliskV6.Bridges.Games.Commutator.mv B p)
      (ObeliskV6.Bridges.Games.Commutator.mv B q) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.bracket_rate

/--
info: 'ObeliskV6.Bridges.Games.Commutator.crossNum_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.crossNum_rate

/--
info: ObeliskV6.Bridges.Games.Commutator.crossNum_rate (B : ObeliskV6.Forms.Traceless.Traceless) (p q r s : Rat × Rat) :
  ObeliskV6.Bridges.Games.Commutator.bracketRate p r (ObeliskV6.Bridges.Games.Commutator.mv B p)
          (ObeliskV6.Bridges.Games.Commutator.mv B r) *
        ObeliskV6.Bridges.Games.Commutator.bracket q s +
      ObeliskV6.Bridges.Games.Commutator.bracket p r *
        ObeliskV6.Bridges.Games.Commutator.bracketRate q s (ObeliskV6.Bridges.Games.Commutator.mv B q)
          (ObeliskV6.Bridges.Games.Commutator.mv B s) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.crossNum_rate

/--
info: 'ObeliskV6.Bridges.Games.Commutator.crossNum_one_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.crossNum_one_rate

/--
info: ObeliskV6.Bridges.Games.Commutator.crossNum_one_rate (B : ObeliskV6.Forms.Traceless.Traceless) (p q r s : Rat × Rat) :
  ObeliskV6.Bridges.Games.Commutator.bracketRate p r (ObeliskV6.Bridges.Games.Commutator.mv B p) (0, 0) *
        ObeliskV6.Bridges.Games.Commutator.bracket q s +
      ObeliskV6.Bridges.Games.Commutator.bracket p r *
        ObeliskV6.Bridges.Games.Commutator.bracketRate q s (ObeliskV6.Bridges.Games.Commutator.mv B q) (0, 0) =
    ObeliskV6.Bridges.Games.Commutator.bracket (ObeliskV6.Bridges.Games.Commutator.mv B p) r *
        ObeliskV6.Bridges.Games.Commutator.bracket q s +
      ObeliskV6.Bridges.Games.Commutator.bracket p r *
        ObeliskV6.Bridges.Games.Commutator.bracket (ObeliskV6.Bridges.Games.Commutator.mv B q) s
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.crossNum_one_rate

/--
info: def ObeliskV6.Bridges.Games.Commutator.pointRate : ObeliskV6.Forms.Traceless.Traceless → Rat → Rat :=
fun (B : ObeliskV6.Forms.Traceless.Traceless) (s : Rat) =>
  (ObeliskV6.Bridges.Games.Commutator.mv B (s, 1 - s)).fst * (1 - s) -
    s * (ObeliskV6.Bridges.Games.Commutator.mv B (s, 1 - s)).snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.pointRate

/--
info: 'ObeliskV6.Bridges.Games.Commutator.point_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.point_rate

/--
info: ObeliskV6.Bridges.Games.Commutator.point_rate (B : ObeliskV6.Forms.Traceless.Traceless) (s : Rat) :
  ObeliskV6.Bridges.Games.Commutator.pointRate B s = B.fixPoly s (1 - s)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.point_rate

/--
info: def ObeliskV6.Bridges.Games.Commutator.repRate : Obelisk.Games.TwoPort → Rat → Rat :=
fun (G : Obelisk.Games.TwoPort) (s : Rat) => s * (1 - s) * (s * G.a + (1 - s) * G.b - s * G.c - (1 - s) * G.d)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.repRate

/--
info: 'ObeliskV6.Bridges.Games.Commutator.replicator_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.replicator_rate

/--
info: ObeliskV6.Bridges.Games.Commutator.replicator_rate (G : Obelisk.Games.TwoPort) (s : Rat) :
  ObeliskV6.Bridges.Games.Commutator.repRate G s = s * (1 - s) * (G.b - G.d + (G.a - G.b - G.c + G.d) * s)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.replicator_rate

/--
info: 'ObeliskV6.Bridges.Games.Commutator.commutator_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.commutator_iff

/--
info: ObeliskV6.Bridges.Games.Commutator.commutator_iff (G : Obelisk.Games.TwoPort) :
  (∃ (B : ObeliskV6.Forms.Traceless.Traceless),
      ∀ (s : Rat), ObeliskV6.Bridges.Games.Commutator.pointRate B s = ObeliskV6.Bridges.Games.Commutator.repRate G s) ↔
    G.a - G.b - G.c + G.d = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.commutator_iff

/--
info: 'ObeliskV6.Bridges.Games.Commutator.commutator_B_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.commutator_B_commutes

/--
info: ObeliskV6.Bridges.Games.Commutator.commutator_B_commutes (β : Rat) :
  { a := 1, b := 0, c := 0 }.comm { a := -(β / 2), b := 0, c := 0 } = ObeliskV6.Forms.Traceless.Traceless.zero
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.commutator_B_commutes

/--
info: 'ObeliskV6.Bridges.Games.Commutator.zeroSum_kappa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.zeroSum_kappa

/--
info: ObeliskV6.Bridges.Games.Commutator.zeroSum_kappa (b : Rat) :
  { a := 0, b := b, c := -b, d := 0 }.a - { a := 0, b := b, c := -b, d := 0 }.b -
        { a := 0, b := b, c := -b, d := 0 }.c +
      { a := 0, b := b, c := -b, d := 0 }.d =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.zeroSum_kappa

/--
info: def ObeliskV6.Bridges.Games.Commutator.mul : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (P Q : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => P.mul Q
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.mul

/--
info: def ObeliskV6.Bridges.Games.Commutator.Xm : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := 1, c := 1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.Xm

/--
info: def ObeliskV6.Bridges.Games.Commutator.Jm : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 0, b := 1, c := -1, d := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.Jm

/--
info: def ObeliskV6.Bridges.Games.Commutator.Zm : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := 0, c := 0, d := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.Zm

/--
info: def ObeliskV6.Bridges.Games.Commutator.Im : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
{ a := 1, b := 0, c := 0, d := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.Im

/--
info: def ObeliskV6.Bridges.Games.Commutator.tab : Obelisk.Games.TwoPort → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (G : Obelisk.Games.TwoPort) => { a := G.a, b := G.b, c := G.c, d := G.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Games.Commutator.tab

/--
info: 'ObeliskV6.Bridges.Games.Commutator.portSwap_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.portSwap_conj

/--
info: ObeliskV6.Bridges.Games.Commutator.portSwap_conj (G : Obelisk.Games.TwoPort) :
  ObeliskV6.Bridges.Games.Commutator.tab (Obelisk.Games.portSwap G) =
    ObeliskV6.Bridges.Games.Commutator.mul
      (ObeliskV6.Bridges.Games.Commutator.mul ObeliskV6.Bridges.Games.Commutator.Xm
        (ObeliskV6.Bridges.Games.Commutator.tab G))
      ObeliskV6.Bridges.Games.Commutator.Xm
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.portSwap_conj

/--
info: 'ObeliskV6.Bridges.Games.Commutator.portSwap_even_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.portSwap_even_iff

/--
info: ObeliskV6.Bridges.Games.Commutator.portSwap_even_iff (G : Obelisk.Games.TwoPort) :
  Obelisk.Games.portSwap G = G ↔
    ObeliskV6.Bridges.Games.Commutator.mul ObeliskV6.Bridges.Games.Commutator.Xm
        (ObeliskV6.Bridges.Games.Commutator.tab G) =
      ObeliskV6.Bridges.Games.Commutator.mul (ObeliskV6.Bridges.Games.Commutator.tab G)
        ObeliskV6.Bridges.Games.Commutator.Xm
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.portSwap_even_iff

/--
info: 'ObeliskV6.Bridges.Games.Commutator.portSwap_odd_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.portSwap_odd_iff

/--
info: ObeliskV6.Bridges.Games.Commutator.portSwap_odd_iff (G : Obelisk.Games.TwoPort) :
  ObeliskV6.Bridges.Games.Commutator.tab (Obelisk.Games.portSwap G) = (ObeliskV6.Bridges.Games.Commutator.tab G).neg ↔
    ObeliskV6.Bridges.Games.Commutator.mul ObeliskV6.Bridges.Games.Commutator.Xm
        (ObeliskV6.Bridges.Games.Commutator.tab G) =
      (ObeliskV6.Bridges.Games.Commutator.mul (ObeliskV6.Bridges.Games.Commutator.tab G)
          ObeliskV6.Bridges.Games.Commutator.Xm).neg
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.portSwap_odd_iff

/--
info: 'ObeliskV6.Bridges.Games.Commutator.zeroSum_iff_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.zeroSum_iff_J

/--
info: ObeliskV6.Bridges.Games.Commutator.zeroSum_iff_J (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  M.a + M.a = 0 ∧ M.b + M.c = 0 ∧ M.d + M.d = 0 ↔
    ObeliskV6.Bridges.Games.Commutator.mul ObeliskV6.Bridges.Games.Commutator.Jm M =
        ObeliskV6.Bridges.Games.Commutator.mul M ObeliskV6.Bridges.Games.Commutator.Jm ∧
      M.a + M.d = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.zeroSum_iff_J

/--
info: 'ObeliskV6.Bridges.Games.Commutator.commonInterest_iff_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.commonInterest_iff_J

/--
info: ObeliskV6.Bridges.Games.Commutator.commonInterest_iff_J (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  M.b = M.c ↔
    (ObeliskV6.Bridges.Games.Commutator.mul ObeliskV6.Bridges.Games.Commutator.Jm M).b +
          (ObeliskV6.Bridges.Games.Commutator.mul M ObeliskV6.Bridges.Games.Commutator.Jm).b =
        (M.a + M.d) * ObeliskV6.Bridges.Games.Commutator.Jm.b ∧
      (ObeliskV6.Bridges.Games.Commutator.mul ObeliskV6.Bridges.Games.Commutator.Jm M).c +
            (ObeliskV6.Bridges.Games.Commutator.mul M ObeliskV6.Bridges.Games.Commutator.Jm).c =
          (M.a + M.d) * ObeliskV6.Bridges.Games.Commutator.Jm.c ∧
        (ObeliskV6.Bridges.Games.Commutator.mul ObeliskV6.Bridges.Games.Commutator.Jm M).a +
              (ObeliskV6.Bridges.Games.Commutator.mul M ObeliskV6.Bridges.Games.Commutator.Jm).a =
            0 ∧
          (ObeliskV6.Bridges.Games.Commutator.mul ObeliskV6.Bridges.Games.Commutator.Jm M).d +
              (ObeliskV6.Bridges.Games.Commutator.mul M ObeliskV6.Bridges.Games.Commutator.Jm).d =
            0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.commonInterest_iff_J

/--
info: 'ObeliskV6.Bridges.Games.Commutator.four_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.four_parts

/--
info: ObeliskV6.Bridges.Games.Commutator.four_parts (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  M =
    { a := (M.a + M.d) / 2 + (M.a - M.d) / 2, b := (M.b - M.c) / 2 + (M.b + M.c) / 2,
      c := -((M.b - M.c) / 2) + (M.b + M.c) / 2, d := (M.a + M.d) / 2 - (M.a - M.d) / 2 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.four_parts

/--
info: 'ObeliskV6.Bridges.Games.Commutator.zeroSum_portSwap_odd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.zeroSum_portSwap_odd

/--
info: ObeliskV6.Bridges.Games.Commutator.zeroSum_portSwap_odd (b : Rat) :
  Obelisk.Games.portSwap { a := 0, b := b, c := -b, d := 0 } = { a := 0, b := -b, c := b, d := 0 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.zeroSum_portSwap_odd

/--
info: 'ObeliskV6.Bridges.Games.Commutator.Z_odd_common' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.Z_odd_common

/--
info: ObeliskV6.Bridges.Games.Commutator.Z_odd_common :
  Obelisk.Games.portSwap { a := 1, b := 0, c := 0, d := -1 } = { a := -1, b := 0, c := 0, d := 1 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.Z_odd_common

/--
info: 'ObeliskV6.Bridges.Games.Commutator.commutant_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.commutant_split

/--
info: ObeliskV6.Bridges.Games.Commutator.commutant_split (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.trMul A ≠ 0) :
  have k := A.trMul B / A.trMul A;
  A.comm (ObeliskV6.Forms.Traceless.Traceless.smul k A) = ObeliskV6.Forms.Traceless.Traceless.zero ∧
    A.trMul { a := B.a - k * A.a, b := B.b - k * A.b, c := B.c - k * A.c } = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.commutant_split

/--
info: 'ObeliskV6.Bridges.Games.Commutator.total_still' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.total_still

/--
info: ObeliskV6.Bridges.Games.Commutator.total_still (A B C : ObeliskV6.Forms.Traceless.Traceless) :
  ObeliskV6.Bridges.Games.Commutator.add
      (ObeliskV6.Bridges.Games.Commutator.add
        (A.comm (ObeliskV6.Bridges.Games.Commutator.add (ObeliskV6.Bridges.Games.Commutator.add A B) C))
        (B.comm (ObeliskV6.Bridges.Games.Commutator.add (ObeliskV6.Bridges.Games.Commutator.add A B) C)))
      (C.comm (ObeliskV6.Bridges.Games.Commutator.add (ObeliskV6.Bridges.Games.Commutator.add A B) C)) =
    ObeliskV6.Forms.Traceless.Traceless.zero
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.total_still

/--
info: 'ObeliskV6.Bridges.Games.Commutator.pair_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.pair_rate

/--
info: ObeliskV6.Bridges.Games.Commutator.pair_rate (A B S : ObeliskV6.Forms.Traceless.Traceless) :
  (A.comm S).trMul B + A.trMul (B.comm S) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.pair_rate

/--
info: 'ObeliskV6.Bridges.Games.Commutator.triple_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.Commutator.triple_rate

/--
info: ObeliskV6.Bridges.Games.Commutator.triple_rate (A B C S : ObeliskV6.Forms.Traceless.Traceless) :
  (A.comm S).trMul (B.comm C) + A.trMul ((B.comm S).comm C) + A.trMul (B.comm (C.comm S)) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.Commutator.triple_rate
