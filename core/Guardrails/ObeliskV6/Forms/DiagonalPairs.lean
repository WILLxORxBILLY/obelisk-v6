import ObeliskV6.Forms.DiagonalPairs

/-! # Guard entries for `ObeliskV6.Forms.DiagonalPairs`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.DiagonalPairs — `core/ObeliskV6/Forms/DiagonalPairs.lean` -/

/--
info: 'ObeliskV6.Forms.DiagonalPairs.app_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.app_app

/--
info: ObeliskV6.Forms.DiagonalPairs.app_app (A : ObeliskV6.Forms.Traceless.Traceless) (u w : Rat) :
  A.app (A.app u w).fst (A.app u w).snd = (A.sq * u, A.sq * w)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.app_app

/--
info: 'ObeliskV6.Forms.DiagonalPairs.app_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.app_ne_zero

/--
info: ObeliskV6.Forms.DiagonalPairs.app_ne_zero (A : ObeliskV6.Forms.Traceless.Traceless) (hs : A.sq ≠ 0)
  (d : ObeliskV6.Forms.Diagonal.Dir) : A.app d.u d.w ≠ (0, 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.app_ne_zero

/--
info: 'ObeliskV6.Forms.DiagonalPairs.act_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.act_coords

/--
info: ObeliskV6.Forms.DiagonalPairs.act_coords (A : ObeliskV6.Forms.Traceless.Traceless) (hs : A.sq ≠ 0)
  (d : ObeliskV6.Forms.Diagonal.Dir) :
  (ObeliskV6.Forms.Diagonal.act A d).u = (A.app d.u d.w).fst ∧
    (ObeliskV6.Forms.Diagonal.act A d).w = (A.app d.u d.w).snd
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.act_coords

/--
info: 'ObeliskV6.Forms.DiagonalPairs.sameDir_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.sameDir_refl

/--
info: ObeliskV6.Forms.DiagonalPairs.sameDir_refl (d : ObeliskV6.Forms.Diagonal.Dir) : ObeliskV6.Forms.Diagonal.SameDir d d
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.sameDir_refl

/--
info: 'ObeliskV6.Forms.DiagonalPairs.sameDir_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.sameDir_symm

/--
info: ObeliskV6.Forms.DiagonalPairs.sameDir_symm {d e : ObeliskV6.Forms.Diagonal.Dir}
  (h : ObeliskV6.Forms.Diagonal.SameDir d e) : ObeliskV6.Forms.Diagonal.SameDir e d
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.sameDir_symm

/--
info: 'ObeliskV6.Forms.DiagonalPairs.act_act_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.act_act_same

/--
info: ObeliskV6.Forms.DiagonalPairs.act_act_same (A : ObeliskV6.Forms.Traceless.Traceless) (hs : A.sq ≠ 0)
  (d : ObeliskV6.Forms.Diagonal.Dir) :
  ObeliskV6.Forms.Diagonal.SameDir (ObeliskV6.Forms.Diagonal.act A (ObeliskV6.Forms.Diagonal.act A d)) d
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.act_act_same

/--
info: @[reducible] def ObeliskV6.Forms.DiagonalPairs.Pair : Type :=
ObeliskV6.Forms.Diagonal.Dir × ObeliskV6.Forms.Diagonal.Dir
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalPairs.Pair

/--
info: def ObeliskV6.Forms.DiagonalPairs.SamePair : ObeliskV6.Forms.DiagonalPairs.Pair →
  ObeliskV6.Forms.DiagonalPairs.Pair → Prop :=
fun (p q : ObeliskV6.Forms.DiagonalPairs.Pair) =>
  ObeliskV6.Forms.Diagonal.SameDir p.fst q.fst ∧ ObeliskV6.Forms.Diagonal.SameDir p.snd q.snd ∨
    ObeliskV6.Forms.Diagonal.SameDir p.fst q.snd ∧ ObeliskV6.Forms.Diagonal.SameDir p.snd q.fst
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalPairs.SamePair

/--
info: def ObeliskV6.Forms.DiagonalPairs.pairAct : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.DiagonalPairs.Pair → ObeliskV6.Forms.DiagonalPairs.Pair :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) (p : ObeliskV6.Forms.DiagonalPairs.Pair) =>
  (ObeliskV6.Forms.Diagonal.act A p.fst, ObeliskV6.Forms.Diagonal.act A p.snd)
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalPairs.pairAct

/--
info: 'ObeliskV6.Forms.DiagonalPairs.swap_pair_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.swap_pair_fixed

/--
info: ObeliskV6.Forms.DiagonalPairs.swap_pair_fixed (A : ObeliskV6.Forms.Traceless.Traceless) (hs : A.sq ≠ 0)
  (d : ObeliskV6.Forms.Diagonal.Dir) :
  ObeliskV6.Forms.DiagonalPairs.SamePair (ObeliskV6.Forms.DiagonalPairs.pairAct A (d, ObeliskV6.Forms.Diagonal.act A d))
    (d, ObeliskV6.Forms.Diagonal.act A d)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.swap_pair_fixed

/--
info: 'ObeliskV6.Forms.DiagonalPairs.swap_pair_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.swap_pair_distinct

/--
info: ObeliskV6.Forms.DiagonalPairs.swap_pair_distinct (A : ObeliskV6.Forms.Traceless.Traceless)
  (d : ObeliskV6.Forms.Diagonal.Dir) :
  ¬ObeliskV6.Forms.Diagonal.SameDir d (ObeliskV6.Forms.Diagonal.act A d) ↔ A.fixPoly d.u d.w ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.swap_pair_distinct

/--
info: 'ObeliskV6.Forms.DiagonalPairs.exists_non_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.exists_non_port

/--
info: ObeliskV6.Forms.DiagonalPairs.exists_non_port (A : ObeliskV6.Forms.Traceless.Traceless) (hs : A.sq ≠ 0) :
  ∃ (d : ObeliskV6.Forms.Diagonal.Dir), A.fixPoly d.u d.w ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.exists_non_port

/--
info: 'ObeliskV6.Forms.DiagonalPairs.exists_fixed_agent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.exists_fixed_agent

/--
info: ObeliskV6.Forms.DiagonalPairs.exists_fixed_agent (A : ObeliskV6.Forms.Traceless.Traceless) (hs : A.sq ≠ 0) :
  ∃ (p : ObeliskV6.Forms.DiagonalPairs.Pair),
    ¬ObeliskV6.Forms.Diagonal.SameDir p.fst p.snd ∧
      ObeliskV6.Forms.DiagonalPairs.SamePair (ObeliskV6.Forms.DiagonalPairs.pairAct A p) p
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.exists_fixed_agent

/--
info: 'ObeliskV6.Forms.DiagonalPairs.pair_not_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.pair_not_escape

/--
info: ObeliskV6.Forms.DiagonalPairs.pair_not_escape (A : ObeliskV6.Forms.Traceless.Traceless) (hs : A.sq ≠ 0) :
  ¬ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.DiagonalPairs.SamePair (ObeliskV6.Forms.DiagonalPairs.pairAct A)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.pair_not_escape

/--
info: 'ObeliskV6.Forms.DiagonalPairs.J_directions_not_agents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.J_directions_not_agents

/--
info: ObeliskV6.Forms.DiagonalPairs.J_directions_not_agents :
  ObeliskV6.Forms.Diagonal.EscapeT ObeliskV6.Forms.Diagonal.J ∧
    ¬ObeliskV6.Forms.Diagonal.Escape ObeliskV6.Forms.DiagonalPairs.SamePair
        (ObeliskV6.Forms.DiagonalPairs.pairAct ObeliskV6.Forms.Diagonal.J)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.J_directions_not_agents

/--
info: def ObeliskV6.Forms.DiagonalPairs.ofPorts : ObeliskV6.Forms.Diagonal.Dir →
  ObeliskV6.Forms.Diagonal.Dir → ObeliskV6.Forms.Traceless.Traceless :=
fun (p q : ObeliskV6.Forms.Diagonal.Dir) => { a := (p.w * q.u + p.u * q.w) / 2, b := -(p.u * q.u), c := p.w * q.w }
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalPairs.ofPorts

/--
info: 'ObeliskV6.Forms.DiagonalPairs.ofPorts_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.ofPorts_ports

/--
info: ObeliskV6.Forms.DiagonalPairs.ofPorts_ports (p q : ObeliskV6.Forms.Diagonal.Dir) :
  (ObeliskV6.Forms.DiagonalPairs.ofPorts p q).fixPoly p.u p.w = 0 ∧
    (ObeliskV6.Forms.DiagonalPairs.ofPorts p q).fixPoly q.u q.w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.ofPorts_ports

/--
info: 'ObeliskV6.Forms.DiagonalPairs.ofPorts_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.ofPorts_comm

/--
info: ObeliskV6.Forms.DiagonalPairs.ofPorts_comm (p q : ObeliskV6.Forms.Diagonal.Dir) :
  ObeliskV6.Forms.DiagonalPairs.ofPorts q p = ObeliskV6.Forms.DiagonalPairs.ofPorts p q
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.ofPorts_comm

/--
info: 'ObeliskV6.Forms.DiagonalPairs.wedge_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.wedge_app

/--
info: ObeliskV6.Forms.DiagonalPairs.wedge_app (A : ObeliskV6.Forms.Traceless.Traceless) (p q : ObeliskV6.Forms.Diagonal.Dir) :
  (A.app p.u p.w).fst * q.w - (A.app p.u p.w).snd * q.u = (ObeliskV6.Forms.DiagonalPairs.ofPorts p q).trMul A
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.wedge_app

/--
info: 'ObeliskV6.Forms.DiagonalPairs.swap_iff_trMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.swap_iff_trMul

/--
info: ObeliskV6.Forms.DiagonalPairs.swap_iff_trMul (A : ObeliskV6.Forms.Traceless.Traceless) (hs : A.sq ≠ 0)
  (p q : ObeliskV6.Forms.Diagonal.Dir) :
  ObeliskV6.Forms.Diagonal.SameDir (ObeliskV6.Forms.Diagonal.act A p) q ∧
      ObeliskV6.Forms.Diagonal.SameDir (ObeliskV6.Forms.Diagonal.act A q) p ↔
    (ObeliskV6.Forms.DiagonalPairs.ofPorts p q).trMul A = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.swap_iff_trMul

/--
info: 'ObeliskV6.Forms.DiagonalPairs.interior_fixes_agent_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.interior_fixes_agent_iff

/--
info: ObeliskV6.Forms.DiagonalPairs.interior_fixes_agent_iff (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq < 0)
  (p : ObeliskV6.Forms.DiagonalPairs.Pair) :
  ObeliskV6.Forms.DiagonalPairs.SamePair (ObeliskV6.Forms.DiagonalPairs.pairAct A p) p ↔
    (ObeliskV6.Forms.DiagonalPairs.ofPorts p.fst p.snd).trMul A = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.interior_fixes_agent_iff

/--
info: 'ObeliskV6.Forms.DiagonalPairs.J_fixes_agent_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.J_fixes_agent_iff

/--
info: ObeliskV6.Forms.DiagonalPairs.J_fixes_agent_iff (p : ObeliskV6.Forms.DiagonalPairs.Pair) :
  ObeliskV6.Forms.DiagonalPairs.SamePair (ObeliskV6.Forms.DiagonalPairs.pairAct ObeliskV6.Forms.Diagonal.J p) p ↔
    p.fst.u * p.snd.u + p.fst.w * p.snd.w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.J_fixes_agent_iff

/--
info: def ObeliskV6.Forms.DiagonalPairs.Zt : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 1, b := 0, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalPairs.Zt

/--
info: def ObeliskV6.Forms.DiagonalPairs.e0 : ObeliskV6.Forms.Diagonal.Dir :=
{ u := 1, w := 0, ne := ObeliskV6.Forms.DiagonalPairs.e0._proof_1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalPairs.e0

/--
info: def ObeliskV6.Forms.DiagonalPairs.e1 : ObeliskV6.Forms.Diagonal.Dir :=
{ u := 0, w := 1, ne := ObeliskV6.Forms.DiagonalPairs.e1._proof_1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.DiagonalPairs.e1

/--
info: 'ObeliskV6.Forms.DiagonalPairs.J_fixes_Z_agent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalPairs.J_fixes_Z_agent

/--
info: ObeliskV6.Forms.DiagonalPairs.J_fixes_Z_agent :
  ObeliskV6.Forms.DiagonalPairs.ofPorts ObeliskV6.Forms.DiagonalPairs.e0 ObeliskV6.Forms.DiagonalPairs.e1 =
      ObeliskV6.Forms.Traceless.Traceless.smul (1 / 2) ObeliskV6.Forms.DiagonalPairs.Zt ∧
    ObeliskV6.Forms.DiagonalPairs.Zt.trMul ObeliskV6.Forms.Diagonal.J = 0 ∧
      ObeliskV6.Forms.DiagonalPairs.SamePair
          (ObeliskV6.Forms.DiagonalPairs.pairAct ObeliskV6.Forms.Diagonal.J
            (ObeliskV6.Forms.DiagonalPairs.e0, ObeliskV6.Forms.DiagonalPairs.e1))
          (ObeliskV6.Forms.DiagonalPairs.e0, ObeliskV6.Forms.DiagonalPairs.e1) ∧
        ¬ObeliskV6.Forms.Diagonal.SameDir ObeliskV6.Forms.DiagonalPairs.e0 ObeliskV6.Forms.DiagonalPairs.e1
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalPairs.J_fixes_Z_agent
