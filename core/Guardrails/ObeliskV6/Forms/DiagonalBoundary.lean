import ObeliskV6.Forms.DiagonalBoundary

/-! # Guard entries for `ObeliskV6.Forms.DiagonalBoundary`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.DiagonalBoundary — `core/ObeliskV6/Forms/DiagonalBoundary.lean` -/

/--
info: 'ObeliskV6.Forms.DiagonalBoundary.sameDir_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalBoundary.sameDir_trans

/--
info: ObeliskV6.Forms.DiagonalBoundary.sameDir_trans {d e f : ObeliskV6.Forms.Diagonal.Dir}
  (h1 : ObeliskV6.Forms.Diagonal.SameDir d e) (h2 : ObeliskV6.Forms.Diagonal.SameDir e f) :
  ObeliskV6.Forms.Diagonal.SameDir d f
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalBoundary.sameDir_trans

/--
info: 'ObeliskV6.Forms.DiagonalBoundary.wedge_app_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalBoundary.wedge_app_app

/--
info: ObeliskV6.Forms.DiagonalBoundary.wedge_app_app (A : ObeliskV6.Forms.Traceless.Traceless) (p q : Rat × Rat) :
  (A.app p.fst p.snd).fst * (A.app q.fst q.snd).snd - (A.app p.fst p.snd).snd * (A.app q.fst q.snd).fst =
    -A.sq * (p.fst * q.snd - p.snd * q.fst)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalBoundary.wedge_app_app

/--
info: 'ObeliskV6.Forms.DiagonalBoundary.act_coords_of_nonport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalBoundary.act_coords_of_nonport

/--
info: ObeliskV6.Forms.DiagonalBoundary.act_coords_of_nonport (A : ObeliskV6.Forms.Traceless.Traceless)
  (d : ObeliskV6.Forms.Diagonal.Dir) (hd : A.fixPoly d.u d.w ≠ 0) :
  (ObeliskV6.Forms.Diagonal.act A d).u = (A.app d.u d.w).fst ∧
    (ObeliskV6.Forms.Diagonal.act A d).w = (A.app d.u d.w).snd
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalBoundary.act_coords_of_nonport

/--
info: 'ObeliskV6.Forms.DiagonalBoundary.boundary_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalBoundary.boundary_collapse

/--
info: ObeliskV6.Forms.DiagonalBoundary.boundary_collapse (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq = 0)
  (p q : ObeliskV6.Forms.Diagonal.Dir) (hp : A.fixPoly p.u p.w ≠ 0) (hq : A.fixPoly q.u q.w ≠ 0) :
  ObeliskV6.Forms.Diagonal.SameDir (ObeliskV6.Forms.Diagonal.act A p) (ObeliskV6.Forms.Diagonal.act A q)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalBoundary.boundary_collapse

/--
info: 'ObeliskV6.Forms.DiagonalBoundary.boundary_fixes_no_agent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalBoundary.boundary_fixes_no_agent

/--
info: ObeliskV6.Forms.DiagonalBoundary.boundary_fixes_no_agent (A : ObeliskV6.Forms.Traceless.Traceless)
  (hA : A ≠ ObeliskV6.Forms.Traceless.Traceless.zero) (h : A.sq = 0) (p q : ObeliskV6.Forms.Diagonal.Dir)
  (hpq : ¬ObeliskV6.Forms.Diagonal.SameDir p q) :
  ¬ObeliskV6.Forms.DiagonalPairs.SamePair (ObeliskV6.Forms.DiagonalPairs.pairAct A (p, q)) (p, q)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalBoundary.boundary_fixes_no_agent

/--
info: 'ObeliskV6.Forms.DiagonalBoundary.J_partner_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalBoundary.J_partner_unique

/--
info: ObeliskV6.Forms.DiagonalBoundary.J_partner_unique (p q : ObeliskV6.Forms.Diagonal.Dir)
  (h :
    ObeliskV6.Forms.DiagonalPairs.SamePair (ObeliskV6.Forms.DiagonalPairs.pairAct ObeliskV6.Forms.Diagonal.J (p, q))
      (p, q)) :
  ObeliskV6.Forms.Diagonal.SameDir q (ObeliskV6.Forms.Diagonal.act ObeliskV6.Forms.Diagonal.J p)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalBoundary.J_partner_unique

/--
info: 'ObeliskV6.Forms.DiagonalBoundary.J_partner_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalBoundary.J_partner_exists

/--
info: ObeliskV6.Forms.DiagonalBoundary.J_partner_exists (p : ObeliskV6.Forms.Diagonal.Dir) :
  ObeliskV6.Forms.DiagonalPairs.SamePair
    (ObeliskV6.Forms.DiagonalPairs.pairAct ObeliskV6.Forms.Diagonal.J
      (p, ObeliskV6.Forms.Diagonal.act ObeliskV6.Forms.Diagonal.J p))
    (p, ObeliskV6.Forms.Diagonal.act ObeliskV6.Forms.Diagonal.J p)
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalBoundary.J_partner_exists

/--
info: 'ObeliskV6.Forms.DiagonalBoundary.roles_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.DiagonalBoundary.roles_exchange

/--
info: ObeliskV6.Forms.DiagonalBoundary.roles_exchange (A : ObeliskV6.Forms.Traceless.Traceless)
  (hA : A ≠ ObeliskV6.Forms.Traceless.Traceless.zero) (h : A.sq = 0) :
  (ObeliskV6.Forms.Diagonal.EscapeT ObeliskV6.Forms.Diagonal.J ∧ ¬ObeliskV6.Forms.Diagonal.EscapeT A) ∧
    (∃ (p : ObeliskV6.Forms.DiagonalPairs.Pair),
        ¬ObeliskV6.Forms.Diagonal.SameDir p.fst p.snd ∧
          ObeliskV6.Forms.DiagonalPairs.SamePair (ObeliskV6.Forms.DiagonalPairs.pairAct ObeliskV6.Forms.Diagonal.J p)
            p) ∧
      ∀ (p : ObeliskV6.Forms.DiagonalPairs.Pair),
        ¬ObeliskV6.Forms.Diagonal.SameDir p.fst p.snd →
          ¬ObeliskV6.Forms.DiagonalPairs.SamePair (ObeliskV6.Forms.DiagonalPairs.pairAct A p) p
-/
#guard_msgs in
#check ObeliskV6.Forms.DiagonalBoundary.roles_exchange
