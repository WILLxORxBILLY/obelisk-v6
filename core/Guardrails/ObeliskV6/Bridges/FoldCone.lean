import ObeliskV6.Bridges.FoldCone

/-! # Guard entries for `ObeliskV6.Bridges.FoldCone`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.FoldCone — `core/ObeliskV6/Bridges/FoldCone.lean` -/

/--
info: structure ObeliskV6.Bridges.FoldCone.Sym2 (α : Type) : Type
number of parameters: 1
fields:
  ObeliskV6.Bridges.FoldCone.Sym2.a : α
  ObeliskV6.Bridges.FoldCone.Sym2.b : α
  ObeliskV6.Bridges.FoldCone.Sym2.c : α
  ObeliskV6.Bridges.FoldCone.Sym2.d : α
constructor:
  ObeliskV6.Bridges.FoldCone.Sym2.mk {α : Type} (a b c d : α) : ObeliskV6.Bridges.FoldCone.Sym2 α
-/
#guard_msgs in
#print ObeliskV6.Bridges.FoldCone.Sym2

/--
info: def ObeliskV6.Bridges.FoldCone.foldM : {α : Type} →
  [Lean.Grind.CommRing α] →
    Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → ObeliskV6.Bridges.FoldCone.Sym2 α :=
fun {α : Type} [Lean.Grind.CommRing α] (p q : Obelisk.ExteriorField.Port α) =>
  { a := 2 * p.u * q.u, b := p.u * q.v + p.v * q.u, c := p.v * q.u + p.u * q.v, d := 2 * p.v * q.v }
-/
#guard_msgs in
#print ObeliskV6.Bridges.FoldCone.foldM

/--
info: def ObeliskV6.Bridges.FoldCone.detS : {α : Type} → [Lean.Grind.CommRing α] → ObeliskV6.Bridges.FoldCone.Sym2 α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (S : ObeliskV6.Bridges.FoldCone.Sym2 α) => S.a * S.d - S.b * S.c
-/
#guard_msgs in
#print ObeliskV6.Bridges.FoldCone.detS

/--
info: 'ObeliskV6.Bridges.FoldCone.fold_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FoldCone.fold_det

/--
info: ObeliskV6.Bridges.FoldCone.fold_det {α : Type} [Lean.Grind.CommRing α] (p q : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.FoldCone.detS (ObeliskV6.Bridges.FoldCone.foldM p q) =
    -(Obelisk.ExteriorField.bracket p q * Obelisk.ExteriorField.bracket p q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FoldCone.fold_det

/--
info: 'ObeliskV6.Bridges.FoldCone.tensor_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FoldCone.tensor_split

/--
info: ObeliskV6.Bridges.FoldCone.tensor_split {α : Type} [Lean.Grind.CommRing α] (p q : Obelisk.ExteriorField.Port α) :
  2 * (p.u * q.u) = (ObeliskV6.Bridges.FoldCone.foldM p q).a ∧
    2 * (p.u * q.v) = (ObeliskV6.Bridges.FoldCone.foldM p q).b + Obelisk.ExteriorField.bracket p q ∧
      2 * (p.v * q.u) = (ObeliskV6.Bridges.FoldCone.foldM p q).c - Obelisk.ExteriorField.bracket p q ∧
        2 * (p.v * q.v) = (ObeliskV6.Bridges.FoldCone.foldM p q).d
-/
#guard_msgs in
#check ObeliskV6.Bridges.FoldCone.tensor_split

/--
info: 'ObeliskV6.Bridges.FoldCone.real_never_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FoldCone.real_never_interior

/--
info: ObeliskV6.Bridges.FoldCone.real_never_interior (E : Obelisk.ExteriorField.Excitation Rat) :
  ¬0 < Obelisk.ExteriorField.norm E
-/
#guard_msgs in
#check ObeliskV6.Bridges.FoldCone.real_never_interior

/--
info: def ObeliskV6.Bridges.FoldCone.conjPort : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ →
  Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ :=
fun (p : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ) => { u := p.u.conj, v := p.v.conj }
-/
#guard_msgs in
#print ObeliskV6.Bridges.FoldCone.conjPort

/--
info: def ObeliskV6.Bridges.FoldCone.conjPair : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ →
  Obelisk.ExteriorField.Excitation ObeliskV6.Forms.Gauss.GQ :=
fun (p : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ) => { p := p, q := ObeliskV6.Bridges.FoldCone.conjPort p }
-/
#guard_msgs in
#print ObeliskV6.Bridges.FoldCone.conjPair

/--
info: def ObeliskV6.Bridges.FoldCone.m : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ → Rat :=
fun (p : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ) => (p.u * p.v.conj).im
-/
#guard_msgs in
#print ObeliskV6.Bridges.FoldCone.m

/--
info: 'ObeliskV6.Bridges.FoldCone.conj_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FoldCone.conj_real

/--
info: ObeliskV6.Bridges.FoldCone.conj_real (p : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ) :
  (Obelisk.ExteriorField.a (ObeliskV6.Bridges.FoldCone.conjPair p)).im = 0 ∧
    (Obelisk.ExteriorField.h (ObeliskV6.Bridges.FoldCone.conjPair p)).im = 0 ∧
      (Obelisk.ExteriorField.c (ObeliskV6.Bridges.FoldCone.conjPair p)).im = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.FoldCone.conj_real

/--
info: 'ObeliskV6.Bridges.FoldCone.conj_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FoldCone.conj_norm

/--
info: ObeliskV6.Bridges.FoldCone.conj_norm (p : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ) :
  Obelisk.ExteriorField.norm (ObeliskV6.Bridges.FoldCone.conjPair p) =
    { re := 4 * ObeliskV6.Bridges.FoldCone.m p * ObeliskV6.Bridges.FoldCone.m p, im := 0 }
-/
#guard_msgs in
#check ObeliskV6.Bridges.FoldCone.conj_norm

/--
info: def ObeliskV6.Bridges.FoldCone.realE : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ → Rat × Rat × Rat :=
fun (p : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ) =>
  ((Obelisk.ExteriorField.a (ObeliskV6.Bridges.FoldCone.conjPair p)).re,
    (Obelisk.ExteriorField.h (ObeliskV6.Bridges.FoldCone.conjPair p)).re,
    (Obelisk.ExteriorField.c (ObeliskV6.Bridges.FoldCone.conjPair p)).re)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FoldCone.realE

/--
info: 'ObeliskV6.Bridges.FoldCone.real_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FoldCone.real_norm

/--
info: ObeliskV6.Bridges.FoldCone.real_norm (p : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ) :
  4 * (ObeliskV6.Bridges.FoldCone.realE p).fst * (ObeliskV6.Bridges.FoldCone.realE p).snd.snd -
      (ObeliskV6.Bridges.FoldCone.realE p).snd.fst * (ObeliskV6.Bridges.FoldCone.realE p).snd.fst =
    4 * ObeliskV6.Bridges.FoldCone.m p * ObeliskV6.Bridges.FoldCone.m p
-/
#guard_msgs in
#check ObeliskV6.Bridges.FoldCone.real_norm

/--
info: 'ObeliskV6.Bridges.FoldCone.sq_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FoldCone.sq_pos

/--
info: ObeliskV6.Bridges.FoldCone.sq_pos (x : Rat) (hx : x ≠ 0) : 0 < x * x
-/
#guard_msgs in
#check ObeliskV6.Bridges.FoldCone.sq_pos

/--
info: 'ObeliskV6.Bridges.FoldCone.conj_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FoldCone.conj_interior

/--
info: ObeliskV6.Bridges.FoldCone.conj_interior (p : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ)
  (hm : ObeliskV6.Bridges.FoldCone.m p ≠ 0) (w : Obelisk.ExteriorField.Port Rat)
  (hw : Obelisk.ExteriorField.IsDirection w) :
  (ObeliskV6.Bridges.FoldCone.realE p).fst * (w.u * w.u) + (ObeliskV6.Bridges.FoldCone.realE p).snd.fst * (w.u * w.v) +
      (ObeliskV6.Bridges.FoldCone.realE p).snd.snd * (w.v * w.v) ≠
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.FoldCone.conj_interior

/--
info: 'ObeliskV6.Bridges.FoldCone.conj_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FoldCone.conj_boundary

/--
info: ObeliskV6.Bridges.FoldCone.conj_boundary (p : Obelisk.ExteriorField.Port ObeliskV6.Forms.Gauss.GQ)
  (hm : ObeliskV6.Bridges.FoldCone.m p = 0) : Obelisk.ExteriorField.norm (ObeliskV6.Bridges.FoldCone.conjPair p) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.FoldCone.conj_boundary
