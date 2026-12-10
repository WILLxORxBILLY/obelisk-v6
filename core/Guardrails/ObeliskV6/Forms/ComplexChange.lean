import ObeliskV6.Forms.ComplexChange

/-! # Guard entries for `ObeliskV6.Forms.ComplexChange`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.ComplexChange — `core/ObeliskV6/Forms/ComplexChange.lean` -/

/--
info: structure ObeliskV6.Forms.ComplexChange.CT : Type
number of parameters: 0
fields:
  ObeliskV6.Forms.ComplexChange.CT.a : ObeliskV6.Forms.Gauss.GQ
  ObeliskV6.Forms.ComplexChange.CT.b : ObeliskV6.Forms.Gauss.GQ
  ObeliskV6.Forms.ComplexChange.CT.c : ObeliskV6.Forms.Gauss.GQ
constructor:
  ObeliskV6.Forms.ComplexChange.CT.mk (a b c : ObeliskV6.Forms.Gauss.GQ) : ObeliskV6.Forms.ComplexChange.CT
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.CT

/--
info: def ObeliskV6.Forms.ComplexChange.CT.sq : ObeliskV6.Forms.ComplexChange.CT → ObeliskV6.Forms.Gauss.GQ :=
fun (A : ObeliskV6.Forms.ComplexChange.CT) => A.a * A.a + A.b * A.c
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.CT.sq

/--
info: def ObeliskV6.Forms.ComplexChange.CT.fixPoly : ObeliskV6.Forms.ComplexChange.CT →
  ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ :=
fun (A : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ) =>
  A.c * (u * u) - 2 * A.a * (u * w) - A.b * (w * w)
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.CT.fixPoly

/--
info: def ObeliskV6.Forms.ComplexChange.CT.app : ObeliskV6.Forms.ComplexChange.CT →
  ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
fun (A : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ) => (A.a * u + A.b * w, A.c * u - A.a * w)
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.CT.app

/--
info: def ObeliskV6.Forms.ComplexChange.CT.comm : ObeliskV6.Forms.ComplexChange.CT →
  ObeliskV6.Forms.ComplexChange.CT → ObeliskV6.Forms.ComplexChange.CT :=
fun (A B : ObeliskV6.Forms.ComplexChange.CT) =>
  { a := A.b * B.c - A.c * B.b, b := 2 * (A.a * B.b - A.b * B.a), c := 2 * (A.c * B.a - A.a * B.c) }
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.CT.comm

/--
info: def ObeliskV6.Forms.ComplexChange.CT.trMul : ObeliskV6.Forms.ComplexChange.CT →
  ObeliskV6.Forms.ComplexChange.CT → ObeliskV6.Forms.Gauss.GQ :=
fun (A B : ObeliskV6.Forms.ComplexChange.CT) => 2 * A.a * B.a + A.b * B.c + A.c * B.b
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.CT.trMul

/--
info: def ObeliskV6.Forms.ComplexChange.CT.zero : ObeliskV6.Forms.ComplexChange.CT :=
{ a := 0, b := 0, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.CT.zero

/--
info: def ObeliskV6.Forms.ComplexChange.CT.conjCT : ObeliskV6.Forms.ComplexChange.CT → ObeliskV6.Forms.ComplexChange.CT :=
fun (A : ObeliskV6.Forms.ComplexChange.CT) => { a := A.a.conj, b := A.b.conj, c := A.c.conj }
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.CT.conjCT

/--
info: def ObeliskV6.Forms.ComplexChange.Same : ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ → Prop :=
fun (u w u' w' : ObeliskV6.Forms.Gauss.GQ) => u * w' - w * u' = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.Same

/--
info: def ObeliskV6.Forms.ComplexChange.Port : ObeliskV6.Forms.ComplexChange.CT →
  ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ → Prop :=
fun (A : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ) => (u ≠ 0 ∨ w ≠ 0) ∧ A.fixPoly u w = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.Port

/--
info: 'ObeliskV6.Forms.ComplexChange.fixPoly_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.fixPoly_wedge

/--
info: ObeliskV6.Forms.ComplexChange.fixPoly_wedge (A : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ) :
  A.fixPoly u w = u * (A.app u w).snd - w * (A.app u w).fst
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.fixPoly_wedge

/--
info: 'ObeliskV6.Forms.ComplexChange.same_app_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.same_app_iff

/--
info: ObeliskV6.Forms.ComplexChange.same_app_iff (A : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ) :
  ObeliskV6.Forms.ComplexChange.Same u w (A.app u w).fst (A.app u w).snd ↔ A.fixPoly u w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.same_app_iff

/--
info: 'ObeliskV6.Forms.ComplexChange.app_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.app_smul

/--
info: ObeliskV6.Forms.ComplexChange.app_smul (A : ObeliskV6.Forms.ComplexChange.CT) (l u w : ObeliskV6.Forms.Gauss.GQ) :
  A.app (l * u) (l * w) = (l * (A.app u w).fst, l * (A.app u w).snd)
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.app_smul

/--
info: 'ObeliskV6.Forms.ComplexChange.eigen_of_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.eigen_of_port

/--
info: ObeliskV6.Forms.ComplexChange.eigen_of_port (A : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ)
  (h : ObeliskV6.Forms.ComplexChange.Port A u w) : ∃ (l : ObeliskV6.Forms.Gauss.GQ), A.app u w = (l * u, l * w)
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.eigen_of_port

/--
info: 'ObeliskV6.Forms.ComplexChange.port_of_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.port_of_eigen

/--
info: ObeliskV6.Forms.ComplexChange.port_of_eigen (A : ObeliskV6.Forms.ComplexChange.CT) (u w l : ObeliskV6.Forms.Gauss.GQ)
  (hv : u ≠ 0 ∨ w ≠ 0) (h : A.app u w = (l * u, l * w)) : ObeliskV6.Forms.ComplexChange.Port A u w
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.port_of_eigen

/--
info: 'ObeliskV6.Forms.ComplexChange.eigen_vecs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.eigen_vecs

/--
info: ObeliskV6.Forms.ComplexChange.eigen_vecs (A : ObeliskV6.Forms.ComplexChange.CT) (σ : ObeliskV6.Forms.Gauss.GQ)
  (hσ : σ * σ = A.sq) : A.app A.b (σ - A.a) = (σ * A.b, σ * (σ - A.a)) ∧ A.app (σ + A.a) A.c = (σ * (σ + A.a), σ * A.c)
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.eigen_vecs

/--
info: 'ObeliskV6.Forms.ComplexChange.port_eigen_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.port_eigen_sq

/--
info: ObeliskV6.Forms.ComplexChange.port_eigen_sq (A : ObeliskV6.Forms.ComplexChange.CT) (u w l : ObeliskV6.Forms.Gauss.GQ)
  (hv : u ≠ 0 ∨ w ≠ 0) (h : A.app u w = (l * u, l * w)) : l * l = A.sq
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.port_eigen_sq

/--
info: 'ObeliskV6.Forms.ComplexChange.same_eigen_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.same_eigen_zero

/--
info: ObeliskV6.Forms.ComplexChange.same_eigen_zero (A : ObeliskV6.Forms.ComplexChange.CT)
  (l u w u' w' : ObeliskV6.Forms.Gauss.GQ) (h1 : A.app u w = (l * u, l * w)) (h2 : A.app u' w' = (l * u', l * w'))
  (hd : ¬ObeliskV6.Forms.ComplexChange.Same u w u' w') : A = ObeliskV6.Forms.ComplexChange.CT.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.same_eigen_zero

/--
info: 'ObeliskV6.Forms.ComplexChange.ne_zero_of_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.ne_zero_of_sq

/--
info: ObeliskV6.Forms.ComplexChange.ne_zero_of_sq (A : ObeliskV6.Forms.ComplexChange.CT) (h : A.sq ≠ 0) :
  A ≠ ObeliskV6.Forms.ComplexChange.CT.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.ne_zero_of_sq

/--
info: 'ObeliskV6.Forms.ComplexChange.same_eigen_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.same_eigen_same

/--
info: ObeliskV6.Forms.ComplexChange.same_eigen_same (A : ObeliskV6.Forms.ComplexChange.CT) (hs : A.sq ≠ 0)
  (l u w u' w' : ObeliskV6.Forms.Gauss.GQ) (h1 : A.app u w = (l * u, l * w)) (h2 : A.app u' w' = (l * u', l * w')) :
  ObeliskV6.Forms.ComplexChange.Same u w u' w'
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.same_eigen_same

/--
info: 'ObeliskV6.Forms.ComplexChange.two_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.two_ports

/--
info: ObeliskV6.Forms.ComplexChange.two_ports (A : ObeliskV6.Forms.ComplexChange.CT) (hs : A.sq ≠ 0)
  (σ : ObeliskV6.Forms.Gauss.GQ) (hσ : σ * σ = A.sq) (u w : ObeliskV6.Forms.Gauss.GQ)
  (hp : ObeliskV6.Forms.ComplexChange.Port A u w) :
  ∃ (l : ObeliskV6.Forms.Gauss.GQ), (l = σ ∨ l = -σ) ∧ A.app u w = (l * u, l * w)
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.two_ports

/--
info: 'ObeliskV6.Forms.ComplexChange.two_ports_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.two_ports_distinct

/--
info: ObeliskV6.Forms.ComplexChange.two_ports_distinct (A : ObeliskV6.Forms.ComplexChange.CT) (σ : ObeliskV6.Forms.Gauss.GQ)
  (hσ0 : σ ≠ 0) (u w u' w' : ObeliskV6.Forms.Gauss.GQ) (hv : u ≠ 0 ∨ w ≠ 0) (h1 : A.app u w = (σ * u, σ * w))
  (h2 : A.app u' w' = (-σ * u', -σ * w')) (hv' : u' ≠ 0 ∨ w' ≠ 0) : ¬ObeliskV6.Forms.ComplexChange.Same u w u' w'
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.two_ports_distinct

/--
info: 'ObeliskV6.Forms.ComplexChange.one_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.one_port

/--
info: ObeliskV6.Forms.ComplexChange.one_port (A : ObeliskV6.Forms.ComplexChange.CT)
  (hA : A ≠ ObeliskV6.Forms.ComplexChange.CT.zero) (hs : A.sq = 0) (u w u' w' : ObeliskV6.Forms.Gauss.GQ)
  (h1 : ObeliskV6.Forms.ComplexChange.Port A u w) (h2 : ObeliskV6.Forms.ComplexChange.Port A u' w') :
  ObeliskV6.Forms.ComplexChange.Same u w u' w'
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.one_port

/--
info: 'ObeliskV6.Forms.ComplexChange.zero_all_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.zero_all_ports

/--
info: ObeliskV6.Forms.ComplexChange.zero_all_ports (u w : ObeliskV6.Forms.Gauss.GQ) :
  ObeliskV6.Forms.ComplexChange.CT.zero.fixPoly u w = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.zero_all_ports

/--
info: 'ObeliskV6.Forms.ComplexChange.conj_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.conj_port

/--
info: ObeliskV6.Forms.ComplexChange.conj_port (A : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ)
  (h : A.fixPoly u w = 0) : A.conjCT.fixPoly u.conj w.conj = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.conj_port

/--
info: def ObeliskV6.Forms.ComplexChange.rq : Rat → ObeliskV6.Forms.Gauss.GQ :=
fun (q : Rat) => { re := q, im := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.rq

/--
info: def ObeliskV6.Forms.ComplexChange.ofReal : ObeliskV6.Forms.Traceless.Traceless → ObeliskV6.Forms.ComplexChange.CT :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) =>
  { a := ObeliskV6.Forms.ComplexChange.rq A.a, b := ObeliskV6.Forms.ComplexChange.rq A.b,
    c := ObeliskV6.Forms.ComplexChange.rq A.c }
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.ofReal

/--
info: 'ObeliskV6.Forms.ComplexChange.conj_ofReal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.conj_ofReal

/--
info: ObeliskV6.Forms.ComplexChange.conj_ofReal (A : ObeliskV6.Forms.Traceless.Traceless) :
  (ObeliskV6.Forms.ComplexChange.ofReal A).conjCT = ObeliskV6.Forms.ComplexChange.ofReal A
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.conj_ofReal

/--
info: 'ObeliskV6.Forms.ComplexChange.sq_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.sq_ofReal

/--
info: ObeliskV6.Forms.ComplexChange.sq_ofReal (A : ObeliskV6.Forms.Traceless.Traceless) :
  (ObeliskV6.Forms.ComplexChange.ofReal A).sq = ObeliskV6.Forms.ComplexChange.rq A.sq
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.sq_ofReal

/--
info: 'ObeliskV6.Forms.ComplexChange.real_exterior_ports_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.real_exterior_ports_real

/--
info: ObeliskV6.Forms.ComplexChange.real_exterior_ports_real (A : ObeliskV6.Forms.Traceless.Traceless) (σ : Rat)
  (hσ : σ * σ = A.sq) :
  (ObeliskV6.Forms.ComplexChange.ofReal A).app (ObeliskV6.Forms.ComplexChange.rq A.b)
        (ObeliskV6.Forms.ComplexChange.rq σ - ObeliskV6.Forms.ComplexChange.rq A.a) =
      (ObeliskV6.Forms.ComplexChange.rq σ * ObeliskV6.Forms.ComplexChange.rq A.b,
        ObeliskV6.Forms.ComplexChange.rq σ *
          (ObeliskV6.Forms.ComplexChange.rq σ - ObeliskV6.Forms.ComplexChange.rq A.a)) ∧
    (ObeliskV6.Forms.ComplexChange.rq A.b).conj = ObeliskV6.Forms.ComplexChange.rq A.b ∧
      (ObeliskV6.Forms.ComplexChange.rq σ - ObeliskV6.Forms.ComplexChange.rq A.a).conj =
        ObeliskV6.Forms.ComplexChange.rq σ - ObeliskV6.Forms.ComplexChange.rq A.a
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.real_exterior_ports_real

/--
info: 'ObeliskV6.Forms.ComplexChange.fixPoly_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.fixPoly_scale

/--
info: ObeliskV6.Forms.ComplexChange.fixPoly_scale (A : ObeliskV6.Forms.ComplexChange.CT) (k u w : ObeliskV6.Forms.Gauss.GQ) :
  A.fixPoly (k * u) (k * w) = k * k * A.fixPoly u w
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.fixPoly_scale

/--
info: 'ObeliskV6.Forms.ComplexChange.fixPoly_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.fixPoly_real

/--
info: ObeliskV6.Forms.ComplexChange.fixPoly_real (A : ObeliskV6.Forms.Traceless.Traceless) (x y : ObeliskV6.Forms.Gauss.GQ)
  (hx : x.im = 0) (hy : y.im = 0) : ((ObeliskV6.Forms.ComplexChange.ofReal A).fixPoly x y).re = A.fixPoly x.re y.re
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.fixPoly_real

/--
info: 'ObeliskV6.Forms.ComplexChange.real_root_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.real_root_zero

/--
info: ObeliskV6.Forms.ComplexChange.real_root_zero (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq < 0)
  (x y : ObeliskV6.Forms.Gauss.GQ) (hx : x.im = 0) (hy : y.im = 0)
  (hf : (ObeliskV6.Forms.ComplexChange.ofReal A).fixPoly x y = 0) : x = 0 ∧ y = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.real_root_zero

/--
info: 'ObeliskV6.Forms.ComplexChange.real_interior_ports_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.real_interior_ports_swap

/--
info: ObeliskV6.Forms.ComplexChange.real_interior_ports_swap (A : ObeliskV6.Forms.Traceless.Traceless) (h : A.sq < 0)
  (u w : ObeliskV6.Forms.Gauss.GQ)
  (hp : ObeliskV6.Forms.ComplexChange.Port (ObeliskV6.Forms.ComplexChange.ofReal A) u w) :
  ObeliskV6.Forms.ComplexChange.Port (ObeliskV6.Forms.ComplexChange.ofReal A) u.conj w.conj ∧
    ¬ObeliskV6.Forms.ComplexChange.Same u w u.conj w.conj
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.real_interior_ports_swap

/--
info: def ObeliskV6.Forms.ComplexChange.J : ObeliskV6.Forms.ComplexChange.CT :=
{ a := 0, b := -1, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.J

/--
info: 'ObeliskV6.Forms.ComplexChange.J_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.J_ports

/--
info: ObeliskV6.Forms.ComplexChange.J_ports :
  ObeliskV6.Forms.ComplexChange.Port ObeliskV6.Forms.ComplexChange.J 1 ObeliskV6.Forms.Gauss.GQ.I ∧
    ObeliskV6.Forms.ComplexChange.Port ObeliskV6.Forms.ComplexChange.J 1 (-ObeliskV6.Forms.Gauss.GQ.I) ∧
      ¬ObeliskV6.Forms.ComplexChange.Same 1 ObeliskV6.Forms.Gauss.GQ.I 1 (-ObeliskV6.Forms.Gauss.GQ.I) ∧
        ObeliskV6.Forms.Gauss.GQ.I.conj = -ObeliskV6.Forms.Gauss.GQ.I
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.J_ports

/--
info: def ObeliskV6.Forms.ComplexChange.Y : ObeliskV6.Forms.ComplexChange.CT :=
{ a := 0, b := -ObeliskV6.Forms.Gauss.GQ.I, c := ObeliskV6.Forms.Gauss.GQ.I }
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.Y

/--
info: def ObeliskV6.Forms.ComplexChange.Zc : ObeliskV6.Forms.ComplexChange.CT :=
{ a := 1, b := 0, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.Zc

/--
info: def ObeliskV6.Forms.ComplexChange.Xc : ObeliskV6.Forms.ComplexChange.CT :=
{ a := 0, b := 1, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.Xc

/--
info: def ObeliskV6.Forms.ComplexChange.br : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ :=
fun (P Q : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ) => P.fst * Q.snd - P.snd * Q.fst
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.br

/--
info: def ObeliskV6.Forms.ComplexChange.crossC : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ →
  ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ →
    ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ →
      ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ → ObeliskV6.Forms.Gauss.GQ :=
fun (P Q R S : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ) =>
  ObeliskV6.Forms.ComplexChange.br P R * ObeliskV6.Forms.ComplexChange.br Q S /
    (ObeliskV6.Forms.ComplexChange.br P S * ObeliskV6.Forms.ComplexChange.br Q R)
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.crossC

/--
info: def ObeliskV6.Forms.ComplexChange.pZero : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(0, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.pZero

/--
info: def ObeliskV6.Forms.ComplexChange.pInf : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(1, 0)
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.pInf

/--
info: def ObeliskV6.Forms.ComplexChange.pOne : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(1, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.pOne

/--
info: def ObeliskV6.Forms.ComplexChange.pMinus : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(-1, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.pMinus

/--
info: def ObeliskV6.Forms.ComplexChange.pI : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(ObeliskV6.Forms.Gauss.GQ.I, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.pI

/--
info: def ObeliskV6.Forms.ComplexChange.pMinusI : ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
(-ObeliskV6.Forms.Gauss.GQ.I, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.pMinusI

/--
info: 'ObeliskV6.Forms.ComplexChange.Y_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.Y_ports

/--
info: ObeliskV6.Forms.ComplexChange.Y_ports :
  ObeliskV6.Forms.ComplexChange.Port ObeliskV6.Forms.ComplexChange.Y ObeliskV6.Forms.Gauss.GQ.I 1 ∧
    ObeliskV6.Forms.ComplexChange.Port ObeliskV6.Forms.ComplexChange.Y (-ObeliskV6.Forms.Gauss.GQ.I) 1 ∧
      ObeliskV6.Forms.ComplexChange.Port ObeliskV6.Forms.ComplexChange.J ObeliskV6.Forms.Gauss.GQ.I 1 ∧
        ObeliskV6.Forms.ComplexChange.Port ObeliskV6.Forms.ComplexChange.J (-ObeliskV6.Forms.Gauss.GQ.I) 1
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.Y_ports

/--
info: 'ObeliskV6.Forms.ComplexChange.XZ_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.XZ_ports

/--
info: ObeliskV6.Forms.ComplexChange.XZ_ports :
  ObeliskV6.Forms.ComplexChange.Port ObeliskV6.Forms.ComplexChange.Zc 0 1 ∧
    ObeliskV6.Forms.ComplexChange.Port ObeliskV6.Forms.ComplexChange.Zc 1 0 ∧
      ObeliskV6.Forms.ComplexChange.Port ObeliskV6.Forms.ComplexChange.Xc 1 1 ∧
        ObeliskV6.Forms.ComplexChange.Port ObeliskV6.Forms.ComplexChange.Xc (-1) 1
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.XZ_ports

/--
info: 'ObeliskV6.Forms.ComplexChange.octahedron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.octahedron

/--
info: ObeliskV6.Forms.ComplexChange.octahedron :
  ObeliskV6.Forms.ComplexChange.crossC ObeliskV6.Forms.ComplexChange.pZero ObeliskV6.Forms.ComplexChange.pInf
        ObeliskV6.Forms.ComplexChange.pOne ObeliskV6.Forms.ComplexChange.pMinus =
      -1 ∧
    ObeliskV6.Forms.ComplexChange.crossC ObeliskV6.Forms.ComplexChange.pZero ObeliskV6.Forms.ComplexChange.pInf
          ObeliskV6.Forms.ComplexChange.pI ObeliskV6.Forms.ComplexChange.pMinusI =
        -1 ∧
      ObeliskV6.Forms.ComplexChange.crossC ObeliskV6.Forms.ComplexChange.pOne ObeliskV6.Forms.ComplexChange.pMinus
          ObeliskV6.Forms.ComplexChange.pI ObeliskV6.Forms.ComplexChange.pMinusI =
        -1
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.octahedron

/--
info: def ObeliskV6.Forms.ComplexChange.SharesOne : ObeliskV6.Forms.ComplexChange.CT →
  ObeliskV6.Forms.ComplexChange.CT → Prop :=
fun (A B : ObeliskV6.Forms.ComplexChange.CT) =>
  (∃ (u : ObeliskV6.Forms.Gauss.GQ),
      ∃ (w : ObeliskV6.Forms.Gauss.GQ),
        ObeliskV6.Forms.ComplexChange.Port A u w ∧ ObeliskV6.Forms.ComplexChange.Port B u w) ∧
    ∃ (u : ObeliskV6.Forms.Gauss.GQ),
      ∃ (w : ObeliskV6.Forms.Gauss.GQ), ObeliskV6.Forms.ComplexChange.Port A u w ∧ ¬B.fixPoly u w = 0
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.SharesOne

/--
info: 'ObeliskV6.Forms.ComplexChange.comm_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.comm_app

/--
info: ObeliskV6.Forms.ComplexChange.comm_app (A B : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ) :
  (A.comm B).app u w =
    ((A.app (B.app u w).fst (B.app u w).snd).fst - (B.app (A.app u w).fst (A.app u w).snd).fst,
      (A.app (B.app u w).fst (B.app u w).snd).snd - (B.app (A.app u w).fst (A.app u w).snd).snd)
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.comm_app

/--
info: 'ObeliskV6.Forms.ComplexChange.comm_kills_common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.comm_kills_common

/--
info: ObeliskV6.Forms.ComplexChange.comm_kills_common (A B : ObeliskV6.Forms.ComplexChange.CT)
  (u w : ObeliskV6.Forms.Gauss.GQ) (hA : ObeliskV6.Forms.ComplexChange.Port A u w)
  (hB : ObeliskV6.Forms.ComplexChange.Port B u w) : (A.comm B).app u w = (0, 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.comm_kills_common

/--
info: 'ObeliskV6.Forms.ComplexChange.kernel_sq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.kernel_sq_zero

/--
info: ObeliskV6.Forms.ComplexChange.kernel_sq_zero (N : ObeliskV6.Forms.ComplexChange.CT) (u w : ObeliskV6.Forms.Gauss.GQ)
  (hv : u ≠ 0 ∨ w ≠ 0) (h : N.app u w = (0, 0)) : N.sq = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.kernel_sq_zero

/--
info: 'ObeliskV6.Forms.ComplexChange.kill_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.kill_two

/--
info: ObeliskV6.Forms.ComplexChange.kill_two (A : ObeliskV6.Forms.ComplexChange.CT) (u w u' w' : ObeliskV6.Forms.Gauss.GQ)
  (h1 : A.app u w = (0, 0)) (h2 : A.app u' w' = (0, 0)) (hd : ¬ObeliskV6.Forms.ComplexChange.Same u w u' w') :
  A = ObeliskV6.Forms.ComplexChange.CT.zero
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.kill_two

/--
info: def ObeliskV6.Forms.ComplexChange.kerVec : ObeliskV6.Forms.ComplexChange.CT →
  ObeliskV6.Forms.Gauss.GQ × ObeliskV6.Forms.Gauss.GQ :=
fun (A : ObeliskV6.Forms.ComplexChange.CT) => if A.a = 0 ∧ A.b = 0 then (0, 1) else (A.b, -A.a)
-/
#guard_msgs in
#print ObeliskV6.Forms.ComplexChange.kerVec

/--
info: 'ObeliskV6.Forms.ComplexChange.kerVec_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.kerVec_spec

/--
info: ObeliskV6.Forms.ComplexChange.kerVec_spec (A : ObeliskV6.Forms.ComplexChange.CT)
  (hA : A ≠ ObeliskV6.Forms.ComplexChange.CT.zero) (h : A.sq = 0) :
  A.app (ObeliskV6.Forms.ComplexChange.kerVec A).fst (ObeliskV6.Forms.ComplexChange.kerVec A).snd = (0, 0) ∧
    ((ObeliskV6.Forms.ComplexChange.kerVec A).fst ≠ 0 ∨ (ObeliskV6.Forms.ComplexChange.kerVec A).snd ≠ 0)
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.kerVec_spec

/--
info: 'ObeliskV6.Forms.ComplexChange.tr_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.tr_comm

/--
info: ObeliskV6.Forms.ComplexChange.tr_comm (A B : ObeliskV6.Forms.ComplexChange.CT) : A.trMul (A.comm B) = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.tr_comm

/--
info: 'ObeliskV6.Forms.ComplexChange.anticomm_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.anticomm_app

/--
info: ObeliskV6.Forms.ComplexChange.anticomm_app (A N : ObeliskV6.Forms.ComplexChange.CT) (h : A.trMul N = 0)
  (u w : ObeliskV6.Forms.Gauss.GQ) :
  A.app (N.app u w).fst (N.app u w).snd =
    (-(N.app (A.app u w).fst (A.app u w).snd).fst, -(N.app (A.app u w).fst (A.app u w).snd).snd)
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.anticomm_app

/--
info: 'ObeliskV6.Forms.ComplexChange.commute_app' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.commute_app

/--
info: ObeliskV6.Forms.ComplexChange.commute_app (A B : ObeliskV6.Forms.ComplexChange.CT)
  (h : A.comm B = ObeliskV6.Forms.ComplexChange.CT.zero) (u w : ObeliskV6.Forms.Gauss.GQ) :
  A.app (B.app u w).fst (B.app u w).snd = B.app (A.app u w).fst (A.app u w).snd
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.commute_app

/--
info: 'ObeliskV6.Forms.ComplexChange.second_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.second_port

/--
info: ObeliskV6.Forms.ComplexChange.second_port (A : ObeliskV6.Forms.ComplexChange.CT) (hA : A.sq ≠ 0)
  (u w : ObeliskV6.Forms.Gauss.GQ) (hp : ObeliskV6.Forms.ComplexChange.Port A u w) :
  ∃ (u' : ObeliskV6.Forms.Gauss.GQ),
    ∃ (w' : ObeliskV6.Forms.Gauss.GQ),
      ObeliskV6.Forms.ComplexChange.Port A u' w' ∧ ¬ObeliskV6.Forms.ComplexChange.Same u w u' w'
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.second_port

/--
info: 'ObeliskV6.Forms.ComplexChange.shares_one_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.shares_one_forward

/--
info: ObeliskV6.Forms.ComplexChange.shares_one_forward (A B : ObeliskV6.Forms.ComplexChange.CT) (hA : A.sq ≠ 0)
  (hs : ObeliskV6.Forms.ComplexChange.SharesOne A B) :
  A.comm B ≠ ObeliskV6.Forms.ComplexChange.CT.zero ∧ (A.comm B).sq = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.shares_one_forward

/--
info: 'ObeliskV6.Forms.ComplexChange.shares_one_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.shares_one_backward

/--
info: ObeliskV6.Forms.ComplexChange.shares_one_backward (A B : ObeliskV6.Forms.ComplexChange.CT) (hA : A.sq ≠ 0)
  (hc : A.comm B ≠ ObeliskV6.Forms.ComplexChange.CT.zero) (hsq : (A.comm B).sq = 0) :
  ObeliskV6.Forms.ComplexChange.SharesOne A B
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.shares_one_backward

/--
info: 'ObeliskV6.Forms.ComplexChange.shares_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.shares_one_iff

/--
info: ObeliskV6.Forms.ComplexChange.shares_one_iff (A B : ObeliskV6.Forms.ComplexChange.CT) (hA : A.sq ≠ 0) :
  ObeliskV6.Forms.ComplexChange.SharesOne A B ↔ A.comm B ≠ ObeliskV6.Forms.ComplexChange.CT.zero ∧ (A.comm B).sq = 0
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.shares_one_iff

/--
info: 'ObeliskV6.Forms.ComplexChange.shared_port_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.ComplexChange.shared_port_kernel

/--
info: ObeliskV6.Forms.ComplexChange.shared_port_kernel (A B : ObeliskV6.Forms.ComplexChange.CT) (hA : A.sq ≠ 0)
  (hs : ObeliskV6.Forms.ComplexChange.SharesOne A B) (u w : ObeliskV6.Forms.Gauss.GQ)
  (pA : ObeliskV6.Forms.ComplexChange.Port A u w) (pB : ObeliskV6.Forms.ComplexChange.Port B u w) :
  (A.comm B).app u w = (0, 0) ∧
    ObeliskV6.Forms.ComplexChange.Same u w (ObeliskV6.Forms.ComplexChange.kerVec (A.comm B)).fst
      (ObeliskV6.Forms.ComplexChange.kerVec (A.comm B)).snd
-/
#guard_msgs in
#check ObeliskV6.Forms.ComplexChange.shared_port_kernel
