import Obelisk.Readings.Pairing.ValueSites

/-! # Guard entries for `Obelisk.Readings.Pairing.ValueSites`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/ValueSites.lean` -/

/--
info: def ObeliskPairing.ValueSites.ValueSites.nbhd : {S : Type} → (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) (s : S) => X s ∨ ∃ (t : S), X t ∧ adj t s
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.nbhd

/--
info: def ObeliskPairing.ValueSites.ValueSites.ball : {S : Type} → (S → S → Prop) → Nat → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (x : Nat) (x_1 : S → Prop) =>
  Nat.brecOn (motive := fun (x : Nat) => (S → Prop) → S → Prop) x (ObeliskPairing.ValueSites.ValueSites.ball._f adj) x_1
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.ball

/--
info: def ObeliskPairing.ValueSites.ValueSites.IsLocal : {S : Type} → (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => ∀ (s t : S), T s → T t → s = t ∨ adj s t
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.IsLocal

/--
info: def ObeliskPairing.ValueSites.ValueSites.ad : {S Op : Type} →
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra S Op → List (Op × (S → Prop)) → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.ValueSites.ValueSites.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (a : Op) =>
  List.foldr (fun (t : Op × (S → Prop)) (acc : Op) => A.add (A.br t.fst a) acc) A.zero H
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.ad

/--
info: def ObeliskPairing.ValueSites.ValueSites.adPow : {S Op : Type} →
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra S Op → List (Op × (S → Prop)) → Nat → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.ValueSites.ValueSites.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (x : Nat)
    (x_1 : Op) =>
  Nat.brecOn (motive := fun (x : Nat) => Op → Op) x (ObeliskPairing.ValueSites.ValueSites.adPow._f A H) x_1
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.adPow

/--
info: 'ObeliskPairing.ValueSites.ValueSites.ad_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.ad_supp

/--
info: ObeliskPairing.ValueSites.ValueSites.ad_supp {S Op : Type} (A : ObeliskPairing.ValueSites.ValueSites.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.ValueSites.ValueSites.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) :
  A.SuppIn (ObeliskPairing.ValueSites.ValueSites.ad A H a) (ObeliskPairing.ValueSites.ValueSites.nbhd adj X)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.ad_supp

/--
info: 'ObeliskPairing.ValueSites.ValueSites.adPow_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.adPow_supp

/--
info: ObeliskPairing.ValueSites.ValueSites.adPow_supp {S Op : Type}
  (A : ObeliskPairing.ValueSites.ValueSites.LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.ValueSites.ValueSites.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (ObeliskPairing.ValueSites.ValueSites.adPow A H k a) (ObeliskPairing.ValueSites.ValueSites.ball adj k X)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.adPow_supp

/--
info: 'ObeliskPairing.ValueSites.ValueSites.outside_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.outside_cone_commutes

/--
info: ObeliskPairing.ValueSites.ValueSites.outside_cone_commutes {S Op : Type}
  (A : ObeliskPairing.ValueSites.ValueSites.LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.ValueSites.ValueSites.IsLocal adj t.snd)
  (a b : Op) (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (s : S), ¬(ObeliskPairing.ValueSites.ValueSites.ball adj k X s ∧ Y s)) :
  A.br (ObeliskPairing.ValueSites.ValueSites.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.outside_cone_commutes

/--
info: def ObeliskPairing.ValueSites.ValueSites.Adm : ObeliskPairing.ValueSites.ValueSites.Ratio → Nat → Nat → Prop :=
fun (r : ObeliskPairing.ValueSites.ValueSites.Ratio) (d y : Nat) => d ≤ y ∧ r.q * y ≤ r.p * d
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.Adm

/--
info: @[reducible] def ObeliskPairing.ValueSites.ValueSites.Site : Type :=
Nat × Nat
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.Site

/--
info: def ObeliskPairing.ValueSites.ValueSites.Supp : ObeliskPairing.ValueSites.ValueSites.Ratio →
  Nat → Nat → ObeliskPairing.ValueSites.ValueSites.Site → Prop :=
fun (r : ObeliskPairing.ValueSites.ValueSites.Ratio) (d e : Nat) (s : ObeliskPairing.ValueSites.ValueSites.Site) =>
  (s.fst = d ∨ s.fst = e) ∧
    ObeliskPairing.ValueSites.ValueSites.Adm r d s.snd ∧ ObeliskPairing.ValueSites.ValueSites.Adm r e s.snd
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.Supp

/--
info: def ObeliskPairing.ValueSites.ValueSites.adjP : ObeliskPairing.ValueSites.ValueSites.Ratio →
  List (Nat × Nat) → ObeliskPairing.ValueSites.ValueSites.Site → ObeliskPairing.ValueSites.ValueSites.Site → Prop :=
fun (r : ObeliskPairing.ValueSites.ValueSites.Ratio) (P : List (Nat × Nat))
    (t s : ObeliskPairing.ValueSites.ValueSites.Site) =>
  ∃ (p : Nat × Nat),
    p ∈ P ∧
      ObeliskPairing.ValueSites.ValueSites.Supp r p.fst p.snd t ∧
        ObeliskPairing.ValueSites.ValueSites.Supp r p.fst p.snd s
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.adjP

/--
info: def ObeliskPairing.ValueSites.ValueSites.adjAll : ObeliskPairing.ValueSites.ValueSites.Ratio →
  ObeliskPairing.ValueSites.ValueSites.Site → ObeliskPairing.ValueSites.ValueSites.Site → Prop :=
fun (r : ObeliskPairing.ValueSites.ValueSites.Ratio) (t s : ObeliskPairing.ValueSites.ValueSites.Site) =>
  ∃ (d : Nat),
    ∃ (e : Nat), ObeliskPairing.ValueSites.ValueSites.Supp r d e t ∧ ObeliskPairing.ValueSites.ValueSites.Supp r d e s
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.adjAll

/--
info: 'ObeliskPairing.ValueSites.ValueSites.adjP_sub' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.adjP_sub

/--
info: ObeliskPairing.ValueSites.ValueSites.adjP_sub (r : ObeliskPairing.ValueSites.ValueSites.Ratio) (P : List (Nat × Nat))
  {t s : ObeliskPairing.ValueSites.ValueSites.Site} (h : ObeliskPairing.ValueSites.ValueSites.adjP r P t s) :
  ObeliskPairing.ValueSites.ValueSites.adjAll r t s
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.adjP_sub

/--
info: 'ObeliskPairing.ValueSites.ValueSites.supp_local' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.supp_local

/--
info: ObeliskPairing.ValueSites.ValueSites.supp_local (r : ObeliskPairing.ValueSites.ValueSites.Ratio) (d e : Nat) :
  ObeliskPairing.ValueSites.ValueSites.IsLocal (ObeliskPairing.ValueSites.ValueSites.adjAll r)
    (ObeliskPairing.ValueSites.ValueSites.Supp r d e)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.supp_local

/--
info: 'ObeliskPairing.ValueSites.ValueSites.suppP_local' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.suppP_local

/--
info: ObeliskPairing.ValueSites.ValueSites.suppP_local (r : ObeliskPairing.ValueSites.ValueSites.Ratio) (P : List (Nat × Nat))
  (p : Nat × Nat) (hp : p ∈ P) :
  ObeliskPairing.ValueSites.ValueSites.IsLocal (ObeliskPairing.ValueSites.ValueSites.adjP r P)
    (ObeliskPairing.ValueSites.ValueSites.Supp r p.fst p.snd)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.suppP_local

/--
info: def ObeliskPairing.ValueSites.ValueSites.start : ObeliskPairing.ValueSites.ValueSites.Ratio →
  Nat → ObeliskPairing.ValueSites.ValueSites.Site → Prop :=
fun (r : ObeliskPairing.ValueSites.ValueSites.Ratio) (d0 : Nat) (s : ObeliskPairing.ValueSites.ValueSites.Site) =>
  s.fst = d0 ∧ ObeliskPairing.ValueSites.ValueSites.Adm r d0 s.snd
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.start

/--
info: 'ObeliskPairing.ValueSites.ValueSites.ball_sub' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.ball_sub

/--
info: ObeliskPairing.ValueSites.ValueSites.ball_sub {S : Type} (adj : S → S → Prop) (X I : S → Prop)
  (h0 : ∀ (s : S), X s → I s) (hs : ∀ (t s : S), I t → adj t s → I s) (k : Nat) (s : S) :
  ObeliskPairing.ValueSites.ValueSites.ball adj k X s → I s
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.ball_sub

/--
info: 'ObeliskPairing.ValueSites.ValueSites.windows_disjoint_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.windows_disjoint_iff

/--
info: ObeliskPairing.ValueSites.ValueSites.windows_disjoint_iff (r : ObeliskPairing.ValueSites.ValueSites.Ratio) {d e f : Nat}
  (hde : d < e) (hef : e < f) :
  (∀ (y : Nat),
      ¬((ObeliskPairing.ValueSites.ValueSites.Adm r d y ∧ ObeliskPairing.ValueSites.ValueSites.Adm r e y) ∧
          ObeliskPairing.ValueSites.ValueSites.Adm r e y ∧ ObeliskPairing.ValueSites.ValueSites.Adm r f y)) ↔
    r.p * d < r.q * f
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.windows_disjoint_iff

/--
info: def ObeliskPairing.ValueSites.ValueSites.rho2 : ObeliskPairing.ValueSites.ValueSites.Ratio :=
{ p := 2, q := 1, q_pos := ObeliskPairing.ValueSites.ValueSites.rho2._proof_1,
  q_le_p := ObeliskPairing.ValueSites.ValueSites.rho2._proof_2 }
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.rho2

/--
info: 'ObeliskPairing.ValueSites.ValueSites.adm2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.adm2

/--
info: ObeliskPairing.ValueSites.ValueSites.adm2 {d y : Nat}
  (h : ObeliskPairing.ValueSites.ValueSites.Adm ObeliskPairing.ValueSites.ValueSites.rho2 d y) : d ≤ y ∧ y ≤ 2 * d
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.adm2

/--
info: def ObeliskPairing.ValueSites.ValueSites.P235 : List (Nat × Nat) :=
[(2, 3), (3, 5)]
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.P235

/--
info: def ObeliskPairing.ValueSites.ValueSites.Inv235 : ObeliskPairing.ValueSites.ValueSites.Site → Prop :=
fun (s : ObeliskPairing.ValueSites.ValueSites.Site) => (s.fst = 2 ∨ s.fst = 3) ∧ s.snd ≤ 4
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.Inv235

/--
info: 'ObeliskPairing.ValueSites.ValueSites.inv235_base' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.inv235_base

/--
info: ObeliskPairing.ValueSites.ValueSites.inv235_base (s : ObeliskPairing.ValueSites.ValueSites.Site) :
  ObeliskPairing.ValueSites.ValueSites.start ObeliskPairing.ValueSites.ValueSites.rho2 2 s →
    ObeliskPairing.ValueSites.ValueSites.Inv235 s
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.inv235_base

/--
info: 'ObeliskPairing.ValueSites.ValueSites.inv235_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.inv235_step

/--
info: ObeliskPairing.ValueSites.ValueSites.inv235_step (t s : ObeliskPairing.ValueSites.ValueSites.Site) :
  ObeliskPairing.ValueSites.ValueSites.Inv235 t →
    ObeliskPairing.ValueSites.ValueSites.adjP ObeliskPairing.ValueSites.ValueSites.rho2
        ObeliskPairing.ValueSites.ValueSites.P235 t s →
      ObeliskPairing.ValueSites.ValueSites.Inv235 s
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.inv235_step

/--
info: 'ObeliskPairing.ValueSites.ValueSites.no_depth5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.no_depth5

/--
info: ObeliskPairing.ValueSites.ValueSites.no_depth5 (k : Nat) (s : ObeliskPairing.ValueSites.ValueSites.Site) :
  ObeliskPairing.ValueSites.ValueSites.ball
      (ObeliskPairing.ValueSites.ValueSites.adjP ObeliskPairing.ValueSites.ValueSites.rho2
        ObeliskPairing.ValueSites.ValueSites.P235)
      k (ObeliskPairing.ValueSites.ValueSites.start ObeliskPairing.ValueSites.ValueSites.rho2 2) s →
    s.fst ≠ 5
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.no_depth5

/--
info: 'ObeliskPairing.ValueSites.ValueSites.grow1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.grow1

/--
info: ObeliskPairing.ValueSites.ValueSites.grow1 {p q k a b c : Nat} (h1 : q ^ k * a ≤ p ^ k * b) (h2 : q * b ≤ p * c) :
  q ^ (k + 1) * a ≤ p ^ (k + 1) * c
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.grow1

/--
info: 'ObeliskPairing.ValueSites.ValueSites.grow2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.grow2

/--
info: ObeliskPairing.ValueSites.ValueSites.grow2 {p q k a b c : Nat} (h1 : q * a ≤ p * b) (h2 : q ^ k * b ≤ p ^ k * c) :
  q ^ (k + 1) * a ≤ p ^ (k + 1) * c
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.grow2

/--
info: 'ObeliskPairing.ValueSites.ValueSites.wk' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.wk

/--
info: ObeliskPairing.ValueSites.ValueSites.wk (r : ObeliskPairing.ValueSites.ValueSites.Ratio) {a b x d0 : Nat}
  (h : r.q ^ a * x ≤ r.p ^ a * d0) (hab : a ≤ b) : r.q ^ b * x ≤ r.p ^ b * d0
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.wk

/--
info: 'ObeliskPairing.ValueSites.ValueSites.supp_adm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.supp_adm

/--
info: ObeliskPairing.ValueSites.ValueSites.supp_adm {r : ObeliskPairing.ValueSites.ValueSites.Ratio} {d e : Nat}
  {s t : ObeliskPairing.ValueSites.ValueSites.Site} (hs : ObeliskPairing.ValueSites.ValueSites.Supp r d e s)
  (ht : ObeliskPairing.ValueSites.ValueSites.Supp r d e t) : ObeliskPairing.ValueSites.ValueSites.Adm r s.fst t.snd
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.supp_adm

/--
info: def ObeliskPairing.ValueSites.ValueSites.cm : Nat → Nat :=
fun (k : Nat) => (k + 1) / 2
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.cm

/--
info: def ObeliskPairing.ValueSites.ValueSites.cn : Nat → Nat :=
fun (k : Nat) => k / 2 + 1
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.cn

/--
info: def ObeliskPairing.ValueSites.ValueSites.SInv : ObeliskPairing.ValueSites.ValueSites.Ratio →
  Nat → Nat → ObeliskPairing.ValueSites.ValueSites.Site → Prop :=
fun (r : ObeliskPairing.ValueSites.ValueSites.Ratio) (d0 k : Nat) (s : ObeliskPairing.ValueSites.ValueSites.Site) =>
  ObeliskPairing.ValueSites.ValueSites.Adm r s.fst s.snd ∧
    r.q ^ ObeliskPairing.ValueSites.ValueSites.cm k * s.fst ≤ r.p ^ ObeliskPairing.ValueSites.ValueSites.cm k * d0 ∧
      r.q ^ ObeliskPairing.ValueSites.ValueSites.cn k * s.snd ≤ r.p ^ ObeliskPairing.ValueSites.ValueSites.cn k * d0
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.SInv

/--
info: 'ObeliskPairing.ValueSites.ValueSites.site_invariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.site_invariant

/--
info: ObeliskPairing.ValueSites.ValueSites.site_invariant (r : ObeliskPairing.ValueSites.ValueSites.Ratio) (d0 : Nat)
  (adj : ObeliskPairing.ValueSites.ValueSites.Site → ObeliskPairing.ValueSites.ValueSites.Site → Prop)
  (hadj :
    ∀ (t s : ObeliskPairing.ValueSites.ValueSites.Site), adj t s → ObeliskPairing.ValueSites.ValueSites.adjAll r t s)
  (k : Nat) (s : ObeliskPairing.ValueSites.ValueSites.Site) :
  ObeliskPairing.ValueSites.ValueSites.ball adj k (ObeliskPairing.ValueSites.ValueSites.start r d0) s →
    ObeliskPairing.ValueSites.ValueSites.SInv r d0 k s
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.site_invariant

/--
info: 'ObeliskPairing.ValueSites.ValueSites.site_cone_depth' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.site_cone_depth

/--
info: ObeliskPairing.ValueSites.ValueSites.site_cone_depth (r : ObeliskPairing.ValueSites.ValueSites.Ratio) (d0 : Nat)
  (adj : ObeliskPairing.ValueSites.ValueSites.Site → ObeliskPairing.ValueSites.ValueSites.Site → Prop)
  (hadj :
    ∀ (t s : ObeliskPairing.ValueSites.ValueSites.Site), adj t s → ObeliskPairing.ValueSites.ValueSites.adjAll r t s)
  (k : Nat) (s : ObeliskPairing.ValueSites.ValueSites.Site)
  (h : ObeliskPairing.ValueSites.ValueSites.ball adj k (ObeliskPairing.ValueSites.ValueSites.start r d0) s) :
  r.q ^ ((k + 1) / 2) * s.fst ≤ r.p ^ ((k + 1) / 2) * d0
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.site_cone_depth

/--
info: 'ObeliskPairing.ValueSites.ValueSites.op_site_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.op_site_cone

/--
info: ObeliskPairing.ValueSites.ValueSites.op_site_cone {O : Type} (r : ObeliskPairing.ValueSites.ValueSites.Ratio)
  (A : ObeliskPairing.ValueSites.ValueSites.LocalAlgebra ObeliskPairing.ValueSites.ValueSites.Site O)
  (H : List (O × (ObeliskPairing.ValueSites.ValueSites.Site → Prop)))
  (hH :
    ∀ (t : O × (ObeliskPairing.ValueSites.ValueSites.Site → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ∃ (d : Nat), ∃ (e : Nat), t.snd = ObeliskPairing.ValueSites.ValueSites.Supp r d e)
  (a : O) (d0 : Nat) (ha : A.SuppIn a (ObeliskPairing.ValueSites.ValueSites.start r d0)) (k : Nat) :
  A.SuppIn (ObeliskPairing.ValueSites.ValueSites.adPow A H k a) fun (s : ObeliskPairing.ValueSites.ValueSites.Site) =>
    r.q ^ ((k + 1) / 2) * s.fst ≤ r.p ^ ((k + 1) / 2) * d0
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.op_site_cone

/--
info: def ObeliskPairing.ValueSites.ValueSites.P4569 : List (Nat × Nat) :=
[(4, 5), (4, 6), (5, 6), (5, 9), (6, 9)]
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.P4569

/--
info: 'ObeliskPairing.ValueSites.ValueSites.not9_at2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.not9_at2

/--
info: ObeliskPairing.ValueSites.ValueSites.not9_at2 (y : Nat) :
  ¬ObeliskPairing.ValueSites.ValueSites.ball
      (ObeliskPairing.ValueSites.ValueSites.adjP ObeliskPairing.ValueSites.ValueSites.rho2
        ObeliskPairing.ValueSites.ValueSites.P4569)
      2 (ObeliskPairing.ValueSites.ValueSites.start ObeliskPairing.ValueSites.ValueSites.rho2 4) (9, y)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.not9_at2

/--
info: 'ObeliskPairing.ValueSites.ValueSites.a1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.a1

/--
info: ObeliskPairing.ValueSites.ValueSites.a1 :
  ObeliskPairing.ValueSites.ValueSites.adjP ObeliskPairing.ValueSites.ValueSites.rho2
    ObeliskPairing.ValueSites.ValueSites.P4569 (4, 6) (6, 8)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.a1

/--
info: 'ObeliskPairing.ValueSites.ValueSites.a2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.a2

/--
info: ObeliskPairing.ValueSites.ValueSites.a2 :
  ObeliskPairing.ValueSites.ValueSites.adjP ObeliskPairing.ValueSites.ValueSites.rho2
    ObeliskPairing.ValueSites.ValueSites.P4569 (6, 8) (6, 10)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.a2

/--
info: 'ObeliskPairing.ValueSites.ValueSites.a3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.a3

/--
info: ObeliskPairing.ValueSites.ValueSites.a3 :
  ObeliskPairing.ValueSites.ValueSites.adjP ObeliskPairing.ValueSites.ValueSites.rho2
    ObeliskPairing.ValueSites.ValueSites.P4569 (6, 10) (9, 10)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.a3

/--
info: 'ObeliskPairing.ValueSites.ValueSites.reach9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.reach9

/--
info: ObeliskPairing.ValueSites.ValueSites.reach9 :
  ObeliskPairing.ValueSites.ValueSites.ball
    (ObeliskPairing.ValueSites.ValueSites.adjP ObeliskPairing.ValueSites.ValueSites.rho2
      ObeliskPairing.ValueSites.ValueSites.P4569)
    3 (ObeliskPairing.ValueSites.ValueSites.start ObeliskPairing.ValueSites.ValueSites.rho2 4) (9, 10)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.reach9

/--
info: @[reducible] def ObeliskPairing.ValueSites.ValueSites.Cfg : Type :=
Nat → Nat
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.Cfg

/--
info: @[reducible] def ObeliskPairing.ValueSites.ValueSites.Vec : Type :=
ObeliskPairing.ValueSites.ValueSites.Cfg → Int
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.Vec

/--
info: @[reducible] def ObeliskPairing.ValueSites.ValueSites.VOp : Type :=
ObeliskPairing.ValueSites.ValueSites.Vec → ObeliskPairing.ValueSites.ValueSites.Vec
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.VOp

/--
info: def ObeliskPairing.ValueSites.ValueSites.upd : ObeliskPairing.ValueSites.ValueSites.Cfg →
  Nat → Nat → ObeliskPairing.ValueSites.ValueSites.Cfg :=
fun (σ : ObeliskPairing.ValueSites.ValueSites.Cfg) (c b i : Nat) => if i = c then b else σ i
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.upd

/--
info: def ObeliskPairing.ValueSites.ValueSites.vzero : ObeliskPairing.ValueSites.ValueSites.Vec :=
fun (x : ObeliskPairing.ValueSites.ValueSites.Cfg) => 0
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.vzero

/--
info: def ObeliskPairing.ValueSites.ValueSites.vadd : ObeliskPairing.ValueSites.ValueSites.Vec →
  ObeliskPairing.ValueSites.ValueSites.Vec → ObeliskPairing.ValueSites.ValueSites.Vec :=
fun (v w : ObeliskPairing.ValueSites.ValueSites.Vec) (σ : ObeliskPairing.ValueSites.ValueSites.Cfg) => v σ + w σ
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.vadd

/--
info: def ObeliskPairing.ValueSites.ValueSites.vneg : ObeliskPairing.ValueSites.ValueSites.Vec →
  ObeliskPairing.ValueSites.ValueSites.Vec :=
fun (v : ObeliskPairing.ValueSites.ValueSites.Vec) (σ : ObeliskPairing.ValueSites.ValueSites.Cfg) => -v σ
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.vneg

/--
info: def ObeliskPairing.ValueSites.ValueSites.oZero : ObeliskPairing.ValueSites.ValueSites.VOp :=
fun (x : ObeliskPairing.ValueSites.ValueSites.Vec) => ObeliskPairing.ValueSites.ValueSites.vzero
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.oZero

/--
info: def ObeliskPairing.ValueSites.ValueSites.oAdd : ObeliskPairing.ValueSites.ValueSites.VOp →
  ObeliskPairing.ValueSites.ValueSites.VOp → ObeliskPairing.ValueSites.ValueSites.VOp :=
fun (f g : ObeliskPairing.ValueSites.ValueSites.VOp) (v : ObeliskPairing.ValueSites.ValueSites.Vec) =>
  ObeliskPairing.ValueSites.ValueSites.vadd (f v) (g v)
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.oAdd

/--
info: def ObeliskPairing.ValueSites.ValueSites.oNeg : ObeliskPairing.ValueSites.ValueSites.VOp →
  ObeliskPairing.ValueSites.ValueSites.VOp :=
fun (f : ObeliskPairing.ValueSites.ValueSites.VOp) (v : ObeliskPairing.ValueSites.ValueSites.Vec) =>
  ObeliskPairing.ValueSites.ValueSites.vneg (f v)
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.oNeg

/--
info: def ObeliskPairing.ValueSites.ValueSites.oComp : ObeliskPairing.ValueSites.ValueSites.VOp →
  ObeliskPairing.ValueSites.ValueSites.VOp → ObeliskPairing.ValueSites.ValueSites.VOp :=
fun (f g : ObeliskPairing.ValueSites.ValueSites.VOp) (v : ObeliskPairing.ValueSites.ValueSites.Vec) => f (g v)
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.oComp

/--
info: def ObeliskPairing.ValueSites.ValueSites.oBr : ObeliskPairing.ValueSites.ValueSites.VOp →
  ObeliskPairing.ValueSites.ValueSites.VOp → ObeliskPairing.ValueSites.ValueSites.VOp :=
fun (f g : ObeliskPairing.ValueSites.ValueSites.VOp) =>
  ObeliskPairing.ValueSites.ValueSites.oAdd (ObeliskPairing.ValueSites.ValueSites.oComp f g)
    (ObeliskPairing.ValueSites.ValueSites.oNeg (ObeliskPairing.ValueSites.ValueSites.oComp g f))
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.oBr

/--
info: def ObeliskPairing.ValueSites.ValueSites.munit : Nat → Nat → Nat → ObeliskPairing.ValueSites.ValueSites.VOp :=
fun (c a b : Nat) (v : ObeliskPairing.ValueSites.ValueSites.Vec) (σ : ObeliskPairing.ValueSites.ValueSites.Cfg) =>
  if σ c = a then v (ObeliskPairing.ValueSites.ValueSites.upd σ c b) else 0
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.munit

/--
info: def ObeliskPairing.ValueSites.ValueSites.Additive : ObeliskPairing.ValueSites.ValueSites.VOp → Prop :=
fun (f : ObeliskPairing.ValueSites.ValueSites.VOp) =>
  f ObeliskPairing.ValueSites.ValueSites.vzero = ObeliskPairing.ValueSites.ValueSites.vzero ∧
    (∀ (v w : ObeliskPairing.ValueSites.ValueSites.Vec),
        f (ObeliskPairing.ValueSites.ValueSites.vadd v w) = ObeliskPairing.ValueSites.ValueSites.vadd (f v) (f w)) ∧
      ∀ (v : ObeliskPairing.ValueSites.ValueSites.Vec),
        f (ObeliskPairing.ValueSites.ValueSites.vneg v) = ObeliskPairing.ValueSites.ValueSites.vneg (f v)
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.Additive

/--
info: 'ObeliskPairing.ValueSites.ValueSites.munit_additive' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.munit_additive

/--
info: ObeliskPairing.ValueSites.ValueSites.munit_additive (c a b : Nat) :
  ObeliskPairing.ValueSites.ValueSites.Additive (ObeliskPairing.ValueSites.ValueSites.munit c a b)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.munit_additive

/--
info: 'ObeliskPairing.ValueSites.ValueSites.gen_additive' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.gen_additive

/--
info: ObeliskPairing.ValueSites.ValueSites.gen_additive {X : ObeliskPairing.ValueSites.ValueSites.Site → Prop}
  {f : ObeliskPairing.ValueSites.ValueSites.VOp} (h : ObeliskPairing.ValueSites.ValueSites.Gen X f) :
  ObeliskPairing.ValueSites.ValueSites.Additive f
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.gen_additive

/--
info: def ObeliskPairing.ValueSites.ValueSites.Comm : ObeliskPairing.ValueSites.ValueSites.VOp →
  ObeliskPairing.ValueSites.ValueSites.VOp → Prop :=
fun (f g : ObeliskPairing.ValueSites.ValueSites.VOp) =>
  ∀ (v : ObeliskPairing.ValueSites.ValueSites.Vec), f (g v) = g (f v)
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.Comm

/--
info: 'ObeliskPairing.ValueSites.ValueSites.upd_other' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.upd_other

/--
info: ObeliskPairing.ValueSites.ValueSites.upd_other {σ : ObeliskPairing.ValueSites.ValueSites.Cfg} {c c' b : Nat}
  (h : c' ≠ c) : ObeliskPairing.ValueSites.ValueSites.upd σ c b c' = σ c'
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.upd_other

/--
info: 'ObeliskPairing.ValueSites.ValueSites.upd_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.upd_comm

/--
info: ObeliskPairing.ValueSites.ValueSites.upd_comm {σ : ObeliskPairing.ValueSites.ValueSites.Cfg} {c c' b b' : Nat}
  (h : c ≠ c') :
  ObeliskPairing.ValueSites.ValueSites.upd (ObeliskPairing.ValueSites.ValueSites.upd σ c b) c' b' =
    ObeliskPairing.ValueSites.ValueSites.upd (ObeliskPairing.ValueSites.ValueSites.upd σ c' b') c b
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.upd_comm

/--
info: 'ObeliskPairing.ValueSites.ValueSites.munit_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.munit_comm

/--
info: ObeliskPairing.ValueSites.ValueSites.munit_comm {X Y : ObeliskPairing.ValueSites.ValueSites.Site → Prop}
  (hXY : ∀ (s : ObeliskPairing.ValueSites.ValueSites.Site), ¬(X s ∧ Y s)) {c a b c' a' b' : Nat} (ha : X (c, a))
  (hb : X (c, b)) (ha' : Y (c', a')) (hb' : Y (c', b')) :
  ObeliskPairing.ValueSites.ValueSites.Comm (ObeliskPairing.ValueSites.ValueSites.munit c a b)
    (ObeliskPairing.ValueSites.ValueSites.munit c' a' b')
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.munit_comm

/--
info: 'ObeliskPairing.ValueSites.ValueSites.munit_comm_gen' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.munit_comm_gen

/--
info: ObeliskPairing.ValueSites.ValueSites.munit_comm_gen {X Y : ObeliskPairing.ValueSites.ValueSites.Site → Prop}
  (hXY : ∀ (s : ObeliskPairing.ValueSites.ValueSites.Site), ¬(X s ∧ Y s)) {c a b : Nat} (ha : X (c, a)) (hb : X (c, b))
  {g : ObeliskPairing.ValueSites.ValueSites.VOp} (hg : ObeliskPairing.ValueSites.ValueSites.Gen Y g) :
  ObeliskPairing.ValueSites.ValueSites.Comm (ObeliskPairing.ValueSites.ValueSites.munit c a b) g
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.munit_comm_gen

/--
info: 'ObeliskPairing.ValueSites.ValueSites.gen_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.gen_comm

/--
info: ObeliskPairing.ValueSites.ValueSites.gen_comm {X Y : ObeliskPairing.ValueSites.ValueSites.Site → Prop}
  (hXY : ∀ (s : ObeliskPairing.ValueSites.ValueSites.Site), ¬(X s ∧ Y s))
  {f g : ObeliskPairing.ValueSites.ValueSites.VOp} (hf : ObeliskPairing.ValueSites.ValueSites.Gen X f)
  (hg : ObeliskPairing.ValueSites.ValueSites.Gen Y g) : ObeliskPairing.ValueSites.ValueSites.Comm f g
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.gen_comm

/--
info: 'ObeliskPairing.ValueSites.ValueSites.gen_mono' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.gen_mono

/--
info: ObeliskPairing.ValueSites.ValueSites.gen_mono {X Y : ObeliskPairing.ValueSites.ValueSites.Site → Prop}
  (h : ∀ (s : ObeliskPairing.ValueSites.ValueSites.Site), X s → Y s) {f : ObeliskPairing.ValueSites.ValueSites.VOp}
  (hf : ObeliskPairing.ValueSites.ValueSites.Gen X f) : ObeliskPairing.ValueSites.ValueSites.Gen Y f
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.gen_mono

/--
info: 'ObeliskPairing.ValueSites.ValueSites.oBr_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.oBr_disjoint

/--
info: ObeliskPairing.ValueSites.ValueSites.oBr_disjoint {X Y : ObeliskPairing.ValueSites.ValueSites.Site → Prop}
  {f g : ObeliskPairing.ValueSites.ValueSites.VOp} (hf : ObeliskPairing.ValueSites.ValueSites.Gen X f)
  (hg : ObeliskPairing.ValueSites.ValueSites.Gen Y g)
  (h : ∀ (s : ObeliskPairing.ValueSites.ValueSites.Site), ¬(X s ∧ Y s)) :
  ObeliskPairing.ValueSites.ValueSites.oBr f g = ObeliskPairing.ValueSites.ValueSites.oZero
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.oBr_disjoint

/--
info: def ObeliskPairing.ValueSites.ValueSites.unitAlg : ObeliskPairing.ValueSites.ValueSites.LocalAlgebra
  ObeliskPairing.ValueSites.ValueSites.Site ObeliskPairing.ValueSites.ValueSites.VOp :=
{ zero := ObeliskPairing.ValueSites.ValueSites.oZero, add := ObeliskPairing.ValueSites.ValueSites.oAdd,
  br := ObeliskPairing.ValueSites.ValueSites.oBr,
  SuppIn := fun (f : ObeliskPairing.ValueSites.ValueSites.VOp) (X : ObeliskPairing.ValueSites.ValueSites.Site → Prop) =>
    ObeliskPairing.ValueSites.ValueSites.Gen X f,
  mono := ⋯, zero_supp := ⋯, add_supp := ⋯, br_supp := @ObeliskPairing.ValueSites.ValueSites.unitAlg._proof_1,
  br_disjoint := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.unitAlg

/--
info: def ObeliskPairing.ValueSites.ValueSites.swapRow : Nat →
  Nat → Nat → List Nat → ObeliskPairing.ValueSites.ValueSites.VOp → ObeliskPairing.ValueSites.ValueSites.VOp :=
fun (d e a : Nat) (W : List Nat) (acc : ObeliskPairing.ValueSites.ValueSites.VOp) =>
  List.foldr
    (fun (b : Nat) (acc' : ObeliskPairing.ValueSites.ValueSites.VOp) =>
      ObeliskPairing.ValueSites.ValueSites.oAdd
        (ObeliskPairing.ValueSites.ValueSites.oComp (ObeliskPairing.ValueSites.ValueSites.munit d b a)
          (ObeliskPairing.ValueSites.ValueSites.munit e a b))
        acc')
    acc W
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.swapRow

/--
info: def ObeliskPairing.ValueSites.ValueSites.swapOp : Nat → Nat → List Nat → ObeliskPairing.ValueSites.ValueSites.VOp :=
fun (d e : Nat) (W : List Nat) =>
  List.foldr
    (fun (a : Nat) (acc : ObeliskPairing.ValueSites.ValueSites.VOp) =>
      ObeliskPairing.ValueSites.ValueSites.swapRow d e a W acc)
    ObeliskPairing.ValueSites.ValueSites.oZero W
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.swapOp

/--
info: 'ObeliskPairing.ValueSites.ValueSites.swapRow_gen' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.swapRow_gen

/--
info: ObeliskPairing.ValueSites.ValueSites.swapRow_gen {X : ObeliskPairing.ValueSites.ValueSites.Site → Prop} {d e a : Nat}
  (W : List Nat) (hW : ∀ (b : Nat), b ∈ W → X (d, b) ∧ X (e, b)) (ha : X (d, a) ∧ X (e, a))
  {acc : ObeliskPairing.ValueSites.ValueSites.VOp} (hacc : ObeliskPairing.ValueSites.ValueSites.Gen X acc) :
  ObeliskPairing.ValueSites.ValueSites.Gen X (ObeliskPairing.ValueSites.ValueSites.swapRow d e a W acc)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.swapRow_gen

/--
info: 'ObeliskPairing.ValueSites.ValueSites.swapOp_gen' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.swapOp_gen

/--
info: ObeliskPairing.ValueSites.ValueSites.swapOp_gen {X : ObeliskPairing.ValueSites.ValueSites.Site → Prop} {d e : Nat}
  (W : List Nat) (hW : ∀ (b : Nat), b ∈ W → X (d, b) ∧ X (e, b)) :
  ObeliskPairing.ValueSites.ValueSites.Gen X (ObeliskPairing.ValueSites.ValueSites.swapOp d e W)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.swapOp_gen

/--
info: def ObeliskPairing.ValueSites.ValueSites.S23 : ObeliskPairing.ValueSites.ValueSites.VOp :=
ObeliskPairing.ValueSites.ValueSites.swapOp 2 3 [3, 4]
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.S23

/--
info: def ObeliskPairing.ValueSites.ValueSites.S35 : ObeliskPairing.ValueSites.ValueSites.VOp :=
ObeliskPairing.ValueSites.ValueSites.swapOp 3 5 [5, 6]
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.S35

/--
info: 'ObeliskPairing.ValueSites.ValueSites.W23_ok' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.W23_ok

/--
info: ObeliskPairing.ValueSites.ValueSites.W23_ok (b : Nat) :
  b ∈ [3, 4] →
    ObeliskPairing.ValueSites.ValueSites.Supp ObeliskPairing.ValueSites.ValueSites.rho2 2 3 (2, b) ∧
      ObeliskPairing.ValueSites.ValueSites.Supp ObeliskPairing.ValueSites.ValueSites.rho2 2 3 (3, b)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.W23_ok

/--
info: 'ObeliskPairing.ValueSites.ValueSites.W35_ok' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.W35_ok

/--
info: ObeliskPairing.ValueSites.ValueSites.W35_ok (b : Nat) :
  b ∈ [5, 6] →
    ObeliskPairing.ValueSites.ValueSites.Supp ObeliskPairing.ValueSites.ValueSites.rho2 3 5 (3, b) ∧
      ObeliskPairing.ValueSites.ValueSites.Supp ObeliskPairing.ValueSites.ValueSites.rho2 3 5 (5, b)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.W35_ok

/--
info: def ObeliskPairing.ValueSites.ValueSites.Hop : List
  (ObeliskPairing.ValueSites.ValueSites.VOp × (ObeliskPairing.ValueSites.ValueSites.Site → Prop)) :=
[(ObeliskPairing.ValueSites.ValueSites.S23,
    ObeliskPairing.ValueSites.ValueSites.Supp ObeliskPairing.ValueSites.ValueSites.rho2 2 3),
  (ObeliskPairing.ValueSites.ValueSites.S35,
    ObeliskPairing.ValueSites.ValueSites.Supp ObeliskPairing.ValueSites.ValueSites.rho2 3 5)]
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.Hop

/--
info: 'ObeliskPairing.ValueSites.ValueSites.Hop_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.Hop_local

/--
info: ObeliskPairing.ValueSites.ValueSites.Hop_local
  (t : ObeliskPairing.ValueSites.ValueSites.VOp × (ObeliskPairing.ValueSites.ValueSites.Site → Prop)) :
  t ∈ ObeliskPairing.ValueSites.ValueSites.Hop →
    ObeliskPairing.ValueSites.ValueSites.unitAlg.SuppIn t.fst t.snd ∧
      ObeliskPairing.ValueSites.ValueSites.IsLocal
        (ObeliskPairing.ValueSites.ValueSites.adjP ObeliskPairing.ValueSites.ValueSites.rho2
          ObeliskPairing.ValueSites.ValueSites.P235)
        t.snd
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.Hop_local

/--
info: 'ObeliskPairing.ValueSites.ValueSites.S23_S35_commute' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.S23_S35_commute

/--
info: ObeliskPairing.ValueSites.ValueSites.S23_S35_commute :
  ObeliskPairing.ValueSites.ValueSites.oBr ObeliskPairing.ValueSites.ValueSites.S23
      ObeliskPairing.ValueSites.ValueSites.S35 =
    ObeliskPairing.ValueSites.ValueSites.oZero
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.S23_S35_commute

/--
info: def ObeliskPairing.ValueSites.ValueSites.port : ObeliskPairing.ValueSites.ValueSites.VOp :=
ObeliskPairing.ValueSites.ValueSites.munit 2 3 3
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.port

/--
info: 'ObeliskPairing.ValueSites.ValueSites.port_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.port_supp

/--
info: ObeliskPairing.ValueSites.ValueSites.port_supp :
  ObeliskPairing.ValueSites.ValueSites.unitAlg.SuppIn ObeliskPairing.ValueSites.ValueSites.port
    (ObeliskPairing.ValueSites.ValueSites.start ObeliskPairing.ValueSites.ValueSites.rho2 2)
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.port_supp

/--
info: 'ObeliskPairing.ValueSites.ValueSites.op235' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.op235

/--
info: ObeliskPairing.ValueSites.ValueSites.op235 (k : Nat) :
  ObeliskPairing.ValueSites.ValueSites.unitAlg.SuppIn
    (ObeliskPairing.ValueSites.ValueSites.adPow ObeliskPairing.ValueSites.ValueSites.unitAlg
      ObeliskPairing.ValueSites.ValueSites.Hop k ObeliskPairing.ValueSites.ValueSites.port)
    ObeliskPairing.ValueSites.ValueSites.Inv235
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.op235

/--
info: 'ObeliskPairing.ValueSites.ValueSites.op235_commutes_depth5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.op235_commutes_depth5

/--
info: ObeliskPairing.ValueSites.ValueSites.op235_commutes_depth5 (k : Nat) {g : ObeliskPairing.ValueSites.ValueSites.VOp}
  (hg : ObeliskPairing.ValueSites.ValueSites.Gen (fun (s : ObeliskPairing.ValueSites.ValueSites.Site) => s.fst = 5) g) :
  ObeliskPairing.ValueSites.ValueSites.oBr
      (ObeliskPairing.ValueSites.ValueSites.adPow ObeliskPairing.ValueSites.ValueSites.unitAlg
        ObeliskPairing.ValueSites.ValueSites.Hop k ObeliskPairing.ValueSites.ValueSites.port)
      g =
    ObeliskPairing.ValueSites.ValueSites.oZero
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.op235_commutes_depth5

/--
info: def ObeliskPairing.ValueSites.ValueSites.σt : ObeliskPairing.ValueSites.ValueSites.Cfg :=
fun (i : Nat) => if i = 2 then 3 else if i = 3 then 4 else 0
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.σt

/--
info: def ObeliskPairing.ValueSites.ValueSites.vt : ObeliskPairing.ValueSites.ValueSites.Vec :=
fun (τ : ObeliskPairing.ValueSites.ValueSites.Cfg) => if τ 2 = 4 ∧ τ 3 = 3 then 1 else 0
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.vt

/--
info: 'ObeliskPairing.ValueSites.ValueSites.ad_port_value' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.ad_port_value

/--
info: ObeliskPairing.ValueSites.ValueSites.ad_port_value :
  ObeliskPairing.ValueSites.ValueSites.ad ObeliskPairing.ValueSites.ValueSites.unitAlg
      ObeliskPairing.ValueSites.ValueSites.Hop ObeliskPairing.ValueSites.ValueSites.port
      ObeliskPairing.ValueSites.ValueSites.vt ObeliskPairing.ValueSites.ValueSites.σt =
    -1
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.ad_port_value

/--
info: 'ObeliskPairing.ValueSites.ValueSites.ad_port_nonzero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueSites.ValueSites.ad_port_nonzero

/--
info: ObeliskPairing.ValueSites.ValueSites.ad_port_nonzero :
  ObeliskPairing.ValueSites.ValueSites.ad ObeliskPairing.ValueSites.ValueSites.unitAlg
      ObeliskPairing.ValueSites.ValueSites.Hop ObeliskPairing.ValueSites.ValueSites.port ≠
    ObeliskPairing.ValueSites.ValueSites.oZero
-/
#guard_msgs in
#check ObeliskPairing.ValueSites.ValueSites.ad_port_nonzero

/-! ## Obelisk.Readings.Pairing.ValueSites — `Obelisk/Readings/Pairing/ValueSites.lean` -/

/--
info: structure ObeliskPairing.ValueSites.ValueSites.LocalAlgebra (S Op : Type) : Type
number of parameters: 2
fields:
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra.zero : Op
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra.add : Op → Op → Op
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra.br : Op → Op → Op
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra.SuppIn : Op → (S → Prop) → Prop
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra.mono : ∀ {a : Op} {X Y : S → Prop},
      self.SuppIn a X → (∀ (s : S), X s → Y s) → self.SuppIn a Y
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra.zero_supp : ∀ (X : S → Prop), self.SuppIn self.zero X
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra.add_supp : ∀ {a b : Op} {X : S → Prop},
      self.SuppIn a X → self.SuppIn b X → self.SuppIn (self.add a b) X
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra.br_supp : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → self.SuppIn (self.br a b) fun (s : S) => X s ∨ Y s
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra.br_disjoint : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → self.br a b = self.zero
constructor:
  ObeliskPairing.ValueSites.ValueSites.LocalAlgebra.mk {S Op : Type} (zero : Op) (add br : Op → Op → Op)
    (SuppIn : Op → (S → Prop) → Prop)
    (mono : ∀ {a : Op} {X Y : S → Prop}, SuppIn a X → (∀ (s : S), X s → Y s) → SuppIn a Y)
    (zero_supp : ∀ (X : S → Prop), SuppIn zero X)
    (add_supp : ∀ {a b : Op} {X : S → Prop}, SuppIn a X → SuppIn b X → SuppIn (add a b) X)
    (br_supp : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → SuppIn (br a b) fun (s : S) => X s ∨ Y s)
    (br_disjoint : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → br a b = zero) :
    ObeliskPairing.ValueSites.ValueSites.LocalAlgebra S Op
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.LocalAlgebra

/--
info: structure ObeliskPairing.ValueSites.ValueSites.Ratio : Type
number of parameters: 0
fields:
  ObeliskPairing.ValueSites.ValueSites.Ratio.p : Nat
  ObeliskPairing.ValueSites.ValueSites.Ratio.q : Nat
  ObeliskPairing.ValueSites.ValueSites.Ratio.q_pos : 0 < self.q
  ObeliskPairing.ValueSites.ValueSites.Ratio.q_le_p : self.q ≤ self.p
constructor:
  ObeliskPairing.ValueSites.ValueSites.Ratio.mk (p q : Nat) (q_pos : 0 < q) (q_le_p : q ≤ p) :
    ObeliskPairing.ValueSites.ValueSites.Ratio
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.Ratio

/--
info: inductive ObeliskPairing.ValueSites.ValueSites.Gen : (ObeliskPairing.ValueSites.ValueSites.Site → Prop) →
  ObeliskPairing.ValueSites.ValueSites.VOp → Prop
number of parameters: 1
constructors:
ObeliskPairing.ValueSites.ValueSites.Gen.zero : ∀ {X : ObeliskPairing.ValueSites.ValueSites.Site → Prop},
  ObeliskPairing.ValueSites.ValueSites.Gen X ObeliskPairing.ValueSites.ValueSites.oZero
ObeliskPairing.ValueSites.ValueSites.Gen.unit : ∀ {X : ObeliskPairing.ValueSites.ValueSites.Site → Prop} (c a b : Nat),
  X (c, a) → X (c, b) → ObeliskPairing.ValueSites.ValueSites.Gen X (ObeliskPairing.ValueSites.ValueSites.munit c a b)
ObeliskPairing.ValueSites.ValueSites.Gen.add : ∀ {X : ObeliskPairing.ValueSites.ValueSites.Site → Prop}
  {f g : ObeliskPairing.ValueSites.ValueSites.VOp},
  ObeliskPairing.ValueSites.ValueSites.Gen X f →
    ObeliskPairing.ValueSites.ValueSites.Gen X g →
      ObeliskPairing.ValueSites.ValueSites.Gen X (ObeliskPairing.ValueSites.ValueSites.oAdd f g)
ObeliskPairing.ValueSites.ValueSites.Gen.neg : ∀ {X : ObeliskPairing.ValueSites.ValueSites.Site → Prop}
  {f : ObeliskPairing.ValueSites.ValueSites.VOp},
  ObeliskPairing.ValueSites.ValueSites.Gen X f →
    ObeliskPairing.ValueSites.ValueSites.Gen X (ObeliskPairing.ValueSites.ValueSites.oNeg f)
ObeliskPairing.ValueSites.ValueSites.Gen.comp : ∀ {X : ObeliskPairing.ValueSites.ValueSites.Site → Prop}
  {f g : ObeliskPairing.ValueSites.ValueSites.VOp},
  ObeliskPairing.ValueSites.ValueSites.Gen X f →
    ObeliskPairing.ValueSites.ValueSites.Gen X g →
      ObeliskPairing.ValueSites.ValueSites.Gen X (ObeliskPairing.ValueSites.ValueSites.oComp f g)
-/
#guard_msgs in
#print ObeliskPairing.ValueSites.ValueSites.Gen
