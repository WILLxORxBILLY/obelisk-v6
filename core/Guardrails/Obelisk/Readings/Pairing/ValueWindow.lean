import Obelisk.Readings.Pairing.ValueWindow

/-! # Guard entries for `Obelisk.Readings.Pairing.ValueWindow`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/ValueWindow.lean` -/

/--
info: def ObeliskPairing.ValueWindow.Locality.nbhd : {S : Type} → (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) (s : S) => X s ∨ ∃ (t : S), X t ∧ adj t s
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.Locality.nbhd

/--
info: def ObeliskPairing.ValueWindow.Locality.ball : {S : Type} → (S → S → Prop) → Nat → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (x : Nat) (x_1 : S → Prop) =>
  Nat.brecOn (motive := fun (x : Nat) => (S → Prop) → S → Prop) x (ObeliskPairing.ValueWindow.Locality.ball._f adj) x_1
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.Locality.ball

/--
info: def ObeliskPairing.ValueWindow.Locality.IsLocal : {S : Type} → (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => ∀ (s t : S), T s → T t → s = t ∨ adj s t
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.Locality.IsLocal

/--
info: def ObeliskPairing.ValueWindow.Locality.ad : {S Op : Type} →
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra S Op → List (Op × (S → Prop)) → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.ValueWindow.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (a : Op) =>
  List.foldr (fun (t : Op × (S → Prop)) (acc : Op) => A.add (A.br t.fst a) acc) A.zero H
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.Locality.ad

/--
info: def ObeliskPairing.ValueWindow.Locality.adPow : {S Op : Type} →
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra S Op → List (Op × (S → Prop)) → Nat → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.ValueWindow.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (x : Nat)
    (x_1 : Op) =>
  Nat.brecOn (motive := fun (x : Nat) => Op → Op) x (ObeliskPairing.ValueWindow.Locality.adPow._f A H) x_1
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.Locality.adPow

/--
info: 'ObeliskPairing.ValueWindow.Locality.ad_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.Locality.ad_supp

/--
info: ObeliskPairing.ValueWindow.Locality.ad_supp {S Op : Type} (A : ObeliskPairing.ValueWindow.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.ValueWindow.Locality.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) :
  A.SuppIn (ObeliskPairing.ValueWindow.Locality.ad A H a) (ObeliskPairing.ValueWindow.Locality.nbhd adj X)
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.Locality.ad_supp

/--
info: 'ObeliskPairing.ValueWindow.Locality.adPow_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.Locality.adPow_supp

/--
info: ObeliskPairing.ValueWindow.Locality.adPow_supp {S Op : Type} (A : ObeliskPairing.ValueWindow.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.ValueWindow.Locality.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (ObeliskPairing.ValueWindow.Locality.adPow A H k a) (ObeliskPairing.ValueWindow.Locality.ball adj k X)
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.Locality.adPow_supp

/--
info: 'ObeliskPairing.ValueWindow.Locality.outside_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.Locality.outside_cone_commutes

/--
info: ObeliskPairing.ValueWindow.Locality.outside_cone_commutes {S Op : Type}
  (A : ObeliskPairing.ValueWindow.Locality.LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.ValueWindow.Locality.IsLocal adj t.snd)
  (a b : Op) (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (s : S), ¬(ObeliskPairing.ValueWindow.Locality.ball adj k X s ∧ Y s)) :
  A.br (ObeliskPairing.ValueWindow.Locality.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.Locality.outside_cone_commutes

/--
info: def ObeliskPairing.ValueWindow.ValueWindow.Adm : ObeliskPairing.ValueWindow.ValueWindow.Ratio → Nat → Nat → Prop :=
fun (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio) (d y : Nat) => d ≤ y ∧ r.q * y ≤ r.p * d
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.ValueWindow.Adm

/--
info: def ObeliskPairing.ValueWindow.ValueWindow.touches : ObeliskPairing.ValueWindow.ValueWindow.Ratio → Nat → Nat → Prop :=
fun (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio) (x u : Nat) => r.q * x ≤ r.p * u ∧ r.q * u ≤ r.p * x
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.ValueWindow.touches

/--
info: def ObeliskPairing.ValueWindow.ValueWindow.LegalSwap : ObeliskPairing.ValueWindow.ValueWindow.Ratio →
  Nat → Nat → Prop :=
fun (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio) (d e : Nat) =>
  ∃ (a : Nat),
    ∃ (b : Nat),
      a ≠ b ∧
        ObeliskPairing.ValueWindow.ValueWindow.Adm r d a ∧
          ObeliskPairing.ValueWindow.ValueWindow.Adm r e b ∧
            ObeliskPairing.ValueWindow.ValueWindow.Adm r d b ∧ ObeliskPairing.ValueWindow.ValueWindow.Adm r e a
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.ValueWindow.LegalSwap

/--
info: def ObeliskPairing.ValueWindow.ValueWindow.Window : ObeliskPairing.ValueWindow.ValueWindow.Ratio → Nat → Nat → Prop :=
fun (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio) (d e : Nat) =>
  r.q * (d + 1) ≤ r.p * e ∧ r.q * (e + 1) ≤ r.p * d ∧ r.q * (d + 1) ≤ r.p * d ∧ r.q * (e + 1) ≤ r.p * e
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.ValueWindow.Window

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.qmono' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.qmono

/--
info: ObeliskPairing.ValueWindow.ValueWindow.qmono (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio) {a b : Nat}
  (h : a ≤ b) : r.q * a ≤ r.q * b
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.qmono

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.legal_to_window' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.legal_to_window

/--
info: ObeliskPairing.ValueWindow.ValueWindow.legal_to_window (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio) (d e : Nat)
  (h : ObeliskPairing.ValueWindow.ValueWindow.LegalSwap r d e) : ObeliskPairing.ValueWindow.ValueWindow.Window r d e
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.legal_to_window

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.window_to_legal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.window_to_legal

/--
info: ObeliskPairing.ValueWindow.ValueWindow.window_to_legal (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio) (d e : Nat)
  (h : ObeliskPairing.ValueWindow.ValueWindow.Window r d e) : ObeliskPairing.ValueWindow.ValueWindow.LegalSwap r d e
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.window_to_legal

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.legal_iff_window' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.legal_iff_window

/--
info: ObeliskPairing.ValueWindow.ValueWindow.legal_iff_window (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio) (d e : Nat) :
  ObeliskPairing.ValueWindow.ValueWindow.LegalSwap r d e ↔ ObeliskPairing.ValueWindow.ValueWindow.Window r d e
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.legal_iff_window

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.window_touches' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.window_touches

/--
info: ObeliskPairing.ValueWindow.ValueWindow.window_touches (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio) {d e : Nat}
  (h : ObeliskPairing.ValueWindow.ValueWindow.Window r d e) : ObeliskPairing.ValueWindow.ValueWindow.touches r d e
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.window_touches

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.relay_needs_touch' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.relay_needs_touch

/--
info: ObeliskPairing.ValueWindow.ValueWindow.relay_needs_touch (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio)
  (d e f y : Nat) (hd : ObeliskPairing.ValueWindow.ValueWindow.Adm r d y)
  (_he : ObeliskPairing.ValueWindow.ValueWindow.Adm r e y) (hf : ObeliskPairing.ValueWindow.ValueWindow.Adm r f y) :
  ObeliskPairing.ValueWindow.ValueWindow.touches r d f
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.relay_needs_touch

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.window_symm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.window_symm

/--
info: ObeliskPairing.ValueWindow.ValueWindow.window_symm (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio) {d e : Nat}
  (h : ObeliskPairing.ValueWindow.ValueWindow.Window r d e) : ObeliskPairing.ValueWindow.ValueWindow.Window r e d
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.window_symm

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.swap_local' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.swap_local

/--
info: ObeliskPairing.ValueWindow.ValueWindow.swap_local (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio) (d e : Nat)
  (h : ObeliskPairing.ValueWindow.ValueWindow.Window r d e) :
  ObeliskPairing.ValueWindow.Locality.IsLocal (ObeliskPairing.ValueWindow.ValueWindow.Window r) fun (s : Nat) =>
    s = d ∨ s = e
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.swap_local

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.window_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.window_cone

/--
info: ObeliskPairing.ValueWindow.ValueWindow.window_cone {Op : Type} (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio)
  (A : ObeliskPairing.ValueWindow.Locality.LocalAlgebra Nat Op) (H : List (Op × (Nat → Prop)))
  (hH :
    ∀ (t : Op × (Nat → Prop)),
      t ∈ H →
        A.SuppIn t.fst t.snd ∧
          ObeliskPairing.ValueWindow.Locality.IsLocal (ObeliskPairing.ValueWindow.ValueWindow.Window r) t.snd)
  (a : Op) (X : Nat → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (ObeliskPairing.ValueWindow.Locality.adPow A H k a)
    (ObeliskPairing.ValueWindow.Locality.ball (ObeliskPairing.ValueWindow.ValueWindow.Window r) k X)
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.window_cone

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.window_ball_sub_touch_ball' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.window_ball_sub_touch_ball

/--
info: ObeliskPairing.ValueWindow.ValueWindow.window_ball_sub_touch_ball (r : ObeliskPairing.ValueWindow.ValueWindow.Ratio)
  (X : Nat → Prop) (k s : Nat) :
  ObeliskPairing.ValueWindow.Locality.ball (ObeliskPairing.ValueWindow.ValueWindow.Window r) k X s →
    ObeliskPairing.ValueWindow.Locality.ball (ObeliskPairing.ValueWindow.ValueWindow.touches r) k X s
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.window_ball_sub_touch_ball

/--
info: def ObeliskPairing.ValueWindow.ValueWindow.rho2 : ObeliskPairing.ValueWindow.ValueWindow.Ratio :=
{ p := 2, q := 1, q_pos := ObeliskPairing.ValueWindow.ValueWindow.rho2._proof_1,
  q_le_p := ObeliskPairing.ValueWindow.ValueWindow.rho2._proof_2 }
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.ValueWindow.rho2

/--
info: def ObeliskPairing.ValueWindow.ValueWindow.rho3 : ObeliskPairing.ValueWindow.ValueWindow.Ratio :=
{ p := 3, q := 1, q_pos := ObeliskPairing.ValueWindow.ValueWindow.rho2._proof_1,
  q_le_p := ObeliskPairing.ValueWindow.ValueWindow.rho3._proof_1 }
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.ValueWindow.rho3

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.w_2_3' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.w_2_3

/--
info: ObeliskPairing.ValueWindow.ValueWindow.w_2_3 :
  ObeliskPairing.ValueWindow.ValueWindow.Window ObeliskPairing.ValueWindow.ValueWindow.rho2 2 3
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.w_2_3

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.w_3_5' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.w_3_5

/--
info: ObeliskPairing.ValueWindow.ValueWindow.w_3_5 :
  ObeliskPairing.ValueWindow.ValueWindow.Window ObeliskPairing.ValueWindow.ValueWindow.rho2 3 5
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.w_3_5

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.nw_2_5' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.nw_2_5

/--
info: ObeliskPairing.ValueWindow.ValueWindow.nw_2_5 :
  ¬ObeliskPairing.ValueWindow.ValueWindow.Window ObeliskPairing.ValueWindow.ValueWindow.rho2 2 5
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.nw_2_5

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.t_1_3' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.t_1_3

/--
info: ObeliskPairing.ValueWindow.ValueWindow.t_1_3 :
  ObeliskPairing.ValueWindow.ValueWindow.touches ObeliskPairing.ValueWindow.ValueWindow.rho3 1 3
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.t_1_3

/--
info: 'ObeliskPairing.ValueWindow.ValueWindow.nw_1_3' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.ValueWindow.ValueWindow.nw_1_3

/--
info: ObeliskPairing.ValueWindow.ValueWindow.nw_1_3 :
  ¬ObeliskPairing.ValueWindow.ValueWindow.Window ObeliskPairing.ValueWindow.ValueWindow.rho3 1 3
-/
#guard_msgs in
#check ObeliskPairing.ValueWindow.ValueWindow.nw_1_3

/-! ## Obelisk.Readings.Pairing.ValueWindow — `Obelisk/Readings/Pairing/ValueWindow.lean` -/

/--
info: structure ObeliskPairing.ValueWindow.Locality.LocalAlgebra (S Op : Type) : Type
number of parameters: 2
fields:
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra.zero : Op
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra.add : Op → Op → Op
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra.br : Op → Op → Op
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra.SuppIn : Op → (S → Prop) → Prop
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra.mono : ∀ {a : Op} {X Y : S → Prop},
      self.SuppIn a X → (∀ (s : S), X s → Y s) → self.SuppIn a Y
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra.zero_supp : ∀ (X : S → Prop), self.SuppIn self.zero X
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra.add_supp : ∀ {a b : Op} {X : S → Prop},
      self.SuppIn a X → self.SuppIn b X → self.SuppIn (self.add a b) X
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra.br_supp : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → self.SuppIn (self.br a b) fun (s : S) => X s ∨ Y s
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra.br_disjoint : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → self.br a b = self.zero
constructor:
  ObeliskPairing.ValueWindow.Locality.LocalAlgebra.mk {S Op : Type} (zero : Op) (add br : Op → Op → Op)
    (SuppIn : Op → (S → Prop) → Prop)
    (mono : ∀ {a : Op} {X Y : S → Prop}, SuppIn a X → (∀ (s : S), X s → Y s) → SuppIn a Y)
    (zero_supp : ∀ (X : S → Prop), SuppIn zero X)
    (add_supp : ∀ {a b : Op} {X : S → Prop}, SuppIn a X → SuppIn b X → SuppIn (add a b) X)
    (br_supp : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → SuppIn (br a b) fun (s : S) => X s ∨ Y s)
    (br_disjoint : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → br a b = zero) :
    ObeliskPairing.ValueWindow.Locality.LocalAlgebra S Op
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.Locality.LocalAlgebra

/--
info: structure ObeliskPairing.ValueWindow.ValueWindow.Ratio : Type
number of parameters: 0
fields:
  ObeliskPairing.ValueWindow.ValueWindow.Ratio.p : Nat
  ObeliskPairing.ValueWindow.ValueWindow.Ratio.q : Nat
  ObeliskPairing.ValueWindow.ValueWindow.Ratio.q_pos : 0 < self.q
  ObeliskPairing.ValueWindow.ValueWindow.Ratio.q_le_p : self.q ≤ self.p
constructor:
  ObeliskPairing.ValueWindow.ValueWindow.Ratio.mk (p q : Nat) (q_pos : 0 < q) (q_le_p : q ≤ p) :
    ObeliskPairing.ValueWindow.ValueWindow.Ratio
-/
#guard_msgs in
#print ObeliskPairing.ValueWindow.ValueWindow.Ratio
