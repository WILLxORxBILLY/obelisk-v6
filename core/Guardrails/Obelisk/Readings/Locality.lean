import Obelisk.Readings.Locality

/-! # Guard entries for `Obelisk.Readings.Locality`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Reading: a local Hamiltonian (adds a Hamiltonian and a touching relation) — `Obelisk/Readings/Locality.lean` -/

/--
info: structure Obelisk.Readings.Locality.LocalAlgebra (S Op : Type) : Type
number of parameters: 2
fields:
  Obelisk.Readings.Locality.LocalAlgebra.zero : Op
  Obelisk.Readings.Locality.LocalAlgebra.add : Op → Op → Op
  Obelisk.Readings.Locality.LocalAlgebra.br : Op → Op → Op
  Obelisk.Readings.Locality.LocalAlgebra.SuppIn : Op → (S → Prop) → Prop
  Obelisk.Readings.Locality.LocalAlgebra.mono : ∀ {a : Op} {X Y : S → Prop},
      self.SuppIn a X → (∀ (s : S), X s → Y s) → self.SuppIn a Y
  Obelisk.Readings.Locality.LocalAlgebra.zero_supp : ∀ (X : S → Prop), self.SuppIn self.zero X
  Obelisk.Readings.Locality.LocalAlgebra.add_supp : ∀ {a b : Op} {X : S → Prop},
      self.SuppIn a X → self.SuppIn b X → self.SuppIn (self.add a b) X
  Obelisk.Readings.Locality.LocalAlgebra.br_supp : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → self.SuppIn (self.br a b) fun (s : S) => X s ∨ Y s
  Obelisk.Readings.Locality.LocalAlgebra.br_disjoint : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → self.br a b = self.zero
constructor:
  Obelisk.Readings.Locality.LocalAlgebra.mk {S Op : Type} (zero : Op) (add br : Op → Op → Op)
    (SuppIn : Op → (S → Prop) → Prop)
    (mono : ∀ {a : Op} {X Y : S → Prop}, SuppIn a X → (∀ (s : S), X s → Y s) → SuppIn a Y)
    (zero_supp : ∀ (X : S → Prop), SuppIn zero X)
    (add_supp : ∀ {a b : Op} {X : S → Prop}, SuppIn a X → SuppIn b X → SuppIn (add a b) X)
    (br_supp : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → SuppIn (br a b) fun (s : S) => X s ∨ Y s)
    (br_disjoint : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → br a b = zero) :
    Obelisk.Readings.Locality.LocalAlgebra S Op
-/
#guard_msgs in
#print Obelisk.Readings.Locality.LocalAlgebra

/--
info: def Obelisk.Readings.Locality.nbhd : {S : Type} → (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) (s : S) => X s ∨ ∃ (t : S), X t ∧ adj t s
-/
#guard_msgs in
#print Obelisk.Readings.Locality.nbhd

/--
info: equations:
@[backward_defeq] theorem Obelisk.Readings.Locality.ball.eq_1 : ∀ {S : Type} (adj : S → S → Prop) (x : S → Prop),
  Obelisk.Readings.Locality.ball adj 0 x = x
@[backward_defeq] theorem Obelisk.Readings.Locality.ball.eq_2 : ∀ {S : Type} (adj : S → S → Prop) (x : S → Prop)
  (k : Nat),
  Obelisk.Readings.Locality.ball adj k.succ x =
    Obelisk.Readings.Locality.nbhd adj (Obelisk.Readings.Locality.ball adj k x)
-/
#guard_msgs in
#print equations Obelisk.Readings.Locality.ball

/--
info: def Obelisk.Readings.Locality.IsLocal : {S : Type} → (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => ∀ (s t : S), T s → T t → s = t ∨ adj s t
-/
#guard_msgs in
#print Obelisk.Readings.Locality.IsLocal

/--
info: def Obelisk.Readings.Locality.ad : {S Op : Type} →
  Obelisk.Readings.Locality.LocalAlgebra S Op → List (Op × (S → Prop)) → Op → Op :=
fun {S Op : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (a : Op) =>
  List.foldr (fun (t : Op × (S → Prop)) (acc : Op) => A.add (A.br t.fst a) acc) A.zero H
-/
#guard_msgs in
#print Obelisk.Readings.Locality.ad

/--
info: equations:
@[backward_defeq] theorem Obelisk.Readings.Locality.adPow.eq_1 : ∀ {S Op : Type}
  (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (x : Op),
  Obelisk.Readings.Locality.adPow A H 0 x = x
@[backward_defeq] theorem Obelisk.Readings.Locality.adPow.eq_2 : ∀ {S Op : Type}
  (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (x : Op) (k : Nat),
  Obelisk.Readings.Locality.adPow A H k.succ x =
    Obelisk.Readings.Locality.ad A H (Obelisk.Readings.Locality.adPow A H k x)
-/
#guard_msgs in
#print equations Obelisk.Readings.Locality.adPow

/--
info: 'Obelisk.Readings.Locality.ad_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.ad_supp

/--
info: Obelisk.Readings.Locality.ad_supp {S Op : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (adj : S → S → Prop)
  (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal adj t.snd) (a : Op)
  (X : S → Prop) (ha : A.SuppIn a X) :
  A.SuppIn (Obelisk.Readings.Locality.ad A H a) (Obelisk.Readings.Locality.nbhd adj X)
-/
#guard_msgs in
#check Obelisk.Readings.Locality.ad_supp

/--
info: 'Obelisk.Readings.Locality.adPow_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.adPow_supp

/--
info: Obelisk.Readings.Locality.adPow_supp {S Op : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal adj t.snd) (a : Op)
  (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (Obelisk.Readings.Locality.adPow A H k a) (Obelisk.Readings.Locality.ball adj k X)
-/
#guard_msgs in
#check Obelisk.Readings.Locality.adPow_supp

/--
info: 'Obelisk.Readings.Locality.outside_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.outside_cone_commutes

/--
info: Obelisk.Readings.Locality.outside_cone_commutes {S Op : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal adj t.snd) (a b : Op)
  (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (s : S), ¬(Obelisk.Readings.Locality.ball adj k X s ∧ Y s)) :
  A.br (Obelisk.Readings.Locality.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check Obelisk.Readings.Locality.outside_cone_commutes

/--
info: 'Obelisk.Readings.Locality.ball_mono' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.ball_mono

/--
info: Obelisk.Readings.Locality.ball_mono {S : Type} (adj : S → S → Prop) (X : S → Prop) {k K : Nat} :
  k ≤ K → ∀ (s : S), Obelisk.Readings.Locality.ball adj k X s → Obelisk.Readings.Locality.ball adj K X s
-/
#guard_msgs in
#check Obelisk.Readings.Locality.ball_mono

/--
info: 'Obelisk.Readings.Locality.cone_spectator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.cone_spectator

/--
info: Obelisk.Readings.Locality.cone_spectator {S Op St : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal adj t.snd)
  (read : St → Op → Int) (ψ φ : St) (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
  (hagree : ∀ (b : Op), A.SuppIn b (Obelisk.Readings.Locality.ball adj K X) → read ψ b = read φ b) (k : Nat) :
  k ≤ K → read ψ (Obelisk.Readings.Locality.adPow A H k a) = read φ (Obelisk.Readings.Locality.adPow A H k a)
-/
#guard_msgs in
#check Obelisk.Readings.Locality.cone_spectator

/--
info: equations:
@[backward_defeq] theorem Obelisk.Readings.Locality.transcript.eq_1 : ∀ {S Op St : Type}
  (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (read : St → Op → Int) (ψ : St)
  (a : Op), Obelisk.Readings.Locality.transcript A H read ψ a 0 = [read ψ a]
@[backward_defeq] theorem Obelisk.Readings.Locality.transcript.eq_2 : ∀ {S Op St : Type}
  (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (read : St → Op → Int) (ψ : St)
  (a : Op) (k : Nat),
  Obelisk.Readings.Locality.transcript A H read ψ a k.succ =
    Obelisk.Readings.Locality.transcript A H read ψ a k ++ [read ψ (Obelisk.Readings.Locality.adPow A H (k + 1) a)]
-/
#guard_msgs in
#print equations Obelisk.Readings.Locality.transcript

/--
info: 'Obelisk.Readings.Locality.transcript_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.transcript_eq

/--
info: Obelisk.Readings.Locality.transcript_eq {S Op St : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal adj t.snd)
  (read : St → Op → Int) (ψ φ : St) (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
  (hagree : ∀ (b : Op), A.SuppIn b (Obelisk.Readings.Locality.ball adj K X) → read ψ b = read φ b) (k : Nat) :
  k ≤ K → Obelisk.Readings.Locality.transcript A H read ψ a k = Obelisk.Readings.Locality.transcript A H read φ a k
-/
#guard_msgs in
#check Obelisk.Readings.Locality.transcript_eq
