import Obelisk.Readings.Dynamics.Interface

/-! # Guard entries for `Obelisk.Readings.Dynamics.Interface`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.Interface — `core/Obelisk/Readings/Dynamics/Interface.lean` -/

/--
info: structure Obelisk.Readings.Dynamics.Interface.Component (S A O : Type) : Type
number of parameters: 3
fields:
  Obelisk.Readings.Dynamics.Interface.Component.allowed : S → A → Bool
  Obelisk.Readings.Dynamics.Interface.Component.upd : S → A → S
  Obelisk.Readings.Dynamics.Interface.Component.out : S → O
constructor:
  Obelisk.Readings.Dynamics.Interface.Component.mk {S A O : Type} (allowed : S → A → Bool) (upd : S → A → S)
    (out : S → O) : Obelisk.Readings.Dynamics.Interface.Component S A O
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Component

/--
info: def Obelisk.Readings.Dynamics.Interface.Component.next : {S A O : Type} →
  Obelisk.Readings.Dynamics.Interface.Component S A O → S → A → S :=
fun {S A O : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (s : S) (a : A) =>
  if C.allowed s a = true then C.upd s a else s
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Component.next

/--
info: def Obelisk.Readings.Dynamics.Interface.Component.view : {S A O : Type} →
  Obelisk.Readings.Dynamics.Interface.Component S A O → S → O × (A → Bool) :=
fun {S A O : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (s : S) => (C.out s, C.allowed s)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Component.view

/--
info: def Obelisk.Readings.Dynamics.Interface.Component.run : {S A O : Type} →
  Obelisk.Readings.Dynamics.Interface.Component S A O → S → List A → S :=
fun {S A O : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (x : S) (x_1 : List A) =>
  List.brecOn (motive := fun (x : List A) => S → S) x_1 (Obelisk.Readings.Dynamics.Interface.Component.run._f C) x
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Component.run

/--
info: def Obelisk.Readings.Dynamics.Interface.Component.Equiv : {S A O : Type} →
  Obelisk.Readings.Dynamics.Interface.Component S A O → S → S → Prop :=
fun {S A O : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (s t : S) =>
  ∀ (w : List A), C.view (C.run s w) = C.view (C.run t w)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Component.Equiv

/--
info: structure Obelisk.Readings.Dynamics.Interface.Component.Represents {S S' A O : Type}
  (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (C' : Obelisk.Readings.Dynamics.Interface.Component S' A O)
  (h : S → S') : Prop
number of parameters: 7
fields:
  Obelisk.Readings.Dynamics.Interface.Component.Represents.out : ∀ (s : S), C'.out (h s) = C.out s
  Obelisk.Readings.Dynamics.Interface.Component.Represents.allowed : ∀ (s : S), C'.allowed (h s) = C.allowed s
  Obelisk.Readings.Dynamics.Interface.Component.Represents.step : ∀ (s : S) (a : A), h (C.next s a) = C'.next (h s) a
constructor:
  Obelisk.Readings.Dynamics.Interface.Component.Represents.mk {S S' A O : Type}
    {C : Obelisk.Readings.Dynamics.Interface.Component S A O}
    {C' : Obelisk.Readings.Dynamics.Interface.Component S' A O} {h : S → S'} (out : ∀ (s : S), C'.out (h s) = C.out s)
    (allowed : ∀ (s : S), C'.allowed (h s) = C.allowed s) (step : ∀ (s : S) (a : A), h (C.next s a) = C'.next (h s) a) :
    C.Represents C' h
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Component.Represents

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.Represents.view' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.Represents.view

/--
info: Obelisk.Readings.Dynamics.Interface.Component.Represents.view {S S' A O : Type}
  {C : Obelisk.Readings.Dynamics.Interface.Component S A O} {C' : Obelisk.Readings.Dynamics.Interface.Component S' A O}
  {h : S → S'} (hr : C.Represents C' h) (s : S) : C'.view (h s) = C.view s
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.Represents.view

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.Represents.run' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.Represents.run

/--
info: Obelisk.Readings.Dynamics.Interface.Component.Represents.run {S S' A O : Type}
  {C : Obelisk.Readings.Dynamics.Interface.Component S A O} {C' : Obelisk.Readings.Dynamics.Interface.Component S' A O}
  {h : S → S'} (hr : C.Represents C' h) (s : S) (w : List A) : h (C.run s w) = C'.run (h s) w
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.Represents.run

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.represents_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.represents_equiv

/--
info: Obelisk.Readings.Dynamics.Interface.Component.represents_equiv {S S' A O : Type}
  {C : Obelisk.Readings.Dynamics.Interface.Component S A O} {C' : Obelisk.Readings.Dynamics.Interface.Component S' A O}
  {h : S → S'} (hr : C.Represents C' h) (s t : S) (hst : h s = h t) : C.Equiv s t
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.represents_equiv

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.equiv_view' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.equiv_view

/--
info: Obelisk.Readings.Dynamics.Interface.Component.equiv_view {S A O : Type}
  {C : Obelisk.Readings.Dynamics.Interface.Component S A O} {s t : S} (h : C.Equiv s t) : C.view s = C.view t
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.equiv_view

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.equiv_next' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.equiv_next

/--
info: Obelisk.Readings.Dynamics.Interface.Component.equiv_next {S A O : Type}
  {C : Obelisk.Readings.Dynamics.Interface.Component S A O} {s t : S} (h : C.Equiv s t) (a : A) :
  C.Equiv (C.next s a) (C.next t a)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.equiv_next

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.equiv_refl' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.equiv_refl

/--
info: Obelisk.Readings.Dynamics.Interface.Component.equiv_refl {S A O : Type}
  (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (s : S) : C.Equiv s s
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.equiv_refl

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.equiv_symm' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.equiv_symm

/--
info: Obelisk.Readings.Dynamics.Interface.Component.equiv_symm {S A O : Type}
  {C : Obelisk.Readings.Dynamics.Interface.Component S A O} {s t : S} (h : C.Equiv s t) : C.Equiv t s
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.equiv_symm

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.equiv_trans' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.equiv_trans

/--
info: Obelisk.Readings.Dynamics.Interface.Component.equiv_trans {S A O : Type}
  {C : Obelisk.Readings.Dynamics.Interface.Component S A O} {s t u : S} (h₁ : C.Equiv s t) (h₂ : C.Equiv t u) :
  C.Equiv s u
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.equiv_trans

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.equiv_coarsest' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.equiv_coarsest

/--
info: Obelisk.Readings.Dynamics.Interface.Component.equiv_coarsest {S A O : Type}
  (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (R : S → S → Prop)
  (hv : ∀ (s t : S), R s t → C.view s = C.view t) (hn : ∀ (s t : S) (a : A), R s t → R (C.next s a) (C.next t a))
  (s t : S) (h : R s t) : C.Equiv s t
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.equiv_coarsest

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.allowed_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.allowed_eq

/--
info: Obelisk.Readings.Dynamics.Interface.Component.allowed_eq {S A O : Type}
  {C : Obelisk.Readings.Dynamics.Interface.Component S A O} {s t : S} (h : C.Equiv s t) : C.allowed s = C.allowed t
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.allowed_eq

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.out_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.out_eq

/--
info: Obelisk.Readings.Dynamics.Interface.Component.out_eq {S A O : Type}
  {C : Obelisk.Readings.Dynamics.Interface.Component S A O} {s t : S} (h : C.Equiv s t) : C.out s = C.out t
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.out_eq

/--
info: def Obelisk.Readings.Dynamics.Interface.Component.Q : {S A O : Type} →
  Obelisk.Readings.Dynamics.Interface.Component S A O → Type :=
fun {S A O : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O) => Quot C.Equiv
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Component.Q

/--
info: def Obelisk.Readings.Dynamics.Interface.Component.quotient : {S A O : Type} →
  (C : Obelisk.Readings.Dynamics.Interface.Component S A O) → Obelisk.Readings.Dynamics.Interface.Component C.Q A O :=
fun {S A O : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O) =>
  { allowed := fun (q : C.Q) (a : A) => Quot.lift (fun (s : S) => C.allowed s a) ⋯ q,
    upd := fun (q : C.Q) (a : A) => Quot.lift (fun (s : S) => Quot.mk C.Equiv (C.next s a)) ⋯ q,
    out := fun (q : C.Q) => Quot.lift C.out ⋯ q }
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Component.quotient

/--
info: 'Obelisk.Readings.Dynamics.Interface.Component.quotient_represents' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.Component.quotient_represents

/--
info: Obelisk.Readings.Dynamics.Interface.Component.quotient_represents {S A O : Type}
  (C : Obelisk.Readings.Dynamics.Interface.Component S A O) : C.Represents C.quotient (Quot.mk C.Equiv)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.Component.quotient_represents

/--
info: structure Obelisk.Readings.Dynamics.Interface.Env (E U A O G : Type) : Type
number of parameters: 5
fields:
  Obelisk.Readings.Dynamics.Interface.Env.step : E → U → O × (A → Bool) → E × Option A
  Obelisk.Readings.Dynamics.Interface.Env.obs : E → O × (A → Bool) → G
constructor:
  Obelisk.Readings.Dynamics.Interface.Env.mk {E U A O G : Type} (step : E → U → O × (A → Bool) → E × Option A)
    (obs : E → O × (A → Bool) → G) : Obelisk.Readings.Dynamics.Interface.Env E U A O G
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Env

/--
info: def Obelisk.Readings.Dynamics.Interface.Component.apply : {S A O : Type} →
  Obelisk.Readings.Dynamics.Interface.Component S A O → S → Option A → S :=
fun {S A O : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (s : S) (x : Option A) =>
  match x with
  | none => s
  | some a => C.next s a
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Component.apply

/--
info: def Obelisk.Readings.Dynamics.Interface.sysStep : {S E U A O G : Type} →
  Obelisk.Readings.Dynamics.Interface.Component S A O →
    Obelisk.Readings.Dynamics.Interface.Env E U A O G → S × E → U → S × E :=
fun {S E U A O G : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O)
    (env : Obelisk.Readings.Dynamics.Interface.Env E U A O G) (x : S × E) (u : U) =>
  (C.apply x.fst (env.step x.snd u (C.view x.fst)).snd, (env.step x.snd u (C.view x.fst)).fst)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.sysStep

/--
info: def Obelisk.Readings.Dynamics.Interface.sysRun : {S E U A O G : Type} →
  Obelisk.Readings.Dynamics.Interface.Component S A O →
    Obelisk.Readings.Dynamics.Interface.Env E U A O G → S × E → List U → S × E :=
fun {S E U A O G : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O)
    (env : Obelisk.Readings.Dynamics.Interface.Env E U A O G) (x : S × E) (x_1 : List U) =>
  List.brecOn (motive := fun (x : List U) => S × E → S × E) x_1 (Obelisk.Readings.Dynamics.Interface.sysRun._f C env) x
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.sysRun

/--
info: def Obelisk.Readings.Dynamics.Interface.sysObs : {S E U A O G : Type} →
  Obelisk.Readings.Dynamics.Interface.Component S A O → Obelisk.Readings.Dynamics.Interface.Env E U A O G → S × E → G :=
fun {S E U A O G : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O)
    (env : Obelisk.Readings.Dynamics.Interface.Env E U A O G) (x : S × E) =>
  env.obs x.snd (C.view x.fst)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.sysObs

/--
info: 'Obelisk.Readings.Dynamics.Interface.run_map' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.run_map

/--
info: Obelisk.Readings.Dynamics.Interface.run_map {S S' E U A O G : Type}
  {C : Obelisk.Readings.Dynamics.Interface.Component S A O} {C' : Obelisk.Readings.Dynamics.Interface.Component S' A O}
  {h : S → S'} (hr : C.Represents C' h) (env : Obelisk.Readings.Dynamics.Interface.Env E U A O G) (us : List U) (s : S)
  (e : E) :
  Obelisk.Readings.Dynamics.Interface.sysRun C' env (h s, e) us =
    (h (Obelisk.Readings.Dynamics.Interface.sysRun C env (s, e) us).fst,
      (Obelisk.Readings.Dynamics.Interface.sysRun C env (s, e) us).snd)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.run_map

/--
info: 'Obelisk.Readings.Dynamics.Interface.compose_valid' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.compose_valid

/--
info: Obelisk.Readings.Dynamics.Interface.compose_valid {S S' E U A O G : Type}
  {C : Obelisk.Readings.Dynamics.Interface.Component S A O} {C' : Obelisk.Readings.Dynamics.Interface.Component S' A O}
  {h : S → S'} (hr : C.Represents C' h) (env : Obelisk.Readings.Dynamics.Interface.Env E U A O G) (us : List U) (s : S)
  (e : E) :
  Obelisk.Readings.Dynamics.Interface.sysObs C' env (Obelisk.Readings.Dynamics.Interface.sysRun C' env (h s, e) us) =
    Obelisk.Readings.Dynamics.Interface.sysObs C env (Obelisk.Readings.Dynamics.Interface.sysRun C env (s, e) us)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.compose_valid

/--
info: 'Obelisk.Readings.Dynamics.Interface.quotient_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.quotient_valid

/--
info: Obelisk.Readings.Dynamics.Interface.quotient_valid {S E U A O G : Type}
  (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (env : Obelisk.Readings.Dynamics.Interface.Env E U A O G)
  (us : List U) (s : S) (e : E) :
  Obelisk.Readings.Dynamics.Interface.sysObs C.quotient env
      (Obelisk.Readings.Dynamics.Interface.sysRun C.quotient env (Quot.mk C.Equiv s, e) us) =
    Obelisk.Readings.Dynamics.Interface.sysObs C env (Obelisk.Readings.Dynamics.Interface.sysRun C env (s, e) us)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.quotient_valid

/--
info: structure Obelisk.Readings.Dynamics.Interface.Network (ι U : Type) (St Act Out : ι → Type) : Type
number of parameters: 5
fields:
  Obelisk.Readings.Dynamics.Interface.Network.comp : (i : ι) →
      Obelisk.Readings.Dynamics.Interface.Component (St i) (Act i) (Out i)
  Obelisk.Readings.Dynamics.Interface.Network.feed : (i : ι) → U → ((j : ι) → Out j × (Act j → Bool)) → Option (Act i)
constructor:
  Obelisk.Readings.Dynamics.Interface.Network.mk {ι U : Type} {St Act Out : ι → Type}
    (comp : (i : ι) → Obelisk.Readings.Dynamics.Interface.Component (St i) (Act i) (Out i))
    (feed : (i : ι) → U → ((j : ι) → Out j × (Act j → Bool)) → Option (Act i)) :
    Obelisk.Readings.Dynamics.Interface.Network ι U St Act Out
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Network

/--
info: def Obelisk.Readings.Dynamics.Interface.netStep : {ι : Type} →
  {St Act Out : ι → Type} →
    {U : Type} → Obelisk.Readings.Dynamics.Interface.Network ι U St Act Out → ((i : ι) → St i) → U → (i : ι) → St i :=
fun {ι : Type} {St Act Out : ι → Type} {U : Type} (N : Obelisk.Readings.Dynamics.Interface.Network ι U St Act Out)
    (x : (i : ι) → St i) (u : U) (i : ι) =>
  (N.comp i).apply (x i) (N.feed i u fun (j : ι) => (N.comp j).view (x j))
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.netStep

/--
info: def Obelisk.Readings.Dynamics.Interface.netRun : {ι : Type} →
  {St Act Out : ι → Type} →
    {U : Type} →
      Obelisk.Readings.Dynamics.Interface.Network ι U St Act Out → ((i : ι) → St i) → List U → (i : ι) → St i :=
fun {ι : Type} {St Act Out : ι → Type} {U : Type} (N : Obelisk.Readings.Dynamics.Interface.Network ι U St Act Out)
    (x : (i : ι) → St i) (x_1 : List U) =>
  List.brecOn (motive := fun (x : List U) => ((i : ι) → St i) → (i : ι) → St i) x_1
    (Obelisk.Readings.Dynamics.Interface.netRun._f N) x
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.netRun

/--
info: 'Obelisk.Readings.Dynamics.Interface.network_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.network_valid

/--
info: Obelisk.Readings.Dynamics.Interface.network_valid {ι : Type} {St St' Act Out : ι → Type} {U : Type}
  (N : Obelisk.Readings.Dynamics.Interface.Network ι U St Act Out)
  (N' : Obelisk.Readings.Dynamics.Interface.Network ι U St' Act Out) (h : (i : ι) → St i → St' i)
  (hr : ∀ (i : ι), (N.comp i).Represents (N'.comp i) (h i)) (hf : N'.feed = N.feed) (us : List U) (x : (i : ι) → St i) :
  Obelisk.Readings.Dynamics.Interface.netRun N' (fun (i : ι) => h i (x i)) us = fun (i : ι) =>
    h i (Obelisk.Readings.Dynamics.Interface.netRun N x us i)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.network_valid

/--
info: 'Obelisk.Readings.Dynamics.Interface.network_views' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.network_views

/--
info: Obelisk.Readings.Dynamics.Interface.network_views {ι : Type} {St St' Act Out : ι → Type} {U : Type}
  (N : Obelisk.Readings.Dynamics.Interface.Network ι U St Act Out)
  (N' : Obelisk.Readings.Dynamics.Interface.Network ι U St' Act Out) (h : (i : ι) → St i → St' i)
  (hr : ∀ (i : ι), (N.comp i).Represents (N'.comp i) (h i)) (hf : N'.feed = N.feed) (us : List U) (x : (i : ι) → St i)
  (i : ι) :
  (N'.comp i).view (Obelisk.Readings.Dynamics.Interface.netRun N' (fun (i : ι) => h i (x i)) us i) =
    (N.comp i).view (Obelisk.Readings.Dynamics.Interface.netRun N x us i)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.network_views

/--
info: 'Obelisk.Readings.Dynamics.Interface.bits_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.bits_mul

/--
info: Obelisk.Readings.Dynamics.Interface.bits_mul (n₁ n₂ b₁ b₂ : Nat) (h₁ : n₁ ≤ 2 ^ b₁) (h₂ : n₂ ≤ 2 ^ b₂) :
  n₁ * n₂ ≤ 2 ^ (b₁ + b₂)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.bits_mul

/--
info: 'Obelisk.Readings.Dynamics.Interface.bits_prod' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.bits_prod

/--
info: Obelisk.Readings.Dynamics.Interface.bits_prod (l : List (Nat × Nat))
  (h : ∀ (p : Nat × Nat), p ∈ l → p.fst ≤ 2 ^ p.snd) :
  List.foldr (fun (x1 x2 : Nat) => x1 * x2) 1 (List.map Prod.fst l) ≤
    2 ^ List.foldr (fun (x1 x2 : Nat) => x1 + x2) 0 (List.map Prod.snd l)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.bits_prod

/--
info: def Obelisk.Readings.Dynamics.Interface.loopConsistent : Bool → Bool → Prop :=
fun (x y : Bool) => y = x ∧ x = y
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.loopConsistent

/--
info: def Obelisk.Readings.Dynamics.Interface.reducedConsistent : Bool → Bool → Prop :=
fun (x y : Bool) => y = false ∧ x = false
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.reducedConsistent

/--
info: 'Obelisk.Readings.Dynamics.Interface.instant_loop_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.instant_loop_unsound

/--
info: Obelisk.Readings.Dynamics.Interface.instant_loop_unsound :
  Obelisk.Readings.Dynamics.Interface.loopConsistent true true ∧
    ¬Obelisk.Readings.Dynamics.Interface.reducedConsistent true true ∧
      Obelisk.Readings.Dynamics.Interface.reducedConsistent false false
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.instant_loop_unsound

/--
info: 'Obelisk.Readings.Dynamics.Interface.extension_iff' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.extension_iff

/--
info: Obelisk.Readings.Dynamics.Interface.extension_iff {S S' A O : Type}
  (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (h : S → S') (hs : ∀ (q : S'), ∃ (s : S), h s = q) :
  (∃ (C' : Obelisk.Readings.Dynamics.Interface.Component S' A O), C.Represents C' h) ↔
    ∀ (s t : S), h s = h t → C.view s = C.view t ∧ ∀ (a : A), h (C.next s a) = h (C.next t a)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.extension_iff

/--
info: def Obelisk.Readings.Dynamics.Interface.Component.EqUpTo : {S A O : Type} →
  Obelisk.Readings.Dynamics.Interface.Component S A O → Nat → S → S → Prop :=
fun {S A O : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (k : Nat) (s t : S) =>
  ∀ (w : List A), w.length ≤ k → C.view (C.run s w) = C.view (C.run t w)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Interface.Component.EqUpTo

/--
info: 'Obelisk.Readings.Dynamics.Interface.stable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.stable

/--
info: Obelisk.Readings.Dynamics.Interface.stable {S A O : Type} (C : Obelisk.Readings.Dynamics.Interface.Component S A O)
  (k : Nat) (hk : ∀ (s t : S), C.EqUpTo k s t → C.EqUpTo (k + 1) s t) (s t : S) (h : C.EqUpTo k s t) : C.Equiv s t
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.stable

/--
info: 'Obelisk.Readings.Dynamics.Interface.shortest_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Interface.shortest_replay

/--
info: Obelisk.Readings.Dynamics.Interface.shortest_replay {S A O : Type}
  (C : Obelisk.Readings.Dynamics.Interface.Component S A O) (s t : S) (h : ¬C.Equiv s t) :
  ∃ (w : List A),
    C.view (C.run s w) ≠ C.view (C.run t w) ∧
      ∀ (w' : List A), w'.length < w.length → C.view (C.run s w') = C.view (C.run t w')
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Interface.shortest_replay
