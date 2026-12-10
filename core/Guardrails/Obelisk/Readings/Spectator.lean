import Obelisk.Readings.Spectator

/-! # Guard entries for `Obelisk.Readings.Spectator`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Spectator.lean` -/

/--
info: def Obelisk.Sandwich.spectator : {K V U O : Type} →
  Obelisk.Ceiling.Sys K U O → (V → V) → (U → V) → (V → V → V) → Obelisk.Ceiling.Sys (K × V) U O :=
fun {K V U O : Type} (σ : Obelisk.Ceiling.Sys K U O) (stepV : V → V) (injV : U → V) (addV : V → V → V) =>
  { step := fun (x : K × V) => (σ.step x.fst, stepV x.snd), inj := fun (u : U) => (σ.inj u, injV u),
    add := fun (x y : K × V) => (σ.add x.fst y.fst, addV x.snd y.snd), read := fun (x : K × V) => σ.read x.fst }
-/
#guard_msgs in
#print Obelisk.Sandwich.spectator

/--
info: 'Obelisk.Sandwich.spectator_reads' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.spectator_reads

/--
info: Obelisk.Sandwich.spectator_reads {K V U O : Type} (σ : Obelisk.Ceiling.Sys K U O) (stepV : V → V) (injV : U → V)
  (addV : V → V → V) (us : List U) (k : K) (v : V) :
  (Obelisk.Sandwich.spectator σ stepV injV addV).read ((Obelisk.Sandwich.spectator σ stepV injV addV).run (k, v) us) =
    σ.read (σ.run k us)
-/
#guard_msgs in
#check Obelisk.Sandwich.spectator_reads

/--
info: 'Obelisk.Sandwich.spectator_blind' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.spectator_blind

/--
info: Obelisk.Sandwich.spectator_blind {K V U O : Type} (σ : Obelisk.Ceiling.Sys K U O) (stepV : V → V) (injV : U → V)
  (addV : V → V → V) (us : List U) (k : K) (v v' : V) :
  (Obelisk.Sandwich.spectator σ stepV injV addV).read ((Obelisk.Sandwich.spectator σ stepV injV addV).run (k, v) us) =
    (Obelisk.Sandwich.spectator σ stepV injV addV).read ((Obelisk.Sandwich.spectator σ stepV injV addV).run (k, v') us)
-/
#guard_msgs in
#check Obelisk.Sandwich.spectator_blind

/--
info: def Obelisk.Sandwich.coupled : Obelisk.Ceiling.Sys (Int × Int) Int Int :=
{ step := fun (x : Int × Int) => (x.fst + x.snd, x.snd), inj := fun (u : Int) => (u, 0),
  add := fun (x y : Int × Int) => (x.fst + y.fst, x.snd + y.snd), read := fun (x : Int × Int) => x.fst }
-/
#guard_msgs in
#print Obelisk.Sandwich.coupled

/--
info: 'Obelisk.Sandwich.coupled_sees_pairing' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.coupled_sees_pairing

/--
info: Obelisk.Sandwich.coupled_sees_pairing :
  Obelisk.Sandwich.coupled.read (Obelisk.Sandwich.coupled.run (0, 0) [0]) ≠
    Obelisk.Sandwich.coupled.read (Obelisk.Sandwich.coupled.run (0, 1) [0])
-/
#guard_msgs in
#check Obelisk.Sandwich.coupled_sees_pairing
