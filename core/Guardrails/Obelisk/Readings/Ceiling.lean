import Obelisk.Readings.Ceiling

/-! # Guard entries for `Obelisk.Readings.Ceiling`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Ceiling.lean` -/

/--
info: def Obelisk.Ceiling.Sys.run : {S U O : Type} → Obelisk.Ceiling.Sys S U O → S → List U → S :=
fun {S U O : Type} (σ : Obelisk.Ceiling.Sys S U O) (x : S) (x_1 : List U) =>
  List.brecOn (motive := fun (x : List U) => S → S) x_1 (Obelisk.Ceiling.Sys.run._f σ) x
-/
#guard_msgs in
#print Obelisk.Ceiling.Sys.run

/--
info: 'Obelisk.Ceiling.intertwined_readings' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Ceiling.intertwined_readings

/--
info: Obelisk.Ceiling.intertwined_readings {S S' U O : Type} (σ : Obelisk.Ceiling.Sys S U O) (τ : Obelisk.Ceiling.Sys S' U O)
  (T : S → S') (hstep : ∀ (x : S), T (σ.step x) = τ.step (T x)) (hinj : ∀ (u : U), T (σ.inj u) = τ.inj u)
  (hadd : ∀ (x y : S), T (σ.add x y) = τ.add (T x) (T y)) (hread : ∀ (x : S), τ.read (T x) = σ.read x) (us : List U)
  (x : S) : τ.read (τ.run (T x) us) = σ.read (σ.run x us)
-/
#guard_msgs in
#check Obelisk.Ceiling.intertwined_readings

/--
info: 'Obelisk.Ceiling.intertwined_transcripts' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Ceiling.intertwined_transcripts

/--
info: Obelisk.Ceiling.intertwined_transcripts {S S' U O : Type} (σ : Obelisk.Ceiling.Sys S U O)
  (τ : Obelisk.Ceiling.Sys S' U O) (T : S → S') (hstep : ∀ (x : S), T (σ.step x) = τ.step (T x))
  (hinj : ∀ (u : U), T (σ.inj u) = τ.inj u) (hadd : ∀ (x y : S), T (σ.add x y) = τ.add (T x) (T y))
  (hread : ∀ (x : S), τ.read (T x) = σ.read x) (x : S) (us : List U) (k : Nat) :
  τ.read (τ.run (T x) (List.take k us)) = σ.read (σ.run x (List.take k us))
-/
#guard_msgs in
#check Obelisk.Ceiling.intertwined_transcripts

/--
info: 'Obelisk.Ceiling.two_node_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Ceiling.two_node_chain

/--
info: Obelisk.Ceiling.two_node_chain (a0 a1 lam s : Rat) :
  have D := a0 + a1;
  have M0 := a0 * D;
  have M1 := a1 * D;
  have C := lam * a0 * a1;
  have kappa := a0 * D * D;
  have det := (s * M0 + C) * (s * M1 + C) - C * C;
  (s * M1 + C) * (s * (s + lam)) * kappa = (a0 * (s + lam) + a1 * s) * det
-/
#guard_msgs in
#check Obelisk.Ceiling.two_node_chain

/--
info: 'Obelisk.Ceiling.two_node_chain_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Ceiling.two_node_chain_pos

/--
info: Obelisk.Ceiling.two_node_chain_pos (a0 a1 lam : Rat) (h0 : 0 < a0) (h1 : 0 < a1) (hl : 0 < lam) :
  0 < a0 * (a0 + a1) ∧ 0 < a1 * (a0 + a1) ∧ 0 < lam * a0 * a1
-/
#guard_msgs in
#check Obelisk.Ceiling.two_node_chain_pos

/-! ## Obelisk.Readings.Ceiling — `Obelisk/Readings/Ceiling.lean` -/

/--
info: structure Obelisk.Ceiling.Sys (S U O : Type) : Type
number of parameters: 3
fields:
  Obelisk.Ceiling.Sys.step : S → S
  Obelisk.Ceiling.Sys.inj : U → S
  Obelisk.Ceiling.Sys.add : S → S → S
  Obelisk.Ceiling.Sys.read : S → O
constructor:
  Obelisk.Ceiling.Sys.mk {S U O : Type} (step : S → S) (inj : U → S) (add : S → S → S) (read : S → O) :
    Obelisk.Ceiling.Sys S U O
-/
#guard_msgs in
#print Obelisk.Ceiling.Sys

/-! ## Obelisk.Readings.Ceiling — `core/Obelisk/Readings/Ceiling.lean` -/

/--
info: 'Obelisk.Ceiling.intertwined_recovers' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Obelisk.Ceiling.intertwined_recovers

/--
info: Obelisk.Ceiling.intertwined_recovers {S S' U O : Type} (σ : Obelisk.Ceiling.Sys S U O) (τ : Obelisk.Ceiling.Sys S' U O)
  (T : S → S') (hstep : ∀ (x : S), T (σ.step x) = τ.step (T x)) (hinj : ∀ (u : U), T (σ.inj u) = τ.inj u)
  (hadd : ∀ (x y : S), T (σ.add x y) = τ.add (T x) (T y)) (hread : ∀ (x : S), τ.read (T x) = σ.read x) (us : List U) :
  ∃ (decode : { y : S' // ∃ (x : S), T x = y } → O), ∀ (x : S), decode ⟨T x, ⋯⟩ = σ.read (σ.run x us)
-/
#guard_msgs in
#check Obelisk.Ceiling.intertwined_recovers
