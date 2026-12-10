import Obelisk.Readings.Dynamics.Sufficiency

/-! # Guard entries for `Obelisk.Readings.Dynamics.Sufficiency`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.Sufficiency — `core/Obelisk/Readings/Dynamics/Sufficiency.lean` -/

/--
info: def Obelisk.Readings.Dynamics.Sufficiency.Signs : (Nat → Rat) → Prop :=
fun (s : Nat → Rat) => ∀ (i : Nat), s i = 1 ∨ s i = -1
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Sufficiency.Signs

/--
info: def Obelisk.Readings.Dynamics.Sufficiency.diagT : (Nat → Rat) → Obelisk.Readings.Dynamics.ChanceTable :=
fun (s : Nat → Rat) (i j : Nat) => if i = j then s i else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Sufficiency.diagT

/--
info: def Obelisk.Readings.Dynamics.Sufficiency.Scalar : Nat → Obelisk.Readings.Dynamics.ChanceTable → Prop :=
fun (n : Nat) (V : Obelisk.Readings.Dynamics.ChanceTable) =>
  ∃ (c : Rat), ∀ (i j : Nat), i < n → j < n → V i j = if i = j then c else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Sufficiency.Scalar

/--
info: def Obelisk.Readings.Dynamics.Sufficiency.Sufficient : Nat →
  (Nat → Rat) → Obelisk.Readings.Dynamics.ChanceTable → (Rat → Rat) → Prop :=
fun (n : Nat) (s : Nat → Rat) (V : Obelisk.Readings.Dynamics.ChanceTable) (κ : Rat → Rat) =>
  ∀ (i j : Nat), i < n → j < n → s i = s j → V i j = if i = j then κ (s i) else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.Sufficiency.Sufficient

/--
info: 'Obelisk.Readings.Dynamics.Sufficiency.anticomm_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Sufficiency.anticomm_entry

/--
info: Obelisk.Readings.Dynamics.Sufficiency.anticomm_entry (n : Nat) (s : Nat → Rat)
  (V : Obelisk.Readings.Dynamics.ChanceTable) (i j : Nat) (hi : i < n) (hj : j < n) :
  Obelisk.Readings.Dynamics.tmul n (Obelisk.Readings.Dynamics.Sufficiency.diagT s) V i j +
      Obelisk.Readings.Dynamics.tmul n V (Obelisk.Readings.Dynamics.Sufficiency.diagT s) i j =
    (s i + s j) * V i j
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Sufficiency.anticomm_entry

/--
info: 'Obelisk.Readings.Dynamics.Sufficiency.cross_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Sufficiency.cross_entry

/--
info: Obelisk.Readings.Dynamics.Sufficiency.cross_entry (n : Nat) (s : Nat → Rat)
  (hs : Obelisk.Readings.Dynamics.Sufficiency.Signs s) (V : Obelisk.Readings.Dynamics.ChanceTable) (κ : Rat → Rat)
  (hV : Obelisk.Readings.Dynamics.TEq n (Obelisk.Readings.Dynamics.tmul n V V) Obelisk.Readings.Dynamics.idT)
  (hsuf : Obelisk.Readings.Dynamics.Sufficiency.Sufficient n s V κ) (i j : Nat) (hi : i < n) (hj : j < n)
  (hij : s i ≠ s j) (hne : V i j ≠ 0) : κ (s i) + κ (s j) = 0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Sufficiency.cross_entry

/--
info: 'Obelisk.Readings.Dynamics.Sufficiency.sufficient_forces_anticomm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Sufficiency.sufficient_forces_anticomm

/--
info: Obelisk.Readings.Dynamics.Sufficiency.sufficient_forces_anticomm (n : Nat) (s : Nat → Rat)
  (hs : Obelisk.Readings.Dynamics.Sufficiency.Signs s) (V : Obelisk.Readings.Dynamics.ChanceTable) (κ : Rat → Rat)
  (hV : Obelisk.Readings.Dynamics.TEq n (Obelisk.Readings.Dynamics.tmul n V V) Obelisk.Readings.Dynamics.idT)
  (hsuf : Obelisk.Readings.Dynamics.Sufficiency.Sufficient n s V κ)
  (hns : ¬Obelisk.Readings.Dynamics.Sufficiency.Scalar n V) :
  ∃ (κ₀ : Rat),
    (∀ (i : Nat), i < n → κ (s i) = s i * κ₀) ∧
      ∀ (i j : Nat),
        i < n →
          j < n →
            Obelisk.Readings.Dynamics.tmul n (Obelisk.Readings.Dynamics.Sufficiency.diagT s) V i j +
                Obelisk.Readings.Dynamics.tmul n V (Obelisk.Readings.Dynamics.Sufficiency.diagT s) i j =
              if i = j then 2 * κ₀ else 0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Sufficiency.sufficient_forces_anticomm

/--
info: 'Obelisk.Readings.Dynamics.Sufficiency.anticomm_gives_sufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Sufficiency.anticomm_gives_sufficient

/--
info: Obelisk.Readings.Dynamics.Sufficiency.anticomm_gives_sufficient (n : Nat) (s : Nat → Rat)
  (hs : Obelisk.Readings.Dynamics.Sufficiency.Signs s) (V : Obelisk.Readings.Dynamics.ChanceTable) (κ₀ : Rat)
  (h :
    ∀ (i j : Nat),
      i < n →
        j < n →
          Obelisk.Readings.Dynamics.tmul n (Obelisk.Readings.Dynamics.Sufficiency.diagT s) V i j +
              Obelisk.Readings.Dynamics.tmul n V (Obelisk.Readings.Dynamics.Sufficiency.diagT s) i j =
            if i = j then 2 * κ₀ else 0) :
  Obelisk.Readings.Dynamics.Sufficiency.Sufficient n s V fun (a : Rat) => a * κ₀
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Sufficiency.anticomm_gives_sufficient

/--
info: 'Obelisk.Readings.Dynamics.Sufficiency.sector_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Sufficiency.sector_mean

/--
info: Obelisk.Readings.Dynamics.Sufficiency.sector_mean (n : Nat) (s : Nat → Rat)
  (V ρ : Obelisk.Readings.Dynamics.ChanceTable) (κ : Rat → Rat) (a : Rat)
  (hsuf : Obelisk.Readings.Dynamics.Sufficiency.Sufficient n s V κ)
  (hρ : ∀ (i j : Nat), i < n → j < n → ¬(s i = a ∧ s j = a) → ρ i j = 0)
  (htr : (Obelisk.sumTo n fun (i : Nat) => ρ i i) = 1) :
  (Obelisk.sumTo n fun (i : Nat) => Obelisk.sumTo n fun (j : Nat) => ρ j i * V i j) = κ a
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Sufficiency.sector_mean

/--
info: 'Obelisk.Readings.Dynamics.Sufficiency.response_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.Sufficiency.response_law

/--
info: Obelisk.Readings.Dynamics.Sufficiency.response_law (n : Nat) (s : Nat → Rat)
  (hs : Obelisk.Readings.Dynamics.Sufficiency.Signs s) (V ρ : Obelisk.Readings.Dynamics.ChanceTable) (κ₀ a b : Rat)
  (h :
    ∀ (i j : Nat),
      i < n →
        j < n →
          Obelisk.Readings.Dynamics.tmul n (Obelisk.Readings.Dynamics.Sufficiency.diagT s) V i j +
              Obelisk.Readings.Dynamics.tmul n V (Obelisk.Readings.Dynamics.Sufficiency.diagT s) i j =
            if i = j then 2 * κ₀ else 0)
  (hρ : ∀ (i j : Nat), i < n → j < n → ¬(s i = a ∧ s j = a) → ρ i j = 0)
  (htr : (Obelisk.sumTo n fun (i : Nat) => ρ i i) = 1) :
  (1 + b * Obelisk.sumTo n fun (i : Nat) => Obelisk.sumTo n fun (j : Nat) => ρ j i * V i j) / 2 = (1 + a * b * κ₀) / 2
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.Sufficiency.response_law
