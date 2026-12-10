import Obelisk.Readings.Dynamics.PooledReading

/-! # Guard entries for `Obelisk.Readings.Dynamics.PooledReading`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.PooledReading — `Obelisk/Readings/Dynamics/PooledReading.lean` -/

/--
info: def Obelisk.Readings.Dynamics.PooledReading.readBins : Nat → Obelisk.Readings.ProductChannel.Vec → Nat → Rat :=
fun (n : Nat) (v : Obelisk.Readings.ProductChannel.Vec) (b : Nat) =>
  if b < n then Obelisk.Readings.ProductChannel.finePooled n v b else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.PooledReading.readBins

/--
info: 'Obelisk.Readings.Dynamics.PooledReading.iterOp_add' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.PooledReading.iterOp_add

/--
info: Obelisk.Readings.Dynamics.PooledReading.iterOp_add
  (T : Obelisk.Readings.ProductChannel.Vec → Obelisk.Readings.ProductChannel.Vec) (s t : Nat)
  (v : Obelisk.Readings.ProductChannel.Vec) :
  Obelisk.Readings.ProductChannel.iterOp T (s + t) v =
    Obelisk.Readings.ProductChannel.iterOp T t (Obelisk.Readings.ProductChannel.iterOp T s v)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.PooledReading.iterOp_add

/--
info: 'Obelisk.Readings.Dynamics.PooledReading.flat_reading_semigroup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.PooledReading.flat_reading_semigroup

/--
info: Obelisk.Readings.Dynamics.PooledReading.flat_reading_semigroup (n : Nat) (g : Rat) (s t : Nat)
  (v : Obelisk.Readings.ProductChannel.Vec) (b : Nat) :
  Obelisk.Readings.ProductChannel.finePooled n
      (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.Lg false n g) (s + t) v) b =
    Obelisk.Readings.Observability.iterK1D false n t
      (Obelisk.Readings.ProductChannel.finePooled n
        (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.Lg false n g) s v))
      b
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.PooledReading.flat_reading_semigroup

/--
info: 'Obelisk.Readings.Dynamics.PooledReading.flat_reading_closes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.PooledReading.flat_reading_closes

/--
info: Obelisk.Readings.Dynamics.PooledReading.flat_reading_closes (n : Nat) (g : Rat) :
  ∃ (M : (Nat → Rat) → Nat → Rat),
    ∀ (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat),
      k < n →
        Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.Lg false n g v) k =
          M (Obelisk.Readings.Dynamics.PooledReading.readBins n v) k
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.PooledReading.flat_reading_closes

/--
info: 'Obelisk.Readings.Dynamics.PooledReading.cone_reading_not_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.PooledReading.cone_reading_not_closed

/--
info: Obelisk.Readings.Dynamics.PooledReading.cone_reading_not_closed (n : Nat) (hn : 2 ≤ n) :
  ∃ (v : Obelisk.Readings.ProductChannel.Vec),
    ∃ (w : Obelisk.Readings.ProductChannel.Vec),
      (∀ (b : Nat),
          b < n → Obelisk.Readings.ProductChannel.finePooled n v b = Obelisk.Readings.ProductChannel.finePooled n w b) ∧
        ∃ (k : Nat),
          k < n ∧
            Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.L0 true n v) k ≠
              Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.L0 true n w) k
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.PooledReading.cone_reading_not_closed

/--
info: 'Obelisk.Readings.Dynamics.PooledReading.cone_no_reading_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.PooledReading.cone_no_reading_step

/--
info: Obelisk.Readings.Dynamics.PooledReading.cone_no_reading_step (n : Nat) (hn : 2 ≤ n) :
  ¬∃ (M : (Nat → Rat) → Nat → Rat),
      ∀ (v : Obelisk.Readings.ProductChannel.Vec) (k : Nat),
        k < n →
          Obelisk.Readings.ProductChannel.finePooled n (Obelisk.Readings.ProductChannel.L0 true n v) k =
            M (Obelisk.Readings.Dynamics.PooledReading.readBins n v) k
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.PooledReading.cone_no_reading_step
