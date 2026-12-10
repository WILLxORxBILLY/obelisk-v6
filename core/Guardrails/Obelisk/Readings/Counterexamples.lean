import Obelisk.Readings.Counterexamples

/-! # Guard entries for `Obelisk.Readings.Counterexamples`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Counterexamples.lean` -/

/--
info: 'Obelisk.asymmetric_reading_detects_mirror_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.asymmetric_reading_detects_mirror_exchange

/--
info: Obelisk.asymmetric_reading_detects_mirror_exchange :
  have p := { x := 1 / 8, y := 5 / 8 };
  have vol := fun (x : Obelisk.FlatMeridianPt Rat) => ⟨1, ⋯⟩;
  have g := ⟨1, ⋯⟩;
  have amount := fun (q : Obelisk.FlatMeridianPt Rat) => if q = p then 1 else 0;
  have rate := Obelisk.transportRate [Obelisk.mirrorEdge vol g p] vol amount;
  (∀ (w : Rat → Rat), Obelisk.pooledMean w rate = 0) ∧ Obelisk.pairedReading (fun (x x_1 : Rat) => x) rate = 1 / 2
-/
#guard_msgs in
#check Obelisk.asymmetric_reading_detects_mirror_exchange

/--
info: def Obelisk.fourBinPreparation : Bool → Obelisk.State (Obelisk.FlatMeridianPt Rat) Rat :=
fun (switched : Bool) =>
  if switched = true then [({ x := 1 / 8, y := 7 / 8 }, 1 / 2), ({ x := 3 / 8, y := 5 / 8 }, 1 / 2)]
  else [({ x := 1 / 8, y := 5 / 8 }, 1 / 2), ({ x := 3 / 8, y := 7 / 8 }, 1 / 2)]
-/
#guard_msgs in
#print Obelisk.fourBinPreparation

/--
info: 'Obelisk.fourBin_paired_pooled_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.fourBin_paired_pooled_witness

/--
info: Obelisk.fourBin_paired_pooled_witness :
  (∀ (w : Rat → Rat),
      Obelisk.pooledMean w (Obelisk.fourBinPreparation false) =
        Obelisk.pooledMean w (Obelisk.fourBinPreparation true)) ∧
    Obelisk.pairedReading (fun (x1 x2 : Rat) => x1 * x2) (Obelisk.fourBinPreparation false) = 13 / 64 ∧
      Obelisk.pairedReading (fun (x1 x2 : Rat) => x1 * x2) (Obelisk.fourBinPreparation true) = 11 / 64
-/
#guard_msgs in
#check Obelisk.fourBin_paired_pooled_witness

/--
info: 'Obelisk.pooledMean_cannot_predict_depth_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pooledMean_cannot_predict_depth_product

/--
info: Obelisk.pooledMean_cannot_predict_depth_product :
  ¬∃ (f : ((Rat → Rat) → Rat) → Rat),
      ∀ (s : Obelisk.State (Obelisk.FlatMeridianPt Rat) Rat),
        (f fun (w : Rat → Rat) => Obelisk.pooledMean w s) = Obelisk.pairedReading (fun (x1 x2 : Rat) => x1 * x2) s
-/
#guard_msgs in
#check Obelisk.pooledMean_cannot_predict_depth_product
