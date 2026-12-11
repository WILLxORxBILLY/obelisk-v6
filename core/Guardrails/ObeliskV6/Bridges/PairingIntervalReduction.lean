import ObeliskV6.Bridges.PairingIntervalReduction

/-! # Guard entries for `ObeliskV6.Bridges.PairingIntervalReduction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingIntervalReduction — `core/ObeliskV6/Bridges/PairingIntervalReduction.lean` -/

/--
info: def ObeliskV6.Bridges.PairingIntervalReduction.intervalWord : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n → ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord (n + 1) :=
fun (x : Nat) (x_1 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x → ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord (x + 1))
    x ObeliskV6.Bridges.PairingIntervalReduction.intervalWord._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalReduction.intervalWord

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.decode_intervalWord' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.decode_intervalWord

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.decode_intervalWord (n : Nat)
  (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  ObeliskV6.Bridges.PairingDiagramNormalForm.decode (ObeliskV6.Bridges.PairingIntervalReduction.intervalWord n s) =
    ObeliskV6.Bridges.PairingIntervalLists.intervalPairing n s
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.decode_intervalWord

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.intervalWord_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.intervalWord_state

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.intervalWord_state (n : Nat)
  (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval
      (ObeliskV6.Bridges.PairingDiagramNormalForm.term (ObeliskV6.Bridges.PairingIntervalReduction.intervalWord n s))
      ObeliskV6.Bridges.PairingDiagramState.initialState
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n x) =
    Obelisk.Readings.Pairing.PairingIsing.Basis.state n s (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.intervalWord_state

/--
info: @[reducible] def ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination : Nat → Type :=
fun (n : Nat) =>
  List (Obelisk.Readings.Pairing.PairingIsing.Scalar × Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination

/--
info: def ObeliskV6.Bridges.PairingIntervalReduction.intervalSum : (n : Nat) →
  ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * (n + 1)) :=
fun (n : Nat) (x : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n) =>
  List.brecOn x (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum._f n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalReduction.intervalSum

/--
info: def ObeliskV6.Bridges.PairingIntervalReduction.prefixCombination : {n : Nat} →
  Bool →
    ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n →
      ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination (n + 1) :=
fun {n : Nat} (b : Bool) (xs : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n) =>
  List.map
    (fun (x : Obelisk.Readings.Pairing.PairingIsing.Scalar × Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
      match x with
      | (a, s) => (a, b, s))
    xs
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalReduction.prefixCombination

/--
info: def ObeliskV6.Bridges.PairingIntervalReduction.scaleCombination : {n : Nat} →
  Obelisk.Readings.Pairing.PairingIsing.Scalar →
    ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n →
      ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n :=
fun {n : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
    (xs : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n) =>
  List.map
    (fun (x : Obelisk.Readings.Pairing.PairingIsing.Scalar × Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
      match x with
      | (z, s) => (a * z, s))
    xs
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalReduction.scaleCombination

/--
info: def ObeliskV6.Bridges.PairingIntervalReduction.prefixCup : (n : Nat) →
  Bool → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term (2 * (n + 1)) (2 * (n + 2)) :=
fun (n : Nat) (b : Bool) =>
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (2 * (n + 1)) ⟨if b = true then 0 else 1, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalReduction.prefixCup

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.term_intervalWord_succ' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.term_intervalWord_succ

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.term_intervalWord_succ (n : Nat) (b : Bool)
  (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  ObeliskV6.Bridges.PairingDiagramNormalForm.term
      (ObeliskV6.Bridges.PairingIntervalReduction.intervalWord (n + 1) (b, s)) =
    (ObeliskV6.Bridges.PairingIntervalReduction.prefixCup n b).comp
      (ObeliskV6.Bridges.PairingDiagramNormalForm.term (ObeliskV6.Bridges.PairingIntervalReduction.intervalWord n s))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.term_intervalWord_succ

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_single

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_single (n : Nat)
  (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingDiagramNormalForm.term (ObeliskV6.Bridges.PairingIntervalReduction.intervalWord n s))
    (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n [(1, s)])
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_single

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_prefix

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_prefix (n : Nat) (b : Bool)
  (xs : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    ((ObeliskV6.Bridges.PairingIntervalReduction.prefixCup n b).comp
      (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n xs))
    (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum (n + 1)
      (ObeliskV6.Bridges.PairingIntervalReduction.prefixCombination b xs))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_prefix

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_append

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_append (n : Nat)
  (xs ys : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n (xs ++ ys))
    ((ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n xs).add
      (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n ys))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_append

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_scale

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_scale (n : Nat)
  (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (xs : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a
      (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n xs))
    (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n
      (ObeliskV6.Bridges.PairingIntervalReduction.scaleCombination a xs))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_scale

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_eq_sumTerms' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_eq_sumTerms

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_eq_sumTerms (n : Nat)
  (xs : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n) :
  ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n xs =
    ObeliskV6.Bridges.PairingDiagramLinear.sumTerms
      (List.map
        (fun
            (x :
              Obelisk.Readings.Pairing.PairingIsing.Scalar × Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
          match x with
          | (a, s) => (a, ObeliskV6.Bridges.PairingIntervalReduction.intervalWord n s))
        xs)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_eq_sumTerms

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.interval_insert_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.interval_insert_commute

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.interval_insert_commute (n : Nat) (b : Bool)
  (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) (i : Fin (2 * (n + 2) + 1))
  (hi : (if b = true then 0 else 1) + 2 ≤ (↑i : Nat)) :
  ∃ (j : Fin (2 * (n + 1) + 1)),
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
      (ObeliskV6.Bridges.PairingDiagramNormalForm.term
        (ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert i
          (ObeliskV6.Bridges.PairingIntervalReduction.intervalWord (n + 1) (b, s))))
      ((ObeliskV6.Bridges.PairingIntervalReduction.prefixCup (n + 1) b).comp
        (ObeliskV6.Bridges.PairingDiagramNormalForm.term
          (ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert j
            (ObeliskV6.Bridges.PairingIntervalReduction.intervalWord n s))))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.interval_insert_commute

/--
info: def ObeliskV6.Bridges.PairingIntervalReduction.obstructionCombination : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n →
    ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination (n + 2) :=
fun (n : Nat) (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) =>
  [(Obelisk.Readings.Pairing.PairingIsing.Scalar.delta, false, false, s), (-1, true, false, s), (-1, false, true, s),
    (Obelisk.Readings.Pairing.PairingIsing.Scalar.delta, true, true, s)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalReduction.obstructionCombination

/--
info: def ObeliskV6.Bridges.PairingIntervalReduction.splitCombination : {n : Nat} →
  Bool →
    ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination (n + 1) →
      ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n :=
fun {n : Nat} (b : Bool) (x : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination (n + 1)) =>
  List.brecOn x (ObeliskV6.Bridges.PairingIntervalReduction.splitCombination._f b)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingIntervalReduction.splitCombination

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_split

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_split (n : Nat)
  (xs : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination (n + 1)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum (n + 1) xs)
    (((ObeliskV6.Bridges.PairingIntervalReduction.prefixCup n false).comp
          (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n
            (ObeliskV6.Bridges.PairingIntervalReduction.splitCombination false xs))).add
      ((ObeliskV6.Bridges.PairingIntervalReduction.prefixCup n true).comp
        (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n
          (ObeliskV6.Bridges.PairingIntervalReduction.splitCombination true xs))))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_split

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.eval_prefix_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.eval_prefix_false

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.eval_prefix_false (n : Nat)
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * (n + 1))) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval
      ((ObeliskV6.Bridges.PairingIntervalReduction.prefixCup n false).comp d)
      ObeliskV6.Bridges.PairingDiagramState.initialState
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath (n + 1)
        (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x)) =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d ObeliskV6.Bridges.PairingDiagramState.initialState
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.eval_prefix_false

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.eval_prefix_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.eval_prefix_true

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.eval_prefix_true (n : Nat)
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * (n + 1))) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval
      ((ObeliskV6.Bridges.PairingIntervalReduction.prefixCup n true).comp d)
      ObeliskV6.Bridges.PairingDiagramState.initialState
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath (n + 1)
        (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x)) =
    if b = false then
      Obelisk.Readings.Pairing.PairingIsing.Scalar.delta *
        Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval d ObeliskV6.Bridges.PairingDiagramState.initialState
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n x)
    else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.eval_prefix_true

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_zero_of_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_zero_of_coordinates

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_zero_of_coordinates (n : Nat)
  (xs : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n)
  (hz :
    ∀ (x : Obelisk.Readings.Pairing.PairingIsing.Cube n),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n xs)
          ObeliskV6.Bridges.PairingDiagramState.initialState
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n x) =
        0) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n xs)
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero 0 (2 * (n + 1)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.intervalSum_zero_of_coordinates

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.insert_interval_reduce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.insert_interval_reduce

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.insert_interval_reduce (n : Nat) (i : Fin (2 * (n + 1) + 1))
  (s : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  ∃ (xs : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination (n + 1)),
    ObeliskV6.Bridges.PairingPlanarIdeal.EqMod
      (ObeliskV6.Bridges.PairingDiagramNormalForm.term
        (ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert i
          (ObeliskV6.Bridges.PairingIntervalReduction.intervalWord n s)))
      (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum (n + 1) xs)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.insert_interval_reduce

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.cupWord_interval_reduce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.cupWord_interval_reduce

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.cupWord_interval_reduce (n : Nat)
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord (n + 1)) :
  ∃ (xs : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n),
    ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (ObeliskV6.Bridges.PairingDiagramNormalForm.term w)
      (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n xs)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.cupWord_interval_reduce

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.cupCombination_interval_reduce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.cupCombination_interval_reduce

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.cupCombination_interval_reduce (n : Nat)
  (c : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination (n + 1)) :
  ∃ (xs : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n),
    ObeliskV6.Bridges.PairingPlanarIdeal.EqMod (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms c)
      (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n xs)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.cupCombination_interval_reduce

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.vacuum_interval_reduce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.vacuum_interval_reduce

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.vacuum_interval_reduce (n : Nat)
  (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * (n + 1))) :
  ∃ (xs : ObeliskV6.Bridges.PairingIntervalReduction.IntervalCombination n),
    ObeliskV6.Bridges.PairingPlanarIdeal.EqMod t (ObeliskV6.Bridges.PairingIntervalReduction.intervalSum n xs)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.vacuum_interval_reduce

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.vacuum_kernel_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.vacuum_kernel_coordinates

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.vacuum_kernel_coordinates (n : Nat)
  (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * (n + 1))) :
  ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal t ↔
    ∀ (x : Obelisk.Readings.Pairing.PairingIsing.Cube n),
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval t ObeliskV6.Bridges.PairingDiagramState.initialState
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n x) =
        0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.vacuum_kernel_coordinates

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.vacuum_zero_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.vacuum_zero_kernel

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.vacuum_zero_kernel
  (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 0)
  (hz :
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval t ObeliskV6.Bridges.PairingDiagramState.initialState =
      Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related t
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero 0 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.vacuum_zero_kernel

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.vacuum_even_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.vacuum_even_kernel

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.vacuum_even_kernel (m : Nat)
  (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * m)) :
  ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal t ↔
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval t ObeliskV6.Bridges.PairingDiagramState.initialState =
      Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.vacuum_even_kernel

/--
info: 'ObeliskV6.Bridges.PairingIntervalReduction.vacuum_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingIntervalReduction.vacuum_kernel

/--
info: ObeliskV6.Bridges.PairingIntervalReduction.vacuum_kernel (m : Nat)
  (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 m) :
  ObeliskV6.Bridges.PairingPlanarIdeal.InIdeal t ↔
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval t ObeliskV6.Bridges.PairingDiagramState.initialState =
      Obelisk.Readings.Pairing.PairingIsing.PathMaps.zeroVec
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingIntervalReduction.vacuum_kernel
