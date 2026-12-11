import ObeliskV6.Bridges.PairingDiagramLinear

/-! # Guard entries for `ObeliskV6.Bridges.PairingDiagramLinear`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingDiagramLinear — `core/ObeliskV6/Bridges/PairingDiagramLinear.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.add_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.add_zero

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.add_zero {n m : Nat}
  (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (t.add (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.zero n m)) t
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.add_zero

/--
info: def ObeliskV6.Bridges.PairingDiagramLinear.termSum : {n m : Nat} →
  List (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m :=
fun {n m : Nat} (x : List (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)) =>
  List.brecOn x ObeliskV6.Bridges.PairingDiagramLinear.termSum._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramLinear.termSum

/--
info: def ObeliskV6.Bridges.PairingDiagramLinear.weightedSum : {n m : Nat} →
  {α : Type} →
    (α → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) →
      List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α) →
        Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m :=
fun {n m : Nat} {α : Type} (f : α → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
    (xs : List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α)) =>
  ObeliskV6.Bridges.PairingDiagramLinear.termSum
    (List.map
      (fun (x : Obelisk.Readings.Pairing.PairingIsing.Scalar × α) =>
        match x with
        | (a, x) => Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a (f x))
      xs)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramLinear.weightedSum

/--
info: @[reducible] def ObeliskV6.Bridges.PairingDiagramLinear.CupCombination : Nat → Type :=
fun (m : Nat) =>
  List (Obelisk.Readings.Pairing.PairingIsing.Scalar × ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramLinear.CupCombination

/--
info: def ObeliskV6.Bridges.PairingDiagramLinear.sumTerms : {m : Nat} →
  ObeliskV6.Bridges.PairingDiagramLinear.CupCombination m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * m) :=
fun {m : Nat} (c : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination m) =>
  ObeliskV6.Bridges.PairingDiagramLinear.weightedSum ObeliskV6.Bridges.PairingDiagramNormalForm.term c
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramLinear.sumTerms

/--
info: def ObeliskV6.Bridges.PairingDiagramLinear.scaleCombination : {α : Type} →
  Obelisk.Readings.Pairing.PairingIsing.Scalar →
    List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α) → List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α) :=
fun {α : Type} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
    (c : List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α)) =>
  List.map
    (fun (x : Obelisk.Readings.Pairing.PairingIsing.Scalar × α) =>
      match x with
      | (b, x) => (a * b, x))
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramLinear.scaleCombination

/--
info: def ObeliskV6.Bridges.PairingDiagramLinear.bindCombination : {α β : Type} →
  List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α) →
    (α → List (Obelisk.Readings.Pairing.PairingIsing.Scalar × β)) →
      List (Obelisk.Readings.Pairing.PairingIsing.Scalar × β) :=
fun {α β : Type} (c : List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α))
    (f : α → List (Obelisk.Readings.Pairing.PairingIsing.Scalar × β)) =>
  List.flatMap
    (fun (x : Obelisk.Readings.Pairing.PairingIsing.Scalar × α) =>
      match x with
      | (a, x) => ObeliskV6.Bridges.PairingDiagramLinear.scaleCombination a (f x))
    c
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramLinear.bindCombination

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.termSum_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.termSum_append

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.termSum_append {n m : Nat}
  (xs ys : List (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramLinear.termSum (xs ++ ys))
    ((ObeliskV6.Bridges.PairingDiagramLinear.termSum xs).add (ObeliskV6.Bridges.PairingDiagramLinear.termSum ys))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.termSum_append

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.termSum_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.termSum_congr

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.termSum_congr {n m : Nat} {α : Type} (xs : List α)
  (f g : α → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  (h : ∀ (x : α), x ∈ xs → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (f x) (g x)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingDiagramLinear.termSum (List.map f xs))
    (ObeliskV6.Bridges.PairingDiagramLinear.termSum (List.map g xs))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.termSum_congr

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.scale_termSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.scale_termSum

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.scale_termSum {n m : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (xs : List (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a (ObeliskV6.Bridges.PairingDiagramLinear.termSum xs))
    (ObeliskV6.Bridges.PairingDiagramLinear.termSum
      (List.map (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a) xs))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.scale_termSum

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.comp_termSum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.comp_termSum_right

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.comp_termSum_right {n m k : Nat}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
  (xs : List (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (d.comp (ObeliskV6.Bridges.PairingDiagramLinear.termSum xs))
    (ObeliskV6.Bridges.PairingDiagramLinear.termSum (List.map d.comp xs))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.comp_termSum_right

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.comp_termSum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.comp_termSum_left

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.comp_termSum_left {n m k : Nat}
  (xs : List (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k))
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related ((ObeliskV6.Bridges.PairingDiagramLinear.termSum xs).comp d)
    (ObeliskV6.Bridges.PairingDiagramLinear.termSum
      (List.map (fun (t : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k) => t.comp d) xs))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.comp_termSum_left

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_append

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_append {n m : Nat} {α : Type}
  (f : α → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  (xs ys : List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingDiagramLinear.weightedSum f (xs ++ ys))
    ((ObeliskV6.Bridges.PairingDiagramLinear.weightedSum f xs).add
      (ObeliskV6.Bridges.PairingDiagramLinear.weightedSum f ys))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_append

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_scale

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_scale {n m : Nat} {α : Type}
  (f : α → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (xs : List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a
      (ObeliskV6.Bridges.PairingDiagramLinear.weightedSum f xs))
    (ObeliskV6.Bridges.PairingDiagramLinear.weightedSum f
      (ObeliskV6.Bridges.PairingDiagramLinear.scaleCombination a xs))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_scale

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_congr

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_congr {n m : Nat} {α : Type}
  (xs : List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α))
  (f g : α → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  (h : ∀ (x : α), Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (f x) (g x)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramLinear.weightedSum f xs)
    (ObeliskV6.Bridges.PairingDiagramLinear.weightedSum g xs)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_congr

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.comp_weightedSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.comp_weightedSum

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.comp_weightedSum {n m k : Nat} {α : Type}
  (d : Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term m k)
  (f : α → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  (xs : List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (d.comp (ObeliskV6.Bridges.PairingDiagramLinear.weightedSum f xs))
    (ObeliskV6.Bridges.PairingDiagramLinear.weightedSum (fun (x : α) => d.comp (f x)) xs)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.comp_weightedSum

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_bind

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_bind {n m : Nat} {α β : Type}
  (f : β → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m)
  (xs : List (Obelisk.Readings.Pairing.PairingIsing.Scalar × α))
  (g : α → List (Obelisk.Readings.Pairing.PairingIsing.Scalar × β)) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingDiagramLinear.weightedSum
      (fun (x : α) => ObeliskV6.Bridges.PairingDiagramLinear.weightedSum f (g x)) xs)
    (ObeliskV6.Bridges.PairingDiagramLinear.weightedSum f (ObeliskV6.Bridges.PairingDiagramLinear.bindCombination xs g))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_bind

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_single

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_single {n m : Nat} {α : Type}
  (f : α → Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term n m) (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (x : α) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramLinear.weightedSum f [(a, x)])
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a (f x))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.weightedSum_single

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_append

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_append {m : Nat}
  (c d : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms (c ++ d))
    ((ObeliskV6.Bridges.PairingDiagramLinear.sumTerms c).add (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms d))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_append

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_scale

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_scale {m : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (c : ObeliskV6.Bridges.PairingDiagramLinear.CupCombination m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms c))
    (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms (ObeliskV6.Bridges.PairingDiagramLinear.scaleCombination a c))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_scale

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_single

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_single {m : Nat} (a : Obelisk.Readings.Pairing.PairingIsing.Scalar)
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms [(a, w)])
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.scale a (ObeliskV6.Bridges.PairingDiagramNormalForm.term w))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.sumTerms_single

/--
info: 'ObeliskV6.Bridges.PairingDiagramLinear.term_sumTerms_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramLinear.term_sumTerms_single

/--
info: ObeliskV6.Bridges.PairingDiagramLinear.term_sumTerms_single {m : Nat}
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramNormalForm.term w)
    (ObeliskV6.Bridges.PairingDiagramLinear.sumTerms [(1, w)])
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramLinear.term_sumTerms_single
