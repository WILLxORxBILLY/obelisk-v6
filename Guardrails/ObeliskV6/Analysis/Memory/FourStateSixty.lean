import ObeliskV6.Analysis.Memory.FourStateSixty

/-! # Guard entries for `ObeliskV6.Analysis.Memory.FourStateSixty`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.FourStateSixty — `ObeliskV6/Analysis/Memory/FourStateSixty.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixty.sixty_necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixty.sixty_necessary

/--
info: ObeliskV6.Analysis.Memory.FourStateSixty.sixty_necessary (a : ℝ) (ha : 0 ≤ a)
  (h :
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN 4
      (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond (1 / 2))) :
  3 * a ^ 2 ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixty.sixty_necessary

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixty.polygon_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixty.polygon_iff

/--
info: ObeliskV6.Analysis.Memory.FourStateSixty.polygon_iff (a : ℝ) (ha : 0 ≤ a) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedPolygonN 4
      (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond (1 / 2)) ↔
    3 * a ^ 2 ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixty.polygon_iff

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixty.operational_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixty.operational_iff

/--
info: ObeliskV6.Analysis.Memory.FourStateSixty.operational_iff (a : ℝ) (ha : 0 ≤ a) :
  (∃ (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model),
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4
        (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat (1 / 2)) M) ↔
    3 * a ^ 2 ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixty.operational_iff

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixty.short_records_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixty.short_records_iff

/--
info: ObeliskV6.Analysis.Memory.FourStateSixty.short_records_iff (a : ℝ) (ha : 0 ≤ a) :
  ObeliskV6.Analysis.Memory.FourStateRecords.ShortRecords (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
      (1 / 2) ↔
    3 * a ^ 2 ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixty.short_records_iff

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixty.all_records_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixty.all_records_iff

/--
info: ObeliskV6.Analysis.Memory.FourStateSixty.all_records_iff (a : ℝ) (ha : 0 ≤ a) :
  ObeliskV6.Analysis.Memory.FourStateRecords.AllRecords (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
      (1 / 2) ↔
    3 * a ^ 2 ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixty.all_records_iff

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixty.five_le_of_short_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixty.five_le_of_short_records

/--
info: ObeliskV6.Analysis.Memory.FourStateSixty.five_le_of_short_records (a : ℝ) (ha : 0 ≤ a) (h : 2 < 3 * a ^ 2) {n : ℕ}
  (D : ObeliskV6.Analysis.Memory.FourStateRecords.Device n) (hD : D.Valid)
  (he :
    ∀ w ∈ ObeliskV6.Analysis.Memory.FourStatePolygon.shortWords,
      ∀ (i : Fin 2) (s : Fin 4),
        D.prob w i s =
          ObeliskV6.Analysis.Memory.FourStateRecords.targetProb (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
            (1 / 2) w i s) :
  5 ≤ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixty.five_le_of_short_records
