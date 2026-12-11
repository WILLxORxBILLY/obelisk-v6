import ObeliskV6.Analysis.Information.MemoryShift

/-! # Guard entries for `ObeliskV6.Analysis.Information.MemoryShift`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.MemoryShift — `ObeliskV6/Analysis/Information/MemoryShift.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.MemoryShift.angles_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryShift.angles_mem

/--
info: ObeliskV6.Analysis.Information.MemoryShift.angles_mem (k m : ℝ) (hk : 3 ≤ k) (hkm : k ≤ m) :
  Real.pi / k - Real.pi / m ∈ Set.Icc 0 Real.pi ∧ Real.pi / m ∈ Set.Icc 0 Real.pi
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryShift.angles_mem

/--
info: 'ObeliskV6.Analysis.Information.MemoryShift.cos_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryShift.cos_le_iff

/--
info: ObeliskV6.Analysis.Information.MemoryShift.cos_le_iff (k m : ℝ) (hk : 3 ≤ k) (hkm : k ≤ m) :
  Real.cos (Real.pi / k - Real.pi / m) ≤ Real.cos (Real.pi / m) ↔ 2 * k ≤ m
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryShift.cos_le_iff

/--
info: 'ObeliskV6.Analysis.Information.MemoryShift.bisector_ge_index_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryShift.bisector_ge_index_iff

/--
info: ObeliskV6.Analysis.Information.MemoryShift.bisector_ge_index_iff (k m : ℝ) (hk : 3 ≤ k) (hkm : k ≤ m) :
  Real.cos (Real.pi / k) / Real.cos (Real.pi / m) ≤ Real.cos (Real.pi / k) / Real.cos (Real.pi / k - Real.pi / m) ↔
    2 * k ≤ m
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryShift.bisector_ge_index_iff

/--
info: 'ObeliskV6.Analysis.Information.MemoryShift.thresholds_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryShift.thresholds_eq_iff

/--
info: ObeliskV6.Analysis.Information.MemoryShift.thresholds_eq_iff (k m : ℝ) (hk : 3 ≤ k) (hkm : k ≤ m) :
  Real.cos (Real.pi / k - Real.pi / m) = Real.cos (Real.pi / m) ↔ m = 2 * k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryShift.thresholds_eq_iff
