import ObeliskV6.Analysis.Information.MemoryIndex

/-! # Guard entries for `ObeliskV6.Analysis.Information.MemoryIndex`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.MemoryIndex — `ObeliskV6/Analysis/Information/MemoryIndex.lean` -/

/--
info: def ObeliskV6.Analysis.Information.MemoryIndex.memIndex : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
fun (A B : Matrix (Fin 2) (Fin 2) ℝ) => ((A * B - B * A) * (A * B - B * A)).trace / (2 * (B - A).det)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryIndex.memIndex

/--
info: 'ObeliskV6.Analysis.Information.MemoryIndex.memIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryIndex.memIndex_eq

/--
info: ObeliskV6.Analysis.Information.MemoryIndex.memIndex_eq (a b : ℝ) :
  ObeliskV6.Analysis.Information.MemoryIndex.memIndex !![a, 0; 0, -a] !![0, b; b, 0] =
    4 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryIndex.memIndex_eq

/--
info: 'ObeliskV6.Analysis.Information.MemoryIndex.three_states_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryIndex.three_states_iff

/--
info: ObeliskV6.Analysis.Information.MemoryIndex.three_states_iff (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
  (hb1 : b ≤ 1) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) :
  ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel a b l ↔
    ObeliskV6.Analysis.Information.MemoryIndex.memIndex !![a, 0; 0, -a] !![0, b; b, 0] ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryIndex.three_states_iff
