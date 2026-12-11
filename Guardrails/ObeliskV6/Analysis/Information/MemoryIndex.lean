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

/--
info: def ObeliskV6.Analysis.Information.MemoryIndex.toRealM2 : ObeliskV6.Forms.HarmonicQuadruple.M2 ℚ →
  Matrix (Fin 2) (Fin 2) ℝ :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 ℚ) => !![(↑M.a : ℝ), (↑M.b : ℝ); (↑M.c : ℝ), (↑M.d : ℝ)]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryIndex.toRealM2

/--
info: 'ObeliskV6.Analysis.Information.MemoryIndex.memIndex_eq_inv_cast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryIndex.memIndex_eq_inv_cast

/--
info: ObeliskV6.Analysis.Information.MemoryIndex.memIndex_eq_inv_cast (A B : ObeliskV6.Forms.HarmonicQuadruple.M2 ℚ) :
  ObeliskV6.Analysis.Information.MemoryIndex.memIndex (ObeliskV6.Analysis.Information.MemoryIndex.toRealM2 A)
      (ObeliskV6.Analysis.Information.MemoryIndex.toRealM2 B) =
    (↑(ObeliskV6.Bridges.Information.MemoryInvariant.inv A B) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryIndex.memIndex_eq_inv_cast

/--
info: 'ObeliskV6.Analysis.Information.MemoryIndex.three_or_four_iff_memoryInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryIndex.three_or_four_iff_memoryInvariant

/--
info: ObeliskV6.Analysis.Information.MemoryIndex.three_or_four_iff_memoryInvariant (a b : ℚ) (l : ℝ) (ha : 0 < a)
  (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1 / 2) :
  (ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel (↑a : ℝ) (↑b : ℝ) l ↔
      ObeliskV6.Bridges.Information.MemoryInvariant.inv { a := a, b := 0, c := 0, d := -a }
          { a := 0, b := b, c := b, d := 0 } ≤
        ObeliskV6.Bridges.Information.MemoryInvariant.inv ObeliskV6.Bridges.Information.MemoryInvariant.t23
          ObeliskV6.Bridges.Information.MemoryInvariant.t13) ∧
    (1 <
        ObeliskV6.Bridges.Information.MemoryInvariant.inv { a := a, b := 0, c := 0, d := -a }
          { a := 0, b := b, c := b, d := 0 } →
      ¬ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel (↑a : ℝ) (↑b : ℝ) l ∧
        ObeliskV6.Analysis.Memory.CommonMemoryFour.FourModel (↑a : ℝ) (↑b : ℝ) l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryIndex.three_or_four_iff_memoryInvariant
