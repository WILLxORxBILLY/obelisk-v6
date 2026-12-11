import ObeliskV6.Analysis.Memory.HadamardStatesNine

/-! # Guard entries for `ObeliskV6.Analysis.Memory.HadamardStatesNine`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.HadamardStatesNine — `ObeliskV6/Analysis/Memory/HadamardStatesNine.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.HadamardStatesNine.pts : Fin 11 → Fin 9 → ℤ :=
![![0, 0, 1, 1, 1, 1, 1, 1, 1], ![0, 0, -1, 1, -1, 1, -1, 1, -1], ![0, 0, 1, -1, -1, 1, 1, -1, -1],
  ![0, 0, -1, -1, 1, 1, -1, -1, 1], ![0, 0, 1, 1, 1, -1, -1, -1, -1], ![0, 0, -1, 1, -1, -1, 1, -1, 1],
  ![0, 0, 1, -1, -1, -1, -1, 1, 1], ![1, -1, 1, 1, -1, 1, -1, -1, 1], ![-1, -1, -1, -1, 1, -1, 1, 1, -1],
  ![1, 1, -1, -1, 1, -1, 1, 1, -1], ![-1, 1, 1, 1, -1, 1, -1, -1, 1]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardStatesNine.pts

/--
info: def ObeliskV6.Analysis.Memory.HadamardStatesNine.wts : Fin 18 → Fin 11 → ℤ :=
![![0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4],
  ![0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0], ![2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0], ![0, 2, 0, 2, 0, 2, 0, 0, 1, 1, 0],
  ![2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0], ![0, 0, 2, 2, 0, 0, 2, 0, 1, 1, 0], ![2, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0],
  ![0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0], ![2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 2, 2, 0, 1, 1, 0],
  ![2, 0, 2, 0, 0, 2, 0, 0, 1, 1, 0], ![0, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0], ![2, 2, 0, 0, 0, 0, 2, 0, 1, 1, 0],
  ![0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0], ![2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0], ![0, 2, 2, 0, 2, 0, 0, 0, 1, 1, 0]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardStatesNine.wts

/--
info: def ObeliskV6.Analysis.Memory.HadamardStatesNine.target : Fin 18 → Fin 9 → ℤ :=
fun (r : Fin 18) (m : Fin 9) => if (↑m : ℕ) = (↑r : ℕ) / 2 then if (↑r : ℕ) % 2 = 0 then 1 else -1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardStatesNine.target

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesNine.pts_bound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesNine.pts_bound

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesNine.pts_bound (j : Fin 11) (m : Fin 9) :
  -1 ≤ ObeliskV6.Analysis.Memory.HadamardStatesNine.pts j m ∧ ObeliskV6.Analysis.Memory.HadamardStatesNine.pts j m ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesNine.pts_bound

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesNine.wts_nonneg' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesNine.wts_nonneg

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesNine.wts_nonneg (r : Fin 18) (j : Fin 11) :
  0 ≤ ObeliskV6.Analysis.Memory.HadamardStatesNine.wts r j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesNine.wts_nonneg

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesNine.wts_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesNine.wts_sum

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesNine.wts_sum (r : Fin 18) :
  ∑ j : Fin 11, ObeliskV6.Analysis.Memory.HadamardStatesNine.wts r j = 8
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesNine.wts_sum

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesNine.mix_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesNine.mix_int

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesNine.mix_int (r : Fin 18) (m : Fin 9) :
  ∑ j : Fin 11,
      ObeliskV6.Analysis.Memory.HadamardStatesNine.wts r j * ObeliskV6.Analysis.Memory.HadamardStatesNine.pts j m =
    8 * ObeliskV6.Analysis.Memory.HadamardStatesNine.target r m
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesNine.mix_int

/--
info: 'ObeliskV6.Analysis.Memory.HadamardStatesNine.holdsFull_nine_eleven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardStatesNine.holdsFull_nine_eleven

/--
info: ObeliskV6.Analysis.Memory.HadamardStatesNine.holdsFull_nine_eleven :
  ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull fun (j : Fin 11) (m : Fin 9) =>
    (↑(ObeliskV6.Analysis.Memory.HadamardStatesNine.pts j m) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardStatesNine.holdsFull_nine_eleven
