import ObeliskV6.Analysis.Memory.FourStateSixtyCutoff

/-! # Guard entries for `ObeliskV6.Analysis.Memory.FourStateSixtyCutoff`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.FourStateSixtyCutoff — `ObeliskV6/Analysis/Memory/FourStateSixtyCutoff.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.gates_holonomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.gates_holonomy

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.gates_holonomy (a : ℝ) :
  ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a 1 * ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a 0 =
      !![1, 0, 0; 0, a ^ 2 * (1 / 2), -(a ^ 2 * (√3 / 2)); 0, a ^ 2 * (√3 / 2), a ^ 2 * (1 / 2)] ∧
    ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a 0 *
        ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a 1 =
      !![1, 0, 0; 0, a ^ 2 * (1 / 2), a ^ 2 * (√3 / 2); 0, -(a ^ 2 * (√3 / 2)), a ^ 2 * (1 / 2)]
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.gates_holonomy

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.gates_memory_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.gates_memory_invariant

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.gates_memory_invariant (a : ℝ) :
  2 * a ^ 2 * (1 + Real.cos (Real.pi / 3)) = 3 * a ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.gates_memory_invariant

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_polygon_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_polygon_bound

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_polygon_bound {a l : ℝ} (ha0 : 0 ≤ a) (hl : l ≠ 0)
  (hpoly :
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.InvariantPolygonN 4
      (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)) :
  3 * a ^ 2 ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_polygon_bound

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_realizes_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_realizes_bound

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_realizes_bound {a l : ℝ} (ha0 : 0 ≤ a) (hl : l ≠ 0)
  (h :
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 4
      (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)) :
  3 * a ^ 2 ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_realizes_bound

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.five_states_needed_unrestricted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.five_states_needed_unrestricted

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.five_states_needed_unrestricted {a l : ℝ} (ha0 : 0 ≤ a) (hl : l ≠ 0)
  (ha_gt : 2 < 3 * a ^ 2) (n : ℕ) :
  n ≤ 4 →
    ¬ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN n
        (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.five_states_needed_unrestricted

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 : ℝ :=
Real.cos (Real.pi / 12)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12 : ℝ :=
Real.sin (Real.pi / 12)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24 : ℝ :=
Real.cos (Real.pi / 24)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24 : ℝ :=
Real.sin (Real.pi / 24)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_pos

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_pos : 0 < ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_pos

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12_pos

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12_pos : 0 < ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12_pos

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24_pos

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24_pos : 0 < ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24_pos

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24_pos

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24_pos : 0 < ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24_pos

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_sq_add_s12_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_sq_add_s12_sq

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_sq_add_s12_sq :
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 ^ 2 + ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12 ^ 2 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_sq_add_s12_sq

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.two_s12_c12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.two_s12_c12

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.two_s12_c12 :
  2 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 = 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.two_s12_c12

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24_sq_add_s24_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24_sq_add_s24_sq

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24_sq_add_s24_sq :
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24 ^ 2 + ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24 ^ 2 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24_sq_add_s24_sq

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_eq_c24_s24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_eq_c24_s24

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_eq_c24_s24 :
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 =
    ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24 ^ 2 - ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24 ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_eq_c24_s24

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12_eq_c24_s24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12_eq_c24_s24

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12_eq_c24_s24 :
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12 =
    2 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12_eq_c24_s24

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_add_s12_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_add_s12_sq

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_add_s12_sq :
  (ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 + ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12) ^ 2 = 3 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12_add_s12_sq

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.half_c12_sub_s12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.half_c12_sub_s12

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.half_c12_sub_s12 :
  1 / 2 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 -
      √3 / 2 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12 =
    ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.half_c12_sub_s12

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s3_c12_add_half_s12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s3_c12_add_half_s12

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s3_c12_add_half_s12 :
  √3 / 2 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 +
      1 / 2 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12 =
    ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s3_c12_add_half_s12

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW : Matrix (Fin 3) (Fin 4) ℝ :=
!![1, 1, 1, 1;
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24, ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24,
    -ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24, -ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24;
  -ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24, ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24,
    ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24, -ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW_bounded

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW_bounded :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedReadout
    ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW_bounded

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTA : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
fun (a : ℝ) =>
  have r :=
    (1 -
        a * (ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 + ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12)) /
      2;
  !![a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 + r, a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12,
      r, 0;
    a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12, r, 0,
      a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 + r;
    r, 0, a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 + r,
      a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12;
    0, a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 + r,
      a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12, r]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTA

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTB : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
fun (a : ℝ) =>
  have r :=
    (1 -
        a * (ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 + ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12)) /
      2;
  !![a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12 + r, a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12,
      r, 0;
    a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12, r, 0,
      a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12 + r;
    r, 0, a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12 + r,
      a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12;
    0, a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12 + r,
      a * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12, r]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTB

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqP : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
fun (l : ℝ) =>
  have r :=
    (1 -
        l * (ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24 + ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24)) /
      2;
  !![l * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24 + r, r, 0,
      l * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24;
    l * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24, 0,
      l * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24 + r, r;
    r, l * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24 + r,
      l * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24, 0;
    0, l * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s24, r,
      l * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c24 + r]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqP

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTA_colStoch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTA_colStoch

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTA_colStoch {a : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 2) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch
    (ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTA a)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTA_colStoch

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTB_colStoch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTB_colStoch

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTB_colStoch {a : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 2) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch
    (ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTB a)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTB_colStoch

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqP_colStoch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqP_colStoch

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqP_colStoch {l : ℝ} (hl0 : 0 ≤ l) (hl : 2 * l ^ 2 ≤ 1) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch
    (ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqP l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqP_colStoch

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_carries_A' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_carries_A

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_carries_A (a : ℝ) :
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTA a =
    ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a 0 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_carries_A

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_carries_B' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_carries_B

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_carries_B (a : ℝ) :
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTB a =
    ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a 1 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_carries_B

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_prep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_prep

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_prep (l : ℝ) :
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqP l =
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSq_prep

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedSquareModel : ℝ →
  ℝ → ObeliskV6.Analysis.Memory.FourStatePolygon.Model :=
fun (a l : ℝ) =>
  { W := ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqW,
    T :=
      ![ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTA a,
        ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqTB a],
    P := ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotSqP l }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedSquareModel

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedSquare_attains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedSquare_attains

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedSquare_attains {a l : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 2)
  (hl0 : 0 ≤ l) (hl : 2 * l ^ 2 ≤ 1) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4
      (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l)
      (ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedSquareModel a l) ∧
    (∀ (w : List (Fin 2)),
        (ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedSquareModel a l).record w =
          ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword
              (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a) w *
            ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l) ∧
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN 4
        (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedSquare_attains

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_cutoff_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_cutoff_iff

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_cutoff_iff {a l : ℝ} (ha0 : 0 ≤ a) (hl0 : 0 < l)
  (hl : 2 * l ^ 2 ≤ 1) :
  ((∃ (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model),
        ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4
          (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l) M) ↔
      3 * a ^ 2 ≤ 2) ∧
    (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN 4
          (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ↔
        3 * a ^ 2 ≤ 2) ∧
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 4
          (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ↔
        3 * a ^ 2 ≤ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.four_state_sixty_cutoff_iff

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriW : Matrix (Fin 3) (Fin 3) ℝ :=
!![1, 1, 1;
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 - ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12,
    -ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12, ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12;
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12 - ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12,
    ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.s12, -ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.c12]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriW

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriW_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriW_bounded

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriW_bounded :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedReadout
    ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriW
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriW_bounded

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTA : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
fun (a : ℝ) =>
  have d := √3 * a / 3;
  !![1 / 3, 1 / 3 - d, 1 / 3 + d; 1 / 3 - d, 1 / 3 + d, 1 / 3; 1 / 3 + d, 1 / 3, 1 / 3 - d]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTA

/--
info: def ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTB : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
fun (a : ℝ) =>
  have d := √3 * a / 3;
  !![1 / 3 + d, 1 / 3 - d, 1 / 3; 1 / 3 - d, 1 / 3, 1 / 3 + d; 1 / 3, 1 / 3 + d, 1 / 3 - d]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTB

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTA_colStoch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTA_colStoch

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTA_colStoch {a : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 1) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch
    (ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTA a)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTA_colStoch

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTB_colStoch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTB_colStoch

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTB_colStoch {a : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 1) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch
    (ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTB a)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTB_colStoch

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTri_carries_A' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTri_carries_A

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTri_carries_A (a : ℝ) :
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriW * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTA a =
    ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a 0 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriW
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTri_carries_A

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTri_carries_B' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTri_carries_B

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTri_carries_B (a : ℝ) :
  ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriW * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriTB a =
    ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a 1 * ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTriW
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotTri_carries_B

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedTriangle_attains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedTriangle_attains

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedTriangle_attains {a l : ℝ} (ha0 : 0 ≤ a) (ha : 3 * a ^ 2 ≤ 1)
  (hl : |l| ≤ 1 / 2) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN 3
    (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
    (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.rotatedTriangle_attains

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.three_state_sixty_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.three_state_sixty_bound

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.three_state_sixty_bound {a l : ℝ} (ha0 : 0 ≤ a) (hl : l ≠ 0)
  (h :
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 3
      (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)) :
  3 * a ^ 2 ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.three_state_sixty_bound

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.three_state_sixty_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.three_state_sixty_iff

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.three_state_sixty_iff {a l : ℝ} (ha0 : 0 ≤ a) (hl0 : l ≠ 0)
  (hl : |l| ≤ 1 / 2) :
  (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN 3
        (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ↔
      3 * a ^ 2 ≤ 1) ∧
    (ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 3
        (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ↔
      3 * a ^ 2 ≤ 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.three_state_sixty_iff

/--
info: 'ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.sixty_index_ladder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.sixty_index_ladder

/--
info: ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.sixty_index_ladder {a l : ℝ} (ha0 : 0 ≤ a) (hl0 : 0 < l)
  (hl1 : l ≤ 1 / 2) :
  2 * a ^ 2 * (1 + Real.cos (Real.pi / 3)) = 3 * a ^ 2 ∧
    (∀ n ≤ 2,
        ¬ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN n
            (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
            (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)) ∧
      (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN 3
            (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
            (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ↔
          3 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 3) ^ 2) ∧
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 3
              (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
              (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ↔
            3 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 3) ^ 2) ∧
          ((∃ (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model),
                ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4
                  (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
                  (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l) M) ↔
              3 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 4) ^ 2) ∧
            (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN 4
                  (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
                  (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ↔
                3 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 4) ^ 2) ∧
              (ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 4
                  (ObeliskV6.Analysis.Memory.FourStateSquareSixty.gates a)
                  (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ↔
                3 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 4) ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateSixtyCutoff.sixty_index_ladder
