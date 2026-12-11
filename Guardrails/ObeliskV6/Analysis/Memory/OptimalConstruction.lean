import ObeliskV6.Analysis.Memory.OptimalConstruction

/-! # Guard entries for `ObeliskV6.Analysis.Memory.OptimalConstruction`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.OptimalConstruction — `ObeliskV6/Analysis/Memory/OptimalConstruction.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.OptimalConstruction.σ : ℝ :=
√3
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalConstruction.σ

/--
info: def ObeliskV6.Analysis.Memory.OptimalConstruction.rr : ℝ :=
(8 - √61) / 12
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalConstruction.rr

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.hσ2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.hσ2

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.hσ2 : ObeliskV6.Analysis.Memory.OptimalConstruction.σ ^ 2 = 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.hσ2

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.hσ3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.hσ3

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.hσ3 :
  ObeliskV6.Analysis.Memory.OptimalConstruction.σ ^ 3 = 3 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.hσ3

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.hr0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.hr0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.hr0 :
  48 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr ^ 2 - 64 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
      1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.hr0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.hr2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.hr2

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.hr2 :
  ObeliskV6.Analysis.Memory.OptimalConstruction.rr ^ 2 =
    (64 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr - 1) / 48
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.hr2

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.hr3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.hr3

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.hr3 :
  ObeliskV6.Analysis.Memory.OptimalConstruction.rr ^ 3 =
    (4048 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr - 64) / 2304
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.hr3

/--
info: def ObeliskV6.Analysis.Memory.OptimalConstruction.xw : ℝ :=
1 / 2 + 23 / 130 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
    0 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
  -12 / 65 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalConstruction.xw

/--
info: def ObeliskV6.Analysis.Memory.OptimalConstruction.witness : ObeliskV6.Analysis.Memory.BoundaryMemory.Model :=
{
  P :=
    ![![9 / 16 + 1 / 16 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            0 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          -1 / 6 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr,
        1 / 8 + 0 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          1 / 12 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr,
        5 / 16 + -1 / 16 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          1 / 12 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr],
      ![5 / 48 + -1 / 16 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            0 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          1 / 6 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr,
        13 / 24 + 0 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          -1 / 12 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr,
        17 / 48 + 1 / 16 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          -1 / 12 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr],
      ![19 / 48 + -1 / 16 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            0 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          1 / 6 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr,
        5 / 24 + -1 / 12 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          -1 / 12 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr,
        19 / 48 + 7 / 48 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          -1 / 12 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr],
      ![13 / 48 + 1 / 16 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            0 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          -1 / 6 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr,
        11 / 24 + 1 / 12 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          1 / 12 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr,
        13 / 48 + -7 / 48 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          1 / 12 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr]],
  U :=
    ![![ObeliskV6.Analysis.Memory.OptimalConstruction.xw, 0, 1 - ObeliskV6.Analysis.Memory.OptimalConstruction.xw],
      ![0, 1 - ObeliskV6.Analysis.Memory.OptimalConstruction.xw, ObeliskV6.Analysis.Memory.OptimalConstruction.xw],
      ![1 - ObeliskV6.Analysis.Memory.OptimalConstruction.xw, ObeliskV6.Analysis.Memory.OptimalConstruction.xw, 0]],
  V :=
    ![![1 - ObeliskV6.Analysis.Memory.OptimalConstruction.xw, 0, ObeliskV6.Analysis.Memory.OptimalConstruction.xw],
      ![0, ObeliskV6.Analysis.Memory.OptimalConstruction.xw, 1 - ObeliskV6.Analysis.Memory.OptimalConstruction.xw],
      ![ObeliskV6.Analysis.Memory.OptimalConstruction.xw, 1 - ObeliskV6.Analysis.Memory.OptimalConstruction.xw, 0]],
  Q :=
    ![![1 + 0 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ + 0 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          0 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr,
        4 / 7 + -3 / 7 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            0 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          8 / 7 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr],
      ![-8 / 7 + 2 / 7 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            12 / 7 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          0 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr,
        -2 / 7 + -2 / 7 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            0 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          -4 / 7 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr],
      ![1 / 7 + -2 / 7 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            -12 / 7 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          0 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr,
        -2 / 7 + 5 / 7 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ +
            0 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
          -4 / 7 * ObeliskV6.Analysis.Memory.OptimalConstruction.σ *
            ObeliskV6.Analysis.Memory.OptimalConstruction.rr]] }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalConstruction.witness

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.rr_bounds'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.rr_bounds'

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.rr_bounds' :
  (8 - 7.8102497) / 12 < ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.rr_bounds'

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.rr_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.rr_pos

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.rr_pos : 0 < ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.rr_pos

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_0_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_0_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 0 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 0 0 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_0_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_0_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_0_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 0 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 0 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_0_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_0_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_0_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_0_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 0 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 0 1 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_0_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_0_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_0_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_0_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 0 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 0 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_0_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_1_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_1_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 0 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 0 0 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_1_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_1_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_1_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 0 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 0 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_1_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_1_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_1_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 0 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 0 1 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_1_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_1_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_1_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 0 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 0 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_1_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_2_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_2_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 0 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 0 0 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_2_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_2_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_2_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 0 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 0 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_2_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_2_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_2_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 0 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 0 1 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_2_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_2_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_2_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 0 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 0 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_2_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_3_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_3_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 0 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 0 0 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_3_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_3_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_3_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 0 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 0 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_3_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_3_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_3_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 0 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 0 1 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_0_3_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_3_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_3_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 0 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 0 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_0_3_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_0_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_0_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 1 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 1 0 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_0_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_0_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_0_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 1 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 1 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_0_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_0_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_0_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_0_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 1 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 1 1 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_0_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_0_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_0_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_0_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 1 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 1 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_0_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_1_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_1_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 1 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 1 0 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_1_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_1_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_1_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 1 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 1 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_1_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_1_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_1_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 1 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 1 1 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_1_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_1_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_1_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 1 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 1 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_1_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_2_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_2_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 1 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 1 0 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_2_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_2_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_2_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 1 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 1 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_2_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_2_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_2_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 1 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 1 1 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_2_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_2_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_2_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 1 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 1 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_2_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_3_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_3_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 1 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 1 0 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_3_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_3_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_3_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 1 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 1 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_3_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_3_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_3_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 1 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 1 1 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_1_3_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_3_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_3_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 1 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 1 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_1_3_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_0_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_0_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 2 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 2 0 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_0_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_0_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_0_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 2 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 2 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_0_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_0_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_0_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_0_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 2 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 2 1 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_0_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_0_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_0_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_0_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 0 2 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 0 2 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_0_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_1_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_1_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 2 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 2 0 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_1_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_1_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_1_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 2 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 2 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_1_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_1_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_1_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 2 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 2 1 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_1_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_1_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_1_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 1 2 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 1 2 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_1_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_2_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_2_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 2 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 2 0 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_2_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_2_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_2_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 2 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 2 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_2_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_2_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_2_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 2 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 2 1 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_2_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_2_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_2_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 2 2 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 2 2 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_2_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_3_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_3_0 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 2 0 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 2 0 =
    1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_3_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_3_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_3_0 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 2 0 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 2 0| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_3_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_3_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_3_1 :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 2 1 -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 2 1 =
    -1 / 4 * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.err_2_3_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_3_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_3_1 :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred ObeliskV6.Analysis.Memory.OptimalConstruction.witness 3 2 1 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target (3 / 4) (3 / 4) (1 / 2) 3 2 1| ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.ab_2_3_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.sqrt3_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.sqrt3_bounds

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.sqrt3_bounds :
  1.7320508 < ObeliskV6.Analysis.Memory.OptimalConstruction.σ ∧
    ObeliskV6.Analysis.Memory.OptimalConstruction.σ < 1.7320509
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.sqrt3_bounds

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.rr_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.rr_bounds

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.rr_bounds :
  (8 - 7.8102497) / 12 < ObeliskV6.Analysis.Memory.OptimalConstruction.rr ∧
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr < (8 - 7.8102496) / 12
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.rr_bounds

/--
info: def ObeliskV6.Analysis.Memory.OptimalConstruction.σL : ℝ :=
1.7320508
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalConstruction.σL

/--
info: def ObeliskV6.Analysis.Memory.OptimalConstruction.σU : ℝ :=
1.7320509
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalConstruction.σU

/--
info: def ObeliskV6.Analysis.Memory.OptimalConstruction.rL : ℝ :=
(8 - 7.8102497) / 12
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalConstruction.rL

/--
info: def ObeliskV6.Analysis.Memory.OptimalConstruction.rU : ℝ :=
(8 - 7.8102496) / 12
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.OptimalConstruction.rU

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.bil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.bil

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.bil (a b c d : ℝ)
  (h1 :
    0 ≤
      a + b * ObeliskV6.Analysis.Memory.OptimalConstruction.σL + c * ObeliskV6.Analysis.Memory.OptimalConstruction.rL +
        d * ObeliskV6.Analysis.Memory.OptimalConstruction.σL * ObeliskV6.Analysis.Memory.OptimalConstruction.rL)
  (h2 :
    0 ≤
      a + b * ObeliskV6.Analysis.Memory.OptimalConstruction.σL + c * ObeliskV6.Analysis.Memory.OptimalConstruction.rU +
        d * ObeliskV6.Analysis.Memory.OptimalConstruction.σL * ObeliskV6.Analysis.Memory.OptimalConstruction.rU)
  (h3 :
    0 ≤
      a + b * ObeliskV6.Analysis.Memory.OptimalConstruction.σU + c * ObeliskV6.Analysis.Memory.OptimalConstruction.rL +
        d * ObeliskV6.Analysis.Memory.OptimalConstruction.σU * ObeliskV6.Analysis.Memory.OptimalConstruction.rL)
  (h4 :
    0 ≤
      a + b * ObeliskV6.Analysis.Memory.OptimalConstruction.σU + c * ObeliskV6.Analysis.Memory.OptimalConstruction.rU +
        d * ObeliskV6.Analysis.Memory.OptimalConstruction.σU * ObeliskV6.Analysis.Memory.OptimalConstruction.rU) :
  0 ≤
    a + b * ObeliskV6.Analysis.Memory.OptimalConstruction.σ + c * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
      d * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.bil

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.bilQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.bilQ

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.bilQ (a b c d : ℝ)
  (h1 :
    0 ≤
      a + b * ObeliskV6.Analysis.Memory.OptimalConstruction.σL + c * ObeliskV6.Analysis.Memory.OptimalConstruction.rL +
        d * ObeliskV6.Analysis.Memory.OptimalConstruction.σL * ObeliskV6.Analysis.Memory.OptimalConstruction.rL)
  (h2 :
    0 ≤
      a + b * ObeliskV6.Analysis.Memory.OptimalConstruction.σL + c * ObeliskV6.Analysis.Memory.OptimalConstruction.rU +
        d * ObeliskV6.Analysis.Memory.OptimalConstruction.σL * ObeliskV6.Analysis.Memory.OptimalConstruction.rU)
  (h3 :
    0 ≤
      a + b * ObeliskV6.Analysis.Memory.OptimalConstruction.σU + c * ObeliskV6.Analysis.Memory.OptimalConstruction.rL +
        d * ObeliskV6.Analysis.Memory.OptimalConstruction.σU * ObeliskV6.Analysis.Memory.OptimalConstruction.rL)
  (h4 :
    0 ≤
      a + b * ObeliskV6.Analysis.Memory.OptimalConstruction.σU + c * ObeliskV6.Analysis.Memory.OptimalConstruction.rU +
        d * ObeliskV6.Analysis.Memory.OptimalConstruction.σU * ObeliskV6.Analysis.Memory.OptimalConstruction.rU) :
  0 ≤
    a + b * ObeliskV6.Analysis.Memory.OptimalConstruction.σ + c * ObeliskV6.Analysis.Memory.OptimalConstruction.rr +
      d * ObeliskV6.Analysis.Memory.OptimalConstruction.σ * ObeliskV6.Analysis.Memory.OptimalConstruction.rr
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.bilQ

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_0 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 0 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_1 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 0 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_2

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_2 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 0 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_0_2

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_0 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 1 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_1 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 1 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_2

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_2 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 1 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_1_2

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_0 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 2 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_1 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 2 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_2

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_2 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 2 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_2_2

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_0 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 3 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_1 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 3 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_2

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_2 : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.P 3 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.P_3_2

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.xw_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.xw_nonneg

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.xw_nonneg : 0 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.xw
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.xw_nonneg

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.xw_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.xw_le

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.xw_le : ObeliskV6.Analysis.Memory.OptimalConstruction.xw ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.xw_le

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.Q_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.Q_0_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.Q_0_0 :
  -1 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 0 0 ∧
    ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 0 0 ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.Q_0_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.Q_0_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.Q_0_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.Q_0_1 :
  -1 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 0 1 ∧
    ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 0 1 ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.Q_0_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.Q_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.Q_1_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.Q_1_0 :
  -1 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 1 0 ∧
    ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 1 0 ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.Q_1_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.Q_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.Q_1_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.Q_1_1 :
  -1 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 1 1 ∧
    ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 1 1 ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.Q_1_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.Q_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.Q_2_0

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.Q_2_0 :
  -1 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 2 0 ∧
    ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 2 0 ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.Q_2_0

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.Q_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.Q_2_1

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.Q_2_1 :
  -1 ≤ ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 2 1 ∧
    ObeliskV6.Analysis.Memory.OptimalConstruction.witness.Q 2 1 ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.Q_2_1

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.witness_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.witness_admissible

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.witness_admissible :
  ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible ObeliskV6.Analysis.Memory.OptimalConstruction.witness
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.witness_admissible

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.witness_err' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.witness_err

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.witness_err :
  ObeliskV6.Analysis.Memory.BoundaryMemory.err (3 / 4) (3 / 4) (1 / 2)
      ObeliskV6.Analysis.Memory.OptimalConstruction.witness ≤
    ObeliskV6.Analysis.Memory.OptimalConstruction.rr / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.witness_err

/--
info: 'ObeliskV6.Analysis.Memory.OptimalConstruction.dist_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.OptimalConstruction.dist_eq

/--
info: ObeliskV6.Analysis.Memory.OptimalConstruction.dist_eq (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1 / 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.dist (3 / 4) (3 / 4) l = l * (8 - √61) / 24
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.OptimalConstruction.dist_eq
