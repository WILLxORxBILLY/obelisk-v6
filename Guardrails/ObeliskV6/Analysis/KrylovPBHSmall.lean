import ObeliskV6.Analysis.KrylovPBHSmall

/-! # Guard entries for `ObeliskV6.Analysis.KrylovPBHSmall`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.KrylovPBHSmall — `ObeliskV6/Analysis/KrylovPBHSmall.lean` -/

/--
info: 'ObeliskV6.Analysis.KrylovPBH.volE_cast_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.volE_cast_ne_zero

/--
info: ObeliskV6.Analysis.KrylovPBH.volE_cast_ne_zero (n : ℕ) (hn : 1 ≤ n) (a b : ℕ) :
  (↑(Obelisk.Readings.ConeReductions.volE n a b) : ℂ) ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.volE_cast_ne_zero

/--
info: 'ObeliskV6.Analysis.KrylovPBH.volIT_cast_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.volIT_cast_ne_zero

/--
info: ObeliskV6.Analysis.KrylovPBH.volIT_cast_ne_zero (n : ℕ) (hn : 1 ≤ n) (a b : ℕ) :
  (↑(Obelisk.Readings.ConeReductions.volIT n a b) : ℂ) ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.volIT_cast_ne_zero

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_three_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_three_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_three_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 3 lam
      (Obelisk.Readings.ConeReductions.sheetLEKernel 3)) :
  225 * lam ^ 5 + 4110 * lam ^ 4 + 28134 * lam ^ 3 + 89497 * lam ^ 2 + 130968 * lam + 69440 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_three_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_three_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_three_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_three_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 3 lam
      (Obelisk.Readings.ConeReductions.sheetLITKernel 3)) :
  45 * lam ^ 5 + 762 * lam ^ 4 + 4788 * lam ^ 3 + 13859 * lam ^ 2 + 18240 * lam + 8512 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_three_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_three

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_three : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_three

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_three

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_three (v : Obelisk.Readings.ProductChannel.Vec)
  (hblind :
    ∀ (k m : ℕ),
      m < 3 →
        Obelisk.Readings.ProductChannel.finePooled 3
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true 3) k v) m =
          0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite 3 s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_three

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_four_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_four_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_four_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 4 lam
      (Obelisk.Readings.ConeReductions.sheetLEKernel 4)) :
  385875 * lam ^ 9 + 12594225 * lam ^ 8 + 176030400 * lam ^ 7 + 1378699310 * lam ^ 6 + 6641670335 * lam ^ 5 +
              20299998830 * lam ^ 4 +
            39086496051 * lam ^ 3 +
          45277427696 * lam ^ 2 +
        28259272768 * lam +
      7113415680 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_four_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_four_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_four_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_four_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 4 lam
      (Obelisk.Readings.ConeReductions.sheetLITKernel 4)) :
  1575 * lam ^ 9 + 49845 * lam ^ 8 + 674400 * lam ^ 7 + 5104678 * lam ^ 6 + 23728827 * lam ^ 5 + 69888326 * lam ^ 4 +
            129527383 * lam ^ 3 +
          144273264 * lam ^ 2 +
        86398016 * lam +
      20714496 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_four_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_four

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_four : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_four

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_four

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_four (v : Obelisk.Readings.ProductChannel.Vec)
  (hblind :
    ∀ (k m : ℕ),
      m < 4 →
        Obelisk.Readings.ProductChannel.finePooled 4
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true 4) k v) m =
          0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite 4 s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_four
