import ObeliskV6.Analysis.KrylovPBHSix

/-! # Guard entries for `ObeliskV6.Analysis.KrylovPBHSix`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.KrylovPBHSix — `ObeliskV6/Analysis/KrylovPBHSix.lean` -/

/--
info: def ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs : ℂ → (ℕ → ℕ → ℂ) → Prop :=
fun (lam : ℂ) (x : ℕ → ℕ → ℂ) =>
  (1 / 2 * lam + 2) * x 0 0 + -2 * x 1 0 = 0 ∧
    -2 * x 0 0 + (3 * lam + 9) * x 1 0 + -3 * x 1 1 + -4 * x 2 0 = 0 ∧
      -3 * x 1 0 + (3 / 2 * lam + 7) * x 1 1 + -4 * x 2 1 = 0 ∧
        -4 * x 1 0 + (5 * lam + 15) * x 2 0 + -5 * x 2 1 + -6 * x 3 0 = 0 ∧
          -4 * x 1 1 + -5 * x 2 0 + (5 * lam + 20) * x 2 1 + -5 * x 2 2 + -6 * x 3 1 = 0 ∧
            -5 * x 2 1 + (5 / 2 * lam + 11) * x 2 2 + -6 * x 3 2 = 0 ∧
              -6 * x 2 0 + (7 * lam + 21) * x 3 0 + -7 * x 3 1 + -8 * x 4 0 = 0 ∧
                -6 * x 2 1 + -7 * x 3 0 + (7 * lam + 28) * x 3 1 + -7 * x 3 2 + -8 * x 4 1 = 0 ∧
                  -6 * x 2 2 + -7 * x 3 1 + (7 * lam + 28) * x 3 2 + -7 * x 3 3 + -8 * x 4 2 = 0 ∧
                    -7 * x 3 2 + (7 / 2 * lam + 15) * x 3 3 + -8 * x 4 3 = 0 ∧
                      -8 * x 3 0 + (9 * lam + 27) * x 4 0 + -9 * x 4 1 + -10 * x 5 0 = 0 ∧
                        -8 * x 3 1 + -9 * x 4 0 + (9 * lam + 36) * x 4 1 + -9 * x 4 2 + -10 * x 5 1 = 0 ∧
                          -8 * x 3 2 + -9 * x 4 1 + (9 * lam + 36) * x 4 2 + -9 * x 4 3 + -10 * x 5 2 = 0 ∧
                            -8 * x 3 3 + -9 * x 4 2 + (9 * lam + 36) * x 4 3 + -9 * x 4 4 + -10 * x 5 3 = 0 ∧
                              -9 * x 4 3 + (9 / 2 * lam + 19) * x 4 4 + -10 * x 5 4 = 0 ∧
                                -10 * x 4 0 + (11 * lam + 21) * x 5 0 + -11 * x 5 1 = 0 ∧
                                  -10 * x 4 1 + -11 * x 5 0 + (11 * lam + 32) * x 5 1 + -11 * x 5 2 = 0 ∧
                                    -10 * x 4 2 + -11 * x 5 1 + (11 * lam + 32) * x 5 2 + -11 * x 5 3 = 0 ∧
                                      -10 * x 4 3 + -11 * x 5 2 + (11 * lam + 32) * x 5 3 + -11 * x 5 4 = 0 ∧
                                        -10 * x 4 4 + -11 * x 5 3 + (11 * lam + 32) * x 5 4 + -11 * x 5 5 = 0 ∧
                                          -11 * x 5 4 + (11 / 2 * lam + 11) * x 5 5 = 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_0_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_0_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 0 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_0_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_1_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_1_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 1 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_1_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_1_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_1_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 1 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_1_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 2 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 2 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 2 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_2_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 3 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 3 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 3 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_3

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_3 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 3 3 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_3_3

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 4 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 4 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 4 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_3

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_3 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 4 3 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_3

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_4

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_4 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 4 4 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_4_4

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 5 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 5 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 5 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_3

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_3 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 5 3 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_3

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_4

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_4 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 5 4 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_4

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_5

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_5 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLESixEqs lam x) :
  lam *
        (951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                            50450382726286282740 * lam ^ 17 +
                                          745163217102347962380 * lam ^ 16 +
                                        8135919966243846116655 * lam ^ 15 +
                                      68069922071597738743815 * lam ^ 14 +
                                    446410678022710647876882 * lam ^ 13 +
                                  2327796426667004613695466 * lam ^ 12 +
                                9732623524766303603314824 * lam ^ 11 +
                              32751729968736350398119804 * lam ^ 10 +
                            88687882540591224406819380 * lam ^ 9 +
                          192459889178349939279796041 * lam ^ 8 +
                        331942770060134387946047679 * lam ^ 7 +
                      449019813034009171875904119 * lam ^ 6 +
                    467026545739086294446022569 * lam ^ 5 +
                  362761641515436664161177768 * lam ^ 4 +
                201379054310931454810441280 * lam ^ 3 +
              74465705985605263187547648 * lam ^ 2 +
            16151017258499831287193600 * lam +
          1519338473211674994278400) *
      x 5 5 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_cell_5_5

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_six_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_six_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_six_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 6 lam
      (Obelisk.Readings.ConeReductions.sheetLEKernel 6)) :
  951386295754125 * lam ^ 20 + 69565420859613525 * lam ^ 19 + 2377263587148172800 * lam ^ 18 +
                                        50450382726286282740 * lam ^ 17 +
                                      745163217102347962380 * lam ^ 16 +
                                    8135919966243846116655 * lam ^ 15 +
                                  68069922071597738743815 * lam ^ 14 +
                                446410678022710647876882 * lam ^ 13 +
                              2327796426667004613695466 * lam ^ 12 +
                            9732623524766303603314824 * lam ^ 11 +
                          32751729968736350398119804 * lam ^ 10 +
                        88687882540591224406819380 * lam ^ 9 +
                      192459889178349939279796041 * lam ^ 8 +
                    331942770060134387946047679 * lam ^ 7 +
                  449019813034009171875904119 * lam ^ 6 +
                467026545739086294446022569 * lam ^ 5 +
              362761641515436664161177768 * lam ^ 4 +
            201379054310931454810441280 * lam ^ 3 +
          74465705985605263187547648 * lam ^ 2 +
        16151017258499831287193600 * lam +
      1519338473211674994278400 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_six_eigenvalue

/--
info: def ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs : ℂ → (ℕ → ℕ → ℂ) → Prop :=
fun (lam : ℂ) (x : ℕ → ℕ → ℂ) =>
  (1 / 2 * lam + 1) * x 0 0 + -1 * x 1 0 = 0 ∧
    -1 * x 0 0 + (1 * lam + 4) * x 1 0 + -2 * x 1 1 + -1 * x 2 0 = 0 ∧
      -2 * x 1 0 + (3 / 2 * lam + 5) * x 1 1 + -3 * x 2 1 = 0 ∧
        -1 * x 1 0 + (1 * lam + 4) * x 2 0 + -2 * x 2 1 + -1 * x 3 0 = 0 ∧
          -3 * x 1 1 + -2 * x 2 0 + (3 * lam + 12) * x 2 1 + -4 * x 2 2 + -3 * x 3 1 = 0 ∧
            -4 * x 2 1 + (5 / 2 * lam + 9) * x 2 2 + -5 * x 3 2 = 0 ∧
              -1 * x 2 0 + (1 * lam + 4) * x 3 0 + -2 * x 3 1 + -1 * x 4 0 = 0 ∧
                -3 * x 2 1 + -2 * x 3 0 + (3 * lam + 12) * x 3 1 + -4 * x 3 2 + -3 * x 4 1 = 0 ∧
                  -5 * x 2 2 + -4 * x 3 1 + (5 * lam + 20) * x 3 2 + -6 * x 3 3 + -5 * x 4 2 = 0 ∧
                    -6 * x 3 2 + (7 / 2 * lam + 13) * x 3 3 + -7 * x 4 3 = 0 ∧
                      -1 * x 3 0 + (1 * lam + 4) * x 4 0 + -2 * x 4 1 + -1 * x 5 0 = 0 ∧
                        -3 * x 3 1 + -2 * x 4 0 + (3 * lam + 12) * x 4 1 + -4 * x 4 2 + -3 * x 5 1 = 0 ∧
                          -5 * x 3 2 + -4 * x 4 1 + (5 * lam + 20) * x 4 2 + -6 * x 4 3 + -5 * x 5 2 = 0 ∧
                            -7 * x 3 3 + -6 * x 4 2 + (7 * lam + 28) * x 4 3 + -8 * x 4 4 + -7 * x 5 3 = 0 ∧
                              -8 * x 4 3 + (9 / 2 * lam + 17) * x 4 4 + -9 * x 5 4 = 0 ∧
                                -1 * x 4 0 + (1 * lam + 3) * x 5 0 + -2 * x 5 1 = 0 ∧
                                  -3 * x 4 1 + -2 * x 5 0 + (3 * lam + 9) * x 5 1 + -4 * x 5 2 = 0 ∧
                                    -5 * x 4 2 + -4 * x 5 1 + (5 * lam + 15) * x 5 2 + -6 * x 5 3 = 0 ∧
                                      -7 * x 4 3 + -6 * x 5 2 + (7 * lam + 21) * x 5 3 + -8 * x 5 4 = 0 ∧
                                        -9 * x 4 4 + -8 * x 5 3 + (9 * lam + 27) * x 5 4 + -10 * x 5 5 = 0 ∧
                                          -10 * x 5 4 + (11 / 2 * lam + 10) * x 5 5 = 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_0_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_0_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 0 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_0_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_1_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_1_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 1 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_1_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_1_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_1_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 1 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_1_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 2 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 2 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 2 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_2_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 3 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 3 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 3 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_3

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_3 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 3 3 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_3_3

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 4 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 4 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 4 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_3

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_3 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 4 3 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_3

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_4

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_4 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 4 4 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_4_4

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 5 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 5 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 5 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_3

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_3 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 5 3 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_3

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_4

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_4 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 5 4 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_4

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_5

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_5 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITSixEqs lam x) :
  lam *
        (343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                          271380204633720 * lam ^ 16 +
                                        2970143820811335 * lam ^ 15 +
                                      24915770097703555 * lam ^ 14 +
                                    163878968768554722 * lam ^ 13 +
                                  857326530375813874 * lam ^ 12 +
                                3597610772911242872 * lam ^ 11 +
                              12156435627162187372 * lam ^ 10 +
                            33072894203874544712 * lam ^ 9 +
                          72158416826359630233 * lam ^ 8 +
                        125233667696592602819 * lam ^ 7 +
                      170645252729787225723 * lam ^ 6 +
                    179023215075842501793 * lam ^ 5 +
                  140483466474044547288 * lam ^ 4 +
                78937672511911838400 * lam ^ 3 +
              29607110157084221952 * lam ^ 2 +
            6523908962411888640 * lam +
          622743098112737280) *
      x 5 5 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_cell_5_5

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 6 lam
      (Obelisk.Readings.ConeReductions.sheetLITKernel 6)) :
  343814625 * lam ^ 20 + 25182213525 * lam ^ 19 + 862140358800 * lam ^ 18 + 18333185914260 * lam ^ 17 +
                                      271380204633720 * lam ^ 16 +
                                    2970143820811335 * lam ^ 15 +
                                  24915770097703555 * lam ^ 14 +
                                163878968768554722 * lam ^ 13 +
                              857326530375813874 * lam ^ 12 +
                            3597610772911242872 * lam ^ 11 +
                          12156435627162187372 * lam ^ 10 +
                        33072894203874544712 * lam ^ 9 +
                      72158416826359630233 * lam ^ 8 +
                    125233667696592602819 * lam ^ 7 +
                  170645252729787225723 * lam ^ 6 +
                179023215075842501793 * lam ^ 5 +
              140483466474044547288 * lam ^ 4 +
            78937672511911838400 * lam ^ 3 +
          29607110157084221952 * lam ^ 2 +
        6523908962411888640 * lam +
      622743098112737280 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_six_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_six

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_six : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint 6
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_six

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_six

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_six (v : Obelisk.Readings.ProductChannel.Vec)
  (hblind :
    ∀ (k m : ℕ),
      m < 6 →
        Obelisk.Readings.ProductChannel.finePooled 6
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true 6) k v) m =
          0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite 6 s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_six
