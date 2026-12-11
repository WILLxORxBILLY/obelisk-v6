import ObeliskV6.Analysis.KrylovPBHFive

/-! # Guard entries for `ObeliskV6.Analysis.KrylovPBHFive`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.KrylovPBHFive — `ObeliskV6/Analysis/KrylovPBHFive.lean` -/

/--
info: def ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs : ℂ → (ℕ → ℕ → ℂ) → Prop :=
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
                      -8 * x 3 0 + (9 * lam + 17) * x 4 0 + -9 * x 4 1 = 0 ∧
                        -8 * x 3 1 + -9 * x 4 0 + (9 * lam + 26) * x 4 1 + -9 * x 4 2 = 0 ∧
                          -8 * x 3 2 + -9 * x 4 1 + (9 * lam + 26) * x 4 2 + -9 * x 4 3 = 0 ∧
                            -8 * x 3 3 + -9 * x 4 2 + (9 * lam + 26) * x 4 3 + -9 * x 4 4 = 0 ∧
                              -9 * x 4 3 + (9 / 2 * lam + 9) * x 4 4 = 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_0_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_0_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 0 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_0_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_1_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_1_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 1 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_1_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_1_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_1_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 1 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_1_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 2 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 2 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 2 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_2_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 3 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 3 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 3 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_3

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_3 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 3 3 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_3_3

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 4 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 4 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 4 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_3

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_3 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 4 3 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_3

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_4

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_4 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLEFiveEqs lam x) :
  lam *
        (17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                              2677441583261970 * lam ^ 10 +
                            17561389182927240 * lam ^ 9 +
                          83787731424946710 * lam ^ 8 +
                        294593010997149011 * lam ^ 7 +
                      764377435780053732 * lam ^ 6 +
                    1450239782938212696 * lam ^ 5 +
                  1969549732178820301 * lam ^ 4 +
                1843215481945482896 * lam ^ 3 +
              1112891500828295360 * lam ^ 2 +
            383010401555323904 * lam +
          55700514479554560) *
      x 4 4 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_cell_4_4

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_five_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_five_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_five_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 5 lam
      (Obelisk.Readings.ConeReductions.sheetLEKernel 5)) :
  17722081125 * lam ^ 14 + 902194580700 * lam ^ 13 + 20826877216950 * lam ^ 12 + 288589323979845 * lam ^ 11 +
                          2677441583261970 * lam ^ 10 +
                        17561389182927240 * lam ^ 9 +
                      83787731424946710 * lam ^ 8 +
                    294593010997149011 * lam ^ 7 +
                  764377435780053732 * lam ^ 6 +
                1450239782938212696 * lam ^ 5 +
              1969549732178820301 * lam ^ 4 +
            1843215481945482896 * lam ^ 3 +
          1112891500828295360 * lam ^ 2 +
        383010401555323904 * lam +
      55700514479554560 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_five_eigenvalue

/--
info: def ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs : ℂ → (ℕ → ℕ → ℂ) → Prop :=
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
                      -1 * x 3 0 + (1 * lam + 3) * x 4 0 + -2 * x 4 1 = 0 ∧
                        -3 * x 3 1 + -2 * x 4 0 + (3 * lam + 9) * x 4 1 + -4 * x 4 2 = 0 ∧
                          -5 * x 3 2 + -4 * x 4 1 + (5 * lam + 15) * x 4 2 + -6 * x 4 3 = 0 ∧
                            -7 * x 3 3 + -6 * x 4 2 + (7 * lam + 21) * x 4 3 + -8 * x 4 4 = 0 ∧
                              -8 * x 4 3 + (9 / 2 * lam + 8) * x 4 4 = 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_0_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_0_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 0 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_0_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_1_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_1_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 1 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_1_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_1_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_1_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 1 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_1_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 2 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 2 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 2 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_2_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 3 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 3 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 3 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_3

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_3 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 3 3 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_3_3

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_0

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_0 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 4 0 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_1

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_1 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 4 1 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_1

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_2

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_2 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 4 2 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_2

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_3

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_3 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 4 3 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_3

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_4

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_4 (lam : ℂ) (x : ℕ → ℕ → ℂ)
  (h : ObeliskV6.Analysis.KrylovPBH.sheetLITFiveEqs lam x) :
  lam *
        (496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 +
                              72075117770 * lam ^ 10 +
                            467983557240 * lam ^ 9 +
                          2210331370360 * lam ^ 8 +
                        7694029003679 * lam ^ 7 +
                      19770298302558 * lam ^ 6 +
                    37165021137724 * lam ^ 5 +
                  50048195548269 * lam ^ 4 +
                46493854501824 * lam ^ 3 +
              27900299052480 * lam ^ 2 +
            9549217038336 * lam +
          1376988119040) *
      x 4 4 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_cell_4_4

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 5 lam
      (Obelisk.Readings.ConeReductions.sheetLITKernel 5)) :
  496125 * lam ^ 14 + 25017300 * lam ^ 13 + 571930800 * lam ^ 12 + 7846984995 * lam ^ 11 + 72075117770 * lam ^ 10 +
                        467983557240 * lam ^ 9 +
                      2210331370360 * lam ^ 8 +
                    7694029003679 * lam ^ 7 +
                  19770298302558 * lam ^ 6 +
                37165021137724 * lam ^ 5 +
              50048195548269 * lam ^ 4 +
            46493854501824 * lam ^ 3 +
          27900299052480 * lam ^ 2 +
        9549217038336 * lam +
      1376988119040 =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_five_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_five

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_five : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint 5
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_five

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_five

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_five (v : Obelisk.Readings.ProductChannel.Vec)
  (hblind :
    ∀ (k m : ℕ),
      m < 5 →
        Obelisk.Readings.ProductChannel.finePooled 5
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true 5) k v) m =
          0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite 5 s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_five
