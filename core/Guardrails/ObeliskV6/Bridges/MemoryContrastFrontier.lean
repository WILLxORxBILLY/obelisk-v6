import ObeliskV6.Bridges.MemoryContrastFrontier

/-! # Guard entries for `ObeliskV6.Bridges.MemoryContrastFrontier`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.MemoryContrastFrontier — `core/ObeliskV6/Bridges/MemoryContrastFrontier.lean` -/

/--
info: @[reducible] def ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 : Type :=
Rat × Rat
-/
#guard_msgs in
#print ObeliskV6.Bridges.MemoryContrastFrontier.Pt2

/--
info: def ObeliskV6.Bridges.MemoryContrastFrontier.inSquare : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 → Prop :=
fun (p : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2) => -1 ≤ p.fst ∧ p.fst ≤ 1 ∧ -1 ≤ p.snd ∧ p.snd ≤ 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.MemoryContrastFrontier.inSquare

/--
info: def ObeliskV6.Bridges.MemoryContrastFrontier.inTri : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 →
  ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 →
    ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 → ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 → Prop :=
fun (A B C p : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2) =>
  ∃ (w1 : Rat),
    ∃ (w2 : Rat),
      ∃ (w3 : Rat),
        0 ≤ w1 ∧
          0 ≤ w2 ∧
            0 ≤ w3 ∧
              w1 + w2 + w3 = 1 ∧
                p.fst = w1 * A.fst + w2 * B.fst + w3 * C.fst ∧ p.snd = w1 * A.snd + w2 * B.snd + w3 * C.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.MemoryContrastFrontier.inTri

/--
info: def ObeliskV6.Bridges.MemoryContrastFrontier.containsDiamond : Rat →
  ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 →
    ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 → ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 → Prop :=
fun (lam : Rat) (A B C : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2) =>
  ObeliskV6.Bridges.MemoryContrastFrontier.inTri A B C (lam, 0) ∧
    ObeliskV6.Bridges.MemoryContrastFrontier.inTri A B C (-lam, 0) ∧
      ObeliskV6.Bridges.MemoryContrastFrontier.inTri A B C (0, lam) ∧
        ObeliskV6.Bridges.MemoryContrastFrontier.inTri A B C (0, -lam)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MemoryContrastFrontier.containsDiamond

/--
info: def ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 : Rat →
  ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 → ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 :=
fun (a : Rat) (p : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2) => (a * p.fst, -(a * p.snd))
-/
#guard_msgs in
#print ObeliskV6.Bridges.MemoryContrastFrontier.gateS0

/--
info: def ObeliskV6.Bridges.MemoryContrastFrontier.gateS1 : Rat →
  ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 → ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 :=
fun (b : Rat) (p : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2) => (b * p.snd, b * p.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MemoryContrastFrontier.gateS1

/--
info: 'ObeliskV6.Bridges.MemoryContrastFrontier.golden_bound_axis_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemoryContrastFrontier.golden_bound_axis_pair

/--
info: ObeliskV6.Bridges.MemoryContrastFrontier.golden_bound_axis_pair (u v w lam : Rat) (hu : -1 ≤ u ∧ u ≤ 1)
  (hv : -1 ≤ v ∧ v ≤ 1) (hw : -1 ≤ w ∧ w ≤ 1) (hlam : 0 < lam)
  (hD : ObeliskV6.Bridges.MemoryContrastFrontier.containsDiamond lam (u, 0) (v, w) (v, -w)) : lam * lam + lam ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemoryContrastFrontier.golden_bound_axis_pair

/--
info: 'ObeliskV6.Bridges.MemoryContrastFrontier.reflection_triangle_golden_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemoryContrastFrontier.reflection_triangle_golden_bound

/--
info: ObeliskV6.Bridges.MemoryContrastFrontier.reflection_triangle_golden_bound
  (A B C : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2) (lam : Rat)
  (hA : ObeliskV6.Bridges.MemoryContrastFrontier.inSquare A) (hB : ObeliskV6.Bridges.MemoryContrastFrontier.inSquare B)
  (hC : ObeliskV6.Bridges.MemoryContrastFrontier.inSquare C) (hlam : 0 < lam)
  (hS0 :
    ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 A = A ∧ ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 B = C ∨
      ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 B = B ∧
          ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 A = C ∨
        ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 C = C ∧
            ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 A = B ∨
          ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 A = A ∧
            ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 B = B ∧
              ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 C = C)
  (hD : ObeliskV6.Bridges.MemoryContrastFrontier.containsDiamond lam A B C) : lam * lam + lam ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemoryContrastFrontier.reflection_triangle_golden_bound

/--
info: 'ObeliskV6.Bridges.MemoryContrastFrontier.refute_damping_iff_at_two_thirds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemoryContrastFrontier.refute_damping_iff_at_two_thirds

/--
info: ObeliskV6.Bridges.MemoryContrastFrontier.refute_damping_iff_at_two_thirds :
  have a := 1;
  have b := 1 / 2;
  have lam := 2 / 3;
  1 / (a * a) + 1 / (b * b) ≥ 4 ∧
    lam ≤ 2 / 3 ∧
      ¬∃ (A : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2),
          ∃ (B : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2),
            ∃ (C : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2),
              ObeliskV6.Bridges.MemoryContrastFrontier.inSquare A ∧
                ObeliskV6.Bridges.MemoryContrastFrontier.inSquare B ∧
                  ObeliskV6.Bridges.MemoryContrastFrontier.inSquare C ∧
                    (ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 A = A ∧
                          ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 B = C ∨
                        ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 B = B ∧
                            ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 A = C ∨
                          ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 C = C ∧
                              ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 A = B ∨
                            ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 A = A ∧
                              ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 B = B ∧
                                ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 1 C = C) ∧
                      ObeliskV6.Bridges.MemoryContrastFrontier.containsDiamond lam A B C
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemoryContrastFrontier.refute_damping_iff_at_two_thirds

/--
info: def ObeliskV6.Bridges.MemoryContrastFrontier.T1 : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 :=
(-1, -1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MemoryContrastFrontier.T1

/--
info: def ObeliskV6.Bridges.MemoryContrastFrontier.T2 : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 :=
(1, -1 / 3)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MemoryContrastFrontier.T2

/--
info: def ObeliskV6.Bridges.MemoryContrastFrontier.T3 : ObeliskV6.Bridges.MemoryContrastFrontier.Pt2 :=
(-1 / 3, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.MemoryContrastFrontier.T3

/--
info: 'ObeliskV6.Bridges.MemoryContrastFrontier.T_in_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemoryContrastFrontier.T_in_square

/--
info: ObeliskV6.Bridges.MemoryContrastFrontier.T_in_square :
  ObeliskV6.Bridges.MemoryContrastFrontier.inSquare ObeliskV6.Bridges.MemoryContrastFrontier.T1 ∧
    ObeliskV6.Bridges.MemoryContrastFrontier.inSquare ObeliskV6.Bridges.MemoryContrastFrontier.T2 ∧
      ObeliskV6.Bridges.MemoryContrastFrontier.inSquare ObeliskV6.Bridges.MemoryContrastFrontier.T3
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemoryContrastFrontier.T_in_square

/--
info: 'ObeliskV6.Bridges.MemoryContrastFrontier.diamond_in_T' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemoryContrastFrontier.diamond_in_T

/--
info: ObeliskV6.Bridges.MemoryContrastFrontier.diamond_in_T :
  ObeliskV6.Bridges.MemoryContrastFrontier.containsDiamond (2 / 3) ObeliskV6.Bridges.MemoryContrastFrontier.T1
    ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemoryContrastFrontier.diamond_in_T

/--
info: 'ObeliskV6.Bridges.MemoryContrastFrontier.T_invariant_aS0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemoryContrastFrontier.T_invariant_aS0

/--
info: ObeliskV6.Bridges.MemoryContrastFrontier.T_invariant_aS0 (a : Rat) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
  ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
      ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
      (ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 a ObeliskV6.Bridges.MemoryContrastFrontier.T1) ∧
    ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
        ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
        (ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 a ObeliskV6.Bridges.MemoryContrastFrontier.T2) ∧
      ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
        ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
        (ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 a ObeliskV6.Bridges.MemoryContrastFrontier.T3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemoryContrastFrontier.T_invariant_aS0

/--
info: 'ObeliskV6.Bridges.MemoryContrastFrontier.T_invariant_bS1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemoryContrastFrontier.T_invariant_bS1

/--
info: ObeliskV6.Bridges.MemoryContrastFrontier.T_invariant_bS1 (b : Rat) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
  ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
      ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
      (ObeliskV6.Bridges.MemoryContrastFrontier.gateS1 b ObeliskV6.Bridges.MemoryContrastFrontier.T1) ∧
    ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
        ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
        (ObeliskV6.Bridges.MemoryContrastFrontier.gateS1 b ObeliskV6.Bridges.MemoryContrastFrontier.T2) ∧
      ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
        ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
        (ObeliskV6.Bridges.MemoryContrastFrontier.gateS1 b ObeliskV6.Bridges.MemoryContrastFrontier.T3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemoryContrastFrontier.T_invariant_bS1

/--
info: 'ObeliskV6.Bridges.MemoryContrastFrontier.sufficient_two_thirds_region' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.MemoryContrastFrontier.sufficient_two_thirds_region

/--
info: ObeliskV6.Bridges.MemoryContrastFrontier.sufficient_two_thirds_region :
  ObeliskV6.Bridges.MemoryContrastFrontier.inSquare ObeliskV6.Bridges.MemoryContrastFrontier.T1 ∧
    ObeliskV6.Bridges.MemoryContrastFrontier.inSquare ObeliskV6.Bridges.MemoryContrastFrontier.T2 ∧
      ObeliskV6.Bridges.MemoryContrastFrontier.inSquare ObeliskV6.Bridges.MemoryContrastFrontier.T3 ∧
        ObeliskV6.Bridges.MemoryContrastFrontier.containsDiamond (2 / 3) ObeliskV6.Bridges.MemoryContrastFrontier.T1
            ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3 ∧
          (∀ (a : Rat),
              0 ≤ a →
                a ≤ 1 / 2 →
                  ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
                      ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
                      (ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 a ObeliskV6.Bridges.MemoryContrastFrontier.T1) ∧
                    ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
                        ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
                        (ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 a
                          ObeliskV6.Bridges.MemoryContrastFrontier.T2) ∧
                      ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
                        ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
                        (ObeliskV6.Bridges.MemoryContrastFrontier.gateS0 a
                          ObeliskV6.Bridges.MemoryContrastFrontier.T3)) ∧
            ∀ (b : Rat),
              0 ≤ b →
                b ≤ 1 →
                  ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
                      ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
                      (ObeliskV6.Bridges.MemoryContrastFrontier.gateS1 b ObeliskV6.Bridges.MemoryContrastFrontier.T1) ∧
                    ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
                        ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
                        (ObeliskV6.Bridges.MemoryContrastFrontier.gateS1 b
                          ObeliskV6.Bridges.MemoryContrastFrontier.T2) ∧
                      ObeliskV6.Bridges.MemoryContrastFrontier.inTri ObeliskV6.Bridges.MemoryContrastFrontier.T1
                        ObeliskV6.Bridges.MemoryContrastFrontier.T2 ObeliskV6.Bridges.MemoryContrastFrontier.T3
                        (ObeliskV6.Bridges.MemoryContrastFrontier.gateS1 b ObeliskV6.Bridges.MemoryContrastFrontier.T3)
-/
#guard_msgs in
#check ObeliskV6.Bridges.MemoryContrastFrontier.sufficient_two_thirds_region
