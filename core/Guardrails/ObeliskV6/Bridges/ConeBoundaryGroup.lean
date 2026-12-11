import ObeliskV6.Bridges.ConeBoundaryGroup

/-! # Guard entries for `ObeliskV6.Bridges.ConeBoundaryGroup`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ConeBoundaryGroup — `core/ObeliskV6/Bridges/ConeBoundaryGroup.lean` -/

/--
info: def ObeliskV6.Bridges.ConeBoundaryGroup.toQ : Bool × ObeliskV6.Cocycles.Z2xZ2.G → ObeliskV6.Bridges.QuaternionClass.Q :=
fun (x : Bool × ObeliskV6.Cocycles.Z2xZ2.G) =>
  ⟨(((if x.fst = true then 4 else 0) + if x.snd.fst = true then 2 else 0) + if x.snd.snd = true then 1 else 0) % 8, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeBoundaryGroup.toQ

/--
info: def ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade : Int × Nat → ObeliskV6.Bridges.QuaternionClass.Q :=
fun (b : Int × Nat) =>
  let n :=
    if (b.fst == 1 && b.snd == 0) = true then 0
    else
      if (b.fst == 1 && b.snd == 12) = true then 1
      else
        if (b.fst == 1 && b.snd == 10) = true then 2
        else
          if (b.fst == -1 && b.snd == 6) = true then 3
          else
            if (b.fst == -1 && b.snd == 0) = true then 4
            else
              if (b.fst == -1 && b.snd == 12) = true then 5
              else
                if (b.fst == -1 && b.snd == 10) = true then 6 else if (b.fst == 1 && b.snd == 6) = true then 7 else 0;
  ⟨n % 8, ⋯⟩
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade

/--
info: def ObeliskV6.Bridges.ConeBoundaryGroup.ratMat : ObeliskV6.Forms.HarmonicQuadruple.M2 Int →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 Int) =>
  { a := (↑M.a : Rat), b := (↑M.b : Rat), c := (↑M.c : Rat), d := (↑M.d : Rat) }
-/
#guard_msgs in
#print ObeliskV6.Bridges.ConeBoundaryGroup.ratMat

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.toQ_hom' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.toQ_hom

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.toQ_hom (s a1 a2 t b1 b2 : Bool) :
  ObeliskV6.Bridges.QuaternionClass.mul (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, a1, a2))
      (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, b1, b2)) =
    ObeliskV6.Bridges.ConeBoundaryGroup.toQ
      (ObeliskV6.Bridges.RefinementTable.emul (ObeliskV6.Bridges.RefinementTable.beta (true, true)) (s, a1, a2)
        (t, b1, b2))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.toQ_hom

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.toQ_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.toQ_injective

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.toQ_injective (s a1 a2 t b1 b2 : Bool) :
  ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, a1, a2) = ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, b1, b2) ↔
    s = t ∧ a1 = b1 ∧ a2 = b2
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.toQ_injective

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.q8_factor' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.q8_factor

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.q8_factor (g : ObeliskV6.Bridges.QuaternionFourClass.G) :
  ObeliskV6.Bridges.QuaternionFourClass.aa g = 0 ↔
    ∃ (s : Bool),
      ∃ (a1 : Bool),
        ∃ (a2 : Bool), ObeliskV6.Bridges.QuaternionFourClass.ι (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, a1, a2)) = g
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.q8_factor

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.cone_q8_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.cone_q8_hom

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.cone_q8_hom (s a1 a2 t b1 b2 : Bool) :
  ObeliskV6.Bridges.QuaternionFourClass.gmul
      (ObeliskV6.Bridges.QuaternionFourClass.ι (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, a1, a2)))
      (ObeliskV6.Bridges.QuaternionFourClass.ι (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (t, b1, b2))) =
    ObeliskV6.Bridges.QuaternionFourClass.ι
      (ObeliskV6.Bridges.ConeBoundaryGroup.toQ
        (ObeliskV6.Bridges.RefinementTable.emul (ObeliskV6.Bridges.RefinementTable.beta (true, true)) (s, a1, a2)
          (t, b1, b2)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.cone_q8_hom

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.cone_lift_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.cone_lift_reads

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.cone_lift_reads (s a1 a2 : Bool) :
  ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade (ObeliskV6.Bridges.RefinementTable.coneLift (s, a1, a2)) =
    ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, a1, a2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.cone_lift_reads

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.lift_compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.lift_compatible

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.lift_compatible (s a1 a2 t b1 b2 : Bool) :
  ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade
      (ObeliskV6.Bridges.RefinementTable.coneLift
        (ObeliskV6.Bridges.RefinementTable.emul (ObeliskV6.Bridges.RefinementTable.beta (true, true)) (s, a1, a2)
          (t, b1, b2))) =
    ObeliskV6.Bridges.QuaternionClass.mul
      (ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade (ObeliskV6.Bridges.RefinementTable.coneLift (s, a1, a2)))
      (ObeliskV6.Bridges.ConeBoundaryGroup.ofBlade (ObeliskV6.Bridges.RefinementTable.coneLift (t, b1, b2)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.lift_compatible

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_X

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_X :
  ObeliskV6.Bridges.ConeBoundaryGroup.ratMat
      (ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.RefinementTable.gX).matrix =
    ObeliskV6.Bridges.SpinBoundary.tX.matrix
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_X

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_Z

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_Z :
  ObeliskV6.Bridges.ConeBoundaryGroup.ratMat
      (ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.RefinementTable.gZ).matrix =
    ObeliskV6.Bridges.SpinBoundary.tZ.matrix
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_Z

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_XZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_XZ

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_XZ :
  ObeliskV6.Bridges.ConeBoundaryGroup.ratMat
      (ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.RefinementTable.gXZ).matrix =
    ObeliskV6.Bridges.SpinBoundary.tXZ.matrix
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.word_matrix_XZ

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.reflections_are_words' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.reflections_are_words

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.reflections_are_words :
  ObeliskV6.Bridges.QuaternionFourClass.ι
        (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, ObeliskV6.Bridges.RefinementTable.gX)) =
      1 ∧
    ObeliskV6.Bridges.ConeBoundaryGroup.ratMat
          (ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.RefinementTable.gX).matrix =
        ObeliskV6.Bridges.SpinBoundary.tX.matrix ∧
      ObeliskV6.Bridges.QuaternionFourClass.ι
            (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, ObeliskV6.Bridges.RefinementTable.gZ)) =
          2 ∧
        ObeliskV6.Bridges.ConeBoundaryGroup.ratMat
              (ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.RefinementTable.gZ).matrix =
            ObeliskV6.Bridges.SpinBoundary.tZ.matrix ∧
          ObeliskV6.Bridges.QuaternionFourClass.ι
                (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, ObeliskV6.Bridges.RefinementTable.gXZ)) =
              3 ∧
            ObeliskV6.Bridges.ConeBoundaryGroup.ratMat
                (ObeliskV6.Bridges.SignedWords.W ObeliskV6.Bridges.RefinementTable.gXZ).matrix =
              ObeliskV6.Bridges.SpinBoundary.tXZ.matrix
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.reflections_are_words

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.characters_on_reflections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.characters_on_reflections

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.characters_on_reflections :
  ObeliskV6.Bridges.BoundaryCharacters.ab
        (ObeliskV6.Bridges.QuaternionFourClass.ι
          (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, ObeliskV6.Bridges.RefinementTable.gX))) =
      (true, false, false) ∧
    ObeliskV6.Bridges.SpinBoundary.tX.sq = 1 ∧
      ObeliskV6.Bridges.BoundaryCharacters.ab
            (ObeliskV6.Bridges.QuaternionFourClass.ι
              (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, ObeliskV6.Bridges.RefinementTable.gZ))) =
          (false, true, false) ∧
        ObeliskV6.Bridges.SpinBoundary.tZ.sq = 1 ∧
          ObeliskV6.Bridges.BoundaryCharacters.ab
                (ObeliskV6.Bridges.QuaternionFourClass.ι
                  (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (false, ObeliskV6.Bridges.RefinementTable.gXZ))) =
              (true, true, false) ∧
            ObeliskV6.Bridges.SpinBoundary.tXZ.sq = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.characters_on_reflections

/--
info: 'ObeliskV6.Bridges.ConeBoundaryGroup.q8_invariant_characters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ConeBoundaryGroup.q8_invariant_characters

/--
info: ObeliskV6.Bridges.ConeBoundaryGroup.q8_invariant_characters (p q s a1 a2 : Bool) :
  (ObeliskV6.Bridges.BoundaryCharacters.IsChar fun (g : ObeliskV6.Bridges.QuaternionFourClass.G) =>
      ObeliskV6.Bridges.BoundaryCharacters.dot3 (p, q, false) (ObeliskV6.Bridges.BoundaryCharacters.ab g)) ∧
    ObeliskV6.Bridges.BoundaryCharacters.dot3 (p, q, false)
        (ObeliskV6.Bridges.BoundaryCharacters.ab
          (ObeliskV6.Bridges.QuaternionFourClass.ι (ObeliskV6.Bridges.ConeBoundaryGroup.toQ (s, a1, a2)))) =
      (p && a2 ^^ q && a1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ConeBoundaryGroup.q8_invariant_characters
