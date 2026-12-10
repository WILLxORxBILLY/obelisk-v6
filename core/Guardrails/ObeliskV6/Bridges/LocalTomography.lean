import ObeliskV6.Bridges.LocalTomography

/-! # Guard entries for `ObeliskV6.Bridges.LocalTomography`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.LocalTomography — `core/ObeliskV6/Bridges/LocalTomography.lean` -/

/--
info: def ObeliskV6.Bridges.LocalTomography.famDim : Nat → Nat → Nat :=
fun (k N : Nat) => N + k * (N * (N - 1) / 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LocalTomography.famDim

/--
info: 'ObeliskV6.Bridges.LocalTomography.famDim_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.famDim_two

/--
info: ObeliskV6.Bridges.LocalTomography.famDim_two (k : Nat) : ObeliskV6.Bridges.LocalTomography.famDim k 2 = k + 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.famDim_two

/--
info: 'ObeliskV6.Bridges.LocalTomography.famDim_four' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.famDim_four

/--
info: ObeliskV6.Bridges.LocalTomography.famDim_four (k : Nat) : ObeliskV6.Bridges.LocalTomography.famDim k 4 = 6 * k + 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.famDim_four

/--
info: 'ObeliskV6.Bridges.LocalTomography.family_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.family_iff

/--
info: ObeliskV6.Bridges.LocalTomography.family_iff (k : Nat) :
  ObeliskV6.Bridges.LocalTomography.famDim k 4 =
      ObeliskV6.Bridges.LocalTomography.famDim k 2 * ObeliskV6.Bridges.LocalTomography.famDim k 2 ↔
    k = 0 ∨ k = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.family_iff

/--
info: 'ObeliskV6.Bridges.LocalTomography.spin_family_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.spin_family_iff

/--
info: ObeliskV6.Bridges.LocalTomography.spin_family_iff (n : Nat) (hn : 1 ≤ n) :
  ObeliskV6.Bridges.LocalTomography.famDim (n - 1) 4 = (n + 1) * (n + 1) ↔ n = 1 ∨ n = 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.spin_family_iff

/--
info: 'ObeliskV6.Bridges.LocalTomography.spin_family_iff_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.spin_family_iff_two

/--
info: ObeliskV6.Bridges.LocalTomography.spin_family_iff_two (n : Nat) (hn : 2 ≤ n) :
  ObeliskV6.Bridges.LocalTomography.famDim (n - 1) 4 = (n + 1) * (n + 1) ↔ n = 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.spin_family_iff_two

/--
info: 'ObeliskV6.Bridges.LocalTomography.excess' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.excess

/--
info: ObeliskV6.Bridges.LocalTomography.excess (k : Nat) :
  ObeliskV6.Bridges.LocalTomography.famDim k 4 + k * k =
    ObeliskV6.Bridges.LocalTomography.famDim k 2 * ObeliskV6.Bridges.LocalTomography.famDim k 2 + 2 * k
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.excess

/--
info: 'ObeliskV6.Bridges.LocalTomography.excess_values' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.excess_values

/--
info: ObeliskV6.Bridges.LocalTomography.excess_values :
  ObeliskV6.Bridges.LocalTomography.famDim 1 4 -
        ObeliskV6.Bridges.LocalTomography.famDim 1 2 * ObeliskV6.Bridges.LocalTomography.famDim 1 2 =
      1 ∧
    ObeliskV6.Bridges.LocalTomography.famDim 2 4 =
        ObeliskV6.Bridges.LocalTomography.famDim 2 2 * ObeliskV6.Bridges.LocalTomography.famDim 2 2 ∧
      ObeliskV6.Bridges.LocalTomography.famDim 4 2 * ObeliskV6.Bridges.LocalTomography.famDim 4 2 -
            ObeliskV6.Bridges.LocalTomography.famDim 4 4 =
          8 ∧
        ObeliskV6.Bridges.LocalTomography.famDim 4 4 = 28 ∧ ObeliskV6.Bridges.LocalTomography.famDim 4 2 = 6
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.excess_values

/--
info: def ObeliskV6.Bridges.LocalTomography.letters : List Nat :=
[0, 1, 2, 3]
-/
#guard_msgs in
#print ObeliskV6.Bridges.LocalTomography.letters

/--
info: def ObeliskV6.Bridges.LocalTomography.realOdd : Nat → Bool :=
fun (l : Nat) => l == 3
-/
#guard_msgs in
#print ObeliskV6.Bridges.LocalTomography.realOdd

/--
info: def ObeliskV6.Bridges.LocalTomography.quatOdd : Nat × Nat → Bool :=
fun (p : Nat × Nat) => p.fst != 0 ^^ p.snd == 3
-/
#guard_msgs in
#print ObeliskV6.Bridges.LocalTomography.quatOdd

/--
info: def ObeliskV6.Bridges.LocalTomography.quatCell : List (Nat × Nat) :=
List.flatMap (fun (a : Nat) => List.map (fun (b : Nat) => (a, b)) ObeliskV6.Bridges.LocalTomography.letters)
  ObeliskV6.Bridges.LocalTomography.letters
-/
#guard_msgs in
#print ObeliskV6.Bridges.LocalTomography.quatCell

/--
info: def ObeliskV6.Bridges.LocalTomography.counts : {β : Type} → List β → (β → Bool) → Nat × Nat × Nat × Nat :=
fun {β : Type} (cell : List β) (odd : β → Bool) =>
  have pairs := List.flatMap (fun (a : β) => List.map (fun (b : β) => (a, b)) cell) cell;
  ((List.filter (fun (a : β) => !odd a) cell).length,
    (List.filter (fun (p : β × β) => odd p.fst == odd p.snd) pairs).length,
    (List.filter (fun (p : β × β) => !odd p.fst && !odd p.snd) pairs).length,
    (List.filter (fun (p : β × β) => odd p.fst && odd p.snd) pairs).length)
-/
#guard_msgs in
#print ObeliskV6.Bridges.LocalTomography.counts

/--
info: 'ObeliskV6.Bridges.LocalTomography.real_counts' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.real_counts

/--
info: ObeliskV6.Bridges.LocalTomography.real_counts :
  ObeliskV6.Bridges.LocalTomography.counts ObeliskV6.Bridges.LocalTomography.letters
      ObeliskV6.Bridges.LocalTomography.realOdd =
    (3, 10, 9, 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.real_counts

/--
info: 'ObeliskV6.Bridges.LocalTomography.complex_counts' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.complex_counts

/--
info: ObeliskV6.Bridges.LocalTomography.complex_counts :
  (ObeliskV6.Bridges.LocalTomography.counts ObeliskV6.Bridges.LocalTomography.letters fun (x : Nat) => false) =
    (4, 16, 16, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.complex_counts

/--
info: 'ObeliskV6.Bridges.LocalTomography.quaternion_counts' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.quaternion_counts

/--
info: ObeliskV6.Bridges.LocalTomography.quaternion_counts :
  ObeliskV6.Bridges.LocalTomography.counts ObeliskV6.Bridges.LocalTomography.quatCell
      ObeliskV6.Bridges.LocalTomography.quatOdd =
    (6, 136, 36, 100)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.quaternion_counts

/--
info: 'ObeliskV6.Bridges.LocalTomography.real_is_strings_9_10' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.real_is_strings_9_10

/--
info: ObeliskV6.Bridges.LocalTomography.real_is_strings_9_10 :
  (ObeliskV6.Bridges.LocalTomography.counts ObeliskV6.Bridges.LocalTomography.letters
              ObeliskV6.Bridges.LocalTomography.realOdd).snd.snd.fst =
      9 ∧
    (ObeliskV6.Bridges.LocalTomography.counts ObeliskV6.Bridges.LocalTomography.letters
              ObeliskV6.Bridges.LocalTomography.realOdd).snd.fst =
        10 ∧
      (List.filter (fun (s : Nat × Nat) => decide (ObeliskV6.Bridges.RelationalCoordinate.yCount s = 0))
              ObeliskV6.Bridges.RelationalCoordinate.strings2).length =
          9 ∧
        (List.filter (fun (s : Nat × Nat) => decide (ObeliskV6.Bridges.RelationalCoordinate.yCount s % 2 = 0))
              ObeliskV6.Bridges.RelationalCoordinate.strings2).length =
          10
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.real_is_strings_9_10

/--
info: def ObeliskV6.Bridges.LocalTomography.cj : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (M : ObeliskV6.Forms.Hermitian.MC) => { a := M.a.conj, b := M.b.conj, c := M.c.conj, d := M.d.conj }
-/
#guard_msgs in
#print ObeliskV6.Bridges.LocalTomography.cj

/--
info: def ObeliskV6.Bridges.LocalTomography.negM : ObeliskV6.Forms.Hermitian.MC → ObeliskV6.Forms.Hermitian.MC :=
fun (M : ObeliskV6.Forms.Hermitian.MC) => { a := -M.a, b := -M.b, c := -M.c, d := -M.d }
-/
#guard_msgs in
#print ObeliskV6.Bridges.LocalTomography.negM

/--
info: 'ObeliskV6.Bridges.LocalTomography.conj_letters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.conj_letters

/--
info: ObeliskV6.Bridges.LocalTomography.conj_letters :
  ObeliskV6.Bridges.LocalTomography.cj ObeliskV6.Forms.Hermitian.Ic = ObeliskV6.Forms.Hermitian.Ic ∧
    ObeliskV6.Bridges.LocalTomography.cj ObeliskV6.Forms.Hermitian.Xc = ObeliskV6.Forms.Hermitian.Xc ∧
      ObeliskV6.Bridges.LocalTomography.cj ObeliskV6.Forms.Hermitian.Zc = ObeliskV6.Forms.Hermitian.Zc ∧
        ObeliskV6.Bridges.LocalTomography.cj ObeliskV6.Forms.Hermitian.Yc =
          ObeliskV6.Bridges.LocalTomography.negM ObeliskV6.Forms.Hermitian.Yc
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.conj_letters

/--
info: 'ObeliskV6.Bridges.LocalTomography.quaternion_letters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.quaternion_letters

/--
info: ObeliskV6.Bridges.LocalTomography.quaternion_letters :
  (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Yc
            (ObeliskV6.Bridges.LocalTomography.cj ObeliskV6.Forms.Hermitian.Ic)).mul
        ObeliskV6.Forms.Hermitian.Yc =
      ObeliskV6.Forms.Hermitian.Ic ∧
    (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Yc
              (ObeliskV6.Bridges.LocalTomography.cj ObeliskV6.Forms.Hermitian.Xc)).mul
          ObeliskV6.Forms.Hermitian.Yc =
        ObeliskV6.Bridges.LocalTomography.negM ObeliskV6.Forms.Hermitian.Xc ∧
      (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Yc
                (ObeliskV6.Bridges.LocalTomography.cj ObeliskV6.Forms.Hermitian.Zc)).mul
            ObeliskV6.Forms.Hermitian.Yc =
          ObeliskV6.Bridges.LocalTomography.negM ObeliskV6.Forms.Hermitian.Zc ∧
        (ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Yc
                (ObeliskV6.Bridges.LocalTomography.cj ObeliskV6.Forms.Hermitian.Yc)).mul
            ObeliskV6.Forms.Hermitian.Yc =
          ObeliskV6.Bridges.LocalTomography.negM ObeliskV6.Forms.Hermitian.Yc
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.quaternion_letters

/--
info: 'ObeliskV6.Bridges.LocalTomography.quaternion_J_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.quaternion_J_sq

/--
info: ObeliskV6.Bridges.LocalTomography.quaternion_J_sq :
  ObeliskV6.Forms.HarmonicQuadruple.M2.mul ObeliskV6.Forms.Hermitian.Yc
      (ObeliskV6.Bridges.LocalTomography.cj ObeliskV6.Forms.Hermitian.Yc) =
    ObeliskV6.Bridges.LocalTomography.negM ObeliskV6.Forms.Hermitian.Ic
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.quaternion_J_sq

/--
info: 'ObeliskV6.Bridges.LocalTomography.tomography_picks_three' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.LocalTomography.tomography_picks_three

/--
info: ObeliskV6.Bridges.LocalTomography.tomography_picks_three {Sys : Type} (isJordan lt hasQubit : Prop)
  (isComplexQuantum : Sys → Prop) (dimOf : Sys → Nat)
  (hBW : ObeliskV6.Cited.LocalTomography.JordanLocalTomography isJordan lt hasQubit isComplexQuantum)
  (hdim : ∀ (s : Sys), isComplexQuantum s → dimOf s = ObeliskV6.Bridges.LocalTomography.famDim 2 2) (hJ : isJordan)
  (hL : lt) (hQ : hasQubit) (s : Sys) :
  dimOf s = 3 + 1 ∧ ObeliskV6.Bridges.LocalTomography.famDim (3 - 1) 4 = (3 + 1) * (3 + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.LocalTomography.tomography_picks_three
