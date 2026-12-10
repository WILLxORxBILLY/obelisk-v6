import ObeliskV6.Bridges.RelationalCoordinate

/-! # Guard entries for `ObeliskV6.Bridges.RelationalCoordinate`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.RelationalCoordinate — `core/ObeliskV6/Bridges/RelationalCoordinate.lean` -/

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.strings2 : List (Nat × Nat) :=
List.flatMap (fun (p : Nat) => List.map (fun (q : Nat) => (p, q)) (List.range 4)) (List.range 4)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.strings2

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.yCount : Nat × Nat → Nat :=
fun (s : Nat × Nat) => (if s.fst = 3 then 1 else 0) + if s.snd = 3 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.yCount

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.strings_9_10' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.strings_9_10

/--
info: ObeliskV6.Bridges.RelationalCoordinate.strings_9_10 :
  (List.filter (fun (s : Nat × Nat) => decide (ObeliskV6.Bridges.RelationalCoordinate.yCount s = 0))
          ObeliskV6.Bridges.RelationalCoordinate.strings2).length =
      9 ∧
    (List.filter (fun (s : Nat × Nat) => decide (ObeliskV6.Bridges.RelationalCoordinate.yCount s % 2 = 0))
            ObeliskV6.Bridges.RelationalCoordinate.strings2).length =
        10 ∧
      List.filter
          (fun (s : Nat × Nat) =>
            decide
              (ObeliskV6.Bridges.RelationalCoordinate.yCount s % 2 = 0 ∧
                ObeliskV6.Bridges.RelationalCoordinate.yCount s ≠ 0))
          ObeliskV6.Bridges.RelationalCoordinate.strings2 =
        [(3, 3)]
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.strings_9_10

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.Jm : ObeliskV6.Bridges.ManyCells.Mat :=
[[0, -1], [1, 0]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.Jm

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.Xm : ObeliskV6.Bridges.ManyCells.Mat :=
[[0, 1], [1, 0]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.Xm

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.Zm : ObeliskV6.Bridges.ManyCells.Mat :=
[[1, 0], [0, -1]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.Zm

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.Im : ObeliskV6.Bridges.ManyCells.Mat :=
[[1, 0], [0, 1]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.Im

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.Q : ObeliskV6.Bridges.ManyCells.Mat :=
ObeliskV6.Bridges.ManyCells.kron ObeliskV6.Bridges.RelationalCoordinate.Jm ObeliskV6.Bridges.RelationalCoordinate.Jm
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.Q

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.locals : List ObeliskV6.Bridges.ManyCells.Mat :=
[ObeliskV6.Bridges.RelationalCoordinate.Im, ObeliskV6.Bridges.RelationalCoordinate.Xm,
  ObeliskV6.Bridges.RelationalCoordinate.Zm]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.locals

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.realStrings : List ObeliskV6.Bridges.ManyCells.Mat :=
List.flatMap
    (fun (A : ObeliskV6.Bridges.ManyCells.Mat) =>
      List.map (fun (B : ObeliskV6.Bridges.ManyCells.Mat) => ObeliskV6.Bridges.ManyCells.kron A B)
        ObeliskV6.Bridges.RelationalCoordinate.locals)
    ObeliskV6.Bridges.RelationalCoordinate.locals ++
  [ObeliskV6.Bridges.RelationalCoordinate.Q]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.realStrings

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.tr4 : ObeliskV6.Bridges.ManyCells.Mat → Int :=
fun (A : ObeliskV6.Bridges.ManyCells.Mat) =>
  List.foldl (fun (acc : Int) (i : Nat) => acc + (List.getD A i []).getD i 0) 0 (List.range (List.length A))
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.tr4

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.trace_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.trace_orthogonal

/--
info: ObeliskV6.Bridges.RelationalCoordinate.trace_orthogonal :
  ((List.range 10).all fun (i : Nat) =>
      (List.range 10).all fun (j : Nat) =>
        ObeliskV6.Bridges.RelationalCoordinate.tr4
            (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.RelationalCoordinate.realStrings.getD i [])
              (ObeliskV6.Bridges.RelationalCoordinate.realStrings.getD j [])) ==
          if i = j then 4 else 0) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.trace_orthogonal

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.Q_twice_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.Q_twice_interior

/--
info: ObeliskV6.Bridges.RelationalCoordinate.Q_twice_interior :
  ObeliskV6.Bridges.RelationalCoordinate.Q =
      ObeliskV6.Bridges.ManyCells.kron ObeliskV6.Bridges.RelationalCoordinate.Jm
        ObeliskV6.Bridges.RelationalCoordinate.Jm ∧
    { a := 0, b := -1, c := 1 }.sq = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.Q_twice_interior

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.congruence_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.congruence_det

/--
info: ObeliskV6.Bridges.RelationalCoordinate.congruence_det (a b c d : Rat) :
  have gJ := (a * 0 + b * 1, a * -1 + b * 0, c * 0 + d * 1, c * -1 + d * 0);
  (gJ.fst * a + gJ.snd.fst * b, gJ.fst * c + gJ.snd.fst * d, gJ.snd.snd.fst * a + gJ.snd.snd.snd * b,
      gJ.snd.snd.fst * c + gJ.snd.snd.snd * d) =
    ((a * d - b * c) * 0, (a * d - b * c) * -1, (a * d - b * c) * 1, (a * d - b * c) * 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.congruence_det

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.sum_sq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.sum_sq_zero

/--
info: ObeliskV6.Bridges.RelationalCoordinate.sum_sq_zero (n : Nat) (f : Nat → Rat)
  (h : (ObeliskV6.Sums.S n fun (i : Nat) => f i * f i) = 0) (i : Nat) : i < n → f i = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.sum_sq_zero

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.S_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.S_zero

/--
info: ObeliskV6.Bridges.RelationalCoordinate.S_zero (n : Nat) : (ObeliskV6.Sums.S n fun (x : Nat) => 0) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.S_zero

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.corner

/--
info: ObeliskV6.Bridges.RelationalCoordinate.corner (n : Nat) (f : Nat → Rat)
  (hf : (ObeliskV6.Sums.S (n + 1) fun (j : Nat) => f j * f j) = 1) (h0 : ∀ (j : Nat), j < n → f j = 0) :
  f n = 1 ∨ f n = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.corner

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.rest

/--
info: ObeliskV6.Bridges.RelationalCoordinate.rest (n : Nat) (f : Nat → Rat)
  (hf : (ObeliskV6.Sums.S (n + 1) fun (j : Nat) => f j * f j) = 1) (hn : f n * f n = 1) (j : Nat) : j < n → f j = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.rest

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.completion_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.completion_iff

/--
info: ObeliskV6.Bridges.RelationalCoordinate.completion_iff (n : Nat) (M : Nat → Nat → Rat)
  (hrow : (ObeliskV6.Sums.S (n + 1) fun (j : Nat) => M n j * M n j) = 1)
  (hcol : (ObeliskV6.Sums.S (n + 1) fun (i : Nat) => M i n * M i n) = 1) :
  (∀ (j : Nat), j < n → M n j = 0) ↔ (∀ (i : Nat), i < n → M i n = 0) ∧ (M n n = 1 ∨ M n n = -1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.completion_iff

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.one_extra_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.one_extra_needed

/--
info: ObeliskV6.Bridges.RelationalCoordinate.one_extra_needed (n : Nat) (M : Nat → Nat → Rat)
  (hrow : (ObeliskV6.Sums.S (n + 1) fun (j : Nat) => M n j * M n j) = 1)
  (hcol : (ObeliskV6.Sums.S (n + 1) fun (i : Nat) => M i n * M i n) = 1) (hmix : ¬∀ (j : Nat), j < n → M n j = 0) :
  ∃ (i : Nat), i < n ∧ M i n ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.one_extra_needed

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.one_extra_suffices' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.one_extra_suffices

/--
info: ObeliskV6.Bridges.RelationalCoordinate.one_extra_suffices (n i : Nat) : i < n + 1 → i < n ∨ i = n
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.one_extra_suffices

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.mT : ObeliskV6.Bridges.ManyCells.Mat → ObeliskV6.Bridges.ManyCells.Mat :=
fun (A : ObeliskV6.Bridges.ManyCells.Mat) =>
  List.map (fun (j : Nat) => List.map (fun (r : List Int) => r.getD j 0) A) (List.range (List.length A))
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.mT

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.madd : ObeliskV6.Bridges.ManyCells.Mat →
  ObeliskV6.Bridges.ManyCells.Mat → ObeliskV6.Bridges.ManyCells.Mat :=
fun (A B : ObeliskV6.Bridges.ManyCells.Mat) =>
  List.map
    (fun (x : List Int × List Int) =>
      match x with
      | (r, t) =>
        List.map
          (fun (x : Int × Int) =>
            match x with
            | (x, y) => x + y)
          (r.zip t))
    (List.zip A B)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.madd

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.flow : Int →
  Int → ObeliskV6.Bridges.ManyCells.Mat → ObeliskV6.Bridges.ManyCells.Mat :=
fun (c s : Int) (K : ObeliskV6.Bridges.ManyCells.Mat) =>
  ObeliskV6.Bridges.RelationalCoordinate.madd (ObeliskV6.Bridges.ManyCells.smulM c (ObeliskV6.Bridges.ManyCells.W 0))
    (ObeliskV6.Bridges.ManyCells.smulM s K)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.flow

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.reach_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.reach_iff

/--
info: ObeliskV6.Bridges.RelationalCoordinate.reach_iff :
  ((List.range 16).all fun (v : Nat) =>
      !(ObeliskV6.Bridges.RelationalCoordinate.mT (ObeliskV6.Bridges.ManyCells.W v) ==
              ObeliskV6.Bridges.ManyCells.smulM (-1) (ObeliskV6.Bridges.ManyCells.W v) &&
            ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W v) (ObeliskV6.Bridges.ManyCells.W v) ==
              ObeliskV6.Bridges.ManyCells.smulM (-1) (ObeliskV6.Bridges.ManyCells.W 0)) ||
        (ObeliskV6.Bridges.ManyCells.mmul
                (ObeliskV6.Bridges.ManyCells.mmul
                  (ObeliskV6.Bridges.RelationalCoordinate.flow 3 4 (ObeliskV6.Bridges.ManyCells.W v))
                  ObeliskV6.Bridges.RelationalCoordinate.Q)
                (ObeliskV6.Bridges.RelationalCoordinate.mT
                  (ObeliskV6.Bridges.RelationalCoordinate.flow 3 4 (ObeliskV6.Bridges.ManyCells.W v))) ==
              ObeliskV6.Bridges.ManyCells.smulM 25 ObeliskV6.Bridges.RelationalCoordinate.Q ||
            ObeliskV6.Bridges.ManyCells.mmul
                (ObeliskV6.Bridges.ManyCells.mmul
                  (ObeliskV6.Bridges.RelationalCoordinate.flow 3 4 (ObeliskV6.Bridges.ManyCells.W v))
                  ObeliskV6.Bridges.RelationalCoordinate.Q)
                (ObeliskV6.Bridges.RelationalCoordinate.mT
                  (ObeliskV6.Bridges.RelationalCoordinate.flow 3 4 (ObeliskV6.Bridges.ManyCells.W v))) ==
              ObeliskV6.Bridges.ManyCells.smulM (-25) ObeliskV6.Bridges.RelationalCoordinate.Q) ==
          (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W v)
              ObeliskV6.Bridges.RelationalCoordinate.Q ==
            ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.RelationalCoordinate.Q
              (ObeliskV6.Bridges.ManyCells.W v))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.reach_iff

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.reachers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.reachers

/--
info: ObeliskV6.Bridges.RelationalCoordinate.reachers :
  List.filter
        (fun (v : Nat) =>
          ObeliskV6.Bridges.RelationalCoordinate.mT (ObeliskV6.Bridges.ManyCells.W v) ==
                ObeliskV6.Bridges.ManyCells.smulM (-1) (ObeliskV6.Bridges.ManyCells.W v) &&
              ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W v) (ObeliskV6.Bridges.ManyCells.W v) ==
                ObeliskV6.Bridges.ManyCells.smulM (-1) (ObeliskV6.Bridges.ManyCells.W 0) &&
            !ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W v)
                  ObeliskV6.Bridges.RelationalCoordinate.Q ==
                ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.RelationalCoordinate.Q
                  (ObeliskV6.Bridges.ManyCells.W v))
        (List.range 16) =
      [7, 11, 13, 14] ∧
    ObeliskV6.Bridges.ManyCells.W 7 =
        ObeliskV6.Bridges.ManyCells.kron ObeliskV6.Bridges.RelationalCoordinate.Jm
          ObeliskV6.Bridges.RelationalCoordinate.Xm ∧
      ObeliskV6.Bridges.ManyCells.W 11 =
          ObeliskV6.Bridges.ManyCells.kron ObeliskV6.Bridges.RelationalCoordinate.Xm
            ObeliskV6.Bridges.RelationalCoordinate.Jm ∧
        ObeliskV6.Bridges.ManyCells.W 13 =
            ObeliskV6.Bridges.ManyCells.kron ObeliskV6.Bridges.RelationalCoordinate.Jm
              ObeliskV6.Bridges.RelationalCoordinate.Zm ∧
          ObeliskV6.Bridges.ManyCells.W 14 =
            ObeliskV6.Bridges.ManyCells.kron ObeliskV6.Bridges.RelationalCoordinate.Zm
              ObeliskV6.Bridges.RelationalCoordinate.Jm
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.reachers

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.read_out' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.read_out

/--
info: ObeliskV6.Bridges.RelationalCoordinate.read_out :
  ObeliskV6.Bridges.ManyCells.mmul
      (ObeliskV6.Bridges.ManyCells.mmul
        (ObeliskV6.Bridges.RelationalCoordinate.flow 3 4
          (ObeliskV6.Bridges.ManyCells.kron ObeliskV6.Bridges.RelationalCoordinate.Jm
            ObeliskV6.Bridges.RelationalCoordinate.Xm))
        ObeliskV6.Bridges.RelationalCoordinate.Q)
      (ObeliskV6.Bridges.RelationalCoordinate.mT
        (ObeliskV6.Bridges.RelationalCoordinate.flow 3 4
          (ObeliskV6.Bridges.ManyCells.kron ObeliskV6.Bridges.RelationalCoordinate.Jm
            ObeliskV6.Bridges.RelationalCoordinate.Xm))) =
    ObeliskV6.Bridges.RelationalCoordinate.madd
      (ObeliskV6.Bridges.ManyCells.smulM (-7) ObeliskV6.Bridges.RelationalCoordinate.Q)
      (ObeliskV6.Bridges.ManyCells.smulM (-24)
        (ObeliskV6.Bridges.ManyCells.kron ObeliskV6.Bridges.RelationalCoordinate.Im
          ObeliskV6.Bridges.RelationalCoordinate.Zm))
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.read_out

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.words_keep_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.words_keep_Q

/--
info: ObeliskV6.Bridges.RelationalCoordinate.words_keep_Q :
  ((List.range 16).all fun (v : Nat) =>
      ObeliskV6.Bridges.ManyCells.mmul
            (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W v)
              ObeliskV6.Bridges.RelationalCoordinate.Q)
            (ObeliskV6.Bridges.RelationalCoordinate.mT (ObeliskV6.Bridges.ManyCells.W v)) ==
          ObeliskV6.Bridges.RelationalCoordinate.Q ||
        ObeliskV6.Bridges.ManyCells.mmul
            (ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W v)
              ObeliskV6.Bridges.RelationalCoordinate.Q)
            (ObeliskV6.Bridges.RelationalCoordinate.mT (ObeliskV6.Bridges.ManyCells.W v)) ==
          ObeliskV6.Bridges.ManyCells.smulM (-1) ObeliskV6.Bridges.RelationalCoordinate.Q) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.words_keep_Q

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.swapM : ObeliskV6.Bridges.ManyCells.Mat :=
[[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.swapM

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.swap_keeps_Q' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.swap_keeps_Q

/--
info: ObeliskV6.Bridges.RelationalCoordinate.swap_keeps_Q :
  ObeliskV6.Bridges.ManyCells.mmul
        (ObeliskV6.Bridges.ManyCells.mmul ObeliskV6.Bridges.RelationalCoordinate.swapM
          ObeliskV6.Bridges.RelationalCoordinate.Q)
        (ObeliskV6.Bridges.RelationalCoordinate.mT ObeliskV6.Bridges.RelationalCoordinate.swapM) =
      ObeliskV6.Bridges.RelationalCoordinate.Q ∧
    ObeliskV6.Bridges.ManyCells.mmul
        (ObeliskV6.Bridges.ManyCells.mmul
          (ObeliskV6.Bridges.ManyCells.kron
            (ObeliskV6.Bridges.RelationalCoordinate.madd ObeliskV6.Bridges.RelationalCoordinate.Xm
              ObeliskV6.Bridges.RelationalCoordinate.Zm)
            ObeliskV6.Bridges.RelationalCoordinate.Im)
          ObeliskV6.Bridges.RelationalCoordinate.Q)
        (ObeliskV6.Bridges.RelationalCoordinate.mT
          (ObeliskV6.Bridges.ManyCells.kron
            (ObeliskV6.Bridges.RelationalCoordinate.madd ObeliskV6.Bridges.RelationalCoordinate.Xm
              ObeliskV6.Bridges.RelationalCoordinate.Zm)
            ObeliskV6.Bridges.RelationalCoordinate.Im)) =
      ObeliskV6.Bridges.ManyCells.smulM (-2) ObeliskV6.Bridges.RelationalCoordinate.Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.swap_keeps_Q

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.sympV : Nat → Nat → Nat → Bool :=
fun (n v w : Nat) =>
  List.foldl
    (fun (acc : Bool) (i : Nat) =>
      acc ^^
        (ObeliskV6.Bridges.ManyCells.bt v i && ObeliskV6.Bridges.ManyCells.bt w (n + i) ^^
          ObeliskV6.Bridges.ManyCells.bt v (n + i) && ObeliskV6.Bridges.ManyCells.bt w i))
    false (List.range n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.sympV

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.noY : Nat → Nat → Bool :=
fun (n v : Nat) =>
  (List.range n).all fun (i : Nat) => !(ObeliskV6.Bridges.ManyCells.bt v i && ObeliskV6.Bridges.ManyCells.bt v (n + i))
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.noY

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.stepC : Nat → List Nat → List Bool → List Bool :=
fun (n : Nat) (gens : List Nat) (S : List Bool) =>
  List.map
    (fun (u : Nat) =>
      S.getD u false ||
        gens.any fun (g : Nat) => ObeliskV6.Bridges.RelationalCoordinate.sympV n u g && S.getD (u ^^^ g) false)
    (List.range (4 ^ n))
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.stepC

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.iterC : Nat → List Nat → Nat → List Bool → List Bool :=
fun (n : Nat) (gens : List Nat) (x : Nat) (x_1 : List Bool) =>
  Nat.brecOn (motive := fun (x : Nat) => List Bool → List Bool) x
    (ObeliskV6.Bridges.RelationalCoordinate.iterC._f n gens) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.iterC

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.closureC : Nat → List Nat → List Bool :=
fun (n : Nat) (gens : List Nat) =>
  ObeliskV6.Bridges.RelationalCoordinate.iterC n gens 6
    (List.map (ObeliskV6.Bridges.RelationalCoordinate.noY n) (List.range (4 ^ n)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.closureC

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.Yb : Nat → Nat :=
fun (i : Nat) => 2 ^ i + 2 ^ (3 + i)
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.Yb

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.Xb : Nat → Nat :=
fun (i : Nat) => 2 ^ i
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.Xb

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.pathGens : List Nat :=
[ObeliskV6.Bridges.RelationalCoordinate.Yb 0, ObeliskV6.Bridges.RelationalCoordinate.Yb 1,
  ObeliskV6.Bridges.RelationalCoordinate.Yb 2,
  ObeliskV6.Bridges.RelationalCoordinate.Yb 0 + ObeliskV6.Bridges.RelationalCoordinate.Xb 1,
  ObeliskV6.Bridges.RelationalCoordinate.Xb 0 + ObeliskV6.Bridges.RelationalCoordinate.Yb 1,
  ObeliskV6.Bridges.RelationalCoordinate.Yb 1 + ObeliskV6.Bridges.RelationalCoordinate.Xb 2,
  ObeliskV6.Bridges.RelationalCoordinate.Xb 1 + ObeliskV6.Bridges.RelationalCoordinate.Yb 2]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.pathGens

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.directedGens : List Nat :=
[ObeliskV6.Bridges.RelationalCoordinate.Yb 0, ObeliskV6.Bridges.RelationalCoordinate.Yb 1,
  ObeliskV6.Bridges.RelationalCoordinate.Yb 2,
  ObeliskV6.Bridges.RelationalCoordinate.Yb 0 + ObeliskV6.Bridges.RelationalCoordinate.Xb 1,
  ObeliskV6.Bridges.RelationalCoordinate.Yb 2 + ObeliskV6.Bridges.RelationalCoordinate.Xb 1]
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.directedGens

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.yParityEven : Nat → Nat → Bool :=
fun (n v : Nat) =>
  (List.filter (fun (i : Nat) => ObeliskV6.Bridges.ManyCells.bt v i && ObeliskV6.Bridges.ManyCells.bt v (n + i))
          (List.range n)).length %
      2 ==
    0
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.yParityEven

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.closure_path' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.closure_path

/--
info: ObeliskV6.Bridges.RelationalCoordinate.closure_path :
  (List.filter id
          (ObeliskV6.Bridges.RelationalCoordinate.closureC 3 ObeliskV6.Bridges.RelationalCoordinate.pathGens)).length =
      36 ∧
    ((List.range 64).all fun (v : Nat) =>
        (ObeliskV6.Bridges.RelationalCoordinate.closureC 3 ObeliskV6.Bridges.RelationalCoordinate.pathGens).getD v
            false ==
          ObeliskV6.Bridges.RelationalCoordinate.yParityEven 3 v) =
      true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.closure_path

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.closure_directed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.closure_directed

/--
info: ObeliskV6.Bridges.RelationalCoordinate.closure_directed :
  (List.filter id
          (ObeliskV6.Bridges.RelationalCoordinate.closureC 3
            ObeliskV6.Bridges.RelationalCoordinate.directedGens)).length =
      35 ∧
    (ObeliskV6.Bridges.RelationalCoordinate.closureC 3 ObeliskV6.Bridges.RelationalCoordinate.directedGens).getD
        (ObeliskV6.Bridges.RelationalCoordinate.Yb 0 + ObeliskV6.Bridges.RelationalCoordinate.Yb 2) false =
      false
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.closure_directed

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.Y1Y3_hidden' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.Y1Y3_hidden

/--
info: ObeliskV6.Bridges.RelationalCoordinate.Y1Y3_hidden :
  (ObeliskV6.Bridges.RelationalCoordinate.directedGens.all fun (g : Nat) =>
      !ObeliskV6.Bridges.RelationalCoordinate.sympV 3
          (ObeliskV6.Bridges.RelationalCoordinate.Yb 0 + ObeliskV6.Bridges.RelationalCoordinate.Yb 2) g) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.Y1Y3_hidden

/--
info: def ObeliskV6.Bridges.RelationalCoordinate.outerI : List Int → ObeliskV6.Bridges.ManyCells.Mat :=
fun (u : List Int) => List.map (fun (x : Int) => List.map (fun (y : Int) => x * y) u) u
-/
#guard_msgs in
#print ObeliskV6.Bridges.RelationalCoordinate.outerI

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.bell_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.bell_split

/--
info: ObeliskV6.Bridges.RelationalCoordinate.bell_split :
  ObeliskV6.Bridges.RelationalCoordinate.madd (ObeliskV6.Bridges.RelationalCoordinate.outerI [1, 0, 0, 1])
        (ObeliskV6.Bridges.RelationalCoordinate.outerI [0, 1, -1, 0]) =
      ObeliskV6.Bridges.RelationalCoordinate.madd (ObeliskV6.Bridges.ManyCells.W 0)
        ObeliskV6.Bridges.RelationalCoordinate.Q ∧
    ObeliskV6.Bridges.RelationalCoordinate.madd (ObeliskV6.Bridges.RelationalCoordinate.outerI [1, 0, 0, -1])
          (ObeliskV6.Bridges.RelationalCoordinate.outerI [0, 1, 1, 0]) =
        ObeliskV6.Bridges.RelationalCoordinate.madd (ObeliskV6.Bridges.ManyCells.W 0)
          (ObeliskV6.Bridges.ManyCells.smulM (-1) ObeliskV6.Bridges.RelationalCoordinate.Q) ∧
      ((List.range 9).all fun (i : Nat) =>
            ObeliskV6.Bridges.RelationalCoordinate.tr4
                (ObeliskV6.Bridges.ManyCells.mmul
                  (ObeliskV6.Bridges.RelationalCoordinate.madd (ObeliskV6.Bridges.ManyCells.W 0)
                    ObeliskV6.Bridges.RelationalCoordinate.Q)
                  (ObeliskV6.Bridges.RelationalCoordinate.realStrings.getD i [])) ==
              ObeliskV6.Bridges.RelationalCoordinate.tr4
                (ObeliskV6.Bridges.ManyCells.mmul
                  (ObeliskV6.Bridges.RelationalCoordinate.madd (ObeliskV6.Bridges.ManyCells.W 0)
                    (ObeliskV6.Bridges.ManyCells.smulM (-1) ObeliskV6.Bridges.RelationalCoordinate.Q))
                  (ObeliskV6.Bridges.RelationalCoordinate.realStrings.getD i []))) =
          true ∧
        ObeliskV6.Bridges.RelationalCoordinate.tr4
              (ObeliskV6.Bridges.ManyCells.mmul
                (ObeliskV6.Bridges.RelationalCoordinate.madd (ObeliskV6.Bridges.ManyCells.W 0)
                  ObeliskV6.Bridges.RelationalCoordinate.Q)
                ObeliskV6.Bridges.RelationalCoordinate.Q) =
            4 ∧
          ObeliskV6.Bridges.RelationalCoordinate.tr4
              (ObeliskV6.Bridges.ManyCells.mmul
                (ObeliskV6.Bridges.RelationalCoordinate.madd (ObeliskV6.Bridges.ManyCells.W 0)
                  (ObeliskV6.Bridges.ManyCells.smulM (-1) ObeliskV6.Bridges.RelationalCoordinate.Q))
                ObeliskV6.Bridges.RelationalCoordinate.Q) =
            -4
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.bell_split

/--
info: 'ObeliskV6.Bridges.RelationalCoordinate.Q_in_bell_lagrangian' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.RelationalCoordinate.Q_in_bell_lagrangian

/--
info: ObeliskV6.Bridges.RelationalCoordinate.Q_in_bell_lagrangian :
  ObeliskV6.Bridges.ManyCells.mmul (ObeliskV6.Bridges.ManyCells.W 3) (ObeliskV6.Bridges.ManyCells.W 12) =
      ObeliskV6.Bridges.RelationalCoordinate.Q ∧
    ObeliskV6.Bridges.ManyCells.lagrangians.contains [0, 3, 12, 15] = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.RelationalCoordinate.Q_in_bell_lagrangian
