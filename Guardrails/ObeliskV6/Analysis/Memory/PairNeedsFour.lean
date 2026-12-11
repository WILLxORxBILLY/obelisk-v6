import ObeliskV6.Analysis.Memory.PairNeedsFour

/-! # Guard entries for `ObeliskV6.Analysis.Memory.PairNeedsFour`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.PairNeedsFour — `ObeliskV6/Analysis/Memory/PairNeedsFour.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.PairNeedsFour.S0 : Matrix (Fin 2) (Fin 2) ℤ :=
!![1, 0; 0, -1]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PairNeedsFour.S0

/--
info: def ObeliskV6.Analysis.Memory.PairNeedsFour.S1 : Matrix (Fin 2) (Fin 2) ℤ :=
!![0, 1; 1, 0]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PairNeedsFour.S1

/--
info: def ObeliskV6.Analysis.Memory.PairNeedsFour.D4 : List (Matrix (Fin 2) (Fin 2) ℤ) :=
[!![1, 0; 0, 1], !![-1, 0; 0, -1], !![1, 0; 0, -1], !![-1, 0; 0, 1], !![0, 1; 1, 0], !![0, -1; -1, 0], !![0, 1; -1, 0],
  !![0, -1; 1, 0]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PairNeedsFour.D4

/--
info: 'ObeliskV6.Analysis.Memory.PairNeedsFour.D4_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PairNeedsFour.D4_closed

/--
info: ObeliskV6.Analysis.Memory.PairNeedsFour.D4_closed (g : Matrix (Fin 2) (Fin 2) ℤ) :
  g ∈ ObeliskV6.Analysis.Memory.PairNeedsFour.D4 →
    g * ObeliskV6.Analysis.Memory.PairNeedsFour.S0 ∈ ObeliskV6.Analysis.Memory.PairNeedsFour.D4 ∧
      g * ObeliskV6.Analysis.Memory.PairNeedsFour.S1 ∈ ObeliskV6.Analysis.Memory.PairNeedsFour.D4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PairNeedsFour.D4_closed

/--
info: def ObeliskV6.Analysis.Memory.PairNeedsFour.gateOf : ℝ → ℝ → Bool → Matrix (Fin 2) (Fin 2) ℝ :=
fun (a b : ℝ) (x : Bool) =>
  match x with
  | true => a • ObeliskV6.Analysis.Memory.PairNeedsFour.S0.map Int.cast
  | false => b • ObeliskV6.Analysis.Memory.PairNeedsFour.S1.map Int.cast
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PairNeedsFour.gateOf

/--
info: def ObeliskV6.Analysis.Memory.PairNeedsFour.word : ℝ → ℝ → List Bool → Matrix (Fin 2) (Fin 2) ℝ :=
fun (a b : ℝ) (w : List Bool) =>
  List.foldl (fun (M : Matrix (Fin 2) (Fin 2) ℝ) (c : Bool) => M * ObeliskV6.Analysis.Memory.PairNeedsFour.gateOf a b c)
    1 w
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PairNeedsFour.word

/--
info: 'ObeliskV6.Analysis.Memory.PairNeedsFour.map_mul_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PairNeedsFour.map_mul_cast

/--
info: ObeliskV6.Analysis.Memory.PairNeedsFour.map_mul_cast (g h : Matrix (Fin 2) (Fin 2) ℤ) :
  (g * h).map Int.cast = g.map Int.cast * h.map Int.cast
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PairNeedsFour.map_mul_cast

/--
info: 'ObeliskV6.Analysis.Memory.PairNeedsFour.word_type' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PairNeedsFour.word_type

/--
info: ObeliskV6.Analysis.Memory.PairNeedsFour.word_type (a b : ℝ) (w : List Bool) :
  ∃ g ∈ ObeliskV6.Analysis.Memory.PairNeedsFour.D4,
    ObeliskV6.Analysis.Memory.PairNeedsFour.word a b w =
      (a ^ List.count true w * b ^ List.count false w) • g.map Int.cast
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PairNeedsFour.word_type

/--
info: 'ObeliskV6.Analysis.Memory.PairNeedsFour.AB_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PairNeedsFour.AB_turn

/--
info: ObeliskV6.Analysis.Memory.PairNeedsFour.AB_turn (a b : ℝ) :
  ObeliskV6.Analysis.Memory.PairNeedsFour.word a b [true, false] = (a * b) • !![0, 1; -1, 0]
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PairNeedsFour.AB_turn

/--
info: 'ObeliskV6.Analysis.Memory.PairNeedsFour.pair_needs_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PairNeedsFour.pair_needs_four

/--
info: ObeliskV6.Analysis.Memory.PairNeedsFour.pair_needs_four (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
  (hb1 : b ≤ 1) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) (h4 : 1 / a ^ 2 + 1 / b ^ 2 < 4) :
  ¬ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel a b l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PairNeedsFour.pair_needs_four

/--
info: 'ObeliskV6.Analysis.Memory.PairNeedsFour.boundary_needs_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PairNeedsFour.boundary_needs_four

/--
info: ObeliskV6.Analysis.Memory.PairNeedsFour.boundary_needs_four (a b l : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
  (hb1 : b < 1) (hab : a * b = 1 / √3) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) :
  ¬ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel a b l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PairNeedsFour.boundary_needs_four

/--
info: 'ObeliskV6.Analysis.Memory.PairNeedsFour.three_quarters_needs_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PairNeedsFour.three_quarters_needs_four

/--
info: ObeliskV6.Analysis.Memory.PairNeedsFour.three_quarters_needs_four (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) :
  3 * (3 / 4 * (3 / 4)) ^ 2 ≤ 1 ∧ ¬ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel (3 / 4) (3 / 4) l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PairNeedsFour.three_quarters_needs_four

/--
info: 'ObeliskV6.Analysis.Memory.PairNeedsFour.region_needs_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PairNeedsFour.region_needs_four

/--
info: ObeliskV6.Analysis.Memory.PairNeedsFour.region_needs_four (a b l : ℝ) (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) (hb : 3 / 4 ≤ b)
  (hb1 : b ≤ 1) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) : ¬ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel a b l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PairNeedsFour.region_needs_four
