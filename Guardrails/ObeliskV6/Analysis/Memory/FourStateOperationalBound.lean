import ObeliskV6.Analysis.Memory.FourStateOperationalBound

/-! # Guard entries for `ObeliskV6.Analysis.Memory.FourStateOperationalBound`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.FourStateOperationalBound — `ObeliskV6/Analysis/Memory/FourStateOperationalBound.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN.{u_1} : ℕ →
  (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) → {ι : Type u_1} → (ι → Fin 3 → ℝ) → Prop :=
fun (n : ℕ) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type u_1} (p : ι → Fin 3 → ℝ) =>
  ∃ (W : Matrix (Fin 3) (Fin n) ℝ) (T : Fin 2 → Matrix (Fin n) (Fin n) ℝ),
    (∀ (j : Fin n), W 0 j = 1) ∧
      (∀ (a : Fin 2) (i j : Fin n), 0 ≤ T a i j) ∧
        (∀ (a : Fin 2) (j : Fin n), ∑ i : Fin n, T a i j = 1) ∧
          (∀ (a : Fin 2), W * T a = G a * W) ∧
            ∀ (i : ι), ∃ (μ : Fin n → ℝ), (∀ (j : Fin n), 0 ≤ μ j) ∧ ∑ j : Fin n, μ j = 1 ∧ W.mulVec μ = p i
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizesN_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizesN_four

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizesN_four.{u_1} (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
  {ι : Type u_1} (p : ι → Fin 3 → ℝ) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 4 G p ↔
    ObeliskV6.Analysis.Memory.FourStatePolygon.Realizes4 G p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizesN_four

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBound.InvariantPolygonN.{u_1} : ℕ →
  (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) → {ι : Type u_1} → (ι → Fin 3 → ℝ) → Prop :=
fun (n : ℕ) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type u_1} (p : ι → Fin 3 → ℝ) =>
  ∃ (v : Fin n → Fin 3 → ℝ),
    (∀ (j : Fin n), v j 0 = 1) ∧
      (∀ (a : Fin 2),
          ∀ x ∈ (convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (Set.range v),
            (G a).mulVec x ∈ (convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (Set.range v)) ∧
        ∀ (i : ι), p i ∈ (convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (Set.range v)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBound.InvariantPolygonN

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizesN_iff_polygonN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizesN_iff_polygonN

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizesN_iff_polygonN.{u_1} (n : ℕ)
  (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type u_1} (p : ι → Fin 3 → ℝ) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN n G p ↔
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.InvariantPolygonN n G p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizesN_iff_polygonN

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate : ℝ → ℝ → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
fun (a b : ℝ) => ![ObeliskV6.Analysis.Memory.CommonMemory.gateU a, ObeliskV6.Analysis.Memory.CommonMemory.gateV b]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond : ℝ → Fin 4 → Fin 3 → ℝ :=
fun (l : ℝ) => ![![1, l, 0], ![1, -l, 0], ![1, 0, l], ![1, 0, -l]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.spans_of_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.spans_of_holds

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.spans_of_holds {n : ℕ} (l : ℝ) (hl : l ≠ 0)
  (W : Matrix (Fin 3) (Fin n) ℝ)
  (hp : ∀ (i : Fin 4), ∃ (μ : Fin n → ℝ), W.mulVec μ = ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l i)
  (y : Fin 3 → ℝ) (hy : Matrix.vecMul y W = 0) : y = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.spans_of_holds

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.three_le_of_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.three_le_of_holds

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.three_le_of_holds {n : ℕ} (l : ℝ) (hl : l ≠ 0)
  (W : Matrix (Fin 3) (Fin n) ℝ)
  (hp :
    ∀ (i : Fin 4), ∃ (μ : Fin n → ℝ), W.mulVec μ = ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l i) :
  3 ≤ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.three_le_of_holds

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.det_ne_zero_of_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.det_ne_zero_of_holds

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.det_ne_zero_of_holds (l : ℝ) (hl : l ≠ 0)
  (W : Matrix (Fin 3) (Fin 3) ℝ)
  (hp :
    ∀ (i : Fin 4), ∃ (μ : Fin 3 → ℝ), W.mulVec μ = ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l i) :
  W.det ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.det_ne_zero_of_holds

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.three_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.three_bound

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.three_bound (a b l : ℝ) (ha : 0 < a) (hb : 0 < b) (hl : l ≠ 0)
  (h :
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 3
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)) :
  4 ≤ 1 / a ^ 2 + 1 / b ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.three_bound

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.not_realizes_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.not_realizes_le_two

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.not_realizes_le_two (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
  (hl : l ≠ 0) (n : ℕ) (hn : n ≤ 2) :
  ¬ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN n G
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.not_realizes_le_two

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizes_of_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizes_of_common

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizes_of_common (a b l : ℝ)
  (h : ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel a b l) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 3
    (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b)
    (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.realizes_of_common

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
fun (l : ℝ) =>
  (Matrix.of : (Fin 4 → Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) fun (j i : Fin 4) =>
    ![ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX l 1, ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX l (-1),
        ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ l 1, ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ l (-1)]
      i j
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.sq_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.sq_holds

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.sq_holds (l : ℝ) (i : Fin 4) :
  (ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW.mulVec fun (j : Fin 4) =>
      ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP l j i) =
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.sq_holds

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.four_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.four_realizes

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.four_realizes (a b l : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
  (hb1 : b ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 4
    (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b)
    (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.four_realizes

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.least_hidden_states' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.least_hidden_states

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.least_hidden_states (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
  (hb : 0 < b) (hb1 : b ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1 / 2) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 4
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ∧
    (ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 3
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b)
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ↔
        4 ≤ 1 / a ^ 2 + 1 / b ^ 2) ∧
      ∀ n ≤ 2,
        ¬ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN n
            (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b)
            (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.least_hidden_states

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.minimum_off_cone_unrestricted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.minimum_off_cone_unrestricted

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.minimum_off_cone_unrestricted (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
  (hb : 0 < b) (hb1 : b ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1 / 2) (h : 1 / a ^ 2 + 1 / b ^ 2 < 4) :
  (∀ (n : ℕ),
      ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN n
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b)
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) →
        4 ≤ n) ∧
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 4
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.minimum_off_cone_unrestricted

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.no_invariant_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.no_invariant_triangle

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.no_invariant_triangle (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
  (hb : 0 < b) (hb1 : b ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1 / 2) (h : 1 / a ^ 2 + 1 / b ^ 2 < 4) :
  ¬ObeliskV6.Analysis.Memory.FourStateOperationalBound.InvariantPolygonN 3
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.no_invariant_triangle

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.invariant_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.invariant_square

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.invariant_square (a b l : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
  (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
  ObeliskV6.Analysis.Memory.FourStatePolygon.InvariantPolygon4
    (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b)
    (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.invariant_square

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.pair_needs_four_unrestricted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.pair_needs_four_unrestricted

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.pair_needs_four_unrestricted (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
  (hb : 0 < b) (hb1 : b ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1 / 2) (h : 1 / a ^ 2 + 1 / b ^ 2 < 4) (n : ℕ) (hn : n ≤ 3) :
  ¬ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN n
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b)
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.pair_needs_four_unrestricted

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword : (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) →
  List (Fin 2) → Matrix (Fin 3) (Fin 3) ℝ :=
fun (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (w : List (Fin 2)) => (List.map G w).prod
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.intertwine_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.intertwine_word

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.intertwine_word (W : Matrix (Fin 3) (Fin 4) ℝ)
  (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (hWT : ∀ (a : Fin 2), W * T a = G a * W)
  (w : List (Fin 2)) :
  W * ObeliskV6.Analysis.Memory.FourStatePolygon.word T w =
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword G w * W
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.intertwine_word

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.record_eq_gates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.record_eq_gates

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.record_eq_gates
  (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
  (hWT : ∀ (a : Fin 2), M.W * M.T a = G a * M.W) (w : List (Fin 2)) :
  M.record w = ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword G w * (M.W * M.P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.record_eq_gates

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.record_determined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.record_determined

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.record_determined
  (M M' : ObeliskV6.Analysis.Memory.FourStatePolygon.Model) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
  (hWT : ∀ (a : Fin 2), M.W * M.T a = G a * M.W) (hWT' : ∀ (a : Fin 2), M'.W * M'.T a = G a * M'.W)
  (hprep : M.W * M.P = M'.W * M'.P) (w : List (Fin 2)) : M.record w = M'.record w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.record_determined

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat : ℝ → Matrix (Fin 3) (Fin 4) ℝ :=
fun (l : ℝ) =>
  (Matrix.of : (Fin 3 → Fin 4 → ℝ) → Matrix (Fin 3) (Fin 4) ℝ) fun (r : Fin 3) (i : Fin 4) =>
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l i r
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBound.squareModel : ℝ →
  ℝ → ℝ → ObeliskV6.Analysis.Memory.FourStatePolygon.Model :=
fun (a b l : ℝ) =>
  { W := ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW,
    T := ![ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU a, ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV b],
    P := ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP l }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBound.squareModel

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_prep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_prep

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_prep (l : ℝ) :
  ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW * ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP l =
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_prep

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP_eq

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP_eq (l : ℝ) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP l =
    !![(1 + l) / 2, (1 - l) / 2, 0, 0;
      0, 0, (1 + l) / 2, (1 - l) / 2;
      (1 - l) / 2, (1 + l) / 2, 0, 0;
      0, 0, (1 - l) / 2, (1 + l) / 2]
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP_eq

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP_det

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP_det (l : ℝ) :
  (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP l).det = -l ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.diaP_det

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat_rank

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat_rank (l : ℝ) (hl : l ≠ 0) :
  (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l).rank = 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat_rank

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_carries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_carries

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_carries (a b : ℝ) (c : Fin 2) :
  (ObeliskV6.Analysis.Memory.FourStateOperationalBound.squareModel a b 0).W *
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.squareModel a b 0).T c =
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b c *
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.squareModel a b 0).W
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_carries

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_closure

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_closure (a b l : ℝ) (hl : l ≠ 0)
  (M' : ObeliskV6.Analysis.Memory.FourStatePolygon.Model) (hP' : IsUnit M'.P.det)
  (hagree :
    ∀ (w : List (Fin 2)),
      w.length ≤ 2 → (ObeliskV6.Analysis.Memory.FourStateOperationalBound.squareModel a b l).record w = M'.record w)
  (w : List (Fin 2)) : (ObeliskV6.Analysis.Memory.FourStateOperationalBound.squareModel a b l).record w = M'.record w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_closure

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_record_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_record_all

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_record_all (a b l : ℝ) (hl : l ≠ 0)
  (M' : ObeliskV6.Analysis.Memory.FourStatePolygon.Model) (hP' : IsUnit M'.P.det)
  (hagree :
    ∀ (w : List (Fin 2)),
      w.length ≤ 2 → (ObeliskV6.Analysis.Memory.FourStateOperationalBound.squareModel a b l).record w = M'.record w)
  (w : List (Fin 2)) :
  M'.record w =
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a b) w *
      ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.square_record_all

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 →
  Matrix (Fin 3) (Fin 3) ℝ :=
fun (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) => !![1, 0, 0; 0, L.1, L.2.1; 0, L.2.2.1, L.2.2.2]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun : Matrix (Fin 3) (Fin 3) ℝ →
  ObeliskV6.Forms.CommonFace.Coord.M3 ℝ :=
fun (U : Matrix (Fin 3) (Fin 3) ℝ) (i j : ℕ) =>
  if hi : i < 3 then if hj : j < 3 then U ⟨j, hj⟩ ⟨i, hi⟩ else 0 else if j = 0 then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.quot_onFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.quot_onFun

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.quot_onFun (U : Matrix (Fin 3) (Fin 3) ℝ) :
  ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun U) =
    (U 0 0 - U 0 2, U 1 0 - U 1 2, U 0 1 - U 0 2, U 1 1 - U 1 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.quot_onFun

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.stochastic_onFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.stochastic_onFun

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.stochastic_onFun (U : Matrix (Fin 3) (Fin 3) ℝ)
  (h0 : ∀ (i j : Fin 3), 0 ≤ U i j) (h1 : ∀ (j : Fin 3), ∑ i : Fin 3, U i j = 1) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.Stochastic (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun U)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.stochastic_onFun

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.qform_onFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.qform_onFun

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.qform_onFun (U V : Matrix (Fin 3) (Fin 3) ℝ)
  (hU : ∀ (j : Fin 3), ∑ i : Fin 3, U i j = 1) (hV : ∀ (j : Fin 3), ∑ i : Fin 3, V i j = 1) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform
      (ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun U))
      (ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun V)) =
    ((U * V).trace - 1 - (U.trace - 1) * (V.trace - 1) / 2) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.qform_onFun

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.trace_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.trace_lift

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.trace_lift (L : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) :
  (ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift L).trace =
    1 + ObeliskV6.Analysis.Memory.CommonFaceGram.tr2 L
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.trace_lift

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.trace_lift_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.trace_lift_mul

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.trace_lift_mul (L M : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) :
  (ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift L *
        ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift M).trace =
    1 + ObeliskV6.Analysis.Memory.CommonFaceGram.trMul L M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.trace_lift_mul

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.conj_of_intertwine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.conj_of_intertwine

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.conj_of_intertwine (W U G : Matrix (Fin 3) (Fin 3) ℝ)
  (hW : W.det ≠ 0) (h : W * U = G * W) : U = W⁻¹ * G * W
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.conj_of_intertwine

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.gram_of_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.gram_of_model

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.gram_of_model (W U V : Matrix (Fin 3) (Fin 3) ℝ)
  (L M : ObeliskV6.Analysis.Memory.CommonFaceGram.Q2) (hW : W.det ≠ 0)
  (hUL : W * U = ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift L * W)
  (hVM : W * V = ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift M * W)
  (hU : ∀ (j : Fin 3), ∑ i : Fin 3, U i j = 1) (hV : ∀ (j : Fin 3), ∑ i : Fin 3, V i j = 1) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform
      (ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun U))
      (ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun V)) =
    ObeliskV6.Analysis.Memory.CommonFaceGram.qform L M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.gram_of_model

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ : ℝ → ℂ → ObeliskV6.Analysis.Memory.CommonFaceGram.Q2 :=
fun (a : ℝ) (ω : ℂ) => (a * ω.re, a * ω.im, a * ω.im, -(a * ω.re))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ_apply

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ_apply (a : ℝ) (ω v : ℂ) :
  (↑a : ℂ) * ω * (starRingEnd ℂ : ℂ → ℂ) v =
    {
      re :=
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω).1 * v.re +
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω).2.1 * v.im,
      im :=
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω).2.2.1 * v.re +
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω).2.2.2 * v.im }
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ_apply

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.gateU_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.gateU_eq

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.gateU_eq (a : ℝ) :
  ObeliskV6.Analysis.Memory.CommonMemory.gateU a =
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.gateU_eq

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.gateV_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.gateV_eq

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.gateV_eq (b : ℝ) :
  ObeliskV6.Analysis.Memory.CommonMemory.gateV b =
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ b Complex.I)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.gateV_eq

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.pair_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.pair_gram

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.pair_gram (a : ℝ) (ω : ℂ) (hω : (Complex.normSq : ℂ → ℝ) ω = 1) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1)
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1) =
      a ^ 2 ∧
    ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω)
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω) =
        a ^ 2 ∧
      ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1)
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω) =
        a ^ 2 * ω.re
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.pair_gram

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.invariant_eq_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.invariant_eq_gram

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.invariant_eq_gram (a : ℝ) (ω : ℂ)
  (hω : (Complex.normSq : ℂ → ℝ) ω = 1) :
  2 * a ^ 2 * (1 + ω.re) =
      ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1)
            (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1) +
          2 *
            ObeliskV6.Analysis.Memory.CommonFaceGram.qform
              (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1)
              (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω) +
        ObeliskV6.Analysis.Memory.CommonFaceGram.qform (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω)
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω) ∧
    2 * a ^ 2 * (1 + ω.re) =
      ObeliskV6.Analysis.Memory.CommonFaceGram.qform
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1 +
          ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω)
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1 +
          ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.invariant_eq_gram

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.model_invariant_eq_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.model_invariant_eq_gram

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.model_invariant_eq_gram (a : ℝ) (ω : ℂ)
  (hω : (Complex.normSq : ℂ → ℝ) ω = 1) (W U V : Matrix (Fin 3) (Fin 3) ℝ) (hW : W.det ≠ 0)
  (hU :
    W * U =
      ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1) *
        W)
  (hV :
    W * V =
      ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω) *
        W)
  (hU1 : ∀ (j : Fin 3), ∑ i : Fin 3, U i j = 1) (hV1 : ∀ (j : Fin 3), ∑ i : Fin 3, V i j = 1) :
  2 * a ^ 2 * (1 + ω.re) =
    ObeliskV6.Analysis.Memory.CommonFaceGram.qform
          (ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun U))
          (ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun U)) +
        2 *
          ObeliskV6.Analysis.Memory.CommonFaceGram.qform
            (ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun U))
            (ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun V)) +
      ObeliskV6.Analysis.Memory.CommonFaceGram.qform
        (ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun V))
        (ObeliskV6.Forms.CommonFace.Coord.quot (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun V))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.model_invariant_eq_gram

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.contact_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.contact_gram

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.contact_gram {k : ℕ} [NeZero k] {v p : ZMod k → ℂ} {c : ZMod k}
  {a : ℝ} {ω : ℂ} (h : ObeliskV6.Analysis.Information.MemoryContact.IndexContact v p c a ω) (ha : 0 < a)
  (hω : (Complex.normSq : ℂ → ℝ) ω = 1) (hωi : ω.im ≠ 0)
  (ccw : ∀ (i : ZMod k), 0 < ((starRingEnd ℂ : ℂ → ℂ) (v i) * v (i + 1)).im) :
  ∃ (ρ : ℂ),
    (∀ (i : ZMod k), v (i + 1) = ρ * v i) ∧
      ρ ^ k = 1 ∧
        (Complex.normSq : ℂ → ℝ) ρ = 1 ∧
          ObeliskV6.Analysis.Memory.CommonFaceGram.qform
              (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1 +
                ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω)
              (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1 +
                ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω) =
            2 + 2 * ρ.re
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.contact_gram

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.model_common_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.model_common_face

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.model_common_face (ρ g r a : ℝ) (ω : ℂ) (hρ : 0 < ρ)
  (hρ3 : ρ * ρ = 3) (hr : 0 ≤ r) (hr2 : r * r = 4 * g - 1) (hthr : (1 - r) * (1 - r) / 2 < g)
  (hω : (Complex.normSq : ℂ → ℝ) ω = 1) (hg : a ^ 2 * |ω.re| ≤ a ^ 2 - g) (W U V : Matrix (Fin 3) (Fin 3) ℝ)
  (hW : W.det ≠ 0)
  (hU :
    W * U =
      ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1) *
        W)
  (hV :
    W * V =
      ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a ω) *
        W)
  (hU0 : ∀ (i j : Fin 3), 0 ≤ U i j) (hV0 : ∀ (i j : Fin 3), 0 ≤ V i j) (hU1 : ∀ (j : Fin 3), ∑ i : Fin 3, U i j = 1)
  (hV1 : ∀ (j : Fin 3), ∑ i : Fin 3, V i j = 1) :
  ObeliskV6.Analysis.Memory.CommonFaceGram.leakA (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun U) +
        ObeliskV6.Analysis.Memory.CommonFaceGram.leakA (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun V) ≤
      1 - r ∨
    ObeliskV6.Analysis.Memory.CommonFaceGram.leakB (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun U) +
          ObeliskV6.Analysis.Memory.CommonFaceGram.leakB (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun V) ≤
        1 - r ∨
      ObeliskV6.Analysis.Memory.CommonFaceGram.leakC (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun U) +
          ObeliskV6.Analysis.Memory.CommonFaceGram.leakC (ObeliskV6.Analysis.Memory.FourStateOperationalBound.onFun V) ≤
        1 - r
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.model_common_face

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBound.symmetric_ladder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBound.symmetric_ladder

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBound.symmetric_ladder (a l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hl : 0 < l)
  (hl1 : l ≤ 1 / 2) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a a =
      ![ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a 1),
        ObeliskV6.Analysis.Memory.FourStateOperationalBound.lift
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.reflQ a Complex.I)] ∧
    2 * a ^ 2 * (1 + Complex.I.re) = 2 * a ^ 2 ∧
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 3
            (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a a)
            (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ↔
          2 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 3) ^ 2) ∧
        ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN 4
            (ObeliskV6.Analysis.Memory.FourStateOperationalBound.pairGate a a)
            (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ∧
          2 * a ^ 2 ≤ 4 * Real.cos (Real.pi / 4) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBound.symmetric_ladder
