import ObeliskV6.Analysis.Memory.CommonMemoryFour

/-! # Guard entries for `ObeliskV6.Analysis.Memory.CommonMemoryFour`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.CommonMemoryFour — `ObeliskV6/Analysis/Memory/CommonMemoryFour.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW : Matrix (Fin 3) (Fin 4) ℝ :=
!![1, 1, 1, 1; 1, 0, -1, 0; 0, 1, 0, -1]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW

/--
info: def ObeliskV6.Analysis.Memory.CommonMemoryFour.leftMinor : Matrix (Fin 3) (Fin 4) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
fun (W : Matrix (Fin 3) (Fin 4) ℝ) =>
  (Matrix.of : (Fin 3 → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) fun (i j : Fin 3) =>
    W i (Fin.castLE ObeliskV6.Analysis.Memory.CommonMemoryFour.leftMinor._proof_1 j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemoryFour.leftMinor

/--
info: def ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
fun (a : ℝ) =>
  !![(1 + a) / 2, 0, (1 - a) / 2, 0;
    0, (1 - a) / 2, 0, (1 + a) / 2;
    (1 - a) / 2, 0, (1 + a) / 2, 0;
    0, (1 + a) / 2, 0, (1 - a) / 2]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU

/--
info: def ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
fun (b : ℝ) =>
  !![0, (1 + b) / 2, 0, (1 - b) / 2;
    (1 + b) / 2, 0, (1 - b) / 2, 0;
    0, (1 - b) / 2, 0, (1 + b) / 2;
    (1 - b) / 2, 0, (1 + b) / 2, 0]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_carries_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_carries_U

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_carries_U (a : ℝ) :
  ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW * ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU a =
    ObeliskV6.Analysis.Memory.CommonMemory.gateU a * ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_carries_U

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_carries_V' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_carries_V

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_carries_V (b : ℝ) :
  ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW * ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV b =
    ObeliskV6.Analysis.Memory.CommonMemory.gateV b * ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_carries_V

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU_nonneg

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU_nonneg (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (i j : Fin 4) :
  0 ≤ ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU a i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU_nonneg

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV_nonneg

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV_nonneg (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (i j : Fin 4) :
  0 ≤ ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV b i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV_nonneg

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU_col

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU_col (a : ℝ) (j : Fin 4) :
  ∑ i : Fin 4, ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU a i j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.sqU_col

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV_col

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV_col (b : ℝ) (j : Fin 4) :
  ∑ i : Fin 4, ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV b i j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.sqV_col

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_minor_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_minor_det

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_minor_det :
  (ObeliskV6.Analysis.Memory.CommonMemoryFour.leftMinor ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW).det = 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_minor_det

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_means' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_means

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_means (j : Fin 4) :
  ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW 0 j = 1 ∧
    |ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW 1 j| ≤ 1 ∧ |ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW 2 j| ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.sq_means

/--
info: def ObeliskV6.Analysis.Memory.CommonMemoryFour.FourModel : ℝ → ℝ → ℝ → Prop :=
fun (a b l : ℝ) =>
  ∃ (W : Matrix (Fin 3) (Fin 4) ℝ) (U : Matrix (Fin 4) (Fin 4) ℝ) (V : Matrix (Fin 4) (Fin 4) ℝ),
    (ObeliskV6.Analysis.Memory.CommonMemoryFour.leftMinor W).det ≠ 0 ∧
      W * U = ObeliskV6.Analysis.Memory.CommonMemory.gateU a * W ∧
        W * V = ObeliskV6.Analysis.Memory.CommonMemory.gateV b * W ∧
          (∀ (i j : Fin 4), 0 ≤ U i j) ∧
            (∀ (i j : Fin 4), 0 ≤ V i j) ∧
              (∀ (j : Fin 4), ∑ i : Fin 4, U i j = 1) ∧
                (∀ (j : Fin 4), ∑ i : Fin 4, V i j = 1) ∧
                  (∀ (j : Fin 4), W 0 j = 1 ∧ |W 1 j| ≤ 1 ∧ |W 2 j| ≤ 1) ∧
                    ∀ (p1 p2 : ℝ),
                      (p1 = l ∨ p1 = -l) ∧ p2 = 0 ∨ p1 = 0 ∧ (p2 = l ∨ p2 = -l) →
                        ∃ (w : Fin 4 → ℝ),
                          (∀ (j : Fin 4), 0 ≤ w j) ∧
                            ∑ j : Fin 4, w j = 1 ∧ ∑ j : Fin 4, w j * W 1 j = p1 ∧ ∑ j : Fin 4, w j * W 2 j = p2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemoryFour.FourModel

/--
info: def ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX : ℝ → ℝ → Fin 4 → ℝ :=
fun (l s : ℝ) (x : Fin 4) =>
  match x with
  | 0 => (1 + s * l) / 2
  | 1 => 0
  | 2 => (1 - s * l) / 2
  | 3 => 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX

/--
info: def ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ : ℝ → ℝ → Fin 4 → ℝ :=
fun (l s : ℝ) (x : Fin 4) =>
  match x with
  | 0 => 0
  | 1 => (1 + s * l) / 2
  | 2 => 0
  | 3 => (1 - s * l) / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_nonneg

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_nonneg (l s : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hs : s = 1 ∨ s = -1)
  (j : Fin 4) : 0 ≤ ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX l s j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_nonneg

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_nonneg

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_nonneg (l s : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hs : s = 1 ∨ s = -1)
  (j : Fin 4) : 0 ≤ ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ l s j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_nonneg

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_sum

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_sum (l s : ℝ) :
  ∑ j : Fin 4, ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX l s j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_sum

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_sum

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_sum (l s : ℝ) :
  ∑ j : Fin 4, ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ l s j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_sum

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_mean

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_mean (l s : ℝ) :
  ∑ j : Fin 4,
        ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX l s j * ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW 1 j =
      s * l ∧
    ∑ j : Fin 4,
        ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX l s j * ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW 2 j =
      0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.diaX_mean

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_mean

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_mean (l s : ℝ) :
  ∑ j : Fin 4,
        ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ l s j * ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW 1 j =
      0 ∧
    ∑ j : Fin 4,
        ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ l s j * ObeliskV6.Analysis.Memory.CommonMemoryFour.sqW 2 j =
      s * l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.diaZ_mean

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.four_memory_suff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.four_memory_suff

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.four_memory_suff (a b l : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
  (hb1 : b ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : ObeliskV6.Analysis.Memory.CommonMemoryFour.FourModel a b l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.four_memory_suff

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.diamond_not_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.diamond_not_one

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.diamond_not_one (l x z : ℝ) (hl : l ≠ 0) :
  ¬((x = l ∧ z = 0) ∧ (x = -l ∧ z = 0) ∧ x = 0 ∧ z = l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.diamond_not_one

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.diamond_not_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.diamond_not_two

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.diamond_not_two (l : ℝ) (hl : l ≠ 0) (x z : Fin 2 → ℝ) :
  ¬∀ (p1 p2 : ℝ),
      (p1 = l ∨ p1 = -l) ∧ p2 = 0 ∨ p1 = 0 ∧ (p2 = l ∨ p2 = -l) →
        ∃ (w : Fin 2 → ℝ),
          (∀ (j : Fin 2), 0 ≤ w j) ∧ w 0 + w 1 = 1 ∧ w 0 * x 0 + w 1 * x 1 = p1 ∧ w 0 * z 0 + w 1 * z 1 = p2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.diamond_not_two

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.least_common_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.least_common_memory

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.least_common_memory (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
  (hb1 : b ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1 / 2) :
  ObeliskV6.Analysis.Memory.CommonMemoryFour.FourModel a b l ∧
    (ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel a b l ↔ 4 ≤ 1 / a ^ 2 + 1 / b ^ 2) ∧
      (∀ (x z : ℝ), ¬((x = l ∧ z = 0) ∧ (x = -l ∧ z = 0) ∧ x = 0 ∧ z = l)) ∧
        ∀ (x z : Fin 2 → ℝ),
          ¬∀ (p1 p2 : ℝ),
              (p1 = l ∨ p1 = -l) ∧ p2 = 0 ∨ p1 = 0 ∧ (p2 = l ∨ p2 = -l) →
                ∃ (w : Fin 2 → ℝ),
                  (∀ (j : Fin 2), 0 ≤ w j) ∧ w 0 + w 1 = 1 ∧ w 0 * x 0 + w 1 * x 1 = p1 ∧ w 0 * z 0 + w 1 * z 1 = p2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.least_common_memory

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.minimum_off_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.minimum_off_cone

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.minimum_off_cone (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
  (hb1 : b ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1 / 2) (h : 1 / a ^ 2 + 1 / b ^ 2 < 4) :
  ¬ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel a b l ∧
    ObeliskV6.Analysis.Memory.CommonMemoryFour.FourModel a b l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.minimum_off_cone

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemoryFour.full_strength_needs_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemoryFour.full_strength_needs_four

/--
info: ObeliskV6.Analysis.Memory.CommonMemoryFour.full_strength_needs_four (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1 / 2) :
  ¬ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel 1 1 l ∧
    ObeliskV6.Analysis.Memory.CommonMemoryFour.FourModel 1 1 l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemoryFour.full_strength_needs_four
