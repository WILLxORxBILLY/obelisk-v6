import ObeliskV6.Analysis.Memory.CommonMemorySuff

/-! # Guard entries for `ObeliskV6.Analysis.Memory.CommonMemorySuff`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.CommonMemorySuff — `ObeliskV6/Analysis/Memory/CommonMemorySuff.lean` -/

/--
info: structure ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced (x z : Fin 3 → ℝ) : Prop
number of parameters: 2
fields:
  ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced.sx : x 0 + x 1 + x 2 = 0
  ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced.sz : z 0 + z 1 + z 2 = 0
  ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced.xx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 3 / 2
  ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced.zz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 3 / 2
  ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced.xz : x 0 * z 0 + x 1 * z 1 + x 2 * z 2 = 0
constructor:
  ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced.mk {x z : Fin 3 → ℝ} (sx : x 0 + x 1 + x 2 = 0)
    (sz : z 0 + z 1 + z 2 = 0) (xx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 3 / 2) (zz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 3 / 2)
    (xz : x 0 * z 0 + x 1 * z 1 + x 2 * z 2 = 0) : ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced x z
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced

/--
info: def ObeliskV6.Analysis.Memory.CommonMemorySuff.means : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
fun (x z : Fin 3 → ℝ) => !![1, 1, 1; x 0, x 1, x 2; z 0, z 1, z 2]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemorySuff.means

/--
info: def ObeliskV6.Analysis.Memory.CommonMemorySuff.bary : (Fin 3 → ℝ) →
  (Fin 3 → ℝ) → ℝ → ℝ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
fun (x z : Fin 3 → ℝ) (p q r s : ℝ) =>
  (Matrix.of : (Fin 3 → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) fun (i j : Fin 3) =>
    (1 + 2 * (x i * (p * x j + q * z j) + z i * (r * x j + s * z j))) / 3
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemorySuff.bary

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemorySuff.bary_carries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemorySuff.bary_carries

/--
info: ObeliskV6.Analysis.Memory.CommonMemorySuff.bary_carries (x z : Fin 3 → ℝ)
  (hB : ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced x z) (p q r s : ℝ) :
  ObeliskV6.Analysis.Memory.CommonMemorySuff.means x z * ObeliskV6.Analysis.Memory.CommonMemorySuff.bary x z p q r s =
    !![1, 0, 0; 0, p, q; 0, r, s] * ObeliskV6.Analysis.Memory.CommonMemorySuff.means x z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemorySuff.bary_carries

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemorySuff.bary_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemorySuff.bary_col

/--
info: ObeliskV6.Analysis.Memory.CommonMemorySuff.bary_col (x z : Fin 3 → ℝ)
  (hB : ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced x z) (p q r s : ℝ) (j : Fin 3) :
  ObeliskV6.Analysis.Memory.CommonMemorySuff.bary x z p q r s 0 j +
        ObeliskV6.Analysis.Memory.CommonMemorySuff.bary x z p q r s 1 j +
      ObeliskV6.Analysis.Memory.CommonMemorySuff.bary x z p q r s 2 j =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemorySuff.bary_col

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemorySuff.means_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemorySuff.means_det

/--
info: ObeliskV6.Analysis.Memory.CommonMemorySuff.means_det (x z : Fin 3 → ℝ)
  (hB : ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced x z) :
  (ObeliskV6.Analysis.Memory.CommonMemorySuff.means x z).det ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemorySuff.means_det

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemorySuff.holds_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemorySuff.holds_point

/--
info: ObeliskV6.Analysis.Memory.CommonMemorySuff.holds_point (x z : Fin 3 → ℝ)
  (hB : ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced x z) (p1 p2 : ℝ)
  (h : ∀ (i : Fin 3), -1 / 2 ≤ x i * p1 + z i * p2) :
  ∃ (w : Fin 3 → ℝ),
    (∀ (j : Fin 3), 0 ≤ w j) ∧
      w 0 + w 1 + w 2 = 1 ∧ w 0 * x 0 + w 1 * x 1 + w 2 * x 2 = p1 ∧ w 0 * z 0 + w 1 * z 1 + w 2 * z 2 = p2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemorySuff.holds_point

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemorySuff.boundary_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemorySuff.boundary_triangle

/--
info: ObeliskV6.Analysis.Memory.CommonMemorySuff.boundary_triangle (u v : ℝ) (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v)
  (huv : u ^ 2 + v ^ 2 = 1) :
  ∃ (xs : Fin 3 → ℝ) (zs : Fin 3 → ℝ),
    ObeliskV6.Analysis.Memory.CommonMemorySuff.Balanced xs zs ∧
      (∀ (i : Fin 3), xs i ^ 2 + zs i ^ 2 = 1) ∧
        (∀ (i j : Fin 3), xs i * xs j - zs i * zs j ≥ -u) ∧ ∀ (i j : Fin 3), xs i * zs j + zs i * xs j ≥ -v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemorySuff.boundary_triangle

/--
info: def ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel : ℝ → ℝ → ℝ → Prop :=
fun (a b l : ℝ) =>
  ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ),
    W.det ≠ 0 ∧
      W * U = ObeliskV6.Analysis.Memory.CommonMemory.gateU a * W ∧
        W * V = ObeliskV6.Analysis.Memory.CommonMemory.gateV b * W ∧
          (∀ (i j : Fin 3), 0 ≤ U i j) ∧
            (∀ (i j : Fin 3), 0 ≤ V i j) ∧
              (∀ (j : Fin 3), U 0 j + U 1 j + U 2 j = 1) ∧
                (∀ (j : Fin 3), V 0 j + V 1 j + V 2 j = 1) ∧
                  (∀ (j : Fin 3), W 0 j = 1 ∧ |W 1 j| ≤ 1 ∧ |W 2 j| ≤ 1) ∧
                    ∀ (p1 p2 : ℝ),
                      (p1 = l ∨ p1 = -l) ∧ p2 = 0 ∨ p1 = 0 ∧ (p2 = l ∨ p2 = -l) →
                        ∃ (w : Fin 3 → ℝ),
                          (∀ (j : Fin 3), 0 ≤ w j) ∧
                            w 0 + w 1 + w 2 = 1 ∧
                              w 0 * W 1 0 + w 1 * W 1 1 + w 2 * W 1 2 = p1 ∧
                                w 0 * W 2 0 + w 1 * W 2 1 + w 2 * W 2 2 = p2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemorySuff.common_memory_suff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemorySuff.common_memory_suff

/--
info: ObeliskV6.Analysis.Memory.CommonMemorySuff.common_memory_suff (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
  (hb1 : b ≤ 1) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) (h4 : 4 ≤ 1 / a ^ 2 + 1 / b ^ 2) :
  ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel a b l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemorySuff.common_memory_suff

/--
info: 'ObeliskV6.Analysis.Memory.CommonMemorySuff.common_memory_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CommonMemorySuff.common_memory_iff

/--
info: ObeliskV6.Analysis.Memory.CommonMemorySuff.common_memory_iff (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
  (hb1 : b ≤ 1) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) :
  ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel a b l ↔ 4 ≤ 1 / a ^ 2 + 1 / b ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CommonMemorySuff.common_memory_iff
