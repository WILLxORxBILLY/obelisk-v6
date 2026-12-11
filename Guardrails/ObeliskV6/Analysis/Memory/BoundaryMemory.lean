import ObeliskV6.Analysis.Memory.BoundaryMemory

/-! # Guard entries for `ObeliskV6.Analysis.Memory.BoundaryMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.BoundaryMemory — `ObeliskV6/Analysis/Memory/BoundaryMemory.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.u : Fin 4 → Fin 2 → ℝ :=
![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.u

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.Ltarget : ℝ → ℝ → Fin 3 → Fin 2 → Fin 2 → ℝ :=
fun (a b : ℝ) => ![![![1, 0], ![0, 1]], ![![a, 0], ![0, -a]], ![![0, b], ![b, 0]]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.Ltarget

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.target : ℝ → ℝ → ℝ → Fin 4 → Fin 3 → Fin 2 → ℝ :=
fun (a b l : ℝ) (i : Fin 4) (g : Fin 3) (c : Fin 2) =>
  (1 +
      l *
        ∑ k : Fin 2,
          ObeliskV6.Analysis.Memory.BoundaryMemory.u i k * ObeliskV6.Analysis.Memory.BoundaryMemory.Ltarget a b g k c) /
    2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.target

/--
info: structure ObeliskV6.Analysis.Memory.BoundaryMemory.Model : Type
number of parameters: 0
fields:
  ObeliskV6.Analysis.Memory.BoundaryMemory.Model.P : Fin 4 → Fin 3 → ℝ
  ObeliskV6.Analysis.Memory.BoundaryMemory.Model.U : Fin 3 → Fin 3 → ℝ
  ObeliskV6.Analysis.Memory.BoundaryMemory.Model.V : Fin 3 → Fin 3 → ℝ
  ObeliskV6.Analysis.Memory.BoundaryMemory.Model.Q : Fin 3 → Fin 2 → ℝ
constructor:
  ObeliskV6.Analysis.Memory.BoundaryMemory.Model.mk (P : Fin 4 → Fin 3 → ℝ) (U V : Fin 3 → Fin 3 → ℝ)
    (Q : Fin 3 → Fin 2 → ℝ) : ObeliskV6.Analysis.Memory.BoundaryMemory.Model
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.Model

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.RowStoch : {m n : ℕ} → (Fin m → Fin n → ℝ) → Prop :=
fun {m n : ℕ} (M : Fin m → Fin n → ℝ) => (∀ (i : Fin m) (j : Fin n), 0 ≤ M i j) ∧ ∀ (i : Fin m), ∑ j : Fin n, M i j = 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.RowStoch

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible : ObeliskV6.Analysis.Memory.BoundaryMemory.Model → Prop :=
fun (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) =>
  ObeliskV6.Analysis.Memory.BoundaryMemory.RowStoch M.P ∧
    ObeliskV6.Analysis.Memory.BoundaryMemory.RowStoch M.U ∧
      ObeliskV6.Analysis.Memory.BoundaryMemory.RowStoch M.V ∧ ∀ (j : Fin 3) (c : Fin 2), -1 ≤ M.Q j c ∧ M.Q j c ≤ 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.gate : ObeliskV6.Analysis.Memory.BoundaryMemory.Model →
  Fin 3 → Fin 3 → Fin 3 → ℝ :=
fun (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) => ![fun (j k : Fin 3) => if j = k then 1 else 0, M.U, M.V]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.gate

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.pred : ObeliskV6.Analysis.Memory.BoundaryMemory.Model →
  Fin 4 → Fin 3 → Fin 2 → ℝ :=
fun (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (i : Fin 4) (g : Fin 3) (c : Fin 2) =>
  (1 + ∑ j : Fin 3, ∑ k : Fin 3, M.P i j * ObeliskV6.Analysis.Memory.BoundaryMemory.gate M g j k * M.Q k c) / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.pred

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.err : ℝ → ℝ → ℝ → ObeliskV6.Analysis.Memory.BoundaryMemory.Model → ℝ :=
fun (a b l : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) =>
  Finset.univ.sup' ObeliskV6.Analysis.Memory.BoundaryMemory.err._proof_1 fun (z : Fin 4 × Fin 3 × Fin 2) =>
    |ObeliskV6.Analysis.Memory.BoundaryMemory.pred M z.1 z.2.1 z.2.2 -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target a b l z.1 z.2.1 z.2.2|
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.err

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.dist : ℝ → ℝ → ℝ → ℝ :=
fun (a b l : ℝ) =>
  sInf
    (ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l ''
      {M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model | ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M})
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.dist

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.err_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.err_nonneg

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.err_nonneg (a b l : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) :
  0 ≤ ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.err_nonneg

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.uniformModel : ObeliskV6.Analysis.Memory.BoundaryMemory.Model :=
{ P := fun (x : Fin 4) (x_1 : Fin 3) => 1 / 3, U := fun (x x_1 : Fin 3) => 1 / 3, V := fun (x x_1 : Fin 3) => 1 / 3,
  Q := fun (x : Fin 3) (x_1 : Fin 2) => 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.uniformModel

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.exists_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.exists_admissible

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.exists_admissible :
  ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible ObeliskV6.Analysis.Memory.BoundaryMemory.uniformModel
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.exists_admissible

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.bdd

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.bdd (a b l : ℝ) :
  BddBelow
    (ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l ''
      {M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model | ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M})
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.bdd

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.nonempty

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.nonempty (a b l : ℝ) :
  (ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l ''
      {M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model |
        ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M}).Nonempty
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.nonempty

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.dist_le

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.dist_le (a b l : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b l ≤ ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.dist_le

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.dist_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.dist_nonneg

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.dist_nonneg (a b l : ℝ) :
  0 ≤ ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.dist_nonneg

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.scale : ℝ →
  ObeliskV6.Analysis.Memory.BoundaryMemory.Model → ObeliskV6.Analysis.Memory.BoundaryMemory.Model :=
fun (t : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) =>
  { P := M.P, U := M.U, V := M.V, Q := fun (j : Fin 3) (c : Fin 2) => t * M.Q j c }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.scale

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.scale_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.scale_admissible

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.scale_admissible (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
  (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible (ObeliskV6.Analysis.Memory.BoundaryMemory.scale t M)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.scale_admissible

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.pred_scale_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.pred_scale_sub

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.pred_scale_sub (l a b : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (i : Fin 4) (g : Fin 3) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred (ObeliskV6.Analysis.Memory.BoundaryMemory.scale (2 * l) M) i g c -
      ObeliskV6.Analysis.Memory.BoundaryMemory.target a b l i g c =
    2 * l *
      (ObeliskV6.Analysis.Memory.BoundaryMemory.pred M i g c -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target a b (1 / 2) i g c)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.pred_scale_sub

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.err_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.err_scale

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.err_scale (a b l : ℝ) (hl : 0 ≤ l)
  (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l (ObeliskV6.Analysis.Memory.BoundaryMemory.scale (2 * l) M) =
    2 * l * ObeliskV6.Analysis.Memory.BoundaryMemory.err a b (1 / 2) M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.err_scale

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.dist_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.dist_scale

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.dist_scale (a b l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1 / 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b l ≤
    2 * l * ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b (1 / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.dist_scale

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.gap_from_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.gap_from_half

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.gap_from_half (a b l ε : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1 / 2) :
  (1 - 2 * l) * ε + 2 * l * (ε - ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b (1 / 2)) ≤
    ε - ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.gap_from_half

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.Domain : ℝ → ℝ → ℝ → Prop :=
fun (a b l : ℝ) => 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧ a * b ≤ 1 / √3 ∧ 0 < l ∧ l ≤ 1 / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.Domain

/--
info: def ObeliskV6.Analysis.Memory.BoundaryMemory.DesignOptimum : Prop :=
∃ (a' : ℝ) (b' : ℝ) (ε : ℝ),
  0.760308581336484998 ≤ a' ∧
    a' ≤ 0.760308581336484999 ∧
      0.759363084097707267 ≤ b' ∧
        b' ≤ 0.759363084097707268 ∧
          a' * b' = 1 / √3 ∧
            4858763021242055e-18 ≤ ε ∧
              ε ≤ 4858763021242056e-18 ∧
                ObeliskV6.Analysis.Memory.BoundaryMemory.dist a' b' (1 / 2) = ε ∧
                  ∀ (a b l : ℝ),
                    ObeliskV6.Analysis.Memory.BoundaryMemory.Domain a b l →
                      (1 - 2 * l) * ε + l / 25000 * max ((max a (1 / √3) - a') ^ 2) ((min 1 (1 / √3 / b) - a') ^ 2) ≤
                        ε - ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b l
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.BoundaryMemory.DesignOptimum

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.optimum_needs_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.optimum_needs_half

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.optimum_needs_half
  (h : ObeliskV6.Analysis.Memory.BoundaryMemory.DesignOptimum) :
  ∃ (ε : ℝ),
    0 < ε ∧
      ∀ (a b l : ℝ),
        ObeliskV6.Analysis.Memory.BoundaryMemory.Domain a b l →
          ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b l = ε → l = 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.optimum_needs_half

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.dist_eq_zero_of_commonModel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.dist_eq_zero_of_commonModel

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.dist_eq_zero_of_commonModel (a b l : ℝ)
  (hC : ObeliskV6.Analysis.Memory.CommonMemorySuff.CommonModel a b l) :
  (∃ (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model),
      ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M ∧
        ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l M = 0) ∧
    ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b l = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.dist_eq_zero_of_commonModel

/--
info: 'ObeliskV6.Analysis.Memory.BoundaryMemory.dist_eq_zero_of_common_memory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.BoundaryMemory.dist_eq_zero_of_common_memory

/--
info: ObeliskV6.Analysis.Memory.BoundaryMemory.dist_eq_zero_of_common_memory (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
  (hb : 0 < b) (hb1 : b ≤ 1) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) (h4 : 4 ≤ 1 / a ^ 2 + 1 / b ^ 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b l = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.BoundaryMemory.dist_eq_zero_of_common_memory
