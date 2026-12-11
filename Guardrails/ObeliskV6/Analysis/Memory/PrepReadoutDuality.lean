import ObeliskV6.Analysis.Memory.PrepReadoutDuality

/-! # Guard entries for `ObeliskV6.Analysis.Memory.PrepReadoutDuality`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.PrepReadoutDuality — `ObeliskV6/Analysis/Memory/PrepReadoutDuality.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.PrepReadoutDuality.D.{u_1} : {m : Type u_1} → [DecidableEq m] → (m → ℝ) → Matrix m m ℝ :=
fun {m : Type u_1} [DecidableEq m] (π : m → ℝ) => Matrix.diagonal π
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PrepReadoutDuality.D

/--
info: def ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di.{u_1} : {m : Type u_1} → [DecidableEq m] → (m → ℝ) → Matrix m m ℝ :=
fun {m : Type u_1} [DecidableEq m] (π : m → ℝ) => Matrix.diagonal fun (j : m) => (π j)⁻¹
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di_D

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di_D.{u_1} {m : Type u_1} [Fintype m] [DecidableEq m] (π : m → ℝ)
  (hπ : ∀ (j : m), π j ≠ 0) :
  ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di π * ObeliskV6.Analysis.Memory.PrepReadoutDuality.D π = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di_D

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.D_Di' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.D_Di

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.D_Di.{u_1} {m : Type u_1} [Fintype m] [DecidableEq m] (π : m → ℝ)
  (hπ : ∀ (j : m), π j ≠ 0) :
  ObeliskV6.Analysis.Memory.PrepReadoutDuality.D π * ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di π = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.D_Di

/--
info: def ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT.{u_1} : {m : Type u_1} →
  [Fintype m] → [DecidableEq m] → (m → ℝ) → Matrix m m ℝ → Matrix m m ℝ :=
fun {m : Type u_1} [Fintype m] [DecidableEq m] (π : m → ℝ) (T : Matrix m m ℝ) =>
  ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di π * T.transpose * ObeliskV6.Analysis.Memory.PrepReadoutDuality.D π
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT

/--
info: def ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW.{u_1, u_3} : {m : Type u_1} →
  {l : Type u_3} → [Fintype m] → [DecidableEq m] → (m → ℝ) → ℝ → Matrix m l ℝ → Matrix l m ℝ :=
fun {m : Type u_1} {l : Type u_3} [Fintype m] [DecidableEq m] (π : m → ℝ) (lam : ℝ) (Q : Matrix m l ℝ) =>
  lam⁻¹ • (Q.transpose * ObeliskV6.Analysis.Memory.PrepReadoutDuality.D π)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW

/--
info: def ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ.{u_1, u_2} : {m : Type u_1} →
  {k : Type u_2} → [Fintype m] → [DecidableEq m] → (m → ℝ) → ℝ → Matrix k m ℝ → Matrix m k ℝ :=
fun {m : Type u_1} {k : Type u_2} [Fintype m] [DecidableEq m] (π : m → ℝ) (lam : ℝ) (W : Matrix k m ℝ) =>
  lam • (ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di π * W.transpose)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_apply

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_apply.{u_1} {m : Type u_1} [Fintype m] [DecidableEq m] (π : m → ℝ)
  (T : Matrix m m ℝ) (i j : m) : ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT π T i j = (π i)⁻¹ * T j i * π j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_apply

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_apply

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_apply.{u_1, u_3} {m : Type u_1} {l : Type u_3} [Fintype m]
  [DecidableEq m] (π : m → ℝ) (lam : ℝ) (Q : Matrix m l ℝ) (c : l) (j : m) :
  ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW π lam Q c j = lam⁻¹ * (Q j c * π j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_apply

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_apply

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_apply.{u_1, u_2} {m : Type u_1} {k : Type u_2} [Fintype m]
  [DecidableEq m] (π : m → ℝ) (lam : ℝ) (W : Matrix k m ℝ) (j : m) (i : k) :
  ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ π lam W j i = lam * ((π j)⁻¹ * W i j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_apply

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_stochastic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_stochastic

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_stochastic.{u_1} {m : Type u_1} [Fintype m] [DecidableEq m]
  (π : m → ℝ) (hπ : ∀ (j : m), 0 < π j) (T : Matrix m m ℝ) (hT : ∀ (i j : m), 0 ≤ T i j)
  (hT1 : ∀ (i : m), ∑ j : m, T i j = 1) (hstat : ∀ (j : m), ∑ i : m, π i * T i j = π j) :
  (∀ (i j : m), 0 ≤ ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT π T i j) ∧
    (∀ (i : m), ∑ j : m, ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT π T i j = 1) ∧
      ∀ (j : m), ∑ i : m, π i * ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT π T i j = π j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_stochastic

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_admissible

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_admissible.{u_1, u_3} {m : Type u_1} {l : Type u_3} [Fintype m]
  [DecidableEq m] (π : m → ℝ) (hπ : ∀ (j : m), 0 < π j) (lam : ℝ) (hlam : 0 < lam) (Q : Matrix m l ℝ)
  (hQ : ∀ (j : m) (c : l), |Q j c| ≤ 1) (hQc : ∀ (c : l), ∑ j : m, π j * Q j c = 0) :
  (∀ (c : l), ∑ j : m, ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW π lam Q c j = 0) ∧
    ∀ (c : l) (j : m),
      0 ≤ π j + lam * ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW π lam Q c j ∧
        0 ≤ π j - lam * ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW π lam Q c j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_admissible

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_admissible

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_admissible.{u_1, u_2} {m : Type u_1} {k : Type u_2} [Fintype m]
  [DecidableEq m] (π : m → ℝ) (hπ : ∀ (j : m), 0 < π j) (lam : ℝ) (hlam : 0 < lam) (W : Matrix k m ℝ) [Fintype k]
  (hW : ∀ (i : k) (j : m), 0 ≤ π j + lam * W i j ∧ 0 ≤ π j - lam * W i j) (hWc : ∀ (i : k), ∑ j : m, W i j = 0) :
  (∀ (j : m) (i : k), |ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ π lam W j i| ≤ 1) ∧
    ∀ (i : k), ∑ j : m, π j * ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ π lam W j i = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_admissible

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.prod_dualT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.prod_dualT

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.prod_dualT.{u_1} {m : Type u_1} [Fintype m] [DecidableEq m] (π : m → ℝ)
  (hπ : ∀ (j : m), π j ≠ 0) (Ts : List (Matrix m m ℝ)) :
  (List.map (ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT π) Ts).prod =
    ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di π * Ts.reverse.prod.transpose *
      ObeliskV6.Analysis.Memory.PrepReadoutDuality.D π
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.prod_dualT

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.dual_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.dual_word

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.dual_word.{u_1, u_2, u_3} {m : Type u_1} {k : Type u_2} {l : Type u_3}
  [Fintype m] [DecidableEq m] (π : m → ℝ) (hπ : ∀ (j : m), π j ≠ 0) (lam : ℝ) (hlam : lam ≠ 0) [Fintype k] [Fintype l]
  (W : Matrix k m ℝ) (Q : Matrix m l ℝ) (Ts : List (Matrix m m ℝ)) :
  ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW π lam Q *
        (List.map (ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT π) Ts).prod *
      ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ π lam W =
    (W * Ts.reverse.prod * Q).transpose
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.dual_word

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.D_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.D_transpose

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.D_transpose.{u_1} {m : Type u_1} [DecidableEq m] (π : m → ℝ) :
  (ObeliskV6.Analysis.Memory.PrepReadoutDuality.D π).transpose = ObeliskV6.Analysis.Memory.PrepReadoutDuality.D π
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.D_transpose

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di_transpose

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di_transpose.{u_1} {m : Type u_1} [DecidableEq m] (π : m → ℝ) :
  (ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di π).transpose = ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di π
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.Di_transpose

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_dualT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_dualT

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_dualT.{u_1} {m : Type u_1} [Fintype m] [DecidableEq m] (π : m → ℝ)
  (hπ : ∀ (j : m), π j ≠ 0) (T : Matrix m m ℝ) :
  ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT π (ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT π T) = T
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualT_dualT

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_dualQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_dualQ

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_dualQ.{u_1, u_2} {m : Type u_1} {k : Type u_2} [Fintype m]
  [DecidableEq m] (π : m → ℝ) (hπ : ∀ (j : m), π j ≠ 0) (lam : ℝ) (hlam : lam ≠ 0) [Fintype k] (W : Matrix k m ℝ) :
  ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW π lam
      (ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ π lam W) =
    W
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW_dualQ

/--
info: 'ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_dualW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_dualW

/--
info: ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_dualW.{u_1, u_3} {m : Type u_1} {l : Type u_3} [Fintype m]
  [DecidableEq m] (π : m → ℝ) (hπ : ∀ (j : m), π j ≠ 0) (lam : ℝ) (hlam : lam ≠ 0) [Fintype l] (Q : Matrix m l ℝ) :
  ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ π lam
      (ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualW π lam Q) =
    Q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PrepReadoutDuality.dualQ_dualW
