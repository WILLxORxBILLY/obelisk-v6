import ObeliskV6.Analysis.Information.LumpEntropy

/-! # Guard entries for `ObeliskV6.Analysis.Information.LumpEntropy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.LumpEntropy — `ObeliskV6/Analysis/Information/LumpEntropy.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.LumpEntropy.relEnt_eq_zero_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LumpEntropy.relEnt_eq_zero_nonneg

/--
info: ObeliskV6.Analysis.Information.LumpEntropy.relEnt_eq_zero_nonneg.{u_1} {ι : Type u_1} [Fintype ι] {p q : ι → ℝ}
  (hp : ∀ (i : ι), 0 ≤ p i) (hq : ∀ (i : ι), 0 ≤ q i) (hpq : ∀ (i : ι), 0 < p i → 0 < q i)
  (htot : ∑ i : ι, p i = ∑ i : ι, q i) (h : ObeliskV6.Analysis.Information.Shannon.relEnt p q = 0) : p = q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LumpEntropy.relEnt_eq_zero_nonneg

/--
info: def ObeliskV6.Analysis.Information.LumpEntropy.blockM.{u_1, u_2} : {I : Type u_1} →
  {B : Type u_2} → [Fintype I] → [DecidableEq B] → (I → I → ℝ) → (I → B) → I → B → ℝ :=
fun {I : Type u_1} {B : Type u_2} [Fintype I] [DecidableEq B] (K : I → I → ℝ) (q : I → B) (x : I) (b : B) =>
  ∑ y : I with q y = b, K x y
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LumpEntropy.blockM

/--
info: def ObeliskV6.Analysis.Information.LumpEntropy.StrongLump.{u_1, u_2} : {I : Type u_1} →
  {B : Type u_2} → [Fintype I] → [DecidableEq B] → (I → I → ℝ) → (I → B) → Prop :=
fun {I : Type u_1} {B : Type u_2} [Fintype I] [DecidableEq B] (K : I → I → ℝ) (q : I → B) =>
  ∀ (x x' : I) (b : B),
    q x = q x' →
      ObeliskV6.Analysis.Information.LumpEntropy.blockM K q x b =
        ObeliskV6.Analysis.Information.LumpEntropy.blockM K q x' b
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LumpEntropy.StrongLump

/--
info: def ObeliskV6.Analysis.Information.LumpEntropy.joint.{u_1, u_2} : {I : Type u_1} →
  {B : Type u_2} → [Fintype I] → [DecidableEq B] → (I → ℝ) → (I → I → ℝ) → (I → B) → I × B → ℝ :=
fun {I : Type u_1} {B : Type u_2} [Fintype I] [DecidableEq B] (p : I → ℝ) (K : I → I → ℝ) (q : I → B) (z : I × B) =>
  p z.1 * ObeliskV6.Analysis.Information.LumpEntropy.blockM K q z.1 z.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LumpEntropy.joint

/--
info: 'ObeliskV6.Analysis.Information.LumpEntropy.blockM_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LumpEntropy.blockM_nonneg

/--
info: ObeliskV6.Analysis.Information.LumpEntropy.blockM_nonneg.{u_1, u_2} {I : Type u_1} {B : Type u_2} [Fintype I]
  [DecidableEq B] {K : I → I → ℝ} (hK : ∀ (x y : I), 0 ≤ K x y) (q : I → B) (x : I) (b : B) :
  0 ≤ ObeliskV6.Analysis.Information.LumpEntropy.blockM K q x b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LumpEntropy.blockM_nonneg

/--
info: 'ObeliskV6.Analysis.Information.LumpEntropy.blockM_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LumpEntropy.blockM_sum

/--
info: ObeliskV6.Analysis.Information.LumpEntropy.blockM_sum.{u_1, u_2} {I : Type u_1} {B : Type u_2} [Fintype I] [Fintype B]
  [DecidableEq B] {K : I → I → ℝ} (hrow : ∀ (x : I), ∑ y : I, K x y = 1) (q : I → B) (x : I) :
  ∑ b : B, ObeliskV6.Analysis.Information.LumpEntropy.blockM K q x b = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LumpEntropy.blockM_sum

/--
info: 'ObeliskV6.Analysis.Information.LumpEntropy.joint_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LumpEntropy.joint_nonneg

/--
info: ObeliskV6.Analysis.Information.LumpEntropy.joint_nonneg.{u_1, u_2} {I : Type u_1} {B : Type u_2} [Fintype I]
  [DecidableEq B] {p : I → ℝ} (hp : ∀ (x : I), 0 < p x) {K : I → I → ℝ} (hK : ∀ (x y : I), 0 ≤ K x y) (q : I → B)
  (z : I × B) : 0 ≤ ObeliskV6.Analysis.Information.LumpEntropy.joint p K q z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LumpEntropy.joint_nonneg

/--
info: 'ObeliskV6.Analysis.Information.LumpEntropy.rowTot_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LumpEntropy.rowTot_joint

/--
info: ObeliskV6.Analysis.Information.LumpEntropy.rowTot_joint.{u_1, u_2} {I : Type u_1} {B : Type u_2} [Fintype I] [Fintype B]
  [DecidableEq B] {p : I → ℝ} {K : I → I → ℝ} (hrow : ∀ (x : I), ∑ y : I, K x y = 1) (q : I → B) (x : I) :
  ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Information.LumpEntropy.joint p K q) x = p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LumpEntropy.rowTot_joint

/--
info: def ObeliskV6.Analysis.Information.LumpEntropy.blockP.{u_1, u_2} : {I : Type u_1} →
  {B : Type u_2} → [Fintype I] → [DecidableEq B] → (I → ℝ) → (I → B) → B → ℝ :=
fun {I : Type u_1} {B : Type u_2} [Fintype I] [DecidableEq B] (p : I → ℝ) (q : I → B) (k : B) =>
  ∑ x : I with q x = k, p x
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.LumpEntropy.blockP

/--
info: 'ObeliskV6.Analysis.Information.LumpEntropy.blockP_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LumpEntropy.blockP_pos

/--
info: ObeliskV6.Analysis.Information.LumpEntropy.blockP_pos.{u_1, u_2} {I : Type u_1} {B : Type u_2} [Fintype I]
  [DecidableEq B] {p : I → ℝ} (hp : ∀ (x : I), 0 < p x) (q : I → B) (x : I) :
  0 < ObeliskV6.Analysis.Information.LumpEntropy.blockP p q (q x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LumpEntropy.blockP_pos

/--
info: 'ObeliskV6.Analysis.Information.LumpEntropy.rowTot_coarse_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LumpEntropy.rowTot_coarse_joint

/--
info: ObeliskV6.Analysis.Information.LumpEntropy.rowTot_coarse_joint.{u_1, u_2} {I : Type u_1} {B : Type u_2} [Fintype I]
  [Fintype B] [DecidableEq B] {p : I → ℝ} {K : I → I → ℝ} (hrow : ∀ (x : I), ∑ y : I, K x y = 1) (q : I → B) (k : B) :
  ObeliskV6.Analysis.Information.Shannon.rowTot
      (ObeliskV6.Analysis.Information.Conditional.coarse q (ObeliskV6.Analysis.Information.LumpEntropy.joint p K q)) k =
    ObeliskV6.Analysis.Information.LumpEntropy.blockP p q k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LumpEntropy.rowTot_coarse_joint

/--
info: 'ObeliskV6.Analysis.Information.LumpEntropy.entropy_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.LumpEntropy.entropy_test

/--
info: ObeliskV6.Analysis.Information.LumpEntropy.entropy_test.{u_1, u_2} {I : Type u_1} {B : Type u_2} [Fintype I] [Fintype B]
  [DecidableEq B] {p : I → ℝ} (hp : ∀ (x : I), 0 < p x) {K : I → I → ℝ} (hK : ∀ (x y : I), 0 ≤ K x y)
  (hrow : ∀ (x : I), ∑ y : I, K x y = 1) (q : I → B) :
  ObeliskV6.Analysis.Information.Conditional.condEnt
        (ObeliskV6.Analysis.Information.Conditional.coarse q (ObeliskV6.Analysis.Information.LumpEntropy.joint p K q)) =
      ObeliskV6.Analysis.Information.Conditional.condEnt (ObeliskV6.Analysis.Information.LumpEntropy.joint p K q) ↔
    ObeliskV6.Analysis.Information.LumpEntropy.StrongLump K q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.LumpEntropy.entropy_test
