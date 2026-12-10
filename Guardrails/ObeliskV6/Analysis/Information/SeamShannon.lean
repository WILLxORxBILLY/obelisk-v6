import ObeliskV6.Analysis.Information.SeamShannon

/-! # Guard entries for `ObeliskV6.Analysis.Information.SeamShannon`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.SeamShannon — `ObeliskV6/Analysis/Information/SeamShannon.lean` -/

/--
info: def ObeliskV6.Analysis.Information.SeamShannon.pushMap.{u_1, u_2} : {Ω : Type u_1} →
  [Fintype Ω] → {β : Type u_2} → [DecidableEq β] → (Ω → β) → (Ω → ℝ) → β → ℝ :=
fun {Ω : Type u_1} [Fintype Ω] {β : Type u_2} [DecidableEq β] (g : Ω → β) (P : Ω → ℝ) (b : β) =>
  ∑ ω : Ω with g ω = b, P ω
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SeamShannon.pushMap

/--
info: 'ObeliskV6.Analysis.Information.SeamShannon.ent_push_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamShannon.ent_push_eq

/--
info: ObeliskV6.Analysis.Information.SeamShannon.ent_push_eq.{u_1, u_2} {Ω : Type u_1} [Fintype Ω] {β : Type u_2} [Fintype β]
  [DecidableEq β] (g : Ω → β) (P : Ω → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Information.SeamShannon.pushMap g P) =
    -∑ ω : Ω, P ω * Real.log (ObeliskV6.Analysis.Information.SeamShannon.pushMap g P (g ω))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamShannon.ent_push_eq

/--
info: 'ObeliskV6.Analysis.Information.SeamShannon.ent_push_eq_of_same_classes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamShannon.ent_push_eq_of_same_classes

/--
info: ObeliskV6.Analysis.Information.SeamShannon.ent_push_eq_of_same_classes.{u_1, u_2, u_3} {Ω : Type u_1} [Fintype Ω]
  {β : Type u_2} {γ : Type u_3} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] (g : Ω → β) (g' : Ω → γ)
  (h : ∀ (ω ω' : Ω), g ω = g ω' ↔ g' ω = g' ω') (P : Ω → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Information.SeamShannon.pushMap g P) =
    ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Information.SeamShannon.pushMap g' P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamShannon.ent_push_eq_of_same_classes

/--
info: 'ObeliskV6.Analysis.Information.SeamShannon.pushMap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamShannon.pushMap_nonneg

/--
info: ObeliskV6.Analysis.Information.SeamShannon.pushMap_nonneg.{u_1, u_2} {Ω : Type u_1} [Fintype Ω] {β : Type u_2}
  [DecidableEq β] (g : Ω → β) {P : Ω → ℝ} (hP : ∀ (ω : Ω), 0 ≤ P ω) (b : β) :
  0 ≤ ObeliskV6.Analysis.Information.SeamShannon.pushMap g P b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamShannon.pushMap_nonneg

/--
info: def ObeliskV6.Analysis.Information.SeamShannon.joint.{u_1, u_2, u_3, u_4} : {Ω : Type u_1} →
  [Fintype Ω] →
    {X : Type u_2} →
      {Z : Type u_3} →
        {Y : Type u_4} →
          [DecidableEq X] →
            [DecidableEq Z] → [DecidableEq Y] → (Ω → X) → (Ω → Z) → (Ω → Y) → (Ω → ℝ) → (X × Z) × Y → ℝ :=
fun {Ω : Type u_1} [Fintype Ω] {X : Type u_2} {Z : Type u_3} {Y : Type u_4} [DecidableEq X] [DecidableEq Z]
    [DecidableEq Y] (u : Ω → X) (w : Ω → Z) (y : Ω → Y) (P : Ω → ℝ) =>
  ObeliskV6.Analysis.Information.SeamShannon.pushMap (fun (ω : Ω) => ((u ω, w ω), y ω)) P
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SeamShannon.joint

/--
info: 'ObeliskV6.Analysis.Information.SeamShannon.rowTot_pushMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamShannon.rowTot_pushMap

/--
info: ObeliskV6.Analysis.Information.SeamShannon.rowTot_pushMap.{u_1, u_5, u_6} {Ω : Type u_1} [Fintype Ω] {A : Type u_5}
  {B : Type u_6} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (a : Ω → A) (b : Ω → B) (P : Ω → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.rowTot
      (ObeliskV6.Analysis.Information.SeamShannon.pushMap (fun (ω : Ω) => (a ω, b ω)) P) =
    ObeliskV6.Analysis.Information.SeamShannon.pushMap a P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamShannon.rowTot_pushMap

/--
info: 'ObeliskV6.Analysis.Information.SeamShannon.coarse_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamShannon.coarse_joint

/--
info: ObeliskV6.Analysis.Information.SeamShannon.coarse_joint.{u_1, u_2, u_3, u_4} {Ω : Type u_1} [Fintype Ω] {X : Type u_2}
  {Z : Type u_3} {Y : Type u_4} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] [DecidableEq Y] (u : Ω → X)
  (w : Ω → Z) (y : Ω → Y) (P : Ω → ℝ) :
  ObeliskV6.Analysis.Information.Conditional.coarse Prod.snd
      (ObeliskV6.Analysis.Information.SeamShannon.joint u w y P) =
    ObeliskV6.Analysis.Information.SeamShannon.pushMap (fun (ω : Ω) => (w ω, y ω)) P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamShannon.coarse_joint

/--
info: def ObeliskV6.Analysis.Information.SeamShannon.cmi.{u_1, u_2, u_3, u_4} : {Ω : Type u_1} →
  [Fintype Ω] →
    {X : Type u_2} →
      {Z : Type u_3} →
        {Y : Type u_4} →
          [Fintype X] →
            [Fintype Z] →
              [Fintype Y] →
                [DecidableEq X] → [DecidableEq Z] → [DecidableEq Y] → (Ω → X) → (Ω → Z) → (Ω → Y) → (Ω → ℝ) → ℝ :=
fun {Ω : Type u_1} [Fintype Ω] {X : Type u_2} {Z : Type u_3} {Y : Type u_4} [Fintype X] [Fintype Z] [Fintype Y]
    [DecidableEq X] [DecidableEq Z] [DecidableEq Y] (u : Ω → X) (w : Ω → Z) (y : Ω → Y) (P : Ω → ℝ) =>
  ObeliskV6.Analysis.Information.Shannon.ent
          (ObeliskV6.Analysis.Information.SeamShannon.pushMap (fun (ω : Ω) => (u ω, w ω)) P) +
        ObeliskV6.Analysis.Information.Shannon.ent
          (ObeliskV6.Analysis.Information.SeamShannon.pushMap (fun (ω : Ω) => (w ω, y ω)) P) -
      ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Information.SeamShannon.pushMap w P) -
    ObeliskV6.Analysis.Information.Shannon.ent
      (ObeliskV6.Analysis.Information.SeamShannon.pushMap (fun (ω : Ω) => ((u ω, w ω), y ω)) P)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SeamShannon.cmi

/--
info: 'ObeliskV6.Analysis.Information.SeamShannon.cmi_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamShannon.cmi_nonneg

/--
info: ObeliskV6.Analysis.Information.SeamShannon.cmi_nonneg.{u_1, u_2, u_3, u_4} {Ω : Type u_1} [Fintype Ω] {X : Type u_2}
  {Z : Type u_3} {Y : Type u_4} [Fintype X] [Fintype Z] [Fintype Y] [DecidableEq X] [DecidableEq Z] [DecidableEq Y]
  (u : Ω → X) (w : Ω → Z) (y : Ω → Y) {P : Ω → ℝ} (hP : ∀ (ω : Ω), 0 ≤ P ω) :
  0 ≤ ObeliskV6.Analysis.Information.SeamShannon.cmi u w y P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamShannon.cmi_nonneg

/--
info: def ObeliskV6.Analysis.Information.SeamShannon.blockMap.{u_2} : {n : ℕ} →
  {α : Type u_2} → ℕ → ℕ → (Fin n → α) → Fin n → Option α :=
fun {n : ℕ} {α : Type u_2} (a b : ℕ) (ω : Fin n → α) (k : Fin n) =>
  if a ≤ (↑k : ℕ) ∧ (↑k : ℕ) < b then some (ω k) else none
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SeamShannon.blockMap

/--
info: 'ObeliskV6.Analysis.Information.SeamShannon.blockMap_eq_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamShannon.blockMap_eq_iff

/--
info: ObeliskV6.Analysis.Information.SeamShannon.blockMap_eq_iff.{u_2} {n : ℕ} {α : Type u_2} (a b : ℕ) (ω ω' : Fin n → α) :
  ObeliskV6.Analysis.Information.SeamShannon.blockMap a b ω =
      ObeliskV6.Analysis.Information.SeamShannon.blockMap a b ω' ↔
    ∀ (k : Fin n), a ≤ (↑k : ℕ) → (↑k : ℕ) < b → ω k = ω' k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamShannon.blockMap_eq_iff

/--
info: def ObeliskV6.Analysis.Information.SeamShannon.blockEnt.{u_2} : {n : ℕ} →
  {α : Type u_2} → [Fintype α] → [DecidableEq α] → ((Fin n → α) → ℝ) → ℕ → ℕ → ℝ :=
fun {n : ℕ} {α : Type u_2} [Fintype α] [DecidableEq α] (P : (Fin n → α) → ℝ) (a b : ℕ) =>
  ObeliskV6.Analysis.Information.Shannon.ent
    (ObeliskV6.Analysis.Information.SeamShannon.pushMap (ObeliskV6.Analysis.Information.SeamShannon.blockMap a b) P)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SeamShannon.blockEnt

/--
info: def ObeliskV6.Analysis.Information.SeamShannon.cell : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ :=
fun (s : ℕ → ℕ → ℝ) (i j : ℕ) => s i j + s (i + 1) (j + 1) - s (i + 1) j - s i (j + 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SeamShannon.cell

/--
info: 'ObeliskV6.Analysis.Information.SeamShannon.cell_eq_cmi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamShannon.cell_eq_cmi

/--
info: ObeliskV6.Analysis.Information.SeamShannon.cell_eq_cmi.{u_2} {n : ℕ} {α : Type u_2} [Fintype α] [DecidableEq α]
  (P : (Fin n → α) → ℝ) (i j : ℕ) (hij : i < j) (hj : j < n) :
  ObeliskV6.Analysis.Information.SeamShannon.cell (ObeliskV6.Analysis.Information.SeamShannon.blockEnt P) i j =
    ObeliskV6.Analysis.Information.SeamShannon.cmi (fun (ω : Fin n → α) => ω ⟨i, ⋯⟩)
      (ObeliskV6.Analysis.Information.SeamShannon.blockMap (i + 1) j) (fun (ω : Fin n → α) => ω ⟨j, hj⟩) P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamShannon.cell_eq_cmi

/--
info: 'ObeliskV6.Analysis.Information.SeamShannon.cell_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamShannon.cell_nonneg

/--
info: ObeliskV6.Analysis.Information.SeamShannon.cell_nonneg.{u_2} {n : ℕ} {α : Type u_2} [Fintype α] [DecidableEq α]
  {P : (Fin n → α) → ℝ} (hP : ∀ (ω : Fin n → α), 0 ≤ P ω) (i j : ℕ) (hij : i < j) (hj : j < n) :
  0 ≤ ObeliskV6.Analysis.Information.SeamShannon.cell (ObeliskV6.Analysis.Information.SeamShannon.blockEnt P) i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamShannon.cell_nonneg
