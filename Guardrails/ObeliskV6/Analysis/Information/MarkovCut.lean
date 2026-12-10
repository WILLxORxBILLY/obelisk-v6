import ObeliskV6.Analysis.Information.MarkovCut

/-! # Guard entries for `ObeliskV6.Analysis.Information.MarkovCut`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.MarkovCut — `ObeliskV6/Analysis/Information/MarkovCut.lean` -/

/--
info: def ObeliskV6.Analysis.Information.MarkovCut.blockMass.{u_1} : {n : ℕ} →
  {α : Type u_1} → [Fintype α] → [DecidableEq α] → ((Fin n → α) → ℝ) → ℕ → ℕ → (Fin n → α) → ℝ :=
fun {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α] (P : (Fin n → α) → ℝ) (a b : ℕ) (ω : Fin n → α) =>
  ObeliskV6.Analysis.Information.SeamShannon.pushMap (ObeliskV6.Analysis.Information.SeamShannon.blockMap a b) P
    (ObeliskV6.Analysis.Information.SeamShannon.blockMap a b ω)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MarkovCut.blockMass

/--
info: def ObeliskV6.Analysis.Information.MarkovCut.markov.{u_1} : {n : ℕ} →
  {α : Type u_1} → [Fintype α] → [DecidableEq α] → ((Fin n → α) → ℝ) → ℕ → ℕ → (Fin n → α) → ℝ :=
fun {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α] (P : (Fin n → α) → ℝ) (m N : ℕ) (ω : Fin n → α) =>
  ObeliskV6.Analysis.Information.MarkovCut.blockMass P 0 m ω *
    ∏ j ∈ Finset.range N,
      ObeliskV6.Analysis.Information.MarkovCut.blockMass P j (m + j + 1) ω /
        ObeliskV6.Analysis.Information.MarkovCut.blockMass P j (m + j) ω
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MarkovCut.markov

/--
info: 'ObeliskV6.Analysis.Information.MarkovCut.blockMass_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MarkovCut.blockMass_ge

/--
info: ObeliskV6.Analysis.Information.MarkovCut.blockMass_ge.{u_1} {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
  {P : (Fin n → α) → ℝ} (hP : ∀ (ω : Fin n → α), 0 ≤ P ω) (a b : ℕ) (ω : Fin n → α) :
  P ω ≤ ObeliskV6.Analysis.Information.MarkovCut.blockMass P a b ω
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MarkovCut.blockMass_ge

/--
info: 'ObeliskV6.Analysis.Information.MarkovCut.sum_log_blockMass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MarkovCut.sum_log_blockMass

/--
info: ObeliskV6.Analysis.Information.MarkovCut.sum_log_blockMass.{u_1} {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
  (P : (Fin n → α) → ℝ) (a b : ℕ) :
  ∑ ω : Fin n → α, P ω * Real.log (ObeliskV6.Analysis.Information.MarkovCut.blockMass P a b ω) =
    -ObeliskV6.Analysis.Information.SeamShannon.blockEnt P a b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MarkovCut.sum_log_blockMass

/--
info: 'ObeliskV6.Analysis.Information.MarkovCut.log_markov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MarkovCut.log_markov

/--
info: ObeliskV6.Analysis.Information.MarkovCut.log_markov.{u_1} {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
  {P : (Fin n → α) → ℝ} (hP : ∀ (ω : Fin n → α), 0 ≤ P ω) (m N : ℕ) {ω : Fin n → α} (hω : 0 < P ω) :
  Real.log (ObeliskV6.Analysis.Information.MarkovCut.markov P m N ω) =
    Real.log (ObeliskV6.Analysis.Information.MarkovCut.blockMass P 0 m ω) +
      ∑ j ∈ Finset.range N,
        (Real.log (ObeliskV6.Analysis.Information.MarkovCut.blockMass P j (m + j + 1) ω) -
          Real.log (ObeliskV6.Analysis.Information.MarkovCut.blockMass P j (m + j) ω))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MarkovCut.log_markov

/--
info: 'ObeliskV6.Analysis.Information.MarkovCut.markov_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MarkovCut.markov_pos

/--
info: ObeliskV6.Analysis.Information.MarkovCut.markov_pos.{u_1} {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
  {P : (Fin n → α) → ℝ} (hP : ∀ (ω : Fin n → α), 0 ≤ P ω) (m N : ℕ) {ω : Fin n → α} (hω : 0 < P ω) :
  0 < ObeliskV6.Analysis.Information.MarkovCut.markov P m N ω
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MarkovCut.markov_pos

/--
info: 'ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov

/--
info: ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov.{u_1} {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
  {P : (Fin n → α) → ℝ} (hP : ∀ (ω : Fin n → α), 0 ≤ P ω) (m N : ℕ) :
  ObeliskV6.Analysis.Information.Shannon.relEnt P (ObeliskV6.Analysis.Information.MarkovCut.markov P m N) =
    ∑ j ∈ Finset.range N,
          (ObeliskV6.Analysis.Information.SeamShannon.blockEnt P j (m + j + 1) -
            ObeliskV6.Analysis.Information.SeamShannon.blockEnt P j (m + j)) +
        ObeliskV6.Analysis.Information.SeamShannon.blockEnt P 0 m -
      ObeliskV6.Analysis.Information.Shannon.ent P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov

/--
info: 'ObeliskV6.Analysis.Information.MarkovCut.blockEnt_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MarkovCut.blockEnt_full

/--
info: ObeliskV6.Analysis.Information.MarkovCut.blockEnt_full.{u_1} {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
  (P : (Fin n → α) → ℝ) :
  ObeliskV6.Analysis.Information.SeamShannon.blockEnt P 0 n = ObeliskV6.Analysis.Information.Shannon.ent P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MarkovCut.blockEnt_full

/--
info: 'ObeliskV6.Analysis.Information.MarkovCut.column_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MarkovCut.column_sum

/--
info: ObeliskV6.Analysis.Information.MarkovCut.column_sum (t : ℕ → ℕ → ℝ) (L k : ℕ) :
  ∑ i ∈ Finset.range L, ObeliskV6.Analysis.Information.SeamShannon.cell t i k =
    t L (k + 1) - t L k - t 0 (k + 1) + t 0 k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MarkovCut.column_sum

/--
info: 'ObeliskV6.Analysis.Information.MarkovCut.cut_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MarkovCut.cut_sum

/--
info: ObeliskV6.Analysis.Information.MarkovCut.cut_sum (t : ℕ → ℕ → ℝ) (m N : ℕ) :
  ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, ObeliskV6.Analysis.Information.SeamShannon.cell t i (m + j) =
    ∑ j ∈ Finset.range N, (t j (m + j + 1) - t j (m + j)) + t 0 m - t 0 (m + N)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MarkovCut.cut_sum

/--
info: 'ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov_eq_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov_eq_cells

/--
info: ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov_eq_cells.{u_1} {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
  {P : (Fin n → α) → ℝ} (hP : ∀ (ω : Fin n → α), 0 ≤ P ω) (m N : ℕ) (hn : n = m + N) :
  ObeliskV6.Analysis.Information.Shannon.relEnt P (ObeliskV6.Analysis.Information.MarkovCut.markov P m N) =
    ∑ j ∈ Finset.range N,
      ∑ i ∈ Finset.range j,
        ObeliskV6.Analysis.Information.SeamShannon.cell (ObeliskV6.Analysis.Information.SeamShannon.blockEnt P) i
          (m + j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov_eq_cells

/--
info: 'ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov_nonneg

/--
info: ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov_nonneg.{u_1} {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
  {P : (Fin n → α) → ℝ} (hP : ∀ (ω : Fin n → α), 0 ≤ P ω) (m N : ℕ) (hn : n = m + N) :
  0 ≤ ObeliskV6.Analysis.Information.Shannon.relEnt P (ObeliskV6.Analysis.Information.MarkovCut.markov P m N)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MarkovCut.relEnt_markov_nonneg
