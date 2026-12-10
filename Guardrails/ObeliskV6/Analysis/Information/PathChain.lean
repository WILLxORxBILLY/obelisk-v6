import ObeliskV6.Analysis.Information.PathChain

/-! # Guard entries for `ObeliskV6.Analysis.Information.PathChain`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.PathChain — `ObeliskV6/Analysis/Information/PathChain.lean` -/

/--
info: def ObeliskV6.Analysis.Information.PathChain.cond.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype J] → (I × J → ℝ) → I → J → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype J] (P : I × J → ℝ) (y : I) (x : J) =>
  P (y, x) / ObeliskV6.Analysis.Information.Shannon.rowTot P y
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PathChain.cond

/--
info: 'ObeliskV6.Analysis.Information.PathChain.rowTot_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PathChain.rowTot_pos

/--
info: ObeliskV6.Analysis.Information.PathChain.rowTot_pos.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 < P z) [Nonempty J] (y : I) :
  0 < ObeliskV6.Analysis.Information.Shannon.rowTot P y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PathChain.rowTot_pos

/--
info: 'ObeliskV6.Analysis.Information.PathChain.relEnt_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PathChain.relEnt_chain

/--
info: ObeliskV6.Analysis.Information.PathChain.relEnt_chain.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  [Nonempty J] {P Q : I × J → ℝ} (hP : ∀ (z : I × J), 0 < P z) (hQ : ∀ (z : I × J), 0 < Q z) :
  ObeliskV6.Analysis.Information.Shannon.relEnt P Q =
    ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Information.Shannon.rowTot P)
        (ObeliskV6.Analysis.Information.Shannon.rowTot Q) +
      ∑ y : I,
        ObeliskV6.Analysis.Information.Shannon.rowTot P y *
          ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Information.PathChain.cond P y)
            (ObeliskV6.Analysis.Information.PathChain.cond Q y)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PathChain.relEnt_chain

/--
info: 'ObeliskV6.Analysis.Information.PathChain.lost_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PathChain.lost_nonneg

/--
info: ObeliskV6.Analysis.Information.PathChain.lost_nonneg.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  [Nonempty J] {P Q : I × J → ℝ} (hP : ∀ (z : I × J), 0 < P z) (hQ : ∀ (z : I × J), 0 < Q z) :
  0 ≤
    ∑ y : I,
      ObeliskV6.Analysis.Information.Shannon.rowTot P y *
        ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Information.PathChain.cond P y)
          (ObeliskV6.Analysis.Information.PathChain.cond Q y)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PathChain.lost_nonneg

/--
info: 'ObeliskV6.Analysis.Information.PathChain.record_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PathChain.record_le

/--
info: ObeliskV6.Analysis.Information.PathChain.record_le.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  [Nonempty J] {P Q : I × J → ℝ} (hP : ∀ (z : I × J), 0 < P z) (hQ : ∀ (z : I × J), 0 < Q z) :
  ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Information.Shannon.rowTot P)
      (ObeliskV6.Analysis.Information.Shannon.rowTot Q) ≤
    ObeliskV6.Analysis.Information.Shannon.relEnt P Q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PathChain.record_le

/--
info: def ObeliskV6.Analysis.Information.PathChain.cyc : Fin 3 → Fin 3 → ℝ :=
fun (a b : Fin 3) => if b = a then 1 / 3 else if b = a + 1 then 1 / 2 else 1 / 6
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PathChain.cyc

/--
info: def ObeliskV6.Analysis.Information.PathChain.fwd : Fin 3 × Fin 3 → ℝ :=
fun (z : Fin 3 × Fin 3) => ObeliskV6.Analysis.Information.PathChain.cyc z.2 z.1 / 3
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PathChain.fwd

/--
info: def ObeliskV6.Analysis.Information.PathChain.bwd : Fin 3 × Fin 3 → ℝ :=
fun (z : Fin 3 × Fin 3) => ObeliskV6.Analysis.Information.PathChain.cyc z.1 z.2 / 3
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PathChain.bwd

/--
info: 'ObeliskV6.Analysis.Information.PathChain.arrow_lost_future_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PathChain.arrow_lost_future_kept

/--
info: ObeliskV6.Analysis.Information.PathChain.arrow_lost_future_kept :
  ObeliskV6.Analysis.Information.Shannon.relEnt
        (ObeliskV6.Analysis.Information.Shannon.rowTot ObeliskV6.Analysis.Information.PathChain.fwd)
        (ObeliskV6.Analysis.Information.Shannon.rowTot ObeliskV6.Analysis.Information.PathChain.bwd) =
      0 ∧
    ObeliskV6.Analysis.Information.Shannon.relEnt ObeliskV6.Analysis.Information.PathChain.fwd
        ObeliskV6.Analysis.Information.PathChain.bwd =
      1 / 3 * Real.log 3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PathChain.arrow_lost_future_kept

/--
info: def ObeliskV6.Analysis.Information.PathChain.copy : Fin 2 × Fin 2 → ℝ :=
fun (z : Fin 2 × Fin 2) => if z.1 = z.2 then 1 / 2 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.PathChain.copy

/--
info: 'ObeliskV6.Analysis.Information.PathChain.copy_reversible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PathChain.copy_reversible

/--
info: ObeliskV6.Analysis.Information.PathChain.copy_reversible :
  (fun (z : Fin 2 × Fin 2) => ObeliskV6.Analysis.Information.PathChain.copy (z.2, z.1)) =
    ObeliskV6.Analysis.Information.PathChain.copy
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PathChain.copy_reversible

/--
info: 'ObeliskV6.Analysis.Information.PathChain.arrow_kept_future_lost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.PathChain.arrow_kept_future_lost

/--
info: ObeliskV6.Analysis.Information.PathChain.arrow_kept_future_lost :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo ObeliskV6.Analysis.Information.PathChain.copy = Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.PathChain.arrow_kept_future_lost
