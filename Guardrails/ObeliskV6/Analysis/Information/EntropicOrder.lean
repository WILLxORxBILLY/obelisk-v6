import ObeliskV6.Analysis.Information.EntropicOrder

/-! # Guard entries for `ObeliskV6.Analysis.Information.EntropicOrder`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.EntropicOrder — `ObeliskV6/Analysis/Information/EntropicOrder.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.EntropicOrder.ising_nats' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntropicOrder.ising_nats

/--
info: ObeliskV6.Analysis.Information.EntropicOrder.ising_nats (e : ℕ → ℚ)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.ising.size ObeliskV6.Bridges.Information.EntropicOrder.isingDsq e) :
  Real.log (↑(e 0) : ℝ) = Real.log 4 ∧
    Real.log (↑(e 1) : ℝ) = Real.log 4 ∧
      Real.log (↑(e 2) : ℝ) = Real.log 2 ∧ Real.log (↑(e 0) : ℝ) - Real.log (↑(e 2) : ℝ) = Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntropicOrder.ising_nats

/--
info: 'ObeliskV6.Analysis.Information.EntropicOrder.repS3_nats' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntropicOrder.repS3_nats

/--
info: ObeliskV6.Analysis.Information.EntropicOrder.repS3_nats (e : ℕ → ℚ)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.repS3.size ObeliskV6.Bridges.Information.EntropicOrder.repS3Dsq e) :
  Real.log (↑(e 0) : ℝ) = Real.log 6 ∧ Real.log (↑(e 1) : ℝ) = Real.log 6 ∧ Real.log (↑(e 2) : ℝ) = Real.log (3 / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntropicOrder.repS3_nats

/--
info: 'ObeliskV6.Analysis.Information.EntropicOrder.z2_is_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntropicOrder.z2_is_fold

/--
info: ObeliskV6.Analysis.Information.EntropicOrder.z2_is_fold (e : ℕ → ℚ)
  (he : ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.vec2.size (fun (x : ℕ) => 1) e) :
  Real.log (↑(e 0) : ℝ) = Real.log 2 ∧
    Real.log (↑(e 1) : ℝ) = Real.log 2 ∧
      (ObeliskV6.Analysis.Information.Shannon.loss ObeliskV6.Analysis.Information.Shannon.forget fun (x : Fin 2) =>
            if x = 0 then 1 else 0) =
          Real.log 2 ∧
        ObeliskV6.Analysis.FoldBit.loss 0 1 = Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntropicOrder.z2_is_fold

/--
info: 'ObeliskV6.Analysis.Information.EntropicOrder.fold_loss_is_bit_minus_entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntropicOrder.fold_loss_is_bit_minus_entropy

/--
info: ObeliskV6.Analysis.Information.EntropicOrder.fold_loss_is_bit_minus_entropy {p : Fin 2 → ℝ}
  (hp : ∀ (x : Fin 2), 0 ≤ p x) (h1 : p 0 + p 1 = 1) :
  ObeliskV6.Analysis.Information.Shannon.loss ObeliskV6.Analysis.Information.Shannon.forget p =
    Real.log 2 - ObeliskV6.Analysis.Information.Shannon.ent p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntropicOrder.fold_loss_is_bit_minus_entropy

/--
info: def ObeliskV6.Analysis.Information.EntropicOrder.plancherel.{u_1} : {ι : Type u_1} → (ι → ℝ) → ℝ → ι → ℝ :=
fun {ι : Type u_1} (d2 : ι → ℝ) (D : ℝ) (x : ι) => d2 x / D
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EntropicOrder.plancherel

/--
info: 'ObeliskV6.Analysis.Information.EntropicOrder.plancherel_ent_eq_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntropicOrder.plancherel_ent_eq_mean

/--
info: ObeliskV6.Analysis.Information.EntropicOrder.plancherel_ent_eq_mean.{u_1} {ι : Type u_1} [Fintype ι] (d2 : ι → ℝ)
  (D : ℝ) (_hd : ∀ (x : ι), 0 < d2 x) (_hD : 0 < D) :
  ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Information.EntropicOrder.plancherel d2 D) =
    ∑ x : ι, ObeliskV6.Analysis.Information.EntropicOrder.plancherel d2 D x * Real.log (D / d2 x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntropicOrder.plancherel_ent_eq_mean

/--
info: 'ObeliskV6.Analysis.Information.EntropicOrder.ising_plancherel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntropicOrder.ising_plancherel

/--
info: ObeliskV6.Analysis.Information.EntropicOrder.ising_plancherel :
  ObeliskV6.Analysis.Information.Shannon.ent
      (ObeliskV6.Analysis.Information.EntropicOrder.plancherel (fun (x : Fin 3) => ![1, 1, 2] x) 4) =
    3 / 2 * Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntropicOrder.ising_plancherel

/--
info: 'ObeliskV6.Analysis.Information.EntropicOrder.pointed_plancherel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntropicOrder.pointed_plancherel

/--
info: ObeliskV6.Analysis.Information.EntropicOrder.pointed_plancherel (n : ℕ) (hn : 0 < n) :
  ObeliskV6.Analysis.Information.Shannon.ent
      (ObeliskV6.Analysis.Information.EntropicOrder.plancherel (fun (x : Fin n) => 1) (↑n : ℝ)) =
    Real.log (↑n : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntropicOrder.pointed_plancherel

/--
info: def ObeliskV6.Analysis.Information.EntropicOrder.diagonal.{u_1} : {ι : Type u_1} →
  [DecidableEq ι] → (ι → ℝ) → ι × ι → ℝ :=
fun {ι : Type u_1} [DecidableEq ι] (q : ι → ℝ) (z : ι × ι) => if z.1 = z.2 then q z.1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.EntropicOrder.diagonal

/--
info: 'ObeliskV6.Analysis.Information.EntropicOrder.diagonal_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.EntropicOrder.diagonal_shared

/--
info: ObeliskV6.Analysis.Information.EntropicOrder.diagonal_shared.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (q : ι → ℝ) (hq : ∀ (x : ι), 0 < q x) (h1 : ∑ x : ι, q x = 1) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo (ObeliskV6.Analysis.Information.EntropicOrder.diagonal q) =
    ObeliskV6.Analysis.Information.Shannon.ent q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.EntropicOrder.diagonal_shared
