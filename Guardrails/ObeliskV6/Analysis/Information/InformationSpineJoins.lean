import ObeliskV6.Analysis.Information.InformationSpineJoins

/-! # Guard entries for `ObeliskV6.Analysis.Information.InformationSpineJoins`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.InformationSpineJoins — `ObeliskV6/Analysis/Information/InformationSpineJoins.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.InformationSpineJoins.rigidity_cycle_anticommutator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.InformationSpineJoins.rigidity_cycle_anticommutator_eq

/--
info: ObeliskV6.Analysis.Information.InformationSpineJoins.rigidity_cycle_anticommutator_eq.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (U : Fin 4 → Matrix d d ℝ) (i j : Fin 4) (V : ℕ → ℚ) (h1 : V 1 * V 1 = 1) (h2 : V 2 * V 2 = 1)
  (h3 : V 3 * V 3 = 1) :
  ObeliskV6.Analysis.Information.CycleBit.A U i j = ObeliskV6.Analysis.Games.Rigidity.anti (U i) (U j) ∧
    (V 1 - V 2 + V 3) * (V 1 - V 2 + V 3) =
      3 -
        (ObeliskV6.Forms.SignedCycle.A V 1 2 + ObeliskV6.Forms.SignedCycle.A V 2 3 -
          ObeliskV6.Forms.SignedCycle.A V 1 3)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.InformationSpineJoins.rigidity_cycle_anticommutator_eq

/--
info: 'ObeliskV6.Analysis.Information.InformationSpineJoins.one_bit_purity_and_unread_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.InformationSpineJoins.one_bit_purity_and_unread_origin

/--
info: ObeliskV6.Analysis.Information.InformationSpineJoins.one_bit_purity_and_unread_origin.{u_1, u_2} {R : Type u_1} [Ring R]
  [Algebra ℝ R] {P Q ρ : R} (hQ : Q * Q = Q) (hc : P * Q * P = (1 / 2) • P) (hρP : ρ * P = ρ) (hPρ : P * ρ = ρ)
  {ι : Type u_2} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (x : ℝ) {u : ℚ} (hu0 : u ≠ 0) (hu : u = u⁻¹) :
  (Q * ρ * Q) ^ 2 = (1 / 2) • (Q * ρ ^ 2 * Q) ∧
    ObeliskV6.Analysis.Information.UnreadEntropy.F 0 = 0 ∧
      ObeliskV6.Analysis.Information.UnreadEntropy.G 0 = 0 ∧
        Real.binEntropy x = Real.binEntropy (max x (1 - x)) ∧
          0 ≤ ObeliskV6.Analysis.Information.CausalAction.action a ∧
            (u = 1 ∨ u = -1) ∧
              u ∈ ObeliskV6.Analysis.Information.OneBitApprox.S {u} ∧
                u⁻¹ ∈ ObeliskV6.Analysis.Information.OneBitApprox.S {u}
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.InformationSpineJoins.one_bit_purity_and_unread_origin

/--
info: 'ObeliskV6.Analysis.Information.InformationSpineJoins.loop_trace_ret_real_part' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.InformationSpineJoins.loop_trace_ret_real_part

/--
info: ObeliskV6.Analysis.Information.InformationSpineJoins.loop_trace_ret_real_part.{u_1} {r : Type u_1} [Fintype r]
  [DecidableEq r] (A B : Matrix r r ℂ) (hA : A.conjTranspose = A) (hB : B.conjTranspose = B) :
  ObeliskV6.Analysis.Information.LoopTrace.F A B + (ObeliskV6.Analysis.Information.LoopTrace.F A B).conjTranspose =
    1 - ObeliskV6.Analysis.Information.LoopTrace.C A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.InformationSpineJoins.loop_trace_ret_real_part

/--
info: 'ObeliskV6.Analysis.Information.InformationSpineJoins.ising_barrier_orbit475_three_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.InformationSpineJoins.ising_barrier_orbit475_three_fixed

/--
info: ObeliskV6.Analysis.Information.InformationSpineJoins.ising_barrier_orbit475_three_fixed.{u_1} {n : Type u_1} [Fintype n]
  [DecidableEq n] (d σ : n → ℝ) (hσ : ∀ (i : n), σ i = 1 ∨ σ i = -1) :
  ObeliskV6.Forms.SpinOrbit475.orbit475P.length = 256 ∧
    ObeliskV6.Analysis.LogBarrier.barrier 1 0 = 0 ∧
      deriv (fun (D : ℝ) => deriv (fun (D' : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D' 0) D) 1 =
          deriv (fun (r : ℝ) => deriv (fun (r' : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier 1 r') r) 0 ∧
        σ ⬝ᵥ (Matrix.diagonal d).mulVec σ = ∑ i : n, d i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.InformationSpineJoins.ising_barrier_orbit475_three_fixed
