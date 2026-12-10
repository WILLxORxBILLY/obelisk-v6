import ObeliskV6.Analysis.LogBarrier

/-! # Guard entries for `ObeliskV6.Analysis.LogBarrier`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Analysis: the Hessian of the unit-slope log-barrier at (1, 0) — `ObeliskV6/Analysis/LogBarrier.lean` -/

/--
info: def ObeliskV6.Analysis.LogBarrier.barrier : ℝ → ℝ → ℝ :=
fun (D r : ℝ) => -Real.log (D ^ 2 - r ^ 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.LogBarrier.barrier

/--
info: 'ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_D

/--
info: ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_D (r D : ℝ) (h : D ^ 2 - r ^ 2 ≠ 0) :
  HasDerivAt (fun (D : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) (-(2 * D) / (D ^ 2 - r ^ 2)) D
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_D

/--
info: 'ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_r

/--
info: ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_r (D r : ℝ) (h : D ^ 2 - r ^ 2 ≠ 0) :
  HasDerivAt (fun (r : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) (2 * r / (D ^ 2 - r ^ 2)) r
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hasDerivAt_barrier_r

/--
info: 'ObeliskV6.Analysis.LogBarrier.hess_DD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hess_DD

/--
info: ObeliskV6.Analysis.LogBarrier.hess_DD :
  deriv (fun (D : ℝ) => deriv (fun (D' : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D' 0) D) 1 = 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hess_DD

/--
info: 'ObeliskV6.Analysis.LogBarrier.hess_rr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hess_rr

/--
info: ObeliskV6.Analysis.LogBarrier.hess_rr :
  deriv (fun (r : ℝ) => deriv (fun (r' : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier 1 r') r) 0 = 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hess_rr

/--
info: 'ObeliskV6.Analysis.LogBarrier.hess_Dr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hess_Dr

/--
info: ObeliskV6.Analysis.LogBarrier.hess_Dr :
  deriv (fun (r : ℝ) => deriv (fun (D : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) 1) 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hess_Dr

/--
info: 'ObeliskV6.Analysis.LogBarrier.hess_rD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.hess_rD

/--
info: ObeliskV6.Analysis.LogBarrier.hess_rD :
  deriv (fun (D : ℝ) => deriv (fun (r : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) 0) 1 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.hess_rD

/--
info: 'ObeliskV6.Analysis.LogBarrier.barrier_hessian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.LogBarrier.barrier_hessian

/--
info: ObeliskV6.Analysis.LogBarrier.barrier_hessian :
  !![deriv (fun (D : ℝ) => deriv (fun (D' : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D' 0) D) 1,
        deriv (fun (r : ℝ) => deriv (fun (D : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) 1) 0;
      deriv (fun (D : ℝ) => deriv (fun (r : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier D r) 0) 1,
        deriv (fun (r : ℝ) => deriv (fun (r' : ℝ) => ObeliskV6.Analysis.LogBarrier.barrier 1 r') r) 0] =
    2 • 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.LogBarrier.barrier_hessian
