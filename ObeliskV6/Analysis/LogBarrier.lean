import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The log-barrier of the unit-slope convex cone: its Hessian at `(D, r) = (1, 0)`

Mathlib. Does not import `Obelisk`. v5 PR 69, `metric-free-core.md`, item 7 (as given in the
task; the v5 file was not read in this session).

**The choice this file makes.** Unit slope: the convex cone is `|r| < D`, and its barrier is
`barrier D r = −log(D² − r²)`. The slope is chosen, not derived.

**Proved.**
* `hasDerivAt_barrier_D`, `hasDerivAt_barrier_r`: the first partials wherever `D² − r² ≠ 0`.
* `hess_DD`, `hess_rr`, `hess_Dr`, `hess_rD`: the four second partials at `(1, 0)`, each an
  iterated one-variable `deriv`, are `2`, `2`, `0`, `0`.
* `barrier_hessian`: the matrix of second partials at `(1, 0)` is `2 • 1`.

**Not proved.** That this is the Fréchet second derivative of `barrier` on `ℝ × ℝ` (only iterated
partials are computed), the Hessian at any other point, and that the Hessian form is the metric
of that cone.

**Tags.**
* ESTABLISHED LITERATURE: the Hessian of a logarithmic barrier is a Riemannian metric on the
  interior of a cone (Nesterov–Nemirovski, self-concordant barriers). Not formalized here.
* FORMAL CANDIDATE BRIDGE: taking that Hessian as the metric of the closed region `C`. At `(1, 0)`
  it is `2` times the identity, so it is Euclidean there up to the factor `2`.
-/
namespace ObeliskV6.Analysis.LogBarrier

open Real Filter Topology

/-- The log-barrier of the unit-slope convex cone `|r| < D`. -/
noncomputable def barrier (D r : ℝ) : ℝ := -log (D ^ 2 - r ^ 2)

theorem hasDerivAt_barrier_D (r D : ℝ) (h : D ^ 2 - r ^ 2 ≠ 0) :
    HasDerivAt (fun D => barrier D r) (-(2 * D) / (D ^ 2 - r ^ 2)) D := by
  have := (((hasDerivAt_pow 2 D).sub_const (r ^ 2)).log h).neg
  convert this using 1
  · funext y; simp [barrier]
  · norm_num; ring

theorem hasDerivAt_barrier_r (D r : ℝ) (h : D ^ 2 - r ^ 2 ≠ 0) :
    HasDerivAt (fun r => barrier D r) (2 * r / (D ^ 2 - r ^ 2)) r := by
  have := (((hasDerivAt_pow 2 r).const_sub (D ^ 2)).log h).neg
  convert this using 1
  · funext y; simp [barrier]
  · norm_num; ring

theorem hess_DD : deriv (fun D => deriv (fun D' => barrier D' 0) D) 1 = 2 := by
  have h : (fun D => deriv (fun D' => barrier D' 0) D) =ᶠ[𝓝 1]
      fun D => -(2 * D) / (D ^ 2 - 0 ^ 2) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with D hD
    exact (hasDerivAt_barrier_D 0 D (by rw [zero_pow two_ne_zero, sub_zero]; exact pow_ne_zero 2 (Set.mem_Ioi.mp hD).ne')).deriv
  rw [h.deriv_eq]
  have key : HasDerivAt (fun D : ℝ => -(2 * D) / (D ^ 2 - 0 ^ 2)) 2 1 := by
    have := ((hasDerivAt_id (1 : ℝ)).const_mul 2).neg.div
      ((hasDerivAt_pow 2 (1 : ℝ)).sub_const (0 ^ 2)) (by norm_num)
    convert this using 1
    · funext D; simp
    · norm_num
  exact key.deriv

theorem hess_rr : deriv (fun r => deriv (fun r' => barrier 1 r') r) 0 = 2 := by
  have h : (fun r => deriv (fun r' => barrier 1 r') r) =ᶠ[𝓝 0]
      fun r => 2 * r / (1 ^ 2 - r ^ 2) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with r hr
    refine (hasDerivAt_barrier_r 1 r ?_).deriv
    obtain ⟨h1, h2⟩ := hr
    nlinarith
  rw [h.deriv_eq]
  have key : HasDerivAt (fun r : ℝ => 2 * r / (1 ^ 2 - r ^ 2)) 2 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).div
      ((hasDerivAt_pow 2 (0 : ℝ)).const_sub (1 ^ 2)) (by norm_num)
    convert this using 1
    · funext r; simp
    · norm_num
  exact key.deriv

theorem hess_Dr : deriv (fun r => deriv (fun D => barrier D r) 1) 0 = 0 := by
  have h : (fun r => deriv (fun D => barrier D r) 1) =ᶠ[𝓝 0]
      fun r => -(2 * 1) / (1 ^ 2 - r ^ 2) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with r hr
    refine (hasDerivAt_barrier_D r 1 ?_).deriv
    obtain ⟨h1, h2⟩ := hr
    nlinarith
  rw [h.deriv_eq]
  have key : HasDerivAt (fun r : ℝ => -(2 * 1) / (1 ^ 2 - r ^ 2)) 0 0 := by
    have := (hasDerivAt_const (0 : ℝ) (-(2 * 1) : ℝ)).div
      ((hasDerivAt_pow 2 (0 : ℝ)).const_sub (1 ^ 2)) (by norm_num)
    convert this using 1
    norm_num
  exact key.deriv

theorem hess_rD : deriv (fun D => deriv (fun r => barrier D r) 0) 1 = 0 := by
  have h : (fun D => deriv (fun r => barrier D r) 0) =ᶠ[𝓝 1] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with D hD
    rw [(hasDerivAt_barrier_r D 0 (by rw [zero_pow two_ne_zero, sub_zero]; exact pow_ne_zero 2 (Set.mem_Ioi.mp hD).ne')).deriv]
    simp
  rw [h.deriv_eq]
  simp

/-- At `(D, r) = (1, 0)` the matrix of second partials of the barrier is `2` times the identity. -/
theorem barrier_hessian :
    !![deriv (fun D => deriv (fun D' => barrier D' 0) D) 1,
        deriv (fun r => deriv (fun D => barrier D r) 1) 0;
       deriv (fun D => deriv (fun r => barrier D r) 0) 1,
        deriv (fun r => deriv (fun r' => barrier 1 r') r) 0]
      = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [hess_DD, hess_Dr, hess_rD, hess_rr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end ObeliskV6.Analysis.LogBarrier
