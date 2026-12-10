import Mathlib
import ObeliskV6.Bridges.Information.CrossRatioOdds
import ObeliskV6.Analysis.Information.SeamSplit
import ObeliskV6.Analysis.Information.BoundaryEntropy

/-!
# The log cross-ratio of ports is a difference of log-odds: the Hilbert distance of the axis

Mathlib. Natural logarithm. On `Bridges.Information.CrossRatioOdds` (core): along a fixed axis the
cross-ratio of ports multiplies, and on the axis of `X` it is the ratio of the odds of two binary
responses `((1 ± m)/2)`.

Proved:
* `log_crossRatio_add`: **the log cross-ratio is additive along an axis**:
  `log χ(a,b;c,e) = log χ(a,b;c,d) + log χ(a,b;d,e)` (Lean's `log` is `log |·|`, so this holds for
  either sign). So `|log |χ||` is a distance along the axis of an exterior element.
* `log_crossRatio_axis`: on the axis of `X`, `log χ(1, −1; m, m') = ℓ(m') − ℓ(m)`, with
  `ℓ(m) = log((1 + m)/(1 − m))` the log-odds of the response `((1 + m)/2, (1 − m)/2)`.
* `jeffreys_eq`: the symmetrised relative entropy of the two responses (Jeffreys divergence,
  `D(p‖q) + D(q‖p)`, with `D` = `Shannon.relEnt` on two points, `klBin_eq_relEnt`) is
  `((m' − m)/2) · log χ(1, −1; m, m')`: **relative entropy is the log cross-ratio weighted by half the
  change in magnitude.**
* `hasDerivAt_logOdds`: `dℓ/dm = 2/(1 − m²)`, which is **twice the Fisher information**
  `1/(1 − m²)` of `FormEntropy.fisher_binary`, not its square root. So `|log χ|` is not the integrated
  Fisher distance (that is `arcsin`, `FormEntropy.arcsin_normalises`); it is the Hilbert projective
  distance of the interval `(−1, 1)` (the Klein model's hyperbolic distance, doubled), whose line
  element is `2 dm/(1 − m²)`.
* **Degeneration.** As a port of the second element meets `both` (`m' → 1`), `χ → 0`
  (`Bridges.CrossRatioOdds.crossRatio_axis_degenerate`), the log-odds diverges
  (`logOdds_tendsto_atTop`), and so do the log cross-ratio and the relative entropy from the sure
  response. The fold's cost stays finite: at `h_max = 1 − m' → 0` it tends to one bit
  (`foldCost_tendsto`), the `ℤ/2` order parameter. When the two elements' moving ports coincide
  (`m = m'`), `χ = 1`, `log χ = 0`, and the Jeffreys divergence is `0`.
-/

namespace ObeliskV6.Analysis.Information.CrossRatioInfo

open Real Filter Topology
open ObeliskV6.Forms.HarmonicQuadruple (bracket pt)
open ObeliskV6.Forms.PortCrossRatio (crossRatio)
open ObeliskV6.Bridges.Information.CrossRatioOdds

noncomputable section

/-- **The log cross-ratio is additive along an axis.** -/
theorem log_crossRatio_add (a b c d e : ℚ × ℚ) (h1 : bracket a d ≠ 0) (h2 : bracket b d ≠ 0)
    (h3 : bracket a e ≠ 0) (h4 : bracket b c ≠ 0) (h5 : crossRatio a b c d ≠ 0)
    (h6 : crossRatio a b d e ≠ 0) :
    Real.log (crossRatio a b c e : ℝ) =
      Real.log (crossRatio a b c d : ℝ) + Real.log (crossRatio a b d e : ℝ) := by
  rw [← crossRatio_mul a b c d e h1 h2 h3 h4]
  push_cast
  exact Real.log_mul (by exact_mod_cast h5) (by exact_mod_cast h6)

/-- The log-odds of the response `((1 + m)/2, (1 − m)/2)`. -/
def logOdds (m : ℝ) : ℝ := Real.log ((1 + m) / (1 - m))

theorem log_crossRatio_axis (m m' : ℚ) (h : m < 1) (h' : m' < 1) (hm : -1 < m) (hm' : -1 < m') :
    Real.log (crossRatio (pt 1) (pt (-1)) (pt m) (pt m') : ℝ) = logOdds m' - logOdds m := by
  rw [crossRatio_axis m m' (by intro e; rw [e] at h; exact lt_irrefl _ h)
    (by intro e; rw [e] at h'; exact lt_irrefl _ h') (by intro e; rw [e] at hm; exact lt_irrefl _ hm)]
  have hr : (m : ℝ) < 1 := by exact_mod_cast h
  have hr' : (m' : ℝ) < 1 := by exact_mod_cast h'
  have hl : (-1 : ℝ) < m := by exact_mod_cast hm
  have hl' : (-1 : ℝ) < m' := by exact_mod_cast hm'
  unfold odds logOdds
  push_cast
  rw [Real.log_div (div_pos (by linarith) (by linarith)).ne' (div_pos (by linarith) (by linarith)).ne']

/-- Binary relative entropy is `Shannon.relEnt` on two points. -/
theorem klBin_eq_relEnt (p q : ℝ) :
    SeamSplit.klBin p q =
      ObeliskV6.Analysis.Information.Shannon.relEnt ![p, 1 - p] ![q, 1 - q] := by
  simp [SeamSplit.klBin, ObeliskV6.Analysis.Information.Shannon.relEnt, Fin.sum_univ_two]

/-- **Jeffreys divergence = half the change in magnitude times the log cross-ratio.** -/
theorem jeffreys_eq (m m' : ℚ) (h : m < 1) (h' : m' < 1) (hm : -1 < m) (hm' : -1 < m') :
    SeamSplit.klBin ((1 + m) / 2) ((1 + m') / 2) + SeamSplit.klBin ((1 + m') / 2) ((1 + m) / 2) =
      ((m' - m : ℝ) / 2) * Real.log (crossRatio (pt 1) (pt (-1)) (pt m) (pt m') : ℝ) := by
  rw [log_crossRatio_axis m m' h h' hm hm']
  have hr : (m : ℝ) < 1 := by exact_mod_cast h
  have hr' : (m' : ℝ) < 1 := by exact_mod_cast h'
  have hl : (-1 : ℝ) < m := by exact_mod_cast hm
  have hl' : (-1 : ℝ) < m' := by exact_mod_cast hm'
  set x : ℝ := (m : ℝ) with hx
  set y : ℝ := (m' : ℝ) with hy
  unfold SeamSplit.klBin logOdds
  have a1 : (0 : ℝ) < (1 + x) / 2 := by linarith
  have a2 : (0 : ℝ) < (1 + y) / 2 := by linarith
  have a3 : (0 : ℝ) < 1 - (1 + x) / 2 := by linarith
  have a4 : (0 : ℝ) < 1 - (1 + y) / 2 := by linarith
  rw [Real.log_div a1.ne' a2.ne', Real.log_div a3.ne' a4.ne', Real.log_div a2.ne' a1.ne',
    Real.log_div a4.ne' a3.ne']
  have r1 : Real.log ((1 + y) / (1 - y)) = Real.log (1 + y) - Real.log (1 - y) :=
    Real.log_div (by linarith) (by linarith)
  have r2 : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  rw [r1, r2]
  have e1 : Real.log ((1 + x) / 2) = Real.log (1 + x) - Real.log 2 :=
    Real.log_div (by linarith) (by norm_num)
  have e2 : Real.log ((1 + y) / 2) = Real.log (1 + y) - Real.log 2 :=
    Real.log_div (by linarith) (by norm_num)
  have e3 : Real.log (1 - (1 + x) / 2) = Real.log (1 - x) - Real.log 2 := by
    rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring]; exact Real.log_div (by linarith) (by norm_num)
  have e4 : Real.log (1 - (1 + y) / 2) = Real.log (1 - y) - Real.log 2 := by
    rw [show 1 - (1 + y) / 2 = (1 - y) / 2 by ring]; exact Real.log_div (by linarith) (by norm_num)
  simp only [e1, e2, e3, e4]
  ring

/-- `dℓ/dm = 2/(1 − m²)`: twice the Fisher information of the response. -/
theorem hasDerivAt_logOdds (m : ℝ) (h1 : m < 1) (h2 : -1 < m) :
    HasDerivAt logOdds (2 / (1 - m ^ 2)) m := by
  have hp : (0 : ℝ) < 1 + m := by linarith
  have hq : (0 : ℝ) < 1 - m := by linarith
  have hd : HasDerivAt (fun t => (1 + t) / (1 - t)) (2 / (1 - m) ^ 2) m := by
    have h := (((hasDerivAt_id m).const_add 1).div ((hasDerivAt_id m).const_sub 1)
      hq.ne').congr_deriv (show _ = 2 / (1 - m) ^ 2 by simp only [id]; ring)
    exact h
  unfold logOdds
  have h2' := hd.log (div_pos hp hq).ne'
  refine h2'.congr_deriv ?_
  have h3 : (1 : ℝ) - m ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

theorem logOdds_deriv_twice_fisher (m : ℝ) (h1 : m < 1) (h2 : -1 < m) :
    2 / (1 - m ^ 2) =
      2 * ((1 / 2) ^ 2 / ((1 + m) / 2) + (-(1 / 2)) ^ 2 / ((1 - m) / 2)) := by
  rw [ObeliskV6.Analysis.Information.FormEntropy.fisher_binary m h1 h2]; ring

/-- **The log-odds diverges as the response becomes sure.** -/
theorem logOdds_tendsto_atTop : Tendsto logOdds (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_Ioi]; simp only [Set.mem_Iio] at ht; linarith
  have h2 : Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[<] 1) atTop := tendsto_inv_nhdsGT_zero.comp h1
  have h3 : Tendsto (fun t : ℝ => 1 + t) (𝓝[<] 1) (𝓝 2) := by
    have : Tendsto (fun t : ℝ => 1 + t) (𝓝 1) (𝓝 (1 + 1)) := tendsto_const_nhds.add tendsto_id
    norm_num at this; exact this.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun t : ℝ => (1 + t) / (1 - t)) (𝓝[<] 1) atTop := by
    simp only [div_eq_mul_inv]
    exact h3.pos_mul_atTop (by norm_num) h2
  exact Real.tendsto_log_atTop.comp h4

/-- The fold's cost stays finite: at `h_max → 0` it tends to one bit. -/
theorem foldCost_tendsto :
    Tendsto (fun m : ℝ => BoundaryEntropy.foldCost (1 - m)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
  have hc : Continuous (fun m : ℝ => BoundaryEntropy.foldCost (1 - m)) := by
    unfold BoundaryEntropy.foldCost
    exact continuous_const.sub (binEntropy_continuous.comp
      (continuous_const.sub ((continuous_const.sub continuous_id).div_const 2)))
  have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  simpa [BoundaryEntropy.foldCost_zero] using this

end

end ObeliskV6.Analysis.Information.CrossRatioInfo
