import ObeliskV6.Analysis.TunnellingHilbert

/-! # Guard entries for `ObeliskV6.Analysis.TunnellingHilbert`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.TunnellingHilbert — `ObeliskV6/Analysis/TunnellingHilbert.lean` -/

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.lamHi_mul_lamLo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.lamHi_mul_lamLo

/--
info: ObeliskV6.Analysis.TunnellingHilbert.lamHi_mul_lamLo {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hB : B.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B * ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B =
    A.det / B.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.lamHi_mul_lamLo

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.lamHi_add_lamLo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.lamHi_add_lamLo

/--
info: ObeliskV6.Analysis.TunnellingHilbert.lamHi_add_lamLo (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B + ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B =
    2 * ObeliskV6.Analysis.Information.HilbertDisk.lor A B / B.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.lamHi_add_lamLo

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.cosh_half_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.cosh_half_hilbert

/--
info: ObeliskV6.Analysis.TunnellingHilbert.cosh_half_hilbert {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) :
  Real.cosh (ObeliskV6.Analysis.Information.HilbertDisk.hilbert A B / 2) =
    ObeliskV6.Analysis.Information.HilbertDisk.lor A B / √(A.det * B.det)
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.cosh_half_hilbert

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.dmax_eq_of_det_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.dmax_eq_of_det_eq

/--
info: ObeliskV6.Analysis.TunnellingHilbert.dmax_eq_of_det_eq {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) (hdet : A.det = B.det) :
  ObeliskV6.Analysis.Information.HilbertDisk.dmax A B = ObeliskV6.Analysis.Information.HilbertDisk.dmax B A ∧
    ObeliskV6.Analysis.Information.HilbertDisk.hilbert A B = 2 * ObeliskV6.Analysis.Information.HilbertDisk.dmax A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.dmax_eq_of_det_eq

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.lead_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.lead_interior

/--
info: ObeliskV6.Analysis.TunnellingHilbert.lead_interior {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) :
  { t := 1, x := -c, z := 0 }.Interior
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.lead_interior

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.pull_lead_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.pull_lead_interior

/--
info: ObeliskV6.Analysis.TunnellingHilbert.pull_lead_interior {c s p11 p12 p21 p22 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
  (hdet : p11 * p22 - p12 * p21 = 1) :
  (ObeliskV6.Analysis.TunnellingHolonomy.pull p11 p12 p21 p22 { t := 1, x := -c, z := 0 }).Interior
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.pull_lead_interior

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.lamHi_pull_lead_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.lamHi_pull_lead_eq

/--
info: ObeliskV6.Analysis.TunnellingHilbert.lamHi_pull_lead_eq {c s p11 p12 p21 p22 T : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
  (hs : s ≠ 0) (hdet : p11 * p22 - p12 * p21 = 1)
  (hT : T * (4 * s ^ 2 + ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
  ObeliskV6.Analysis.Information.HilbertDisk.lamHi
      (ObeliskV6.Analysis.TunnellingHolonomy.pull p11 p12 p21 p22 { t := 1, x := -c, z := 0 })
      { t := 1, x := -c, z := 0 } =
    (1 + √(1 - T)) / (1 - √(1 - T))
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.lamHi_pull_lead_eq

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.dmax_pull_lead_eq_logOdds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.dmax_pull_lead_eq_logOdds

/--
info: ObeliskV6.Analysis.TunnellingHilbert.dmax_pull_lead_eq_logOdds {c s p11 p12 p21 p22 T : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
  (hs : s ≠ 0) (hdet : p11 * p22 - p12 * p21 = 1)
  (hT : T * (4 * s ^ 2 + ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
  ObeliskV6.Analysis.Information.HilbertDisk.dmax
        (ObeliskV6.Analysis.TunnellingHolonomy.pull p11 p12 p21 p22 { t := 1, x := -c, z := 0 })
        { t := 1, x := -c, z := 0 } =
      ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds √(1 - T) ∧
    ObeliskV6.Analysis.Information.HilbertDisk.dmax { t := 1, x := -c, z := 0 }
        (ObeliskV6.Analysis.TunnellingHolonomy.pull p11 p12 p21 p22 { t := 1, x := -c, z := 0 }) =
      ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds √(1 - T)
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.dmax_pull_lead_eq_logOdds

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.hilbert_pull_lead_eq_two_logOdds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.hilbert_pull_lead_eq_two_logOdds

/--
info: ObeliskV6.Analysis.TunnellingHilbert.hilbert_pull_lead_eq_two_logOdds {c s p11 p12 p21 p22 T : ℝ}
  (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (hdet : p11 * p22 - p12 * p21 = 1)
  (hT : T * (4 * s ^ 2 + ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
  ObeliskV6.Analysis.Information.HilbertDisk.hilbert
      (ObeliskV6.Analysis.TunnellingHolonomy.pull p11 p12 p21 p22 { t := 1, x := -c, z := 0 })
      { t := 1, x := -c, z := 0 } =
    2 * ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds √(1 - T)
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.hilbert_pull_lead_eq_two_logOdds

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.inv_trans_cosh_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.inv_trans_cosh_hilbert

/--
info: ObeliskV6.Analysis.TunnellingHilbert.inv_trans_cosh_hilbert {c s p11 p12 p21 p22 T : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
  (hs : s ≠ 0) (hdet : p11 * p22 - p12 * p21 = 1)
  (hT : T * (4 * s ^ 2 + ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
  1 / T =
    (1 +
        Real.cosh
          (ObeliskV6.Analysis.Information.HilbertDisk.hilbert
              (ObeliskV6.Analysis.TunnellingHolonomy.pull p11 p12 p21 p22 { t := 1, x := -c, z := 0 })
              { t := 1, x := -c, z := 0 } /
            2)) /
      2
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.inv_trans_cosh_hilbert

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.refl_ratio_sinh_hilbert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.refl_ratio_sinh_hilbert

/--
info: ObeliskV6.Analysis.TunnellingHilbert.refl_ratio_sinh_hilbert {c s p11 p12 p21 p22 T : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
  (hs : s ≠ 0) (hdet : p11 * p22 - p12 * p21 = 1)
  (hT : T * (4 * s ^ 2 + ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
  (1 - T) / T =
    Real.sinh
        (ObeliskV6.Analysis.Information.HilbertDisk.hilbert
            (ObeliskV6.Analysis.TunnellingHolonomy.pull p11 p12 p21 p22 { t := 1, x := -c, z := 0 })
            { t := 1, x := -c, z := 0 } /
          4) ^
      2
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.refl_ratio_sinh_hilbert

/--
info: def ObeliskV6.Analysis.TunnellingHilbert.pullBarrier : ℝ → ℝ → ℕ → ObeliskV6.Analysis.Information.HilbertDisk.F :=
fun (c V : ℝ) (N : ℕ) =>
  have x := (2 * c - V) / 2;
  ObeliskV6.Analysis.TunnellingHolonomy.pull (ObeliskV6.Analysis.Tunnelling.cheb x (N + 1))
    (-ObeliskV6.Analysis.Tunnelling.cheb x N) (ObeliskV6.Analysis.Tunnelling.cheb x N)
    (-ObeliskV6.Analysis.Tunnelling.cheb x (N - 1)) { t := 1, x := -c, z := 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.TunnellingHilbert.pullBarrier

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.pullBarrier_dmax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.pullBarrier_dmax

/--
info: ObeliskV6.Analysis.TunnellingHilbert.pullBarrier_dmax {c s V : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (n : ℕ) :
  ObeliskV6.Analysis.Information.HilbertDisk.dmax (ObeliskV6.Analysis.TunnellingHilbert.pullBarrier c V (n + 1))
      { t := 1, x := -c, z := 0 } =
    ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds
      √(1 - ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb ((2 * c - V) / 2) (n + 1)))
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.pullBarrier_dmax

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.pullBarrier_hilbert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.pullBarrier_hilbert

/--
info: ObeliskV6.Analysis.TunnellingHilbert.pullBarrier_hilbert {c s V : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (n : ℕ) :
  ObeliskV6.Analysis.Information.HilbertDisk.hilbert (ObeliskV6.Analysis.TunnellingHilbert.pullBarrier c V (n + 1))
      { t := 1, x := -c, z := 0 } =
    2 *
      ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds
        √(1 - ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb ((2 * c - V) / 2) (n + 1)))
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.pullBarrier_hilbert

/--
info: 'ObeliskV6.Analysis.TunnellingHilbert.gap_hilbert_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHilbert.gap_hilbert_rate

/--
info: ObeliskV6.Analysis.TunnellingHilbert.gap_hilbert_rate {c s V κ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (hV : V ≠ 0)
  (hκ : 0 < κ) (hx : (2 * c - V) / 2 = Real.cosh κ ∨ (2 * c - V) / 2 = -Real.cosh κ) :
  Filter.Tendsto
      (fun (N : ℕ) =>
        ObeliskV6.Analysis.Information.HilbertDisk.dmax (ObeliskV6.Analysis.TunnellingHilbert.pullBarrier c V N)
            { t := 1, x := -c, z := 0 } /
          (↑N : ℝ))
      Filter.atTop (nhds (2 * κ)) ∧
    Filter.Tendsto
      (fun (N : ℕ) =>
        ObeliskV6.Analysis.Information.HilbertDisk.hilbert (ObeliskV6.Analysis.TunnellingHilbert.pullBarrier c V N)
            { t := 1, x := -c, z := 0 } /
          (2 * (↑N : ℝ)))
      Filter.atTop (nhds (2 * κ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHilbert.gap_hilbert_rate
