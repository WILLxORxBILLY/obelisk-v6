import ObeliskV6.Analysis.Information.ScaleAndArea

/-! # Guard entries for `ObeliskV6.Analysis.Information.ScaleAndArea`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.ScaleAndArea — `ObeliskV6/Analysis/Information/ScaleAndArea.lean` -/

/--
info: def ObeliskV6.Analysis.Information.ScaleAndArea.scale : ℝ →
  ObeliskV6.Analysis.Information.HilbertDisk.F → ObeliskV6.Analysis.Information.HilbertDisk.F :=
fun (c : ℝ) (A : ObeliskV6.Analysis.Information.HilbertDisk.F) => { t := c * A.t, x := c * A.x, z := c * A.z }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.ScaleAndArea.scale

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.scale_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.scale_interior

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.scale_interior {c : ℝ} (hc : 0 < c)
  {A : ObeliskV6.Analysis.Information.HilbertDisk.F} (hA : A.Interior) :
  (ObeliskV6.Analysis.Information.ScaleAndArea.scale c A).Interior
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.scale_interior

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.lor_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.lor_scale

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.lor_scale (c : ℝ) (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  ObeliskV6.Analysis.Information.HilbertDisk.lor (ObeliskV6.Analysis.Information.ScaleAndArea.scale c A) B =
    c * ObeliskV6.Analysis.Information.HilbertDisk.lor A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.lor_scale

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.det_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.det_scale

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.det_scale (c : ℝ) (A : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  (ObeliskV6.Analysis.Information.ScaleAndArea.scale c A).det = c ^ 2 * A.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.det_scale

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.disc_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.disc_scale

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.disc_scale (c : ℝ) (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  ObeliskV6.Analysis.Information.HilbertDisk.disc (ObeliskV6.Analysis.Information.ScaleAndArea.scale c A) B =
    c ^ 2 * ObeliskV6.Analysis.Information.HilbertDisk.disc A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.disc_scale

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.sqrt_disc_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.sqrt_disc_scale

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.sqrt_disc_scale {c : ℝ} (hc : 0 < c)
  (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  √(ObeliskV6.Analysis.Information.HilbertDisk.disc (ObeliskV6.Analysis.Information.ScaleAndArea.scale c A) B) =
    c * √(ObeliskV6.Analysis.Information.HilbertDisk.disc A B)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.sqrt_disc_scale

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.lam_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.lam_scale

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.lam_scale {c : ℝ} (hc : 0 < c)
  (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  ObeliskV6.Analysis.Information.HilbertDisk.lamHi (ObeliskV6.Analysis.Information.ScaleAndArea.scale c A) B =
      c * ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B ∧
    ObeliskV6.Analysis.Information.HilbertDisk.lamLo (ObeliskV6.Analysis.Information.ScaleAndArea.scale c A) B =
      c * ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.lam_scale

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.hilbert_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.hilbert_scale

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.hilbert_scale {c : ℝ} (hc : 0 < c)
  {A B : ObeliskV6.Analysis.Information.HilbertDisk.F} (hA : A.Interior) (hB : B.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.hilbert (ObeliskV6.Analysis.Information.ScaleAndArea.scale c A) B =
    ObeliskV6.Analysis.Information.HilbertDisk.hilbert A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.hilbert_scale

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.hilbert_scale_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.hilbert_scale_right

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.hilbert_scale_right {c : ℝ} (hc : 0 < c)
  {A B : ObeliskV6.Analysis.Information.HilbertDisk.F} (hA : A.Interior) (hB : B.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.hilbert A (ObeliskV6.Analysis.Information.ScaleAndArea.scale c B) =
    ObeliskV6.Analysis.Information.HilbertDisk.hilbert A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.hilbert_scale_right

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.dmax_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.dmax_scale

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.dmax_scale {c : ℝ} (hc : 0 < c)
  {A B : ObeliskV6.Analysis.Information.HilbertDisk.F} (hA : A.Interior) (hB : B.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.dmax (ObeliskV6.Analysis.Information.ScaleAndArea.scale c A) B =
    Real.log c + ObeliskV6.Analysis.Information.HilbertDisk.dmax A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.dmax_scale

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.hmax_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.hmax_scale

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.hmax_scale {c : ℝ} (hc : 0 < c)
  (A B : ObeliskV6.Analysis.Information.HilbertDisk.F) :
  ObeliskV6.Analysis.Information.HilbertDisk.lamLo (ObeliskV6.Analysis.Information.ScaleAndArea.scale c A) B =
    c * ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.hmax_scale

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.trace_fixes_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.trace_fixes_scale

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.trace_fixes_scale {c : ℝ} (A : ObeliskV6.Analysis.Information.HilbertDisk.F)
  (hA : A.t = 1 / 2) (hcA : (ObeliskV6.Analysis.Information.ScaleAndArea.scale c A).t = 1 / 2) : c = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.trace_fixes_scale

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.purity_half_entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.purity_half_entropy

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.purity_half_entropy {r : ℝ} (hr : (1 + r ^ 2) / 2 = 1 / 2) :
  ObeliskV6.Analysis.Information.FormEntropy.shannon r = Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.purity_half_entropy

/--
info: 'ObeliskV6.Analysis.Information.ScaleAndArea.purity_one_entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ScaleAndArea.purity_one_entropy

/--
info: ObeliskV6.Analysis.Information.ScaleAndArea.purity_one_entropy {r : ℝ} (h0 : 0 ≤ r) (hr : (1 + r ^ 2) / 2 = 1) :
  ObeliskV6.Analysis.Information.FormEntropy.shannon r = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ScaleAndArea.purity_one_entropy
