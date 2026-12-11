import ObeliskV6.Analysis.TunnellingHolonomy

/-! # Guard entries for `ObeliskV6.Analysis.TunnellingHolonomy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.TunnellingHolonomy — `ObeliskV6/Analysis/TunnellingHolonomy.lean` -/

/--
info: def ObeliskV6.Analysis.TunnellingHolonomy.excess : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (c s p11 p12 p21 p22 : ℝ) => (p11 - p22 + c * (p12 - p21)) ^ 2 + s ^ 2 * (p12 + p21) ^ 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.TunnellingHolonomy.excess

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.transmission_general' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.transmission_general

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.transmission_general {c s p11 p12 p21 p22 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
  (hdet : p11 * p22 - p12 * p21 = 1) {r τ : ℂ}
  (e1 :
    (↑p11 : ℂ) * ((↑c : ℂ) + (↑s : ℂ) * Complex.I + r * ((↑c : ℂ) - (↑s : ℂ) * Complex.I)) + (↑p12 : ℂ) * (1 + r) =
      τ * ((↑c : ℂ) + (↑s : ℂ) * Complex.I))
  (e2 :
    (↑p21 : ℂ) * ((↑c : ℂ) + (↑s : ℂ) * Complex.I + r * ((↑c : ℂ) - (↑s : ℂ) * Complex.I)) + (↑p22 : ℂ) * (1 + r) = τ) :
  (Complex.normSq : ℂ → ℝ) τ * (4 * s ^ 2 + ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22) =
    4 * s ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.transmission_general

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.excess_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.excess_nonneg

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.excess_nonneg (c s p11 p12 p21 p22 : ℝ) :
  0 ≤ ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.excess_nonneg

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.leadForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.leadForm_eq

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.leadForm_eq (c : ℝ) :
  ObeliskV6.Analysis.Tunnelling.stepForm (2 * c) (-1) 1 0 = { t := 1, x := -c, z := 0 }
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.leadForm_eq

/--
info: def ObeliskV6.Analysis.TunnellingHolonomy.pull : ℝ →
  ℝ → ℝ → ℝ → ObeliskV6.Analysis.Information.HilbertDisk.F → ObeliskV6.Analysis.Information.HilbertDisk.F :=
fun (p11 p12 p21 p22 : ℝ) (Q : ObeliskV6.Analysis.Information.HilbertDisk.F) =>
  have a := Q.t + Q.z;
  have b := Q.x;
  have d := Q.t - Q.z;
  have s11 := p11 * (a * p11 + b * p21) + p21 * (b * p11 + d * p21);
  have s12 := p11 * (a * p12 + b * p22) + p21 * (b * p12 + d * p22);
  have s22 := p12 * (a * p12 + b * p22) + p22 * (b * p12 + d * p22);
  { t := (s11 + s22) / 2, x := s12, z := (s11 - s22) / 2 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.TunnellingHolonomy.pull

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.lead_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.lead_pairing

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.lead_pairing {c s p11 p12 p21 p22 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
  (hdet : p11 * p22 - p12 * p21 = 1) :
  ObeliskV6.Analysis.Information.HilbertDisk.lor { t := 1, x := -c, z := 0 }
        (ObeliskV6.Analysis.TunnellingHolonomy.pull p11 p12 p21 p22 { t := 1, x := -c, z := 0 }) =
      s ^ 2 + ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22 / 2 ∧
    (ObeliskV6.Analysis.TunnellingHolonomy.pull p11 p12 p21 p22 { t := 1, x := -c, z := 0 }).det = s ^ 2 ∧
      { t := 1, x := -c, z := 0 }.det = s ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.lead_pairing

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.inv_trans_cosh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.inv_trans_cosh

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.inv_trans_cosh {c s p11 p12 p21 p22 T : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
  (hdet : p11 * p22 - p12 * p21 = 1)
  (hT : T * (4 * s ^ 2 + ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22) = 4 * s ^ 2) :
  1 / T =
    (1 +
        ObeliskV6.Analysis.Information.HilbertDisk.lor { t := 1, x := -c, z := 0 }
            (ObeliskV6.Analysis.TunnellingHolonomy.pull p11 p12 p21 p22 { t := 1, x := -c, z := 0 }) /
          s ^ 2) /
      2
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.inv_trans_cosh

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.resonance_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.resonance_iff

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.resonance_iff {c s p11 p12 p21 p22 : ℝ} (hs : s ≠ 0) :
  (ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22 = 0 ↔
      !![p11, p12; p21, p22] * !![2 * c, -1; 1, 0] = !![2 * c, -1; 1, 0] * !![p11, p12; p21, p22]) ∧
    (ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22 = 0 ↔
      ObeliskV6.Analysis.Tunnelling.stepForm p11 p12 p21 p22 = { t := p21 * 1, x := p21 * -c, z := p21 * 0 })
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.resonance_iff

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.resonance_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.resonance_interior

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.resonance_interior {c s p11 p12 p21 p22 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
  (hs : s ≠ 0) (h : ObeliskV6.Analysis.TunnellingHolonomy.excess c s p11 p12 p21 p22 = 0) :
  (ObeliskV6.Analysis.Tunnelling.stepForm p11 p12 p21 p22).det = p21 ^ 2 * s ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.resonance_interior

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.elliptic_not_resonant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.elliptic_not_resonant

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.elliptic_not_resonant (c s : ℝ) :
  ObeliskV6.Analysis.TunnellingHolonomy.excess c s 0 (-1) 1 0 = 4 * c ^ 2 ∧
    (ObeliskV6.Analysis.Tunnelling.stepForm 0 (-1) 1 0).det = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.elliptic_not_resonant

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.pow_cheb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.pow_cheb

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.pow_cheb {h11 h12 h21 h22 : ℝ} (hdet : h11 * h22 - h12 * h21 = 1) (n : ℕ) :
  !![h11, h12; h21, h22] ^ (n + 1) =
    !![ObeliskV6.Analysis.Tunnelling.cheb ((h11 + h22) / 2) (n + 1) * h11 -
          ObeliskV6.Analysis.Tunnelling.cheb ((h11 + h22) / 2) n,
        ObeliskV6.Analysis.Tunnelling.cheb ((h11 + h22) / 2) (n + 1) * h12;
      ObeliskV6.Analysis.Tunnelling.cheb ((h11 + h22) / 2) (n + 1) * h21,
        ObeliskV6.Analysis.Tunnelling.cheb ((h11 + h22) / 2) (n + 1) * h22 -
          ObeliskV6.Analysis.Tunnelling.cheb ((h11 + h22) / 2) n]
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.pow_cheb

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.excess_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.excess_affine

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.excess_affine (c s h11 h12 h21 h22 u w : ℝ) :
  ObeliskV6.Analysis.TunnellingHolonomy.excess c s (u * h11 - w) (u * h12) (u * h21) (u * h22 - w) =
    u ^ 2 * ObeliskV6.Analysis.TunnellingHolonomy.excess c s h11 h12 h21 h22
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.excess_affine

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.chain_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.chain_law

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.chain_law (c s h11 h12 h21 h22 : ℝ) (n : ℕ) :
  have x := (h11 + h22) / 2;
  ObeliskV6.Analysis.TunnellingHolonomy.excess c s
      (ObeliskV6.Analysis.Tunnelling.cheb x (n + 1) * h11 - ObeliskV6.Analysis.Tunnelling.cheb x n)
      (ObeliskV6.Analysis.Tunnelling.cheb x (n + 1) * h12) (ObeliskV6.Analysis.Tunnelling.cheb x (n + 1) * h21)
      (ObeliskV6.Analysis.Tunnelling.cheb x (n + 1) * h22 - ObeliskV6.Analysis.Tunnelling.cheb x n) =
    ObeliskV6.Analysis.Tunnelling.cheb x (n + 1) ^ 2 * ObeliskV6.Analysis.TunnellingHolonomy.excess c s h11 h12 h21 h22
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.chain_law

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.chain_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.chain_gap

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.chain_gap {c s h11 h12 h21 h22 κ : ℝ}
  (hx : (h11 + h22) / 2 = Real.cosh κ ∨ (h11 + h22) / 2 = -Real.cosh κ) (N : ℕ) :
  ObeliskV6.Analysis.Tunnelling.cheb ((h11 + h22) / 2) N ^ 2 *
        ObeliskV6.Analysis.TunnellingHolonomy.excess c s h11 h12 h21 h22 *
      Real.sinh κ ^ 2 =
    Real.sinh ((↑N : ℝ) * κ) ^ 2 * ObeliskV6.Analysis.TunnellingHolonomy.excess c s h11 h12 h21 h22
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.chain_gap

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.triangle_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.triangle_trace

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.triangle_trace (a b c : Obelisk.ExteriorField.Port ℝ)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  ObeliskV6.Bridges.PortTransport.trace2 (ObeliskV6.Bridges.PortTransport.triangleHol a b c) = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.triangle_trace

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.triangle_pair_transmits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.triangle_pair_transmits

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.triangle_pair_transmits (c s : ℝ) :
  ObeliskV6.Analysis.TunnellingHolonomy.excess c s (-1) 0 0 (-1) = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.triangle_pair_transmits

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.square_stratum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.square_stratum

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.square_stratum (a b c d : Obelisk.ExteriorField.Port ℝ)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hcd : Obelisk.ExteriorField.bracket c d ≠ 0) (hda : Obelisk.ExteriorField.bracket d a ≠ 0) :
  have x :=
    Obelisk.ExteriorField.bracket a b * Obelisk.ExteriorField.bracket c d /
      (Obelisk.ExteriorField.bracket a d * Obelisk.ExteriorField.bracket b c);
  ObeliskV6.Bridges.PortTransport.trace2 (ObeliskV6.Bridges.PortTransport.squareHol a b c d) = -(x + 1 / x) ∧
    1 - (ObeliskV6.Bridges.PortTransport.trace2 (ObeliskV6.Bridges.PortTransport.squareHol a b c d) / 2) ^ 2 =
      -(x - 1 / x) ^ 2 / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.square_stratum

/--
info: 'ObeliskV6.Analysis.TunnellingHolonomy.square_rapidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TunnellingHolonomy.square_rapidity

/--
info: ObeliskV6.Analysis.TunnellingHolonomy.square_rapidity {x : ℝ} (hx : 0 < x) : -(x + 1 / x) / 2 = -Real.cosh (Real.log x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.TunnellingHolonomy.square_rapidity
