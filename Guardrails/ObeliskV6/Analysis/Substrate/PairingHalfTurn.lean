import ObeliskV6.Analysis.Substrate.PairingHalfTurn

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.PairingHalfTurn`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.PairingHalfTurn — `ObeliskV6/Analysis/Substrate/PairingHalfTurn.lean` -/

/--
info: 'Obelisk.Substrate.pairRotation_ising_eq_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_eq_conj

/--
info: Obelisk.Substrate.pairRotation_ising_eq_conj (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairRotation 0 1 x =
    (2 * (Obelisk.Substrate.spin3Law.trace : Obelisk.Substrate.Spin3 → ℝ) x) • Obelisk.Substrate.spin3Law.e - x
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_eq_conj

/--
info: 'Obelisk.Substrate.mul_pairRotation_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.mul_pairRotation_ising

/--
info: Obelisk.Substrate.mul_pairRotation_ising (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.spin3Law.mul x (Obelisk.Substrate.pairRotation 0 1 x) =
    Obelisk.Substrate.spin3Law.norm x • Obelisk.Substrate.spin3Law.e
-/
#guard_msgs in
#check Obelisk.Substrate.mul_pairRotation_ising

/--
info: 'Obelisk.Substrate.pairRotation_ising_chanOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_chanOne

/--
info: Obelisk.Substrate.pairRotation_ising_chanOne :
  Obelisk.Substrate.pairRotation 0 1 Obelisk.Substrate.chanOne = Obelisk.Substrate.chanPsi
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_chanOne

/--
info: 'Obelisk.Substrate.pairRotation_ising_chanPsi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_chanPsi

/--
info: Obelisk.Substrate.pairRotation_ising_chanPsi :
  Obelisk.Substrate.pairRotation 0 1 Obelisk.Substrate.chanPsi = Obelisk.Substrate.chanOne
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_chanPsi

/--
info: 'Obelisk.Substrate.pairRotation_ising_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_one

/--
info: Obelisk.Substrate.pairRotation_ising_one :
  Obelisk.Substrate.pairRotation 0 1 (Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.one) =
    Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.one
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_one

/--
info: 'Obelisk.Substrate.pairRotation_ising_eta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_eta

/--
info: Obelisk.Substrate.pairRotation_ising_eta :
  Obelisk.Substrate.pairRotation 0 1 (Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.eta) =
    -Obelisk.Substrate.isingElt ObeliskV6.Fusion.Ising.L.eta
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_eta

/--
info: 'Obelisk.Substrate.pairRotation_ising_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_fixed_iff

/--
info: Obelisk.Substrate.pairRotation_ising_fixed_iff (x : Obelisk.Substrate.Spin3) :
  Obelisk.Substrate.pairRotation 0 1 x = x ↔ x.2.1 = 0 ∧ x.2.2 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_fixed_iff

/--
info: 'Obelisk.Substrate.pairRotation_ising_meridian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_meridian

/--
info: Obelisk.Substrate.pairRotation_ising_meridian {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (θ : Θ) (x y : ℝ) :
  Obelisk.Substrate.pairRotation 0 1 (x • Obelisk.Substrate.spin3Law.e + y • μ.dir θ) =
    x • Obelisk.Substrate.spin3Law.e + -y • μ.dir θ
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_meridian

/--
info: 'Obelisk.Substrate.pairRotation_ising_relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_relabel

/--
info: Obelisk.Substrate.pairRotation_ising_relabel {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (g : Θ → Θ)
  (hg : ∀ (θ : Θ), μ.dir (g θ) = -μ.dir θ) (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.pairRotation 0 1 (Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law μ p) =
    Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law μ (Obelisk.relabel g p)
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_relabel

/--
info: 'Obelisk.Substrate.pairRotation_ising_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_circle

/--
info: Obelisk.Substrate.pairRotation_ising_circle (p : Obelisk.Pt ℝ ℝ) :
  Obelisk.Substrate.pairRotation 0 1
      (Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law Obelisk.Substrate.spin3CircleDir p) =
    Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law Obelisk.Substrate.spin3CircleDir
      (Obelisk.relabel (fun (θ : ℝ) => θ + Real.pi) p)
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_circle

/--
info: 'Obelisk.Substrate.pairRotation_ising_fixed_meridianField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.pairRotation_ising_fixed_meridianField

/--
info: Obelisk.Substrate.pairRotation_ising_fixed_meridianField {Θ : Type}
  (μ : Obelisk.Substrate.MeridianDirections Obelisk.Substrate.spin3Law Θ) (p : Obelisk.Pt ℝ Θ) :
  Obelisk.Substrate.pairRotation 0 1 (Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law μ p) =
      Obelisk.Substrate.meridianField Obelisk.Substrate.spin3Law μ p ↔
    p.r = 0
-/
#guard_msgs in
#check Obelisk.Substrate.pairRotation_ising_fixed_meridianField
