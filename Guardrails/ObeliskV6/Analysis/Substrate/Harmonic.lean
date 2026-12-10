import ObeliskV6.Analysis.Substrate.Harmonic

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.Harmonic`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.Harmonic — `ObeliskV6/Analysis/Substrate/Harmonic.lean` -/

/--
info: 'Obelisk.Substrate.Harmonic.harmonic_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.harmonic_forced

/--
info: Obelisk.Substrate.Harmonic.harmonic_forced (k c : ℝ) (h1 : k * 1 = c) (hc : k * c = 1) (hne : c ≠ 1) : c = -1
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.harmonic_forced

/--
info: 'Obelisk.Substrate.Harmonic.lift_fixing_pair_is_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.lift_fixing_pair_is_Z

/--
info: Obelisk.Substrate.Harmonic.lift_fixing_pair_is_Z (M : Matrix (Fin 2) (Fin 2) ℝ) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0)
  (μ : ℝ) (hswap : M.mulVec ![1, 1] = μ • ![1, -1]) : M = M 0 0 • Obelisk.Substrate.axisOp 1 0
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.lift_fixing_pair_is_Z

/--
info: 'Obelisk.Substrate.Harmonic.lift_fixing_other_pair_is_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.lift_fixing_other_pair_is_X

/--
info: Obelisk.Substrate.Harmonic.lift_fixing_other_pair_is_X (M : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ)
  (hp : M.mulVec ![1, 1] = α • ![1, 1]) (hm : M.mulVec ![1, -1] = β • ![1, -1]) (μ : ℝ)
  (hswap : M.mulVec ![1, 0] = μ • ![0, 1]) : M = M 0 1 • Obelisk.Substrate.axisOp 0 1
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.lift_fixing_other_pair_is_X

/--
info: 'Obelisk.Substrate.Harmonic.lifts_anticommute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.lifts_anticommute

/--
info: Obelisk.Substrate.Harmonic.lifts_anticommute (a b : ℝ) :
  a • Obelisk.Substrate.axisOp 1 0 * b • Obelisk.Substrate.axisOp 0 1 =
    -(b • Obelisk.Substrate.axisOp 0 1 * a • Obelisk.Substrate.axisOp 1 0)
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.lifts_anticommute

/--
info: 'Obelisk.Substrate.Harmonic.XZ_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.XZ_sq

/--
info: Obelisk.Substrate.Harmonic.XZ_sq :
  Obelisk.Substrate.axisOp 0 1 * Obelisk.Substrate.axisOp 1 0 *
      (Obelisk.Substrate.axisOp 0 1 * Obelisk.Substrate.axisOp 1 0) =
    -1
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.XZ_sq

/--
info: 'Obelisk.Substrate.Harmonic.invariant_form_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.invariant_form_scalar

/--
info: Obelisk.Substrate.Harmonic.invariant_form_scalar (G : Matrix (Fin 2) (Fin 2) ℝ) (hs : G.transpose = G)
  (hX : (Obelisk.Substrate.axisOp 0 1).transpose * G * Obelisk.Substrate.axisOp 0 1 = G)
  (hZ : (Obelisk.Substrate.axisOp 1 0).transpose * G * Obelisk.Substrate.axisOp 1 0 = G) : G = G 0 0 • 1
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.invariant_form_scalar

/--
info: 'Obelisk.Substrate.Harmonic.swap_other_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.swap_other_pair_iff

/--
info: Obelisk.Substrate.Harmonic.swap_other_pair_iff (u v : ℝ) :
  Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.axisOp u v * Obelisk.Substrate.axisOp 1 0 =
      -Obelisk.Substrate.axisOp u v ↔
    u = 0
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.swap_other_pair_iff

/--
info: 'Obelisk.Substrate.Harmonic.ising_selects_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.ising_selects_harmonic

/--
info: Obelisk.Substrate.Harmonic.ising_selects_harmonic (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
  Obelisk.Substrate.axisOp 1 0 *
          (Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf d s) *
        Obelisk.Substrate.axisOp 1 0 =
      -(Obelisk.Substrate.recouplingOf d s * Obelisk.Substrate.axisOp 1 0 * Obelisk.Substrate.recouplingOf d s) ↔
    d ^ 2 = 2
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.ising_selects_harmonic

/--
info: def Obelisk.Substrate.Harmonic.portForm : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (t z x u v : ℝ) => (t + z) * u ^ 2 + 2 * x * u * v + (t - z) * v ^ 2
-/
#guard_msgs in
#print Obelisk.Substrate.Harmonic.portForm

/--
info: 'Obelisk.Substrate.Harmonic.portForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.portForm_eq

/--
info: Obelisk.Substrate.Harmonic.portForm_eq (t z x u v : ℝ) :
  Obelisk.Substrate.Harmonic.portForm t z x u v = ![u, v] ⬝ᵥ (Obelisk.Substrate.pairingOp (t, z, x)).mulVec ![u, v]
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.portForm_eq

/--
info: 'Obelisk.Substrate.Harmonic.port_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.port_disc

/--
info: Obelisk.Substrate.Harmonic.port_disc (t z x : ℝ) :
  (2 * x) ^ 2 - 4 * (t + z) * (t - z) = -4 * (Obelisk.Substrate.pairingOp (t, z, x)).det
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.port_disc

/--
info: 'Obelisk.Substrate.Harmonic.interior_no_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.interior_no_port

/--
info: Obelisk.Substrate.Harmonic.interior_no_port (t z x : ℝ) (h : 0 < (Obelisk.Substrate.pairingOp (t, z, x)).det) (u v : ℝ)
  (hw : Obelisk.Substrate.Harmonic.portForm t z x u v = 0) : u = 0 ∧ v = 0
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.interior_no_port

/--
info: 'Obelisk.Substrate.Harmonic.exterior_two_ports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.exterior_two_ports

/--
info: Obelisk.Substrate.Harmonic.exterior_two_ports (t z x : ℝ) (h : (Obelisk.Substrate.pairingOp (t, z, x)).det < 0) :
  ∃ (p : ℝ × ℝ) (q : ℝ × ℝ),
    Obelisk.Substrate.Harmonic.portForm t z x p.1 p.2 = 0 ∧
      Obelisk.Substrate.Harmonic.portForm t z x q.1 q.2 = 0 ∧ p.1 * q.2 - p.2 * q.1 ≠ 0
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.exterior_two_ports

/--
info: 'Obelisk.Substrate.Harmonic.boundary_one_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.boundary_one_port

/--
info: Obelisk.Substrate.Harmonic.boundary_one_port (t z x : ℝ) (h : (Obelisk.Substrate.pairingOp (t, z, x)).det = 0)
  (hQ : (t, z, x) ≠ (0, 0, 0)) :
  ∃ (w : ℝ × ℝ), w ≠ (0, 0) ∧ ∀ (u v : ℝ), Obelisk.Substrate.Harmonic.portForm t z x u v = 0 ↔ u * w.2 - v * w.1 = 0
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.boundary_one_port

/--
info: 'Obelisk.Substrate.Harmonic.apex_every_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.apex_every_port

/--
info: Obelisk.Substrate.Harmonic.apex_every_port (u v : ℝ) : Obelisk.Substrate.Harmonic.portForm 0 0 0 u v = 0
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.apex_every_port

/--
info: def Obelisk.Substrate.Harmonic.tR : ℝ → ℝ → ℝ :=
fun (x z : ℝ) => x ^ 2 + z ^ 2
-/
#guard_msgs in
#print Obelisk.Substrate.Harmonic.tR

/--
info: def Obelisk.Substrate.Harmonic.tS : ℝ → ℝ → ℝ → ℝ :=
fun (x z t : ℝ) => √(Obelisk.Substrate.Harmonic.tR x z - t ^ 2)
-/
#guard_msgs in
#print Obelisk.Substrate.Harmonic.tS

/--
info: def Obelisk.Substrate.Harmonic.probe : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ :=
fun (x z t σ : ℝ) =>
  ((t * x - σ * Obelisk.Substrate.Harmonic.tS x z t * z) / Obelisk.Substrate.Harmonic.tR x z,
    (t * z + σ * Obelisk.Substrate.Harmonic.tS x z t * x) / Obelisk.Substrate.Harmonic.tR x z)
-/
#guard_msgs in
#print Obelisk.Substrate.Harmonic.probe

/--
info: 'Obelisk.Substrate.Harmonic.tangent_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.tangent_unit

/--
info: Obelisk.Substrate.Harmonic.tangent_unit {x z t : ℝ} (hR : t ^ 2 < Obelisk.Substrate.Harmonic.tR x z) (σ : ℝ)
  (hσ : σ ^ 2 = 1) :
  (Obelisk.Substrate.Harmonic.probe x z t σ).1 ^ 2 + (Obelisk.Substrate.Harmonic.probe x z t σ).2 ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.tangent_unit

/--
info: 'Obelisk.Substrate.Harmonic.tangent_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.tangent_level

/--
info: Obelisk.Substrate.Harmonic.tangent_level {x z t : ℝ} (hR : t ^ 2 < Obelisk.Substrate.Harmonic.tR x z) (σ : ℝ) :
  (Obelisk.Substrate.Harmonic.probe x z t σ).1 * x + (Obelisk.Substrate.Harmonic.probe x z t σ).2 * z = t
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.tangent_level

/--
info: 'Obelisk.Substrate.Harmonic.tangent_on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.tangent_on_boundary

/--
info: Obelisk.Substrate.Harmonic.tangent_on_boundary {x z t : ℝ} (hR : t ^ 2 < Obelisk.Substrate.Harmonic.tR x z) (σ : ℝ)
  (hσ : σ ^ 2 = 1) :
  (t * (Obelisk.Substrate.Harmonic.probe x z t σ).1) ^ 2 + (t * (Obelisk.Substrate.Harmonic.probe x z t σ).2) ^ 2 =
    t ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.tangent_on_boundary

/--
info: 'Obelisk.Substrate.Harmonic.tangent_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.tangent_orthogonal

/--
info: Obelisk.Substrate.Harmonic.tangent_orthogonal {x z t : ℝ} (hR : t ^ 2 < Obelisk.Substrate.Harmonic.tR x z) (σ : ℝ)
  (hσ : σ ^ 2 = 1) :
  (x - t * (Obelisk.Substrate.Harmonic.probe x z t σ).1) * (t * (Obelisk.Substrate.Harmonic.probe x z t σ).1) +
      (z - t * (Obelisk.Substrate.Harmonic.probe x z t σ).2) * (t * (Obelisk.Substrate.Harmonic.probe x z t σ).2) =
    0
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.tangent_orthogonal

/--
info: 'Obelisk.Substrate.Harmonic.tangent_gap_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Harmonic.tangent_gap_sq

/--
info: Obelisk.Substrate.Harmonic.tangent_gap_sq {x z t : ℝ} (hR : t ^ 2 < Obelisk.Substrate.Harmonic.tR x z) :
  (t * (Obelisk.Substrate.Harmonic.probe x z t 1).1 - t * (Obelisk.Substrate.Harmonic.probe x z t (-1)).1) ^ 2 +
      (t * (Obelisk.Substrate.Harmonic.probe x z t 1).2 - t * (Obelisk.Substrate.Harmonic.probe x z t (-1)).2) ^ 2 =
    4 * t ^ 2 * (Obelisk.Substrate.Harmonic.tR x z - t ^ 2) / Obelisk.Substrate.Harmonic.tR x z
-/
#guard_msgs in
#check Obelisk.Substrate.Harmonic.tangent_gap_sq
