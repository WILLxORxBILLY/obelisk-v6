import ObeliskV6.Bridges.TransportScale

/-! # Guard entries for `ObeliskV6.Bridges.TransportScale`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.TransportScale — `core/ObeliskV6/Bridges/TransportScale.lean` -/

/--
info: def ObeliskV6.Bridges.TransportScale.transportMu : {α : Type} →
  [Lean.Grind.Field α] →
    α →
      Obelisk.ExteriorField.Port α →
        Obelisk.ExteriorField.Port α →
          Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (μ : α) (x s y v : Obelisk.ExteriorField.Port α) =>
  ObeliskV6.Bridges.PortTransport.addP
    (ObeliskV6.Bridges.PortTransport.smulP (Obelisk.ExteriorField.bracket v s / (μ * Obelisk.ExteriorField.bracket y s))
      y)
    (ObeliskV6.Bridges.PortTransport.smulP (μ * (Obelisk.ExteriorField.bracket x v / Obelisk.ExteriorField.bracket x s))
      s)
-/
#guard_msgs in
#print ObeliskV6.Bridges.TransportScale.transportMu

/--
info: 'ObeliskV6.Bridges.TransportScale.transportMu_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.transportMu_one

/--
info: ObeliskV6.Bridges.TransportScale.transportMu_one {α : Type} [Lean.Grind.Field α]
  (x s y v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.TransportScale.transportMu 1 x s y v = ObeliskV6.Bridges.PortTransport.transport x s y v
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.transportMu_one

/--
info: 'ObeliskV6.Bridges.TransportScale.transportMu_shared_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.transportMu_shared_line

/--
info: ObeliskV6.Bridges.TransportScale.transportMu_shared_line {α : Type} [Lean.Grind.Field α] (μ : α)
  (x s y : Obelisk.ExteriorField.Port α) (hx : Obelisk.ExteriorField.bracket x s ≠ 0) :
  ObeliskV6.Bridges.TransportScale.transportMu μ x s y s = ObeliskV6.Bridges.PortTransport.smulP μ s
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.transportMu_shared_line

/--
info: 'ObeliskV6.Bridges.TransportScale.transportMu_port_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.transportMu_port_line

/--
info: ObeliskV6.Bridges.TransportScale.transportMu_port_line {α : Type} [Lean.Grind.Field α] (μ : α)
  (x s y : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.TransportScale.transportMu μ x s y x =
    ObeliskV6.Bridges.PortTransport.smulP (Obelisk.ExteriorField.bracket x s / (μ * Obelisk.ExteriorField.bracket y s))
      y
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.transportMu_port_line

/--
info: 'ObeliskV6.Bridges.TransportScale.transportMu_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.transportMu_bracket

/--
info: ObeliskV6.Bridges.TransportScale.transportMu_bracket {α : Type} [Lean.Grind.Field α] (μ : α)
  (x s y : Obelisk.ExteriorField.Port α) (hμ : μ ≠ 0) (hx : Obelisk.ExteriorField.bracket x s ≠ 0)
  (hy : Obelisk.ExteriorField.bracket y s ≠ 0) (v w : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.TransportScale.transportMu μ x s y v)
      (ObeliskV6.Bridges.TransportScale.transportMu μ x s y w) =
    Obelisk.ExteriorField.bracket v w
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.transportMu_bracket

/--
info: 'ObeliskV6.Bridges.TransportScale.transportMu_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.transportMu_add

/--
info: ObeliskV6.Bridges.TransportScale.transportMu_add {α : Type} [Lean.Grind.Field α] (μ : α)
  (x s y v w : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.TransportScale.transportMu μ x s y (ObeliskV6.Bridges.PortTransport.addP v w) =
    ObeliskV6.Bridges.PortTransport.addP (ObeliskV6.Bridges.TransportScale.transportMu μ x s y v)
      (ObeliskV6.Bridges.TransportScale.transportMu μ x s y w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.transportMu_add

/--
info: 'ObeliskV6.Bridges.TransportScale.transportMu_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.transportMu_smul

/--
info: ObeliskV6.Bridges.TransportScale.transportMu_smul {α : Type} [Lean.Grind.Field α] (μ : α)
  (x s y : Obelisk.ExteriorField.Port α) (k : α) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.TransportScale.transportMu μ x s y (ObeliskV6.Bridges.PortTransport.smulP k v) =
    ObeliskV6.Bridges.PortTransport.smulP k (ObeliskV6.Bridges.TransportScale.transportMu μ x s y v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.transportMu_smul

/--
info: def ObeliskV6.Bridges.TransportScale.triangleHolMu : {α : Type} →
  [Lean.Grind.Field α] →
    α →
      α →
        α →
          Obelisk.ExteriorField.Port α →
            Obelisk.ExteriorField.Port α →
              Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (μ ν ρ : α) (a b c v : Obelisk.ExteriorField.Port α) =>
  ObeliskV6.Bridges.TransportScale.transportMu ρ c a b
    (ObeliskV6.Bridges.TransportScale.transportMu ν b c a (ObeliskV6.Bridges.TransportScale.transportMu μ a b c v))
-/
#guard_msgs in
#print ObeliskV6.Bridges.TransportScale.triangleHolMu

/--
info: 'ObeliskV6.Bridges.TransportScale.triangleHolMu_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.triangleHolMu_add

/--
info: ObeliskV6.Bridges.TransportScale.triangleHolMu_add {α : Type} [Lean.Grind.Field α] (μ ν ρ : α)
  (a b c v w : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.TransportScale.triangleHolMu μ ν ρ a b c (ObeliskV6.Bridges.PortTransport.addP v w) =
    ObeliskV6.Bridges.PortTransport.addP (ObeliskV6.Bridges.TransportScale.triangleHolMu μ ν ρ a b c v)
      (ObeliskV6.Bridges.TransportScale.triangleHolMu μ ν ρ a b c w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.triangleHolMu_add

/--
info: 'ObeliskV6.Bridges.TransportScale.triangleHolMu_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.triangleHolMu_smul

/--
info: ObeliskV6.Bridges.TransportScale.triangleHolMu_smul {α : Type} [Lean.Grind.Field α] (μ ν ρ : α)
  (a b c : Obelisk.ExteriorField.Port α) (k : α) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.TransportScale.triangleHolMu μ ν ρ a b c (ObeliskV6.Bridges.PortTransport.smulP k v) =
    ObeliskV6.Bridges.PortTransport.smulP k (ObeliskV6.Bridges.TransportScale.triangleHolMu μ ν ρ a b c v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.triangleHolMu_smul

/--
info: def ObeliskV6.Bridges.TransportScale.ka : {α : Type} →
  [Lean.Grind.Field α] →
    α → α → α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → α :=
fun {α : Type} [Lean.Grind.Field α] (μ ν ρ : α) (a b c : Obelisk.ExteriorField.Port α) =>
  Obelisk.ExteriorField.bracket a b / (μ * Obelisk.ExteriorField.bracket c b) * ν *
    (Obelisk.ExteriorField.bracket c a / (ρ * Obelisk.ExteriorField.bracket b a))
-/
#guard_msgs in
#print ObeliskV6.Bridges.TransportScale.ka

/--
info: def ObeliskV6.Bridges.TransportScale.kb : {α : Type} →
  [Lean.Grind.Field α] →
    α → α → α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → α :=
fun {α : Type} [Lean.Grind.Field α] (μ ν ρ : α) (a b c : Obelisk.ExteriorField.Port α) =>
  μ * (Obelisk.ExteriorField.bracket b c / (ν * Obelisk.ExteriorField.bracket a c)) * ρ
-/
#guard_msgs in
#print ObeliskV6.Bridges.TransportScale.kb

/--
info: 'ObeliskV6.Bridges.TransportScale.triangle_flips_mu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.triangle_flips_mu

/--
info: ObeliskV6.Bridges.TransportScale.triangle_flips_mu {α : Type} [Lean.Grind.Field α] (μ ν ρ : α)
  (a b c : Obelisk.ExteriorField.Port α) (hab : Obelisk.ExteriorField.bracket a b ≠ 0)
  (hbc : Obelisk.ExteriorField.bracket b c ≠ 0) (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  ObeliskV6.Bridges.TransportScale.triangleHolMu μ ν ρ a b c a =
      ObeliskV6.Bridges.PortTransport.smulP (ObeliskV6.Bridges.TransportScale.ka μ ν ρ a b c) b ∧
    ObeliskV6.Bridges.TransportScale.triangleHolMu μ ν ρ a b c b =
      ObeliskV6.Bridges.PortTransport.smulP (ObeliskV6.Bridges.TransportScale.kb μ ν ρ a b c) a
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.triangle_flips_mu

/--
info: 'ObeliskV6.Bridges.TransportScale.triangle_scales_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.triangle_scales_cancel

/--
info: ObeliskV6.Bridges.TransportScale.triangle_scales_cancel {α : Type} [Lean.Grind.Field α] (μ ν ρ : α)
  (a b c : Obelisk.ExteriorField.Port α) (hμ : μ ≠ 0) (hν : ν ≠ 0) (hρ : ρ ≠ 0)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  ObeliskV6.Bridges.TransportScale.ka μ ν ρ a b c * ObeliskV6.Bridges.TransportScale.kb μ ν ρ a b c = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.triangle_scales_cancel

/--
info: 'ObeliskV6.Bridges.TransportScale.basis_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.basis_decomp

/--
info: ObeliskV6.Bridges.TransportScale.basis_decomp {α : Type} [Lean.Grind.Field α] (a b v : Obelisk.ExteriorField.Port α)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) :
  v =
    ObeliskV6.Bridges.PortTransport.addP
      (ObeliskV6.Bridges.PortTransport.smulP (Obelisk.ExteriorField.bracket v b / Obelisk.ExteriorField.bracket a b) a)
      (ObeliskV6.Bridges.PortTransport.smulP (Obelisk.ExteriorField.bracket a v / Obelisk.ExteriorField.bracket a b) b)
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.basis_decomp

/--
info: 'ObeliskV6.Bridges.TransportScale.triangle_sq_mu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.triangle_sq_mu

/--
info: ObeliskV6.Bridges.TransportScale.triangle_sq_mu {α : Type} [Lean.Grind.Field α] (μ ν ρ : α)
  (a b c : Obelisk.ExteriorField.Port α) (hμ : μ ≠ 0) (hν : ν ≠ 0) (hρ : ρ ≠ 0)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) (v : Obelisk.ExteriorField.Port α) :
  ObeliskV6.Bridges.TransportScale.triangleHolMu μ ν ρ a b c
      (ObeliskV6.Bridges.TransportScale.triangleHolMu μ ν ρ a b c v) =
    ObeliskV6.Bridges.PortTransport.negP v
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.triangle_sq_mu

/--
info: def ObeliskV6.Bridges.TransportScale.squareHolMu : {α : Type} →
  [Lean.Grind.Field α] →
    α →
      α →
        α →
          α →
            Obelisk.ExteriorField.Port α →
              Obelisk.ExteriorField.Port α →
                Obelisk.ExteriorField.Port α →
                  Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.Field α] (μ ν ρ σ : α) (a b c d v : Obelisk.ExteriorField.Port α) =>
  ObeliskV6.Bridges.TransportScale.transportMu σ d a b
    (ObeliskV6.Bridges.TransportScale.transportMu ρ c d a
      (ObeliskV6.Bridges.TransportScale.transportMu ν b c d (ObeliskV6.Bridges.TransportScale.transportMu μ a b c v)))
-/
#guard_msgs in
#print ObeliskV6.Bridges.TransportScale.squareHolMu

/--
info: def ObeliskV6.Bridges.TransportScale.pA : Obelisk.ExteriorField.Port Rat :=
{ u := 1, v := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TransportScale.pA

/--
info: def ObeliskV6.Bridges.TransportScale.pB : Obelisk.ExteriorField.Port Rat :=
{ u := 0, v := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TransportScale.pB

/--
info: def ObeliskV6.Bridges.TransportScale.pC : Obelisk.ExteriorField.Port Rat :=
{ u := 1, v := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TransportScale.pC

/--
info: def ObeliskV6.Bridges.TransportScale.pD : Obelisk.ExteriorField.Port Rat :=
{ u := 1, v := -1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.TransportScale.pD

/--
info: 'ObeliskV6.Bridges.TransportScale.witness_brackets_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.witness_brackets_nonzero

/--
info: ObeliskV6.Bridges.TransportScale.witness_brackets_nonzero :
  Obelisk.ExteriorField.bracket ObeliskV6.Bridges.TransportScale.pA ObeliskV6.Bridges.TransportScale.pB = 1 ∧
    Obelisk.ExteriorField.bracket ObeliskV6.Bridges.TransportScale.pB ObeliskV6.Bridges.TransportScale.pC = -1 ∧
      Obelisk.ExteriorField.bracket ObeliskV6.Bridges.TransportScale.pC ObeliskV6.Bridges.TransportScale.pD = -2 ∧
        Obelisk.ExteriorField.bracket ObeliskV6.Bridges.TransportScale.pD ObeliskV6.Bridges.TransportScale.pA = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.witness_brackets_nonzero

/--
info: 'ObeliskV6.Bridges.TransportScale.square_scale_moves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.TransportScale.square_scale_moves

/--
info: ObeliskV6.Bridges.TransportScale.square_scale_moves :
  ObeliskV6.Bridges.PortTransport.trace2
        (ObeliskV6.Bridges.TransportScale.squareHolMu 1 1 1 1 ObeliskV6.Bridges.TransportScale.pA
          ObeliskV6.Bridges.TransportScale.pB ObeliskV6.Bridges.TransportScale.pC ObeliskV6.Bridges.TransportScale.pD) =
      5 / 2 ∧
    ObeliskV6.Bridges.PortTransport.trace2
          (ObeliskV6.Bridges.TransportScale.squareHolMu 2 1 1 1 ObeliskV6.Bridges.TransportScale.pA
            ObeliskV6.Bridges.TransportScale.pB ObeliskV6.Bridges.TransportScale.pC
            ObeliskV6.Bridges.TransportScale.pD) =
        2 ∧
      ObeliskV6.Bridges.PortTransport.trace2
          (ObeliskV6.Bridges.TransportScale.squareHolMu 1 1 1 1 ObeliskV6.Bridges.TransportScale.pA
            ObeliskV6.Bridges.TransportScale.pB ObeliskV6.Bridges.TransportScale.pC
            ObeliskV6.Bridges.TransportScale.pD) ≠
        ObeliskV6.Bridges.PortTransport.trace2
          (ObeliskV6.Bridges.TransportScale.squareHolMu 2 1 1 1 ObeliskV6.Bridges.TransportScale.pA
            ObeliskV6.Bridges.TransportScale.pB ObeliskV6.Bridges.TransportScale.pC ObeliskV6.Bridges.TransportScale.pD)
-/
#guard_msgs in
#check ObeliskV6.Bridges.TransportScale.square_scale_moves
