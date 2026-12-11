import ObeliskV6.Analysis.Information.StabiliserTemperatureSplit

/-! # Guard entries for `ObeliskV6.Analysis.Information.StabiliserTemperatureSplit`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.StabiliserTemperatureSplit — `ObeliskV6/Analysis/Information/StabiliserTemperatureSplit.lean` -/

/--
info: def ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.blochDensity : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun (x z : ℝ) => !![(1 + x) / 2, z / 2; z / 2, (1 - x) / 2]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.blochDensity

/--
info: 'ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.qubit_purity_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.qubit_purity_eq

/--
info: ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.qubit_purity_eq {x z r : ℝ} (hr : r ^ 2 = x ^ 2 + z ^ 2) :
  (ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.blochDensity x z *
        ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.blochDensity x z).trace =
    (1 + r ^ 2) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.qubit_purity_eq

/--
info: 'ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.purity_one_iff_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.purity_one_iff_boundary

/--
info: ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.purity_one_iff_boundary {r : ℝ} (hr0 : 0 ≤ r) :
  (1 + r ^ 2) / 2 = 1 ↔ r = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.purity_one_iff_boundary

/--
info: 'ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.purity_half_iff_centre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.purity_half_iff_centre

/--
info: ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.purity_half_iff_centre {x z r : ℝ}
  (hr : r ^ 2 = x ^ 2 + z ^ 2) (hr0 : 0 ≤ r) : ((1 + r ^ 2) / 2 = 1 / 2 ↔ r = 0) ∧ (r = 0 → x = 0 ∧ z = 0)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.purity_half_iff_centre

/--
info: 'ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.two_cell_lagrangian_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.two_cell_lagrangian_counts

/--
info: ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.two_cell_lagrangian_counts :
  ObeliskV6.Bridges.ManyCells.lagrangians.length = 15 ∧
    (List.filter ObeliskV6.Bridges.ManyCells.isProduct ObeliskV6.Bridges.ManyCells.lagrangians).length = 9 ∧
      (List.filter (fun (L : List ℕ) => !ObeliskV6.Bridges.ManyCells.isProduct L)
              ObeliskV6.Bridges.ManyCells.lagrangians).length =
          6 ∧
        ∀ L ∈ ObeliskV6.Bridges.ManyCells.lagrangians,
          ∀ (e e' : Bool),
            ObeliskV6.Bridges.Information.AreaLaw.purity16 L e e' =
              if ObeliskV6.Bridges.ManyCells.isProduct L = true then 16 else 8
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.two_cell_lagrangian_counts

/--
info: 'ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.product_cell_on_boundary_no_beta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.product_cell_on_boundary_no_beta

/--
info: ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.product_cell_on_boundary_no_beta {Θ : Type} (θ : Θ) {x z : ℝ}
  (h1 : x ^ 2 + z ^ 2 = 1) :
  Obelisk.OnLateralInterface { r := 1, θ := θ, h := 0 } ∧
    (ObeliskV6.Analysis.Information.HilbertDisk.state x z).det = 0 ∧
      ∀ (l : ℝ),
        ¬∀ (u v : ℝ),
            ObeliskV6.Analysis.Information.HilbertDisk.omega.val u v ≤
              l * (ObeliskV6.Analysis.Information.HilbertDisk.state x z).val u v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.product_cell_on_boundary_no_beta

/--
info: 'ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.entangled_cell_at_centre_beta_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.entangled_cell_at_centre_beta_zero

/--
info: ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.entangled_cell_at_centre_beta_zero {Θ : Type} (θ : Θ) :
  Obelisk.InInterior { r := 0, θ := θ, h := 0 } ∧
    ObeliskV6.Analysis.Information.HilbertDisk.hilbert (ObeliskV6.Analysis.Information.HilbertDisk.state 0 0)
          ObeliskV6.Analysis.Information.HilbertDisk.omega =
        0 ∧
      ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.StabiliserTemperatureSplit.entangled_cell_at_centre_beta_zero
