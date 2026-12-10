import ObeliskV6.Analysis.Information.FiniteWedge

/-! # Guard entries for `ObeliskV6.Analysis.Information.FiniteWedge`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.FiniteWedge — `ObeliskV6/Analysis/Information/FiniteWedge.lean` -/

/--
info: def ObeliskV6.Analysis.Information.FiniteWedge.psi : ℝ → Fin 4 → ℝ :=
fun (p : ℝ) => ![√p, 0, 0, √(1 - p)]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FiniteWedge.psi

/--
info: def ObeliskV6.Analysis.Information.FiniteWedge.oppBoost : ℝ → Fin 4 → ℝ :=
fun (a : ℝ) => ![a * a⁻¹, a * a, a⁻¹ * a⁻¹, a⁻¹ * a]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FiniteWedge.oppBoost

/--
info: 'ObeliskV6.Analysis.Information.FiniteWedge.boost_fixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FiniteWedge.boost_fixes

/--
info: ObeliskV6.Analysis.Information.FiniteWedge.boost_fixes {a : ℝ} (ha : a ≠ 0) (p : ℝ) (i : Fin 4) :
  ObeliskV6.Analysis.Information.FiniteWedge.oppBoost a i * ObeliskV6.Analysis.Information.FiniteWedge.psi p i =
    ObeliskV6.Analysis.Information.FiniteWedge.psi p i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FiniteWedge.boost_fixes

/--
info: def ObeliskV6.Analysis.Information.FiniteWedge.swapIdx : Fin 4 → Fin 4 :=
![0, 2, 1, 3]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FiniteWedge.swapIdx

/--
info: 'ObeliskV6.Analysis.Information.FiniteWedge.swap_fixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FiniteWedge.swap_fixes

/--
info: ObeliskV6.Analysis.Information.FiniteWedge.swap_fixes (p : ℝ) (i : Fin 4) :
  ObeliskV6.Analysis.Information.FiniteWedge.psi p (ObeliskV6.Analysis.Information.FiniteWedge.swapIdx i) =
    ObeliskV6.Analysis.Information.FiniteWedge.psi p i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FiniteWedge.swap_fixes

/--
info: def ObeliskV6.Analysis.Information.FiniteWedge.exch : (Fin 4 → ℝ) → Fin 4 → ℝ :=
fun (v : Fin 4 → ℝ) => ![v 0 + v 1 + v 2 + v 3, v 0 - v 1 + v 2 - v 3, v 0 + v 1 - v 2 - v 3, v 0 - v 1 - v 2 + v 3]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FiniteWedge.exch

/--
info: 'ObeliskV6.Analysis.Information.FiniteWedge.exchange_iff_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FiniteWedge.exchange_iff_half

/--
info: ObeliskV6.Analysis.Information.FiniteWedge.exchange_iff_half {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
  (∃ (c : ℝ),
      ObeliskV6.Analysis.Information.FiniteWedge.exch (ObeliskV6.Analysis.Information.FiniteWedge.psi p) =
        c • ObeliskV6.Analysis.Information.FiniteWedge.psi p) ↔
    p = 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FiniteWedge.exchange_iff_half

/--
info: def ObeliskV6.Analysis.Information.FiniteWedge.reduced : (Fin 4 → ℝ) → Fin 2 → Fin 2 → ℝ :=
fun (v : Fin 4 → ℝ) =>
  ![![v 0 * v 0 + v 1 * v 1, v 0 * v 2 + v 1 * v 3], ![v 2 * v 0 + v 3 * v 1, v 2 * v 2 + v 3 * v 3]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FiniteWedge.reduced

/--
info: 'ObeliskV6.Analysis.Information.FiniteWedge.reduced_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FiniteWedge.reduced_eq

/--
info: ObeliskV6.Analysis.Information.FiniteWedge.reduced_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
  ObeliskV6.Analysis.Information.FiniteWedge.reduced (ObeliskV6.Analysis.Information.FiniteWedge.psi p) =
    ![![p, 0], ![0, 1 - p]]
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FiniteWedge.reduced_eq

/--
info: 'ObeliskV6.Analysis.Information.FiniteWedge.odds_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FiniteWedge.odds_eq

/--
info: ObeliskV6.Analysis.Information.FiniteWedge.odds_eq (p : ℝ) :
  ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (2 * p - 1) = Real.log (p / (1 - p))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FiniteWedge.odds_eq

/--
info: 'ObeliskV6.Analysis.Information.FiniteWedge.half_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FiniteWedge.half_flat

/--
info: ObeliskV6.Analysis.Information.FiniteWedge.half_flat :
  ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (2 * (1 / 2) - 1) = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FiniteWedge.half_flat

/--
info: 'ObeliskV6.Analysis.Information.FiniteWedge.reflection_is_imaginary_boost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FiniteWedge.reflection_is_imaginary_boost

/--
info: ObeliskV6.Analysis.Information.FiniteWedge.reflection_is_imaginary_boost (t z : ℂ) :
  (t + z) * Complex.exp ((↑Real.pi : ℂ) * Complex.I) = -(t + z) ∧
    (t - z) * Complex.exp (-((↑Real.pi : ℂ) * Complex.I)) = -(t - z)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FiniteWedge.reflection_is_imaginary_boost

/--
info: def ObeliskV6.Analysis.Information.FiniteWedge.pBW : ℝ :=
Real.exp (2 * Real.pi) / (1 + Real.exp (2 * Real.pi))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.FiniteWedge.pBW

/--
info: 'ObeliskV6.Analysis.Information.FiniteWedge.bw_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FiniteWedge.bw_iff

/--
info: ObeliskV6.Analysis.Information.FiniteWedge.bw_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
  ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds (2 * p - 1) = 2 * Real.pi ↔
    p = ObeliskV6.Analysis.Information.FiniteWedge.pBW
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FiniteWedge.bw_iff

/--
info: 'ObeliskV6.Analysis.Information.FiniteWedge.bw_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FiniteWedge.bw_strict

/--
info: ObeliskV6.Analysis.Information.FiniteWedge.bw_strict :
  1 / 2 < ObeliskV6.Analysis.Information.FiniteWedge.pBW ∧ ObeliskV6.Analysis.Information.FiniteWedge.pBW < 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FiniteWedge.bw_strict
