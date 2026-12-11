import ObeliskV6.Bridges.ChartForced

/-! # Guard entries for `ObeliskV6.Bridges.ChartForced`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ChartForced — `core/ObeliskV6/Bridges/ChartForced.lean` -/

/--
info: def ObeliskV6.Bridges.ChartForced.Respects : (Rat → Rat → Rat × Rat) → Prop :=
fun (Φ : Rat → Rat → Rat × Rat) =>
  ∀ (r d : Rat), 0 ≤ r → 0 < d → (r < d ↔ (Φ r d).snd < (Φ r d).fst) ∧ (r = d ↔ (Φ r d).snd = (Φ r d).fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ChartForced.Respects

/--
info: def ObeliskV6.Bridges.ChartForced.Rescales : (Rat → Rat → Rat × Rat) → Prop :=
fun (Φ : Rat → Rat → Rat × Rat) => ∀ (l r d : Rat), 0 < l → Φ (l * r) (l * d) = (l * (Φ r d).fst, l * (Φ r d).snd)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ChartForced.Rescales

/--
info: def ObeliskV6.Bridges.ChartForced.Swaps : (Rat → Rat → Rat × Rat) → Prop :=
fun (Φ : Rat → Rat → Rat × Rat) => ∀ (r d : Rat), Φ d r = ((Φ r d).snd, (Φ r d).fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ChartForced.Swaps

/--
info: def ObeliskV6.Bridges.ChartForced.AxisOmega : (Rat → Rat → Rat × Rat) → Prop :=
fun (Φ : Rat → Rat → Rat × Rat) => ∀ (d : Rat), (Φ 0 d).snd = 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.ChartForced.AxisOmega

/--
info: def ObeliskV6.Bridges.ChartForced.Linear : (Rat → Rat → Rat × Rat) → Prop :=
fun (Φ : Rat → Rat → Rat × Rat) =>
  ∃ (a : Rat), ∃ (b : Rat), ∃ (c : Rat), ∃ (e : Rat), ∀ (r d : Rat), Φ r d = (a * r + b * d, c * r + e * d)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ChartForced.Linear

/--
info: def ObeliskV6.Bridges.ChartForced.Chart : Rat → Rat → Rat → Rat × Rat :=
fun (k r d : Rat) => (k * d, k * r)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ChartForced.Chart

/--
info: 'ObeliskV6.Bridges.ChartForced.chart_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChartForced.chart_forced

/--
info: ObeliskV6.Bridges.ChartForced.chart_forced (Φ : Rat → Rat → Rat × Rat) (hL : ObeliskV6.Bridges.ChartForced.Linear Φ)
  (hR : ObeliskV6.Bridges.ChartForced.Respects Φ) (hS : ObeliskV6.Bridges.ChartForced.Swaps Φ)
  (hA : ObeliskV6.Bridges.ChartForced.AxisOmega Φ) :
  ∃ (k : Rat), 0 < k ∧ ∀ (r d : Rat), Φ r d = ObeliskV6.Bridges.ChartForced.Chart k r d
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChartForced.chart_forced

/--
info: 'ObeliskV6.Bridges.ChartForced.chart_works' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChartForced.chart_works

/--
info: ObeliskV6.Bridges.ChartForced.chart_works (k : Rat) (hk : 0 < k) :
  ObeliskV6.Bridges.ChartForced.Linear (ObeliskV6.Bridges.ChartForced.Chart k) ∧
    ObeliskV6.Bridges.ChartForced.Respects (ObeliskV6.Bridges.ChartForced.Chart k) ∧
      ObeliskV6.Bridges.ChartForced.Swaps (ObeliskV6.Bridges.ChartForced.Chart k) ∧
        ObeliskV6.Bridges.ChartForced.AxisOmega (ObeliskV6.Bridges.ChartForced.Chart k) ∧
          ObeliskV6.Bridges.ChartForced.Rescales (ObeliskV6.Bridges.ChartForced.Chart k)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChartForced.chart_works

/--
info: def ObeliskV6.Bridges.ChartForced.boosted : Rat → Rat → Rat × Rat :=
fun (r d : Rat) => (r / 2 + d, r + d / 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ChartForced.boosted

/--
info: 'ObeliskV6.Bridges.ChartForced.boost_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChartForced.boost_witness

/--
info: ObeliskV6.Bridges.ChartForced.boost_witness :
  ObeliskV6.Bridges.ChartForced.Linear ObeliskV6.Bridges.ChartForced.boosted ∧
    ObeliskV6.Bridges.ChartForced.Respects ObeliskV6.Bridges.ChartForced.boosted ∧
      ObeliskV6.Bridges.ChartForced.Swaps ObeliskV6.Bridges.ChartForced.boosted ∧
        ¬ObeliskV6.Bridges.ChartForced.AxisOmega ObeliskV6.Bridges.ChartForced.boosted
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChartForced.boost_witness

/--
info: def ObeliskV6.Bridges.ChartForced.curved : Rat → Rat → Rat × Rat :=
fun (r d : Rat) => (d * d / (r + d), r * r / (r + d))
-/
#guard_msgs in
#print ObeliskV6.Bridges.ChartForced.curved

/--
info: 'ObeliskV6.Bridges.ChartForced.sq_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChartForced.sq_lt

/--
info: ObeliskV6.Bridges.ChartForced.sq_lt (r d : Rat) (hr : 0 ≤ r) (hd : 0 < d) : r < d ↔ r * r < d * d
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChartForced.sq_lt

/--
info: 'ObeliskV6.Bridges.ChartForced.curved_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChartForced.curved_witness

/--
info: ObeliskV6.Bridges.ChartForced.curved_witness :
  ObeliskV6.Bridges.ChartForced.Rescales ObeliskV6.Bridges.ChartForced.curved ∧
    ObeliskV6.Bridges.ChartForced.Swaps ObeliskV6.Bridges.ChartForced.curved ∧
      ObeliskV6.Bridges.ChartForced.AxisOmega ObeliskV6.Bridges.ChartForced.curved ∧
        ObeliskV6.Bridges.ChartForced.Respects ObeliskV6.Bridges.ChartForced.curved ∧
          ObeliskV6.Bridges.ChartForced.curved 1 2 ≠ ObeliskV6.Bridges.ChartForced.Chart (2 / 3) 1 2 ∧
            ∀ (k : Rat),
              ObeliskV6.Bridges.ChartForced.curved 1 2 = ObeliskV6.Bridges.ChartForced.Chart k 1 2 →
                ObeliskV6.Bridges.ChartForced.curved 1 4 ≠ ObeliskV6.Bridges.ChartForced.Chart k 1 4
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChartForced.curved_witness

/--
info: def ObeliskV6.Bridges.ChartForced.ptReading : {Θ : Type} → (Rat → Rat → Rat × Rat) → Obelisk.Pt Rat Θ → Rat × Rat :=
fun {Θ : Type} (Φ : Rat → Rat → Rat × Rat) (p : Obelisk.Pt Rat Θ) => Φ p.r (1 - p.h)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ChartForced.ptReading

/--
info: def ObeliskV6.Bridges.ChartForced.ptChart : {Θ : Type} → Rat → Obelisk.Pt Rat Θ → Rat × Rat :=
fun {Θ : Type} (k : Rat) (p : Obelisk.Pt Rat Θ) => ObeliskV6.Bridges.ChartForced.Chart k p.r (1 - p.h)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ChartForced.ptChart

/--
info: 'ObeliskV6.Bridges.ChartForced.ptChart_pointA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChartForced.ptChart_pointA

/--
info: ObeliskV6.Bridges.ChartForced.ptChart_pointA {Θ : Type} (k : Rat) (θ : Θ) :
  ObeliskV6.Bridges.ChartForced.ptChart k (Obelisk.apex θ) = (0, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChartForced.ptChart_pointA

/--
info: 'ObeliskV6.Bridges.ChartForced.swaps_iff_ptSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChartForced.swaps_iff_ptSwap

/--
info: ObeliskV6.Bridges.ChartForced.swaps_iff_ptSwap (Φ : Rat → Rat → Rat × Rat) :
  ObeliskV6.Bridges.ChartForced.Swaps Φ ↔
    ∀ (p : Obelisk.Pt Rat Unit),
      ObeliskV6.Bridges.ChartForced.ptReading Φ (Obelisk.swap p) =
        ((ObeliskV6.Bridges.ChartForced.ptReading Φ p).snd, (ObeliskV6.Bridges.ChartForced.ptReading Φ p).fst)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChartForced.swaps_iff_ptSwap

/--
info: 'ObeliskV6.Bridges.ChartForced.ptChart_half_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChartForced.ptChart_half_remainder

/--
info: ObeliskV6.Bridges.ChartForced.ptChart_half_remainder {Θ : Type} (p : Obelisk.Pt Rat Θ) (x z : Rat)
  (hv : ObeliskV6.Bridges.FormBoundary.Reads p x z) :
  (ObeliskV6.Bridges.ChartForced.ptChart (1 / 2) p).fst = (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).t ∧
    (ObeliskV6.Bridges.ChartForced.ptChart (1 / 2) p).fst * (ObeliskV6.Bridges.ChartForced.ptChart (1 / 2) p).fst -
        (ObeliskV6.Bridges.ChartForced.ptChart (1 / 2) p).snd * (ObeliskV6.Bridges.ChartForced.ptChart (1 / 2) p).snd =
      (ObeliskV6.Bridges.FormBoundary.remainderAt p x z).det
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChartForced.ptChart_half_remainder

/--
info: 'ObeliskV6.Bridges.ChartForced.forced_reads_invariants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ChartForced.forced_reads_invariants

/--
info: ObeliskV6.Bridges.ChartForced.forced_reads_invariants {Θ : Type} (Φ : Rat → Rat → Rat × Rat)
  (hL : ObeliskV6.Bridges.ChartForced.Linear Φ) (hR : ObeliskV6.Bridges.ChartForced.Respects Φ)
  (hS : ObeliskV6.Bridges.ChartForced.Swaps Φ) (hA : ObeliskV6.Bridges.ChartForced.AxisOmega Φ) :
  ∃ (k : Rat),
    0 < k ∧
      (∀ (p : Obelisk.Pt Rat Θ),
          ObeliskV6.Bridges.ChartForced.ptReading Φ p = ObeliskV6.Bridges.ChartForced.ptChart k p) ∧
        ∀ (p : Obelisk.Pt Rat Θ),
          0 ≤ p.h →
            p.h < 1 →
              0 ≤ p.r →
                (Obelisk.InInterior p ↔
                    (ObeliskV6.Bridges.ChartForced.ptReading Φ p).snd <
                      (ObeliskV6.Bridges.ChartForced.ptReading Φ p).fst) ∧
                  (Obelisk.OnLateralInterface p ↔
                    (ObeliskV6.Bridges.ChartForced.ptReading Φ p).snd =
                      (ObeliskV6.Bridges.ChartForced.ptReading Φ p).fst)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ChartForced.forced_reads_invariants
