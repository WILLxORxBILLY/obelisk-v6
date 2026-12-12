import ObeliskV6.Analysis.Information.MemoryBisectorCone

/-! # Guard entries for `ObeliskV6.Analysis.Information.MemoryBisectorCone`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.MemoryBisectorCone — `ObeliskV6/Analysis/Information/MemoryBisectorCone.lean` -/

/--
info: def ObeliskV6.Analysis.Information.MemoryBisectorCone.defR : {k : ℕ} → (ZMod k → ℂ) → ZMod k → ZMod k → ℝ :=
fun {k : ℕ} (v : ZMod k → ℂ) (c i : ZMod k) => (Complex.normSq : ℂ → ℝ) (v (c + 1 - i)) - (Complex.normSq : ℂ → ℝ) (v i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryBisectorCone.defR

/--
info: def ObeliskV6.Analysis.Information.MemoryBisectorCone.defI : {k : ℕ} → (ZMod k → ℂ) → ZMod k → ℂ → ZMod k → ℝ :=
fun {k : ℕ} (v : ZMod k → ℂ) (c : ZMod k) (η : ℂ) (i : ZMod k) =>
  (η * (starRingEnd ℂ : ℂ → ℂ) (v (c + 1 - i)) * (starRingEnd ℂ : ℂ → ℂ) (v i)).im
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryBisectorCone.defI

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorCone.defR_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorCone.defR_rev

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorCone.defR_rev {k : ℕ} (v : ZMod k → ℂ) (c i : ZMod k) :
  ObeliskV6.Analysis.Information.MemoryBisectorCone.defR v c (c + 1 - i) =
    -ObeliskV6.Analysis.Information.MemoryBisectorCone.defR v c i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorCone.defR_rev

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorCone.defI_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorCone.defI_rev

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorCone.defI_rev {k : ℕ} (v : ZMod k → ℂ) (c : ZMod k) (η : ℂ) (i : ZMod k) :
  ObeliskV6.Analysis.Information.MemoryBisectorCone.defI v c η (c + 1 - i) =
    ObeliskV6.Analysis.Information.MemoryBisectorCone.defI v c η i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorCone.defI_rev

/--
info: def ObeliskV6.Analysis.Information.MemoryBisectorCone.ConeStep : {k : ℕ} → (ZMod k → ℂ) → ZMod k → ℂ → Prop :=
fun {k : ℕ} (v : ZMod k → ℂ) (c : ZMod k) (η : ℂ) =>
  ∀ (i : ZMod k),
    v (c + 1 - i) ≠ η * (starRingEnd ℂ : ℂ → ℂ) (v i) →
      (0 ≤ ObeliskV6.Analysis.Information.MemoryBisectorCone.defR v c i →
          0 ≤ ObeliskV6.Analysis.Information.MemoryBisectorCone.defI v c η i →
            0 < ObeliskV6.Analysis.Information.MemoryBisectorCone.defR v c (i + 1) ∧
              0 < ObeliskV6.Analysis.Information.MemoryBisectorCone.defI v c η (i + 1)) ∧
        (ObeliskV6.Analysis.Information.MemoryBisectorCone.defR v c i ≤ 0 →
          ObeliskV6.Analysis.Information.MemoryBisectorCone.defI v c η i ≤ 0 →
            ObeliskV6.Analysis.Information.MemoryBisectorCone.defR v c (i + 1) < 0 ∧
              ObeliskV6.Analysis.Information.MemoryBisectorCone.defI v c η (i + 1) < 0)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryBisectorCone.ConeStep

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorCone.reach' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorCone.reach

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorCone.reach {k : ℕ} [NeZero k] (j i : ZMod k) :
  ∃ (n : ℕ), i = j + ((↑n : ZMod k) + 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorCone.reach

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorCone.exists_mirror_of_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorCone.exists_mirror_of_cone

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorCone.exists_mirror_of_cone {k : ℕ} [NeZero k] {v : ZMod k → ℂ} {c : ZMod k}
  {η : ℂ} (h : ObeliskV6.Analysis.Information.MemoryBisectorCone.ConeStep v c η) :
  ∃ (j : ZMod k), v (c + 1 - j) = η * (starRingEnd ℂ : ℂ → ℂ) (v j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorCone.exists_mirror_of_cone

/--
info: def ObeliskV6.Analysis.Information.MemoryBisectorCone.OnEdges : {k : ℕ} → (ZMod k → ℂ) → ZMod k → ℝ → ℂ → Prop :=
fun {k : ℕ} (v : ZMod k → ℂ) (c : ZMod k) (a : ℝ) (ω : ℂ) =>
  ∀ (i : ZMod k),
    (∃ (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ (↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) (v (c - i)) = v i + (↑s : ℂ) * (v (i + 1) - v i)) ∧
      ∃ (t : ℝ),
        0 ≤ t ∧ t ≤ 1 ∧ (↑a : ℂ) * ω * (starRingEnd ℂ : ℂ → ℂ) (v (c + 1 - i)) = v i + (↑t : ℂ) * (v (i + 1) - v i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryBisectorCone.OnEdges

/--
info: def ObeliskV6.Analysis.Information.MemoryBisectorCone.EdgeCone : ℝ → ℂ → Prop :=
fun (a : ℝ) (η : ℂ) =>
  ∀ (x x' y y' : ℂ),
    (∃ (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ (↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) y' = x + (↑s : ℂ) * (x' - x)) →
      (∃ (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ (↑a : ℂ) * η ^ 2 * (starRingEnd ℂ : ℂ → ℂ) y = x + (↑t : ℂ) * (x' - x)) →
        (∃ (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ (↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) x = y' + (↑s : ℂ) * (y - y')) →
          (∃ (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ (↑a : ℂ) * η ^ 2 * (starRingEnd ℂ : ℂ → ℂ) x' = y' + (↑t : ℂ) * (y - y')) →
            0 < ((starRingEnd ℂ : ℂ → ℂ) x * x').im →
              0 < ((starRingEnd ℂ : ℂ → ℂ) y' * y).im →
                y ≠ η * (starRingEnd ℂ : ℂ → ℂ) x →
                  (0 ≤ (Complex.normSq : ℂ → ℝ) y - (Complex.normSq : ℂ → ℝ) x →
                      0 ≤ (η * (starRingEnd ℂ : ℂ → ℂ) y * (starRingEnd ℂ : ℂ → ℂ) x).im →
                        0 < (Complex.normSq : ℂ → ℝ) y' - (Complex.normSq : ℂ → ℝ) x' ∧
                          0 < (η * (starRingEnd ℂ : ℂ → ℂ) y' * (starRingEnd ℂ : ℂ → ℂ) x').im) ∧
                    ((Complex.normSq : ℂ → ℝ) y - (Complex.normSq : ℂ → ℝ) x ≤ 0 →
                      (η * (starRingEnd ℂ : ℂ → ℂ) y * (starRingEnd ℂ : ℂ → ℂ) x).im ≤ 0 →
                        (Complex.normSq : ℂ → ℝ) y' - (Complex.normSq : ℂ → ℝ) x' < 0 ∧
                          (η * (starRingEnd ℂ : ℂ → ℂ) y' * (starRingEnd ℂ : ℂ → ℂ) x').im < 0)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryBisectorCone.EdgeCone

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorCone.coneStep_of_edgeCone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorCone.coneStep_of_edgeCone

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorCone.coneStep_of_edgeCone {k : ℕ} {v : ZMod k → ℂ} {c : ZMod k} {a : ℝ}
  {η : ℂ} (he : ObeliskV6.Analysis.Information.MemoryBisectorCone.EdgeCone a η)
  (hon : ObeliskV6.Analysis.Information.MemoryBisectorCone.OnEdges v c a (η ^ 2))
  (ccw : ∀ (i : ZMod k), 0 < ((starRingEnd ℂ : ℂ → ℂ) (v i) * v (i + 1)).im) :
  ObeliskV6.Analysis.Information.MemoryBisectorCone.ConeStep v c η
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorCone.coneStep_of_edgeCone

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorCone.bisector_regular_of_edgeCone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorCone.bisector_regular_of_edgeCone

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorCone.bisector_regular_of_edgeCone {k : ℕ} [NeZero k] {v p : ZMod k → ℂ}
  {c : ZMod k} {a : ℝ} {η : ℂ} (h : ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact v p c a (η ^ 2))
  (hon : ObeliskV6.Analysis.Information.MemoryBisectorCone.OnEdges v c a (η ^ 2))
  (he : ObeliskV6.Analysis.Information.MemoryBisectorCone.EdgeCone a η) (ha : a ≠ 0)
  (hη : (Complex.normSq : ℂ → ℝ) η = 1) (hηi : η.im ≠ 0)
  (ccw : ∀ (i : ZMod k), 0 < ((starRingEnd ℂ : ℂ → ℂ) (v i) * v (i + 1)).im) :
  ∃ (ρ : ℂ),
    (∀ (i : ZMod k), v (i + 1) = ρ * v i) ∧
      ρ ^ k = 1 ∧ (Complex.normSq : ℂ → ℝ) ρ = 1 ∧ a ^ 2 * (1 + (ρ * (starRingEnd ℂ : ℂ → ℂ) (η ^ 2)).re) = 1 + ρ.re
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorCone.bisector_regular_of_edgeCone
