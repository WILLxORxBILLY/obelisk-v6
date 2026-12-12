import ObeliskV6.Analysis.Information.MemoryBisectorEdge

/-! # Guard entries for `ObeliskV6.Analysis.Information.MemoryBisectorEdge`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.MemoryBisectorEdge — `ObeliskV6/Analysis/Information/MemoryBisectorEdge.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorEdge.coreNeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorEdge.coreNeg

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorEdge.coreNeg {c s a p0 q0 κ gK g1 gM g2 p1 q1 : ℝ}
  (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) (hac : a ≤ c)
  (hp1 : p1 = p0 * (c ^ 2 - s ^ 2) + 2 * c * s * q0) (hq1 : q1 = q0 * (c ^ 2 - s ^ 2) - 2 * c * s * p0) (hq0 : 0 < q0)
  (hq1n : q1 < 0) (hκ : 0 < κ) (L1 : q0 * gK = κ - p0) (L2 : a ^ 2 * q0 * g2 = κ - a ^ 2 * p0) (L3 : q1 * gM = κ - p1)
  (L4 : a ^ 2 * q1 * g1 = κ - a ^ 2 * p1) (seg3 : p0 * gK - q0 ≤ a ^ 2 * (p1 * g1 - q1)) (hgK : g1 ≤ gK)
  (h1 : 0 ≤ c * (gK - g1) - s * (1 + gK * g1)) (h2 : 0 ≤ 1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2)) (hJ : q0 * c - p0 * s ≤ 0) :
  1 = a * (c - s * g1) ∧ gK = a * (s + c * g1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorEdge.coreNeg

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorEdge.corePos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorEdge.corePos

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorEdge.corePos {c s a p0 q0 κ gK g1 gM g2 p1 q1 : ℝ}
  (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) (hac : a ≤ c)
  (hp1 : p1 = p0 * (c ^ 2 - s ^ 2) + 2 * c * s * q0) (hq1 : q1 = q0 * (c ^ 2 - s ^ 2) - 2 * c * s * p0) (hq0 : 0 < q0)
  (hq1n : q1 < 0) (hκ : 0 < κ) (L1 : q0 * gK = κ - p0) (L2 : a ^ 2 * q0 * g2 = κ - a ^ 2 * p0) (L3 : q1 * gM = κ - p1)
  (L4 : a ^ 2 * q1 * g1 = κ - a ^ 2 * p1) (seg3 : p0 * gK - q0 ≤ a ^ 2 * (p1 * g1 - q1)) (hgK : g1 ≤ gK)
  (h1 : 0 ≤ c * (gK - g1) - s * (1 + gK * g1)) (h2 : 0 ≤ 1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2)) (hJ : 0 < q0 * c - p0 * s) :
  0 < s * (1 + gM * g2) + c * (gM - g2) ∧ 0 < 1 + gM ^ 2 - a ^ 2 * (1 + g2 ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorEdge.corePos

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorEdge.core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorEdge.core

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorEdge.core {c s a p0 q0 κ gK g1 gM g2 p1 q1 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
  (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) (hac : a ≤ c) (hp1 : p1 = p0 * (c ^ 2 - s ^ 2) + 2 * c * s * q0)
  (hq1 : q1 = q0 * (c ^ 2 - s ^ 2) - 2 * c * s * p0) (hq0 : 0 < q0) (hq1n : q1 < 0) (hκ : 0 < κ) (L1 : q0 * gK = κ - p0)
  (L2 : a ^ 2 * q0 * g2 = κ - a ^ 2 * p0) (L3 : q1 * gM = κ - p1) (L4 : a ^ 2 * q1 * g1 = κ - a ^ 2 * p1)
  (seg3 : p0 * gK - q0 ≤ a ^ 2 * (p1 * g1 - q1)) (hgK : g1 ≤ gK) (h1 : 0 ≤ c * (gK - g1) - s * (1 + gK * g1))
  (h2 : 0 ≤ 1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2)) :
  0 < s * (1 + gM * g2) + c * (gM - g2) ∧ 0 < 1 + gM ^ 2 - a ^ 2 * (1 + g2 ^ 2) ∨
    1 = a * (c - s * g1) ∧ gK = a * (s + c * g1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorEdge.core

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorEdge.frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorEdge.frame

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorEdge.frame {c s a g1 g2 gK gM t1 s1 s2 t2 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
  (hc : 0 < c) (hs : 0 < s) (ha : 0 < a) (hac : a ≤ c) (hg : g1 < g2) (ht1 : 0 ≤ t1) (ht1' : t1 ≤ 1) (hs1 : 0 ≤ s1)
  (hs2 : s2 ≤ 1) (egK : gK = g1 + t1 * (g2 - g1)) (egM : gM = g1 + s1 * (g2 - g1))
  (hκ : 0 < 2 * c * s + (c ^ 2 - s ^ 2) * gM - gK * (c ^ 2 - s ^ 2 - 2 * c * s * gM))
  (E1 : a ^ 2 = c ^ 2 - s ^ 2 - 2 * c * s * gM + t2 * (1 - (c ^ 2 - s ^ 2 - 2 * c * s * gM)))
  (E2 : a ^ 2 * g2 = 2 * c * s + (c ^ 2 - s ^ 2) * gM + t2 * (gK - (2 * c * s + (c ^ 2 - s ^ 2) * gM)))
  (E3 :
    a ^ 2 * (c ^ 2 - s ^ 2 - 2 * c * s * g1) =
      c ^ 2 - s ^ 2 - 2 * c * s * gM + s2 * (1 - (c ^ 2 - s ^ 2 - 2 * c * s * gM)))
  (E4 :
    a ^ 2 * (2 * c * s + (c ^ 2 - s ^ 2) * g1) =
      2 * c * s + (c ^ 2 - s ^ 2) * gM + s2 * (gK - (2 * c * s + (c ^ 2 - s ^ 2) * gM)))
  (h1 : 0 ≤ c * (gK - g1) - s * (1 + gK * g1)) (h2 : 0 ≤ 1 + gK ^ 2 - a ^ 2 * (1 + g1 ^ 2)) :
  0 < s * (1 + gM * g2) + c * (gM - g2) ∧ 0 < 1 + gM ^ 2 - a ^ 2 * (1 + g2 ^ 2) ∨
    1 = a * (c - s * g1) ∧ gK = a * (s + c * g1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorEdge.frame

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_pos

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_pos {a : ℝ} {η : ℂ} (ha : 0 < a)
  (hη1 : (Complex.normSq : ℂ → ℝ) η = 1) (hηs : 0 < η.im) (hac : a ≤ η.re) {x x' y y' : ℂ}
  (C1 : ∃ (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ (↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) y' = x + (↑s : ℂ) * (x' - x))
  (C2 : ∃ (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ (↑a : ℂ) * η ^ 2 * (starRingEnd ℂ : ℂ → ℂ) y = x + (↑t : ℂ) * (x' - x))
  (C3 : ∃ (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ (↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) x = y' + (↑s : ℂ) * (y - y'))
  (C4 : ∃ (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ (↑a : ℂ) * η ^ 2 * (starRingEnd ℂ : ℂ → ℂ) x' = y' + (↑t : ℂ) * (y - y'))
  (hx : 0 < ((starRingEnd ℂ : ℂ → ℂ) x * x').im) (hy : 0 < ((starRingEnd ℂ : ℂ → ℂ) y' * y).im)
  (hne : y ≠ η * (starRingEnd ℂ : ℂ → ℂ) x) (h2 : 0 ≤ (Complex.normSq : ℂ → ℝ) y - (Complex.normSq : ℂ → ℝ) x)
  (h1 : 0 ≤ (η * (starRingEnd ℂ : ℂ → ℂ) y * (starRingEnd ℂ : ℂ → ℂ) x).im) :
  0 < (Complex.normSq : ℂ → ℝ) y' - (Complex.normSq : ℂ → ℝ) x' ∧
    0 < (η * (starRingEnd ℂ : ℂ → ℂ) y' * (starRingEnd ℂ : ℂ → ℂ) x').im
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_pos

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_neg

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_neg {a : ℝ} {η : ℂ} (ha : 0 < a)
  (hη1 : (Complex.normSq : ℂ → ℝ) η = 1) (hηs : 0 < η.im) (hac : a ≤ η.re) {x x' y y' : ℂ}
  (C1 : ∃ (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ (↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) y' = x + (↑s : ℂ) * (x' - x))
  (C2 : ∃ (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ (↑a : ℂ) * η ^ 2 * (starRingEnd ℂ : ℂ → ℂ) y = x + (↑t : ℂ) * (x' - x))
  (C3 : ∃ (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ (↑a : ℂ) * (starRingEnd ℂ : ℂ → ℂ) x = y' + (↑s : ℂ) * (y - y'))
  (C4 : ∃ (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ (↑a : ℂ) * η ^ 2 * (starRingEnd ℂ : ℂ → ℂ) x' = y' + (↑t : ℂ) * (y - y'))
  (hx : 0 < ((starRingEnd ℂ : ℂ → ℂ) x * x').im) (hy : 0 < ((starRingEnd ℂ : ℂ → ℂ) y' * y).im)
  (hne : y ≠ η * (starRingEnd ℂ : ℂ → ℂ) x) (h2 : (Complex.normSq : ℂ → ℝ) y - (Complex.normSq : ℂ → ℝ) x ≤ 0)
  (h1 : (η * (starRingEnd ℂ : ℂ → ℂ) y * (starRingEnd ℂ : ℂ → ℂ) x).im ≤ 0) :
  (Complex.normSq : ℂ → ℝ) y' - (Complex.normSq : ℂ → ℝ) x' < 0 ∧
    (η * (starRingEnd ℂ : ℂ → ℂ) y' * (starRingEnd ℂ : ℂ → ℂ) x').im < 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_neg

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_of_le

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_of_le {a : ℝ} {η : ℂ} (ha : 0 < a)
  (hη1 : (Complex.normSq : ℂ → ℝ) η = 1) (hηs : 0 < η.im) (hac : a ≤ η.re) :
  ObeliskV6.Analysis.Information.MemoryBisectorCone.EdgeCone a η
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorEdge.edgeCone_of_le

/--
info: 'ObeliskV6.Analysis.Information.MemoryBisectorEdge.bisector_regular_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryBisectorEdge.bisector_regular_of_le

/--
info: ObeliskV6.Analysis.Information.MemoryBisectorEdge.bisector_regular_of_le {k : ℕ} [NeZero k] {v p : ZMod k → ℂ}
  {c : ZMod k} {a : ℝ} {η : ℂ} (h : ObeliskV6.Analysis.Information.MemoryBisector.BisectorContact v p c a (η ^ 2))
  (hon : ObeliskV6.Analysis.Information.MemoryBisectorCone.OnEdges v c a (η ^ 2)) (ha : 0 < a)
  (hη : (Complex.normSq : ℂ → ℝ) η = 1) (hηs : 0 < η.im) (hac : a ≤ η.re)
  (ccw : ∀ (i : ZMod k), 0 < ((starRingEnd ℂ : ℂ → ℂ) (v i) * v (i + 1)).im) :
  ∃ (ρ : ℂ),
    (∀ (i : ZMod k), v (i + 1) = ρ * v i) ∧
      ρ ^ k = 1 ∧ (Complex.normSq : ℂ → ℝ) ρ = 1 ∧ a ^ 2 * (1 + (ρ * (starRingEnd ℂ : ℂ → ℂ) (η ^ 2)).re) = 1 + ρ.re
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryBisectorEdge.bisector_regular_of_le
