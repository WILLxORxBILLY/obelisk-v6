import ObeliskV6.Analysis.Memory.SpiralMemory

/-! # Guard entries for `ObeliskV6.Analysis.Memory.SpiralMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.SpiralMemory — `ObeliskV6/Analysis/Memory/SpiralMemory.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.SpiralMemory.vert : ℕ → ℕ → ℝ × ℝ :=
fun (k j : ℕ) => (Real.cos ((↑j : ℝ) * (2 * Real.pi / (↑k : ℝ))), Real.sin ((↑j : ℝ) * (2 * Real.pi / (↑k : ℝ))))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.SpiralMemory.vert

/--
info: 'ObeliskV6.Analysis.Memory.SpiralMemory.vert_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpiralMemory.vert_mod

/--
info: ObeliskV6.Analysis.Memory.SpiralMemory.vert_mod (k j : ℕ) (hk : 0 < k) :
  ObeliskV6.Analysis.Memory.SpiralMemory.vert k (j % k) = ObeliskV6.Analysis.Memory.SpiralMemory.vert k j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpiralMemory.vert_mod

/--
info: def ObeliskV6.Analysis.Memory.SpiralMemory.gen : (k : ℕ) → [NeZero k] → ℝ → ℝ → Fin k → Fin k → ℝ :=
fun (k : ℕ) [NeZero k] (qp qm : ℝ) (j l : Fin k) =>
  ((if l = j + 1 then qp else 0) + if l = j - 1 then qm else 0) - if l = j then qp + qm else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.SpiralMemory.gen

/--
info: 'ObeliskV6.Analysis.Memory.SpiralMemory.gen_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpiralMemory.gen_rows

/--
info: ObeliskV6.Analysis.Memory.SpiralMemory.gen_rows (k : ℕ) [NeZero k] (qp qm : ℝ) (j : Fin k) :
  ∑ l : Fin k, ObeliskV6.Analysis.Memory.SpiralMemory.gen k qp qm j l = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpiralMemory.gen_rows

/--
info: 'ObeliskV6.Analysis.Memory.SpiralMemory.gen_offdiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpiralMemory.gen_offdiag

/--
info: ObeliskV6.Analysis.Memory.SpiralMemory.gen_offdiag (k : ℕ) [NeZero k] (qp qm : ℝ) (hp : 0 ≤ qp) (hm : 0 ≤ qm)
  (j l : Fin k) (hjl : l ≠ j) : 0 ≤ ObeliskV6.Analysis.Memory.SpiralMemory.gen k qp qm j l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpiralMemory.gen_offdiag

/--
info: 'ObeliskV6.Analysis.Memory.SpiralMemory.vert_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpiralMemory.vert_fin

/--
info: ObeliskV6.Analysis.Memory.SpiralMemory.vert_fin (k : ℕ) [NeZero k] (j : Fin k) (n : ℕ) (h : (↑j : ℕ) = n % k) :
  ObeliskV6.Analysis.Memory.SpiralMemory.vert k (↑j : ℕ) = ObeliskV6.Analysis.Memory.SpiralMemory.vert k n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpiralMemory.vert_fin

/--
info: 'ObeliskV6.Analysis.Memory.SpiralMemory.polygon_carries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpiralMemory.polygon_carries

/--
info: ObeliskV6.Analysis.Memory.SpiralMemory.polygon_carries (k : ℕ) [NeZero k] (hk : 3 ≤ k) (γ ω : ℝ) (j : Fin k) :
  have δ := 2 * Real.pi / (↑k : ℝ);
  have qp := (γ / (1 - Real.cos δ) + ω / Real.sin δ) / 2;
  have qm := (γ / (1 - Real.cos δ) - ω / Real.sin δ) / 2;
  (∑ l : Fin k,
        ObeliskV6.Analysis.Memory.SpiralMemory.gen k qp qm j l *
          (ObeliskV6.Analysis.Memory.SpiralMemory.vert k (↑l : ℕ)).1,
      ∑ l : Fin k,
        ObeliskV6.Analysis.Memory.SpiralMemory.gen k qp qm j l *
          (ObeliskV6.Analysis.Memory.SpiralMemory.vert k (↑l : ℕ)).2) =
    (-γ * (ObeliskV6.Analysis.Memory.SpiralMemory.vert k (↑j : ℕ)).1 -
        ω * (ObeliskV6.Analysis.Memory.SpiralMemory.vert k (↑j : ℕ)).2,
      -γ * (ObeliskV6.Analysis.Memory.SpiralMemory.vert k (↑j : ℕ)).2 +
        ω * (ObeliskV6.Analysis.Memory.SpiralMemory.vert k (↑j : ℕ)).1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpiralMemory.polygon_carries

/--
info: 'ObeliskV6.Analysis.Memory.SpiralMemory.polygon_generator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpiralMemory.polygon_generator

/--
info: ObeliskV6.Analysis.Memory.SpiralMemory.polygon_generator (k : ℕ) [NeZero k] (qp qm : ℝ) (hp : 0 ≤ qp) (hm : 0 ≤ qm) :
  (∀ (j : Fin k), ∑ l : Fin k, ObeliskV6.Analysis.Memory.SpiralMemory.gen k qp qm j l = 0) ∧
    ∀ (j l : Fin k), l ≠ j → 0 ≤ ObeliskV6.Analysis.Memory.SpiralMemory.gen k qp qm j l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpiralMemory.polygon_generator

/--
info: 'ObeliskV6.Analysis.Memory.SpiralMemory.rates_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpiralMemory.rates_nonneg_iff

/--
info: ObeliskV6.Analysis.Memory.SpiralMemory.rates_nonneg_iff (k : ℕ) (hk : 3 ≤ k) (γ ω : ℝ) :
  have δ := 2 * Real.pi / (↑k : ℝ);
  0 ≤ (γ / (1 - Real.cos δ) + ω / Real.sin δ) / 2 ∧ 0 ≤ (γ / (1 - Real.cos δ) - ω / Real.sin δ) / 2 ↔
    |ω| * Real.sin (Real.pi / (↑k : ℝ)) ≤ γ * Real.cos (Real.pi / (↑k : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpiralMemory.rates_nonneg_iff

/--
info: 'ObeliskV6.Analysis.Memory.SpiralMemory.cot_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpiralMemory.cot_iff

/--
info: ObeliskV6.Analysis.Memory.SpiralMemory.cot_iff (k : ℕ) (hk : 3 ≤ k) (γ ω : ℝ) (hγ : 0 < γ) (hω : ω ≠ 0) :
  |ω| * Real.sin (Real.pi / (↑k : ℝ)) ≤ γ * Real.cos (Real.pi / (↑k : ℝ)) ↔ Real.pi / Real.arctan (γ / |ω|) ≤ (↑k : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpiralMemory.cot_iff

/--
info: 'ObeliskV6.Analysis.Memory.SpiralMemory.least_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpiralMemory.least_count

/--
info: ObeliskV6.Analysis.Memory.SpiralMemory.least_count (k : ℕ) (hk : 3 ≤ k) (γ ω : ℝ) (hγ : 0 < γ) (hω : ω ≠ 0) :
  |ω| * Real.sin (Real.pi / (↑k : ℝ)) ≤ γ * Real.cos (Real.pi / (↑k : ℝ)) ↔ max 3 ⌈Real.pi / Real.arctan (γ / |ω|)⌉₊ ≤ k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpiralMemory.least_count

/--
info: 'ObeliskV6.Analysis.Memory.SpiralMemory.states_ge_of_sector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpiralMemory.states_ge_of_sector

/--
info: ObeliskV6.Analysis.Memory.SpiralMemory.states_ge_of_sector (k : ℕ) (hk : 3 ≤ k)
  (hsec : ObeliskV6.Analysis.Memory.SpiralCited.GeneratorSector k) (γ ω : ℝ) (hγ : 0 < γ) (hω : ω ≠ 0)
  (Q : Fin k → Fin k → ℝ) (hQ : ∀ (i j : Fin k), i ≠ j → 0 ≤ Q i j) (hQ1 : ∀ (i : Fin k), ∑ j : Fin k, Q i j = 0)
  (w : Fin k → ℂ) (hw : w ≠ 0)
  (hev : ∀ (i : Fin k), ∑ j : Fin k, (↑(Q i j) : ℂ) * w j = (-(↑γ : ℂ) + (↑ω : ℂ) * Complex.I) * w i) :
  Real.pi / Real.arctan (γ / |ω|) ≤ (↑k : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpiralMemory.states_ge_of_sector
