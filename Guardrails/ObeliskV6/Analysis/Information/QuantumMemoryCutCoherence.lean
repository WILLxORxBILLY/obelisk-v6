import ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence

/-! # Guard entries for `ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence — `ObeliskV6/Analysis/Information/QuantumMemoryCutCoherence.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.trace_conjTranspose_mul_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.trace_conjTranspose_mul_re

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.trace_conjTranspose_mul_re {m n : ℕ}
  (M : Matrix (Fin m) (Fin n) ℂ) :
  (M.conjTranspose * M).trace.re = ∑ j : Fin n, ∑ i : Fin m, (Complex.normSq : ℂ → ℝ) (M i j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.trace_conjTranspose_mul_re

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.eq_zero_of_trace_conjTranspose_mul_re_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.eq_zero_of_trace_conjTranspose_mul_re_eq_zero

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.eq_zero_of_trace_conjTranspose_mul_re_eq_zero {m n : ℕ}
  (M : Matrix (Fin m) (Fin n) ℂ) (h : (M.conjTranspose * M).trace.re = 0) : M = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.eq_zero_of_trace_conjTranspose_mul_re_eq_zero

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.kraus_intertwines_of_effect_to_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.kraus_intertwines_of_effect_to_proj

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.kraus_intertwines_of_effect_to_proj {r k n : ℕ}
  (K : Fin r → Matrix (Fin k) (Fin n) ℂ) (hunital : ∑ l : Fin r, (K l).conjTranspose * K l = 1)
  (P : Matrix (Fin n) (Fin n) ℂ) (hPh : P.conjTranspose = P) (hPid : P * P = P) (Q B : Matrix (Fin k) (Fin k) ℂ)
  (hQh : Q.conjTranspose = Q) (hQB : Q - Q * Q = B.conjTranspose * B)
  (hTQ : ∑ l : Fin r, (K l).conjTranspose * Q * K l = P) (l : Fin r) :
  Q * K l = K l * P ∧ (K l).conjTranspose * Q = P * (K l).conjTranspose
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.kraus_intertwines_of_effect_to_proj

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.ucp_mul_of_effect_to_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.ucp_mul_of_effect_to_proj

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.ucp_mul_of_effect_to_proj {r k n : ℕ}
  (K : Fin r → Matrix (Fin k) (Fin n) ℂ) (hunital : ∑ l : Fin r, (K l).conjTranspose * K l = 1)
  (P : Matrix (Fin n) (Fin n) ℂ) (hPh : P.conjTranspose = P) (hPid : P * P = P) (Q B : Matrix (Fin k) (Fin k) ℂ)
  (hQh : Q.conjTranspose = Q) (hQB : Q - Q * Q = B.conjTranspose * B)
  (hTQ : ∑ l : Fin r, (K l).conjTranspose * Q * K l = P) (Y : Matrix (Fin k) (Fin k) ℂ) :
  ∑ l : Fin r, (K l).conjTranspose * (Q * Y) * K l = P * ∑ l : Fin r, (K l).conjTranspose * Y * K l ∧
    ∑ l : Fin r, (K l).conjTranspose * (Y * Q) * K l = (∑ l : Fin r, (K l).conjTranspose * Y * K l) * P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.ucp_mul_of_effect_to_proj

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.intertwines_algebra_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.intertwines_algebra_closure

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.intertwines_algebra_closure {r k n : ℕ}
  (K : Fin r → Matrix (Fin k) (Fin n) ℂ) {Q₁ Q₂ : Matrix (Fin k) (Fin k) ℂ} {P₁ P₂ : Matrix (Fin n) (Fin n) ℂ}
  (h1 : ∀ (l : Fin r), Q₁ * K l = K l * P₁ ∧ (K l).conjTranspose * Q₁ = P₁ * (K l).conjTranspose)
  (h2 : ∀ (l : Fin r), Q₂ * K l = K l * P₂ ∧ (K l).conjTranspose * Q₂ = P₂ * (K l).conjTranspose) (c : ℂ) :
  (∀ (l : Fin r), c • Q₁ * K l = K l * c • P₁) ∧
    (∀ (l : Fin r), (Q₁ + Q₂) * K l = K l * (P₁ + P₂)) ∧
      (∀ (l : Fin r), Q₁ * Q₂ * K l = K l * (P₁ * P₂)) ∧ ∀ (l : Fin r), Q₁.conjTranspose * K l = K l * P₁.conjTranspose
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.intertwines_algebra_closure

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.physical_memory_dim_ge_sum_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.physical_memory_dim_ge_sum_blocks

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.physical_memory_dim_ge_sum_blocks {r k n m : ℕ} (d : Fin m → ℕ)
  (K : Fin r → Matrix (Fin k) (Fin n) ℂ) (hunital : ∑ l : Fin r, (K l).conjTranspose * K l = 1)
  (E : (α : Fin m) → Fin (d α) → Fin (d α) → Matrix (Fin n) (Fin n) ℂ)
  (Etilde : (α : Fin m) → Fin (d α) → Fin (d α) → Matrix (Fin k) (Fin k) ℂ)
  (hint : ∀ (α : Fin m) (u v : Fin (d α)) (l : Fin r), Etilde α u v * K l = K l * E α u v)
  (hunit_mul :
    ∀ (α β : Fin m) (u : Fin (d α)) (v : Fin (d β)) (u0 : Fin (d α)) (v0 : Fin (d β)),
      (↑u0 : ℕ) = 0 →
        (↑v0 : ℕ) = 0 → E β v0 v * E α u u0 = if hα : α = β then if hα ▸ u = v then E β v0 v0 else 0 else 0)
  (hne : ∀ (α : Fin m) (u0 : Fin (d α)), (↑u0 : ℕ) = 0 → E α u0 u0 ≠ 0) : ∑ α : Fin m, d α ≤ k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.physical_memory_dim_ge_sum_blocks

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.single_block_memory_dim_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.single_block_memory_dim_ge

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.single_block_memory_dim_ge {r k : ℕ} (d : ℕ)
  (K : Fin r → Matrix (Fin k) (Fin d) ℂ) (hunital : ∑ l : Fin r, (K l).conjTranspose * K l = 1)
  (Etilde : Fin d → Fin d → Matrix (Fin k) (Fin k) ℂ)
  (hint : ∀ (u v : Fin d) (l : Fin r), Etilde u v * K l = K l * Matrix.single u v 1) : d ≤ k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.single_block_memory_dim_ge

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.multiplicity_partial_trace_attains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.multiplicity_partial_trace_attains

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.multiplicity_partial_trace_attains {d mult : ℕ}
  (ρ : Matrix (Fin d × Fin mult) (Fin d × Fin mult) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) :
  have enc := fun (i j : Fin d) => ∑ s : Fin mult, ρ (i, s) (j, s);
  have obsFull := fun (p q : Fin d × Fin mult) => Q p.1 q.1 * if p.2 = q.2 then 1 else 0;
  (enc * Q).trace = (ρ * obsFull).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.multiplicity_partial_trace_attains

/--
info: def ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase : {m n : ℕ} →
  (Fin m → Matrix (Fin n) (Fin n) ℂ) → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
fun {m n : ℕ} (proj : Fin m → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) =>
  ∑ a : Fin m, proj a * X * proj a
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase_idem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase_idem

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase_idem {m n : ℕ}
  (proj : Fin m → Matrix (Fin n) (Fin n) ℂ) (horth : ∀ (a b : Fin m), proj a * proj b = if a = b then proj a else 0)
  (X : Matrix (Fin n) (Fin n) ℂ) :
  ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase proj
      (ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase proj X) =
    ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase proj X
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase_idem

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase_trace_selfAdjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase_trace_selfAdjoint

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase_trace_selfAdjoint {m n : ℕ}
  (proj : Fin m → Matrix (Fin n) (Fin n) ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
  (ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase proj X * Y).trace =
    (X * ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase proj Y).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase_trace_selfAdjoint

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.cut_dephasing_closure_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.cut_dephasing_closure_iff

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.cut_dephasing_closure_iff {n m : ℕ}
  (proj : Fin m → Matrix (Fin n) (Fin n) ℂ) (Φ Φstar : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
  (hdual : ∀ (ρ Y : Matrix (Fin n) (Fin n) ℂ), (Φ ρ * Y).trace = (ρ * Φstar Y).trace) :
  (∀ (ρ : Matrix (Fin n) (Fin n) ℂ),
      ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase proj (Φ ρ) =
        ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase proj
          (Φ (ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase proj ρ))) ↔
    ∀ (Y : Matrix (Fin n) (Fin n) ℂ),
      Φstar (ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase proj Y) =
        ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase proj
          (Φstar (ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.blockDephase proj Y))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.cut_dephasing_closure_iff

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.four_endpoint_crossing_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.four_endpoint_crossing_witness

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.four_endpoint_crossing_witness :
  have Z := !![1, 0; 0, -1];
  have X := !![0, 1; 1, 0];
  have Y := !![0, -Complex.I; Complex.I, 0];
  have EZ := fun (ρ : Matrix (Fin 2) (Fin 2) ℂ) => (1 / 2) • (ρ + Z * ρ * Z);
  have B := (1 / (↑√2 : ℂ)) • (1 - Complex.I • X);
  have ρPlus := (1 / 2) • (1 + Y);
  have ρMinus := (1 / 2) • (1 - Y);
  have pPlus := ![1, 0];
  have pMinus := ![0, 1];
  EZ ρPlus = (1 / 2) • 1 ∧
    EZ ρMinus = (1 / 2) • 1 ∧
      B.conjTranspose * B = 1 ∧
        B.conjTranspose * Z * B = Y ∧
          EZ (B * ρPlus * B.conjTranspose) = (1 / 2) • (1 + Z) ∧
            EZ (B * ρMinus * B.conjTranspose) = (1 / 2) • (1 - Z) ∧
              (∀ (r : Fin 2 → ℝ),
                  1 / 2 ≤
                    max (ObeliskV6.Analysis.Information.MemoryRank.tv pPlus r)
                      (ObeliskV6.Analysis.Information.MemoryRank.tv pMinus r)) ∧
                (1 - Real.cos (ObeliskV6.Analysis.Information.LeakRecovery.angle (-1) 1)) / 2 = 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.four_endpoint_crossing_witness

/--
info: 'ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.real_part_bell_neg_quarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.real_part_bell_neg_quarter

/--
info: ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.real_part_bell_neg_quarter :
  have bellVec := fun (p : Fin 2 × Fin 2) => if p.1 = p.2 then 1 / (↑√2 : ℂ) else 0;
  have bellProj := fun (p q : Fin 2 × Fin 2) => bellVec p * star (bellVec q);
  have idTensorReal := fun (p q : Fin 2 × Fin 2) => 1 / 2 * (bellProj p q + bellProj (p.1, q.2) (q.1, p.2));
  have singlet := fun (p : Fin 2 × Fin 2) =>
    if p = (0, 1) then 1 / (↑√2 : ℂ) else if p = (1, 0) then -(1 / (↑√2 : ℂ)) else 0;
  ∑ p : Fin 2 × Fin 2, (Complex.normSq : ℂ → ℝ) (singlet p) = 1 ∧
    (∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, star (singlet p) * idTensorReal p q * singlet q).re = -1 / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.QuantumMemoryCutCoherence.real_part_bell_neg_quarter
