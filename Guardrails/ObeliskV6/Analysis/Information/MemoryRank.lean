import ObeliskV6.Analysis.Information.MemoryRank

/-! # Guard entries for `ObeliskV6.Analysis.Information.MemoryRank`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.MemoryRank — `ObeliskV6/Analysis/Information/MemoryRank.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.MemoryRank.classical_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryRank.classical_rank_le

/--
info: ObeliskV6.Analysis.Information.MemoryRank.classical_rank_le {a b k : ℕ} (P : Matrix (Fin a) (Fin k) ℝ)
  (Q : Matrix (Fin k) (Fin b) ℝ) : (P * Q).rank ≤ k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryRank.classical_rank_le

/--
info: def ObeliskV6.Analysis.Information.MemoryRank.qTable : {a b d : ℕ} →
  (Fin a → Matrix (Fin d) (Fin d) ℂ) → (Fin b → Matrix (Fin d) (Fin d) ℂ) → Matrix (Fin a) (Fin b) ℂ :=
fun {a b d : ℕ} (ρ : Fin a → Matrix (Fin d) (Fin d) ℂ) (E : Fin b → Matrix (Fin d) (Fin d) ℂ) (i : Fin a) (j : Fin b) =>
  (ρ i * E j).trace
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryRank.qTable

/--
info: def ObeliskV6.Analysis.Information.MemoryRank.qA : {a d : ℕ} →
  (Fin a → Matrix (Fin d) (Fin d) ℂ) → Matrix (Fin a) (Fin d × Fin d) ℂ :=
fun {a d : ℕ} (ρ : Fin a → Matrix (Fin d) (Fin d) ℂ) (i : Fin a) (pq : Fin d × Fin d) => ρ i pq.1 pq.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryRank.qA

/--
info: def ObeliskV6.Analysis.Information.MemoryRank.qB : {b d : ℕ} →
  (Fin b → Matrix (Fin d) (Fin d) ℂ) → Matrix (Fin d × Fin d) (Fin b) ℂ :=
fun {b d : ℕ} (E : Fin b → Matrix (Fin d) (Fin d) ℂ) (pq : Fin d × Fin d) (j : Fin b) => E j pq.2 pq.1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryRank.qB

/--
info: 'ObeliskV6.Analysis.Information.MemoryRank.qTable_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryRank.qTable_eq

/--
info: ObeliskV6.Analysis.Information.MemoryRank.qTable_eq {a b d : ℕ} (ρ : Fin a → Matrix (Fin d) (Fin d) ℂ)
  (E : Fin b → Matrix (Fin d) (Fin d) ℂ) :
  ObeliskV6.Analysis.Information.MemoryRank.qTable ρ E =
    ObeliskV6.Analysis.Information.MemoryRank.qA ρ * ObeliskV6.Analysis.Information.MemoryRank.qB E
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryRank.qTable_eq

/--
info: 'ObeliskV6.Analysis.Information.MemoryRank.quantum_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryRank.quantum_rank_le

/--
info: ObeliskV6.Analysis.Information.MemoryRank.quantum_rank_le {a b d : ℕ} (ρ : Fin a → Matrix (Fin d) (Fin d) ℂ)
  (E : Fin b → Matrix (Fin d) (Fin d) ℂ) : (ObeliskV6.Analysis.Information.MemoryRank.qTable ρ E).rank ≤ d * d
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryRank.quantum_rank_le

/--
info: 'ObeliskV6.Analysis.Information.MemoryRank.quantum_dim_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryRank.quantum_dim_ge

/--
info: ObeliskV6.Analysis.Information.MemoryRank.quantum_dim_ge {a b d : ℕ} (ρ : Fin a → Matrix (Fin d) (Fin d) ℂ)
  (E : Fin b → Matrix (Fin d) (Fin d) ℂ) :
  √(↑(ObeliskV6.Analysis.Information.MemoryRank.qTable ρ E).rank : ℝ) ≤ (↑d : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryRank.quantum_dim_ge

/--
info: def ObeliskV6.Analysis.Information.MemoryRank.tv.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (p q : ι → ℝ) => (∑ i : ι, |p i - q i|) / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryRank.tv

/--
info: 'ObeliskV6.Analysis.Information.MemoryRank.tv_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryRank.tv_triangle

/--
info: ObeliskV6.Analysis.Information.MemoryRank.tv_triangle.{u_1} {ι : Type u_1} [Fintype ι] (p q r : ι → ℝ) :
  ObeliskV6.Analysis.Information.MemoryRank.tv p q ≤
    ObeliskV6.Analysis.Information.MemoryRank.tv p r + ObeliskV6.Analysis.Information.MemoryRank.tv r q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryRank.tv_triangle

/--
info: 'ObeliskV6.Analysis.Information.MemoryRank.tv_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryRank.tv_comm

/--
info: ObeliskV6.Analysis.Information.MemoryRank.tv_comm.{u_1} {ι : Type u_1} [Fintype ι] (p q : ι → ℝ) :
  ObeliskV6.Analysis.Information.MemoryRank.tv p q = ObeliskV6.Analysis.Information.MemoryRank.tv q p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryRank.tv_comm

/--
info: 'ObeliskV6.Analysis.Information.MemoryRank.tv_identify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryRank.tv_identify

/--
info: ObeliskV6.Analysis.Information.MemoryRank.tv_identify.{u_1} {ι : Type u_1} [Fintype ι] (p q r : ι → ℝ) :
  ObeliskV6.Analysis.Information.MemoryRank.tv p q / 2 ≤
    max (ObeliskV6.Analysis.Information.MemoryRank.tv p r) (ObeliskV6.Analysis.Information.MemoryRank.tv q r)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryRank.tv_identify
