import ObeliskV6.Analysis.Information.MemoryExtremal

/-! # Guard entries for `ObeliskV6.Analysis.Information.MemoryExtremal`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.MemoryExtremal — `ObeliskV6/Analysis/Information/MemoryExtremal.lean` -/

/--
info: def ObeliskV6.Analysis.Information.MemoryExtremal.Stoch.{u_1} : {k : ℕ} → {ι : Type u_1} → (ι → Fin k → ℝ) → Prop :=
fun {k : ℕ} {ι : Type u_1} (P : ι → Fin k → ℝ) => ∀ (j : ι), (∀ (l : Fin k), 0 ≤ P j l) ∧ ∑ l : Fin k, P j l = 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryExtremal.Stoch

/--
info: def ObeliskV6.Analysis.Information.MemoryExtremal.Carries : {k : ℕ} →
  {n : ℕ} → Set ℂ → (Fin n → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → ℝ → Prop :=
fun {k n : ℕ} (K : Set ℂ) (d : Fin n → ℂ) (S T : ℂ → ℂ) (a : ℝ) =>
  ∃ (v : Fin k → ℂ),
    (∀ (j : Fin k), v j ∈ K) ∧
      (∃ (W : Fin n → Fin k → ℝ),
          ObeliskV6.Analysis.Information.MemoryExtremal.Stoch W ∧
            ∀ (i : Fin n), d i = ∑ j : Fin k, (↑(W i j) : ℂ) * v j) ∧
        (∃ (P : Fin k → Fin k → ℝ),
            ObeliskV6.Analysis.Information.MemoryExtremal.Stoch P ∧
              ∀ (j : Fin k), (↑a : ℂ) * S (v j) = ∑ l : Fin k, (↑(P j l) : ℂ) * v l) ∧
          ∃ (Q : Fin k → Fin k → ℝ),
            ObeliskV6.Analysis.Information.MemoryExtremal.Stoch Q ∧
              ∀ (j : Fin k), (↑a : ℂ) * T (v j) = ∑ l : Fin k, (↑(Q j l) : ℂ) * v l
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryExtremal.Carries

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_stoch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_stoch

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_stoch.{u_1} {k : ℕ} (ι : Type u_1) [Finite ι] :
  IsClosed {P : ι → Fin k → ℝ | ObeliskV6.Analysis.Information.MemoryExtremal.Stoch P}
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_stoch

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.isCompact_stoch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.isCompact_stoch

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.isCompact_stoch.{u_1} {k : ℕ} (ι : Type u_1) [Finite ι] :
  IsCompact {P : ι → Fin k → ℝ | ObeliskV6.Analysis.Information.MemoryExtremal.Stoch P}
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.isCompact_stoch

/--
info: @[reducible] def ObeliskV6.Analysis.Information.MemoryExtremal.Z : ℕ → ℕ → Type :=
fun (k n : ℕ) => (Fin k → ℂ) × (Fin n → Fin k → ℝ) × (Fin k → Fin k → ℝ) × (Fin k → Fin k → ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryExtremal.Z

/--
info: def ObeliskV6.Analysis.Information.MemoryExtremal.C : {k n : ℕ} →
  Set ℂ → Set (ObeliskV6.Analysis.Information.MemoryExtremal.Z k n) :=
fun {k n : ℕ} (K : Set ℂ) =>
  (Set.univ.pi fun (x : Fin k) => K) ×ˢ
    {W : Fin n → Fin k → ℝ | ObeliskV6.Analysis.Information.MemoryExtremal.Stoch W} ×ˢ
      {P : Fin k → Fin k → ℝ | ObeliskV6.Analysis.Information.MemoryExtremal.Stoch P} ×ˢ
        {Q : Fin k → Fin k → ℝ | ObeliskV6.Analysis.Information.MemoryExtremal.Stoch Q}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryExtremal.C

/--
info: def ObeliskV6.Analysis.Information.MemoryExtremal.E : {k n : ℕ} →
  (Fin n → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Set (ℝ × ObeliskV6.Analysis.Information.MemoryExtremal.Z k n) :=
fun {k n : ℕ} (d : Fin n → ℂ) (S T : ℂ → ℂ) =>
  {p : ℝ × ObeliskV6.Analysis.Information.MemoryExtremal.Z k n |
    (∀ (i : Fin n), d i = ∑ j : Fin k, (↑(p.2.2.1 i j) : ℂ) * p.2.1 j) ∧
      (∀ (j : Fin k), (↑p.1 : ℂ) * S (p.2.1 j) = ∑ l : Fin k, (↑(p.2.2.2.1 j l) : ℂ) * p.2.1 l) ∧
        ∀ (j : Fin k), (↑p.1 : ℂ) * T (p.2.1 j) = ∑ l : Fin k, (↑(p.2.2.2.2 j l) : ℂ) * p.2.1 l}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryExtremal.E

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_E

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_E {k n : ℕ} (d : Fin n → ℂ) (S T : ℂ → ℂ) (hS : Continuous S)
  (hT : Continuous T) : IsClosed (ObeliskV6.Analysis.Information.MemoryExtremal.E d S T)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_E

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.carries_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.carries_iff

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.carries_iff {k n : ℕ} (K : Set ℂ) (d : Fin n → ℂ) (S T : ℂ → ℂ) (a : ℝ) :
  ObeliskV6.Analysis.Information.MemoryExtremal.Carries K d S T a ↔
    ∃ z ∈ ObeliskV6.Analysis.Information.MemoryExtremal.C K,
      (a, z) ∈ ObeliskV6.Analysis.Information.MemoryExtremal.E d S T
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.carries_iff

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_carries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_carries

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_carries {k n : ℕ} (K : Set ℂ) (hK : IsCompact K) (d : Fin n → ℂ)
  (S T : ℂ → ℂ) (hS : Continuous S) (hT : Continuous T) :
  IsClosed {a : ℝ | ObeliskV6.Analysis.Information.MemoryExtremal.Carries K d S T a}
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.isClosed_carries

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.carries_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.carries_le_one

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.carries_le_one {k n : ℕ} (K : Set ℂ) (d : Fin n → ℂ) (S T : ℂ → ℂ)
  (hS : ∀ (z : ℂ), ‖S z‖ = ‖z‖) (i₀ : Fin n) (hd : d i₀ ≠ 0) (a : ℝ) (ha : 0 ≤ a)
  (h : ObeliskV6.Analysis.Information.MemoryExtremal.Carries K d S T a) : a ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.carries_le_one

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.exists_extremal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.exists_extremal

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.exists_extremal {k n : ℕ} (K : Set ℂ) (hK : IsCompact K) (d : Fin n → ℂ)
  (S T : ℂ → ℂ) (hS : Continuous S) (hT : Continuous T) (hSn : ∀ (z : ℂ), ‖S z‖ = ‖z‖) (i₀ : Fin n) (hd : d i₀ ≠ 0)
  (a₀ : ℝ) (ha₀ : 0 ≤ a₀) (h₀ : ObeliskV6.Analysis.Information.MemoryExtremal.Carries K d S T a₀) :
  ∃ (a : ℝ),
    0 ≤ a ∧
      a ≤ 1 ∧
        ObeliskV6.Analysis.Information.MemoryExtremal.Carries K d S T a ∧
          ∀ (b : ℝ), 0 ≤ b → ObeliskV6.Analysis.Information.MemoryExtremal.Carries K d S T b → b ≤ a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.exists_extremal

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.memory_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.memory_pair

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.memory_pair {k n : ℕ} (K : Set ℂ) (hK : IsCompact K) (d : Fin n → ℂ)
  (ω : ℂ) (i₀ : Fin n) (hd : d i₀ ≠ 0) (a₀ : ℝ) (ha₀ : 0 ≤ a₀)
  (h₀ :
    ObeliskV6.Analysis.Information.MemoryExtremal.Carries K d (fun (v : ℂ) => (starRingEnd ℂ : ℂ → ℂ) v)
      (fun (v : ℂ) => ω * (starRingEnd ℂ : ℂ → ℂ) v) a₀) :
  ∃ (a : ℝ),
    0 ≤ a ∧
      a ≤ 1 ∧
        ObeliskV6.Analysis.Information.MemoryExtremal.Carries K d (fun (v : ℂ) => (starRingEnd ℂ : ℂ → ℂ) v)
            (fun (v : ℂ) => ω * (starRingEnd ℂ : ℂ → ℂ) v) a ∧
          ∀ (b : ℝ),
            0 ≤ b →
              ObeliskV6.Analysis.Information.MemoryExtremal.Carries K d (fun (v : ℂ) => (starRingEnd ℂ : ℂ → ℂ) v)
                  (fun (v : ℂ) => ω * (starRingEnd ℂ : ℂ → ℂ) v) b →
                b ≤ a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.memory_pair

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.stoch_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.stoch_mix

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.stoch_mix.{u_1} {k : ℕ} {ι : Type u_1} (P R : ι → Fin k → ℝ)
  (hP : ObeliskV6.Analysis.Information.MemoryExtremal.Stoch P)
  (hR : ObeliskV6.Analysis.Information.MemoryExtremal.Stoch R) (t : ι → ℝ) (ht0 : ∀ (j : ι), 0 ≤ t j)
  (ht1 : ∀ (j : ι), t j ≤ 1) :
  ObeliskV6.Analysis.Information.MemoryExtremal.Stoch fun (j : ι) (l : Fin k) => t j * P j l + (1 - t j) * R j l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.stoch_mix

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.push_up' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.push_up

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.push_up {k n : ℕ} (K : Set ℂ) (d : Fin n → ℂ) (S T : ℂ → ℂ) (a lam : ℝ)
  (hl0 : 0 < lam) (v : Fin k → ℂ) (hv : ∀ (j : Fin k), v j ∈ K)
  (hd :
    ∃ (W : Fin n → Fin k → ℝ),
      ObeliskV6.Analysis.Information.MemoryExtremal.Stoch W ∧ ∀ (i : Fin n), d i = ∑ j : Fin k, (↑(W i j) : ℂ) * v j)
  (P Q : Fin k → Fin k → ℝ) (hP : ObeliskV6.Analysis.Information.MemoryExtremal.Stoch P)
  (hQ : ObeliskV6.Analysis.Information.MemoryExtremal.Stoch Q)
  (hA : ∀ (j : Fin k), (↑a : ℂ) * S (v j) = (↑lam : ℂ) * ∑ l : Fin k, (↑(P j l) : ℂ) * v l)
  (hB : ∀ (j : Fin k), (↑a : ℂ) * T (v j) = (↑lam : ℂ) * ∑ l : Fin k, (↑(Q j l) : ℂ) * v l) :
  ObeliskV6.Analysis.Information.MemoryExtremal.Carries K d S T (a / lam)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.push_up

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.shrink_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.shrink_row

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.shrink_row {k : ℕ} (v : Fin k → ℂ) (w0 : Fin k → ℝ)
  (h0 : ∑ l : Fin k, (↑(w0 l) : ℂ) * v l = 0) (Prow : Fin k → ℝ) (μ lam : ℝ) (hl : 0 < lam) :
  (↑μ : ℂ) * ∑ l : Fin k, (↑(Prow l) : ℂ) * v l =
    (↑lam : ℂ) * ∑ l : Fin k, (↑(μ / lam * Prow l + (1 - μ / lam) * w0 l) : ℂ) * v l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.shrink_row

/--
info: 'ObeliskV6.Analysis.Information.MemoryExtremal.extremal_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryExtremal.extremal_contact

/--
info: ObeliskV6.Analysis.Information.MemoryExtremal.extremal_contact {k n : ℕ} (K : Set ℂ) (d : Fin n → ℂ) (S T : ℂ → ℂ)
  (a : ℝ) (ha : 0 < a)
  (hmax : ∀ (b : ℝ), 0 ≤ b → ObeliskV6.Analysis.Information.MemoryExtremal.Carries K d S T b → b ≤ a) (v : Fin k → ℂ)
  (hv : ∀ (j : Fin k), v j ∈ K)
  (hd :
    ∃ (W : Fin n → Fin k → ℝ),
      ObeliskV6.Analysis.Information.MemoryExtremal.Stoch W ∧ ∀ (i : Fin n), d i = ∑ j : Fin k, (↑(W i j) : ℂ) * v j)
  (w0 : Fin k → ℝ) (hw0 : (∀ (l : Fin k), 0 ≤ w0 l) ∧ ∑ l : Fin k, w0 l = 1) (h0 : ∑ l : Fin k, (↑(w0 l) : ℂ) * v l = 0)
  (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) :
  ¬∃ (μA : Fin k → ℝ) (μB : Fin k → ℝ) (P : Fin k → Fin k → ℝ) (Q : Fin k → Fin k → ℝ),
      (∀ (j : Fin k), 0 ≤ μA j ∧ μA j ≤ lam) ∧
        (∀ (j : Fin k), 0 ≤ μB j ∧ μB j ≤ lam) ∧
          ObeliskV6.Analysis.Information.MemoryExtremal.Stoch P ∧
            ObeliskV6.Analysis.Information.MemoryExtremal.Stoch Q ∧
              (∀ (j : Fin k), (↑a : ℂ) * S (v j) = (↑(μA j) : ℂ) * ∑ l : Fin k, (↑(P j l) : ℂ) * v l) ∧
                ∀ (j : Fin k), (↑a : ℂ) * T (v j) = (↑(μB j) : ℂ) * ∑ l : Fin k, (↑(Q j l) : ℂ) * v l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryExtremal.extremal_contact
