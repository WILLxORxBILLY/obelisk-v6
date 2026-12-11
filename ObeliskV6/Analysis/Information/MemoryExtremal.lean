import Mathlib

/-!
# An extremal `k`-state carrier exists

Mathlib. A reading, on the classical `k`-state model of BM-002/BM-004 as used in
`Analysis.Information.MemoryPolygon`: `k` states are placed at points `vⱼ` of an allowed compact
region `K` of the plane (the response square), the preparations `dᵢ` are mixtures of the states,
and each damped gate `a·S`, `a·T` is carried by a stochastic table: `a·S(vⱼ) = Σₗ Pⱼₗ vₗ`.
`Carries a` says such a model exists at damping `a`.

Proved:
* `isClosed_carries`: the set of dampings that `k` states carry is closed (the states range over
  the compact `Kᵏ`, the tables over compact products of simplices).
* `carries_le_one`: if `S`, `T` keep length and some preparation is not `0`, then `a ≤ 1`.
* `exists_extremal`: if some damping is carried, there is a **largest carried damping `a*`, attained
  by a model**: the extremal invariant `k`-state carrier of the memory ladder's L1 exists.
* `memory_pair`: the same for the memory pair `S v = v̄`, `T v = ω·v̄`, `|ω| = 1`.
-/

namespace ObeliskV6.Analysis.Information.MemoryExtremal

open Complex Set

variable {k n : ℕ}

/-- Rows that are probability vectors. -/
def Stoch {ι : Type*} (P : ι → Fin k → ℝ) : Prop := ∀ j, (∀ l, 0 ≤ P j l) ∧ ∑ l, P j l = 1

/-- `k` states in `K` carry the preparations `d` and both damped gates `a·S`, `a·T`. -/
def Carries (K : Set ℂ) (d : Fin n → ℂ) (S T : ℂ → ℂ) (a : ℝ) : Prop :=
  ∃ v : Fin k → ℂ, (∀ j, v j ∈ K) ∧
    (∃ W : Fin n → Fin k → ℝ, Stoch W ∧ ∀ i, d i = ∑ j, (W i j : ℂ) * v j) ∧
    (∃ P : Fin k → Fin k → ℝ, Stoch P ∧ ∀ j, (a : ℂ) * S (v j) = ∑ l, (P j l : ℂ) * v l) ∧
    (∃ Q : Fin k → Fin k → ℝ, Stoch Q ∧ ∀ j, (a : ℂ) * T (v j) = ∑ l, (Q j l : ℂ) * v l)

theorem isClosed_stoch (ι : Type*) [Finite ι] : IsClosed {P : ι → Fin k → ℝ | Stoch P} := by
  simp only [Stoch, ofPred_forall, ofPred_and]
  refine isClosed_iInter fun j => IsClosed.inter (isClosed_iInter fun l => ?_) ?_
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const

theorem isCompact_stoch (ι : Type*) [Finite ι] : IsCompact {P : ι → Fin k → ℝ | Stoch P} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (isClosed_stoch ι) ?_
  intro P hP j _ l _
  refine ⟨(hP j).1 l, ?_⟩
  rw [← (hP j).2]
  exact Finset.single_le_sum (fun l _ => (hP j).1 l) (Finset.mem_univ l)

/-- The parameter space of a model: states and the three tables. -/
abbrev Z (k n : ℕ) := (Fin k → ℂ) × (Fin n → Fin k → ℝ) × (Fin k → Fin k → ℝ) × (Fin k → Fin k → ℝ)

/-- The compact part: states in `K`, stochastic tables. -/
def C (K : Set ℂ) : Set (Z k n) :=
  (univ.pi fun _ => K) ×ˢ ({W | Stoch W} ×ˢ ({P | Stoch P} ×ˢ {Q | Stoch Q}))

/-- The closed part: the equations. -/
def E (d : Fin n → ℂ) (S T : ℂ → ℂ) : Set (ℝ × Z k n) :=
  {p | (∀ i, d i = ∑ j, (p.2.2.1 i j : ℂ) * p.2.1 j) ∧
    (∀ j, (p.1 : ℂ) * S (p.2.1 j) = ∑ l, (p.2.2.2.1 j l : ℂ) * p.2.1 l) ∧
    (∀ j, (p.1 : ℂ) * T (p.2.1 j) = ∑ l, (p.2.2.2.2 j l : ℂ) * p.2.1 l)}

theorem isClosed_E (d : Fin n → ℂ) (S T : ℂ → ℂ) (hS : Continuous S) (hT : Continuous T) :
    IsClosed (E (k := k) d S T) := by
  simp only [E, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_eq continuous_const (by fun_prop))
    (IsClosed.inter (isClosed_iInter fun j => isClosed_eq ?_ (by fun_prop))
      (isClosed_iInter fun j => isClosed_eq ?_ (by fun_prop)))
  · exact (continuous_ofReal.comp continuous_fst).mul
      (hS.comp ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))
  · exact (continuous_ofReal.comp continuous_fst).mul
      (hT.comp ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))

theorem carries_iff (K : Set ℂ) (d : Fin n → ℂ) (S T : ℂ → ℂ) (a : ℝ) :
    Carries (k := k) K d S T a ↔ ∃ z ∈ C (k := k) (n := n) K, (a, z) ∈ E d S T := by
  constructor
  · rintro ⟨v, hv, ⟨W, hW, hd⟩, ⟨P, hP, hA⟩, ⟨Q, hQ, hB⟩⟩
    exact ⟨(v, W, P, Q), ⟨fun j _ => hv j, hW, hP, hQ⟩, hd, hA, hB⟩
  · rintro ⟨⟨v, W, P, Q⟩, ⟨hv, hW, hP, hQ⟩, hd, hA, hB⟩
    exact ⟨v, fun j => hv j (mem_univ _), ⟨W, hW, hd⟩, ⟨P, hP, hA⟩, ⟨Q, hQ, hB⟩⟩

/-- **The carried dampings form a closed set.** -/
theorem isClosed_carries (K : Set ℂ) (hK : IsCompact K) (d : Fin n → ℂ) (S T : ℂ → ℂ)
    (hS : Continuous S) (hT : Continuous T) : IsClosed {a | Carries (k := k) K d S T a} := by
  have hC : IsCompact (C (k := k) (n := n) K) :=
    (isCompact_univ_pi fun _ => hK).prod
      ((isCompact_stoch _).prod ((isCompact_stoch _).prod (isCompact_stoch _)))
  have : CompactSpace (C (k := k) (n := n) K) := isCompact_iff_compactSpace.mp hC
  have hcl : IsClosed {p : ℝ × C (k := k) (n := n) K | ((p.1, p.2.1) : ℝ × Z k n) ∈ E d S T} :=
    (isClosed_E d S T hS hT).preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have := isClosedMap_fst_of_compactSpace _ hcl
  convert this using 1
  ext a
  constructor
  · intro h
    obtain ⟨z, hz, hE⟩ := (carries_iff K d S T a).mp h
    exact ⟨(a, ⟨z, hz⟩), hE, rfl⟩
  · rintro ⟨⟨b, ⟨z, hz⟩⟩, hE, rfl⟩
    exact (carries_iff K d S T b).mpr ⟨z, hz, hE⟩

/-- **A length-keeping pair cannot be carried past `a = 1`** once some preparation is not `0`. -/
theorem carries_le_one (K : Set ℂ) (d : Fin n → ℂ) (S T : ℂ → ℂ) (hS : ∀ z, ‖S z‖ = ‖z‖)
    (i₀ : Fin n) (hd : d i₀ ≠ 0) (a : ℝ) (ha : 0 ≤ a) (h : Carries (k := k) K d S T a) :
    a ≤ 1 := by
  obtain ⟨v, -, ⟨W, hW, hdW⟩, ⟨P, hP, hA⟩, -⟩ := h
  -- a convex combination is no longer than the longest state
  have hk : Nonempty (Fin k) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    apply hd; rw [hdW i₀]; exact Finset.sum_of_isEmpty _
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) Finset.univ_nonempty
  have comb : ∀ (w : Fin k → ℝ), (∀ l, 0 ≤ w l) → ∑ l, w l = 1 →
      ‖∑ l, (w l : ℂ) * v l‖ ≤ ‖v j₀‖ := by
    intro w hw0 hw1
    calc ‖∑ l, (w l : ℂ) * v l‖ ≤ ∑ l, ‖(w l : ℂ) * v l‖ := norm_sum_le _ _
      _ = ∑ l, w l * ‖v l‖ := by
          congr 1; ext l; rw [norm_mul, norm_real, Real.norm_of_nonneg (hw0 l)]
      _ ≤ ∑ l, w l * ‖v j₀‖ :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hj₀ l (Finset.mem_univ l)) (hw0 l)
      _ = ‖v j₀‖ := by rw [← Finset.sum_mul, hw1, one_mul]
  have hpos : 0 < ‖v j₀‖ := by
    have := comb (W i₀) (hW i₀).1 (hW i₀).2
    rw [← hdW i₀] at this
    exact lt_of_lt_of_le (norm_pos_iff.mpr hd) this
  have := comb (P j₀) (hP j₀).1 (hP j₀).2
  rw [← hA j₀, norm_mul, norm_real, Real.norm_of_nonneg ha, hS] at this
  nlinarith

/-- **An extremal carrier exists:** if some damping in `[0, ∞)` is carried, there is a largest
carried damping, and a model attains it. -/
theorem exists_extremal (K : Set ℂ) (hK : IsCompact K) (d : Fin n → ℂ) (S T : ℂ → ℂ)
    (hS : Continuous S) (hT : Continuous T) (hSn : ∀ z, ‖S z‖ = ‖z‖)
    (i₀ : Fin n) (hd : d i₀ ≠ 0) (a₀ : ℝ) (ha₀ : 0 ≤ a₀) (h₀ : Carries (k := k) K d S T a₀) :
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ Carries (k := k) K d S T a ∧
      ∀ b, 0 ≤ b → Carries (k := k) K d S T b → b ≤ a := by
  set s := {a | Carries (k := k) K d S T a} ∩ Ici 0
  have hcl : IsClosed s := (isClosed_carries K hK d S T hS hT).inter isClosed_Ici
  have hne : s.Nonempty := ⟨a₀, h₀, ha₀⟩
  have hbdd : BddAbove s := ⟨1, fun b hb => carries_le_one K d S T hSn i₀ hd b hb.2 hb.1⟩
  have hmem := hcl.csSup_mem hne hbdd
  refine ⟨sSup s, hmem.2, carries_le_one K d S T hSn i₀ hd _ hmem.2 hmem.1, hmem.1, ?_⟩
  intro b hb hc
  exact le_csSup hbdd ⟨hc, hb⟩

/-- **The memory pair:** `S v = v̄`, `T v = ω·v̄` with `|ω| = 1`. If `k` states in a compact
region carry a nonzero preparation at some damping, an extremal `k`-state carrier exists. -/
theorem memory_pair (K : Set ℂ) (hK : IsCompact K) (d : Fin n → ℂ) (ω : ℂ) (i₀ : Fin n)
    (hd : d i₀ ≠ 0) (a₀ : ℝ) (ha₀ : 0 ≤ a₀)
    (h₀ : Carries (k := k) K d (fun v => (starRingEnd ℂ) v) (fun v => ω * (starRingEnd ℂ) v) a₀) :
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧
      Carries (k := k) K d (fun v => (starRingEnd ℂ) v) (fun v => ω * (starRingEnd ℂ) v) a ∧
      ∀ b, 0 ≤ b →
        Carries (k := k) K d (fun v => (starRingEnd ℂ) v) (fun v => ω * (starRingEnd ℂ) v) b →
          b ≤ a :=
  exists_extremal K hK d _ _ continuous_conj (continuous_const.mul continuous_conj)
    (fun z => by simp) i₀ hd a₀ ha₀ h₀

end ObeliskV6.Analysis.Information.MemoryExtremal
