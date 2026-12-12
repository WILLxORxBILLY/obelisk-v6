import ObeliskV6.Analysis.Substrate.RegionCompact

/-!
# The automorphisms of the closed region fixing the unit form a compact group

Mathlib. Continues `Analysis.Substrate.RegionCompact` (the region-keeping, unit-fixing maps form a
compact set; the automorphisms have compact closure). Here the closure step: the automorphisms
themselves form a compact set, closed under composition and inverses.

* `aut_injective`, `aut_inverse`: an automorphism of `C` fixing `e` is injective (the region is
  pointed, `C ∩ −C = {0}`), hence invertible, and its inverse is again one.
* `aut_eq_image`: `Aut = fst '' {(T, S) ∈ Preserving × Preserving : TS = ST = 1}`.
* `isCompact_aut`: **`Aut` is compact** (the pairs form a closed subset of a compact set).
* `aut_mul`, `aut_one`: `Aut` is closed under composition and contains the identity; with
  `aut_inverse` it is a compact group of linear maps of `ℝ × V`.
-/

namespace Obelisk.Substrate.RegionCompact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable (N : V → ℝ) (hcont : Continuous N) (hhom : ∀ (t : ℝ) (u : V), 0 ≤ t → N (t • u) = t * N u)
  (hpos : ∀ u : V, u ≠ 0 → 0 < N u)

omit [FiniteDimensional ℝ V] in
include hhom hpos in
theorem pointed (x : ℝ × V) (h1 : x ∈ C N) (h2 : -x ∈ C N) : x = 0 := by
  have h0 : N 0 = 0 := by simpa using hhom 0 0 le_rfl
  simp only [C, Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at h1 h2
  have hn1 : 0 ≤ N x.2 := by
    by_cases h : x.2 = 0
    · rw [h, h0]
    · exact (hpos _ h).le
  have hn2 : 0 ≤ N (-x.2) := by
    by_cases h : -x.2 = 0
    · rw [h, h0]
    · exact (hpos _ h).le
  have ha : x.1 = 0 := by linarith
  have hN : N x.2 = 0 := by linarith
  have hu : x.2 = 0 := by
    by_contra h; have := hpos _ h; linarith
  exact Prod.ext ha hu

omit [FiniteDimensional ℝ V] in
include hhom hpos in
theorem aut_injective (T : (ℝ × V) →L[ℝ] (ℝ × V)) (hT : T ∈ Aut N) : Function.Injective T := by
  have h0 : N 0 = 0 := by simpa using hhom 0 0 le_rfl
  intro x y hxy
  have hz : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h0C : (0 : ℝ × V) ∈ C N := by show N 0 ≤ 0; rw [h0]
  have e1 : x - y ∈ C N := (hT.2 _).2 (by rw [hz]; exact h0C)
  have e2 : -(x - y) ∈ C N := (hT.2 _).2 (by rw [map_neg, hz, neg_zero]; exact h0C)
  exact sub_eq_zero.mp (pointed N hhom hpos _ e1 e2)

include hhom hpos in
/-- **The inverse of an automorphism is an automorphism.** -/
theorem aut_inverse (T : (ℝ × V) →L[ℝ] (ℝ × V)) (hT : T ∈ Aut N) :
    ∃ S ∈ Aut N, T * S = 1 ∧ S * T = 1 := by
  have hinj := aut_injective N hhom hpos T hT
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective (f := (T : (ℝ × V) →ₗ[ℝ] (ℝ × V)))).mp hinj
  let L : (ℝ × V) ≃ₗ[ℝ] (ℝ × V) := LinearEquiv.ofBijective (T : (ℝ × V) →ₗ[ℝ] (ℝ × V)) ⟨hinj, hsurj⟩
  let S : (ℝ × V) →L[ℝ] (ℝ × V) := LinearMap.toContinuousLinearMap (L.symm : (ℝ × V) →ₗ[ℝ] (ℝ × V))
  have hTS : ∀ x, T (S x) = x := fun x => L.apply_symm_apply x
  have hST : ∀ x, S (T x) = x := fun x => L.symm_apply_apply x
  refine ⟨S, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · apply hinj; rw [hTS, hT.1]
  · constructor
    · intro hx; rw [hT.2]; rwa [hTS]
    · intro hx; have := (hT.2 (S x)).1 hx; rwa [hTS] at this
  · exact ContinuousLinearMap.ext fun x => hTS x
  · exact ContinuousLinearMap.ext fun x => hST x

include hhom hpos in
theorem aut_eq_image : Aut N = Prod.fst '' {p : ((ℝ × V) →L[ℝ] (ℝ × V)) × ((ℝ × V) →L[ℝ] (ℝ × V)) |
    p.1 ∈ Preserving N ∧ p.2 ∈ Preserving N ∧ p.1 * p.2 = 1 ∧ p.2 * p.1 = 1} := by
  ext T
  constructor
  · intro hT
    obtain ⟨S, hS, h1, h2⟩ := aut_inverse N hhom hpos T hT
    exact ⟨(T, S), ⟨aut_subset N hT, aut_subset N hS, h1, h2⟩, rfl⟩
  · rintro ⟨⟨T', S⟩, ⟨hT, hS, h1, h2⟩, rfl⟩
    refine ⟨hT.1, fun x => ⟨hT.2 x, fun hx => ?_⟩⟩
    have := hS.2 _ hx
    have e : S (T' x) = x := by
      have := congrArg (fun f : (ℝ × V) →L[ℝ] (ℝ × V) => f x) h2; simpa using this
    rwa [e] at this

include hcont hhom hpos in
/-- **The automorphisms of the closed region fixing the unit form a compact set.** -/
theorem isCompact_aut : IsCompact (Aut N) := by
  rw [aut_eq_image N hhom hpos]
  apply IsCompact.image _ continuous_fst
  have hP := isCompact_preserving N hcont hhom hpos
  have hPP := hP.prod hP
  refine hPP.of_isClosed_subset ?_ ?_
  · have hcl : IsClosed (Preserving N) := hP.isClosed
    have hset : {p : ((ℝ × V) →L[ℝ] (ℝ × V)) × ((ℝ × V) →L[ℝ] (ℝ × V)) |
        p.1 ∈ Preserving N ∧ p.2 ∈ Preserving N ∧ p.1 * p.2 = 1 ∧ p.2 * p.1 = 1} =
        (Prod.fst ⁻¹' Preserving N ∩ Prod.snd ⁻¹' Preserving N) ∩
          ({p | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1}) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [hset]
    exact ((hcl.preimage continuous_fst).inter (hcl.preimage continuous_snd)).inter
      ((isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
        (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const))
  · rintro ⟨T, S⟩ ⟨hT, hS, -, -⟩; exact ⟨hT, hS⟩

omit [FiniteDimensional ℝ V] in
theorem aut_mul (T S : (ℝ × V) →L[ℝ] (ℝ × V)) (hT : T ∈ Aut N) (hS : S ∈ Aut N) : T * S ∈ Aut N :=
  ⟨by simp [hS.1, hT.1], fun x => by rw [hS.2 x, hT.2 (S x)]; rfl⟩

omit [FiniteDimensional ℝ V] in
theorem aut_one : (1 : (ℝ × V) →L[ℝ] (ℝ × V)) ∈ Aut N := ⟨rfl, fun _ => Iff.rfl⟩

end Obelisk.Substrate.RegionCompact
