import Obelisk.Deep.Breakthrough

/-!
# W4 attack on D02 (G6.lean). Scratch file, PROPOSED research only, NOT Obelisk theory.

Purpose: show that the order law, the shallow = light-releasable equivalence and the release
distance theorem of G6 use no Obelisk geometry at all. Each holds for an arbitrary set function /
arbitrary "carves" predicate, so they are combinatorial facts about any finite coverage, not
results about the cone, the pairing or the dual interior.
-/

namespace Obelisk.Deep2.D02Attack

open scoped ENNReal Classical

/-- **Order law is telescoping.** For ANY set function `D` with finite values and ANY
marginal `L` satisfying `D (insert p R) = D R + L p R`, the two orders give the same total.
(G6's `order_total` is this with `D` = carved volume and `L` = `lev`, via `carved_insert`.) -/
theorem order_total_generic {β : Type*} (D : Set β → ℝ≥0∞) (L : β → Set β → ℝ≥0∞)
    (hD : ∀ p R, D (insert p R) = D R + L p R) (hfin : ∀ R, D R ≠ ⊤) (c d : β) (R : Set β) :
    L c (insert d R) + L d R = L d (insert c R) + L c R := by
  have h1 := hD c (insert d R)
  have h2 := hD d R
  have h3 := hD d (insert c R)
  have h4 := hD c R
  have hcomm : insert c (insert d R) = insert d (insert c R) := Set.insert_comm c d R
  have e : D R + (L d R + L c (insert d R)) = D R + (L c R + L d (insert c R)) := by
    rw [← add_assoc, ← add_assoc, ← h2, ← h4, ← h1, ← h3, hcomm]
  have := (ENNReal.add_right_inj (hfin R)).mp e
  rw [add_comm (L c (insert d R)), add_comm (L d (insert c R)), this]

/-- **Shallow = light-releasable, for any predicate.** With `P c` meaning "c carves the place",
the weight of the carvers is below `t` iff some subset of weight below `t` contains every
carver. No geometry enters. -/
theorem shallow_iff_light_generic {Ct : Type*} (w : Ct → ℝ≥0∞) (s : Finset Ct) (P : Ct → Prop)
    (t : ℝ≥0∞) :
    ∑ c ∈ s.filter P, w c < t ↔
      ∃ J ⊆ s, ∑ c ∈ J, w c < t ∧ ∀ c ∈ s \ J, ¬ P c := by
  constructor
  · intro h
    refine ⟨s.filter P, Finset.filter_subset _ _, h, fun c hc => ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_filter] at hc
    exact fun hp => hc.2 ⟨hc.1, hp⟩
  · rintro ⟨J, -, hJ, hout⟩
    refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset ?_) hJ
    intro c hc
    rw [Finset.mem_filter] at hc
    by_contra hcJ
    exact hout c (Finset.mem_sdiff.mpr ⟨hc.1, hcJ⟩) hc.2

/-- **Release distance, for any predicate on places.** If each step changes at most one
element's place, the number of elements whose place satisfies an arbitrary predicate `Q`
falls by at most one per step. G6's `release_distance` is this with `Q` = "carves q". -/
theorem release_distance_generic {Ct β : Type*} (Q : β → Prop) (s : ℕ → Finset Ct)
    (pl : ℕ → Ct → β) (a : ℕ → Ct)
    (hstep : ∀ i, ∀ c ∈ s i, c ≠ a i → c ∈ s (i + 1) ∧ pl (i + 1) c = pl i c) (n : ℕ) :
    ((s 0).filter (fun c => Q (pl 0 c))).card ≤ ((s n).filter (fun c => Q (pl n c))).card + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : (s n).filter (fun c => Q (pl n c)) ⊆
        insert (a n) ((s (n + 1)).filter (fun c => Q (pl (n + 1) c))) := by
      intro c hc
      rw [Finset.mem_insert]
      by_cases hca : c = a n
      · exact Or.inl hca
      · right
        rw [Finset.mem_filter] at hc ⊢
        obtain ⟨h1, h2⟩ := hstep n c hc.1 hca
        exact ⟨h1, by rw [h2]; exact hc.2⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega

#print axioms order_total_generic
#print axioms shallow_iff_light_generic
#print axioms release_distance_generic

end Obelisk.Deep2.D02Attack
