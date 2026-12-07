import ObeliskV6.Analysis.V1.StateLaw

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Coverage.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# T16: cut windows cover every moment (G28)

The added condition, stated rather than assumed (G28 was closed without a ruling): only finitely
many moments between some earlier moment and `s` have a different L1 value from `s`.

Note: a moment with nothing before it lies in no window, because a window `(t′, t]` excludes its
start. This is consistent with "a reading requires time" (S28 item 2).
-/

namespace ObeliskV1

/-- **T16.** Every moment `s` that has an earlier moment ends a window on which L1 is constant,
provided L1 differs from its value at `s` at only finitely many moments in between. -/
theorem window_cover {M : Type*} [LinearOrder M] (L : M → Bool) (s u : M) (hu : u < s)
    (hfin : {r | u < r ∧ r ≤ s ∧ L r ≠ L s}.Finite) :
    ∃ W : Window M, W.stop = s ∧ ∀ r, W.Mem r → L r = L s := by
  set F := {r | u < r ∧ r ≤ s ∧ L r ≠ L s} with hF
  rcases F.eq_empty_or_nonempty with hE | hne
  · refine ⟨⟨u, s, hu⟩, rfl, fun r hr => ?_⟩
    by_contra h
    have : r ∈ F := ⟨hr.1, hr.2, h⟩
    rw [hE] at this; exact this
  · obtain ⟨m, hmF, hmax⟩ := hfin.exists_maximal hne
    have hms : m < s := lt_of_le_of_ne hmF.2.1 (fun h => hmF.2.2 (by rw [h]))
    refine ⟨⟨m, s, hms⟩, rfl, fun r hr => ?_⟩
    by_contra h
    have hrF : r ∈ F := ⟨lt_trans hmF.1 hr.1, hr.2, h⟩
    exact absurd (hmax hrF (le_of_lt hr.1)) (not_le.mpr hr.1)

end ObeliskV1
