import ObeliskV6.Bridges.PairingDiagramLinear

/-!
# Syntactic normalization of arbitrary vacuum terms

Lean core only. **Forced normal-ordering reduction (no new choice):** cap-before-cup reduction of vacuum terms in `PairingIsingDiagramSyntax` using only loop, snake, and disjoint moves.

Cap/cup normal ordering uses only bubbles, snakes, and the disjoint planar
moves. Thus general terms out of zero reduce to finite sums of cup words,
before imposing any Ising kernel relation or using any representation.
-/

namespace ObeliskV6.Bridges.PairingDiagramVacuum

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open Obelisk.Readings.Pairing.PairingIsing.Diagrams
open ObeliskV6.Bridges.PairingDiagramNormalForm
open ObeliskV6.Bridges.PairingDiagramLinear

local infix:50 " ≈ₚ " => Related

theorem cap_insert_same {m : Nat} (i : Fin (2 * m + 1)) (w : CupWord m) :
    Related (.comp (.cap (2 * m) i) (term (.insert i w))) (.scale delta (term w)) := by
  calc
    .comp (.cap (2 * m) i) (term (.insert i w))
        ≈ₚ .comp (.comp (.cap (2 * m) i) (.cup (2 * m) i)) (term w) :=
          Related.symm (Related.comp_assoc _ _ _)
    _ ≈ₚ .comp (.scale delta (.identity (2 * m))) (term w) :=
      Related.comp_congr (Related.bubble _ _) (Related.refl _)
    _ ≈ₚ .scale delta (.comp (.identity (2 * m)) (term w)) :=
      Related.comp_scale_left _ _ _
    _ ≈ₚ .scale delta (term w) := Related.scale_congr _ (Related.identity_left _)

private theorem cap_insert_identity {m : Nat} (i j : Fin (2 * m + 1))
    (h : Related (.comp (.cap (2 * m) i) (.cup (2 * m) j)) (.identity (2 * m)))
    (w : CupWord m) :
    Related (.comp (.cap (2 * m) i) (term (.insert j w))) (.scale 1 (term w)) := by
  exact Related.trans (Related.symm (Related.comp_assoc _ _ _))
    (Related.trans (Related.comp_congr h (Related.refl _))
      (Related.trans (Related.identity_left _) (Related.symm (Related.scale_one _))))

/-- One cap on a cup word leaves a cup word and its explicit loop coefficient. -/
theorem cap_word (m : Nat) (i : Fin (2 * m + 1)) (w : CupWord (m + 1)) :
    ∃ (a : Scalar) (v : CupWord m),
      Related (.comp (.cap (2 * m) i) (term w)) (.scale a (term v)) := by
  induction m with
  | zero =>
    cases w with
    | insert s tail =>
      have hs : s = i := by apply Fin.ext; omega
      subst s
      exact ⟨delta, tail, cap_insert_same i tail⟩
  | succ m ih =>
    cases w with
    | insert s tail =>
      by_cases his : i = s
      · subst i
        exact ⟨delta, tail, cap_insert_same s tail⟩
      by_cases hright : i.val = s.val + 1
      · let j : Fin (2 * m + 2) := ⟨s.val, by omega⟩
        have hi : i = j.succ := by apply Fin.ext; exact hright
        have hs : s = j.castSucc := Fin.ext rfl
        refine ⟨1, tail, cap_insert_identity i s ?_ tail⟩
        rw [hi, hs]
        exact Related.snake_right (2 * m + 1) j
      by_cases hleft : i.val + 1 = s.val
      · let j : Fin (2 * m + 2) := ⟨i.val, by omega⟩
        have hi : i = j.castSucc := Fin.ext rfl
        have hs : s = j.succ := by apply Fin.ext; dsimp [j]; omega
        refine ⟨1, tail, cap_insert_identity i s ?_ tail⟩
        rw [hi, hs]
        exact Related.snake_left (2 * m + 1) j
      have hne : i.val ≠ s.val := fun h => his (Fin.ext h)
      by_cases hbefore : i.val < s.val
      · let i₀ : Fin (2 * m + 1) := ⟨i.val, by omega⟩
        let s₀ : Fin (2 * m + 1) := ⟨s.val - 2, by omega⟩
        have hi : i = keepIndex i₀ := Fin.ext rfl
        have hs : s = shiftIndex s₀ := by apply Fin.ext; dsimp [s₀, shiftIndex]; omega
        have horder : i₀.val ≤ s₀.val := by dsimp [i₀, s₀]; omega
        obtain ⟨a, v, hv⟩ := ih i₀ tail
        refine ⟨a, .insert s₀ v, ?_⟩
        have hmix := Related.mixed_left (2 * m) i₀ s₀ horder
        rw [← hi, ← hs] at hmix
        exact Related.trans (Related.symm (Related.comp_assoc _ _ _))
          (Related.trans (Related.comp_congr hmix (Related.refl _))
            (Related.trans (Related.comp_assoc _ _ _)
              (Related.trans (Related.comp_congr (Related.refl _) hv)
                (Related.comp_scale_right _ _ _))))
      · let i₀ : Fin (2 * m + 1) := ⟨i.val - 2, by omega⟩
        let s₀ : Fin (2 * m + 1) := ⟨s.val, by omega⟩
        have hi : i = shiftIndex i₀ := by apply Fin.ext; dsimp [i₀, shiftIndex]; omega
        have hs : s = keepIndex s₀ := Fin.ext rfl
        have horder : s₀.val ≤ i₀.val := by dsimp [s₀, i₀]; omega
        obtain ⟨a, v, hv⟩ := ih i₀ tail
        refine ⟨a, .insert s₀ v, ?_⟩
        have hmix := Related.mixed_right (2 * m) s₀ i₀ horder
        rw [← hi, ← hs] at hmix
        exact Related.trans (Related.symm (Related.comp_assoc _ _ _))
          (Related.trans (Related.comp_congr hmix (Related.refl _))
            (Related.trans (Related.comp_assoc _ _ _)
              (Related.trans (Related.comp_congr (Related.refl _) hv)
                (Related.comp_scale_right _ _ _))))

theorem cup_sum (m : Nat) (i : Fin (2 * m + 1)) (c : CupCombination m) :
    ∃ d : CupCombination (m + 1),
      Related (.comp (.cup (2 * m) i) (sumTerms c)) (sumTerms d) := by
  refine ⟨c.map (fun (a, w) => (a, CupWord.insert i w)), ?_⟩
  have h := comp_weightedSum (.cup (2 * m) i) term c
  simpa only [sumTerms, weightedSum, List.map_map, Function.comp_def, term_insert] using h

theorem cap_sum (m : Nat) (i : Fin (2 * m + 1)) (c : CupCombination (m + 1)) :
    ∃ d : CupCombination m,
      Related (.comp (.cap (2 * m) i) (sumTerms c)) (sumTerms d) := by
  induction c with
  | nil => exact ⟨[], Related.comp_zero_right _⟩
  | cons aw c ih =>
    rcases aw with ⟨a, w⟩
    obtain ⟨b, v, hv⟩ := cap_word m i w
    obtain ⟨d, hd⟩ := ih
    refine ⟨(a * b, v) :: d, ?_⟩
    exact Related.trans (Related.comp_add_right _ _ _)
      (Related.add_congr
        (Related.trans (Related.comp_scale_right _ _ _)
          (Related.trans (Related.scale_congr a hv) (Related.scale_scale _ _ _))) hd)

def castTarget {n m k : Nat} (h : m = k) (t : Term n m) : Term n k := h ▸ t

/-- An intermediate result may be zero, including at an odd output count. -/
def IsCupSum {n : Nat} (t : Term 0 n) : Prop :=
  Related t (.zero 0 n) ∨
    ∃ (m : Nat) (h : 2 * m = n) (c : CupCombination m),
      Related t (castTarget h (sumTerms c))

theorem isCupSum_related {n : Nat} {t s : Term 0 n}
    (ht : IsCupSum t) (h : Related s t) : IsCupSum s := by
  rcases ht with hz | ⟨m, hm, c, hc⟩
  · exact Or.inl (Related.trans h hz)
  · exact Or.inr ⟨m, hm, c, Related.trans h hc⟩

theorem isCupSum_sum {m : Nat} (c : CupCombination m) : IsCupSum (sumTerms c) :=
  Or.inr ⟨m, rfl, c, Related.refl _⟩

theorem isCupSum_add {n : Nat} {t s : Term 0 n}
    (ht : IsCupSum t) (hs : IsCupSum s) : IsCupSum (.add t s) := by
  rcases ht with hz | ⟨m, hm, c, hc⟩
  · exact isCupSum_related hs
      (Related.trans (Related.add_congr hz (Related.refl _)) (Related.zero_add _))
  · rcases hs with hz | ⟨k, hk, d, hd⟩
    · exact isCupSum_related (Or.inr ⟨m, hm, c, hc⟩)
        (Related.trans (Related.add_congr (Related.refl _) hz) (add_zero _))
    · have hmk : m = k := by omega
      subst k
      subst n
      exact Or.inr ⟨m, rfl, c ++ d,
        Related.trans (Related.add_congr hc hd) (Related.symm (sumTerms_append c d))⟩

theorem isCupSum_scale {n : Nat} (a : Scalar) {t : Term 0 n}
    (ht : IsCupSum t) : IsCupSum (.scale a t) := by
  rcases ht with hz | ⟨m, hm, c, hc⟩
  · exact Or.inl (Related.trans (Related.scale_congr a hz) (Related.scale_zero_term a))
  · subst n
    exact Or.inr ⟨m, rfl, scaleCombination a c,
      Related.trans (Related.scale_congr a hc) (sumTerms_scale a c)⟩

theorem isCupSum_cup (n : Nat) (i : Fin (n + 1)) {t : Term 0 n}
    (ht : IsCupSum t) : IsCupSum (.comp (.cup n i) t) := by
  rcases ht with hz | ⟨m, hm, c, hc⟩
  · exact Or.inl (Related.trans (Related.comp_congr (Related.refl _) hz)
      (Related.comp_zero_right _))
  · subst n
    obtain ⟨d, hd⟩ := cup_sum m i c
    exact Or.inr ⟨m + 1, rfl, d,
      Related.trans (Related.comp_congr (Related.refl _) hc) hd⟩

theorem isCupSum_cap (n : Nat) (i : Fin (n + 1)) {t : Term 0 (n + 2)}
    (ht : IsCupSum t) : IsCupSum (.comp (.cap n i) t) := by
  rcases ht with hz | ⟨m, hm, c, hc⟩
  · exact Or.inl (Related.trans (Related.comp_congr (Related.refl _) hz)
      (Related.comp_zero_right _))
  · cases m with
    | zero => omega
    | succ m =>
      have hn : n = 2 * m := by omega
      subst n
      obtain ⟨d, hd⟩ := cap_sum m i c
      exact Or.inr ⟨m, rfl, d,
        Related.trans (Related.comp_congr (Related.refl _) hc) hd⟩

/-- Arbitrary diagram expressions preserve syntactically normalized vacuum sums. -/
theorem applyTerm_normalize {n m : Nat} (d : Term n m) (u : Term 0 n)
    (hu : IsCupSum u) : IsCupSum (.comp d u) := by
  induction d with
  | identity n => exact isCupSum_related hu (Related.identity_left _)
  | cup n i => exact isCupSum_cup n i hu
  | cap n i => exact isCupSum_cap n i hu
  | comp d e ihd ihe =>
    exact isCupSum_related (ihd (.comp e u) (ihe u hu)) (Related.comp_assoc _ _ _)
  | zero n m => exact Or.inl (Related.comp_zero_left _)
  | add d e ihd ihe =>
    exact isCupSum_related (isCupSum_add (ihd u hu) (ihe u hu))
      (Related.comp_add_left _ _ _)
  | scale a d ih =>
    exact isCupSum_related (isCupSum_scale a (ih u hu)) (Related.comp_scale_left _ _ _)

theorem term_normalize {n : Nat} (t : Term 0 n) : IsCupSum t := by
  have hinit : IsCupSum (.identity 0) :=
    Or.inr ⟨0, rfl, [(1, CupWord.empty)], term_sumTerms_single CupWord.empty⟩
  have h := applyTerm_normalize t (.identity 0) hinit
  exact isCupSum_related h (Related.symm (Related.identity_right t))

/-- Every even vacuum term has an actual finite cup-word expansion. -/
theorem vacuum_normalize (m : Nat) (t : Term 0 (2 * m)) :
    ∃ c : CupCombination m, Related t (sumTerms c) := by
  rcases term_normalize t with hz | ⟨k, hk, c, hc⟩
  · exact ⟨[], hz⟩
  · have hkm : k = m := by omega
    subst k
    exact ⟨c, hc⟩

/-- The planar presentation has no nonzero vacuum terms with odd endpoint count. -/
theorem vacuum_odd_zero (m : Nat) (t : Term 0 (2 * m + 1)) :
    Related t (.zero 0 (2 * m + 1)) := by
  rcases term_normalize t with hz | ⟨k, hk, c, hc⟩
  · exact hz
  · omega

theorem applyCupWord_normalize (m k : Nat) (d : Term (2 * m) (2 * k))
    (w : CupWord m) :
    ∃ c : CupCombination k, Related (.comp d (term w)) (sumTerms c) :=
  vacuum_normalize k (.comp d (term w))

end ObeliskV6.Bridges.PairingDiagramVacuum
