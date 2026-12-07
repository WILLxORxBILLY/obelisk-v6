import Obelisk.Research

/-!
# Deep pass, wave 1, lens L05 (shared-state coordination, stigmergy)

PROPOSED research only. NOTHING here is Obelisk theory.

* `Dr : ClosureOperator (Set Point)` is an ADDED hypothesis: a hull-type drawing rule for the state
  space (extensive, monotone, idempotent). The drawing rule stays open (§12; S50). Convex hull is one
  instance (`hull_is_instance`).
* The state space of a configuration of places `X` is ADDED as `drawn Dr X := Dr (X ∪ cone)`, so the
  cone is always enclosed (A5).
* `Rsp` (a monotone response of the content's next places to the drawn state space) is ADDED.
  No driving law is selected (S27): every result holds for every such rule and response.
-/

namespace Obelisk.Deep.Stigmergy

open MeasureTheory Obelisk

noncomputable section

/-- ADDED: the state space drawn by a hull-type rule around the cone and the places `X`. -/
def drawn (Dr : ClosureOperator (Set Point)) (X : Set Point) : Set Point := Dr (X ∪ cone)

/-- Enclosure: every place in `X` lies inside the state space drawn around `Y`. -/
def Encloses (Dr : ClosureOperator (Set Point)) (Y X : Set Point) : Prop := X ⊆ drawn Dr Y

/-- The gap of the drawn state space (as `StateSpace.residualVolume`, real-valued). -/
def gapOf (Dr : ClosureOperator (Set Point)) (X : Set Point) : ℝ :=
  (volume (drawn Dr X)).toReal - Real.pi / 3

/-- Convex hull is one hull-type rule (a candidate, not selected). -/
def hull_is_instance : ClosureOperator (Set Point) := convexHull ℝ

theorem drawn_subset_of_encloses (Dr : ClosureOperator (Set Point)) {X Y : Set Point}
    (h : Encloses Dr Y X) : drawn Dr X ⊆ drawn Dr Y := by
  unfold drawn
  have h1 : X ∪ cone ⊆ Dr (Y ∪ cone) :=
    Set.union_subset h (fun p hp => Dr.le_closure (Y ∪ cone) (Set.mem_union_right Y hp))
  exact (Dr.le_closure_iff).1 h1

/-- **Trace persistence.** If the later state space still encloses every earlier place, the gap
cannot have shrunk. -/
theorem no_shrink_of_encloses (Dr : ClosureOperator (Set Point)) {X Y : Set Point}
    (h : Encloses Dr Y X) (hY : volume (drawn Dr Y) ≠ ⊤) : gapOf Dr X ≤ gapOf Dr Y := by
  unfold gapOf
  have := ENNReal.toReal_mono hY (measure_mono (drawn_subset_of_encloses Dr h))
  linarith

/-- **Shrink needs erasure.** If the gap shrank from `X` to `Y`, some place occupied in `X` lies
outside the state space drawn around `Y`. -/
theorem shrink_needs_erasure (Dr : ClosureOperator (Set Point)) {X Y : Set Point}
    (hY : volume (drawn Dr Y) ≠ ⊤) (hshrink : gapOf Dr Y < gapOf Dr X) :
    ∃ p ∈ X, p ∉ drawn Dr Y := by
  by_contra hno
  push_neg at hno
  exact absurd (no_shrink_of_encloses Dr (fun p hp => hno p hp) hY) (not_le.mpr hshrink)

/-- **Erased-volume bound.** The gap shrinks by at most the volume of the earlier state space that
the later one no longer encloses. -/
theorem shrink_le_erased (Dr : ClosureOperator (Set Point)) (X Y : Set Point)
    (hX : volume (drawn Dr X) ≠ ⊤) (hY : volume (drawn Dr Y) ≠ ⊤) :
    gapOf Dr X - gapOf Dr Y ≤ (volume (drawn Dr X \ drawn Dr Y)).toReal := by
  have hd : volume (drawn Dr X \ drawn Dr Y) ≠ ⊤ :=
    ne_top_of_le_ne_top hX (measure_mono Set.diff_subset)
  have key : volume (drawn Dr X) ≤ volume (drawn Dr Y) + volume (drawn Dr X \ drawn Dr Y) := by
    calc volume (drawn Dr X) ≤ volume (drawn Dr Y ∪ (drawn Dr X \ drawn Dr Y)) :=
          measure_mono (fun x hx => by
            by_cases hb : x ∈ drawn Dr Y
            · exact Or.inl hb
            · exact Or.inr ⟨hx, hb⟩)
      _ ≤ _ := measure_union_le _ _
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hY, hd⟩) key
  rw [ENNReal.toReal_add hY hd] at r
  unfold gapOf
  linarith

/-- **Sedimentary histories.** If each state space encloses all places of the one before
(traces are never erased), the gap never decreases along the history. -/
theorem sedimentary_gap_monotone (Dr : ClosureOperator (Set Point)) (X : ℕ → Set Point)
    (hfin : ∀ k, volume (drawn Dr (X k)) ≠ ⊤) (hsed : ∀ k, Encloses Dr (X (k + 1)) (X k)) :
    Monotone (fun k => gapOf Dr (X k)) :=
  monotone_nat_of_le_succ (fun k => no_shrink_of_encloses Dr (hsed k) (hfin (k + 1)))

/-- …so under every admissible normalization, every window of a sedimentary history has L3 ≤ 0. -/
theorem sedimentary_L3_nonpos (Dr : ClosureOperator (Set Point)) (X : ℕ → Set Point)
    (hfin : ∀ k, volume (drawn Dr (X k)) ≠ ⊤) (hsed : ∀ k, Encloses Dr (X (k + 1)) (X k))
    (n : Normalization) {i j : ℕ} (hij : i ≤ j) :
    n.toFun (gapOf Dr (X i) - gapOf Dr (X j)) ≤ 0 := by
  have hm := sedimentary_gap_monotone Dr X hfin hsed hij
  have h0 : gapOf Dr (X i) - gapOf Dr (X j) ≤ 0 := by simp only at hm; linarith
  rcases h0.lt_or_eq with hlt | heq
  · exact ((n.neg_iff _).2 hlt).le
  · rw [heq, n.map_zero]

/-- The same, stated on the State Law's own window data: a window whose two records show the gaps
of moments `i ≤ j` of a sedimentary history reads L3 ≤ 0. -/
theorem sedimentary_window_L3_nonpos {M Ax : Type*} [LinearOrder M]
    (Dr : ClosureOperator (Set Point)) (X : ℕ → Set Point)
    (hfin : ∀ k, volume (drawn Dr (X k)) ≠ ⊤) (hsed : ∀ k, Encloses Dr (X (k + 1)) (X k))
    (n : Normalization) {i j : ℕ} (hij : i ≤ j) (W : WindowData M Ax)
    (h0 : W.gapStart = some (gapOf Dr (X i))) (h1 : W.gapStop = some (gapOf Dr (X j)))
    {y : ℝ} (hy : W.L3 n = some y) : y ≤ 0 := by
  obtain ⟨r, hr, hry⟩ := (W.L3_eq_some_iff n y).1 hy
  have : r = gapOf Dr (X i) - gapOf Dr (X j) := by
    simp only [WindowData.rawChange, h0, h1, Option.some.injEq] at hr
    exact hr.symm
  rw [← hry, this]
  exact sedimentary_L3_nonpos Dr X hfin hsed n hij

/-- **Buried places are silent.** Places already inside the state space drawn around the rest
change neither the state space nor (hence) the gap: they leave no trace in the shared medium. -/
theorem buried_silent (Dr : ClosureOperator (Set Point)) {Xh Xr : Set Point}
    (h : Encloses Dr Xr Xh) : drawn Dr (Xh ∪ Xr) = drawn Dr Xr := by
  apply le_antisymm
  · apply drawn_subset_of_encloses
    exact Set.union_subset h (fun p hp => Dr.le_closure _ (Set.mem_union_left cone hp))
  · exact Dr.monotone (Set.union_subset_union_left cone Set.subset_union_right)

/-- **Screening corollary.** If each cluster's next places depend on the rest only through the
drawn state space (ADDED: `next`), a buried cluster cannot change any other cluster's next step. -/
theorem buried_cannot_steer (Dr : ClosureOperator (Set Point))
    (next : Set Point → Set Point → Set Point) (own : Set Point) {Xh Xr : Set Point}
    (h : Encloses Dr Xr Xh) : next own (drawn Dr (Xh ∪ Xr)) = next own (drawn Dr Xr) := by
  rw [buried_silent Dr h]

/-! ## Stigmergic closure: a self-consistent shared state space (Tarski) -/

/-- ADDED: the step "draw the state space, then respond to it", for a monotone response `Rsp`. -/
def stepMap (Dr : ClosureOperator (Set Point)) (Rsp : Set Point →o Set Point) :
    Set Point →o Set Point where
  toFun X := Rsp (drawn Dr X)
  monotone' := fun _ _ h => Rsp.monotone (Dr.monotone (Set.union_subset_union_left cone h))

/-- **A self-consistent configuration exists**: the least fixed point of the step. -/
theorem stigmergic_fixed_point (Dr : ClosureOperator (Set Point)) (Rsp : Set Point →o Set Point) :
    stepMap Dr Rsp (OrderHom.lfp (stepMap Dr Rsp)) = OrderHom.lfp (stepMap Dr Rsp) :=
  OrderHom.map_lfp _

/-- Every stage of the build from nothing lies inside the least self-consistent configuration. -/
theorem build_le_lfp (f : Set Point →o Set Point) (k : ℕ) : (⇑f)^[k] ∅ ≤ OrderHom.lfp f := by
  induction k with
  | zero => exact Set.empty_subset _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc f ((⇑f)^[k] ∅) ≤ f (OrderHom.lfp f) := f.monotone ih
      _ = OrderHom.lfp f := OrderHom.map_lfp f

/-- **Monotone stigmergy only grows the gap.** Along the build from nothing under a monotone
response, the gap never decreases: every reading along it has L3 ≤ 0. -/
theorem build_gap_monotone (Dr : ClosureOperator (Set Point)) (Rsp : Set Point →o Set Point)
    (hfin : ∀ k, volume (drawn Dr ((⇑(stepMap Dr Rsp))^[k] ∅)) ≠ ⊤) :
    Monotone (fun k => gapOf Dr ((⇑(stepMap Dr Rsp))^[k] ∅)) := by
  have hmono : Monotone (fun k => (⇑(stepMap Dr Rsp))^[k] ∅) :=
    Monotone.monotone_iterate_of_le_map (stepMap Dr Rsp).monotone (Set.empty_subset _)
  intro i j hij
  apply no_shrink_of_encloses Dr _ (hfin j)
  intro p hp
  exact Dr.le_closure _ (Set.mem_union_left cone (hmono hij hp))

/-- …and is capped by the gap of the least self-consistent configuration. -/
theorem build_gap_le_lfp (Dr : ClosureOperator (Set Point)) (Rsp : Set Point →o Set Point)
    (hfin : volume (drawn Dr (OrderHom.lfp (stepMap Dr Rsp))) ≠ ⊤) (k : ℕ) :
    gapOf Dr ((⇑(stepMap Dr Rsp))^[k] ∅) ≤ gapOf Dr (OrderHom.lfp (stepMap Dr Rsp)) := by
  apply no_shrink_of_encloses Dr _ hfin
  intro p hp
  exact Dr.le_closure _ (Set.mem_union_left cone (build_le_lfp _ k hp))

end

#print axioms shrink_needs_erasure
#print axioms shrink_le_erased
#print axioms sedimentary_window_L3_nonpos
#print axioms buried_cannot_steer
#print axioms stigmergic_fixed_point
#print axioms build_gap_monotone
#print axioms build_gap_le_lfp

end Obelisk.Deep.Stigmergy
