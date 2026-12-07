import Obelisk.Deep.Breakthrough

/-!
# PASS 2, wave 1, lens P06 (L2 meets the geometry without being computed). PROPOSED, NOT theory.

Candidates P06-L2-geometry-a / -b / -c (deep-pass-2/W1/P06-L2-geometry.md). Nothing here is
Obelisk's theory and nothing here is a ruling. No existing file is edited.

ADDED items, as they appear below:
* `gapRec`: the candidate empty-configuration rule (EC): a record at a moment whose configuration
  is empty shows no gap (S24: unexpressed content is stateless). ADDED.
* `bridge` hypotheses (L1 = 0 or known L2 = 0 ⇒ empty configuration): stated as hypotheses only.
* `ExprFlag`: the candidate S24 pairing as a flag on window data. ADDED.
* `Rest`: an agent's pattern equals its reference configuration at a moment. ADDED reading of S48.
-/

namespace Obelisk.Deep2.P06

open MeasureTheory Real Obelisk Obelisk.Deep.Breakthrough

noncomputable section

variable {Ct Ex : Type*}

/-! ## a. The empty configuration collides with the surface, and the State Law credits it -/

/-- **a1 (collision).** Under the ruled interior and the hull candidate, the empty configuration
has exactly the interior residual and the gap of a configuration lying wholly on the surface. -/
theorem empty_collides_surface (P : Placement Ct Ex) (S : Set Ex) (hS : S.Finite)
    (hsurf : ∀ e ∈ S, (P.place e).departure = 0) :
    irv (placesOf P (∅ : Set Ex)) = irv (placesOf P S) ∧
    gapOf (convexHull ℝ) (placesOf P (∅ : Set Ex)) = gapOf (convexHull ℝ) (placesOf P S) := by
  have e1 : irv (placesOf P (∅ : Set Ex)) = 0 := by
    rw [irv_eq_zero_iff]; intro e he; simp at he
  have e2 : irv (placesOf P S) = 0 := (irv_eq_zero_iff P S).2 hsurf
  have g1 : gapOf (convexHull ℝ) (placesOf P (∅ : Set Ex)) = 0 := by
    rw [gap_eq_zero_iff_hull P ∅ Set.finite_empty]; intro e he; simp at he
  have g2 : gapOf (convexHull ℝ) (placesOf P S) = 0 := (gap_eq_zero_iff_hull P S hS).2 hsurf
  exact ⟨by rw [e1, e2], by rw [g1, g2]⟩

/-- **a2 (extinction artifact).** If the empty configuration is recorded with its hull gap, a
window in which every expression ceases and some expression departed reads L3 > 0 under every
admissible normalization. -/
theorem extinction_reads_positive {M Ax : Type*} [LinearOrder M] (P : Placement Ct Ex)
    (S₀ : Set Ex) (hS₀ : S₀.Finite) (hdep : ∃ e ∈ S₀, 0 < (P.place e).departure)
    (W : WindowData M Ax) (n : Normalization)
    (h0 : W.gapStart = some (gapOf (convexHull ℝ) (placesOf P S₀)))
    (h1 : W.gapStop = some (gapOf (convexHull ℝ) (placesOf P (∅ : Set Ex)))) :
    ∃ y, W.L3 n = some y ∧ 0 < y := by
  obtain ⟨hL3, hiff⟩ := W.L3_pos_iff n _ _ h0 h1
  refine ⟨_, hL3, hiff.2 ?_⟩
  have g1 : gapOf (convexHull ℝ) (placesOf P (∅ : Set Ex)) = 0 := by
    rw [gap_eq_zero_iff_hull P ∅ Set.finite_empty]; intro e he; simp at he
  rw [g1]; exact (gap_pos_iff_hull P S₀ hS₀).2 hdep

/-- **a3 (activation artifact).** Mirror: from the empty configuration to a departing one, L3 < 0
under every admissible normalization. -/
theorem activation_reads_negative {M Ax : Type*} [LinearOrder M] (P : Placement Ct Ex)
    (S₁ : Set Ex) (hS₁ : S₁.Finite) (hdep : ∃ e ∈ S₁, 0 < (P.place e).departure)
    (W : WindowData M Ax) (n : Normalization)
    (h0 : W.gapStart = some (gapOf (convexHull ℝ) (placesOf P (∅ : Set Ex))))
    (h1 : W.gapStop = some (gapOf (convexHull ℝ) (placesOf P S₁))) :
    ∃ y, W.L3 n = some y ∧ y < 0 := by
  obtain ⟨hL3, -⟩ := W.L3_pos_iff n _ _ h0 h1
  refine ⟨_, hL3, (n.neg_iff _).2 ?_⟩
  have g0 : gapOf (convexHull ℝ) (placesOf P (∅ : Set Ex)) = 0 := by
    rw [gap_eq_zero_iff_hull P ∅ Set.finite_empty]; intro e he; simp at he
  rw [g0]; have := (gap_pos_iff_hull P S₁ hS₁).2 hdep; linarith

open Classical in
/-- ADDED (EC, candidate): a record shows a gap only for a non-empty configuration. -/
def gapRec (Dr : ClosureOperator (Set Point)) (P : Placement Ct Ex) (S : Set Ex) : Option ℝ :=
  if S.Nonempty then some (gapOf Dr (placesOf P S)) else none

theorem gapRec_empty (Dr : ClosureOperator (Set Point)) (P : Placement Ct Ex) :
    gapRec Dr P (∅ : Set Ex) = none := by
  simp [gapRec]

/-- **a4.** Under EC, a window with an empty configuration at either end record has no readable
L3, so it is never a reading. -/
theorem empty_end_unreadable {M Ax : Type*} [LinearOrder M] (Dr : ClosureOperator (Set Point))
    (P : Placement Ct Ex) (S₀ S₁ : Set Ex) (W : WindowData M Ax)
    (h0 : W.gapStart = gapRec Dr P S₀) (h1 : W.gapStop = gapRec Dr P S₁)
    (hE : ¬ S₀.Nonempty ∨ ¬ S₁.Nonempty) : ¬ W.L3Readable := by
  intro hread
  rw [WindowData.l3Readable_iff] at hread
  obtain ⟨g₀, g₁, hg0, hg1⟩ := hread
  rcases hE with h | h
  · rw [h0] at hg0; simp [gapRec, h] at hg0
  · rw [h1] at hg1; simp [gapRec, h] at hg1

/-- **a5 (no reading credits extinction).** Under EC and any dominance-respecting drawing rule, a
positive L3 needs a non-empty configuration at both records, and a shrink event: some content
ceased while other content is still expressed at the end, or a persisting content moved in. -/
theorem positive_needs_survivor {M Ax : Type*} [LinearOrder M] (Dr : ClosureOperator (Set Point))
    (hD : DomResp Dr) (P : Placement Ct Ex) (S₀ S₁ : Set Ex)
    (hfin : volume (drawn Dr (placesOf P S₁)) ≠ ⊤) (W : WindowData M Ax) (n : Normalization)
    (h0 : W.gapStart = gapRec Dr P S₀) (h1 : W.gapStop = gapRec Dr P S₁)
    {y : ℝ} (hy : W.L3 n = some y) (hpos : 0 < y) :
    S₀.Nonempty ∧ S₁.Nonempty ∧
      ((∃ c, Ceased P S₀ S₁ c) ∨ (∃ c, Persists P S₀ S₁ c ∧ Inward P S₀ S₁ c)) := by
  have hread : W.L3Readable := (W.L3_isSome_iff n).1 (by rw [hy]; simp)
  have hne₀ : S₀.Nonempty := by
    by_contra h; exact empty_end_unreadable Dr P S₀ S₁ W h0 h1 (Or.inl h) hread
  have hne₁ : S₁.Nonempty := by
    by_contra h; exact empty_end_unreadable Dr P S₀ S₁ W h0 h1 (Or.inr h) hread
  refine ⟨hne₀, hne₁, ?_⟩
  have h0' : W.gapStart = some (gapOf Dr (placesOf P S₀)) := by rw [h0]; simp [gapRec, hne₀]
  have h1' : W.gapStop = some (gapOf Dr (placesOf P S₁)) := by rw [h1]; simp [gapRec, hne₁]
  exact two_routes_window Dr hD P S₀ S₁ hfin W n h0' h1' hy hpos

/-- **a6 (H1's domain).** Under the hull candidate, H1 read over every moment forces a non-empty
configuration at every moment. -/
theorem H1_all_moments_forces_expression {M : Type*} (P : Placement Ct Ex) (S : M → Set Ex)
    (hS : ∀ s, (S s).Finite) (hH1 : ∀ s, 0 < gapOf (convexHull ℝ) (placesOf P (S s))) :
    ∀ s, (S s).Nonempty := by
  intro s
  obtain ⟨e, he, -⟩ := ((H1_iff_interior_hull P S hS).2).1 ((H1_iff_interior_hull P S hS).1.1 hH1) s
  exact ⟨e, he⟩

/-- **a6'.** With the bridge "L1 = 0 at a moment ⇒ empty configuration then" (a hypothesis), H1
read over every moment forces A to be operative at every moment. -/
theorem H1_all_moments_forces_operative {M Ax : Type*} (a : Ax) (L1 : Ax → M → Bool)
    (P : Placement Ct Ex) (S : M → Set Ex) (hS : ∀ s, (S s).Finite)
    (bridge : ∀ s, L1 a s = false → S s = ∅)
    (hH1 : ∀ s, 0 < gapOf (convexHull ℝ) (placesOf P (S s))) :
    ∀ s, L1 a s = true := by
  intro s
  by_contra h
  have hf : L1 a s = false := by simpa using h
  obtain ⟨e, he⟩ := H1_all_moments_forces_expression P S hS hH1 s
  rw [bridge s hf] at he; exact he

/-- **a7 (consistency of the repaired reading).** H1 over expressed moments holds in a history
with an unexpressed, inoperative moment that satisfies the bridge. -/
theorem H1_expressed_consistent :
    ∃ (S : ℕ → Set Unit) (L1 : Unit → ℕ → Bool),
      (∀ s, L1 () s = false → S s = ∅) ∧ L1 () 0 = false ∧
      (∀ s, (S s).Nonempty → 0 < gapOf (convexHull ℝ) (placesOf MA (S s))) := by
  refine ⟨fun s => if s = 0 then ∅ else Set.univ, fun _ s => decide (s ≠ 0), ?_, by simp, ?_⟩
  · intro s hs
    have : s = 0 := by simpa using hs
    simp [this]
  · intro s hs
    by_cases h : s = 0
    · simp [h] at hs
    · simp only [h, ite_false]; exact modelA_gap_start_hull

/-! ## b. The S24 pairing as a flag: it never fills, never detects, and sees one bit -/

/-- ADDED (candidate S24 pairing): window data disagree with the geometry when L2 is known zero
but some moment of the window has an expression, or L2 is known positive but no moment does. -/
def ExprFlag {M Ax : Type*} [LinearOrder M] (D : WindowData M Ax) (Expressed : M → Prop) : Prop :=
  (D.L2Zero ∧ ∃ s, D.W.Mem s ∧ Expressed s) ∨ (D.L2Pos ∧ ∀ s, D.W.Mem s → ¬ Expressed s)

/-- **b1 (never fills, never detects).** With L2 missing the flag is silent for every geometry:
the geometry reaches L1 only through a known L2 (§1 C02; S44 G14). -/
theorem exprFlag_none {M Ax : Type*} [LinearOrder M] (D : WindowData M Ax)
    (hL2 : D.L2 = none) (Expressed : M → Prop) : ¬ ExprFlag D Expressed := by
  rintro (⟨⟨x, hx, -⟩, -⟩ | ⟨⟨x, hx, -⟩, -⟩) <;> simp [hL2] at hx

/-- **b2 (the witness triangle).** With A fixed and L2 known, the data pass both checks exactly
when L1 = 1 on W, L2 > 0 and "some moment of W is expressed" all agree. -/
theorem triangle {M Ax : Type*} [LinearOrder M] (D : WindowData M Ax) (a : Ax)
    (ha : D.axiomA = some a) (x : L2Val) (hx : D.L2 = some x) (Expressed : M → Prop) :
    (D.WellFormed ∧ ¬ ExprFlag D Expressed) ↔
      ((D.OpThroughout ↔ 0 < (x : ℝ)) ∧ (0 < (x : ℝ) ↔ ∃ s, D.W.Mem s ∧ Expressed s)) := by
  rw [D.wellFormed_iff_agree a ha x hx]
  have hz : D.L2Zero ↔ (x : ℝ) = 0 := by
    unfold WindowData.L2Zero; simp [hx]
  have hp : D.L2Pos ↔ 0 < (x : ℝ) := by
    unfold WindowData.L2Pos; simp [hx]
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  unfold ExprFlag
  rw [hz, hp]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ⟨fun hpos => ?_, fun ⟨s, hs, he⟩ => ?_⟩⟩
    · by_contra hno; push Not at hno
      exact h2 (Or.inr ⟨hpos, fun s hs he => hno s hs he⟩)
    · rcases lt_or_eq_of_le hx0 with h | h
      · exact h
      · exact absurd (Or.inl ⟨h.symm, s, hs, he⟩) h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro (⟨h0, hs⟩ | ⟨hpos, hall⟩)
    · have := h2.2 hs; linarith
    · obtain ⟨s, hs, he⟩ := h2.1 hpos; exact hall s hs he

/-- Replace the received L2 of a window. -/
def withL2 {M Ax : Type*} [LinearOrder M] (D : WindowData M Ax) (x : L2Val) : WindowData M Ax :=
  { D with L2 := some x }

/-- **b3 (one bit).** Any two positive L2 values give the same well-formedness, the same flag, the
same definedness of a reading, and V of the same sign: no geometric datum reaches L2's size. -/
theorem one_bit {M Ax : Type*} [LinearOrder M] (D : WindowData M Ax) (x x' : L2Val)
    (hx : 0 < (x : ℝ)) (hx' : 0 < (x' : ℝ)) (Expressed : M → Prop) (n : Normalization) :
    ((withL2 D x).WellFormed ↔ (withL2 D x').WellFormed) ∧
    (ExprFlag (withL2 D x) Expressed ↔ ExprFlag (withL2 D x') Expressed) ∧
    ((withL2 D x).ReadingDefined ↔ (withL2 D x').ReadingDefined) ∧
    (∀ y : ℝ, (withL2 D x).L3 n = some y → (0 < (x : ℝ) * y ↔ 0 < (x' : ℝ) * y)) := by
  have z : ∀ u : L2Val, 0 < (u : ℝ) → ¬ (withL2 D u).L2Zero := by
    rintro u hu ⟨y, hy, h0⟩
    simp only [withL2, Option.some.injEq] at hy
    subst hy; linarith
  have p : ∀ u : L2Val, 0 < (u : ℝ) → (withL2 D u).L2Pos := fun u hu => ⟨u, rfl, hu⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h hI; apply h
      rcases hI with ⟨-, hz⟩ | ⟨hoff, -⟩
      · exact absurd hz (z x' hx')
      · exact Or.inr ⟨hoff, p x hx⟩
    · intro h hI; apply h
      rcases hI with ⟨-, hz⟩ | ⟨hoff, -⟩
      · exact absurd hz (z x hx)
      · exact Or.inr ⟨hoff, p x' hx'⟩
  · constructor
    · rintro (⟨hz, -⟩ | ⟨-, hall⟩)
      · exact absurd hz (z x hx)
      · exact Or.inr ⟨p x' hx', hall⟩
    · rintro (⟨hz, -⟩ | ⟨-, hall⟩)
      · exact absurd hz (z x' hx')
      · exact Or.inr ⟨p x hx, hall⟩
  · constructor
    · rintro ⟨h1, h2, -, h4⟩; exact ⟨h1, h2, p x' hx', h4⟩
    · rintro ⟨h1, h2, -, h4⟩; exact ⟨h1, h2, p x hx, h4⟩
  · intro y _
    rw [mul_pos_iff_of_pos_left hx, mul_pos_iff_of_pos_left hx']

/-- **b4 (the V-fiber is the whole interval).** For a positive L3 value y, every v ∈ (0, y] is
V = x · y for an admissible positive L2 x: the geometry pins V only to (0, y]. -/
theorem V_fiber (y v : ℝ) (hy : 0 < y) (hv : 0 < v) (hvy : v ≤ y) :
    ∃ x : L2Val, 0 < (x : ℝ) ∧ (x : ℝ) * y = v := by
  refine ⟨⟨v / y, div_nonneg hv.le hy.le, (div_le_one hy).2 hvy⟩, div_pos hv hy, ?_⟩
  show v / y * y = v
  field_simp

/-! ## c. Agents at their reference pin the interior residual from below -/

/-- **c1 (reference floor).** If every place of an agent's reference configuration is a place of
the state at a moment, the state's interior residual is at least the reference's. -/
theorem reference_floor (R X : Set Point) (h : R ⊆ X) : irv R ≤ irv X :=
  irv_le_of_subset (exprInterior_anti h)

/-- **c2 (H1 at rest).** If the reference configuration has a departing expression, every moment
at which the agent rests at its reference has a positive interior residual. -/
theorem rest_keeps_interior_residual (P : Placement Ct Ex) (R S : Set Ex) (hRS : R ⊆ S)
    (hdep : ∃ e ∈ R, 0 < (P.place e).departure) : 0 < irv (placesOf P S) :=
  lt_of_lt_of_le ((irv_pos_iff P R).2 hdep)
    (reference_floor _ _ (Set.image_mono hRS))

/-- **c3 (no limit zero while returning).** If an agent with a departing reference rests at it at
arbitrarily late moments, the interior residual does not tend to zero. -/
theorem returning_agent_blocks_limit_zero (P : Placement Ct Ex) (R : Set Ex) (S : ℕ → Set Ex)
    (hdep : ∃ e ∈ R, 0 < (P.place e).departure)
    (hret : ∀ N, ∃ s ≥ N, R ⊆ S s) :
    ¬ Filter.Tendsto (fun s => irv (placesOf P (S s))) Filter.atTop (nhds 0) := by
  intro hT
  have hpos : 0 < irv (placesOf P R) := (irv_pos_iff P R).2 hdep
  have hev := (hT.eventually (gt_mem_nhds hpos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨s, hs, hR⟩ := hret N
  have h1 : irv (placesOf P R) ≤ irv (placesOf P (S s)) :=
    reference_floor _ _ (Set.image_mono hR)
  have h2 := hN s hs
  linarith

end

end Obelisk.Deep2.P06

#print axioms Obelisk.Deep2.P06.empty_collides_surface
#print axioms Obelisk.Deep2.P06.extinction_reads_positive
#print axioms Obelisk.Deep2.P06.activation_reads_negative
#print axioms Obelisk.Deep2.P06.empty_end_unreadable
#print axioms Obelisk.Deep2.P06.positive_needs_survivor
#print axioms Obelisk.Deep2.P06.H1_all_moments_forces_expression
#print axioms Obelisk.Deep2.P06.H1_all_moments_forces_operative
#print axioms Obelisk.Deep2.P06.H1_expressed_consistent
#print axioms Obelisk.Deep2.P06.exprFlag_none
#print axioms Obelisk.Deep2.P06.triangle
#print axioms Obelisk.Deep2.P06.one_bit
#print axioms Obelisk.Deep2.P06.V_fiber
#print axioms Obelisk.Deep2.P06.reference_floor
#print axioms Obelisk.Deep2.P06.rest_keeps_interior_residual
#print axioms Obelisk.Deep2.P06.returning_agent_blocks_limit_zero
