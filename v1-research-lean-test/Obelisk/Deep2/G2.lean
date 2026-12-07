import Obelisk.Deep.Breakthrough

/-!
# PASS 2, wave 3, finalist D08 (void accounting). PROPOSED, NOT Obelisk theory.

Dossier: `deep-pass-2/W3/D08.md`. Nothing here is Obelisk's theory and nothing here is a ruling.
No existing file is edited. Wave-1 file `P06L2Geometry.lean` has no built `.olean`, so the few
items reused from it (`gapRec`, `empty_end_unreadable`, `positive_needs_survivor`) are restated
here with the same proofs.

ADDED items, as they appear below:
* EC (= R-c): `gapRec`, `iotaRec`: a record at a moment whose configuration is empty shows no gap
  and no interior number (S24 "if not expressed, stateless", applied to the whole configuration;
  S28 item 2 "absence has no number").
* `H1E`: H1 read over expressed moments (an encoding choice; H1's wording is untouched).
* bridge "L1 = 0 at s ⇒ nothing expressed at s": used only as a hypothesis.
* `SameProfile`: the record shows each expressed content's outermost departure (an application's
  measurement declaration).
* hull and shadow candidates for the drawing rule (they stay candidates).
* `shearL`: a tool of the proof only (a volume-preserving map of the ambient space); no theory
  content.

New in this file (beyond wave 1):
1. `void_indistinct`.
2. `iotaRec_zero_iff` (zero means expressed and on the surface).
3. `H1_split_hull`, `H1_split_shadow`, `H1E_iff_interior_hull`, `H1_clauses_independent`: the
   all-moments H1 is exactly H1-over-expressed-moments plus a separate "no void moment" clause,
   and the two clauses are logically independent.
4. `void_number_not_neutral`, `EC_unique`: every numeric record for the void makes some cessation
   window read L3 ≠ 0; "no number" is the only neutral convention.
5. `onset_not_reading`, `model_EC_shrink_reading`: no reading spans an onset from inoperation
   (with the bridge); the ruled shrink branch has a two-content model that is a reading under EC.
6. `outerLE_of_sameProfile`, `profile_sufficient`, `records_of_sameProfile`.
7. `shear_hull_eq`, `shear_pair_gap_eq`, `gap_not_sufficient`: two non-empty configurations with
   equal hull gaps and ι = ½ versus ι = 1 (an exact pair, by a volume-preserving shear).
8. `iota_not_sufficient`: equal ι (= ½), strictly different hull gaps.
-/

namespace Obelisk.Deep2.G2

open MeasureTheory Real Obelisk Obelisk.Research Obelisk.Deep.Breakthrough

noncomputable section

variable {Ct Ex : Type*}

/-! ## 1. The void collides with the surface -/

/-- **Void indistinct.** No expression opposes anything: the interior is the whole cone, the
interior residual is 0 and, under the hull and shadow candidates, the gap is 0. -/
theorem void_indistinct :
    exprInterior (∅ : Set Point) = cone ∧ irv (∅ : Set Point) = 0 ∧
    gapOf (convexHull ℝ) (∅ : Set Point) = 0 ∧ gapOf shadowCl (∅ : Set Point) = 0 := by
  have hp : placesOf MA (∅ : Set Unit) = ∅ := Set.image_empty _
  refine ⟨exprInterior_eq_cone_of_subset (Set.empty_subset _), ?_, ?_, ?_⟩
  · have := modelA_irv_stop; rwa [hp] at this
  · have := modelA_gap_stop_hull; rwa [hp] at this
  · have := modelA_gap_stop_shadow; rwa [hp] at this

/-! ## 2. EC: the void has no gap and no interior number -/

open Classical in
/-- ADDED (EC = R-c). The gap a record shows: none at a void moment. -/
def gapRec (Dr : ClosureOperator (Set Point)) (P : Placement Ct Ex) (S : Set Ex) : Option ℝ :=
  if S.Nonempty then some (gapOf Dr (placesOf P S)) else none

open Classical in
/-- ADDED (EC = R-c). The interior share a record supports: none at a void moment. -/
def iotaRec (P : Placement Ct Ex) (S : Set Ex) : Option ℝ :=
  if S.Nonempty then some (iotaE (placesOf P S)) else none

theorem gapRec_empty (Dr : ClosureOperator (Set Point)) (P : Placement Ct Ex) :
    gapRec Dr P (∅ : Set Ex) = none := by simp [gapRec]

theorem iotaRec_empty (P : Placement Ct Ex) : iotaRec P (∅ : Set Ex) = none := by
  simp [iotaRec]

/-- **Zero means the surface was reached.** Under EC, ι is defined and 0 exactly when something
is expressed and every expression sits on the surface. -/
theorem iotaRec_zero_iff (P : Placement Ct Ex) (S : Set Ex) :
    iotaRec P S = some 0 ↔ S.Nonempty ∧ ∀ e ∈ S, (P.place e).departure = 0 := by
  unfold iotaRec
  by_cases h : S.Nonempty
  · simp only [h, if_true, Option.some.injEq, true_and]
    unfold iotaE
    rw [div_eq_zero_iff]
    constructor
    · rintro (h0 | h0)
      · exact (irv_eq_zero_iff P S).1 h0
      · exfalso; linarith [Real.pi_pos]
    · intro h0; exact Or.inl ((irv_eq_zero_iff P S).2 h0)
  · simp [h]

/-- Under EC, a window with a void end record has no readable L3 (wave 1, a4, restated). -/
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

/-- Under EC and any dominance-respecting drawing rule, a positive L3 needs expressed records at
both ends and a shrink event (wave 1, a5, restated). -/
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

/-- **No reading spans an onset.** With the bridge (inoperative ⇒ nothing expressed) as a
hypothesis, a window whose start record falls in inoperation has no readable L3 under EC. -/
theorem onset_not_reading {M Ax : Type*} [LinearOrder M] (Dr : ClosureOperator (Set Point))
    (P : Placement Ct Ex) (config : M → Set Ex) (a : Ax) (L1 : Ax → M → Bool)
    (bridge : ∀ s, L1 a s = false → config s = ∅) (W : WindowData M Ax)
    (h0 : W.gapStart = gapRec Dr P (config W.W.start))
    (h1 : W.gapStop = gapRec Dr P (config W.W.stop))
    (hoff : L1 a W.W.start = false) : ¬ W.L3Readable := by
  apply empty_end_unreadable Dr P _ _ W h0 h1
  left
  rw [bridge _ hoff]
  exact Set.not_nonempty_empty

/-! ## 3. H1 splits into two independent clauses -/

/-- **H1 split (hull).** "The gap is never zero at any moment" is exactly "the gap is never zero
at an expressed moment" together with "no moment is void". -/
theorem H1_split_hull {M : Type*} (P : Placement Ct Ex) (S : M → Set Ex)
    (hS : ∀ s, (S s).Finite) :
    (∀ s, 0 < gapOf (convexHull ℝ) (placesOf P (S s))) ↔
      ((∀ s, (S s).Nonempty → 0 < gapOf (convexHull ℝ) (placesOf P (S s))) ∧
        ∀ s, (S s).Nonempty) := by
  constructor
  · intro h
    refine ⟨fun s _ => h s, fun s => ?_⟩
    obtain ⟨e, he, -⟩ := (gap_pos_iff_hull P (S s) (hS s)).1 (h s)
    exact ⟨e, he⟩
  · rintro ⟨h, hne⟩ s
    exact h s (hne s)

/-- **H1 split (shadow).** -/
theorem H1_split_shadow {M : Type*} (P : Placement Ct Ex) (S : M → Set Ex)
    (hS : ∀ s, (S s).Finite) :
    (∀ s, 0 < gapOf shadowCl (placesOf P (S s))) ↔
      ((∀ s, (S s).Nonempty → 0 < gapOf shadowCl (placesOf P (S s))) ∧
        ∀ s, (S s).Nonempty) := by
  constructor
  · intro h
    refine ⟨fun s _ => h s, fun s => ?_⟩
    obtain ⟨e, he, -⟩ := (gap_pos_iff_shadow P (S s) (hS s)).1 (h s)
    exact ⟨e, he⟩
  · rintro ⟨h, hne⟩ s
    exact h s (hne s)

/-- **H1_E keeps the ruled inside/outside equivalence (hull).** -/
theorem H1E_iff_interior_hull {M : Type*} (P : Placement Ct Ex) (S : M → Set Ex)
    (hS : ∀ s, (S s).Finite) :
    ((∀ s, (S s).Nonempty → 0 < gapOf (convexHull ℝ) (placesOf P (S s))) ↔
      ∀ s, (S s).Nonempty → 0 < irv (placesOf P (S s))) ∧
    ((∀ s, (S s).Nonempty → 0 < irv (placesOf P (S s))) ↔
      ∀ s, (S s).Nonempty → ∃ e ∈ S s, 0 < (P.place e).departure) := by
  refine ⟨forall_congr' fun s => imp_congr_right fun _ => ?_,
    forall_congr' fun s => imp_congr_right fun _ => irv_pos_iff P (S s)⟩
  rw [gap_pos_iff_hull P (S s) (hS s), irv_pos_iff]

/-- **The two clauses are independent.** A history can satisfy H1 over expressed moments and
have a void moment; another can be expressed at every moment and fail H1 over expressed
moments. -/
theorem H1_clauses_independent :
    (∃ S : ℕ → Set Unit,
      (∀ s, (S s).Nonempty → 0 < gapOf (convexHull ℝ) (placesOf MA (S s))) ∧
        ¬ ∀ s, (S s).Nonempty) ∧
    (∃ S : ℕ → Set Unit, (∀ s, (S s).Nonempty) ∧
      ¬ ∀ s, (S s).Nonempty → 0 < gapOf (convexHull ℝ) (placesOf MB (S s))) := by
  refine ⟨⟨fun s => if s = 0 then ∅ else Set.univ, ?_, ?_⟩,
    ⟨fun _ => Set.univ, fun _ => Set.univ_nonempty, ?_⟩⟩
  · intro s hs
    by_cases h : s = 0
    · subst h; simp at hs
    · simp only [h, if_false]; exact modelA_gap_start_hull
  · intro h; simpa using h 0
  · intro h
    have := h 0 Set.univ_nonempty
    rw [model_surface.2.1] at this
    exact lt_irrefl _ this

/-! ## 4. EC is forced: no number for the void is neutral -/

/-- **No neutral number (hull).** Whatever number g a record might show at a void moment, some
non-empty configuration has a different gap. -/
theorem void_number_not_neutral (g : ℝ) :
    ∃ (P : Placement Unit Unit) (S : Set Unit), S.Nonempty ∧ S.Finite ∧
      gapOf (convexHull ℝ) (placesOf P S) ≠ g := by
  by_cases hg : g = 0
  · refine ⟨MA, Set.univ, Set.univ_nonempty, Set.finite_univ, ?_⟩
    rw [hg]; exact modelA_gap_start_hull.ne'
  · refine ⟨MB, Set.univ, Set.univ_nonempty, Set.finite_univ, ?_⟩
    rw [model_surface.2.1]; exact fun h => hg h.symm

/-- A one-window record pair for the models: A fixed and operative throughout, L2 = 1/2. -/
def wdat (g₀ g₁ : Option ℝ) : WindowData ℕ Unit where
  W := ⟨0, 1, Nat.zero_lt_one⟩
  axiomA := some ()
  L1 := fun _ _ => true
  L2 := some ⟨1 / 2, by norm_num, by norm_num⟩
  gapStart := g₀
  gapStop := g₁
  cut := by intros; rfl

/-- **EC is the unique neutral convention.** Let `c` be what a record shows at a void moment.
Every window from a non-empty configuration to the void reads no non-zero L3 if and only if
`c = none`. -/
theorem EC_unique (c : Option ℝ) (n : Normalization) :
    (∀ (P : Placement Unit Unit) (S : Set Unit), S.Nonempty →
      ∀ W : WindowData ℕ Unit, W.gapStart = some (gapOf (convexHull ℝ) (placesOf P S)) →
        W.gapStop = c → ∀ y, W.L3 n = some y → y = 0) ↔ c = none := by
  constructor
  · intro h
    cases c with
    | none => rfl
    | some g =>
      exfalso
      obtain ⟨P, S, hne, -, hneq⟩ := void_number_not_neutral g
      obtain ⟨hL3, -⟩ :=
        (wdat (some (gapOf (convexHull ℝ) (placesOf P S))) (some g)).L3_pos_iff n _ _ rfl rfl
      have h0 := h P S hne _ rfl rfl _ hL3
      have := (n.eq_zero_iff _).1 h0
      exact hneq (by linarith)
  · rintro rfl P S _ W _ h1 y hy
    exfalso
    have hread : W.L3Readable := (W.L3_isSome_iff n).1 (by rw [hy]; simp)
    obtain ⟨g₀, g₁, -, hg1⟩ := (W.l3Readable_iff).1 hread
    rw [h1] at hg1
    simp at hg1

/-! ## 5. The ruled shrink branch survives EC: a two-content reading -/

/-- Two contents on one ray: `true` departs (place A, departure 1), `false` sits on the surface
(place B, departure 0). A10 and A13 hold by construction. -/
def MAB : Placement Bool Bool where
  expresses := id
  place := fun b => cond b plA plB
  ray := fun _ => ((0 : ℝ), globalDir)
  outside := fun b => by cases b
                         · exact plB_outside
                         · exact plA_outside
  on_ray := fun b => by cases b <;> exact ⟨rfl, rfl⟩

lemma MAB_dep_true : (MAB.place true).departure = 1 := plA_dep
lemma MAB_dep_false : (MAB.place false).departure = 0 := plB_dep

/-- **Model (replaces the cessation-to-void model as a reading).** The departing content ceases
while the surface content stays expressed. Under EC both records show a gap, the window is a
reading, L3 > 0 under every normalization, and the interior residual strictly falls. -/
theorem model_EC_shrink_reading (n : Normalization) :
    ShrinkEvent MAB Set.univ {false} ∧ ¬ GrowthEvent MAB Set.univ {false} ∧
    irv (placesOf MAB {false}) < irv (placesOf MAB Set.univ) ∧
    (wdat (gapRec (convexHull ℝ) MAB Set.univ)
      (gapRec (convexHull ℝ) MAB {false})).ReadingDefined ∧
    ∃ y, (wdat (gapRec (convexHull ℝ) MAB Set.univ)
      (gapRec (convexHull ℝ) MAB {false})).L3 n = some y ∧ 0 < y := by
  have hceased : Ceased MAB Set.univ {false} true := by
    refine ⟨⟨true, Set.mem_univ _, rfl⟩, ?_⟩
    rintro ⟨e, he, hc⟩
    rw [Set.mem_singleton_iff] at he
    subst he
    exact Bool.false_ne_true hc
  have hstop0 : gapOf (convexHull ℝ) (placesOf MAB {false}) = 0 := by
    rw [gap_eq_zero_iff_hull MAB _ (Set.finite_singleton false)]
    intro e he; rw [Set.mem_singleton_iff] at he; subst he; exact MAB_dep_false
  have hstart : 0 < gapOf (convexHull ℝ) (placesOf MAB Set.univ) :=
    (gap_pos_iff_hull MAB _ Set.finite_univ).2
      ⟨true, Set.mem_univ _, by rw [MAB_dep_true]; norm_num⟩
  have h0 : gapRec (convexHull ℝ) MAB Set.univ =
      some (gapOf (convexHull ℝ) (placesOf MAB Set.univ)) := by
    simp [gapRec]
  have h1 : gapRec (convexHull ℝ) MAB {false} =
      some (gapOf (convexHull ℝ) (placesOf MAB {false})) := by
    simp [gapRec]
  refine ⟨Or.inl ⟨true, hceased⟩, ?_, ?_, ?_, ?_⟩
  · rintro (⟨c, hc, -⟩ | ⟨c, -, e, he, hce, hall⟩)
    · exact hc ⟨c, Set.mem_univ _, rfl⟩
    · have := hall e (Set.mem_univ _) hce
      exact lt_irrefl _ this
  · have hz : irv (placesOf MAB {false}) = 0 := by
      rw [irv_eq_zero_iff]
      intro e he; rw [Set.mem_singleton_iff] at he; subst he; exact MAB_dep_false
    rw [hz]
    exact (irv_pos_iff MAB _).2 ⟨true, Set.mem_univ _, by rw [MAB_dep_true]; norm_num⟩
  · refine ⟨by simp [wdat], ⟨(), rfl, fun _ _ => rfl⟩, ⟨_, rfl, by norm_num⟩, ?_⟩
    exact (WindowData.l3Readable_iff _).2 ⟨_, _, h0, h1⟩
  · obtain ⟨hL3, hiff⟩ := (wdat (gapRec (convexHull ℝ) MAB Set.univ)
      (gapRec (convexHull ℝ) MAB {false})).L3_pos_iff n _ _ h0 h1
    refine ⟨_, hL3, hiff.2 ?_⟩
    rw [hstop0]; exact hstart

/-! ## 6. The outermost profile is a sufficient record -/

/-- ADDED (record content, an application's declaration). Two configurations show the same
outermost profile: the same contents are expressed, and each content's outermost departure is
the same. -/
def SameProfile (P : Placement Ct Ex) (S₁ S₂ : Set Ex) : Prop :=
  (∀ c, ExpressedIn P S₁ c ↔ ExpressedIn P S₂ c) ∧
  ∀ e₁ ∈ Outermost P S₁, ∀ e₂ ∈ Outermost P S₂, P.expresses e₁ = P.expresses e₂ →
    (P.place e₁).departure = (P.place e₂).departure

theorem sameProfile_symm (P : Placement Ct Ex) {S₁ S₂ : Set Ex} (h : SameProfile P S₁ S₂) :
    SameProfile P S₂ S₁ :=
  ⟨fun c => (h.1 c).symm, fun e₂ h2 e₁ h1 hc => (h.2 e₁ h1 e₂ h2 hc.symm).symm⟩

theorem outerLE_of_sameProfile (P : Placement Ct Ex) {S₁ S₂ : Set Ex} (h₁ : S₁.Finite)
    (h₂ : S₂.Finite) (h : SameProfile P S₁ S₂) : OuterLE P S₁ S₂ := by
  intro e he
  obtain ⟨m₁, hm₁, hc₁, hd₁⟩ := exists_outermost P h₁ he
  obtain ⟨e', he', hc'⟩ := (h.1 (P.expresses e)).1 ⟨e, he, rfl⟩
  obtain ⟨m₂, hm₂, hc₂, -⟩ := exists_outermost P h₂ he'
  refine ⟨m₂, hm₂.1, hc₂.trans hc', ?_⟩
  have := h.2 m₁ hm₁ m₂ hm₂ (hc₁.trans (hc₂.trans hc').symm)
  linarith

/-- **Profile sufficiency.** For finite configurations with the same outermost profile: the same
interior and, under every dominance-respecting drawing rule, the same drawn state space and gap. -/
theorem profile_sufficient (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr)
    (P : Placement Ct Ex) {S₁ S₂ : Set Ex} (hf₁ : S₁.Finite) (hf₂ : S₂.Finite)
    (h : SameProfile P S₁ S₂) :
    exprInterior (placesOf P S₁) = exprInterior (placesOf P S₂) ∧
    drawn Dr (placesOf P S₁) = drawn Dr (placesOf P S₂) ∧
    gapOf Dr (placesOf P S₁) = gapOf Dr (placesOf P S₂) := by
  have h₁ := outerLE_of_sameProfile P hf₁ hf₂ h
  have h₂ := outerLE_of_sameProfile P hf₂ hf₁ (sameProfile_symm P h)
  have hd : drawn Dr (placesOf P S₁) = drawn Dr (placesOf P S₂) :=
    Set.Subset.antisymm
      (drawn_subset_of_encloses Dr
        (encloses_of_dominated Dr hD (slab_placesOf P S₁) (dominated_of_outerLE P h₁)))
      (drawn_subset_of_encloses Dr
        (encloses_of_dominated Dr hD (slab_placesOf P S₂) (dominated_of_outerLE P h₂)))
  exact ⟨exprInterior_eq_of_outerLE P h₁ h₂, hd, by unfold gapOf; rw [hd]⟩

/-- **Profile sufficiency for EC records.** The same profile gives the same gap record and the
same interior record, void or not. -/
theorem records_of_sameProfile (Dr : ClosureOperator (Set Point)) (hD : DomResp Dr)
    (P : Placement Ct Ex) {S₁ S₂ : Set Ex} (hf₁ : S₁.Finite) (hf₂ : S₂.Finite)
    (h : SameProfile P S₁ S₂) :
    gapRec Dr P S₁ = gapRec Dr P S₂ ∧ iotaRec P S₁ = iotaRec P S₂ := by
  obtain ⟨hI, -, hg⟩ := profile_sufficient Dr hD P hf₁ hf₂ h
  have hne : S₁.Nonempty ↔ S₂.Nonempty := by
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨e', he', -⟩ := (h.1 (P.expresses e)).1 ⟨e, he, rfl⟩
      exact ⟨e', he'⟩
    · rintro ⟨e, he⟩
      obtain ⟨e', he', -⟩ := (h.1 (P.expresses e)).2 ⟨e, he, rfl⟩
      exact ⟨e', he'⟩
  have hirv : irv (placesOf P S₁) = irv (placesOf P S₂) := by unfold irv; rw [hI]
  by_cases h1 : S₁.Nonempty
  · have h2 := hne.1 h1
    simp [gapRec, iotaRec, h1, h2, hg, iotaE, hirv]
  · have h2 : ¬ S₂.Nonempty := fun h2 => h1 (hne.2 h2)
    simp [gapRec, iotaRec, h1, h2]

/-! ## 7. The gap number does not fix ι: an exact sheared pair -/

/-- A proof tool only (no theory content): the horizontal shear `(x, h) ↦ (x + h • v, h)`. -/
def shearL (v : Plane) : Point →ₗ[ℝ] Point :=
  (LinearMap.fst ℝ Plane ℝ + (LinearMap.snd ℝ Plane ℝ).smulRight v).prod
    (LinearMap.snd ℝ Plane ℝ)

lemma shearL_apply (v : Plane) (q : Point) : shearL v q = (q.1 + q.2 • v, q.2) := rfl

lemma shearL_neg_cancel (v : Plane) (q : Point) : shearL (-v) (shearL v q) = q := by
  rw [shearL_apply, shearL_apply]
  exact Prod.ext (by simp) rfl

/-- The shear preserves volume (a skew product of translations). -/
lemma shear_measurePreserving (v : Plane) : MeasurePreserving (shearL v) volume volume := by
  have hG : MeasurePreserving (fun p : ℝ × Plane => (id p.1, p.2 + p.1 • v))
      ((volume : Measure ℝ).prod (volume : Measure Plane))
      ((volume : Measure ℝ).prod (volume : Measure Plane)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun z x => x + z • v)
      (show Continuous (fun p : ℝ × Plane => p.2 + p.1 • v) from
        continuous_snd.add (continuous_fst.smul continuous_const)).measurable
      (Filter.Eventually.of_forall fun z => map_add_right_eq_self volume (z • v))
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Plane))).comp
    (hG.comp (Measure.measurePreserving_swap (μ := (volume : Measure Plane))
      (ν := (volume : Measure ℝ))))
  have heq : (shearL v : Point → Point) =
      Prod.swap ∘ (fun p : ℝ × Plane => (id p.1, p.2 + p.1 • v)) ∘ Prod.swap := by
    funext q; rfl
  rw [heq]; exact h

/-- Sliding a cone point along the level lines toward a place at A's level stays inside any
convex set that holds the cone and that place. -/
lemma cone_slide {H : Set Point} (hH : Convex ℝ H) (hc : cone ⊆ H) {w : Point} (hw : w ∈ H)
    (hw1 : w.2 = 1) {q : Point} (hq : q ∈ cone) : ((q.1 + q.2 • w.1, q.2) : Point) ∈ H := by
  obtain ⟨h0, h1, hn⟩ := hq
  rcases lt_or_eq_of_le h1 with hlt | heq
  · have hpos : 0 < 1 - q.2 := by linarith
    have hbc : (((1 - q.2)⁻¹ • q.1, (0 : ℝ)) : Point) ∈ cone := by
      refine ⟨le_refl 0, zero_le_one, ?_⟩
      show ‖(1 - q.2)⁻¹ • q.1‖ ≤ 1 - 0
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), sub_zero,
        inv_mul_le_iff₀ hpos]
      linarith
    have hmem := hH (hc hbc) hw hpos.le h0 (by ring)
    convert hmem using 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, hw1, mul_one]
  · have hx : q.1 = 0 := by
      rw [heq, sub_self] at hn; exact norm_le_zero_iff.1 hn
    have : ((q.1 + q.2 • w.1, q.2) : Point) = w := by
      rw [hx, heq, one_smul, zero_add]; exact Prod.ext rfl hw1.symm
    rw [this]; exact hw

/-- Places at A's level (height 1, not the apex for r ≠ 0). -/
def pA (r : ℝ) : Point := ((2 * r) • e0, 1)
def pB (r : ℝ) : Point := (r • e0, 1)
def pC (r : ℝ) : Point := (-(r • e0), 1)

lemma pB_mem_hullA (r : ℝ) : pB r ∈ convexHull ℝ ({pA r} ∪ cone) := by
  have h := (convex_convexHull ℝ ({pA r} ∪ cone))
    (subset_convexHull ℝ _ (Or.inr apex_mem_cone)) (subset_convexHull ℝ _ (Or.inl rfl))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h using 1
  refine Prod.ext ?_ ?_
  · show r • e0 = (1 / 2 : ℝ) • (0 : Plane) + (1 / 2 : ℝ) • ((2 * r) • e0)
    rw [smul_zero, zero_add, smul_smul]
    congr 1; ring
  · show (1 : ℝ) = (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1
    norm_num

/-- **The shear identity.** Shearing by `r • e0` carries the hull state space of the pair
`{pB r, pC r}` (A at the midpoint of the footprint) onto that of the single place `pA r` (A at the
end of the same footprint). -/
theorem shear_hull_eq (r : ℝ) :
    convexHull ℝ ({pB r, pC r} ∪ cone) = shearL (r • e0) ⁻¹' convexHull ℝ ({pA r} ∪ cone) := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ ((convex_convexHull ℝ _).linear_preimage (shearL (r • e0)))
    rintro q ((rfl | rfl) | hq)
    · have : shearL (r • e0) (pB r) = pA r := by
        show (r • e0 + (1 : ℝ) • (r • e0), (1 : ℝ)) = ((2 * r) • e0, (1 : ℝ))
        rw [one_smul, two_mul, add_smul]
      rw [Set.mem_preimage, this]; exact subset_convexHull ℝ _ (Or.inl rfl)
    · have : shearL (r • e0) (pC r) = apexPt := by
        show (-(r • e0) + (1 : ℝ) • (r • e0), (1 : ℝ)) = ((0 : Plane), (1 : ℝ))
        rw [one_smul, neg_add_cancel]
      rw [Set.mem_preimage, this]; exact subset_convexHull ℝ _ (Or.inr apex_mem_cone)
    · rw [Set.mem_preimage, shearL_apply]
      exact cone_slide (convex_convexHull ℝ _)
        (Set.subset_union_right.trans (subset_convexHull ℝ _)) (pB_mem_hullA r) rfl hq
  · intro q hq
    have hsub : convexHull ℝ ({pA r} ∪ cone) ⊆
        shearL (-(r • e0)) ⁻¹' convexHull ℝ ({pB r, pC r} ∪ cone) := by
      apply convexHull_min _ ((convex_convexHull ℝ _).linear_preimage (shearL (-(r • e0))))
      rintro x (rfl | hx)
      · have : shearL (-(r • e0)) (pA r) = pB r := by
          show ((2 * r) • e0 + (1 : ℝ) • -(r • e0), (1 : ℝ)) = (r • e0, (1 : ℝ))
          rw [one_smul, two_mul, add_smul, add_neg_cancel_right]
        rw [Set.mem_preimage, this]; exact subset_convexHull ℝ _ (Or.inl (Or.inl rfl))
      · rw [Set.mem_preimage, shearL_apply]
        exact cone_slide (H := convexHull ℝ ({pB r, pC r} ∪ cone)) (w := pC r)
          (convex_convexHull ℝ _) (Set.subset_union_right.trans (subset_convexHull ℝ _))
          (subset_convexHull ℝ _ (Or.inl (Or.inr rfl))) rfl hx
    have := hsub hq
    rw [Set.mem_preimage, shearL_neg_cancel] at this
    exact this

/-- **Equal gaps.** The pair and the single place have the same hull gap. -/
theorem shear_pair_gap_eq (r : ℝ) :
    gapOf (convexHull ℝ) ({pB r, pC r} : Set Point) =
      gapOf (convexHull ℝ) ({pA r} : Set Point) := by
  have hmeas : MeasurableSet (convexHull ℝ ({pA r} ∪ cone)) :=
    (hull_isCompact (Set.finite_singleton (pA r))).isClosed.measurableSet
  have hvol : volume (convexHull ℝ ({pB r, pC r} ∪ cone)) =
      volume (convexHull ℝ ({pA r} ∪ cone)) := by
    rw [shear_hull_eq r]
    exact (shear_measurePreserving (r • e0)).measure_preimage hmeas.nullMeasurableSet
  show (volume (convexHull ℝ ({pB r, pC r} ∪ cone))).toReal - π / 3 =
    (volume (convexHull ℝ ({pA r} ∪ cone))).toReal - π / 3
  rw [hvol]

lemma pair_top (q : Point) (x : Plane) :
    pair (fromA q) (fromA ((x, 1) : Point)) = inner ℝ q.1 x := by
  show inner ℝ q.1 x + (1 - q.2) * (1 - 1) = inner ℝ q.1 x
  ring

/-- The plane through the axis perpendicular to `e0` has volume zero. -/
lemma hyp_null : volume {q : Point | inner ℝ q.1 e0 = 0} = 0 := by
  have hK : (ℝ ∙ e0)ᗮ ≠ ⊤ := by
    intro h
    have : e0 ∈ (ℝ ∙ e0)ᗮ := by rw [h]; exact Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq,
      norm_e0] at this
    norm_num at this
  have h0 : volume (((ℝ ∙ e0)ᗮ : Submodule ℝ Plane) : Set Plane) = 0 :=
    Measure.addHaar_submodule volume _ hK
  have : {q : Point | inner ℝ q.1 e0 = 0} =
      (((ℝ ∙ e0)ᗮ : Submodule ℝ Plane) : Set Plane) ×ˢ (Set.univ : Set ℝ) := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true, SetLike.mem_coe]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, h0, zero_mul]

/-- One place at A's level carves exactly half the cone. -/
theorem carved_pA (r : ℝ) (hr : 0 < r) :
    2 * volume (cone \ exprInterior {pA r}) = volume cone := by
  apply le_antisymm (carved_single_le_half (pA r) ⟨zero_le_one, le_refl 1⟩)
  have hK : MeasurableSet (cone \ exprInterior {pA r}) :=
    cone_isClosed.measurableSet.diff
      (by rw [exprInterior_eq_dualIn]; exact (dualIn_isClosed _).measurableSet)
  have hpre : volume (mirror ⁻¹' (cone \ exprInterior {pA r})) =
      volume (cone \ exprInterior {pA r}) :=
    mirror_measurePreserving.measure_preimage hK.nullMeasurableSet
  have hmemC : ∀ q, q ∈ cone \ exprInterior {pA r} ↔ q ∈ cone ∧ inner ℝ q.1 e0 < 0 := by
    intro q
    rw [mem_carved_single]
    have : pair (fromA q) (fromA (pA r)) = (2 * r) * inner ℝ q.1 e0 := by
      rw [show pA r = (((2 * r) • e0 : Plane), (1 : ℝ)) from rfl, pair_top,
        real_inner_smul_right]
    rw [this]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith⟩
  have hcov : cone ⊆ (cone \ exprInterior {pA r}) ∪ mirror ⁻¹' (cone \ exprInterior {pA r}) ∪
      {q : Point | inner ℝ q.1 e0 = 0} := by
    intro q hq
    rcases lt_trichotomy (inner ℝ q.1 e0) 0 with h | h | h
    · exact Or.inl (Or.inl ((hmemC q).2 ⟨hq, h⟩))
    · exact Or.inr h
    · refine Or.inl (Or.inr ?_)
      rw [Set.mem_preimage, hmemC]
      refine ⟨?_, ?_⟩
      · obtain ⟨a, b, c⟩ := hq
        exact ⟨a, b, by show ‖-q.1‖ ≤ 1 - q.2; rw [norm_neg]; exact c⟩
      · show inner ℝ (-q.1) e0 < 0
        rw [inner_neg_left]; linarith
  calc volume cone
      ≤ volume ((cone \ exprInterior {pA r}) ∪ mirror ⁻¹' (cone \ exprInterior {pA r}) ∪
          {q : Point | inner ℝ q.1 e0 = 0}) := measure_mono hcov
    _ ≤ volume ((cone \ exprInterior {pA r}) ∪ mirror ⁻¹' (cone \ exprInterior {pA r})) +
          volume {q : Point | inner ℝ q.1 e0 = 0} := measure_union_le _ _
    _ ≤ volume (cone \ exprInterior {pA r}) +
          volume (mirror ⁻¹' (cone \ exprInterior {pA r})) + 0 := by
        rw [hyp_null, add_zero, add_zero]
        exact measure_union_le (μ := (volume : Measure Point))
          (cone \ exprInterior {pA r}) (mirror ⁻¹' (cone \ exprInterior {pA r}))
    _ = 2 * volume (cone \ exprInterior {pA r}) := by rw [hpre, add_zero, two_mul]

/-- Two opposite places at A's level carve the whole cone (up to a null set). -/
theorem carved_pBC (r : ℝ) (hr : 0 < r) :
    volume (cone \ exprInterior {pB r, pC r}) = volume cone := by
  have hle : volume (cone \ exprInterior {pB r, pC r}) ≤ volume cone :=
    measure_mono Set.diff_subset
  apply le_antisymm hle
  have hcov : cone ⊆ (cone \ exprInterior {pB r, pC r}) ∪ {q : Point | inner ℝ q.1 e0 = 0} := by
    intro q hq
    by_cases h0 : inner ℝ q.1 e0 = 0
    · exact Or.inr h0
    · refine Or.inl ⟨hq, fun hI => h0 ?_⟩
      have h1 := hI.2 (pB r) (Or.inl rfl)
      have h2 := hI.2 (pC r) (Or.inr rfl)
      rw [show pB r = ((r • e0 : Plane), (1 : ℝ)) from rfl, pair_top,
        real_inner_smul_right] at h1
      rw [show pC r = ((-(r • e0) : Plane), (1 : ℝ)) from rfl, pair_top, inner_neg_right,
        real_inner_smul_right] at h2
      have : r * inner ℝ q.1 e0 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hr.ne'
      · exact h
  calc volume cone
      ≤ volume ((cone \ exprInterior {pB r, pC r}) ∪ {q : Point | inner ℝ q.1 e0 = 0}) :=
        measure_mono hcov
    _ ≤ volume (cone \ exprInterior {pB r, pC r}) + volume {q : Point | inner ℝ q.1 e0 = 0} :=
        measure_union_le _ _
    _ = volume (cone \ exprInterior {pB r, pC r}) := by rw [hyp_null, add_zero]

lemma vol_cone_toReal : (volume cone).toReal = π / 3 := by
  rw [volume_cone, ENNReal.toReal_ofReal (by positivity)]

theorem iota_pA (r : ℝ) (hr : 0 < r) : iotaE ({pA r} : Set Point) = 1 / 2 := by
  have hA : 2 * irv ({pA r} : Set Point) = π / 3 := by
    unfold irv
    rw [← vol_cone_toReal, ← carved_pA r hr, ENNReal.toReal_mul]
    norm_num
  unfold iotaE
  rw [div_eq_iff (by positivity)]
  linarith

theorem iota_pBC (r : ℝ) (hr : 0 < r) : iotaE ({pB r, pC r} : Set Point) = 1 := by
  unfold iotaE irv
  rw [carved_pBC r hr, vol_cone_toReal, div_self (by positivity)]

lemma pA_not_mem_cone (r : ℝ) (hr : 0 < r) : pA r ∉ cone := by
  rintro ⟨-, -, h⟩
  have : ‖(2 * r) • e0‖ ≤ 1 - 1 := h
  rw [norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (by linarith)] at this
  linarith

theorem gap_pA_pos (r : ℝ) (hr : 0 < r) : 0 < gapOf (convexHull ℝ) ({pA r} : Set Point) := by
  have hfin : volume (drawn (convexHull ℝ) ({pA r} : Set Point)) ≠ ⊤ :=
    hull_volume_ne_top (Set.finite_singleton _)
      (fun p hp => by rw [Set.mem_singleton_iff] at hp; subst hp; exact ⟨zero_le_one, le_refl 1⟩)
  rw [gapOf_eq _ _ hfin]
  apply ENNReal.toReal_pos
  · intro h0
    have := (hull_P3 ({pA r} : Set Point)).1 h0
    exact pA_not_mem_cone r hr (this rfl)
  · exact ne_top_of_le_ne_top hfin (measure_mono Set.diff_subset)

/-- **The gap number does not fix ι.** For every `r > 0`: two non-empty configurations of places
at A's level with the same positive hull gap, one with ι = ½ (A at the end of the footprint),
the other with ι = 1 (A at its midpoint). -/
theorem gap_not_sufficient (r : ℝ) (hr : 0 < r) :
    gapOf (convexHull ℝ) ({pB r, pC r} : Set Point) = gapOf (convexHull ℝ) ({pA r} : Set Point) ∧
    0 < gapOf (convexHull ℝ) ({pA r} : Set Point) ∧
    iotaE ({pA r} : Set Point) = 1 / 2 ∧ iotaE ({pB r, pC r} : Set Point) = 1 :=
  ⟨shear_pair_gap_eq r, gap_pA_pos r hr, iota_pA r hr, iota_pBC r hr⟩

/-! ## 8. ι does not fix the gap -/

/-- A place outside a closed set that holds the cone adds positive volume to its hull
(the proof of pass 1's `vol_shadowOf_diff_pos`, with the cone replaced by `K`). -/
theorem vol_hull_diff_pos {K : Set Point} (hK : IsClosed K) (hcK : cone ⊆ K) {p : Point}
    (hp : p ∉ K) : 0 < volume (convexHull ℝ ({p} ∪ K) \ K) := by
  set c : Point := ((0 : EuclideanSpace ℝ (Fin 2)), (1 / 4 : ℝ)) with hc_def
  have hconv : Convex ℝ (convexHull ℝ ({p} ∪ K)) := convex_convexHull ℝ _
  have hcone_sub : cone ⊆ convexHull ℝ ({p} ∪ K) :=
    hcK.trans (Set.subset_union_right.trans (subset_convexHull ℝ _))
  have hpmem : p ∈ convexHull ℝ ({p} ∪ K) := subset_convexHull ℝ _ (Or.inl rfl)
  have hci : c ∈ interior (convexHull ℝ ({p} ∪ K)) := interior_mono hcone_sub center_mem_interior
  have hseg := hconv.openSegment_interior_closure_subset_interior hci (subset_closure hpmem)
  have hopen : IsOpen Kᶜ := hK.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hp
  set t : ℝ := min (1 / 2) (ε / (2 * (dist c p + 1))) with ht
  have hdp : 0 ≤ dist c p := dist_nonneg
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set z : Point := t • c + (1 - t) • p with hz_def
  have hz_seg : z ∈ openSegment ℝ c p := ⟨t, 1 - t, ht0, by linarith, by ring, rfl⟩
  have hz_near : dist z p < ε := by
    have e : z - p = t • (c - p) := by
      rw [hz_def, sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
    calc t * dist c p ≤ ε / (2 * (dist c p + 1)) * dist c p := by
          gcongr; exact min_le_right _ _
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hz_out : z ∈ Kᶜ := hball (Metric.mem_ball.mpr hz_near)
  have hU : IsOpen (interior (convexHull ℝ ({p} ∪ K)) ∩ Kᶜ) := isOpen_interior.inter hopen
  have hpos : 0 < volume (interior (convexHull ℝ ({p} ∪ K)) ∩ Kᶜ) :=
    hU.measure_pos volume ⟨z, hseg hz_seg, hz_out⟩
  exact lt_of_lt_of_le hpos (measure_mono (fun x hx => ⟨interior_subset hx.1, hx.2⟩))

/-- The base-rim place `q1 = (e0, 0)` does not oppose `pB r`, nor any cone place; it opposes
`pC r`. So `pC r` lies outside the hull state space of `{pB r}`. -/
lemma pC_not_mem_hullB (r : ℝ) (hr : 0 < r) : pC r ∉ convexHull ℝ ({pB r} ∪ cone) := by
  have hsub : convexHull ℝ ({pB r} ∪ cone) ⊆ {p : Point | 0 ≤ pair (fromA q1) (fromA p)} := by
    apply convexHull_min _ (halfspace_convex q1)
    rintro x (rfl | hx)
    · show 0 ≤ pair (fromA q1) (fromA (((r • e0 : Plane), (1 : ℝ)) : Point))
      rw [pair_top]
      show 0 ≤ inner ℝ e0 (r • e0)
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e0]; linarith
    · exact cone_accepts (⟨le_refl 0, zero_le_one, by show ‖e0‖ ≤ 1 - 0; rw [norm_e0]; norm_num⟩)
        hx
  intro hmem
  have h := hsub hmem
  change 0 ≤ pair (fromA q1) (fromA (((-(r • e0) : Plane), (1 : ℝ)) : Point)) at h
  rw [pair_top] at h
  change 0 ≤ inner ℝ e0 (-(r • e0)) at h
  rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e0] at h
  linarith

/-- **ι does not fix the gap.** `pB r` and `pA r = pB (2r)` sit on one ray from A, so they have
the same interior (ι = ½ for both), but the hull gap of `pB r` is strictly smaller. -/
theorem iota_not_sufficient (r : ℝ) (hr : 0 < r) :
    exprInterior ({pB r} : Set Point) = exprInterior ({pA r} : Set Point) ∧
    iotaE ({pB r} : Set Point) = 1 / 2 ∧
    gapOf (convexHull ℝ) ({pB r} : Set Point) < gapOf (convexHull ℝ) ({pA r} : Set Point) := by
  have hI : exprInterior ({pA r} : Set Point) = exprInterior ({pB r} : Set Point) := by
    apply exprInterior_ray (pB r) (pA r) (by norm_num : (0 : ℝ) < 2)
    show (((2 * r) • e0 : Plane), (1 : ℝ) - 1) = (2 : ℝ) • ((r • e0 : Plane), (1 : ℝ) - 1)
    refine Prod.ext ?_ ?_
    · show (2 * r) • e0 = (2 : ℝ) • (r • e0); rw [smul_smul]
    · show (1 : ℝ) - 1 = 2 * (1 - 1); ring
  refine ⟨hI.symm, ?_, ?_⟩
  · have := iota_pA r hr
    unfold iotaE irv at this ⊢
    rw [hI] at this; exact this
  · -- K := hull state space of {pB r}; the pair's hull space strictly exceeds it
    set K := convexHull ℝ ({pB r} ∪ cone) with hKdef
    set L := convexHull ℝ ({pB r, pC r} ∪ cone) with hLdef
    have hKc : IsCompact K := hull_isCompact (Set.finite_singleton (pB r))
    have hLc : IsCompact L := hull_isCompact ((Set.finite_singleton (pC r)).insert (pB r))
    have hKL : K ⊆ L := convexHull_mono (Set.union_subset_union_left _
      (Set.singleton_subset_iff.2 (Or.inl rfl)))
    have hsubL : convexHull ℝ ({pC r} ∪ K) ⊆ L := by
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro x (rfl | hx)
      · exact subset_convexHull ℝ _ (Or.inl (Or.inr rfl))
      · exact hKL hx
    have hcK : cone ⊆ K := Set.subset_union_right.trans (subset_convexHull ℝ _)
    have hpos : 0 < volume (L \ K) :=
      lt_of_lt_of_le (vol_hull_diff_pos hKc.isClosed hcK (pC_not_mem_hullB r hr))
        (measure_mono (Set.diff_subset_diff_left hsubL))
    have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
    have hLfin : volume L ≠ ⊤ := hLc.measure_lt_top.ne
    have hsplit : volume L = volume K + volume (L \ K) := by
      rw [← measure_union Set.disjoint_sdiff_right
        (hLc.isClosed.measurableSet.diff hKc.isClosed.measurableSet),
        Set.union_diff_cancel hKL]
    have hlt : volume K < volume L := by
      rw [hsplit]; exact ENNReal.lt_add_right hKfin hpos.ne'
    have hgap : gapOf (convexHull ℝ) ({pB r} : Set Point) <
        gapOf (convexHull ℝ) ({pB r, pC r} : Set Point) := by
      show (volume K).toReal - π / 3 < (volume L).toReal - π / 3
      have := (ENNReal.toReal_lt_toReal hKfin hLfin).2 hlt
      linarith
    rw [← shear_pair_gap_eq r]; exact hgap

end

end Obelisk.Deep2.G2

#print axioms Obelisk.Deep2.G2.void_indistinct
#print axioms Obelisk.Deep2.G2.iotaRec_zero_iff
#print axioms Obelisk.Deep2.G2.empty_end_unreadable
#print axioms Obelisk.Deep2.G2.positive_needs_survivor
#print axioms Obelisk.Deep2.G2.onset_not_reading
#print axioms Obelisk.Deep2.G2.H1_split_hull
#print axioms Obelisk.Deep2.G2.H1_split_shadow
#print axioms Obelisk.Deep2.G2.H1E_iff_interior_hull
#print axioms Obelisk.Deep2.G2.H1_clauses_independent
#print axioms Obelisk.Deep2.G2.void_number_not_neutral
#print axioms Obelisk.Deep2.G2.EC_unique
#print axioms Obelisk.Deep2.G2.model_EC_shrink_reading
#print axioms Obelisk.Deep2.G2.profile_sufficient
#print axioms Obelisk.Deep2.G2.records_of_sameProfile
#print axioms Obelisk.Deep2.G2.shear_hull_eq
#print axioms Obelisk.Deep2.G2.shear_pair_gap_eq
#print axioms Obelisk.Deep2.G2.gap_not_sufficient
#print axioms Obelisk.Deep2.G2.iota_not_sufficient
