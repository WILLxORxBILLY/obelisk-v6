import ObeliskV6.Analysis.V1.InsideToOutside

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/FactSaturation.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Does the room for new facts run out, event by event?

**Note, 2026-11-10 (agent-written; Claude Code session 62d1a55c; TC-036, W-091).** The angle test
from A (the pairing measured from A, `Interior.pair` on `Interior.fromA`; "opposes", `Interior.Opp`;
the dual interior, `Interior.exprInterior` and `Interior.dual`; and what is built on them) left the
theory on 2026-11-10. Will: [the owner's words; kept in the source repository] (W-091; `theory/changes/TC-036-angle-test-from-a-out.md`). The results in this file stand
as mathematics and as history, not as theory; this note changes no statement, definition or proof.

*Rest on the angle test:* its main results, 40 of 54 declarations: everything on
`InsideToOutside.factDual` (`isClosed_factDual`, `factDual_iUnion`, `admitted`, `excluded`,
`admitted_*`, `excluded_*`, `tsum_excluded_*`, `tendsto_excluded`, `tendsto_remaining`,
`factDual_insert_*`, `exists_unoccupied_redundant`, `exists_outside_admitted_of_tilt`,
`never_saturated`, `never_saturated_events`, `tiltFacts_never_saturated`,
`factDual_limit_tiltFacts`, `limitAdmitted_tiltFacts`, `volume_excluded_tiltFacts_pos`) and the
lemmas `pair_add_left`, `pair_zero_left`. *Do not rest on it:* 14 declarations: `limitFacts`,
`volume_cone_diff_countable`, `exists_unoccupied`, `tilt`, `tiltFacts` and their facts
(`tilt_nonneg`, `tilt_lt_one`, `tilt_mono`, `tendsto_tilt`, `tiltFacts_mono`,
`tiltFacts_subset_cone`, `tiltFacts_strict`, ...).

Where text below calls any of this ruled, approved, adopted, core or theory, it records the status
before 2026-11-10.

Session 62d1a55c, 2026-11-10, no tracker issue (the brief says so). Results:
`records/runs/20261110-inside-to-outside/saturation-RESULTS.md`. Outside the build root
(`Obelisk.lean` does not import it): build with `lake build ObeliskV1.FactSaturation`; axioms in
`check/FactSaturationAxioms.lean`. Builds on `Obelisk.InsideToOutside` (imported, not edited).

## Will's question, verbatim (ledger `dec-20261110-eventually-no-new-room-question`)

[the owner's words; kept in the source repository]

Nothing below is a ruling of Will's. **Everything else in this file is the agent's**: the
encoding, the reading of his question, the names and the statements. **Every definition is an ADDED
candidate encoding and adopts nothing.** No tent, drawing or drawn volume appears; L3, V, the State
Law and H1 are not mentioned or redefined; activation is not mentioned.

## How [the owner's words; kept in the source repository] is read (the agent's)

Events are indexed by `ℕ`: event `n` is the `n`-th occurrence, with no clock and no durations.
[the owner's words; kept in the source repository] (`∀ᶠ n in atTop` on `ℕ`, equivalently a
finite exceptional set). At each event facts are added, never removed: `F : ℕ → Set Point` is
monotone and every fact lies in the cone. What the facts admit outside, inside Will's cylinder, is
`admitted (F n) = cylinder ∩ factDual (F n)` (`factDual` from `InsideToOutside`, unchanged).
[Note 2026-11-11 (agent-written, review of TC-037 #135): [the owner's words; kept in the source repository] in this module is the cylinder of W-088 (superseded by W-092).]

## Results (plain words; section numbers are the file's)

1. **The admitted region only shrinks, and never below the cone** (§1). `admitted_antitone`; the
   region all events together admit is the one the union of all facts admits
   (`iInter_admitted`); it always contains the whole cone, surface included
   (`cone_subset_limitAdmitted`).
2. **Finite room, so eventually almost nothing new** (§2). The room newly excluded at event `n`,
   `excluded F n = admitted (F n) \ admitted (F (n+1))`, is measurable, these are disjoint, and
   their union is everything ever excluded (`iUnion_excluded`). Their volumes add up to the volume
   of what was ever excluded (`tsum_excluded_eq`), at most the room between cone and cylinder,
   `2π/3` (`tsum_excluded_le`). Hence for every `ε > 0` only finitely many events exclude `ε` or
   more (`finite_excluded_ge`, `finite_excluded_gt`), the excluded room per event tends to zero
   (`tendsto_excluded`), and, stronger, the room that all *future* events together will still
   exclude tends to zero (`tendsto_remaining`). Scope (review finding 2): this is mostly generic
   measure theory, true of any decreasing family of measurable sets inside a set of finite
   measure; the Obelisk-specific part is only that the cone is always kept, so the store is the
   ring `cylinder \ cone` of volume `2π/3`. It depends on Lebesgue volume as the measure of room
   (the agent's encoding), gives no rate, and says nothing about which places remain admitted.
3. **Places never run out, but stop mattering** (§3). A countable set of facts leaves the cone's
   full volume unoccupied (`volume_cone_diff_countable`, `exists_unoccupied`). A new fact changes
   nothing exactly when it pairs non-negatively with everything the old facts admit
   (`factDual_insert_eq_iff`); in particular a fact on the ray from A through an existing fact
   (`factDual_insert_ray`) or any non-negative combination of existing directions
   (`factDual_insert_comb`). For a finite set of facts with one fact other than A, there is always
   a place in the cone not holding a fact whose occupation leaves the admitted region unchanged
   (`exists_unoccupied_redundant`; it needs only the one fact in the cone, not `F ⊆ cone`): new
   occupancy without new constraint. "Room" here means unoccupied places in the cone, a different
   reading from §2's shrinking outside region (review finding 3).
4. **Not reached under a hypothesis** (§4). *If* the facts are finitely many and all strictly
   inside the cone (off the surface), they always leave a place strictly outside the cone, where
   cells may sit, admitted (`never_saturated`): under that hypothesis the admitted region is never
   just the cone. Without it, saturation can be reached: facts filling the cone, surface included,
   admit exactly the cone (`admitted_cone`). Yet an increasing sequence of facts strictly inside
   the cone can have the cone itself as its limit (`tiltFacts`, `limitAdmitted_tiltFacts`), the
   same as full facts give (`admitted_cone`), with every event excluding room of positive volume
   (`volume_excluded_tiltFacts_pos`) and the total exactly `2π/3` (`tsum_excluded_tiltFacts`). The
   sets `tiltFacts n` are infinite; a version with finitely many facts per event is not proved here.

The connection to [the owner's words; kept in the source repository] (T6) and to H1 is in `saturation-RESULTS.md`, as the
agent's reading, not adopted; it is not encoded here.
-/

namespace ObeliskV1.FactSaturation

open ObeliskV1 ObeliskV1.Interior ObeliskV1.Expressionspace ObeliskV1.InsideToOutside Set Filter Topology
  MeasureTheory

noncomputable section

/-! ## 0. Supporting facts about the dual -/

/-- The dual of any set of facts is closed. -/
theorem isClosed_factDual (F : Set Point) : IsClosed (factDual F) := by
  rw [factDual_eq_iInter]
  refine isClosed_iInter fun q => isClosed_iInter fun _ => ?_
  have : factDual {q} = {p : Point | 0 ≤ inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)} := by
    ext p; exact mem_factDual_singleton q p
  rw [this]
  exact isClosed_le continuous_const
    ((continuous_const.inner continuous_fst).add
      (continuous_const.mul (continuous_const.sub continuous_snd)))

/-- The dual of a union is the intersection of the duals. -/
theorem factDual_iUnion {ι : Type*} (F : ι → Set Point) :
    factDual (⋃ i, F i) = ⋂ i, factDual (F i) := by
  ext p
  simp only [factDual, mem_ofPred_eq, mem_iUnion, mem_iInter]
  constructor
  · intro h i q hq; exact h q ⟨i, hq⟩
  · rintro h q ⟨i, hq⟩; exact h i q hq

/-! ## 1. Events add facts; the admitted region shrinks, never below the cone -/

/-- ADDED candidate encoding, adopts nothing. What a set of facts admits inside Will's cylinder.
[Note 2026-11-11 (agent-written, review of TC-037 #135): [the owner's words; kept in the source repository] is the cylinder of W-088 (superseded by W-092).] -/
def admitted (F : Set Point) : Set Point := cylinder ∩ factDual F

/-- ADDED candidate encoding, adopts nothing. The facts held after all events: the union. -/
def limitFacts (F : ℕ → Set Point) : Set Point := ⋃ n, F n

/-- ADDED candidate encoding, adopts nothing. The room newly excluded at event `n`: admitted
before the event, not after it. -/
def excluded (F : ℕ → Set Point) (n : ℕ) : Set Point := admitted (F n) \ admitted (F (n + 1))

theorem measurableSet_admitted (F : Set Point) : MeasurableSet (admitted F) :=
  (cylinder_isClosed.inter (isClosed_factDual F)).measurableSet

theorem measurableSet_excluded (F : ℕ → Set Point) (n : ℕ) : MeasurableSet (excluded F n) :=
  (measurableSet_admitted _).diff (measurableSet_admitted _)

theorem admitted_anti {F G : Set Point} (h : F ⊆ G) : admitted G ⊆ admitted F :=
  inter_subset_inter_right _ (factDual_anti h)

/-- **More events, less admitted room**: when facts only accumulate, the admitted regions
decrease. -/
theorem admitted_antitone {F : ℕ → Set Point} (hF : Monotone F) :
    Antitone fun n => admitted (F n) :=
  fun _ _ hmn => admitted_anti (hF hmn)

/-- What all events together admit is what the union of all facts admits. -/
theorem iInter_admitted (F : ℕ → Set Point) :
    ⋂ n, admitted (F n) = admitted (limitFacts F) := by
  rw [admitted, limitFacts, factDual_iUnion, inter_iInter]; rfl

/-- For facts in the cone, every place of the cone is admitted. -/
theorem cone_subset_admitted {F : Set Point} (hF : F ⊆ cone) : cone ⊆ admitted F :=
  fun _ hp => ⟨cone_subset_cylinder hp, cone_subset_factDual hF hp⟩

/-- **The facts can never constrain below the cone.** However many events, the whole cone, surface
included, stays admitted in the limit. -/
theorem cone_subset_limitAdmitted {F : ℕ → Set Point} (hc : ∀ n, F n ⊆ cone) :
    cone ⊆ admitted (limitFacts F) :=
  cone_subset_admitted (iUnion_subset hc)

/-- Inside the cylinder, the facts filling the cone admit exactly the cone. -/
theorem admitted_cone : admitted cone = cone := by
  apply le_antisymm
  · rintro p ⟨hcyl, hD⟩
    have hs : p ∈ factDual cone ∩ slab := ⟨hD, hcyl.1, hcyl.2.1⟩
    rw [factDual_inter_slab, dualIn_cone] at hs
    exact hs
  · exact cone_subset_admitted le_rfl

/-! ## 2. Finite room: all but finitely many events change the outside by less than any amount -/

theorem excluded_subset_admitted (F : ℕ → Set Point) (n : ℕ) :
    excluded F n ⊆ admitted (F n) := sdiff_subset

/-- What is excluded at an event never meets the cone and stays in the cylinder. -/
theorem excluded_subset_room {F : ℕ → Set Point} (hc : ∀ n, F n ⊆ cone) (n : ℕ) :
    excluded F n ⊆ cylinder \ cone :=
  fun _ hp => ⟨hp.1.1, fun hcone => hp.2 (cone_subset_admitted (hc (n + 1)) hcone)⟩

/-- Room excluded at different events is disjoint. -/
theorem pairwise_disjoint_excluded {F : ℕ → Set Point} (hF : Monotone F) :
    Pairwise (Function.onFun Disjoint (excluded F)) := by
  have key : ∀ m n, m < n → Disjoint (excluded F m) (excluded F n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro p hm hn
    exact hm.2 (admitted_antitone hF (Nat.succ_le_of_lt hmn) hn.1)
  intro m n hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key m n h
  · exact (key n m h).symm

/-- Everything ever excluded is the union of what each event excluded. -/
theorem iUnion_excluded {F : ℕ → Set Point} (hF : Monotone F) :
    ⋃ n, excluded F n = admitted (F 0) \ admitted (limitFacts F) := by
  rw [← iInter_admitted]
  ext p
  simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_iInter, excluded, not_forall]
  constructor
  · rintro ⟨n, hn, hn'⟩
    exact ⟨admitted_antitone hF (Nat.zero_le n) hn, n + 1, hn'⟩
  · classical
    rintro ⟨h0, hex⟩
    let k := Nat.find hex
    have hk : p ∉ admitted (F k) := Nat.find_spec hex
    have hk0 : k ≠ 0 := by
      intro h; rw [h] at hk; exact hk h0
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hjlt : j < k := by omega
    have hpj : p ∈ admitted (F j) := by
      by_contra hn; exact Nat.find_min hex hjlt hn
    refine ⟨j, hpj, ?_⟩
    rw [show j + 1 = k by omega]; exact hk

/-- The volumes excluded event by event add up to the volume ever excluded. -/
theorem tsum_excluded_eq {F : ℕ → Set Point} (hF : Monotone F) :
    ∑' n, volume (excluded F n) = volume (admitted (F 0) \ admitted (limitFacts F)) := by
  rw [← iUnion_excluded hF,
    measure_iUnion (pairwise_disjoint_excluded hF) (measurableSet_excluded F)]

/-- **Finite room.** The volumes newly excluded at the events add up to at most the room between
the cone and the cylinder, `2π/3`. Generic measure theory apart from `excluded_subset_room` (the
cone is always kept); Lebesgue volume is the agent's measure of room. -/
theorem tsum_excluded_le {F : ℕ → Set Point} (hF : Monotone F) (hc : ∀ n, F n ⊆ cone) :
    ∑' n, volume (excluded F n) ≤ ENNReal.ofReal (2 * Real.pi / 3) := by
  rw [← volume_room, ← measure_iUnion (pairwise_disjoint_excluded hF) (measurableSet_excluded F)]
  exact measure_mono (iUnion_subset (excluded_subset_room hc))

theorem tsum_excluded_ne_top {F : ℕ → Set Point} (hF : Monotone F) (hc : ∀ n, F n ⊆ cone) :
    ∑' n, volume (excluded F n) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tsum_excluded_le hF hc)

/-- **Eventually, in the event sense.** For any amount `ε > 0`, only finitely many events exclude
`ε` or more of new room. -/
theorem finite_excluded_ge {F : ℕ → Set Point} (hF : Monotone F) (hc : ∀ n, F n ⊆ cone)
    {ε : ENNReal} (hε : ε ≠ 0) : {n | ε ≤ volume (excluded F n)}.Finite :=
  ENNReal.finite_const_le_of_tsum_ne_top (tsum_excluded_ne_top hF hc) hε

/-- The same, with a real amount and a strict inequality, as the question was put. -/
theorem finite_excluded_gt {F : ℕ → Set Point} (hF : Monotone F) (hc : ∀ n, F n ⊆ cone)
    {ε : ℝ} (hε : 0 < ε) : {n | ENNReal.ofReal ε < volume (excluded F n)}.Finite :=
  (finite_excluded_ge hF hc (ENNReal.ofReal_pos.mpr hε).ne').subset
    fun n (hn : ENNReal.ofReal ε < volume (excluded F n)) => le_of_lt hn

/-- The excluded room per event tends to zero along the events. -/
theorem tendsto_excluded {F : ℕ → Set Point} (hF : Monotone F) (hc : ∀ n, F n ⊆ cone) :
    Tendsto (fun n => volume (excluded F n)) atTop (𝓝 0) :=
  ENNReal.tendsto_atTop_zero_of_tsum_ne_top (tsum_excluded_ne_top hF hc)

/-- At all but finitely many events, the room newly excluded is below any fixed amount. -/
theorem eventually_excluded_lt {F : ℕ → Set Point} (hF : Monotone F) (hc : ∀ n, F n ⊆ cone)
    {ε : ENNReal} (hε : 0 < ε) : ∀ᶠ n in atTop, volume (excluded F n) < ε :=
  (tendsto_excluded hF hc).eventually (gt_mem_nhds hε)

/-- **Stronger: what all future events together will still exclude tends to zero.** The room
admitted at event `n` but not in the limit shrinks to nothing. -/
theorem tendsto_remaining {F : ℕ → Set Point} (hF : Monotone F) :
    Tendsto (fun n => volume (admitted (F n) \ admitted (limitFacts F))) atTop (𝓝 0) := by
  have hanti : Antitone fun n => admitted (F n) \ admitted (limitFacts F) :=
    fun _ _ hmn => sdiff_subset_sdiff_left (admitted_antitone hF hmn)
  have hfin : ∃ n, volume (admitted (F n) \ admitted (limitFacts F)) ≠ ⊤ := by
    refine ⟨0, ne_top_of_le_ne_top (b := volume cylinder) ?_ (measure_mono ?_)⟩
    · rw [volume_cylinder]; exact ENNReal.ofReal_ne_top
    · exact sdiff_subset.trans inter_subset_left
  have h := tendsto_measure_iInter_atTop
    (fun n => ((measurableSet_admitted (F n)).diff (measurableSet_admitted _)).nullMeasurableSet)
    hanti hfin
  have hempty : ⋂ n, admitted (F n) \ admitted (limitFacts F) = ∅ := by
    ext p
    simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_forall]
    by_contra h
    simp only [not_exists, not_not] at h
    exact (h 0).2 (by rw [← iInter_admitted]; exact Set.mem_iInter.mpr fun n => (h n).1)
  rw [hempty, measure_empty] at h
  exact h

/-! ## 3. Places never run out, but new places stop mattering -/

/-- A countable set of facts occupies none of the cone's volume. -/
theorem volume_cone_diff_countable {F : Set Point} (hF : F.Countable) :
    volume (cone \ F) = ENNReal.ofReal (Real.pi / 3) := by
  have h0 : volume F = 0 := by
    rw [Measure.volume_eq_prod]; exact hF.measure_zero _
  rw [measure_sdiff_null h0, volume_cone]

/-- **There is always an unoccupied place in the cone** while the facts are countable. -/
theorem exists_unoccupied {F : Set Point} (hF : F.Countable) : ∃ q ∈ cone, q ∉ F := by
  have hpos : volume (cone \ F) ≠ 0 := by
    rw [volume_cone_diff_countable hF]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨q, hq⟩ := nonempty_of_measure_ne_zero hpos
  exact ⟨q, hq.1, hq.2⟩

/-- **When a new fact changes nothing.** Adding the fact `q'` leaves the dual unchanged exactly
when `q'` pairs non-negatively with every place the old facts admit. (By the bipolar theorem, not
proved here, these are the facts whose direction from A lies in the closed convex cone generated by
the old facts' directions.) -/
theorem factDual_insert_eq_iff (F : Set Point) (q' : Point) :
    factDual (insert q' F) = factDual F ↔ ∀ p ∈ factDual F, 0 ≤ pair (fromA q') (fromA p) := by
  constructor
  · intro h p hp
    rw [← h] at hp
    exact hp q' (mem_insert q' F)
  · intro h
    apply le_antisymm (factDual_anti (subset_insert q' F))
    intro p hp q hq
    rcases (mem_insert_iff).mp hq with rfl | hq
    · exact h p hp
    · exact hp q hq

/-- **A fact on a ray already held changes nothing.** -/
theorem factDual_insert_ray {F : Set Point} {q q' : Point} (hq : q ∈ F) {c : ℝ} (hc : 0 < c)
    (h : fromA q' = c • fromA q) : factDual (insert q' F) = factDual F := by
  rw [factDual_insert_eq_iff]
  intro p hp
  rw [h, pair_smul_left]
  exact mul_nonneg hc.le (hp q hq)

lemma pair_add_left (y y' q : Plane × ℝ) : pair (y + y') q = pair y q + pair y' q := by
  simp only [pair, Prod.fst_add, Prod.snd_add, inner_add_left]; ring

lemma pair_zero_left (q : Plane × ℝ) : pair 0 q = 0 := by
  simp [pair]

/-- **A fact whose direction is a non-negative combination of held directions changes nothing.** -/
theorem factDual_insert_comb {F : Set Point} {ι : Type*} (s : Finset ι) (g : ι → Point)
    (c : ι → ℝ) (hg : ∀ i ∈ s, g i ∈ F) (hc : ∀ i ∈ s, 0 ≤ c i) {q' : Point}
    (h : fromA q' = ∑ i ∈ s, c i • fromA (g i)) : factDual (insert q' F) = factDual F := by
  classical
  rw [factDual_insert_eq_iff]
  intro p hp
  rw [h]
  have key : ∀ t : Finset ι, t ⊆ s → 0 ≤ pair (∑ i ∈ t, c i • fromA (g i)) (fromA p) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [pair_zero_left]
    | insert a t ha ih =>
      intro hts
      rw [Finset.sum_insert ha, pair_add_left, pair_smul_left]
      have has : a ∈ s := hts (Finset.mem_insert_self a t)
      exact add_nonneg (mul_nonneg (hc a has) (hp (g a) (hg a has)))
        (ih ((Finset.subset_insert a t).trans hts))
  exact key s le_rfl

/-- **New occupancy without new constraint.** For a finite set of facts holding a fact of the cone
other than A (the other facts need not lie in the cone), some place of the cone holds no fact,
and occupying it leaves what the facts admit unchanged: it lies on the ray from A through a fact
already held. -/
theorem exists_unoccupied_redundant {F : Set Point} (hfin : F.Finite) {q : Point} (hq : q ∈ F)
    (hqc : q ∈ cone) (hqA : q ≠ apexPt) :
    ∃ q' ∈ cone, q' ∉ F ∧ factDual (insert q' F) = factDual F ∧
      admitted (insert q' F) = admitted F := by
  have hne : fromA q ≠ 0 := by
    intro h0
    apply hqA
    have h1 : q.1 = 0 := congrArg Prod.fst h0
    have h2 : 1 - q.2 = 0 := congrArg Prod.snd h0
    obtain ⟨x, z⟩ := q
    simp only at h1 h2
    simp only [apexPt, Prod.mk.injEq]
    exact ⟨h1, by linarith⟩
  have hinj : InjOn (fun t : ℝ => towardA t q) (Ioo 0 1) := by
    intro s _ t _ hst
    have h := congrArg fromA hst
    simp only [fromA_towardA] at h
    exact smul_left_injective ℝ hne h
  obtain ⟨q', hq'img, hq'F⟩ := ((Set.Ioo_infinite zero_lt_one).image hinj).exists_notMem_finite hfin
  obtain ⟨t, ht, rfl⟩ := hq'img
  have hD : factDual (insert (towardA t q) F) = factDual F :=
    factDual_insert_ray hq ht.1 (fromA_towardA t q)
  exact ⟨towardA t q, towardA_mem_cone ⟨ht.1.le, ht.2.le⟩ hqc, hq'F, hD, by rw [admitted, hD]; rfl⟩

/-- An event whose new facts leave the dual unchanged excludes nothing: the factspace is only
defined differently there. -/
theorem excluded_eq_empty_of_factDual_eq {F : ℕ → Set Point} {n : ℕ}
    (h : factDual (F (n + 1)) = factDual (F n)) : excluded F n = ∅ := by
  rw [excluded, admitted, admitted, h, sdiff_self]

/-! ## 4. Not reached with finitely many interior facts; a limit can reach it -/

/-- Facts within a tilt `κ < 1` from A admit some place strictly outside the cone where cells may
sit (below A's height, inside the cylinder). -/
theorem exists_outside_admitted_of_tilt {F : Set Point} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hF : ∀ q ∈ F, q ∈ cone ∧ ‖q.1‖ ≤ κ * (1 - q.2)) :
    ∃ p ∈ exprRegion, p ∉ cone ∧ p ∈ admitted F := by
  set r : ℝ := 1 / (1 + κ) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr : ‖r • dirVec 0‖ = r := by
    rw [norm_smul, norm_dirVec, mul_one, Real.norm_of_nonneg hr0]
  have hr1 : r ≤ 1 := by rw [hrdef, div_le_one (by linarith)]; linarith
  have hrh : 1 / 2 < r := by rw [hrdef, lt_div_iff₀ (by linarith)]; linarith
  have hκr : κ * r ≤ 1 / 2 := by
    rw [hrdef, show κ * (1 / (1 + κ)) = κ / (1 + κ) by ring, div_le_iff₀ (by linarith)]; linarith
  refine ⟨(r • dirVec 0, 1 / 2), ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨⟨?_, ?_, ?_⟩, admits_of_tilt hF ?_⟩⟩
  · show (0 : ℝ) ≤ 1 / 2; norm_num
  · show (1 / 2 : ℝ) < 1; norm_num
  · show 1 - 1 / 2 ≤ ‖r • dirVec 0‖; rw [hr]; linarith
  · show ‖r • dirVec 0‖ ≤ 1; rw [hr]; exact hr1
  · rintro ⟨-, -, h⟩
    change ‖r • dirVec 0‖ ≤ 1 - 1 / 2 at h
    rw [hr] at h; linarith
  · show (0 : ℝ) ≤ 1 / 2; norm_num
  · show (1 / 2 : ℝ) ≤ 1; norm_num
  · show ‖r • dirVec 0‖ ≤ 1; rw [hr]; exact hr1
  · show κ * ‖r • dirVec 0‖ ≤ 1 - 1 / 2; rw [hr]; linarith

/-- **Not saturated, under this hypothesis.** Finitely many facts, all strictly inside the
cone (off the surface), always admit some place strictly outside the cone where cells may sit: the
admitted region is never only the cone and its surface. The hypothesis matters: facts on the
surface can saturate (the whole cone as facts admits exactly the cone, `admitted_cone`). -/
theorem never_saturated {F : Set Point} (hfin : F.Finite)
    (hF : ∀ q ∈ F, q ∈ cone ∧ ‖q.1‖ < 1 - q.2) :
    ∃ p ∈ exprRegion, p ∉ cone ∧ p ∈ admitted F := by
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_tilt_bound hfin hF
  exact exists_outside_admitted_of_tilt hκ0 hκ1 hκ

/-- The same along events, under the same hypothesis: if every event holds finitely many facts,
all strictly inside the cone, no event's admitted region is the cone. -/
theorem never_saturated_events {F : ℕ → Set Point} (hfin : ∀ n, (F n).Finite)
    (hF : ∀ n, ∀ q ∈ F n, q ∈ cone ∧ ‖q.1‖ < 1 - q.2) (n : ℕ) :
    admitted (F n) ≠ cone := by
  obtain ⟨p, -, hpc, hp⟩ := never_saturated (hfin n) (hF n)
  intro h; rw [h] at hp; exact hpc hp

/-- ADDED candidate encoding, adopts nothing. The tilt allowed at event `n`: `1 − 1/(n+1)`, from
`0` toward `1`. -/
def tilt (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)

/-- ADDED candidate encoding, adopts nothing. An example sequence of facts: at event `n`, every
place of the cone below A within tilt `tilt n` from the axis. All are strictly inside the cone. -/
def tiltFacts (n : ℕ) : Set Point := {q | 0 ≤ q.2 ∧ q.2 < 1 ∧ ‖q.1‖ ≤ tilt n * (1 - q.2)}

lemma tilt_nonneg (n : ℕ) : 0 ≤ tilt n := by
  unfold tilt
  rw [sub_nonneg, div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma tilt_lt_one (n : ℕ) : tilt n < 1 := by
  unfold tilt; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma tilt_lt_succ (n : ℕ) : tilt n < tilt (n + 1) := by
  unfold tilt
  have h : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith
  linarith

lemma tilt_mono : Monotone tilt := monotone_nat_of_le_succ fun n => (tilt_lt_succ n).le

lemma tendsto_tilt : Tendsto tilt atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h
  exact h

theorem tiltFacts_mono : Monotone tiltFacts := by
  intro m n hmn q ⟨h0, h1, hq⟩
  exact ⟨h0, h1, hq.trans (mul_le_mul_of_nonneg_right (tilt_mono hmn) (by linarith))⟩

theorem tiltFacts_tilt (n : ℕ) : ∀ q ∈ tiltFacts n, q ∈ cone ∧ ‖q.1‖ ≤ tilt n * (1 - q.2) := by
  rintro q ⟨h0, h1, hq⟩
  refine ⟨⟨h0, h1.le, hq.trans ?_⟩, hq⟩
  have := tilt_lt_one n
  nlinarith

theorem tiltFacts_subset_cone (n : ℕ) : tiltFacts n ⊆ cone := fun q hq => (tiltFacts_tilt n q hq).1

/-- Every fact of the example is strictly inside the cone, off the surface. -/
theorem tiltFacts_strict (n : ℕ) : ∀ q ∈ tiltFacts n, q ∈ cone ∧ ‖q.1‖ < 1 - q.2 := by
  rintro q hq
  refine ⟨tiltFacts_subset_cone n hq, ?_⟩
  obtain ⟨_, h1, h⟩ := hq
  have := tilt_lt_one n
  have ht : 0 < 1 - q.2 := by linarith
  nlinarith

/-- In the example, no event is saturated. -/
theorem tiltFacts_never_saturated (n : ℕ) :
    ∃ p ∈ exprRegion, p ∉ cone ∧ p ∈ admitted (tiltFacts n) :=
  exists_outside_admitted_of_tilt (tilt_nonneg n) (tilt_lt_one n) (tiltFacts_tilt n)

/-- **Yet the limit is full.** The facts of all events together admit exactly what the whole cone
admits. -/
theorem factDual_limit_tiltFacts : factDual (limitFacts tiltFacts) = factDual cone := by
  apply le_antisymm
  · intro p hp q hq
    obtain ⟨hq0, hq1, hqx⟩ := hq
    rcases hq1.lt_or_eq with hlt | heq
    · have hb : ∀ n, 0 ≤ tilt n * inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2) := by
        intro n
        have hmem : ((tilt n • q.1, q.2) : Point) ∈ limitFacts tiltFacts := by
          refine mem_iUnion.mpr ⟨n, hq0, hlt, ?_⟩
          show ‖tilt n • q.1‖ ≤ tilt n * (1 - q.2)
          rw [norm_smul, Real.norm_of_nonneg (tilt_nonneg n)]
          exact mul_le_mul_of_nonneg_left hqx (tilt_nonneg n)
        have := hp _ hmem
        simpa [pair, fromA, real_inner_smul_left] using this
      have ht : Tendsto (fun n => tilt n * inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2)) atTop
          (𝓝 (1 * inner ℝ q.1 p.1 + (1 - q.2) * (1 - p.2))) :=
        (tendsto_tilt.mul tendsto_const_nhds).add tendsto_const_nhds
      have := ge_of_tendsto' ht hb
      rw [one_mul] at this
      exact this
    · have hA : q = apexPt := cone_top q ⟨hq0, hq1, hqx⟩ heq
      rw [hA, Interior.pair_comm, pair_apex]
  · exact factDual_anti (iUnion_subset tiltFacts_subset_cone)

/-- **The limit admits only the cone**, the same as full facts give (`admitted_cone`). -/
theorem limitAdmitted_tiltFacts : admitted (limitFacts tiltFacts) = cone := by
  rw [admitted, factDual_limit_tiltFacts, ← admitted, admitted_cone]

/-- The first event's facts lie on the axis and admit the whole cylinder. -/
theorem admitted_tiltFacts_zero : admitted (tiltFacts 0) = cylinder := by
  apply le_antisymm inter_subset_left
  intro p hp
  refine ⟨hp, fun q hq => ?_⟩
  obtain ⟨_, h1, hx⟩ := hq
  have h0 : q.1 = 0 := by
    have : tilt 0 = 0 := by simp [tilt]
    rw [this, zero_mul] at hx
    exact norm_le_zero_iff.mp hx
  exact axis_fact_admits h0 h1.le ⟨hp.1, hp.2.1⟩ q (mem_singleton q)

/-- In the example, the room excluded event by event adds up to the whole room between the cone and
the cylinder: the bound `2π/3` of `tsum_excluded_le` is attained. -/
theorem tsum_excluded_tiltFacts :
    ∑' n, volume (excluded tiltFacts n) = ENNReal.ofReal (2 * Real.pi / 3) := by
  rw [tsum_excluded_eq tiltFacts_mono, admitted_tiltFacts_zero, limitAdmitted_tiltFacts,
    volume_room]

/-- **In the example, every event excludes new room of positive volume**: no event is only the
same factspace defined differently. -/
theorem volume_excluded_tiltFacts_pos (n : ℕ) : 0 < volume (excluded tiltFacts n) := by
  set κ := tilt n with hκ
  set κ' := tilt (n + 1) with hκ'
  set e : Plane := dirVec 0
  have hκ0 : 0 ≤ κ := tilt_nonneg n
  have hκκ' : κ < κ' := tilt_lt_succ n
  have hκ'1 : κ' < 1 := tilt_lt_one (n + 1)
  have he : ‖e‖ = 1 := norm_dirVec 0
  have hee : inner ℝ e e = (1 : ℝ) := inner_dirVec_self 0
  let U : Set Point := {p | ‖p.1‖ < 1} ∩ ({p | 0 < p.2} ∩ ({p | κ * ‖p.1‖ < 1 - p.2} ∩
    {p | 1 - p.2 < κ' * inner ℝ e p.1}))
  have hU : IsOpen U := by
    refine (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt (continuous_const.mul (continuous_norm.comp continuous_fst))
        (continuous_const.sub continuous_snd)).inter
      (isOpen_lt (continuous_const.sub continuous_snd)
        (by fun_prop))))
  have hUne : U.Nonempty := by
    refine ⟨((1 / 2 : ℝ) • e, 1 - (κ + κ') / 4), ?_, ?_, ?_, ?_⟩
    · show ‖(1 / 2 : ℝ) • e‖ < 1
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by norm_num)]; norm_num
    · show (0 : ℝ) < 1 - (κ + κ') / 4; linarith
    · show κ * ‖(1 / 2 : ℝ) • e‖ < 1 - (1 - (κ + κ') / 4)
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by norm_num)]; linarith
    · show 1 - (1 - (κ + κ') / 4) < κ' * inner ℝ e ((1 / 2 : ℝ) • e)
      rw [real_inner_smul_right, hee]; linarith
  have hsub : U ⊆ excluded tiltFacts n := by
    rintro p ⟨hp1, hp0, hpk, hpe⟩
    change ‖p.1‖ < 1 at hp1
    change 0 < p.2 at hp0
    change κ * ‖p.1‖ < 1 - p.2 at hpk
    change 1 - p.2 < κ' * inner ℝ e p.1 at hpe
    have hz1 : p.2 < 1 := by nlinarith [norm_nonneg p.1]
    refine ⟨⟨⟨hp0.le, hz1.le, hp1.le⟩, admits_of_tilt (tiltFacts_tilt n) hpk.le⟩, ?_⟩
    rintro ⟨-, hD⟩
    have hq : ((-κ') • e, (0 : ℝ)) ∈ tiltFacts (n + 1) := by
      refine ⟨le_rfl, zero_lt_one, ?_⟩
      show ‖(-κ') • e‖ ≤ tilt (n + 1) * (1 - 0)
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (hκ0.trans hκκ'.le), sub_zero, mul_one]
    have := hD _ hq
    simp only [pair, fromA, real_inner_smul_left, sub_zero, one_mul] at this
    linarith
  exact (hU.measure_pos volume hUne).trans_le (measure_mono hsub)

end

end ObeliskV1.FactSaturation
