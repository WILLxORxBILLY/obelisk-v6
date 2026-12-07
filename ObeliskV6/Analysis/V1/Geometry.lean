import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Geometry.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The reference geometry (RULES.md §A–B)

Sources: §2 (right cone); S13 (expressions outside the cone); S15, S39, S40 (height, apex,
direction of height); S26 (residual space and volume); Will's answers of 2026-10-11 in GAPS.md:
G07 (an expression is a point), G08 (residual = state space minus cone), G09 (direction carries
the local/global and input/output mix, distance carries departure), G10 (unit height, 45° sides),
G18 and G29 (true scales; poles a quarter-turn apart), G24 (content fixes the ray; compatibility
falls with departure), G25 (no rule on whether the gap reaches zero; H1 is a hypothesis).

Status: approved encoding, not ratified. Will approved the formal encoding in five items (S52,
2026-10-11/12, [the owner's words; kept in the source repository]); the original header said
[the owner's words; kept in the source repository]. Later rulings are applied by TC-020 (2026-10-22, the cell module beside this
one) and TC-030 (2026-10-29; Will, W-071: [the owner's words; kept in the source repository]; tracker #107), which edits this file. The
original is kept byte-for-byte at `history/2026-10-29-canonicle-originals/Obelisk/Geometry.lean`.
The structures carry their rules as fields; no global `axiom` is declared.

TC-030 changes here: `Placement` no longer carries a ray per content (`ray`, `on_ray`). G24's
[the owner's words; kept in the source repository]; W-025: [the owner's words; kept in the source repository], for direction). The old field is now the named assumption `Placement.OlderEncodingFixedRay`,
stated as an explicit hypothesis by the results that need it. Cells are the units (W-018: [the owner's words; kept in the source repository]); the cell placement is `Cells` in
`Obelisk/Cells.lean`. `Place.Outside` keeps every place on or beyond the reference surface, the
place expressions had (S13; carried to cells by W-018).
-/

namespace ObeliskV1

open Real

noncomputable section

/-! ## Places in true-scale cylindrical coordinates (G09, G18, G29) -/

/-- A place in A's local space: height (0 = material end, 1 = A), direction around the central
axis, and distance from that axis. -/
structure Place where
  height : ℝ
  direction : Real.Angle
  axisDist : ℝ
  height_mem : height ∈ Set.Icc (0 : ℝ) 1
  dist_nonneg : 0 ≤ axisDist

/-- The cone's radius at height `h`: base radius 1, apex at height 1, 45° sides (G10). -/
def coneRadius (h : ℝ) : ℝ := 1 - h

/-- Where expressions sit: on or beyond the reference surface, never at the apex, which is
reserved for A (S13, S39; G24 Q20c line 1; review item 3, Will 2026-10-11). -/
def Place.Outside (p : Place) : Prop :=
  coneRadius p.height ≤ p.axisDist ∧ ¬ (p.height = 1 ∧ p.axisDist = 0)

/-- Departure from the reference surface along the ray (G09). -/
def Place.departure (p : Place) : ℝ := p.axisDist - coneRadius p.height

/-- The four poles of the horizontal axes, a quarter-turn apart (G29). Which pole sits at 0° is
labelling only. -/
def globalDir : Real.Angle := (0 : ℝ)
def outputDir : Real.Angle := (π / 2 : ℝ)
def localDir : Real.Angle := (π : ℝ)
def inputDir : Real.Angle := (-(π / 2) : ℝ)

theorem Place.departure_nonneg (p : Place) (h : p.Outside) : 0 ≤ p.departure := by
  unfold Place.departure; linarith [h.1]

/-- No expression sits at A: at the top height, every expression has some distance from the
axis (review item 3, Will 2026-10-11). -/
theorem Place.not_apex (p : Place) (h : p.Outside) (h1 : p.height = 1) : 0 < p.axisDist :=
  lt_of_le_of_ne p.dist_nonneg (fun h0 => h.2 ⟨h1, h0.symm⟩)

/-! ## Content, expressions and rays (G07, G24) -/

/-- Places labelled by expression, each expression labelled by a content: the units of the
2026-10-11 encoding. Every place is on or beyond the reference surface and not at the apex
(A13).

TC-030 (W-071; tracker #107): the fields `ray` and `on_ray` are removed. They said that content
fixes the ray, the same height and direction for all its expressions at every moment (A10; G24
Q20b), which Will withdrew (W-017, W-024, W-025). A result that needs the old picture states it as
the hypothesis `Placement.OlderEncodingFixedRay`. Content and expression are no longer units
(W-018); the names stay as unrenamed Lean identifiers, and the cell placement is `Cells`
(`Obelisk/Cells.lean`). -/
structure Placement (Content Expression : Type*) where
  expresses : Expression → Content
  place : Expression → Place
  outside : ∀ e, (place e).Outside

namespace Placement

variable {Ct Ex : Type*} (P : Placement Ct Ex)

/-- **Older-encoding assumption** (A10 as encoded on 2026-10-11; G24 Q20b): there is a ray per
content, a height and a direction, on which every expression of that content sits, so content
fixes height and direction at every moment. Will withdrew it (W-017: [the owner's words; kept in the source repository];
W-024: [the owner's words; kept in the source repository], for direction). It was the field `on_ray` of `Placement`; since TC-030
(tracker #107) it is imposed nowhere and appears only as an explicit hypothesis of the results
that hold for the older fixed-height picture. -/
def OlderEncodingFixedRay : Prop :=
  ∃ ray : Ct → ℝ × Real.Angle, ∀ e, (P.place e).height = (ray (P.expresses e)).1 ∧
    (P.place e).direction = (ray (P.expresses e)).2

/-- Alternative expressions of the same content sit at the same place iff they have the same
departure (G24 Q20c line 2). Since TC-030 this holds under the older-encoding assumption `hR`
only: without a fixed ray, two expressions of one content may sit at different heights or
directions with the same departure. -/
theorem same_content_place_eq_iff (hR : P.OlderEncodingFixedRay) (e₁ e₂ : Ex)
    (h : P.expresses e₁ = P.expresses e₂) :
    P.place e₁ = P.place e₂ ↔ (P.place e₁).departure = (P.place e₂).departure := by
  constructor
  · intro he; rw [he]
  · intro hd
    obtain ⟨ray, hray⟩ := hR
    obtain ⟨h₁, d₁⟩ := hray e₁
    obtain ⟨h₂, d₂⟩ := hray e₂
    rw [h] at h₁ d₁
    have hh : (P.place e₁).height = (P.place e₂).height := h₁.trans h₂.symm
    have hdir : (P.place e₁).direction = (P.place e₂).direction := d₁.trans d₂.symm
    have hdist : (P.place e₁).axisDist = (P.place e₂).axisDist := by
      unfold Place.departure at hd; rw [hh] at hd; linarith
    cases hp₁ : P.place e₁; cases hp₂ : P.place e₂
    simp only [hp₁, hp₂] at hh hdir hdist
    subst hh hdir hdist; rfl

end Placement

/-! ## Compatibility (G24 Q20c) -/

/-- What any compatibility measure must do: full (1) at zero departure, strictly falling as
departure grows, always positive. No formula is selected. -/
structure CompatFn where
  f : ℝ → ℝ
  at_zero : f 0 = 1
  anti : StrictAntiOn f (Set.Ici 0)
  pos : ∀ d, 0 ≤ d → 0 < f d

/-- **T12.** Less departure means more compatibility. -/
theorem CompatFn.more_compatible (c : CompatFn) (p q : Place) (hp : p.Outside) (hq : q.Outside)
    (h : p.departure < q.departure) : c.f q.departure < c.f p.departure :=
  c.anti (Set.mem_Ici.mpr (p.departure_nonneg hp)) (Set.mem_Ici.mpr (q.departure_nonneg hq)) h

/-- The class of compatibility measures is not empty. -/
def CompatFn.example : CompatFn where
  f d := 1 / (1 + d)
  at_zero := by norm_num
  anti := by
    intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    apply one_div_lt_one_div_of_lt <;> linarith
  pos := by intro d hd; positivity

/-- Content can be placed on a trajectory in A's space at all (G24 Q20c line 5). The definition
is about a height and a direction only. TC-030 note: the content reading has no referent for cells
(W-018; register row CL-120); for cells, placeability is `Cells`' `outside` and `height_lt_one`
fields. -/
def Applicable (ray : ℝ × Real.Angle) : Prop := ∃ p : Place, p.Outside ∧ p.height = ray.1 ∧
  p.direction = ray.2

/-- Every ray at a height in `[0,1]` is applicable: compatibility inside A's space is a matter of
degree (G24 Q20c, lines 4–5). -/
theorem applicable_of_height (h : ℝ) (θ : Real.Angle) (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    Applicable (h, θ) :=
  ⟨⟨h, θ, 1, hh, zero_le_one⟩, ⟨by unfold coneRadius; linarith [hh.1], by simp⟩, rfl, rfl⟩

/-- **T13 (S40).** The input direction occurs at every height: nothing forces the input pole
toward constitutive. -/
theorem input_at_every_height (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : Place, p.Outside ∧ p.height = h ∧ p.direction = inputDir :=
  applicable_of_height h inputDir hh

/-! ## Volumes (G08, G10, G11 candidate) -/

/-- The ambient space: the horizontal plane (local/global, input/output) times height. -/
abbrev Point := EuclideanSpace ℝ (Fin 2) × ℝ

/-- The reference cone: unit height, base radius 1, 45° sides (§2; G10). -/
def cone : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2}

/-- Will's fixed cylinder: the cone's base circle, up to the apex height (G11 candidate).
Note 2026-11-11 (agent-written; Claude Code session 62d1a55c; TC-037, W-092; tracker #135): the
cylinder is not part of the model. Will: [the owner's words; kept in the source repository] (W-092), replacing W-088
(TC-033), which had made it an invariant. The set stays a definition; where a result outside the
build root assumes cells lie in it, that is an assumption of the result, not a rule of the model.
For a point on or outside the cone, both arms of an agent's encoding of his statement of the
right-angle law (the predicate `RightAngleLaw.Law`, an ADDED candidate encoding) reach the cone
exactly when the point is in this set (`RightAngleLaw.law_iff_cylinder`). [Note 2026-11-11 (agent-written, review of TC-037 #135): the
result is attributed to an agent's encoding of his statement, not to his statement.] -/
def cylinder : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1}

/-- The apex is A (S39): the cone's single point at height 1. -/
def apexPt : Point := (0, 1)

theorem cone_isClosed : IsClosed cone := by
  simp only [cone, Set.setOf_and]
  apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
  apply IsClosed.inter (isClosed_le continuous_snd continuous_const)
  exact isClosed_le (continuous_norm.comp continuous_fst) (continuous_const.sub continuous_snd)

theorem cylinder_isClosed : IsClosed cylinder := by
  simp only [cylinder, Set.setOf_and]
  apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
  apply IsClosed.inter (isClosed_le continuous_snd continuous_const)
  exact isClosed_le (continuous_norm.comp continuous_fst) continuous_const

theorem cone_subset_cylinder : cone ⊆ cylinder := by
  rintro ⟨x, z⟩ ⟨h0, h1, hx⟩; exact ⟨h0, h1, by simp only at hx ⊢; linarith⟩

theorem apex_mem_cone : apexPt ∈ cone := by simp [apexPt, cone]

/-- The apex is the cone's only point at height 1. -/
theorem cone_top (p : Point) (hp : p ∈ cone) (h1 : p.2 = 1) : p = apexPt := by
  obtain ⟨x, z⟩ := p
  obtain ⟨-, -, hx⟩ := hp
  simp only at h1 hx; subst h1
  have : ‖x‖ = 0 := le_antisymm (by linarith) (norm_nonneg x)
  simp [apexPt, norm_eq_zero.mp this]

open MeasureTheory

/-- Volume of a height-sliced solid of revolution with radius `r z` at height `z ∈ [0,1]`. -/
theorem volume_slices (r : ℝ → ℝ) (hr : Continuous r) (hr0 : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r z) :
    volume {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ r p.2} =
      ENNReal.ofReal (∫ z in (0 : ℝ)..1, r z ^ 2 * π) := by
  have hmeas : MeasurableSet {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ r p.2} := by
    apply IsClosed.measurableSet
    simp only [Set.setOf_and]
    apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
    apply IsClosed.inter (isClosed_le continuous_snd continuous_const)
    exact isClosed_le (continuous_norm.comp continuous_fst) (hr.comp continuous_snd)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  have hslice : ∀ z : ℝ, (fun x : EuclideanSpace ℝ (Fin 2) => (x, z)) ⁻¹'
      {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ r p.2} =
      if z ∈ Set.Icc (0 : ℝ) 1 then Metric.closedBall 0 (r z) else ∅ := by
    intro z
    ext x
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · simp [hz, hz.1, hz.2]
    · simp only [Set.mem_Icc, not_and_or, not_le] at hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
      rcases hz with hz | hz <;> simp [not_le.mpr hz]
  simp_rw [hslice]
  have : (fun z : ℝ => volume (if z ∈ Set.Icc (0 : ℝ) 1 then
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r z) else ∅)) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun z => ENNReal.ofReal (r z ^ 2 * π)) := by
    funext z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · simp only [hz, ite_true, Set.indicator_of_mem, EuclideanSpace.volume_closedBall_fin_two]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (hr0 z hz)]
    · simp [hz]
  rw [this, lintegral_indicator measurableSet_Icc]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact (hr.pow 2 |>.mul continuous_const).integrableOn_Icc
  · exact Filter.Eventually.of_forall fun z => by positivity

/-- **T10a.** The cone's volume is π/3. -/
theorem volume_cone : volume cone = ENNReal.ofReal (π / 3) := by
  have := volume_slices (fun z => 1 - z) (continuous_const.sub continuous_id) ?_
  · rw [show cone = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun z => 1 - z) p.2} from rfl, this]
    congr 1
    have : ∫ z in (0 : ℝ)..1, (1 - z) ^ 2 * π = π / 3 := by
      simp only [intervalIntegral.integral_mul_const]
      have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (a := 0) (b := 1) 1
      simp only [sub_zero, sub_self] at h
      rw [h, integral_pow]; ring
    exact this
  · intro z hz; linarith [hz.2]

/-- **T10b.** The cylinder's volume is π. -/
theorem volume_cylinder : volume cylinder = ENNReal.ofReal π := by
  have := volume_slices (fun _ => 1) continuous_const (fun _ _ => zero_le_one)
  rw [show cylinder = {p : Point | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ (fun _ => (1 : ℝ)) p.2} from rfl,
    this]
  congr 1; simp

/-- **T10c.** The room for gap inside Will's cylinder is 2π/3 (G11 candidate). -/
theorem volume_room : volume (cylinder \ cone) = ENNReal.ofReal (2 * π / 3) := by
  rw [measure_sdiff cone_subset_cylinder cone_isClosed.measurableSet.nullMeasurableSet
    (by rw [volume_cone]; exact ENNReal.ofReal_ne_top), volume_cylinder, volume_cone,
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; ring

end

end ObeliskV1
