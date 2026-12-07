import Mathlib
import ObeliskV6.Analysis.V1.ReplyConservation
import ObeliskV6.Analysis.V1.WholeSystemExistence

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/Trunk.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The trunk: the cone counted round the axis, with the choices Will has made
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the head session `b7231f99`, 2026-11-13),
**tracker #211**, workstream P4. Candidate record: `theory/conjectures/C-080-the-trunk.md`. Axioms
in `check/TrunkAxioms.lean`. Brought into the build root (imported by `Obelisk.lean`) under tracker
#211; the move is the head's reading, not Will's recorded word: his condoned plan
(another assistant's text, ledger `dec-20261113-trunk-choices-gemini-text-condoned`) asked for one core
module in the core build, but the session's objections listed only four theory choices as his word, the
list he accepted (`dec-20261113-accept-objections`); it is put to him with the merge question; it is
not a theory choice (corrected 2026-11-13 after review R1,
finding 259; docstring only). Being in the root means the module is compiled with the rest, and it
adopts nothing. It imports `Obelisk.ReplyConservation` (C-079) and
`Obelisk.WholeSystemExistence` (C-063), and through them the modules they use; it changes none.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding and
every theorem a research consequence with proof status only. Nothing here is read as, or
measures, activation. No meaning is given to any item Will holds (the 45° angle, A, the density
line, [the owner's words; kept in the source repository], the room left around the cone). No definition is motivated
by Canonicle or any other application.

## Which hypotheses are his rulings and which are encodings

His rulings (the four choices carried by TC-040 and TC-041), each with the records' encoding:
* **The surface counted all the way round the centre line** (W-098). Encoded as C-059's lattice
  (`RoundTheAxis`): `n` bands of surface from A to the rim, places weighted by their ring volume
  (`volP`, proportional to the distance of the down cell from the centre line, a place on the
  surface counting as half a cell), each band by its ring area (`area n`); constant factors
  (`√2`, `2π`) dropped. The bands, midpoints and weights are an agent's encoding.
* **Stores that respond to arrivals per unit of surface** (W-098). Encoded as `countSys` with
  `ω = area n` (`ReplyConservation`): what reaches a band's store is what arrives at the band
  divided by the band's area.
* **An even split between the two arms** (W-098): `p = 1/2`.
* **Arrivals that add** (W-097): what reaches a band by the down arms and by the across arms is
  summed (the two terms of `ConeSwitch.castK`).

Not his rulings (encodings, or hypotheses taken from unapproved records):
* **The reply rule, shared out** (`sharedW`, C-070's `sharedT`). Not decided by Will. It is used
  because it is the only reply weight under which what the places hear back equals what the
  cells send back (`trunk_shared_only`, from `ReplyConservation.shared_only`); that requirement is
  the head's bookkeeping reading of his open surface conjecture W-095, not his formalization.
* **The store law** (C-045's family patch, share equal to the store, clamped to `[0, 1]`; uptake
  `κ`, loss `λ`) and **the answer law** `γ b / (1 + b)` (C-049): unapproved, used as hypotheses.
* **Sharp casting** (each place casts its whole sending onto the two cells its arms reach), as in
  the round-the-axis records; no medium is chosen.
* **For runs** (T4, T5): C-049's relaxation law for places and C-045's store law in continuous
  time (C-060, C-063), any positive place rates, and the box of C-056. Continuous time is the
  records' encoding; the approved text leaves continuous or step-by-step to each application.
  The step-by-step runs of C-056 are not instantiated here.
* **For the arrow** (T7): the medium that moves a pattern among the places is the #203
  falsifier's encoding of a medium the same in every direction round the axis (amounts on rings,
  a link's rate per unit amount its ring radius at the link over the ring radius of the cell it
  leaves), not anything chosen.

## What is proved (plain words)

* **T1, conservation** (`trunk_conserves`, `trunk_balance`, `trunk_hearing`, `trunk_shared_only`,
  `trunk_surface_fails`, `trunk_full_fails`, `trunk_sendMap`). On every lattice, for every sending
  and every share profile, the places hear back exactly what the bands send back, and what the
  places send splits exactly into what they hear and what the bands keep. No other reply weight
  does this; the reply per unit of surface and the reply heard in full fail on every lattice.
* **T2, silence** (`trunk_silence_rests`, `trunk_no_lit_low`). With any patch beneath every band
  and any answer that is silent at zero, silence rests; with any answer of C-044's class of slope
  at most one, silence is the only resting state.
* **T3, the bracket** (`trunk_lit`, `trunk_lit_atRest`, `trunk_silent_below`,
  `trunk_one_ring_sharp`). For every gain `γ ≥ 1 + 2√(2λ/κ)` there is a resting state of the whole
  (stores included) in which every place sends at least `√(2λ/κ)`; on `n` bands, silence is the
  only resting state for `γ < 1 + 2√(2λ/(κ n))`; on one band the two ends meet.
* **T4, runs** (`trunk_hyp`, `trunk_flowLip`, `trunk_run_existsUnique`). From every start in the
  box there is exactly one run for all later time, and it stays in the box.
* **T5, order and fates** (`trunk_order_kept`, `trunk_least`, `trunk_from_silence`,
  `trunk_from_top`, `trunk_greatest_lit`, `trunk_below_endsSilent`). Runs keep order; the run from
  silence stays silent; the run from the top never rises and ends at the loudest resting state,
  which above the bracket is lit everywhere; below the lower end every run ends at silence.
* **T6, resting states that are not level** (`trunk_level_diag`, `trunk_level_rest_silent`,
  `trunk_lit_not_level`, `trunk_top_ends_not_level`). On two bands or more the only level resting
  state is silence; so above the bracket there is a resting state that is lit everywhere and not
  level, and the run from the top ends at one.
* **T7, the arrow fails on the trunk's lattice** (section `Arrow`: `ring_rests_at_count`,
  `ring_rest_hidden`, `arrow_fails_rate`, `ringRun_isFlow`, `ringRun_hidden`,
  `arrow_fails_on_trunk`, `arrow_not_antitone`). On two bands, under the medium the same in every
  direction round the axis: it rests exactly at the trunk's count of places, and the unfolding of
  that resting pattern carries shared information; at an explicit positive pattern the rate of
  change of shared information is positive; and the run from the folded product of the level
  profile (shared information zero) has positive shared information at every later time. So the
  statement [the owner's words; kept in the source repository], proved in one flat slice (`ArrowRate`), fails here.

## What is not proved

* Where the least gain with a lit resting state lies inside the bracket for two bands or more,
  and its limit as the bands are refined (floats only, C-079).
* The shape of the lit resting states beyond [the owner's words; kept in the source repository]: that they gather at the band nearest A
  on fine lattices is a float observation of workstream R (`lit_shape.log`), not proved.
* Whether lit resting states are stable or attracting, or how many there are; runs from starts
  outside the box; runs in steps.
* T7 is on two bands only, for one encoding of the medium; the restated objects of section
  `Arrow` agree with their originals by `rfl` (checked in `check/TrunkAxioms.lean`, not here).

## Restated definitions (section `Arrow`)

`nbRate`, `rectRate`, `coneRate`, `wallRate`, `halfRate4`, `pl`, `fold`, `rowTot`, `colTot`, `grand`,
`prod`, `productPart`, `relEnt`, `sharedInfo` and `dShared` are restated verbatim, in the namespace
`Obelisk.Trunk.Arrow`, from `Obelisk.TheWall`, `Obelisk.RectangleSplit`, `Obelisk.ConeFolds` and
`Obelisk.ArrowRate`. Importing those modules would bring about thirty unrelated modules into the
build root (through `LandingKernel` and `CheckWavesInsideCone`); restating keeps the trunk's
imports to what its own results use. `check/TrunkAxioms.lean` imports `Obelisk.ArrowRate` and
checks by `rfl` that each restated definition equals its original.
-/

namespace ObeliskV1.Trunk

set_option linter.unusedSectionVars false

noncomputable section
open Finset Filter Topology Set
open ObeliskV1.SurfaceLoop ObeliskV1.ConeSwitch ObeliskV1.RoundTheAxis ObeliskV1.AnyMedium
  ObeliskV1.ReplyCount ObeliskV1.ReplyConservation ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns
  ObeliskV1.WholeSystemFlow ObeliskV1.WholeSystemExistence ObeliskV1.InteriorStore ObeliskV1.CoupledMemory

/-! ## 0. The trunk -/

section Def
variable {n : ℕ}

/-- ADDED candidate encoding, adopts nothing. **The trunk's count, split, store counting and
reply, with any patch beneath each band and any answer.** C-052's whole system on C-059's lattice
of `n` bands round the axis: an even split; what place `x` sends counts at the store of band `k`
per unit of the band's area; the reply is shared out among the places that fed the band;
`P k` the patch at band `k`, every place answering `g`, no drive. (`ReplyConservation.countSys`
with `M = coneK (1/2)`, places weighted by `volP`, `ω = area n`.) -/
def trunkWith (n : ℕ) (P : Fin n → Patch) (g : ℝ → ℝ) :
    System (ConeSwitch.Place n) (Fin n) :=
  countSys (coneK (1 / 2)) volP (area n) P g

/-- ADDED candidate encoding, adopts nothing. **The trunk**: `trunkWith` with C-045's family
patch (uptake `κ`, loss `λ`) beneath every band and every place answering `γ b / (1 + b)`. It is
`ReplyConservation.densSys` at `p = 1/2` (`trunk_eq_densSys`). -/
def trunk (n : ℕ) {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (γ : ℝ) :
    System (ConeSwitch.Place n) (Fin n) :=
  trunkWith n (fun _ => famPatch hκ hl) (answer γ)

/-- The trunk is C-079's `densSys` at an even split. -/
theorem trunk_eq_densSys {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (γ : ℝ) :
    trunk n hκ hl γ = densSys n (1 / 2) hκ hl γ := rfl

/-- A tool only. -/
theorem half_nonneg' : (0 : ℝ) ≤ 1 / 2 := by norm_num
/-- A tool only. -/
theorem half_le_one' : (1 / 2 : ℝ) ≤ 1 := by norm_num

end Def

/-! ## T1. Conservation: the places hear back exactly what is reflected -/

section T1
variable {n : ℕ}

/-- Every band of the trunk is fed. -/
theorem trunk_fed (k : Fin n) : 0 < reach (coneK (n := n) (1 / 2)) volP k :=
  axis_fed half_nonneg' half_le_one' k

/-- **Every band's reply is heard at factor one** under the shared-out reply. -/
theorem trunk_hearing (k : Fin n) :
    hearing (coneK (n := n) (1 / 2)) volP (sharedW (coneK (1 / 2)) volP) k = 1 :=
  shared_hearing (trunk_fed k).ne'

/-- **T1. Conservation**: for every sending `e` and every share profile `ρ`, the place-weighted
total the places hear is the total the bands send back. -/
theorem trunk_conserves (ρ : Fin n → ℝ) (e : ConeSwitch.Place n → ℝ) :
    ∑ x, volP x * heard (coneK (1 / 2)) (sharedW (coneK (1 / 2)) volP)
        (replyOf (coneK (1 / 2)) volP ρ e) x =
      ∑ k, replyOf (coneK (1 / 2)) volP ρ e k :=
  shared_conserves (coneK_nonneg half_nonneg' half_le_one') volP_pos ρ e

/-- **T1, the bookkeeping**: what the places send is what they hear plus what the bands keep,
`Σ_k (1 − ρ k) · arrival k`, for every sending and every share profile. -/
theorem trunk_balance (ρ : Fin n → ℝ) (e : ConeSwitch.Place n → ℝ) :
    ∑ x, volP x * e x =
      ∑ x, volP x * heard (coneK (1 / 2)) (sharedW (coneK (1 / 2)) volP)
          (replyOf (coneK (1 / 2)) volP ρ e) x +
        ∑ k, (1 - ρ k) * arrive (coneK (1 / 2)) volP e k :=
  balance_shared (coneK_nonneg half_nonneg' half_le_one') (coneK_lossless _) volP_pos ρ e

/-- **T1, only the shared-out reply conserves**: a reply weight under which every reply produced
by a sending from one place, with any share profile, is heard in full measure is the shared-out
weight at every band. -/
theorem trunk_shared_only {w : Fin n → ℝ}
    (h : ∀ (y : ConeSwitch.Place n) (ρ : Fin n → ℝ),
      ∑ x, volP x * heard (coneK (1 / 2)) w (replyOf (coneK (1 / 2)) volP ρ (onePlace y)) x =
        ∑ k, replyOf (coneK (1 / 2)) volP ρ (onePlace y) k) :
    ∀ k, w k = sharedW (coneK (1 / 2)) volP k :=
  fun k => shared_only (coneK_nonneg half_nonneg' half_le_one') volP_pos h k (trunk_fed k).ne'

/-- **T1, per unit of surface does not conserve** on the trunk's lattice (any number of bands):
some sending from one place, every share one, is heard at less than what is sent back. -/
theorem trunk_surface_fails (hn : 0 < n) :
    ¬ ∀ y : ConeSwitch.Place n,
        ∑ x, volP x * heard (coneK (1 / 2)) (wA n)
            (replyOf (coneK (1 / 2)) volP (fun _ => 1) (onePlace y)) x =
          ∑ k, replyOf (coneK (1 / 2)) volP (fun _ => 1) (onePlace y) k :=
  axis_surface_fails hn half_le_one'

/-- **T1, heard in full does not conserve** on the trunk's lattice. -/
theorem trunk_full_fails (k : Fin n) :
    ¬ ∀ y : ConeSwitch.Place n,
        ∑ x, volP x * heard (coneK (1 / 2)) (fun _ => 1)
            (replyOf (coneK (1 / 2)) volP (fun _ => 1) (onePlace y)) x =
          ∑ k, replyOf (coneK (1 / 2)) volP (fun _ => 1) (onePlace y) k :=
  axis_full_fails half_nonneg' half_le_one' k

/-- **The trunk's map is the shared-out loop** with each band's resting share for what reaches
its store (any patches, any answer; sendings nowhere negative). -/
theorem trunk_sendMap (P : Fin n → Patch) (g : ℝ → ℝ) {e : ConeSwitch.Place n → ℝ}
    (he : ∀ x, 0 ≤ e x) :
    (trunkWith n P g).sendMap e =
      loopMap (sharedT (coneK (1 / 2)) volP
        (fun k => (P k).restShare ((trunkWith n P g).arrivals e k))) 0 g e :=
  countSys_sendMap (coneK_nonneg half_nonneg' half_le_one') volP_pos area_pos P g he

end T1

/-! ## T2. Silence rests; no lit state at gain at most one, any store -/

section T2
variable {n : ℕ}

/-- **T2. Silence always rests**: any patches, any answer silent at zero. -/
theorem trunk_silence_rests (P : Fin n → Patch) {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    (trunkWith n P g).sendMap 0 = 0 := by
  funext x
  show g ((trunkWith n P g).returnAt 0 x + 0) = (0 : ℝ)
  rw [System.returnAt_zero, add_zero, hg0]

/-- **T2. No lit state at gain at most one, any store**: with any patch beneath every band (any
store law whose share lies in `[0, 1]`) and any answer in C-044's class with slope `γ ≤ 1`, every
resting state is silence. -/
theorem trunk_no_lit_low (P : Fin n → Patch) {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ)
    (hγ : γ ≤ 1) {e : ConeSwitch.Place n → ℝ} (hfix : (trunkWith n P g).sendMap e = e) :
    e = 0 :=
  axis_count_no_lit half_nonneg' half_le_one' area_pos P hg hγ hfix

end T2

/-! ## T3. The bracket for the trunk's store -/

section T3
variable {n : ℕ} {κ lam γ : ℝ}

/-- **T3, lit above the upper end**: on every lattice, for every gain `γ ≥ 1 + 2√(2λ/κ)`, a
resting state in which every place sends at least `√(2λ/κ)` and at most `γ`. -/
theorem trunk_lit (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 + 2 * Real.sqrt (2 * lam / κ) ≤ γ) :
    ∃ e : ConeSwitch.Place n → ℝ, (trunk n hκ hl γ).sendMap e = e ∧
      (∀ x, Real.sqrt (2 * lam / κ) ≤ e x) ∧ ∀ x, e x ≤ γ :=
  dens_lit_half hκ hl hγ

/-- **T3, the lit state is a rest of the whole** (every store and every place still, each store at
its resting value), for any place time-scales `τ ≠ 0`. -/
theorem trunk_lit_atRest (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 + 2 * Real.sqrt (2 * lam / κ) ≤ γ)
    {τ : ConeSwitch.Place n → ℝ} (hτ : ∀ x, τ x ≠ 0) :
    ∃ (e : ConeSwitch.Place n → ℝ) (σ : Fin n → ℝ), (trunk n hκ hl γ).AtRest τ e σ ∧
      ∀ x, Real.sqrt (2 * lam / κ) ≤ e x := by
  have h : lam / (κ * (1 / 2)) = 2 * lam / κ := by field_simp
  have := dens_lit_atRest (n := n) (γ := γ) half_nonneg' half_le_one' hκ hl
    (by norm_num : (0:ℝ) < 1 / 2) surf_hearing_ge_half (by rw [h]; exact hγ) hτ
  rwa [h] at this

/-- **T3, silent below the lower end**: on `n` bands, every resting state is silence while
`γ < 1 + 2√(2λ/(κ n))`. -/
theorem trunk_silent_below (hn : 0 < n) (hκ : 0 < κ) (hl : 0 < lam) (hγ0 : 0 ≤ γ)
    (hγ : γ < 1 + 2 * Real.sqrt (2 * lam / (κ * n))) {e : ConeSwitch.Place n → ℝ}
    (hfix : (trunk n hκ hl γ).sendMap e = e) : e = 0 :=
  dens_no_lit_half hn hκ hl hγ0 hγ hfix

/-- **T3, the ends meet on one band**: there, silence is the only resting state below
`1 + 2√(2λ/κ)`, so the upper end cannot be lowered for every lattice at once. -/
theorem trunk_one_ring_sharp (hκ : 0 < κ) (hl : 0 < lam) (hγ0 : 0 ≤ γ)
    (hγ : γ < 1 + 2 * Real.sqrt (2 * lam / κ)) {e : ConeSwitch.Place 1 → ℝ}
    (hfix : (trunk 1 hκ hl γ).sendMap e = e) : e = 0 :=
  dens_one_sharp half_nonneg' half_le_one' hκ hl hγ0 hγ hfix

end T3

/-! ## T4. One run from every start in the box (C-063 for the trunk) -/

section T4
variable {n : ℕ} {κ lam γ : ℝ}

/-- **The trunk meets C-052's standing hypotheses** (non-negative tables, hardening patches,
non-decreasing answers between `0` and `γ`), for `γ > 0`. -/
theorem trunk_hyp (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) :
    (trunk n hκ hl γ).Hyp (fun _ => γ) where
  K_nonneg x k := countSys_K_nonneg (coneK_nonneg half_nonneg' half_le_one') volP_pos area_pos
    (fun _ => famPatch hκ hl) (answer γ) x k
  R_nonneg k x := countSys_R_nonneg (coneK_nonneg half_nonneg' half_le_one') volP_pos area_pos
    (fun _ => famPatch hκ hl) (answer γ) k x
  hardens _ := clamp01_monotone
  g_mono _ := answer_mono hγ.le
  g_nonneg _ y := answer_nonneg hγ.le y
  g_le _ y := (answer_lt hγ y).le

/-- **The trunk meets C-060's slope bounds**: answer slope `γ`, share slope `1`, any
non-negative place rates. -/
theorem trunk_flowLip (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ) {c : ConeSwitch.Place n → ℝ}
    (hc : ∀ x, 0 ≤ c x) :
    FlowLip (trunk n hκ hl γ) (fun _ => γ) c (fun _ => γ) (fun _ => 1) where
  c_nonneg := hc
  Lg_nonneg _ := hγ
  Lr_nonneg _ := zero_le_one
  g_lip _ _ _ _ hab _ := answer_lip hγ hab
  r_lip _ _ _ _ hab _ := clamp01_lip' hab

/-- **T4. Exactly one run for all later time from every start in the box, and it stays in the box**
(C-063's `flow_existsUnique` and C-060's `flow_inBox` for the trunk; `γ > 0`, place rates
`≥ 0`). -/
theorem trunk_run_existsUnique (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 ≤ c x) {z0 : ConeSwitch.Place n ⊕ Fin n → ℝ}
    (h0 : InBox (trunk n hκ hl γ) (fun _ => γ) z0) :
    ∃ z, IsFlow (trunk n hκ hl γ) c z ∧ z 0 = z0 ∧
      (∀ t, 0 ≤ t → InBox (trunk n hκ hl γ) (fun _ => γ) (z t)) ∧
      ∀ w, IsFlow (trunk n hκ hl γ) c w → w 0 = z0 → ∀ t, 0 ≤ t → w t = z t := by
  obtain ⟨z, hz, hz0, hu⟩ :=
    flow_existsUnique (trunk_hyp hκ hl hγ) (trunk_flowLip hκ hl hγ.le hc) h0
  exact ⟨z, hz, hz0, flow_inBox (trunk_hyp hκ hl hγ) hc hz (hz0 ▸ h0), hu⟩

end T4

/-! ## T5. Order kept in time; the runs from silence and from the top (C-060, C-063) -/

section T5
variable {n : ℕ} {κ lam γ : ℝ}

/-- **T5. Order kept in time**: of two runs that start in the box, one at or below the other at
every place and store, the lower stays at or below the higher at every later time. -/
theorem trunk_order_kept (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {c : ConeSwitch.Place n → ℝ}
    (hc : ∀ x, 0 ≤ c x) {u v : ℝ → ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hu : IsFlow (trunk n hκ hl γ) c u) (hv : IsFlow (trunk n hκ hl γ) c v)
    (hu0 : InBox (trunk n hκ hl γ) (fun _ => γ) (u 0))
    (hv0 : InBox (trunk n hκ hl γ) (fun _ => γ) (v 0)) (h0 : v 0 ≤ u 0) :
    ∀ t, 0 ≤ t → v t ≤ u t :=
  flow_compare (trunk_hyp hκ hl hγ) (trunk_flowLip hκ hl hγ.le hc) hu hv hu0 hv0 h0

/-- **The quietest resting state of the trunk is silence.** -/
theorem trunk_least (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) :
    (trunk n hκ hl γ).least (fun _ => γ) = 0 :=
  System.least_eq_zero (trunk_hyp hκ hl hγ) rfl (fun _ => by
    show answer γ 0 = 0
    rw [answer_of_pos le_rfl]; ring)

/-- Silence is a resting state of the trunk. -/
theorem trunk_sendMap_zero (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) :
    (trunk n hκ hl γ).sendMap 0 = 0 := by
  have := (System.least_greatest (trunk_hyp (n := n) hκ hl hγ)).1
  rwa [trunk_least hκ hl hγ] at this

/-- **T5. The run from silence stays silent at every time** (place rates `> 0`). -/
theorem trunk_from_silence (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    {c : ConeSwitch.Place n → ℝ} (hc : ∀ x, 0 < c x) {z : ℝ → ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hz : IsFlow (trunk n hκ hl γ) c z) (h0 : z 0 = 0) : ∀ t, 0 ≤ t → z t = 0 := by
  have H := trunk_hyp (n := n) hκ hl hγ
  have L := trunk_flowLip (n := n) hκ hl hγ.le (fun x => (hc x).le)
  have hy := restState_atRest H (fun x => (hc x).ne') (trunk_sendMap_zero hκ hl hγ)
  rw [restState_zero] at hy
  have hb : InBox (trunk n hκ hl γ) (fun _ => γ) (z 0) := by
    rw [h0]; exact ⟨le_rfl, top_nonneg H⟩
  intro t ht
  exact le_antisymm (flow_le_rest H L (fun x => (hc x).ne') hy hz hb h0.le t ht)
    (flow_inBox H L.c_nonneg hz hb t ht).1

/-- **T5. The run from the top** exists, never rises, and converges to the loudest resting state
with its stores at rest (place rates `> 0`). -/
theorem trunk_from_top (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {c : ConeSwitch.Place n → ℝ}
    (hc : ∀ x, 0 < c x) :
    ∃ z, IsFlow (trunk n hκ hl γ) c z ∧ z 0 = top (trunk n hκ hl γ) (fun _ => γ) ∧
      AntitoneOn z (Ici 0) ∧
      Tendsto z atTop (𝓝 (restState (trunk n hκ hl γ)
        ((trunk n hκ hl γ).greatest (fun _ => γ)))) :=
  exists_flow_from_top (trunk_hyp hκ hl hγ) (trunk_flowLip hκ hl hγ.le (fun x => (hc x).le)) hc
    (fun _ => answer_continuous γ)

/-- **T5. Above the upper end the loudest resting state is lit everywhere**: every place sends at
least `√(2λ/κ)` in it. -/
theorem trunk_greatest_lit (hκ : 0 < κ) (hl : 0 < lam) (hγ : 1 + 2 * Real.sqrt (2 * lam / κ) ≤ γ) :
    ∀ x : ConeSwitch.Place n,
      Real.sqrt (2 * lam / κ) ≤ (trunk n hκ hl γ).greatest (fun _ => γ) x := by
  have hγ0 : 0 < γ := by have := Real.sqrt_nonneg (2 * lam / κ); linarith
  obtain ⟨e, hfix, hlo, -⟩ := trunk_lit (n := n) hκ hl hγ
  have := ((System.least_greatest (trunk_hyp (n := n) hκ hl hγ0)).2.2 e hfix).2
  exact fun x => (hlo x).trans (this x)

/-- **T5. Below the lower end every run in the box ends at silence** (place rates `> 0`). -/
theorem trunk_below_endsSilent (hn : 0 < n) (hκ : 0 < κ) (hl : 0 < lam) (hγ0 : 0 < γ)
    (hγ : γ < 1 + 2 * Real.sqrt (2 * lam / (κ * n))) {c : ConeSwitch.Place n → ℝ}
    (hc : ∀ x, 0 < c x) {z : ℝ → ConeSwitch.Place n ⊕ Fin n → ℝ}
    (hz : IsFlow (trunk n hκ hl γ) c z) (h0 : InBox (trunk n hκ hl γ) (fun _ => γ) (z 0)) :
    Tendsto z atTop (𝓝 0) := by
  have H := trunk_hyp (n := n) hκ hl hγ0
  have hg : (trunk n hκ hl γ).greatest (fun _ => γ) = 0 :=
    trunk_silent_below hn hκ hl hγ0.le hγ (System.least_greatest H).2.1
  have huniq : (trunk n hκ hl γ).least (fun _ => γ) = (trunk n hκ hl γ).greatest (fun _ => γ) := by
    rw [hg, trunk_least hκ hl hγ0]
  have := flow_tendsto_of_unique' H (trunk_flowLip hκ hl hγ0.le (fun x => (hc x).le)) hc
    (fun _ => answer_continuous γ) huniq hz h0
  rwa [trunk_least hκ hl hγ0, restState_zero] at this

end T5

/-! ## T6. Resting states that are not level -/

section T6
variable {n : ℕ} {κ lam γ : ℝ}

/-- **What a level sending `u ≥ 0` is sent to at the place on the diagonal of band `k`**: that
place casts both arms onto band `k`, so it hears band `k`'s resting share times `u`. -/
theorem trunk_level_diag (hκ : 0 < κ) (hl : 0 < lam) (γ : ℝ) {u : ℝ} (hu : 0 ≤ u) (k : Fin n) :
    (trunk n hκ hl γ).sendMap (fun _ => u) (diag k) =
      answer γ (κ * (u * hearing (coneK (n := n) (1 / 2)) volP (wA n) k) /
        (κ * (u * hearing (coneK (n := n) (1 / 2)) volP (wA n) k) + lam) * u) := by
  rw [trunk_eq_densSys]
  unfold densSys
  rw [countSys_sendMap (coneK_nonneg half_nonneg' half_le_one') volP_pos area_pos _ _
    (fun _ => hu)]
  change answer γ (∑ y, sharedT (coneK (1 / 2)) volP _ (diag k) y * u + 0) = _
  rw [add_zero, ← Finset.sum_mul, sharedT_right (coneK_nonneg half_nonneg' half_le_one') volP_pos]
  simp only [coneK_diag, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have harr := dens_arrivals_level (n := n) (1 / 2) hκ hl γ u k
  unfold densSys at harr
  rw [harr, famPatch_restShare hκ hl (mul_nonneg hu
    (le_trans (by norm_num) (surf_hearing_ge_half k)))]

/-- **T6. On two bands or more, the only level resting state is silence** (`γ > 0`). A level
sending reaches the band nearest A and the rim at different densities (`surf_hearing_anti`), so
the places on their diagonals would answer differently. -/
theorem trunk_level_rest_silent (hn : 2 ≤ n) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ) {u : ℝ}
    (hfix : (trunk n hκ hl γ).sendMap (fun _ => u) = fun _ => u) : u = 0 := by
  set k0 : Fin n := ⟨0, by omega⟩
  set k1 : Fin n := ⟨n - 1, by omega⟩
  have hk : k0 < k1 := by
    show (0 : ℕ) < n - 1
    omega
  have hu : 0 ≤ u := by
    have := congrFun hfix (diag k0)
    rw [← this]
    exact answer_nonneg hγ.le _
  by_contra hne
  have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hne)
  set c0 := hearing (coneK (n := n) (1 / 2)) volP (wA n) k0
  set c1 := hearing (coneK (n := n) (1 / 2)) volP (wA n) k1
  have hc0 : 0 < c0 := lt_of_lt_of_le (by norm_num) (surf_hearing_ge_half k0)
  have hc1 : 0 < c1 := lt_of_lt_of_le (by norm_num) (surf_hearing_ge_half k1)
  have hlt : c1 < c0 := surf_hearing_anti hk
  have e0 := congrFun hfix (diag k0)
  have e1 := congrFun hfix (diag k1)
  rw [trunk_level_diag hκ hl γ hu] at e0 e1
  have heq : answer γ (κ * (u * c0) / (κ * (u * c0) + lam) * u) =
      answer γ (κ * (u * c1) / (κ * (u * c1) + lam) * u) := e0.trans e1.symm
  have hb0 : 0 ≤ κ * (u * c0) / (κ * (u * c0) + lam) * u := by positivity
  have hb1 : 0 ≤ κ * (u * c1) / (κ * (u * c1) + lam) * u := by positivity
  have h1 := (answer_le_answer_iff hγ hb0 hb1).1 heq.le
  have h2 := (answer_le_answer_iff hγ hb1 hb0).1 heq.ge
  have h3 : κ * (u * c0) / (κ * (u * c0) + lam) * u = κ * (u * c1) / (κ * (u * c1) + lam) * u :=
    le_antisymm h1 h2
  have h4 : κ * (u * c0) / (κ * (u * c0) + lam) = κ * (u * c1) / (κ * (u * c1) + lam) :=
    mul_right_cancel₀ hu'.ne' h3
  rw [div_eq_div_iff (by positivity) (by positivity)] at h4
  -- `κ λ u (c0 − c1) = 0`
  have h5 : κ * lam * u * (c0 - c1) = 0 := by linarith
  have h6 : κ * lam * u ≠ 0 := by positivity
  have := (mul_eq_zero.1 h5).resolve_left h6
  linarith

/-- **T6. On two bands or more, above the upper end, a resting state that is lit everywhere and
not level.** -/
theorem trunk_lit_not_level (hn : 2 ≤ n) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 1 + 2 * Real.sqrt (2 * lam / κ) ≤ γ) :
    ∃ e : ConeSwitch.Place n → ℝ, (trunk n hκ hl γ).sendMap e = e ∧
      (∀ x, Real.sqrt (2 * lam / κ) ≤ e x) ∧ ¬ ∃ u : ℝ, e = fun _ => u := by
  have hs : 0 < Real.sqrt (2 * lam / κ) := Real.sqrt_pos.2 (by positivity)
  have hγ0 : 0 < γ := by linarith
  obtain ⟨e, hfix, hlo, -⟩ := trunk_lit (n := n) hκ hl hγ
  refine ⟨e, hfix, hlo, ?_⟩
  rintro ⟨u, rfl⟩
  have hu := trunk_level_rest_silent hn hκ hl hγ0 hfix
  have := hlo (diag ⟨0, by omega⟩)
  simp only at this
  linarith

/-- **T6 with T5. The run from the top ends at a resting state that is lit everywhere and not
level** (two bands or more, above the upper end): the loudest resting state is both. -/
theorem trunk_top_ends_not_level (hn : 2 ≤ n) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 1 + 2 * Real.sqrt (2 * lam / κ) ≤ γ) :
    (∀ x : ConeSwitch.Place n,
      Real.sqrt (2 * lam / κ) ≤ (trunk n hκ hl γ).greatest (fun _ => γ) x) ∧
    ¬ ∃ u : ℝ, (trunk n hκ hl γ).greatest (fun _ => γ) = fun _ => u := by
  have hs : 0 < Real.sqrt (2 * lam / κ) := Real.sqrt_pos.2 (by positivity)
  have hγ0 : 0 < γ := by linarith
  have hlit := trunk_greatest_lit (n := n) hκ hl hγ
  refine ⟨hlit, ?_⟩
  rintro ⟨u, hu⟩
  have hfix := (System.least_greatest (trunk_hyp (n := n) hκ hl hγ0)).2.1
  rw [hu] at hfix
  have h0 := trunk_level_rest_silent hn hκ hl hγ0 hfix
  have := hlit (diag ⟨0, by omega⟩)
  rw [hu] at this
  simp only at this
  linarith

end T6

end

/-! ## T7. The arrow on the trunk's lattice -/

namespace Arrow

noncomputable section
open Finset Filter Topology Set
open ObeliskV1.ConeSwitch ObeliskV1.RoundTheAxis ObeliskV1.DriftDiffusion

section Restated
variable {n : ℕ}

/-- **Restated verbatim** from `Obelisk.TheWall.nbRate`: neighbour rates on a line of cells,
from `i` to `i + 1` at `p i`, back at `q i`. -/
def nbRate (p q : ℕ → ℝ) : Fin n → Fin n → ℝ := fun i i' =>
  (if (i' : ℕ) = i + 1 then p i else 0) + (if (i : ℕ) = i' + 1 then q i' else 0)

/-- **Restated verbatim** from `Obelisk.RectangleSplit.rectRate`: two walkers, one per
coordinate. -/
def rectRate {I J : Type*} [DecidableEq I] [DecidableEq J] (kI : I → I → ℝ) (kJ : J → J → ℝ) :
    I × J → I × J → ℝ :=
  fun p q => (if p.2 = q.2 then kI p.1 q.1 else 0) + (if p.1 = q.1 then kJ p.2 q.2 else 0)

/-- **Restated verbatim** from `Obelisk.RectangleSplit.coneRate`: the rectangle's rates on the
cone's places. -/
def coneRate (kD kA : Fin n → Fin n → ℝ) : ConeSwitch.Place n → ConeSwitch.Place n → ℝ :=
  fun x y => rectRate kD kA x.1 y.1

/-- **Restated verbatim** from `Obelisk.TheWall.wallRate`. -/
def wallRate (pD qD pA qA : ℕ → ℝ) : ConeSwitch.Place n → ConeSwitch.Place n → ℝ :=
  coneRate (nbRate pD qD) (nbRate pA qA)

/-- **Restated verbatim** from `Obelisk.TheWall.halfRate4`: surface places as half cells, down
links with forward `pD` and back `qD`, across links with `pA`, `qA`. -/
def halfRate4 (pD qD pA qA : ℕ → ℝ) : ConeSwitch.Place n → ConeSwitch.Place n → ℝ :=
  fun x y => wallRate pD qD pA qA x y / coneA x

/-- **Restated verbatim** from `Obelisk.ConeFolds.pl`: the place with cells `k` and `l`. -/
def pl (k l : Fin n) : ConeSwitch.Place n := ⟨(max k l, min k l), min_le_max⟩

/-- **Restated verbatim** from `Obelisk.TheWall.fold`: the unfolding of a pattern on the cone's
places to the square. -/
def fold (v : ConeSwitch.Place n → ℝ) : Fin n × Fin n → ℝ :=
  fun z => if z.1 = z.2 then v (pl z.1 z.2) else v (pl z.1 z.2) / 2

/-- **Restated verbatim** from `Obelisk.RectangleSplit.rowTot`. -/
def rowTot {I J : Type*} [Fintype J] (u : I × J → ℝ) (i : I) : ℝ := ∑ j, u (i, j)
/-- **Restated verbatim** from `Obelisk.RectangleSplit.colTot`. -/
def colTot {I J : Type*} [Fintype I] (u : I × J → ℝ) (j : J) : ℝ := ∑ i, u (i, j)
/-- **Restated verbatim** from `Obelisk.RectangleSplit.grand`. -/
def grand {I J : Type*} [Fintype I] [Fintype J] (u : I × J → ℝ) : ℝ := ∑ p, u p
/-- **Restated verbatim** from `Obelisk.RectangleSplit.prod`. -/
def prod {I J : Type*} (a : I → ℝ) (b : J → ℝ) : I × J → ℝ := fun p => a p.1 * b p.2
/-- **Restated verbatim** from `Obelisk.RectangleSplit.productPart`: row totals times column
totals over the total. -/
def productPart {I J : Type*} [Fintype I] [Fintype J] (u : I × J → ℝ) : I × J → ℝ :=
  (grand u)⁻¹ • prod (rowTot u) (colTot u)

/-- **Restated verbatim** from `Obelisk.ArrowRate.relEnt`. -/
def relEnt {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)
/-- **Restated verbatim** from `Obelisk.ArrowRate.sharedInfo`: shared information, the relative
entropy of a pattern from its product part. -/
def sharedInfo {I J : Type*} [Fintype I] [Fintype J] (P : I × J → ℝ) : ℝ :=
  relEnt P (productPart P)
/-- **Restated verbatim** from `Obelisk.ArrowRate.dShared`: the rate of change of shared
information at `U` in the direction `V`. -/
def dShared {I J : Type*} [Fintype I] [Fintype J] (U V : I × J → ℝ) : ℝ :=
  ∑ z, V z * Real.log (U z / productPart U z)

end Restated

/-! ### The medium the same in every direction, round the axis (the #203 falsifier's encoding) -/

/-- ADDED candidate encoding, adopts nothing. **Down-link forward rate round the axis**: the ring
radius at the link from band `i` to `i + 1` over the radius of band `i`, `2(i + 1)/(2i + 1)`
(`ringP_mid`). -/
def ringP (i : ℕ) : ℝ := 2 * ((i : ℝ) + 1) / (2 * i + 1)
/-- ADDED candidate encoding, adopts nothing. **Down-link back rate round the axis**: the radius
at the link over the radius of band `i + 1`, `2(i + 1)/(2i + 3)` (`ringQ_mid`). -/
def ringQ (i : ℕ) : ℝ := 2 * ((i : ℝ) + 1) / (2 * i + 3)
/-- ADDED candidate encoding, adopts nothing. Across links do not change the ring radius: rate
one each way. -/
def flatOne : ℕ → ℝ := fun _ => 1

/-- ADDED candidate encoding, adopts nothing. **The medium the same in every direction round the
axis** (the #203 falsifier's `halfRate4(pR, qR, one, one)`, `falsifier/t3d_ring.py`): amounts on
rings, surface places as half cells. With one profile on both kinds of link it would be
`TheWall.halfRate`, under which `ArrowRate.arrow_cone_le` holds. -/
def ringRate (n : ℕ) : ConeSwitch.Place n → ConeSwitch.Place n → ℝ :=
  halfRate4 ringP ringQ flatOne flatOne

section General
variable {n : ℕ}

/-- The forward rate is the ring radius at the link over the band's midpoint radius. -/
theorem ringP_mid (k : Fin n) : ringP k = (((k : ℝ) + 1) / n) / mid n k := by
  have hn : (0 : ℝ) < n := n_pos_of k
  unfold ringP mid
  field_simp

/-- The back rate is the ring radius at the link over the next band's midpoint radius. -/
theorem ringQ_mid (k : Fin n) :
    ringQ k = (((k : ℝ) + 1) / n) / ((((k : ℝ) + 1) + 1 / 2) / n) := by
  have hn : (0 : ℝ) < n := n_pos_of k
  unfold ringQ
  field_simp
  ring

/-- A tool only. -/
theorem nbRate_nonneg {p q : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m) (hq : ∀ m, 0 ≤ q m) (i i' : Fin n) :
    0 ≤ nbRate p q i i' := by
  unfold nbRate
  apply add_nonneg <;> split_ifs <;> first | exact hp _ | exact hq _ | exact le_refl 0

/-- Every rate of the medium is at or above zero. -/
theorem ringRate_nonneg (x y : ConeSwitch.Place n) : 0 ≤ ringRate n x y := by
  have hP : ∀ m, 0 ≤ ringP m := fun m => by unfold ringP; positivity
  have hQ : ∀ m, 0 ≤ ringQ m := fun m => by unfold ringQ; positivity
  have h1 : ∀ m, 0 ≤ flatOne m := fun _ => zero_le_one
  unfold ringRate halfRate4 wallRate coneRate rectRate
  apply div_nonneg _ (coneA_pos x).le
  apply add_nonneg <;> split_ifs
  · exact nbRate_nonneg hP hQ _ _
  · exact le_refl 0
  · exact nbRate_nonneg h1 h1 _ _
  · exact le_refl 0

/-- A tool only: the general form of `RectangleSplit.productPart_apply`. -/
theorem productPart_apply {I J : Type*} [Fintype I] [Fintype J] (u : I × J → ℝ) (z : I × J) :
    productPart u z = rowTot u z.1 * colTot u z.2 / grand u := by
  simp only [productPart, Pi.smul_apply, prod, smul_eq_mul]; ring

/-- The product part has the same total as the pattern. -/
theorem sum_productPart {I J : Type*} [Fintype I] [Fintype J] (u : I × J → ℝ)
    (hT : grand u ≠ 0) : ∑ z, productPart u z = grand u := by
  simp only [productPart, Pi.smul_apply, prod, smul_eq_mul]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have hm : ∑ i, ∑ j, rowTot u i * colTot u j = (∑ i, rowTot u i) * ∑ j, colTot u j := by
    rw [Finset.sum_mul_sum]
  have hr : ∑ i, rowTot u i = grand u := by
    simp only [rowTot, grand, Fintype.sum_prod_type]
  have hc : ∑ j, colTot u j = grand u := by
    simp only [colTot, grand, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hm, hr, hc]
  field_simp

/-- **Shared information is positive at a positive pattern that is not its product part** at some
cell (Gibbs' inequality, by `log x ≤ x − 1`, strict away from `x = 1`). -/
theorem sharedInfo_pos {I J : Type*} [Fintype I] [Fintype J] {P : I × J → ℝ}
    (hP : ∀ z, 0 < P z) {z0 : I × J} (hz0 : P z0 ≠ productPart P z0) : 0 < sharedInfo P := by
  have hT : 0 < grand P := Finset.sum_pos (fun z _ => hP z) ⟨z0, Finset.mem_univ _⟩
  have hpp : ∀ z, 0 < productPart P z := by
    intro z
    simp only [productPart, Pi.smul_apply, prod, smul_eq_mul]
    have hr : 0 < rowTot P z.1 := Finset.sum_pos (fun j _ => hP _) ⟨z.2, Finset.mem_univ _⟩
    have hc : 0 < colTot P z.2 := Finset.sum_pos (fun i _ => hP _) ⟨z.1, Finset.mem_univ _⟩
    positivity
  have base : ∀ z, P z * (Real.log (P z / productPart P z)) =
      -(P z * Real.log (productPart P z / P z)) := by
    intro z
    rw [Real.log_div (hP z).ne' (hpp z).ne', Real.log_div (hpp z).ne' (hP z).ne']
    ring
  have e : ∀ z, P z * (productPart P z / P z - 1) = productPart P z - P z := by
    intro z
    have h := (hP z).ne'
    field_simp
  have key : ∀ z, P z - productPart P z ≤ P z * Real.log (P z / productPart P z) := by
    intro z
    have h := Real.log_le_sub_one_of_pos (div_pos (hpp z) (hP z))
    have := mul_le_mul_of_nonneg_left h (hP z).le
    rw [e z] at this
    rw [base z]
    linarith
  have strict : P z0 - productPart P z0 < P z0 * Real.log (P z0 / productPart P z0) := by
    have hne : productPart P z0 / P z0 ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (hP z0).ne'] at h
      exact hz0 h.symm
    have h := Real.log_lt_sub_one_of_pos (div_pos (hpp z0) (hP z0)) hne
    have := mul_lt_mul_of_pos_left h (hP z0)
    rw [e z0] at this
    rw [base z0]
    linarith
  have hsum : ∑ z, (P z - productPart P z) = 0 := by
    rw [Finset.sum_sub_distrib, sum_productPart P hT.ne']
    simp [grand]
  have := Finset.sum_lt_sum (fun z _ => key z) ⟨z0, Finset.mem_univ _, strict⟩
  unfold sharedInfo relEnt
  linarith

end General

/-! ### Two bands -/

/-- The place on the surface at the band nearest A (two bands). -/
def p00 : ConeSwitch.Place 2 := ⟨(0, 0), le_rfl⟩
/-- The place below the surface (two bands). -/
def p10 : ConeSwitch.Place 2 := ⟨(1, 0), by decide⟩
/-- The place on the surface at the rim (two bands). -/
def p11 : ConeSwitch.Place 2 := ⟨(1, 1), le_rfl⟩

/-- On two bands there are three places. -/
theorem place2_cases (x : ConeSwitch.Place 2) : x = p00 ∨ x = p10 ∨ x = p11 := by
  revert x; decide

/-- A tool only. -/
theorem univ_place2 : (Finset.univ : Finset (ConeSwitch.Place 2)) = {p00, p10, p11} := by
  decide

/-- A tool only. -/
theorem sum_place2 (f : ConeSwitch.Place 2 → ℝ) : ∑ x, f x = f p00 + f p10 + f p11 := by
  rw [univ_place2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

/-- A tool only. A pattern on the two-band lattice by its three values (at `p00`, `p10`,
`p11`). -/
def pat2 (a b c : ℝ) : ConeSwitch.Place 2 → ℝ := fun x =>
  if x.1.1 = 0 then a else if x.1.2 = 0 then b else c

theorem pat2_00 (a b c : ℝ) : pat2 a b c p00 = a := rfl
theorem pat2_10 (a b c : ℝ) : pat2 a b c p10 = b := rfl
theorem pat2_11 (a b c : ℝ) : pat2 a b c p11 = c := rfl

theorem pat2_eta (v : ConeSwitch.Place 2 → ℝ) : v = pat2 (v p00) (v p10) (v p11) := by
  funext x
  rcases place2_cases x with rfl | rfl | rfl <;> rfl

/-- **The medium on two bands**: the rate of change of a pattern `(a, b, c)` is
`(2b/3 − 4a, 4a + 2c − 5b/3, b − 2c)`. -/
theorem netFlow_ring2 (a b c : ℝ) :
    netFlow (ringRate 2) (pat2 a b c) =
      pat2 (2 / 3 * b - 4 * a) (4 * a + 2 * c - 5 / 3 * b) (b - 2 * c) := by
  funext x
  rcases place2_cases x with rfl | rfl | rfl
  · simp only [netFlow, sum_place2]
    simp [pat2, ringRate, halfRate4, wallRate, coneRate, rectRate, nbRate,
      coneA, tri, ringP, ringQ, p00, p10, p11]
    norm_num
  · simp only [netFlow, sum_place2]
    simp [pat2, ringRate, halfRate4, wallRate, coneRate, rectRate, nbRate,
      coneA, tri, ringP, ringQ, flatOne, p00, p10, p11]
    ring
  · simp only [netFlow, sum_place2]
    simp [pat2, ringRate, halfRate4, wallRate, coneRate, rectRate, nbRate,
      coneA, tri, flatOne, p00, p10, p11]

/-- The trunk's count of places on two bands: `(1/32, 3/16, 3/32)`, in the ratio `1 : 6 : 3`. -/
theorem volP_two : (volP : ConeSwitch.Place 2 → ℝ) = pat2 (1 / 32) (3 / 16) (3 / 32) := by
  rw [pat2_eta volP]
  simp [volP, vol, tri, mid, p00, p10, p11]
  norm_num

/-- **The medium rests exactly at the trunk's count of places** (two bands): uniform density. -/
theorem ring_rests_at_count : netFlow (ringRate 2) (volP : ConeSwitch.Place 2 → ℝ) = 0 := by
  rw [volP_two, netFlow_ring2]
  funext x
  rcases place2_cases x with rfl | rfl | rfl <;> simp [pat2_00, pat2_10, pat2_11] <;> norm_num

/-- A tool only. -/
theorem sum_sq2 (f : Fin 2 × Fin 2 → ℝ) :
    ∑ z, f z = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- The unfolding of a pattern on two bands: `[[a, b/2], [b/2, c]]`. -/
theorem fold_pat2 (a b c : ℝ) :
    fold (pat2 a b c) (0, 0) = a ∧ fold (pat2 a b c) (0, 1) = b / 2 ∧
      fold (pat2 a b c) (1, 0) = b / 2 ∧ fold (pat2 a b c) (1, 1) = c := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fold, pl, pat2]

/-- The unfolding's totals on two bands. -/
theorem rowTot_fold2 (a b c : ℝ) :
    rowTot (fold (pat2 a b c)) 0 = a + b / 2 ∧ rowTot (fold (pat2 a b c)) 1 = b / 2 + c ∧
      colTot (fold (pat2 a b c)) 0 = a + b / 2 ∧ colTot (fold (pat2 a b c)) 1 = b / 2 + c ∧
      grand (fold (pat2 a b c)) = a + b + c := by
  obtain ⟨h1, h2, h3, h4⟩ := fold_pat2 a b c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [rowTot, Fin.sum_univ_two, h1, h2]
  · simp only [rowTot, Fin.sum_univ_two, h3, h4]
  · simp only [colTot, Fin.sum_univ_two, h1, h3]
  · simp only [colTot, Fin.sum_univ_two, h2, h4]
  · simp only [grand, sum_sq2, h1, h2, h3, h4]; ring

/-- **At rest at the trunk's count, the unfolding carries shared information** (two bands): the
medium's resting pattern is not a product after unfolding. -/
theorem ring_rest_hidden : 0 < sharedInfo (fold (volP : ConeSwitch.Place 2 → ℝ)) := by
  rw [volP_two]
  have hpos : ∀ z, 0 < fold (pat2 (1 / 32 : ℝ) (3 / 16) (3 / 32)) z := by
    obtain ⟨h1, h2, h3, h4⟩ := fold_pat2 (1 / 32 : ℝ) (3 / 16) (3 / 32)
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, h1]; norm_num
    · simp only [Fin.zero_eta, Fin.mk_one, h2]; norm_num
    · simp only [Fin.zero_eta, Fin.mk_one, h3]; norm_num
    · simp only [Fin.mk_one, h4]; norm_num
  refine sharedInfo_pos hpos (z0 := (0, 0)) ?_
  obtain ⟨u1, -, -, -⟩ := fold_pat2 (1 / 32 : ℝ) (3 / 16) (3 / 32)
  obtain ⟨r0, -, c0, -, gT⟩ := rowTot_fold2 (1 / 32 : ℝ) (3 / 16) (3 / 32)
  rw [productPart_apply, u1, r0, c0, gT]
  norm_num

/-- **T7, the rate form fails.** On two bands, at the positive pattern `(1/2, 2, 1)`, the rate of
change of the unfolding's shared information along the medium is positive (it is
`(2/3) · log(3/2)`; here only its sign is proved). In one flat slice, with one profile on both
kinds of link, it is at most zero at every positive pattern (`ArrowRate.arrow_cone_le`). -/
theorem arrow_fails_rate :
    0 < dShared (fold (pat2 (1 / 2) 2 1)) (fold (netFlow (ringRate 2) (pat2 (1 / 2) 2 1))) := by
  rw [netFlow_ring2]
  obtain ⟨u1, u2, u3, u4⟩ := fold_pat2 (1 / 2 : ℝ) 2 1
  obtain ⟨v1, v2, v3, v4⟩ := fold_pat2 (2 / 3 * 2 - 4 * (1 / 2) : ℝ)
    (4 * (1 / 2) + 2 * 1 - 5 / 3 * 2) (2 - 2 * 1)
  obtain ⟨r0, r1, c0, c1, gT⟩ := rowTot_fold2 (1 / 2 : ℝ) 2 1
  simp only [dShared, sum_sq2, productPart_apply, u1, u2, u3, u4, v1, v2, v3, v4, r0, r1, c0, c1,
    gT]
  norm_num
  have h1 : Real.log (7 / 9) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have h2 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  linarith

/-! ### A run from a folded product -/

/-- A tool only: `exp (c t)`. -/
def runE (c t : ℝ) : ℝ := Real.exp (c * t)

/-- **The run of the medium from `(1, 2, 1)`** (two bands), in closed form: the resting pattern
`(2/5)(1, 6, 3)` plus `(1/7) e^{−8t/3} (1, 2, −3)` minus `(8/35) e^{−5t} (−2, 3, −1)`. -/
def ringRun (t : ℝ) : ConeSwitch.Place 2 → ℝ :=
  pat2 (2 / 5 + runE (-(8 / 3)) t / 7 + 16 * runE (-5) t / 35)
    (12 / 5 + 2 * runE (-(8 / 3)) t / 7 - 24 * runE (-5) t / 35)
    (6 / 5 - 3 * runE (-(8 / 3)) t / 7 + 8 * runE (-5) t / 35)

theorem hasDerivAt_runE (c t : ℝ) : HasDerivAt (runE c) (c * runE c t) t := by
  have h := ((hasDerivAt_id t).const_mul c).exp
  have e : Real.exp (c * id t) * (c * 1) = c * runE c t := by simp only [runE, id]; ring
  exact h.congr_deriv e

/-- **The run obeys the medium's law at every time**: each coordinate has derivative
`netFlow (ringRate 2)` of the current pattern. -/
theorem ringRun_isFlow (t : ℝ) (x : ConeSwitch.Place 2) :
    HasDerivAt (fun s => ringRun s x) (netFlow (ringRate 2) (ringRun t) x) t := by
  have hE1 := hasDerivAt_runE (-(8 / 3)) t
  have hE2 := hasDerivAt_runE (-5) t
  rw [show ringRun t = pat2 _ _ _ from rfl, netFlow_ring2]
  rcases place2_cases x with rfl | rfl | rfl
  · have h := ((hE1.div_const 7).const_add (2 / 5)).add ((hE2.const_mul 16).div_const 35)
    rw [pat2_00]
    exact h.congr_deriv (by ring)
  · have h := (((hE1.const_mul 2).div_const 7).const_add (12 / 5)).sub
      ((hE2.const_mul 24).div_const 35)
    rw [pat2_10]
    exact h.congr_deriv (by ring)
  · have h := (((hE1.const_mul 3).div_const 7).const_sub (6 / 5)).add
      ((hE2.const_mul 8).div_const 35)
    rw [pat2_11]
    exact h.congr_deriv (by ring)

theorem runE_pos (c t : ℝ) : 0 < runE c t := Real.exp_pos _

theorem runE_le_one {c t : ℝ} (hc : c ≤ 0) (ht : 0 ≤ t) : runE c t ≤ 1 :=
  Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hc ht)

/-- The run is positive at every place at every time `t ≥ 0`. -/
theorem ringRun_pos {t : ℝ} (ht : 0 ≤ t) (x : ConeSwitch.Place 2) : 0 < ringRun t x := by
  have a1 := runE_pos (-(8 / 3)) t
  have a2 := runE_pos (-5) t
  have b1 := runE_le_one (by norm_num : (-(8 / 3) : ℝ) ≤ 0) ht
  have b2 := runE_le_one (by norm_num : (-5 : ℝ) ≤ 0) ht
  rcases place2_cases x with rfl | rfl | rfl
  · rw [ringRun, pat2_00]; positivity
  · rw [ringRun, pat2_10]; linarith
  · rw [ringRun, pat2_11]; linarith

/-- The run starts at `(1, 2, 1)`. -/
theorem ringRun_zero : ringRun 0 = pat2 1 2 1 := by
  simp only [ringRun, runE, mul_zero, Real.exp_zero]
  norm_num

/-- **The start is a folded product**: its unfolding is one at every cell, the product of the
level profile with itself. -/
theorem fold_ringRun_zero : fold (ringRun 0) = fun _ => 1 := by
  rw [ringRun_zero]
  obtain ⟨h1, h2, h3, h4⟩ := fold_pat2 (1 : ℝ) 2 1
  funext z
  rcases z with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact h1
  · simpa using h2
  · simpa using h3
  · exact h4

/-- At the start the unfolding carries no shared information. -/
theorem sharedInfo_ringRun_zero : sharedInfo (fold (ringRun 0)) = 0 := by
  rw [fold_ringRun_zero]
  unfold sharedInfo relEnt
  apply Finset.sum_eq_zero
  intro z _
  rw [productPart_apply]
  simp only [rowTot, colTot, grand, Fin.sum_univ_two, sum_sq2]
  norm_num

/-- **At every later time the unfolding carries shared information**: for `t > 0` the pattern
`[[A, B], [B, C]]` has `A C < B²`, so it is not its product part. -/
theorem ringRun_hidden {t : ℝ} (ht : 0 < t) : 0 < sharedInfo (fold (ringRun t)) := by
  set s := runE (-(8 / 3)) t with hs
  set r := runE (-5) t with hr
  have hr0 : 0 < r := runE_pos _ _
  have hrs : r < s := Real.exp_lt_exp.2 (by nlinarith)
  have hs1 : s < 1 := by
    have h : Real.exp (-(8 / 3) * t) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
    rwa [Real.exp_zero] at h
  have hpos : ∀ z, 0 < fold (ringRun t) z := by
    intro z
    unfold fold
    split_ifs
    · exact ringRun_pos ht.le _
    · exact half_pos (ringRun_pos ht.le _)
  refine sharedInfo_pos hpos (z0 := (0, 0)) ?_
  rw [show ringRun t = pat2 (2 / 5 + s / 7 + 16 * r / 35) (12 / 5 + 2 * s / 7 - 24 * r / 35)
    (6 / 5 - 3 * s / 7 + 8 * r / 35) from rfl]
  obtain ⟨u1, -, -, -⟩ := fold_pat2 (2 / 5 + s / 7 + 16 * r / 35)
    (12 / 5 + 2 * s / 7 - 24 * r / 35) (6 / 5 - 3 * s / 7 + 8 * r / 35)
  obtain ⟨r0, -, c0, -, gT⟩ := rowTot_fold2 (2 / 5 + s / 7 + 16 * r / 35)
    (12 / 5 + 2 * s / 7 - 24 * r / 35) (6 / 5 - 3 * s / 7 + 8 * r / 35)
  rw [productPart_apply, u1, r0, c0, gT]
  have hT : 0 < (2 / 5 + s / 7 + 16 * r / 35) + (12 / 5 + 2 * s / 7 - 24 * r / 35) +
      (6 / 5 - 3 * s / 7 + 8 * r / 35) := by linarith
  intro h
  rw [eq_div_iff hT.ne'] at h
  -- `1225 (A C − B²) = −196 (1 − s)(6 − s) − (s − r)(1792 − 96 s − 16 r) < 0`
  have p1 : 0 < (1 - s) * (6 - s) := mul_pos (by linarith) (by linarith)
  have p2 : 0 < (s - r) * (1792 - 96 * s - 16 * r) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- **T7. The arrow fails on the trunk's lattice** (two bands, the medium the same in every
direction round the axis): an explicit run of the medium, positive at every time `t ≥ 0`, starts
at a folded product (the unfolding is one everywhere, shared information zero), and at every
later time its unfolding carries strictly more shared information than at the start. -/
theorem arrow_fails_on_trunk :
    (∀ t x, HasDerivAt (fun s => ringRun s x) (netFlow (ringRate 2) (ringRun t) x) t) ∧
    (∀ t, 0 ≤ t → ∀ x, 0 < ringRun t x) ∧
    fold (ringRun 0) = (fun _ => 1) ∧ sharedInfo (fold (ringRun 0)) = 0 ∧
    ∀ t, 0 < t → sharedInfo (fold (ringRun 0)) < sharedInfo (fold (ringRun t)) :=
  ⟨ringRun_isFlow, fun _ ht => ringRun_pos ht, fold_ringRun_zero, sharedInfo_ringRun_zero,
    fun _ ht => by rw [sharedInfo_ringRun_zero]; exact ringRun_hidden ht⟩

/-- **T7. "Hidden information never rises" is false along this run**: shared information of the
unfolding is not non-increasing on `t ≥ 0`. -/
theorem arrow_not_antitone :
    ¬ AntitoneOn (fun t => sharedInfo (fold (ringRun t))) (Set.Ici 0) := by
  intro h
  have := h (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  have h1 := ringRun_hidden (t := 1) one_pos
  simp only at this
  rw [sharedInfo_ringRun_zero] at this
  linarith

end

end Arrow

end ObeliskV1.Trunk
