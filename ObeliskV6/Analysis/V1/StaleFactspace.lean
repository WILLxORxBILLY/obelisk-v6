import ObeliskV6.Analysis.V1.Cells

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/StaleFactspace.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Stale factspace: the smallest honest encoding (candidate, adopts nothing)

**Note 2026-11-11 (agent-written, seal, MUST-DO item 17, tracker #132).** Will, 2026-11-10: [the owner's words; kept in the source repository] (W-090; `theory/changes/TC-035-a-cell-is-a-fixed-place.md`). It withdraws
his answers of 2026-10-22 that a cell's direction and height may change between moments and that a
turned cell is the same cell (W-024 to W-026); W-093 confirms it. This module is stated over a
`Cells` history, whose places may change between moments. No field and no result here moves a cell
or needs one to move (§3, `transport`: the encoding constrains no places), so its results hold for
fixed histories as well; the moving `Cells` type is a parameter here, not a premise any result uses.
This note changes no statement, definition or proof.

Work item 4, session 62d1a55c, 2026-11-10, no tracker issue. Run folder
`records/runs/20261110-stale-factspace/`. Outside the build root: build it with
`lake build ObeliskV1.StaleFactspace`.

## What is Will's

His words, turn 8 of the 2026-11-08/09 thread
(`research/handoffs/gemini-thread-20261109/TRANSCRIPT.md`, line 604), verbatim:

> [the owner's words; kept in the source repository]

Also his (turn 7, line 535): new facts held by inner cells that [the owner's words; kept in the source repository].

He calls this a hypothesis. It is not an approved claim, and nothing here makes it one.

## What is the agent's

Everything below the quotation: the reading of factspace as a sequence of versions indexed by
`ℕ`, a current-version index that only moves forward, a held version index per cell, the added
assumption that no cell holds a version that does not yet exist, a persuasion predicate given from
outside, the one law (a cell's held version changes only at a moment when it is persuaded), the
name `staleness`, and every theorem. ADDED candidate encoding; adopts nothing.

**Versions are not cells and are placed nowhere.** A version is an element of an arbitrary type
`V`, carried by index. It has no `Place`; where factspace sits is not encoded. What a version
contains, and what it determines for a cell, is not said: the contents `version n : V` are never used.

**Persuasion is given from outside.** `persuaded` is a bare predicate. It is the agent's reading
of his word [the owner's words; kept in the source repository] as a yes/no event at a moment. It is not L2 activation (W-082, W-083:
how strongly actors recognize A as existential and consequential, given from outside), and it is
not persuadability. It is not tied here to the gate of `CandidateLawFacts` (work item 3); joining
the two is possible and not done.

**What is deliberately not encoded.** Nothing says a persuaded cell adopts the current version, or
which version it adopts, or that it adopts any new version at all. Nothing ties a cell's version to
its target, direction, pull, height or place. The cell history `C` is a phantom parameter: no
field mentions it. So, as encoded, stale factspace does not yet affect anything a cell does
(`transport`, `exists_over`): that link is exactly the open question.

## Results (sections in file order; the brief's item number in brackets)

1. [item 1] `held_eq_of_quiet`, `held_eq_start_of_never_persuaded`,
   `exists_persuaded_of_held_ne`: a cell never persuaded over an interval keeps its version over
   it; a never-persuaded cell holds its start version forever; any change of version between two
   moments needs a persuaded moment in between.
2. [item 4] `staleness_eq_of_never_persuaded`, `staleness_unbounded_of_never_persuaded`,
   `staleness_mono_of_quiet`, `persuaded_of_staleness_drop`: staleness of a never-persuaded cell is
   `cur n − held l 0`, grows without bound if factspace keeps moving, never falls in quiet time,
   and falls only at a persuaded moment.
3. [item 5] `exists_over`, `transport`: for any cell history whatsoever and any persuasion
   predicate, a stale factspace exists over it; and a stale factspace over one history is a stale
   factspace over any other with the same labels (true by `rfl`, since `C` is phantom). The
   encoding constrains no places.
4. [item 2] `persuasion_not_sufficient`: persuasion is necessary, not sufficient (a persuaded cell
   that keeps a version factspace has already moved past). `older_version_allowed`: the law does
   not say which version is adopted; a persuaded cell may even turn to an older one.
5. [item 3] `twoCells_different_versions`: two genuine cells (outside the cone, below A, at
   opposite directions) held to different versions at the same moment.
-/

namespace ObeliskV1.Factspace

open ObeliskV1 ObeliskV1.Interior

/-- ADDED candidate encoding, adopts nothing. Stale factspace over a cell history `C` on moments
`ℕ`, with version contents in `V`.

* `version n` is the `n`-th version of factspace. Its contents are never used: what a version
  contains or determines is not said. Versions are not cells and have no place.
* `cur n` is the index of the current version at moment `n`; `cur_mono`: factspace only moves
  forward.
* `held l n` is the index of the version cell `l` is oriented to at moment `n`.
* `held_le_cur` (ADDED assumption, the agent's): no cell is oriented to a version that does not
  yet exist.
* `persuaded l n` is given from outside: the agent's reading of his word "persuasion" as an event
  at a moment. It is not L2 activation (W-082, W-083) and not persuadability; it is not tied here
  to any gate.
* `law`, the only law: a cell's held version changes between `n` and `n+1` only if the cell is
  persuaded at `n`. Nothing says what a persuaded cell adopts.

The cell history `C` is a parameter that no field mentions: as encoded, the versions place no
constraint on where cells are. -/
structure StaleFactspace {Label : Type*} (C : Cells Label ℕ) (V : Type*) where
  version : ℕ → V
  cur : ℕ → ℕ
  cur_mono : Monotone cur
  held : Label → ℕ → ℕ
  held_le_cur : ∀ l n, held l n ≤ cur n
  persuaded : Label → ℕ → Prop
  law : ∀ l n, held l (n + 1) ≠ held l n → persuaded l n

namespace StaleFactspace

variable {Label V : Type*} {C : Cells Label ℕ} (S : StaleFactspace C V)

/-! ## 1. A cell that is not persuaded keeps its version -/

/-- One step: not persuaded at `n` means the same version at `n+1`. -/
theorem held_succ_of_not_persuaded {l : Label} {n : ℕ} (h : ¬ S.persuaded l n) :
    S.held l (n + 1) = S.held l n := by
  by_contra hne
  exact h (S.law l n hne)

/-- A cell never persuaded at any moment `k` with `a ≤ k < b` holds at every moment of `[a, b]`
the version it held at `a`. -/
theorem held_eq_of_quiet {l : Label} {a b : ℕ}
    (hq : ∀ k, a ≤ k → k < b → ¬ S.persuaded l k) :
    ∀ k, a ≤ k → k ≤ b → S.held l k = S.held l a := by
  intro k hak hkb
  induction k, hak using Nat.le_induction with
  | base => rfl
  | succ k hak ih =>
    rw [S.held_succ_of_not_persuaded (hq k hak (by omega))]
    exact ih (by omega)

/-- A cell never persuaded holds its start version forever. -/
theorem held_eq_start_of_never_persuaded {l : Label} (h : ∀ n, ¬ S.persuaded l n) (n : ℕ) :
    S.held l n = S.held l 0 :=
  S.held_eq_of_quiet (a := 0) (b := n) (fun k _ _ => h k) n (Nat.zero_le n) le_rfl

/-- Contrapositive form: if a cell's version at `b` differs from its version at `a ≤ b`, it was
persuaded at some moment `k` with `a ≤ k < b`. -/
theorem exists_persuaded_of_held_ne {l : Label} {a b : ℕ} (hab : a ≤ b)
    (hne : S.held l b ≠ S.held l a) : ∃ k, a ≤ k ∧ k < b ∧ S.persuaded l k := by
  by_contra hcon
  exact hne (S.held_eq_of_quiet (fun k hak hkb hp => hcon ⟨k, hak, hkb, hp⟩) b hab le_rfl)

/-! ## 2. Staleness -/

/-- ADDED candidate encoding, adopts nothing. Staleness of cell `l` at moment `n`: how many
versions behind the current one its held version is. (Natural subtraction; exact, since
`held_le_cur`.) -/
def staleness (l : Label) (n : ℕ) : ℕ := S.cur n - S.held l n

theorem staleness_add_held (l : Label) (n : ℕ) : S.staleness l n + S.held l n = S.cur n := by
  unfold staleness
  have := S.held_le_cur l n
  omega

/-- For a never-persuaded cell, staleness is `cur n − held l 0`. -/
theorem staleness_eq_of_never_persuaded {l : Label} (h : ∀ n, ¬ S.persuaded l n) (n : ℕ) :
    S.staleness l n = S.cur n - S.held l 0 := by
  unfold staleness
  rw [S.held_eq_start_of_never_persuaded h n]

/-- If factspace keeps moving (`cur` unbounded), a never-persuaded cell's staleness grows without
bound. -/
theorem staleness_unbounded_of_never_persuaded {l : Label} (h : ∀ n, ¬ S.persuaded l n)
    (hcur : ∀ B, ∃ n, B ≤ S.cur n) : ∀ B, ∃ n, B ≤ S.staleness l n := by
  intro B
  obtain ⟨n, hn⟩ := hcur (B + S.held l 0)
  refine ⟨n, ?_⟩
  rw [S.staleness_eq_of_never_persuaded h n]
  omega

/-- Over an interval with no persuaded moment, staleness never falls. -/
theorem staleness_mono_of_quiet {l : Label} {a b : ℕ}
    (hq : ∀ k, a ≤ k → k < b → ¬ S.persuaded l k) (hab : a ≤ b) :
    S.staleness l a ≤ S.staleness l b := by
  unfold staleness
  rw [S.held_eq_of_quiet hq b hab le_rfl]
  have := S.cur_mono hab
  omega

/-- Staleness falls from `n` to `n+1` only at a persuaded moment. -/
theorem persuaded_of_staleness_drop {l : Label} {n : ℕ}
    (h : S.staleness l (n + 1) < S.staleness l n) : S.persuaded l n := by
  by_contra hp
  have := S.staleness_mono_of_quiet (a := n) (b := n + 1)
    (fun k hk hk' => by
      have : k = n := by omega
      subst this; exact hp) (Nat.le_succ n)
  omega

/-! ## 3. The encoding constrains no places -/

/-- ADDED candidate encoding, adopts nothing. The same factspace record over another cell history
with the same labels. `C` is a phantom parameter of `StaleFactspace` (no field mentions it), so
this is the identity on fields and the lemmas below hold by `rfl`. That is all it shows: the
record does not depend on the cell history; it is not a theorem about motion. -/
def transport (C' : Cells Label ℕ) : StaleFactspace C' V where
  version := S.version
  cur := S.cur
  cur_mono := S.cur_mono
  held := S.held
  held_le_cur := S.held_le_cur
  persuaded := S.persuaded
  law := S.law

theorem transport_held (C' : Cells Label ℕ) : (S.transport C').held = S.held := rfl
theorem transport_persuaded (C' : Cells Label ℕ) : (S.transport C').persuaded = S.persuaded := rfl
theorem transport_cur (C' : Cells Label ℕ) : (S.transport C').cur = S.cur := rfl
theorem transport_version (C' : Cells Label ℕ) : (S.transport C').version = S.version := rfl

end StaleFactspace

open StaleFactspace

/-- ADDED candidate encoding, adopts nothing. Every cell holds the version current at moment 0,
forever; persuasion is whatever predicate is supplied. -/
def frozenAt0 {Label V : Type*} (C : Cells Label ℕ) (version : ℕ → V) (cur : ℕ → ℕ)
    (hcur : Monotone cur) (persuaded : Label → ℕ → Prop) : StaleFactspace C V where
  version := version
  cur := cur
  cur_mono := hcur
  held := fun _ _ => cur 0
  held_le_cur := fun _ n => hcur (Nat.zero_le n)
  persuaded := persuaded
  law := fun _ _ h => absurd rfl h

/-- For any cell history whatsoever, any version sequence, any forward-moving current index and
any persuasion predicate, a stale factspace over that history with exactly those data exists. -/
theorem exists_over {Label V : Type*} (C : Cells Label ℕ) (version : ℕ → V) (cur : ℕ → ℕ)
    (hcur : Monotone cur) (persuaded : Label → ℕ → Prop) :
    ∃ S : StaleFactspace C V, S.version = version ∧ S.cur = cur ∧ S.persuaded = persuaded :=
  ⟨frozenAt0 C version cur hcur persuaded, rfl, rfl, rfl⟩

/-! ## 4. Persuasion is necessary, not sufficient -/

/-- Over any cell history: a cell persuaded at every moment that nonetheless keeps the version of
moment 0 while factspace moves on (`cur = id`), so it is persuaded at moment 0 and is stale at
moment 1. -/
theorem persuasion_not_sufficient {Label V : Type*} (C : Cells Label ℕ) (version : ℕ → V)
    (l : Label) :
    ∃ S : StaleFactspace C V, S.persuaded l 0 ∧ S.held l 1 = S.held l 0 ∧
      S.held l 1 < S.cur 1 :=
  ⟨frozenAt0 C version id monotone_id (fun _ _ => True), trivial, rfl, by
    show (0 : ℕ) < 1; norm_num⟩

/-- ADDED candidate encoding, adopts nothing. A one-cell witness in which the cell is current at
moment 0 (version 1) and, persuaded, turns to the older version 0 at moment 1. -/
def olderVersionModel {Label V : Type*} (C : Cells Label ℕ) (version : ℕ → V) :
    StaleFactspace C V where
  version := version
  cur := fun n => n + 1
  cur_mono := fun _ _ h => Nat.add_le_add_right h 1
  held := fun _ n => if n = 0 then 1 else 0
  held_le_cur := fun _ n => by split_ifs <;> omega
  persuaded := fun _ n => n = 0
  law := fun _ n h => by
    by_contra hn
    exact h (by simp [hn])

/-- The law does not say which version a persuaded cell adopts: over any cell history, a
persuaded cell can turn from the current version to an older one. -/
theorem older_version_allowed {Label V : Type*} (C : Cells Label ℕ) (version : ℕ → V)
    (l : Label) :
    ∃ S : StaleFactspace C V, S.persuaded l 0 ∧ S.held l 0 = S.cur 0 ∧
      S.held l 1 < S.held l 0 :=
  ⟨olderVersionModel C version, rfl, rfl, by
    show (if (1 : ℕ) = 0 then 1 else 0) < (if (0 : ℕ) = 0 then 1 else 0); simp⟩

/-! ## 5. Two cells, two versions, one moment -/

/-- ADDED candidate encoding, adopts nothing. A place at half height, three quarters of a unit
from the axis, in direction `d`: off the cone's surface (radius 1/2 at that height, so departure
1/4), below A, and inside the straight cylinder of radius 1 (the edge of expressionspace in
`Expressionspace.lean`, an unruled idea of his). Changed 2026-11-10 from a place at the base two
units from the axis, which lay outside that cylinder (Will: [the owner's words; kept in the source repository]); no theorem depends on the place chosen.
(TC-037, 2026-11-11, agent-written, tracker #135: no longer a ruling; Will: [the owner's words; kept in the source repository] (W-092). Being inside the cylinder is an assumption of the results that use it, not a rule
of the model; see the module header.) -/
noncomputable def basePlace (d : Real.Angle) : Place :=
  ⟨1 / 2, d, 3 / 4, ⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem basePlace_outside (d : Real.Angle) : (basePlace d).Outside := by
  refine ⟨?_, ?_⟩
  · show coneRadius (1 / 2) ≤ 3 / 4
    norm_num [coneRadius]
  · rintro ⟨h, -⟩
    have h' : (1 / 2 : ℝ) = 1 := h
    norm_num at h'

/-- ADDED candidate encoding, adopts nothing. Two cells, labelled `false` and `true`, standing
still at opposite directions on the base, both present at every moment. -/
noncomputable def twoCells : Cells Bool ℕ where
  place := fun l _ => if l then basePlace ((Real.pi : ℝ) : Real.Angle) else basePlace 0
  present := fun _ => Set.univ
  outside := fun l _ => by cases l <;> exact basePlace_outside _
  height_lt_one := fun l _ => by
    cases l <;> show (1 / 2 : ℝ) < 1 <;> norm_num

/-- The two cells are at different places at every moment. -/
theorem twoCells_place_ne (n : ℕ) : twoCells.place false n ≠ twoCells.place true n := by
  intro h
  have hd : (twoCells.place false n).direction = (twoCells.place true n).direction := by rw [h]
  change (0 : Real.Angle) = ((Real.pi : ℝ) : Real.Angle) at hd
  exact Real.Angle.pi_ne_zero hd.symm

/-- ADDED candidate encoding, adopts nothing. Over `twoCells`: factspace moves one version per
moment (`cur = id`); cell `true` is persuaded at every moment and holds the current version;
cell `false` is never persuaded and holds version 0. -/
def twoCellsSF {V : Type*} (version : ℕ → V) : StaleFactspace twoCells V where
  version := version
  cur := id
  cur_mono := monotone_id
  held := fun l n => if l then n else 0
  held_le_cur := fun l n => by cases l <;> simp
  persuaded := fun l _ => l = true
  law := fun l n h => by
    cases l
    · exact absurd rfl h
    · rfl

/-- Two cells oriented to different versions at the same moment: at moment 1 the persuaded cell
holds version 1 and the never-persuaded cell holds version 0, while both are genuine cells at
different places. -/
theorem twoCells_different_versions {V : Type*} (version : ℕ → V) :
    (twoCellsSF version).held false 1 ≠ (twoCellsSF version).held true 1 ∧
      twoCells.place false 1 ≠ twoCells.place true 1 ∧
      (∀ n, ¬ (twoCellsSF version).persuaded false n) := by
  refine ⟨?_, twoCells_place_ne 1, fun n h => ?_⟩
  · show (0 : ℕ) ≠ 1; norm_num
  · exact Bool.false_ne_true h

/-- In the same model the never-persuaded cell's staleness is `n` at moment `n`: it grows
without bound while the persuaded cell's stays `0`. -/
theorem twoCells_staleness {V : Type*} (version : ℕ → V) (n : ℕ) :
    (twoCellsSF version).staleness false n = n ∧ (twoCellsSF version).staleness true n = 0 := by
  refine ⟨?_, ?_⟩
  · show n - 0 = n; omega
  · show n - n = 0; omega

end ObeliskV1.Factspace
