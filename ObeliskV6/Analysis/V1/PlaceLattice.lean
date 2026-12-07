import ObeliskV6.Analysis.V1.RightAngleLaw
import ObeliskV6.Analysis.V1.PixelNodes

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/PlaceLattice.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# A lattice of fixed places with neighbours (candidate encoding)

Agent-written (Claude Code session `e13cf057`, 2026-11-11), **tracker #144**
(`records/runs/20261111-lattice-and-law/`). Outside the build root: build it with
`lake build ObeliskV1.PlaceLattice`; axioms in `check/PlaceLatticeAxioms.lean`. Nothing here is
adopted; nothing here is theory text. No earlier module is edited.

## What is Will's

* A cell is a fixed place (W-090, a ruling): [the owner's words; kept in the source repository]. W-093: he chose the first of the earlier session's two readings (in that session's wording, not
  his: each cell is one fixed spot, the same thing as a pixel or voxel).
* [the owner's words; kept in the source repository] (W-092, a ruling).
* His right-angle statement (`dec-20261110-no-cylinder-only-right-angle-law`) is a **statement,
  not a ruling**. So it is **not** a requirement of the structure below: `ObeysLaw` is a predicate
  a lattice may or may not satisfy, exactly as `RightAngleLaw.Law` is a predicate on points.
* [the owner's words; kept in the source repository] and
  [the owner's words; kept in the source repository] are statements he
  is considering, not rulings. Nothing is renamed.
* The inclusion bar (`dec-20261110-inclusion-bar-hypothesis-testable`): every definition below says
  ADDED candidate encoding, adopts nothing; its hypothesis or [the owner's words; kept in the source repository]; and its test.

## What is the agent's (ADDED candidate encodings)

A `PlaceLattice ι` is finitely or infinitely many labels `ι`, each at its own fixed place on or
outside the cone and below the apex height (the two conditions `FixedCells` already asks), together
with a link strength between every two labels: symmetric, non-negative, zero from a label to
itself. Two labels are neighbours when their link strength is positive. Which places are linked is
**a tool only**; it becomes a hypothesis only when a law is claimed to depend on it. No link
strength is a theory term and none is called a distance.

The worked example is the **slice grid** `sliceGrid N`: in one upright half-plane through the axis,
the places at separation `i/N` from the axis and height `j/N` (`i ≤ N`, `j < N`) that are on or
outside the cone, each linked to the next place along its row and its column. A grid in
(separation, height) with equal spacing is aligned with the 45° side by construction: the grid
places on the surface are exactly those with `i + j = N` (`sliceGrid_onSurface_iff`). That every
row and column meets the surface at a grid place follows (row `j` meets it at `i = N − j`) but is
not stated as a theorem. The scratch test in the run folder found that a grid in plain x, y, z is
not aligned in this way. A cone-aligned grid in all directions around the axis is not built here.

**The grid's extent is a choice.** `sliceGrid` stops at separation 1 from the axis. That coincides
with the region of the right-angle statement (a statement, not a ruling) and with where the
cylinder's wall was (W-092: [the owner's words; kept in the source repository]). It is the extent of this worked
example, not an edge of the space, and `sliceGrid_obeysLaw` holds only because the grid was cut
there. The general structure `PlaceLattice` has no such bound.

## Results (plain words)

1. A lattice gives back the earlier description of fixed places (`toFixedCells`), and any earlier
   description with distinct places is a lattice with no links (`ofFixedCells`,
   `ofFixedCells_toFixedCells_place`). True by construction.
2. `obeysLaw_iff`: a lattice satisfies the right-angle predicate at every place exactly when every
   place is at most 1 from the axis. `departure_le_height_of_obeysLaw`: then every place's
   departure is at most its height.
3. The slice grid: it satisfies the right-angle predicate (`sliceGrid_obeysLaw`, by the choice of
   its extent); its surface places are those with `i + j = N` and its places at separation 1 those
   with `i = N` (`sliceGrid_onSurface_iff`, `sliceGrid_atSepOne_iff`); it is connected
   (`sliceGrid_connected`).
4. `finite_closed_under_scaling`, `no_finite_lattice_closed`: a finite set of places carried into
   itself by a map that multiplies departure by a factor strictly between 0 and 1 lies wholly on
   the cone's surface. For the old step map this is `slide_closed_on_surface`: no finite lattice
   with a place off the surface is carried into itself by that step at a rate strictly between 0
   and 1, so a lattice version of the old moving-cell results is a new law, not a translation.
   At rate exactly 1 this fails (the step lands on the surface in one move, and a finite lattice
   that contains those landing places is carried into itself): the seal's agenda stated the claim
   for `0 < r ≤ 1`, which is wrong at `r = 1`. The failure at `r = 1` is checked by hand, not in
   Lean (no witness lemma here).

True by construction (not findings): `toFixedCells`, `ofFixedCells`,
`ofFixedCells_toFixedCells_place`, `ofFixedCells_not_linked` (a lattice with no links is the
earlier description); `sliceGrid_obeysLaw` (the grid was cut at separation 1);
`sliceGrid_onSurface_iff`, `sliceGrid_atSepOne_iff` (the grid was laid with equal spacing against
a 45° side); `linked_symm`, `not_linked_self`, `shapeField_pos`.
-/

namespace ObeliskV1.LinkedPlaces

open ObeliskV1 ObeliskV1.Interior ObeliskV1.MoveKinds ObeliskV1.Expressionspace ObeliskV1.FixedPlaces
  ObeliskV1.ConeField ObeliskV1.RightAngleLaw

noncomputable section

/-! ## 1. The structure -/

/-- ADDED candidate encoding, adopts nothing. Labels at fixed, distinct places on or outside the
cone and below the apex height, with a symmetric non-negative link strength between labels.
Hypothesis: none (a tool only); a law that depends on which places are linked is a hypothesis of
that law. -/
structure PlaceLattice (ι : Type*) where
  /-- The fixed place of each label. -/
  place : ι → Place
  /-- Distinct labels are at distinct places (one fixed spot each). -/
  place_injective : Function.Injective place
  outside : ∀ i, (place i).Outside
  height_lt_one : ∀ i, (place i).height < 1
  /-- The link strength between two labels. A tool only; not a distance. -/
  link : ι → ι → ℝ
  link_symm : ∀ i j, link i j = link j i
  link_nonneg : ∀ i j, 0 ≤ link i j
  link_self : ∀ i, link i i = 0

namespace PlaceLattice

variable {ι : Type*} (L : PlaceLattice ι)

/-- The point of the ambient space at a label's place. -/
def pos (i : ι) : Point := toPoint (L.place i)

/-- Two labels are neighbours when their link strength is positive. -/
def Linked (i j : ι) : Prop := 0 < L.link i j

theorem linked_symm {i j : ι} (h : L.Linked i j) : L.Linked j i := by
  unfold Linked at *; rwa [L.link_symm j i]

theorem not_linked_self (i : ι) : ¬ L.Linked i i := by
  unfold Linked; rw [L.link_self]; exact lt_irrefl 0

/-- Every place can be reached from every other along links. A tool only. -/
def Connected : Prop := ∀ i j, Relation.ReflTransGen L.Linked i j

/-- The label's place is on the cone's surface (its departure is zero). -/
def OnSurface (i : ι) : Prop := (L.place i).departure = 0

/-- The label's place is exactly 1 from the axis. A description only: separation 1 is not an edge
of the space (no cylinder, W-092; the right-angle statement is not a ruling). -/
def AtSepOne (i : ι) : Prop := (L.place i).axisDist = 1

/-- ADDED candidate encoding, adopts nothing. The lattice satisfies the right-angle predicate at
every place. A predicate only: Will's statement is a statement, not a ruling, so this is not a
field of the structure. -/
def ObeysLaw : Prop := ∀ i, Law (L.pos i)

theorem isCell (i : ι) : IsCell (L.place i) := ⟨L.outside i, L.height_lt_one i⟩

theorem departure_nonneg (i : ι) : 0 ≤ (L.place i).departure :=
  (L.place i).departure_nonneg (L.outside i)

/-- The shape field read at a label's place is the place's departure. -/
theorem shapeField_pos (i : ι) : shapeField (L.pos i) = (L.place i).departure := by
  show ‖(toPoint (L.place i)).1‖ - coneRadius (toPoint (L.place i)).2
    = (L.place i).axisDist - coneRadius (L.place i).height
  rw [toPoint_axisDist]; rfl

theorem onSurface_iff_shapeField (i : ι) : L.OnSurface i ↔ shapeField (L.pos i) = 0 := by
  rw [shapeField_pos]; rfl

/-- The lattice satisfies the right-angle predicate exactly when every place is at most 1 from the
axis. -/
theorem obeysLaw_iff : L.ObeysLaw ↔ ∀ i, (L.place i).axisDist ≤ 1 :=
  forall_congr' fun i => place_law_iff (L.outside i)

/-- Under the right-angle predicate, a place's departure is at most its height. -/
theorem departure_le_height_of_obeysLaw (h : L.ObeysLaw) (i : ι) :
    (L.place i).departure ≤ (L.place i).height := by
  have h1 := (L.obeysLaw_iff.mp h) i
  unfold Place.departure coneRadius; linarith

/-! ## 2. The earlier description of fixed places -/

/-- The earlier description of fixed places (`FixedCells`), every label present at every moment.
True by construction. -/
def toFixedCells (M : Type*) : FixedCells ι M where
  place := L.place
  present := fun _ => Set.univ
  outside := L.outside
  height_lt_one := L.height_lt_one

end PlaceLattice

/-- An earlier description of fixed places with distinct places, as a lattice with no links. -/
def ofFixedCells {ι M : Type*} (F : FixedCells ι M) (hinj : Function.Injective F.place) :
    PlaceLattice ι where
  place := F.place
  place_injective := hinj
  outside := F.outside
  height_lt_one := F.height_lt_one
  link := fun _ _ => 0
  link_symm := fun _ _ => rfl
  link_nonneg := fun _ _ => le_refl 0
  link_self := fun _ => rfl

theorem ofFixedCells_toFixedCells_place {ι M : Type*} (F : FixedCells ι M)
    (hinj : Function.Injective F.place) :
    ((ofFixedCells F hinj).toFixedCells M).place = F.place := rfl

theorem ofFixedCells_not_linked {ι M : Type*} (F : FixedCells ι M)
    (hinj : Function.Injective F.place) (i j : ι) : ¬ (ofFixedCells F hinj).Linked i j := by
  unfold PlaceLattice.Linked ofFixedCells; exact lt_irrefl 0

/-! ## 3. Reaching along symmetric links -/

/-- A tool only: reaching along a symmetric relation is symmetric. -/
theorem reach_symm {α : Type*} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hs _ _ hbc)).trans ih

/-- A tool only: if every label reaches one hub along symmetric links, the lattice is connected. -/
theorem connected_of_hub {ι : Type*} (L : PlaceLattice ι) (hub : ι)
    (h : ∀ i, Relation.ReflTransGen L.Linked i hub) : L.Connected := fun i j =>
  (h i).trans (reach_symm (fun _ _ hab => L.linked_symm hab) (h j))

/-! ## 4. The slice grid -/

/-- The labels of the slice grid: separation `i/N` (`i ≤ N`), height `j/N` (`j < N`), on or
outside the cone (`N ≤ i + j`). -/
abbrev SliceIx (N : ℕ) : Type := {p : Fin (N + 1) × Fin N // N ≤ p.1.val + p.2.val}

namespace SliceIx

variable {N : ℕ}

/-- The label at grid position `(i, j)`. -/
def mk' (i j : ℕ) (hi : i ≤ N) (hj : j < N) (h : N ≤ i + j) : SliceIx N :=
  ⟨(⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, hj⟩), h⟩

theorem eq_mk' (a : SliceIx N) :
    a = mk' a.1.1.val a.1.2.val (Nat.le_of_lt_succ a.1.1.isLt) a.1.2.isLt a.2 := rfl

theorem pos_N (a : SliceIx N) : 0 < N := lt_of_le_of_lt (Nat.zero_le _) a.1.2.isLt

/-- The place of a grid label. -/
def toPlace (a : SliceIx N) : Place where
  height := (a.1.2.val : ℝ) / N
  direction := globalDir
  axisDist := (a.1.1.val : ℝ) / N
  height_mem := by
    have hN : (0 : ℝ) < N := by exact_mod_cast a.pos_N
    have hj : (a.1.2.val : ℝ) ≤ N := by exact_mod_cast a.1.2.isLt.le
    exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).mpr hj⟩
  dist_nonneg := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem toPlace_height (a : SliceIx N) : a.toPlace.height = (a.1.2.val : ℝ) / N := rfl

theorem toPlace_axisDist (a : SliceIx N) : a.toPlace.axisDist = (a.1.1.val : ℝ) / N := rfl

theorem toPlace_height_lt_one (a : SliceIx N) : a.toPlace.height < 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast a.pos_N
  have hj : (a.1.2.val : ℝ) < N := by exact_mod_cast a.1.2.isLt
  rw [toPlace_height, div_lt_one hN]; exact hj

theorem toPlace_departure (a : SliceIx N) :
    a.toPlace.departure = ((a.1.1.val : ℝ) + a.1.2.val - N) / N := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast a.pos_N.ne'
  unfold Place.departure coneRadius
  rw [toPlace_height, toPlace_axisDist]
  field_simp
  ring

theorem toPlace_outside (a : SliceIx N) : a.toPlace.Outside := by
  have hN : (0 : ℝ) < N := by exact_mod_cast a.pos_N
  refine ⟨?_, fun h => ?_⟩
  · have h0 : 0 ≤ a.toPlace.departure := by
      rw [toPlace_departure]
      have : (N : ℝ) ≤ (a.1.1.val : ℝ) + a.1.2.val := by exact_mod_cast a.2
      exact div_nonneg (by linarith) hN.le
    unfold Place.departure at h0; linarith
  · exact absurd h.1 (ne_of_lt a.toPlace_height_lt_one)

theorem toPlace_injective : Function.Injective (toPlace : SliceIx N → Place) := by
  intro a b h
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast a.pos_N.ne'
  have h1 : (a.1.2.val : ℝ) / N = (b.1.2.val : ℝ) / N := congrArg Place.height h
  have h2 : (a.1.1.val : ℝ) / N = (b.1.1.val : ℝ) / N := congrArg Place.axisDist h
  have e1 : a.1.2.val = b.1.2.val := by
    have := (div_left_inj' hN).mp h1; exact_mod_cast this
  have e2 : a.1.1.val = b.1.1.val := by
    have := (div_left_inj' hN).mp h2; exact_mod_cast this
  exact Subtype.ext (Prod.ext (Fin.ext e2) (Fin.ext e1))

/-- Two grid labels are next to each other: same row and separations one step apart, or same
column and heights one step apart. -/
def Adjacent (a b : SliceIx N) : Prop :=
  (a.1.2.val = b.1.2.val ∧ (a.1.1.val + 1 = b.1.1.val ∨ b.1.1.val + 1 = a.1.1.val)) ∨
  (a.1.1.val = b.1.1.val ∧ (a.1.2.val + 1 = b.1.2.val ∨ b.1.2.val + 1 = a.1.2.val))

instance (a b : SliceIx N) : Decidable (Adjacent a b) := by unfold Adjacent; infer_instance

theorem adjacent_symm {a b : SliceIx N} (h : Adjacent a b) : Adjacent b a := by
  unfold Adjacent at *; omega

theorem not_adjacent_self (a : SliceIx N) : ¬ Adjacent a a := by
  unfold Adjacent; omega

end SliceIx

open SliceIx in
/-- ADDED candidate encoding, adopts nothing. **The slice grid**: the places of one upright
half-plane through the axis at separation `i/N` and height `j/N`, on or outside the cone, each
linked with strength 1 to the next place along its row and its column. Hypothesis: none (a tool
only). Its extent (separation at most 1) is a choice for this worked example, not an edge of the
space. Its surface places and its places at separation 1: `sliceGrid_onSurface_iff`,
`sliceGrid_atSepOne_iff`. -/
def sliceGrid (N : ℕ) : PlaceLattice (SliceIx N) where
  place := toPlace
  place_injective := toPlace_injective
  outside := toPlace_outside
  height_lt_one := toPlace_height_lt_one
  link := fun a b => if Adjacent a b then 1 else 0
  link_symm := fun a b => by
    by_cases h : Adjacent a b
    · have h' := adjacent_symm h
      simp [h, h']
    · have h' : ¬ Adjacent b a := fun h' => h (adjacent_symm h')
      simp [h, h']
  link_nonneg := fun a b => by split_ifs <;> norm_num
  link_self := fun a => by simp [not_adjacent_self a]

theorem sliceGrid_linked_iff {N : ℕ} (a b : SliceIx N) :
    (sliceGrid N).Linked a b ↔ SliceIx.Adjacent a b := by
  unfold PlaceLattice.Linked sliceGrid
  by_cases h : SliceIx.Adjacent a b
  · simp [h]
  · simp [h]

/-- The slice grid satisfies the right-angle predicate at every place. -/
theorem sliceGrid_obeysLaw (N : ℕ) : (sliceGrid N).ObeysLaw := by
  rw [PlaceLattice.obeysLaw_iff]
  intro a
  have hN : (0 : ℝ) < N := by exact_mod_cast a.pos_N
  have hi : (a.1.1.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ a.1.1.isLt
  show (a.1.1.val : ℝ) / N ≤ 1
  exact (div_le_one hN).mpr hi

/-- **The cone's surface is a diagonal of the slice grid**: a grid place is on the surface exactly
when `i + j = N`. -/
theorem sliceGrid_onSurface_iff {N : ℕ} (a : SliceIx N) :
    (sliceGrid N).OnSurface a ↔ a.1.1.val + a.1.2.val = N := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast a.pos_N.ne'
  show a.toPlace.departure = 0 ↔ _
  rw [SliceIx.toPlace_departure, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have : (a.1.1.val : ℝ) + a.1.2.val = N := by linarith
      exact_mod_cast this
    · exact absurd h hN
  · intro h
    left
    have : ((a.1.1.val + a.1.2.val : ℕ) : ℝ) = N := by rw [h]
    push_cast at this; linarith

/-- A grid place is at separation 1 from the axis exactly when `i = N`. -/
theorem sliceGrid_atSepOne_iff {N : ℕ} (a : SliceIx N) :
    (sliceGrid N).AtSepOne a ↔ a.1.1.val = N := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast a.pos_N.ne'
  show (a.1.1.val : ℝ) / N = 1 ↔ _
  rw [div_eq_one_iff_eq hN]
  exact_mod_cast Iff.rfl

/-- Along a row, every grid place reaches the grid place at separation 1. -/
theorem sliceGrid_reach_sepOne {N : ℕ} :
    ∀ (d i j : ℕ) (hi : i ≤ N) (hj : j < N) (h : N ≤ i + j), N - i = d →
      Relation.ReflTransGen (sliceGrid N).Linked (SliceIx.mk' i j hi hj h)
        (SliceIx.mk' N j le_rfl hj (Nat.le_add_right N j)) := by
  intro d
  induction d with
  | zero =>
    intro i j hi hj h hd
    have : i = N := by omega
    subst this
    exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro i j hi hj h hd
    have hi' : i + 1 ≤ N := by omega
    have hstep : (sliceGrid N).Linked (SliceIx.mk' i j hi hj h)
        (SliceIx.mk' (i + 1) j hi' hj (by omega)) := by
      rw [sliceGrid_linked_iff]
      left
      exact ⟨rfl, Or.inl rfl⟩
    exact (Relation.ReflTransGen.single hstep).trans (ih (i + 1) j hi' hj (by omega) (by omega))

/-- Down the column at separation 1, every grid place reaches the one at height 0. -/
theorem sliceGrid_reach_corner {N : ℕ} (hN : 0 < N) :
    ∀ (j : ℕ) (hj : j < N),
      Relation.ReflTransGen (sliceGrid N).Linked
        (SliceIx.mk' N j le_rfl hj (Nat.le_add_right N j))
        (SliceIx.mk' N 0 le_rfl hN (Nat.le_add_right N 0)) := by
  intro j
  induction j with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ j ih =>
    intro hj
    have hj' : j < N := by omega
    have hstep : (sliceGrid N).Linked (SliceIx.mk' N (j + 1) le_rfl hj (Nat.le_add_right N _))
        (SliceIx.mk' N j le_rfl hj' (Nat.le_add_right N j)) := by
      rw [sliceGrid_linked_iff]
      right
      exact ⟨rfl, Or.inr rfl⟩
    exact (Relation.ReflTransGen.single hstep).trans (ih hj')

/-- **The slice grid is connected.** -/
theorem sliceGrid_connected (N : ℕ) : (sliceGrid N).Connected := by
  intro a b
  have hN : 0 < N := a.pos_N
  refine connected_of_hub (sliceGrid N) (SliceIx.mk' N 0 le_rfl hN (Nat.le_add_right N 0))
    (fun c => ?_) a b
  rw [SliceIx.eq_mk' c]
  exact (sliceGrid_reach_sepOne _ _ _ _ _ _ rfl).trans (sliceGrid_reach_corner hN _ _)

/-! ## 5. A finite lattice is not carried into itself by a map that shrinks departure -/

/-- A tool only: a finite set of reals carried into itself by multiplication by a factor strictly
between 0 and 1 contains no number other than 0. -/
theorem finite_closed_under_scaling {S : Set ℝ} (hS : S.Finite) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hclosed : ∀ x ∈ S, a * x ∈ S) {x : ℝ} (hx : x ∈ S) : x = 0 := by
  by_contra hne
  have hmem : ∀ n : ℕ, a ^ n * x ∈ S := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have := hclosed _ ih
      rwa [← mul_assoc, ← pow_succ'] at this
  have hinj : Function.Injective fun n : ℕ => a ^ n * x := by
    intro m n hmn
    have h1 : a ^ m = a ^ n := mul_right_cancel₀ hne hmn
    exact pow_right_injective₀ ha0 ha1.ne h1
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hS

/-- **A finite set of places carried into itself by a map that multiplies departure by a factor
strictly between 0 and 1 lies wholly on the cone's surface.** -/
theorem no_finite_lattice_closed {S : Set Place} (hS : S.Finite) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (f : Place → Place) (hf : ∀ P, (f P).departure = a * P.departure)
    (hclosed : ∀ P ∈ S, f P ∈ S) {P : Place} (hP : P ∈ S) : P.departure = 0 := by
  refine finite_closed_under_scaling (hS.image Place.departure) ha0 ha1 ?_ ⟨P, hP, rfl⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact ⟨f Q, hclosed Q hQ, hf Q⟩

/-- The same for the places of a finite lattice. -/
theorem PlaceLattice.onSurface_of_closed {ι : Type*} [Finite ι] (L : PlaceLattice ι) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (f : Place → Place)
    (hf : ∀ P, (f P).departure = a * P.departure)
    (hclosed : ∀ i, ∃ j, f (L.place i) = L.place j) (i : ι) : L.OnSurface i := by
  refine no_finite_lattice_closed (Set.finite_range L.place) ha0 ha1 f hf ?_ ⟨i, rfl⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨j, hj⟩ := hclosed k
  exact ⟨j, hj.symm⟩

/-! ## 6. The old step map (history)

This section is the only place in the module that names a declaration of a moving-cell module
(`SlideLaw.slideBy`). It says something about that map, and uses it for nothing else. "Slide" is
the agent's word, not Will's (`dec-20261110-slide-is-made-up-convention`). -/

/-- **No finite lattice with a place off the surface is carried into itself by the old step map at
a rate strictly between 0 and 1.** So a lattice version of the old moving-cell results is a new
law, not a translation. At rate exactly 1 the statement fails. -/
theorem slide_closed_on_surface {ι : Type*} [Finite ι] (L : PlaceLattice ι) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hclosed : ∀ i, ∃ j, SlideLaw.slideBy r (L.place i) = L.place j) (i : ι) : L.OnSurface i := by
  refine L.onSurface_of_closed (a := 1 - r) (by linarith) (by linarith) (SlideLaw.slideBy r)
    (fun P => ?_) hclosed i
  have h := shapeField_slideBy (r := r) ⟨hr0.le, hr1.le⟩ P
  rw [onPlaces_shapeField] at h
  exact h

end

end ObeliskV1.LinkedPlaces
