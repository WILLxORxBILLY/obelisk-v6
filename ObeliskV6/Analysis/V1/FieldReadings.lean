import ObeliskV6.Analysis.V1.LatticeDynamics

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/FieldReadings.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# What places outside can and cannot learn of the inside from a field that falls off

Agent-written (Claude Code session `e13cf057`, 2026-11-11), **tracker #145**
(`records/runs/20261111-lattice-and-law/`). Outside the build root: build it with
`lake build ObeliskV1.FieldReadings`; axioms in `check/FieldReadingsAxioms.lean`. Nothing here is
adopted; nothing here is theory text.

## What is Will's (statements, not rulings)

* [the owner's words; kept in the source repository].
* The inclusion bar: every definition says ADDED candidate encoding, adopts nothing; its
  hypothesis or [the owner's words; kept in the source repository]; and its test.

## What is the agent's

The field is the earlier candidate `ConeField.kernelGen` with a kernel that depends only on the
separation between the place and the fact (`TwoPartState.sepKernel`); the fall-off profile
`1/(1+s²)` is one instance. [the owner's words; kept in the source repository] is Euclidean length in the ambient space (mathematics, not
a theory term). No field here is built from lines through A (W-091). The field is not activation.

## Results (plain words)

1. `reading_pos`: if every weight inside is non-negative and at least one is positive, every point
   reads a positive value, for any positive profile. An inside with no negative weights is never
   invisible anywhere.
2. `exists_hidden`: for any kernel, any `m` places and any more than `m` points inside, some
   weighting of those points, not all zero, reads zero at every one of the `m` places. With signed
   weights a finite set of places always has a blind spot; `m` places give at most `m` numbers.
   This is counting, not a property of fall-off. By result 1 the hidden weighting has weights of
   both signs whenever the profile is positive (`hidden_has_both_signs`).
3. `mirror_reads_same`: places that all lie in one upright plane through the axis (both sides of
   the axis included) read the same from an inside and from its mirror image across that plane,
   for every kernel that depends only on separation. `slice_cannot_tell_mirror`: so the slice
   grid cannot tell them apart, and every candidate law that reads the field at the places runs
   identically for both (`slice_same_collectRate`). `mirror_ne`: a fact off the plane sits at a
   different point in the mirror image. That is a difference label by label only: an inside that
   is symmetric across the plane is the same weighted set of points as its mirror image, and no
   theorem here shows that a non-symmetric inside reads differently at some place off the plane
   (the test `t3` B shows it numerically for one pair). So: for a lattice to tell an inside from
   its mirror image, its places must not all lie in one upright plane through the axis. This is
   necessary; whether it is enough is open. The blind spot concerns positions: with the positions
   known, one slice did recover the weights in the tests.

True by construction (not findings): `exists_hidden` (counting, any kernel); `mirror_reads_same`
and what follows from it (a symmetry of the kernel and of the places); `sliceGrid_pos_mem`.

Open, with the numerical evidence in the run folder (`RESULTS.md`): that the readings at as many
places as there are inside points determine the weights when the positions are known (rank equal
to the number of inside points in every trial), and that positions and weights together are pinned
down locally by places in several directions.
-/

namespace ObeliskV1.FieldReadings

open ObeliskV1 ObeliskV1.Interior ObeliskV1.ConeField ObeliskV1.TwoPartState ObeliskV1.LinkedPlaces
  ObeliskV1.LatticeDynamics

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ## 1. Non-negative weights are never invisible -/

/-- **An inside with no negative weights and one positive weight reads positive everywhere**, for
any profile that is positive. -/
theorem reading_pos {k : ℝ → ℝ} (hk : ∀ s, 0 ≤ s → 0 < k s) (I : Innards ι)
    (hw : ∀ i, 0 ≤ I.w i) (h1 : ∃ i, 0 < I.w i) (p : Point) :
    0 < kernelGen (sepKernel k) I p := by
  have hpos : ∀ i, 0 < sepKernel k p (I.q i) := fun i => hk _ (sep_nonneg _ _)
  show 0 < ∑ i, I.w i * sepKernel k p (I.q i)
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (hpos i).le) ?_
  obtain ⟨i, hi⟩ := h1
  exact ⟨i, Finset.mem_univ i, mul_pos hi (hpos i)⟩

/-! ## 2. Signed weights: finitely many places always have a blind spot -/

/-- **More inside points than places: some weighting, not all zero, reads zero at every place.**
For any kernel. This is counting. -/
theorem exists_hidden (K : Point → Point → ℝ) {m : ℕ} (P : Fin m → Point) (q : ι → Point)
    (hq : ∀ i, q i ∈ cone) (hcard : m < Fintype.card ι) :
    ∃ w : ι → ℝ, w ≠ 0 ∧ ∀ a, kernelGen K ⟨q, w, hq⟩ (P a) = 0 := by
  classical
  let f : (ι → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w a => ∑ i, w i * K (P a) (q i)
      map_add' := by
        intro w w'; funext a
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c w; funext a
        simp [Finset.mul_sum, mul_assoc] }
  have hlt : Module.finrank ℝ (Fin m → ℝ) < Module.finrank ℝ (ι → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hcard
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt
  obtain ⟨w, hw, hne⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨w, hne, fun a => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hw) a

/-- A weighting that reads zero somewhere, under a positive profile, has weights of both signs
(or is all zero). -/
theorem hidden_has_both_signs {k : ℝ → ℝ} (hk : ∀ s, 0 ≤ s → 0 < k s) (I : Innards ι)
    (hne : ∃ i, I.w i ≠ 0) {p : Point} (h0 : kernelGen (sepKernel k) I p = 0) :
    (∃ i, 0 < I.w i) ∧ ∃ i, I.w i < 0 := by
  constructor
  · by_contra hno
    have hle : ∀ i, I.w i ≤ 0 := fun i => not_lt.mp fun h => hno ⟨i, h⟩
    obtain ⟨i, hi⟩ := hne
    have hneg : 0 < kernelGen (sepKernel k) (I.reweight fun j => -I.w j) p :=
      reading_pos hk _ (fun j => neg_nonneg.mpr (hle j))
        ⟨i, neg_pos.mpr (lt_of_le_of_ne (hle i) hi)⟩ p
    have hflip : kernelGen (sepKernel k) (I.reweight fun j => -I.w j) p
        = -kernelGen (sepKernel k) I p := by
      show ∑ j, -I.w j * sepKernel k p (I.q j) = -∑ j, I.w j * sepKernel k p (I.q j)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hflip, h0] at hneg
    simp at hneg
  · by_contra hno
    have hge : ∀ i, 0 ≤ I.w i := fun i => not_lt.mp fun h => hno ⟨i, h⟩
    obtain ⟨i, hi⟩ := hne
    have := reading_pos hk I hge ⟨i, lt_of_le_of_ne (hge i) (Ne.symm hi)⟩ p
    rw [h0] at this
    exact lt_irrefl 0 this

/-! ## 3. One slice cannot tell an inside from its mirror image -/

/-- A tool only: the line of the slice in the horizontal plane (through the axis, in the grid's
direction). -/
def sliceLine : Submodule ℝ Plane := ℝ ∙ dirVec globalDir

/-- A tool only: the mirror image of a point across the upright plane of the slice. -/
def mirrorPt (p : Point) : Point := (sliceLine.reflection p.1, p.2)

theorem sepSq_mirror (p q : Point) : sepSq (mirrorPt p) (mirrorPt q) = sepSq p q := by
  unfold sepSq mirrorPt
  simp only
  rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem mirrorPt_mem_cone {q : Point} (hq : q ∈ cone) : mirrorPt q ∈ cone := by
  obtain ⟨h0, h1, h2⟩ := hq
  refine ⟨h0, h1, ?_⟩
  show ‖sliceLine.reflection q.1‖ ≤ 1 - q.2
  rw [LinearIsometryEquiv.norm_map]; exact h2

theorem mirrorPt_fixed {p : Point} (hp : p.1 ∈ sliceLine) : mirrorPt p = p := by
  unfold mirrorPt
  rw [Submodule.reflection_mem_subspace_eq_self hp]

/-- A tool only: the mirror image of an inside across the upright plane of the slice: every fact
at its mirror place, weights kept. -/
def mirrorInnards (I : Innards ι) : Innards ι :=
  ⟨fun i => mirrorPt (I.q i), I.w, fun i => mirrorPt_mem_cone (I.q_mem i)⟩

/-- **A point in the plane of the slice reads the same from an inside and from its mirror image**,
for every kernel that depends only on separation. -/
theorem mirror_reads_same (k : ℝ → ℝ) (I : Innards ι) {p : Point} (hp : p.1 ∈ sliceLine) :
    kernelGen (sepKernel k) (mirrorInnards I) p = kernelGen (sepKernel k) I p := by
  show ∑ i, I.w i * sepKernel k p (mirrorPt (I.q i)) = ∑ i, I.w i * sepKernel k p (I.q i)
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := sepSq_mirror p (I.q i)
  rw [mirrorPt_fixed hp] at h
  unfold sepKernel sep
  rw [h]

omit [Fintype ι] in
/-- A fact off the plane of the slice sits at a different point in the mirror image. A difference
label by label only: a symmetric inside is the same weighted set of points as its mirror image. -/
theorem mirror_ne (I : Innards ι) {i : ι} (h : (I.q i).1 ∉ sliceLine) :
    (mirrorInnards I).q i ≠ I.q i := by
  intro heq
  have h1 : sliceLine.reflection (I.q i).1 = (I.q i).1 := congrArg Prod.fst heq
  exact h ((Submodule.reflection_eq_self_iff _).mp h1)

/-- Every place of the slice grid is in the plane of the slice. -/
theorem sliceGrid_pos_mem (N : ℕ) (a : SliceIx N) : ((sliceGrid N).pos a).1 ∈ sliceLine :=
  Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **The slice grid cannot tell an inside from its mirror image.** -/
theorem slice_cannot_tell_mirror (N : ℕ) (k : ℝ → ℝ) (I : Innards ι) (a : SliceIx N) :
    kernelGen (sepKernel k) (mirrorInnards I) ((sliceGrid N).pos a)
      = kernelGen (sepKernel k) I ((sliceGrid N).pos a) :=
  mirror_reads_same k I (sliceGrid_pos_mem N a)

/-- So on the slice grid reading (a) has the same rates for an inside and for its mirror image:
the two give the same history of expression from every start. The same holds for any law that
reads the field at the places only. -/
theorem slice_same_collectRate (N : ℕ) (β : ℝ) (I : Innards ι) :
    collectRate (sliceGrid N) β (falloffGen (mirrorInnards I))
      = collectRate (sliceGrid N) β (falloffGen I) := by
  have h : fieldAt (sliceGrid N) (falloffGen (mirrorInnards I))
      = fieldAt (sliceGrid N) (falloffGen I) := by
    funext a
    exact slice_cannot_tell_mirror N invSq I a
  unfold collectRate
  rw [h]

end

end ObeliskV1.FieldReadings
