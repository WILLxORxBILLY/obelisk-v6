import Obelisk.Research

/-!
# Wave 4 attack on finalist C07 (F5.lean). PROPOSED research only; NOTHING here is Obelisk theory.

Two checks, self-contained (F5 is not built as a library, so its definitions are restated):

1. `accum_gap_mono`: in an accumulating dynamics (no decay, no removal: every place persists),
   the gap never decreases for an ARBITRARY response (no monotonicity, no closure property used
   beyond monotonicity of the rule). So in the test systems HY-C07a names ("decay set exactly to
   zero", "construction without removal", "irreversible attachment") the ratchet holds from step 0
   for a trivial reason, and the monotone-response premise does no work.

2. `own_screened_breaks_ratchet`: a cluster screened in the dossier's D6 sense (its next places
   depend on everything ELSE only through the state space, but may depend on its own places)
   with a response monotone in both arguments: step 0 keeps its earlier place enclosed, and step 1
   erases. So the ratchet (`encl_after_ratchet` in F5) needs total screening (own places also seen
   only through the state space), which is stronger than the plain-language D6.
-/

namespace Obelisk.Deep.W4C07

open MeasureTheory Obelisk Set

noncomputable section

/-- Restated from F5: the state space drawn around `X` and the cone. -/
def drawn (D : ClosureOperator (Set Point)) (X : Set Point) : Set Point := D (X ∪ cone)

def gapOf (D : ClosureOperator (Set Point)) (X : Set Point) : ℝ :=
  (volume (drawn D X)).toReal - Real.pi / 3

/-! ## 1. Accumulating dynamics: the ratchet is automatic -/

/-- No decay, no removal: places persist and the response (ANY function) adds places. -/
def accum (D : ClosureOperator (Set Point)) (R : Set Point → Set Point) (X₀ : Set Point) :
    ℕ → Set Point
  | 0 => X₀
  | k + 1 => accum D R X₀ k ∪ R (drawn D (accum D R X₀ k))

theorem accum_mono (D : ClosureOperator (Set Point)) (R : Set Point → Set Point)
    (X₀ : Set Point) : Monotone (accum D R X₀) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

theorem accum_gap_mono (D : ClosureOperator (Set Point)) (R : Set Point → Set Point)
    (X₀ : Set Point) (hfin : ∀ k, volume (drawn D (accum D R X₀ k)) ≠ ⊤) :
    Monotone (fun k => gapOf D (accum D R X₀ k)) := by
  intro a b hab
  have h1 : drawn D (accum D R X₀ a) ⊆ drawn D (accum D R X₀ b) :=
    D.monotone (Set.union_subset_union_left _ (accum_mono D R X₀ hab))
  have := ENNReal.toReal_mono (hfin b) (measure_mono h1)
  show (volume (drawn D (accum D R X₀ a))).toReal - Real.pi / 3 ≤
    (volume (drawn D (accum D R X₀ b))).toReal - Real.pi / 3
  linarith

/-! ## 2. Own-place screening does not carry the ratchet (convex hull) -/

def q0 : Point := (EuclideanSpace.single 0 2, 0)
def q1 : Point := (EuclideanSpace.single 0 4, 0)
def q2 : Point := (EuclideanSpace.single 1 4, 0)
def c1 : Point := (EuclideanSpace.single 0 1, 0)

theorem c1_mem_cone : c1 ∈ cone := by
  refine ⟨le_refl _, by norm_num [c1], ?_⟩
  simp [c1]

theorem coord_le_of_cone (i : Fin 2) {q : Point} (hq : q ∈ cone) : q.1 i ≤ 1 := by
  obtain ⟨h0, -, hx⟩ := hq
  have := PiLp.norm_apply_le q.1 i
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self (q.1 i)]

theorem convex_coord_le (i : Fin 2) (c : ℝ) : Convex ℝ {q : Point | q.1 i ≤ c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- The cluster's next places: an image map of its own places (monotone in `own`), ignoring the
state space (trivially monotone in it, and trivially screened from everything else). -/
def g (p : Point) : Point := if p = q0 then q1 else if p = q1 then q2 else p

def nextOwn (own : Set Point) (_S : Set Point) : Set Point := g '' own

theorem nextOwn_mono_own : Monotone (fun own => nextOwn own (∅ : Set Point)) :=
  fun _ _ h => Set.image_mono h

theorem q0_ne_q1 : q0 ≠ q1 := by
  intro h
  have := congrArg (fun q : Point => q.1 0) h
  simp [q0, q1] at this

/-- Step 0 keeps its earlier place enclosed; step 1 does not (erasure after an enclosing step). -/
theorem own_screened_breaks_ratchet :
    nextOwn {q0} ∅ = {q1} ∧ nextOwn {q1} ∅ = {q2} ∧
      ({q0} : Set Point) ⊆ convexHull ℝ ({q1} ∪ cone) ∧
      ¬ ({q1} : Set Point) ⊆ convexHull ℝ ({q2} ∪ cone) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nextOwn, g]
  · simp [nextOwn, g, q0_ne_q1.symm]
  · rw [Set.singleton_subset_iff]
    apply segment_subset_convexHull (x := q1) (y := c1)
    · exact Or.inl rfl
    · exact Or.inr c1_mem_cone
    · refine ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i
      · fin_cases i <;> simp [q0, q1, c1] <;> norm_num
      · simp [q0, q1, c1]
  · intro h
    have hm := h (Set.mem_singleton q1)
    have hsub : convexHull ℝ ({q2} ∪ cone) ⊆ {q : Point | q.1 0 ≤ 1} := by
      apply convexHull_min _ (convex_coord_le 0 1)
      apply Set.union_subset
      · intro q hq
        rw [Set.mem_singleton_iff.1 hq]
        simp [q2]
      · intro q hq; exact coord_le_of_cone 0 hq
    have := hsub hm
    simp [q1] at this

end

end Obelisk.Deep.W4C07

#print axioms Obelisk.Deep.W4C07.accum_gap_mono
#print axioms Obelisk.Deep.W4C07.own_screened_breaks_ratchet
