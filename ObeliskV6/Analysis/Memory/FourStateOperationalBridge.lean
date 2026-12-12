import Mathlib
import ObeliskV6.Analysis.Memory.FourStateOperationalBound

/-!
# Bounded operational four-state models: Krylov word closure and simplex-section replacement

Mathlib, over `ℝ`. Connects arbitrary bounded operational hidden-state models (matching finite
short-word response tables without assuming invertible preparation matrices or global intertwining)
to the globally intertwining realisation and invariant-polygon classes of `FourStatePolygon` and
`FourStateOperationalBound`.

**1. General Krylov word-length stabilization (`krylov_stabilizes`, `all_words_of_short_words`).**
In an `h`-dimensional hidden space `Fin h → ℝ` with preparations `p : σ → Fin h → ℝ` whose initial
span `R₀ = krylov T p 0` has dimension `r = finrank R₀`, the subspaces
`R_{k+1} = R_k ⊔ ⨆ a, T_a(R_k)` stabilize by `k = h − r` (`krylov_invariant`). Agreement with target
gates `G a` on words of length at most `h − r + 1` therefore forces intertwining `W T_a x = G_a W x`
on `R_{h−r}` (`krylov_intertwines`) and **all-word agreement** `W T_w p_s = G_w (W p_s)` for every
word `w`, with no invertibility hypothesis on the preparation matrix.

**2. Simplex sections in `ℝ⁴` (`simplexSection_eq_hull_four`).**
For any vector `α : Fin 4 → ℝ` (zero or nonzero), the section
`SimplexSection α = {x : Fin 4 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧ α ⬝ᵥ x = 0}` is the convex hull
of at most four points of `SimplexSection α`: the zero-coordinate vertices `eᵢ` (`α i = 0`) together
with the opposite-sign edge intersections `edgePt α j k` (`α j > 0 > α k`), whose count satisfies
`z + p · n ≤ 4` for every partition `z + p + n ≤ 4` (`part_four_bound`). Every submodule
`R ≤ (Fin 4 → ℝ)` with `3 ≤ finrank R` has the form `ker (α ⬝ᵥ ·)` (`submodule_eq_ker_dot`), so any
nonempty section `R ∩ Δ₃` equals `convexHull ℝ (Set.range q)` for four points `q : Fin 4 → Fin 4 → ℝ`
inside `R ∩ Δ₃`.

**3. Seven-word bounded operational replacement (`bounded_operational_replacement`,
`exists_bounded_operational_iff_polygon`, `diamond_operational_iff_polygon`).**
`BoundedOperational4 G P_vis M` says the four-state model `M` has normalised bounded readout
(`W 0 j = 1`, `|W 1 j| ≤ 1`, `|W 2 j| ≤ 1`), column-stochastic transitions `T a`, normalised
preparations `P` (possibly singular), and matches the target gates `G` on `P_vis` for the seven
words of length at most two (`56` response means). Whenever `P_vis.rank = 3` (in particular for
`diamondMat l` with `l ≠ 0`), `r ≥ 3`, so length `4 − 3 + 1 = 2` closes all words, `W(R₁ ∩ Δ₃)` is a
`G`-invariant polygon in `[−1, 1]²` with at most four vertices containing every preparation, and
`M` can be replaced by a bounded four-state globally intertwining model (`W' * T' a = G a * W'`)
with the exact same all-word observable record.
-/

namespace ObeliskV6.Analysis.Memory.FourStateOperationalBridge

open Matrix Finset
open ObeliskV6.Analysis.Memory.FourStatePolygon
open ObeliskV6.Analysis.Memory.FourStateOperationalBound

noncomputable section

/-! ## 1. General Krylov word-length stabilization -/

/-- Matrix product along a word over an arbitrary gate alphabet `α`. -/
def matWord {α : Type*} {n : ℕ} (T : α → Matrix (Fin n) (Fin n) ℝ) (w : List α) :
    Matrix (Fin n) (Fin n) ℝ :=
  (w.map T).prod

@[simp] theorem matWord_nil {α : Type*} {n : ℕ} (T : α → Matrix (Fin n) (Fin n) ℝ) :
    matWord T [] = 1 := rfl

@[simp] theorem matWord_cons {α : Type*} {n : ℕ} (T : α → Matrix (Fin n) (Fin n) ℝ)
    (a : α) (w : List α) : matWord T (a :: w) = T a * matWord T w := by
  simp [matWord]

theorem matWord_eq_word (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) (w : List (Fin 2)) :
    matWord T w = word T w := rfl

theorem matWord_eq_gword (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (w : List (Fin 2)) :
    matWord G w = gword G w := rfl

/-- The `k`-step Krylov preparation subspace `R_k = span { T_w p_s : |w| ≤ k }`. -/
def krylov {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) :
    ℕ → Submodule ℝ (Fin h → ℝ)
  | 0 => Submodule.span ℝ (Set.range p)
  | k + 1 => krylov T p k ⊔ ⨆ a, (krylov T p k).map (Matrix.mulVecLin (T a))

theorem krylov_mono {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) (k : ℕ) : krylov T p k ≤ krylov T p (k + 1) :=
  le_sup_left

theorem krylov_zero_le {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) : ∀ k, krylov T p 0 ≤ krylov T p k
  | 0 => le_rfl
  | k + 1 => (krylov_zero_le T p k).trans (krylov_mono T p k)

theorem krylov_le_of_le {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) {j k : ℕ} (hjk : j ≤ k) : krylov T p j ≤ krylov T p k := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (krylov_mono T p _)

theorem krylov_step_mem {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) (k : ℕ) (a : α) {x : Fin h → ℝ} (hx : x ∈ krylov T p k) :
    T a *ᵥ x ∈ krylov T p (k + 1) := by
  have hle : (krylov T p k).map (Matrix.mulVecLin (T a)) ≤ krylov T p (k + 1) :=
    (le_iSup (fun b => (krylov T p k).map (Matrix.mulVecLin (T b))) a).trans le_sup_right
  exact hle (Submodule.mem_map_of_mem hx)

theorem matWord_mem_krylov {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) : ∀ (w : List α) {k : ℕ}, w.length ≤ k → ∀ s, matWord T w *ᵥ p s ∈ krylov T p k
  | [], 0, _, s => by
      rw [matWord_nil, Matrix.one_mulVec]
      exact Submodule.subset_span (Set.mem_range_self s)
  | [], k + 1, _, s =>
      krylov_mono T p k (matWord_mem_krylov T p [] (Nat.zero_le _) s)
  | a :: w, 0, hw, _ => by simp at hw
  | a :: w, k + 1, hw, s => by
      rw [matWord_cons, ← Matrix.mulVec_mulVec]
      exact krylov_step_mem T p k a (matWord_mem_krylov T p w (Nat.le_of_succ_le_succ hw) s)

theorem krylov_le_span_words {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) :
    ∀ k, krylov T p k ≤ Submodule.span ℝ {x | ∃ (w : List α) (s : σ), w.length ≤ k ∧ matWord T w *ᵥ p s = x}
  | 0 => by
      refine Submodule.span_mono ?_
      rintro _ ⟨s, rfl⟩
      exact ⟨[], s, le_rfl, by simp⟩
  | k + 1 => by
      refine sup_le ?_ (iSup_le fun a => ?_)
      · refine (krylov_le_span_words T p k).trans (Submodule.span_mono ?_)
        rintro _ ⟨w, s, hw, rfl⟩
        exact ⟨w, s, hw.trans (Nat.le_succ k), rfl⟩
      · rw [Submodule.map_le_iff_le_comap]
        refine (krylov_le_span_words T p k).trans ?_
        rw [Submodule.span_le]
        rintro _ ⟨w, s, hw, rfl⟩
        show T a *ᵥ (matWord T w *ᵥ p s) ∈
          Submodule.span ℝ {x | ∃ (w : List α) (s : σ), w.length ≤ k + 1 ∧ matWord T w *ᵥ p s = x}
        refine Submodule.subset_span ⟨a :: w, s, Nat.succ_le_succ hw, ?_⟩
        rw [matWord_cons, ← Matrix.mulVec_mulVec]

theorem krylov_eq_of_eq_succ {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) {j : ℕ} (hj : krylov T p j = krylov T p (j + 1)) :
    ∀ m, krylov T p (j + m) = krylov T p j
  | 0 => rfl
  | m + 1 => by
      have ih := krylov_eq_of_eq_succ T p hj m
      calc krylov T p (j + (m + 1))
          = krylov T p (j + m) ⊔ ⨆ a, (krylov T p (j + m)).map (Matrix.mulVecLin (T a)) := rfl
        _ = krylov T p j ⊔ ⨆ a, (krylov T p j).map (Matrix.mulVecLin (T a)) := by rw [ih]
        _ = krylov T p (j + 1) := rfl
        _ = krylov T p j := hj.symm

/-- **Krylov subspace stabilization.** By step `h − finrank R₀`, the Krylov subspace stops growing
and is invariant under every transition matrix `T a`. -/
theorem krylov_stabilizes {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) :
    let r := Module.finrank ℝ (krylov T p 0)
    krylov T p (h - r) = krylov T p (h - r + 1) := by
  intro r
  by_contra hne
  have hstrict : ∀ j ≤ h - r, krylov T p j < krylov T p (j + 1) := by
    intro j hj
    refine lt_of_le_of_ne (krylov_mono T p j) fun heq => hne ?_
    have h1 := krylov_eq_of_eq_succ T p heq (h - r - j)
    have h2 := krylov_eq_of_eq_succ T p heq (h - r - j + 1)
    rw [show j + (h - r - j) = h - r by omega] at h1
    rw [show j + (h - r - j + 1) = h - r + 1 by omega] at h2
    exact h1.trans h2.symm
  have hgrow : ∀ k ≤ h - r + 1, r + k ≤ Module.finrank ℝ (krylov T p k) := by
    intro k hk
    induction k with
    | zero => simp [r]
    | succ k ih =>
        have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
        have ih' := ih (by omega)
        omega
  have htop : Module.finrank ℝ (krylov T p (h - r + 1)) ≤ h := by
    have := Submodule.finrank_le (krylov T p (h - r + 1))
    simpa using this
  have hbad := hgrow (h - r + 1) le_rfl
  omega

theorem krylov_invariant {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) (a : α) {x : Fin h → ℝ}
    (hx : x ∈ krylov T p (h - Module.finrank ℝ (krylov T p 0))) :
    T a *ᵥ x ∈ krylov T p (h - Module.finrank ℝ (krylov T p 0)) := by
  have hst := krylov_stabilizes T p
  dsimp only at hst
  rw [hst]
  exact krylov_step_mem T p _ a hx

theorem krylov_invariant_of_ge {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) {k : ℕ} (hk : h - Module.finrank ℝ (krylov T p 0) ≤ k) :
    krylov T p k = krylov T p (h - Module.finrank ℝ (krylov T p 0)) ∧
      ∀ a, ∀ x ∈ krylov T p k, T a *ᵥ x ∈ krylov T p k := by
  set m := h - Module.finrank ℝ (krylov T p 0)
  have hst : krylov T p m = krylov T p (m + 1) := krylov_stabilizes T p
  have heq : krylov T p k = krylov T p m := by
    have := krylov_eq_of_eq_succ T p hst (k - m)
    rwa [show m + (k - m) = k by omega] at this
  refine ⟨heq, fun a x hx => ?_⟩
  rw [heq] at hx ⊢
  exact krylov_invariant T p a hx

theorem matWord_mem_krylov_stable {α σ : Type*} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) (w : List α) (s : σ) :
    matWord T w *ᵥ p s ∈ krylov T p (h - Module.finrank ℝ (krylov T p 0)) := by
  induction w with
  | nil =>
      rw [matWord_nil, Matrix.one_mulVec]
      exact krylov_zero_le T p _ (Submodule.subset_span (Set.mem_range_self s))
  | cons a w ih =>
      rw [matWord_cons, ← Matrix.mulVec_mulVec]
      exact krylov_invariant T p a ih

/-- **Intertwining on `krylov T p k` from length-`≤ k + 1` word agreement.** -/
theorem krylov_intertwines {α σ : Type*} {d h : ℕ}
    (W : Matrix (Fin d) (Fin h) ℝ) (T : α → Matrix (Fin h) (Fin h) ℝ)
    (G : α → Matrix (Fin d) (Fin d) ℝ) (p : σ → Fin h → ℝ) (p_vis : σ → Fin d → ℝ) (k : ℕ)
    (hagree : ∀ w : List α, w.length ≤ k + 1 → ∀ s, W *ᵥ (matWord T w *ᵥ p s) = matWord G w *ᵥ p_vis s)
    (a : α) {x : Fin h → ℝ} (hx : x ∈ krylov T p k) :
    W *ᵥ (T a *ᵥ x) = G a *ᵥ (W *ᵥ x) := by
  let L : (Fin h → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    (Matrix.mulVecLin W).comp (Matrix.mulVecLin (T a)) -
      (Matrix.mulVecLin (G a)).comp (Matrix.mulVecLin W)
  suffices hker : x ∈ LinearMap.ker L by
    rw [LinearMap.mem_ker] at hker
    simpa [L, sub_eq_zero] using hker
  refine (krylov_le_span_words T p k).trans ?_ hx
  rw [Submodule.span_le]
  rintro _ ⟨w, s, hw, rfl⟩
  show L (matWord T w *ᵥ p s) = 0
  simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  have h1 := hagree (a :: w) (Nat.succ_le_succ hw) s
  have h0 := hagree w (hw.trans (Nat.le_succ k)) s
  rw [matWord_cons, ← Matrix.mulVec_mulVec] at h1
  rw [matWord_cons, ← Matrix.mulVec_mulVec, ← h0] at h1
  exact sub_eq_zero.mpr h1

/-- **General finite-word closure without invertible preparations.** Agreement through word length
`k + 1` (for any `k ≥ h − finrank R₀`) implies agreement on every finite word. -/
theorem all_words_of_short_words {α σ : Type*} {d h : ℕ}
    (W : Matrix (Fin d) (Fin h) ℝ) (T : α → Matrix (Fin h) (Fin h) ℝ)
    (G : α → Matrix (Fin d) (Fin d) ℝ) (p : σ → Fin h → ℝ) (p_vis : σ → Fin d → ℝ)
    {k : ℕ} (hk : h - Module.finrank ℝ (krylov T p 0) ≤ k)
    (hagree : ∀ w : List α, w.length ≤ k + 1 → ∀ s, W *ᵥ (matWord T w *ᵥ p s) = matWord G w *ᵥ p_vis s) :
    ∀ (w : List α) (s : σ), W *ᵥ (matWord T w *ᵥ p s) = matWord G w *ᵥ p_vis s := by
  have hint : ∀ a, ∀ x ∈ krylov T p (h - Module.finrank ℝ (krylov T p 0)),
      W *ᵥ (T a *ᵥ x) = G a *ᵥ (W *ᵥ x) := fun a x hx =>
    krylov_intertwines W T G p p_vis (h - Module.finrank ℝ (krylov T p 0))
      (fun w hw => hagree w (hw.trans (Nat.succ_le_succ hk))) a hx
  intro w s
  induction w with
  | nil => exact hagree [] (Nat.zero_le _) s
  | cons a w ih =>
      rw [matWord_cons, ← Matrix.mulVec_mulVec, hint a _ (matWord_mem_krylov_stable T p w s),
        ih, matWord_cons, ← Matrix.mulVec_mulVec]

/-- The initial hidden preparation span has dimension at least the visible preparation span. -/
theorem finrank_span_vis_le_krylov_zero {α σ : Type*} {d h : ℕ}
    (W : Matrix (Fin d) (Fin h) ℝ) (T : α → Matrix (Fin h) (Fin h) ℝ)
    (p : σ → Fin h → ℝ) (p_vis : σ → Fin d → ℝ) (hvis : ∀ s, W *ᵥ p s = p_vis s) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range p_vis)) ≤
      Module.finrank ℝ (krylov T p 0) := by
  have hmap : (krylov T p 0).map (Matrix.mulVecLin W) = Submodule.span ℝ (Set.range p_vis) := by
    simp only [krylov, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, (hvis s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨p s, ⟨s, rfl⟩, hvis s⟩
  rw [← hmap]
  have hrng : LinearMap.range ((Matrix.mulVecLin W).comp (krylov T p 0).subtype) =
      (krylov T p 0).map (Matrix.mulVecLin W) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hrng]
  exact LinearMap.finrank_range_le _

/-! ## 2. Simplex sections in `ℝ⁴` have at most four vertices -/

theorem part_four_bound {z p n : ℕ} (h : z + p + n ≤ 4) : z + p * n ≤ 4 := by
  have hp : p ≤ 4 := by omega
  have hn : n ≤ 4 := by omega
  interval_cases p <;> interval_cases n <;> omega

/-- The standard `3`-simplex `Δ₃ ⊆ ℝ⁴`. -/
def Simplex4 : Set (Fin 4 → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}

/-- The hyperplane section `Δ₃ ∩ {x | α ⬝ᵥ x = 0}` (when `α = 0`, all of `Δ₃`). -/
def SimplexSection (α : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1 ∧ α ⬝ᵥ x = 0}

/-- Opposite-sign edge intersection on `[eⱼ, eₖ]` meeting `α ⬝ᵥ x = 0`. -/
def edgePt (α : Fin 4 → ℝ) (j k : Fin 4) : Fin 4 → ℝ :=
  (-(α k) / (α j - α k)) • Pi.single j (1 : ℝ) + (α j / (α j - α k)) • Pi.single k (1 : ℝ)

/-- Index set of candidate vertices of `SimplexSection α`: zero indices `inl i` (`α i = 0`) and
opposite-sign pairs `inr (j, k)` (`α j > 0 > α k`). -/
def sectionIdx (α : Fin 4 → ℝ) : Finset (Fin 4 ⊕ (Fin 4 × Fin 4)) :=
  ((univ.filter fun i : Fin 4 => α i = 0).map Function.Embedding.inl) ∪
    (((univ.filter fun j : Fin 4 => 0 < α j) ×ˢ (univ.filter fun k : Fin 4 => α k < 0)).map
      Function.Embedding.inr)

/-- Candidate vertex map from `Fin 4 ⊕ (Fin 4 × Fin 4)` to `Fin 4 → ℝ`. -/
def sectionPt (α : Fin 4 → ℝ) : Fin 4 ⊕ (Fin 4 × Fin 4) → (Fin 4 → ℝ)
  | Sum.inl i => Pi.single i 1
  | Sum.inr jk => edgePt α jk.1 jk.2

theorem sectionIdx_card_le_four (α : Fin 4 → ℝ) : (sectionIdx α).card ≤ 4 := by
  set P0 := univ.filter fun i : Fin 4 => α i = 0
  set Pp := univ.filter fun j : Fin 4 => 0 < α j
  set Pn := univ.filter fun k : Fin 4 => α k < 0
  have hdisj0p : Disjoint P0 Pp := Finset.disjoint_filter.mpr fun _ h0 hp => by linarith
  have hdisj01n : Disjoint (P0 ∪ Pp) Pn := Finset.disjoint_iff_ne.mpr fun a ha b hb => by
    rintro rfl
    simp only [P0, Pp, Pn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases ha with h0 | hp <;> linarith
  have hsum : P0.card + Pp.card + Pn.card ≤ 4 := by
    have h1 : (P0 ∪ Pp ∪ Pn).card ≤ (univ : Finset (Fin 4)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj01n, Finset.card_union_of_disjoint hdisj0p,
      Finset.card_fin] at h1
    exact h1
  calc (sectionIdx α).card
      ≤ (P0.map Function.Embedding.inl).card +
          ((Pp ×ˢ Pn).map Function.Embedding.inr).card := Finset.card_union_le _ _
    _ = P0.card + Pp.card * Pn.card := by simp
    _ ≤ 4 := part_four_bound hsum

theorem sectionPt_mem (α : Fin 4 → ℝ) {u : Fin 4 ⊕ (Fin 4 × Fin 4)} (hu : u ∈ sectionIdx α) :
    sectionPt α u ∈ SimplexSection α := by
  simp only [sectionIdx, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_product] at hu
  rcases hu with ⟨i, hi, rfl⟩ | ⟨⟨j, k⟩, ⟨hj, hk⟩, rfl⟩
  · simp only [Function.Embedding.inl_apply, sectionPt]
    refine ⟨fun m => ?_, ?_, ?_⟩
    · by_cases h : m = i <;> simp [h]
    · simp
    · simp [dotProduct_single, hi]
  · simp only [Function.Embedding.inr_apply, sectionPt, edgePt] at hj hk ⊢
    have hsub : 0 < α j - α k := by linarith
    refine ⟨fun m => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : 0 ≤ -(α k) / (α j - α k) := div_nonneg (by linarith) hsub.le
      have h2 : 0 ≤ α j / (α j - α k) := div_nonneg hj.le hsub.le
      have e1 : (0 : ℝ) ≤ (Pi.single j (1 : ℝ) : Fin 4 → ℝ) m := by
        by_cases h : m = j <;> simp [h]
      have e2 : (0 : ℝ) ≤ (Pi.single k (1 : ℝ) : Fin 4 → ℝ) m := by
        by_cases h : m = k <;> simp [h]
      positivity
    · have hs1 : ∀ r : Fin 4, ∑ x : Fin 4, (Pi.single r (1 : ℝ) : Fin 4 → ℝ) x = 1 := fun r => by
        simp [Pi.single_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hs1, mul_one]
      field_simp [hsub.ne']
      ring
    · simp only [dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
      field_simp [hsub.ne']
      ring

theorem simplexSection_subset_hull_idx (α : Fin 4 → ℝ) :
    SimplexSection α ⊆ convexHull ℝ (sectionPt α '' (sectionIdx α : Set _)) := by
  rintro x ⟨hx0, hx1, hαx⟩
  set P0 := univ.filter fun i : Fin 4 => α i = 0
  set Pp := univ.filter fun j : Fin 4 => 0 < α j
  set Pn := univ.filter fun k : Fin 4 => α k < 0
  have hpart : ∀ m : Fin 4,
      (m ∈ P0 ∧ m ∉ Pp ∧ m ∉ Pn) ∨ (m ∉ P0 ∧ m ∈ Pp ∧ m ∉ Pn) ∨ (m ∉ P0 ∧ m ∉ Pp ∧ m ∈ Pn) := by
    intro m
    rcases lt_trichotomy (α m) 0 with hlt | heq | hgt
    · exact Or.inr (Or.inr ⟨by simp [P0, hlt.ne], by simp [Pp, hlt.le], by simp [Pn, hlt]⟩)
    · exact Or.inl ⟨by simp [P0, heq], by simp [Pp, heq], by simp [Pn, heq]⟩
    · exact Or.inr (Or.inl ⟨by simp [P0, hgt.ne'], by simp [Pp, hgt], by simp [Pn, hgt.le]⟩)
  have hdisj0p : Disjoint P0 Pp := Finset.disjoint_filter.mpr fun _ h0 hp => by linarith
  have hdisj01n : Disjoint (P0 ∪ Pp) Pn := Finset.disjoint_iff_ne.mpr fun a ha b hb => by
    rintro rfl
    simp only [P0, Pp, Pn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases ha with h0 | hp <;> linarith
  have huniv : P0 ∪ Pp ∪ Pn = univ := by
    ext m
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hpart m with ⟨h, -, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have split_sum : ∀ {E : Type} [AddCommMonoid E] (f : Fin 4 → E),
      ∑ m : Fin 4, f m = (∑ i ∈ P0, f i) + (∑ j ∈ Pp, f j) + (∑ k ∈ Pn, f k) := by
    intro E _ f
    rw [← huniv, Finset.sum_union hdisj01n, Finset.sum_union hdisj0p]
  set sp : ℝ := ∑ j ∈ Pp, α j * x j
  set sn : ℝ := ∑ k ∈ Pn, (-(α k)) * x k
  have hsp_nonneg : 0 ≤ sp := Finset.sum_nonneg fun j hj => by
    have hj' : 0 < α j := (Finset.mem_filter.mp hj).2
    exact mul_nonneg hj'.le (hx0 j)
  have hsp_eq_sn : sp = sn := by
    have hd : ∑ m : Fin 4, α m * x m = 0 := hαx
    rw [split_sum (fun m => α m * x m)] at hd
    have hz0 : ∑ i ∈ P0, α i * x i = 0 := Finset.sum_eq_zero fun i hi => by
      rw [(Finset.mem_filter.mp hi).2, zero_mul]
    have hzn : ∑ k ∈ Pn, α k * x k = -sn := by
      simp only [sn, neg_mul, Finset.sum_neg_distrib, neg_neg]
    linarith
  have hx_expand : x = ∑ m : Fin 4, x m • Pi.single m (1 : ℝ) := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  have hdisj_idx :
      Disjoint (P0.map Function.Embedding.inl)
        ((Pp ×ˢ Pn).map Function.Embedding.inr) := by
    rw [Finset.disjoint_iff_ne]
    rintro _ ha _ hb rfl
    simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at ha hb
    obtain ⟨_, _, h1⟩ := ha
    obtain ⟨_, _, h2⟩ := hb
    exact Sum.inl_ne_inr (h1.trans h2.symm)
  rcases eq_or_lt_of_le hsp_nonneg with hsp0 | hsp_pos
  · -- `sp = 0`: `x` is supported entirely on `P0`
    have hxp : ∀ j ∈ Pp, x j = 0 := by
      intro j hj
      have hterm0 : α j * x j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m hm =>
          mul_nonneg (Finset.mem_filter.mp hm).2.le (hx0 m)).mp hsp0.symm j hj
      exact (mul_eq_zero.mp hterm0).resolve_left (Finset.mem_filter.mp hj).2.ne'
    have hxn : ∀ k ∈ Pn, x k = 0 := by
      intro k hk
      have hsn0 : sn = 0 := by linarith
      have hterm0 : -(α k) * x k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m hm =>
          mul_nonneg (by linarith [(Finset.mem_filter.mp hm).2]) (hx0 m)).mp hsn0 k hk
      have hne : -(α k) ≠ 0 := by linarith [(Finset.mem_filter.mp hk).2]
      exact (mul_eq_zero.mp hterm0).resolve_left hne
    have hsum0 : ∑ i ∈ P0, x i = 1 := by
      have h1 := hx1
      rw [split_sum x, Finset.sum_eq_zero hxp, Finset.sum_eq_zero hxn] at h1
      linarith
    have hvec0 : ∑ i ∈ P0, x i • Pi.single i (1 : ℝ) = x := by
      have hsplit := split_sum (fun m => x m • Pi.single m (1 : ℝ))
      have hPp0 : ∑ j ∈ Pp, x j • Pi.single j (1 : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hxp j hj, zero_smul]
      have hPn0 : ∑ k ∈ Pn, x k • Pi.single k (1 : ℝ) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hxn k hk, zero_smul]
      rw [hPp0, hPn0, add_zero, add_zero] at hsplit
      exact hsplit.symm.trans hx_expand.symm
    have hmem0 : ∀ i ∈ P0, Pi.single i (1 : ℝ) ∈ sectionPt α '' (sectionIdx α : Set _) := by
      intro i hi
      refine ⟨Sum.inl i, ?_, rfl⟩
      change Sum.inl i ∈ sectionIdx α
      simp only [sectionIdx, Finset.mem_union, Finset.mem_map]
      exact Or.inl ⟨i, hi, rfl⟩
    have hcm := Finset.centerMass_mem_convexHull P0
      (w := fun i => x i) (z := fun i => Pi.single i (1 : ℝ))
      (fun i _ => hx0 i) (by rw [hsum0]; exact one_pos) hmem0
    rwa [Finset.centerMass, hsum0, inv_one, one_smul, hvec0] at hcm
  · -- `sp > 0`: combine `P0` and `Pp ×ˢ Pn`
    let w : Fin 4 ⊕ (Fin 4 × Fin 4) → ℝ
      | Sum.inl i => x i
      | Sum.inr jk => (α jk.1 - α jk.2) * x jk.1 * x jk.2 / sp
    have hw_nonneg : ∀ u ∈ sectionIdx α, 0 ≤ w u := by
      intro u hu
      simp only [sectionIdx, Finset.mem_union, Finset.mem_map, Finset.mem_product] at hu
      rcases hu with ⟨i, _, rfl⟩ | ⟨⟨j, k⟩, ⟨hj, hk⟩, rfl⟩
      · exact hx0 i
      · have hj' : 0 < α j := (Finset.mem_filter.mp hj).2
        have hk' : α k < 0 := (Finset.mem_filter.mp hk).2
        have hsub : 0 ≤ α j - α k := by linarith
        exact div_nonneg (mul_nonneg (mul_nonneg hsub (hx0 j)) (hx0 k)) hsp_pos.le
    have hw_sum : ∑ u ∈ sectionIdx α, w u = 1 := by
      change ∑ u ∈ (P0.map Function.Embedding.inl) ∪ ((Pp ×ˢ Pn).map Function.Embedding.inr),
        w u = 1
      rw [Finset.sum_union hdisj_idx, Finset.sum_map, Finset.sum_map]
      simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply, w]
      rw [Finset.sum_product]
      have hprod :
          ∑ j ∈ Pp, ∑ k ∈ Pn, (α j - α k) * x j * x k / sp =
            (∑ j ∈ Pp, x j) + (∑ k ∈ Pn, x k) := by
        have h1 : ∀ j k, (α j - α k) * x j * x k / sp =
            (α j * x j) * x k / sp + x j * (-(α k) * x k) / sp := fun j k => by ring
        simp_rw [h1, Finset.sum_add_distrib]
        have ha : ∑ j ∈ Pp, ∑ k ∈ Pn, α j * x j * x k / sp = ∑ k ∈ Pn, x k := by
          calc ∑ j ∈ Pp, ∑ k ∈ Pn, α j * x j * x k / sp
              = (∑ j ∈ Pp, α j * x j) * (∑ k ∈ Pn, x k) / sp := by
                  rw [Finset.sum_mul]
                  simp_rw [Finset.mul_sum, Finset.sum_div]
            _ = sp * (∑ k ∈ Pn, x k) / sp := rfl
            _ = ∑ k ∈ Pn, x k := mul_div_cancel_left₀ _ hsp_pos.ne'
        have hb : ∑ j ∈ Pp, ∑ k ∈ Pn, x j * (-(α k) * x k) / sp = ∑ j ∈ Pp, x j := by
          calc ∑ j ∈ Pp, ∑ k ∈ Pn, x j * (-(α k) * x k) / sp
              = (∑ j ∈ Pp, x j) * (∑ k ∈ Pn, -(α k) * x k) / sp := by
                  rw [Finset.sum_mul]
                  simp_rw [Finset.mul_sum, Finset.sum_div]
            _ = (∑ j ∈ Pp, x j) * sn / sp := rfl
            _ = (∑ j ∈ Pp, x j) * sp / sp := by rw [← hsp_eq_sn]
            _ = ∑ j ∈ Pp, x j := mul_div_cancel_right₀ _ hsp_pos.ne'
        rw [ha, hb, add_comm]
      rw [hprod]
      have h1 := hx1
      rw [split_sum x] at h1
      linarith
    have hw_vec : ∑ u ∈ sectionIdx α, w u • sectionPt α u = x := by
      change ∑ u ∈ (P0.map Function.Embedding.inl) ∪ ((Pp ×ˢ Pn).map Function.Embedding.inr),
        w u • sectionPt α u = x
      rw [Finset.sum_union hdisj_idx, Finset.sum_map, Finset.sum_map]
      simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply, w, sectionPt]
      rw [Finset.sum_product]
      have hcancel : ∀ j ∈ Pp, ∀ k ∈ Pn,
          ((α j - α k) * x j * x k / sp) • edgePt α j k =
            ((-(α k) * x k / sp) * x j) • Pi.single j (1 : ℝ) +
              ((α j * x j / sp) * x k) • Pi.single k (1 : ℝ) := by
        intro j hj k hk
        have hj' : 0 < α j := (Finset.mem_filter.mp hj).2
        have hk' : α k < 0 := (Finset.mem_filter.mp hk).2
        have hsub : α j - α k ≠ 0 := by linarith
        simp only [edgePt, smul_add, smul_smul]
        congr 1
        · congr 1; field_simp [hsub, hsp_pos.ne']
        · congr 1; field_simp [hsub, hsp_pos.ne']
      have hsum_pn :
          ∑ j ∈ Pp, ∑ k ∈ Pn, ((α j - α k) * x j * x k / sp) • edgePt α j k =
            (∑ j ∈ Pp, x j • Pi.single j (1 : ℝ)) + (∑ k ∈ Pn, x k • Pi.single k (1 : ℝ)) := by
        calc ∑ j ∈ Pp, ∑ k ∈ Pn, ((α j - α k) * x j * x k / sp) • edgePt α j k
            = ∑ j ∈ Pp, ∑ k ∈ Pn,
                (((-(α k) * x k / sp) * x j) • Pi.single j (1 : ℝ) +
                  ((α j * x j / sp) * x k) • Pi.single k (1 : ℝ)) :=
              Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => hcancel j hj k hk
          _ = (∑ j ∈ Pp, ∑ k ∈ Pn, ((-(α k) * x k / sp) * x j) • Pi.single j (1 : ℝ)) +
              (∑ j ∈ Pp, ∑ k ∈ Pn, ((α j * x j / sp) * x k) • Pi.single k (1 : ℝ)) := by
              simp_rw [Finset.sum_add_distrib]
          _ = (∑ j ∈ Pp, x j • Pi.single j (1 : ℝ)) + (∑ k ∈ Pn, x k • Pi.single k (1 : ℝ)) := by
              congr 1
              · refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_smul, ← Finset.sum_mul, ← Finset.sum_div]
                change (sn / sp * x j) • Pi.single j (1 : ℝ) = _
                rw [← hsp_eq_sn, div_self hsp_pos.ne', one_mul]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← Finset.sum_smul, ← Finset.sum_mul, ← Finset.sum_div]
                change (sp / sp * x k) • Pi.single k (1 : ℝ) = _
                rw [div_self hsp_pos.ne', one_mul]
      have hsplit := split_sum (fun m => x m • Pi.single m (1 : ℝ))
      rw [hsum_pn, ← add_assoc, ← hsplit, ← hx_expand]
    have hcm := Finset.centerMass_mem_convexHull (sectionIdx α) (w := w) (z := sectionPt α)
      hw_nonneg (by rw [hw_sum]; exact one_pos) (fun u hu => Set.mem_image_of_mem _ hu)
    rwa [Finset.centerMass, hw_sum, inv_one, one_smul, hw_vec] at hcm

/-- Every nonempty `SimplexSection α` equals the convex hull of four points `q : Fin 4 → Fin 4 → ℝ`
lying inside `SimplexSection α`. -/
theorem simplexSection_eq_hull_four (α : Fin 4 → ℝ) (hne : (SimplexSection α).Nonempty) :
    ∃ q : Fin 4 → (Fin 4 → ℝ),
      (∀ m, q m ∈ SimplexSection α) ∧ convexHull ℝ (Set.range q) = SimplexSection α := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_hull := simplexSection_subset_hull_idx α hx₀
  have hidx_ne : (sectionIdx α).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hx₀_hull
  have hcard : (sectionIdx α).card ≤ 4 := sectionIdx_card_le_four α
  obtain ⟨u₀, hu₀⟩ := hidx_ne
  let e := (sectionIdx α).equivFin
  let f : Fin 4 → Fin 4 ⊕ (Fin 4 × Fin 4) := fun m =>
    if hm : m.1 < (sectionIdx α).card then (e.symm ⟨m.1, hm⟩).1 else u₀
  have hf_mem : ∀ m, f m ∈ sectionIdx α := by
    intro m
    dsimp only [f]
    split_ifs with hm
    · exact (e.symm ⟨m.1, hm⟩).2
    · exact hu₀
  have hf_surj : ∀ u ∈ sectionIdx α, ∃ m : Fin 4, f m = u := by
    intro u hu
    let k := e ⟨u, hu⟩
    refine ⟨⟨k.1, lt_of_lt_of_le k.2 hcard⟩, ?_⟩
    simp only [f, k.2, dite_true, Fin.eta]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)
  refine ⟨fun m => sectionPt α (f m), fun m => sectionPt_mem α (hf_mem m), ?_⟩
  have hrange : Set.range (fun m => sectionPt α (f m)) = sectionPt α '' (sectionIdx α : Set _) := by
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨f m, hf_mem m, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, rfl⟩ := hf_surj u hu
      exact ⟨m, rfl⟩
  rw [hrange]
  apply Set.Subset.antisymm _ (simplexSection_subset_hull_idx α)
  refine convexHull_min (by rintro _ ⟨u, hu, rfl⟩; exact sectionPt_mem α hu) ?_
  rintro x ⟨hx0, hx1, hαx⟩ y ⟨hy0, hy1, hαy⟩ a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx0 j)) (mul_nonneg hb (hy0 j)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx1, hy1, mul_one, hab]
  · simp only [dotProduct_add, dotProduct_smul, hαx, hαy, smul_zero, add_zero]

/-- Every submodule `R ≤ (Fin 4 → ℝ)` of `finrank ≥ 3` is `ker (α ⬝ᵥ ·)` for some `α : Fin 4 → ℝ`. -/
theorem submodule_eq_ker_dot (R : Submodule ℝ (Fin 4 → ℝ)) (hR : 3 ≤ Module.finrank ℝ R) :
    ∃ α : Fin 4 → ℝ, ∀ x, x ∈ R ↔ α ⬝ᵥ x = 0 := by
  have hle : Module.finrank ℝ R ≤ 4 := by
    have := Submodule.finrank_le R
    simpa using this
  rcases (show Module.finrank ℝ R = 3 ∨ Module.finrank ℝ R = 4 by omega) with h3 | h4
  · have hq : Module.finrank ℝ ((Fin 4 → ℝ) ⧸ R) = 1 := by
      have hsum := Submodule.finrank_quotient_add_finrank R
      simp only [Module.finrank_fin_fun] at hsum
      omega
    let e : ((Fin 4 → ℝ) ⧸ R) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by simp [hq])
    let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := e.toLinearMap.comp R.mkQ
    refine ⟨fun j => φ (Pi.single j 1), fun x => ?_⟩
    have hx : x = ∑ j : Fin 4, x j • Pi.single j (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hφx : φ x = (fun j => φ (Pi.single j 1)) ⬝ᵥ x := by
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, dotProduct, mul_comm]
    rw [← hφx]
    change x ∈ R ↔ e (R.mkQ x) = 0
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · have htop : R = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using h4)
    exact ⟨0, fun x => by simp [htop]⟩

/-! ## 3. Bounded operational four-state models and the seven-word replacement theorem -/

/-- Normalised readout matrix with response means bounded in `[−1, 1]²`. -/
def BoundedReadout {n : ℕ} (W : Matrix (Fin 3) (Fin n) ℝ) : Prop :=
  ∀ j, W 0 j = 1 ∧ |W 1 j| ≤ 1 ∧ |W 2 j| ≤ 1

/-- Column-stochastic rectangular matrix (nonnegative entries, column sums equal to `1`). -/
def ColStoch {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ j, ∑ i, M i j = 1

theorem colStoch_mulVec {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : ColStoch T)
    {x : Fin n → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∑ j, x j = 1) :
    (∀ i, 0 ≤ (T *ᵥ x) i) ∧ ∑ i, (T *ᵥ x) i = 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine ⟨fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hT.1 i j) (hx0 j), ?_⟩
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hT.2, one_mul, hx1]

/-- **Bounded four-state operational model matching the seven short words (`|w| ≤ 2`).**
No invertibility of `M.P` and no global intertwining `W T_a = G_a W` are assumed. -/
def BoundedOperational4 (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
    (P_vis : Matrix (Fin 3) (Fin 4) ℝ) (M : Model) : Prop :=
  BoundedReadout M.W ∧ (∀ a, ColStoch (M.T a)) ∧ ColStoch M.P ∧
    ∀ w : List (Fin 2), w.length ≤ 2 → M.record w = gword G w * P_vis

/-- Bounded `n`-state globally intertwining stochastic realisation of `G` holding `p`. -/
def BoundedRealizesN (n : ℕ) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type*}
    (p : ι → Fin 3 → ℝ) : Prop :=
  ∃ (W : Matrix (Fin 3) (Fin n) ℝ) (T : Fin 2 → Matrix (Fin n) (Fin n) ℝ),
    BoundedReadout W ∧ (∀ a, ColStoch (T a)) ∧ (∀ a, W * T a = G a * W) ∧
      ∀ i, ∃ μ : Fin n → ℝ, (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j = 1 ∧ W *ᵥ μ = p i

theorem boundedRealizesN_to_realizesN {n : ℕ} {G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ}
    {ι : Type*} {p : ι → Fin 3 → ℝ} (h : BoundedRealizesN n G p) : RealizesN n G p := by
  obtain ⟨W, T, hW, hT, hWT, hp⟩ := h
  exact ⟨W, T, fun j => (hW j).1, fun a => (hT a).1, fun a => (hT a).2, hWT, hp⟩

/-- Bounded invariant response polygon in `{1} × [−1, 1]²` with at most `n` vertices. -/
def BoundedPolygonN (n : ℕ) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type*}
    (p : ι → Fin 3 → ℝ) : Prop :=
  ∃ v : Fin n → Fin 3 → ℝ,
    (∀ j, v j 0 = 1 ∧ |v j 1| ≤ 1 ∧ |v j 2| ≤ 1) ∧
    (∀ a, ∀ x ∈ convexHull ℝ (Set.range v), G a *ᵥ x ∈ convexHull ℝ (Set.range v)) ∧
    ∀ i, p i ∈ convexHull ℝ (Set.range v)

/-- **Bounded `n`-state globally intertwining realisation is a bounded invariant `≤ n`-gon.** -/
theorem boundedRealizesN_iff_boundedPolygonN (n : ℕ) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
    {ι : Type*} (p : ι → Fin 3 → ℝ) :
    BoundedRealizesN n G p ↔ BoundedPolygonN n G p := by
  constructor
  · rintro ⟨W, T, hW, hT, hWT, hp⟩
    refine ⟨fun j r => W r j, fun j => hW j, ?_, ?_⟩
    · intro a x hx
      obtain ⟨μ, hμ0, hμ1, rfl⟩ := (mem_hull_iff _ x).mp hx
      refine (mem_hull_iff _ _).mpr ⟨fun i => ∑ j, T a i j * μ j,
        fun i => Finset.sum_nonneg fun j _ => mul_nonneg ((hT a).1 i j) (hμ0 j), ?_, ?_⟩
      · rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, (hT a).2, one_mul, hμ1]
      · funext r
        have hc : ∀ j, ∑ i, W r i * T a i j = ∑ c, G a r c * W c j := fun j => by
          have := congrFun (congrFun (hWT a) r) j
          simpa [Matrix.mul_apply] using this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        calc ∑ i, (∑ j, T a i j * μ j) * W r i = ∑ j, μ j * ∑ i, W r i * T a i j := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ j, μ j * ∑ c, G a r c * W c j := by simp_rw [hc]
          _ = ∑ c, G a r c * ∑ j, μ j * W c j := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    · intro i
      obtain ⟨μ, hμ0, hμ1, hμ⟩ := hp i
      refine (mem_hull_iff _ _).mpr ⟨μ, hμ0, hμ1, ?_⟩
      rw [← hμ]; funext r
      simp [Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
  · rintro ⟨v, hv, hinv, hp⟩
    have hvert : ∀ a j, ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
        ∑ i, t i • v i = G a *ᵥ v j := fun a j =>
      (mem_hull_iff _ _).mp (hinv a _ (subset_convexHull ℝ _ (Set.mem_range_self j)))
    choose t ht0 ht1 htv using hvert
    refine ⟨Matrix.of fun r j => v j r, fun a => Matrix.of fun i j => t a j i,
      fun j => hv j, fun a => ⟨fun i j => ht0 a j i, fun j => ht1 a j⟩, fun a => ?_, fun i => ?_⟩
    · ext r j
      have := congrFun (htv a j) r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm (v i r) (t a j i)
    · obtain ⟨μ, hμ0, hμ1, hμ⟩ := (mem_hull_iff _ _).mp (hp i)
      refine ⟨μ, hμ0, hμ1, ?_⟩
      rw [← hμ]; funext r
      simp [Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]

private theorem record_col_eq (M : Model) (w : List (Fin 2)) (s : Fin 4) :
    (fun r => M.record w r s) = M.W *ᵥ (matWord M.T w *ᵥ fun j => M.P j s) := by
  have hassoc : M.record w = M.W * (word M.T w * M.P) := by
    rw [Model.record, Matrix.mul_assoc]
  funext r
  rw [hassoc]
  simp only [matWord_eq_word, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private theorem gword_col_eq (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
    (P_vis : Matrix (Fin 3) (Fin 4) ℝ) (w : List (Fin 2)) (s : Fin 4) :
    (fun r => (gword G w * P_vis) r s) = matWord G w *ᵥ fun r => P_vis r s := by
  funext r
  simp only [matWord_eq_gword, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **All-word operational closure without invertible preparations.** Any four-state model
matching `G` on `P_vis` (`rank P_vis = 3`) for words of length `≤ 2` matches on every word. -/
theorem bounded_operational_all_words (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
    (P_vis : Matrix (Fin 3) (Fin 4) ℝ) (hrank : P_vis.rank = 3) (M : Model)
    (hshort : ∀ w : List (Fin 2), w.length ≤ 2 → M.record w = gword G w * P_vis) :
    ∀ w : List (Fin 2), M.record w = gword G w * P_vis := by
  let p : Fin 4 → Fin 4 → ℝ := fun s j => M.P j s
  let p_vis : Fin 4 → Fin 3 → ℝ := fun s r => P_vis r s
  have hvis : ∀ s, M.W *ᵥ p s = p_vis s := by
    intro s
    have h0 : M.W * M.P = P_vis := by
      have := hshort [] (by simp)
      simpa [Model.record, gword] using this
    funext r
    have h1 := congrFun (congrFun h0 r) s
    simpa [p, p_vis, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h1
  have hspan_rank : Module.finrank ℝ (Submodule.span ℝ (Set.range p_vis)) = 3 := by
    have hr := Matrix.rank_eq_finrank_span_cols P_vis
    rw [hrank] at hr
    exact hr.symm
  have hr0 : 3 ≤ Module.finrank ℝ (krylov M.T p 0) := by
    rw [← hspan_rank]
    exact finrank_span_vis_le_krylov_zero M.W M.T p p_vis hvis
  have hk : 4 - Module.finrank ℝ (krylov M.T p 0) ≤ 1 := by omega
  have hall := all_words_of_short_words M.W M.T G p p_vis hk fun w hw s => by
    rw [← record_col_eq, ← gword_col_eq, hshort w hw]
  intro w
  ext r s
  have := congrFun (hall w s) r
  rwa [← record_col_eq, ← gword_col_eq] at this

/-- **The seven-word bounded operational replacement theorem.**
Every bounded four-state operational model `M` matching `G` on `P_vis` (`rank P_vis = 3`) for the
seven words of length at most two yields a bounded invariant `≤ 4`-gon, and can be replaced by a
bounded four-state globally intertwining model `M'` (`M'.W * M'.T a = G a * M'.W`) reproducing the
same record on every finite word. Singular preparation matrices `M.P` are included. -/
theorem bounded_operational_to_polygon (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
    (P_vis : Matrix (Fin 3) (Fin 4) ℝ) (hrank : P_vis.rank = 3) (M : Model)
    (hM : BoundedOperational4 G P_vis M) :
    BoundedPolygonN 4 G (fun s r => P_vis r s) := by
  obtain ⟨hW, hT, hP, hshort⟩ := hM
  let p : Fin 4 → Fin 4 → ℝ := fun s j => M.P j s
  let p_vis : Fin 4 → Fin 3 → ℝ := fun s r => P_vis r s
  have hvis : ∀ s, M.W *ᵥ p s = p_vis s := by
    intro s
    have h0 : M.W * M.P = P_vis := by
      have := hshort [] (by simp)
      simpa [Model.record, gword] using this
    funext r
    have h1 := congrFun (congrFun h0 r) s
    simpa [p, p_vis, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h1
  have hspan_rank : Module.finrank ℝ (Submodule.span ℝ (Set.range p_vis)) = 3 := by
    have hr := Matrix.rank_eq_finrank_span_cols P_vis
    rw [hrank] at hr
    exact hr.symm
  have hr0 : 3 ≤ Module.finrank ℝ (krylov M.T p 0) := by
    rw [← hspan_rank]
    exact finrank_span_vis_le_krylov_zero M.W M.T p p_vis hvis
  set R1 := krylov M.T p 1
  have hr1 : 3 ≤ Module.finrank ℝ R1 :=
    hr0.trans (Submodule.finrank_mono (krylov_mono M.T p 0))
  have hk : 4 - Module.finrank ℝ (krylov M.T p 0) ≤ 1 := by omega
  have hR1_inv : ∀ a, ∀ x ∈ R1, M.T a *ᵥ x ∈ R1 := (krylov_invariant_of_ge M.T p hk).2
  have hR1_int : ∀ a, ∀ x ∈ R1, M.W *ᵥ (M.T a *ᵥ x) = G a *ᵥ (M.W *ᵥ x) := fun a x hx =>
    krylov_intertwines M.W M.T G p p_vis 1
      (fun w hw s => by rw [← record_col_eq, ← gword_col_eq, hshort w hw]) a hx
  obtain ⟨α, hα⟩ := submodule_eq_ker_dot R1 hr1
  have hp_sec : ∀ s, p s ∈ SimplexSection α := fun s =>
    ⟨fun j => hP.1 j s, hP.2 s, (hα (p s)).mp (krylov_mono M.T p 0 (Submodule.subset_span ⟨s, rfl⟩))⟩
  obtain ⟨q, hq_mem, hq_hull⟩ := simplexSection_eq_hull_four α ⟨p 0, hp_sec 0⟩
  let v : Fin 4 → Fin 3 → ℝ := fun m => M.W *ᵥ q m
  have hv_map : convexHull ℝ (Set.range v) = (fun x => M.W *ᵥ x) '' (SimplexSection α) := by
    rw [← hq_hull]
    ext y
    rw [mem_hull_iff]
    constructor
    · rintro ⟨μ, hμ0, hμ1, rfl⟩
      refine ⟨∑ i, μ i • q i, (mem_hull_iff q _).mpr ⟨μ, hμ0, hμ1, rfl⟩, ?_⟩
      change M.W.mulVecLin (∑ i, μ i • q i) = ∑ i, μ i • M.W.mulVecLin (q i)
      simp [map_sum, map_smul]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨μ, hμ0, hμ1, rfl⟩ := (mem_hull_iff q x).mp hx
      refine ⟨μ, hμ0, hμ1, ?_⟩
      change ∑ i, μ i • M.W.mulVecLin (q i) = M.W.mulVecLin (∑ i, μ i • q i)
      simp [map_sum, map_smul]
  refine ⟨v, fun m => ?_, fun a y hy => ?_, fun s => ?_⟩
  · obtain ⟨hq0, hq1, -⟩ := hq_mem m
    refine ⟨?_, ?_, ?_⟩
    · simp only [v, Matrix.mulVec, dotProduct, fun j => (hW j).1, one_mul, hq1]
    · calc |(M.W *ᵥ q m) 1| = |∑ j, M.W 1 j * q m j| := rfl
        _ ≤ ∑ j, |M.W 1 j * q m j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |M.W 1 j| * q m j := Finset.sum_congr rfl fun j _ => by
            rw [abs_mul, abs_of_nonneg (hq0 j)]
        _ ≤ ∑ j, 1 * q m j := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hW j).2.1 (hq0 j)
        _ = 1 := by simp [hq1]
    · calc |(M.W *ᵥ q m) 2| = |∑ j, M.W 2 j * q m j| := rfl
        _ ≤ ∑ j, |M.W 2 j * q m j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |M.W 2 j| * q m j := Finset.sum_congr rfl fun j _ => by
            rw [abs_mul, abs_of_nonneg (hq0 j)]
        _ ≤ ∑ j, 1 * q m j := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hW j).2.2 (hq0 j)
        _ = 1 := by simp [hq1]
  · rw [hv_map] at hy ⊢
    obtain ⟨x, ⟨hx0, hx1, hαx⟩, rfl⟩ := hy
    have hxR : x ∈ R1 := (hα x).mpr hαx
    obtain ⟨hTx0, hTx1⟩ := colStoch_mulVec (hT a) hx0 hx1
    refine ⟨M.T a *ᵥ x, ⟨hTx0, hTx1, (hα _).mp (hR1_inv a x hxR)⟩, hR1_int a x hxR⟩
  · rw [hv_map]
    exact ⟨p s, hp_sec s, hvis s⟩

/-- **Replacement by a globally intertwining bounded four-state model.** -/
theorem bounded_operational_replacement (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
    (P_vis : Matrix (Fin 3) (Fin 4) ℝ) (hrank : P_vis.rank = 3) (M : Model)
    (hM : BoundedOperational4 G P_vis M) :
    ∃ M' : Model,
      BoundedReadout M'.W ∧ (∀ a, ColStoch (M'.T a)) ∧ ColStoch M'.P ∧
        (∀ a, M'.W * M'.T a = G a * M'.W) ∧ M'.W * M'.P = P_vis ∧
        ∀ w : List (Fin 2), M'.record w = M.record w ∧ M'.record w = gword G w * P_vis := by
  have hpoly := bounded_operational_to_polygon G P_vis hrank M hM
  obtain ⟨W', T', hW', hT', hWT', hp'⟩ :=
    (boundedRealizesN_iff_boundedPolygonN 4 G (fun s r => P_vis r s)).mpr hpoly
  choose μ hμ0 hμ1 hμ using hp'
  let P' : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j s => μ s j
  let M' : Model := ⟨W', T', P'⟩
  have hWP' : M'.W * M'.P = P_vis := by
    ext r s
    have := congrFun (hμ s) r
    simpa [M', P', Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hallM := bounded_operational_all_words G P_vis hrank M hM.2.2.2
  refine ⟨M', hW', hT', ⟨fun j s => hμ0 s j, fun s => hμ1 s⟩, hWT', hWP', fun w => ?_⟩
  have hrec' : M'.record w = gword G w * P_vis := by
    rw [record_eq_gates M' G hWT' w, hWP']
  exact ⟨hrec'.trans (hallM w).symm, hrec'⟩

/-- **Exact operational-to-polygon equivalence for full-rank target preparations.** -/
theorem exists_bounded_operational_iff_polygon (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
    (P_vis : Matrix (Fin 3) (Fin 4) ℝ) (hrank : P_vis.rank = 3) :
    (∃ M : Model, BoundedOperational4 G P_vis M) ↔
      BoundedPolygonN 4 G (fun s r => P_vis r s) := by
  constructor
  · rintro ⟨M, hM⟩
    exact bounded_operational_to_polygon G P_vis hrank M hM
  · intro hpoly
    obtain ⟨W, T, hW, hT, hWT, hp⟩ :=
      (boundedRealizesN_iff_boundedPolygonN 4 G (fun s r => P_vis r s)).mpr hpoly
    choose μ hμ0 hμ1 hμ using hp
    let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j s => μ s j
    let M : Model := ⟨W, T, P⟩
    have hWP : M.W * M.P = P_vis := by
      ext r s
      have := congrFun (hμ s) r
      simpa [M, P, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    refine ⟨M, hW, hT, ⟨fun j s => hμ0 s j, fun s => hμ1 s⟩, fun w _ => ?_⟩
    rw [record_eq_gates M G hWT w, hWP]

/-- **Specialisation to the preparation diamond (`l ≠ 0`):** matching the `56` short-word
probabilities in a bounded four-state model is equivalent to a bounded four-state globally
intertwining realisation, and to a `G`-invariant polygon in `{1} × [−1, 1]²` with at most four
vertices containing `diamond l`. -/
theorem diamond_operational_iff_polygon (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
    (hl : l ≠ 0) :
    ((∃ M : Model, BoundedOperational4 G (diamondMat l) M) ↔
        BoundedRealizesN 4 G (diamond l)) ∧
      (BoundedRealizesN 4 G (diamond l) ↔ BoundedPolygonN 4 G (diamond l)) := by
  have hd : (fun s r => diamondMat l r s) = diamond l := by
    funext s r; rfl
  refine ⟨?_, boundedRealizesN_iff_boundedPolygonN 4 G (diamond l)⟩
  rw [exists_bounded_operational_iff_polygon G (diamondMat l) (diamondMat_rank l hl), hd,
    boundedRealizesN_iff_boundedPolygonN]

end

end ObeliskV6.Analysis.Memory.FourStateOperationalBridge
