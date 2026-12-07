import Mathlib
import ObeliskV6.Analysis.V1.ConeWithStores
import ObeliskV6.Analysis.V1.StoresRoundTheAxis

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ConeFolds.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The cone folds: one profile used twice, and resting states that are not level
# (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session `e13cf057`, 2026-11-12),
**tracker #183**. Brief and results: `records/runs/20261112-cone-folds/brief.md`,
`records/runs/20261112-cone-folds/RESULTS.md`. Outside the build root (not brought in by
`Obelisk.lean`): build it with `lake build ObeliskV1.ConeFolds`; axioms in
`check/ConeFoldsAxioms.lean`. It uses `Obelisk.ConeWithStores` (C-058: `coneSys`, `kEff`,
`level_fixed_iff`, `level_fixed_above`, `fam_sentBack_eq`, `answer_strictMonoOn`),
`Obelisk.StoresRoundTheAxis` (C-061: `flat_returnAt`, `fam_sentBack`) and, through them,
`Obelisk.WholeSystemRuns` (`famPatch`, `famSystem`, `eMid`, `eUp`, `quad_factor`, `fam_gap`,
`fold_facts`, `fam_fixed_iff`) and `Obelisk.WholeSystem` (`Patch`, `System`), and changes none.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding, and
every theorem is a research consequence with proof status only. The standing assumptions are those
of C-058: one flat slice, sharp casting, an even split `p = 1/2`, every patch the same patch, every
place the same answer, no drive. The store law (C-045), the answer law (C-049) and the scale `sc`
are unapproved encoding choices used as hypotheses; nothing here chooses one for the theory.
Nothing here is read as, or measures, activation. No meaning is proposed for any held item or for
the 45° angle. No definition is motivated by Canonicle or any other application.

## What is proved (plain words)

* **One profile used twice** (`returnAt_half`, `arrivals_half`). At an even split what returns to
  place `(i, j)` is `(S i + S j) / (2 sc n)`, with `S k` what cell `k` sends back; and the arrival
  at cell `k` is `sc/2` times the sum over all cells `l` of what the place whose two cells are `k`
  and `l` sends (`pl k l`, the place `(max k l, min k l)`; the place `(k, k)` once).
* **The surface reduction** (`sendMap_eq_liftB`, `fixed_iff_surface`, `surface_unique`,
  `level_iff_patch_level`). A sending `e` rests exactly when `e = liftB g B` for a profile `B` on the
  cells (`liftB g B (i, j) = g ((B i + B j)/2)`) that solves the surface equation `surf B = B`;
  `B` is then `patchNum e` (what each cell sends back per `sc n`), so it is unique; and `e` is level
  exactly when `B` is constant, with no condition on `g`.
* **A resting state that is not level** (`ex_fixed`, `ex_not_level`, `ex_above_fold`,
  `ex_positions`). Four cells, `sc = 1/4`, uptake `κ = 1`, loss `λ = 120/7`, gain `γ = 480/11`
  (above the fold): the profile `(1/35, 1/35, 1/35, 1/14)` solves the surface equation, so its
  `liftB` is a resting state of the whole cone; it is not level. Its low patch number lies below the
  middle level state's and its high one between the middle and the upper level states'.
* **Many by symmetry** (`surf_perm`, `fixed_perm`, `ex_four`). The surface equation commutes with
  every permutation of the cells; the example gives four distinct resting states that are not level.
* **Gain at most four: only level resting states** (`fam_nonlevel_gain`, `fam_level_of_le_four`).
  For the family patch and answer, a resting state that is not level has `4 (1 + c)² < γ` for every
  lower bound `c ≥ 0` of its patch numbers; so for `γ ≤ 4` every resting state is level.
* **A resting state that is not level straddles the middle** (`fam_nonlevel_straddles`,
  `fam_above_mid_upper`). Above the fold its smallest patch number is at most the middle level
  state's, its largest at least the middle's and at most the upper's; a resting state all of whose
  patch numbers exceed the middle level state's is the upper level state.
* **Two cells: every resting state is level** (`two_cells_level`), for the family at every gain.
* **The linear part at a level profile** (`surfF_hasDerivAt`, `surfF_deriv_level`,
  `surfF_deriv_zeroSum`, `surf_hasDerivAt`). Along `b + t v` the surface map's derivative at cell
  `k` is `(s/2) (v k + mean of v)`, `s` the slope of the level map at `b`: level patterns are
  multiplied by `s`, patterns of zero sum by `s/2`.
-/

namespace ObeliskV1.ConeFolds

open Finset
open ObeliskV1.ConeSwitch ObeliskV1.WholeSystem ObeliskV1.WholeSystemRuns ObeliskV1.InteriorStore
  ObeliskV1.CoupledMemory ObeliskV1.ConeWithStores

set_option linter.unusedSectionVars false

noncomputable section

variable {n : ℕ}

/-! ## 1. One profile used twice -/

/-- ADDED candidate encoding, adopts nothing. The place whose two cast cells are `k` and `l`:
`(max k l, min k l)`. -/
def pl (k l : Fin n) : ConeSwitch.Place n := ⟨(max k l, min k l), min_le_max⟩

theorem pl_comm (k l : Fin n) : pl k l = pl l k :=
  Subtype.ext (Prod.ext (max_comm k l) (min_comm k l))

/-- At an even split the area weight times the cast share of place `z` onto cell `k` is `1/2` when
`k` is one of the place's two cells, and `0` otherwise (the diagonal place counts half its area
twice). -/
theorem weight_half (z : ConeSwitch.Place n) (k : Fin n) :
    coneA z * coneK (1 / 2) z k = if z.1.1 = k ∨ z.1.2 = k then 1 / 2 else 0 := by
  obtain ⟨⟨i, j⟩, hji⟩ := z
  simp only [coneA, coneK, tri, castK]
  dsimp only at hji ⊢
  rcases hji.lt_or_eq with h | h
  · have hne : j ≠ i := h.ne
    by_cases hi : i = k <;> by_cases hj : j = k
    · exact absurd (hj.trans hi.symm) hne
    · subst hi; simp [h, hj]
    · subst hj; simp [h, hi]; norm_num
    · simp [h, hi, hj]
  · subst h
    by_cases hi : j = k
    · simp [hi]
    · simp [hi]

/-- The places one of whose cells is `k` are exactly the places `pl k l`, each once. -/
theorem sum_pl (k : Fin n) (φ : ConeSwitch.Place n → ℝ) :
    ∑ z : ConeSwitch.Place n, (if z.1.1 = k ∨ z.1.2 = k then φ z else 0) = ∑ l, φ (pl k l) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun l => pl k l) (fun z => if z.1.1 = k then z.1.2 else z.1.1)
    ?_ ?_ ?_ ?_ ?_
  · intro l _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pl]
    rcases le_total l k with h | h
    · left; exact max_eq_left h
    · right; exact min_eq_left h
  · intro z _; exact Finset.mem_univ _
  · intro l _
    simp only [pl]
    rcases le_total l k with h | h
    · simp [max_eq_left h, min_eq_right h]
    · rcases h.lt_or_eq with h' | h'
      · simp [max_eq_right h, h'.ne']
      · subst h'; simp
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨⟨i, j⟩, hji⟩ := z
    simp only at hz ⊢
    by_cases hi : i = k
    · subst hi
      simp only [ite_true, pl]
      exact Subtype.ext (Prod.ext (max_eq_left hji) (min_eq_right hji))
    · have hj : j = k := hz.resolve_left hi
      subst hj
      simp only [hi, ite_false, pl]
      exact Subtype.ext (Prod.ext (max_eq_right hji) (min_eq_left hji))
  · intro l _; rfl

/-- **Statement 1, arrivals: the arrival at cell `k` is `sc/2` times the sum over all cells `l`
of what place `pl k l` sends.** -/
theorem arrivals_half (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (e : ConeSwitch.Place n → ℝ) (k : Fin n) :
    (coneSys n (1 / 2) sc P g).arrivals e k = sc / 2 * ∑ l, e (pl k l) := by
  simp only [System.arrivals, coneSys]
  have h : ∀ z : ConeSwitch.Place n, sc * coneA z * coneK (1 / 2) z k * e z =
      sc / 2 * (if z.1.1 = k ∨ z.1.2 = k then e z else 0) := by
    intro z
    rw [mul_assoc sc, weight_half]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun z _ => h z, ← Finset.mul_sum, sum_pl]

/-- **Statement 1, return: what returns to place `(i, j)` is `(S i + S j) / (2 sc n)`**, with
`S k` what cell `k` sends back at rest: one surface profile used twice. -/
theorem returnAt_half (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (e : ConeSwitch.Place n → ℝ)
    (z : ConeSwitch.Place n) :
    (coneSys n (1 / 2) sc P g).returnAt e z =
      (P.sentBack ((coneSys n (1 / 2) sc P g).arrivals e z.1.1) +
        P.sentBack ((coneSys n (1 / 2) sc P g).arrivals e z.1.2)) / (2 * sc * n) := by
  rw [ObeliskV1.StoresRoundTheAxis.flat_returnAt]
  ring

/-! ## 2. The surface reduction -/

/-- ADDED candidate encoding, adopts nothing. **The surface map**: a profile `B` of patch numbers
on the cells is sent to `P.sentBack (sc/2 · Σ_l g ((B k + B l)/2)) / (sc n)` at cell `k`. -/
def surf (n : ℕ) (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (B : Fin n → ℝ) (k : Fin n) : ℝ :=
  P.sentBack (sc / 2 * ∑ l, g ((B k + B l) / 2)) / (sc * n)

/-- ADDED candidate encoding, adopts nothing. The sending built from a profile: place `(i, j)`
sends `g ((B i + B j)/2)`. -/
def liftB (g : ℝ → ℝ) (B : Fin n → ℝ) : ConeSwitch.Place n → ℝ :=
  fun z => g ((B z.1.1 + B z.1.2) / 2)

/-- ADDED candidate encoding, adopts nothing. **The patch numbers of a sending**: what cell `k`
sends back at rest under the sending's arrivals, per `sc n`. -/
def patchNum (n : ℕ) (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (e : ConeSwitch.Place n → ℝ) (k : Fin n) :
    ℝ :=
  P.sentBack ((coneSys n (1 / 2) sc P g).arrivals e k) / (sc * n)

theorem liftB_pl (g : ℝ → ℝ) (B : Fin n → ℝ) (k l : Fin n) :
    liftB g B (pl k l) = g ((B k + B l) / 2) := by
  simp only [liftB, pl]
  rcases le_total k l with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

theorem arrivals_liftB (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (B : Fin n → ℝ) (k : Fin n) :
    (coneSys n (1 / 2) sc P g).arrivals (liftB g B) k = sc / 2 * ∑ l, g ((B k + B l) / 2) := by
  rw [arrivals_half]
  simp only [liftB_pl]

theorem patchNum_liftB (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (B : Fin n → ℝ) :
    patchNum n sc P g (liftB g B) = surf n sc P g B := by
  funext k
  simp only [patchNum, surf, arrivals_liftB]

/-- **What the whole cone sends next is the `liftB` of the patch numbers.** -/
theorem sendMap_eq_liftB (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (e : ConeSwitch.Place n → ℝ) :
    (coneSys n (1 / 2) sc P g).sendMap e = liftB g (patchNum n sc P g e) := by
  funext z
  simp only [System.sendMap, returnAt_half, liftB, patchNum]
  simp only [coneSys, add_zero]
  congr 1
  ring

/-- **Statement 2, one direction: a profile solving the surface equation gives a resting state.** -/
theorem fixed_of_surface (sc : ℝ) (P : Patch) (g : ℝ → ℝ) {B : Fin n → ℝ}
    (hB : surf n sc P g B = B) :
    (coneSys n (1 / 2) sc P g).sendMap (liftB g B) = liftB g B := by
  rw [sendMap_eq_liftB, patchNum_liftB, hB]

/-- **Statement 2, the other direction: the patch numbers of a resting state solve the surface
equation, and the resting state is their `liftB`.** -/
theorem surface_of_fixed (sc : ℝ) (P : Patch) (g : ℝ → ℝ) {e : ConeSwitch.Place n → ℝ}
    (he : (coneSys n (1 / 2) sc P g).sendMap e = e) :
    e = liftB g (patchNum n sc P g e) ∧ surf n sc P g (patchNum n sc P g e) = patchNum n sc P g e := by
  have h1 : e = liftB g (patchNum n sc P g e) := by
    rw [← sendMap_eq_liftB]; exact he.symm
  refine ⟨h1, ?_⟩
  rw [← patchNum_liftB, ← h1]

/-- **Statement 2: the resting states are exactly the `liftB` of the solutions of the surface
equation.** -/
theorem fixed_iff_surface (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (e : ConeSwitch.Place n → ℝ) :
    (coneSys n (1 / 2) sc P g).sendMap e = e ↔ ∃ B, e = liftB g B ∧ surf n sc P g B = B := by
  constructor
  · intro he
    exact ⟨_, surface_of_fixed sc P g he⟩
  · rintro ⟨B, rfl, hB⟩
    exact fixed_of_surface sc P g hB

/-- **Statement 2, uniqueness: the profile is fixed by the sending** (it is its patch numbers). -/
theorem surface_unique (sc : ℝ) (P : Patch) (g : ℝ → ℝ) {e : ConeSwitch.Place n → ℝ}
    {B : Fin n → ℝ} (he : e = liftB g B) (hB : surf n sc P g B = B) :
    B = patchNum n sc P g e := by
  rw [he, patchNum_liftB, hB]

/-- The patch numbers of a level sending are level. -/
theorem patchNum_const (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (u : ℝ) (k : Fin n) :
    patchNum n sc P g (fun _ => u) k = P.sentBack (sc * n * u / 2) / (sc * n) := by
  simp only [patchNum, arrivals_half, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  congr 2
  ring

/-- **Statement 2, level: a resting state is level exactly when its patch numbers are**, for any
patch and any answer. -/
theorem level_iff_patch_level (sc : ℝ) (P : Patch) (g : ℝ → ℝ) {e : ConeSwitch.Place n → ℝ}
    (he : (coneSys n (1 / 2) sc P g).sendMap e = e) :
    (∃ u, e = fun _ => u) ↔ ∃ b, patchNum n sc P g e = fun _ => b := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, funext fun k => patchNum_const sc P g u k⟩
  · rintro ⟨b, hb⟩
    refine ⟨g ((b + b) / 2), ?_⟩
    rw [(surface_of_fixed sc P g he).1, hb]
    rfl

/-! ## 3. The family patch and answer on the surface -/

/-- ADDED candidate encoding, adopts nothing (C-049's family read on the surface): what a family
patch sends back per `sc n`, as a function of its arrivals per `sc n`: `a ↦ κ' a/(κ' a + λ) · a`. -/
def famBack (κ' lam a : ℝ) : ℝ := plainRest κ' a lam * a

section famBackFacts

variable {κ' lam : ℝ}

theorem famBack_eq (a : ℝ) : famBack κ' lam a = κ' * a ^ 2 / (κ' * a + lam) := by
  unfold famBack plainRest; ring

variable (hκ' : 0 < κ') (hl : 0 < lam)
include hκ' hl

theorem famBack_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ famBack κ' lam a := by
  rw [famBack_eq]; positivity

theorem famBack_pos {a : ℝ} (ha : 0 < a) : 0 < famBack κ' lam a := by
  rw [famBack_eq]; positivity

/-- What a family patch sends back rises strictly with its arrivals. -/
theorem famBack_lt {a a' : ℝ} (ha : 0 ≤ a) (h : a < a') : famBack κ' lam a < famBack κ' lam a' := by
  have ha' : 0 < a' := lt_of_le_of_lt ha h
  rw [famBack_eq, famBack_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < κ' * (a' - a) * (κ' * a * a' + lam * (a + a')) := by
    have : 0 < a' - a := sub_pos.2 h
    positivity
  nlinarith [this]

theorem famBack_mono {a a' : ℝ} (ha : 0 ≤ a) (h : a ≤ a') : famBack κ' lam a ≤ famBack κ' lam a' := by
  rcases h.lt_or_eq with h | h
  · exact (famBack_lt hκ' hl ha h).le
  · rw [h]

/-- **What a family patch sends back rises by strictly less than its arrivals** (its slope is
below one). -/
theorem famBack_sub_lt {a a' : ℝ} (ha : 0 ≤ a) (h : a < a') :
    famBack κ' lam a' - famBack κ' lam a < a' - a := by
  have ha' : 0 < a' := lt_of_le_of_lt ha h
  have h1 : 0 < κ' * a + lam := by positivity
  have h2 : 0 < κ' * a' + lam := by positivity
  have key : famBack κ' lam a' - famBack κ' lam a =
      (a' - a) - lam ^ 2 * (a' - a) / ((κ' * a + lam) * (κ' * a' + lam)) := by
    rw [famBack_eq, famBack_eq]
    field_simp
    ring
  rw [key]
  have : 0 < lam ^ 2 * (a' - a) / ((κ' * a + lam) * (κ' * a' + lam)) := by
    have : 0 < a' - a := sub_pos.2 h
    positivity
  linarith

end famBackFacts

variable {κ lam γ sc : ℝ}

/-- **The surface map for the family patch**: at cell `k` it is `famBack κ'` of the cell's arrival
per `sc n`, `(Σ_l g ((B k + B l)/2)) / (2n)`, with `κ' = sc n κ`. -/
theorem fam_surf (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ)
    (B : Fin n → ℝ) (k : Fin n) :
    surf n sc (famPatch hκ hl) (answer γ) B k =
      famBack (kEff n sc κ) lam ((∑ l, answer γ ((B k + B l) / 2)) / (2 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : 0 ≤ ∑ l, answer γ ((B k + B l) / 2) :=
    Finset.sum_nonneg fun l _ => answer_nonneg hγ _
  unfold surf
  generalize ∑ l, answer γ ((B k + B l) / 2) = S at hS ⊢
  rw [ObeliskV1.StoresRoundTheAxis.fam_sentBack hκ hl (by positivity), famBack_eq]
  unfold kEff
  have h1 : κ * (sc / 2 * S) + lam ≠ 0 := by positivity
  have h2 : sc * n * κ * (S / (2 * n)) + lam ≠ 0 := by positivity
  field_simp

theorem patchNum_nonneg (hsc : 0 < sc) (P : Patch) (g : ℝ → ℝ) (e : ConeSwitch.Place n → ℝ)
    (k : Fin n) : 0 ≤ patchNum n sc P g e k :=
  div_nonneg (P.sentBack_nonneg _) (mul_nonneg hsc.le (Nat.cast_nonneg n))

/-- The patch numbers of a family resting state: each is `famBack κ'` of its arrival per `sc n`. -/
theorem fam_profile (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ)
    {e : ConeSwitch.Place n → ℝ}
    (hfix : (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e) (k : Fin n) :
    patchNum n sc (famPatch hκ hl) (answer γ) e k =
      famBack (kEff n sc κ) lam ((∑ l, answer γ ((patchNum n sc (famPatch hκ hl) (answer γ) e k +
        patchNum n sc (famPatch hκ hl) (answer γ) e l) / 2)) / (2 * n)) := by
  rw [← fam_surf hn hsc hκ hl hγ]
  exact (congrFun (surface_of_fixed sc _ _ hfix).2 k).symm

/-- A resting state that is not level has a cell with the smallest patch number strictly below a
cell with the largest. -/
theorem nonlevel_extremes (hn : 0 < n) (sc : ℝ) (P : Patch) (g : ℝ → ℝ)
    {e : ConeSwitch.Place n → ℝ} (hfix : (coneSys n (1 / 2) sc P g).sendMap e = e)
    (hnl : ¬ ∃ u, e = fun _ => u) :
    ∃ kL kH, patchNum n sc P g e kL < patchNum n sc P g e kH ∧
      ∀ k, patchNum n sc P g e kL ≤ patchNum n sc P g e k ∧
        patchNum n sc P g e k ≤ patchNum n sc P g e kH := by
  set B := patchNum n sc P g e
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨kH, -, hkH⟩ := Finset.exists_max_image Finset.univ B hne
  obtain ⟨kL, -, hkL⟩ := Finset.exists_min_image Finset.univ B hne
  refine ⟨kL, kH, ?_, fun k => ⟨hkL k (Finset.mem_univ _), hkH k (Finset.mem_univ _)⟩⟩
  by_contra hle
  push Not at hle
  apply hnl
  rw [level_iff_patch_level sc _ _ hfix]
  exact ⟨B kL, funext fun k => le_antisymm ((hkH k (Finset.mem_univ _)).trans hle)
    (hkL k (Finset.mem_univ _))⟩

/-- The answer rises by at most `γ (y − x) / (1 + c)²` from `x` to `y`, for `0 ≤ c ≤ x ≤ y`. -/
theorem answer_sub_le (hγ : 0 ≤ γ) {c x y : ℝ} (hc : 0 ≤ c) (hcx : c ≤ x) (hxy : x ≤ y) :
    answer γ y - answer γ x ≤ γ * (y - x) / (1 + c) ^ 2 := by
  have hx : 0 ≤ x := hc.trans hcx
  have hy : 0 ≤ y := hx.trans hxy
  rw [answer_of_pos hy, answer_of_pos hx]
  have e : γ * y / (y + 1) - γ * x / (x + 1) = γ * (y - x) / ((x + 1) * (y + 1)) := by
    field_simp; ring
  rw [e]
  apply div_le_div_of_nonneg_left (mul_nonneg hγ (by linarith)) (by positivity)
  nlinarith

/-! ## 4. Gain at most four: every resting state is level (statement 5) -/

/-- **Statement 5, sharpened: a resting state that is not level has `4 (1 + c)² < γ` for every
lower bound `c ≥ 0` of its patch numbers.** Family patch and answer, any `n ≥ 1`, any `sc > 0`. -/
theorem fam_nonlevel_gain (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ)
    {e : ConeSwitch.Place n → ℝ}
    (hfix : (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e)
    (hnl : ¬ ∃ u, e = fun _ => u) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ k, c ≤ patchNum n sc (famPatch hκ hl) (answer γ) e k) : 4 * (1 + c) ^ 2 < γ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' := kEff_pos hn hsc hκ
  obtain ⟨kL, kH, hLH, hext⟩ := nonlevel_extremes hn sc _ _ hfix hnl
  have hP := fam_profile hn hsc hκ hl hγ hfix
  set B := patchNum n sc (famPatch hκ hl) (answer γ) e with hBdef
  set a : Fin n → ℝ := fun k => (∑ l, answer γ ((B k + B l) / 2)) / (2 * n) with ha
  have hBa : ∀ k, B k = famBack (kEff n sc κ) lam (a k) := hP
  have ha0 : ∀ k, 0 ≤ a k := fun k =>
    div_nonneg (Finset.sum_nonneg fun l _ => answer_nonneg hγ _) (by positivity)
  have haLH : a kL < a kH := by
    by_contra hle; push Not at hle
    have := famBack_mono hk' hl (ha0 kH) hle
    rw [← hBa, ← hBa] at this; linarith
  have h1 := famBack_sub_lt hk' hl (ha0 kL) haLH
  rw [← hBa, ← hBa] at h1
  have hterm : ∀ l, answer γ ((B kH + B l) / 2) - answer γ ((B kL + B l) / 2) ≤
      γ * ((B kH - B kL) / 2) / (1 + c) ^ 2 := by
    intro l
    have := answer_sub_le hγ hc0 (x := (B kL + B l) / 2) (y := (B kH + B l) / 2)
      (by linarith [hc kL, hc l]) (by linarith)
    convert this using 3; ring
  have h2 : a kH - a kL ≤ γ * (B kH - B kL) / (4 * (1 + c) ^ 2) := by
    simp only [ha]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    calc (∑ l, (answer γ ((B kH + B l) / 2) - answer γ ((B kL + B l) / 2))) / (2 * n)
        ≤ (∑ _l : Fin n, γ * ((B kH - B kL) / 2) / (1 + c) ^ 2) / (2 * n) := by
          gcongr with l; exact hterm l
      _ = γ * (B kH - B kL) / (4 * (1 + c) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp; ring
  have hpos : 0 < B kH - B kL := by linarith
  have h3 : B kH - B kL < γ * (B kH - B kL) / (4 * (1 + c) ^ 2) := by linarith
  rw [lt_div_iff₀ (by positivity)] at h3
  nlinarith

/-- **Statement 5: for gain at most four every resting state is level** (family patch and answer,
any `n ≥ 1`, any `sc > 0`). -/
theorem fam_level_of_le_four (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 0 ≤ γ) (h4 : γ ≤ 4) {e : ConeSwitch.Place n → ℝ}
    (hfix : (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e) :
    ∃ u, e = fun _ => u := by
  by_contra hnl
  have := fam_nonlevel_gain hn hsc hκ hl hγ hfix hnl le_rfl
    (fun k => patchNum_nonneg hsc _ _ e k)
  norm_num at this
  linarith

/-- **Statement 5 with C-058 item 3**: for gain at most four every resting state is a level
sending `u` whose half `u/2` rests in the one-place family with constants `(sc n κ, λ, γ/2)`. -/
theorem fam_le_four_family (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 0 ≤ γ) (h4 : γ ≤ 4) {e : ConeSwitch.Place n → ℝ}
    (hfix : (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e) :
    ∃ u, e = (fun _ => u) ∧
      (famSystem (kEff_pos hn hsc hκ) hl (γ / 2)).sendMap (fun _ => u / 2) = fun _ => u / 2 := by
  obtain ⟨u, rfl⟩ := fam_level_of_le_four hn hsc hκ hl hγ h4 hfix
  exact ⟨u, rfl, (level_fixed_iff hn hsc hκ hl hγ u).1 hfix⟩

/-! ## 5. Above the fold a resting state that is not level straddles the middle (statement 6) -/

/-- ADDED candidate encoding, adopts nothing. The patch number of the middle level state of the
one-place family `(κ', λ, γ')`. -/
def midB (κ' lam γ' : ℝ) : ℝ := famBack κ' lam (eMid κ' lam γ')

/-- ADDED candidate encoding, adopts nothing. The patch number of the upper level state. -/
def upB (κ' lam γ' : ℝ) : ℝ := famBack κ' lam (eUp κ' lam γ')

theorem answer_lt_answer (hγ : 0 < γ) {b₁ b₂ : ℝ} (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂)
    (h : answer γ b₁ < answer γ b₂) : b₁ < b₂ :=
  lt_of_not_ge fun h' => absurd ((answer_le_answer_iff hγ h2 h1).2 h') (not_le.2 h)

section fold

variable {κ' γ' : ℝ} (hκ' : 0 < κ') (hl : 0 < lam) (hγ' : 1 ≤ γ')
  (hD : 4 * lam / κ' < (γ' - 1) ^ 2)
include hκ' hl hγ' hD

theorem midB_pos : 0 < midB κ' lam γ' := famBack_pos hκ' hl (fold_facts hκ' hl hγ' hD).1

theorem answer_midB : answer γ' (midB κ' lam γ') = eMid κ' lam γ' := by
  have hm := (fold_facts hκ' hl hγ' hD).1
  have h := congrFun ((fam_fixed_iff hκ' hl hγ' hD (fun _ => eMid κ' lam γ')).2
    (Or.inr (Or.inl rfl))) ()
  rw [fam_sendMap hκ' hl (e := fun _ => eMid κ' lam γ') hm.le] at h
  exact h

theorem answer_upB : answer γ' (upB κ' lam γ') = eUp κ' lam γ' := by
  obtain ⟨hm, hmu⟩ := fold_facts hκ' hl hγ' hD
  have h := congrFun ((fam_fixed_iff hκ' hl hγ' hD (fun _ => eUp κ' lam γ')).2
    (Or.inr (Or.inr rfl))) ()
  rw [fam_sendMap hκ' hl (e := fun _ => eUp κ' lam γ') (by linarith)] at h
  exact h

/-- **A patch number at most the level map's value lies between the middle and the upper level
states' patch numbers** (or is zero). -/
theorem sign_up {b : ℝ} (hb : 0 < b) (h : b ≤ famBack κ' lam (answer γ' b)) :
    midB κ' lam γ' ≤ b ∧ b ≤ upB κ' lam γ' := by
  have hγ0 : 0 < γ' := by linarith
  obtain ⟨hm, hmu⟩ := fold_facts hκ' hl hγ' hD
  set x := answer γ' b with hx
  have hxpos : 0 < x := by rw [hx, answer_of_pos hb.le]; positivity
  have hmono : x ≤ answer γ' (famBack κ' lam x) := answer_mono hγ0.le h
  have hg := fam_gap hκ' hl (γ := γ') hxpos
  have hf := fam_gap_factor_pos hκ' hl hxpos
  have hq : κ' * x ^ 2 - κ' * (γ' - 1) * x + lam ≤ 0 := by
    have h0 : 0 ≤ (answer γ' (plainRest κ' x lam * x) - x) *
        ((κ' * x + lam) * (plainRest κ' x lam * x + 1)) :=
      mul_nonneg (by unfold famBack at hmono; linarith) hf.le
    rw [hg] at h0
    nlinarith
  rw [quad_factor hκ' hl hD] at hq
  have hq' : (x - eMid κ' lam γ') * (x - eUp κ' lam γ') ≤ 0 := by
    by_contra hc; push Not at hc
    have := mul_pos hκ' hc
    nlinarith
  have hxm : eMid κ' lam γ' ≤ x := by nlinarith
  have hxu : x ≤ eUp κ' lam γ' := by nlinarith
  have hmB := midB_pos hκ' hl hγ' hD
  have huB : 0 ≤ upB κ' lam γ' := famBack_nonneg hκ' hl (by linarith)
  constructor
  · by_contra hlt; push Not at hlt
    have := (answer_strictMonoOn (γ := γ') hγ0) (show b ∈ Set.Ici 0 from hb.le)
      (show midB κ' lam γ' ∈ Set.Ici 0 from hmB.le) hlt
    rw [answer_midB hκ' hl hγ' hD] at this
    linarith
  · by_contra hlt; push Not at hlt
    have := (answer_strictMonoOn (γ := γ') hγ0) (show upB κ' lam γ' ∈ Set.Ici 0 from huB)
      (show b ∈ Set.Ici 0 from hb.le) hlt
    rw [answer_upB hκ' hl hγ' hD] at this
    linarith

/-- **A patch number at least the level map's value lies at or below the middle level state's, or
at or above the upper's.** -/
theorem sign_down {b : ℝ} (hb : 0 ≤ b) (h : famBack κ' lam (answer γ' b) ≤ b) :
    b ≤ midB κ' lam γ' ∨ upB κ' lam γ' ≤ b := by
  have hγ0 : 0 < γ' := by linarith
  obtain ⟨hm, hmu⟩ := fold_facts hκ' hl hγ' hD
  have hmB := midB_pos hκ' hl hγ' hD
  have huB : 0 ≤ upB κ' lam γ' := famBack_nonneg hκ' hl (by linarith)
  rcases hb.lt_or_eq with hb | hb
  · set x := answer γ' b with hx
    have hxpos : 0 < x := by rw [hx, answer_of_pos hb.le]; positivity
    have hmono : answer γ' (famBack κ' lam x) ≤ x := answer_mono hγ0.le h
    have hg := fam_gap hκ' hl (γ := γ') hxpos
    have hf := fam_gap_factor_pos hκ' hl hxpos
    have hq : 0 ≤ κ' * x ^ 2 - κ' * (γ' - 1) * x + lam := by
      have h0 : (answer γ' (plainRest κ' x lam * x) - x) *
          ((κ' * x + lam) * (plainRest κ' x lam * x + 1)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by unfold famBack at hmono; linarith) hf.le
      rw [hg] at h0
      nlinarith
    rw [quad_factor hκ' hl hD] at hq
    have hq' : 0 ≤ (x - eMid κ' lam γ') * (x - eUp κ' lam γ') := by
      by_contra hc; push Not at hc
      have := mul_pos hκ' (neg_pos.2 hc)
      nlinarith
    by_cases hxm : x ≤ eMid κ' lam γ'
    · left
      by_contra hlt; push Not at hlt
      have := (answer_strictMonoOn (γ := γ') hγ0) (show midB κ' lam γ' ∈ Set.Ici 0 from hmB.le)
        (show b ∈ Set.Ici 0 from hb.le) hlt
      rw [answer_midB hκ' hl hγ' hD] at this
      linarith
    · push Not at hxm
      have hxu : eUp κ' lam γ' ≤ x := by nlinarith
      right
      by_contra hlt; push Not at hlt
      have := (answer_strictMonoOn (γ := γ') hγ0) (show b ∈ Set.Ici 0 from hb.le)
        (show upB κ' lam γ' ∈ Set.Ici 0 from huB) hlt
      rw [answer_upB hκ' hl hγ' hD] at this
      linarith
  · left; rw [← hb]; exact hmB.le

end fold

/-- **Statement 6: above the fold a resting state that is not level straddles the middle level
state.** Its smallest patch number is at most the middle level state's; its largest is at least
the middle's and at most the upper's (all patch numbers per `sc n`, the level states those of the
one-place family `(sc n κ, λ, γ/2)`). -/
theorem fam_nonlevel_straddles (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 2 ≤ γ) (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {e : ConeSwitch.Place n → ℝ}
    (hfix : (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e)
    (hnl : ¬ ∃ u, e = fun _ => u) :
    ∃ kL kH, patchNum n sc (famPatch hκ hl) (answer γ) e kL ≤ midB (kEff n sc κ) lam (γ / 2) ∧
      midB (kEff n sc κ) lam (γ / 2) ≤ patchNum n sc (famPatch hκ hl) (answer γ) e kH ∧
      ∀ k, patchNum n sc (famPatch hκ hl) (answer γ) e kL ≤
          patchNum n sc (famPatch hκ hl) (answer γ) e k ∧
        patchNum n sc (famPatch hκ hl) (answer γ) e k ≤
          patchNum n sc (famPatch hκ hl) (answer γ) e kH ∧
        patchNum n sc (famPatch hκ hl) (answer γ) e k ≤ upB (kEff n sc κ) lam (γ / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' := kEff_pos hn hsc hκ
  have hγ0 : 0 ≤ γ := by linarith
  have hγ' : 1 ≤ γ / 2 := by linarith
  obtain ⟨kL, kH, hLH, hext⟩ := nonlevel_extremes hn sc _ _ hfix hnl
  have hP := fam_profile hn hsc hκ hl hγ0 hfix
  set B := patchNum n sc (famPatch hκ hl) (answer γ) e with hBdef
  have hB0 : ∀ k, 0 ≤ B k := fun k => patchNum_nonneg hsc _ _ e k
  have hsum : ∀ k (b : ℝ), (∀ l, (B k + B l) / 2 ≤ b) →
      (∑ l, answer γ ((B k + B l) / 2)) / (2 * n) ≤ answer (γ / 2) b := by
    intro k b hb
    calc (∑ l, answer γ ((B k + B l) / 2)) / (2 * n) ≤ (∑ _l : Fin n, answer γ b) / (2 * n) := by
          gcongr with l; exact answer_mono hγ0 (hb l)
      _ = answer (γ / 2) b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, answer_half γ b]
          field_simp
  have hsum' : ∀ k (b : ℝ), (∀ l, b ≤ (B k + B l) / 2) →
      answer (γ / 2) b ≤ (∑ l, answer γ ((B k + B l) / 2)) / (2 * n) := by
    intro k b hb
    calc answer (γ / 2) b = (∑ _l : Fin n, answer γ b) / (2 * n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, answer_half γ b]
          field_simp
      _ ≤ (∑ l, answer γ ((B k + B l) / 2)) / (2 * n) := by
          gcongr with l; exact answer_mono hγ0 (hb l)
  -- the largest patch number is at most the level map's value at it
  have hH : B kH ≤ famBack (kEff n sc κ) lam (answer (γ / 2) (B kH)) := by
    conv_lhs => rw [hP kH]
    exact famBack_mono hk' hl
      (div_nonneg (Finset.sum_nonneg fun l _ => answer_nonneg hγ0 _) (by positivity))
      (hsum kH (B kH) fun l => by linarith [(hext l).2])
  -- the smallest is at least the level map's value at it
  have hL : famBack (kEff n sc κ) lam (answer (γ / 2) (B kL)) ≤ B kL := by
    conv_rhs => rw [hP kL]
    exact famBack_mono hk' hl (answer_nonneg (by linarith) _)
      (hsum' kL (B kL) fun l => by linarith [(hext l).1])
  have hHpos : 0 < B kH := lt_of_le_of_lt (hB0 kL) hLH
  obtain ⟨hmH, hHu⟩ := sign_up hk' hl hγ' hD hHpos hH
  have hLm : B kL ≤ midB (kEff n sc κ) lam (γ / 2) := by
    rcases sign_down hk' hl hγ' hD (hB0 kL) hL with h | h
    · exact h
    · exfalso; linarith
  exact ⟨kL, kH, hLm, hmH, fun k => ⟨(hext k).1, (hext k).2, (hext k).2.trans hHu⟩⟩

/-- **Statement 6, consequence: a resting state all of whose patch numbers exceed the middle level
state's is the upper level state.** -/
theorem fam_above_mid_upper (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam)
    (hγ : 2 ≤ γ) (hD : 4 * lam / kEff n sc κ < (γ / 2 - 1) ^ 2) {e : ConeSwitch.Place n → ℝ}
    (hfix : (coneSys n (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e)
    (hab : ∀ k, midB (kEff n sc κ) lam (γ / 2) < patchNum n sc (famPatch hκ hl) (answer γ) e k) :
    e = fun _ => 2 * eUp (kEff n sc κ) lam (γ / 2) := by
  have hk' := kEff_pos hn hsc hκ
  have hγ' : 1 ≤ γ / 2 := by linarith
  have hlev : ∃ u, e = fun _ => u := by
    by_contra hnl
    obtain ⟨kL, -, hk, -⟩ := fam_nonlevel_straddles hn hsc hκ hl hγ hD hfix hnl
    exact absurd (hab kL) (not_lt.2 hk)
  obtain ⟨u, rfl⟩ := hlev
  have k0 : Fin n := ⟨0, hn⟩
  have h0 := hab k0
  rw [patchNum_const] at h0
  obtain ⟨hm, hmu⟩ := fold_facts hk' hl hγ' hD
  rcases (level_fixed_above hn hsc hκ hl hγ hD u).1 hfix with h | h | h
  · subst h
    simp only [mul_zero, zero_div, Patch.sentBack_zero] at h0
    linarith [midB_pos hk' hl hγ' hD]
  · subst h
    rw [fam_sentBack_eq hn hsc hκ hl (by linarith),
      show 2 * eMid (kEff n sc κ) lam (γ / 2) / 2 = eMid (kEff n sc κ) lam (γ / 2) by ring] at h0
    exact absurd h0 (lt_irrefl _)
  · rw [h]

/-! ## 6. Two cells: every resting state is level (statement 8) -/

/-- The inequality behind the two-cell case, in square roots `s = √x`, `t = √y`. -/
theorem two_ineq_st {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    s ^ 2 * ((s ^ 2 + t ^ 2) / 2 / ((s ^ 2 + t ^ 2) / 2 + 1) + t ^ 2 / (t ^ 2 + 1)) ^ 2 ≤
      t ^ 2 * (s ^ 2 / (s ^ 2 + 1) + (s ^ 2 + t ^ 2) / 2 / ((s ^ 2 + t ^ 2) / 2 + 1)) ^ 2 := by
  have ht : 0 ≤ t := hs.trans hst
  set m := (s ^ 2 + t ^ 2) / 2 with hm
  have hm0 : 0 ≤ m := by positivity
  clear_value m
  have e1 : m / (m + 1) + t ^ 2 / (t ^ 2 + 1) = (m + t ^ 2 + 2 * m * t ^ 2) / ((m + 1) * (t ^ 2 + 1)) := by
    field_simp; ring
  have e2 : s ^ 2 / (s ^ 2 + 1) + m / (m + 1) = (s ^ 2 + m + 2 * s ^ 2 * m) / ((s ^ 2 + 1) * (m + 1)) := by
    field_simp; ring
  rw [e1, e2, div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hQ : 0 ≤ (t - s) ^ 2 / 2 + (t - s) ^ 2 * (t ^ 2 + s * t + s ^ 2) / 2 +
      2 * s ^ 2 * t ^ 2 + s ^ 2 * t ^ 4 + s ^ 4 * t ^ 2 := by positivity
  have hD : s * (1 + s ^ 2) * (m + t ^ 2 + 2 * m * t ^ 2) ≤
      t * (1 + t ^ 2) * (s ^ 2 + m + 2 * s ^ 2 * m) := by
    have hid : t * (1 + t ^ 2) * (s ^ 2 + m + 2 * s ^ 2 * m) -
        s * (1 + s ^ 2) * (m + t ^ 2 + 2 * m * t ^ 2) =
        (t - s) * ((t - s) ^ 2 / 2 + (t - s) ^ 2 * (t ^ 2 + s * t + s ^ 2) / 2 +
          2 * s ^ 2 * t ^ 2 + s ^ 2 * t ^ 4 + s ^ 4 * t ^ 2) := by
      rw [hm]; ring
    nlinarith [mul_nonneg (sub_nonneg.2 hst) hQ]
  have h0 : 0 ≤ s * (1 + s ^ 2) * (m + t ^ 2 + 2 * m * t ^ 2) := by positivity
  have hsq := mul_self_le_mul_self h0 hD
  have := mul_le_mul_of_nonneg_right hsq (sq_nonneg (m + 1))
  nlinarith [this]

/-- The inequality behind the two-cell case: for `0 ≤ x ≤ y`, with `m = (x + y)/2` and
`h b = b/(1 + b)`, `x (h m + h y)² ≤ y (h x + h m)²`. -/
theorem two_ineq {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * ((x + y) / 2 / ((x + y) / 2 + 1) + y / (y + 1)) ^ 2 ≤
      y * (x / (x + 1) + (x + y) / 2 / ((x + y) / 2 + 1)) ^ 2 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ x = s ^ 2 := ⟨√x, Real.sqrt_nonneg _, (Real.sq_sqrt hx).symm⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ y = t ^ 2 :=
    ⟨√y, Real.sqrt_nonneg _, (Real.sq_sqrt (hx.trans hxy)).symm⟩
  have hst : s ≤ t := by nlinarith
  exact two_ineq_st hs hst

/-- **The two-cell surface equation has no solution with two different patch numbers.** -/
theorem two_key {κ' : ℝ} (hκ' : 0 < κ') (hl : 0 < lam) (hγ : 0 < γ) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x < y)
    (hX : x = famBack κ' lam ((answer γ x + answer γ ((x + y) / 2)) / 4))
    (hY : y = famBack κ' lam ((answer γ ((x + y) / 2) + answer γ y) / 4)) : False := by
  set m := (x + y) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  set a := (answer γ x + answer γ m) / 4 with ha
  set b := (answer γ m + answer γ y) / 4 with hb
  have hy : 0 ≤ y := by linarith
  have ha0 : 0 < a := by
    have : 0 < answer γ m := by rw [answer_of_pos hm0.le]; positivity
    have := answer_nonneg hγ.le x
    rw [ha]; linarith
  have hb0 : 0 ≤ b := by
    have := answer_nonneg hγ.le m; have := answer_nonneg hγ.le y
    rw [hb]; linarith
  have hab : a < b := by
    by_contra hle; push Not at hle
    have := famBack_mono hκ' hl hb0 hle
    rw [← hX, ← hY] at this; linarith
  have hxpos : 0 < x := by rw [hX]; exact famBack_pos hκ' hl ha0
  have hypos : 0 < y := by linarith
  have E1 : x * (κ' * a + lam) = κ' * a ^ 2 := by
    rw [famBack_eq] at hX
    have : 0 < κ' * a + lam := by positivity
    rw [hX]; field_simp
  have E2 : y * (κ' * b + lam) = κ' * b ^ 2 := by
    rw [famBack_eq] at hY
    have : 0 < κ' * b + lam := by positivity
    rw [hY]; field_simp
  have key : κ' * (x * b ^ 2 - y * a ^ 2) = κ' * (x * y * (b - a)) := by
    linear_combination y * E1 - x * E2
  have key' : x * b ^ 2 - y * a ^ 2 = x * y * (b - a) := mul_left_cancel₀ hκ'.ne' key
  have hpos : y * a ^ 2 < x * b ^ 2 := by
    have : 0 < x * y * (b - a) := by have := sub_pos.2 hab; positivity
    linarith
  -- the answers in closed form
  have hA : a = γ * (x / (x + 1) + m / (m + 1)) / 4 := by
    rw [ha, answer_of_pos hx, answer_of_pos hm0.le]; ring
  have hB : b = γ * (m / (m + 1) + y / (y + 1)) / 4 := by
    rw [hb, answer_of_pos hm0.le, answer_of_pos hy]; ring
  have hI := two_ineq hx hxy.le
  rw [← hm] at hI
  rw [hA, hB] at hpos
  have : y * (γ * (x / (x + 1) + m / (m + 1)) / 4) ^ 2 =
      γ ^ 2 / 16 * (y * (x / (x + 1) + m / (m + 1)) ^ 2) := by ring
  have h2 : x * (γ * (m / (m + 1) + y / (y + 1)) / 4) ^ 2 =
      γ ^ 2 / 16 * (x * (m / (m + 1) + y / (y + 1)) ^ 2) := by ring
  rw [this, h2] at hpos
  have hg2 : 0 < γ ^ 2 / 16 := by positivity
  have := (mul_lt_mul_iff_of_pos_left hg2).1 hpos
  linarith

/-- **Statement 8: on two cells every resting state of the cone with the family's stores is
level**, at every gain, loss, uptake and scale. -/
theorem two_cells_level (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 < γ)
    {e : ConeSwitch.Place 2 → ℝ}
    (hfix : (coneSys 2 (1 / 2) sc (famPatch hκ hl) (answer γ)).sendMap e = e) :
    ∃ u, e = fun _ => u := by
  rw [level_iff_patch_level sc _ _ hfix]
  have hk' := kEff_pos (n := 2) (by norm_num) hsc hκ
  have hP := fam_profile (by norm_num) hsc hκ hl hγ.le hfix
  set B := patchNum 2 sc (famPatch hκ hl) (answer γ) e with hBdef
  have hB0 : ∀ k, 0 ≤ B k := fun k => patchNum_nonneg hsc _ _ e k
  have e4 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
  have h0 : B 0 = famBack (kEff 2 sc κ) lam ((answer γ (B 0) + answer γ ((B 0 + B 1) / 2)) / 4) := by
    conv_lhs => rw [hP 0]
    rw [Fin.sum_univ_two, e4, show (B 0 + B 0) / 2 = B 0 by ring]
  have h1 : B 1 = famBack (kEff 2 sc κ) lam ((answer γ ((B 0 + B 1) / 2) + answer γ (B 1)) / 4) := by
    conv_lhs => rw [hP 1]
    rw [Fin.sum_univ_two, e4, show (B 1 + B 1) / 2 = B 1 by ring,
      show (B 1 + B 0) / 2 = (B 0 + B 1) / 2 by ring]
  rcases lt_trichotomy (B 0) (B 1) with h | h | h
  · exact (two_key hk' hl hγ (hB0 0) h h0 h1).elim
  · refine ⟨B 0, funext fun k => ?_⟩
    fin_cases k
    · rfl
    · exact h.symm
  · refine (two_key hk' hl hγ (hB0 1) h ?_ ?_).elim
    · rw [show (B 1 + B 0) / 2 = (B 0 + B 1) / 2 by ring, add_comm (answer γ (B 1))]; exact h1
    · rw [show (B 1 + B 0) / 2 = (B 0 + B 1) / 2 by ring, add_comm (answer γ ((B 0 + B 1) / 2))]
      exact h0

/-! ## 7. By symmetry there are many (statement 4) -/

/-- **Statement 4: the surface map commutes with every permutation of the cells.** -/
theorem surf_perm (sc : ℝ) (P : Patch) (g : ℝ → ℝ) (B : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    surf n sc P g (B ∘ σ) = surf n sc P g B ∘ σ := by
  funext k
  simp only [surf, Function.comp_apply]
  congr 3
  exact Equiv.sum_comp σ (fun l => g ((B (σ k) + B l) / 2))

/-- **Statement 4: a resting state's profile rearranged by any permutation of the cells gives a
resting state.** -/
theorem fixed_perm (sc : ℝ) (P : Patch) (g : ℝ → ℝ) {B : Fin n → ℝ}
    (hB : surf n sc P g B = B) (σ : Equiv.Perm (Fin n)) :
    (coneSys n (1 / 2) sc P g).sendMap (liftB g (B ∘ σ)) = liftB g (B ∘ σ) :=
  fixed_of_surface sc P g (by rw [surf_perm, hB])

/-! ## 8. A resting state that is not level, in exact numbers (statement 3) -/

theorem exK_pos : (0 : ℝ) < 1 := one_pos

theorem exLam_pos : (0 : ℝ) < 120 / 7 := by norm_num

/-- ADDED candidate encoding, adopts nothing. The example's profile on four cells: three patches at
`1/35`, one at `1/14`. -/
def exB : Fin 4 → ℝ := ![1 / 35, 1 / 35, 1 / 35, 1 / 14]

/-- ADDED candidate encoding, adopts nothing. The example's sending: `liftB` of the profile under
the answer with gain `480/11`. -/
def exE : ConeSwitch.Place 4 → ℝ := liftB (answer (480 / 11)) exB

theorem exA1 : answer (480 / 11) (1 / 35) = 40 / 33 := by
  rw [answer_of_pos (by norm_num)]; norm_num

theorem exA2 : answer (480 / 11) (1 / 20) = 160 / 77 := by
  rw [answer_of_pos (by norm_num)]; norm_num

theorem exA3 : answer (480 / 11) (1 / 14) = 32 / 11 := by
  rw [answer_of_pos (by norm_num)]; norm_num

theorem exBack1 : (famPatch exK_pos exLam_pos).sentBack (5 / 7) = 1 / 35 := by
  rw [ObeliskV1.StoresRoundTheAxis.fam_sentBack exK_pos exLam_pos (by norm_num)]; norm_num

theorem exBack2 : (famPatch exK_pos exLam_pos).sentBack (8 / 7) = 1 / 14 := by
  rw [ObeliskV1.StoresRoundTheAxis.fam_sentBack exK_pos exLam_pos (by norm_num)]; norm_num

/-- **The example's profile solves the surface equation** (four cells, `sc = 1/4`, `κ = 1`,
`λ = 120/7`, `γ = 480/11`). -/
theorem ex_surf : surf 4 (1 / 4) (famPatch exK_pos exLam_pos) (answer (480 / 11)) exB = exB := by
  funext k
  unfold surf
  rw [Fin.sum_univ_four]
  fin_cases k <;>
    simp only [exB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons] <;>
    norm_num [exA1, exA2, exA3, exBack1, exBack2]

/-- **Statement 3: the example is a resting state of the whole cone**, a fixed point of its send
map. -/
theorem ex_fixed :
    (coneSys 4 (1 / 2) (1 / 4) (famPatch exK_pos exLam_pos) (answer (480 / 11))).sendMap exE =
      exE :=
  fixed_of_surface _ _ _ ex_surf

/-- **Statement 3: the example is not level**: the place casting both arms onto cell `0` sends
`40/33`, the place casting both arms onto cell `3` sends `32/11`. -/
theorem ex_not_level : ¬ ∃ u, exE = fun _ => u := by
  rintro ⟨u, hu⟩
  have h0 := congrFun hu (pl 0 0)
  have h3 := congrFun hu (pl 3 3)
  simp only [exE, liftB_pl] at h0 h3
  norm_num [exB, exA1, exA3] at h0 h3
  linarith

/-- The sendings of the example: `40/33` at places with both cells low, `160/77` at places with
one cell high, `32/11` at the place with both cells high. -/
theorem ex_sendings : exE (pl 0 0) = 40 / 33 ∧ exE (pl 3 0) = 160 / 77 ∧ exE (pl 3 3) = 32 / 11 := by
  simp only [exE, liftB_pl]
  norm_num [exB, exA1, exA2, exA3]

theorem ex_kEff : kEff 4 (1 / 4) 1 = 1 := by unfold kEff; norm_num

/-- **The example is above the fold** (C-058 item 3's condition with `κ' = sc n κ = 1`). -/
theorem ex_above_fold :
    2 ≤ (480 / 11 : ℝ) ∧ 4 * (120 / 7) / kEff 4 (1 / 4) 1 < ((480 / 11) / 2 - 1) ^ 2 := by
  rw [ex_kEff]; norm_num

/-- **Where the example sits: its middle and upper level states.** With `κ' = 1`, `λ = 120/7`,
`γ' = 240/11`, the family's middle sending lies strictly between `20/33` and `80/77` and its upper
sending is above `16/11`. So the low sendings `40/33` lie below the middle level sending
`2 e_mid`, the mixed `160/77` and high `32/11` above it, all below `2 e_up`. -/
theorem ex_eMid_bounds :
    20 / 33 < eMid 1 (120 / 7) (240 / 11) ∧ eMid 1 (120 / 7) (240 / 11) < 80 / 77 ∧
      16 / 11 < eUp 1 (120 / 7) (240 / 11) := by
  have hD : 4 * (120 / 7 : ℝ) / 1 < ((240 / 11 : ℝ) - 1) ^ 2 := by norm_num
  have hq := quad_factor one_pos exLam_pos hD
  obtain ⟨hm, hmu⟩ := fold_facts one_pos exLam_pos (by norm_num) hD
  have hup : (240 / 11 - 1) / 2 ≤ eUp 1 (120 / 7) (240 / 11) := by
    unfold eUp; have := Real.sqrt_nonneg ((240 / 11 - 1) ^ 2 - 4 * (120 / 7) / (1 : ℝ))
    unfold foldQ; linarith
  have q1 := hq (20 / 33)
  have q2 := hq (80 / 77)
  have q3 := hq (16 / 11)
  norm_num at q1 q2 q3
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- **Where the example's patch numbers sit**: the low one `1/35` is below the middle level state's
patch number, the high one `1/14` above it and below the upper level state's. -/
theorem ex_positions :
    exB 0 < midB 1 (120 / 7) (240 / 11) ∧ midB 1 (120 / 7) (240 / 11) < exB 3 ∧
      exB 3 < upB 1 (120 / 7) (240 / 11) := by
  have hD : 4 * (120 / 7 : ℝ) / 1 < ((240 / 11 : ℝ) - 1) ^ 2 := by norm_num
  have hγ1 : (1 : ℝ) ≤ 240 / 11 := by norm_num
  obtain ⟨b1, b2, b3⟩ := ex_eMid_bounds
  have hmB := midB_pos one_pos exLam_pos hγ1 hD
  have huB : 0 ≤ upB 1 (120 / 7) (240 / 11) :=
    famBack_nonneg one_pos exLam_pos (by linarith [(fold_facts one_pos exLam_pos hγ1 hD).1,
      (fold_facts one_pos exLam_pos hγ1 hD).2])
  have am := answer_midB one_pos exLam_pos hγ1 hD
  have au := answer_upB one_pos exLam_pos hγ1 hD
  have aL : answer (240 / 11) (1 / 35) = 20 / 33 := by rw [answer_of_pos (by norm_num)]; norm_num
  have aH : answer (240 / 11) (1 / 14) = 16 / 11 := by rw [answer_of_pos (by norm_num)]; norm_num
  have hγ : (0 : ℝ) < 240 / 11 := by norm_num
  simp only [exB, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩
  · exact answer_lt_answer hγ (by norm_num) hmB.le (by rw [aL, am]; exact b1)
  · exact answer_lt_answer hγ hmB.le (by norm_num) (by rw [aH, am]; linarith)
  · exact answer_lt_answer hγ (by norm_num) huB (by rw [aH, au]; exact b3)

/-! ## 9. The example's arrangements: four distinct resting states (statement 4) -/

/-- ADDED candidate encoding, adopts nothing. The profile with the high patch at cell `c`. -/
def exBc (c : Fin 4) : Fin 4 → ℝ := fun k => if k = c then 1 / 14 else 1 / 35

theorem exBc_eq (c : Fin 4) : exBc c = exB ∘ Equiv.swap c 3 := by
  funext k
  fin_cases c <;> fin_cases k <;> simp [exBc, exB, Equiv.swap_apply_def]

/-- **Statement 4 for the example: four distinct resting states that are not level**, one for each
cell carrying the high patch number. -/
theorem ex_four :
    (∀ c, (coneSys 4 (1 / 2) (1 / 4) (famPatch exK_pos exLam_pos) (answer (480 / 11))).sendMap
        (liftB (answer (480 / 11)) (exBc c)) = liftB (answer (480 / 11)) (exBc c)) ∧
      Function.Injective (fun c => liftB (answer (480 / 11)) (exBc c)) ∧
      ∀ c, ¬ ∃ u, liftB (answer (480 / 11)) (exBc c) = fun _ => u := by
  have hsurf : ∀ c, surf 4 (1 / 4) (famPatch exK_pos exLam_pos) (answer (480 / 11)) (exBc c) =
      exBc c := fun c => by rw [exBc_eq, surf_perm, ex_surf]
  refine ⟨fun c => fixed_of_surface _ _ _ (hsurf c), fun c d h => ?_, fun c => ?_⟩
  · have hc := surface_unique (1 / 4) (famPatch exK_pos exLam_pos) (answer (480 / 11)) rfl (hsurf c)
    have hd := surface_unique (1 / 4) (famPatch exK_pos exLam_pos) (answer (480 / 11)) rfl (hsurf d)
    simp only at h
    rw [h] at hc
    have := congrFun (hc.trans hd.symm) c
    by_contra hne
    simp [exBc] at this
    exact hne this
  · rintro ⟨u, hu⟩
    have hfix := fixed_of_surface (1 / 4) (famPatch exK_pos exLam_pos) (answer (480 / 11)) (hsurf c)
    rw [hu] at hfix
    obtain ⟨b, hb⟩ := (level_iff_patch_level _ _ _ hfix).1 ⟨u, rfl⟩
    have hc := surface_unique (1 / 4) (famPatch exK_pos exLam_pos) (answer (480 / 11)) hu.symm
      (hsurf c)
    rw [hb] at hc
    have h1 := congrFun hc c
    have h2 := congrFun hc (c + 1)
    have hne : c + 1 ≠ c := by fin_cases c <;> decide
    simp [exBc, hne] at h1 h2
    norm_num [← h1] at h2

/-! ## 10. The linear part at a level state (statement 7) -/

/-- The answer's shape `x/(x + 1)` without its gain (C-049's answer is `γ` times this on
non-negative returns). -/
def hyp1 (x : ℝ) : ℝ := x / (x + 1)

theorem hasDerivAt_hyp1 {x : ℝ} (hx : 0 ≤ x) : HasDerivAt hyp1 (1 / (x + 1) ^ 2) x := by
  have hne : x + 1 ≠ 0 := by positivity
  have h := (hasDerivAt_id' x).div ((hasDerivAt_id' x).add_const 1) hne
  have hf : hyp1 = fun y => y / (y + 1) := rfl
  rw [hf]
  convert h using 1
  field_simp
  ring

/-- The slope of `famBack`: `κ' a (κ' a + 2λ) / (κ' a + λ)²`. -/
def famBackD (κ' lam a : ℝ) : ℝ := κ' * a * (κ' * a + 2 * lam) / (κ' * a + lam) ^ 2

theorem hasDerivAt_famBack {κ' : ℝ} (hκ' : 0 < κ') (hl : 0 < lam) {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (famBack κ' lam) (famBackD κ' lam a) a := by
  have hd : κ' * a + lam ≠ 0 := by positivity
  have h := ((hasDerivAt_pow 2 a).const_mul κ').div
    (((hasDerivAt_id' a).const_mul κ').add_const lam) hd
  have hf : famBack κ' lam = fun y => κ' * y ^ 2 / (κ' * y + lam) := funext famBack_eq
  rw [hf]
  convert h using 1
  unfold famBackD
  field_simp
  push_cast
  ring

/-- ADDED candidate encoding, adopts nothing. The family's surface map written with the smooth
answer `γ x/(x + 1)` (it agrees with `surf` on non-negative profiles: `surf_eq_surfF`). -/
def surfF (n : ℕ) (κ' lam γ : ℝ) (B : Fin n → ℝ) (k : Fin n) : ℝ :=
  famBack κ' lam ((∑ l, γ * hyp1 ((B k + B l) / 2)) / (2 * n))

theorem surf_eq_surfF (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ)
    {B : Fin n → ℝ} (hB : ∀ k, 0 ≤ B k) (k : Fin n) :
    surf n sc (famPatch hκ hl) (answer γ) B k = surfF n (kEff n sc κ) lam γ B k := by
  rw [fam_surf hn hsc hκ hl hγ, surfF]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [answer_of_pos (by have := hB k; have := hB l; positivity), hyp1, mul_div_assoc]

/-- **Statement 7: the linear part of the surface map at a level profile `b`.** Along the line
`b + t v`, the surface map at cell `k` has derivative `(s/2) (v k + (Σ_l v l)/n)` at `t = 0`, with
`s = famBackD κ' λ (γ hyp1 b / 2) · γ/(b + 1)² / 2`, the slope of the level map
`b ↦ famBack κ' λ (answer (γ/2) b)` at `b`. -/
theorem surfF_hasDerivAt (hn : 0 < n) {κ' : ℝ} (hκ' : 0 < κ') (hl : 0 < lam) (hγ : 0 ≤ γ)
    {b : ℝ} (hb : 0 ≤ b) (v : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun t => surfF n κ' lam γ (fun i => b + t * v i) k)
      (famBackD κ' lam (γ * hyp1 b / 2) * (γ / (b + 1) ^ 2) / 2 / 2 *
        (v k + (∑ l, v l) / n)) 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hin : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun t : ℝ => γ * hyp1 ((b + t * v k + (b + t * v l)) / 2))
        (γ * (1 / (b + 1) ^ 2 * ((v k + v l) / 2))) 0 := by
    intro l _
    have h1 : HasDerivAt (fun t : ℝ => (b + t * v k + (b + t * v l)) / 2) ((v k + v l) / 2) 0 := by
      have := ((((hasDerivAt_id' (0 : ℝ)).mul_const (v k)).const_add b).add
        (((hasDerivAt_id' (0 : ℝ)).mul_const (v l)).const_add b)).div_const 2
      convert this using 1; ring
    have h2 : HasDerivAt hyp1 (1 / (b + 1) ^ 2) ((b + 0 * v k + (b + 0 * v l)) / 2) := by
      rw [show (b + 0 * v k + (b + 0 * v l)) / 2 = b by ring]; exact hasDerivAt_hyp1 hb
    exact (HasDerivAt.comp (h := fun t : ℝ => (b + t * v k + (b + t * v l)) / 2) (0 : ℝ)
      h2 h1).const_mul γ
  have hsum := (HasDerivAt.fun_sum hin).div_const (2 * n)
  have ha0 : (∑ l : Fin n, γ * hyp1 ((b + 0 * v k + (b + 0 * v l)) / 2)) / (2 * n) =
      γ * hyp1 b / 2 := by
    rw [show (fun l : Fin n => γ * hyp1 ((b + 0 * v k + (b + 0 * v l)) / 2)) = fun _ => γ * hyp1 b
      from funext fun l => by rw [show (b + 0 * v k + (b + 0 * v l)) / 2 = b by ring]]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hab : 0 ≤ γ * hyp1 b / 2 := by unfold hyp1; positivity
  have hF : HasDerivAt (famBack κ' lam) (famBackD κ' lam (γ * hyp1 b / 2))
      ((∑ l : Fin n, γ * hyp1 ((b + 0 * v k + (b + 0 * v l)) / 2)) / (2 * n)) := by
    rw [ha0]; exact hasDerivAt_famBack hκ' hl hab
  have h := HasDerivAt.comp
    (h := fun t : ℝ => (∑ l : Fin n, γ * hyp1 ((b + t * v k + (b + t * v l)) / 2)) / (2 * n))
    (0 : ℝ) hF hsum
  unfold surfF
  convert h using 1
  · rfl
  have hs : ∑ l : Fin n, γ * (1 / (b + 1) ^ 2 * ((v k + v l) / 2)) =
      γ / (b + 1) ^ 2 / 2 * (n * v k + ∑ l, v l) := by
    have e : ∀ l, γ * (1 / (b + 1) ^ 2 * ((v k + v l) / 2)) =
        γ / (b + 1) ^ 2 / 2 * v k + γ / (b + 1) ^ 2 / 2 * v l := fun l => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hs]
  field_simp

/-- **Statement 7, level patterns: the linear part multiplies them by `s`.** -/
theorem surfF_deriv_level (hn : 0 < n) {κ' : ℝ} (hκ' : 0 < κ') (hl : 0 < lam) (hγ : 0 ≤ γ)
    {b : ℝ} (hb : 0 ≤ b) (k : Fin n) :
    HasDerivAt (fun t => surfF n κ' lam γ (fun _ => b + t * 1) k)
      (famBackD κ' lam (γ * hyp1 b / 2) * (γ / (b + 1) ^ 2) / 2) 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  convert surfF_hasDerivAt hn hκ' hl hγ hb (fun _ => 1) k using 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Statement 7, patterns of zero sum: the linear part multiplies them by `s/2`.** -/
theorem surfF_deriv_zeroSum (hn : 0 < n) {κ' : ℝ} (hκ' : 0 < κ') (hl : 0 < lam) (hγ : 0 ≤ γ)
    {b : ℝ} (hb : 0 ≤ b) {v : Fin n → ℝ} (hv : ∑ l, v l = 0) (k : Fin n) :
    HasDerivAt (fun t => surfF n κ' lam γ (fun i => b + t * v i) k)
      (famBackD κ' lam (γ * hyp1 b / 2) * (γ / (b + 1) ^ 2) / 2 / 2 * v k) 0 := by
  convert surfF_hasDerivAt hn hκ' hl hγ hb v k using 1
  rw [hv]; ring

/-- **Statement 7 for the cone's own surface map**: at a level profile `b > 0` the derivative of
`surf` along `b + t v` is the same, `(s/2) (v k + (Σ_l v l)/n)`, with `κ' = sc n κ`. -/
theorem surf_hasDerivAt (hn : 0 < n) (hsc : 0 < sc) (hκ : 0 < κ) (hl : 0 < lam) (hγ : 0 ≤ γ)
    {b : ℝ} (hb : 0 < b) (v : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun t => surf n sc (famPatch hκ hl) (answer γ) (fun i => b + t * v i) k)
      (famBackD (kEff n sc κ) lam (γ * hyp1 b / 2) * (γ / (b + 1) ^ 2) / 2 / 2 *
        (v k + (∑ l, v l) / n)) 0 := by
  refine (surfF_hasDerivAt hn (kEff_pos hn hsc hκ) hl hγ hb.le v k).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 < b + t * v i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous fun t : ℝ => b + t * v i := by fun_prop
    exact hc.continuousAt.eventually_const_lt (by simpa using hb)
  filter_upwards [hev] with t ht
  exact surf_eq_surfF hn hsc hκ hl hγ (fun i => (ht i).le) k

end

end ObeliskV1.ConeFolds
