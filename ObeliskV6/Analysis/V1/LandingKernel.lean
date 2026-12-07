import Mathlib
import ObeliskV6.Analysis.V1.ConeSwitch
import ObeliskV6.Analysis.V1.AnyMedium
import ObeliskV6.Analysis.V1.CheckWavesInsideCone

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/LandingKernel.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# What the landing keeps and what it destroys (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #184**. Brief and results: `records/runs/20261112-landing-kernel/brief.md`,
`records/runs/20261112-landing-kernel/RESULTS.md`. Outside the build root (not imported by
`Obelisk.lean`): build with `lake build ObeliskV1.LandingKernel`; axioms in
`check/LandingKernelAxioms.lean`. No existing module is changed.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding of
the brief's statements on C-057's lattice of places (`ConeSwitch.Place n`: pairs of surface cells
`(i, j)` with `j ≤ i`, `i` the down cell, `j` the across cell). Nothing here is read as, or
measures, activation. No meaning is proposed for any held item. Whether arrivals add is not
decided here: the two readings told apart (sections 1 to 4) and the added arrivals (section 5) are
the two cases, each stated on its own. No definition is motivated by Canonicle or any other
application.

*Note 2026-11-13 (agent-written; head session `b7231f99`, tracker #211; docstring only, no statement
or proof changed):* Will has since answered that the surface adds up what arrives by the two arms
(W-097, TC-040), so section 5 is the theory's case; sections 1 to 4 stay stated as they are, for a
surface that tells the two arms apart.

Coordinates. A place `z` has down cell `z.1.1` and across cell `z.1.2` in `Fin n`. The hand-off
brief's `(ac, dn)` with `1 ≤ ac ≤ dn ≤ N` is `(z.1.2 + 1, z.1.1 + 1)` with `N = n`. A unit square
is named by a place `w` of the smaller lattice `Place (n - 2)`, with `a = w.1.1`, `b = w.1.2`
(`b ≤ a ≤ n - 3`); its corners, in loop order, are `(a+1, b+1)`, `(a+2, b+1)`, `(a+2, b)`,
`(a+1, b)` (down cell, across cell), i.e. the brief's `(i, j)`, `(i+1, j)`, `(i+1, j-1)`,
`(i, j-1)` with `i = a + 1`, `j = b + 1`, `1 ≤ j ≤ i ≤ n - 2`. Its pattern is `+1, -1, +1, -1` on
them in that order.
-/

namespace ObeliskV1.LandingKernel

open Finset ObeliskV1.ConeSwitch

noncomputable section

variable {n : ℕ}

/-! ## 0. Tools: weighted sums as linear functionals, and the number of places -/

/-- A tool only. The linear functional `e ↦ Σ_z f z · e z` on patterns over the places. -/
def lin (f : ConeSwitch.Place n → ℝ) : (ConeSwitch.Place n → ℝ) →ₗ[ℝ] ℝ where
  toFun e := ∑ z, f z * e z
  map_add' e e' := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r e := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem lin_apply (f e : ConeSwitch.Place n → ℝ) : lin f e = ∑ z, f z * e z := rfl

theorem lin_single (f : ConeSwitch.Place n → ℝ) (c : ConeSwitch.Place n) (r : ℝ) : lin f (Pi.single c r) = f c * r := by
  rw [lin_apply, Finset.sum_eq_single c (fun z _ hz => by rw [Pi.single_eq_of_ne hz, mul_zero])
    (fun h => absurd (Finset.mem_univ c) h), Pi.single_eq_same]

theorem single_eq_smul (c : ConeSwitch.Place n) (r : ℝ) :
    (Pi.single c r : ConeSwitch.Place n → ℝ) = r • Pi.single c (1 : ℝ) := by
  ext z; simp [Pi.single_apply]

/-- The number of places: `2 · #places = n (n + 1)`. -/
theorem card_place (n : ℕ) : 2 * Fintype.card (ConeSwitch.Place n) = n * (n + 1) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ i : Fin n, (∑ j : Fin n, if j ≤ i then 1 else 0) = (i : ℕ) + 1 := by
    intro i
    rw [Finset.sum_boole]
    have : (univ.filter (fun j : Fin n => j ≤ i)) = Iic i := by ext j; simp
    rw [this, Fin.card_Iic]
    simp
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) n]
  clear h
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-! ## 1. The two readings and the unit squares -/

/-- ADDED candidate encoding, adopts nothing. The down reading at cell `k` as a functional: the sum
over the places whose down cell is `k`. -/
def dnL (k : Fin n) : (ConeSwitch.Place n → ℝ) →ₗ[ℝ] ℝ := lin fun z => if z.1.1 = k then 1 else 0

/-- ADDED candidate encoding, adopts nothing. The across reading at cell `k`: the sum over the
places whose across cell is `k`. -/
def acL (k : Fin n) : (ConeSwitch.Place n → ℝ) →ₗ[ℝ] ℝ := lin fun z => if z.1.2 = k then 1 else 0

/-- ADDED candidate encoding, adopts nothing. The landing with headings told apart: a pattern goes
to its down readings and its across readings, `2n` numbers. -/
def readings : (ConeSwitch.Place n → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
  (LinearMap.pi fun k => dnL k).prod (LinearMap.pi fun k => acL k)

theorem mem_ker_readings (e : ConeSwitch.Place n → ℝ) :
    e ∈ LinearMap.ker (readings (n := n)) ↔ (∀ k, dnL k e = 0) ∧ ∀ k, acL k e = 0 := by
  simp [readings, LinearMap.mem_ker, funext_iff]

theorem dnL_apply (k : Fin n) (e : ConeSwitch.Place n → ℝ) :
    dnL k e = ∑ z, if z.1.1 = k then e z else 0 := by
  rw [dnL, lin_apply]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp

theorem acL_apply (k : Fin n) (e : ConeSwitch.Place n → ℝ) :
    acL k e = ∑ z, if z.1.2 = k then e z else 0 := by
  rw [acL, lin_apply]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp

section squares
variable (w : ConeSwitch.Place (n - 2))

theorem w_lt (w : ConeSwitch.Place (n - 2)) : (w.1.1 : ℕ) + 2 < n := by
  have := w.1.1.isLt; omega

theorem w_le (w : ConeSwitch.Place (n - 2)) : (w.1.2 : ℕ) ≤ w.1.1 := w.2

/-- The first corner `(a+1, b+1)` of the unit square named by `w = (a, b)`. -/
def c0 : ConeSwitch.Place n :=
  ⟨(⟨w.1.1 + 1, by have := w_lt w; omega⟩, ⟨w.1.2 + 1, by have := w_lt w; have := w_le w; omega⟩),
    by rw [Fin.mk_le_mk]; have := w_le w; omega⟩
/-- The second corner `(a+2, b+1)`. -/
def c1 : ConeSwitch.Place n :=
  ⟨(⟨w.1.1 + 2, w_lt w⟩, ⟨w.1.2 + 1, by have := w_lt w; have := w_le w; omega⟩),
    by rw [Fin.mk_le_mk]; have := w_le w; omega⟩
/-- The third corner `(a+2, b)`. -/
def c2 : ConeSwitch.Place n :=
  ⟨(⟨w.1.1 + 2, w_lt w⟩, ⟨w.1.2, by have := w_lt w; have := w_le w; omega⟩),
    by rw [Fin.mk_le_mk]; have := w_le w; omega⟩
/-- The fourth corner `(a+1, b)`. -/
def c3 : ConeSwitch.Place n :=
  ⟨(⟨w.1.1 + 1, by have := w_lt w; omega⟩, ⟨w.1.2, by have := w_lt w; have := w_le w; omega⟩),
    by rw [Fin.mk_le_mk]; have := w_le w; omega⟩

/-- ADDED candidate encoding, adopts nothing. The unit-square pattern: `+1, -1, +1, -1` on the
corners `(a+1, b+1)`, `(a+2, b+1)`, `(a+2, b)`, `(a+1, b)`. -/
def sq : ConeSwitch.Place n → ℝ :=
  Pi.single (c0 w) 1 - Pi.single (c1 w) 1 + Pi.single (c2 w) 1 - Pi.single (c3 w) 1

theorem lin_sq (f : ConeSwitch.Place n → ℝ) :
    lin f (sq w) = f (c0 w) - f (c1 w) + f (c2 w) - f (c3 w) := by
  simp only [sq, map_sub, map_add, lin_single, mul_one]

end squares

/-- **Statement 1. Every unit-square pattern is unseen:** both readings vanish at every cell. -/
theorem sq_dn (w : ConeSwitch.Place (n - 2)) (k : Fin n) : dnL k (sq w) = 0 := by
  rw [dnL, lin_sq]; simp only [c0, c1, c2, c3, Fin.ext_iff]
  split_ifs <;> norm_num

theorem sq_ac (w : ConeSwitch.Place (n - 2)) (k : Fin n) : acL k (sq w) = 0 := by
  rw [acL, lin_sq]; simp only [c0, c1, c2, c3, Fin.ext_iff]
  split_ifs <;> norm_num

theorem sq_mem_ker (w : ConeSwitch.Place (n - 2)) : sq w ∈ LinearMap.ker (readings (n := n)) :=
  (mem_ker_readings _).2 ⟨fun k => sq_dn w k, fun k => sq_ac w k⟩


/-! ## 2. Partial sums: the unit squares are independent and span the kernel -/

/-- A tool only. The partial sum over the places with down cell below `i` and across cell at
least `j` (as natural numbers). -/
def part (i j : ℕ) : (ConeSwitch.Place n → ℝ) →ₗ[ℝ] ℝ :=
  lin fun z => if (z.1.1 : ℕ) < i ∧ j ≤ (z.1.2 : ℕ) then 1 else 0

theorem ind_identity (a b a' b' : ℕ) :
    ((if a' < a + 1 ∧ b ≤ b' then 1 else 0) - (if a' < a ∧ b ≤ b' then 1 else 0)
      - (if a' < a + 1 ∧ b + 1 ≤ b' then 1 else 0) + (if a' < a ∧ b + 1 ≤ b' then 1 else 0) : ℝ)
      = if a' = a ∧ b' = b then 1 else 0 := by
  split_ifs <;> (try norm_num) <;> omega

/-- **Inversion.** Every pattern is the mixed difference of its partial sums. -/
theorem inversion (e : ConeSwitch.Place n → ℝ) (x : ConeSwitch.Place n) :
    e x = part (x.1.1 + 1) x.1.2 e - part x.1.1 x.1.2 e - part (x.1.1 + 1) (x.1.2 + 1) e
      + part x.1.1 (x.1.2 + 1) e := by
  simp only [part, lin_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← sub_mul,
    ← add_mul, ind_identity]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    rw [ite_eq_right_iff.mpr (fun h => ?_), zero_mul]
    obtain ⟨h1, h2⟩ := h
    exact absurd (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))) hz
  · intro h; exact absurd (Finset.mem_univ x) h

theorem ind_sq (a b a' b' : ℕ) :
    ((if a + 1 < a' + 2 ∧ b' + 1 ≤ b + 1 then 1 else 0) - (if a + 2 < a' + 2 ∧ b' + 1 ≤ b + 1 then 1 else 0)
      + (if a + 2 < a' + 2 ∧ b' + 1 ≤ b then 1 else 0) - (if a + 1 < a' + 2 ∧ b' + 1 ≤ b then 1 else 0) : ℝ)
      = if a' = a ∧ b' = b then 1 else 0 := by
  split_ifs <;> (try norm_num) <;> omega

/-- **Biorthogonality.** The partial sum at `(a'+2, b'+1)` reads `1` on the square `(a', b')` and
`0` on every other square. -/
theorem part_sq (w w' : ConeSwitch.Place (n - 2)) :
    part (w'.1.1 + 2) (w'.1.2 + 1) (sq w) = if w' = w then 1 else 0 := by
  rw [part, lin_sq]
  have hw : w' = w ↔ ((w'.1.1 : ℕ) = w.1.1 ∧ (w'.1.2 : ℕ) = w.1.2) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
  simp only [c0, c1, c2, c3, Fin.val_mk]
  simp only [hw]
  convert ind_sq (w.1.1 : ℕ) w.1.2 w'.1.1 w'.1.2 using 2 <;> congr

theorem part_zero (j : ℕ) (e : ConeSwitch.Place n → ℝ) : part 0 j e = 0 := by
  simp [part, lin_apply]

theorem part_le {i j : ℕ} (h : i ≤ j) (e : ConeSwitch.Place n → ℝ) : part i j e = 0 := by
  rw [part, lin_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [ite_eq_right_iff.mpr (fun h => ?_), zero_mul]
  obtain ⟨h1, h2⟩ := h
  have : (z.1.2 : ℕ) ≤ z.1.1 := z.2
  omega

theorem sum_fiber (P : Fin n → Prop) [DecidablePred P] (g : ConeSwitch.Place n → Fin n)
    (e : ConeSwitch.Place n → ℝ) :
    (∑ k, if P k then ∑ z, (if g z = k then e z else 0) else 0) = ∑ z, if P (g z) then e z else 0 := by
  calc (∑ k, if P k then ∑ z, (if g z = k then e z else 0) else 0)
      = ∑ k, ∑ z, (if g z = k then (if P k then e z else 0) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hP
        · exact Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
        · simp
    _ = ∑ z, ∑ k, (if g z = k then (if P k then e z else 0) else 0) := Finset.sum_comm
    _ = ∑ z, if P (g z) then e z else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_ite_eq]; simp

theorem part_j0 (i : ℕ) (e : ConeSwitch.Place n → ℝ) :
    part i 0 e = ∑ k : Fin n, if (k : ℕ) < i then dnL k e else 0 := by
  simp only [dnL_apply]
  rw [sum_fiber (fun k : Fin n => (k : ℕ) < i) (fun z => z.1.1) e, part, lin_apply]
  exact Finset.sum_congr rfl fun z _ => by simp

theorem part_in (j : ℕ) (e : ConeSwitch.Place n → ℝ) :
    part n j e = ∑ k : Fin n, if j ≤ (k : ℕ) then acL k e else 0 := by
  simp only [acL_apply]
  rw [sum_fiber (fun k : Fin n => j ≤ (k : ℕ)) (fun z => z.1.2) e, part, lin_apply]
  exact Finset.sum_congr rfl fun z _ => by simp

/-- A pattern with all readings zero and all square partial sums zero is zero. -/
theorem eq_zero_of_parts {e : ConeSwitch.Place n → ℝ} (he : e ∈ LinearMap.ker (readings (n := n)))
    (hp : ∀ w : ConeSwitch.Place (n - 2), part (w.1.1 + 2) (w.1.2 + 1) e = 0) : e = 0 := by
  rw [mem_ker_readings] at he
  have key : ∀ i j : ℕ, i ≤ n → part i j e = 0 := by
    intro i j hi
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [part_j0]; exact Finset.sum_eq_zero fun k _ => by rw [he.1 k]; simp
    rcases le_or_gt i j with hij | hij
    · exact part_le hij e
    rcases eq_or_lt_of_le hi with rfl | hin
    · rw [part_in]; exact Finset.sum_eq_zero fun k _ => by rw [he.2 k]; simp
    -- `1 ≤ j < i ≤ n - 1`: the partial sum of a square
    let w : ConeSwitch.Place (n - 2) := ⟨(⟨i - 2, by omega⟩, ⟨j - 1, by omega⟩),
      by rw [Fin.mk_le_mk]; omega⟩
    have := hp w
    simp only [w] at this
    rwa [show i - 2 + 2 = i by omega, show j - 1 + 1 = j by omega] at this
  funext x
  have hx : (x.1.1 : ℕ) < n := x.1.1.isLt
  rw [inversion e x, key _ _ (by omega), key _ _ (by omega), key _ _ (by omega),
    key _ _ (by omega)]
  simp

/-- **Statement 2. The unit-square patterns are linearly independent.** -/
theorem sq_linearIndependent : LinearIndependent ℝ (sq (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg w
  have := congrArg (part (n := n) (w.1.1 + 2) (w.1.2 + 1)) hg
  rw [map_sum, map_zero] at this
  simp only [map_smul, part_sq, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  exact this

/-- **Statement 3 (kernel). The kernel of the landing with headings told apart is exactly the span of
the unit-square patterns.** -/
theorem ker_readings : LinearMap.ker (readings (n := n)) = Submodule.span ℝ (Set.range sq) := by
  apply le_antisymm
  · intro e he
    set f := e - ∑ w, part (n := n) (w.1.1 + 2) (w.1.2 + 1) e • sq w with hf
    have hfk : f ∈ LinearMap.ker (readings (n := n)) :=
      Submodule.sub_mem _ he (Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (sq_mem_ker w))
    have hf0 : f = 0 := by
      refine eq_zero_of_parts hfk fun w' => ?_
      rw [hf, map_sub, map_sum]
      simp only [map_smul, part_sq, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]
    have : e = ∑ w, part (n := n) (w.1.1 + 2) (w.1.2 + 1) e • sq w := by
      rw [← sub_eq_zero]; exact hf0
    rw [this]
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact sq_mem_ker w

/-- The number of unit squares: `2 · #squares = (n - 1)(n - 2)`. -/
theorem card_squares (n : ℕ) : 2 * Fintype.card (ConeSwitch.Place (n - 2)) = (n - 2) * (n - 1) := by
  rw [card_place]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · congr 1; omega

/-- **The kernel's dimension** is the number of unit squares. -/
theorem finrank_ker_readings :
    Module.finrank ℝ (LinearMap.ker (readings (n := n))) = Fintype.card (ConeSwitch.Place (n - 2)) := by
  rw [ker_readings, finrank_span_eq_card sq_linearIndependent]

/-- **Statement 3 (rank). The landing with headings told apart sees `2n - 1` things** (`n ≥ 1`; for
`n = 0` both sides are `0`). -/
theorem finrank_range_readings :
    Module.finrank ℝ (LinearMap.range (readings (n := n))) = 2 * n - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (readings (n := n))
  rw [finrank_ker_readings, Module.finrank_fintype_fun_eq_card] at h
  have h1 := card_place n
  have h2 := card_squares n
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp_all
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel] at h h2
    have h3 : 2 * Fintype.card (ConeSwitch.Place (m + 2))
        = 2 * Fintype.card (ConeSwitch.Place m) + 2 * (2 * (m + 2) - 1) := by
      rw [h1, h2]; rw [show m + 2 - 1 = m + 1 by omega]
      rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega]; ring
    omega


/-- **Statement 3 (the count destroyed).** `2 · dim(kernel) = (n - 1)(n - 2)`. -/
theorem two_mul_finrank_ker_readings :
    2 * Module.finrank ℝ (LinearMap.ker (readings (n := n))) = (n - 1) * (n - 2) := by
  rw [finrank_ker_readings, card_squares, mul_comm]

/-! ## 3. What the landing with headings told apart sees: the one relation, and the range -/

theorem sum_weight_dn (F : Fin n → ℝ) (e : ConeSwitch.Place n → ℝ) :
    ∑ z, F z.1.1 * e z = ∑ k, F k * dnL k e := by
  simp only [dnL_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]; simp

theorem sum_weight_ac (G : Fin n → ℝ) (e : ConeSwitch.Place n → ℝ) :
    ∑ z, G z.1.2 * e z = ∑ k, G k * acL k e := by
  simp only [acL_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]; simp

/-- A two-profile weighting read against a pattern is the same profiles read against the pattern's
readings. -/
theorem lin_two_profile (F G : Fin n → ℝ) (e : ConeSwitch.Place n → ℝ) :
    lin (fun z => F z.1.1 + G z.1.2) e = ∑ k, F k * dnL k e + ∑ k, G k * acL k e := by
  rw [lin_apply, ← sum_weight_dn, ← sum_weight_ac, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- The down readings and the across readings have the same total (the total amount). -/
theorem sum_dn_eq_sum_ac (e : ConeSwitch.Place n → ℝ) : ∑ k, dnL k e = ∑ k, acL k e := by
  have h1 := sum_weight_dn (fun _ => (1 : ℝ)) e
  have h2 := sum_weight_ac (fun _ => (1 : ℝ)) e
  simp only [one_mul] at h1 h2
  rw [← h1, ← h2]

/-- The place on the surface over cell `k`: down cell and across cell both `k`. -/
def dg (k : Fin n) : ConeSwitch.Place n := ⟨(k, k), le_rfl⟩

/-- **Statement 3 (the one relation).** A linear combination of the `2n` readings vanishes on every
pattern exactly when its down weights are one constant `c` and its across weights are `-c`: the
only relation is that the two totals agree. -/
theorem reading_relation (α β : Fin n → ℝ) :
    (∀ e : ConeSwitch.Place n → ℝ, ∑ k, α k * dnL k e + ∑ k, β k * acL k e = 0) ↔
      ∃ c : ℝ, (∀ k, α k = c) ∧ ∀ k, β k = -c := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun k => k.elim0, fun k => k.elim0⟩
    have hv : ∀ z : ConeSwitch.Place n, α z.1.1 + β z.1.2 = 0 := by
      intro z
      have := h (Pi.single z 1)
      rwa [← lin_two_profile, lin_single, mul_one] at this
    let o : Fin n := ⟨0, hn⟩
    refine ⟨-β o, fun k => ?_, fun k => ?_⟩
    · have := hv ⟨(k, o), Fin.le_iff_val_le_val.2 (Nat.zero_le _)⟩
      simp only at this; linarith
    · have h1 := hv (dg k)
      have h2 := hv ⟨(k, o), Fin.le_iff_val_le_val.2 (Nat.zero_le _)⟩
      simp only [dg] at h1 h2; linarith
  · rintro ⟨c, hα, hβ⟩ e
    simp only [hα, hβ, ← Finset.mul_sum, sum_dn_eq_sum_ac]; ring

/-- A tool only. The difference of the two totals. -/
def totalGap : (Fin n → ℝ) × (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ((LinearMap.lsum ℝ (fun _ : Fin n => ℝ) ℝ) fun _ => LinearMap.id).comp (LinearMap.fst ℝ _ _) -
  ((LinearMap.lsum ℝ (fun _ : Fin n => ℝ) ℝ) fun _ => LinearMap.id).comp (LinearMap.snd ℝ _ _)

theorem totalGap_apply (u v : Fin n → ℝ) : totalGap (u, v) = ∑ k, u k - ∑ k, v k := by
  simp [totalGap]

/-- **Statement 3 (the range).** For `n ≥ 1` the landing with headings told apart reaches exactly the
pairs of profiles (down, across) with equal totals. -/
theorem range_readings (hn : 0 < n) :
    LinearMap.range (readings (n := n)) = LinearMap.ker (totalGap (n := n)) := by
  have hle : LinearMap.range (readings (n := n)) ≤ LinearMap.ker (totalGap (n := n)) := by
    rintro _ ⟨e, rfl⟩
    rw [LinearMap.mem_ker]
    have : readings e = ((fun k => dnL k e), (fun k => acL k e)) := rfl
    rw [this, totalGap_apply, sum_dn_eq_sum_ac, sub_self]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_range_readings]
  have hs : Function.Surjective (totalGap (n := n)) := by
    intro r
    refine ⟨(Pi.single ⟨0, hn⟩ r, 0), ?_⟩
    rw [totalGap_apply]; simp
  have h := LinearMap.finrank_range_add_finrank_ker (totalGap (n := n))
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-! ## 4. The orthogonal complement of the kernel: the two-profile patterns -/

/-- A tool only, ADDED, adopts nothing. A weighting on the places carried to C-055 item 23's slice
coordinates: slice point `(i, j)` (with `i ≤ n`, `j < n`, `n ≤ i + j`) is the place with down cell
`j` and across cell `n - i`; outside the slice, `0`. -/
def toSlice (g : ConeSwitch.Place n → ℝ) (i j : ℕ) : ℝ :=
  if h : TheoristCheck.T5.InSlice n i j then
    g ⟨(⟨j, h.2.1⟩, ⟨n - i, by have := h.2.1; have := h.2.2; omega⟩),
      by rw [Fin.mk_le_mk]; have := h.2.2; omega⟩
  else 0

theorem toSlice_place (g : ConeSwitch.Place n → ℝ) (z : ConeSwitch.Place n) :
    toSlice g (n - z.1.2) z.1.1 = g z := by
  have h1 := z.1.1.isLt; have h2 := z.1.2.isLt; have h3 : (z.1.2 : ℕ) ≤ z.1.1 := z.2
  have hs : TheoristCheck.T5.InSlice n (n - z.1.2) z.1.1 := ⟨by omega, h1, by omega⟩
  unfold toSlice
  split_ifs
  congr 1
  exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp only; omega)))

/-- **Statement 4. The weightings that read zero on the whole kernel are exactly the two-profile
weightings** `F(down cell) + G(across cell)`. The proof of the forward direction goes through
C-055 item 23 (`TheoristCheck.T5.slice_rule_iff_split`) by the change of coordinates `toSlice`. -/
theorem perp_ker_iff (g : ConeSwitch.Place n → ℝ) :
    (∀ e ∈ LinearMap.ker (readings (n := n)), lin g e = 0) ↔
      ∃ F G : Fin n → ℝ, ∀ z, g z = F z.1.1 + G z.1.2 := by
  constructor
  · intro h
    have hsq : ∀ w : ConeSwitch.Place (n - 2), g (c0 w) - g (c1 w) + g (c2 w) - g (c3 w) = 0 :=
      fun w => by rw [← lin_sq]; exact h _ (sq_mem_ker w)
    have hrule : TheoristCheck.T5.RuleOnSlice n (toSlice g) := by
      intro i j h1 h2
      have hA : TheoristCheck.T5.InSlice n (i + 1) j := ⟨h2.1, h1.2.1, by have := h1.2.2; omega⟩
      have hB : TheoristCheck.T5.InSlice n i (j + 1) := ⟨h1.1, h2.2.1, by have := h1.2.2; omega⟩
      have hi := h2.1; have hj := h2.2.1; have hs := h1.2.2
      let w : ConeSwitch.Place (n - 2) := ⟨(⟨j - 1, by omega⟩, ⟨n - i - 1, by omega⟩),
        by rw [Fin.mk_le_mk]; omega⟩
      have e0 : toSlice g i j = g (c0 w) := by
        unfold toSlice; split_ifs
        congr 1
        exact Subtype.ext (Prod.ext (Fin.ext (by simp [c0, w]; omega)) (Fin.ext (by simp [c0, w]; omega)))
      have e1 : toSlice g i (j + 1) = g (c1 w) := by
        unfold toSlice; split_ifs
        congr 1
        exact Subtype.ext (Prod.ext (Fin.ext (by simp [c1, w]; omega)) (Fin.ext (by simp [c1, w]; omega)))
      have e2 : toSlice g (i + 1) (j + 1) = g (c2 w) := by
        unfold toSlice; split_ifs
        congr 1
        exact Subtype.ext (Prod.ext (Fin.ext (by simp [c2, w]; omega)) (Fin.ext (by simp [c2, w]; omega)))
      have e3 : toSlice g (i + 1) j = g (c3 w) := by
        unfold toSlice; split_ifs
        congr 1
        exact Subtype.ext (Prod.ext (Fin.ext (by simp [c3, w]; omega)) (Fin.ext (by simp [c3, w]; omega)))
      unfold TheoristCheck.T5.RuleAt
      rw [e0, e1, e2, e3]
      linarith [hsq w]
    obtain ⟨F, G, hFG⟩ := (TheoristCheck.T5.slice_rule_iff_split n (toSlice g)).1 hrule
    refine ⟨fun k => G k, fun l => F (n - l), fun z => ?_⟩
    have h1 := z.1.1.isLt; have h3 : (z.1.2 : ℕ) ≤ z.1.1 := z.2
    rw [← toSlice_place g z, hFG _ _ ⟨by omega, h1, by omega⟩, add_comm]
  · rintro ⟨F, G, hFG⟩ e he
    rw [show g = fun z => F z.1.1 + G z.1.2 from funext hFG, lin_two_profile]
    rw [mem_ker_readings] at he
    simp [he.1, he.2]

/-! ## 5. When arrivals add (and even smearing): the surface registers `n` things -/

/-- ADDED candidate encoding, adopts nothing. A landing in which the heading is not told apart:
place `z` with weight `a z` sends the share `K z k` of its amount to cell `k`, and cell `k`
registers the sum. -/
def landing (a : ConeSwitch.Place n → ℝ) (K : ConeSwitch.Place n → Fin n → ℝ) :
    (ConeSwitch.Place n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun k => lin fun z => a z * K z k

/-- ADDED candidate encoding, adopts nothing. Added arrivals with a share `p` down and `1 - p`
across: `p · Dn e k + (1 - p) · Ac e k`. -/
def addArr (p : ℝ) (e : ConeSwitch.Place n → ℝ) (k : Fin n) : ℝ := p * dnL k e + (1 - p) * acL k e

/-- The added arrivals are the landing with unit weights and C-057's sharp cast `coneK p`. -/
theorem addArr_eq (p : ℝ) (e : ConeSwitch.Place n → ℝ) (k : Fin n) :
    addArr p e k = landing (fun _ => 1) (coneK p) e k := by
  rw [landing, LinearMap.pi_apply, lin_apply, addArr, dnL_apply, acL_apply, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [coneK, castK, one_mul]
  split_ifs <;> ring

/-- **The general lemma.** If every surface place has non-zero weight and lands whole on its own
cell, the landing reaches every profile on the cells. -/
theorem landing_surjective {a : ConeSwitch.Place n → ℝ} {K : ConeSwitch.Place n → Fin n → ℝ}
    (ha : ∀ k, a (dg k) ≠ 0) (hK : ∀ k l, K (dg k) l = if k = l then 1 else 0) :
    Function.Surjective (landing a K) := by
  intro y
  refine ⟨∑ k, Pi.single (dg k) (y k / a (dg k)), funext fun l => ?_⟩
  rw [landing, LinearMap.pi_apply, map_sum]
  simp only [lin_single, hK]
  rw [Finset.sum_eq_single l]
  · simp only [ite_true, mul_one]
    field_simp [ha l]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ l) h

/-- Under the same hypotheses the `n` arrival functionals are linearly independent. -/
theorem landing_functionals_independent {a : ConeSwitch.Place n → ℝ}
    {K : ConeSwitch.Place n → Fin n → ℝ}
    (ha : ∀ k, a (dg k) ≠ 0) (hK : ∀ k l, K (dg k) l = if k = l then 1 else 0) :
    LinearIndependent ℝ (fun k : Fin n => lin fun z => a z * K z k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  have := LinearMap.congr_fun hg (Pi.single (dg l) (1 / a (dg l)))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lin_single, hK,
    LinearMap.zero_apply, smul_eq_mul] at this
  rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk.symm]) (fun h => absurd (Finset.mem_univ l) h)]
    at this
  simp only [ite_true, mul_one] at this
  field_simp [ha l] at this
  exact this

/-- Under the same hypotheses the landing sees exactly `n` things, and its kernel has dimension
`#places - n`, i.e. `2 · dim = n (n - 1)`. -/
theorem landing_finrank {a : ConeSwitch.Place n → ℝ} {K : ConeSwitch.Place n → Fin n → ℝ}
    (ha : ∀ k, a (dg k) ≠ 0) (hK : ∀ k l, K (dg k) l = if k = l then 1 else 0) :
    Module.finrank ℝ (LinearMap.range (landing a K)) = n ∧
      2 * Module.finrank ℝ (LinearMap.ker (landing a K)) = n * (n - 1) := by
  have hr : Module.finrank ℝ (LinearMap.range (landing a K)) = n := by
    rw [LinearMap.range_eq_top.2 (landing_surjective ha hK), finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨hr, ?_⟩
  have h := LinearMap.finrank_range_add_finrank_ker (landing a K)
  rw [hr, Module.finrank_fintype_fun_eq_card] at h
  have h1 := card_place n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp_all
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : 2 * Fintype.card (ConeSwitch.Place (m + 1)) = (m + 1) * (m + 2) := h1
    nlinarith

theorem coneK_dg (p : ℝ) (k l : Fin n) : coneK p (dg k) l = if k = l then 1 else 0 := by
  simp only [coneK, castK, dg]
  by_cases h : k = l <;> simp [h]

theorem smearK_dg (k l : Fin n) : AnyMedium.smearK (dg k) l = if k = l then 1 else 0 := by
  simp only [AnyMedium.smearK, AnyMedium.smearF, dg]
  by_cases h : k = l
  · subst h; simp
  · have h' : ¬ (k ≤ l ∧ l ≤ k) := fun h' => h (le_antisymm h'.1 h'.2)
    simp [h, h']

theorem coneA_dg_ne (k : Fin n) : coneA (dg k) ≠ 0 := (coneA_pos _).ne'

/-- **Statement 5 (unit weights).** With arrivals added, for every share `p` (any real `p`, in
particular `0 ≤ p ≤ 1`), the added arrivals reach every profile: the surface registers `n` things
and no more, and `n (n - 1) / 2` dimensions are destroyed. -/
theorem addArr_finrank (p : ℝ) :
    Module.finrank ℝ (LinearMap.range (landing (n := n) (fun _ => 1) (coneK p))) = n ∧
      2 * Module.finrank ℝ (LinearMap.ker (landing (n := n) (fun _ => 1) (coneK p))) = n * (n - 1) :=
  landing_finrank (fun _ => one_ne_zero) (coneK_dg p)

theorem addArr_independent (p : ℝ) :
    LinearIndependent ℝ (fun k : Fin n => lin fun z => (fun _ => (1 : ℝ)) z * coneK p z k) :=
  landing_functionals_independent (fun _ => one_ne_zero) (coneK_dg p)

/-- **Statement 5 (C-057's place weights).** The same with each place weighted by its share of
area (`coneA`: a surface place counts half). -/
theorem addArr_area_finrank (p : ℝ) :
    Module.finrank ℝ (LinearMap.range (landing (n := n) coneA (coneK p))) = n ∧
      2 * Module.finrank ℝ (LinearMap.ker (landing (n := n) coneA (coneK p))) = n * (n - 1) :=
  landing_finrank coneA_dg_ne (coneK_dg p)

theorem addArr_area_independent (p : ℝ) :
    LinearIndependent ℝ (fun k : Fin n => lin fun z => coneA z * coneK p z k) :=
  landing_functionals_independent coneA_dg_ne (coneK_dg p)

/-- **Statement 6. Even smearing** (`AnyMedium.smearK`), with unit weights or with C-057's area
weights: its `n` arrival functionals are independent and it registers `n` things. -/
theorem smear_finrank :
    Module.finrank ℝ (LinearMap.range (landing (n := n) (fun _ => 1) AnyMedium.smearK)) = n ∧
      Module.finrank ℝ (LinearMap.range (landing (n := n) coneA AnyMedium.smearK)) = n :=
  ⟨(landing_finrank (fun _ => one_ne_zero) smearK_dg).1, (landing_finrank coneA_dg_ne smearK_dg).1⟩

theorem smear_independent :
    LinearIndependent ℝ (fun k : Fin n => lin fun z => (fun _ => (1 : ℝ)) z * AnyMedium.smearK z k) ∧
      LinearIndependent ℝ (fun k : Fin n => lin fun z => coneA z * AnyMedium.smearK z k) :=
  ⟨landing_functionals_independent (fun _ => one_ne_zero) smearK_dg,
    landing_functionals_independent coneA_dg_ne smearK_dg⟩


/-! ## 6. A circulation round one unit square (statement 8) -/

section circulation
variable (w : ConeSwitch.Place (n - 2))

theorem c0_ne_c1 : c0 w ≠ c1 w := fun h => by
  have := congrArg (fun z : ConeSwitch.Place n => (z.1.1 : ℕ)) h; simp [c0, c1] at this
theorem c0_ne_c2 : c0 w ≠ c2 w := fun h => by
  have := congrArg (fun z : ConeSwitch.Place n => (z.1.1 : ℕ)) h; simp [c0, c2] at this
theorem c0_ne_c3 : c0 w ≠ c3 w := fun h => by
  have := congrArg (fun z : ConeSwitch.Place n => (z.1.2 : ℕ)) h; simp [c0, c3] at this
theorem c1_ne_c2 : c1 w ≠ c2 w := fun h => by
  have := congrArg (fun z : ConeSwitch.Place n => (z.1.2 : ℕ)) h; simp [c1, c2] at this
theorem c1_ne_c3 : c1 w ≠ c3 w := fun h => by
  have := congrArg (fun z : ConeSwitch.Place n => (z.1.1 : ℕ)) h; simp [c1, c3] at this
theorem c2_ne_c3 : c2 w ≠ c3 w := fun h => by
  have := congrArg (fun z : ConeSwitch.Place n => (z.1.1 : ℕ)) h; simp [c2, c3] at this

theorem sq_c0 : sq w (c0 w) = 1 := by
  simp [sq, (c0_ne_c1 w), (c0_ne_c2 w), (c0_ne_c3 w)]
theorem sq_c1 : sq w (c1 w) = -1 := by
  simp [sq, (c0_ne_c1 w).symm, (c1_ne_c2 w), (c1_ne_c3 w)]
theorem sq_c2 : sq w (c2 w) = 1 := by
  simp [sq, (c0_ne_c2 w).symm, (c1_ne_c2 w).symm, (c2_ne_c3 w)]
theorem sq_c3 : sq w (c3 w) = -1 := by
  simp [sq, (c0_ne_c3 w).symm, (c1_ne_c3 w).symm, (c2_ne_c3 w).symm]

/-- ADDED candidate encoding, adopts nothing. A circulation round the unit square `w` at rate `c`:
each corner passes `c` times its amount to the next corner in loop order
`(a+1, b+1) → (a+2, b+1) → (a+2, b) → (a+1, b) → (a+1, b+1)`; nothing else moves. (The rate of
change of the pattern, not a law of the theory.) -/
def circ (c : ℝ) (e : ConeSwitch.Place n → ℝ) : ConeSwitch.Place n → ℝ :=
  c • (Pi.single (c1 w) (e (c0 w)) - Pi.single (c0 w) (e (c0 w))
    + Pi.single (c2 w) (e (c1 w)) - Pi.single (c1 w) (e (c1 w))
    + Pi.single (c3 w) (e (c2 w)) - Pi.single (c2 w) (e (c2 w))
    + Pi.single (c0 w) (e (c3 w)) - Pi.single (c3 w) (e (c3 w)))

/-- **Statement 8 (level).** A circulation leaves every level pattern unchanged. -/
theorem circ_level (c u : ℝ) : circ w c (fun _ => u) = 0 := by
  simp only [circ]; ext z; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; ring

/-- **Statement 8 (the square's own pattern).** It multiplies the square's own pattern by `-2c`. -/
theorem circ_sq (c : ℝ) : circ w c (sq w) = (-2 * c) • sq w := by
  simp only [circ, sq_c0, sq_c1, sq_c2, sq_c3]
  ext z
  simp only [sq, single_eq_smul _ (-1 : ℝ), Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- A circulation moves amount and creates none: the total is unchanged. -/
theorem circ_total (c : ℝ) (e : ConeSwitch.Place n → ℝ) : ∑ z, circ w c e z = 0 := by
  have : (∑ z, circ w c e z) = lin (fun _ => 1) (circ w c e) := by
    simp [lin_apply]
  rw [this]; simp only [circ, map_smul, map_add, map_sub, lin_single, one_mul, smul_eq_mul]; ring

end circulation

/-! ## 7. The loop count (statement 7) -/

/-- ADDED candidate encoding, adopts nothing. A down link: from `x` to the place one step further
down, same across cell. -/
def DownLink (x y : ConeSwitch.Place n) : Prop := (y.1.1 : ℕ) = x.1.1 + 1 ∧ y.1.2 = x.1.2

/-- ADDED candidate encoding, adopts nothing. An across link: from `x` to the place one step
further across, same down cell. -/
def AcLink (x y : ConeSwitch.Place n) : Prop := y.1.1 = x.1.1 ∧ (y.1.2 : ℕ) = x.1.2 + 1

instance instDecidableDownLink (x y : ConeSwitch.Place n) : Decidable (DownLink x y) := by
  unfold DownLink; infer_instance
instance instDecidableAcLink (x y : ConeSwitch.Place n) : Decidable (AcLink x y) := by
  unfold AcLink; infer_instance

/-- ADDED candidate encoding, adopts nothing. The lattice's links: pairs of places differing by one
step in one cell, each link listed once (from the lower to the higher index). -/
def links (n : ℕ) : Finset (ConeSwitch.Place n × ConeSwitch.Place n) :=
  univ.filter fun p => DownLink p.1 p.2 ∨ AcLink p.1 p.2

theorem card_downLinks (n : ℕ) :
    (univ.filter fun p : ConeSwitch.Place n × ConeSwitch.Place n => DownLink p.1 p.2).card =
      Fintype.card (ConeSwitch.Place (n - 1)) := by
  rw [← Finset.card_univ (α := ConeSwitch.Place (n - 1))]
  symm
  refine Finset.card_bij (fun (x : ConeSwitch.Place (n - 1)) _ =>
    ((⟨(⟨x.1.1, by have := x.1.1.isLt; omega⟩, ⟨x.1.2, by have := x.1.2.isLt; omega⟩),
        by rw [Fin.mk_le_mk]; exact x.2⟩ : ConeSwitch.Place n),
      (⟨(⟨x.1.1 + 1, by have := x.1.1.isLt; omega⟩, ⟨x.1.2, by have := x.1.2.isLt; omega⟩),
        by rw [Fin.mk_le_mk]; have : (x.1.2 : ℕ) ≤ x.1.1 := x.2; omega⟩ : ConeSwitch.Place n)))
    ?_ ?_ ?_
  · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
  · intro x _ y _ h
    have h1 := congrArg (fun p : ConeSwitch.Place n × ConeSwitch.Place n => (p.1.1.1 : ℕ)) h
    have h2 := congrArg (fun p : ConeSwitch.Place n × ConeSwitch.Place n => (p.1.1.2 : ℕ)) h
    simp only at h1 h2
    exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
  · rintro ⟨x, y⟩ hp
    have hp : DownLink x y := (Finset.mem_filter.mp hp).2
    unfold DownLink at hp
    have hy := y.1.1.isLt; have hx : (x.1.2 : ℕ) ≤ x.1.1 := x.2
    refine ⟨⟨(⟨x.1.1, by omega⟩, ⟨x.1.2, by omega⟩), by rw [Fin.mk_le_mk]; exact hx⟩,
      Finset.mem_univ _, ?_⟩
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
    · simp only; omega
    · simp only; rw [hp.2]

theorem card_acLinks (n : ℕ) :
    (univ.filter fun p : ConeSwitch.Place n × ConeSwitch.Place n => AcLink p.1 p.2).card =
      Fintype.card (ConeSwitch.Place (n - 1)) := by
  rw [← Finset.card_univ (α := ConeSwitch.Place (n - 1))]
  symm
  refine Finset.card_bij (fun (x : ConeSwitch.Place (n - 1)) _ =>
    ((⟨(⟨x.1.1 + 1, by have := x.1.1.isLt; omega⟩, ⟨x.1.2, by have := x.1.2.isLt; omega⟩),
        by rw [Fin.mk_le_mk]; have : (x.1.2 : ℕ) ≤ x.1.1 := x.2; omega⟩ : ConeSwitch.Place n),
      (⟨(⟨x.1.1 + 1, by have := x.1.1.isLt; omega⟩, ⟨x.1.2 + 1, by
          have := x.1.1.isLt; have : (x.1.2 : ℕ) ≤ x.1.1 := x.2; omega⟩),
        by rw [Fin.mk_le_mk]; have : (x.1.2 : ℕ) ≤ x.1.1 := x.2; omega⟩ : ConeSwitch.Place n)))
    ?_ ?_ ?_
  · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
  · intro x _ y _ h
    have h1 := congrArg (fun p : ConeSwitch.Place n × ConeSwitch.Place n => (p.1.1.1 : ℕ)) h
    have h2 := congrArg (fun p : ConeSwitch.Place n × ConeSwitch.Place n => (p.1.1.2 : ℕ)) h
    simp only at h1 h2
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext h2))
  · rintro ⟨x, y⟩ hp
    have hp : AcLink x y := (Finset.mem_filter.mp hp).2
    unfold AcLink at hp
    have hy : (y.1.2 : ℕ) ≤ y.1.1 := y.2
    have hx1 := x.1.1.isLt
    have h1 : (y.1.1 : ℕ) = x.1.1 := by rw [hp.1]
    have h2 := hp.2
    have hy1 := y.1.1.isLt
    refine ⟨⟨(⟨x.1.1 - 1, by omega⟩, ⟨x.1.2, by omega⟩), by rw [Fin.mk_le_mk]; omega⟩,
      Finset.mem_univ _, ?_⟩
    refine Prod.ext (Subtype.ext (Prod.ext (Fin.ext ?_) rfl))
      (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
    · simp only; omega
    · simp only; omega
    · simp only; omega

/-- **Statement 7 (links).** The lattice has `n (n - 1)` links. -/
theorem card_links (n : ℕ) : (links n).card = n * (n - 1) := by
  rw [links, Finset.filter_or, Finset.card_union_of_disjoint, card_downLinks, card_acLinks]
  · have h := card_place (n - 1)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h ⊢
      nlinarith
  · rw [Finset.disjoint_filter]
    rintro ⟨x, y⟩ _ hd ha
    simp only [DownLink, AcLink] at hd ha
    have := congrArg Fin.val ha.1
    omega

/-- **Statement 7 (the loop count).** For `n ≥ 1`: links − places + 1 = the number of unit
squares, i.e. `#links + 1 = #places + #squares`. -/
theorem loop_count (hn : 0 < n) :
    (links n).card + 1 = Fintype.card (ConeSwitch.Place n) + Fintype.card (ConeSwitch.Place (n - 2)) := by
  have h1 := card_place n
  have h2 := card_squares n
  rw [card_links]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n; simp_all
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at h1 h2 ⊢
    nlinarith


end

end ObeliskV1.LandingKernel
