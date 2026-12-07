import Mathlib
import ObeliskV6.Analysis.V1.LandingKernel
import ObeliskV6.Analysis.V1.RectangleSplit

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/OutAndBack.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Out and back as a product (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #190**. Brief and results: `records/runs/20261112-out-and-back/brief.md`,
`records/runs/20261112-out-and-back/RESULTS.md`. Outside the build root (not imported by
`Obelisk.lean`): build with `lake build ObeliskV1.OutAndBack`; axioms in
`check/OutAndBackAxioms.lean`. No existing module is changed.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding of the
brief's statements on C-057's lattice of places (`ConeSwitch.Place n`: pairs `(i, j)` with `j ≤ i`,
`i` the down cell, `j` the across cell), with the two readings told apart (`LandingKernel.dnL`,
`LandingKernel.acL`). Whether arrivals add is an open item of the theory's owner; this module is
about the case in which the two arms are told apart. The map `outBack` is a map on patterns,
stated for what it is; it is not put forward as how the cone replies. Nothing here is read as, or
measures, activation. No meaning is proposed for any held item. No definition is motivated by
Canonicle or any other application.

*Note 2026-11-13 (agent-written; head session `b7231f99`, tracker #211; docstring only, no statement
or proof changed):* the theory's owner has since answered that the surface adds up what arrives by
the two arms (W-097, TC-040), so the told-apart case studied here is not the theory's surface. The
module stays a statement about a map on patterns.

Notation used in the docstrings. For a pair of profiles `u` (down readings) and `v` (across
readings) and a cut `i`, `Dt u i` is the total of `u` over the cells `≥ i`; `cutP u v i =
Dt u i - Dt v (i + 1)` and `cutQ u v i = Dt u i - Dt v i`. For the readings of a pattern `e`,
`cutP` is the amount of `e` on the places with down cell `≥ i` and across cell `≤ i`, and `cutQ`
the amount on the places with down cell `≥ i` and across cell `< i` (`cutP_eq`, `cutQ_eq`).
-/

namespace ObeliskV1.OutAndBack

open Finset ObeliskV1.ConeSwitch ObeliskV1.LandingKernel

noncomputable section

variable {n : ℕ}

/-! ## 0. Readings as profiles, product patterns, and partial totals -/

/-- The down readings of a pattern as a profile on the cells. -/
def dnR (e : ConeSwitch.Place n → ℝ) : Fin n → ℝ := fun k => dnL k e

/-- The across readings of a pattern as a profile on the cells. -/
def acR (e : ConeSwitch.Place n → ℝ) : Fin n → ℝ := fun k => acL k e

/-- ADDED candidate encoding, adopts nothing. The product pattern `f(i, j) = α(i) · β(j)`: a number
for the down cell times a number for the across cell. -/
def prodPat (α β : Fin n → ℝ) : ConeSwitch.Place n → ℝ := fun z => α z.1.1 * β z.1.2

/-- The product pattern is `RectangleSplit.prod` restricted to the places. -/
theorem prodPat_eq_prod (α β : Fin n → ℝ) (z : ConeSwitch.Place n) :
    prodPat α β z = RectangleSplit.prod α β z.1 := rfl

/-- A tool only. The total of a profile over the cells `≥ i`. -/
def Dt (w : Fin n → ℝ) (i : ℕ) : ℝ := ∑ k : Fin n, if i ≤ (k : ℕ) then w k else 0

/-- A tool only. The total of a profile over the cells `≤ i`. -/
def Bt (w : Fin n → ℝ) (i : ℕ) : ℝ := ∑ k : Fin n, if (k : ℕ) ≤ i then w k else 0

/-- A tool only. `cutP u v i = Dt u i - Dt v (i + 1)`. -/
def cutP (u v : Fin n → ℝ) (i : ℕ) : ℝ := Dt u i - Dt v (i + 1)

/-- A tool only. `cutQ u v i = Dt u i - Dt v i`. -/
def cutQ (u v : Fin n → ℝ) (i : ℕ) : ℝ := Dt u i - Dt v i

theorem Dt_succ (w : Fin n → ℝ) {i : ℕ} (hi : i < n) : Dt w i = w ⟨i, hi⟩ + Dt w (i + 1) := by
  unfold Dt
  have h1 : w ⟨i, hi⟩ = ∑ k, if (⟨i, hi⟩ : Fin n) = k then w k else 0 := by simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (k : ℕ) = i
  · have hk : k = ⟨i, hi⟩ := Fin.ext h
    subst hk; simp
  · have h' : ¬ (⟨i, hi⟩ : Fin n) = k := fun h' => h (by rw [← h'])
    simp only [h', ite_false, zero_add]
    split_ifs <;> first | rfl | omega

theorem Dt_ge (w : Fin n → ℝ) {i : ℕ} (hi : n ≤ i) : Dt w i = 0 := by
  unfold Dt
  refine Finset.sum_eq_zero fun k _ => ?_
  have := k.isLt
  split_ifs <;> first | rfl | omega

theorem Dt_zero (w : Fin n → ℝ) : Dt w 0 = ∑ k, w k := by
  unfold Dt; simp

theorem Bt_zero (w : Fin n → ℝ) (hn : 0 < n) : Bt w 0 = w ⟨0, hn⟩ := by
  unfold Bt
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro k _ hk
    split_ifs with h
    · exact absurd (Fin.ext (by simp; omega)) hk
    · rfl
  · simp

theorem Bt_succ (w : Fin n → ℝ) {i : ℕ} (hi : i + 1 < n) :
    Bt w (i + 1) = Bt w i + w ⟨i + 1, hi⟩ := by
  unfold Bt
  have h1 : w ⟨i + 1, hi⟩ = ∑ k, if (⟨i + 1, hi⟩ : Fin n) = k then w k else 0 := by simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : (k : ℕ) = i + 1
  · have hk : k = ⟨i + 1, hi⟩ := Fin.ext h
    subst hk; simp
  · have h' : ¬ (⟨i + 1, hi⟩ : Fin n) = k := fun h' => h (by rw [← h'])
    simp only [h', ite_false, add_zero]
    split_ifs <;> first | rfl | omega

/-! ## 1. Sums over the places, the readings of a product, and the two cut totals -/

/-- A tool only. A sum over the places is a double sum over the cells restricted to `j ≤ i`. -/
theorem sum_place (f : Fin n × Fin n → ℝ) :
    ∑ z : ConeSwitch.Place n, f z.1 = ∑ i : Fin n, ∑ j : Fin n, if j ≤ i then f (i, j) else 0 := by
  rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p.2 ≤ p.1 then f p else 0),
    ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

/-- A tool only. Over a region cut out by a condition on the down cell and a condition on the
across cell that together force `j ≤ i`, a product pattern's amount is the product of the two
partial totals. -/
theorem sum_place_split (Pd Pa : ℕ → Prop) [DecidablePred Pd] [DecidablePred Pa]
    (h : ∀ d a, Pd d → Pa a → a ≤ d) (α β : Fin n → ℝ) :
    (∑ z : ConeSwitch.Place n, if Pd z.1.1 ∧ Pa z.1.2 then prodPat α β z else 0) =
      (∑ k : Fin n, if Pd k then α k else 0) * ∑ j : Fin n, if Pa j then β j else 0 := by
  simp only [prodPat]
  rw [sum_place (fun p => if Pd p.1 ∧ Pa p.2 then α p.1 * β p.2 else 0), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : j ≤ i ↔ (j : ℕ) ≤ i := Fin.le_iff_val_le_val
  by_cases hd : Pd i <;> by_cases ha : Pa j
  · have := h _ _ hd ha
    simp [hd, ha, hij.2 this]
  all_goals simp [hd, ha]

/-- **The readings of a product.** The down reading at `k` is `α(k)` times the total of `β` over the
across cells `≤ k`. -/
theorem dnR_prodPat (α β : Fin n → ℝ) (k : Fin n) : dnR (prodPat α β) k = α k * Bt β k := by
  have h := sum_place_split (fun d => d = (k : ℕ)) (fun a => a ≤ (k : ℕ))
    (fun d a hd ha => by omega) α β
  have e1 : (∑ i : Fin n, if (i : ℕ) = k then α i else 0) = α k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; rw [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h) hb
    · simp
  rw [e1] at h
  rw [dnR, dnL_apply, Bt, ← h]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : (z.1.2 : ℕ) ≤ z.1.1 := z.2
  by_cases hk : z.1.1 = k
  · have : (z.1.1 : ℕ) = k := by rw [hk]
    have h2 : (z.1.2 : ℕ) ≤ k := by omega
    simp [hk, h2]
  · have : ¬ (z.1.1 : ℕ) = k := fun h => hk (Fin.ext h)
    simp [hk, this]

/-- **The readings of a product.** The across reading at `k` is `β(k)` times the total of `α` over
the down cells `≥ k`. -/
theorem acR_prodPat (α β : Fin n → ℝ) (k : Fin n) : acR (prodPat α β) k = β k * Dt α k := by
  have h := sum_place_split (fun d => (k : ℕ) ≤ d) (fun a => a = (k : ℕ))
    (fun d a hd ha => by omega) α β
  have e1 : (∑ j : Fin n, if (j : ℕ) = k then β j else 0) = β k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; rw [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h) hb
    · simp
  rw [e1] at h
  rw [acR, acL_apply, Dt, mul_comm, ← h]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : (z.1.2 : ℕ) ≤ z.1.1 := z.2
  by_cases hk : z.1.2 = k
  · have : (z.1.2 : ℕ) = k := by rw [hk]
    have h2 : (k : ℕ) ≤ z.1.1 := by omega
    simp [hk, h2]
  · have : ¬ (z.1.2 : ℕ) = k := fun h => hk (Fin.ext h)
    simp [hk, this]

theorem Dt_dnR (e : ConeSwitch.Place n → ℝ) (i : ℕ) :
    Dt (dnR e) i = ∑ z, if i ≤ (z.1.1 : ℕ) then e z else 0 := by
  have := sum_weight_dn (fun k => if i ≤ (k : ℕ) then (1 : ℝ) else 0) e
  simp only [ite_mul, one_mul, zero_mul] at this
  rw [Dt]; exact this.symm

theorem Dt_acR (e : ConeSwitch.Place n → ℝ) (i : ℕ) :
    Dt (acR e) i = ∑ z, if i ≤ (z.1.2 : ℕ) then e z else 0 := by
  have := sum_weight_ac (fun k => if i ≤ (k : ℕ) then (1 : ℝ) else 0) e
  simp only [ite_mul, one_mul, zero_mul] at this
  rw [Dt]; exact this.symm

/-- **The first cut total.** For any pattern, `cutP` of its readings at `i` is its amount on the
places with down cell `≥ i` and across cell `≤ i`. -/
theorem cutP_eq (e : ConeSwitch.Place n → ℝ) (i : ℕ) :
    cutP (dnR e) (acR e) i = ∑ z, if i ≤ (z.1.1 : ℕ) ∧ (z.1.2 : ℕ) ≤ i then e z else 0 := by
  rw [cutP, Dt_dnR, Dt_acR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : (z.1.2 : ℕ) ≤ z.1.1 := z.2
  split_ifs <;> first | (exfalso; omega) | ring

/-- **The second cut total.** For any pattern, `cutQ` of its readings at `i` is its amount on the
places with down cell `≥ i` and across cell `< i`. -/
theorem cutQ_eq (e : ConeSwitch.Place n → ℝ) (i : ℕ) :
    cutQ (dnR e) (acR e) i = ∑ z, if i ≤ (z.1.1 : ℕ) ∧ (z.1.2 : ℕ) < i then e z else 0 := by
  rw [cutQ, Dt_dnR, Dt_acR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : (z.1.2 : ℕ) ≤ z.1.1 := z.2
  split_ifs <;> first | (exfalso; omega) | ring

theorem cutP_prodPat (α β : Fin n → ℝ) (i : ℕ) :
    cutP (dnR (prodPat α β)) (acR (prodPat α β)) i = Dt α i * Bt β i := by
  rw [cutP_eq]
  exact sum_place_split (fun d => i ≤ d) (fun a => a ≤ i) (fun d a hd ha => by omega) α β

theorem cutQ_prodPat (α β : Fin n → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    cutQ (dnR (prodPat α β)) (acR (prodPat α β)) i = Dt α i * Bt β (i - 1) := by
  rw [cutQ_eq]
  have := sum_place_split (fun d => i ≤ d) (fun a => a ≤ i - 1) (fun d a hd ha => by omega) α β
  rw [Dt, Bt, ← this]
  refine Finset.sum_congr rfl fun z _ => ?_
  have : (z.1.2 : ℕ) < i ↔ (z.1.2 : ℕ) ≤ i - 1 := by omega
  simp only [this]

/-- `cutP = cutQ + v` at every cell. -/
theorem cutP_eq_cutQ_add (u v : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    cutP u v i = cutQ u v i + v ⟨i, hi⟩ := by
  rw [cutP, cutQ, Dt_succ v hi]; ring

/-- `cutP i = u(i) + cutQ (i + 1)` at every cell. -/
theorem cutP_eq_add_cutQ (u v : Fin n → ℝ) {i : ℕ} (hi : i < n) :
    cutP u v i = u ⟨i, hi⟩ + cutQ u v (i + 1) := by
  rw [cutP, cutQ, Dt_succ u hi]; ring

/-! ## 2. Positive factors: their partial totals are positive -/

theorem Dt_pos {α : Fin n → ℝ} (hα : ∀ k, 0 < α k) {i : ℕ} (hi : i < n) : 0 < Dt α i := by
  rw [Dt_succ α hi]
  have : 0 ≤ Dt α (i + 1) := Finset.sum_nonneg fun k _ => by
    split_ifs
    · exact (hα k).le
    · exact le_rfl
  linarith [hα ⟨i, hi⟩]

theorem Bt_pos {β : Fin n → ℝ} (hβ : ∀ k, 0 < β k) {i : ℕ} (hi : i < n) : 0 < Bt β i := by
  refine Finset.sum_pos' (fun k _ => ?_) ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact (hβ k).le
    · exact le_rfl
  · simp [hβ]

/-! ## 3. The construction from the far corner inward -/

/-- ADDED candidate encoding, adopts nothing. The running total of the across factor, built from
the readings alone: `Bh u v i = ∏_{m = i+1}^{n-1} cutQ u v m / cutP u v m` (so `Bh u v (n - 1) = 1`:
the across factors are normalised to add to one). -/
def Bh (u v : Fin n → ℝ) (i : ℕ) : ℝ := ∏ m ∈ Ico (i + 1) n, cutQ u v m / cutP u v m

/-- ADDED candidate encoding, adopts nothing. The down factor built from the readings:
`α(k) = u(k) / Bh(k)`. -/
def fitA (u v : Fin n → ℝ) : Fin n → ℝ := fun k => u k / Bh u v k

/-- ADDED candidate encoding, adopts nothing. The across factor built from the readings:
`β(k) = Bh(k) · v(k) / cutP(k)`. -/
def fitB (u v : Fin n → ℝ) : Fin n → ℝ := fun k => Bh u v k * v k / cutP u v k

/-- ADDED candidate encoding, adopts nothing. The product built from a pair of profiles. -/
def fitP (u v : Fin n → ℝ) : ConeSwitch.Place n → ℝ := prodPat (fitA u v) (fitB u v)

/-- ADDED candidate encoding, adopts nothing. **Out and back**: a pattern goes out to its two
readings and back to the product built from them. A map on patterns, stated for what it is. -/
def outBack (e : ConeSwitch.Place n → ℝ) : ConeSwitch.Place n → ℝ := fitP (dnR e) (acR e)

theorem Bh_last (u v : Fin n → ℝ) {i : ℕ} (hi : n ≤ i + 1) : Bh u v i = 1 := by
  rw [Bh, Finset.Ico_eq_empty_of_le hi, Finset.prod_empty]

theorem Bh_step (u v : Fin n → ℝ) {i : ℕ} (hi : i + 1 < n) :
    Bh u v i = cutQ u v (i + 1) / cutP u v (i + 1) * Bh u v (i + 1) := by
  rw [Bh, Finset.prod_eq_prod_Ico_succ_bot hi]; rfl

/-- A tool only: downward induction from the far corner, `n - 1`, inward. -/
theorem down_induction (Pr : ℕ → Prop) (h0 : Pr (n - 1))
    (hs : ∀ i, i + 1 < n → Pr (i + 1) → Pr i) : ∀ i, i < n → Pr i := by
  have key : ∀ d i, i + d + 1 = n → Pr i := by
    intro d
    induction d with
    | zero => intro i hi; rw [show i = n - 1 by omega]; exact h0
    | succ d ih => intro i hi; exact hs i (by omega) (ih (i + 1) (by omega))
  intro i hi; exact key (n - 1 - i) i (by omega)

/-! ## 4. Uniqueness: a product with positive factors is fixed by its readings -/

section unique
variable {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
include hα hβ

/-- For a product with positive factors, the running total of `β` is its whole total times `Bh` of
the readings. -/
theorem Bt_eq_Bh {i : ℕ} (hi : i < n) :
    Bt β i = Bt β (n - 1) * Bh (dnR (prodPat α β)) (acR (prodPat α β)) i := by
  refine down_induction (fun i => Bt β i = Bt β (n - 1) * Bh (dnR (prodPat α β))
    (acR (prodPat α β)) i) ?_ ?_ i hi
  · rw [Bh_last _ _ (by omega), mul_one]
  · intro i hi ih
    rw [Bh_step _ _ hi, cutQ_prodPat α β (by omega), cutP_prodPat, show i + 1 - 1 = i by omega,
      mul_left_comm, ← ih]
    have h1 := Dt_pos hα hi; have h2 := Bt_pos hβ hi
    field_simp

/-- The built down factor is the true one times the total of `β`. -/
theorem fitA_prodPat (k : Fin n) :
    fitA (dnR (prodPat α β)) (acR (prodPat α β)) k = Bt β (n - 1) * α k := by
  have hk := k.isLt
  have h2 := Bt_pos hβ hk
  have hc := Bt_pos hβ (show n - 1 < n by omega)
  have hb := Bt_eq_Bh hα hβ hk
  rw [fitA, dnR_prodPat]
  have hB : Bh (dnR (prodPat α β)) (acR (prodPat α β)) k = Bt β k / Bt β (n - 1) := by
    rw [hb]; field_simp
  rw [hB]; field_simp

/-- The built across factor is the true one divided by the total of `β`. -/
theorem fitB_prodPat (k : Fin n) :
    fitB (dnR (prodPat α β)) (acR (prodPat α β)) k = β k / Bt β (n - 1) := by
  have hk := k.isLt
  have h1 := Dt_pos hα hk
  have h2 := Bt_pos hβ hk
  have hc := Bt_pos hβ (show n - 1 < n by omega)
  have hb := Bt_eq_Bh hα hβ hk
  rw [fitB, acR_prodPat, cutP_prodPat]
  have hB : Bh (dnR (prodPat α β)) (acR (prodPat α β)) k = Bt β k / Bt β (n - 1) := by
    rw [hb]; field_simp
  rw [hB]; field_simp

/-- **Statement 3 (the identity on products), and the core of statement 1.** A product with
positive factors is the product built from its own readings. -/
theorem fitP_prodPat : fitP (dnR (prodPat α β)) (acR (prodPat α β)) = prodPat α β := by
  funext z
  have hc := Bt_pos hβ (show n - 1 < n by have := z.1.1.isLt; omega)
  rw [fitP, prodPat, prodPat, fitA_prodPat hα hβ, fitB_prodPat hα hβ]
  field_simp

theorem outBack_prodPat : outBack (prodPat α β) = prodPat α β := fitP_prodPat hα hβ

end unique

/-- **Statement 1. Uniqueness.** Two product patterns with positive factors and the same down
readings and the same across readings are equal as patterns. -/
theorem prod_unique {α β α' β' : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (hα' : ∀ k, 0 < α' k) (hβ' : ∀ k, 0 < β' k)
    (hd : dnR (prodPat α β) = dnR (prodPat α' β')) (ha : acR (prodPat α β) = acR (prodPat α' β')) :
    prodPat α β = prodPat α' β' := by
  rw [← fitP_prodPat hα hβ, ← fitP_prodPat hα' hβ', hd, ha]

theorem Bt_last_eq_sum (β : Fin n → ℝ) : Bt β (n - 1) = ∑ k, β k := by
  unfold Bt
  exact Finset.sum_congr rfl fun k _ => by
    have : (k : ℕ) ≤ n - 1 := by have := k.isLt; omega
    simp [this]

/-- **Statement 1. The factors up to one common scale.** Under the hypotheses of `prod_unique`,
`α' = c · α` and `β' = β / c` with `c = (Σ β) / (Σ β')`, which is positive when `n ≥ 1`. -/
theorem prod_factors_scale {α β α' β' : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (hα' : ∀ k, 0 < α' k) (hβ' : ∀ k, 0 < β' k)
    (hd : dnR (prodPat α β) = dnR (prodPat α' β')) (ha : acR (prodPat α β) = acR (prodPat α' β')) :
    (∀ k, α' k = ((∑ j, β j) / ∑ j, β' j) * α k) ∧ (∀ k, β' k = β k / ((∑ j, β j) / ∑ j, β' j)) := by
  have A := fitA_prodPat hα hβ; have A' := fitA_prodPat hα' hβ'
  have B := fitB_prodPat hα hβ; have B' := fitB_prodPat hα' hβ'
  rw [hd, ha] at A B
  simp only [Bt_last_eq_sum] at A A' B B'
  constructor
  · intro k
    have hk := k.isLt
    have hc := Bt_pos hβ (show n - 1 < n by omega)
    have hc' := Bt_pos hβ' (show n - 1 < n by omega)
    rw [Bt_last_eq_sum] at hc hc'
    have := (A k).symm.trans (A' k)
    field_simp
    linarith
  · intro k
    have hk := k.isLt
    have hc := Bt_pos hβ (show n - 1 < n by omega)
    have hc' := Bt_pos hβ' (show n - 1 < n by omega)
    rw [Bt_last_eq_sum] at hc hc'
    have := (B k).symm.trans (B' k)
    field_simp at this ⊢
    linarith

theorem sum_pos_of_pos {β : Fin n → ℝ} (hβ : ∀ k, 0 < β k) (hn : 0 < n) : 0 < ∑ k, β k := by
  rw [← Bt_last_eq_sum]; exact Bt_pos hβ (by omega)

/-! ## 5. Existence, by the construction, and what it needs of the readings -/

/-- ADDED candidate encoding, adopts nothing. What the construction needs of a pair of profiles
(down readings `u`, across readings `v`): every reading positive, the two totals equal, and at every
cut `1 ≤ i ≤ n - 1` the down total over the cells `≥ i` strictly exceeds the across total over the
cells `≥ i` (`cutQ u v i > 0`). -/
def Good (u v : Fin n → ℝ) : Prop :=
  (∀ k, 0 < u k) ∧ (∀ k, 0 < v k) ∧ (∑ k, u k = ∑ k, v k) ∧
    ∀ i : ℕ, 1 ≤ i → i < n → 0 < cutQ u v i

section good
variable {u v : Fin n → ℝ} (hg : Good u v)
include hg

theorem cutP_zero (hn : 0 < n) : cutP u v 0 = v ⟨0, hn⟩ := by
  have h := Dt_succ v hn
  rw [Dt_zero] at h
  rw [cutP, Dt_zero, hg.2.2.1]
  simp only [zero_add] at h ⊢
  linarith

theorem cutP_pos {i : ℕ} (hi : i < n) : 0 < cutP u v i := by
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · rw [cutP_zero hg hi]; exact hg.2.1 _
  · rw [cutP_eq_cutQ_add u v hi]; linarith [hg.2.2.2 i h1 hi, hg.2.1 ⟨i, hi⟩]

theorem Bh_pos (i : ℕ) : 0 < Bh u v i :=
  Finset.prod_pos fun m hm => by
    rw [Finset.mem_Ico] at hm
    exact div_pos (hg.2.2.2 m (by omega) hm.2) (cutP_pos hg hm.2)

/-- **Statement 2. Positive factors.** -/
theorem fitA_pos (k : Fin n) : 0 < fitA u v k := div_pos (hg.1 k) (Bh_pos hg k)

theorem fitB_pos (k : Fin n) : 0 < fitB u v k :=
  div_pos (mul_pos (Bh_pos hg k) (hg.2.1 k)) (cutP_pos hg k.isLt)

/-- The built across factors add up, over the cells `≤ i`, to `Bh i`; in particular they add to
one over all cells. -/
theorem Bt_fitB : ∀ i, i < n → Bt (fitB u v) i = Bh u v i := by
  intro i
  induction i with
  | zero =>
    intro hn
    rw [Bt_zero _ hn, fitB]
    have hP := cutP_zero hg hn
    have hv := hg.2.1 ⟨0, hn⟩
    rw [hP]; field_simp
  | succ i ih =>
    intro hi
    rw [Bt_succ _ hi, ih (by omega), fitB, Bh_step u v hi]
    have hP := cutP_eq_cutQ_add u v hi
    have hp := cutP_pos hg hi
    rw [hP] at hp ⊢
    field_simp

/-- The built down factors add up, over the cells `≥ i`, to `cutP i / Bh i`. -/
theorem Dt_fitA : ∀ i, i < n → Dt (fitA u v) i = cutP u v i / Bh u v i := by
  refine down_induction _ ?_ ?_
  · rcases Nat.eq_zero_or_pos n with h | hn
    · subst h; simp [Dt, cutP]
    · have hl : n - 1 < n := by omega
      rw [Dt_succ _ hl, Dt_ge _ (by omega), Bh_last u v (by omega), cutP, Dt_succ u hl,
        Dt_ge u (by omega), Dt_ge v (by omega)]
      simp [fitA, Bh_last u v (show n ≤ n - 1 + 1 by omega)]
  · intro i hi ih
    have hi' : i < n := by omega
    rw [Dt_succ _ hi', ih, fitA, Bh_step u v hi, cutP_eq_add_cutQ u v hi']
    have hq := hg.2.2.2 (i + 1) (by omega) hi
    have hp := cutP_pos hg hi
    have hb := Bh_pos hg (i + 1)
    field_simp

/-- **Statement 2. Existence, by construction.** The product built from the far corner inward
has down reading `u` at every cell. -/
theorem dnR_fitP : dnR (fitP u v) = u := by
  funext k
  rw [fitP, dnR_prodPat, Bt_fitB hg k k.isLt, fitA]
  exact div_mul_cancel₀ _ (Bh_pos hg k).ne'

/-- **Statement 2. Existence, by construction.** The product built from the far corner inward
has across reading `v` at every cell. -/
theorem acR_fitP : acR (fitP u v) = v := by
  funext k
  rw [fitP, acR_prodPat, Dt_fitA hg k k.isLt, fitB]
  have := (Bh_pos hg k).ne'; have := (cutP_pos hg k.isLt).ne'
  field_simp

/-- **Statement 2. The recursion of the check script.** The built down factor is the down reading
divided by the total of the built across factors over the cells `≤ k` (a positive denominator). -/
theorem fitA_recursion (k : Fin n) : fitA u v k = u k / Bt (fitB u v) k := by
  rw [Bt_fitB hg k k.isLt]; rfl

/-- **Statement 2. The recursion of the check script.** The built across factor is the across
reading divided by the total of the built down factors over the cells `≥ k` (a positive
denominator). -/
theorem fitB_recursion (k : Fin n) : fitB u v k = v k / Dt (fitA u v) k := by
  rw [Dt_fitA hg k k.isLt, fitB]
  have := (Bh_pos hg k).ne'; have := (cutP_pos hg k.isLt).ne'
  field_simp

/-- **Statement 2. The normalisation.** The built across factors add to one. -/
theorem sum_fitB (hn : 0 < n) : ∑ k, fitB u v k = 1 := by
  rw [← Bt_last_eq_sum, Bt_fitB hg _ (by omega), Bh_last u v (by omega)]

/-- **Statement 2. Every denominator met is positive**: the running totals of the built factors. -/
theorem Bt_fitB_pos {i : ℕ} (hi : i < n) : 0 < Bt (fitB u v) i := by
  rw [Bt_fitB hg i hi]; exact Bh_pos hg i

theorem Dt_fitA_pos' {i : ℕ} (hi : i < n) : 0 < Dt (fitA u v) i := by
  rw [Dt_fitA hg i hi]; exact div_pos (cutP_pos hg hi) (Bh_pos hg i)

end good

/-- The readings of a pattern that is positive at every place satisfy `Good`. -/
theorem good_of_pos {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) : Good (dnR e) (acR e) := by
  refine ⟨fun k => ?_, fun k => ?_, sum_dn_eq_sum_ac e, fun i h1 hi => ?_⟩
  · show 0 < dnL k e
    rw [dnL_apply]
    refine Finset.sum_pos' (fun z _ => ?_) ⟨dg k, Finset.mem_univ _, by simp [dg, he]⟩
    split_ifs
    · exact (he z).le
    · exact le_rfl
  · show 0 < acL k e
    rw [acL_apply]
    refine Finset.sum_pos' (fun z _ => ?_) ⟨dg k, Finset.mem_univ _, by simp [dg, he]⟩
    split_ifs
    · exact (he z).le
    · exact le_rfl
  · rw [cutQ_eq]
    let z0 : ConeSwitch.Place n := ⟨(⟨i, hi⟩, ⟨0, by omega⟩), Fin.le_iff_val_le_val.2 (Nat.zero_le _)⟩
    refine Finset.sum_pos' (fun z _ => ?_) ⟨z0, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact (he z).le
      · exact le_rfl
    · have : i ≤ (z0.1.1 : ℕ) ∧ (z0.1.2 : ℕ) < i := ⟨le_rfl, by simp [z0]; omega⟩
      simp only [this, and_self, ite_true]; exact he z0

/-- A product with positive factors is positive at every place. -/
theorem prodPat_pos {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k) (z : ConeSwitch.Place n) :
    0 < prodPat α β z := mul_pos (hα _) (hβ _)

/-- **Statement 2. What is needed of the readings alone.** A pair of profiles is the pair of
readings of some product with positive factors exactly when it satisfies `Good`; and then also
exactly when it is the pair of readings of some pattern positive at every place. -/
theorem exists_prod_iff_good (u v : Fin n → ℝ) :
    (∃ α β : Fin n → ℝ, (∀ k, 0 < α k) ∧ (∀ k, 0 < β k) ∧
      dnR (prodPat α β) = u ∧ acR (prodPat α β) = v) ↔ Good u v := by
  constructor
  · rintro ⟨α, β, hα, hβ, rfl, rfl⟩
    exact good_of_pos (prodPat_pos hα hβ)
  · intro hg
    exact ⟨fitA u v, fitB u v, fitA_pos hg, fitB_pos hg, dnR_fitP hg, acR_fitP hg⟩

theorem exists_pos_iff_good (u v : Fin n → ℝ) :
    (∃ e : ConeSwitch.Place n → ℝ, (∀ z, 0 < e z) ∧ dnR e = u ∧ acR e = v) ↔ Good u v := by
  constructor
  · rintro ⟨e, he, rfl, rfl⟩; exact good_of_pos he
  · intro hg
    exact ⟨fitP u v, prodPat_pos (fitA_pos hg) (fitB_pos hg), dnR_fitP hg, acR_fitP hg⟩

/-- **Statement 8 (the brief's failing case, formally).** On three cells, the readings `1, 1, 1`
down and `1, 1, 1` across are not the readings of any pattern positive at every place (nor of any
product with positive factors): at the cut `i = 1` the down total over the cells `≥ 1` is `2` and so
is the across total, so `cutQ = 0`. -/
theorem not_good_ones : ¬ Good (fun _ : Fin 3 => (1 : ℝ)) (fun _ => 1) := by
  rintro ⟨-, -, -, h⟩
  have := h 1 le_rfl (by norm_num)
  simp [cutQ, Dt] at this

/-! ## 6. The map out and back -/

section map
variable {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z)
include he

/-- **Statement 3.** For a pattern positive at every place, out and back keeps its down readings. -/
theorem dnR_outBack : dnR (outBack e) = dnR e := dnR_fitP (good_of_pos he)

/-- **Statement 3.** For a pattern positive at every place, out and back keeps its across
readings. -/
theorem acR_outBack : acR (outBack e) = acR e := acR_fitP (good_of_pos he)

theorem outBack_pos (z : ConeSwitch.Place n) : 0 < outBack e z :=
  prodPat_pos (fitA_pos (good_of_pos he)) (fitB_pos (good_of_pos he)) z

/-- **Statement 3. Done twice is done once.** -/
theorem outBack_outBack : outBack (outBack e) = outBack e := by
  rw [outBack, dnR_outBack he, acR_outBack he]; rfl

omit he in
/-- **Statement 1, as a property of the map.** Any product with positive factors that has the
readings of `e` is `outBack e`. -/
theorem outBack_eq_of_prod {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (hd : dnR (prodPat α β) = dnR e) (ha : acR (prodPat α β) = acR e) :
    outBack e = prodPat α β := by
  rw [← fitP_prodPat hα hβ, hd, ha]; rfl

/-- **Statement 3.** What out and back removes has both readings zero. -/
theorem sub_outBack_mem_ker : e - outBack e ∈ LinearMap.ker (readings (n := n)) := by
  rw [mem_ker_readings]
  constructor
  · intro k
    rw [map_sub]
    have := congrFun (dnR_outBack he) k
    simp only [dnR] at this
    rw [this, sub_self]
  · intro k
    rw [map_sub]
    have := congrFun (acR_outBack he) k
    simp only [acR] at this
    rw [this, sub_self]

/-- **Statement 3.** So, by C-069 item 3 (`LandingKernel.ker_readings`), what out and back removes
is a combination of unit squares. -/
theorem sub_outBack_mem_span : e - outBack e ∈ Submodule.span ℝ (Set.range (sq (n := n))) := by
  rw [← ker_readings]; exact sub_outBack_mem_ker he

end map

/-- **Statement 3. Out and back depends on a pattern only through its readings** (no hypothesis). -/
theorem outBack_congr {e e' : ConeSwitch.Place n → ℝ} (hd : dnR e = dnR e') (ha : acR e = acR e') :
    outBack e = outBack e' := by
  rw [outBack, outBack, hd, ha]

/-! ## 7. Shared out in amounts -/

section share
variable {u v : Fin n → ℝ} (hg : Good u v)
include hg

theorem Dt_fitA_pos (j : Fin n) : 0 < Dt (fitA u v) j := Dt_fitA_pos' hg j.isLt

/-- **Statement 5.** The built product at a place is the down reading of its row shared out in
proportion to the across factor: `u(i) · β(j) / Σ_{j' ≤ i} β(j')`. -/
theorem fitP_share_dn (z : ConeSwitch.Place n) :
    fitP u v z = u z.1.1 * (fitB u v z.1.2 / Bt (fitB u v) z.1.1) := by
  rw [Bt_fitB hg _ z.1.1.isLt, fitP, prodPat, fitA]
  have := (Bh_pos hg z.1.1).ne'
  field_simp

/-- **Statement 5 (mirror).** The built product at a place is the across reading of its column
shared out in proportion to the down factor: `v(j) · α(i) / Σ_{i' ≥ j} α(i')`. -/
theorem fitP_share_ac (z : ConeSwitch.Place n) :
    fitP u v z = v z.1.2 * (fitA u v z.1.1 / Dt (fitA u v) z.1.2) := by
  rw [Dt_fitA hg _ z.1.2.isLt, fitP, prodPat, fitB]
  have := (Bh_pos hg z.1.2).ne'; have := (cutP_pos hg z.1.2.isLt).ne'
  field_simp

/-- **Statement 5. The shares of a down reading add to one.** -/
theorem shares_dn_sum (i : Fin n) :
    (∑ j : Fin n, if (j : ℕ) ≤ i then fitB u v j / Bt (fitB u v) i else 0) = 1 := by
  have hB : 0 < Bt (fitB u v) i := Bt_pos (fitB_pos hg) i.isLt
  have : (∑ j : Fin n, if (j : ℕ) ≤ i then fitB u v j / Bt (fitB u v) i else 0) =
      Bt (fitB u v) i / Bt (fitB u v) i := by
    rw [Bt, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [this, div_self hB.ne']

/-- **Statement 5. The shares of an across reading add to one.** -/
theorem shares_ac_sum (j : Fin n) :
    (∑ i : Fin n, if (j : ℕ) ≤ i then fitA u v i / Dt (fitA u v) j else 0) = 1 := by
  have hD := Dt_fitA_pos hg j
  have : (∑ i : Fin n, if (j : ℕ) ≤ i then fitA u v i / Dt (fitA u v) j else 0) =
      Dt (fitA u v) j / Dt (fitA u v) j := by
    rw [Dt, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [this, div_self hD.ne']

/-! ## 8. The explicit form -/

/-- **Statement 6. The explicit form.** At the place `(i, j)` the built product is
`u(i) · v(j) / cutP(j) · ∏_{m = j+1}^{i} cutQ(m) / cutP(m)`: the two readings, divided by the
amount on the block `down ≥ j, across ≤ j`, times one ratio of cut totals per step from `j` to
`i`. -/
theorem fitP_explicit (z : ConeSwitch.Place n) :
    fitP u v z = u z.1.1 * v z.1.2 / cutP u v z.1.2 *
      ∏ m ∈ Ico ((z.1.2 : ℕ) + 1) ((z.1.1 : ℕ) + 1), cutQ u v m / cutP u v m := by
  have hz : (z.1.2 : ℕ) ≤ z.1.1 := z.2
  have hBj : Bh u v z.1.2 = (∏ m ∈ Ico ((z.1.2 : ℕ) + 1) ((z.1.1 : ℕ) + 1), cutQ u v m / cutP u v m)
      * Bh u v z.1.1 := by
    rw [Bh, Bh, Finset.prod_Ico_consecutive _ (by omega) (by have := z.1.1.isLt; omega)]
  rw [fitP, prodPat, fitA, fitB, hBj]
  have := (Bh_pos hg z.1.1).ne'; have := (cutP_pos hg z.1.2.isLt).ne'
  field_simp

end share

theorem outBack_share_dn {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) (z : ConeSwitch.Place n) :
    outBack e z = dnR e z.1.1 *
      (fitB (dnR e) (acR e) z.1.2 / Bt (fitB (dnR e) (acR e)) z.1.1) :=
  fitP_share_dn (good_of_pos he) z

theorem outBack_share_ac {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) (z : ConeSwitch.Place n) :
    outBack e z = acR e z.1.2 *
      (fitA (dnR e) (acR e) z.1.1 / Dt (fitA (dnR e) (acR e)) z.1.2) :=
  fitP_share_ac (good_of_pos he) z

/-- **Statement 6** for out and back, with the cut totals read off the pattern (`cutP_eq`,
`cutQ_eq`). -/
theorem outBack_explicit {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) (z : ConeSwitch.Place n) :
    outBack e z = dnR e z.1.1 * acR e z.1.2 / cutP (dnR e) (acR e) z.1.2 *
      ∏ m ∈ Ico ((z.1.2 : ℕ) + 1) ((z.1.1 : ℕ) + 1), cutQ (dnR e) (acR e) m / cutP (dnR e) (acR e) m :=
  fitP_explicit (good_of_pos he) z

/-! ## 9. No squares in the logarithm -/

/-- **Statement 4.** A product pattern has every unit-square minor zero:
`f(c0) · f(c2) = f(c1) · f(c3)` on every unit square (no hypothesis). -/
theorem prodPat_minor (α β : Fin n → ℝ) (w : ConeSwitch.Place (n - 2)) :
    prodPat α β (c0 w) * prodPat α β (c2 w) = prodPat α β (c1 w) * prodPat α β (c3 w) := by
  simp only [prodPat, c0, c1, c2, c3]; ring

/-- **Statement 4.** Out and back has every unit-square minor zero (no hypothesis). -/
theorem outBack_minor (e : ConeSwitch.Place n → ℝ) (w : ConeSwitch.Place (n - 2)) :
    outBack e (c0 w) * outBack e (c2 w) = outBack e (c1 w) * outBack e (c3 w) :=
  prodPat_minor _ _ w

/-- **Statement 4.** For a positive pattern, the logarithm of out and back is a down profile plus an
across profile. -/
theorem log_outBack {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) (z : ConeSwitch.Place n) :
    Real.log (outBack e z) =
      Real.log (fitA (dnR e) (acR e) z.1.1) + Real.log (fitB (dnR e) (acR e) z.1.2) :=
  Real.log_mul (fitA_pos (good_of_pos he) _).ne' (fitB_pos (good_of_pos he) _).ne'

/-- **Statement 4 (converse), through C-055's slice split by `LandingKernel.perp_ker_iff`.** A
pattern positive at every place with every unit-square minor zero is a product with positive
factors. -/
theorem prod_of_minors {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z)
    (hm : ∀ w : ConeSwitch.Place (n - 2), e (c0 w) * e (c2 w) = e (c1 w) * e (c3 w)) :
    ∃ α β : Fin n → ℝ, (∀ k, 0 < α k) ∧ (∀ k, 0 < β k) ∧ e = prodPat α β := by
  have hker : ∀ e' ∈ LinearMap.ker (readings (n := n)), lin (fun z => Real.log (e z)) e' = 0 := by
    intro e' he'
    have hle : LinearMap.ker (readings (n := n)) ≤ LinearMap.ker (lin fun z => Real.log (e z)) := by
      rw [ker_readings, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, lin_sq]
      have h0 := he (c0 w); have h1 := he (c1 w); have h2 := he (c2 w); have h3 := he (c3 w)
      have := congrArg Real.log (hm w)
      rw [Real.log_mul h0.ne' h2.ne', Real.log_mul h1.ne' h3.ne'] at this
      linarith
    exact hle he'
  obtain ⟨F, G, hFG⟩ := (perp_ker_iff _).1 hker
  refine ⟨fun k => Real.exp (F k), fun k => Real.exp (G k), fun k => Real.exp_pos _,
    fun k => Real.exp_pos _, funext fun z => ?_⟩
  rw [prodPat, ← Real.exp_add, ← hFG z, Real.exp_log (he z)]

/-- **Statement 4 and 3 together.** A pattern positive at every place is left alone by out and back
exactly when every unit-square minor is zero. -/
theorem outBack_eq_self_iff {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) :
    outBack e = e ↔ ∀ w : ConeSwitch.Place (n - 2), e (c0 w) * e (c2 w) = e (c1 w) * e (c3 w) := by
  constructor
  · intro h w; rw [← h]; exact outBack_minor e w
  · intro hm
    obtain ⟨α, β, hα, hβ, rfl⟩ := prod_of_minors he hm
    exact outBack_prodPat hα hβ

/-! ## 10. A round that conserves, with a uniform share -/

theorem Dt_smul (σ : ℝ) (w : Fin n → ℝ) (i : ℕ) : Dt (σ • w) i = σ * Dt w i := by
  rw [Dt, Dt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

theorem Bh_smul {σ : ℝ} (hσ : σ ≠ 0) (u v : Fin n → ℝ) (i : ℕ) :
    Bh (σ • u) (σ • v) i = Bh u v i := by
  refine Finset.prod_congr rfl fun m _ => ?_
  simp only [cutQ, cutP, Dt_smul]
  rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hσ]

/-- The construction scales: profiles `σ` times as large give a product `σ` times as large. -/
theorem fitP_smul {σ : ℝ} (hσ : σ ≠ 0) (u v : Fin n → ℝ) :
    fitP (σ • u) (σ • v) = σ • fitP u v := by
  funext z
  simp only [fitP, prodPat, fitA, fitB, Bh_smul hσ, Pi.smul_apply, smul_eq_mul, cutP, Dt_smul,
    ← mul_sub]
  rw [show ∀ a b c : ℝ, a * (σ * b) / (σ * c) = a * b / c from fun a b c => by
    rw [mul_left_comm, mul_div_mul_left _ _ hσ]]
  ring

theorem dnR_smul (c : ℝ) (e : ConeSwitch.Place n → ℝ) : dnR (c • e) = c • dnR e := by
  funext k; simp [dnR, map_smul]

theorem acR_smul (c : ℝ) (e : ConeSwitch.Place n → ℝ) : acR (c • e) = c • acR e := by
  funext k; simp [acR, map_smul]

/-- Out and back commutes with scaling by a nonzero number. -/
theorem outBack_smul {c : ℝ} (hc : c ≠ 0) (e : ConeSwitch.Place n → ℝ) :
    outBack (c • e) = c • outBack e := by
  rw [outBack, dnR_smul, acR_smul, fitP_smul hc]; rfl

/-- ADDED candidate encoding, adopts nothing. A round with a uniform share `σ`: each patch's two
readings are first multiplied by `σ`, then the product with those readings is built. A map on
patterns, stated for what it is; not put forward as how the cone replies. -/
def round (σ : ℝ) (e : ConeSwitch.Place n → ℝ) : ConeSwitch.Place n → ℝ :=
  fitP (σ • dnR e) (σ • acR e)

theorem round_eq {σ : ℝ} (hσ : σ ≠ 0) (e : ConeSwitch.Place n → ℝ) : round σ e = σ • outBack e :=
  fitP_smul hσ _ _

/-- **Statement 7.** For a positive pattern and a nonzero share `σ`, the readings of the round are
`σ` times the readings of the pattern. -/
theorem readings_round {σ : ℝ} (hσ : σ ≠ 0) {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z) :
    dnR (round σ e) = σ • dnR e ∧ acR (round σ e) = σ • acR e := by
  rw [round_eq hσ, dnR_smul, acR_smul, dnR_outBack he, acR_outBack he]; exact ⟨rfl, rfl⟩

/-- The total amount of a pattern is the total of its down readings. -/
theorem total_eq_sum_dnR (e : ConeSwitch.Place n → ℝ) : ∑ z, e z = ∑ k, dnR e k := by
  have := sum_weight_dn (fun _ => (1 : ℝ)) e
  simp only [one_mul] at this
  exact this

/-- **Statement 7.** Rounds after the first keep the product shape: `k + 1` rounds give `σ^(k+1)`
times out and back. -/
theorem round_iterate {σ : ℝ} (hσ : σ ≠ 0) {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z)
    (k : ℕ) : (round σ)^[k + 1] e = σ ^ (k + 1) • outBack e := by
  induction k with
  | zero => simp [round_eq hσ]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, round_eq hσ, outBack_smul (pow_ne_zero _ hσ),
      outBack_outBack he, smul_smul]
    congr 1; ring

/-- **Statement 7. The size falls by exactly `σ` per round.** After `k` rounds the total amount is
`σ^k` times the starting total. -/
theorem total_round_iterate {σ : ℝ} (hσ : σ ≠ 0) {e : ConeSwitch.Place n → ℝ} (he : ∀ z, 0 < e z)
    (k : ℕ) : ∑ z, (round σ)^[k] e z = σ ^ k * ∑ z, e z := by
  rcases k with _ | k
  · simp
  · rw [round_iterate hσ he, total_eq_sum_dnR, dnR_smul, total_eq_sum_dnR, dnR_outBack he,
      Finset.mul_sum]
    rfl

end

end ObeliskV1.OutAndBack
