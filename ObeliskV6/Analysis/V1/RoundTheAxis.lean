import Mathlib
import ObeliskV6.Analysis.V1.SurfaceLoop
import ObeliskV6.Analysis.V1.ArrivalProfile
import ObeliskV6.Analysis.V1.ConeSwitch

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/RoundTheAxis.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# Round the axis: is there a threshold at all? (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #173**. Brief and results: `records/runs/20261112-round-the-axis/brief.md`,
`records/runs/20261112-round-the-axis/RESULTS.md`. In the build root since 2026-11-13 (imported by
`Obelisk.lean` as a module the trunk uses, tracker #211; outside it before): `lake build` builds it,
as does `lake build ObeliskV1.RoundTheAxis`; axioms in
`check/RoundTheAxisAxioms.lean`. No existing module is changed. It uses `Obelisk.ConeSwitch`
(C-057: `tri`, `castK`, `mid`, `Place`, `coneK`, `sum_place`, `row_sum`, `mLine`),
`Obelisk.SurfaceLoop` (C-044: `loopM`, `loopMap`, `Response`, `switch_on`, `quad`, `HasEigen`) and
`Obelisk.ArrivalProfile` (C-054: `ringArea`).

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding, the
analogue round the axis of `ConeSwitch.latA`; standing assumptions, each chosen to isolate the
geometry and not a claim of the theory:

* the lattice of `ConeSwitch`: `n` equal surface cells, cell `k` named by its midpoint radius
  `ρ_k = (k + 1/2)/n` (`mid`), place cells `(i, j)` weighted by the share `tri` of the square in
  the triangle of places whose two arms land; sharp casting (`castK`: `p` down, `1 − p` across);
* round the axis, per unit angle, with the constants `√2` and `2π` dropped as in
  `records/runs/20261112-cone-switch/numerics/axis.py`: a place cell weighs its area share times
  its radius (`vol z = tri z · ρ_i / n²`, places uniform in volume) and a surface cell has the
  area of its ring (`area k = ρ_k / n`); what plays the part of `1/n` in `latA` is
  `vol / area`;
* the round trip is C-044's overlap round trip (`SurfaceLoop.loopM`) with patch weight
  `1/area` (returns read per unit area) and one share `σ` sent back by every patch; seen from the
  surface it is `latA3 = gram3 / area` (`gram3 k l = Σ_z vol z · castK z k · castK z l`).

Nothing here is read as, or measures, activation. No meaning is proposed for any held item, for
the 45° angle or for A. No way of counting is proposed for the theory; this says what each count
would imply. No law is chosen. No definition is motivated by Canonicle or any other application.

## What is proved (plain words)

* **Closed form** (`gram3_eq`, `latA3_eq`, `latA3_mid`). With `q_k = k + 1/2`,
  `n³·gram3 k l = [k = l]·(p² q_k² + (1 − p)² (n² − q_k² − 1/4)/2) + p(1 − p)·q_max(k,l)`;
  `latA3 k l = [k = l]·(p² ρ_k + (1 − p)²(1 − ρ_k² − 1/(4n²))/(2ρ_k)) + p(1 − p)·ρ_max/(n ρ_k)`.
* **No largest value as the lattice is refined** (`lattice_lower`, `lattice_upper`,
  `lattice_top3`, `bounds_over_n`, `no_uniform_bound`). The largest value exists and lies between
  `(1 − p)² n + (4p − 2p² − 1)/(2n)` and `(1 − p)² n + p² + p(1 − p)·Σ_{l<n} 1/(l + 1/2)`; the sum
  is at most `2(1 + log n)` (`hsum_le`); both bounds over `n` tend to `(1 − p)²`.
* **So no gain is below threshold** (`axis_switch_on`, `axis_switch_eventually`,
  `axis_no_switch_upper`). For any positive gain `γ` and share `σ` and any `p < 1`, a non-zero
  self-sustained state exists as soon as `n > 2/(γσ(1 − p)²)`; none exists while
  `γσ·(upper bound) ≤ 1`.
* **Where the pattern lives** (`concentrate`, `top_concentrates`, `share_bound_tendsto`). The
  leading pattern puts at most `p(1 − p)·hsum n / gapN n p` of its area-weighted square off the
  cell nearest A, and that bound tends to zero.
* **All going down** (`latA3_one`, `one_top`, `one_switch_iff`). With `p = 1` the round trip is
  diagonal with entries `ρ_k`; its largest value is `1 − 1/(2n) < 1`, and a state exists exactly
  when `γσ(1 − 1/(2n)) > 1`.
* **Which counts** (`diagAB`, `diagAB_unbounded`, `diagAB_bounded`, `diagAB_down_bounded`,
  `diagAB_down_unbounded`, `diagAB_rim`). Places weighted by `r^a` (`a > −1`), surface by `ρ^b`: the
  part returned to the same patch is unbounded toward A exactly when `b > 0` (for `p < 1`), or
  `b > a + 1` (for `p = 1`); it tends to `p²` at the rim for every `(a, b)`.
* **A cut-off near A** (`cut_bound`, `cut_no_switch`). Leaving out the cells within `δ` of A bounds
  the round trip by `p² + (1 − p)²/(2δ) + p(1 − p)/δ` for every lattice.
-/

namespace ObeliskV1.RoundTheAxis
noncomputable section
open Finset ObeliskV1.SurfaceLoop ObeliskV1.ConeSwitch

variable {n : ℕ}

theorem ite_t {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]
theorem ite_f {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- The half-integer index `q_k = k + 1/2` of surface cell `k` (`mid n k = q_k / n`). -/
def hq (k : Fin n) : ℝ := (k : ℝ) + 1/2

theorem sum_gt_id (k m : ℕ) (hm : k + 1 ≤ m) :
    ∑ i ∈ range m, (if k < i then (i:ℝ) + 1/2 else 0) = ((m:ℝ)^2 - ((k:ℝ)+1)^2)/2 := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero]
    · push_cast; ring
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp [show ¬ k < i by omega]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih]; simp only [show k < m by omega, ↓reduceIte]; push_cast; ring

theorem col_mid (k : Fin n) :
    ∑ i : Fin n, tri (i, k) * mid n i = ((n:ℝ)^2 - hq k ^ 2 - 1/4) / (2 * n) := by
  have hk := k.isLt
  have hn' : (n:ℝ) ≠ 0 := by have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
                             exact this.ne'
  have e : ∀ i : Fin n, tri (i, k) * mid n i =
      ((if (k:ℕ) < (i:ℕ) then ((i:ℕ):ℝ) + 1/2 else 0) + (if i = k then 1/2 * hq k else 0)) / n := by
    intro i
    unfold tri mid hq; dsimp only
    rcases lt_trichotomy k i with h | h | h
    · have h' : (k:ℕ) < (i:ℕ) := h
      simp [h, h', ne_of_gt h]
    · subst h; simp; ring
    · have h' : ¬ (k:ℕ) < (i:ℕ) := by have : (i:ℕ) < k := h; omega
      simp [not_lt_of_gt h, h', ne_of_lt h, (ne_of_lt h).symm]
  simp_rw [e, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun i => if (k:ℕ) < i then (i:ℝ) + 1/2 else 0) n,
    sum_gt_id k n (by omega)]
  unfold hq
  field_simp; ring

theorem tri_max (k l : Fin n) : tri (k, l) * mid n k + tri (l, k) * mid n l = mid n (max k l) := by
  unfold tri; dsimp only
  rcases lt_trichotomy k l with h | h | h
  · simp [h, not_lt_of_gt h, ne_of_gt h, max_eq_right h.le]
  · subst h; simp; ring
  · simp [h, not_lt_of_gt h, ne_of_gt h, max_eq_left h.le]

theorem wgram (p : ℝ) (ω : Fin n → ℝ) (k l : Fin n) :
    ∑ z, tri z * ω z.1 * castK p z k * castK p z l =
      (if k = l then p ^ 2 * ω k * ((k:ℝ) + 1/2) + (1 - p) ^ 2 * ∑ i, tri (i, k) * ω i else 0) +
        p * (1 - p) * (tri (k, l) * ω k + tri (l, k) * ω l) := by
  rw [Fintype.sum_prod_type]
  simp only [castK, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    rw [show (∑ x, tri (k, x) * ω k * p * p) = (∑ x, tri (k, x)) * (ω k * p * p) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring,
      show (∑ x, tri (x, k) * ω x * (1 - p) * (1 - p)) = (∑ x, tri (x, k) * ω x) * ((1 - p) * (1 - p)) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring, row_sum]
    ring
  · simp only [hkl, Ne.symm hkl, ↓reduceIte]
    ring

/-- ADDED candidate encoding, adopts nothing. Places uniform in volume: the weight of place cell
`z = (i, j)`, its area share `tri z / n²` times its radius `ρ_i` (constant `2π` dropped). -/
def vol (n : ℕ) (z : Fin n × Fin n) : ℝ := tri z * mid n z.1 / (n:ℝ) ^ 2
/-- ADDED candidate encoding, adopts nothing. The ring area of surface cell `k`, `ρ_k / n`
(constants `√2`, `2π` dropped). -/
def area (n : ℕ) (k : Fin n) : ℝ := mid n k / n
/-- ADDED candidate encoding, adopts nothing. What the places cast onto cells `k` and `l` together,
weighted by volume. -/
def gram3 (n : ℕ) (p : ℝ) (k l : Fin n) : ℝ := ∑ z, vol n z * castK p z k * castK p z l
/-- ADDED candidate encoding, adopts nothing. The lattice round trip round the axis seen from the
surface, unit share sent back, read per unit area. -/
def latA3 (n : ℕ) (p : ℝ) (k l : Fin n) : ℝ := gram3 n p k l / area n k
/-- The same-cell numerator: `n³·gram3 k k = diagE k + p(1 − p)·q_k`. -/
def diagE (n : ℕ) (p : ℝ) (k : Fin n) : ℝ :=
  p ^ 2 * hq k ^ 2 + (1 - p) ^ 2 * ((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / 2

theorem hq_ge (k : Fin n) : 1/2 ≤ hq k := by
  unfold hq; have : (0:ℝ) ≤ k := by positivity
  linarith
theorem hq_pos (k : Fin n) : 0 < hq k := by linarith [hq_ge k]
theorem hq_le (k : Fin n) : hq k ≤ n - 1/2 := by
  unfold hq; have : (k:ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  linarith
theorem n_pos_of (k : Fin n) : (0:ℝ) < n := by
  have : 0 < n := by have := k.isLt; omega
  exact_mod_cast this
theorem mid_eq (k : Fin n) : mid n k = hq k / n := rfl

theorem gram3_eq (p : ℝ) (k l : Fin n) : gram3 n p k l =
    ((if k = l then diagE n p k else 0) + p * (1 - p) * hq (max k l)) / (n:ℝ) ^ 3 := by
  have hn' : (n:ℝ) ≠ 0 := (n_pos_of k).ne'
  have e : gram3 n p k l = (∑ z, tri z * mid n z.1 * castK p z k * castK p z l) / (n:ℝ) ^ 2 := by
    unfold gram3 vol; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [e, wgram, col_mid, tri_max]
  split_ifs with h
  · subst h; unfold diagE mid hq; field_simp
  · unfold mid hq; field_simp; simp

theorem latA3_eq (p : ℝ) (k l : Fin n) : latA3 n p k l =
    ((if k = l then diagE n p k else 0) + p * (1 - p) * hq (max k l)) / (n * hq k) := by
  have hn' : (n:ℝ) ≠ 0 := (n_pos_of k).ne'
  have := (hq_pos k).ne'
  unfold latA3; rw [gram3_eq]; unfold area; rw [mid_eq]; field_simp

theorem latA3_mid (p : ℝ) (k l : Fin n) : latA3 n p k l =
    (if k = l then p ^ 2 * mid n k + (1 - p) ^ 2 * (1 - mid n k ^ 2 - 1 / (4 * (n:ℝ) ^ 2)) /
      (2 * mid n k) else 0) + p * (1 - p) * mid n (max k l) / (n * mid n k) := by
  have hn' : (n:ℝ) ≠ 0 := (n_pos_of k).ne'
  have := (hq_pos k).ne'
  rw [latA3_eq]; simp only [mid_eq]
  split_ifs with h
  · subst h; unfold diagE; field_simp
  · field_simp; simp

theorem latA3_zero (hn : 0 < n) (p : ℝ) :
    latA3 n p ⟨0, hn⟩ ⟨0, hn⟩ = (1 - p) ^ 2 * n + (4 * p - 2 * p ^ 2 - 1) / (2 * n) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [latA3_eq]; simp only [↓reduceIte, max_self]; unfold diagE hq; simp; field_simp; ring

section bounds
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `λ` bounds the quadratic form of `G` against the area-weighted squared length. For `latA3` the
least such `λ` is its largest value. -/
def IsAreaBound (G : S → S → ℝ) (s : S → ℝ) (lam : ℝ) : Prop :=
  ∀ u : S → ℝ, quad G u ≤ lam * ∑ k, s k * u k ^ 2

theorem quad_single (G : S → S → ℝ) (k0 : S) :
    quad G (fun k => if k = k0 then 1 else 0) = G k0 k0 := by
  unfold quad; simp [ite_mul, mul_ite, Finset.sum_ite_eq']

theorem bound_ge_cell {G : S → S → ℝ} {s : S → ℝ} {lam : ℝ} (hB : IsAreaBound G s lam) (k0 : S)
    (hs : 0 < s k0) : G k0 k0 / s k0 ≤ lam := by
  have h := hB (fun k => if k = k0 then 1 else 0)
  rw [quad_single] at h
  simp at h
  rwa [div_le_iff₀ hs]

omit [DecidableEq S] in
theorem eigen_le_bound {G : S → S → ℝ} {s : S → ℝ} {lam μ : ℝ} (hB : IsAreaBound G s lam)
    (hs : ∀ k, 0 < s k) {ψ : S → ℝ} (hψ : ψ ≠ 0) (heig : ∀ k, ∑ l, G k l * ψ l = μ * s k * ψ k) :
    μ ≤ lam := by
  have hq : quad G ψ = μ * ∑ k, s k * ψ k ^ 2 := by
    unfold quad; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∑ l, ψ k * G k l * ψ l = ψ k * ∑ l, G k l * ψ l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, heig k]; ring
  obtain ⟨k0, hk0⟩ : ∃ k0, ψ k0 ≠ 0 := by
    by_contra h; push Not at h; exact hψ (funext h)
  have hpos : 0 < ∑ k, s k * ψ k ^ 2 := by
    have h1 : s k0 * ψ k0 ^ 2 ≤ ∑ k, s k * ψ k ^ 2 :=
      Finset.single_le_sum (f := fun k => s k * ψ k ^ 2)
        (fun k _ => mul_nonneg (hs k).le (sq_nonneg _)) (Finset.mem_univ k0)
    have : 0 < s k0 * ψ k0 ^ 2 := mul_pos (hs k0) (by positivity)
    linarith
  have := hB ψ
  rw [hq] at this
  exact le_of_mul_le_mul_right this hpos

omit [DecidableEq S] in
/-- Schur's test for an area-weighted quadratic form. -/
theorem schur {G : S → S → ℝ} (hG : ∀ k l, 0 ≤ G k l) (hsym : ∀ k l, G k l = G l k)
    (s h : S → ℝ) (hh : ∀ k, 0 < h k) (lam : ℝ)
    (hrow : ∀ k, ∑ l, G k l * h l ≤ lam * s k * h k) : IsAreaBound G s lam := by
  intro u
  have amgm : ∀ a b p q : ℝ, 0 < p → 0 < q → 2 * (a * b) ≤ a ^ 2 * q / p + b ^ 2 * p / q := by
    intro a b p q hp hq
    have key : a ^ 2 * q / p + b ^ 2 * p / q - 2 * (a * b) = (a * q - b * p) ^ 2 / (p * q) := by
      field_simp; ring
    have : 0 ≤ (a * q - b * p) ^ 2 / (p * q) := div_nonneg (sq_nonneg _) (mul_pos hp hq).le
    linarith
  have hA : ∑ k, ∑ l, G k l * (u k ^ 2 * h l / h k) ≤ lam * ∑ k, s k * u k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have : ∑ l, G k l * (u k ^ 2 * h l / h k) = u k ^ 2 / h k * ∑ l, G k l * h l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left (hrow k) (div_nonneg (sq_nonneg (u k)) (hh k).le)
    have := (hh k).ne'
    calc u k ^ 2 / h k * ∑ l, G k l * h l ≤ u k ^ 2 / h k * (lam * s k * h k) := h1
      _ = lam * (s k * u k ^ 2) := by field_simp
  have hB : ∑ k, ∑ l, G k l * (u l ^ 2 * h k / h l) ≤ lam * ∑ k, s k * u k ^ 2 := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) hA
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hsym l k]
  have h2 : 2 * quad G u ≤ ∑ k, ∑ l, G k l * (u k ^ 2 * h l / h k) +
      ∑ k, ∑ l, G k l * (u l ^ 2 * h k / h l) := by
    unfold quad
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have := mul_le_mul_of_nonneg_left (amgm (u k) (u l) (h k) (h l) (hh k) (hh l)) (hG k l)
    have e1 : 2 * (u k * G k l * u l) = G k l * (2 * (u k * u l)) := by ring
    have e2 : G k l * (u k ^ 2 * h l / h k) + G k l * (u l ^ 2 * h k / h l) =
        G k l * (u k ^ 2 * h l / h k + u l ^ 2 * h k / h l) := by ring
    rw [e1, e2]; exact this
  linarith

end bounds

theorem vol_nonneg (z : Fin n × Fin n) : 0 ≤ vol n z := by
  unfold vol mid; have := tri_nonneg z; positivity

theorem gram3_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k l : Fin n) : 0 ≤ gram3 n p k l :=
  Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (vol_nonneg z) (castK_nonneg h0 h1 z k))
    (castK_nonneg h0 h1 z l)

theorem gram3_symm (p : ℝ) (k l : Fin n) : gram3 n p k l = gram3 n p l k := by
  unfold gram3; exact Finset.sum_congr rfl fun z _ => by ring

theorem area_pos (k : Fin n) : 0 < area n k := by
  unfold area; rw [mid_eq]; have := hq_pos k; have := n_pos_of k; positivity

/-- The latA3 eigen-equation as a weighted eigen-equation of the Gram form. -/
theorem gram_of_eigen {p μ : ℝ} {ψ : Fin n → ℝ} (h : HasEigen (latA3 n p) μ ψ) (k : Fin n) :
    ∑ l, gram3 n p k l * ψ l = μ * area n k * ψ k := by
  have e := h.2 k
  have ha := (area_pos k).ne'
  unfold latA3 at e
  have : ∑ l, gram3 n p k l * ψ l = area n k * ∑ l, gram3 n p k l / area n k * ψ l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by field_simp
  rw [this, e]; ring

/-- The sum `Σ_l 1/(l + 1/2)` that bounds the part cast across. -/
def hsum (n : ℕ) : ℝ := ∑ l : Fin n, 1 / hq l

theorem hsum_le (n : ℕ) : hsum n ≤ 2 * (1 + Real.log n) := by
  have h1 : hsum n ≤ 2 * (harmonic n : ℝ) := by
    unfold hsum
    rw [harmonic, Rat.cast_sum, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => 2 * ((↑((↑(i + 1) : ℚ)⁻¹) : ℝ))) n]
    refine Finset.sum_le_sum fun l _ => ?_
    unfold hq
    push_cast
    have : (0:ℝ) ≤ l := by positivity
    rw [div_le_iff₀ (by linarith)]
    field_simp
    linarith
  have h2 := harmonic_le_one_add_log n
  linarith

open Filter Topology in
/-- **Lower bound**: every area bound is at least the quotient of the cell nearest A. -/
theorem lattice_lower (hn : 0 < n) (p : ℝ) {lam : ℝ} (hB : IsAreaBound (gram3 n p) (area n) lam) :
    (1 - p) ^ 2 * n + (4 * p - 2 * p ^ 2 - 1) / (2 * n) ≤ lam := by
  have h := bound_ge_cell hB ⟨0, hn⟩ (area_pos _)
  rw [← latA3_zero hn p]; exact h

theorem row_bound {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : Fin n) :
    ∑ l, gram3 n p k l * (1 / hq l) ≤
      ((1 - p) ^ 2 * n + p ^ 2 + p * (1 - p) * hsum n) * area n k * (1 / hq k) := by
  have hn := n_pos_of k
  have hqk := hq_pos k
  have hc : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  have e : ∀ l, gram3 n p k l * (1 / hq l) = (if k = l then diagE n p k / hq k / (n:ℝ) ^ 3 else 0) +
      p * (1 - p) / (n:ℝ) ^ 3 * (hq (max k l) / hq l) := by
    intro l; rw [gram3_eq]
    have := (hq_pos l).ne'
    split_ifs with h
    · subst h; field_simp
    · field_simp; simp
  rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_ite_eq,
    ← Finset.mul_sum]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hE : diagE n p k / hq k ≤ p ^ 2 * n + (1 - p) ^ 2 * (n:ℝ) ^ 2 := by
    rw [div_le_iff₀ hqk]
    have hle := hq_le k; have hge := hq_ge k
    unfold diagE
    have a1 : p ^ 2 * hq k ^ 2 ≤ p ^ 2 * n * hq k := by
      have : hq k ^ 2 ≤ n * hq k := by nlinarith
      nlinarith [sq_nonneg p]
    have a2 : (1 - p) ^ 2 * ((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / 2 ≤ (1 - p) ^ 2 * (n:ℝ) ^ 2 * hq k := by
      have : ((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / 2 ≤ (n:ℝ) ^ 2 * hq k := by nlinarith
      nlinarith [sq_nonneg (1 - p)]
    nlinarith
  have hS : ∑ l, hq (max k l) / hq l ≤ n * hsum n := by
    unfold hsum; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have := hq_pos l
    rw [div_le_iff₀ this]
    have := hq_le (max k l)
    field_simp; linarith
  have harea : area n k * (1 / hq k) = 1 / (n:ℝ) ^ 2 := by
    unfold area; rw [mid_eq]; field_simp
  rw [mul_assoc, harea]
  have hS' := mul_le_mul_of_nonneg_left hS (div_nonneg hc (by positivity : (0:ℝ) ≤ (n:ℝ) ^ 3))
  have hE' : diagE n p k / hq k / (n:ℝ) ^ 3 ≤ (p ^ 2 * n + (1 - p) ^ 2 * (n:ℝ) ^ 2) / (n:ℝ) ^ 3 :=
    div_le_div_of_nonneg_right hE (by positivity)
  have : (p ^ 2 * n + (1 - p) ^ 2 * (n:ℝ) ^ 2) / (n:ℝ) ^ 3 + p * (1 - p) / (n:ℝ) ^ 3 * (n * hsum n) =
      ((1 - p) ^ 2 * n + p ^ 2 + p * (1 - p) * hsum n) * (1 / (n:ℝ) ^ 2) := by
    field_simp; ring
  linarith

/-- **Upper bound** (Schur's test with the pattern `1/q`). -/
theorem lattice_upper {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsAreaBound (gram3 n p) (area n) ((1 - p) ^ 2 * n + p ^ 2 + p * (1 - p) * hsum n) :=
  schur (gram3_nonneg h0 h1) (gram3_symm p) (area n) (fun l => 1 / hq l)
    (fun l => one_div_pos.mpr (hq_pos l)) _ (row_bound h0 h1)

theorem hsum_nonneg (n : ℕ) : 0 ≤ hsum n :=
  Finset.sum_nonneg fun l _ => (one_div_pos.mpr (hq_pos l)).le

open Filter Topology in
theorem hsum_div_tendsto : Tendsto (fun n : ℕ => hsum n / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp
  have hinv : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hup : Tendsto (fun n : ℕ => 2 * ((1:ℝ) / n) + 2 * (Real.log n / n)) atTop (𝓝 0) := by
    simpa using (hinv.const_mul 2).add (hlog.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (hsum_nonneg n) (Nat.cast_nonneg n)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have := hsum_le n
    rw [div_le_iff₀ hn']
    have : 2 * (1 / (n:ℝ)) + 2 * (Real.log n / n) = 2 * (1 + Real.log n) / n := by
      field_simp
    rw [this, div_mul_cancel₀ _ hn'.ne']
    linarith

open Filter Topology in
/-- The two bounds over `n` tend to `(1 − p)²`. -/
theorem bounds_over_n {p : ℝ} :
    Tendsto (fun n : ℕ => ((1 - p) ^ 2 * n + (4 * p - 2 * p ^ 2 - 1) / (2 * n)) / n) atTop
        (𝓝 ((1 - p) ^ 2)) ∧
      Tendsto (fun n : ℕ => ((1 - p) ^ 2 * n + p ^ 2 + p * (1 - p) * hsum n) / n) atTop
        (𝓝 ((1 - p) ^ 2)) := by
  have hinv : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  constructor
  · have h : Tendsto (fun n : ℕ => (1 - p) ^ 2 + (4 * p - 2 * p ^ 2 - 1) / 2 * ((1:ℝ) / n * (1 / n)))
        atTop (𝓝 ((1 - p) ^ 2)) := by
      simpa using tendsto_const_nhds.add ((hinv.mul hinv).const_mul ((4 * p - 2 * p ^ 2 - 1) / 2))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  · have h : Tendsto (fun n : ℕ => (1 - p) ^ 2 + p ^ 2 * ((1:ℝ) / n) + p * (1 - p) * (hsum n / n))
        atTop (𝓝 ((1 - p) ^ 2)) := by
      simpa using (tendsto_const_nhds.add (hinv.const_mul (p ^ 2))).add
        (hsum_div_tendsto.const_mul (p * (1 - p)))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

section loopgen
variable {X S : Type*} [Fintype X] [Fintype S]

/-- No self-sustained state when gain × share × (surface bound) ≤ 1, for any overlap loop whose
surface form is bounded (a generalisation of `SurfaceLoop.no_switch_quad` to place weights). -/
theorem no_switch_of_surface {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ)
    (K : X → S → ℝ) (hK : ∀ x s, 0 ≤ K x s) (a : X → ℝ) (ha : ∀ x, 0 < a x)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) {σ : ℝ} (hσ : 0 ≤ σ) {lam : ℝ}
    (hB : ∀ F : S → ℝ, quad (fun s t => ∑ x, a x * K x s * K x t) (fun s => w s * F s) ≤
      lam * ∑ s, w s * F s ^ 2)
    (hgl : γ * (σ * lam) ≤ 1) (e : X → ℝ) (he : ∀ x, 0 ≤ e x)
    (hfix : loopMap (fun x y => loopM K w (fun _ => σ) x y * a y) 0 g e = e) : e = 0 := by
  by_contra hne
  obtain ⟨x0, hx0⟩ : ∃ x0, e x0 ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hx0p : 0 < e x0 := lt_of_le_of_ne (he x0) (Ne.symm hx0)
  set T : X → X → ℝ := fun x y => loopM K w (fun _ => σ) x y * a y with hTdef
  have hT : ∀ x y, 0 ≤ T x y := fun x y =>
    mul_nonneg (loopM_nonneg K hK _ _ hw (fun _ => hσ) x y) (ha y).le
  set A : X → ℝ := fun x => ∑ y, T x y * e y with hA
  have hA0 : ∀ x, 0 ≤ A x := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (he y)
  have hea : ∀ x, e x = g (A x) := fun x => by
    have := fixed_apply hfix x; simpa using this
  have hAx0 : 0 < A x0 := by
    rcases (hA0 x0).lt_or_eq with h | h
    · exact h
    · exfalso; have := hea x0; rw [← h, hg.zero] at this; exact hx0 this
  have hγ0 := hg.slope_nonneg
  have hlt : ∑ x, a x * e x * e x < ∑ x, a x * e x * (γ * A x) := by
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x0, Finset.mem_univ _, ?_⟩
    · nth_rewrite 2 [hea x]
      exact mul_le_mul_of_nonneg_left (hg.le_slope (hA0 x)) (mul_nonneg (ha x).le (he x))
    · nth_rewrite 2 [hea x0]
      exact mul_lt_mul_of_pos_left (hg.lt_slope hAx0) (mul_pos (ha x0) hx0p)
  set F : S → ℝ := fun s => ∑ x, a x * K x s * e x with hF
  set V : X → ℝ := fun x => ∑ s, K x s * (w s * F s) with hV
  have hAV : ∀ x, A x = σ * V x := by
    intro x
    simp only [hA, hV, hTdef, hF, loopM, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring
  have hQ : ∑ x, a x * e x * V x = ∑ s, w s * F s ^ 2 := by
    calc ∑ x, a x * e x * V x = ∑ x, ∑ s, (w s * F s) * (a x * K x s * e x) := by
          simp only [hV, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s, ∑ x, (w s * F s) * (a x * K x s * e x) := Finset.sum_comm
      _ = ∑ s, (w s * F s) * F s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ s, w s * F s ^ 2 := Finset.sum_congr rfl fun s _ => by ring
  have hquad : quad (fun s t => ∑ x, a x * K x s * K x t) (fun s => w s * F s) =
      ∑ x, a x * V x ^ 2 := by
    set u : S → ℝ := fun s => w s * F s with hu
    have hV' : ∀ x, V x = ∑ s, K x s * u s := fun x => rfl
    calc quad (fun s t => ∑ x, a x * K x s * K x t) u
        = ∑ s, ∑ t, ∑ x, a x * (K x s * u s) * (K x t * u t) := by
          unfold quad
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ s, ∑ x, ∑ t, a x * (K x s * u s) * (K x t * u t) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ x, ∑ s, ∑ t, a x * (K x s * u s) * (K x t * u t) := Finset.sum_comm
      _ = ∑ x, a x * V x ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hV', sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
  set Q := ∑ s, w s * F s ^ 2 with hQdef
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (sq_nonneg _)
  have hB' : ∑ x, a x * V x ^ 2 ≤ lam * Q := by rw [← hquad]; exact hB F
  have hEsum : ∑ x, a x * e x * (γ * A x) = γ * σ * Q := by
    rw [← hQ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hAV x]; ring
  rw [hEsum] at hlt
  have hN0 : 0 ≤ ∑ x, a x * e x * e x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (ha x).le (he x)) (he x)
  have hgs : 0 ≤ γ * σ := mul_nonneg hγ0 hσ
  rcases le_or_gt lam 0 with hl | hl
  · have hV2 : ∑ x, a x * V x ^ 2 = 0 := by
      have : 0 ≤ ∑ x, a x * V x ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (ha x).le (sq_nonneg _)
      nlinarith
    have hVz : ∀ x, V x = 0 := by
      intro x
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (ha x).le (sq_nonneg (V x)))).mp
        hV2 x (Finset.mem_univ _)
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (ha x).ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have : Q = 0 := by rw [← hQ]; simp [hVz]
    rw [this, mul_zero] at hlt
    linarith
  · have hpt : ∀ x, 2 * (a x * e x * V x) ≤ lam * (a x * e x * e x) + a x * V x ^ 2 / lam := by
      intro x
      have key : lam * (a x * e x * e x) + a x * V x ^ 2 / lam - 2 * (a x * e x * V x) =
          a x * (lam * e x - V x) ^ 2 / lam := by field_simp; ring
      have : 0 ≤ a x * (lam * e x - V x) ^ 2 / lam :=
        div_nonneg (mul_nonneg (ha x).le (sq_nonneg _)) hl.le
      linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hQ] at hsum
    have h2 : (∑ x, a x * V x ^ 2) / lam ≤ Q := by rw [div_le_iff₀ hl]; linarith
    have hQle : Q ≤ lam * ∑ x, a x * e x * e x := by linarith
    have : γ * σ * Q ≤ γ * σ * (lam * ∑ x, a x * e x * e x) := mul_le_mul_of_nonneg_left hQle hgs
    nlinarith

end loopgen

/-! ## The loop round the axis -/

/-- ADDED candidate encoding, adopts nothing. The volume weight of a lattice place. -/
def volP (z : ConeSwitch.Place n) : ℝ := vol n z.1
/-- ADDED candidate encoding, adopts nothing. Returns read per unit area: patch weight `1/area`. -/
def wA (n : ℕ) (k : Fin n) : ℝ := 1 / area n k
/-- ADDED candidate encoding, adopts nothing. The round trip between places round the axis: C-044's
`loopM` with patch weight `1/area` and share `σ`, weighted by the sending place's volume. -/
def axisT (n : ℕ) (p σ : ℝ) (x y : ConeSwitch.Place n) : ℝ :=
  loopM (coneK p) (wA n) (fun _ => σ) x y * volP y

theorem volP_pos (z : ConeSwitch.Place n) : 0 < volP z := by
  unfold volP vol; rw [mid_eq]
  have := coneA_pos z; unfold coneA at this
  have := hq_pos z.1.1; have := n_pos_of z.1.1
  positivity

theorem vol_out (z : Fin n × Fin n) (h : ¬ z.2 ≤ z.1) : vol n z = 0 := by
  unfold vol tri
  simp [show ¬ z.2 < z.1 from fun h' => h h'.le, show ¬ z.2 = z.1 from fun h' => h h'.le]

theorem place_gram (p : ℝ) (k l : Fin n) :
    ∑ x : ConeSwitch.Place n, volP x * coneK p x k * coneK p x l = gram3 n p k l :=
  sum_place (fun z => vol n z * castK p z k * castK p z l) fun z h => by rw [vol_out z h]; ring

theorem surface_hyp {p lam : ℝ} (hB : IsAreaBound (gram3 n p) (area n) lam)
    (w : Fin n → ℝ) (hw : ∀ k, w k * w k * area n k = w k) (F : Fin n → ℝ) :
    quad (fun s t => ∑ x : ConeSwitch.Place n, volP x * coneK p x s * coneK p x t) (fun s => w s * F s) ≤
      lam * ∑ s, w s * F s ^ 2 := by
  have e : (fun s t => ∑ x : ConeSwitch.Place n, volP x * coneK p x s * coneK p x t) = gram3 n p := by
    funext s t; exact place_gram p s t
  rw [e]
  refine (hB _).trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    have := hw k
    calc area n k * (w k * F k) ^ 2 = (w k * w k * area n k) * F k ^ 2 := by ring
      _ = w k * F k ^ 2 := by rw [this]

/-- No self-sustained state below the surface bound. -/
theorem axis_no_switch {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {σ : ℝ} (hσ : 0 ≤ σ) {lam : ℝ}
    (hB : IsAreaBound (gram3 n p) (area n) lam) {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ)
    (hgl : γ * (σ * lam) ≤ 1) (e : ConeSwitch.Place n → ℝ) (he : ∀ x, 0 ≤ e x)
    (hfix : loopMap (axisT n p σ) 0 g e = e) : e = 0 :=
  no_switch_of_surface hg (coneK p) (fun z k => by unfold coneK; exact castK_nonneg h0 h1 z.1 k) volP volP_pos (wA n)
    (fun k => (one_div_pos.mpr (area_pos k)).le) hσ
    (surface_hyp hB (wA n) (fun k => by have := (area_pos k).ne'; unfold wA; field_simp))
    hgl e he hfix

theorem axisT_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {σ : ℝ} (hσ : 0 ≤ σ) (x y : ConeSwitch.Place n) :
    0 ≤ axisT n p σ x y := by
  unfold axisT
  have hK : ∀ (z : ConeSwitch.Place n) (k : Fin n), 0 ≤ coneK p z k := fun z k => by
    unfold coneK; exact castK_nonneg h0 h1 z.1 k
  have hw : ∀ k : Fin n, 0 ≤ wA n k := fun k => by
    unfold wA; exact (one_div_pos.mpr (area_pos k)).le
  exact mul_nonneg (loopM_nonneg (coneK p) hK (wA n) (fun _ => σ) hw (fun _ => hσ) x y)
    (volP_pos y).le

/-- The loop applied to a place pattern, regrouped by surface cell. -/
theorem axisT_apply (p σ : ℝ) (v : ConeSwitch.Place n → ℝ) (x : ConeSwitch.Place n) :
    ∑ y, axisT n p σ x y * v y =
      ∑ s, coneK p x s * wA n s * σ * ∑ y, coneK p y s * volP y * v y := by
  simp only [axisT, loopM, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by ring

/-- What the column of places casting across onto the cell nearest A weighs. -/
theorem col0_vol (hn : 0 < n) :
    ∑ y : ConeSwitch.Place n, volP y * (if y.1.2 = ⟨0, hn⟩ then 1 else 0) =
      ((n:ℝ) ^ 2 - 1/2) / (2 * (n:ℝ) ^ 3) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [volP]
  rw [sum_place (fun z => vol n z * (if z.2 = ⟨0, hn⟩ then 1 else 0))
    (fun z h => by rw [vol_out z h]; ring), Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have : ∑ i : Fin n, vol n (i, ⟨0, hn⟩) = (∑ i : Fin n, tri (i, ⟨0, hn⟩) * mid n i) / (n:ℝ) ^ 2 := by
    rw [Finset.sum_div]; rfl
  rw [this, col_mid]; unfold hq; simp; field_simp; ring

/-- **The loop round the axis switches on for a fine enough lattice.** -/
theorem axis_switch_on (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {σ : ℝ} (hσ : 0 ≤ σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ)
    (hbig : 1 < γ * (σ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))))) :
    ∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap (axisT n p σ) 0 g e = e := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set c0 : Fin n := ⟨0, hn⟩
  set v : ConeSwitch.Place n → ℝ := fun y => if y.1.2 = c0 then 1 else 0 with hv
  have hv0 : ∀ y, 0 ≤ v y := fun y => by simp only [hv]; split_ifs <;> norm_num
  have hT := axisT_nonneg (n := n) h0 h1 hσ
  have hsub : ∀ x, σ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) * v x ≤ ∑ y, axisT n p σ x y * v y := by
    intro x
    by_cases hx : x.1.2 = c0
    · have hvx : v x = 1 := by simp [hv, hx]
      rw [hvx, mul_one, axisT_apply]
      have hterm : ∀ s, 0 ≤ coneK p x s * wA n s * σ * ∑ y, coneK p y s * volP y * v y := by
        intro s
        refine mul_nonneg (mul_nonneg (mul_nonneg (castK_nonneg h0 h1 _ _)
          (one_div_pos.mpr (area_pos s)).le) hσ) (Finset.sum_nonneg fun y _ => ?_)
        exact mul_nonneg (mul_nonneg (castK_nonneg h0 h1 _ _) (volP_pos y).le) (hv0 y)
      have hsingle := Finset.single_le_sum (f := fun s => coneK p x s * wA n s * σ *
        ∑ y, coneK p y s * volP y * v y) (fun s _ => hterm s) (Finset.mem_univ c0)
      refine le_trans ?_ hsingle
      have hKx : 1 - p ≤ coneK p x c0 := by
        unfold coneK castK; rw [ite_t hx]; split_ifs <;> linarith
      have hcol : (1 - p) * (((n:ℝ) ^ 2 - 1/2) / (2 * (n:ℝ) ^ 3)) ≤
          ∑ y, coneK p y c0 * volP y * v y := by
        rw [← col0_vol hn, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hy : y.1.2 = c0
        · have hy' : y.1.2 = ⟨0, hn⟩ := hy
          have : 1 - p ≤ coneK p y c0 := by
            unfold coneK castK; rw [ite_t hy]; split_ifs <;> linarith
          have hc0 : c0 = ⟨0, hn⟩ := rfl
          simp only [hv, hy, hc0, ite_true, mul_one]
          have := (volP_pos y).le
          nlinarith
        · have hy' : ¬ y.1.2 = ⟨0, hn⟩ := hy
          simp [hv, hy, hy']
      have hw0 : wA n c0 = 2 * (n:ℝ) ^ 2 := by
        unfold wA area; rw [mid_eq]; simp [hq, c0]; field_simp
      rw [hw0]
      have h1p : 0 ≤ 1 - p := by linarith
      have hA : 0 ≤ ((n:ℝ) ^ 2 - 1/2) / (2 * (n:ℝ) ^ 3) := by
        apply div_nonneg _ (by positivity)
        have : (1:ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have step1 := mul_le_mul hKx hcol (mul_nonneg h1p hA) (by linarith)
      have key : σ * ((1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n))) =
          (1 - p) * 2 * (n:ℝ) ^ 2 * σ * ((1 - p) * (((n:ℝ) ^ 2 - 1/2) / (2 * (n:ℝ) ^ 3))) := by
        field_simp
      rw [key]
      have : 0 ≤ 2 * (n:ℝ) ^ 2 * σ := by positivity
      calc (1 - p) * 2 * (n:ℝ) ^ 2 * σ * ((1 - p) * (((n:ℝ) ^ 2 - 1/2) / (2 * (n:ℝ) ^ 3)))
          = 2 * (n:ℝ) ^ 2 * σ * ((1 - p) * ((1 - p) * (((n:ℝ) ^ 2 - 1/2) / (2 * (n:ℝ) ^ 3)))) := by ring
        _ ≤ 2 * (n:ℝ) ^ 2 * σ * (coneK p x c0 * ∑ y, coneK p y c0 * volP y * v y) :=
            mul_le_mul_of_nonneg_left step1 this
        _ = coneK p x c0 * (2 * (n:ℝ) ^ 2) * σ * ∑ y, coneK p y c0 * volP y * v y := by ring
    · have : v x = 0 := by simp [hv, hx]
      rw [this, mul_zero]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (hv0 y)
  obtain ⟨e, hfix, s, hs, hse⟩ := switch_on _ hT 0 (fun _ => le_rfl) hg v hv0 _ hsub hbig
  refine ⟨e, fun x => le_trans (mul_nonneg hs.le (hv0 x)) (hse x), ?_, hfix⟩
  intro he0
  have h := hse ⟨(c0, c0), le_rfl⟩
  rw [he0] at h
  simp [hv] at h
  linarith

/-- **No gain is below threshold** for a fine enough lattice. -/
theorem axis_switch_eventually {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) {σ : ℝ} (hσ : 0 < σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ) (hγ : 0 < γ) (n : ℕ)
    (hN : 2 / (γ * σ * (1 - p) ^ 2) < n) :
    ∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap (axisT n p σ) 0 g e = e := by
  have hk : 0 < γ * σ * (1 - p) ^ 2 := by have : 0 < 1 - p := by linarith
                                          positivity
  have hpos : (0:ℝ) < n := lt_trans (by positivity) hN
  have hn : 0 < n := by exact_mod_cast hpos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine axis_switch_on hn h0 h1.le hσ.le hg ?_
  have h2 : (n:ℝ) / 2 ≤ (n:ℝ) - 1 / (2 * n) := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 : 1 < γ * σ * (1 - p) ^ 2 * ((n:ℝ) / 2) := by
    rw [div_lt_iff₀ hk] at hN
    nlinarith
  have h4 : γ * σ * (1 - p) ^ 2 * ((n:ℝ) / 2) ≤ γ * σ * (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) :=
    mul_le_mul_of_nonneg_left h2 hk.le
  nlinarith

/-- No state while gain times share stays at or below one over the upper bound. -/
theorem axis_no_switch_upper {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {σ : ℝ} (hσ : 0 ≤ σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ)
    (hgl : γ * (σ * ((1 - p) ^ 2 * n + p ^ 2 + p * (1 - p) * hsum n)) ≤ 1)
    (e : ConeSwitch.Place n → ℝ) (he : ∀ x, 0 ≤ e x) (hfix : loopMap (axisT n p σ) 0 g e = e) :
    e = 0 :=
  axis_no_switch h0 h1 hσ (lattice_upper h0 h1) hg hgl e he hfix

/-- Every eigenvalue of the lattice round trip lies at or below every area bound. -/
theorem latA3_eigen_le {p lam μ : ℝ} (hB : IsAreaBound (gram3 n p) (area n) lam) {ψ : Fin n → ℝ}
    (h : HasEigen (latA3 n p) μ ψ) : μ ≤ lam :=
  eigen_le_bound hB area_pos h.1 (gram_of_eigen h)

/-! ## All going down -/

theorem latA3_one (k l : Fin n) : latA3 n 1 k l = if k = l then mid n k else 0 := by
  have hn' : (n:ℝ) ≠ 0 := (n_pos_of k).ne'
  have := (hq_pos k).ne'
  rw [latA3_eq]; unfold diagE; split_ifs with h
  · subst h; rw [mid_eq]; field_simp; ring
  · simp

theorem gram3_one (k l : Fin n) : gram3 n 1 k l = if k = l then hq k ^ 2 / (n:ℝ) ^ 3 else 0 := by
  rw [gram3_eq]; unfold diagE; split_ifs <;> ring

/-- The cell at the rim. -/
def lastCell (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

theorem mid_last (hn : 0 < n) : mid n (lastCell hn) = 1 - 1 / (2 * n) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold mid lastCell; simp only
  rw [Nat.cast_sub (by omega)]; field_simp; push_cast; ring

theorem one_bound (hn : 0 < n) : IsAreaBound (gram3 n 1) (area n) (1 - 1 / (2 * n)) := by
  refine schur (gram3_nonneg zero_le_one le_rfl) (gram3_symm 1) (area n) (fun l => 1 / hq l)
    (fun l => one_div_pos.mpr (hq_pos l)) _ fun k => ?_
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hqk := hq_pos k
  simp only [gram3_one, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  unfold area; rw [mid_eq]
  have hle := hq_le k
  rw [show hq k ^ 2 / (n:ℝ) ^ 3 * (1 / hq k) = hq k / (n:ℝ) ^ 3 by field_simp,
    show (1 - 1 / (2 * (n:ℝ))) * (hq k / n / n) * (1 / hq k) = (1 - 1 / (2 * (n:ℝ))) / (n:ℝ) ^ 2 by
      field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 - 1 / (2 * (n:ℝ))) * (n:ℝ) ^ 3 = ((n:ℝ) - 1/2) * (n:ℝ) ^ 2 := by field_simp
  rw [this]
  nlinarith [sq_nonneg (n:ℝ)]

theorem one_eigen (hn : 0 < n) :
    HasEigen (latA3 n 1) (1 - 1 / (2 * n)) (fun k => if k = lastCell hn then 1 else 0) := by
  refine ⟨fun h => by have := congrFun h (lastCell hn); simp at this, fun k => ?_⟩
  simp only [latA3_one, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs with h1
  · subst h1; rw [mid_last hn]
  · ring

/-- **All going down, the round trip is bounded**: its largest value is `1 − 1/(2n) < 1`. -/
theorem one_top (hn : 0 < n) :
    HasEigen (latA3 n 1) (1 - 1 / (2 * n)) (fun k => if k = lastCell hn then 1 else 0) ∧
      IsAreaBound (gram3 n 1) (area n) (1 - 1 / (2 * n)) ∧
      (∀ μ ψ, HasEigen (latA3 n 1) μ ψ → μ ≤ 1 - 1 / (2 * n)) ∧ 1 - 1 / (2 * (n:ℝ)) < 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨one_eigen hn, one_bound hn, fun μ ψ h => latA3_eigen_le (one_bound hn) h, ?_⟩
  have : 0 < 1 / (2 * (n:ℝ)) := by positivity
  linarith

/-- **All going down, the exact switch**: a state exists exactly when `γ σ (1 − 1/(2n)) > 1`. -/
theorem one_switch_iff (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) {g : ℝ → ℝ} {γ : ℝ}
    (hg : Response g γ) :
    (∃ e : ConeSwitch.Place n → ℝ, (∀ x, 0 ≤ e x) ∧ e ≠ 0 ∧ loopMap (axisT n 1 σ) 0 g e = e) ↔
      1 < γ * (σ * (1 - 1 / (2 * n))) := by
  constructor
  · rintro ⟨e, he, hne, hfix⟩
    by_contra hc; push Not at hc
    exact hne (axis_no_switch zero_le_one le_rfl hσ (one_bound hn) hg hc e he hfix)
  · intro hbig
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    set L : Fin n := lastCell hn
    set v : ConeSwitch.Place n → ℝ := fun y => if y.1.1 = L then 1 else 0 with hv
    have hv0 : ∀ y, 0 ≤ v y := fun y => by simp only [hv]; split_ifs <;> norm_num
    have hT := axisT_nonneg (n := n) zero_le_one le_rfl hσ
    have hsub : ∀ x, σ * (1 - 1 / (2 * n)) * v x ≤ ∑ y, axisT n 1 σ x y * v y := by
      intro x
      by_cases hx : x.1.1 = L
      · have hvx : v x = 1 := by simp [hv, hx]
        rw [hvx, mul_one, axisT_apply]
        have hterm : ∀ s, 0 ≤ coneK 1 x s * wA n s * σ * ∑ y, coneK 1 y s * volP y * v y := by
          intro s
          refine mul_nonneg (mul_nonneg (mul_nonneg (castK_nonneg zero_le_one le_rfl _ _)
            (one_div_pos.mpr (area_pos s)).le) hσ) (Finset.sum_nonneg fun y _ => ?_)
          exact mul_nonneg (mul_nonneg (castK_nonneg zero_le_one le_rfl _ _) (volP_pos y).le) (hv0 y)
        refine le_trans ?_ (Finset.single_le_sum (f := fun s => coneK 1 x s * wA n s * σ *
          ∑ y, coneK 1 y s * volP y * v y) (fun s _ => hterm s) (Finset.mem_univ L))
        have hKx : coneK 1 x L = 1 := by unfold coneK castK; simp only [hx, ↓reduceIte]; split_ifs <;> ring
        have hsumL : ∑ y, coneK 1 y L * volP y * v y = hq L * mid n L / (n:ℝ) ^ 2 := by
          have e1 : ∀ y : ConeSwitch.Place n, coneK 1 y L * volP y * v y = volP y * v y := by
            intro y
            by_cases hy : y.1.1 = L
            · have : coneK 1 y L = 1 := by unfold coneK castK; simp only [hy, ↓reduceIte]; split_ifs <;> ring
              rw [this, one_mul]
            · simp [hv, hy]
          rw [Finset.sum_congr rfl fun y _ => e1 y]
          simp only [hv, volP]
          rw [sum_place (fun z => vol n z * (if z.1 = L then 1 else 0))
            (fun z h => by rw [vol_out z h]; ring), Fintype.sum_prod_type]
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          unfold vol
          rw [← Finset.sum_div]; dsimp only; rw [← Finset.sum_mul, row_sum]; rfl
        rw [hKx, hsumL, ← mid_last hn]
        unfold wA area; rw [mid_eq]
        have := hq_pos L
        have hL : L = lastCell hn := rfl
        simp only [hL] at this ⊢
        apply le_of_eq; field_simp
      · have : v x = 0 := by simp [hv, hx]
        rw [this, mul_zero]
        exact Finset.sum_nonneg fun y _ => mul_nonneg (hT x y) (hv0 y)
    obtain ⟨e, hfix, s, hs, hse⟩ := switch_on _ hT 0 (fun _ => le_rfl) hg v hv0 _ hsub
      (by rw [← mul_assoc] at hbig ⊢; linarith)
    refine ⟨e, fun x => le_trans (mul_nonneg hs.le (hv0 x)) (hse x), ?_, hfix⟩
    intro he0
    have h := hse ⟨(L, L), le_rfl⟩
    rw [he0] at h
    simp [hv] at h
    linarith

/-! ## A cut-off near A -/

theorem gram3_div (p : ℝ) (k l : Fin n) : gram3 n p k l * (1 / hq l) =
    (if k = l then diagE n p k / hq k / (n:ℝ) ^ 3 else 0) +
      p * (1 - p) / (n:ℝ) ^ 3 * (hq (max k l) / hq l) := by
  have hn := n_pos_of k
  rw [gram3_eq]
  have := (hq_pos l).ne'
  split_ifs with h
  · subst h; field_simp
  · field_simp; simp

theorem diagE_nonneg {p : ℝ} (k : Fin n) : 0 ≤ diagE n p k := by
  unfold diagE
  have hle := hq_le k; have hge := hq_ge k
  have : 0 ≤ (n:ℝ) ^ 2 - hq k ^ 2 - 1/4 := by nlinarith
  positivity

/-- ADDED candidate encoding, adopts nothing. The surface cells within `δ` of A left out: they
neither count in the round trip nor send back. -/
def gramCut (n : ℕ) (p δ : ℝ) (k l : Fin n) : ℝ :=
  if δ ≤ mid n k ∧ δ ≤ mid n l then gram3 n p k l else 0

theorem cut_bound {p δ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hδ : 0 < δ) :
    IsAreaBound (gramCut n p δ) (area n) (p ^ 2 + (1 - p) ^ 2 / (2 * δ) + p * (1 - p) / δ) := by
  have hc : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  have hlam : 0 ≤ p ^ 2 + (1 - p) ^ 2 / (2 * δ) + p * (1 - p) / δ := by positivity
  refine schur (fun k l => ?_) (fun k l => ?_) (area n) (fun l => 1 / hq l)
    (fun l => one_div_pos.mpr (hq_pos l)) _ fun k => ?_
  · unfold gramCut; split_ifs
    · exact gram3_nonneg h0 h1 k l
    · exact le_rfl
  · unfold gramCut; rw [gram3_symm]
    by_cases h : δ ≤ mid n k ∧ δ ≤ mid n l
    · rw [ite_t h, ite_t ⟨h.2, h.1⟩]
    · rw [ite_f h, ite_f (fun h' => h ⟨h'.2, h'.1⟩)]
  · have hn := n_pos_of k
    have hqk := hq_pos k
    have hR : 0 ≤ (p ^ 2 + (1 - p) ^ 2 / (2 * δ) + p * (1 - p) / δ) * area n k * (1 / hq k) :=
      mul_nonneg (mul_nonneg hlam (area_pos k).le) (one_div_pos.mpr hqk).le
    by_cases hk : δ ≤ mid n k
    · -- each term
      have hterm : ∀ l, gramCut n p δ k l * (1 / hq l) ≤
          (if k = l then diagE n p k / hq k / (n:ℝ) ^ 3 else 0) +
            p * (1 - p) / (n:ℝ) ^ 3 * (1 / δ) := by
        intro l
        unfold gramCut
        by_cases hl : δ ≤ mid n l
        · rw [ite_t ⟨hk, hl⟩, gram3_div]
          have hql := hq_pos l
          have h2 : hq (max k l) / hq l ≤ 1 / δ := by
            rw [div_le_div_iff₀ hql hδ]
            have := hq_le (max k l)
            have : δ * n ≤ hq l := by rw [mid_eq, le_div_iff₀ hn] at hl; linarith
            nlinarith
          have := mul_le_mul_of_nonneg_left h2 (div_nonneg hc (by positivity : (0:ℝ) ≤ (n:ℝ) ^ 3))
          linarith
        · rw [ite_f (fun h => hl h.2), zero_mul]
          have : 0 ≤ (if k = l then diagE n p k / hq k / (n:ℝ) ^ 3 else 0) := by
            split_ifs
            · exact div_nonneg (div_nonneg (diagE_nonneg k) hqk.le) (by positivity)
            · exact le_rfl
          have : 0 ≤ p * (1 - p) / (n:ℝ) ^ 3 * (1 / δ) := by positivity
          linarith
      refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hE : diagE n p k / hq k ≤ p ^ 2 * n + (1 - p) ^ 2 * n / (2 * δ) := by
        rw [div_le_iff₀ hqk]
        have hle := hq_le k
        have hkq : δ * n ≤ hq k := by rw [mid_eq, le_div_iff₀ hn] at hk; linarith
        unfold diagE
        have a1 : p ^ 2 * hq k ^ 2 ≤ p ^ 2 * n * hq k := by
          have : hq k ^ 2 ≤ n * hq k := by nlinarith
          nlinarith [sq_nonneg p]
        have a2 : (1 - p) ^ 2 * ((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / 2 ≤ (1 - p) ^ 2 * n / (2 * δ) * hq k := by
          have : (n:ℝ) ^ 2 ≤ n / δ * hq k := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
          have : ((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / 2 ≤ n / (2 * δ) * hq k := by
            have e : (n:ℝ) / (2 * δ) * hq k = (n / δ * hq k) / 2 := by field_simp
            rw [e]; nlinarith [sq_nonneg (hq k)]
          have h' := mul_le_mul_of_nonneg_left this (sq_nonneg (1 - p))
          calc (1 - p) ^ 2 * ((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / 2
              = (1 - p) ^ 2 * (((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / 2) := by ring
            _ ≤ (1 - p) ^ 2 * ((n:ℝ) / (2 * δ) * hq k) := h'
            _ = (1 - p) ^ 2 * n / (2 * δ) * hq k := by ring
        nlinarith
      have harea : area n k * (1 / hq k) = 1 / (n:ℝ) ^ 2 := by
        unfold area; rw [mid_eq]; field_simp
      rw [mul_assoc, harea]
      have hE' : diagE n p k / hq k / (n:ℝ) ^ 3 ≤ (p ^ 2 * n + (1 - p) ^ 2 * n / (2 * δ)) / (n:ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hE (by positivity)
      have : (p ^ 2 * n + (1 - p) ^ 2 * n / (2 * δ)) / (n:ℝ) ^ 3 +
          (n:ℝ) * (p * (1 - p) / (n:ℝ) ^ 3 * (1 / δ)) =
          (p ^ 2 + (1 - p) ^ 2 / (2 * δ) + p * (1 - p) / δ) * (1 / (n:ℝ) ^ 2) := by
        field_simp
      linarith
    · have : ∀ l, gramCut n p δ k l * (1 / hq l) = 0 := fun l => by
        unfold gramCut; rw [ite_f (fun h => hk h.1), zero_mul]
      rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_const_zero]
      exact hR

/-- ADDED candidate encoding, adopts nothing. Patch weights with the cells within `δ` of A sending
nothing back. -/
def cutW (n : ℕ) (δ : ℝ) (k : Fin n) : ℝ := if δ ≤ mid n k then wA n k else 0
/-- ADDED candidate encoding, adopts nothing. The loop with that cut-off. -/
def axisTcut (n : ℕ) (p σ δ : ℝ) (x y : ConeSwitch.Place n) : ℝ :=
  loopM (coneK p) (cutW n δ) (fun _ => σ) x y * volP y

/-- **With a cut-off near A, no state for small gain, for every lattice.** -/
theorem cut_no_switch {p δ : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hδ : 0 < δ) {σ : ℝ} (hσ : 0 ≤ σ)
    {g : ℝ → ℝ} {γ : ℝ} (hg : Response g γ)
    (hgl : γ * (σ * (p ^ 2 + (1 - p) ^ 2 / (2 * δ) + p * (1 - p) / δ)) ≤ 1)
    (e : ConeSwitch.Place n → ℝ) (he : ∀ x, 0 ≤ e x)
    (hfix : loopMap (axisTcut n p σ δ) 0 g e = e) : e = 0 := by
  refine no_switch_of_surface hg (coneK p) (fun z k => by unfold coneK; exact castK_nonneg h0 h1 z.1 k) volP volP_pos
    (cutW n δ) (fun k => by unfold cutW; split_ifs
                            · exact (one_div_pos.mpr (area_pos k)).le
                            · exact le_rfl) hσ ?_ hgl e he hfix
  intro F
  have e1 : (fun s t => ∑ x : ConeSwitch.Place n, volP x * coneK p x s * coneK p x t) = gram3 n p := by
    funext s t; exact place_gram p s t
  rw [e1]
  set u : Fin n → ℝ := fun s => cutW n δ s * F s with hu
  have hq1 : quad (gram3 n p) u = quad (gramCut n p δ) u := by
    unfold quad
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    unfold gramCut
    by_cases h : δ ≤ mid n k ∧ δ ≤ mid n l
    · rw [ite_t h]
    · rw [ite_f h]
      have : u k = 0 ∨ u l = 0 := by
        by_cases hk : δ ≤ mid n k
        · right; have hl : ¬ δ ≤ mid n l := fun hl => h ⟨hk, hl⟩
          simp [hu, cutW, hl]
        · left; simp [hu, cutW, hk]
      rcases this with h' | h' <;> rw [h'] <;> ring
  rw [hq1]
  refine (cut_bound h0 h1 hδ u).trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hu, cutW]
  split_ifs
  · have := (area_pos k).ne'; unfold wA; field_simp
  · ring

/-! ## The largest value exists -/

section top
variable {S : Type*} [Fintype S]

theorem quad_add_smul {G : S → S → ℝ} (hsym : ∀ k l, G k l = G l k) (u r : S → ℝ) (t : ℝ) :
    quad G (fun k => u k + t * r k) =
      quad G u + 2 * t * ∑ k, r k * ∑ l, G k l * u l + t ^ 2 * quad G r := by
  unfold quad
  have hc : ∑ k, ∑ l, u k * G k l * r l = ∑ k, r k * ∑ l, G k l * u l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym k l]; ring
  have hc' : ∑ k, ∑ l, r k * G k l * u l = ∑ k, r k * ∑ l, G k l * u l := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e : ∀ k l, (u k + t * r k) * G k l * (u l + t * r l) =
      u k * G k l * u l + t * (u k * G k l * r l) + t * (r k * G k l * u l) +
        t ^ 2 * (r k * G k l * r l) := fun k l => by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hc, hc']; ring

theorem wnorm_add_smul (s u r : S → ℝ) (t : ℝ) :
    ∑ k, s k * (u k + t * r k) ^ 2 =
      ∑ k, s k * u k ^ 2 + 2 * t * ∑ k, r k * (s k * u k) + t ^ 2 * ∑ k, s k * r k ^ 2 := by
  have e : ∀ k, s k * (u k + t * r k) ^ 2 =
      s k * u k ^ 2 + 2 * t * (r k * (s k * u k)) + t ^ 2 * (s k * r k ^ 2) := fun k => by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **A largest value with its pattern exists** (finite symmetric form, positive weights): the
maximum of the quadratic form on the weighted unit sphere. -/
theorem exists_top [Nonempty S] {G : S → S → ℝ} (hsym : ∀ k l, G k l = G l k) {s : S → ℝ}
    (hs : ∀ k, 0 < s k) :
    ∃ μ, ∃ ψ : S → ℝ, ψ ≠ 0 ∧ (∀ k, ∑ l, G k l * ψ l = μ * s k * ψ k) ∧ IsAreaBound G s μ := by
  classical
  set N : (S → ℝ) → ℝ := fun u => ∑ k, s k * u k ^ 2 with hN
  set Sph := {u : S → ℝ | N u = 1} with hSph
  have hNc : Continuous N := by simp only [hN]; fun_prop
  have hQc : Continuous (fun u : S → ℝ => quad G u) := by unfold quad; fun_prop
  have hclosed : IsClosed Sph := isClosed_eq hNc continuous_const
  have hsub : Sph ⊆ Set.pi Set.univ (fun k => Set.Icc (-(1 + 1 / s k)) (1 + 1 / s k)) := by
    intro u hu k _
    have hu' : N u = 1 := hu
    have hk : s k * u k ^ 2 ≤ 1 := by
      rw [← hu']
      exact Finset.single_le_sum (f := fun k => s k * u k ^ 2)
        (fun k _ => mul_nonneg (hs k).le (sq_nonneg _)) (Finset.mem_univ k)
    have hk2 : u k ^ 2 ≤ 1 / s k := by rw [le_div_iff₀ (hs k)]; linarith
    have habs : |u k| ≤ 1 + u k ^ 2 := by
      rcases le_total 0 (u k) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_nonpos h]; nlinarith
    exact abs_le.mp (by linarith)
  have hcomp : IsCompact Sph :=
    (isCompact_univ_pi fun k => isCompact_Icc).of_isClosed_subset hclosed hsub
  obtain ⟨k0⟩ := ‹Nonempty S›
  have hne : Sph.Nonempty := by
    refine ⟨fun k => if k = k0 then 1 / Real.sqrt (s k0) else 0, ?_⟩
    show N _ = 1
    simp only [hN]
    rw [Finset.sum_eq_single k0 (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte]
    rw [div_pow, one_pow, Real.sq_sqrt (hs k0).le]; field_simp [(hs k0).ne']
  obtain ⟨u, hu, hmax⟩ := hcomp.exists_isMaxOn hne hQc.continuousOn
  set μ := quad G u
  have hu1 : N u = 1 := hu
  have hbound : IsAreaBound G s μ := by
    intro w
    by_cases hw : N w = 0
    · have hz : ∀ k, w k = 0 := by
        intro k
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hs k).le
          (sq_nonneg (w k)))).mp hw k (Finset.mem_univ _)
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (hs k).ne'
        · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      have : quad G w = 0 := by unfold quad; simp [hz]
      have h0 : ∑ k, s k * w k ^ 2 = 0 := hw
      rw [this, h0, mul_zero]
    · have hwp : 0 < N w := lt_of_le_of_ne (Finset.sum_nonneg fun k _ =>
        mul_nonneg (hs k).le (sq_nonneg _)) (Ne.symm hw)
      set c := 1 / Real.sqrt (N w)
      have hc2 : c ^ 2 = 1 / N w := by rw [div_pow, Real.sq_sqrt hwp.le]; ring
      have hv : (fun k => c * w k) ∈ Sph := by
        show N _ = 1
        simp only [hN, mul_pow]
        rw [show ∑ k, s k * (c ^ 2 * w k ^ 2) = c ^ 2 * N w by
          rw [hN, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, hc2]
        field_simp
      have hq := hmax hv
      have hqs : quad G (fun k => c * w k) = c ^ 2 * quad G w := by
        unfold quad; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hq' : c ^ 2 * quad G w ≤ μ := by rw [← hqs]; exact hq
      rw [hc2] at hq'
      have : quad G w ≤ μ * N w := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hwp] at hq'; linarith
      exact this
  set r : S → ℝ := fun k => ∑ l, G k l * u l - μ * s k * u k with hr
  have hzero : ∀ k, r k = 0 := by
    set A := ∑ k, r k ^ 2 with hA
    set C := quad G r - μ * ∑ k, s k * r k ^ 2 with hC
    have hlin : ∀ t, 2 * t * A + t ^ 2 * C ≤ 0 := by
      intro t
      have h1 := hbound (fun k => u k + t * r k)
      rw [quad_add_smul hsym, wnorm_add_smul] at h1
      have hquu : quad G u = μ * N u := by rw [hu1]; ring
      have hA' : ∑ k, r k * ∑ l, G k l * u l - μ * ∑ k, r k * (s k * u k) = A := by
        rw [hA, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hr]; ring
      have : 2 * t * A + t ^ 2 * C = (quad G u + 2 * t * ∑ k, r k * ∑ l, G k l * u l +
          t ^ 2 * quad G r) - μ * (∑ k, s k * u k ^ 2 + 2 * t * ∑ k, r k * (s k * u k) +
          t ^ 2 * ∑ k, s k * r k ^ 2) := by
        rw [← hA', hC, hquu]; simp only [hN]; ring
      linarith
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hAz : A = 0 := by
      by_contra hne
      have hpos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hne)
      set t := A / (|C| + 1)
      have ht : 0 < t := by positivity
      have h := hlin t
      have hCabs : -|C| ≤ C := neg_abs_le C
      have : t * |C| < A := by
        rw [show t * |C| = A * (|C| / (|C| + 1)) by ring]
        have : |C| / (|C| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hCabs (sq_nonneg t)]
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (r k))).mp hAz k
      (Finset.mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  refine ⟨μ, u, fun h => ?_, fun k => by have := hzero k; simp only [hr] at this; linarith, hbound⟩
  rw [h] at hu1; simp [hN] at hu1
end top

/-- **The largest value round the axis**: it exists, with a pattern, every value lies at or below
it, and it lies between the two bounds. -/
theorem lattice_top3 (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ μ ψ, HasEigen (latA3 n p) μ ψ ∧ (∀ μ' ψ', HasEigen (latA3 n p) μ' ψ' → μ' ≤ μ) ∧
      IsAreaBound (gram3 n p) (area n) μ ∧
      (1 - p) ^ 2 * n + (4 * p - 2 * p ^ 2 - 1) / (2 * n) ≤ μ ∧
      μ ≤ (1 - p) ^ 2 * n + p ^ 2 + p * (1 - p) * hsum n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, ψ, hψ, heig, hB⟩ := exists_top (gram3_symm (n := n) p) (area_pos (n := n))
  have hE : HasEigen (latA3 n p) μ ψ := by
    refine ⟨hψ, fun k => ?_⟩
    have ha := (area_pos k).ne'
    unfold latA3
    have : ∑ l, gram3 n p k l / area n k * ψ l = (∑ l, gram3 n p k l * ψ l) / area n k := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, heig k]; field_simp
  exact ⟨μ, ψ, hE, fun μ' ψ' h => latA3_eigen_le hB h, hB, lattice_lower hn p hB,
    latA3_eigen_le (lattice_upper h0 h1) hE⟩

/-! ## Where the pattern lives -/

/-- The part of the round trip that returns to the same cell, per unit area, less the share cast
across (`latA3 k k = Dg k + p(1 − p)/n`). -/
def Dg (n : ℕ) (p : ℝ) (k : Fin n) : ℝ := diagE n p k / (n * hq k)

theorem quad_split {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (u : Fin n → ℝ) :
    quad (gram3 n p) u ≤ ∑ k, Dg n p k * area n k * u k ^ 2 +
      p * (1 - p) * hsum n * ∑ k, area n k * u k ^ 2 := by
  have hc : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  set Goff : Fin n → Fin n → ℝ := fun k l => p * (1 - p) * hq (max k l) / (n:ℝ) ^ 3 with hGoff
  have hsplit : quad (gram3 n p) u = ∑ k, Dg n p k * area n k * u k ^ 2 + quad Goff u := by
    unfold quad
    have : ∀ k, ∑ l, u k * gram3 n p k l * u l =
        Dg n p k * area n k * u k ^ 2 + ∑ l, u k * Goff k l * u l := by
      intro k
      have hn := n_pos_of k
      have hqk := (hq_pos k).ne'
      have e : ∀ l, u k * gram3 n p k l * u l =
          (if k = l then Dg n p k * area n k * u k ^ 2 else 0) + u k * Goff k l * u l := by
        intro l; rw [gram3_eq]; simp only [hGoff]
        split_ifs with h
        · subst h; unfold Dg area; rw [mid_eq]; field_simp
        · ring
      rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib]
  rw [hsplit]
  have hB : IsAreaBound Goff (area n) (p * (1 - p) * hsum n) := by
    refine schur (fun k l => ?_) (fun k l => ?_) (area n) (fun l => 1 / hq l)
      (fun l => one_div_pos.mpr (hq_pos l)) _ fun k => ?_
    · have := hq_pos (max k l); have := n_pos_of k; simp only [hGoff]; positivity
    · simp only [hGoff, max_comm]
    · have hn := n_pos_of k
      have hS : ∑ l, hq (max k l) / hq l ≤ n * hsum n := by
        unfold hsum; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        have := hq_pos l
        rw [div_le_iff₀ this]
        have := hq_le (max k l)
        field_simp; linarith
      have e : ∑ l, Goff k l * (1 / hq l) = p * (1 - p) / (n:ℝ) ^ 3 * ∑ l, hq (max k l) / hq l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by simp only [hGoff]; ring
      rw [e]
      have harea : area n k * (1 / hq k) = 1 / (n:ℝ) ^ 2 := by
        unfold area; rw [mid_eq]; have := (hq_pos k).ne'; field_simp
      rw [mul_assoc, harea]
      have := mul_le_mul_of_nonneg_left hS (div_nonneg hc (by positivity : (0:ℝ) ≤ (n:ℝ) ^ 3))
      calc p * (1 - p) / (n:ℝ) ^ 3 * ∑ l, hq (max k l) / hq l ≤ p * (1 - p) / (n:ℝ) ^ 3 * (n * hsum n) := this
        _ = p * (1 - p) * hsum n * (1 / (n:ℝ) ^ 2) := by field_simp
  linarith [hB u]

theorem Dg_le {p : ℝ} (k : Fin n) (hk : (k:ℕ) ≠ 0) : Dg n p k ≤ p ^ 2 + (1 - p) ^ 2 * n / 3 := by
  have hn := n_pos_of k
  have hqk := hq_pos k
  have h32 : 3/2 ≤ hq k := by
    unfold hq; have : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    linarith
  have hle := hq_le k
  unfold Dg diagE
  rw [div_le_iff₀ (by positivity)]
  have a1 : p ^ 2 * hq k ^ 2 ≤ p ^ 2 * (n * hq k) := by
    have : hq k ^ 2 ≤ n * hq k := by nlinarith
    nlinarith [sq_nonneg p]
  have a2 : (1 - p) ^ 2 * ((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / 2 ≤ (1 - p) ^ 2 * n / 3 * (n * hq k) := by
    have : ((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / 2 ≤ n / 3 * (n * hq k) := by nlinarith
    have h' := mul_le_mul_of_nonneg_left this (sq_nonneg (1 - p))
    calc (1 - p) ^ 2 * ((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / 2
        = (1 - p) ^ 2 * (((n:ℝ) ^ 2 - hq k ^ 2 - 1/4) / 2) := by ring
      _ ≤ (1 - p) ^ 2 * ((n:ℝ) / 3 * (n * hq k)) := h'
      _ = (1 - p) ^ 2 * n / 3 * (n * hq k) := by ring
  nlinarith

theorem Dg_zero (hn : 0 < n) (p : ℝ) :
    Dg n p ⟨0, hn⟩ = p ^ 2 / (2 * n) + (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Dg diagE hq; simp; field_simp; ring

/-- The gap between the cell nearest A and every other cell. -/
def gapN (n : ℕ) (p : ℝ) : ℝ :=
  p ^ 2 / (2 * n) + (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) - (p ^ 2 + (1 - p) ^ 2 * n / 3)

/-- **Concentration toward A.** Any pattern whose quotient is at least that of the cell nearest A
(the leading pattern among them) puts at most `p(1 − p)·hsum n / gapN n p` of its area-weighted
square on the cells other than the one nearest A. -/
theorem concentrate (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (u : Fin n → ℝ)
    (hu : Dg n p ⟨0, hn⟩ * ∑ k, area n k * u k ^ 2 ≤ quad (gram3 n p) u) :
    gapN n p * ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * u k ^ 2 ≤
      p * (1 - p) * hsum n * ∑ k, area n k * u k ^ 2 := by
  set c0 : Fin n := ⟨0, hn⟩
  have hsp := quad_split h0 h1 u
  have hD : ∑ k, Dg n p k * area n k * u k ^ 2 ≤
      Dg n p c0 * (area n c0 * u c0 ^ 2) +
        (p ^ 2 + (1 - p) ^ 2 * n / 3) * ∑ k ∈ Finset.univ.erase c0, area n k * u k ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0), Finset.mul_sum]
    have : ∑ k ∈ Finset.univ.erase c0, Dg n p k * area n k * u k ^ 2 ≤
        ∑ k ∈ Finset.univ.erase c0, (p ^ 2 + (1 - p) ^ 2 * n / 3) * (area n k * u k ^ 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk0 : k ≠ c0 := Finset.ne_of_mem_erase hk
      have hk' : (k:ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
      have := Dg_le (p := p) k hk'
      have := mul_nonneg (area_pos k).le (sq_nonneg (u k))
      nlinarith
    linarith
  have hsplitN : ∑ k, area n k * u k ^ 2 =
      area n c0 * u c0 ^ 2 + ∑ k ∈ Finset.univ.erase c0, area n k * u k ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ c0)).symm
  have hDz : Dg n p c0 = p ^ 2 / (2 * n) + (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) := Dg_zero hn p
  set a0 := area n c0 * u c0 ^ 2
  set R := ∑ k ∈ Finset.univ.erase c0, area n k * u k ^ 2
  set D1 := p ^ 2 + (1 - p) ^ 2 * n / 3
  rw [hsplitN] at hu hsp ⊢
  unfold gapN; rw [← hDz]
  have key : (Dg n p c0 - D1) * R = Dg n p c0 * (a0 + R) - (Dg n p c0 * a0 + D1 * R) := by ring
  change (Dg n p c0 - D1) * R ≤ _
  linarith

theorem quad_weighted {G : Fin n → Fin n → ℝ} {s ψ : Fin n → ℝ} {μ : ℝ}
    (heig : ∀ k, ∑ l, G k l * ψ l = μ * s k * ψ k) : quad G ψ = μ * ∑ k, s k * ψ k ^ 2 := by
  unfold quad; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∑ l, ψ k * G k l * ψ l = ψ k * ∑ l, G k l * ψ l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [this, heig k]; ring

theorem top_concentrates (hn : 0 < n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ μ ψ, HasEigen (latA3 n p) μ ψ ∧ (∀ μ' ψ', HasEigen (latA3 n p) μ' ψ' → μ' ≤ μ) ∧
      gapN n p * ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, area n k * ψ k ^ 2 ≤
        p * (1 - p) * hsum n * ∑ k, area n k * ψ k ^ 2 := by
  obtain ⟨μ, ψ, hE, htop, hB, -, -⟩ := lattice_top3 hn h0 h1
  refine ⟨μ, ψ, hE, htop, concentrate hn h0 h1 ψ ?_⟩
  have hge : Dg n p ⟨0, hn⟩ ≤ μ := by
    have h := bound_ge_cell hB ⟨0, hn⟩ (area_pos _)
    have e : gram3 n p ⟨0, hn⟩ ⟨0, hn⟩ / area n ⟨0, hn⟩ = latA3 n p ⟨0, hn⟩ ⟨0, hn⟩ := rfl
    rw [e, latA3_eq] at h
    simp only [↓reduceIte, max_self] at h
    unfold Dg
    have hc : 0 ≤ p * (1 - p) * hq (⟨0, hn⟩ : Fin n) / (n * hq (⟨0, hn⟩ : Fin n)) := by
      have := hq_pos (⟨0, hn⟩ : Fin n); have : (0:ℝ) < n := by exact_mod_cast hn
      have : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
      positivity
    rw [add_div] at h
    linarith
  rw [quad_weighted (gram_of_eigen hE)]
  exact mul_le_mul_of_nonneg_right hge
    (Finset.sum_nonneg fun k _ => mul_nonneg (area_pos k).le (sq_nonneg _))

open Filter Topology in
/-- The bound on the share off the cell nearest A tends to zero (`p < 1`). -/
theorem share_bound_tendsto {p : ℝ} (h1 : p < 1) :
    Tendsto (fun n : ℕ => p * (1 - p) * hsum n / gapN n p) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hg : Tendsto (fun n : ℕ => (1 - p) ^ 2 * (2/3) + (p ^ 2 - (1 - p) ^ 2) / 2 *
      ((1:ℝ) / n * (1 / n)) - p ^ 2 * ((1:ℝ) / n)) atTop (𝓝 ((1 - p) ^ 2 * (2/3))) := by
    simpa using (tendsto_const_nhds.add ((hinv.mul hinv).const_mul ((p ^ 2 - (1 - p) ^ 2) / 2))).sub
      (hinv.const_mul (p ^ 2))
  have hne : (1 - p) ^ 2 * (2/3) ≠ 0 := by
    have : 0 < 1 - p := by linarith
    positivity
  have h := (hsum_div_tendsto.const_mul (p * (1 - p))).div hg hne
  rw [mul_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold gapN
  simp only [Pi.div_apply]
  rw [show (1 - p) ^ 2 * (2/3) + (p ^ 2 - (1 - p) ^ 2) / 2 * ((1:ℝ) / n * (1 / n)) - p ^ 2 * ((1:ℝ) / n)
      = (p ^ 2 / (2 * n) + (1 - p) ^ 2 * ((n:ℝ) - 1 / (2 * n)) - (p ^ 2 + (1 - p) ^ 2 * n / 3)) / n by
    field_simp; ring]
  rw [mul_div_assoc', div_div_div_cancel_right₀ hn']

/-! ## Which counts give a bounded round trip: the part returned to the same patch -/

section family
open Filter Topology Set

/-- ADDED candidate encoding, adopts nothing. Places weighted by `r^a`, surface measured by `ρ^b`:
the part of the round trip returned to the patch at `ρ` (down share from the places whose down
point is `ρ`, across share from the places whose across point is `ρ`), in closed form. -/
def diagAB (a b p ρ : ℝ) : ℝ :=
  (p ^ 2 * ρ ^ (a + 1) + (1 - p) ^ 2 * ((1 - ρ ^ (a + 1)) / (a + 1))) / ρ ^ b

theorem diagAB_integral {a : ℝ} (ha : -1 < a) (b p : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    diagAB a b p ρ = (p ^ 2 * (ρ ^ a * ρ) + (1 - p) ^ 2 * ∫ r in ρ..1, r ^ a) / ρ ^ b := by
  unfold diagAB
  rw [integral_rpow (Or.inl ha), Real.one_rpow, Real.rpow_add_one hρ.ne']

theorem diagAB_flat (p ρ : ℝ) : diagAB 0 0 p ρ = mLine p ρ := by
  unfold diagAB mLine; simp

theorem diagAB_volume (p ρ : ℝ) :
    diagAB 1 1 p ρ = (p ^ 2 * ρ ^ 2 + (1 - p) ^ 2 * ((1 - ρ ^ 2) / 2)) / ρ := by
  unfold diagAB
  rw [Real.rpow_one, show (1:ℝ) + 1 = (2:ℕ) by norm_num, Real.rpow_natCast]
  norm_num

/-- With some share cast across, surface measured by `ρ^b` with `b > 0` makes the part returned to
the same patch unbounded toward A, for every place weight `r^a` with `a > −1`. -/
theorem diagAB_unbounded {a b p : ℝ} (ha : -1 < a) (hb : 0 < b) (hp : p < 1) :
    Tendsto (diagAB a b p) (𝓝[>] 0) atTop := by
  have ha1 : 0 < a + 1 := by linarith
  have hC : 0 < (1 - p) ^ 2 * (1 / 2 / (a + 1)) := by
    have : 0 < 1 - p := by linarith
    positivity
  have hpow : Tendsto (fun ρ : ℝ => ρ ^ (a + 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (a + 1) (Or.inr ha1.le)).tendsto
    rw [Real.zero_rpow ha1.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hpb : Tendsto (fun ρ : ℝ => ρ ^ b) (𝓝[>] 0) (𝓝[>] 0) := by
    have h := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
    rw [Real.zero_rpow hb.ne'] at h
    refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ρ hρ using Real.rpow_pos_of_pos hρ b
  have hinv := (hpb.inv_tendsto_nhdsGT_zero).const_mul_atTop hC
  refine tendsto_atTop_mono' _ ?_ hinv
  filter_upwards [self_mem_nhdsWithin, hpow.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with ρ hρ hsmall
  have hρ' : 0 < ρ := hρ
  have hρb := Real.rpow_pos_of_pos hρ' b
  have hρa := Real.rpow_pos_of_pos hρ' (a + 1)
  simp only [Pi.inv_apply]
  unfold diagAB
  rw [← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ hρb.le
  have h1 : (1 - p) ^ 2 * (1 / 2 / (a + 1)) ≤ (1 - p) ^ 2 * ((1 - ρ ^ (a + 1)) / (a + 1)) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply div_le_div_of_nonneg_right _ ha1.le
    linarith
  have : 0 ≤ p ^ 2 * ρ ^ (a + 1) := mul_nonneg (sq_nonneg _) hρa.le
  linarith

/-- With surface measured by `ρ^b`, `b ≤ 0`, the part returned to the same patch is bounded on the
whole surface. -/
theorem diagAB_bounded {a b p : ℝ} (ha : -1 < a) (hb : b ≤ 0) {ρ : ℝ} (hρ : ρ ∈ Ioc (0:ℝ) 1) :
    0 ≤ diagAB a b p ρ ∧ diagAB a b p ρ ≤ p ^ 2 + (1 - p) ^ 2 / (a + 1) := by
  have ha1 : 0 < a + 1 := by linarith
  have hρa := Real.rpow_pos_of_pos hρ.1 (a + 1)
  have hρa1 : ρ ^ (a + 1) ≤ 1 := Real.rpow_le_one hρ.1.le hρ.2 ha1.le
  have hρb := Real.rpow_pos_of_pos hρ.1 b
  have hρb1 : 1 ≤ ρ ^ b := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ.1 hρ.2 hb
  have hnum0 : 0 ≤ p ^ 2 * ρ ^ (a + 1) + (1 - p) ^ 2 * ((1 - ρ ^ (a + 1)) / (a + 1)) := by
    have : 0 ≤ (1 - ρ ^ (a + 1)) / (a + 1) := div_nonneg (by linarith) ha1.le
    positivity
  have hnum1 : p ^ 2 * ρ ^ (a + 1) + (1 - p) ^ 2 * ((1 - ρ ^ (a + 1)) / (a + 1)) ≤
      p ^ 2 + (1 - p) ^ 2 / (a + 1) := by
    have e1 : p ^ 2 * ρ ^ (a + 1) ≤ p ^ 2 := by nlinarith [sq_nonneg p]
    have e2 : (1 - p) ^ 2 * ((1 - ρ ^ (a + 1)) / (a + 1)) ≤ (1 - p) ^ 2 / (a + 1) := by
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ ha1.le
      nlinarith [sq_nonneg (1 - p)]
    linarith
  unfold diagAB
  refine ⟨div_nonneg hnum0 hρb.le, ?_⟩
  rw [div_le_iff₀ hρb]
  have : 0 ≤ p ^ 2 + (1 - p) ^ 2 / (a + 1) := by positivity
  nlinarith

/-- All going down, the part returned is `ρ^(a + 1 − b)`. -/
theorem diagAB_down (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : diagAB a b 1 ρ = ρ ^ (a + 1 - b) := by
  unfold diagAB
  rw [Real.rpow_sub hρ]; simp

theorem diagAB_down_bounded {a b : ℝ} (hab : b ≤ a + 1) {ρ : ℝ} (hρ : ρ ∈ Ioc (0:ℝ) 1) :
    diagAB a b 1 ρ ≤ 1 := by
  rw [diagAB_down a b hρ.1]
  exact Real.rpow_le_one hρ.1.le hρ.2 (by linarith)

theorem diagAB_down_unbounded {a b : ℝ} (hab : a + 1 < b) :
    Tendsto (diagAB a b 1) (𝓝[>] 0) atTop := by
  have hneg : a + 1 - b < 0 := by linarith
  have h := tendsto_rpow_neg_nhdsGT_zero hneg
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (diagAB_down a b hρ).symm

/-- Near the rim the part returned tends to `p²` for every `(a, b)`. -/
theorem diagAB_rim (a b p : ℝ) : Tendsto (diagAB a b p) (𝓝 1) (𝓝 (p ^ 2)) := by
  have hc : ContinuousAt (diagAB a b p) 1 := by
    unfold diagAB
    have h1 : ContinuousAt (fun ρ : ℝ => ρ ^ (a + 1)) 1 :=
      Real.continuousAt_rpow_const 1 (a + 1) (Or.inl one_ne_zero)
    have h2 : ContinuousAt (fun ρ : ℝ => ρ ^ b) 1 := Real.continuousAt_rpow_const 1 b (Or.inl one_ne_zero)
    refine ContinuousAt.div ?_ h2 (by simp)
    exact (continuousAt_const.mul h1).add (continuousAt_const.mul ((continuousAt_const.sub h1).div_const _))
  have := hc.tendsto
  simpa [diagAB] using this

end family

theorem diagAB_ringArea (p : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (p ^ 2 * ρ ^ 2 + (1 - p) ^ 2 * ((1 - ρ ^ 2) / 2)) / ObeliskV1.ArrivalProfile.ringArea ρ =
      diagAB 1 1 p ρ / √2 := by
  rw [diagAB_volume]; unfold ObeliskV1.ArrivalProfile.ringArea
  have : (0:ℝ) < √2 := by positivity
  field_simp

/-- The lattice's same-cell part is the continuum one at the cell midpoint, less a term of order
`1/n`: `Dg k = diagAB 1 1 p ρ_k − (1 − p)²/(8 n² ρ_k)`. -/
theorem Dg_eq_diagAB (p : ℝ) (k : Fin n) :
    Dg n p k = diagAB 1 1 p (mid n k) - (1 - p) ^ 2 / (8 * (n:ℝ) ^ 2 * mid n k) := by
  have hn := (n_pos_of k).ne'
  have := (hq_pos k).ne'
  rw [diagAB_volume]; unfold Dg diagE; rw [mid_eq]; field_simp; ring

/-- **No largest value as the lattice is refined** (`p < 1`): every area bound eventually exceeds
any given number. -/
theorem no_uniform_bound {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (Λ : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ lam, IsAreaBound (gram3 n p) (area n) lam → Λ < lam := by
  have hk : 0 < (1 - p) ^ 2 := by have : 0 < 1 - p := by linarith
                                  positivity
  refine ⟨⌈(|Λ| + 1) / (1 - p) ^ 2⌉₊ + 1, fun n hn lam hB => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hlow := lattice_lower hn0 p hB
  have hc : (|Λ| + 1) / (1 - p) ^ 2 < n := by
    have := Nat.le_ceil ((|Λ| + 1) / (1 - p) ^ 2)
    have : ((⌈(|Λ| + 1) / (1 - p) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this; linarith
  rw [div_lt_iff₀ hk] at hc
  have hq : -1/2 ≤ (4 * p - 2 * p ^ 2 - 1) / (2 * n) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have := le_abs_self Λ
  nlinarith

end

end ObeliskV1.RoundTheAxis
