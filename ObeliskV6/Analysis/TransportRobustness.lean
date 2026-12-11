import Mathlib

/-!
# Boundary transports on a graph: gauge, error propagation along paths and loops, and a sharp
# privacy bound

Mathlib. The deterministic, algebraic parts of `STOCH-010-R4` (boundary composition and
robustness), for the transports of `Bridges.PortTransport` and `Bridges.SelfDualHolonomy` read as
rotations: a finite graph whose edges carry transports `R_e`, estimated by `R̂_e`.

**1. Error propagation along paths** ((C.9)–(C.11), Theorem C2).
* `telescope`: in any normed ring with `‖1‖ = 1`, for products of factors of norm at most `1`,
  `‖∏ R̂ₖ − ∏ Rₖ‖ ≤ Σ ‖R̂ₖ − Rₖ‖`. For rotations (operator norm `1`) this is (C.9), for every path,
  including paths with repeated edges, with no union over paths.
* `trace_error`: if `|tr A| ≤ 3‖A‖` (true for `3 × 3` matrices in the operator norm), the loop's
  trace error is at most `3 Σ εₖ` (C.10); `cos_error`: with `tr H = 1 + 2 cos φ` for a rotation by
  `φ`, `|cos φ̂ − cos φ| ≤ (3/2) Σ εₖ` (C.11).
* `edge_error_compensated`: for `E = R R̂ᵀ` with `‖R̂ᵀ‖ ≤ 1`, `‖E − 1‖ ≤ ‖R − R̂‖` (the step of
  Lemma C3).

**2. Gauge covariance** ((C.7)–(C.8)). `gauge_path`: under frame changes `Qᵢ` at the vertices,
`R'ᵢⱼ = Qᵢ Rᵢⱼ Qⱼ⁻¹`, a path's transport becomes `Q_end R_P Q_start⁻¹`; `gauge_trace`: a loop's
holonomy is conjugated, so its trace is unchanged.

**3. A sharp total-variation bound** ((C.20)–(C.21)). For an affine qubit channel `r ↦ Mr + t`
followed by product readout of visibility `λ`, two incoming Bloch vectors `r, r'` give binary laws
at total-variation distance `(λ/2) |a·(r − r')| |b·t|` (`tv_formula`, by definition of the two laws);
`tv_le`: this is at most `λ‖t‖` for unit axes and Bloch vectors in the ball; `tv_attained`: equality
at `r = a`, `r' = −a`, `b = t/‖t‖`. So `sup TV = λ‖t‖` exactly.

**4. The compensated signed-cycle mean** ((C.25), Lemma C3). `compensated_mean_error`: if each of
the `n` blocks of the mean error has norm at most `2λε` (two neighbours, each contributing at most
`λ‖E − 1‖ ≤ λε` by `edge_error_compensated`), the whole error vector has norm at most `2λ√n ε`. This
joins `Forms.SignedCycle`: the logical score is the signed cycle sum `s(u)`, with `D = n cos(π/n) − s`.

**Not here.** The probabilistic parts (Hoeffding (C.1)–(C.2), Procrustes calibration (C.4)–(C.5),
the killed-moment Theorem C4) and the entropy bounds (C.14), which belong with the Information
modules. The source document credits Fritz (arXiv:1005.3421) for the setting of sequential
correlations it builds on.
-/
namespace ObeliskV6.Analysis.TransportRobustness

open scoped BigOperators

/-! ## 1. Error propagation along paths -/

section Telescope
variable {A : Type*} [NormedRing A] [NormOneClass A]

/-- **Telescoping.** For factors of norm at most `1`, the error of a product is at most the sum of
the errors of its factors. -/
theorem telescope : ∀ (Rs Rhs : List A), Rs.length = Rhs.length →
    (∀ x ∈ Rs, ‖x‖ ≤ 1) → (∀ x ∈ Rhs, ‖x‖ ≤ 1) →
    ‖Rhs.prod - Rs.prod‖ ≤ ((List.zipWith (fun r rh => ‖rh - r‖) Rs Rhs).sum)
  | [], [], _, _, _ => by simp
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | r :: rs, rh :: rhs, h, h1, h2 => by
    simp only [List.prod_cons, List.zipWith_cons_cons, List.sum_cons]
    have hl : rs.length = rhs.length := by simpa using h
    have ih := telescope rs rhs hl (fun x hx => h1 x (by simp [hx]))
      (fun x hx => h2 x (by simp [hx]))
    have hrh : ‖rh‖ ≤ 1 := h2 rh (by simp)
    have hp : ‖rs.prod‖ ≤ 1 := by
      have : ∀ l : List A, (∀ x ∈ l, ‖x‖ ≤ 1) → ‖l.prod‖ ≤ 1 := by
        intro l hl'
        induction l with
        | nil => simp
        | cons x l ihl =>
          simp only [List.prod_cons]
          calc ‖x * l.prod‖ ≤ ‖x‖ * ‖l.prod‖ := norm_mul_le _ _
            _ ≤ 1 * 1 := mul_le_mul (hl' x (by simp)) (ihl fun y hy => hl' y (by simp [hy]))
                (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      exact this rs fun x hx => h1 x (by simp [hx])
    have e : rh * rhs.prod - r * rs.prod = rh * (rhs.prod - rs.prod) + (rh - r) * rs.prod := by
      noncomm_ring
    rw [e]
    calc ‖rh * (rhs.prod - rs.prod) + (rh - r) * rs.prod‖
        ≤ ‖rh * (rhs.prod - rs.prod)‖ + ‖(rh - r) * rs.prod‖ := norm_add_le _ _
      _ ≤ ‖rh‖ * ‖rhs.prod - rs.prod‖ + ‖rh - r‖ * ‖rs.prod‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * ‖rhs.prod - rs.prod‖ + ‖rh - r‖ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hrh (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
      _ ≤ ‖rh - r‖ + (List.zipWith (fun r rh => ‖rh - r‖) rs rhs).sum := by linarith

omit [NormOneClass A] in
/-- The step of Lemma C3: `‖R R̂ᵀ − 1‖ ≤ ‖R − R̂‖` when `R̂ R̂ᵀ = 1` and `‖R̂ᵀ‖ ≤ 1`. -/
theorem edge_error_compensated (R Rh RhT : A) (hinv : Rh * RhT = 1) (hT : ‖RhT‖ ≤ 1) :
    ‖R * RhT - 1‖ ≤ ‖R - Rh‖ := by
  have e : R * RhT - 1 = (R - Rh) * RhT := by rw [sub_mul, hinv]
  rw [e]
  calc ‖(R - Rh) * RhT‖ ≤ ‖R - Rh‖ * ‖RhT‖ := norm_mul_le _ _
    _ ≤ ‖R - Rh‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg _)
    _ = ‖R - Rh‖ := mul_one _

end Telescope

/-- (C.10): if `|tr A| ≤ 3‖A‖`, the trace error of a loop is at most `3 Σ εₖ`. -/
theorem trace_error {A : Type*} [NormedAddCommGroup A] (tr : A → ℝ) (htr_sub : ∀ x y, tr x - tr y = tr (x - y))
    (htr : ∀ x, |tr x| ≤ 3 * ‖x‖) (H Hh : A) (S : ℝ) (hS : ‖Hh - H‖ ≤ S) :
    |tr Hh - tr H| ≤ 3 * S := by
  rw [htr_sub]; exact (htr _).trans (by linarith)

/-- (C.11): with `tr H = 1 + 2 cos φ`, `|cos φ̂ − cos φ| ≤ (3/2) S` when the trace error is at most
`3S`. -/
theorem cos_error (trH trHh c ch S : ℝ) (h1 : trH = 1 + 2 * c) (h2 : trHh = 1 + 2 * ch)
    (h : |trHh - trH| ≤ 3 * S) : |ch - c| ≤ 3 / 2 * S := by
  have : trHh - trH = 2 * (ch - c) := by rw [h1, h2]; ring
  rw [this, abs_mul, abs_two] at h
  linarith

/-! ## 2. Gauge covariance -/

section Gauge
variable {G : Type*} [Group G]

/-- A path through vertices `v₀, v₁, …`: transports `R i` from vertex `i` to vertex `i+1`; frame
changes `Q i` at the vertices act by `R' i = Q (i+1) * R i * (Q i)⁻¹`. The path transport
`R(k−1) ⋯ R 0` becomes `Q k * (R(k−1) ⋯ R 0) * (Q 0)⁻¹`. -/
def pathProd (R : ℕ → G) : ℕ → G
  | 0 => 1
  | k + 1 => R k * pathProd R k

theorem gauge_path (R Q : ℕ → G) (k : ℕ) :
    pathProd (fun i => Q (i + 1) * R i * (Q i)⁻¹) k = Q k * pathProd R k * (Q 0)⁻¹ := by
  induction k with
  | zero => simp [pathProd]
  | succ k ih => simp only [pathProd, ih]; group

end Gauge

/-- **A loop's holonomy is conjugated, so its trace is unchanged.** -/
theorem gauge_trace {n : Type*} [Fintype n] [DecidableEq n] (H Q Qinv : Matrix n n ℝ)
    (hQ : Qinv * Q = 1) : Matrix.trace (Q * H * Qinv) = Matrix.trace H := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-! ## 3. A sharp total-variation bound -/

section TV
local notation "E3" => EuclideanSpace ℝ (Fin 3)
open RealInnerProductSpace

/-- The total-variation distance of the two binary readout laws (C.19)–(C.20). -/
noncomputable def tv (lam : ℝ) (M : E3 →L[ℝ] E3) (t a b r r' : E3) : ℝ :=
  |(1 + lam * (⟪b, M a⟫ + ⟪a, r⟫ * ⟪b, t⟫)) / 2 - (1 + lam * (⟪b, M a⟫ + ⟪a, r'⟫ * ⟪b, t⟫)) / 2|

theorem tv_formula (lam : ℝ) (M : E3 →L[ℝ] E3) (t a b r r' : E3) :
    tv lam M t a b r r' = |lam| / 2 * |⟪a, r - r'⟫| * |⟪b, t⟫| := by
  unfold tv
  rw [inner_sub_right]
  rw [show (1 + lam * (⟪b, M a⟫ + ⟪a, r⟫ * ⟪b, t⟫)) / 2 - (1 + lam * (⟪b, M a⟫ + ⟪a, r'⟫ * ⟪b, t⟫)) / 2
      = lam / 2 * ((⟪a, r⟫ - ⟪a, r'⟫) * ⟪b, t⟫) by ring]
  rw [abs_mul, abs_mul, abs_div, abs_two]; ring

/-- **`TV ≤ λ‖t‖`.** -/
theorem tv_le (lam : ℝ) (hl : 0 ≤ lam) (M : E3 →L[ℝ] E3) (t a b r r' : E3) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hr : ‖r‖ ≤ 1) (hr' : ‖r'‖ ≤ 1) : tv lam M t a b r r' ≤ lam * ‖t‖ := by
  rw [tv_formula]
  have h1 : |⟪a, r - r'⟫| ≤ 2 := by
    calc |⟪a, r - r'⟫| ≤ ‖a‖ * ‖r - r'‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (‖r‖ + ‖r'‖) := by rw [ha]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_one
      _ ≤ 2 := by linarith
  have h2 : |⟪b, t⟫| ≤ ‖t‖ := by
    calc |⟪b, t⟫| ≤ ‖b‖ * ‖t‖ := abs_real_inner_le_norm _ _
      _ = ‖t‖ := by rw [hb, one_mul]
  rw [abs_of_nonneg hl]
  calc lam / 2 * |⟪a, r - r'⟫| * |⟪b, t⟫| ≤ lam / 2 * 2 * ‖t‖ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) h2 (abs_nonneg _)
        positivity
    _ = lam * ‖t‖ := by ring

/-- **The bound is attained** at `r = a`, `r' = −a`, `b = t/‖t‖`. -/
theorem tv_attained (lam : ℝ) (hl : 0 ≤ lam) (M : E3 →L[ℝ] E3) (t a : E3) (ha : ‖a‖ = 1)
    (ht : t ≠ 0) : tv lam M t a (‖t‖⁻¹ • t) a (-a) = lam * ‖t‖ := by
  rw [tv_formula]
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have e1 : ⟪a, a - -a⟫ = 2 := by
    rw [sub_neg_eq_add, inner_add_right, real_inner_self_eq_norm_sq, ha]; norm_num
  have e2 : ⟪‖t‖⁻¹ • t, t⟫ = ‖t‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
  rw [e1, e2, abs_of_nonneg hl, abs_two, abs_of_nonneg (norm_nonneg _)]; ring

end TV

/-! ## 4. The compensated signed-cycle mean -/

/-- **(C.25).** If each of the `n` blocks of the error has norm at most `2λε`, the whole error
vector (the `ℓ²` sum of the blocks) has norm at most `2λ√n ε`. -/
theorem compensated_mean_error {n : ℕ} (e : Fin n → ℝ) (lam eps : ℝ) (hl : 0 ≤ lam) (he : 0 ≤ eps)
    (hblock : ∀ i, |e i| ≤ 2 * lam * eps) :
    Real.sqrt (∑ i, e i ^ 2) ≤ 2 * lam * Real.sqrt n * eps := by
  have hsum : ∑ i, e i ^ 2 ≤ n * (2 * lam * eps) ^ 2 := by
    calc ∑ i, e i ^ 2 ≤ ∑ _i : Fin n, (2 * lam * eps) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          exact (sq_le_sq' (by linarith [abs_le.mp (hblock i)]) (abs_le.mp (hblock i)).2)
      _ = n * (2 * lam * eps) ^ 2 := by simp
  calc Real.sqrt (∑ i, e i ^ 2) ≤ Real.sqrt (n * (2 * lam * eps) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * lam * Real.sqrt n * eps := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]; ring

end ObeliskV6.Analysis.TransportRobustness
