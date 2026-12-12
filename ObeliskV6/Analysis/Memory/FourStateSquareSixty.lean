import ObeliskV6.Analysis.Memory.FourStateOperationalBridge

/-!
# Four bounded states for the damped reflections with a sixty-degree product

The square has consecutive plane vertices `(1,-d)`, `(d,1)`, `(-1,d)`, `(-d,-1)`,
where `d = sin(15°)/(1 + cos(15°))`. This scale keeps both response coordinates bounded
by one. Each transition column puts its two directed weights on consecutive vertices and
divides the remaining mass equally among all four. The same readout and preparation
distributions work throughout the interval `0 ≤ a`, `3*a^2 ≤ 2`.
-/

namespace ObeliskV6.Analysis.Memory.FourStateSquareSixty

open Matrix
open ObeliskV6.Analysis.Memory.FourStateOperationalBound
open ObeliskV6.Analysis.Memory.FourStateOperationalBridge

noncomputable section

/-- Normalisation followed by the two observed response coordinates. -/
def gates (a : ℝ) : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![1, 0, 0; 0, a, 0; 0, 0, -a],
    !![1, 0, 0; 0, a/2, a*Real.sqrt 3/2; 0, a*Real.sqrt 3/2, -a/2]]

/-- A square readout in cyclic column order. -/
def readout (d : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 1, 1, 1; 1, d, -1, -d; -d, 1, d, -1]

/-- Directed masses `p`, `q` in rows `-j`, `1-j` modulo four, plus the uniform remainder. -/
def table (p q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let h := (1-p-q)/4
  !![p+h, q+h, h, h;
     q+h, h, h, p+h;
     h, h, p+h, q+h;
     h, p+h, q+h, h]

/-- Probability columns for the half-contrast diamond in square coordinates. -/
def mix (x y : ℝ) : Fin 4 → ℝ :=
  ![(1+x)/4, (1+y)/4, (1-x)/4, (1-y)/4]

private theorem table_stochastic (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1) :
    ColStoch (table p q) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [table] <;> linarith
  · intro j
    fin_cases j <;> simp [table, Fin.sum_univ_four] <;> ring

private theorem table_action (p q d x y : ℝ) (hx : p+d*q = x) (hy : q-d*p = y) :
    readout d * table p q =
      !![1, 1, 1, 1; x, y, -x, -y; y, -x, -y, x] := by
  subst x
  subst y
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [readout, table, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem holds_point (d x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (∀ j, 0 ≤ mix x y j) ∧ ∑ j, mix x y j = 1 ∧
      readout d *ᵥ mix x y = ![1, (x+d*y)/2, (y-d*x)/2] := by
  obtain ⟨hx₀, hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀, hy₁⟩ := abs_le.mp hy
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [mix] <;> linarith
  · simp [mix, Fin.sum_univ_four]
    ring
  · funext i
    fin_cases i <;> simp [readout, mix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem holds_diamond (d : ℝ) (hd : |d| ≤ 1) (i : Fin 4) :
    ∃ μ : Fin 4 → ℝ, (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j = 1 ∧
      readout d *ᵥ μ = diamond (1/2) i := by
  let u := (1+d^2)⁻¹
  have hu : |u| ≤ 1 := by
    have h0 : 0 < u := by unfold u; positivity
    rw [abs_of_pos h0]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg d] : 1 ≤ 1+d^2)
  have hd' : |d*u| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hd hu (abs_nonneg u) zero_le_one).trans (by norm_num)
  have hu' : (1+d^2) * u = 1 := mul_inv_cancel₀ (by positivity)
  have pt (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (j : Fin 4)
      (he : ![(1 : ℝ), (x+d*y)/2, (y-d*x)/2] = diamond (1/2) j) :
      ∃ μ : Fin 4 → ℝ, (∀ k, 0 ≤ μ k) ∧ ∑ k, μ k = 1 ∧
        readout d *ᵥ μ = diamond (1/2) j := by
    obtain ⟨hn, hs, hw⟩ := holds_point d x y hx hy
    exact ⟨mix x y, hn, hs, hw.trans he⟩
  fin_cases i
  · apply pt u (d*u) hu hd'
    funext k
    fin_cases k <;> simp [diamond]
    linarith
  · apply pt (-u) (-(d*u)) (by simpa using hu) (by simpa using hd')
    funext k
    fin_cases k <;> simp [diamond]
    linarith
  · apply pt (-(d*u)) u (by simpa using hd') hu
    funext k
    fin_cases k <;> simp [diamond]
    linarith
  · apply pt (d*u) (-u) hd' (by simpa using hu)
    funext k
    fin_cases k <;> simp [diamond]
    linarith

/-- The two undamped image columns in the rotated square coordinates are the
positive pair `(cos 15°, sin 15°)` and its reversal. -/
private theorem square_parameters :
    ∃ p q d : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ |d| ≤ 1 ∧ (p+q)^2 = 3/2 ∧
      p+d*q = 1 ∧ q-d*p = d ∧
      q+d*p = (1-Real.sqrt 3*d)/2 ∧ p-d*q = (Real.sqrt 3+d)/2 := by
  let t := Real.sqrt 2
  let s := Real.sqrt 3
  have ht : t^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  let p := t * (s+1)/4
  let q := t * (s-1)/4
  let d := q/(1+p)
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by
    have hs₁ : 0 ≤ s-1 := by nlinarith
    unfold q
    positivity
  have hunit : p^2 + q^2 = 1 := by
    unfold p q
    linear_combination (s^2+1)/8 * ht + 1/4 * hs
  have hsum : (p+q)^2 = 3/2 := by
    unfold p q
    linear_combination s^2/4 * ht + 1/2 * hs
  have hpos : 0 < 1+p := by positivity
  have hd : |d| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ d from div_nonneg hq hpos.le)]
    apply (div_le_iff₀ hpos).mpr
    nlinarith [sq_nonneg p]
  have hdp : d*(1+p) = q := div_mul_cancel₀ _ hpos.ne'
  have hx : p+d*q = 1 := by
    apply mul_right_cancel₀ hpos.ne'
    linear_combination hunit + q * hdp
  have hy : q-d*p = d := by linarith
  have hq' : 2*q = p-s*q := by
    unfold p q
    linear_combination t/4 * hs
  have hp' : 2*p = q+s*p := by
    unfold p q
    linear_combination -t/4 * hs
  refine ⟨p, q, d, hp, hq, hd, hsum, hx, hy, ?_, ?_⟩
  · change q+d*p = (1-s*d)/2
    linear_combination (hq' + d*hp' + hx - s*hy)/2
  · change p-d*q = (s+d)/2
    linear_combination (hp' - d*hq' + s*hx + hy)/2

/-- A single bounded, globally intertwining four-state realization for the
half-contrast preparations, including zero damping and the cutoff itself. -/
theorem sixty_suffices (a : ℝ) (ha : 0 ≤ a) (h : 3*a^2 ≤ 2) :
    BoundedRealizesN 4 (gates a) (diamond (1/2)) := by
  obtain ⟨p, q, d, hp, hq, hd, hsum, hx, hy, hx', hy'⟩ := square_parameters
  have hs : a*p + a*q ≤ 1 := by
    have hsq : (a*p+a*q)^2 = a^2*(3/2) := by
      rw [← hsum]
      ring
    nlinarith [sq_nonneg (a*p+a*q-1)]
  refine ⟨readout d, ![table (a*p) (a*q), table (a*q) (a*p)], ?_, ?_, ?_,
    holds_diamond d hd⟩
  · intro j
    fin_cases j <;> simp [readout, hd]
  · intro c
    fin_cases c
    · exact table_stochastic _ _ (mul_nonneg ha hp) (mul_nonneg ha hq) hs
    · exact table_stochastic _ _ (mul_nonneg ha hq) (mul_nonneg ha hp) (by rwa [add_comm])
  · intro c
    fin_cases c
    · change readout d * table (a*p) (a*q) = gates a 0 * readout d
      rw [table_action _ _ _ a (a*d) (by linear_combination a*hx) (by linear_combination a*hy)]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gates, readout, Matrix.mul_apply, Fin.sum_univ_three]
    · change readout d * table (a*q) (a*p) = gates a 1 * readout d
      rw [table_action _ _ _ (a*((1-Real.sqrt 3*d)/2)) (a*((Real.sqrt 3+d)/2))
          (by linear_combination a*hx') (by linear_combination a*hy')]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gates, readout, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end

end ObeliskV6.Analysis.Memory.FourStateSquareSixty
