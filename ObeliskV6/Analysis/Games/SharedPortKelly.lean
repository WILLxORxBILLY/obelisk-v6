import ObeliskV6.Analysis.Games.PortKelly

/-!
# Games — what a second agent's reading is worth, derived from sharing a port

Mathlib. Reading: each port carries a state (live or not), and an agent bets on the state of one of
its ports and may see another agent's readings.

**The model.** `n` ports carry independent states `x_v ∈ Bool`, port `v` live with law `μ v`
(`μ v false + μ v true = 1`); the law of the whole state is `π(x) = ∏_v μ_v(x_v)`. Agent `A` bets on
the state of its port `p`. Agent `B`, on ports `r ≠ t`, reads the states of its own two ports. The
joint law of `A`'s outcome and `B`'s reading is derived from `π` (`joint`):
`J(a, (b₁, b₂)) = Σ_x π(x) [x_p = a] [x_r = b₁] [x_t = b₂]`.

* `joint_shared`: if `B` holds `A`'s port (`r = p`, `t ≠ p`), `J(a, (b₁, b₂)) = [a = b₁] μ_p(a) μ_t(b₂)`.
* `joint_disjoint`: if `B` holds neither port `p` (`p ≠ r`, `p ≠ t`), `J = μ_p(a) μ_r(b₁) μ_t(b₂)`, a
  product.
* `rowTot_shared`: in both cases `A`'s outcome has law `μ_p`.
* `shared_gain` (**a shared port is worth the entropy of the port's law**): a bettor who sees `B`'s
  reading before betting grows faster, per round, by exactly `H(μ_p)`; one bit at the even law
  (`shared_gain_half`).
* `disjoint_gain`: if `B` holds no port of `A`'s bet, its reading is worth nothing.

So the value of the second agent's reading is decided by the incidence alone: the whole entropy of
the bet when the agents share the port bet on, nothing when they share none.
-/

namespace ObeliskV6.Analysis.Games.SharedPortKelly

open Finset Real ObeliskV6.Analysis.Information.Shannon ObeliskV6.Analysis.Games

noncomputable section

variable {n : ℕ}

/-- The law of the port states. -/
def pi (μ : Fin n → Bool → ℝ) (x : Fin n → Bool) : ℝ := ∏ v, μ v (x v)

/-- `1` if `b = a`, else `0`. -/
def ind (b a : Bool) : ℝ := if b = a then 1 else 0

/-- **The joint law** of `A`'s outcome (the state of `p`) and `B`'s reading (the states of `r`, `t`). -/
def joint (μ : Fin n → Bool → ℝ) (p r t : Fin n) (z : Bool × (Bool × Bool)) : ℝ :=
  ∑ x : Fin n → Bool, pi μ x * (ind (x p) z.1 * ind (x r) z.2.1 * ind (x t) z.2.2)

/-- The weight of one port's state in the indicator. -/
def w (p r t : Fin n) (a b1 b2 : Bool) (v : Fin n) (b : Bool) : ℝ :=
  (if v = p then ind b a else 1) * (if v = r then ind b b1 else 1) * (if v = t then ind b b2 else 1)

theorem ind_prod (p r t : Fin n) (a b1 b2 : Bool) (x : Fin n → Bool) :
    ind (x p) a * ind (x r) b1 * ind (x t) b2 = ∏ v, w p r t a b1 b2 v (x v) := by
  simp only [w, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

theorem joint_factor (μ : Fin n → Bool → ℝ) (p r t : Fin n) (a b1 b2 : Bool) :
    joint μ p r t (a, (b1, b2)) = ∏ v, ∑ b, μ v b * w p r t a b1 b2 v b := by
  rw [prod_univ_sum]
  unfold joint pi
  refine sum_congr rfl fun x _ => ?_
  rw [ind_prod, ← prod_mul_distrib]

theorem sum_bool (f : Bool → ℝ) : ∑ b, f b = f false + f true := by
  simp [add_comm]

variable (μ : Fin n → Bool → ℝ) (hμ : ∀ v, μ v false + μ v true = 1)
include hμ

/-- **`B` holds `A`'s port.** -/
theorem joint_shared (p t : Fin n) (htp : t ≠ p) (a b1 b2 : Bool) :
    joint μ p p t (a, (b1, b2)) = ind a b1 * μ p a * μ t b2 := by
  rw [joint_factor]
  have hF : ∀ v, ∑ b, μ v b * w p p t a b1 b2 v b =
      (if v = p then ind a b1 * μ p a else 1) * (if v = t then μ t b2 else 1) := by
    intro v
    rw [sum_bool]
    by_cases hvp : v = p
    · subst hvp
      simp only [w, ite_true, htp.symm, ite_false, mul_one]
      cases a <;> cases b1 <;> simp [ind]
    · by_cases hvt : v = t
      · subst hvt
        simp only [w, hvp, ite_false, ite_true, one_mul]
        cases b2 <;> simp [ind]
      · simp only [w, hvp, hvt, ite_false, mul_one]
        linarith [hμ v]
  simp only [hF, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

/-- **`B` holds neither port `p`.** -/
theorem joint_disjoint (p r t : Fin n) (hpr : p ≠ r) (hpt : p ≠ t) (hrt : r ≠ t) (a b1 b2 : Bool) :
    joint μ p r t (a, (b1, b2)) = μ p a * μ r b1 * μ t b2 := by
  rw [joint_factor]
  have hF : ∀ v, ∑ b, μ v b * w p r t a b1 b2 v b =
      (if v = p then μ p a else 1) * (if v = r then μ r b1 else 1) * (if v = t then μ t b2 else 1) := by
    intro v
    rw [sum_bool]
    by_cases hvp : v = p
    · subst hvp
      simp only [w, ite_true, hpr, hpt, ite_false, mul_one]
      cases a <;> simp [ind]
    · by_cases hvr : v = r
      · subst hvr
        simp only [w, hvp, ite_true, hrt, ite_false, mul_one, one_mul]
        cases b1 <;> simp [ind]
      · by_cases hvt : v = t
        · subst hvt
          simp only [w, hvp, hvr, ite_true, ite_false, one_mul]
          cases b2 <;> simp [ind]
        · simp only [w, hvp, hvr, hvt, ite_false, mul_one]
          linarith [hμ v]
  simp only [hF, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

/-- In the shared case `A`'s outcome has law `μ_p`. -/
theorem rowTot_shared (p t : Fin n) (htp : t ≠ p) (a : Bool) :
    rowTot (joint μ p p t) a = μ p a := by
  simp only [rowTot, Fintype.sum_prod_type, joint_shared μ hμ p t htp]
  rw [sum_bool, sum_bool, sum_bool]
  have := hμ t
  cases a <;> simp [ind] <;> linear_combination μ _ _ * this

/-- The column totals in the shared case. -/
theorem colTot_shared (p t : Fin n) (htp : t ≠ p) (b1 b2 : Bool) :
    colTot (joint μ p p t) (b1, b2) = μ p b1 * μ t b2 := by
  simp only [colTot, joint_shared μ hμ p t htp]
  rw [sum_bool]
  cases b1 <;> simp [ind]

/-- **A shared port is worth the entropy of the port's law.** -/
theorem shared_gain (p t : Fin n) (htp : t ≠ p) (hpos : ∀ v b, 0 < μ v b) (o : Bool → ℝ)
    (ho : ∀ i, 0 < o i) :
    informedGrowth (joint μ p p t) o - growth (rowTot (joint μ p p t)) o (rowTot (joint μ p p t)) =
      ent (μ p) := by
  have hrow : rowTot (joint μ p p t) = μ p := funext (rowTot_shared μ hμ p t htp)
  have hinf : informedGrowth (joint μ p p t) o = knownGrowth (μ p) o := by
    unfold informedGrowth knownGrowth
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, joint_shared μ hμ p t htp, colTot_shared μ hμ p t htp]
    rw [sum_bool, sum_bool, sum_bool, sum_bool, sum_bool, sum_bool, sum_bool]
    have h1 := hμ t
    have hp0 := hpos p false; have hp1 := hpos p true
    have ht0 := hpos t false; have ht1 := hpos t true
    simp only [ind, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, one_mul, zero_mul,
      zero_div, zero_mul, Real.log_zero, mul_zero, add_zero, zero_add]
    rw [div_self (by positivity), div_self (by positivity), div_self (by positivity),
      div_self (by positivity)]
    rw [sum_bool]
    simp only [one_mul]
    linear_combination (μ p false * Real.log (o false) + μ p true * Real.log (o true)) * h1
  rw [hinf, hrow]
  exact known_gain (μ p) o (hpos p) ho

/-- One bit at the even law. -/
theorem shared_gain_half (p t : Fin n) (htp : t ≠ p) (hpos : ∀ v b, 0 < μ v b)
    (hhalf : ∀ b, μ p b = 1 / 2) (o : Bool → ℝ) (ho : ∀ i, 0 < o i) :
    informedGrowth (joint μ p p t) o - growth (rowTot (joint μ p p t)) o (rowTot (joint μ p p t)) =
      Real.log 2 := by
  rw [shared_gain μ hμ p t htp hpos o ho]
  simp only [ent, sum_bool, hhalf, negMulLog, one_div, Real.log_inv]
  ring

/-- **No shared port: the reading is worth nothing.** -/
theorem disjoint_gain (p r t : Fin n) (hpr : p ≠ r) (hpt : p ≠ t) (hrt : r ≠ t)
    (hpos : ∀ v b, 0 < μ v b) (o : Bool → ℝ) (ho : ∀ i, 0 < o i) :
    informedGrowth (joint μ p r t) o - growth (rowTot (joint μ p r t)) o (rowTot (joint μ p r t)) =
      0 := by
  have hJ : ∀ z, joint μ p r t z = μ p z.1 * (μ r z.2.1 * μ t z.2.2) := by
    rintro ⟨a, b1, b2⟩; rw [joint_disjoint μ hμ p r t hpr hpt hrt]; ring
  have hP : ∀ z, 0 < joint μ p r t z := by
    intro z
    rw [hJ]
    exact mul_pos (hpos p z.1) (mul_pos (hpos r z.2.1) (hpos t z.2.2))
  refine independent_worth_zero _ o hP ho ?_ (μ p) (fun y => μ r y.1 * μ t y.2) hJ
  simp only [grand, Fintype.sum_prod_type, hJ]
  rw [sum_bool, sum_bool, sum_bool, sum_bool, sum_bool, sum_bool, sum_bool]
  have h1 := hμ p; have h2 := hμ r; have h3 := hμ t
  linear_combination (μ r false + μ r true) * (μ t false + μ t true) * h1 +
    (μ t false + μ t true) * h2 + h3

end

end ObeliskV6.Analysis.Games.SharedPortKelly
