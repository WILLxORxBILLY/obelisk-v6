import ObeliskV6.Analysis.Games.IsingBoundary

/-! # Guard entries for `ObeliskV6.Analysis.Games.IsingBoundary`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.IsingBoundary — `ObeliskV6/Analysis/Games/IsingBoundary.lean` -/

/--
info: def ObeliskV6.Analysis.Games.IsingBoundary.E.{u_1, u_2} : {k : Type u_1} →
  {n : Type u_2} → [Fintype k] → [Fintype n] → Matrix k k ℝ → Matrix k n ℝ → (n → ℝ) → (k → ℝ) → (n → ℝ) → ℝ :=
fun {k : Type u_1} {n : Type u_2} [Fintype k] [Fintype n] (Ci : Matrix k k ℝ) (W : Matrix k n ℝ) (h : n → ℝ) (b : k → ℝ)
    (σ : n → ℝ) =>
  -(1 / 2) * b ⬝ᵥ Ci.mulVec b + b ⬝ᵥ W.mulVec σ + h ⬝ᵥ σ
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.IsingBoundary.E

/--
info: 'ObeliskV6.Analysis.Games.IsingBoundary.complete_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.IsingBoundary.complete_square

/--
info: ObeliskV6.Analysis.Games.IsingBoundary.complete_square.{u_1, u_2} {k : Type u_1} {n : Type u_2} [Fintype k] [Fintype n]
  [DecidableEq k] [DecidableEq n] (C Ci : Matrix k k ℝ) (hCi : Ci.transpose = Ci) (hinv : Ci * C = 1) (W : Matrix k n ℝ)
  (h : n → ℝ) (b : k → ℝ) (σ : n → ℝ) :
  ObeliskV6.Analysis.Games.IsingBoundary.E Ci W h (b + C.mulVec (W.mulVec σ)) σ =
    -(1 / 2) * b ⬝ᵥ Ci.mulVec b + 1 / 2 * σ ⬝ᵥ (W.transpose * C * W).mulVec σ + h ⬝ᵥ σ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.IsingBoundary.complete_square

/--
info: 'ObeliskV6.Analysis.Games.IsingBoundary.posDef_coercive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.IsingBoundary.posDef_coercive

/--
info: ObeliskV6.Analysis.Games.IsingBoundary.posDef_coercive.{u_1} {k : Type u_1} [Fintype k] [DecidableEq k]
  {Ci : Matrix k k ℝ} (hCi : Ci.PosDef) : ∃ (c : ℝ), 0 < c ∧ ∀ (b : k → ℝ), c * b ⬝ᵥ b ≤ b ⬝ᵥ Ci.mulVec b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.IsingBoundary.posDef_coercive

/--
info: 'ObeliskV6.Analysis.Games.IsingBoundary.integrable_gaussian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.IsingBoundary.integrable_gaussian

/--
info: ObeliskV6.Analysis.Games.IsingBoundary.integrable_gaussian.{u_1} {k : Type u_1} [Fintype k] [DecidableEq k]
  {Ci : Matrix k k ℝ} (hCi : Ci.PosDef) :
  MeasureTheory.Integrable (fun (b : k → ℝ) => Real.exp (-(1 / 2) * b ⬝ᵥ Ci.mulVec b)) MeasureTheory.volume
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.IsingBoundary.integrable_gaussian

/--
info: 'ObeliskV6.Analysis.Games.IsingBoundary.integral_gaussian_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.IsingBoundary.integral_gaussian_pos

/--
info: ObeliskV6.Analysis.Games.IsingBoundary.integral_gaussian_pos.{u_1} {k : Type u_1} [Fintype k] [DecidableEq k]
  {Ci : Matrix k k ℝ} (hCi : Ci.PosDef) : 0 < ∫ (b : k → ℝ), Real.exp (-(1 / 2) * b ⬝ᵥ Ci.mulVec b)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.IsingBoundary.integral_gaussian_pos

/--
info: 'ObeliskV6.Analysis.Games.IsingBoundary.integrate_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.IsingBoundary.integrate_out

/--
info: ObeliskV6.Analysis.Games.IsingBoundary.integrate_out.{u_1, u_2} {k : Type u_1} {n : Type u_2} [Fintype k] [Fintype n]
  [DecidableEq k] [DecidableEq n] (C Ci : Matrix k k ℝ) (hCi : Ci.PosDef) (hinv : Ci * C = 1) (W : Matrix k n ℝ)
  (h σ : n → ℝ) :
  MeasureTheory.Integrable (fun (b : k → ℝ) => Real.exp (ObeliskV6.Analysis.Games.IsingBoundary.E Ci W h b σ))
      MeasureTheory.volume ∧
    0 < ∫ (b : k → ℝ), Real.exp (-(1 / 2) * b ⬝ᵥ Ci.mulVec b) ∧
      ∫ (b : k → ℝ), Real.exp (ObeliskV6.Analysis.Games.IsingBoundary.E Ci W h b σ) =
        Real.exp (1 / 2 * σ ⬝ᵥ (W.transpose * C * W).mulVec σ + h ⬝ᵥ σ) *
          ∫ (b : k → ℝ), Real.exp (-(1 / 2) * b ⬝ᵥ Ci.mulVec b)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.IsingBoundary.integrate_out

/--
info: 'ObeliskV6.Analysis.Games.IsingBoundary.diag_invisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.IsingBoundary.diag_invisible

/--
info: ObeliskV6.Analysis.Games.IsingBoundary.diag_invisible.{u_2} {n : Type u_2} [Fintype n] [DecidableEq n] (d σ : n → ℝ)
  (hσ : ∀ (i : n), σ i = 1 ∨ σ i = -1) : σ ⬝ᵥ (Matrix.diagonal d).mulVec σ = ∑ i : n, d i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.IsingBoundary.diag_invisible

/--
info: 'ObeliskV6.Analysis.Games.IsingBoundary.quad_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.IsingBoundary.quad_bound

/--
info: ObeliskV6.Analysis.Games.IsingBoundary.quad_bound.{u_2} {n : Type u_2} [Fintype n] [DecidableEq n] (J : Matrix n n ℝ)
  (x : n → ℝ) : (-∑ i : n, ∑ j : n, |J i j|) * x ⬝ᵥ x ≤ x ⬝ᵥ J.mulVec x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.IsingBoundary.quad_bound

/--
info: 'ObeliskV6.Analysis.Games.IsingBoundary.shift_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.IsingBoundary.shift_posDef

/--
info: ObeliskV6.Analysis.Games.IsingBoundary.shift_posDef.{u_2} {n : Type u_2} [Fintype n] [DecidableEq n] (J : Matrix n n ℝ)
  (hJ : J.IsHermitian) : (J + (1 + ∑ i : n, ∑ j : n, |J i j|) • 1).PosDef
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.IsingBoundary.shift_posDef

/--
info: 'ObeliskV6.Analysis.Games.IsingBoundary.every_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.IsingBoundary.every_pairing

/--
info: ObeliskV6.Analysis.Games.IsingBoundary.every_pairing.{u_2} {n : Type u_2} [Fintype n] [DecidableEq n] (J : Matrix n n ℝ)
  (hJ : J.IsHermitian) :
  ∃ (Ci : Matrix n n ℝ),
    Ci.PosDef ∧
      ∃ (Z₀ : ℝ),
        0 < Z₀ ∧
          ∀ (h σ : n → ℝ),
            (∀ (i : n), σ i = 1 ∨ σ i = -1) →
              MeasureTheory.Integrable
                  (fun (b : n → ℝ) => Real.exp (ObeliskV6.Analysis.Games.IsingBoundary.E Ci 1 h b σ))
                  MeasureTheory.volume ∧
                ∫ (b : n → ℝ), Real.exp (ObeliskV6.Analysis.Games.IsingBoundary.E Ci 1 h b σ) =
                  Z₀ * Real.exp (1 / 2 * σ ⬝ᵥ J.mulVec σ + h ⬝ᵥ σ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.IsingBoundary.every_pairing
