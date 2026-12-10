import ObeliskV6.Analysis.Information.RenyiFactor

/-! # Guard entries for `ObeliskV6.Analysis.Information.RenyiFactor`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.RenyiFactor — `ObeliskV6/Analysis/Information/RenyiFactor.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.RenyiFactor.corner_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.RenyiFactor.corner_pow

/--
info: ObeliskV6.Analysis.Information.RenyiFactor.corner_pow.{u_1} {R : Type u_1} [Ring R] [Algebra ℝ R] {P Q ρ : R}
  (hQ : Q * Q = Q) (hc : P * Q * P = (1 / 2) • P) (hρP : ρ * P = ρ) (hPρ : P * ρ = ρ) (k : ℕ) :
  (Q * ρ * Q) ^ (k + 1) = (1 / 2) ^ k • (Q * ρ ^ (k + 1) * Q)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.RenyiFactor.corner_pow

/--
info: 'ObeliskV6.Analysis.Information.RenyiFactor.compl_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.RenyiFactor.compl_half

/--
info: ObeliskV6.Analysis.Information.RenyiFactor.compl_half.{u_1} {R : Type u_1} [Ring R] [Algebra ℝ R] {P Q : R}
  (hP : P * P = P) (hc : P * Q * P = (1 / 2) • P) : P * (1 - Q) * P = (1 / 2) • P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.RenyiFactor.compl_half

/--
info: 'ObeliskV6.Analysis.Information.RenyiFactor.orth_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.RenyiFactor.orth_pow

/--
info: ObeliskV6.Analysis.Information.RenyiFactor.orth_pow.{u_1} {R : Type u_1} [Ring R] [Algebra ℝ R] {A B : R}
  (hAB : A * B = 0) (hBA : B * A = 0) (n : ℕ) : (A + B) ^ (n + 1) = A ^ (n + 1) + B ^ (n + 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.RenyiFactor.orth_pow

/--
info: def ObeliskV6.Analysis.Information.RenyiFactor.luders.{u_1} : {d : Type u_1} →
  [Fintype d] → [DecidableEq d] → Matrix d d ℝ → Matrix d d ℝ → Matrix d d ℝ :=
fun {d : Type u_1} [Fintype d] [DecidableEq d] (Q ρ : Matrix d d ℝ) => Q * ρ * Q + (1 - Q) * ρ * (1 - Q)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.RenyiFactor.luders

/--
info: 'ObeliskV6.Analysis.Information.RenyiFactor.trace_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.RenyiFactor.trace_pow

/--
info: ObeliskV6.Analysis.Information.RenyiFactor.trace_pow.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P Q ρ : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q) (hc : P * Q * P = (1 / 2) • P) (hρP : ρ * P = ρ)
  (hPρ : P * ρ = ρ) (k : ℕ) :
  (ObeliskV6.Analysis.Information.RenyiFactor.luders Q ρ ^ (k + 1)).trace = (1 / 2) ^ k * (ρ ^ (k + 1)).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.RenyiFactor.trace_pow

/--
info: def ObeliskV6.Analysis.Information.RenyiFactor.renyi.{u_1} : {d : Type u_1} →
  [Fintype d] → [DecidableEq d] → ℕ → Matrix d d ℝ → ℝ :=
fun {d : Type u_1} [Fintype d] [DecidableEq d] (α : ℕ) (σ : Matrix d d ℝ) => Real.log (σ ^ α).trace / (1 - (↑α : ℝ))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.RenyiFactor.renyi

/--
info: 'ObeliskV6.Analysis.Information.RenyiFactor.renyi_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.RenyiFactor.renyi_gain

/--
info: ObeliskV6.Analysis.Information.RenyiFactor.renyi_gain.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P Q ρ : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q) (hc : P * Q * P = (1 / 2) • P) (hρP : ρ * P = ρ)
  (hPρ : P * ρ = ρ) (k : ℕ) (hk : 1 ≤ k) (hpos : 0 < (ρ ^ (k + 1)).trace) :
  ObeliskV6.Analysis.Information.RenyiFactor.renyi (k + 1) (ObeliskV6.Analysis.Information.RenyiFactor.luders Q ρ) =
    Real.log 2 + ObeliskV6.Analysis.Information.RenyiFactor.renyi (k + 1) ρ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.RenyiFactor.renyi_gain

/--
info: 'ObeliskV6.Analysis.Information.RenyiFactor.tsallis_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.RenyiFactor.tsallis_affine

/--
info: ObeliskV6.Analysis.Information.RenyiFactor.tsallis_affine.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P Q ρ : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q) (hc : P * Q * P = (1 / 2) • P) (hρP : ρ * P = ρ)
  (hPρ : P * ρ = ρ) (k : ℕ) :
  1 - (ObeliskV6.Analysis.Information.RenyiFactor.luders Q ρ ^ (k + 1)).trace =
    1 - (1 / 2) ^ k * (1 - (1 - (ρ ^ (k + 1)).trace))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.RenyiFactor.tsallis_affine
