import ObeliskV6.Analysis.Information.OneBitClifford

/-! # Guard entries for `ObeliskV6.Analysis.Information.OneBitClifford`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.OneBitClifford — `ObeliskV6/Analysis/Information/OneBitClifford.lean` -/

/--
info: def ObeliskV6.Analysis.Information.OneBitClifford.luders.{u_1} : {d : Type u_1} →
  [Fintype d] → [DecidableEq d] → Matrix d d ℝ → Matrix d d ℝ → Matrix d d ℝ :=
fun {d : Type u_1} [Fintype d] [DecidableEq d] (Q ρ : Matrix d d ℝ) => Q * ρ * Q + (1 - Q) * ρ * (1 - Q)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.OneBitClifford.luders

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_sym

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_sym.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {A : Matrix d d ℝ} (hA : A.transpose = A) : (A * A).trace = ∑ i : d, ∑ j : d, A i j ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_sym

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_nonneg

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_nonneg.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {A : Matrix d d ℝ} (hA : A.transpose = A) : 0 ≤ (A * A).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_nonneg

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_eq_zero

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_eq_zero.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {A : Matrix d d ℝ} (hA : A.transpose = A) : (A * A).trace = 0 ↔ A = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.trace_sq_eq_zero

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.collision_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.collision_after

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.collision_after.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P Q : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q) :
  (ObeliskV6.Analysis.Information.OneBitClifford.luders Q P *
        ObeliskV6.Analysis.Information.OneBitClifford.luders Q P).trace =
    (P * Q * P * (P * Q * P)).trace + ((P - P * Q * P) * (P - P * Q * P)).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.collision_after

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.collision_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.collision_split

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.collision_split.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P X : Matrix d d ℝ} (hP : P * P = P) (hPX : P * X = X) (hXP : X * P = X) :
  (X * X).trace + ((P - X) * (P - X)).trace = 1 / 2 * P.trace + 2 * ((X - (1 / 2) • P) * (X - (1 / 2) • P)).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.collision_split

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.one_bit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.one_bit_iff

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.one_bit_iff.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P Q : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q) (hPs : P.transpose = P) (hQs : Q.transpose = Q) :
  1 / 2 * P.trace ≤
      (ObeliskV6.Analysis.Information.OneBitClifford.luders Q P *
          ObeliskV6.Analysis.Information.OneBitClifford.luders Q P).trace ∧
    ((ObeliskV6.Analysis.Information.OneBitClifford.luders Q P *
            ObeliskV6.Analysis.Information.OneBitClifford.luders Q P).trace =
        1 / 2 * P.trace ↔
      P * Q * P = (1 / 2) • P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.one_bit_iff

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.compress_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.compress_zero_iff

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.compress_zero_iff.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P Q : Matrix d d ℝ} (hP : P * P = P) : P * Q * P = (1 / 2) • P ↔ P * (2 • Q - 1) * P = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.compress_zero_iff

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.anticomm_of_sectors' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.anticomm_of_sectors

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.anticomm_of_sectors.{u_2} {R : Type u_2} [Ring R] {Pp Pm V : R}
  (hsum : Pp + Pm = 1) (hp : Pp * V * Pp = 0) (hm : Pm * V * Pm = 0) : (Pp - Pm) * V + V * (Pp - Pm) = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.anticomm_of_sectors

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.one_bit_forces_anticomm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.one_bit_forces_anticomm

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.one_bit_forces_anticomm.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {Q Pp Pm : Matrix d d ℝ} (hsum : Pp + Pm = 1) (hp : Pp * Pp = Pp) (hm : Pm * Pm = Pm) (hps : Pp.transpose = Pp)
  (hms : Pm.transpose = Pm) (hQ : Q * Q = Q) (hQs : Q.transpose = Q)
  (bp :
    (ObeliskV6.Analysis.Information.OneBitClifford.luders Q Pp *
          ObeliskV6.Analysis.Information.OneBitClifford.luders Q Pp).trace =
      1 / 2 * Pp.trace)
  (bm :
    (ObeliskV6.Analysis.Information.OneBitClifford.luders Q Pm *
          ObeliskV6.Analysis.Information.OneBitClifford.luders Q Pm).trace =
      1 / 2 * Pm.trace) :
  (Pp - Pm) * (2 • Q - 1) + (2 • Q - 1) * (Pp - Pm) = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.one_bit_forces_anticomm

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.compress_zero_of_anticomm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.compress_zero_of_anticomm

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.compress_zero_of_anticomm.{u_2} {R : Type u_2} [Ring R] {Pp Pm V : R}
  (hsum : Pp + Pm = 1) (hp : Pp * Pp = Pp) (hpm : Pp * Pm = 0) (hmp : Pm * Pp = 0)
  (h : (Pp - Pm) * V + V * (Pp - Pm) = 0) (two : ∀ (x : R), x + x = 0 → x = 0) : Pp * V * Pp = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.compress_zero_of_anticomm

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.one_bit_at_sharp_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.one_bit_at_sharp_threshold

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.one_bit_at_sharp_threshold.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] {P Q : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q) (hPs : P.transpose = P)
  (hQs : Q.transpose = Q) :
  (ObeliskV6.Analysis.Information.OneBitClifford.luders Q P *
          ObeliskV6.Analysis.Information.OneBitClifford.luders Q P).trace =
      (↑ObeliskV6.Bridges.Information.OneBit.sharp.C : ℝ) * P.trace ↔
    P * Q * P = (1 / 2) • P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.one_bit_at_sharp_threshold

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.corner_mul_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.corner_mul_comm

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.corner_mul_comm.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {Q x y : Matrix d d ℝ} (hQ : Q * Q = Q) (hx : Q * x * Q = x) (hy : Q * y * Q = y) (hyx : y * x = Q) : x * y = Q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.corner_mul_comm

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.one_bit_quadratic_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.one_bit_quadratic_cone

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.one_bit_quadratic_cone {d₀ : Type} [Fintype d₀] [DecidableEq d₀]
  {Pp Pm Q₀ : Matrix d₀ d₀ ℝ} (hsum : Pp + Pm = 1) (hp : Pp * Pp = Pp) (hm : Pm * Pm = Pm) (hps : Pp.transpose = Pp)
  (hms : Pm.transpose = Pm) (hQ : Q₀ * Q₀ = Q₀) (hQs : Q₀.transpose = Q₀)
  (bp :
    (ObeliskV6.Analysis.Information.OneBitClifford.luders Q₀ Pp *
          ObeliskV6.Analysis.Information.OneBitClifford.luders Q₀ Pp).trace =
      1 / 2 * Pp.trace)
  (bm :
    (ObeliskV6.Analysis.Information.OneBitClifford.luders Q₀ Pm *
          ObeliskV6.Analysis.Information.OneBitClifford.luders Q₀ Pm).trace =
      1 / 2 * Pm.trace)
  (x z : ℝ) : (x • (Pp - Pm) + z • (2 • Q₀ - 1)) * (x • (Pp - Pm) + z • (2 • Q₀ - 1)) = (x ^ 2 + z ^ 2) • 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.one_bit_quadratic_cone

/--
info: 'ObeliskV6.Analysis.Information.OneBitClifford.one_bit_seed_clifford' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitClifford.one_bit_seed_clifford

/--
info: ObeliskV6.Analysis.Information.OneBitClifford.one_bit_seed_clifford {d₀ : Type} [Fintype d₀] [DecidableEq d₀] (n : ℕ)
  (P : ℕ → Matrix d₀ d₀ ℝ) (hP : ∀ (i : ℕ), P i * P i = P i) (hPs : ∀ (i : ℕ), (P i).transpose = P i)
  (plus :
    ∀ (i j : ℕ),
      i < j →
        j < n →
          (ObeliskV6.Analysis.Information.OneBitClifford.luders (P j) (P i) *
                ObeliskV6.Analysis.Information.OneBitClifford.luders (P j) (P i)).trace =
            1 / 2 * (P i).trace)
  (seedMinus :
    (ObeliskV6.Analysis.Information.OneBitClifford.luders (P 1) (1 - P 0) *
          ObeliskV6.Analysis.Information.OneBitClifford.luders (P 1) (1 - P 0)).trace =
      1 / 2 * (1 - P 0).trace)
  (hn : 2 ≤ n) (i j : ℕ) : i < j → j < n → (2 • P i - 1) * (2 • P j - 1) + (2 • P j - 1) * (2 • P i - 1) = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitClifford.one_bit_seed_clifford
