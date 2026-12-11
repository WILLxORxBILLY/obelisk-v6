import ObeliskV6.Analysis.Information.CycleBit

/-! # Guard entries for `ObeliskV6.Analysis.Information.CycleBit`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.CycleBit — `ObeliskV6/Analysis/Information/CycleBit.lean` -/

/--
info: def ObeliskV6.Analysis.Information.CycleBit.ev.{u_1} : {d : Type u_1} → [Fintype d] → Matrix d d ℝ → Matrix d d ℝ → ℝ :=
fun {d : Type u_1} [Fintype d] (B X : Matrix d d ℝ) => (B * X * B.transpose).trace
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CycleBit.ev

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.ev_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.ev_add

/--
info: ObeliskV6.Analysis.Information.CycleBit.ev_add.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d] (B X Y : Matrix d d ℝ) :
  ObeliskV6.Analysis.Information.CycleBit.ev B (X + Y) =
    ObeliskV6.Analysis.Information.CycleBit.ev B X + ObeliskV6.Analysis.Information.CycleBit.ev B Y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.ev_add

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.ev_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.ev_sub

/--
info: ObeliskV6.Analysis.Information.CycleBit.ev_sub.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d] (B X Y : Matrix d d ℝ) :
  ObeliskV6.Analysis.Information.CycleBit.ev B (X - Y) =
    ObeliskV6.Analysis.Information.CycleBit.ev B X - ObeliskV6.Analysis.Information.CycleBit.ev B Y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.ev_sub

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.ev_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.ev_smul

/--
info: ObeliskV6.Analysis.Information.CycleBit.ev_smul.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d] (B X : Matrix d d ℝ)
  (c : ℝ) : ObeliskV6.Analysis.Information.CycleBit.ev B (c • X) = c * ObeliskV6.Analysis.Information.CycleBit.ev B X
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.ev_smul

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.ev_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.ev_mul_eq

/--
info: ObeliskV6.Analysis.Information.CycleBit.ev_mul_eq.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {B X Y : Matrix d d ℝ} (hY : Y.transpose = Y) :
  ObeliskV6.Analysis.Information.CycleBit.ev B (X * Y) = ∑ p : d × d, (B * X) p.1 p.2 * (B * Y) p.1 p.2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.ev_mul_eq

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.anticomm_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.anticomm_cs

/--
info: ObeliskV6.Analysis.Information.CycleBit.anticomm_cs.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {B X Y : Matrix d d ℝ} (hX : X.transpose = X) (hY : Y.transpose = Y) :
  ObeliskV6.Analysis.Information.CycleBit.ev B (X * Y + Y * X) ≤
    2 * √(ObeliskV6.Analysis.Information.CycleBit.ev B (X * X) * ObeliskV6.Analysis.Information.CycleBit.ev B (Y * Y))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.anticomm_cs

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.sqrt_pair_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.sqrt_pair_le

/--
info: ObeliskV6.Analysis.Information.CycleBit.sqrt_pair_le {r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ 1) :
  √(1 + r) + √(1 - r) ≤ 2 - r ^ 2 / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.sqrt_pair_le

/--
info: def ObeliskV6.Analysis.Information.CycleBit.A.{u_1} : {d : Type u_1} →
  [Fintype d] → (Fin 4 → Matrix d d ℝ) → Fin 4 → Fin 4 → Matrix d d ℝ :=
fun {d : Type u_1} [Fintype d] (U : Fin 4 → Matrix d d ℝ) (i j : Fin 4) => U i * U j + U j * U i
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CycleBit.A

/--
info: def ObeliskV6.Analysis.Information.CycleBit.score.{u_1} : {d : Type u_1} →
  [Fintype d] → Matrix d d ℝ → (Fin 4 → Matrix d d ℝ) → ℝ :=
fun {d : Type u_1} [Fintype d] (B : Matrix d d ℝ) (U : Fin 4 → Matrix d d ℝ) =>
  1 / 2 *
    ObeliskV6.Analysis.Information.CycleBit.ev B
      (ObeliskV6.Analysis.Information.CycleBit.A U 0 1 + ObeliskV6.Analysis.Information.CycleBit.A U 1 2 +
          ObeliskV6.Analysis.Information.CycleBit.A U 2 3 -
        ObeliskV6.Analysis.Information.CycleBit.A U 0 3)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CycleBit.score

/--
info: def ObeliskV6.Analysis.Information.CycleBit.corr.{u_1} : {d : Type u_1} →
  [Fintype d] → Matrix d d ℝ → (Fin 4 → Matrix d d ℝ) → Fin 4 → Fin 4 → ℝ :=
fun {d : Type u_1} [Fintype d] (B : Matrix d d ℝ) (U : Fin 4 → Matrix d d ℝ) (i j : Fin 4) =>
  1 / 2 * ObeliskV6.Analysis.Information.CycleBit.ev B (ObeliskV6.Analysis.Information.CycleBit.A U i j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.CycleBit.corr

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.ev_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.ev_one

/--
info: ObeliskV6.Analysis.Information.CycleBit.ev_one.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d] {B : Matrix d d ℝ}
  (htr : ObeliskV6.Analysis.Information.CycleBit.ev B 1 = 1) : ObeliskV6.Analysis.Information.CycleBit.ev B 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.ev_one

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.sum_sq

/--
info: ObeliskV6.Analysis.Information.CycleBit.sum_sq.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d] {B : Matrix d d ℝ}
  {U : Fin 4 → Matrix d d ℝ} (hU : ∀ (i : Fin 4), U i * U i = 1)
  (htr : ObeliskV6.Analysis.Information.CycleBit.ev B 1 = 1) (i j : Fin 4) (σ : ℝ) (hσ : σ * σ = 1) :
  ObeliskV6.Analysis.Information.CycleBit.ev B ((U i + σ • U j) * (U i + σ • U j)) =
    2 + 2 * σ * ObeliskV6.Analysis.Information.CycleBit.corr B U i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.sum_sq

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.score_le_02' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.score_le_02

/--
info: ObeliskV6.Analysis.Information.CycleBit.score_le_02.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d] {B : Matrix d d ℝ}
  {U : Fin 4 → Matrix d d ℝ} (hU : ∀ (i : Fin 4), U i * U i = 1) (hs : ∀ (i : Fin 4), (U i).transpose = U i)
  (htr : ObeliskV6.Analysis.Information.CycleBit.ev B 1 = 1) :
  ObeliskV6.Analysis.Information.CycleBit.score B U ≤
    √(2 + 2 * ObeliskV6.Analysis.Information.CycleBit.corr B U 0 2) +
      √(2 - 2 * ObeliskV6.Analysis.Information.CycleBit.corr B U 0 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.score_le_02

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.score_le_13' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.score_le_13

/--
info: ObeliskV6.Analysis.Information.CycleBit.score_le_13.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d] {B : Matrix d d ℝ}
  {U : Fin 4 → Matrix d d ℝ} (hU : ∀ (i : Fin 4), U i * U i = 1) (hs : ∀ (i : Fin 4), (U i).transpose = U i)
  (htr : ObeliskV6.Analysis.Information.CycleBit.ev B 1 = 1) :
  ObeliskV6.Analysis.Information.CycleBit.score B U ≤
    √(2 + 2 * ObeliskV6.Analysis.Information.CycleBit.corr B U 1 3) +
      √(2 - 2 * ObeliskV6.Analysis.Information.CycleBit.corr B U 1 3)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.score_le_13

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.sq_le_of_score' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.sq_le_of_score

/--
info: ObeliskV6.Analysis.Information.CycleBit.sq_le_of_score {S r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ 1)
  (hS : S ≤ √(2 + 2 * r) + √(2 - 2 * r)) : r ^ 2 ≤ 2 * √2 * (2 * √2 - S)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.sq_le_of_score

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.pair_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.pair_certified

/--
info: ObeliskV6.Analysis.Information.CycleBit.pair_certified.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {B : Matrix d d ℝ} {U : Fin 4 → Matrix d d ℝ} (hU : ∀ (i : Fin 4), U i * U i = 1)
  (hs : ∀ (i : Fin 4), (U i).transpose = U i) (htr : ObeliskV6.Analysis.Information.CycleBit.ev B 1 = 1)
  (h02 :
    -1 ≤ ObeliskV6.Analysis.Information.CycleBit.corr B U 0 2 ∧
      ObeliskV6.Analysis.Information.CycleBit.corr B U 0 2 ≤ 1)
  (h13 :
    -1 ≤ ObeliskV6.Analysis.Information.CycleBit.corr B U 1 3 ∧
      ObeliskV6.Analysis.Information.CycleBit.corr B U 1 3 ≤ 1) :
  ObeliskV6.Analysis.Information.CycleBit.corr B U 0 2 ^ 2 ≤
      2 * √2 * (2 * √2 - ObeliskV6.Analysis.Information.CycleBit.score B U) ∧
    ObeliskV6.Analysis.Information.CycleBit.corr B U 1 3 ^ 2 ≤
      2 * √2 * (2 * √2 - ObeliskV6.Analysis.Information.CycleBit.score B U)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.pair_certified

/--
info: 'ObeliskV6.Analysis.Information.CycleBit.bit_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.CycleBit.bit_certified

/--
info: ObeliskV6.Analysis.Information.CycleBit.bit_certified.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {B : Matrix d d ℝ} {U : Fin 4 → Matrix d d ℝ} (hU : ∀ (i : Fin 4), U i * U i = 1)
  (hs : ∀ (i : Fin 4), (U i).transpose = U i) (htr : ObeliskV6.Analysis.Information.CycleBit.ev B 1 = 1)
  (h02 : |ObeliskV6.Analysis.Information.CycleBit.corr B U 0 2| ≤ 1)
  (h13 : |ObeliskV6.Analysis.Information.CycleBit.corr B U 1 3| ≤ 1) :
  1 - Real.binEntropy ((1 + ObeliskV6.Analysis.Information.CycleBit.corr B U 0 2) / 2) / Real.log 2 ≤
      2 * √2 * (2 * √2 - ObeliskV6.Analysis.Information.CycleBit.score B U) ∧
    1 - Real.binEntropy ((1 + ObeliskV6.Analysis.Information.CycleBit.corr B U 1 3) / 2) / Real.log 2 ≤
      2 * √2 * (2 * √2 - ObeliskV6.Analysis.Information.CycleBit.score B U)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.CycleBit.bit_certified
