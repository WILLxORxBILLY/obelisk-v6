import ObeliskV6.Analysis.Information.FaithfulOneBit

/-! # Guard entries for `ObeliskV6.Analysis.Information.FaithfulOneBit`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.FaithfulOneBit — `ObeliskV6/Analysis/Information/FaithfulOneBit.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.FaithfulOneBit.collision_split_V' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FaithfulOneBit.collision_split_V

/--
info: ObeliskV6.Analysis.Information.FaithfulOneBit.collision_split_V.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {Q ρ : Matrix d d ℝ} (hQ : Q * Q = Q) :
  (ObeliskV6.Analysis.Information.OneBitClifford.luders Q ρ *
        ObeliskV6.Analysis.Information.OneBitClifford.luders Q ρ).trace =
    1 / 2 * (ρ * ρ).trace + 1 / 2 * ((2 • Q - 1) * ρ * (2 • Q - 1) * ρ).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FaithfulOneBit.collision_split_V

/--
info: 'ObeliskV6.Analysis.Information.FaithfulOneBit.gram_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FaithfulOneBit.gram_term

/--
info: ObeliskV6.Analysis.Information.FaithfulOneBit.gram_term.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (B V : Matrix d d ℝ) :
  (V * (B.transpose * B) * V * (B.transpose * B)).trace = (B * V * B.transpose * (B * V * B.transpose)).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FaithfulOneBit.gram_term

/--
info: 'ObeliskV6.Analysis.Information.FaithfulOneBit.collision_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FaithfulOneBit.collision_ge

/--
info: ObeliskV6.Analysis.Information.FaithfulOneBit.collision_ge.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {Q B : Matrix d d ℝ} (hQ : Q * Q = Q) (hQs : Q.transpose = Q) :
  1 / 2 * (B.transpose * B * (B.transpose * B)).trace ≤
    (ObeliskV6.Analysis.Information.OneBitClifford.luders Q (B.transpose * B) *
        ObeliskV6.Analysis.Information.OneBitClifford.luders Q (B.transpose * B)).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FaithfulOneBit.collision_ge

/--
info: 'ObeliskV6.Analysis.Information.FaithfulOneBit.one_bit_faithful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.FaithfulOneBit.one_bit_faithful

/--
info: ObeliskV6.Analysis.Information.FaithfulOneBit.one_bit_faithful.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P Q B C : Matrix d d ℝ} (hQ : Q * Q = Q) (hQs : Q.transpose = Q) (hBP : B * P = B) (hfaith : P = B.transpose * C)
  (hPs : P.transpose = P) :
  (ObeliskV6.Analysis.Information.OneBitClifford.luders Q (B.transpose * B) *
          ObeliskV6.Analysis.Information.OneBitClifford.luders Q (B.transpose * B)).trace =
      1 / 2 * (B.transpose * B * (B.transpose * B)).trace ↔
    P * (2 • Q - 1) * P = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.FaithfulOneBit.one_bit_faithful
