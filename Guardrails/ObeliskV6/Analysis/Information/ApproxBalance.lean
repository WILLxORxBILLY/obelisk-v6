import ObeliskV6.Analysis.Information.ApproxBalance

/-! # Guard entries for `ObeliskV6.Analysis.Information.ApproxBalance`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.ApproxBalance — `ObeliskV6/Analysis/Information/ApproxBalance.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.ApproxBalance.deficit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ApproxBalance.deficit_eq

/--
info: ObeliskV6.Analysis.Information.ApproxBalance.deficit_eq.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P Q : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q) :
  (ObeliskV6.Analysis.Information.OneBitClifford.luders Q P *
          ObeliskV6.Analysis.Information.OneBitClifford.luders Q P).trace -
      1 / 2 * P.trace =
    2 * ((P * Q * P - (1 / 2) • P) * (P * Q * P - (1 / 2) • P)).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ApproxBalance.deficit_eq

/--
info: 'ObeliskV6.Analysis.Information.ApproxBalance.compression_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ApproxBalance.compression_eq

/--
info: ObeliskV6.Analysis.Information.ApproxBalance.compression_eq.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P Q : Matrix d d ℝ} (hP : P * P = P) : P * (2 • Q - 1) * P = 2 • (P * Q * P - (1 / 2) • P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ApproxBalance.compression_eq

/--
info: 'ObeliskV6.Analysis.Information.ApproxBalance.frob_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ApproxBalance.frob_cs

/--
info: ObeliskV6.Analysis.Information.ApproxBalance.frob_cs.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P Y : Matrix d d ℝ} (hPs : P.transpose = P) (hYs : Y.transpose = Y) :
  (P * Y).trace ^ 2 ≤ (P * P).trace * (Y * Y).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ApproxBalance.frob_cs

/--
info: 'ObeliskV6.Analysis.Information.ApproxBalance.dev_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ApproxBalance.dev_sq_le

/--
info: ObeliskV6.Analysis.Information.ApproxBalance.dev_sq_le.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {P Q : Matrix d d ℝ} (hP : P * P = P) (hQ : Q * Q = Q) (hPs : P.transpose = P) (hQs : Q.transpose = Q) :
  ((P * Q).trace - 1 / 2 * P.trace) ^ 2 ≤
    P.trace *
      (1 / 2 *
        ((ObeliskV6.Analysis.Information.OneBitClifford.luders Q P *
              ObeliskV6.Analysis.Information.OneBitClifford.luders Q P).trace -
          1 / 2 * P.trace))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ApproxBalance.dev_sq_le

/--
info: 'ObeliskV6.Analysis.Information.ApproxBalance.balance_dev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ApproxBalance.balance_dev

/--
info: ObeliskV6.Analysis.Information.ApproxBalance.balance_dev.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {Pp Pm Q : Matrix d d ℝ} (hsum : Pp + Pm = 1) :
  Q.trace - 1 / 2 * Matrix.trace 1 = (Pp * Q).trace - 1 / 2 * Pp.trace + ((Pm * Q).trace - 1 / 2 * Pm.trace)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ApproxBalance.balance_dev

/--
info: 'ObeliskV6.Analysis.Information.ApproxBalance.exact_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ApproxBalance.exact_balance

/--
info: ObeliskV6.Analysis.Information.ApproxBalance.exact_balance.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  {Pp Pm Q : Matrix d d ℝ} (hsum : Pp + Pm = 1) (hp : Pp * Pp = Pp) (hm : Pm * Pm = Pm) (hps : Pp.transpose = Pp)
  (hms : Pm.transpose = Pm) (hQ : Q * Q = Q) (hQs : Q.transpose = Q) {s : ℕ} (hs : Q.trace = (↑s : ℝ))
  (small :
    √(Pp.trace *
            (1 / 2 *
              ((ObeliskV6.Analysis.Information.OneBitClifford.luders Q Pp *
                    ObeliskV6.Analysis.Information.OneBitClifford.luders Q Pp).trace -
                1 / 2 * Pp.trace))) +
        √(Pm.trace *
            (1 / 2 *
              ((ObeliskV6.Analysis.Information.OneBitClifford.luders Q Pm *
                    ObeliskV6.Analysis.Information.OneBitClifford.luders Q Pm).trace -
                1 / 2 * Pm.trace))) <
      1 / 2) :
  2 * s = Fintype.card d
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ApproxBalance.exact_balance
