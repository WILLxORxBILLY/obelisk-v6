import ObeliskV6.Analysis.Information.BlochBall

/-! # Guard entries for `ObeliskV6.Analysis.Information.BlochBall`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.BlochBall — `ObeliskV6/Analysis/Information/BlochBall.lean` -/

/--
info: structure ObeliskV6.Analysis.Information.BlochBall.H4 : Type
number of parameters: 0
fields:
  ObeliskV6.Analysis.Information.BlochBall.H4.t : ℝ
  ObeliskV6.Analysis.Information.BlochBall.H4.x : ℝ
  ObeliskV6.Analysis.Information.BlochBall.H4.y : ℝ
  ObeliskV6.Analysis.Information.BlochBall.H4.z : ℝ
constructor:
  ObeliskV6.Analysis.Information.BlochBall.H4.mk (t x y z : ℝ) : ObeliskV6.Analysis.Information.BlochBall.H4
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BlochBall.H4

/--
info: def ObeliskV6.Analysis.Information.BlochBall.det4 : ObeliskV6.Analysis.Information.BlochBall.H4 → ℝ :=
fun (Q : ObeliskV6.Analysis.Information.BlochBall.H4) => Q.t ^ 2 - Q.x ^ 2 - Q.y ^ 2 - Q.z ^ 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BlochBall.det4

/--
info: def ObeliskV6.Analysis.Information.BlochBall.lor4 : ObeliskV6.Analysis.Information.BlochBall.H4 →
  ObeliskV6.Analysis.Information.BlochBall.H4 → ℝ :=
fun (A B : ObeliskV6.Analysis.Information.BlochBall.H4) => A.t * B.t - A.x * B.x - A.y * B.y - A.z * B.z
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BlochBall.lor4

/--
info: def ObeliskV6.Analysis.Information.BlochBall.hilb : ℝ → ℝ → ℝ → ℝ :=
fun (L dA dB : ℝ) => Real.log ((L + √(L ^ 2 - dA * dB)) / (L - √(L ^ 2 - dA * dB)))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BlochBall.hilb

/--
info: 'ObeliskV6.Analysis.Information.BlochBall.hilbert_eq_hilb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BlochBall.hilbert_eq_hilb

/--
info: ObeliskV6.Analysis.Information.BlochBall.hilbert_eq_hilb (A B : ObeliskV6.Analysis.Information.HilbertDisk.F)
  (hB : B.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.hilbert A B =
    ObeliskV6.Analysis.Information.BlochBall.hilb (ObeliskV6.Analysis.Information.HilbertDisk.lor A B) A.det B.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BlochBall.hilbert_eq_hilb

/--
info: def ObeliskV6.Analysis.Information.BlochBall.hilbert4 : ObeliskV6.Analysis.Information.BlochBall.H4 →
  ObeliskV6.Analysis.Information.BlochBall.H4 → ℝ :=
fun (A B : ObeliskV6.Analysis.Information.BlochBall.H4) =>
  ObeliskV6.Analysis.Information.BlochBall.hilb (ObeliskV6.Analysis.Information.BlochBall.lor4 A B)
    (ObeliskV6.Analysis.Information.BlochBall.det4 A) (ObeliskV6.Analysis.Information.BlochBall.det4 B)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BlochBall.hilbert4

/--
info: def ObeliskV6.Analysis.Information.BlochBall.state4 : ℝ → ℝ → ℝ → ObeliskV6.Analysis.Information.BlochBall.H4 :=
fun (x y z : ℝ) => { t := 1 / 2, x := x / 2, y := y / 2, z := z / 2 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BlochBall.state4

/--
info: def ObeliskV6.Analysis.Information.BlochBall.omega4 : ObeliskV6.Analysis.Information.BlochBall.H4 :=
{ t := 1 / 2, x := 0, y := 0, z := 0 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BlochBall.omega4

/--
info: 'ObeliskV6.Analysis.Information.BlochBall.det4_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BlochBall.det4_state

/--
info: ObeliskV6.Analysis.Information.BlochBall.det4_state (x y z r : ℝ) (hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
  ObeliskV6.Analysis.Information.BlochBall.det4 (ObeliskV6.Analysis.Information.BlochBall.state4 x y z) =
    (1 - r ^ 2) / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BlochBall.det4_state

/--
info: 'ObeliskV6.Analysis.Information.BlochBall.lor4_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BlochBall.lor4_omega

/--
info: ObeliskV6.Analysis.Information.BlochBall.lor4_omega (x y z : ℝ) :
  ObeliskV6.Analysis.Information.BlochBall.lor4 (ObeliskV6.Analysis.Information.BlochBall.state4 x y z)
      ObeliskV6.Analysis.Information.BlochBall.omega4 =
    1 / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BlochBall.lor4_omega

/--
info: 'ObeliskV6.Analysis.Information.BlochBall.factor_through_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BlochBall.factor_through_r

/--
info: ObeliskV6.Analysis.Information.BlochBall.factor_through_r (x y z r : ℝ) (hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
  ObeliskV6.Analysis.Information.BlochBall.det4 (ObeliskV6.Analysis.Information.BlochBall.state4 x y z) =
      (ObeliskV6.Analysis.Information.HilbertDisk.state r 0).det ∧
    ObeliskV6.Analysis.Information.BlochBall.lor4 (ObeliskV6.Analysis.Information.BlochBall.state4 x y z)
          ObeliskV6.Analysis.Information.BlochBall.omega4 =
        ObeliskV6.Analysis.Information.HilbertDisk.lor (ObeliskV6.Analysis.Information.HilbertDisk.state r 0)
          ObeliskV6.Analysis.Information.HilbertDisk.omega ∧
      ObeliskV6.Analysis.Information.BlochBall.det4 ObeliskV6.Analysis.Information.BlochBall.omega4 =
        ObeliskV6.Analysis.Information.HilbertDisk.omega.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BlochBall.factor_through_r

/--
info: 'ObeliskV6.Analysis.Information.BlochBall.hilbert4_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BlochBall.hilbert4_omega

/--
info: ObeliskV6.Analysis.Information.BlochBall.hilbert4_omega {x y z r : ℝ} (hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) (h0 : 0 ≤ r)
  (h1 : r < 1) :
  ObeliskV6.Analysis.Information.BlochBall.hilbert4 (ObeliskV6.Analysis.Information.BlochBall.state4 x y z)
      ObeliskV6.Analysis.Information.BlochBall.omega4 =
    Real.log ((2 - (1 - r)) / (1 - r))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BlochBall.hilbert4_omega

/--
info: 'ObeliskV6.Analysis.Information.BlochBall.hilb_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BlochBall.hilb_ratio

/--
info: ObeliskV6.Analysis.Information.BlochBall.hilb_ratio {L dA dB : ℝ} (hA : 0 < dA) (hB : 0 < dB) (hL : 0 < L)
  (hd : dA * dB ≤ L ^ 2) :
  Real.exp (ObeliskV6.Analysis.Information.BlochBall.hilb L dA dB) +
        Real.exp (-ObeliskV6.Analysis.Information.BlochBall.hilb L dA dB) +
      2 =
    4 * L ^ 2 / (dA * dB)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BlochBall.hilb_ratio

/--
info: 'ObeliskV6.Analysis.Information.BlochBall.ratio_states' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BlochBall.ratio_states

/--
info: ObeliskV6.Analysis.Information.BlochBall.ratio_states (v v' : ObeliskV6.Analysis.Information.BlochBall.H4)
  (hv : v.t = 1 / 2) (hv' : v'.t = 1 / 2) (r r' : ℝ) (hr : r ^ 2 = (2 * v.x) ^ 2 + (2 * v.y) ^ 2 + (2 * v.z) ^ 2)
  (hr' : r' ^ 2 = (2 * v'.x) ^ 2 + (2 * v'.y) ^ 2 + (2 * v'.z) ^ 2) (h1 : r ^ 2 < 1) (h1' : r' ^ 2 < 1)
  (hL : 0 < ObeliskV6.Analysis.Information.BlochBall.lor4 v v')
  (hd :
    ObeliskV6.Analysis.Information.BlochBall.det4 v * ObeliskV6.Analysis.Information.BlochBall.det4 v' ≤
      ObeliskV6.Analysis.Information.BlochBall.lor4 v v' ^ 2) :
  Real.exp (ObeliskV6.Analysis.Information.BlochBall.hilbert4 v v') +
        Real.exp (-ObeliskV6.Analysis.Information.BlochBall.hilbert4 v v') +
      2 =
    4 * (1 - 4 * (v.x * v'.x + v.y * v'.y + v.z * v'.z)) ^ 2 / ((1 - r ^ 2) * (1 - r' ^ 2))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BlochBall.ratio_states

/--
info: def ObeliskV6.Analysis.Information.BlochBall.readEnt : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ :=
fun (v n : ℝ × ℝ × ℝ) => ObeliskV6.Analysis.Information.FormEntropy.shannon (v.1 * n.1 + v.2.1 * n.2.1 + v.2.2 * n.2.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.BlochBall.readEnt

/--
info: 'ObeliskV6.Analysis.Information.BlochBall.shannon_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BlochBall.shannon_neg

/--
info: ObeliskV6.Analysis.Information.BlochBall.shannon_neg (m : ℝ) :
  ObeliskV6.Analysis.Information.FormEntropy.shannon (-m) = ObeliskV6.Analysis.Information.FormEntropy.shannon m
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BlochBall.shannon_neg

/--
info: 'ObeliskV6.Analysis.Information.BlochBall.dot_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BlochBall.dot_sq_le

/--
info: ObeliskV6.Analysis.Information.BlochBall.dot_sq_le (v n : ℝ × ℝ × ℝ) (r : ℝ)
  (hr : r ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1) :
  (v.1 * n.1 + v.2.1 * n.2.1 + v.2.2 * n.2.2) ^ 2 ≤ r ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BlochBall.dot_sq_le

/--
info: 'ObeliskV6.Analysis.Information.BlochBall.readEnt_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BlochBall.readEnt_ge

/--
info: ObeliskV6.Analysis.Information.BlochBall.readEnt_ge (v n : ℝ × ℝ × ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
  (hr : r ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1) :
  ObeliskV6.Analysis.Information.FormEntropy.shannon r ≤ ObeliskV6.Analysis.Information.BlochBall.readEnt v n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BlochBall.readEnt_ge

/--
info: 'ObeliskV6.Analysis.Information.BlochBall.readEnt_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.BlochBall.readEnt_eq_iff

/--
info: ObeliskV6.Analysis.Information.BlochBall.readEnt_eq_iff (v n : ℝ × ℝ × ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
  (hr : r ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1) :
  ObeliskV6.Analysis.Information.BlochBall.readEnt v n = ObeliskV6.Analysis.Information.FormEntropy.shannon r ↔
    (v.1 * n.1 + v.2.1 * n.2.1 + v.2.2 * n.2.2) ^ 2 = r ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.BlochBall.readEnt_eq_iff
