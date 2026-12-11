import ObeliskV6.Analysis.Tunnelling

/-! # Guard entries for `ObeliskV6.Analysis.Tunnelling`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Tunnelling — `ObeliskV6/Analysis/Tunnelling.lean` -/

/--
info: def ObeliskV6.Analysis.Tunnelling.stepForm : ℝ → ℝ → ℝ → ℝ → ObeliskV6.Analysis.Information.HilbertDisk.F :=
fun (a b c d : ℝ) => { t := (c - b) / 2, x := (d - a) / 2, z := (c + b) / 2 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Tunnelling.stepForm

/--
info: 'ObeliskV6.Analysis.Tunnelling.stepForm_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.stepForm_val

/--
info: ObeliskV6.Analysis.Tunnelling.stepForm_val (a b c d u v : ℝ) :
  (ObeliskV6.Analysis.Tunnelling.stepForm a b c d).val u v = u * (c * u + d * v) - v * (a * u + b * v)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.stepForm_val

/--
info: 'ObeliskV6.Analysis.Tunnelling.stepForm_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.stepForm_invariant

/--
info: ObeliskV6.Analysis.Tunnelling.stepForm_invariant {a b c d : ℝ} (h : a * d - b * c = 1) (u v : ℝ) :
  (ObeliskV6.Analysis.Tunnelling.stepForm a b c d).val (a * u + b * v) (c * u + d * v) =
    (ObeliskV6.Analysis.Tunnelling.stepForm a b c d).val u v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.stepForm_invariant

/--
info: 'ObeliskV6.Analysis.Tunnelling.stepForm_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.stepForm_det

/--
info: ObeliskV6.Analysis.Tunnelling.stepForm_det {a b c d : ℝ} (h : a * d - b * c = 1) :
  (ObeliskV6.Analysis.Tunnelling.stepForm a b c d).det = 1 - ((a + d) / 2) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.stepForm_det

/--
info: def ObeliskV6.Analysis.Tunnelling.remainder : ℝ → ℝ → ℝ → ObeliskV6.Analysis.Information.HilbertDisk.F :=
fun (x z h : ℝ) => { t := (1 - h) / 2, x := x / 2, z := z / 2 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Tunnelling.remainder

/--
info: 'ObeliskV6.Analysis.Tunnelling.remainder_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.remainder_det

/--
info: ObeliskV6.Analysis.Tunnelling.remainder_det (x z h : ℝ) :
  (ObeliskV6.Analysis.Tunnelling.remainder x z h).det = ((1 - h) ^ 2 - (x ^ 2 + z ^ 2)) / 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.remainder_det

/--
info: 'ObeliskV6.Analysis.Tunnelling.barrierForm_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.barrierForm_remainder

/--
info: ObeliskV6.Analysis.Tunnelling.barrierForm_remainder {e h : ℝ} (hh : h < 1) :
  have Q := ObeliskV6.Analysis.Tunnelling.stepForm e (-1) 1 0;
  have P := ObeliskV6.Analysis.Tunnelling.remainder (-(1 - h) * e / 2) 0 h;
  Q.t = 2 / (1 - h) * P.t ∧ Q.x = 2 / (1 - h) * P.x ∧ Q.z = 2 / (1 - h) * P.z ∧ Q.det = (2 / (1 - h)) ^ 2 * P.det
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.barrierForm_remainder

/--
info: def ObeliskV6.Analysis.Tunnelling.cheb : ℝ → ℕ → ℝ :=
fun (x : ℝ) (x_1 : ℕ) => Nat.brecOn x_1 (ObeliskV6.Analysis.Tunnelling.cheb._f x)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Tunnelling.cheb

/--
info: 'ObeliskV6.Analysis.Tunnelling.cheb_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.cheb_succ_succ

/--
info: ObeliskV6.Analysis.Tunnelling.cheb_succ_succ (x : ℝ) (n : ℕ) :
  ObeliskV6.Analysis.Tunnelling.cheb x (n + 2) =
    2 * x * ObeliskV6.Analysis.Tunnelling.cheb x (n + 1) - ObeliskV6.Analysis.Tunnelling.cheb x n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.cheb_succ_succ

/--
info: 'ObeliskV6.Analysis.Tunnelling.cassini' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.cassini

/--
info: ObeliskV6.Analysis.Tunnelling.cassini (x : ℝ) (n : ℕ) :
  ObeliskV6.Analysis.Tunnelling.cheb x (n + 1) ^ 2 -
        2 * x * ObeliskV6.Analysis.Tunnelling.cheb x (n + 1) * ObeliskV6.Analysis.Tunnelling.cheb x n +
      ObeliskV6.Analysis.Tunnelling.cheb x n ^ 2 =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.cassini

/--
info: 'ObeliskV6.Analysis.Tunnelling.step_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.step_pow

/--
info: ObeliskV6.Analysis.Tunnelling.step_pow (e : ℝ) (n : ℕ) :
  !![e, -1; 1, 0] ^ (n + 1) =
    !![ObeliskV6.Analysis.Tunnelling.cheb (e / 2) (n + 2), -ObeliskV6.Analysis.Tunnelling.cheb (e / 2) (n + 1);
      ObeliskV6.Analysis.Tunnelling.cheb (e / 2) (n + 1), -ObeliskV6.Analysis.Tunnelling.cheb (e / 2) n]
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.step_pow

/--
info: 'ObeliskV6.Analysis.Tunnelling.cheb_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.cheb_pair

/--
info: ObeliskV6.Analysis.Tunnelling.cheb_pair {x : ℝ} {P : ℕ → ℝ → Prop} (h0 : P 0 (ObeliskV6.Analysis.Tunnelling.cheb x 0))
  (h1 : P 1 (ObeliskV6.Analysis.Tunnelling.cheb x 1))
  (hs :
    ∀ (n : ℕ),
      P n (ObeliskV6.Analysis.Tunnelling.cheb x n) →
        P (n + 1) (ObeliskV6.Analysis.Tunnelling.cheb x (n + 1)) →
          P (n + 2) (2 * x * ObeliskV6.Analysis.Tunnelling.cheb x (n + 1) - ObeliskV6.Analysis.Tunnelling.cheb x n))
  (n : ℕ) : P n (ObeliskV6.Analysis.Tunnelling.cheb x n)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.cheb_pair

/--
info: 'ObeliskV6.Analysis.Tunnelling.cheb_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.cheb_one

/--
info: ObeliskV6.Analysis.Tunnelling.cheb_one (n : ℕ) : ObeliskV6.Analysis.Tunnelling.cheb 1 n = (↑n : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.cheb_one

/--
info: 'ObeliskV6.Analysis.Tunnelling.cheb_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.cheb_neg

/--
info: ObeliskV6.Analysis.Tunnelling.cheb_neg (x : ℝ) (n : ℕ) :
  ObeliskV6.Analysis.Tunnelling.cheb (-x) n = (-1) ^ (n + 1) * ObeliskV6.Analysis.Tunnelling.cheb x n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.cheb_neg

/--
info: 'ObeliskV6.Analysis.Tunnelling.cheb_cosh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.cheb_cosh

/--
info: ObeliskV6.Analysis.Tunnelling.cheb_cosh (κ : ℝ) (n : ℕ) :
  ObeliskV6.Analysis.Tunnelling.cheb (Real.cosh κ) n * Real.sinh κ = Real.sinh ((↑n : ℝ) * κ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.cheb_cosh

/--
info: 'ObeliskV6.Analysis.Tunnelling.cheb_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.cheb_cos

/--
info: ObeliskV6.Analysis.Tunnelling.cheb_cos (θ : ℝ) (n : ℕ) :
  ObeliskV6.Analysis.Tunnelling.cheb (Real.cos θ) n * Real.sin θ = Real.sin ((↑n : ℝ) * θ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.cheb_cos

/--
info: 'ObeliskV6.Analysis.Tunnelling.matching' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.matching

/--
info: ObeliskV6.Analysis.Tunnelling.matching {c s p11 p12 p21 p22 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {r τ : ℂ}
  (e1 :
    (↑p11 : ℂ) * ((↑c : ℂ) + (↑s : ℂ) * Complex.I + r * ((↑c : ℂ) - (↑s : ℂ) * Complex.I)) + (↑p12 : ℂ) * (1 + r) =
      τ * ((↑c : ℂ) + (↑s : ℂ) * Complex.I))
  (e2 :
    (↑p21 : ℂ) * ((↑c : ℂ) + (↑s : ℂ) * Complex.I + r * ((↑c : ℂ) - (↑s : ℂ) * Complex.I)) + (↑p22 : ℂ) * (1 + r) = τ) :
  τ *
      ((↑s : ℂ) * ((↑p11 : ℂ) + (↑p22 : ℂ)) +
        Complex.I * ((↑c : ℂ) * ((↑p11 : ℂ) - (↑p22 : ℂ)) + (↑p12 : ℂ) - (↑p21 : ℂ))) =
    2 * (↑s : ℂ) * ((↑p11 : ℂ) * (↑p22 : ℂ) - (↑p12 : ℂ) * (↑p21 : ℂ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.matching

/--
info: def ObeliskV6.Analysis.Tunnelling.trans : ℝ → ℝ → ℝ → ℝ :=
fun (s V u : ℝ) => 4 * s ^ 2 / (4 * s ^ 2 + V ^ 2 * u ^ 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Tunnelling.trans

/--
info: 'ObeliskV6.Analysis.Tunnelling.transmission' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.transmission

/--
info: ObeliskV6.Analysis.Tunnelling.transmission {c s V : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (n : ℕ) {r τ : ℂ}
  (e1 :
    (↑(ObeliskV6.Analysis.Tunnelling.cheb ((2 * c - V) / 2) (n + 2)) : ℂ) *
          ((↑c : ℂ) + (↑s : ℂ) * Complex.I + r * ((↑c : ℂ) - (↑s : ℂ) * Complex.I)) +
        (↑(-ObeliskV6.Analysis.Tunnelling.cheb ((2 * c - V) / 2) (n + 1)) : ℂ) * (1 + r) =
      τ * ((↑c : ℂ) + (↑s : ℂ) * Complex.I))
  (e2 :
    (↑(ObeliskV6.Analysis.Tunnelling.cheb ((2 * c - V) / 2) (n + 1)) : ℂ) *
          ((↑c : ℂ) + (↑s : ℂ) * Complex.I + r * ((↑c : ℂ) - (↑s : ℂ) * Complex.I)) +
        (↑(-ObeliskV6.Analysis.Tunnelling.cheb ((2 * c - V) / 2) n) : ℂ) * (1 + r) =
      τ) :
  (Complex.normSq : ℂ → ℝ) τ =
    ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb ((2 * c - V) / 2) (n + 1))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.transmission

/--
info: 'ObeliskV6.Analysis.Tunnelling.trans_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.trans_pos

/--
info: ObeliskV6.Analysis.Tunnelling.trans_pos {s V u : ℝ} (hs : s ≠ 0) : 0 < ObeliskV6.Analysis.Tunnelling.trans s V u
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.trans_pos

/--
info: 'ObeliskV6.Analysis.Tunnelling.trans_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.trans_le_one

/--
info: ObeliskV6.Analysis.Tunnelling.trans_le_one {s V u : ℝ} (hs : s ≠ 0) : ObeliskV6.Analysis.Tunnelling.trans s V u ≤ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.trans_le_one

/--
info: 'ObeliskV6.Analysis.Tunnelling.refl_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.refl_ratio

/--
info: ObeliskV6.Analysis.Tunnelling.refl_ratio {s V u : ℝ} (hs : s ≠ 0) :
  (1 - ObeliskV6.Analysis.Tunnelling.trans s V u) / ObeliskV6.Analysis.Tunnelling.trans s V u =
    V ^ 2 * u ^ 2 / (4 * s ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.refl_ratio

/--
info: 'ObeliskV6.Analysis.Tunnelling.no_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.no_barrier

/--
info: ObeliskV6.Analysis.Tunnelling.no_barrier {s : ℝ} (hs : s ≠ 0) (u : ℝ) : ObeliskV6.Analysis.Tunnelling.trans s 0 u = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.no_barrier

/--
info: 'ObeliskV6.Analysis.Tunnelling.gap_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.gap_law

/--
info: ObeliskV6.Analysis.Tunnelling.gap_law {s V κ x : ℝ} (hs : s ≠ 0) (hκ : κ ≠ 0) (hx : x = Real.cosh κ ∨ x = -Real.cosh κ)
  (N : ℕ) :
  (1 - ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb x N)) /
      ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb x N) =
    V ^ 2 * Real.sinh ((↑N : ℝ) * κ) ^ 2 / (4 * s ^ 2 * Real.sinh κ ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.gap_law

/--
info: 'ObeliskV6.Analysis.Tunnelling.edge_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.edge_law

/--
info: ObeliskV6.Analysis.Tunnelling.edge_law {s V x : ℝ} (hs : s ≠ 0) (hx : x = 1 ∨ x = -1) (N : ℕ) :
  (1 - ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb x N)) /
      ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb x N) =
    V ^ 2 * (↑N : ℝ) ^ 2 / (4 * s ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.edge_law

/--
info: 'ObeliskV6.Analysis.Tunnelling.interior_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.interior_bounded

/--
info: ObeliskV6.Analysis.Tunnelling.interior_bounded {s V θ : ℝ} (hs : s ≠ 0) (hθ : Real.sin θ ≠ 0) (N : ℕ) :
  (1 - ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb (Real.cos θ) N)) /
        ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb (Real.cos θ) N) =
      V ^ 2 * Real.sin ((↑N : ℝ) * θ) ^ 2 / (4 * s ^ 2 * Real.sin θ ^ 2) ∧
    (1 - ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb (Real.cos θ) N)) /
        ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb (Real.cos θ) N) ≤
      V ^ 2 / (4 * s ^ 2 * Real.sin θ ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.interior_bounded

/--
info: 'ObeliskV6.Analysis.Tunnelling.rapidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.rapidity

/--
info: ObeliskV6.Analysis.Tunnelling.rapidity {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) :
  have η := ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds √(1 - T);
  T * Real.cosh (η / 2) ^ 2 = 1 ∧ 1 - T = T * Real.sinh (η / 2) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.rapidity

/--
info: 'ObeliskV6.Analysis.Tunnelling.rapidity_is_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.rapidity_is_distance

/--
info: ObeliskV6.Analysis.Tunnelling.rapidity_is_distance {T : ℝ} (hT0 : 0 < T) :
  ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds √(1 - T) =
    ObeliskV6.Analysis.Information.HilbertDisk.hilbert (ObeliskV6.Analysis.Information.HilbertDisk.state (√(1 - T)) 0)
      ObeliskV6.Analysis.Information.HilbertDisk.omega
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.rapidity_is_distance

/--
info: 'ObeliskV6.Analysis.Tunnelling.fermi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.fermi

/--
info: ObeliskV6.Analysis.Tunnelling.fermi {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) :
  have η := ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds √(1 - T);
  T = 4 * (Real.exp η / (Real.exp η + 1)) * (1 - Real.exp η / (Real.exp η + 1))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.fermi

/--
info: 'ObeliskV6.Analysis.Tunnelling.neg_log_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.neg_log_bounds

/--
info: ObeliskV6.Analysis.Tunnelling.neg_log_bounds {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
  have η := ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds √(1 - T);
  -Real.log T = 2 * Real.log (Real.cosh (η / 2)) ∧ η - 2 * Real.log 2 < -Real.log T ∧ -Real.log T < η
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.neg_log_bounds

/--
info: 'ObeliskV6.Analysis.Tunnelling.gap_rapidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.gap_rapidity

/--
info: ObeliskV6.Analysis.Tunnelling.gap_rapidity {s V κ x : ℝ} (hs : s ≠ 0) (hκ : κ ≠ 0)
  (hx : x = Real.cosh κ ∨ x = -Real.cosh κ) (N : ℕ) :
  have T := ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb x N);
  have η := ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds √(1 - T);
  Real.sinh (η / 2) ^ 2 * (4 * s ^ 2 * Real.sinh κ ^ 2) = V ^ 2 * Real.sinh ((↑N : ℝ) * κ) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.gap_rapidity

/--
info: 'ObeliskV6.Analysis.Tunnelling.gap_decay_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.gap_decay_bounds

/--
info: ObeliskV6.Analysis.Tunnelling.gap_decay_bounds {s V κ x : ℝ} (hs : s ≠ 0) (hV : V ≠ 0) (hκ : 0 < κ)
  (hx : x = Real.cosh κ ∨ x = -Real.cosh κ) {N : ℕ} (hN : 1 ≤ N) :
  have A2 := V ^ 2 / (4 * s ^ 2 * Real.sinh κ ^ 2);
  2 * (↑N : ℝ) * κ + Real.log (A2 * (1 - Real.exp (-2 * κ)) ^ 2 / 4) ≤
      -Real.log (ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb x N)) ∧
    -Real.log (ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb x N)) ≤
      2 * (↑N : ℝ) * κ + Real.log (1 + A2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.gap_decay_bounds

/--
info: 'ObeliskV6.Analysis.Tunnelling.gap_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.gap_rate

/--
info: ObeliskV6.Analysis.Tunnelling.gap_rate {s V κ x : ℝ} (hs : s ≠ 0) (hV : V ≠ 0) (hκ : 0 < κ)
  (hx : x = Real.cosh κ ∨ x = -Real.cosh κ) :
  Filter.Tendsto
    (fun (N : ℕ) =>
      -Real.log (ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb x N)) / (↑N : ℝ))
    Filter.atTop (nhds (2 * κ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.gap_rate

/--
info: 'ObeliskV6.Analysis.Tunnelling.coherent_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.coherent_angle

/--
info: ObeliskV6.Analysis.Tunnelling.coherent_angle {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) :
  have η := ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds √(1 - T);
  Real.cos (Real.arcsin (Real.tanh (η / 2))) ^ 2 = T
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.coherent_angle

/--
info: 'ObeliskV6.Analysis.Tunnelling.trans_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.trans_lt_one

/--
info: ObeliskV6.Analysis.Tunnelling.trans_lt_one {s V κ x : ℝ} (hs : s ≠ 0) (hV : V ≠ 0) (hκ : 0 < κ)
  (hx : x = Real.cosh κ ∨ x = -Real.cosh κ) {N : ℕ} (hN : 1 ≤ N) :
  ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb x N) < 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.trans_lt_one

/--
info: 'ObeliskV6.Analysis.Tunnelling.gap_distance_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Tunnelling.gap_distance_rate

/--
info: ObeliskV6.Analysis.Tunnelling.gap_distance_rate {s V κ x : ℝ} (hs : s ≠ 0) (hV : V ≠ 0) (hκ : 0 < κ)
  (hx : x = Real.cosh κ ∨ x = -Real.cosh κ) :
  Filter.Tendsto
    (fun (N : ℕ) =>
      ObeliskV6.Analysis.Information.CrossRatioInfo.logOdds
          √(1 - ObeliskV6.Analysis.Tunnelling.trans s V (ObeliskV6.Analysis.Tunnelling.cheb x N)) /
        (↑N : ℝ))
    Filter.atTop (nhds (2 * κ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Tunnelling.gap_distance_rate
