import ObeliskV6.Analysis.Games.ParityWyner

/-! # Guard entries for `ObeliskV6.Analysis.Games.ParityWyner`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.ParityWyner — `ObeliskV6/Analysis/Games/ParityWyner.lean` -/

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.fN : ℝ → ℝ :=
fun (a : ℝ) => Real.log 2 - ObeliskV6.Analysis.Games.ParityFit.binEnt ((1 + a) / 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.fN

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.binEnt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.binEnt_eq

/--
info: ObeliskV6.Analysis.Games.ParityWyner.binEnt_eq (p : ℝ) : ObeliskV6.Analysis.Games.ParityFit.binEnt p = Real.binEntropy p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.binEnt_eq

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.fN_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.fN_neg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.fN_neg (a : ℝ) :
  ObeliskV6.Analysis.Games.ParityWyner.fN (-a) = ObeliskV6.Analysis.Games.ParityWyner.fN a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.fN_neg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.fN_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.fN_abs

/--
info: ObeliskV6.Analysis.Games.ParityWyner.fN_abs (a : ℝ) :
  ObeliskV6.Analysis.Games.ParityWyner.fN |a| = ObeliskV6.Analysis.Games.ParityWyner.fN a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.fN_abs

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.fN_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.fN_nonneg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.fN_nonneg (a : ℝ) : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.fN a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.fN_nonneg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.fN_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.fN_zero

/--
info: ObeliskV6.Analysis.Games.ParityWyner.fN_zero : ObeliskV6.Analysis.Games.ParityWyner.fN 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.fN_zero

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.fN_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.fN_one

/--
info: ObeliskV6.Analysis.Games.ParityWyner.fN_one : ObeliskV6.Analysis.Games.ParityWyner.fN 1 = Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.fN_one

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.psi : ℝ → ℝ :=
fun (v : ℝ) => ObeliskV6.Analysis.Games.ParityWyner.fN (Real.exp v)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.psi

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_psi

/--
info: ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_psi {v : ℝ} (hv : v < 0) :
  HasDerivAt ObeliskV6.Analysis.Games.ParityWyner.psi
    (Real.exp v / 2 * (Real.log (1 + Real.exp v) - Real.log (1 - Real.exp v))) v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_psi

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.psi2 : ℝ → ℝ :=
fun (v : ℝ) =>
  Real.exp v / 2 * (Real.log (1 + Real.exp v) - Real.log (1 - Real.exp v)) +
    Real.exp v / 2 * (Real.exp v / (1 + Real.exp v) + Real.exp v / (1 - Real.exp v))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.psi2

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_psi'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_psi'

/--
info: ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_psi' {v : ℝ} (hv : v < 0) :
  HasDerivAt (fun (v : ℝ) => Real.exp v / 2 * (Real.log (1 + Real.exp v) - Real.log (1 - Real.exp v)))
    (ObeliskV6.Analysis.Games.ParityWyner.psi2 v) v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.hasDerivAt_psi'

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.psi2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.psi2_nonneg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.psi2_nonneg {v : ℝ} (hv : v < 0) : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.psi2 v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.psi2_nonneg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.continuous_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.continuous_psi

/--
info: ObeliskV6.Analysis.Games.ParityWyner.continuous_psi : Continuous ObeliskV6.Analysis.Games.ParityWyner.psi
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.continuous_psi

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.psi_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.psi_convex

/--
info: ObeliskV6.Analysis.Games.ParityWyner.psi_convex : ConvexOn ℝ (Set.Iic 0) ObeliskV6.Analysis.Games.ParityWyner.psi
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.psi_convex

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.g : ℕ → ℝ → ℝ :=
fun (n : ℕ) (z : ℝ) => (↑n : ℝ) * ObeliskV6.Analysis.Games.ParityWyner.fN (|z| ^ (1 / (↑n : ℝ)))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.g

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.g_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.g_nonneg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.g_nonneg (n : ℕ) (z : ℝ) : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.g n z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.g_nonneg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.g_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.g_abs

/--
info: ObeliskV6.Analysis.Games.ParityWyner.g_abs (n : ℕ) (z : ℝ) :
  ObeliskV6.Analysis.Games.ParityWyner.g n |z| = ObeliskV6.Analysis.Games.ParityWyner.g n z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.g_abs

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.g_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.g_zero

/--
info: ObeliskV6.Analysis.Games.ParityWyner.g_zero {n : ℕ} (hn : 0 < n) : ObeliskV6.Analysis.Games.ParityWyner.g n 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.g_zero

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.g_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.g_one

/--
info: ObeliskV6.Analysis.Games.ParityWyner.g_one (n : ℕ) : ObeliskV6.Analysis.Games.ParityWyner.g n 1 = (↑n : ℝ) * Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.g_one

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.sum_fN_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.sum_fN_ge

/--
info: ObeliskV6.Analysis.Games.ParityWyner.sum_fN_ge {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ (i : Fin n), |a i| ≤ 1) :
  ObeliskV6.Analysis.Games.ParityWyner.g n (∏ i : Fin n, a i) ≤
    ∑ i : Fin n, ObeliskV6.Analysis.Games.ParityWyner.fN (a i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.sum_fN_ge

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.prodLaw : {n : ℕ} → (Fin n → ℝ) → (Fin n → Bool) → ℝ :=
fun {n : ℕ} (a : Fin n → ℝ) (s : Fin n → Bool) =>
  ∏ i : Fin n, (1 + a i * ObeliskV6.Analysis.Games.ParityFit.sgn (s i)) / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.prodLaw

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.sum_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.sum_prod

/--
info: ObeliskV6.Analysis.Games.ParityWyner.sum_prod {n : ℕ} (h : Fin n → Bool → ℝ) :
  ∑ s : Fin n → Bool, ∏ i : Fin n, h i (s i) = ∏ i : Fin n, (h i false + h i true)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.sum_prod

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.sum_prodLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.sum_prodLaw

/--
info: ObeliskV6.Analysis.Games.ParityWyner.sum_prodLaw {n : ℕ} (a : Fin n → ℝ) :
  ∑ s : Fin n → Bool, ObeliskV6.Analysis.Games.ParityWyner.prodLaw a s = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.sum_prodLaw

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.moment_prodLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.moment_prodLaw

/--
info: ObeliskV6.Analysis.Games.ParityWyner.moment_prodLaw {n : ℕ} (a : Fin n → ℝ) :
  ∑ s : Fin n → Bool, ObeliskV6.Analysis.Games.ParityWyner.prodLaw a s * ObeliskV6.Analysis.Games.ParityFit.chi s =
    ∏ i : Fin n, a i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.moment_prodLaw

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.prodLaw_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.prodLaw_nonneg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.prodLaw_nonneg {n : ℕ} (a : Fin n → ℝ) (ha : ∀ (i : Fin n), |a i| ≤ 1)
  (s : Fin n → Bool) : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.prodLaw a s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.prodLaw_nonneg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.sum_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.sum_chi

/--
info: ObeliskV6.Analysis.Games.ParityWyner.sum_chi {n : ℕ} (hn : 0 < n) :
  ∑ s : Fin n → Bool, ObeliskV6.Analysis.Games.ParityFit.chi s = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.sum_chi

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.chi_sq'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.chi_sq'

/--
info: ObeliskV6.Analysis.Games.ParityWyner.chi_sq' {n : ℕ} (s : Fin n → Bool) :
  ObeliskV6.Analysis.Games.ParityFit.chi s * ObeliskV6.Analysis.Games.ParityFit.chi s = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.chi_sq'

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.moment_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.moment_parity

/--
info: ObeliskV6.Analysis.Games.ParityWyner.moment_parity {n : ℕ} (hn : 0 < n) (lam : ℝ) :
  ∑ s : Fin n → Bool, ObeliskV6.Analysis.Games.ParityFit.parity lam s * ObeliskV6.Analysis.Games.ParityFit.chi s = lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.moment_parity

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.negMulLog_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.negMulLog_prod

/--
info: ObeliskV6.Analysis.Games.ParityWyner.negMulLog_prod {n : ℕ} (x : Fin n → ℝ) :
  (∏ i : Fin n, x i).negMulLog = ∑ j : Fin n, (x j).negMulLog * ∏ i ∈ Finset.univ.erase j, x i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.negMulLog_prod

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.ent_prodLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.ent_prodLaw

/--
info: ObeliskV6.Analysis.Games.ParityWyner.ent_prodLaw {n : ℕ} (a : Fin n → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Games.ParityWyner.prodLaw a) =
    ∑ i : Fin n, ObeliskV6.Analysis.Games.ParityFit.binEnt ((1 + a i) / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.ent_prodLaw

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.binEnt_eq_fN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.binEnt_eq_fN

/--
info: ObeliskV6.Analysis.Games.ParityWyner.binEnt_eq_fN (a : ℝ) :
  ObeliskV6.Analysis.Games.ParityFit.binEnt ((1 + a) / 2) = Real.log 2 - ObeliskV6.Analysis.Games.ParityWyner.fN a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.binEnt_eq_fN

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.ent_parity'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.ent_parity'

/--
info: ObeliskV6.Analysis.Games.ParityWyner.ent_parity' {n : ℕ} (hn : 0 < n) (lam : ℝ) :
  ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Games.ParityFit.parity lam) =
    (↑n : ℝ) * Real.log 2 - ObeliskV6.Analysis.Games.ParityWyner.fN lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.ent_parity'

/--
info: structure ObeliskV6.Analysis.Games.ParityWyner.Decomp (n : ℕ) (lam : ℝ) : Type 1
number of parameters: 2
fields:
  ObeliskV6.Analysis.Games.ParityWyner.Decomp.W : Type
  ObeliskV6.Analysis.Games.ParityWyner.Decomp.fW : Fintype self.W
  ObeliskV6.Analysis.Games.ParityWyner.Decomp.q : self.W → ℝ
  ObeliskV6.Analysis.Games.ParityWyner.Decomp.a : self.W → Fin n → ℝ
  ObeliskV6.Analysis.Games.ParityWyner.Decomp.q_nonneg : ∀ (w : self.W), 0 ≤ self.q w
  ObeliskV6.Analysis.Games.ParityWyner.Decomp.q_sum : ∑ w : self.W, self.q w = 1
  ObeliskV6.Analysis.Games.ParityWyner.Decomp.a_le : ∀ (w : self.W) (i : Fin n), |self.a w i| ≤ 1
  ObeliskV6.Analysis.Games.ParityWyner.Decomp.mix : ∀ (s : Fin n → Bool),
      ∑ w : self.W, self.q w * ObeliskV6.Analysis.Games.ParityWyner.prodLaw (self.a w) s =
        ObeliskV6.Analysis.Games.ParityFit.parity lam s
constructor:
  ObeliskV6.Analysis.Games.ParityWyner.Decomp.mk {n : ℕ} {lam : ℝ} (W : Type) [fW : Fintype W] (q : W → ℝ)
    (a : W → Fin n → ℝ) (q_nonneg : ∀ (w : W), 0 ≤ q w) (q_sum : ∑ w : W, q w = 1)
    (a_le : ∀ (w : W) (i : Fin n), |a w i| ≤ 1)
    (mix :
      ∀ (s : Fin n → Bool),
        ∑ w : W, q w * ObeliskV6.Analysis.Games.ParityWyner.prodLaw (a w) s =
          ObeliskV6.Analysis.Games.ParityFit.parity lam s) :
    ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.Decomp

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.info : {n : ℕ} →
  {lam : ℝ} → ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam → ℝ :=
fun {n : ℕ} {lam : ℝ} (D : ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam) =>
  ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Games.ParityFit.parity lam) -
    ∑ w : D.W, D.q w * ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Games.ParityWyner.prodLaw (D.a w))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.info

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.wyner : ℕ → ℝ → ℝ :=
fun (n : ℕ) (lam : ℝ) =>
  ⨅ (D : ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam), ObeliskV6.Analysis.Games.ParityWyner.info D
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.wyner

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.info_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.info_eq

/--
info: ObeliskV6.Analysis.Games.ParityWyner.info_eq {n : ℕ} (hn : 0 < n) {lam : ℝ}
  (D : ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam) :
  ObeliskV6.Analysis.Games.ParityWyner.info D =
    ∑ w : D.W, D.q w * ∑ i : Fin n, ObeliskV6.Analysis.Games.ParityWyner.fN (D.a w i) -
      ObeliskV6.Analysis.Games.ParityWyner.fN lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.info_eq

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.moment

/--
info: ObeliskV6.Analysis.Games.ParityWyner.moment {n : ℕ} (hn : 0 < n) {lam : ℝ}
  (D : ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam) : ∑ w : D.W, D.q w * ∏ i : Fin n, D.a w i = lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.moment

/--
info: structure ObeliskV6.Analysis.Games.ParityWyner.Cand (lam : ℝ) : Type 1
number of parameters: 1
fields:
  ObeliskV6.Analysis.Games.ParityWyner.Cand.V : Type
  ObeliskV6.Analysis.Games.ParityWyner.Cand.fV : Fintype self.V
  ObeliskV6.Analysis.Games.ParityWyner.Cand.θ : self.V → ℝ
  ObeliskV6.Analysis.Games.ParityWyner.Cand.z : self.V → ℝ
  ObeliskV6.Analysis.Games.ParityWyner.Cand.θ_nonneg : ∀ (v : self.V), 0 ≤ self.θ v
  ObeliskV6.Analysis.Games.ParityWyner.Cand.θ_sum : ∑ v : self.V, self.θ v = 1
  ObeliskV6.Analysis.Games.ParityWyner.Cand.z_le : ∀ (v : self.V), |self.z v| ≤ 1
  ObeliskV6.Analysis.Games.ParityWyner.Cand.mean : ∑ v : self.V, self.θ v * self.z v = lam
constructor:
  ObeliskV6.Analysis.Games.ParityWyner.Cand.mk {lam : ℝ} (V : Type) [fV : Fintype V] (θ z : V → ℝ)
    (θ_nonneg : ∀ (v : V), 0 ≤ θ v) (θ_sum : ∑ v : V, θ v = 1) (z_le : ∀ (v : V), |z v| ≤ 1)
    (mean : ∑ v : V, θ v * z v = lam) : ObeliskV6.Analysis.Games.ParityWyner.Cand lam
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.Cand

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.value : ℕ → {lam : ℝ} → ObeliskV6.Analysis.Games.ParityWyner.Cand lam → ℝ :=
fun (n : ℕ) {lam : ℝ} (c : ObeliskV6.Analysis.Games.ParityWyner.Cand lam) =>
  ∑ v : c.V, c.θ v * ObeliskV6.Analysis.Games.ParityWyner.g n (c.z v)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.value

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.env : ℕ → ℝ → ℝ :=
fun (n : ℕ) (lam : ℝ) =>
  ⨅ (c : ObeliskV6.Analysis.Games.ParityWyner.Cand lam), ObeliskV6.Analysis.Games.ParityWyner.value n c
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.env

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.value_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.value_nonneg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.value_nonneg (n : ℕ) {lam : ℝ}
  (c : ObeliskV6.Analysis.Games.ParityWyner.Cand lam) : 0 ≤ ObeliskV6.Analysis.Games.ParityWyner.value n c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.value_nonneg

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.point : (lam : ℝ) →
  |lam| ≤ 1 → ObeliskV6.Analysis.Games.ParityWyner.Cand lam :=
fun (lam : ℝ) (h : |lam| ≤ 1) =>
  { V := Unit, fV := PUnit.fintype, θ := fun (x : Unit) => 1, z := fun (x : Unit) => lam, θ_nonneg := ⋯,
    θ_sum := ObeliskV6.Analysis.Games.ParityWyner.point._proof_1, z_le := ⋯, mean := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.point

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.candOf : {n : ℕ} →
  0 < n →
    {lam : ℝ} → ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam → ObeliskV6.Analysis.Games.ParityWyner.Cand lam :=
fun {n : ℕ} (hn : 0 < n) {lam : ℝ} (D : ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam) =>
  { V := D.W, fV := D.fW, θ := D.q, z := fun (w : D.W) => ∏ i : Fin n, D.a w i, θ_nonneg := ⋯, θ_sum := ⋯, z_le := ⋯,
    mean := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.candOf

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.value_le_info' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.value_le_info

/--
info: ObeliskV6.Analysis.Games.ParityWyner.value_le_info {n : ℕ} (hn : 0 < n) {lam : ℝ}
  (D : ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam) :
  ObeliskV6.Analysis.Games.ParityWyner.value n (ObeliskV6.Analysis.Games.ParityWyner.candOf hn D) -
      ObeliskV6.Analysis.Games.ParityWyner.fN lam ≤
    ObeliskV6.Analysis.Games.ParityWyner.info D
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.value_le_info

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.sgnR : ℝ → ℝ :=
fun (z : ℝ) => if 0 ≤ z then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.sgnR

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.sgnR_mul_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.sgnR_mul_abs

/--
info: ObeliskV6.Analysis.Games.ParityWyner.sgnR_mul_abs (z : ℝ) : ObeliskV6.Analysis.Games.ParityWyner.sgnR z * |z| = z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.sgnR_mul_abs

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.sgnR_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.sgnR_sq

/--
info: ObeliskV6.Analysis.Games.ParityWyner.sgnR_sq (z : ℝ) :
  ObeliskV6.Analysis.Games.ParityWyner.sgnR z = 1 ∨ ObeliskV6.Analysis.Games.ParityWyner.sgnR z = -1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.sgnR_sq

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.wt : (n : ℕ) → ℝ → (Fin n → Bool) → ℝ :=
fun (n : ℕ) (σ : ℝ) (R : Fin n → Bool) => (1 + σ * ObeliskV6.Analysis.Games.ParityFit.chi R) / 2 ^ n
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.wt

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.wt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.wt_nonneg

/--
info: ObeliskV6.Analysis.Games.ParityWyner.wt_nonneg {n : ℕ} (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (R : Fin n → Bool) :
  0 ≤ ObeliskV6.Analysis.Games.ParityWyner.wt n σ R
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.wt_nonneg

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.sum_wt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.sum_wt

/--
info: ObeliskV6.Analysis.Games.ParityWyner.sum_wt {n : ℕ} (hn : 0 < n) (σ : ℝ) :
  ∑ R : Fin n → Bool, ObeliskV6.Analysis.Games.ParityWyner.wt n σ R = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.sum_wt

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.point_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.point_mix

/--
info: ObeliskV6.Analysis.Games.ParityWyner.point_mix {n : ℕ} (σ r : ℝ) (s : Fin n → Bool) :
  ∑ R : Fin n → Bool,
      ObeliskV6.Analysis.Games.ParityWyner.wt n σ R *
        ObeliskV6.Analysis.Games.ParityWyner.prodLaw
          (fun (i : Fin n) => r * ObeliskV6.Analysis.Games.ParityFit.sgn (R i)) s =
    ObeliskV6.Analysis.Games.ParityFit.parity (σ * r ^ n) s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.point_mix

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.ent_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.ent_point

/--
info: ObeliskV6.Analysis.Games.ParityWyner.ent_point {n : ℕ} (r : ℝ) (R : Fin n → Bool) :
  ObeliskV6.Analysis.Information.Shannon.ent
      (ObeliskV6.Analysis.Games.ParityWyner.prodLaw fun (i : Fin n) =>
        r * ObeliskV6.Analysis.Games.ParityFit.sgn (R i)) =
    (↑n : ℝ) * ObeliskV6.Analysis.Games.ParityFit.binEnt ((1 + r) / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.ent_point

/--
info: def ObeliskV6.Analysis.Games.ParityWyner.realize : {n : ℕ} →
  0 < n →
    {lam : ℝ} → ObeliskV6.Analysis.Games.ParityWyner.Cand lam → ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam :=
fun {n : ℕ} (hn : 0 < n) {lam : ℝ} (c : ObeliskV6.Analysis.Games.ParityWyner.Cand lam) =>
  { W := c.V × (Fin n → Bool), fW := instFintypeProd c.V (Fin n → Bool),
    q := fun (w : c.V × (Fin n → Bool)) =>
      c.θ w.1 * ObeliskV6.Analysis.Games.ParityWyner.wt n (ObeliskV6.Analysis.Games.ParityWyner.sgnR (c.z w.1)) w.2,
    a := fun (w : c.V × (Fin n → Bool)) (i : Fin n) =>
      |c.z w.1| ^ (1 / (↑n : ℝ)) * ObeliskV6.Analysis.Games.ParityFit.sgn (w.2 i),
    q_nonneg := ⋯, q_sum := ⋯, a_le := ⋯, mix := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityWyner.realize

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.info_realize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.info_realize

/--
info: ObeliskV6.Analysis.Games.ParityWyner.info_realize {n : ℕ} (hn : 0 < n) {lam : ℝ}
  (c : ObeliskV6.Analysis.Games.ParityWyner.Cand lam) :
  ObeliskV6.Analysis.Games.ParityWyner.info (ObeliskV6.Analysis.Games.ParityWyner.realize hn c) =
    ObeliskV6.Analysis.Games.ParityWyner.value n c - ObeliskV6.Analysis.Games.ParityWyner.fN lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.info_realize

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.decomp_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.decomp_nonempty

/--
info: ObeliskV6.Analysis.Games.ParityWyner.decomp_nonempty {n : ℕ} (hn : 0 < n) {lam : ℝ} (h : |lam| ≤ 1) :
  Nonempty (ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.decomp_nonempty

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.info_bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.info_bdd

/--
info: ObeliskV6.Analysis.Games.ParityWyner.info_bdd {n : ℕ} (hn : 0 < n) (lam : ℝ) :
  BddBelow
    (Set.range fun (D : ObeliskV6.Analysis.Games.ParityWyner.Decomp n lam) =>
      ObeliskV6.Analysis.Games.ParityWyner.info D)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.info_bdd

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.value_bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.value_bdd

/--
info: ObeliskV6.Analysis.Games.ParityWyner.value_bdd (n : ℕ) (lam : ℝ) :
  BddBelow
    (Set.range fun (c : ObeliskV6.Analysis.Games.ParityWyner.Cand lam) =>
      ObeliskV6.Analysis.Games.ParityWyner.value n c)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.value_bdd

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.wyner_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.wyner_eq

/--
info: ObeliskV6.Analysis.Games.ParityWyner.wyner_eq {n : ℕ} (hn : 0 < n) {lam : ℝ} (h : |lam| ≤ 1) :
  ObeliskV6.Analysis.Games.ParityWyner.wyner n lam =
    ObeliskV6.Analysis.Games.ParityWyner.env n lam - ObeliskV6.Analysis.Games.ParityWyner.fN lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.wyner_eq

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.env_le_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.env_le_g

/--
info: ObeliskV6.Analysis.Games.ParityWyner.env_le_g (n : ℕ) {lam : ℝ} (h : |lam| ≤ 1) :
  ObeliskV6.Analysis.Games.ParityWyner.env n lam ≤ ObeliskV6.Analysis.Games.ParityWyner.g n lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.env_le_g

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.env_le_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.env_le_chord

/--
info: ObeliskV6.Analysis.Games.ParityWyner.env_le_chord {n : ℕ} (hn : 0 < n) {lam z₀ : ℝ} (hz0 : 0 < z₀) (hz1 : z₀ ≤ 1)
  (hl : |lam| ≤ z₀) :
  ObeliskV6.Analysis.Games.ParityWyner.env n lam ≤ |lam| / z₀ * ObeliskV6.Analysis.Games.ParityWyner.g n z₀
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.env_le_chord

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.env_ge_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.env_ge_affine

/--
info: ObeliskV6.Analysis.Games.ParityWyner.env_ge_affine {n : ℕ} {lam c s : ℝ} (hs : 0 ≤ s)
  (hmin : ∀ (z : ℝ), 0 ≤ z → z ≤ 1 → c + s * z ≤ ObeliskV6.Analysis.Games.ParityWyner.g n z) (h : |lam| ≤ 1) :
  c + s * |lam| ≤ ObeliskV6.Analysis.Games.ParityWyner.env n lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.env_ge_affine

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.wyner_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.wyner_one

/--
info: ObeliskV6.Analysis.Games.ParityWyner.wyner_one {n : ℕ} (hn : 0 < n) :
  ObeliskV6.Analysis.Games.ParityWyner.wyner n 1 = ((↑n : ℝ) - 1) * Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.wyner_one

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.wyner_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.wyner_line

/--
info: ObeliskV6.Analysis.Games.ParityWyner.wyner_line {n : ℕ} (hn : 0 < n) {κ z₀ lam : ℝ} (hκ : 0 ≤ κ)
  (hmin : ∀ (z : ℝ), 0 ≤ z → z ≤ 1 → κ * z ≤ ObeliskV6.Analysis.Games.ParityWyner.g n z) (hz0 : 0 < z₀) (hz1 : z₀ ≤ 1)
  (htouch : ObeliskV6.Analysis.Games.ParityWyner.g n z₀ = κ * z₀) (hl : |lam| ≤ z₀) :
  ObeliskV6.Analysis.Games.ParityWyner.wyner n lam = κ * |lam| - ObeliskV6.Analysis.Games.ParityWyner.fN lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.wyner_line

/--
info: 'ObeliskV6.Analysis.Games.ParityWyner.wyner_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityWyner.wyner_support

/--
info: ObeliskV6.Analysis.Games.ParityWyner.wyner_support {n : ℕ} (hn : 0 < n) {c s lam : ℝ} (hs : 0 ≤ s)
  (hmin : ∀ (z : ℝ), 0 ≤ z → z ≤ 1 → c + s * z ≤ ObeliskV6.Analysis.Games.ParityWyner.g n z) (h : |lam| ≤ 1)
  (htouch : c + s * |lam| = ObeliskV6.Analysis.Games.ParityWyner.g n lam) :
  ObeliskV6.Analysis.Games.ParityWyner.wyner n lam =
    ObeliskV6.Analysis.Games.ParityWyner.g n lam - ObeliskV6.Analysis.Games.ParityWyner.fN lam
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityWyner.wyner_support
