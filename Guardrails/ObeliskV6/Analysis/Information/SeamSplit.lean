import ObeliskV6.Analysis.Information.SeamSplit

/-! # Guard entries for `ObeliskV6.Analysis.Information.SeamSplit`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.SeamSplit — `ObeliskV6/Analysis/Information/SeamSplit.lean` -/

/--
info: def ObeliskV6.Analysis.Information.SeamSplit.klBin : ℝ → ℝ → ℝ :=
fun (b f : ℝ) => b * Real.log (b / f) + (1 - b) * Real.log ((1 - b) / (1 - f))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SeamSplit.klBin

/--
info: def ObeliskV6.Analysis.Information.SeamSplit.logit : ℝ → ℝ :=
fun (f : ℝ) => Real.log f - Real.log (1 - f)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SeamSplit.logit

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.binEntropy_eq'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.binEntropy_eq'

/--
info: ObeliskV6.Analysis.Information.SeamSplit.binEntropy_eq' (p : ℝ) :
  Real.binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.binEntropy_eq'

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.pos_comb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.pos_comb

/--
info: ObeliskV6.Analysis.Information.SeamSplit.pos_comb {T u v : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hu : 0 < u) (hv : 0 < v) :
  0 < T * u + (1 - T) * v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.pos_comb

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.convex_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.convex_mem

/--
info: ObeliskV6.Analysis.Information.SeamSplit.convex_mem {T x y : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hx : 0 < x) (hx1 : x < 1)
  (hy : 0 < y) (hy1 : y < 1) : 0 < T * x + (1 - T) * y ∧ T * x + (1 - T) * y < 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.convex_mem

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.seam_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.seam_split

/--
info: ObeliskV6.Analysis.Information.SeamSplit.seam_split {T fL fR : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hL : 0 < fL)
  (hL1 : fL < 1) (hR : 0 < fR) (hR1 : fR < 1) :
  T * (fL - fR) *
      (ObeliskV6.Analysis.Information.SeamSplit.logit fL - ObeliskV6.Analysis.Information.SeamSplit.logit fR) =
    Real.binEntropy (T * fL + (1 - T) * fR) + Real.binEntropy ((1 - T) * fL + T * fR) - Real.binEntropy fL -
          Real.binEntropy fR +
        ObeliskV6.Analysis.Information.SeamSplit.klBin ((1 - T) * fL + T * fR) fL +
      ObeliskV6.Analysis.Information.SeamSplit.klBin (T * fL + (1 - T) * fR) fR
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.seam_split

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.seam_split_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.seam_split_nonneg

/--
info: ObeliskV6.Analysis.Information.SeamSplit.seam_split_nonneg {T fL fR : ℝ} (hT0 : 0 ≤ T) (hL : 0 < fL) (hL1 : fL < 1)
  (hR : 0 < fR) (hR1 : fR < 1) :
  0 ≤
    T * (fL - fR) *
      (ObeliskV6.Analysis.Information.SeamSplit.logit fL - ObeliskV6.Analysis.Information.SeamSplit.logit fR)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.seam_split_nonneg

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.seam_split_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.seam_split_equal

/--
info: ObeliskV6.Analysis.Information.SeamSplit.seam_split_equal (T f : ℝ) :
  T * (f - f) * (ObeliskV6.Analysis.Information.SeamSplit.logit f - ObeliskV6.Analysis.Information.SeamSplit.logit f) =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.seam_split_equal

/--
info: def ObeliskV6.Analysis.Information.SeamSplit.margProd.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype I] → [Fintype J] → (I × J → ℝ) → I × J → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J] (P : I × J → ℝ) (z : I × J) =>
  ObeliskV6.Analysis.Information.Shannon.rowTot P z.1 * ObeliskV6.Analysis.Information.Shannon.colTot P z.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.SeamSplit.margProd

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.productPart_of_grand_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.productPart_of_grand_one

/--
info: ObeliskV6.Analysis.Information.SeamSplit.productPart_of_grand_one.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (h : ObeliskV6.Analysis.Information.Shannon.grand P = 1) :
  ObeliskV6.Analysis.Information.Shannon.productPart P = ObeliskV6.Analysis.Information.SeamSplit.margProd P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.productPart_of_grand_one

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.sum_separable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.sum_separable

/--
info: ObeliskV6.Analysis.Information.SeamSplit.sum_separable.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  (f : I × J → ℝ) (g : I → ℝ) (h : J → ℝ) :
  ∑ z : I × J, f z * (g z.1 + h z.2) =
    ∑ i : I, ObeliskV6.Analysis.Information.Shannon.rowTot f i * g i +
      ∑ j : J, ObeliskV6.Analysis.Information.Shannon.colTot f j * h j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.sum_separable

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.rowTot_margProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.rowTot_margProd

/--
info: ObeliskV6.Analysis.Information.SeamSplit.rowTot_margProd.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (h : ObeliskV6.Analysis.Information.Shannon.grand P = 1) (i : I) :
  ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Information.SeamSplit.margProd P) i =
    ObeliskV6.Analysis.Information.Shannon.rowTot P i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.rowTot_margProd

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.colTot_margProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.colTot_margProd

/--
info: ObeliskV6.Analysis.Information.SeamSplit.colTot_margProd.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (h : ObeliskV6.Analysis.Information.Shannon.grand P = 1) (j : J) :
  ObeliskV6.Analysis.Information.Shannon.colTot (ObeliskV6.Analysis.Information.SeamSplit.margProd P) j =
    ObeliskV6.Analysis.Information.Shannon.colTot P j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.colTot_margProd

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.relEnt_pos_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.relEnt_pos_eq

/--
info: ObeliskV6.Analysis.Information.SeamSplit.relEnt_pos_eq.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  {p q : I × J → ℝ} (hp : ∀ (z : I × J), 0 < p z) (hq : ∀ (z : I × J), 0 < q z) :
  ObeliskV6.Analysis.Information.Shannon.relEnt p q =
    ∑ z : I × J, p z * Real.log (p z) - ∑ z : I × J, p z * Real.log (q z)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.relEnt_pos_eq

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.margProd_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.margProd_pos

/--
info: ObeliskV6.Analysis.Information.SeamSplit.margProd_pos.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 < P z) (z : I × J) : 0 < ObeliskV6.Analysis.Information.SeamSplit.margProd P z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.margProd_pos

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.sum_log_margProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.sum_log_margProd

/--
info: ObeliskV6.Analysis.Information.SeamSplit.sum_log_margProd.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 < P z) (h1 : ObeliskV6.Analysis.Information.Shannon.grand P = 1) :
  ∑ z : I × J, P z * Real.log (ObeliskV6.Analysis.Information.SeamSplit.margProd P z) =
    ∑ z : I × J,
      ObeliskV6.Analysis.Information.SeamSplit.margProd P z *
        Real.log (ObeliskV6.Analysis.Information.SeamSplit.margProd P z)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.sum_log_margProd

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.static_seam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.static_seam

/--
info: ObeliskV6.Analysis.Information.SeamSplit.static_seam.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  {P Λ : I × J → ℝ} (hP : ∀ (z : I × J), 0 < P z) (h1 : ObeliskV6.Analysis.Information.Shannon.grand P = 1)
  (hΛ : ∀ (z : I × J), 0 < Λ z) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo P =
    ObeliskV6.Analysis.Information.Shannon.relEnt P Λ -
        ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Information.SeamSplit.margProd P) Λ +
      ∑ z : I × J, (P z - ObeliskV6.Analysis.Information.SeamSplit.margProd P z) * Real.log (Λ z)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.static_seam

/--
info: 'ObeliskV6.Analysis.Information.SeamSplit.static_seam_gibbs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamSplit.static_seam_gibbs

/--
info: ObeliskV6.Analysis.Information.SeamSplit.static_seam_gibbs.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P Λ : I × J → ℝ} (hP : ∀ (z : I × J), 0 < P z) (h1 : ObeliskV6.Analysis.Information.Shannon.grand P = 1)
  (hΛ : ∀ (z : I × J), 0 < Λ z) (β logZ : ℝ) (hI : I → ℝ) (hJ : J → ℝ) (hS : I × J → ℝ)
  (hlog : ∀ (z : I × J), Real.log (Λ z) = -β * (hI z.1 + hJ z.2 + hS z) - logZ) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo P =
    β * (∑ z : I × J, ObeliskV6.Analysis.Information.SeamSplit.margProd P z * hS z - ∑ z : I × J, P z * hS z) +
        ObeliskV6.Analysis.Information.Shannon.relEnt P Λ -
      ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Information.SeamSplit.margProd P) Λ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamSplit.static_seam_gibbs
