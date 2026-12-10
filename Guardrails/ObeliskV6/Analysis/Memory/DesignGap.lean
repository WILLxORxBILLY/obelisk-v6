import ObeliskV6.Analysis.Memory.DesignGap

/-! # Guard entries for `ObeliskV6.Analysis.Memory.DesignGap`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.DesignGap — `ObeliskV6/Analysis/Memory/DesignGap.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.err_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.err_le_iff

/--
info: ObeliskV6.Analysis.Memory.DesignGap.err_le_iff (a b l e : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l M ≤ e ↔
    ∀ (i : Fin 4) (g : Fin 3) (c : Fin 2),
      |ObeliskV6.Analysis.Memory.BoundaryMemory.pred M i g c -
            ObeliskV6.Analysis.Memory.BoundaryMemory.target a b l i g c| ≤
        e
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.err_le_iff

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.le_err' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.le_err

/--
info: ObeliskV6.Analysis.Memory.DesignGap.le_err (a b l : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (i : Fin 4)
  (g : Fin 3) (c : Fin 2) :
  |ObeliskV6.Analysis.Memory.BoundaryMemory.pred M i g c -
        ObeliskV6.Analysis.Memory.BoundaryMemory.target a b l i g c| ≤
    ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.le_err

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.pred_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.pred_I

/--
info: ObeliskV6.Analysis.Memory.DesignGap.pred_I (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (i : Fin 4)
  (c : Fin 2) : ObeliskV6.Analysis.Memory.BoundaryMemory.pred M i 0 c = (1 + ∑ k : Fin 3, M.P i k * M.Q k c) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.pred_I

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.pred_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.pred_A

/--
info: ObeliskV6.Analysis.Memory.DesignGap.pred_A (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (i : Fin 4)
  (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred M i 1 c =
    (1 + ∑ j : Fin 3, ∑ k : Fin 3, M.P i j * M.U j k * M.Q k c) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.pred_A

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.pred_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.pred_B

/--
info: ObeliskV6.Analysis.Memory.DesignGap.pred_B (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (i : Fin 4)
  (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred M i 2 c =
    (1 + ∑ j : Fin 3, ∑ k : Fin 3, M.P i j * M.V j k * M.Q k c) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.pred_B

/--
info: def ObeliskV6.Analysis.Memory.DesignGap.avgP : ObeliskV6.Analysis.Memory.BoundaryMemory.Model → Fin 3 → ℝ :=
fun (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (k : Fin 3) => 1 / 4 * ∑ i : Fin 4, M.P i k
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.DesignGap.avgP

/--
info: def ObeliskV6.Analysis.Memory.DesignGap.contractU : ℝ →
  ObeliskV6.Analysis.Memory.BoundaryMemory.Model → ObeliskV6.Analysis.Memory.BoundaryMemory.Model :=
fun (θ : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) =>
  { P := M.P, U := fun (j k : Fin 3) => θ * M.U j k + (1 - θ) * ObeliskV6.Analysis.Memory.DesignGap.avgP M k, V := M.V,
    Q := M.Q }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.DesignGap.contractU

/--
info: def ObeliskV6.Analysis.Memory.DesignGap.contractV : ℝ →
  ObeliskV6.Analysis.Memory.BoundaryMemory.Model → ObeliskV6.Analysis.Memory.BoundaryMemory.Model :=
fun (θ : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) =>
  { P := M.P, U := M.U, V := fun (j k : Fin 3) => θ * M.V j k + (1 - θ) * ObeliskV6.Analysis.Memory.DesignGap.avgP M k,
    Q := M.Q }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.DesignGap.contractV

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.avgP_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.avgP_row

/--
info: ObeliskV6.Analysis.Memory.DesignGap.avgP_row (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) :
  ∑ k : Fin 3, ObeliskV6.Analysis.Memory.DesignGap.avgP M k = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.avgP_row

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.contract_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.contract_row

/--
info: ObeliskV6.Analysis.Memory.DesignGap.contract_row {θ : ℝ} (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) (T : Fin 3 → Fin 3 → ℝ)
  (hT : ObeliskV6.Analysis.Memory.BoundaryMemory.RowStoch T) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.RowStoch fun (j k : Fin 3) =>
    θ * T j k + (1 - θ) * ObeliskV6.Analysis.Memory.DesignGap.avgP M k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.contract_row

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.avg_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.avg_response

/--
info: ObeliskV6.Analysis.Memory.DesignGap.avg_response (a b l : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (c : Fin 2) :
  |∑ k : Fin 3, ObeliskV6.Analysis.Memory.DesignGap.avgP M k * M.Q k c| ≤
    2 * ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.avg_response

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.pred_contractU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.pred_contractU

/--
info: ObeliskV6.Analysis.Memory.DesignGap.pred_contractU (θ : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) (i : Fin 4) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred (ObeliskV6.Analysis.Memory.DesignGap.contractU θ M) i 1 c =
    θ * ObeliskV6.Analysis.Memory.BoundaryMemory.pred M i 1 c +
      (1 - θ) * ((1 + ∑ k : Fin 3, ObeliskV6.Analysis.Memory.DesignGap.avgP M k * M.Q k c) / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.pred_contractU

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.pred_contractV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.pred_contractV

/--
info: ObeliskV6.Analysis.Memory.DesignGap.pred_contractV (θ : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) (i : Fin 4) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred (ObeliskV6.Analysis.Memory.DesignGap.contractV θ M) i 2 c =
    θ * ObeliskV6.Analysis.Memory.BoundaryMemory.pred M i 2 c +
      (1 - θ) * ((1 + ∑ k : Fin 3, ObeliskV6.Analysis.Memory.DesignGap.avgP M k * M.Q k c) / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.pred_contractV

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.target_scaleA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.target_scaleA

/--
info: ObeliskV6.Analysis.Memory.DesignGap.target_scaleA (θ a b l : ℝ) (i : Fin 4) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.target (θ * a) b l i 1 c =
    θ * ObeliskV6.Analysis.Memory.BoundaryMemory.target a b l i 1 c + (1 - θ) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.target_scaleA

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.target_scaleB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.target_scaleB

/--
info: ObeliskV6.Analysis.Memory.DesignGap.target_scaleB (θ a b l : ℝ) (i : Fin 4) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.target a (θ * b) l i 2 c =
    θ * ObeliskV6.Analysis.Memory.BoundaryMemory.target a b l i 2 c + (1 - θ) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.target_scaleB

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.pred_contractU_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.pred_contractU_other

/--
info: ObeliskV6.Analysis.Memory.DesignGap.pred_contractU_other (θ : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (i : Fin 4) (g : Fin 3) (hg : g ≠ 1) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred (ObeliskV6.Analysis.Memory.DesignGap.contractU θ M) i g c =
    ObeliskV6.Analysis.Memory.BoundaryMemory.pred M i g c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.pred_contractU_other

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.pred_contractV_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.pred_contractV_other

/--
info: ObeliskV6.Analysis.Memory.DesignGap.pred_contractV_other (θ : ℝ) (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (i : Fin 4) (g : Fin 3) (hg : g ≠ 2) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred (ObeliskV6.Analysis.Memory.DesignGap.contractV θ M) i g c =
    ObeliskV6.Analysis.Memory.BoundaryMemory.pred M i g c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.pred_contractV_other

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.target_otherA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.target_otherA

/--
info: ObeliskV6.Analysis.Memory.DesignGap.target_otherA (θ a b l : ℝ) (i : Fin 4) (g : Fin 3) (hg : g ≠ 1) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.target (θ * a) b l i g c =
    ObeliskV6.Analysis.Memory.BoundaryMemory.target a b l i g c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.target_otherA

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.target_otherB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.target_otherB

/--
info: ObeliskV6.Analysis.Memory.DesignGap.target_otherB (θ a b l : ℝ) (i : Fin 4) (g : Fin 3) (hg : g ≠ 2) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.target a (θ * b) l i g c =
    ObeliskV6.Analysis.Memory.BoundaryMemory.target a b l i g c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.target_otherB

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.err_contractU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.err_contractU

/--
info: ObeliskV6.Analysis.Memory.DesignGap.err_contractU (θ a b l : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
  (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.err (θ * a) b l (ObeliskV6.Analysis.Memory.DesignGap.contractU θ M) ≤
    ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.err_contractU

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.err_contractV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.err_contractV

/--
info: ObeliskV6.Analysis.Memory.DesignGap.err_contractV (θ a b l : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
  (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model) (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.err a (θ * b) l (ObeliskV6.Analysis.Memory.DesignGap.contractV θ M) ≤
    ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.err_contractV

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.dist_mono_a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.dist_mono_a

/--
info: ObeliskV6.Analysis.Memory.DesignGap.dist_mono_a (a a' b l : ℝ) (h0 : 0 ≤ a) (h : a ≤ a') :
  ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b l ≤ ObeliskV6.Analysis.Memory.BoundaryMemory.dist a' b l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.dist_mono_a

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.dist_mono_b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.dist_mono_b

/--
info: ObeliskV6.Analysis.Memory.DesignGap.dist_mono_b (a b b' l : ℝ) (h0 : 0 ≤ b) (h : b ≤ b') :
  ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b l ≤ ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b' l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.dist_mono_b

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.c_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.c_bounds

/--
info: ObeliskV6.Analysis.Memory.DesignGap.c_bounds : 0.57735 ≤ 1 / √3 ∧ 1 / √3 ≤ 0.57736
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.c_bounds

/--
info: def ObeliskV6.Analysis.Memory.DesignGap.Bext : ℝ :=
1165775747724296819970738526948388924237 / 240000000000000000000000000000000000000000
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.DesignGap.Bext

/--
info: def ObeliskV6.Analysis.Memory.DesignGap.CentralEnvelope : ℝ → ℝ → Prop :=
fun (ε a' : ℝ) =>
  ∀ (a : ℝ),
    0.754 ≤ a →
      a ≤ 0.766 → 431 / 4000 * (a - a') ^ 2 ≤ ε - ObeliskV6.Analysis.Memory.BoundaryMemory.dist a (1 / √3 / a) (1 / 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.DesignGap.CentralEnvelope

/--
info: def ObeliskV6.Analysis.Memory.DesignGap.ExteriorBank : Prop :=
∀ (a : ℝ),
  1 / √3 ≤ a →
    a ≤ 1 →
      a ≤ 0.754 ∨ 0.766 ≤ a →
        ObeliskV6.Analysis.Memory.BoundaryMemory.dist a (1 / √3 / a) (1 / 2) ≤ ObeliskV6.Analysis.Memory.DesignGap.Bext
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.DesignGap.ExteriorBank

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.slice_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.slice_gap

/--
info: ObeliskV6.Analysis.Memory.DesignGap.slice_gap (ε a' : ℝ) (hε : 4858763021242055e-18 ≤ ε)
  (ha1 : 0.760308581336484998 ≤ a') (ha2 : a' ≤ 0.760308581336484999)
  (hcen : ObeliskV6.Analysis.Memory.DesignGap.CentralEnvelope ε a')
  (hext : ObeliskV6.Analysis.Memory.DesignGap.ExteriorBank) (a : ℝ) (hlo : 1 / √3 ≤ a) (hhi : a ≤ 1) :
  (a - a') ^ 2 / 50000 ≤ ε - ObeliskV6.Analysis.Memory.BoundaryMemory.dist a (1 / √3 / a) (1 / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.slice_gap

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.design_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.design_gap

/--
info: ObeliskV6.Analysis.Memory.DesignGap.design_gap (ε a' : ℝ) (hε : 4858763021242055e-18 ≤ ε)
  (ha1 : 0.760308581336484998 ≤ a') (ha2 : a' ≤ 0.760308581336484999)
  (hcen : ObeliskV6.Analysis.Memory.DesignGap.CentralEnvelope ε a')
  (hext : ObeliskV6.Analysis.Memory.DesignGap.ExteriorBank) (a b l : ℝ)
  (hD : ObeliskV6.Analysis.Memory.BoundaryMemory.Domain a b l) :
  (1 - 2 * l) * ε + l / 25000 * max ((max a (1 / √3) - a') ^ 2) ((min 1 (1 / √3 / b) - a') ^ 2) ≤
    ε - ObeliskV6.Analysis.Memory.BoundaryMemory.dist a b l
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.design_gap

/--
info: 'ObeliskV6.Analysis.Memory.DesignGap.designOptimum_of_certificates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.DesignGap.designOptimum_of_certificates

/--
info: ObeliskV6.Analysis.Memory.DesignGap.designOptimum_of_certificates (a' b' ε : ℝ) (ha1 : 0.760308581336484998 ≤ a')
  (ha2 : a' ≤ 0.760308581336484999) (hb1 : 0.759363084097707267 ≤ b') (hb2 : b' ≤ 0.759363084097707268)
  (hab : a' * b' = 1 / √3) (hε1 : 4858763021242055e-18 ≤ ε) (hε2 : ε ≤ 4858763021242056e-18)
  (hpeak : ObeliskV6.Analysis.Memory.BoundaryMemory.dist a' b' (1 / 2) = ε)
  (hcen : ObeliskV6.Analysis.Memory.DesignGap.CentralEnvelope ε a')
  (hext : ObeliskV6.Analysis.Memory.DesignGap.ExteriorBank) : ObeliskV6.Analysis.Memory.BoundaryMemory.DesignOptimum
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.DesignGap.designOptimum_of_certificates
