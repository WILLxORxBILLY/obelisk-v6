import ObeliskV6.Analysis.Information.SeamCut

/-! # Guard entries for `ObeliskV6.Analysis.Information.SeamCut`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.SeamCut — `ObeliskV6/Analysis/Information/SeamCut.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.SeamCut.far_eq_cmi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamCut.far_eq_cmi

/--
info: ObeliskV6.Analysis.Information.SeamCut.far_eq_cmi.{u_1} {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
  (P : (Fin n → α) → ℝ) (L k : ℕ) (hL : L ≤ k) (hk : k < n) :
  ObeliskV6.Analysis.Information.SeamShannon.blockEnt P L (k + 1) -
          ObeliskV6.Analysis.Information.SeamShannon.blockEnt P L k -
        ObeliskV6.Analysis.Information.SeamShannon.blockEnt P 0 (k + 1) +
      ObeliskV6.Analysis.Information.SeamShannon.blockEnt P 0 k =
    ObeliskV6.Analysis.Information.SeamShannon.cmi (ObeliskV6.Analysis.Information.SeamShannon.blockMap 0 L)
      (ObeliskV6.Analysis.Information.SeamShannon.blockMap L k) (fun (ω : Fin n → α) => ω ⟨k, hk⟩) P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamCut.far_eq_cmi

/--
info: 'ObeliskV6.Analysis.Information.SeamCut.far_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.SeamCut.far_nonneg

/--
info: ObeliskV6.Analysis.Information.SeamCut.far_nonneg.{u_1} {n : ℕ} {α : Type u_1} [Fintype α] [DecidableEq α]
  {P : (Fin n → α) → ℝ} (hP : ∀ (ω : Fin n → α), 0 ≤ P ω) (L k : ℕ) (hL : L ≤ k) (hk : k < n) :
  0 ≤
    ObeliskV6.Analysis.Information.SeamShannon.blockEnt P L (k + 1) -
          ObeliskV6.Analysis.Information.SeamShannon.blockEnt P L k -
        ObeliskV6.Analysis.Information.SeamShannon.blockEnt P 0 (k + 1) +
      ObeliskV6.Analysis.Information.SeamShannon.blockEnt P 0 k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.SeamCut.far_nonneg
