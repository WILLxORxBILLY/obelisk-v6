import ObeliskV6.Analysis.Substrate.CliffordSharpProtocol

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordSharpProtocol`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordSharpProtocol — `ObeliskV6/Analysis/Substrate/CliffordSharpProtocol.lean` -/

/--
info: def Obelisk.Substrate.CliffordCarrier.UnitAxis : ℕ → Type :=
fun (d : ℕ) => { v : Obelisk.Substrate.CliffordCarrier.Contrast d // Obelisk.Substrate.CliffordCarrier.dot v v = 1 }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.UnitAxis

/--
info: def Obelisk.Substrate.CliffordCarrier.signedAxis : {d : ℕ} →
  Obelisk.Substrate.CliffordCarrier.UnitAxis d → Bool → Obelisk.Substrate.CliffordCarrier.UnitAxis d :=
fun {d : ℕ} (v : Obelisk.Substrate.CliffordCarrier.UnitAxis d) (a : Bool) =>
  if a = true then v else ⟨-(↑v : Obelisk.Substrate.CliffordCarrier.Contrast d), ⋯⟩
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.signedAxis

/--
info: def Obelisk.Substrate.CliffordCarrier.weight : {d : ℕ} →
  Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Boundary d → ℝ :=
fun {d : ℕ} (v : Obelisk.Substrate.CliffordCarrier.Contrast d) (z : Obelisk.Substrate.CliffordCarrier.Boundary d) =>
  (z.1 + Obelisk.Substrate.CliffordCarrier.dot z.2 v) / 2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.weight

/--
info: def Obelisk.Substrate.CliffordCarrier.T : {d : ℕ} →
  Obelisk.Substrate.CliffordCarrier.Contrast d →
    Obelisk.Substrate.CliffordCarrier.Boundary d → Obelisk.Substrate.CliffordCarrier.Boundary d :=
fun {d : ℕ} (v : Obelisk.Substrate.CliffordCarrier.Contrast d) (z : Obelisk.Substrate.CliffordCarrier.Boundary d) =>
  (Obelisk.Substrate.CliffordCarrier.weight v z, Obelisk.Substrate.CliffordCarrier.weight v z • v)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.T

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.proj.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (v : Obelisk.Substrate.CliffordCarrier.Contrast d) =>
  (1 / 2) • (1 + (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) v)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.proj

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.luders.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.Contrast d →
            Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    (v : Obelisk.Substrate.CliffordCarrier.Contrast d) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) =>
  D.proj v * A * D.proj v
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.luders

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.proj_hermitian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.proj_hermitian

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.proj_hermitian.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (v : Obelisk.Substrate.CliffordCarrier.Contrast d) :
  Matrix.conjTranspose (D.proj v) = D.proj v
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.proj_hermitian

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.proj_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.proj_idempotent

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.proj_idempotent.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (v : Obelisk.Substrate.CliffordCarrier.Contrast d)
  (hv : Obelisk.Substrate.CliffordCarrier.dot v v = 1) : D.proj v * D.proj v = D.proj v
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.proj_idempotent

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.compress

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.compress.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (v x : Obelisk.Substrate.CliffordCarrier.Contrast d)
  (hv : Obelisk.Substrate.CliffordCarrier.dot v v = 1) :
  D.proj v * (D.gamma : Obelisk.Substrate.CliffordCarrier.Contrast d → Obelisk.Substrate.CliffordCarrier.Mat ι) x *
      D.proj v =
    Obelisk.Substrate.CliffordCarrier.dot x v • D.proj v
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.compress

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.tr_A_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.tr_A_proj

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.tr_A_proj.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (v : Obelisk.Substrate.CliffordCarrier.Contrast d)
  (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordCarrier.tr (A * D.proj v) = Obelisk.Substrate.CliffordCarrier.weight v (D.q A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.tr_A_proj

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.tr_luders' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.tr_luders

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.tr_luders.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (v : Obelisk.Substrate.CliffordCarrier.Contrast d)
  (hv : Obelisk.Substrate.CliffordCarrier.dot v v = 1) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  Obelisk.Substrate.CliffordCarrier.tr (D.luders v A) = Obelisk.Substrate.CliffordCarrier.weight v (D.q A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.tr_luders

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.moment_luders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.moment_luders

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.moment_luders.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (v x : Obelisk.Substrate.CliffordCarrier.Contrast d)
  (hv : Obelisk.Substrate.CliffordCarrier.dot v v = 1) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  D.moment (D.luders v A) x =
    Obelisk.Substrate.CliffordCarrier.weight v (D.q A) * Obelisk.Substrate.CliffordCarrier.dot x v
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.moment_luders

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.q_luders' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.q_luders

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.q_luders.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (v : Obelisk.Substrate.CliffordCarrier.Contrast d)
  (hv : Obelisk.Substrate.CliffordCarrier.dot v v = 1) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  D.q (D.luders v A) = Obelisk.Substrate.CliffordCarrier.T v (D.q A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.q_luders

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.luders_Phi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.luders_Phi

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.luders_Phi.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι]
  (v : Obelisk.Substrate.CliffordCarrier.Contrast d) (hv : Obelisk.Substrate.CliffordCarrier.dot v v = 1)
  (z : Obelisk.Substrate.CliffordCarrier.Boundary d) :
  D.luders v (D.Phi z) = D.Phi (Obelisk.Substrate.CliffordCarrier.T v z)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.luders_Phi

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.representation.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          [Nonempty ι] →
            ObeliskV6.Forms.AdaptiveProtocol.Representation (Obelisk.Substrate.CliffordCarrier.Boundary d)
              (Obelisk.Substrate.CliffordCarrier.Mat ι) (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool
              (Obelisk.Substrate.CliffordCarrier.Boundary d) ℝ :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
    [Nonempty ι] =>
  {
    boundaryStep :=
      fun (v : Obelisk.Substrate.CliffordCarrier.UnitAxis d) (a : Bool)
        (z : Obelisk.Substrate.CliffordCarrier.Boundary d) =>
      Obelisk.Substrate.CliffordCarrier.T
        (↑(Obelisk.Substrate.CliffordCarrier.signedAxis v a) : Obelisk.Substrate.CliffordCarrier.Contrast d) z,
    carrierStep :=
      fun (v : Obelisk.Substrate.CliffordCarrier.UnitAxis d) (a : Bool) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) =>
      D.luders (↑(Obelisk.Substrate.CliffordCarrier.signedAxis v a) : Obelisk.Substrate.CliffordCarrier.Contrast d) A,
    boundaryObserve := Obelisk.Substrate.CliffordCarrier.BalancedData.boundaryObserve,
    carrierObserve := D.carrierObserve, embed := D.Phi, retract := D.q, retract_embed := ⋯, embed_step := ⋯,
    retract_step := ⋯, observe_retract := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.representation

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.adaptive_record_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.adaptive_record_law

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.adaptive_record_law.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι] {k : ℕ}
  (p :
    ObeliskV6.Forms.AdaptiveProtocol.Protocol (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool
      (Obelisk.Substrate.CliffordCarrier.Boundary d) k)
  (record : List Bool) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  D.representation.carrierLaw p record A = D.representation.boundaryLaw p record (D.q A)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.adaptive_record_law

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.adaptive_embedded_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.adaptive_embedded_law

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.adaptive_embedded_law.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) [Nonempty ι] {k : ℕ}
  (p :
    ObeliskV6.Forms.AdaptiveProtocol.Protocol (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool
      (Obelisk.Substrate.CliffordCarrier.Boundary d) k)
  (record : List Bool) (z : Obelisk.Substrate.CliffordCarrier.Boundary d) :
  D.representation.carrierLaw p record (D.Phi z) = D.representation.boundaryLaw p record z
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.adaptive_embedded_law
