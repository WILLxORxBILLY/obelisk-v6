import ObeliskV6.Analysis.Information.AreaLawN

/-! # Guard entries for `ObeliskV6.Analysis.Information.AreaLawN`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.AreaLawN — `ObeliskV6/Analysis/Information/AreaLawN.lean` -/

/--
info: @[reducible] def ObeliskV6.Analysis.Information.AreaLawN.V : ℕ → Type :=
fun (n : ℕ) => Fin n → ZMod 2 × ZMod 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.AreaLawN.V

/--
info: def ObeliskV6.Analysis.Information.AreaLawN.omega : (n : ℕ) →
  LinearMap.BilinForm (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n) :=
fun (n : ℕ) =>
  LinearMap.mk₂ (ZMod 2)
    (fun (v w : ObeliskV6.Analysis.Information.AreaLawN.V n) => ∑ i : Fin n, ((v i).1 * (w i).2 + (v i).2 * (w i).1)) ⋯
    ⋯ ⋯ ⋯
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.AreaLawN.omega

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.omega_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.omega_apply

/--
info: ObeliskV6.Analysis.Information.AreaLawN.omega_apply (n : ℕ) (v w : ObeliskV6.Analysis.Information.AreaLawN.V n) :
  ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
            ObeliskV6.Analysis.Information.AreaLawN.V n → ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
          v :
        ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
      w =
    ∑ i : Fin n, ((v i).1 * (w i).2 + (v i).2 * (w i).1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.omega_apply

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.omega_single_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.omega_single_fst

/--
info: ObeliskV6.Analysis.Information.AreaLawN.omega_single_fst (n : ℕ) (v : ObeliskV6.Analysis.Information.AreaLawN.V n)
  (i : Fin n) :
  ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
            ObeliskV6.Analysis.Information.AreaLawN.V n → ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
          v :
        ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
      (Pi.single i (1, 0)) =
    (v i).2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.omega_single_fst

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.omega_single_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.omega_single_snd

/--
info: ObeliskV6.Analysis.Information.AreaLawN.omega_single_snd (n : ℕ) (v : ObeliskV6.Analysis.Information.AreaLawN.V n)
  (i : Fin n) :
  ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
            ObeliskV6.Analysis.Information.AreaLawN.V n → ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
          v :
        ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
      (Pi.single i (0, 1)) =
    (v i).1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.omega_single_snd

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.omega_sepLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.omega_sepLeft

/--
info: ObeliskV6.Analysis.Information.AreaLawN.omega_sepLeft (n : ℕ) (v : ObeliskV6.Analysis.Information.AreaLawN.V n)
  (hv :
    ∀ (w : ObeliskV6.Analysis.Information.AreaLawN.V n),
      ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
                ObeliskV6.Analysis.Information.AreaLawN.V n →
                  ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
              v :
            ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
          w =
        0) :
  v = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.omega_sepLeft

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.omega_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.omega_refl

/--
info: ObeliskV6.Analysis.Information.AreaLawN.omega_refl (n : ℕ) : (ObeliskV6.Analysis.Information.AreaLawN.omega n).IsRefl
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.omega_refl

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.omega_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.omega_nondegenerate

/--
info: ObeliskV6.Analysis.Information.AreaLawN.omega_nondegenerate (n : ℕ) :
  (ObeliskV6.Analysis.Information.AreaLawN.omega n).Nondegenerate
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.omega_nondegenerate

/--
info: def ObeliskV6.Analysis.Information.AreaLawN.U : (n : ℕ) →
  Finset (Fin n) → Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n) :=
fun (n : ℕ) (S : Finset (Fin n)) =>
  { carrier := {v : ObeliskV6.Analysis.Information.AreaLawN.V n | ∀ i ∉ S, v i = 0}, add_mem' := ⋯, zero_mem' := ⋯,
    smul_mem' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.AreaLawN.U

/--
info: def ObeliskV6.Analysis.Information.AreaLawN.restrictOut : (n : ℕ) →
  (S : Finset (Fin n)) →
    ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] (↑(↑Sᶜ : Set (Fin n)) : Type) → ZMod 2 × ZMod 2 :=
fun (n : ℕ) (S : Finset (Fin n)) => LinearMap.funLeft (ZMod 2) (ZMod 2 × ZMod 2) Subtype.val
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.AreaLawN.restrictOut

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.U_eq_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.U_eq_ker

/--
info: ObeliskV6.Analysis.Information.AreaLawN.U_eq_ker (n : ℕ) (S : Finset (Fin n)) :
  ObeliskV6.Analysis.Information.AreaLawN.U n S = (ObeliskV6.Analysis.Information.AreaLawN.restrictOut n S).ker
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.U_eq_ker

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.finrank_V' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.finrank_V

/--
info: ObeliskV6.Analysis.Information.AreaLawN.finrank_V (n : ℕ) :
  Module.finrank (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n) = 2 * n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.finrank_V

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.finrank_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.finrank_U

/--
info: ObeliskV6.Analysis.Information.AreaLawN.finrank_U (n : ℕ) (S : Finset (Fin n)) :
  Module.finrank (ZMod 2) ↥(ObeliskV6.Analysis.Information.AreaLawN.U n S) = 2 * S.card
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.finrank_U

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.orth_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.orth_U

/--
info: ObeliskV6.Analysis.Information.AreaLawN.orth_U (n : ℕ) (S : Finset (Fin n)) :
  (ObeliskV6.Analysis.Information.AreaLawN.omega n).orthogonal (ObeliskV6.Analysis.Information.AreaLawN.U n Sᶜ) =
    ObeliskV6.Analysis.Information.AreaLawN.U n S
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.orth_U

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.lagrangian_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.lagrangian_orth

/--
info: ObeliskV6.Analysis.Information.AreaLawN.lagrangian_orth {n : ℕ}
  {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)}
  (hiso :
    ∀ v ∈ L,
      ∀ w ∈ L,
        ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
                  ObeliskV6.Analysis.Information.AreaLawN.V n →
                    ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
                v :
              ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
            w =
          0)
  (hdim : Module.finrank (ZMod 2) ↥L = n) : (ObeliskV6.Analysis.Information.AreaLawN.omega n).orthogonal L = L
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.lagrangian_orth

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.orth_sup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.orth_sup

/--
info: ObeliskV6.Analysis.Information.AreaLawN.orth_sup {n : ℕ}
  (P Q : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)) :
  (ObeliskV6.Analysis.Information.AreaLawN.omega n).orthogonal (P ⊔ Q) =
    (ObeliskV6.Analysis.Information.AreaLawN.omega n).orthogonal P ⊓
      (ObeliskV6.Analysis.Information.AreaLawN.omega n).orthogonal Q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.orth_sup

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.area_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.area_law

/--
info: ObeliskV6.Analysis.Information.AreaLawN.area_law {n : ℕ}
  {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)}
  (hiso :
    ∀ v ∈ L,
      ∀ w ∈ L,
        ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
                  ObeliskV6.Analysis.Information.AreaLawN.V n →
                    ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
                v :
              ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
            w =
          0)
  (hdim : Module.finrank (ZMod 2) ↥L = n) (A : Finset (Fin n)) :
  (↑A.card : ℤ) - (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n A)) : ℤ) =
    (↑Aᶜ.card : ℤ) - (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n Aᶜ)) : ℤ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.area_law

/--
info: 'ObeliskV6.Analysis.Information.AreaLawN.area_law_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.AreaLawN.area_law_half

/--
info: ObeliskV6.Analysis.Information.AreaLawN.area_law_half {n : ℕ}
  {L : Submodule (ZMod 2) (ObeliskV6.Analysis.Information.AreaLawN.V n)}
  (hiso :
    ∀ v ∈ L,
      ∀ w ∈ L,
        ((ObeliskV6.Analysis.Information.AreaLawN.omega n :
                  ObeliskV6.Analysis.Information.AreaLawN.V n →
                    ObeliskV6.Analysis.Information.AreaLawN.V n →ₗ[ZMod 2] ZMod 2)
                v :
              ObeliskV6.Analysis.Information.AreaLawN.V n → ZMod 2)
            w =
          0)
  (hdim : Module.finrank (ZMod 2) ↥L = n) (A : Finset (Fin n)) :
  2 * ((↑A.card : ℤ) - (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n A)) : ℤ)) =
    (↑(Module.finrank (ZMod 2) ↥L) : ℤ) -
        (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n A)) : ℤ) -
      (↑(Module.finrank (ZMod 2) ↥(L ⊓ ObeliskV6.Analysis.Information.AreaLawN.U n Aᶜ)) : ℤ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.AreaLawN.area_law_half
