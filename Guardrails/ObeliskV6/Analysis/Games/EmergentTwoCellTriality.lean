import ObeliskV6.Analysis.Games.EmergentTwoCellTriality

/-! # Guard entries for `ObeliskV6.Analysis.Games.EmergentTwoCellTriality`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.EmergentTwoCellTriality — `ObeliskV6/Analysis/Games/EmergentTwoCellTriality.lean` -/

/--
info: 'ObeliskV6.Analysis.Games.EmergentTwoCellTriality.zmod2_symm_alt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.EmergentTwoCellTriality.zmod2_symm_alt

/--
info: ObeliskV6.Analysis.Games.EmergentTwoCellTriality.zmod2_symm_alt.{u_1} {W : Type u_1} [AddCommGroup W]
  [Module (ZMod 2) W] (ω : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
  (halt : ∀ (x : W), ((ω : W → W →ₗ[ZMod 2] ZMod 2) x : W → ZMod 2) x = 0) (x y : W) :
  ((ω : W → W →ₗ[ZMod 2] ZMod 2) x : W → ZMod 2) y = ((ω : W → W →ₗ[ZMod 2] ZMod 2) y : W → ZMod 2) x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.EmergentTwoCellTriality.zmod2_symm_alt

/--
info: 'ObeliskV6.Analysis.Games.EmergentTwoCellTriality.radT_le_of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.EmergentTwoCellTriality.radT_le_of_eq

/--
info: ObeliskV6.Analysis.Games.EmergentTwoCellTriality.radT_le_of_eq
  {T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 6}
  {g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6}
  (hsum : T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) + Module.finrank (ZMod 2) ↥(T.radT g ⊓ T.radT h) = 8) :
  T.rankHalf g = 2 ∧ T.rankHalf h = 2 ∧ T.rankHalf (g + h) = 2 ∧ Module.finrank (ZMod 2) ↥(T.radT g ⊓ T.radT h) = 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.EmergentTwoCellTriality.radT_le_of_eq

/--
info: 'ObeliskV6.Analysis.Games.EmergentTwoCellTriality.maximal_multiplicity_forces_quotient_pencil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.EmergentTwoCellTriality.maximal_multiplicity_forces_quotient_pencil

/--
info: ObeliskV6.Analysis.Games.EmergentTwoCellTriality.maximal_multiplicity_forces_quotient_pencil
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 6)
  (g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6)
  (hsum : T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) + Module.finrank (ZMod 2) ↥(T.radT g ⊓ T.radT h) = 8) :
  have S := T.radT g ⊓ T.radT h;
  T.rankHalf g = 2 ∧
    T.rankHalf h = 2 ∧
      T.rankHalf (g + h) = 2 ∧
        Module.finrank (ZMod 2) ↥S = 2 ∧
          T.radT g = S ∧ T.radT h = S ∧ T.radT (g + h) = S ∧ g ≠ 0 ∧ h ≠ 0 ∧ g ≠ h ∧ S = Submodule.span (ZMod 2) {g, h}
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.EmergentTwoCellTriality.maximal_multiplicity_forces_quotient_pencil

/--
info: def ObeliskV6.Analysis.Games.EmergentTwoCellTriality.linearEquiv_of_ker_bot.{u_1} : {W : Type u_1} →
  [inst : AddCommGroup W] →
    [inst_1 : Module (ZMod 2) W] →
      Module.finrank (ZMod 2) W = 4 →
        (ω : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) → ω.ker = ⊥ → W ≃ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
fun {W : Type u_1} [AddCommGroup W] [Module (ZMod 2) W] (hdim : Module.finrank (ZMod 2) W = 4)
    (ω : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) (hker : ω.ker = ⊥) =>
  have b := Module.finBasis (ZMod 2) W;
  have hdual := ⋯;
  have hinj := ⋯;
  have hsurj := ⋯;
  LinearEquiv.ofBijective ω ⋯
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.EmergentTwoCellTriality.linearEquiv_of_ker_bot

/--
info: 'ObeliskV6.Analysis.Games.EmergentTwoCellTriality.forced_triality_of_symplectic_pencil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.EmergentTwoCellTriality.forced_triality_of_symplectic_pencil

/--
info: ObeliskV6.Analysis.Games.EmergentTwoCellTriality.forced_triality_of_symplectic_pencil.{u_1} {W : Type u_1}
  [AddCommGroup W] [Module (ZMod 2) W] (hdim : Module.finrank (ZMod 2) W = 4) (ωg ωh : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
  (haltg : ∀ (x : W), ((ωg : W → W →ₗ[ZMod 2] ZMod 2) x : W → ZMod 2) x = 0)
  (halth : ∀ (x : W), ((ωh : W → W →ₗ[ZMod 2] ZMod 2) x : W → ZMod 2) x = 0) (hkerg : ωg.ker = ⊥) (hkerh : ωh.ker = ⊥)
  (hkergh : (ωg + ωh).ker = ⊥) :
  ∃ (J : W →ₗ[ZMod 2] W),
    (∀ (x y : W),
        ((ωg : W → W →ₗ[ZMod 2] ZMod 2) ((J : W → W) x) : W → ZMod 2) y =
          ((ωh : W → W →ₗ[ZMod 2] ZMod 2) x : W → ZMod 2) y) ∧
      (∀ (x y : W),
          ((ωg : W → W →ₗ[ZMod 2] ZMod 2) x : W → ZMod 2) ((J : W → W) y) =
            ((ωg : W → W →ₗ[ZMod 2] ZMod 2) ((J : W → W) x) : W → ZMod 2) y) ∧
        J.ker = ⊥ ∧
          (LinearMap.id + J).ker = ⊥ ∧
            (∀ (x : W), (J : W → W) ((J : W → W) x) + (J : W → W) x + x = 0) ∧
              ∀ (x : W), (J : W → W) ((J : W → W) ((J : W → W) x)) = x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.EmergentTwoCellTriality.forced_triality_of_symplectic_pencil

/--
info: 'ObeliskV6.Analysis.Games.EmergentTwoCellTriality.exists_canonical_two_cell_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.EmergentTwoCellTriality.exists_canonical_two_cell_basis

/--
info: ObeliskV6.Analysis.Games.EmergentTwoCellTriality.exists_canonical_two_cell_basis.{u_1} {W : Type u_1} [AddCommGroup W]
  [Module (ZMod 2) W] (hdim : Module.finrank (ZMod 2) W = 4) (ωg ωh : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
  (haltg : ∀ (x : W), ((ωg : W → W →ₗ[ZMod 2] ZMod 2) x : W → ZMod 2) x = 0)
  (halth : ∀ (x : W), ((ωh : W → W →ₗ[ZMod 2] ZMod 2) x : W → ZMod 2) x = 0) (hkerg : ωg.ker = ⊥) (hkerh : ωh.ker = ⊥)
  (hkergh : (ωg + ωh).ker = ⊥) :
  ∃ (J : W →ₗ[ZMod 2] W) (e₁ : W) (f₁ : W) (e₂ : W) (f₂ : W),
    e₂ = (J : W → W) e₁ ∧
      f₂ = (J : W → W) f₁ ∧
        (J : W → W) e₂ = e₁ + e₂ ∧
          (J : W → W) f₂ = f₁ + f₂ ∧
            LinearIndependent (ZMod 2) ![e₁, f₁, e₂, f₂] ∧
              ((ωg : W → W →ₗ[ZMod 2] ZMod 2) e₁ : W → ZMod 2) f₁ = 1 ∧
                ((ωg : W → W →ₗ[ZMod 2] ZMod 2) e₂ : W → ZMod 2) f₂ = 1 ∧
                  ((ωg : W → W →ₗ[ZMod 2] ZMod 2) e₁ : W → ZMod 2) e₂ = 0 ∧
                    ((ωg : W → W →ₗ[ZMod 2] ZMod 2) e₁ : W → ZMod 2) f₂ = 0 ∧
                      ((ωg : W → W →ₗ[ZMod 2] ZMod 2) f₁ : W → ZMod 2) e₂ = 0 ∧
                        ((ωg : W → W →ₗ[ZMod 2] ZMod 2) f₁ : W → ZMod 2) f₂ = 0 ∧
                          (∀ u ∈ Submodule.span (ZMod 2) {e₁, e₂},
                              ∀ v ∈ Submodule.span (ZMod 2) {e₁, e₂},
                                ((ωg : W → W →ₗ[ZMod 2] ZMod 2) u : W → ZMod 2) v = 0 ∧
                                  ((ωh : W → W →ₗ[ZMod 2] ZMod 2) u : W → ZMod 2) v = 0 ∧
                                    ((ωg + ωh : W → W →ₗ[ZMod 2] ZMod 2) u : W → ZMod 2) v = 0) ∧
                            ∀ u ∈ Submodule.span (ZMod 2) {f₁, f₂},
                              ∀ v ∈ Submodule.span (ZMod 2) {f₁, f₂},
                                ((ωg : W → W →ₗ[ZMod 2] ZMod 2) u : W → ZMod 2) v = 0 ∧
                                  ((ωh : W → W →ₗ[ZMod 2] ZMod 2) u : W → ZMod 2) v = 0 ∧
                                    ((ωg + ωh : W → W →ₗ[ZMod 2] ZMod 2) u : W → ZMod 2) v = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.EmergentTwoCellTriality.exists_canonical_two_cell_basis

/--
info: def ObeliskV6.Analysis.Games.EmergentTwoCellTriality.bilinMap : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear
    6 →
  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 →
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 →ₗ[ZMod 2]
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 →ₗ[ZMod 2] ZMod 2 :=
fun (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 6)
    (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) =>
  {
    toFun := fun (x : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) =>
      { toFun := fun (y : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) => T.T g x y, map_add' := ⋯,
        map_smul' := ⋯ },
    map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.EmergentTwoCellTriality.bilinMap

/--
info: def ObeliskV6.Analysis.Games.EmergentTwoCellTriality.quotientBilin : (T :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 6) →
  (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) →
    (S : Submodule (ZMod 2) (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6)) →
      S ≤ T.radT g →
        ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S →ₗ[ZMod 2]
          ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S →ₗ[ZMod 2] ZMod 2 :=
fun (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 6)
    (g : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6)
    (S : Submodule (ZMod 2) (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6)) (hS : S ≤ T.radT g) =>
  S.liftQ (S.liftQ (ObeliskV6.Analysis.Games.EmergentTwoCellTriality.bilinMap T g).flip ⋯).flip ⋯
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.EmergentTwoCellTriality.quotientBilin

/--
info: 'ObeliskV6.Analysis.Games.EmergentTwoCellTriality.maximal_n6_forces_two_cell_triality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.EmergentTwoCellTriality.maximal_n6_forces_two_cell_triality

/--
info: ObeliskV6.Analysis.Games.EmergentTwoCellTriality.maximal_n6_forces_two_cell_triality
  (T : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.AltTrilinear 6)
  (g h : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6)
  (hsum : T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) + Module.finrank (ZMod 2) ↥(T.radT g ⊓ T.radT h) = 8) :
  have S := T.radT g ⊓ T.radT h;
  ∃ (J :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S →ₗ[ZMod 2]
      ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S)
    (e₁ : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S) (f₁ :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S) (e₂ :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S) (f₂ :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S),
    e₂ =
        (J :
            ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S →
              ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S)
          e₁ ∧
      f₂ =
          (J :
              ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S →
                ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S)
            f₁ ∧
        (J :
                ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S →
                  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S)
              e₂ =
            e₁ + e₂ ∧
          (J :
                  ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S →
                    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6 ⧸ S)
                f₂ =
              f₁ + f₂ ∧
            LinearIndependent (ZMod 2) ![e₁, f₁, e₂, f₂]
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.EmergentTwoCellTriality.maximal_n6_forces_two_cell_triality

/--
info: def ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.NormalizedCocycle3
  6 :=
{
  ω := fun (a b c : ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ElemAb2 6) =>
    ObeliskV6.Analysis.Games.EmergentTwoCellTriality.pm1✝
      (ObeliskV6.Bridges.EmergentTriality.omega2 (ObeliskV6.Analysis.Games.EmergentTwoCellTriality.ofElemAb6✝ a)
        (ObeliskV6.Analysis.Games.EmergentTwoCellTriality.ofElemAb6✝ b)
        (ObeliskV6.Analysis.Games.EmergentTwoCellTriality.ofElemAb6✝ c)),
  unit_mod := ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle._proof_1,
  cocycle := ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle._proof_2,
  norm_left := ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle._proof_3,
  norm_mid := ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle._proof_4,
  norm_right := ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle._proof_5 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle

/--
info: 'ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergent_omega2_realizes_m4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergent_omega2_realizes_m4

/--
info: ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergent_omega2_realizes_m4 {ιa ιb : Type} [Fintype ιa]
  [DecidableEq ιa] [Nonempty ιa] [Fintype ιb] [DecidableEq ιb] [Nonempty ιb]
  (a :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep
      ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle (Pi.single 0 1) ιa)
  (b :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.ProjRep
      ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle (Pi.single 1 1) ιb)
  (ha :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible
      ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle a)
  (hb :
    ObeliskV6.Analysis.Games.MixedFluxMultiplicity.IsIrreducible
      ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle b) :
  Fintype.card ιa = 4 ∧
    Fintype.card ιb = 4 ∧
      Module.finrank ℂ
          ↥(ObeliskV6.Analysis.Games.MixedFluxMultiplicity.EndSpace
              ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle
              (ObeliskV6.Analysis.Games.MixedFluxMultiplicity.tensorRep
                ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergentOmega2Cocycle a b)) =
        16
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.EmergentTwoCellTriality.emergent_omega2_realizes_m4
