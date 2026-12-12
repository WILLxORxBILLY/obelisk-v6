import Mathlib
import ObeliskV6.Analysis.Games.MixedFluxMultiplicity
import ObeliskV6.Bridges.EmergentTriality

/-!
# Games — Universal Forcing of Two-Cell Order-3 Triality at `n = 6`

Mathlib (`ObeliskV6.Analysis.Games`). Proves that the maximal mixed-flux multiplicity `m = 4`
(`M_4(ℂ)` in a two-anyon product) at the sharp threshold `n = 6` universally forces a
4-dimensional quotient carrying a symplectic pencil `(ω_g, ω_h, ω_g + ω_h)` and a unique
self-adjoint order-3 triality operator `J` with `J² + J + I = 0` (`J³ = I`), decomposing the
quotient into two coupled 1-cell spaces with two simultaneous Lagrangian subgroups—matching
`ObeliskV6.Bridges.EmergentTriality` from `Obelisk.Distinctions`.

## Main results
1. `maximal_multiplicity_forces_quotient_pencil`:
   For any `T : AltTrilinear 6` and `g, h : ElemAb2 6` reaching `r_g + r_h + r_{g+h} + ℓ = 8`,
   all three ranks equal `2`, `T.radT g = T.radT h = T.radT (g + h) = span {g, h}` of dimension `2`,
   and the 4-dimensional quotient `W := ElemAb2 6 ⧸ (T.radT g ⊓ T.radT h)` carries three
   nondegenerate alternating bilinear forms `ω_g, ω_h, ω_g + ω_h`.
2. `forced_triality_of_symplectic_pencil`:
   On any 4-dimensional `ZMod 2`-space `W` with alternating bilinear forms `ωg, ωh` such that
   `ωg, ωh, ωg + ωh` are all nondegenerate, the unique transfer `J : W →ₗ[ZMod 2] W` with
   `ωg (J x) y = ωh x y` satisfies `J (J x) + J x + x = 0` and `J (J (J x)) = x` for all `x : W`.
3. `exists_canonical_two_cell_basis`:
   Under the same hypotheses, `W` admits a basis `e₁, f₁, e₂ = J e₁, f₂ = J f₁` in which
   `ωg` is the exact two-cell form `χ ⊕ χ`, `J` acts as the triality twist, and
   `span {e₁, e₂}` and `span {f₁, f₂}` are simultaneous 2-dimensional Lagrangian subspaces for all
   three forms `ωg, ωh, ωg + ωh`.
4. `maximal_n6_forces_two_cell_triality`:
   End-to-end combination on `ElemAb2 6 ⧸ (T.radT g ⊓ T.radT h)`.
5. `emergent_omega2_realizes_m4`:
   Joins `ObeliskV6.Bridges.EmergentTriality.omega2` to `MixedFluxMultiplicity.NormalizedCocycle3 6`
   with `m = 4`, `L = 1`, and `dim End(a ⊗ b) = 16`.
-/

namespace ObeliskV6.Analysis.Games.EmergentTwoCellTriality

open ObeliskV6.Analysis.Games.MixedFluxMultiplicity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## 1. Universal `n = 6` quotient pencil -/

lemma zmod2_symm_alt {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ω : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) (halt : ∀ x, ω x x = 0) (x y : W) :
    ω x y = ω y x := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
  rcases zmod2_eq_zero_or_one (ω x y) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (ω y x) with h2 | h2 <;>
    simp_all

private lemma vec_add_self {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (x : W) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

private lemma vec_eq_add_of_sum_zero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {a b c : W} (h : a + b + c = 0) : a = b + c := by
  have h1 := congrArg (· + (b + c)) h
  rw [add_assoc a b c, add_assoc a (b + c) (b + c), vec_add_self, add_zero, zero_add] at h1
  exact h1

lemma radT_le_of_eq {T : AltTrilinear 6} {g h : ElemAb2 6}
    (hsum : T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) +
      Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 6))) = 8) :
    T.rankHalf g = 2 ∧ T.rankHalf h = 2 ∧ T.rankHalf (g + h) = 2 ∧
      Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 6))) = 2 := by
  have h1 := T.rankHalf_spec g
  have h2 := T.rankHalf_spec h
  have h3 := T.rankHalf_spec (g + h)
  have hle1 : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 6))) ≤
      Module.finrank (ZMod 2) (T.radT g) :=
    Submodule.finrank_mono inf_le_left
  have hle2 : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 6))) ≤
      Module.finrank (ZMod 2) (T.radT h) :=
    Submodule.finrank_mono inf_le_right
  have hle3 : T.radT g ⊓ T.radT h ≤ T.radT (g + h) := by
    intro x hx
    rw [T.mem_radT_iff]
    intro y
    rw [T.add_1, (T.mem_radT_iff g x).mp hx.1 y, (T.mem_radT_iff h x).mp hx.2 y, add_zero]
  have hle3' : Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 6))) ≤
      Module.finrank (ZMod 2) (T.radT (g + h)) :=
    Submodule.finrank_mono hle3
  have hrank_le_two : ∀ x : ElemAb2 6, T.rankHalf x ≤ 2 := by
    intro x
    by_cases hx0 : x = 0
    · rw [hx0, T.rankHalf_zero]; omega
    · have hx_mem : x ∈ T.radT x := (T.mem_radT_iff x x).mpr (fun y => T.alt_12 x y)
      have hne : T.radT x ≠ ⊥ := fun hbot => hx0 (by rwa [hbot, Submodule.mem_bot] at hx_mem)
      have hpos : 1 ≤ Module.finrank (ZMod 2) (T.radT x) := Submodule.one_le_finrank_iff.mpr hne
      have hsp := T.rankHalf_spec x
      omega
  have hrg2 := hrank_le_two g
  have hrh2 := hrank_le_two h
  have hrk2 := hrank_le_two (g + h)
  omega

theorem maximal_multiplicity_forces_quotient_pencil (T : AltTrilinear 6) (g h : ElemAb2 6)
    (hsum : T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) +
      Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 6))) = 8) :
    let S : Submodule (ZMod 2) (ElemAb2 6) := T.radT g ⊓ T.radT h
    T.rankHalf g = 2 ∧ T.rankHalf h = 2 ∧ T.rankHalf (g + h) = 2 ∧
      Module.finrank (ZMod 2) S = 2 ∧
      T.radT g = S ∧ T.radT h = S ∧ T.radT (g + h) = S ∧
      g ≠ 0 ∧ h ≠ 0 ∧ g ≠ h ∧
      S = Submodule.span (ZMod 2) {g, h} := by
  intro S
  rcases radT_le_of_eq hsum with ⟨hrg, hrh, hrk, hS⟩
  have hS' : Module.finrank (ZMod 2) S = 2 := hS
  have h1 := T.rankHalf_spec g
  have h2 := T.rankHalf_spec h
  have h3 := T.rankHalf_spec (g + h)
  have hg_dim : Module.finrank (ZMod 2) (T.radT g) = 2 := by omega
  have hh_dim : Module.finrank (ZMod 2) (T.radT h) = 2 := by omega
  have hk_dim : Module.finrank (ZMod 2) (T.radT (g + h)) = 2 := by omega
  have hSg : T.radT g = S := by
    symm
    exact Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  have hSh : T.radT h = S := by
    symm
    exact Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
  have hle3 : S ≤ T.radT (g + h) := by
    intro x hx
    rw [T.mem_radT_iff]
    intro y
    rw [T.add_1, (T.mem_radT_iff g x).mp hx.1 y, (T.mem_radT_iff h x).mp hx.2 y, add_zero]
  have hSk : T.radT (g + h) = S := by
    symm
    exact Submodule.eq_of_le_of_finrank_eq hle3 (by omega)
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, T.rankHalf_zero] at hrg
    omega
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, T.rankHalf_zero] at hrh
    omega
  have hgh : g ≠ h := by
    intro heq
    have h0 : g + h = 0 := by rw [heq]; exact elemAb2_add_self h
    rw [h0, T.rankHalf_zero] at hrk
    omega
  have hg_mem : g ∈ S := by
    rw [← hSg, T.mem_radT_iff]
    intro y
    exact T.alt_12 g y
  have hh_mem : h ∈ S := by
    rw [← hSh, T.mem_radT_iff]
    intro y
    exact T.alt_12 h y
  have hsp_le : Submodule.span (ZMod 2) {g, h} ≤ S :=
    Submodule.span_le.mpr (by
      intro x hx
      rcases hx with rfl | rfl
      · exact hg_mem
      · exact hh_mem)
  have hli : LinearIndependent (ZMod 2) ![g, h] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h01 : c 0 • g + c 1 • h = 0 := by
      simpa [Fin.sum_univ_two] using hc
    rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1
    · intro i; fin_cases i <;> simp [hc0, hc1]
    · exfalso; simp [hc0, hc1] at h01; exact hh0 h01
    · exfalso; simp [hc0, hc1] at h01; exact hg0 h01
    · exfalso
      simp [hc0, hc1] at h01
      have := congrArg (· + h) h01
      simp only [add_assoc, elemAb2_add_self, add_zero, zero_add] at this
      exact hgh this
  have hsp_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g, h}) = 2 := by
    have hrange : Set.range (![g, h] : Fin 2 → ElemAb2 6) = {g, h} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hS_eq : S = Submodule.span (ZMod 2) {g, h} :=
    (Submodule.eq_of_le_of_finrank_eq hsp_le (by omega)).symm
  exact ⟨hrg, hrh, hrk, hS, hSg, hSh, hSk, hg0, hh0, hgh, hS_eq⟩

/-! ## 2. Forced Order-3 Triality on a 4-dimensional symplectic pencil -/

section PencilTriality

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

noncomputable def linearEquiv_of_ker_bot (hdim : Module.finrank (ZMod 2) W = 4)
    (ω : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) (hker : LinearMap.ker ω = ⊥) :
    W ≃ₗ[ZMod 2] Module.Dual (ZMod 2) W := by
  haveI : Module.Finite (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis (ZMod 2) W
  have hdual : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (Module.Dual (ZMod 2) W) :=
    b.toDualEquiv.finrank_eq
  have hinj : Function.Injective ω := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective ω :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdual).mp hinj
  exact LinearEquiv.ofBijective ω ⟨hinj, hsurj⟩

theorem forced_triality_of_symplectic_pencil (hdim : Module.finrank (ZMod 2) W = 4)
    (ωg ωh : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (haltg : ∀ x, ωg x x = 0) (halth : ∀ x, ωh x x = 0)
    (hkerg : LinearMap.ker ωg = ⊥) (hkerh : LinearMap.ker ωh = ⊥)
    (hkergh : LinearMap.ker (ωg + ωh) = ⊥) :
    ∃ J : W →ₗ[ZMod 2] W,
      (∀ x y, ωg (J x) y = ωh x y) ∧
      (∀ x y, ωg x (J y) = ωg (J x) y) ∧
      LinearMap.ker J = ⊥ ∧
      LinearMap.ker (LinearMap.id + J) = ⊥ ∧
      (∀ x, J (J x) + J x + x = 0) ∧
      (∀ x, J (J (J x)) = x) := by
  haveI : Module.Finite (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  let eg := linearEquiv_of_ker_bot hdim ωg hkerg
  let J : W →ₗ[ZMod 2] W := eg.symm.toLinearMap.comp ωh
  have hJ_def : ∀ x y, ωg (J x) y = ωh x y := by
    intro x y
    exact congrArg (fun f : Module.Dual (ZMod 2) W => f y) (eg.apply_symm_apply (ωh x))
  have hJ_sa : ∀ x y, ωg x (J y) = ωg (J x) y := by
    intro x y
    rw [zmod2_symm_alt ωg haltg x (J y), hJ_def y x, zmod2_symm_alt ωh halth y x, ← hJ_def x y]
  have hkerJ : LinearMap.ker J = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have h1 : ωh x = ωh y := by
      ext z
      rw [← hJ_def x z, ← hJ_def y z, hxy]
    exact LinearMap.ker_eq_bot.mp hkerh h1
  have hkerIdJ : LinearMap.ker (LinearMap.id + J) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have h1 : (ωg + ωh) x = (ωg + ωh) y := by
      ext z
      change ωg x z + ωh x z = ωg y z + ωh y z
      rw [← hJ_def x z, ← hJ_def y z, ← LinearMap.add_apply, ← map_add, ← LinearMap.add_apply, ← map_add]
      change ωg (((LinearMap.id : W →ₗ[ZMod 2] W) + J) x) z =
        ωg (((LinearMap.id : W →ₗ[ZMod 2] W) + J) y) z
      rw [hxy]
    exact LinearMap.ker_eq_bot.mp hkergh h1
  have hkerJ_mem : ∀ z : W, J z = 0 → z = 0 := fun z hz => by
    have : z ∈ LinearMap.ker J := hz
    rwa [hkerJ] at this
  have hkerIdJ_mem : ∀ z : W, ((LinearMap.id : W →ₗ[ZMod 2] W) + J) z = 0 → z = 0 := fun z hz => by
    have : z ∈ LinearMap.ker (LinearMap.id + J) := hz
    rwa [hkerIdJ] at this
  have hiso_dim : ∀ U : Submodule (ZMod 2) W,
      (∀ u ∈ U, ∀ v ∈ U, ωg u v = 0) → Module.finrank (ZMod 2) U ≤ 2 := by
    intro U hU
    let res : Module.Dual (ZMod 2) W →ₗ[ZMod 2] Module.Dual (ZMod 2) U :=
      LinearMap.lcomp (ZMod 2) (ZMod 2) U.subtype
    let φ : W →ₗ[ZMod 2] Module.Dual (ZMod 2) U := res.comp ωg
    have hφ_surj : Function.Surjective φ := by
      intro f
      obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
      let g_dual : Module.Dual (ZMod 2) W := f.comp (U.linearProjOfIsCompl V hUV)
      obtain ⟨w, hw⟩ := eg.surjective g_dual
      refine ⟨w, ?_⟩
      ext u
      have h1 : (ωg w) (u : W) = g_dual (u : W) :=
        congrArg (fun l : Module.Dual (ZMod 2) W => l (u : W)) hw
      have h2 : (U.linearProjOfIsCompl V hUV) (u : W) = u := U.linearProjOfIsCompl_apply_left hUV u
      simpa [φ, res, g_dual, h2] using h1
    have hrange : Module.finrank (ZMod 2) (LinearMap.range φ) = Module.finrank (ZMod 2) U := by
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top]
      exact (Module.finBasis (ZMod 2) U).toDualEquiv.finrank_eq.symm
    have hle_ker : U ≤ LinearMap.ker φ := by
      intro u hu
      rw [LinearMap.mem_ker]
      ext v
      exact hU u hu v v.2
    have hker_ge := Submodule.finrank_mono hle_ker
    have hrank_null := LinearMap.finrank_range_add_finrank_ker φ
    omega
  have htri : ∀ x : W, J (J x) + J x + x = 0 := by
    intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    let U := Submodule.span (ZMod 2) {x, J x, J (J x)}
    have hU_iso : ∀ u ∈ U, ∀ v ∈ U, ωg u v = 0 := by
      have hgen : ∀ a ∈ ({x, J x, J (J x)} : Set W),
          ∀ b ∈ ({x, J x, J (J x)} : Set W), ωg a b = 0 := by
        have h01 : ωg x (J x) = 0 := by rw [hJ_sa, hJ_def, halth]
        have h02 : ωg x (J (J x)) = 0 := by rw [hJ_sa, haltg]
        have h12 : ωg (J x) (J (J x)) = 0 := by rw [hJ_sa, hJ_def, halth]
        intro a ha b hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact haltg _
        · exact h01
        · exact h02
        · rw [zmod2_symm_alt ωg haltg]; exact h01
        · exact haltg _
        · exact h12
        · rw [zmod2_symm_alt ωg haltg]; exact h02
        · rw [zmod2_symm_alt ωg haltg]; exact h12
        · exact haltg _
      intro u hu v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro a ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · intro b hb; exact hgen a ha b hb
        · simp
        · intro b₁ b₂ _ _ hb₁ hb₂; simp [map_add, hb₁, hb₂]
        · intro c b _ hb; simp [map_smul, hb]
      · simp
      · intro a₁ a₂ _ _ ha₁ ha₂; simp [map_add, ha₁, ha₂]
      · intro c a _ ha; simp [map_smul, ha]
    have hU_dim := hiso_dim U hU_iso
    have hnot_li : ¬ LinearIndependent (ZMod 2) ![x, J x, J (J x)] := by
      intro hli
      have hrange : Set.range (![x, J x, J (J x)] : Fin 3 → W) = {x, J x, J (J x)} := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
      have h3 : Module.finrank (ZMod 2) U = 3 := by
        rw [show U = Submodule.span (ZMod 2) (Set.range (![x, J x, J (J x)] : Fin 3 → W)) from by rw [hrange]]
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      omega
    rw [Fintype.linearIndependent_iff] at hnot_li
    push_neg at hnot_li
    rcases hnot_li with ⟨c, hc_sum, i₀, hi₀⟩
    have hsum : c 0 • x + c 1 • J x + c 2 • J (J x) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc_sum
    have hnot_all_zero : ¬ (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) := by
      rintro ⟨h0, h1, h2⟩
      fin_cases i₀ <;> contradiction
    rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1 <;>
      rcases zmod2_eq_zero_or_one (c 2) with hc2 | hc2
    · exact absurd ⟨hc0, hc1, hc2⟩ hnot_all_zero
    · exfalso; simp [hc0, hc1, hc2] at hsum
      exact hx0 (hkerJ_mem x (hkerJ_mem (J x) hsum))
    · exfalso; simp [hc0, hc1, hc2] at hsum
      exact hx0 (hkerJ_mem x hsum)
    · exfalso; simp [hc0, hc1, hc2] at hsum
      have h1 : ((LinearMap.id : W →ₗ[ZMod 2] W) + J) (J x) = 0 := by
        simpa [LinearMap.add_apply] using hsum
      exact hx0 (hkerJ_mem x (hkerIdJ_mem (J x) h1))
    · exfalso; simp [hc0, hc1, hc2] at hsum
      exact hx0 hsum
    · exfalso; simp [hc0, hc1, hc2] at hsum
      have hsq : ((LinearMap.id : W →ₗ[ZMod 2] W) + J)
          (((LinearMap.id : W →ₗ[ZMod 2] W) + J) x) = 0 := by
        change x + J x + J (x + J x) = 0
        rw [map_add, ← add_assoc, add_assoc x (J x) (J x), vec_add_self, add_zero]
        exact hsum
      exact hx0 (hkerIdJ_mem x (hkerIdJ_mem (((LinearMap.id : W →ₗ[ZMod 2] W) + J) x) hsq))
    · exfalso; simp [hc0, hc1, hc2] at hsum
      exact hx0 (hkerIdJ_mem x hsum)
    · simp [hc0, hc1, hc2] at hsum; simpa [add_comm, add_left_comm, add_assoc] using hsum
  refine ⟨J, hJ_def, hJ_sa, hkerJ, hkerIdJ, htri, fun x => ?_⟩
  have h1 := htri x
  have h2 := htri (J x)
  have h12 : J (J (J x)) = J (J x) + J x := vec_eq_add_of_sum_zero h2
  rw [h12]
  have h1' := congrArg (· + x) h1
  rwa [add_assoc, vec_add_self, add_zero, zero_add] at h1'

/-! ## 3. Canonical Two-Cell Symplectic Basis & Simultaneous Lagrangians -/

theorem exists_canonical_two_cell_basis (hdim : Module.finrank (ZMod 2) W = 4)
    (ωg ωh : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (haltg : ∀ x, ωg x x = 0) (halth : ∀ x, ωh x x = 0)
    (hkerg : LinearMap.ker ωg = ⊥) (hkerh : LinearMap.ker ωh = ⊥)
    (hkergh : LinearMap.ker (ωg + ωh) = ⊥) :
    ∃ (J : W →ₗ[ZMod 2] W) (e₁ f₁ e₂ f₂ : W),
      e₂ = J e₁ ∧ f₂ = J f₁ ∧
      J e₂ = e₁ + e₂ ∧ J f₂ = f₁ + f₂ ∧
      LinearIndependent (ZMod 2) ![e₁, f₁, e₂, f₂] ∧
      ωg e₁ f₁ = 1 ∧ ωg e₂ f₂ = 1 ∧
      ωg e₁ e₂ = 0 ∧ ωg e₁ f₂ = 0 ∧ ωg f₁ e₂ = 0 ∧ ωg f₁ f₂ = 0 ∧
      (∀ u ∈ Submodule.span (ZMod 2) {e₁, e₂}, ∀ v ∈ Submodule.span (ZMod 2) {e₁, e₂},
        ωg u v = 0 ∧ ωh u v = 0 ∧ (ωg + ωh) u v = 0) ∧
      (∀ u ∈ Submodule.span (ZMod 2) {f₁, f₂}, ∀ v ∈ Submodule.span (ZMod 2) {f₁, f₂},
        ωg u v = 0 ∧ ωh u v = 0 ∧ (ωg + ωh) u v = 0) := by
  rcases forced_triality_of_symplectic_pencil hdim ωg ωh haltg halth hkerg hkerh hkergh with
    ⟨J, hJ_def, hJ_sa, hkerJ, hkerIdJ, htri, _⟩
  have hfin : Module.Finite (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have hne_bot : (⊤ : Submodule (ZMod 2) W) ≠ ⊥ := by
    intro htop
    have := congrArg (fun M : Submodule (ZMod 2) W => Module.finrank (ZMod 2) M) htop
    rw [finrank_top, finrank_bot] at this
    omega
  obtain ⟨e₁, _, he₁⟩ := (Submodule.ne_bot_iff _).mp hne_bot
  let e₂ := J e₁
  have he₂_ne : e₂ ≠ 0 := fun h => he₁ (by
    have : e₁ ∈ LinearMap.ker J := h
    rwa [hkerJ] at this)
  have he₁₂_ne : e₁ + e₂ ≠ 0 := fun h => he₁ (by
    have : e₁ ∈ LinearMap.ker (LinearMap.id + J) := h
    rwa [hkerIdJ] at this)
  have hli12 : LinearIndependent (ZMod 2) ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h01 : c 0 • e₁ + c 1 • e₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1
    · intro i; fin_cases i <;> simp [hc0, hc1]
    · exfalso; simp [hc0, hc1] at h01; exact he₂_ne h01
    · exfalso; simp [hc0, hc1] at h01; exact he₁ h01
    · exfalso; simp [hc0, hc1] at h01; exact he₁₂_ne h01
  let S := Submodule.span (ZMod 2) (Set.range (![e₁, e₂] : Fin 2 → W))
  let bS : Module.Basis (Fin 2) (ZMod 2) S := Module.Basis.span hli12
  let f₀ : S →ₗ[ZMod 2] ZMod 2 := bS.constr (ZMod 2) ![1, 0]
  obtain ⟨V, hSV⟩ := Submodule.exists_isCompl S
  let fW : Module.Dual (ZMod 2) W := f₀.comp (S.linearProjOfIsCompl V hSV)
  have hfe1 : fW e₁ = 1 := by
    have hmem : e₁ ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have hproj : S.linearProjOfIsCompl V hSV e₁ = ⟨e₁, hmem⟩ :=
      S.linearProjOfIsCompl_apply_left hSV ⟨e₁, hmem⟩
    have hb0 : bS 0 = ⟨e₁, hmem⟩ := Module.Basis.span_apply hli12 0
    simp only [fW, LinearMap.comp_apply, hproj, ← hb0, f₀, Module.Basis.constr_basis]
    rfl
  have hfe2 : fW e₂ = 0 := by
    have hmem : e₂ ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hproj : S.linearProjOfIsCompl V hSV e₂ = ⟨e₂, hmem⟩ :=
      S.linearProjOfIsCompl_apply_left hSV ⟨e₂, hmem⟩
    have hb1 : bS 1 = ⟨e₂, hmem⟩ := Module.Basis.span_apply hli12 1
    simp only [fW, LinearMap.comp_apply, hproj, ← hb1, f₀, Module.Basis.constr_basis]
    rfl
  let eg := linearEquiv_of_ker_bot hdim ωg hkerg
  obtain ⟨f₁, hf₁⟩ := eg.surjective fW
  let f₂ := J f₁
  have hωf1 : ∀ w, ωg f₁ w = fW w := fun w =>
    congrArg (fun l : Module.Dual (ZMod 2) W => l w) hf₁
  have he1f1 : ωg e₁ f₁ = 1 := by rw [zmod2_symm_alt ωg haltg, hωf1 e₁, hfe1]
  have hf1e2 : ωg f₁ e₂ = 0 := by rw [hωf1 e₂, hfe2]
  have he2f1 : ωg e₂ f₁ = 0 := by rw [zmod2_symm_alt ωg haltg, hf1e2]
  have he1e2 : ωg e₁ e₂ = 0 := by change ωg e₁ (J e₁) = 0; rw [hJ_sa, hJ_def, halth]
  have he1f2 : ωg e₁ f₂ = 0 := by change ωg e₁ (J f₁) = 0; rw [hJ_sa]; exact he2f1
  have hf1f2 : ωg f₁ f₂ = 0 := by change ωg f₁ (J f₁) = 0; rw [hJ_sa, hJ_def, halth]
  have hJe2 : J e₂ = e₁ + e₂ := by
    have h := htri e₁
    rw [add_assoc, add_comm (J e₁) e₁, ← add_assoc] at h
    exact vec_eq_add_of_sum_zero (by simpa [e₂] using h)
  have hJf2 : J f₂ = f₁ + f₂ := by
    have h := htri f₁
    rw [add_assoc, add_comm (J f₁) f₁, ← add_assoc] at h
    exact vec_eq_add_of_sum_zero (by simpa [f₂] using h)
  have he2f2 : ωg e₂ f₂ = 1 := by
    change ωg e₂ (J f₁) = 1
    rw [hJ_sa, hJe2, map_add, LinearMap.add_apply, he1f1, he2f1, add_zero]
  have hli4 : LinearIndependent (ZMod 2) ![e₁, f₁, e₂, f₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • e₁ + c 1 • f₁ + c 2 • e₂ + c 3 • f₂ = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hc
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun w => ωg w f₁) hsum
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero,
        LinearMap.zero_apply] at h
      rw [he1f1, haltg f₁, he2f1, zmod2_symm_alt ωg haltg f₂ f₁, hf1f2] at h
      simpa using h
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun w => ωg e₁ w) hsum
      simp only [map_add, map_smul, smul_eq_mul, map_zero,
        haltg e₁, he1f1, he1e2, he1f2, mul_one, mul_zero, add_zero, zero_add] at h
      simpa using h
    have hc2 : c 2 = 0 := by
      have h := congrArg (fun w => ωg w f₂) hsum
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero,
        LinearMap.zero_apply] at h
      rw [he1f2, hf1f2, he2f2, haltg f₂] at h
      simpa using h
    have hc3 : c 3 = 0 := by
      have h := congrArg (fun w => ωg e₂ w) hsum
      simp only [map_add, map_smul, smul_eq_mul, map_zero,
        zmod2_symm_alt ωg haltg e₂ e₁, he1e2, he2f1, haltg e₂, he2f2,
        mul_one, mul_zero, add_zero, zero_add] at h
      simpa using h
    intro i; fin_cases i <;> simp [hc0, hc1, hc2, hc3]
  have hiso_pair : ∀ x : W,
      ∀ u ∈ Submodule.span (ZMod 2) {x, J x}, ∀ v ∈ Submodule.span (ZMod 2) {x, J x},
        ωg u v = 0 ∧ ωh u v = 0 ∧ (ωg + ωh) u v = 0 := by
    intro x
    have hxJx : ωg x (J x) = 0 := by rw [hJ_sa, hJ_def, halth]
    have hωh_xJx : ωh x (J x) = 0 := by
      rw [← hJ_def, hJ_sa]
      have ht := htri x
      have hJx2 : J (J x) = x + J x := by
        rw [add_comm x (J x)]
        exact vec_eq_add_of_sum_zero ht
      rw [hJx2, map_add, LinearMap.add_apply, haltg, zmod2_symm_alt ωg haltg (J x) x,
        hxJx, zero_add]
    have hgen : ∀ a ∈ ({x, J x} : Set W), ∀ b ∈ ({x, J x} : Set W),
        ωg a b = 0 ∧ ωh a b = 0 ∧ (ωg + ωh) a b = 0 := by
      intro a ha b hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb]; exact ⟨haltg _, halth _, by simp [haltg, halth]⟩
      · rw [ha, hb]; exact ⟨hxJx, hωh_xJx, by simp [hxJx, hωh_xJx]⟩
      · rw [ha, hb]
        have h1 : ωg (J x) x = 0 := by rw [zmod2_symm_alt ωg haltg (J x) x]; exact hxJx
        have h2 : ωh (J x) x = 0 := by rw [zmod2_symm_alt ωh halth (J x) x]; exact hωh_xJx
        exact ⟨h1, h2, by simp [h1, h2]⟩
      · rw [ha, hb]; exact ⟨haltg _, halth _, by simp [haltg, halth]⟩
    intro u hu v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro a ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · intro b hb; exact hgen a ha b hb
      · simp
      · intro b₁ b₂ _ _ hb₁ hb₂
        simp only [map_add, LinearMap.add_apply, hb₁, hb₂, add_zero, and_self]
      · intro c b _ hb
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb, mul_zero, and_self]
    · simp
    · intro a₁ a₂ _ _ ha₁ ha₂
      simp only [map_add, LinearMap.add_apply, ha₁, ha₂, add_zero, and_self]
    · intro c a _ ha
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ha, mul_zero, and_self]
  exact ⟨J, e₁, f₁, e₂, f₂, rfl, rfl, hJe2, hJf2, hli4,
    he1f1, he2f2, he1e2, he1f2, hf1e2, hf1f2, hiso_pair e₁, hiso_pair f₁⟩

end PencilTriality

/-! ## 4. End-to-End Quotient Triality Theorem at `n = 6` -/

noncomputable def bilinMap (T : AltTrilinear 6) (g : ElemAb2 6) :
    ElemAb2 6 →ₗ[ZMod 2] ElemAb2 6 →ₗ[ZMod 2] ZMod 2 where
  toFun x :=
    { toFun := fun y => T.T g x y
      map_add' := fun y₁ y₂ => T.add_3 g x y₁ y₂
      map_smul' := fun c y => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply, zero_mul]
          have h := T.add_3 g x 0 0; rw [zero_add] at h
          rcases zmod2_eq_zero_or_one (T.T g x 0) with h0 | h1
          · exact h0
          · simp [h1] at h
        · simp }
  map_add' x₁ x₂ := by refine LinearMap.ext fun y => ?_; exact T.add_2 g x₁ x₂ y
  map_smul' c x := by
    refine LinearMap.ext fun y => ?_
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, LinearMap.zero_apply, RingHom.id_apply, zero_mul]
      have h := T.add_2 g 0 0 y; rw [zero_add] at h
      rcases zmod2_eq_zero_or_one (T.T g 0 y) with h0 | h1
      · exact h0
      · simp [h1] at h
    · simp

noncomputable def quotientBilin (T : AltTrilinear 6) (g : ElemAb2 6)
    (S : Submodule (ZMod 2) (ElemAb2 6)) (hS : S ≤ T.radT g) :
    (ElemAb2 6 ⧸ S) →ₗ[ZMod 2] (ElemAb2 6 ⧸ S) →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ S
    (LinearMap.flip (Submodule.liftQ S (LinearMap.flip (bilinMap T g)) (by
      intro x hx
      refine LinearMap.ext fun y => ?_
      have hxy := (T.mem_radT_iff g x).mp (hS hx) y
      rw [T.skew_23 g x y] at hxy
      simpa [bilinMap] using hxy)))
    (by
      intro x hx
      refine LinearMap.ext fun q => ?_
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective S q
      have hxy := (T.mem_radT_iff g x).mp (hS hx) y
      simpa [bilinMap] using hxy)

theorem maximal_n6_forces_two_cell_triality (T : AltTrilinear 6) (g h : ElemAb2 6)
    (hsum : T.rankHalf g + T.rankHalf h + T.rankHalf (g + h) +
      Module.finrank (ZMod 2) ((T.radT g ⊓ T.radT h : Submodule (ZMod 2) (ElemAb2 6))) = 8) :
    let S : Submodule (ZMod 2) (ElemAb2 6) := T.radT g ⊓ T.radT h
    ∃ (J : (ElemAb2 6 ⧸ S) →ₗ[ZMod 2] (ElemAb2 6 ⧸ S))
      (e₁ f₁ e₂ f₂ : ElemAb2 6 ⧸ S),
      e₂ = J e₁ ∧ f₂ = J f₁ ∧
      J e₂ = e₁ + e₂ ∧ J f₂ = f₁ + f₂ ∧
      LinearIndependent (ZMod 2) ![e₁, f₁, e₂, f₂] := by
  intro S
  have hq := maximal_multiplicity_forces_quotient_pencil T g h hsum
  rcases hq with ⟨hrg, hrh, hrk, hSdim, hSg, hSh, hSk, _, _, _, _⟩
  have hWdim : Module.finrank (ZMod 2) (ElemAb2 6 ⧸ S) = 4 := by
    have hfin := Submodule.finrank_quotient_add_finrank S
    have h6 : Module.finrank (ZMod 2) (ElemAb2 6) = 6 := by simp [ElemAb2]
    have hSdim' : Module.finrank (ZMod 2) S = 2 := hSdim
    omega
  let ωg := quotientBilin T g S (by rw [hSg])
  let ωh := quotientBilin T h S (by rw [hSh])
  have haltg : ∀ x, ωg x x = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    exact T.alt_23 g x
  have halth : ∀ x, ωh x x = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    exact T.alt_23 h x
  have hkerg : LinearMap.ker ωg = ⊥ := by
    rw [eq_bot_iff]
    intro q hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    change x ∈ T.radT g ⊓ T.radT h
    rw [← hSg, T.mem_radT_iff]
    intro y
    exact congrArg (fun f : (ElemAb2 6 ⧸ S) →ₗ[ZMod 2] ZMod 2 => f (Submodule.Quotient.mk y)) hx
  have hkerh : LinearMap.ker ωh = ⊥ := by
    rw [eq_bot_iff]
    intro q hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    change x ∈ T.radT g ⊓ T.radT h
    rw [← hSh, T.mem_radT_iff]
    intro y
    exact congrArg (fun f : (ElemAb2 6 ⧸ S) →ₗ[ZMod 2] ZMod 2 => f (Submodule.Quotient.mk y)) hx
  have hkergh : LinearMap.ker (ωg + ωh) = ⊥ := by
    rw [eq_bot_iff]
    intro q hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    change x ∈ T.radT g ⊓ T.radT h
    rw [← hSk, T.mem_radT_iff]
    intro y
    have hxy := congrArg (fun f : (ElemAb2 6 ⧸ S) →ₗ[ZMod 2] ZMod 2 => f (Submodule.Quotient.mk y)) hx
    rw [T.add_1 g h x y]
    exact hxy
  rcases exists_canonical_two_cell_basis hWdim ωg ωh haltg halth hkerg hkerh hkergh with
    ⟨J, e₁, f₁, e₂, f₂, he2, hf2, hJe2, hJf2, hli4, _⟩
  exact ⟨J, e₁, f₁, e₂, f₂, he2, hf2, hJe2, hJf2, hli4⟩

/-! ## 5. Join from `EmergentTriality.omega2` to `n6_witness_m4_end_dim` -/

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0
private def zmod2ToBool (z : ZMod 2) : Bool := decide (z = 1)

private lemma zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

private lemma boolToZMod2_add (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private def ofElemAb6 (x : ElemAb2 6) : ObeliskV6.Bridges.EmergentTriality.G2 :=
  ((zmod2ToBool (x 0), zmod2ToBool (x 1)),
    ((zmod2ToBool (x 2), zmod2ToBool (x 3)), (zmod2ToBool (x 4), zmod2ToBool (x 5))))

private lemma zmod2ToBool_add (a b : ZMod 2) :
    zmod2ToBool (a + b) = xor (zmod2ToBool a) (zmod2ToBool b) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma ofElemAb6_add (x y : ElemAb2 6) :
    ofElemAb6 (x + y) = ObeliskV6.Bridges.EmergentTriality.add2 (ofElemAb6 x) (ofElemAb6 y) := by
  simp only [ofElemAb6, ObeliskV6.Bridges.EmergentTriality.add2,
    ObeliskV6.Bridges.EmergentTriality.addW2, ObeliskV6.Cocycles.Z2xZ2.add,
    Pi.add_apply, zmod2ToBool_add]

private noncomputable def pm1 (b : Bool) : ℂ := if b then -1 else 1

private lemma pm1_unit_mod (b : Bool) : pm1 b * star (pm1 b) = 1 := by
  cases b <;> simp [pm1]

private lemma pm1_xor (a b : Bool) : pm1 (xor a b) = pm1 a * pm1 b := by
  cases a <;> cases b <;> norm_num [pm1]

noncomputable def emergentOmega2Cocycle : NormalizedCocycle3 6 where
  ω a b c := pm1 (ObeliskV6.Bridges.EmergentTriality.omega2 (ofElemAb6 a) (ofElemAb6 b) (ofElemAb6 c))
  unit_mod a b c := pm1_unit_mod _
  cocycle a b c d := by
    have hcoc := ObeliskV6.Bridges.EmergentTriality.omega2_cocycle
      (ofElemAb6 a) (ofElemAb6 b) (ofElemAb6 c) (ofElemAb6 d)
    simp only [ObeliskV6.Bridges.EmergentTriality.d4B2] at hcoc
    have hpm : pm1 (xor (xor (xor (xor
        (ObeliskV6.Bridges.EmergentTriality.omega2 (ofElemAb6 b) (ofElemAb6 c) (ofElemAb6 d))
        (ObeliskV6.Bridges.EmergentTriality.omega2
          (ObeliskV6.Bridges.EmergentTriality.add2 (ofElemAb6 a) (ofElemAb6 b)) (ofElemAb6 c) (ofElemAb6 d)))
        (ObeliskV6.Bridges.EmergentTriality.omega2 (ofElemAb6 a)
          (ObeliskV6.Bridges.EmergentTriality.add2 (ofElemAb6 b) (ofElemAb6 c)) (ofElemAb6 d)))
        (ObeliskV6.Bridges.EmergentTriality.omega2 (ofElemAb6 a) (ofElemAb6 b)
          (ObeliskV6.Bridges.EmergentTriality.add2 (ofElemAb6 c) (ofElemAb6 d))))
        (ObeliskV6.Bridges.EmergentTriality.omega2 (ofElemAb6 a) (ofElemAb6 b) (ofElemAb6 c))) = 1 := by
      rw [hcoc]; rfl
    simp only [pm1_xor] at hpm
    simp only [ofElemAb6_add]
    have hne : ∀ x : Bool, pm1 x ≠ 0 := by intro x; cases x <;> norm_num [pm1]
    have hsq : ∀ x : Bool, pm1 x * pm1 x = 1 := by intro x; cases x <;> norm_num [pm1]
    -- Multiply by the two denominators
    have halg : ∀ p q r s t : ℂ,
        q * q = 1 → s * s = 1 → p * q * r * s * t = 1 → p * r * t = q * s := by
      intro p q r s t hq hs hprod
      calc p * r * t = (p * q * r * s * t) * q * s := by
            calc p * r * t = p * r * t * (q * q) * (s * s) := by rw [hq, hs, mul_one, mul_one]
              _ = (p * q * r * s * t) * q * s := by ring
        _ = q * s := by rw [hprod, one_mul]
    exact halg _ _ _ _ _ (hsq _) (hsq _) hpm
  norm_left b c := by
    simp [ofElemAb6, zmod2ToBool, ObeliskV6.Bridges.EmergentTriality.omega2, pm1]
  norm_mid a c := by
    simp [ofElemAb6, zmod2ToBool, ObeliskV6.Bridges.EmergentTriality.omega2,
      ObeliskV6.Bridges.EmergentTriality.bP, ObeliskV6.Bridges.EmergentTriality.bQ, pm1]
  norm_right a b := by
    simp [ofElemAb6, zmod2ToBool, ObeliskV6.Bridges.EmergentTriality.omega2,
      ObeliskV6.Bridges.EmergentTriality.bP, ObeliskV6.Bridges.EmergentTriality.bQ, pm1]

private def toElemAb6 (w : ObeliskV6.Bridges.EmergentTriality.G2) : ElemAb2 6 :=
  ![boolToZMod2 w.1.1, boolToZMod2 w.1.2,
    boolToZMod2 w.2.1.1, boolToZMod2 w.2.1.2, boolToZMod2 w.2.2.1, boolToZMod2 w.2.2.2]

private lemma ofElemAb6_toElemAb6 (w : ObeliskV6.Bridges.EmergentTriality.G2) :
    ofElemAb6 (toElemAb6 w) = w := by
  rcases w with ⟨⟨a, b⟩, ⟨⟨c, d⟩, ⟨e, f⟩⟩⟩
  simp [ofElemAb6, toElemAb6, zmod2ToBool_boolToZMod2]

private lemma bP_zero_left (v : ObeliskV6.Bridges.EmergentTriality.W2) :
    ObeliskV6.Bridges.EmergentTriality.bP ObeliskV6.Bridges.EmergentTriality.zeroW2 v = false := by
  simp [ObeliskV6.Bridges.EmergentTriality.bP, ObeliskV6.Bridges.EmergentTriality.zeroW2,
    ObeliskV6.Cocycles.Z2xZ2.zero]

private lemma bP_zero_right (u : ObeliskV6.Bridges.EmergentTriality.W2) :
    ObeliskV6.Bridges.EmergentTriality.bP u ObeliskV6.Bridges.EmergentTriality.zeroW2 = false := by
  simp [ObeliskV6.Bridges.EmergentTriality.bP, ObeliskV6.Bridges.EmergentTriality.zeroW2,
    ObeliskV6.Cocycles.Z2xZ2.zero]

private lemma bQ_zero_left (v : ObeliskV6.Bridges.EmergentTriality.W2) :
    ObeliskV6.Bridges.EmergentTriality.bQ ObeliskV6.Bridges.EmergentTriality.zeroW2 v = false := by
  simp [ObeliskV6.Bridges.EmergentTriality.bQ, ObeliskV6.Bridges.EmergentTriality.zeroW2,
    ObeliskV6.Cocycles.Z2xZ2.zero]

private lemma bQ_zero_right (u : ObeliskV6.Bridges.EmergentTriality.W2) :
    ObeliskV6.Bridges.EmergentTriality.bQ u ObeliskV6.Bridges.EmergentTriality.zeroW2 = false := by
  simp [ObeliskV6.Bridges.EmergentTriality.bQ, ObeliskV6.Bridges.EmergentTriality.zeroW2,
    ObeliskV6.Cocycles.Z2xZ2.zero]

private lemma B_emergent_of_zeroW2 {g : ElemAb2 6}
    (hg : (ofElemAb6 g).2 = ObeliskV6.Bridges.EmergentTriality.zeroW2) (x y : ElemAb2 6) :
    B emergentOmega2Cocycle g x y =
      pm1 (xor
        (if (ofElemAb6 g).1.1 then
          ObeliskV6.Bridges.EmergentTriality.P2 (ofElemAb6 x).2 (ofElemAb6 y).2 else false)
        (if (ofElemAb6 g).1.2 then
          ObeliskV6.Bridges.EmergentTriality.Q2 (ofElemAb6 x).2 (ofElemAb6 y).2 else false)) := by
  unfold B alpha emergentOmega2Cocycle
  dsimp only
  have hpm_false : pm1 false = 1 := rfl
  simp only [ObeliskV6.Bridges.EmergentTriality.omega2, hg, bP_zero_left, bP_zero_right,
    bQ_zero_left, bQ_zero_right, Bool.and_false, Bool.xor_self, hpm_false]
  have hinv : ∀ b : Bool, (pm1 b)⁻¹ = pm1 b := by intro b; cases b <;> norm_num [pm1]
  simp only [inv_one, mul_one, hinv, ← pm1_xor]
  congr 1
  rw [← ObeliskV6.Bridges.EmergentTriality.bP_comm_eq_P2,
    ← ObeliskV6.Bridges.EmergentTriality.bQ_comm_eq_Q2]
  cases (ofElemAb6 g).1.1 <;> cases (ofElemAb6 g).1.2 <;>
    cases ObeliskV6.Bridges.EmergentTriality.bP (ofElemAb6 x).2 (ofElemAb6 y).2 <;>
    cases ObeliskV6.Bridges.EmergentTriality.bP (ofElemAb6 y).2 (ofElemAb6 x).2 <;>
    cases ObeliskV6.Bridges.EmergentTriality.bQ (ofElemAb6 x).2 (ofElemAb6 y).2 <;>
    cases ObeliskV6.Bridges.EmergentTriality.bQ (ofElemAb6 y).2 (ofElemAb6 x).2 <;> rfl

private lemma pm1_eq_one_iff (b : Bool) : pm1 b = 1 ↔ b = false := by
  cases b <;> norm_num [pm1]

private lemma ofElemAb6_g0 :
    ofElemAb6 (Pi.single 0 (1 : ZMod 2)) = ((true, false), ObeliskV6.Bridges.EmergentTriality.zeroW2) := by
  decide

private lemma ofElemAb6_h0 :
    ofElemAb6 (Pi.single 1 (1 : ZMod 2)) = ((false, true), ObeliskV6.Bridges.EmergentTriality.zeroW2) := by
  decide

private lemma ofElemAb6_gh0 :
    ofElemAb6 (Pi.single 0 (1 : ZMod 2) + Pi.single 1 (1 : ZMod 2)) =
      ((true, true), ObeliskV6.Bridges.EmergentTriality.zeroW2) := by
  decide

theorem emergent_omega2_realizes_m4
    {ιa ιb : Type} [Fintype ιa] [DecidableEq ιa] [Nonempty ιa]
    [Fintype ιb] [DecidableEq ιb] [Nonempty ιb]
    (a : ProjRep emergentOmega2Cocycle (Pi.single 0 1) ιa)
    (b : ProjRep emergentOmega2Cocycle (Pi.single 1 1) ιb)
    (ha : IsIrreducible emergentOmega2Cocycle a)
    (hb : IsIrreducible emergentOmega2Cocycle b) :
    Fintype.card ιa = 4 ∧ Fintype.card ιb = 4 ∧
    Module.finrank ℂ (EndSpace emergentOmega2Cocycle (tensorRep emergentOmega2Cocycle a b)) = 16 := by
  have heq_set : ∀ (g : ElemAb2 6) (hg : (ofElemAb6 g).2 = ObeliskV6.Bridges.EmergentTriality.zeroW2)
      (hnd : ∀ u : ObeliskV6.Bridges.EmergentTriality.W2,
        u ≠ ObeliskV6.Bridges.EmergentTriality.zeroW2 →
        ∃ v : ObeliskV6.Bridges.EmergentTriality.W2,
          xor (if (ofElemAb6 g).1.1 then ObeliskV6.Bridges.EmergentTriality.P2 u v else false)
              (if (ofElemAb6 g).1.2 then ObeliskV6.Bridges.EmergentTriality.Q2 u v else false) = true),
      (rad emergentOmega2Cocycle g : Set (ElemAb2 6)) =
        { x : ElemAb2 6 | (ofElemAb6 x).2 = ObeliskV6.Bridges.EmergentTriality.zeroW2 } := by
    intro g hg hnd
    ext x
    simp only [SetLike.mem_coe, mem_rad_iff, Set.mem_setOf_eq, B_emergent_of_zeroW2 hg, pm1_eq_one_iff]
    constructor
    · intro hx
      by_contra hne
      obtain ⟨v, hv⟩ := hnd _ hne
      have hxy := hx (toElemAb6 ((false, false), v))
      have hv2 : (ofElemAb6 (toElemAb6 ((false, false), v))).2 = v := by
        rw [ofElemAb6_toElemAb6]
      rw [hv2, hv] at hxy
      exact Bool.false_ne_true hxy.symm
    · intro hx y
      rw [hx]
      cases (ofElemAb6 g).1.1 <;> cases (ofElemAb6 g).1.2 <;>
        simp [ObeliskV6.Bridges.EmergentTriality.P2, ObeliskV6.Bridges.EmergentTriality.Q2,
          ObeliskV6.Bridges.EmergentTriality.J2, ObeliskV6.Bridges.EmergentTriality.zeroW2,
          ObeliskV6.Bridges.RefinementTable.chiB, ObeliskV6.Bridges.DistinctionGroup.dIs,
          ObeliskV6.Cocycles.Z2xZ2.zero, ObeliskV6.Cocycles.Z2xZ2.add]
  have hrad_g : (rad emergentOmega2Cocycle (Pi.single 0 1) : Set (ElemAb2 6)) =
      { x : ElemAb2 6 | (ofElemAb6 x).2 = ObeliskV6.Bridges.EmergentTriality.zeroW2 } := by
    apply heq_set _ (by rw [ofElemAb6_g0])
    intro u hu
    rw [ofElemAb6_g0]
    simpa using ObeliskV6.Bridges.EmergentTriality.P2_nondegenerate u hu
  have hrad_h : (rad emergentOmega2Cocycle (Pi.single 1 1) : Set (ElemAb2 6)) =
      { x : ElemAb2 6 | (ofElemAb6 x).2 = ObeliskV6.Bridges.EmergentTriality.zeroW2 } := by
    apply heq_set _ (by rw [ofElemAb6_h0])
    intro u hu
    rw [ofElemAb6_h0]
    simpa using ObeliskV6.Bridges.EmergentTriality.Q2_nondegenerate u hu
  have hrad_gh : (rad emergentOmega2Cocycle (Pi.single 0 1 + Pi.single 1 1) : Set (ElemAb2 6)) =
      { x : ElemAb2 6 | (ofElemAb6 x).2 = ObeliskV6.Bridges.EmergentTriality.zeroW2 } := by
    apply heq_set _ (by rw [ofElemAb6_gh0])
    intro u hu
    rw [ofElemAb6_gh0]
    simpa [ObeliskV6.Bridges.EmergentTriality.R2] using
      ObeliskV6.Bridges.EmergentTriality.R2_nondegenerate u hu
  have hcard_target : Fintype.card { x : ElemAb2 6 //
      (ofElemAb6 x).2 = ObeliskV6.Bridges.EmergentTriality.zeroW2 } = 4 := by
    let e : { x : ElemAb2 6 // (ofElemAb6 x).2 = ObeliskV6.Bridges.EmergentTriality.zeroW2 } ≃
        ElemAb2 2 :=
      { toFun := fun x => ![x.1 0, x.1 1]
        invFun := fun y => ⟨![y 0, y 1, 0, 0, 0, 0], by
          simp [ofElemAb6, zmod2ToBool, ObeliskV6.Bridges.EmergentTriality.zeroW2,
            ObeliskV6.Cocycles.Z2xZ2.zero]⟩
        left_inv := fun ⟨x, hx⟩ => by
          ext i
          fin_cases i
          · rfl
          · rfl
          · have h2 : zmod2ToBool (x 2) = false := congrArg (fun w => w.1.1) hx
            rcases zmod2_eq_zero_or_one (x 2) with h0 | h1
            · simp [h0]
            · rw [h1] at h2; exact absurd h2 (by decide)
          · have h3 : zmod2ToBool (x 3) = false := congrArg (fun w => w.1.2) hx
            rcases zmod2_eq_zero_or_one (x 3) with h0 | h1
            · simp [h0]
            · rw [h1] at h3; exact absurd h3 (by decide)
          · have h4 : zmod2ToBool (x 4) = false := congrArg (fun w => w.2.1) hx
            rcases zmod2_eq_zero_or_one (x 4) with h0 | h1
            · simp [h0]
            · rw [h1] at h4; exact absurd h4 (by decide)
          · have h5 : zmod2ToBool (x 5) = false := congrArg (fun w => w.2.2) hx
            rcases zmod2_eq_zero_or_one (x 5) with h0 | h1
            · simp [h0]
            · rw [h1] at h5; exact absurd h5 (by decide)
        right_inv := fun y => by ext i; fin_cases i <;> rfl }
    rw [Fintype.card_congr e]
    simp [ElemAb2]
  have hcg : Fintype.card (rad emergentOmega2Cocycle (Pi.single 0 1)) = 4 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [← SetLike.mem_coe, hrad_g]))]
    exact hcard_target
  have hch : Fintype.card (rad emergentOmega2Cocycle (Pi.single 1 1)) = 4 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [← SetLike.mem_coe, hrad_h]))]
    exact hcard_target
  have hck : Fintype.card (rad emergentOmega2Cocycle (Pi.single 0 1 + Pi.single 1 1)) = 4 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [← SetLike.mem_coe, hrad_gh]))]
    exact hcard_target
  have hinf : (rad emergentOmega2Cocycle (Pi.single 0 1) ⊓ rad emergentOmega2Cocycle (Pi.single 1 1) :
      Submodule (ZMod 2) (ElemAb2 6)) = rad emergentOmega2Cocycle (Pi.single 0 1) := by
    ext x
    have hx : x ∈ (rad emergentOmega2Cocycle (Pi.single 0 1) : Set (ElemAb2 6)) ↔
        x ∈ (rad emergentOmega2Cocycle (Pi.single 1 1) : Set (ElemAb2 6)) := by
      rw [hrad_g, hrad_h]
    exact ⟨fun h => h.1, fun h => ⟨h, hx.mp h⟩⟩
  have hra := irred_card_sq_mul_rad emergentOmega2Cocycle a ha
  have hrb := irred_card_sq_mul_rad emergentOmega2Cocycle b hb
  rw [hcg] at hra
  rw [hch] at hrb
  have hca : Fintype.card ιa = 2 ^ 2 := by nlinarith
  have hcb : Fintype.card ιb = 2 ^ 2 := by nlinarith
  have hrk : (2 ^ 2) ^ 2 * Fintype.card (rad emergentOmega2Cocycle (Pi.single 0 1 + Pi.single 1 1)) = 2 ^ 6 := by
    rw [hck]; norm_num
  have hres := mixed_flux_end_dim_and_summands emergentOmega2Cocycle a b ha hb 2 2 2 hca hcb hrk
  have hℓ : Module.finrank (ZMod 2) ((rad emergentOmega2Cocycle (Pi.single 0 1) ⊓
      rad emergentOmega2Cocycle (Pi.single 1 1) : Submodule (ZMod 2) (ElemAb2 6))) = 2 := by
    rw [hinf]
    have hc4 := hcg
    rw [card_submodule_zmod2] at hc4
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by simpa using hc4)
  refine ⟨by simpa using hca, by simpa using hcb, ?_⟩
  rw [hres.2.2.1, hℓ]
  norm_num

end ObeliskV6.Analysis.Games.EmergentTwoCellTriality

