import ObeliskV6.Analysis.Substrate.Metric

/-!
# Special automorphisms, dimension forcing, and trace extraction for quadratic field laws

Declared structure (building on `ObeliskV6/Analysis/Substrate/{Quadratic,Form,FormalReality,Metric}`):
a real module `E` equipped with `J : QuadraticLaw E` (or the weaker pure subspace law
`S : SubspaceQuadraticLaw E` assuming only `e ≠ 0` and `∀ x, ∃ a b : ℝ, x² = a • x + b • e`).

Main theorems proved here (Mathlib-enabled in `ObeliskV6/Analysis/`, standard 3 axioms only):
1. `autOneEquivSpecialOrth`: for finite-dimensional `E`, the special automorphism group `Aut₁(J)`
   (`det = 1` algebra automorphisms) is isomorphic as a group to `SO(ker τ)` for the induced
   symmetric bilinear form `form J`.
2. `finrank_traceKer_eq_two_of_autOne_nontrivial_abelian` and
   `finrank_eq_three_of_autOne_nontrivial_abelian`: if `E` is finite-dimensional, `FormallyReal J`,
   and `Aut₁(J)` is nontrivial and abelian, then `dim(ker τ) = 2` and `dim E = 3`.
   *Scope note:* assuming `Aut₁(J)` is **abelian** selects `SO(2)` (the 2D real rebit disk,
   `dim E = 3`, jointly witnessed in `OperationalWitness.disk_reconstructs_with_autOne`) and
   excludes the 3D complex qubit Bloch ball (`dim(ker τ) = 3`, `dim E = 4`, non-abelian `SO(3)`).
3. `trace_leftMul`: for finite-dimensional `E`, `LinearMap.trace ℝ E (leftMul J x) = dim E · τ(x)`.
4. `SubspaceQuadraticLaw.toQuadraticLaw` and `SubspaceQuadraticLaw.trace_eq_normalized_leftMul_trace`:
   from the pure subspace condition `∀ x, ∃ a b : ℝ, x² = a • x + b • e` with `e ≠ 0` alone (no
   `trace` or `norm` postulated), polarization constructs a canonical `QuadraticLaw E` in any
   dimension, whose trace equals `Tr(L_x) / dim E` in finite dimensions.
-/

namespace Obelisk.Substrate

open Module

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (J : QuadraticLaw E)

/-- Trace kernel of a quadratic law. -/
abbrev traceKer : Submodule ℝ E := LinearMap.ker J.trace

lemma mul_unit_smul (c : ℝ) (x : E) : J.mul (c • J.e) x = c • x := by
  rw [J.mul_smul, J.mul_e]

lemma mul_expand (x y : E) :
    J.mul x y =
      (J.trace x * J.trace y + form J (horizontal J x) (horizontal J y)) • J.e +
        J.trace x • horizontal J y + J.trace y • horizontal J x := by
  set tx := J.trace x
  set ty := J.trace y
  set hx := horizontal J x
  set hy := horizontal J y
  have hx' : x = tx • J.e + hx := by
    simp [horizontal, tx, hx]
  have hy' : y = ty • J.e + hy := by
    simp [horizontal, ty, hy]
  have hxh : J.trace hx = 0 := trace_horizontal J x
  have hyh : J.trace hy = 0 := trace_horizontal J y
  calc
    J.mul x y = J.mul (tx • J.e + hx) (ty • J.e + hy) := by rw [hx', hy']
    _ = J.mul (tx • J.e) (ty • J.e) + J.mul (tx • J.e) hy +
          J.mul hx (ty • J.e) + J.mul hx hy := by
      simp [QuadraticLaw.mul_add, mul_add_right]
      abel
    _ = (tx * ty) • J.e + tx • hy + ty • hx + J.mul hx hy := by
      have h1 : J.mul (tx • J.e) (ty • J.e) = (tx * ty) • J.e := by
        rw [mul_unit_smul, smul_smul]
      have h2 : J.mul (tx • J.e) hy = tx • hy := mul_unit_smul J tx hy
      have h3 : J.mul hx (ty • J.e) = ty • hx := by
        rw [mul_smul_right, J.mul_comm, J.mul_e]
      rw [h1, h2, h3]
    _ = (tx * ty) • J.e + tx • hy + ty • hx + (form J hx hy) • J.e := by
      rw [mul_eq_beta_of_trace_zero J hx hy hxh hyh, form_eq_beta]
    _ = (tx * ty + form J hx hy) • J.e + tx • hy + ty • hx := by
      rw [add_smul]
      abel

lemma trace_mul (x y : E) :
    J.trace (J.mul x y) =
      J.trace x * J.trace y + form J (horizontal J x) (horizontal J y) := by
  rw [mul_expand]
  simp [map_add, map_smul, QuadraticLaw.trace_e, trace_horizontal]

private lemma horizontal_mul_eq (x y : E) :
    horizontal J (J.mul x y) =
      J.trace x • horizontal J y + J.trace y • horizontal J x := by
  rw [mul_expand]
  simp [horizontal_add, horizontal_smul, horizontal_e, horizontal_horizontal]

/-- Algebra automorphism: a linear equivalence preserving the product and the unit. -/
def IsAut (f : E ≃ₗ[ℝ] E) : Prop :=
  (∀ x y, f (J.mul x y) = J.mul (f x) (f y)) ∧ f J.e = J.e

/-- Special automorphism: an algebra automorphism of determinant one. -/
def IsAutOne (f : E ≃ₗ[ℝ] E) : Prop :=
  IsAut J f ∧ LinearMap.det (f : E →ₗ[ℝ] E) = 1

lemma IsAut.symm {f : E ≃ₗ[ℝ] E} (hf : IsAut J f) : IsAut J f.symm := by
  refine ⟨?_, ?_⟩
  · intro x y
    have h := hf.1 (f.symm x) (f.symm y)
    apply_fun f.symm at h
    simpa using h.symm
  · have h := hf.2
    apply_fun f.symm at h
    simpa using h.symm

lemma IsAutOne.isAut {f : E ≃ₗ[ℝ] E} (hf : IsAutOne J f) : IsAut J f := hf.1

lemma det_symm_of_det_one {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : M ≃ₗ[ℝ] M) (hf : LinearMap.det (f : M →ₗ[ℝ] M) = 1) :
    LinearMap.det (f.symm : M →ₗ[ℝ] M) = 1 := by
  have hcomp : ((f.symm : M →ₗ[ℝ] M).comp (f : M →ₗ[ℝ] M)) = LinearMap.id := by
    ext x
    simp
  have hdet := LinearMap.det_comp (f.symm : M →ₗ[ℝ] M) (f : M →ₗ[ℝ] M)
  rw [hcomp, LinearMap.det_id, hf, mul_one] at hdet
  exact hdet.symm

/-- Algebra automorphisms of a quadratic law. -/
def autSubgroup : Subgroup (E ≃ₗ[ℝ] E) where
  carrier := {f | IsAut J f}
  one_mem' := ⟨fun x y => by simp, by simp⟩
  mul_mem' {f g} hf hg := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp only [mul_apply_eq_comp, hf.1, hg.1]
    · simp only [mul_apply_eq_comp, hf.2, hg.2]
  inv_mem' {f} hf := IsAut.symm J hf

/-- Special automorphisms: determinant one. -/
def autOneSubgroup : Subgroup (E ≃ₗ[ℝ] E) where
  carrier := {f | IsAutOne J f}
  one_mem' := by
    refine ⟨Subgroup.one_mem (autSubgroup J), ?_⟩
    simp
  mul_mem' {f g} hf hg := by
    refine ⟨Subgroup.mul_mem (autSubgroup J) hf.1 hg.1, ?_⟩
    rw [LinearEquiv.coe_toLinearMap_mul, map_mul, hf.2, hg.2, mul_one]
  inv_mem' {f} hf := by
    refine ⟨Subgroup.inv_mem (autSubgroup J) hf.1, det_symm_of_det_one f hf.2⟩

lemma aut_trace_eq {f : E ≃ₗ[ℝ] E} (hf : IsAut J f) (x : E) :
    J.trace (f x) = J.trace x := by
  have hmul : J.mul (f x) (f x) = f (J.mul x x) := (hf.1 x x).symm
  rw [J.square, J.square] at hmul
  have hpush : f (2 • (J.trace x • x) - J.norm x • J.e) =
      2 • (J.trace x • f x) - J.norm x • J.e := by
    simp [map_sub, map_smul, hf.2]
  rw [hpush] at hmul
  have hhoriz (c : ℝ) (q : ℝ) :
      horizontal J (2 • (c • f x) - q • J.e) = (2 * c) • horizontal J (f x) := by
    rw [horizontal_sub, horizontal_smul, horizontal_e, smul_zero, sub_zero, two_smul,
      horizontal_add, horizontal_smul]
    module
  have hlin := congrArg (horizontal J) hmul
  rw [hhoriz, hhoriz] at hlin
  have hdiff : (2 * (J.trace x - J.trace (f x))) • horizontal J (f x) = 0 := by
    have hsub : ((2 * J.trace x) - (2 * J.trace (f x))) • horizontal J (f x) = 0 := by
      rw [sub_smul, hlin, sub_self]
    convert hsub using 1
    ring_nf
  by_cases hh : horizontal J (f x) = 0
  · have hfx : f x = J.trace (f x) • J.e := by
      rw [← sub_eq_zero]
      simpa [horizontal] using hh
    have hse : f.symm J.e = J.e := by
      have h := congrArg f.symm hf.2
      simp only [LinearEquiv.symm_apply_apply] at h
      exact h.symm
    have hx : x = J.trace (f x) • J.e := by
      apply_fun f.symm at hfx
      simpa [hse] using hfx
    conv_rhs => rw [hx]
    rw [map_smul, QuadraticLaw.trace_e, smul_eq_mul, mul_one]
  · have hcoef : 2 * (J.trace x - J.trace (f x)) = 0 := by
      rcases smul_eq_zero.mp hdiff with h0 | h0
      · exact h0
      · exact (hh h0).elim
    have hdelta : J.trace x - J.trace (f x) = 0 := by
      rcases mul_eq_zero.mp hcoef with h0 | h0
      · exact (two_ne_zero h0).elim
      · exact h0
    exact (sub_eq_zero.mp hdelta).symm

lemma aut_horizontal {f : E ≃ₗ[ℝ] E} (hf : IsAut J f) (x : E) :
    horizontal J (f x) = f (horizontal J x) := by
  simp [horizontal, map_sub, map_smul, aut_trace_eq J hf, hf.2]

lemma aut_preserves_ker {f : E ≃ₗ[ℝ] E} (hf : IsAut J f) {u : E} (hu : J.trace u = 0) :
    J.trace (f u) = 0 := by
  rw [aut_trace_eq J hf, hu]

lemma aut_form {f : E ≃ₗ[ℝ] E} (hf : IsAut J f) {u v : E}
    (hu : J.trace u = 0) (hv : J.trace v = 0) :
    form J (f u) (f v) = form J u v := by
  have hmul : J.mul (f u) (f v) = form J u v • J.e := by
    rw [← hf.1, mul_eq_beta_of_trace_zero J u v hu hv, map_smul, hf.2, ← form_eq_beta]
  have h2 : J.mul (f u) (f v) = form J (f u) (f v) • J.e := by
    rw [mul_eq_beta_of_trace_zero J (f u) (f v)
        (aut_preserves_ker J hf hu) (aut_preserves_ker J hf hv), form_eq_beta]
  have heq : form J (f u) (f v) • J.e = form J u v • J.e := by
    rw [← h2, hmul]
  have hsub : (form J (f u) (f v) - form J u v) • J.e = 0 := by
    rw [sub_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with h | h
  · exact sub_eq_zero.mp h
  · exact (unit_ne_zero J h).elim

/-- The trace-kernel splitting `E ≃ ℝ × ker τ`. -/
def traceSplit : E ≃ₗ[ℝ] ℝ × traceKer J where
  toFun x := (J.trace x, ⟨horizontal J x, trace_horizontal J x⟩)
  invFun p := p.1 • J.e + p.2
  map_add' x y := by
    apply Prod.ext
    · simp [map_add]
    · apply Subtype.ext
      simp [horizontal_add]
  map_smul' c x := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp [horizontal_smul]
  left_inv x := by
    simp only [horizontal]
    module
  right_inv p := by
    apply Prod.ext
    · have h0 : J.trace (p.2 : E) = 0 := p.2.property
      simp [map_add, map_smul, QuadraticLaw.trace_e, h0]
    · apply Subtype.ext
      have h0 : J.trace (p.2 : E) = 0 := p.2.property
      simp only [horizontal, map_add, map_smul, QuadraticLaw.trace_e, h0, smul_eq_mul, mul_one,
        add_zero]
      module

@[simp] lemma traceSplit_apply (x : E) :
    traceSplit J x = (J.trace x, ⟨horizontal J x, trace_horizontal J x⟩) := rfl

@[simp] lemma traceSplit_symm_apply (p : ℝ × traceKer J) :
    (traceSplit J).symm p = p.1 • J.e + p.2 := rfl

lemma finrank_eq_traceKer_add_one [FiniteDimensional ℝ E] :
    Module.finrank ℝ E = Module.finrank ℝ (traceKer J) + 1 := by
  rw [LinearEquiv.finrank_eq (traceSplit J), Module.finrank_prod, Module.finrank_self, add_comm]

/-- Extend a linear equivalence of the trace kernel by the identity on the unit line. -/
def extendKerEquiv (g : traceKer J ≃ₗ[ℝ] traceKer J) : E ≃ₗ[ℝ] E :=
  ((traceSplit J).trans ((LinearEquiv.refl ℝ ℝ).prodCongr g)).trans (traceSplit J).symm

lemma extendKerEquiv_apply (g : traceKer J ≃ₗ[ℝ] traceKer J) (x : E) :
    extendKerEquiv J g x =
      J.trace x • J.e + (g ⟨horizontal J x, trace_horizontal J x⟩ : E) := by
  simp [extendKerEquiv, LinearEquiv.trans_apply]

lemma extendKerEquiv_unit (g : traceKer J ≃ₗ[ℝ] traceKer J) :
    extendKerEquiv J g J.e = J.e := by
  simp [extendKerEquiv_apply, QuadraticLaw.trace_e, horizontal_e]

lemma extendKerEquiv_on_ker (g : traceKer J ≃ₗ[ℝ] traceKer J) (u : traceKer J) :
    extendKerEquiv J g (u : E) = (g u : E) := by
  simp [extendKerEquiv_apply, horizontal_of_trace_zero]

lemma extendKerEquiv_mul (g h : traceKer J ≃ₗ[ℝ] traceKer J) :
    extendKerEquiv J (g * h) = extendKerEquiv J g * extendKerEquiv J h := by
  ext x
  simp only [mul_apply_eq_comp]
  set hx : traceKer J := ⟨horizontal J x, trace_horizontal J x⟩
  have htr : J.trace (extendKerEquiv J h x) = J.trace x := by
    rw [extendKerEquiv_apply]
    simp [map_add, map_smul, QuadraticLaw.trace_e]
  have hhor : horizontal J (extendKerEquiv J h x) = (h hx : E) := by
    rw [extendKerEquiv_apply]
    simp [hx, horizontal_add, horizontal_smul, horizontal_e, horizontal_of_trace_zero]
  conv_lhs => rw [extendKerEquiv_apply]
  conv_rhs => rw [extendKerEquiv_apply]
  rw [htr]
  have hsub : (⟨horizontal J (extendKerEquiv J h x), trace_horizontal J (extendKerEquiv J h x)⟩ :
      traceKer J) = h hx := by
    apply Subtype.ext
    exact hhor
  simp [hsub, hx]

lemma extendKerEquiv_injective :
    Function.Injective (extendKerEquiv J) := by
  intro g h heq
  ext u
  simpa [extendKerEquiv_on_ker] using congrFun (congrArg (⇑) heq) (u : E)

lemma extendKerEquiv_det [FiniteDimensional ℝ E] (g : traceKer J ≃ₗ[ℝ] traceKer J) :
    LinearMap.det (extendKerEquiv J g : E →ₗ[ℝ] E) =
      LinearMap.det (g : traceKer J →ₗ[ℝ] traceKer J) := by
  have href : ((LinearEquiv.refl ℝ ℝ : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = LinearMap.id := by
    ext
    rfl
  have hP : LinearMap.det
      ((LinearMap.id (R := ℝ) (M := ℝ)).prodMap (g : traceKer J →ₗ[ℝ] traceKer J)) =
      LinearMap.det (g : traceKer J →ₗ[ℝ] traceKer J) := by
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  have hcomp : (extendKerEquiv J g : E →ₗ[ℝ] E) =
      ((traceSplit J).symm : ℝ × traceKer J →ₗ[ℝ] E) ∘ₗ
        (((LinearMap.id (R := ℝ) (M := ℝ)).prodMap (g : traceKer J →ₗ[ℝ] traceKer J)) ∘ₗ
          (traceSplit J : E →ₗ[ℝ] ℝ × traceKer J)) := by
    simp [extendKerEquiv, LinearEquiv.coe_trans, LinearEquiv.coe_prodCongr]
  rw [hcomp]
  have hconj' := LinearMap.det_conj
    (((LinearEquiv.refl ℝ ℝ).prodCongr g : (ℝ × traceKer J) →ₗ[ℝ] ℝ × traceKer J))
    (traceSplit J).symm
  simp only [LinearEquiv.coe_prodCongr, href, LinearEquiv.symm_symm] at hconj'
  rw [hconj', hP]

/-- A linear equivalence of the trace kernel is orthogonal when it preserves the coefficient form. -/
def IsOrth (g : traceKer J ≃ₗ[ℝ] traceKer J) : Prop :=
  ∀ u v, form J (g u : E) (g v : E) = form J (u : E) (v : E)

/-- Special orthogonal group of the trace kernel: form-preserving equivalences of determinant one. -/
def IsSpecialOrth (g : traceKer J ≃ₗ[ℝ] traceKer J) : Prop :=
  IsOrth J g ∧ LinearMap.det (g : traceKer J →ₗ[ℝ] traceKer J) = 1

def specialOrthSubgroup [FiniteDimensional ℝ E] : Subgroup (traceKer J ≃ₗ[ℝ] traceKer J) where
  carrier := {g | IsSpecialOrth J g}
  one_mem' := by
    refine ⟨?_, ?_⟩
    · intro u v
      simp
    · simp
  mul_mem' {g h} hg hh := by
    refine ⟨?_, ?_⟩
    · intro u v
      simp only [mul_apply_eq_comp]
      exact (hg.1 (h u) (h v)).trans (hh.1 u v)
    · rw [LinearEquiv.coe_toLinearMap_mul, map_mul, hg.2, hh.2, mul_one]
  inv_mem' {g} hg := by
    refine ⟨?_, det_symm_of_det_one g hg.2⟩
    · intro u v
      have h := hg.1 (g.symm u) (g.symm v)
      simpa using h.symm

lemma extend_isAut {g : traceKer J ≃ₗ[ℝ] traceKer J} (hg : IsOrth J g) :
    IsAut J (extendKerEquiv J g) := by
  refine ⟨fun x y => ?_, extendKerEquiv_unit J g⟩
  set hx : traceKer J := ⟨horizontal J x, trace_horizontal J x⟩
  set hy : traceKer J := ⟨horizontal J y, trace_horizontal J y⟩
  have hsum : (⟨horizontal J (J.mul x y), trace_horizontal J (J.mul x y)⟩ : traceKer J) =
      J.trace x • hy + J.trace y • hx := by
    apply Subtype.ext
    simpa [hx, hy] using horizontal_mul_eq J x y
  rw [extendKerEquiv_apply, trace_mul, hsum, ← hg hx hy, map_add, map_smul, map_smul]
  rw [mul_expand, extendKerEquiv_apply, extendKerEquiv_apply]
  simp [hx, hy, map_add, map_smul, QuadraticLaw.trace_e, horizontal_add, horizontal_smul,
    horizontal_e, horizontal_of_trace_zero]
  abel

lemma extend_isAutOne [FiniteDimensional ℝ E] {g : traceKer J ≃ₗ[ℝ] traceKer J}
    (hg : IsSpecialOrth J g) : IsAutOne J (extendKerEquiv J g) := by
  refine ⟨extend_isAut J hg.1, ?_⟩
  rw [extendKerEquiv_det, hg.2]

/-- Restriction of an algebra automorphism to the trace kernel. -/
def restrictKer {f : E ≃ₗ[ℝ] E} (hf : IsAut J f) : traceKer J ≃ₗ[ℝ] traceKer J :=
  LinearEquiv.ofLinearMap
    (((f : E →ₗ[ℝ] E).comp (traceKer J).subtype).codRestrict (traceKer J)
      (fun u => by
        change J.trace (f (u : E)) = 0
        exact aut_preserves_ker J hf u.property))
    (((f.symm : E →ₗ[ℝ] E).comp (traceKer J).subtype).codRestrict (traceKer J)
      (fun u => by
        change J.trace (f.symm (u : E)) = 0
        exact aut_preserves_ker J (IsAut.symm J hf) u.property))
    (by
      ext u
      simp [LinearMap.codRestrict_apply])
    (by
      ext u
      simp [LinearMap.codRestrict_apply])

lemma restrictKer_coe {f : E ≃ₗ[ℝ] E} (hf : IsAut J f) (u : traceKer J) :
    ((restrictKer J hf) u : E) = f (u : E) := by
  simp [restrictKer, LinearEquiv.coe_ofLinearMap, LinearMap.codRestrict_apply]

lemma restrict_isOrth {f : E ≃ₗ[ℝ] E} (hf : IsAut J f) : IsOrth J (restrictKer J hf) := by
  intro u v
  simp [restrictKer_coe, aut_form J hf u.property v.property]

lemma extend_restrict {f : E ≃ₗ[ℝ] E} (hf : IsAut J f) (x : E) :
    extendKerEquiv J (restrictKer J hf) x = f x := by
  rw [extendKerEquiv_apply, restrictKer_coe]
  have hdecomp : x = J.trace x • J.e + horizontal J x := by
    simp only [horizontal]
    module
  calc
    J.trace x • J.e + f (horizontal J x) =
        f (J.trace x • J.e + horizontal J x) := by
      simp [map_add, map_smul, hf.2]
    _ = f x := by rw [← hdecomp]

lemma restrict_extend {g : traceKer J ≃ₗ[ℝ] traceKer J} (hg : IsOrth J g) (u : traceKer J) :
    restrictKer J (extend_isAut J hg) u = g u := by
  ext
  simp [restrictKer_coe, extendKerEquiv_on_ker]

lemma restrict_det [FiniteDimensional ℝ E] {f : E ≃ₗ[ℝ] E} (hf : IsAut J f) :
    LinearMap.det (restrictKer J hf : traceKer J →ₗ[ℝ] traceKer J) =
      LinearMap.det (f : E →ₗ[ℝ] E) := by
  have hfe : (f : E →ₗ[ℝ] E) = extendKerEquiv J (restrictKer J hf) := by
    ext x
    exact (extend_restrict J hf x).symm
  rw [hfe]
  exact (extendKerEquiv_det J (restrictKer J hf)).symm

lemma restrict_isSpecialOrth [FiniteDimensional ℝ E] {f : E ≃ₗ[ℝ] E} (hf : IsAutOne J f) :
    IsSpecialOrth J (restrictKer J hf.1) := by
  refine ⟨restrict_isOrth J hf.1, ?_⟩
  rw [restrict_det, hf.2]

/-- `Aut₁` is the special orthogonal group of the trace kernel. -/
def autOneEquivSpecialOrth [FiniteDimensional ℝ E] :
    autOneSubgroup J ≃* specialOrthSubgroup J where
  toFun f := ⟨restrictKer (f := f.1) J f.2.1, restrict_isSpecialOrth (f := f.1) J f.2⟩
  invFun g := ⟨extendKerEquiv J g.1, extend_isAutOne J g.2⟩
  left_inv f := by
    ext x
    exact extend_restrict J f.2.1 x
  right_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro u
    exact restrict_extend J g.2.1 u
  map_mul' f g := by
    ext u
    simp [restrictKer_coe, mul_apply_eq_comp]

/-! ### Endomorphism trace recovers the law trace -/

/-- Left multiplication by `x`. -/
def leftMul (x : E) : E →ₗ[ℝ] E where
  toFun y := J.mul x y
  map_add' := mul_add_right J x
  map_smul' c y := mul_smul_right J c x y

lemma mul_on_split (x : E) (c : ℝ) (u : traceKer J) :
    J.mul x (c • J.e + (u : E)) =
      (J.trace x * c + form J (horizontal J x) (u : E)) • J.e +
        c • horizontal J x + J.trace x • (u : E) := by
  have hty : J.trace (c • J.e + (u : E)) = c := by
    simp [map_add, map_smul, QuadraticLaw.trace_e]
  have hhy : horizontal J (c • J.e + (u : E)) = (u : E) := by
    rw [horizontal_add, horizontal_smul, horizontal_e, smul_zero, zero_add,
      horizontal_of_trace_zero J u.property]
  rw [mul_expand, hty, hhy]
  module

lemma leftMul_conj_apply (x : E) (p : ℝ × traceKer J) :
    (traceSplit J).conj (leftMul J x) p =
      (J.trace x * p.1 + form J (horizontal J x) (p.2 : E),
        ⟨p.1 • horizontal J x + J.trace x • (p.2 : E), by
          simp [map_add, map_smul, trace_horizontal]⟩) := by
  rw [LinearEquiv.conj_apply_apply, traceSplit_symm_apply]
  have hmul := mul_on_split J x p.1 p.2
  have hvec : (traceSplit J) (J.mul x (p.1 • J.e + (p.2 : E))) =
      (J.trace x * p.1 + form J (horizontal J x) (p.2 : E),
        ⟨p.1 • horizontal J x + J.trace x • (p.2 : E), by
          simp [map_add, map_smul, trace_horizontal]⟩) := by
    apply Prod.ext
    · rw [traceSplit_apply, hmul]
      simp [map_add, map_smul, QuadraticLaw.trace_e, trace_horizontal]
    · apply Subtype.ext
      rw [traceSplit_apply, hmul]
      simp [horizontal_add, horizontal_smul, horizontal_e, trace_horizontal,
        horizontal_of_trace_zero]
  simpa [leftMul] using hvec

/-- Left multiplication has endomorphism trace `dim E · τ(x)`, so `τ` is determined by the product. -/
theorem trace_leftMul [FiniteDimensional ℝ E] (x : E) :
    LinearMap.trace ℝ E (leftMul J x) = (Module.finrank ℝ E : ℝ) * J.trace x := by
  let T : (ℝ × traceKer J) →ₗ[ℝ] ℝ × traceKer J := (traceSplit J).conj (leftMul J x)
  have htr : LinearMap.trace ℝ E (leftMul J x) =
      LinearMap.trace ℝ (ℝ × traceKer J) T :=
    (LinearMap.trace_conj' (leftMul J x) (traceSplit J)).symm
  rw [htr]
  let bK : Basis (Fin (Module.finrank ℝ (traceKer J))) ℝ (traceKer J) :=
    Module.finBasis ℝ (traceKer J)
  let B := (Basis.singleton Unit ℝ).prod bK
  rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace]
  have hdiag : ∀ i, Matrix.diag (LinearMap.toMatrix B B T) i = J.trace x := by
    intro i
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    cases i with
    | inl u =>
      have hT := leftMul_conj_apply J x (1, 0)
      have hB : B (Sum.inl u) = (1, (0 : traceKer J)) := by
        simp [B, Basis.prod_apply]
      rw [hB, hT, Basis.prod_repr_inl]
      simp [Basis.singleton_repr, form_zero_right]
    | inr j =>
      have hT := leftMul_conj_apply J x (0, bK j)
      have hB : B (Sum.inr j) = (0, bK j) := by
        simp [B, Basis.prod_apply]
      rw [hB, hT, Basis.prod_repr_inr]
      have hsm : (⟨J.trace x • (bK j : E), by simp [map_smul]⟩ : traceKer J) =
          J.trace x • bK j := by
        apply Subtype.ext
        rfl
      simp [hsm, map_smul]
  simp only [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (Unit ⊕ Fin (Module.finrank ℝ (traceKer J))) =
      Module.finrank ℝ E := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    have hdim := finrank_eq_traceKer_add_one J
    omega
  rw [hcard]

/-! ### Rank at most one forces a trivial special automorphism group -/

lemma autOne_eq_refl_of_finrank_eq_zero [FiniteDimensional ℝ E]
    (h0 : Module.finrank ℝ (traceKer J) = 0) {f : E ≃ₗ[ℝ] E} (hf : IsAutOne J f) :
    f = 1 := by
  have hzero : ∀ u : traceKer J, u = 0 :=
    (finrank_zero_iff_forall_zero (K := ℝ) (V := traceKer J)).mp h0
  have hrest : restrictKer J hf.1 = LinearEquiv.refl ℝ (traceKer J) := by
    ext u
    simp [hzero u]
  ext x
  rw [← extend_restrict J hf.1]
  simp [hrest, extendKerEquiv_apply, horizontal]

lemma autOne_eq_refl_of_finrank_eq_one [FiniteDimensional ℝ E]
    (h1 : Module.finrank ℝ (traceKer J) = 1) {f : E ≃ₗ[ℝ] E} (hf : IsAutOne J f) :
    f = 1 := by
  obtain ⟨c, hc, _⟩ :=
    (restrictKer J hf.1).toLinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h1
  have hdet : c = 1 := by
    have hdetc : LinearMap.det (restrictKer J hf.1 : traceKer J →ₗ[ℝ] traceKer J) = c := by
      rw [hc, LinearMap.det_smul, h1, pow_one, LinearMap.det_id, mul_one]
    have hdeq := restrict_det J hf.1
    rw [hdetc, hf.2] at hdeq
    exact hdeq
  have hrest : restrictKer J hf.1 = LinearEquiv.refl ℝ (traceKer J) := by
    apply LinearEquiv.toLinearMap_injective
    simpa [hdet] using hc
  ext x
  rw [← extend_restrict J hf.1]
  simp [hrest, extendKerEquiv_apply, horizontal]

/-! ### Plane rotations in rank at least three -/

def headTail (m : ℕ) : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin m → ℝ) :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin (m + 1) => ℝ)).symm

lemma headTail_apply (m : ℕ) (f : Fin (m + 1) → ℝ) :
    headTail m f = (f 0, Fin.tail f) := by
  simp [headTail, Fin.consLinearEquiv, Fin.consEquiv_symm_apply]

def splitTwo (k : ℕ) : (Fin (k + 2) → ℝ) ≃ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ) :=
  (headTail (k + 1)).trans ((LinearEquiv.refl ℝ ℝ).prodCongr (headTail k))

lemma splitTwo_apply (k : ℕ) (f : Fin (k + 2) → ℝ) :
    splitTwo k f = (f 0, f 1, fun i : Fin k => f i.succ.succ) := by
  simp only [splitTwo, LinearEquiv.trans_apply, headTail_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp [Fin.tail]
    · ext i
      simp [Fin.tail]

/-- Rotation by a right angle in the first coordinate plane: `(x, y, w) ↦ (-y, x, w)`. -/
def planeRot : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
  (LinearEquiv.prodComm ℝ ℝ ℝ).trans
    ((LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ ℝ))

lemma planeRot_apply (p : ℝ × ℝ) : planeRot p = (-p.2, p.1) := by
  simp [planeRot]

lemma planeRot_det : LinearMap.det (planeRot : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) = 1 := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ)]
  have hM : LinearMap.toMatrix (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)
      (planeRot : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) = !![0, -1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, planeRot_apply, Basis.finTwoProd_zero, Basis.finTwoProd_one,
        Basis.coe_finTwoProd_repr, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hM, Matrix.det_fin_two_of]
  norm_num

def coordRot (k : ℕ) : (ℝ × ℝ × (Fin k → ℝ)) ≃ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ) :=
  (LinearEquiv.prodAssoc ℝ ℝ ℝ (Fin k → ℝ)).symm.trans
    ((planeRot.prodCongr (LinearEquiv.refl ℝ (Fin k → ℝ))).trans
      (LinearEquiv.prodAssoc ℝ ℝ ℝ (Fin k → ℝ)))

lemma coordRot_apply (k : ℕ) (p : ℝ × ℝ × (Fin k → ℝ)) :
    coordRot k p = (-p.2.1, p.1, p.2.2) := by
  rcases p with ⟨a, b, w⟩
  simp [coordRot, LinearEquiv.trans_apply, planeRot_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.prodAssoc, AddEquiv.prodAssoc]

lemma coordRot_det (k : ℕ) :
    LinearMap.det (coordRot k : (ℝ × ℝ × (Fin k → ℝ)) →ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ)) = 1 := by
  have hconj := LinearMap.det_conj
    ((planeRot.prodCongr (LinearEquiv.refl ℝ (Fin k → ℝ)) :
      ((ℝ × ℝ) × (Fin k → ℝ)) →ₗ[ℝ] (ℝ × ℝ) × (Fin k → ℝ)))
    (LinearEquiv.prodAssoc ℝ ℝ ℝ (Fin k → ℝ))
  have hplane : LinearMap.det
      ((planeRot.prodCongr (LinearEquiv.refl ℝ (Fin k → ℝ)) :
        ((ℝ × ℝ) × (Fin k → ℝ)) →ₗ[ℝ] (ℝ × ℝ) × (Fin k → ℝ))) = 1 := by
    have href : ((LinearEquiv.refl ℝ (Fin k → ℝ)) : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ) =
        LinearMap.id := by
      ext
      rfl
    rw [LinearEquiv.coe_prodCongr, href, LinearMap.det_prodMap, planeRot_det, LinearMap.det_id,
      mul_one]
  have hmap : (coordRot k : (ℝ × ℝ × (Fin k → ℝ)) →ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ)) =
      ((LinearEquiv.prodAssoc ℝ ℝ ℝ (Fin k → ℝ) :
          ((ℝ × ℝ) × (Fin k → ℝ)) →ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ)) ∘ₗ
        (((planeRot.prodCongr (LinearEquiv.refl ℝ (Fin k → ℝ)) :
          ((ℝ × ℝ) × (Fin k → ℝ)) →ₗ[ℝ] (ℝ × ℝ) × (Fin k → ℝ)) ∘ₗ
          ((LinearEquiv.prodAssoc ℝ ℝ ℝ (Fin k → ℝ)).symm :
            (ℝ × ℝ × (Fin k → ℝ)) →ₗ[ℝ] (ℝ × ℝ) × (Fin k → ℝ))))) := by
    simp [coordRot, LinearEquiv.coe_trans, LinearMap.comp_assoc]
  rw [hmap, hconj, hplane]

def coordOf {k : ℕ} (b : Basis (Fin (k + 2)) ℝ (traceKer J)) :
    traceKer J ≃ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ) :=
  b.equivFun.trans (splitTwo k)

/-- Right-angle rotation in the coordinate plane of the first two basis vectors. -/
def basisRot {k : ℕ} (b : Basis (Fin (k + 2)) ℝ (traceKer J)) :
    traceKer J ≃ₗ[ℝ] traceKer J :=
  (coordOf J b).trans ((coordRot k).trans (coordOf J b).symm)

lemma coord_basisRot {k : ℕ} (b : Basis (Fin (k + 2)) ℝ (traceKer J)) (x : traceKer J) :
    coordOf J b (basisRot J b x) = coordRot k (coordOf J b x) := by
  simp only [basisRot, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

lemma coordOf_single {k : ℕ} (b : Basis (Fin (k + 2)) ℝ (traceKer J)) (i : Fin (k + 2)) :
    coordOf J b (b i) =
      (if i = 0 then 1 else 0, if i = 1 then 1 else 0,
        fun j : Fin k => if i = j.succ.succ then 1 else 0) := by
  simp only [coordOf, LinearEquiv.trans_apply, splitTwo_apply, Basis.equivFun_self]

lemma fin_succ_succ_ne_zero {k : ℕ} (j : Fin k) :
    (0 : Fin (k + 2)) ≠ j.succ.succ := by
  intro h
  have := congrArg Fin.val h
  simp at this

lemma fin_succ_succ_ne_one {k : ℕ} (j : Fin k) :
    (1 : Fin (k + 2)) ≠ j.succ.succ := by
  intro h
  have := congrArg Fin.val h
  simp at this

lemma basisRot_zero {k : ℕ} (b : Basis (Fin (k + 2)) ℝ (traceKer J)) :
    basisRot J b (b 0) = b 1 := by
  apply (coordOf J b).injective
  rw [coord_basisRot, coordOf_single, coordOf_single, coordRot_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
  · ext j
    simp [fin_succ_succ_ne_zero j, fin_succ_succ_ne_one j]

lemma basisRot_one {k : ℕ} (b : Basis (Fin (k + 2)) ℝ (traceKer J)) :
    basisRot J b (b 1) = -b 0 := by
  apply (coordOf J b).injective
  rw [coord_basisRot, coordOf_single, coordRot_apply]
  have hneg : coordOf J b (-b 0) = -coordOf J b (b 0) := map_neg _ _
  rw [hneg, coordOf_single]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
  · ext j
    simp [fin_succ_succ_ne_zero j, fin_succ_succ_ne_one j]

lemma basisRot_two {k : ℕ} (hk : 1 ≤ k) (b : Basis (Fin (k + 2)) ℝ (traceKer J)) :
    basisRot J b (b ⟨2, by omega⟩) = b ⟨2, by omega⟩ := by
  apply (coordOf J b).injective
  rw [coord_basisRot, coordOf_single, coordRot_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
  · ext j
    rfl

/-- Swap of the second and third basis axes. -/
def axisSwap {k : ℕ} (hk : 1 ≤ k) (b : Basis (Fin (k + 2)) ℝ (traceKer J)) :
    traceKer J ≃ₗ[ℝ] traceKer J :=
  b.equiv b (Equiv.swap (⟨1, by omega⟩ : Fin (k + 2)) (⟨2, by omega⟩ : Fin (k + 2)))

lemma axisSwap_basis {k : ℕ} (hk : 1 ≤ k) (b : Basis (Fin (k + 2)) ℝ (traceKer J))
    (i : Fin (k + 2)) :
    axisSwap J hk b (b i) =
      b (Equiv.swap (⟨1, by omega⟩ : Fin (k + 2)) (⟨2, by omega⟩ : Fin (k + 2)) i) := by
  simp [axisSwap]

lemma axisSwap_sq {k : ℕ} (hk : 1 ≤ k) (b : Basis (Fin (k + 2)) ℝ (traceKer J)) :
    axisSwap J hk b * axisSwap J hk b = 1 := by
  apply b.ext'
  intro i
  simp only [mul_apply_eq_comp, axisSwap_basis]
  set a : Fin (k + 2) := ⟨1, by omega⟩
  set c : Fin (k + 2) := ⟨2, by omega⟩
  have hswap : Equiv.swap a c (Equiv.swap a c i) = i := by
    by_cases hi : i = a
    · rw [hi, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases hc : i = c
      · rw [hc, Equiv.swap_apply_right, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hc, Equiv.swap_apply_of_ne_of_ne hi hc]
  simp [hswap]

/-- Right-angle rotation in the plane of the first and third basis vectors. -/
def transverseRot {k : ℕ} (hk : 1 ≤ k) (b : Basis (Fin (k + 2)) ℝ (traceKer J)) :
    traceKer J ≃ₗ[ℝ] traceKer J :=
  axisSwap J hk b * basisRot J b * axisSwap J hk b

lemma basisRot_det {k : ℕ} (b : Basis (Fin (k + 2)) ℝ (traceKer J)) :
    LinearMap.det (basisRot J b : traceKer J →ₗ[ℝ] traceKer J) = 1 := by
  have hcomp : (basisRot J b : traceKer J →ₗ[ℝ] traceKer J) =
      ((coordOf J b).symm : (ℝ × ℝ × (Fin k → ℝ)) →ₗ[ℝ] traceKer J) ∘ₗ
        ((coordRot k : (ℝ × ℝ × (Fin k → ℝ)) →ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ)) ∘ₗ
          (coordOf J b : traceKer J →ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ))) := by
    ext x
    rfl
  rw [hcomp]
  simpa [coordRot_det] using
    (LinearMap.det_conj (coordRot k : (ℝ × ℝ × (Fin k → ℝ)) →ₗ[ℝ] ℝ × ℝ × (Fin k → ℝ))
      (coordOf J b).symm)

lemma transverseRot_det {k : ℕ} (hk : 1 ≤ k) (b : Basis (Fin (k + 2)) ℝ (traceKer J)) :
    LinearMap.det (transverseRot J hk b : traceKer J →ₗ[ℝ] traceKer J) = 1 := by
  have hmul : LinearMap.det (transverseRot J hk b : traceKer J →ₗ[ℝ] traceKer J) =
      LinearMap.det (axisSwap J hk b : traceKer J →ₗ[ℝ] traceKer J) *
        LinearMap.det (basisRot J b : traceKer J →ₗ[ℝ] traceKer J) *
        LinearMap.det (axisSwap J hk b : traceKer J →ₗ[ℝ] traceKer J) := by
    simp only [transverseRot, LinearEquiv.coe_toLinearMap_mul, map_mul, mul_assoc]
  have hsq : LinearMap.det (axisSwap J hk b : traceKer J →ₗ[ℝ] traceKer J) *
      LinearMap.det (axisSwap J hk b : traceKer J →ₗ[ℝ] traceKer J) = 1 := by
    rw [← map_mul, ← LinearEquiv.coe_toLinearMap_mul, axisSwap_sq, LinearEquiv.coe_toLinearMap_one,
      LinearMap.det_id]
  rw [hmul, basisRot_det, mul_one, mul_comm, hsq]

lemma form_sum_left {ι : Type*} (s : Finset ι) (u : ι → E) (v : E) :
    form J (∑ i ∈ s, u i) v = ∑ i ∈ s, form J (u i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp [form_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, form_add_left, ih]

lemma form_sum_right {ι : Type*} (s : Finset ι) (u : E) (v : ι → E) :
    form J u (∑ i ∈ s, v i) = ∑ i ∈ s, form J u (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [form_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, form_add_right, ih]

lemma form_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (traceKer J))
    (hb : ∀ i j, form J (b i : E) (b j : E) = if i = j then (1 : ℝ) else 0)
    (u v : traceKer J) :
    form J (u : E) (v : E) = ∑ i, b.equivFun u i * b.equivFun v i := by
  have hu : (u : E) = ∑ i, b.equivFun u i • (b i : E) := by
    calc
      (u : E) = ((∑ i, b.equivFun u i • b i : traceKer J) : E) :=
        congrArg Subtype.val (b.sum_equivFun u).symm
      _ = ∑ i, b.equivFun u i • (b i : E) := map_sum (traceKer J).subtype _ _
  have hv : (v : E) = ∑ j, b.equivFun v j • (b j : E) := by
    calc
      (v : E) = ((∑ j, b.equivFun v j • b j : traceKer J) : E) :=
        congrArg Subtype.val (b.sum_equivFun v).symm
      _ = ∑ j, b.equivFun v j • (b j : E) := map_sum (traceKer J).subtype _ _
  rw [hu, hv, form_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [form_sum_right]
  simp only [form_smul_left, form_smul_right, hb, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

lemma sum_eq_split (k : ℕ) (f g : Fin (k + 2) → ℝ) :
    ∑ i : Fin (k + 2), f i * g i =
      f 0 * g 0 + f 1 * g 1 + ∑ i : Fin k, f i.succ.succ * g i.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [add_assoc, Fin.succ_zero_eq_one]

lemma split_dot (k : ℕ) (f g : Fin (k + 2) → ℝ) :
    ∑ i : Fin (k + 2), f i * g i =
      (splitTwo k f).1 * (splitTwo k g).1 +
        (splitTwo k f).2.1 * (splitTwo k g).2.1 +
        ∑ j : Fin k, (splitTwo k f).2.2 j * (splitTwo k g).2.2 j := by
  rw [sum_eq_split]
  simp [splitTwo_apply]

lemma coordRot_preserves_dot (k : ℕ) (p q : ℝ × ℝ × (Fin k → ℝ)) :
    (coordRot k p).1 * (coordRot k q).1 +
        (coordRot k p).2.1 * (coordRot k q).2.1 +
        ∑ j, (coordRot k p).2.2 j * (coordRot k q).2.2 j =
      p.1 * q.1 + p.2.1 * q.2.1 + ∑ j, p.2.2 j * q.2.2 j := by
  simp [coordRot_apply]
  ring

lemma basisRot_form {k : ℕ} (b : Basis (Fin (k + 2)) ℝ (traceKer J))
    (hb : ∀ i j, form J (b i : E) (b j : E) = if i = j then (1 : ℝ) else 0)
    (u v : traceKer J) :
    form J (basisRot J b u : E) (basisRot J b v : E) = form J (u : E) (v : E) := by
  rw [form_eq_dot J b hb, form_eq_dot J b hb]
  have hsplit (w : traceKer J) :
      splitTwo k (b.equivFun (basisRot J b w)) =
        coordRot k (splitTwo k (b.equivFun w)) := by
    simpa [coordOf] using coord_basisRot J b w
  rw [split_dot, split_dot, hsplit u, hsplit v, coordRot_preserves_dot]

lemma equivFun_axisSwap {k : ℕ} (hk : 1 ≤ k) (b : Basis (Fin (k + 2)) ℝ (traceKer J))
    (u : traceKer J) (i : Fin (k + 2)) :
    b.equivFun (axisSwap J hk b u) i =
      b.equivFun u (Equiv.swap (⟨1, by omega⟩ : Fin (k + 2)) (⟨2, by omega⟩) i) := by
  set σ : Fin (k + 2) ≃ Fin (k + 2) :=
    Equiv.swap (⟨1, by omega⟩ : Fin (k + 2)) (⟨2, by omega⟩)
  have hsum : axisSwap J hk b u = ∑ j, b.equivFun u j • b (σ j) := by
    calc
      axisSwap J hk b u = axisSwap J hk b (∑ j, b.equivFun u j • b j) :=
        congrArg (axisSwap J hk b) (b.sum_equivFun u).symm
      _ = ∑ j, axisSwap J hk b (b.equivFun u j • b j) := map_sum _ _ _
      _ = ∑ j, b.equivFun u j • b (σ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, axisSwap_basis]
  rw [hsum]
  have hcoord : b.equivFun (∑ j, b.equivFun u j • b (σ j)) i =
      ∑ j, b.equivFun u j * (if σ j = i then 1 else 0) := by
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, Basis.equivFun_self]
  rw [hcoord]
  rw [Finset.sum_eq_single (σ i)]
  · have hfix : σ (σ i) = i := Equiv.swap_apply_self _ _ i
    simp [hfix]
  · intro j _ hne
    have hσ : σ j ≠ i := by
      intro hji
      apply hne
      have hinv : σ (σ j) = j := Equiv.swap_apply_self _ _ j
      rw [← hinv, hji]
    simp [hσ]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma axisSwap_form {k : ℕ} (hk : 1 ≤ k) (b : Basis (Fin (k + 2)) ℝ (traceKer J))
    (hb : ∀ i j, form J (b i : E) (b j : E) = if i = j then (1 : ℝ) else 0)
    (u v : traceKer J) :
    form J (axisSwap J hk b u : E) (axisSwap J hk b v : E) =
      form J (u : E) (v : E) := by
  rw [form_eq_dot J b hb, form_eq_dot J b hb]
  set σ : Fin (k + 2) ≃ Fin (k + 2) :=
    Equiv.swap (⟨1, by omega⟩ : Fin (k + 2)) (⟨2, by omega⟩)
  simp_rw [equivFun_axisSwap]
  exact Fintype.sum_equiv σ _ _ fun i => rfl

lemma transverseRot_form {k : ℕ} (hk : 1 ≤ k) (b : Basis (Fin (k + 2)) ℝ (traceKer J))
    (hb : ∀ i j, form J (b i : E) (b j : E) = if i = j then (1 : ℝ) else 0)
    (u v : traceKer J) :
    form J (transverseRot J hk b u : E) (transverseRot J hk b v : E) =
      form J (u : E) (v : E) := by
  simp only [transverseRot, mul_apply_eq_comp]
  rw [axisSwap_form J hk b hb, basisRot_form J b hb, axisSwap_form J hk b hb]

lemma basisRot_isSpecialOrth {k : ℕ} (b : Basis (Fin (k + 2)) ℝ (traceKer J))
    (hb : ∀ i j, form J (b i : E) (b j : E) = if i = j then (1 : ℝ) else 0) :
    IsSpecialOrth J (basisRot J b) :=
  ⟨fun u v => basisRot_form J b hb u v, basisRot_det J b⟩

lemma transverseRot_isSpecialOrth {k : ℕ} (hk : 1 ≤ k)
    (b : Basis (Fin (k + 2)) ℝ (traceKer J))
    (hb : ∀ i j, form J (b i : E) (b j : E) = if i = j then (1 : ℝ) else 0) :
    IsSpecialOrth J (transverseRot J hk b) :=
  ⟨fun u v => transverseRot_form J hk b hb u v, transverseRot_det J hk b⟩

lemma basisRot_transverse_ne {k : ℕ} (hk : 1 ≤ k)
    (b : Basis (Fin (k + 2)) ℝ (traceKer J)) :
    basisRot J b * transverseRot J hk b ≠ transverseRot J hk b * basisRot J b := by
  intro heq
  have h0 : (0 : Fin (k + 2)) = ⟨0, by omega⟩ := rfl
  have h1 : (1 : Fin (k + 2)) = ⟨1, by omega⟩ := Fin.ext (by simp)
  have h01 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have h02 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨2, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have hswap0 : axisSwap J hk b (b ⟨0, by omega⟩) = b ⟨0, by omega⟩ := by
    rw [axisSwap_basis, Equiv.swap_apply_of_ne_of_ne h01 h02]
  have hswap1 : axisSwap J hk b (b ⟨1, by omega⟩) = b ⟨2, by omega⟩ := by
    rw [axisSwap_basis, Equiv.swap_apply_left]
  have hswap2 : axisSwap J hk b (b ⟨2, by omega⟩) = b ⟨1, by omega⟩ := by
    rw [axisSwap_basis, Equiv.swap_apply_right]
  have hrot0 : basisRot J b (b ⟨0, by omega⟩) = b ⟨1, by omega⟩ := by
    rw [← h0, ← h1]; exact basisRot_zero J b
  have hrot1 : basisRot J b (b ⟨1, by omega⟩) = -b ⟨0, by omega⟩ := by
    rw [← h1, ← h0]; exact basisRot_one J b
  have hrot2 : basisRot J b (b ⟨2, by omega⟩) = b ⟨2, by omega⟩ :=
    basisRot_two J hk b
  have hfun := congrFun
    (congrArg (fun f : traceKer J ≃ₗ[ℝ] traceKer J => (f : traceKer J → traceKer J)) heq)
    (b ⟨1, by omega⟩)
  have hlhs : (basisRot J b * transverseRot J hk b) (b ⟨1, by omega⟩) = -b ⟨0, by omega⟩ := by
    simp only [mul_apply_eq_comp, transverseRot]
    rw [hswap1, hrot2, hswap2, hrot1]
  have hrhs : (transverseRot J hk b * basisRot J b) (b ⟨1, by omega⟩) = -b ⟨2, by omega⟩ := by
    simp only [mul_apply_eq_comp, transverseRot]
    rw [hrot1, map_neg, hswap0, map_neg, hrot0, map_neg, hswap1]
  rw [hlhs, hrhs] at hfun
  have hne : (-b ⟨0, by omega⟩ : traceKer J) ≠ -b ⟨2, by omega⟩ := by
    intro hneg
    have hb := b.injective (neg_injective hneg)
    exact h02 hb
  exact hne hfun

/-- The coefficient form on the trace kernel admits an orthonormal basis when the law is formally real. -/
lemma exists_form_orthonormal_basis [FiniteDimensional ℝ E] (hfr : FormallyReal J) :
    ∃ b : Basis (Fin (Module.finrank ℝ (traceKer J))) ℝ (traceKer J),
      ∀ i j, form J (b i : E) (b j : E) = if i = j then (1 : ℝ) else 0 := by
  let B : LinearMap.BilinForm ℝ (traceKer J) :=
    LinearMap.mk₂ ℝ (fun u v => form J (u : E) (v : E))
      (fun u v w => by simpa using form_add_left J (u : E) (v : E) (w : E))
      (fun c u v => by simpa using form_smul_left J c (u : E) (v : E))
      (fun u v w => by simpa using form_add_right J (u : E) (v : E) (w : E))
      (fun c u v => by simpa using form_smul_right J c (u : E) (v : E))
  have hsym : B.IsSymm := ⟨fun u v => form_comm J (u : E) (v : E)⟩
  have : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := B) (LinearMap.BilinForm.isSymm_iff.mp hsym)
  have hpos (i) : 0 < form J (v i : E) (v i : E) := by
    refine form_pos_of_trace_zero J hfr (v i).property ?_
    intro hzero
    exact v.ne_zero i (Subtype.ext hzero)
  let s (i) : ℝ := Real.sqrt (form J (v i : E) (v i : E))
  have hs (i) : 0 < s i := Real.sqrt_pos.mpr (hpos i)
  let w (i) : ℝˣ := Units.mk0 (s i)⁻¹ (inv_ne_zero (ne_of_gt (hs i)))
  refine ⟨v.unitsSMul w, ?_⟩
  intro i j
  have hscale : form J ((v.unitsSMul w) i : E) ((v.unitsSMul w) j : E) =
      ((w i : ℝ) * (w j : ℝ)) * form J (v i : E) (v j : E) := by
    simp only [Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul]
    rw [form_smul_left, form_smul_right]
    ring
  by_cases hij : i = j
  · subst hij
    have hsq : s i ^ 2 = form J (v i : E) (v i : E) :=
      Real.sq_sqrt (le_of_lt (hpos i))
    simp only [ite_true]
    calc
      form J ((v.unitsSMul w) i : E) ((v.unitsSMul w) i : E)
          = ((s i)⁻¹ * (s i)⁻¹) * form J (v i : E) (v i : E) := by
            rw [hscale]
            rfl
      _ = ((s i)⁻¹ * (s i)⁻¹) * s i ^ 2 := by rw [← hsq]
      _ = 1 := by field_simp [ne_of_gt (hs i)]
  · have hzero : form J (v i : E) (v j : E) = 0 := by
      have hB : B (v i) (v j) = 0 := (LinearMap.isOrthoᵢ_def.mp hv) i j hij
      simpa [B, LinearMap.mk₂_apply] using hB
    rw [hscale, hzero, mul_zero]
    simp [hij]

lemma exists_noncommuting_autOne [FiniteDimensional ℝ E] (hfr : FormallyReal J)
    (h3 : 3 ≤ Module.finrank ℝ (traceKer J)) :
    ∃ f g : E ≃ₗ[ℝ] E, IsAutOne J f ∧ IsAutOne J g ∧ f * g ≠ g * f := by
  obtain ⟨b0, hb0⟩ := exists_form_orthonormal_basis J hfr
  let n := Module.finrank ℝ (traceKer J)
  let k := n - 2
  have hn : n = k + 2 := (Nat.sub_add_cancel (by omega : 2 ≤ n)).symm
  have hk : 1 ≤ k := by omega
  let b := b0.reindex (finCongr hn)
  have hb : ∀ i j, form J (b i : E) (b j : E) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa [b, Basis.reindex_apply, Equiv.symm_apply_eq] using
      hb0 ((finCongr hn).symm i) ((finCongr hn).symm j)
  refine ⟨extendKerEquiv J (basisRot J b), extendKerEquiv J (transverseRot J hk b),
      extend_isAutOne J (basisRot_isSpecialOrth J b hb),
      extend_isAutOne J (transverseRot_isSpecialOrth J hk b hb), ?_⟩
  intro heq
  have hcomp : extendKerEquiv J (basisRot J b * transverseRot J hk b) =
      extendKerEquiv J (transverseRot J hk b * basisRot J b) := by
    rw [extendKerEquiv_mul, extendKerEquiv_mul, heq]
  exact basisRot_transverse_ne J hk b (extendKerEquiv_injective J hcomp)

/-- A nontrivial abelian special automorphism group forces the trace kernel to be a plane. -/
theorem finrank_traceKer_eq_two_of_autOne_nontrivial_abelian
    [FiniteDimensional ℝ E] (hfr : FormallyReal J)
    (hnon : ∃ f : E ≃ₗ[ℝ] E, IsAutOne J f ∧ f ≠ 1)
    (hab : ∀ f g : E ≃ₗ[ℝ] E, IsAutOne J f → IsAutOne J g → f * g = g * f) :
    Module.finrank ℝ (traceKer J) = 2 := by
  set n := Module.finrank ℝ (traceKer J)
  by_cases hle : n ≤ 1
  · obtain ⟨f, hf, hne⟩ := hnon
    obtain h0 | h1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hle
    · exact absurd (autOne_eq_refl_of_finrank_eq_zero J h0 hf) hne
    · exact absurd (autOne_eq_refl_of_finrank_eq_one J h1 hf) hne
  · have hge : 2 ≤ n := by omega
    by_cases h2 : n = 2
    · exact h2
    · have h3 : 3 ≤ n := by omega
      obtain ⟨f, g, hf, hg, hne⟩ := exists_noncommuting_autOne J hfr h3
      exact absurd (hab f g hf hg) hne

/-- The whole space is then three-dimensional. -/
theorem finrank_eq_three_of_autOne_nontrivial_abelian
    [FiniteDimensional ℝ E] (hfr : FormallyReal J)
    (hnon : ∃ f : E ≃ₗ[ℝ] E, IsAutOne J f ∧ f ≠ 1)
    (hab : ∀ f g : E ≃ₗ[ℝ] E, IsAutOne J f → IsAutOne J g → f * g = g * f) :
    Module.finrank ℝ E = 3 := by
  rw [finrank_eq_traceKer_add_one,
    finrank_traceKer_eq_two_of_autOne_nontrivial_abelian J hfr hnon hab]

/-! ### Canonical `QuadraticLaw` and normalized trace extraction from `x² ∈ ℝe + ℝx` -/

/-- A unital commutative real field law assuming ONLY the pure subspace condition
`x² ∈ ℝe + ℝx` and `e ≠ 0`, without postulating a linear `trace` or `norm` functional. -/
structure SubspaceQuadraticLaw (E : Type*) [AddCommGroup E] [Module ℝ E] where
  mul : E → E → E
  e : E
  e_ne_zero : e ≠ 0
  mul_e : ∀ x, mul e x = x
  mul_comm : ∀ x y, mul x y = mul y x
  mul_add : ∀ x y z, mul (x + y) z = mul x z + mul y z
  mul_smul : ∀ (c : ℝ) x y, mul (c • x) y = c • mul x y
  square_mem : ∀ x, ∃ a b : ℝ, mul x x = a • x + b • e

namespace SubspaceQuadraticLaw

open Classical in
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (S : SubspaceQuadraticLaw E)

lemma mul_add_right (x y z : E) : S.mul x (y + z) = S.mul x y + S.mul x z := by
  rw [S.mul_comm, S.mul_add, S.mul_comm y, S.mul_comm z]

lemma mul_smul_right (c : ℝ) (x y : E) : S.mul x (c • y) = c • S.mul x y := by
  rw [S.mul_comm, S.mul_smul, S.mul_comm]

lemma mul_e_right (x : E) : S.mul x S.e = x := by
  rw [S.mul_comm, S.mul_e]

lemma smul_e_inj {c₁ c₂ : ℝ} (h : c₁ • S.e = c₂ • S.e) : c₁ = c₂ := by
  have hsub : (c₁ - c₂) • S.e = 0 := by
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp hsub with hc | he
  · linarith
  · exact absurd he S.e_ne_zero

lemma square_coeff_unique {x : E} (hx : ¬ ∃ c : ℝ, x = c • S.e)
    {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ • x + b₁ • S.e = a₂ • x + b₂ • S.e) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
    have heq : (a₁ - a₂) • x = (b₂ - b₁) • S.e := by
      have h1 : (a₁ - a₂) • x + (b₁ - b₂) • S.e = 0 := by
        calc
          (a₁ - a₂) • x + (b₁ - b₂) • S.e = (a₁ • x + b₁ • S.e) - (a₂ • x + b₂ • S.e) := by
            module
          _ = 0 := by rw [h, sub_self]
      calc
        (a₁ - a₂) • x = ((a₁ - a₂) • x + (b₁ - b₂) • S.e) + (b₂ - b₁) • S.e := by module
        _ = (b₂ - b₁) • S.e := by rw [h1, zero_add]
    apply hx
    refine ⟨(a₁ - a₂)⁻¹ * (b₂ - b₁), ?_⟩
    calc
      x = (a₁ - a₂)⁻¹ • ((a₁ - a₂) • x) := by rw [inv_smul_smul₀ hsub]
      _ = (a₁ - a₂)⁻¹ • ((b₂ - b₁) • S.e) := by rw [heq]
      _ = ((a₁ - a₂)⁻¹ * (b₂ - b₁)) • S.e := by rw [smul_smul]
  subst ha
  have hb : b₁ • S.e = b₂ • S.e := add_left_cancel h
  exact ⟨rfl, S.smul_e_inj hb⟩

/-- Canonical linear coefficient `a(x)` in `x² = a(x) • x + b(x) • e`. -/
def coeffA (x : E) : ℝ :=
  open Classical in
  if h : ∃ c : ℝ, x = c • S.e then
    2 * Classical.choose h
  else
    Classical.choose (S.square_mem x)

/-- Canonical scalar coefficient `b(x)` in `x² = a(x) • x + b(x) • e`. -/
def coeffB (x : E) : ℝ :=
  open Classical in
  if h : ∃ c : ℝ, x = c • S.e then
    -(Classical.choose h) ^ 2
  else
    Classical.choose (Classical.choose_spec (S.square_mem x))

lemma coeffA_smul_e (c : ℝ) : S.coeffA (c • S.e) = 2 * c := by
  have h : ∃ d : ℝ, c • S.e = d • S.e := ⟨c, rfl⟩
  simp only [coeffA, h, ↓reduceDIte]
  have hd : c = Classical.choose h := S.smul_e_inj (Classical.choose_spec h)
  rw [← hd]

lemma coeffB_smul_e (c : ℝ) : S.coeffB (c • S.e) = -c ^ 2 := by
  have h : ∃ d : ℝ, c • S.e = d • S.e := ⟨c, rfl⟩
  simp only [coeffB, h, ↓reduceDIte]
  have hd : c = Classical.choose h := S.smul_e_inj (Classical.choose_spec h)
  rw [← hd]

lemma mul_self_eq (x : E) : S.mul x x = S.coeffA x • x + S.coeffB x • S.e := by
  by_cases h : ∃ c : ℝ, x = c • S.e
  · obtain ⟨c, rfl⟩ := h
    rw [S.coeffA_smul_e, S.coeffB_smul_e, S.mul_smul, S.mul_smul_right, S.mul_e]
    module
  · simp only [coeffA, coeffB, h, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (S.square_mem x))

lemma coeffA_unique {x : E} (hx : ¬ ∃ c : ℝ, x = c • S.e) {a b : ℝ}
    (h : S.mul x x = a • x + b • S.e) : a = S.coeffA x :=
  (S.square_coeff_unique hx (h.symm.trans (S.mul_self_eq x))).1

lemma coeffA_smul (r : ℝ) (x : E) : S.coeffA (r • x) = r * S.coeffA x := by
  by_cases hr : r = 0
  · subst hr
    have h0 : (0 : E) = (0 : ℝ) • S.e := by simp
    rw [zero_smul, h0, S.coeffA_smul_e]
    ring
  · by_cases hx : ∃ c : ℝ, x = c • S.e
    · obtain ⟨c, rfl⟩ := hx
      rw [smul_smul, S.coeffA_smul_e, S.coeffA_smul_e]
      ring
    · have hrx : ¬ ∃ c : ℝ, r • x = c • S.e := by
        rintro ⟨c, hc⟩
        apply hx
        refine ⟨r⁻¹ * c, ?_⟩
        calc
          x = r⁻¹ • (r • x) := by rw [inv_smul_smul₀ hr]
          _ = r⁻¹ • (c • S.e) := by rw [hc]
          _ = (r⁻¹ * c) • S.e := by rw [smul_smul]
      have hsq : S.mul (r • x) (r • x) =
          (r * S.coeffA x) • (r • x) + (r ^ 2 * S.coeffB x) • S.e := by
        rw [S.mul_smul, S.mul_smul_right, S.mul_self_eq]
        module
      exact (S.coeffA_unique hrx hsq).symm

lemma coeffA_add_smul_e (x : E) (c : ℝ) : S.coeffA (x + c • S.e) = S.coeffA x + 2 * c := by
  by_cases hx : ∃ d : ℝ, x = d • S.e
  · obtain ⟨d, rfl⟩ := hx
    have hsum : d • S.e + c • S.e = (d + c) • S.e := (add_smul d c S.e).symm
    rw [hsum, S.coeffA_smul_e, S.coeffA_smul_e]
    ring
  · have hxc : ¬ ∃ d : ℝ, x + c • S.e = d • S.e := by
      rintro ⟨d, hd⟩
      apply hx
      refine ⟨d - c, ?_⟩
      calc
        x = (x + c • S.e) - c • S.e := by abel
        _ = d • S.e - c • S.e := by rw [hd]
        _ = (d - c) • S.e := (sub_smul d c S.e).symm
    have hsq : S.mul (x + c • S.e) (x + c • S.e) =
        (S.coeffA x + 2 * c) • (x + c • S.e) +
          (S.coeffB x - c * S.coeffA x - c ^ 2) • S.e := by
      simp only [S.mul_add, S.mul_add_right, S.mul_smul, S.mul_smul_right,
        S.mul_e, S.mul_e_right, S.mul_self_eq]
      module
    exact (S.coeffA_unique hxc hsq).symm

lemma two_mul_eq (x y : E) :
    (2 : ℝ) • S.mul x y =
      (S.coeffA (x + y) - S.coeffA x) • x +
      (S.coeffA (x + y) - S.coeffA y) • y +
      (S.coeffB (x + y) - S.coeffB x - S.coeffB y) • S.e := by
  have hexp : S.mul (x + y) (x + y) = S.mul x x + (2 : ℝ) • S.mul x y + S.mul y y := by
    rw [S.mul_add, S.mul_add_right, S.mul_add_right, S.mul_comm y x]
    module
  have h1 : (2 : ℝ) • S.mul x y = S.mul (x + y) (x + y) - S.mul x x - S.mul y y := by
    rw [hexp]; abel
  rw [h1, S.mul_self_eq (x + y), S.mul_self_eq x, S.mul_self_eq y]
  module

lemma coeffA_add (x y : E) : S.coeffA (x + y) = S.coeffA x + S.coeffA y := by
  by_cases hx : ∃ c : ℝ, x = c • S.e
  · obtain ⟨c, rfl⟩ := hx
    rw [add_comm, S.coeffA_add_smul_e, S.coeffA_smul_e]
    ring
  · by_cases hy : ∃ c d : ℝ, y = c • S.e + d • x
    · obtain ⟨c, d, rfl⟩ := hy
      have hxy : x + (c • S.e + d • x) = (1 + d) • x + c • S.e := by module
      have hy' : c • S.e + d • x = d • x + c • S.e := add_comm _ _
      rw [hxy, hy', S.coeffA_add_smul_e, S.coeffA_add_smul_e, S.coeffA_smul, S.coeffA_smul]
      ring
    · have hindep : ∀ α β γ : ℝ, α • S.e + β • x + γ • y = 0 → α = 0 ∧ β = 0 ∧ γ = 0 := by
        intro α β γ hrel
        have hγ : γ = 0 := by
          by_contra hγ0
          apply hy
          refine ⟨-(γ⁻¹ * α), -(γ⁻¹ * β), ?_⟩
          have h1 : γ • y = -(α • S.e + β • x) := eq_neg_of_add_eq_zero_right hrel
          calc
            y = γ⁻¹ • (γ • y) := by rw [inv_smul_smul₀ hγ0]
            _ = γ⁻¹ • -(α • S.e + β • x) := by rw [h1]
            _ = -(γ⁻¹ * α) • S.e + -(γ⁻¹ * β) • x := by module
        subst hγ
        have hrel' : β • x + α • S.e = (0 : ℝ) • x + (0 : ℝ) • S.e := by
          simpa [zero_smul, add_zero, add_comm] using hrel
        have hpair := S.square_coeff_unique hx hrel'
        exact ⟨hpair.2, hpair.1, rfl⟩
      have hdouble : (2 : ℝ) • ((2 : ℝ) • S.mul x y) = (2 : ℝ) • S.mul x ((2 : ℝ) • y) := by
        rw [S.mul_smul_right, smul_smul]
      rw [S.two_mul_eq x y, S.two_mul_eq x ((2 : ℝ) • y)] at hdouble
      have hdiff :
          (2 * (S.coeffB (x + y) - S.coeffB x - S.coeffB y) -
              (S.coeffB (x + (2 : ℝ) • y) - S.coeffB x - S.coeffB ((2 : ℝ) • y))) • S.e +
          (2 * (S.coeffA (x + y) - S.coeffA x) -
              (S.coeffA (x + (2 : ℝ) • y) - S.coeffA x)) • x +
          (2 * (S.coeffA (x + y) - S.coeffA y) -
              2 * (S.coeffA (x + (2 : ℝ) • y) - S.coeffA ((2 : ℝ) • y))) • y = 0 := by
        have hsub :
            (2 : ℝ) • ((S.coeffA (x + y) - S.coeffA x) • x +
                (S.coeffA (x + y) - S.coeffA y) • y +
                (S.coeffB (x + y) - S.coeffB x - S.coeffB y) • S.e) -
              ((S.coeffA (x + (2 : ℝ) • y) - S.coeffA x) • x +
                (S.coeffA (x + (2 : ℝ) • y) - S.coeffA ((2 : ℝ) • y)) • ((2 : ℝ) • y) +
                (S.coeffB (x + (2 : ℝ) • y) - S.coeffB x - S.coeffB ((2 : ℝ) • y)) • S.e) = 0 := by
          rw [hdouble, sub_self]
        calc
          (2 * (S.coeffB (x + y) - S.coeffB x - S.coeffB y) -
                (S.coeffB (x + (2 : ℝ) • y) - S.coeffB x - S.coeffB ((2 : ℝ) • y))) • S.e +
            (2 * (S.coeffA (x + y) - S.coeffA x) -
                (S.coeffA (x + (2 : ℝ) • y) - S.coeffA x)) • x +
            (2 * (S.coeffA (x + y) - S.coeffA y) -
                2 * (S.coeffA (x + (2 : ℝ) • y) - S.coeffA ((2 : ℝ) • y))) • y
              = (2 : ℝ) • ((S.coeffA (x + y) - S.coeffA x) • x +
                  (S.coeffA (x + y) - S.coeffA y) • y +
                  (S.coeffB (x + y) - S.coeffB x - S.coeffB y) • S.e) -
                ((S.coeffA (x + (2 : ℝ) • y) - S.coeffA x) • x +
                  (S.coeffA (x + (2 : ℝ) • y) - S.coeffA ((2 : ℝ) • y)) • ((2 : ℝ) • y) +
                  (S.coeffB (x + (2 : ℝ) • y) - S.coeffB x - S.coeffB ((2 : ℝ) • y)) • S.e) := by
                module
          _ = 0 := hsub
      obtain ⟨_, hxcoeff, hycoeff⟩ := hindep _ _ _ hdiff
      have h2y : S.coeffA ((2 : ℝ) • y) = 2 * S.coeffA y := S.coeffA_smul 2 y
      linarith

/-- Canonical `QuadraticLaw` extracted purely from `x² ∈ ℝe + ℝx` (`e ≠ 0`). -/
def toQuadraticLaw : QuadraticLaw E where
  mul := S.mul
  e := S.e
  mul_e := S.mul_e
  mul_comm := S.mul_comm
  mul_add := S.mul_add
  mul_smul := S.mul_smul
  trace :=
    { toFun := fun x => S.coeffA x / 2
      map_add' := fun x y => by rw [S.coeffA_add]; ring
      map_smul' := fun c x => by simp [S.coeffA_smul]; ring }
  trace_e := by
    change S.coeffA S.e / 2 = 1
    have h1 : S.e = (1 : ℝ) • S.e := (one_smul ℝ S.e).symm
    conv_lhs => rw [h1, S.coeffA_smul_e]
    norm_num
  norm := fun x => -S.coeffB x
  square := fun x => by
    change S.mul x x = (2 : ℕ) • ((S.coeffA x / 2) • x) - (-S.coeffB x) • S.e
    have h2 : (2 : ℕ) • ((S.coeffA x / 2) • x) = S.coeffA x • x := by
      rw [(Nat.cast_smul_eq_nsmul ℝ 2 ((S.coeffA x / 2) • x)).symm, smul_smul]
      simp only [Nat.cast_ofNat]
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [S.mul_self_eq, h2]
    module

/-- In finite dimensions, the extracted trace equals the normalized endomorphism trace
`Tr(L_x) / dim E`. -/
theorem trace_eq_normalized_leftMul_trace [FiniteDimensional ℝ E] (x : E) :
    S.toQuadraticLaw.trace x =
      LinearMap.trace ℝ E (leftMul S.toQuadraticLaw x) / (Module.finrank ℝ E : ℝ) := by
  have htr := trace_leftMul S.toQuadraticLaw x
  have hdim_pos : 0 < Module.finrank ℝ E := by
    have : Nontrivial E := ⟨⟨S.e, 0, S.e_ne_zero⟩⟩
    exact Module.finrank_pos
  have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdim_pos)
  rw [htr, mul_div_cancel_left₀ _ hdim_ne]

end SubspaceQuadraticLaw

end

end Obelisk.Substrate
