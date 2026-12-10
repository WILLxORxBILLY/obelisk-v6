import ObeliskV6.Analysis.KrylovPBH

/-! # Guard entries for `ObeliskV6.Analysis.KrylovPBH`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.KrylovPBH — `ObeliskV6/Analysis/KrylovPBH.lean` -/

/--
info: 'ObeliskV6.Analysis.KrylovPBH.eq_zero_of_forall_pow_mem_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.eq_zero_of_forall_pow_mem_ker

/--
info: ObeliskV6.Analysis.KrylovPBH.eq_zero_of_forall_pow_mem_ker.{u_1, u_2, u_3} {K : Type u_1} {V : Type u_2} {U : Type u_3}
  [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup U] [Module K U]
  (L : Module.End K V) (R : V →ₗ[K] U) (hpbh : ∀ (μ : K) (w : V), (L : V → V) w = μ • w → (R : V → U) w = 0 → w = 0)
  (v : V) (hv : ∀ (k : ℕ), (R : V → U) ((L ^ k : V → V) v) = 0) : v = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.eq_zero_of_forall_pow_mem_ker

/--
info: 'ObeliskV6.Analysis.KrylovPBH.complex_ker_trivial_of_rational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.complex_ker_trivial_of_rational

/--
info: ObeliskV6.Analysis.KrylovPBH.complex_ker_trivial_of_rational.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] (f : (ι → ℚ) →ₗ[ℚ] ι → ℚ) (r : (ι → ℚ) →ₗ[ℚ] κ → ℚ)
  (F : (ι → ℂ) →ₗ[ℂ] ι → ℂ) (Rr : (ι → ℂ) →ₗ[ℂ] κ → ℂ)
  (hF :
    ∀ (v : ι → ℚ),
      ((F : (ι → ℂ) → ι → ℂ) fun (i : ι) => (↑(v i) : ℂ)) = fun (i : ι) => (↑((f : (ι → ℚ) → ι → ℚ) v i) : ℂ))
  (hR :
    ∀ (v : ι → ℚ),
      ((Rr : (ι → ℂ) → κ → ℂ) fun (i : ι) => (↑(v i) : ℂ)) = fun (j : κ) => (↑((r : (ι → ℚ) → κ → ℚ) v j) : ℂ))
  (hker : ∀ (v : ι → ℚ), (f : (ι → ℚ) → ι → ℚ) v = 0 → (r : (ι → ℚ) → κ → ℚ) v = 0 → v = 0) (w : ι → ℂ)
  (h1 : (F : (ι → ℂ) → ι → ℂ) w = 0) (h2 : (Rr : (ι → ℂ) → κ → ℂ) w = 0) : w = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.complex_ker_trivial_of_rational

/--
info: 'ObeliskV6.Analysis.KrylovPBH.rational_blind_eq_zero_of_complex_pbh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.rational_blind_eq_zero_of_complex_pbh

/--
info: ObeliskV6.Analysis.KrylovPBH.rational_blind_eq_zero_of_complex_pbh.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] (f : (ι → ℚ) →ₗ[ℚ] ι → ℚ) (r : (ι → ℚ) →ₗ[ℚ] κ → ℚ)
  (F : (ι → ℂ) →ₗ[ℂ] ι → ℂ) (Rr : (ι → ℂ) →ₗ[ℂ] κ → ℂ)
  (hF :
    ∀ (v : ι → ℚ),
      ((F : (ι → ℂ) → ι → ℂ) fun (i : ι) => (↑(v i) : ℂ)) = fun (i : ι) => (↑((f : (ι → ℚ) → ι → ℚ) v i) : ℂ))
  (hR :
    ∀ (v : ι → ℚ),
      ((Rr : (ι → ℂ) → κ → ℂ) fun (i : ι) => (↑(v i) : ℂ)) = fun (j : κ) => (↑((r : (ι → ℚ) → κ → ℚ) v j) : ℂ))
  (hker : ∀ (v : ι → ℚ), (f : (ι → ℚ) → ι → ℚ) v = 0 → (r : (ι → ℚ) → κ → ℚ) v = 0 → v = 0)
  (hpbh : ∀ (μ : ℂ), μ ≠ 0 → ∀ (w : ι → ℂ), (F : (ι → ℂ) → ι → ℂ) w = μ • w → (Rr : (ι → ℂ) → κ → ℂ) w = 0 → w = 0)
  (v : ι → ℚ) (hv : ∀ (k : ℕ), (r : (ι → ℚ) → κ → ℚ) ((f ^ k : (ι → ℚ) → ι → ℚ) v) = 0) : v = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.rational_blind_eq_zero_of_complex_pbh

/--
info: @[reducible] def ObeliskV6.Analysis.KrylovPBH.Tri : ℕ → Type :=
fun (n : ℕ) => { x : Fin n × Fin n // x.2 ≤ x.1 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.Tri

/--
info: def ObeliskV6.Analysis.KrylovPBH.extTri : {α : Type} →
  [Lean.Grind.CommRing α] → {n : ℕ} → (ObeliskV6.Analysis.KrylovPBH.Tri n → α) → ℕ → ℕ → α :=
fun {α : Type} [Lean.Grind.CommRing α] {n : ℕ} (u : ObeliskV6.Analysis.KrylovPBH.Tri n → α) (p q : ℕ) =>
  if h : q ≤ p ∧ p < n then u ⟨(⟨p, ⋯⟩, ⟨q, ⋯⟩), ⋯⟩ else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.extTri

/--
info: 'ObeliskV6.Analysis.KrylovPBH.extTri_cell' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.extTri_cell

/--
info: ObeliskV6.Analysis.KrylovPBH.extTri_cell {α : Type} [Lean.Grind.CommRing α] {n : ℕ}
  (u : ObeliskV6.Analysis.KrylovPBH.Tri n → α) (x : ObeliskV6.Analysis.KrylovPBH.Tri n) :
  ObeliskV6.Analysis.KrylovPBH.extTri u (↑(↑x : Fin n × Fin n).1 : ℕ) (↑(↑x : Fin n × Fin n).2 : ℕ) = u x
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.extTri_cell

/--
info: 'ObeliskV6.Analysis.KrylovPBH.extTri_of_inTri' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.extTri_of_inTri

/--
info: ObeliskV6.Analysis.KrylovPBH.extTri_of_inTri {α : Type} [Lean.Grind.CommRing α] {n : ℕ}
  (u : ObeliskV6.Analysis.KrylovPBH.Tri n → α) (p q : ℕ) (h : Obelisk.Readings.ConeReductions.inTri n p q) :
  ObeliskV6.Analysis.KrylovPBH.extTri u p q = u ⟨(⟨p, ⋯⟩, ⟨q, ⋯⟩), ⋯⟩
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.extTri_of_inTri

/--
info: 'ObeliskV6.Analysis.KrylovPBH.extTri_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.extTri_add

/--
info: ObeliskV6.Analysis.KrylovPBH.extTri_add {α : Type} [Lean.Grind.CommRing α] {n : ℕ}
  (u v : ObeliskV6.Analysis.KrylovPBH.Tri n → α) (p q : ℕ) :
  ObeliskV6.Analysis.KrylovPBH.extTri (fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => u y + v y) p q =
    ObeliskV6.Analysis.KrylovPBH.extTri u p q + ObeliskV6.Analysis.KrylovPBH.extTri v p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.extTri_add

/--
info: 'ObeliskV6.Analysis.KrylovPBH.extTri_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.extTri_mul_left

/--
info: ObeliskV6.Analysis.KrylovPBH.extTri_mul_left {α : Type} [Lean.Grind.CommRing α] {n : ℕ} (c : α)
  (u : ObeliskV6.Analysis.KrylovPBH.Tri n → α) (p q : ℕ) :
  ObeliskV6.Analysis.KrylovPBH.extTri (fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => c * u y) p q =
    c * ObeliskV6.Analysis.KrylovPBH.extTri u p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.extTri_mul_left

/--
info: 'ObeliskV6.Analysis.KrylovPBH.extTri_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.extTri_map

/--
info: ObeliskV6.Analysis.KrylovPBH.extTri_map {α : Type} [Lean.Grind.CommRing α] {n : ℕ}
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (u : ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) (p q : ℕ) :
  ObeliskV6.Analysis.KrylovPBH.extTri (fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => φ.toFun (u y)) p q =
    φ.toFun (ObeliskV6.Analysis.KrylovPBH.extTri u p q)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.extTri_map

/--
info: 'ObeliskV6.Analysis.KrylovPBH.triOp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.triOp_add

/--
info: ObeliskV6.Analysis.KrylovPBH.triOp_add {α : Type} [Lean.Grind.CommRing α] (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → α)
  (u v : ℕ → ℕ → α) (p q : ℕ) :
  Obelisk.Readings.ConeReductions.triOp n C (fun (a b : ℕ) => u a b + v a b) p q =
    Obelisk.Readings.ConeReductions.triOp n C u p q + Obelisk.Readings.ConeReductions.triOp n C v p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.triOp_add

/--
info: 'ObeliskV6.Analysis.KrylovPBH.triOp_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.triOp_mul_left

/--
info: ObeliskV6.Analysis.KrylovPBH.triOp_mul_left {α : Type} [Lean.Grind.CommRing α] (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → α) (c : α)
  (u : ℕ → ℕ → α) (p q : ℕ) :
  Obelisk.Readings.ConeReductions.triOp n C (fun (a b : ℕ) => c * u a b) p q =
    c * Obelisk.Readings.ConeReductions.triOp n C u p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.triOp_mul_left

/--
info: 'ObeliskV6.Analysis.KrylovPBH.triP_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.triP_add

/--
info: ObeliskV6.Analysis.KrylovPBH.triP_add {α : Type} [Lean.Grind.CommRing α] (half : α) (n : ℕ) (u v : ℕ → ℕ → α) (k : ℕ) :
  Obelisk.Readings.ConeReductions.triP half n (fun (a b : ℕ) => u a b + v a b) k =
    Obelisk.Readings.ConeReductions.triP half n u k + Obelisk.Readings.ConeReductions.triP half n v k
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.triP_add

/--
info: 'ObeliskV6.Analysis.KrylovPBH.triP_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.triP_mul_left

/--
info: ObeliskV6.Analysis.KrylovPBH.triP_mul_left {α : Type} [Lean.Grind.CommRing α] (half : α) (n : ℕ) (c : α) (u : ℕ → ℕ → α)
  (k : ℕ) :
  Obelisk.Readings.ConeReductions.triP half n (fun (a b : ℕ) => c * u a b) k =
    c * Obelisk.Readings.ConeReductions.triP half n u k
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.triP_mul_left

/--
info: 'ObeliskV6.Analysis.KrylovPBH.ratHom_map_triOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.ratHom_map_triOp

/--
info: ObeliskV6.Analysis.KrylovPBH.ratHom_map_triOp {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℚ) (u : ℕ → ℕ → ℚ) (p q : ℕ) :
  φ.toFun (Obelisk.Readings.ConeReductions.triOp n K u p q) =
    Obelisk.Readings.ConeReductions.triOp n (Obelisk.Readings.ConeReductions.liftKernel φ.toFun K)
      (fun (a b : ℕ) => φ.toFun (u a b)) p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.ratHom_map_triOp

/--
info: 'ObeliskV6.Analysis.KrylovPBH.ratHom_map_triP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.ratHom_map_triP

/--
info: ObeliskV6.Analysis.KrylovPBH.ratHom_map_triP {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ) (u : ℕ → ℕ → ℚ) (k : ℕ) :
  φ.toFun (Obelisk.Readings.ConeReductions.triP (1 / 2) n u k) =
    Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n (fun (a b : ℕ) => φ.toFun (u a b)) k
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.ratHom_map_triP

/--
info: def ObeliskV6.Analysis.KrylovPBH.sheetPair : {α : Type} →
  [inst : Lean.Grind.CommRing α] →
    Obelisk.Readings.ConeSpectralPBH.RatHom α →
      (n : ℕ) →
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) →
          ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α :=
fun {α : Type} [Lean.Grind.CommRing α] (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
    (w : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α)
    (x : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
  match x with
  | Sum.inl x =>
    Obelisk.Readings.ConeReductions.triOp n
      (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLEKernel n))
      (ObeliskV6.Analysis.KrylovPBH.extTri fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => w (Sum.inl y))
      (↑(↑x : Fin n × Fin n).1 : ℕ) (↑(↑x : Fin n × Fin n).2 : ℕ)
  | Sum.inr x =>
    Obelisk.Readings.ConeReductions.triOp n
      (Obelisk.Readings.ConeReductions.liftKernel φ.toFun (Obelisk.Readings.ConeReductions.sheetLITKernel n))
      (ObeliskV6.Analysis.KrylovPBH.extTri fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => w (Sum.inr y))
      (↑(↑x : Fin n × Fin n).1 : ℕ) (↑(↑x : Fin n × Fin n).2 : ℕ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.sheetPair

/--
info: def ObeliskV6.Analysis.KrylovPBH.pooledPair : {α : Type} →
  [inst : Lean.Grind.CommRing α] →
    Obelisk.Readings.ConeSpectralPBH.RatHom α →
      (n : ℕ) → (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) → Fin n → α :=
fun {α : Type} [Lean.Grind.CommRing α] (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
    (w : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) (k : Fin n) =>
  Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n
      (ObeliskV6.Analysis.KrylovPBH.extTri fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => w (Sum.inl y)) (↑k : ℕ) +
    Obelisk.Readings.ConeReductions.triP (φ.toFun (1 / 2)) n
      (ObeliskV6.Analysis.KrylovPBH.extTri fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => w (Sum.inr y)) (↑k : ℕ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.pooledPair

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPair_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPair_add

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPair_add {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
  (w w' : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) :
  (ObeliskV6.Analysis.KrylovPBH.sheetPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => w i + w' i) =
    fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
    ObeliskV6.Analysis.KrylovPBH.sheetPair φ n w i + ObeliskV6.Analysis.KrylovPBH.sheetPair φ n w' i
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPair_add

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPair_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPair_mul_left

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPair_mul_left {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ) (c : α)
  (w : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) :
  (ObeliskV6.Analysis.KrylovPBH.sheetPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => c * w i) =
    fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
    c * ObeliskV6.Analysis.KrylovPBH.sheetPair φ n w i
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPair_mul_left

/--
info: 'ObeliskV6.Analysis.KrylovPBH.pooledPair_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.pooledPair_add

/--
info: ObeliskV6.Analysis.KrylovPBH.pooledPair_add {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
  (w w' : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) :
  (ObeliskV6.Analysis.KrylovPBH.pooledPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => w i + w' i) =
    fun (k : Fin n) =>
    ObeliskV6.Analysis.KrylovPBH.pooledPair φ n w k + ObeliskV6.Analysis.KrylovPBH.pooledPair φ n w' k
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.pooledPair_add

/--
info: 'ObeliskV6.Analysis.KrylovPBH.pooledPair_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.pooledPair_mul_left

/--
info: ObeliskV6.Analysis.KrylovPBH.pooledPair_mul_left {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ) (c : α)
  (w : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → α) :
  (ObeliskV6.Analysis.KrylovPBH.pooledPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => c * w i) =
    fun (k : Fin n) => c * ObeliskV6.Analysis.KrylovPBH.pooledPair φ n w k
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.pooledPair_mul_left

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPair_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPair_map

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPair_map {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
  (v : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) :
  (ObeliskV6.Analysis.KrylovPBH.sheetPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => φ.toFun (v i)) =
    fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
    φ.toFun (ObeliskV6.Analysis.KrylovPBH.sheetPair Obelisk.Readings.ConeSpectralPBH.RatHom.id n v i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPair_map

/--
info: 'ObeliskV6.Analysis.KrylovPBH.pooledPair_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.pooledPair_map

/--
info: ObeliskV6.Analysis.KrylovPBH.pooledPair_map {α : Type} [Lean.Grind.CommRing α]
  (φ : Obelisk.Readings.ConeSpectralPBH.RatHom α) (n : ℕ)
  (v : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) :
  (ObeliskV6.Analysis.KrylovPBH.pooledPair φ n
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => φ.toFun (v i)) =
    fun (k : Fin n) =>
    φ.toFun (ObeliskV6.Analysis.KrylovPBH.pooledPair Obelisk.Readings.ConeSpectralPBH.RatHom.id n v k)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.pooledPair_map

/--
info: def ObeliskV6.Analysis.KrylovPBH.ratHomComplex : Obelisk.Readings.ConeSpectralPBH.RatHom ℂ :=
{ toFun := fun (q : ℚ) => (↑q : ℂ), map_zero := ObeliskV6.Analysis.KrylovPBH.ratHomComplex._proof_1,
  map_one := ObeliskV6.Analysis.KrylovPBH.ratHomComplex._proof_2,
  map_add := ObeliskV6.Analysis.KrylovPBH.ratHomComplex._proof_3,
  map_mul := ObeliskV6.Analysis.KrylovPBH.ratHomComplex._proof_4 }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.ratHomComplex

/--
info: def ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint : ℕ → Prop :=
fun (n : ℕ) =>
  ∀ (lam : ℂ),
    lam ≠ 0 →
      ¬(Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex n lam
            (Obelisk.Readings.ConeReductions.sheetLEKernel n) ∧
          Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex n lam
            (Obelisk.Readings.ConeReductions.sheetLITKernel n))
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint

/--
info: def ObeliskV6.Analysis.KrylovPBH.sheetPairQ : (n : ℕ) →
  (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →ₗ[ℚ]
    ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ :=
fun (n : ℕ) =>
  { toFun := ObeliskV6.Analysis.KrylovPBH.sheetPair Obelisk.Readings.ConeSpectralPBH.RatHom.id n, map_add' := ⋯,
    map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.sheetPairQ

/--
info: def ObeliskV6.Analysis.KrylovPBH.pooledPairQ : (n : ℕ) →
  (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →ₗ[ℚ] Fin n → ℚ :=
fun (n : ℕ) =>
  { toFun := ObeliskV6.Analysis.KrylovPBH.pooledPair Obelisk.Readings.ConeSpectralPBH.RatHom.id n, map_add' := ⋯,
    map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.pooledPairQ

/--
info: def ObeliskV6.Analysis.KrylovPBH.sheetPairC : (n : ℕ) →
  (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) →ₗ[ℂ]
    ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ :=
fun (n : ℕ) =>
  { toFun := ObeliskV6.Analysis.KrylovPBH.sheetPair ObeliskV6.Analysis.KrylovPBH.ratHomComplex n, map_add' := ⋯,
    map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.sheetPairC

/--
info: def ObeliskV6.Analysis.KrylovPBH.pooledPairC : (n : ℕ) →
  (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) →ₗ[ℂ] Fin n → ℂ :=
fun (n : ℕ) =>
  { toFun := ObeliskV6.Analysis.KrylovPBH.pooledPair ObeliskV6.Analysis.KrylovPBH.ratHomComplex n, map_add' := ⋯,
    map_smul' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.pooledPairC

/--
info: def ObeliskV6.Analysis.KrylovPBH.res : (n : ℕ) →
  Obelisk.Readings.ProductChannel.Vec → ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ :=
fun (n : ℕ) (v : Obelisk.Readings.ProductChannel.Vec)
    (x : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
  match x with
  | Sum.inl x => v Obelisk.Readings.ProductChannel.Side.E (↑(↑x : Fin n × Fin n).1 : ℕ) (↑(↑x : Fin n × Fin n).2 : ℕ)
  | Sum.inr x => v Obelisk.Readings.ProductChannel.Side.I (↑(↑x : Fin n × Fin n).2 : ℕ) (↑(↑x : Fin n × Fin n).1 : ℕ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.res

/--
info: def ObeliskV6.Analysis.KrylovPBH.unres : (n : ℕ) →
  (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) → Obelisk.Readings.ProductChannel.Vec :=
fun (n : ℕ) (u : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
    (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) =>
  match s with
  | Obelisk.Readings.ProductChannel.Side.E =>
    ObeliskV6.Analysis.KrylovPBH.extTri (fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => u (Sum.inl y)) i j
  | Obelisk.Readings.ProductChannel.Side.I =>
    ObeliskV6.Analysis.KrylovPBH.extTri (fun (y : ObeliskV6.Analysis.KrylovPBH.Tri n) => u (Sum.inr y)) j i
-/
#guard_msgs in
#print ObeliskV6.Analysis.KrylovPBH.unres

/--
info: 'ObeliskV6.Analysis.KrylovPBH.res_unres' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.res_unres

/--
info: ObeliskV6.Analysis.KrylovPBH.res_unres (n : ℕ)
  (u : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) :
  ObeliskV6.Analysis.KrylovPBH.res n (ObeliskV6.Analysis.KrylovPBH.unres n u) = u
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.res_unres

/--
info: 'ObeliskV6.Analysis.KrylovPBH.res_L0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.res_L0

/--
info: ObeliskV6.Analysis.KrylovPBH.res_L0 (n : ℕ) (hn : 1 ≤ n) (v : Obelisk.Readings.ProductChannel.Vec) :
  ObeliskV6.Analysis.KrylovPBH.res n (Obelisk.Readings.ProductChannel.L0 true n v) =
    (ObeliskV6.Analysis.KrylovPBH.sheetPairQ n :
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →
          ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
      (ObeliskV6.Analysis.KrylovPBH.res n v)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.res_L0

/--
info: 'ObeliskV6.Analysis.KrylovPBH.pooledPairQ_res' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.pooledPairQ_res

/--
info: ObeliskV6.Analysis.KrylovPBH.pooledPairQ_res (n : ℕ) (v : Obelisk.Readings.ProductChannel.Vec) (k : Fin n) :
  (ObeliskV6.Analysis.KrylovPBH.pooledPairQ n :
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) → Fin n → ℚ)
      (ObeliskV6.Analysis.KrylovPBH.res n v) k =
    Obelisk.Readings.ProductChannel.finePooled n v (↑k : ℕ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.pooledPairQ_res

/--
info: 'ObeliskV6.Analysis.KrylovPBH.res_iterOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.res_iterOp

/--
info: ObeliskV6.Analysis.KrylovPBH.res_iterOp (n : ℕ) (hn : 1 ≤ n) (v : Obelisk.Readings.ProductChannel.Vec) (k : ℕ) :
  ObeliskV6.Analysis.KrylovPBH.res n
      (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) k v) =
    (ObeliskV6.Analysis.KrylovPBH.sheetPairQ n ^ k :
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →
          ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
      (ObeliskV6.Analysis.KrylovPBH.res n v)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.res_iterOp

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPairQ_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPairQ_ker

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPairQ_ker (n : ℕ) (hn : 2 ≤ n)
  (u : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
  (h1 :
    (ObeliskV6.Analysis.KrylovPBH.sheetPairQ n :
          (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →
            ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
        u =
      0)
  (h2 :
    (ObeliskV6.Analysis.KrylovPBH.pooledPairQ n :
          (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) → Fin n → ℚ)
        u =
      0) :
  u = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPairQ_ker

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPairC_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPairC_cast

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPairC_cast (n : ℕ)
  (v : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) :
  ((ObeliskV6.Analysis.KrylovPBH.sheetPairC n :
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) →
          ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ)
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => (↑(v i) : ℂ)) =
    fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) =>
    (↑((ObeliskV6.Analysis.KrylovPBH.sheetPairQ n :
            (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) →
              ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ)
          v i) :
      ℂ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPairC_cast

/--
info: 'ObeliskV6.Analysis.KrylovPBH.pooledPairC_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.pooledPairC_cast

/--
info: ObeliskV6.Analysis.KrylovPBH.pooledPairC_cast (n : ℕ)
  (v : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) :
  ((ObeliskV6.Analysis.KrylovPBH.pooledPairC n :
        (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) → Fin n → ℂ)
      fun (i : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n) => (↑(v i) : ℂ)) =
    fun (k : Fin n) =>
    (↑((ObeliskV6.Analysis.KrylovPBH.pooledPairQ n :
            (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℚ) → Fin n → ℚ)
          v k) :
      ℂ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.pooledPairC_cast

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetPairC_pbh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetPairC_pbh

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetPairC_pbh (n : ℕ) (hn : 2 ≤ n) (hS2 : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint n)
  (μ : ℂ) (hμ : μ ≠ 0) (w : ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ)
  (h1 :
    (ObeliskV6.Analysis.KrylovPBH.sheetPairC n :
          (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) →
            ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ)
        w =
      μ • w)
  (h2 :
    (ObeliskV6.Analysis.KrylovPBH.pooledPairC n :
          (ObeliskV6.Analysis.KrylovPBH.Tri n ⊕ ObeliskV6.Analysis.KrylovPBH.Tri n → ℂ) → Fin n → ℂ)
        w =
      0) :
  w = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetPairC_pbh

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero (n : ℕ) (hn : 2 ≤ n)
  (hS2 : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint n) (v : Obelisk.Readings.ProductChannel.Vec)
  (hblind :
    ∀ (k m : ℕ),
      m < n →
        Obelisk.Readings.ProductChannel.finePooled n
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true n) k v) m =
          0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite n s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blindFlag_all_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blindFlag_all_eq_zero

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blindFlag_all_eq_zero (n : ℕ) (hn : 2 ≤ n)
  (hS2 : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint n) (v : Obelisk.Readings.ProductChannel.Vec)
  (hv : ∀ (k : ℕ), Obelisk.Readings.ConeReductions.ConeBlindFlag n k v) (s : Obelisk.Readings.ProductChannel.Side)
  (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite n s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blindFlag_all_eq_zero

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLE_two_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLE_two_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLE_two_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 2 lam
      (Obelisk.Readings.ConeReductions.sheetLEKernel 2)) :
  3 * lam ^ 2 + 23 * lam + 40 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLE_two_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetLIT_two_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetLIT_two_eigenvalue

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetLIT_two_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
  (h :
    Obelisk.Readings.ConeJointPBH.HasSheetEig ObeliskV6.Analysis.KrylovPBH.ratHomComplex 2 lam
      (Obelisk.Readings.ConeReductions.sheetLITKernel 2)) :
  3 * lam ^ 2 + 19 * lam + 24 = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetLIT_two_eigenvalue

/--
info: 'ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_two

/--
info: ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_two : ObeliskV6.Analysis.KrylovPBH.SheetsDisjoint 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.sheetsDisjoint_two

/--
info: 'ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_two

/--
info: ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_two (v : Obelisk.Readings.ProductChannel.Vec)
  (hblind :
    ∀ (k m : ℕ),
      m < 2 →
        Obelisk.Readings.ProductChannel.finePooled 2
            (Obelisk.Readings.ProductChannel.iterOp (Obelisk.Readings.ProductChannel.L0 true 2) k v) m =
          0)
  (s : Obelisk.Readings.ProductChannel.Side) (i j : ℕ) : Obelisk.Readings.ProductChannel.validSite 2 s i j → v s i j = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.KrylovPBH.cone_blind_over_time_eq_zero_two
