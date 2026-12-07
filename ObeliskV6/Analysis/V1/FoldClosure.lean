import Mathlib

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/FoldClosure.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing (tracker #225).

# When a folded view predicts itself

Agent-written (Claude Code subagent alpha-trion for the worker session on branch
`claude/stokes-hermitian-cone-c382c2`), 2026-11-14 UTC, **tracker #225**. Brief:
`records/runs/20261114-stokes-fold-breakthrough/LEAN-BRIEF.md`; notes:
`records/runs/20261114-stokes-fold-breakthrough/LEAN-NOTES.md`. Outside the build root (not
imported by `Obelisk.lean`); checked standalone against the main checkout's existing build. It
imports only Mathlib and no Obelisk module, and no existing module is changed.

**What is encoded, and what is not.** Every definition below is an agent's encoding of the
brief's statements F1 to F6. A "view" is a surjective linear map `P : V → W` (a fold, a shadow, a
coarse reading); a "law" is a map `L : V → V`. The fold of a finite set onto another is the sum
over fibres (`push`). Nothing here gives a meaning to A, to the 45° angle, to departure, to
activation, to L3 or to V (the theory's `V = L2·L3`; the letter `V` below is only the name of a
module), and no law of motion is chosen: the column law and the shear are examples, not
proposals. No definition is motivated by Canonicle or any other application.

## What is proved (plain words)

* **F1 (`closure_iff`, `closure_unique`).** A linear law `L` has a law `Lbar` on the view with
  `P ∘ L = Lbar ∘ P` exactly when `L` sends everything the view cannot see (the kernel of `P`)
  to something the view still cannot see. When it exists it is unique.
* **F2 (`closure_pow`).** Then the view also predicts every number of steps: `P ∘ Lᵏ = Lbarᵏ ∘ P`.
* **F3 (`family_closure_iff`).** For a family of laws, each closes exactly when each keeps the
  kernel.
* **F4 (`projectable_iff`).** For any map `f`, linear or not, the view has a map `fbar` with
  `P ∘ f = fbar ∘ P` exactly when moving the input by something the view cannot see never
  changes what the view sees of the output.
* **F5 (`push`, `push_total`, `push_add`, `push_smul`, `pushL`, `push_eq_zero_iff`,
  `pushL_surjective`).** The fold of a finite set `X` onto `Y` along `f`, summing the amounts over
  each fibre, keeps the total amount for every starting distribution, with no constant entering;
  it is linear; its kernel is the distributions whose sum over every fibre is zero; and it is
  onto when `f` is.
* **F6 (`push_fst`, `depth_independent_closes`, `shear`, `shearDelta`, `shear_breaks_closure`,
  `shearL`, `shear_no_closure`).** Folding a column `Θ × Wd` onto `Θ` sums down the column. A law
  that acts the same way at every depth closes on the fold. A law that swaps the two columns at
  one depth only does not: a distribution with zero fold is sent to one with non-zero fold, so no
  law on the fold predicts it.

## What is not established

Any reading of a view, a fold or a law as an object of the theory; the size of the predictive
leak when a law does not keep the kernel (only that it is non-zero, in the one example); anything
continuous (only finite sums are treated); any dynamics of the theory.
-/

namespace ObeliskV1.FoldClosure

open Finset

noncomputable section

/-! ## F1 to F4: closure of a view -/

section Closure

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- **F1.** A linear law closes on a surjective view exactly when it keeps the kernel. -/
theorem closure_iff (P : V →ₗ[R] W) (hP : Function.Surjective P) (L : V →ₗ[R] V) :
    (∃ Lbar : W →ₗ[R] W, P ∘ₗ L = Lbar ∘ₗ P) ↔ ∀ x, P x = 0 → P (L x) = 0 := by
  constructor
  · rintro ⟨Lbar, h⟩ x hx
    have := LinearMap.congr_fun h x
    simp only [LinearMap.comp_apply] at this
    rw [this, hx, map_zero]
  · intro hk
    have hPg : ∀ w, P (Function.surjInv hP w) = w := Function.surjInv_eq hP
    have key : ∀ x y, P x = P y → P (L x) = P (L y) := by
      intro x y hxy
      have := hk (x - y) (by rw [map_sub, hxy, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero] at this
    let Lbar : W →ₗ[R] W :=
      { toFun := fun w => P (L (Function.surjInv hP w))
        map_add' := fun w w' => by
          have := key (Function.surjInv hP (w + w'))
            (Function.surjInv hP w + Function.surjInv hP w') (by rw [map_add, hPg, hPg, hPg])
          simp only [this, map_add]
        map_smul' := fun c w => by
          have := key (Function.surjInv hP (c • w)) (c • Function.surjInv hP w)
            (by rw [map_smul, hPg, hPg])
          simp only [this, map_smul, RingHom.id_apply] }
    refine ⟨Lbar, ?_⟩
    ext x
    simp only [Lbar, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact key x (Function.surjInv hP (P x)) (by rw [hPg])

/-- **F1.** The law on the view, when it exists, is unique. -/
theorem closure_unique {P : V →ₗ[R] W} (hP : Function.Surjective P) {L : V →ₗ[R] V}
    {L1 L2 : W →ₗ[R] W} (h1 : P ∘ₗ L = L1 ∘ₗ P) (h2 : P ∘ₗ L = L2 ∘ₗ P) : L1 = L2 := by
  ext w
  obtain ⟨x, rfl⟩ := hP w
  have := LinearMap.congr_fun (h1.symm.trans h2) x
  simpa using this

/-- **F2.** A law that closes closes for every number of steps. -/
theorem closure_pow {P : V →ₗ[R] W} {L : V →ₗ[R] V} {Lbar : W →ₗ[R] W}
    (h : P ∘ₗ L = Lbar ∘ₗ P) (k : ℕ) : P ∘ₗ (L ^ k) = (Lbar ^ k) ∘ₗ P := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    ext x
    have h1 := LinearMap.congr_fun h ((L ^ k) x)
    have h2 := LinearMap.congr_fun ih x
    simp only [LinearMap.comp_apply] at h1 h2
    simp only [pow_succ', LinearMap.comp_apply, Module.End.mul_apply, h1, h2]

/-- **F3.** A family of laws closes exactly when every member keeps the kernel. -/
theorem family_closure_iff {ι : Type*} (P : V →ₗ[R] W) (hP : Function.Surjective P)
    (U : ι → V →ₗ[R] V) :
    (∀ t, ∃ Ubar : W →ₗ[R] W, P ∘ₗ U t = Ubar ∘ₗ P) ↔ ∀ t x, P x = 0 → P (U t x) = 0 :=
  forall_congr' fun t => closure_iff P hP (U t)

/-- **F4.** Any map, linear or not, passes to the view exactly when a shift the view cannot see
never changes what the view sees of the output. -/
theorem projectable_iff (P : V →ₗ[R] W) (hP : Function.Surjective P) (f : V → V) :
    (∃ fbar : W → W, ∀ x, P (f x) = fbar (P x)) ↔
      ∀ x k, P k = 0 → P (f (x + k)) = P (f x) := by
  constructor
  · rintro ⟨fbar, h⟩ x k hk
    rw [h, h, map_add, hk, add_zero]
  · intro hk
    refine ⟨fun w => P (f (Function.surjInv hP w)), fun x => ?_⟩
    have hy : P (Function.surjInv hP (P x)) = P x := Function.surjInv_eq hP _
    have := hk (Function.surjInv hP (P x)) (x - Function.surjInv hP (P x))
      (by rw [map_sub, hy, sub_self])
    have e : Function.surjInv hP (P x) + (x - Function.surjInv hP (P x)) = x := by abel
    rw [e] at this
    exact this

end Closure

/-! ## F5: the fold as a sum over fibres -/

section Push

variable {X Y : Type*} [Fintype X] [DecidableEq Y]

/-- ADDED candidate encoding, adopts nothing. The fold of a distribution `μ` on `X` along
`f : X → Y`: the amount at `y` is the sum of `μ` over the fibre of `y`. -/
def push (f : X → Y) (μ : X → ℝ) : Y → ℝ := fun y => ∑ x ∈ univ.filter (fun x => f x = y), μ x

/-- **F5.** The fold keeps the total amount, for every distribution. -/
theorem push_total [Fintype Y] (f : X → Y) (μ : X → ℝ) : ∑ y, push f μ y = ∑ x, μ x :=
  Finset.sum_fiberwise univ f μ

theorem push_add (f : X → Y) (μ ν : X → ℝ) : push f (μ + ν) = push f μ + push f ν := by
  funext y; simp [push, sum_add_distrib]

theorem push_smul (f : X → Y) (c : ℝ) (μ : X → ℝ) : push f (c • μ) = c • push f μ := by
  funext y; simp [push, mul_sum]

/-- ADDED candidate encoding, adopts nothing. The fold as a linear map. -/
def pushL (f : X → Y) : (X → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun := push f
  map_add' := push_add f
  map_smul' := push_smul f

theorem pushL_apply (f : X → Y) (μ : X → ℝ) : pushL f μ = push f μ := rfl

/-- **F5.** The kernel of the fold: the distributions summing to zero over every fibre. -/
theorem push_eq_zero_iff (f : X → Y) (δ : X → ℝ) :
    push f δ = 0 ↔ ∀ y, ∑ x ∈ univ.filter (fun x => f x = y), δ x = 0 := funext_iff

/-- **F5.** The fold is onto when `f` is. -/
theorem pushL_surjective [DecidableEq X] {f : X → Y} (hf : Function.Surjective f) :
    Function.Surjective (pushL f) := by
  intro ν
  refine ⟨fun x => if x = Function.surjInv hf (f x) then ν (f x) else 0, ?_⟩
  funext y
  rw [pushL_apply, push]
  have e : ∀ x ∈ univ.filter (fun x => f x = y),
      (if x = Function.surjInv hf (f x) then ν (f x) else 0)
        = if x = Function.surjInv hf y then ν y else 0 := by
    intro x hx
    rw [(Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  simp [Function.surjInv_eq hf y]

end Push

/-! ## F6: the column fold -/

section Column

variable {Θ Wd : Type*} [Fintype Θ] [Fintype Wd] [DecidableEq Θ]

/-- **F6.** Folding a column onto its first coordinate sums down the column. -/
theorem push_fst (ρ : Θ × Wd → ℝ) (θ : Θ) : push Prod.fst ρ θ = ∑ w, ρ (θ, w) := by
  unfold push
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp [Finset.sum_ite_eq']

/-- **F6.** A law that acts the same way at every depth closes on the column fold. -/
theorem depth_independent_closes (A : Θ → Θ → ℝ) (L : (Θ × Wd → ℝ) → (Θ × Wd → ℝ))
    (hL : ∀ ρ θ w, L ρ (θ, w) = ∑ θ', A θ θ' * ρ (θ', w)) (ρ : Θ × Wd → ℝ) (θ : Θ) :
    push Prod.fst (L ρ) θ = ∑ θ', A θ θ' * push Prod.fst ρ θ' := by
  simp_rw [push_fst, hL, Finset.mul_sum]
  exact Finset.sum_comm

end Column

/-- ADDED candidate encoding, adopts nothing. On `Fin 2 × Fin 2`, the law that leaves depth `0`
alone and swaps the two columns at depth `1`. An example only. -/
def shear (ρ : Fin 2 × Fin 2 → ℝ) : Fin 2 × Fin 2 → ℝ :=
  fun p => if p.2 = 0 then ρ p else ρ (1 - p.1, p.2)

/-- ADDED candidate encoding, adopts nothing. One unit up column `0` at depth `0`, one unit down
column `0` at depth `1`. -/
def shearDelta : Fin 2 × Fin 2 → ℝ :=
  fun p => if p = (0, 0) then 1 else if p = (0, 1) then -1 else 0

/-- **F6.** The shear sends a distribution with zero fold to one with non-zero fold. -/
theorem shear_breaks_closure :
    push Prod.fst shearDelta = 0 ∧ push Prod.fst (shear shearDelta) ≠ 0 := by
  constructor
  · funext θ
    rw [push_fst]
    fin_cases θ <;> simp [shearDelta, Fin.sum_univ_two]
  · intro h
    have := congrFun h 0
    rw [push_fst] at this
    simp [shear, shearDelta] at this

/-- ADDED candidate encoding, adopts nothing. The shear as a linear map. -/
def shearL : (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 × Fin 2 → ℝ) where
  toFun := shear
  map_add' a b := by
    funext p; simp only [shear, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c a := by
    funext p; simp only [shear, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

/-- **F6, with F1.** No linear law on the column fold predicts the shear. -/
theorem shear_no_closure :
    ¬ ∃ Lbar : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      pushL Prod.fst ∘ₗ shearL = Lbar ∘ₗ pushL (Prod.fst : Fin 2 × Fin 2 → Fin 2) := by
  rintro ⟨Lbar, h⟩
  have := LinearMap.congr_fun h shearDelta
  simp only [LinearMap.comp_apply, pushL_apply] at this
  rw [shear_breaks_closure.1, map_zero] at this
  exact shear_breaks_closure.2 this

end

end ObeliskV1.FoldClosure

#print axioms ObeliskV1.FoldClosure.closure_iff
#print axioms ObeliskV1.FoldClosure.closure_unique
#print axioms ObeliskV1.FoldClosure.closure_pow
#print axioms ObeliskV1.FoldClosure.family_closure_iff
#print axioms ObeliskV1.FoldClosure.projectable_iff
#print axioms ObeliskV1.FoldClosure.push_total
#print axioms ObeliskV1.FoldClosure.push_add
#print axioms ObeliskV1.FoldClosure.push_smul
#print axioms ObeliskV1.FoldClosure.pushL_apply
#print axioms ObeliskV1.FoldClosure.push_eq_zero_iff
#print axioms ObeliskV1.FoldClosure.pushL_surjective
#print axioms ObeliskV1.FoldClosure.push_fst
#print axioms ObeliskV1.FoldClosure.depth_independent_closes
#print axioms ObeliskV1.FoldClosure.shear_breaks_closure
#print axioms ObeliskV1.FoldClosure.shear_no_closure
