import Obelisk.Readings.Observability

/-!
# Reading: general-`n` `PBH-S` Schur reduction and `R L = K R + D` Krylov row-space reduction

Lean core only (`Obelisk.*` + Lean core; zero Mathlib/Physlib).
Inherits the discrete `Cone3D(n)` transport generator `L0`, 1D path generator `K1D`,
meridian pooled sensor `finePooled`, and cone defect `coneD` from `ProductChannel` and
`Observability`, and adds:

1. **Part A — General-`n` `PBH-S` Schur reduction** (polymorphic over `[Lean.Grind.CommRing α]`
   with explicit `half : α` satisfying `2 * half = 1`, instantiated to `Rat` with `half = 1/2`):
   * Exact outer-ring sensor block `PO` and explicit inverse `POInv` (`n ≥ 1`), with
     `PO_mul_POInv`, `POInv_mul_PO`, `POApply_POInvApply`, `POInvApply_POApply`,
     and `POApply_eq_zero_iff`.
   * Triangle coordinates `T_n`, interior/outer split `(I, O)`, `triP`, `triPI`, `triPO`,
     `triP_eq_triPI_add_triPO`, `triPI_last_zero`, and simplified lift `POInvApply_triPI_eq`.
   * Schur operator `schurOp` and **`schur_eigen_reduction`** (`n ≥ 2`), plus polynomial
     Bézout exclusion **`schur_coprime_excludes_eigenvector`** /
     **`schur_coprime_excludes_nonzero_eigenvector`**.
   * Decoupled two-sheet equivalence (`sheetLE`, `sheetLIT`, `L0_E_eq_sheetLE`,
     `L0_I_eq_sheetLIT`, `finePooled_eq_triP`) and exact `λ = 0` stationary closure for
     single sheets (`sheetLE_zero_mode_visible`, `sheetLIT_zero_mode_visible`, all `n ≥ 1`)
     and two-sheet `Cone3D(n)` (**`cone_L0_ker_cap_finePooled_eq_zero`**, all `n ≥ 2`)
     via the exact rational Dirichlet energy form and `2 × 2` boundary determinant
     `(n - 1)^2 / 16 > 0`.

2. **Part B — General-`n` `R L = K R + D` Krylov row-space reduction** (`∀ n ≥ 1`, `∀ k ≥ 1`):
   * Abstract recurrence `iter_R_L_recur` and `iter_R_L_recur_two` for `D = R L - K R`.
   * Corrected blind-flag theorem (`blind_ker_D_step1`, `blind_ker_D`) and exact Krylov
     kernel equivalence (`blindFlag_iff_R_and_D` for all `k ≥ 1`).
   * Explicit row-space span inclusions (`krylov_span_in_RD`, `RD_span_in_krylov`) with
     explicit triangular invertibility (`krylovToRD_rdToKrylov_u`, `krylovToRD_rdToKrylov_w0`, `rdToKrylov_krylovToRD`)
     and row-space / linear-independence equivalence (`krylov_rowSpace_equiv`).
   * Direct instantiation to `Cone3D(n)` via `Observability.finePooled_L0_cone_decomp`.
-/
namespace Obelisk.Readings.ConeReductions

open Obelisk Obelisk.EndpointKernel Obelisk.Readings.CellPermanent
open Obelisk.Readings.ProductChannel Obelisk.Readings.Observability

/-! ## 0. Polymorphic finite sums over `[Lean.Grind.CommRing α]` -/

section PolySums
variable {α : Type} [Lean.Grind.CommRing α]

/-- Finite sum `∑_{i < n} f i` in any commutative ring `α`. -/
def sumToG : Nat → (Nat → α) → α
  | 0, _ => 0
  | n + 1, f => sumToG n f + f n

theorem sumToG_succ (n : Nat) (f : Nat → α) :
    sumToG (n + 1) f = sumToG n f + f n := rfl

theorem sumToG_congr (n : Nat) (f g : Nat → α) (h : ∀ i, i < n → f i = g i) :
    sumToG n f = sumToG n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumToG]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumToG_zero (n : Nat) (f : Nat → α) (h : ∀ i, i < n → f i = 0) :
    sumToG n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumToG]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
    grind

theorem sumToG_add (n : Nat) (f g : Nat → α) :
    sumToG n (fun i => f i + g i) = sumToG n f + sumToG n g := by
  induction n with
  | zero => simp only [sumToG]; grind
  | succ n ih => simp only [sumToG, ih]; grind

theorem sumToG_sub (n : Nat) (f g : Nat → α) :
    sumToG n (fun i => f i - g i) = sumToG n f - sumToG n g := by
  induction n with
  | zero => simp only [sumToG]; grind
  | succ n ih => simp only [sumToG, ih]; grind

theorem sumToG_neg (n : Nat) (f : Nat → α) :
    sumToG n (fun i => -f i) = -sumToG n f := by
  induction n with
  | zero => simp only [sumToG]; grind
  | succ n ih => simp only [sumToG, ih]; grind

theorem sumToG_mul_left (n : Nat) (c : α) (f : Nat → α) :
    sumToG n (fun i => c * f i) = c * sumToG n f := by
  induction n with
  | zero => simp only [sumToG]; grind
  | succ n ih => simp only [sumToG, ih]; grind

theorem sumToG_mul_right (n : Nat) (c : α) (f : Nat → α) :
    sumToG n (fun i => f i * c) = sumToG n f * c := by
  induction n with
  | zero => simp only [sumToG]; grind
  | succ n ih => simp only [sumToG, ih]; grind

theorem sumToG_single (n k : Nat) (f : Nat → α) (hk : k < n)
    (hz : ∀ j, j < n → j ≠ k → f j = 0) :
    sumToG n f = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumToG]
    by_cases hkm : k = m
    · subst hkm
      rw [sumToG_zero k f (fun j hj => hz j (by omega) (by omega))]
      grind
    · rw [ih (by omega) (fun j hj hne => hz j (by omega) hne),
          hz m (by omega) (fun h => hkm h.symm)]
      grind

theorem sumToG_comm (n m : Nat) (f : Nat → Nat → α) :
    sumToG n (fun i => sumToG m (fun j => f i j)) =
      sumToG m (fun j => sumToG n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumToG]
    symm
    exact sumToG_zero m _ (fun _ _ => rfl)
  | succ n ih =>
    simp only [sumToG, ih]
    rw [← sumToG_add]

theorem sumToG_shift (m : Nat) (f : Nat → α) :
    sumToG (m + 1) f = f 0 + sumToG m (fun i => f (i + 1)) := by
  induction m with
  | zero => simp only [sumToG]; grind
  | succ m ih =>
    rw [sumToG_succ, ih, sumToG_succ]
    grind

theorem sumToG_split_last (n : Nat) (hn : 1 ≤ n) (f : Nat → α) :
    sumToG n f = sumToG (n - 1) f + f (n - 1) := by
  cases n with
  | zero => omega
  | succ m => rfl

end PolySums

theorem sumToG_eq_sumTo (n : Nat) (f : Nat → Rat) :
    sumToG n f = sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumToG, sumTo, ih]

/-! ## 1. Part A — Exact outer-ring sensor block `PO` & explicit inverse `POInv` (`n ≥ 1`) -/

section OuterBlock
variable {α : Type} [Lean.Grind.CommRing α]

/-- Outer-ring `n × n` sensor block `PO`: `(PO)_{k, j} = ([k = n - 1] + [k = j]) * half`
on `0 ≤ k, j < n`. Lower triangular with diagonal `(half, ..., half, 1)`. -/
def PO (half : α) (n k j : Nat) : α :=
  if k < n ∧ j < n then
    if k + 1 = n then (if j + 1 = n then 1 else half)
    else (if k = j then half else 0)
  else 0

/-- Explicit inverse `POInv` of `PO`: `2` on the first `n - 1` diagonal entries, `-1` on row
`n - 1` (`k < n - 1`), and `1` at `(n - 1, n - 1)`. -/
def POInv (n j k : Nat) : α :=
  if j < n ∧ k < n then
    if j + 1 = n then (if k + 1 = n then 1 else -1)
    else (if j = k then 2 else 0)
  else 0

/-- Apply `PO` to a vector `v : Nat → α` on `0 .. n - 1`. -/
def POApply (half : α) (n : Nat) (v : Nat → α) (k : Nat) : α :=
  if k < n then sumToG n (fun j => PO half n k j * v j) else 0

/-- Apply `POInv` to a vector `y : Nat → α` on `0 .. n - 1`. -/
def POInvApply (n : Nat) (y : Nat → α) (j : Nat) : α :=
  if j < n then sumToG n (fun k => POInv n j k * y k) else 0

theorem PO_eq_half_indicator (half : α) (hhalf : 2 * half = 1) (n k j : Nat)
    (hk : k < n) (hj : j < n) :
    PO half n k j = half * ((if k + 1 = n then (1 : α) else 0) + (if k = j then 1 else 0)) := by
  unfold PO
  simp only [hk, hj, and_self, ↓reduceIte]
  by_cases hkn : k + 1 = n
  · by_cases hjn : j + 1 = n
    · have hkj : k = j := by omega
      simp only [hjn, hkj, ↓reduceIte]
      grind
    · have hkj : k ≠ j := by omega
      simp only [hjn, hkj, ↓reduceIte]
      grind
  · by_cases hkj : k = j
    · simp only [hkj, ↓reduceIte]; grind
    · simp only [hkj, ↓reduceIte]; grind

theorem POApply_eq (half : α) (n : Nat) (hn : 1 ≤ n) (v : Nat → α) (k : Nat) (hk : k < n) :
    POApply half n v k =
      if k + 1 = n then sumToG (n - 1) (fun j => half * v j) + v (n - 1)
      else half * v k := by
  unfold POApply
  simp only [hk, ↓reduceIte]
  by_cases hkn : k + 1 = n
  · simp only [hkn, ↓reduceIte]
    rw [sumToG_split_last n hn]
    have h1 : sumToG (n - 1) (fun j => PO half n k j * v j) = sumToG (n - 1) (fun j => half * v j) := by
      apply sumToG_congr; intro j hj
      have hjlt : j < n := by omega
      have hjn : ¬ (j + 1 = n) := by omega
      simp [PO, hk, hjlt, hkn, hjn]
    have hlast : PO half n k (n - 1) * v (n - 1) = v (n - 1) := by
      have h1' : n - 1 < n := by omega
      have h2' : n - 1 + 1 = n := by omega
      simp [PO, hk, h1', hkn, h2']
      grind
    rw [h1, hlast]
  · simp only [hkn, ↓reduceIte]
    rw [sumToG_single n k _ hk (fun j hj hne => by
      have hkj : k ≠ j := fun h => hne h.symm
      simp [PO, hk, hj, hkn, hkj]; grind)]
    simp [PO, hk, hkn]

theorem POInvApply_eq (n : Nat) (hn : 1 ≤ n) (y : Nat → α) (j : Nat) (hj : j < n) :
    POInvApply n y j =
      if j + 1 = n then y (n - 1) - sumToG (n - 1) y
      else 2 * y j := by
  unfold POInvApply
  simp only [hj, ↓reduceIte]
  by_cases hjn : j + 1 = n
  · simp only [hjn, ↓reduceIte]
    rw [sumToG_split_last n hn]
    have h1 : sumToG (n - 1) (fun k => POInv n j k * y k) = sumToG (n - 1) (fun k => -y k) := by
      apply sumToG_congr; intro k hk
      have hklt : k < n := by omega
      have hkn : ¬ (k + 1 = n) := by omega
      simp [POInv, hj, hklt, hjn, hkn]
      grind
    have hlast : POInv n j (n - 1) * y (n - 1) = y (n - 1) := by
      have h1' : n - 1 < n := by omega
      have h2' : n - 1 + 1 = n := by omega
      simp [POInv, hj, h1', hjn, h2']
      grind
    rw [h1, sumToG_neg, hlast]
    grind
  · simp only [hjn, ↓reduceIte]
    rw [sumToG_single n j _ hj (fun k hk hne => by
      have hjk : j ≠ k := fun h => hne h.symm
      simp [POInv, hj, hk, hjn, hjk]; grind)]
    simp [POInv, hj, hjn]

/-- Right inverse identity `PO * POInv = I_n` (`n ≥ 1`). -/
theorem PO_mul_POInv (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 1 ≤ n)
    (k l : Nat) (hk : k < n) (hl : l < n) :
    sumToG n (fun j => PO half n k j * POInv n j l) = if k = l then 1 else 0 := by
  by_cases hkn : k + 1 = n
  · rw [sumToG_split_last n hn]
    have hlast : PO half n k (n - 1) * POInv n (n - 1) l = if l + 1 = n then 1 else -1 := by
      have h1' : n - 1 < n := by omega
      have h2' : n - 1 + 1 = n := by omega
      simp only [PO, POInv, hk, h1', hl, hkn, h2', and_self, ↓reduceIte]
      by_cases hln : l + 1 = n <;> simp [hln] <;> grind
    by_cases hln : l + 1 = n
    · have hkl : k = l := by omega
      simp only [hkl, ↓reduceIte]
      have hpref : sumToG (n - 1) (fun j => PO half n l j * POInv n j l) = 0 := by
        apply sumToG_zero; intro j hj
        have hjn : ¬ (j + 1 = n) := by omega
        have hjl : j ≠ l := by omega
        simp [PO, POInv, hk, hl, show j < n by omega, hjn, hjl]; grind
      rw [hpref]
      have hlast' : PO half n l (n - 1) * POInv n (n - 1) l = 1 := by
        rw [hkl] at hlast; rw [hlast]; simp [hln]
      rw [hlast']
      grind
    · have hkl : k ≠ l := by omega
      simp only [hkl, ↓reduceIte]
      have hpref : sumToG (n - 1) (fun j => PO half n k j * POInv n j l) = 1 := by
        rw [sumToG_single (n - 1) l _ (by omega) (fun j hj hne => by
          have hjn : ¬ (j + 1 = n) := by omega
          have hjl : j ≠ l := hne
          simp [PO, POInv, hk, hl, show j < n by omega, hjn, hjl]; grind)]
        simp [PO, POInv, hk, hl, hkn, hln]
        grind
      rw [hpref, hlast]
      simp [hln]; grind
  · rw [sumToG_single n k _ hk (fun j hj hne => by
      have hkj : k ≠ j := fun h => hne h.symm
      simp [PO, hk, hj, hkn, hkj]; grind)]
    by_cases hkl : k = l
    · subst hkl
      simp only [PO, POInv, hk, and_self, ↓reduceIte, hkn]
      grind
    · simp only [PO, POInv, hk, hl, and_self, ↓reduceIte, hkn, hkl]
      grind

/-- Left inverse identity `POInv * PO = I_n` (`n ≥ 1`). -/
theorem POInv_mul_PO (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 1 ≤ n)
    (j l : Nat) (hj : j < n) (hl : l < n) :
    sumToG n (fun k => POInv n j k * PO half n k l) = if j = l then 1 else 0 := by
  by_cases hjn : j + 1 = n
  · rw [sumToG_split_last n hn]
    have hlast : POInv n j (n - 1) * PO half n (n - 1) l = if l + 1 = n then 1 else half := by
      have h1' : n - 1 < n := by omega
      have h2' : n - 1 + 1 = n := by omega
      simp only [POInv, PO, hj, h1', hl, hjn, h2', and_self, ↓reduceIte]
      by_cases hln : l + 1 = n <;> simp [hln] <;> grind
    by_cases hln : l + 1 = n
    · have hjl : j = l := by omega
      simp only [hjl, ↓reduceIte]
      have hpref : sumToG (n - 1) (fun k => POInv n l k * PO half n k l) = 0 := by
        apply sumToG_zero; intro k hk
        have hkn : ¬ (k + 1 = n) := by omega
        have hkl : k ≠ l := by omega
        simp [POInv, PO, hj, hl, show k < n by omega, hkn, hkl]; grind
      rw [hpref]
      have hlast' : POInv n l (n - 1) * PO half n (n - 1) l = 1 := by
        rw [hjl] at hlast; rw [hlast]; simp [hln]
      rw [hlast']
      grind
    · have hjl : j ≠ l := by omega
      simp only [hjl, ↓reduceIte]
      have hpref : sumToG (n - 1) (fun k => POInv n j k * PO half n k l) = -half := by
        rw [sumToG_single (n - 1) l _ (by omega) (fun k hk hne => by
          have hkn : ¬ (k + 1 = n) := by omega
          simp [POInv, PO, hj, hl, show k < n by omega, hkn, hne]; grind)]
        simp [POInv, PO, hj, hl, hjn, hln]
        grind
      rw [hpref, hlast]
      simp [hln]; grind
  · rw [sumToG_single n j _ hj (fun k hk hne => by
      have hjk : j ≠ k := fun h => hne h.symm
      simp [POInv, hj, hk, hjn, hjk]; grind)]
    by_cases hjl : j = l
    · subst hjl
      simp only [POInv, PO, hj, and_self, ↓reduceIte, hjn]
      grind
    · simp only [POInv, PO, hj, hl, and_self, ↓reduceIte, hjn, hjl]
      grind

theorem POApply_POInvApply (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 1 ≤ n)
    (y : Nat → α) (k : Nat) (hk : k < n) :
    POApply half n (POInvApply n y) k = y k := by
  unfold POApply
  simp only [hk, ↓reduceIte]
  have hcongr : sumToG n (fun j => PO half n k j * POInvApply n y j) =
      sumToG n (fun j => sumToG n (fun l => PO half n k j * POInv n j l * y l)) := by
    apply sumToG_congr; intro j hj
    unfold POInvApply
    simp only [hj, ↓reduceIte]
    rw [← sumToG_mul_left]
    apply sumToG_congr; intro l _
    grind
  rw [hcongr, sumToG_comm]
  have hswap : sumToG n (fun l => sumToG n (fun j => PO half n k j * POInv n j l * y l)) =
      sumToG n (fun l => (if k = l then (1 : α) else 0) * y l) := by
    apply sumToG_congr; intro l hl
    rw [sumToG_mul_right, PO_mul_POInv half hhalf n hn k l hk hl]
  rw [hswap, sumToG_single n k _ hk (fun l _ hne => by
    have hkl : k ≠ l := fun h => hne h.symm
    simp [hkl]; grind)]
  simp; grind

theorem POInvApply_POApply (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 1 ≤ n)
    (v : Nat → α) (j : Nat) (hj : j < n) :
    POInvApply n (POApply half n v) j = v j := by
  unfold POInvApply
  simp only [hj, ↓reduceIte]
  have hcongr : sumToG n (fun k => POInv n j k * POApply half n v k) =
      sumToG n (fun k => sumToG n (fun l => POInv n j k * PO half n k l * v l)) := by
    apply sumToG_congr; intro k hk
    unfold POApply
    simp only [hk, ↓reduceIte]
    rw [← sumToG_mul_left]
    apply sumToG_congr; intro l _
    grind
  rw [hcongr, sumToG_comm]
  have hswap : sumToG n (fun l => sumToG n (fun k => POInv n j k * PO half n k l * v l)) =
      sumToG n (fun l => (if j = l then (1 : α) else 0) * v l) := by
    apply sumToG_congr; intro l hl
    rw [sumToG_mul_right, POInv_mul_PO half hhalf n hn j l hj hl]
  rw [hswap, sumToG_single n j _ hj (fun l _ hne => by
    have hjl : j ≠ l := fun h => hne h.symm
    simp [hjl]; grind)]
  simp; grind

theorem POApply_eq_zero_iff (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 1 ≤ n)
    (v : Nat → α) :
    (∀ k, k < n → POApply half n v k = 0) ↔ (∀ j, j < n → v j = 0) := by
  constructor
  · intro h j hj
    have hinv := POInvApply_POApply half hhalf n hn v j hj
    rw [← hinv]
    unfold POInvApply
    simp only [hj, ↓reduceIte]
    apply sumToG_zero; intro k hk
    rw [h k hk]; grind
  · intro h k hk
    unfold POApply
    simp only [hk, ↓reduceIte]
    apply sumToG_zero; intro j hj
    rw [h j hj]; grind

end OuterBlock

/-! ## 2. Triangle coordinates `T_n`, interior/outer split `(I, O)`, and sensor `triP` -/

section TriangleSplit
variable {α : Type} [Lean.Grind.CommRing α]

/-- Full `n`-layer triangle `T_n = {(p, q) | q ≤ p < n}` (`n(n + 1)/2` sites). -/
def inTri (n p q : Nat) : Prop := q ≤ p ∧ p < n

/-- Interior triangle `I = {(p, q) | q ≤ p < n - 1}` (`n(n - 1)/2` sites). -/
def inIntTri (n p q : Nat) : Prop := q ≤ p ∧ p + 1 < n

/-- Outer diagonal ring `O = {(n - 1, q) | q ≤ n - 1}` (`n` sites). -/
def inOuterTri (n p q : Nat) : Prop := q ≤ p ∧ p + 1 = n

/-- Sum over `T_n`: `∑_{p < n} ∑_{q ≤ p} f p q`. -/
def sumTri (n : Nat) (f : Nat → Nat → α) : α :=
  sumToG n (fun p => sumToG (p + 1) (fun q => f p q))

/-- Sum over the interior `I`: `∑_{p < n - 1} ∑_{q ≤ p} f p q`. -/
def sumIntTri (n : Nat) (f : Nat → Nat → α) : α :=
  sumToG (n - 1) (fun p => sumToG (p + 1) (fun q => f p q))

theorem sumTri_congr (n : Nat) (f g : Nat → Nat → α)
    (h : ∀ p q, inTri n p q → f p q = g p q) :
    sumTri n f = sumTri n g := by
  unfold sumTri
  apply sumToG_congr; intro p hp
  apply sumToG_congr; intro q hq
  exact h p q ⟨by omega, hp⟩

theorem sumIntTri_congr (n : Nat) (f g : Nat → Nat → α)
    (h : ∀ p q, inIntTri n p q → f p q = g p q) :
    sumIntTri n f = sumIntTri n g := by
  unfold sumIntTri
  apply sumToG_congr; intro p hp
  apply sumToG_congr; intro q hq
  exact h p q ⟨by omega, by omega⟩

theorem sumTri_zero (n : Nat) (f : Nat → Nat → α)
    (h : ∀ p q, inTri n p q → f p q = 0) :
    sumTri n f = 0 := by
  unfold sumTri
  apply sumToG_zero; intro p hp
  apply sumToG_zero; intro q hq
  exact h p q ⟨by omega, hp⟩

theorem sumIntTri_zero (n : Nat) (f : Nat → Nat → α)
    (h : ∀ p q, inIntTri n p q → f p q = 0) :
    sumIntTri n f = 0 := by
  unfold sumIntTri
  apply sumToG_zero; intro p hp
  apply sumToG_zero; intro q hq
  exact h p q ⟨by omega, by omega⟩

theorem sumTri_add (n : Nat) (f g : Nat → Nat → α) :
    sumTri n (fun p q => f p q + g p q) = sumTri n f + sumTri n g := by
  unfold sumTri
  rw [← sumToG_add]
  apply sumToG_congr; intro p _
  exact sumToG_add (p + 1) (fun q => f p q) (fun q => g p q)

theorem sumIntTri_add (n : Nat) (f g : Nat → Nat → α) :
    sumIntTri n (fun p q => f p q + g p q) = sumIntTri n f + sumIntTri n g := by
  unfold sumIntTri
  rw [← sumToG_add]
  apply sumToG_congr; intro p _
  exact sumToG_add (p + 1) (fun q => f p q) (fun q => g p q)

theorem sumTri_sub (n : Nat) (f g : Nat → Nat → α) :
    sumTri n (fun p q => f p q - g p q) = sumTri n f - sumTri n g := by
  unfold sumTri
  rw [← sumToG_sub]
  apply sumToG_congr; intro p _
  exact sumToG_sub (p + 1) (fun q => f p q) (fun q => g p q)

theorem sumTri_mul_left (n : Nat) (c : α) (f : Nat → Nat → α) :
    sumTri n (fun p q => c * f p q) = c * sumTri n f := by
  unfold sumTri
  rw [← sumToG_mul_left]
  apply sumToG_congr; intro p _
  exact sumToG_mul_left (p + 1) c (fun q => f p q)

theorem sumIntTri_mul_left (n : Nat) (c : α) (f : Nat → Nat → α) :
    sumIntTri n (fun p q => c * f p q) = c * sumIntTri n f := by
  unfold sumIntTri
  rw [← sumToG_mul_left]
  apply sumToG_congr; intro p _
  exact sumToG_mul_left (p + 1) c (fun q => f p q)

theorem sumTri_split_outer (n : Nat) (hn : 1 ≤ n) (f : Nat → Nat → α) :
    sumTri n f = sumIntTri n f + sumToG n (fun q => f (n - 1) q) := by
  unfold sumTri sumIntTri
  rw [sumToG_split_last n hn, show (n - 1) + 1 = n by omega]

/-- Single-sheet `n`-bin triangle sensor `triP`:
`triP half n u k = half * ∑_{(p, q) ∈ T_n} ([p = k] + [q = k]) u(p, q)`. -/
def triP (half : α) (n : Nat) (u : Nat → Nat → α) (k : Nat) : α :=
  if k < n then
    half * sumTri n (fun p q => ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * u p q)
  else 0

/-- Interior part `triPI` of `triP`, restricted to `I = {(p, q) | q ≤ p < n - 1}`. -/
def triPI (half : α) (n : Nat) (u : Nat → Nat → α) (k : Nat) : α :=
  if k < n then
    half * sumIntTri n (fun p q => ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * u p q)
  else 0

/-- Outer part `triPO` of `triP`, equal to `POApply half n (fun j => u (n - 1) j)`. -/
def triPO (half : α) (n : Nat) (u : Nat → Nat → α) (k : Nat) : α :=
  POApply half n (fun j => u (n - 1) j) k

theorem triP_congr (half : α) (n : Nat) (u v : Nat → Nat → α)
    (h : ∀ p q, inTri n p q → u p q = v p q) (k : Nat) :
    triP half n u k = triP half n v k := by
  unfold triP
  split
  · congr 1
    apply sumTri_congr; intro p q hpq
    rw [h p q hpq]
  · rfl

theorem triPI_congr (half : α) (n : Nat) (u v : Nat → Nat → α)
    (h : ∀ p q, inIntTri n p q → u p q = v p q) (k : Nat) :
    triPI half n u k = triPI half n v k := by
  unfold triPI
  split
  · congr 1
    apply sumIntTri_congr; intro p q hpq
    rw [h p q hpq]
  · rfl

theorem triPI_add (half : α) (n : Nat) (u v : Nat → Nat → α) (k : Nat) :
    triPI half n (fun p q => u p q + v p q) k = triPI half n u k + triPI half n v k := by
  unfold triPI
  split
  · have hsum : sumIntTri n (fun p q =>
        ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * (u p q + v p q)) =
        sumIntTri n (fun p q =>
          ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * u p q) +
        sumIntTri n (fun p q =>
          ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * v p q) := by
      rw [← sumIntTri_add]
      apply sumIntTri_congr; intro p q _; grind
    rw [hsum]; grind
  · grind

theorem triPI_scale (half : α) (n : Nat) (c : α) (u : Nat → Nat → α) (k : Nat) :
    triPI half n (fun p q => c * u p q) k = c * triPI half n u k := by
  unfold triPI
  split
  · have hsum : sumIntTri n (fun p q =>
        ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * (c * u p q)) =
        c * sumIntTri n (fun p q =>
          ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * u p q) := by
      rw [← sumIntTri_mul_left]
      apply sumIntTri_congr; intro p q _; grind
    rw [hsum]; grind
  · grind

theorem triP_eq_triPI_add_triPO (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 1 ≤ n)
    (u : Nat → Nat → α) (k : Nat) (hk : k < n) :
    triP half n u k = triPI half n u k + triPO half n u k := by
  unfold triP triPI triPO POApply
  simp only [hk, ↓reduceIte]
  rw [sumTri_split_outer n hn]
  have houter : half * sumToG n (fun q =>
      ((if n - 1 = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * u (n - 1) q) =
      sumToG n (fun q => PO half n k q * u (n - 1) q) := by
    rw [← sumToG_mul_left]
    apply sumToG_congr; intro q hq
    rw [PO_eq_half_indicator half hhalf n k q hk hq]
    have heq1 : (n - 1 = k) ↔ (k + 1 = n) := by omega
    have heq2 : (q = k) ↔ (k = q) := eq_comm
    simp only [heq1, heq2]
    grind
  rw [← houter]
  grind

theorem triPI_last_zero (half : α) (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → α) :
    triPI half n u (n - 1) = 0 := by
  unfold triPI
  have hlt : n - 1 < n := by omega
  simp only [hlt, ↓reduceIte]
  rw [sumIntTri_zero n _ (fun p q hpq => by
    have hp : p ≠ n - 1 := by have := hpq.2; omega
    have hq : q ≠ n - 1 := by have := hpq.1; have := hpq.2; omega
    simp [hp, hq]; grind)]
  grind

theorem sumToG_triPI_eq_sumIntTri (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 1 ≤ n)
    (u : Nat → Nat → α) :
    sumToG (n - 1) (fun k => triPI half n u k) = sumIntTri n u := by
  have hcongr : sumToG (n - 1) (fun k => triPI half n u k) =
      half * sumToG (n - 1) (fun k =>
        sumIntTri n (fun p q => ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * u p q)) := by
    rw [← sumToG_mul_left]
    apply sumToG_congr; intro k hk
    unfold triPI
    simp [show k < n by omega]
  rw [hcongr]
  unfold sumIntTri
  rw [sumToG_comm]
  have hswap : sumToG (n - 1) (fun p => sumToG (n - 1) (fun k =>
      sumToG (p + 1) (fun q => ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * u p q))) =
      sumToG (n - 1) (fun p => sumToG (p + 1) (fun q => (2 : α) * u p q)) := by
    apply sumToG_congr; intro p hp
    rw [sumToG_comm]
    apply sumToG_congr; intro q hq
    have hp1 : sumToG (n - 1) (fun k => if p = k then u p q else 0) = u p q := by
      rw [sumToG_single (n - 1) p _ hp (fun k _ hne => by
        have : p ≠ k := fun h => hne h.symm
        simp [this])]
      simp
    have hq1 : sumToG (n - 1) (fun k => if q = k then u p q else 0) = u p q := by
      rw [sumToG_single (n - 1) q _ (by omega) (fun k _ hne => by
        have : q ≠ k := fun h => hne h.symm
        simp [this])]
      simp
    have hsplit : sumToG (n - 1) (fun k => ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * u p q) =
        sumToG (n - 1) (fun k => if p = k then u p q else 0) +
        sumToG (n - 1) (fun k => if q = k then u p q else 0) := by
      rw [← sumToG_add]
      apply sumToG_congr; intro k _
      split <;> split <;> grind
    rw [hsplit, hp1, hq1]
    grind
  rw [hswap]
  have h2 : sumToG (n - 1) (fun p => sumToG (p + 1) (fun q => (2 : α) * u p q)) =
      (2 : α) * sumToG (n - 1) (fun p => sumToG (p + 1) (fun q => u p q)) := by
    rw [← sumToG_mul_left]
    apply sumToG_congr; intro p _
    exact sumToG_mul_left (p + 1) 2 (fun q => u p q)
  rw [h2]
  grind

/-- Simplified lift formula on the outer ring `O`:
`(P_O⁻¹ P_I v_I)(j) = 2 (P_I v_I)(j)` for `j < n - 1`, and `- ∑_{(p, q) ∈ I} v_I(p, q)` for `j = n - 1`. -/
theorem POInvApply_triPI_eq (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 1 ≤ n)
    (u : Nat → Nat → α) (j : Nat) (hj : j < n) :
    POInvApply n (triPI half n u) j =
      if j + 1 = n then - sumIntTri n u
      else 2 * triPI half n u j := by
  rw [POInvApply_eq n hn _ j hj, triPI_last_zero half n hn u,
      sumToG_triPI_eq_sumIntTri half hhalf n hn u]
  by_cases hjn : j + 1 = n <;> simp [hjn] <;> grind

end TriangleSplit

/-! ## 3. General-`n` Schur-complement theorem (`PBH-S` reduction) & Bézout exclusion -/

section SchurReduction
variable {α : Type} [Lean.Grind.CommRing α]

/-- Linear operator on `T_n` induced by a matrix kernel `C : Nat → Nat → Nat → Nat → α`. -/
def triOp (n : Nat) (C : Nat → Nat → Nat → Nat → α) (v : Nat → Nat → α) (p q : Nat) : α :=
  sumTri n (fun a b => C p q a b * v a b)

/-- Schur complement operator `S_C = C_II - C_IO P_O⁻¹ P_I` acting on interior vectors `vI` on `I`. -/
def schurOp (half : α) (n : Nat) (C : Nat → Nat → Nat → Nat → α)
    (vI : Nat → Nat → α) (p q : Nat) : α :=
  sumIntTri n (fun a b => C p q a b * vI a b) -
    sumToG n (fun j => C p q (n - 1) j * POInvApply n (triPI half n vI) j)

theorem triOp_congr (n : Nat) (C : Nat → Nat → Nat → Nat → α) (u v : Nat → Nat → α)
    (h : ∀ a b, inTri n a b → u a b = v a b) (p q : Nat) :
    triOp n C u p q = triOp n C v p q := by
  unfold triOp
  apply sumTri_congr; intro a b hab
  rw [h a b hab]

theorem triOp_add (n : Nat) (C : Nat → Nat → Nat → Nat → α) (u v : Nat → Nat → α) (p q : Nat) :
    triOp n C (fun a b => u a b + v a b) p q = triOp n C u p q + triOp n C v p q := by
  unfold triOp
  rw [← sumTri_add]
  apply sumTri_congr; intro a b _; grind

theorem triOp_scale (n : Nat) (C : Nat → Nat → Nat → Nat → α) (c : α) (u : Nat → Nat → α) (p q : Nat) :
    triOp n C (fun a b => c * u a b) p q = c * triOp n C u p q := by
  unfold triOp
  rw [← sumTri_mul_left]
  apply sumTri_congr; intro a b _; grind

theorem schurOp_congr (half : α) (n : Nat) (C : Nat → Nat → Nat → Nat → α) (u v : Nat → Nat → α)
    (h : ∀ a b, inIntTri n a b → u a b = v a b) (p q : Nat) :
    schurOp half n C u p q = schurOp half n C v p q := by
  unfold schurOp
  have h1 : sumIntTri n (fun a b => C p q a b * u a b) =
      sumIntTri n (fun a b => C p q a b * v a b) := by
    apply sumIntTri_congr; intro a b hab; rw [h a b hab]
  have h2 : sumToG n (fun j => C p q (n - 1) j * POInvApply n (triPI half n u) j) =
      sumToG n (fun j => C p q (n - 1) j * POInvApply n (triPI half n v) j) := by
    apply sumToG_congr; intro j hj
    have hpi : POInvApply n (triPI half n u) j = POInvApply n (triPI half n v) j := by
      unfold POInvApply
      simp only [hj, ↓reduceIte]
      apply sumToG_congr; intro k _
      rw [triPI_congr half n u v h k]
    rw [hpi]
  rw [h1, h2]

theorem schurOp_add (half : α) (n : Nat) (C : Nat → Nat → Nat → Nat → α)
    (u v : Nat → Nat → α) (p q : Nat) :
    schurOp half n C (fun a b => u a b + v a b) p q =
      schurOp half n C u p q + schurOp half n C v p q := by
  unfold schurOp
  have h1 : sumIntTri n (fun a b => C p q a b * (u a b + v a b)) =
      sumIntTri n (fun a b => C p q a b * u a b) +
      sumIntTri n (fun a b => C p q a b * v a b) := by
    rw [← sumIntTri_add]
    apply sumIntTri_congr; intro a b _; grind
  have h2 : sumToG n (fun j => C p q (n - 1) j * POInvApply n (triPI half n (fun a b => u a b + v a b)) j) =
      sumToG n (fun j => C p q (n - 1) j * POInvApply n (triPI half n u) j) +
      sumToG n (fun j => C p q (n - 1) j * POInvApply n (triPI half n v) j) := by
    rw [← sumToG_add]
    apply sumToG_congr; intro j hj
    have hpi : POInvApply n (triPI half n (fun a b => u a b + v a b)) j =
        POInvApply n (triPI half n u) j + POInvApply n (triPI half n v) j := by
      unfold POInvApply
      simp only [hj, ↓reduceIte]
      rw [← sumToG_add]
      apply sumToG_congr; intro k _
      rw [triPI_add]; grind
    rw [hpi]; grind
  rw [h1, h2]; grind

theorem schurOp_scale (half : α) (n : Nat) (C : Nat → Nat → Nat → Nat → α)
    (c : α) (u : Nat → Nat → α) (p q : Nat) :
    schurOp half n C (fun a b => c * u a b) p q = c * schurOp half n C u p q := by
  unfold schurOp
  have h1 : sumIntTri n (fun a b => C p q a b * (c * u a b)) =
      c * sumIntTri n (fun a b => C p q a b * u a b) := by
    rw [← sumIntTri_mul_left]
    apply sumIntTri_congr; intro a b _; grind
  have h2 : sumToG n (fun j => C p q (n - 1) j * POInvApply n (triPI half n (fun a b => c * u a b)) j) =
      c * sumToG n (fun j => C p q (n - 1) j * POInvApply n (triPI half n u) j) := by
    rw [← sumToG_mul_left]
    apply sumToG_congr; intro j hj
    have hpi : POInvApply n (triPI half n (fun a b => c * u a b)) j =
        c * POInvApply n (triPI half n u) j := by
      unfold POInvApply
      simp only [hj, ↓reduceIte]
      rw [← sumToG_mul_left]
      apply sumToG_congr; intro k _
      rw [triPI_scale]; grind
    rw [hpi]; grind
  rw [h1, h2]; grind

/-- **General-`n` `PBH-S` Schur Reduction (`∀ n ≥ 2`, all `[CommRing α]` with `2 * half = 1`):**
if `C v = λ v` on `T_n` and `triP v = 0`, then:
1. `v_O = - P_O⁻¹ P_I v_I`,
2. `S_C v_I = λ v_I` on `I`, and
3. if `S_C - λ I` is injective on `I`, then `v = 0` on all of `T_n`. -/
theorem schur_eigen_reduction (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 2 ≤ n)
    (C : Nat → Nat → Nat → Nat → α) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n C v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP half n v k = 0) :
    (∀ j, j < n → v (n - 1) j = - POInvApply n (triPI half n v) j) ∧
    (∀ p q, inIntTri n p q → schurOp half n C v p q = lam * v p q) ∧
    ((∀ uI : Nat → Nat → α,
        (∀ p q, inIntTri n p q → schurOp half n C uI p q = lam * uI p q) →
        ∀ p q, inIntTri n p q → uI p q = 0) →
      ∀ p q, inTri n p q → v p q = 0) := by
  have hn1 : 1 ≤ n := by omega
  have hvO : ∀ j, j < n → v (n - 1) j = - POInvApply n (triPI half n v) j := by
    have hsum : ∀ k, k < n → POApply half n (fun j => v (n - 1) j + POInvApply n (triPI half n v) j) k = 0 := by
      intro k hk
      unfold POApply
      simp only [hk, ↓reduceIte]
      have hadd : sumToG n (fun j => PO half n k j * (v (n - 1) j + POInvApply n (triPI half n v) j)) =
          POApply half n (fun j => v (n - 1) j) k + POApply half n (POInvApply n (triPI half n v)) k := by
        unfold POApply
        simp only [hk, ↓reduceIte]
        rw [← sumToG_add]
        apply sumToG_congr; intro j _; grind
      rw [hadd, POApply_POInvApply half hhalf n hn1 _ k hk]
      have htri := triP_eq_triPI_add_triPO half hhalf n hn1 v k hk
      unfold triPO at htri
      rw [hblind k hk] at htri
      grind
    have hz := (POApply_eq_zero_iff half hhalf n hn1 _).mp hsum
    intro j hj
    have hzj := hz j hj
    grind
  have hS : ∀ p q, inIntTri n p q → schurOp half n C v p q = lam * v p q := by
    intro p q hpq
    have hpq_tri : inTri n p q := ⟨hpq.1, by have := hpq.2; omega⟩
    have he := heig p q hpq_tri
    unfold triOp at he
    rw [sumTri_split_outer n hn1] at he
    have houter : sumToG n (fun j => C p q (n - 1) j * v (n - 1) j) =
        - sumToG n (fun j => C p q (n - 1) j * POInvApply n (triPI half n v) j) := by
      rw [← sumToG_neg]
      apply sumToG_congr; intro j hj
      rw [hvO j hj]; grind
    rw [houter] at he
    unfold schurOp
    grind
  refine ⟨hvO, hS, ?_⟩
  intro hinj p q hpq
  have hvI : ∀ a b, inIntTri n a b → v a b = 0 := hinj v hS
  by_cases hInt : p + 1 < n
  · exact hvI p q ⟨hpq.1, hInt⟩
  · have hpn : p = n - 1 := by have := hpq.2; omega
    subst hpn
    have hq : q < n := by have := hpq.1; have := hpq.2; omega
    rw [hvO q hq]
    have hpi : ∀ k, k < n → triPI half n v k = 0 := by
      intro k hk
      unfold triPI
      simp only [hk, ↓reduceIte]
      rw [sumIntTri_zero n _ (fun a b hab => by rw [hvI a b hab]; grind)]
      grind
    unfold POInvApply
    simp only [hq, ↓reduceIte]
    rw [sumToG_zero n _ (fun k hk => by rw [hpi k hk]; grind)]
    grind

/-! ### Polynomial ring `RingPoly α` over `[CommRing α]` and Bézout exclusion -/

/-- Univariate polynomial over `α`, stored in ascending order `[c_0, c_1, ...]`. -/
abbrev RingPoly (α : Type) := List α

def polyCoeff (p : RingPoly α) (k : Nat) : α :=
  match p, k with
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: rest, k + 1 => polyCoeff rest k

def polyAdd : RingPoly α → RingPoly α → RingPoly α
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyNeg (p : RingPoly α) : RingPoly α := p.map (fun a => -a)

def polySub (p q : RingPoly α) : RingPoly α := polyAdd p (polyNeg q)

def polyScale (c : α) (p : RingPoly α) : RingPoly α := p.map (fun a => c * a)

def polyMulX (p : RingPoly α) : RingPoly α := 0 :: p

def polyMul : RingPoly α → RingPoly α → RingPoly α
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (polyMulX (polyMul p q))

def polyEval (p : RingPoly α) (x : α) : α :=
  match p with
  | [] => 0
  | a :: rest => a + x * polyEval rest x

def polyEq (p q : RingPoly α) : Prop := ∀ k, polyCoeff p k = polyCoeff q k

theorem polyEval_add (p q : RingPoly α) (x : α) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => cases q <;> simp [polyAdd, polyEval] <;> grind
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]; grind
    | cons b q => simp only [polyAdd, polyEval, ih]; grind

theorem polyEval_scale (c : α) (p : RingPoly α) (x : α) :
    polyEval (polyScale c p) x = c * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval]; grind
  | cons a p ih =>
    change (c * a) + x * polyEval (polyScale c p) x = c * (a + x * polyEval p x)
    rw [ih]; grind

theorem polyEval_mulX (p : RingPoly α) (x : α) :
    polyEval (polyMulX p) x = x * polyEval p x := by
  simp [polyMulX, polyEval]; grind

theorem polyEval_mul (p q : RingPoly α) (x : α) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMul, polyEval]; grind
  | cons a p ih =>
    simp only [polyMul, polyEval_add, polyEval_scale, polyEval_mulX, polyEval, ih]
    grind

theorem polyCoeff_add (p q : RingPoly α) (k : Nat) :
    polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k := by
  induction p generalizing q k with
  | nil => cases k <;> simp [polyAdd, polyCoeff] <;> grind
  | cons a p ih =>
    cases q with
    | nil => cases k <;> simp [polyAdd, polyCoeff] <;> grind
    | cons b q =>
      cases k with
      | zero => simp [polyAdd, polyCoeff]
      | succ k => simp [polyAdd, polyCoeff, ih]

theorem polyCoeff_scale (c : α) (p : RingPoly α) (k : Nat) :
    polyCoeff (polyScale c p) k = c * polyCoeff p k := by
  induction p generalizing k with
  | nil => cases k <;> simp [polyScale, polyCoeff] <;> grind
  | cons a p ih =>
    cases k with
    | zero => simp [polyScale, polyCoeff]
    | succ k => simpa [polyScale, polyCoeff] using ih k

theorem polyCoeff_beyond (p : RingPoly α) (k : Nat) (hk : p.length ≤ k) :
    polyCoeff p k = 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    cases k with
    | zero => simp at hk
    | succ k => exact ih k (by simp at hk; omega)

theorem polyEval_congr (p q : RingPoly α) (h : polyEq p q) (x : α) :
    polyEval p x = polyEval q x := by
  have hsum : ∀ (f : RingPoly α) (n : Nat), f.length ≤ n →
      polyEval f x = sumToG n (fun k => polyCoeff f k * x ^ k) := by
    intro f
    induction f with
    | nil =>
      intro n _
      simp only [polyEval]
      symm; exact sumToG_zero n _ (fun k _ => by simp [polyCoeff]; grind)
    | cons a f ih =>
      intro n hn
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [polyEval]
        rw [ih n (by simp at hn; omega), sumToG_shift]
        simp only [polyCoeff]
        have hpow0 : (x ^ 0 : α) = 1 := by grind
        have hmul : sumToG n (fun i => polyCoeff f i * x ^ (i + 1)) =
            x * sumToG n (fun k => polyCoeff f k * x ^ k) := by
          rw [← sumToG_mul_left]
          apply sumToG_congr; intro i _
          have hpow1 : (x ^ (i + 1) : α) = x ^ i * x := by grind
          rw [hpow1]; grind
        rw [hpow0, hmul]; grind
  rw [hsum p (max p.length q.length) (Nat.le_max_left _ _),
      hsum q (max p.length q.length) (Nat.le_max_right _ _)]
  apply sumToG_congr; intro k _; rw [h k]

/-- Evaluate polynomial `p(T)` at an operator `T : (Nat → Nat → α) → (Nat → Nat → α)` on `Nat → Nat → α`. -/
def evalMat2 (T : (Nat → Nat → α) → (Nat → Nat → α)) :
    RingPoly α → (Nat → Nat → α) → (Nat → Nat → α)
  | [], _ => fun _ _ => 0
  | a :: p, v => fun r c => a * v r c + T (evalMat2 T p v) r c

theorem evalMat2_eigen (dom : Nat → Nat → Prop) (T : (Nat → Nat → α) → (Nat → Nat → α))
    (hT_congr : ∀ u v, (∀ a b, dom a b → u a b = v a b) → ∀ p q, dom p q → T u p q = T v p q)
    (hT_scale : ∀ c u p q, dom p q → T (fun a b => c * u a b) p q = c * T u p q)
    (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, dom p q → T v p q = lam * v p q)
    (f : RingPoly α) :
    ∀ p q, dom p q → evalMat2 T f v p q = polyEval f lam * v p q := by
  induction f with
  | nil =>
    intro p q _
    simp [evalMat2, polyEval]; grind
  | cons a f ih =>
    intro p q hpq
    simp only [evalMat2, polyEval]
    rw [hT_congr (evalMat2 T f v) (fun x y => polyEval f lam * v x y) ih p q hpq,
        hT_scale (polyEval f lam) v p q hpq,
        heig p q hpq]
    grind

theorem tri_eq_zero_of_int_zero (half : α) (n : Nat) (v : Nat → Nat → α)
    (hvO : ∀ j, j < n → v (n - 1) j = - POInvApply n (triPI half n v) j)
    (hvI : ∀ p q, inIntTri n p q → v p q = 0) :
    ∀ p q, inTri n p q → v p q = 0 := by
  intro p q hpq
  by_cases hInt : p + 1 < n
  · exact hvI p q ⟨hpq.1, hInt⟩
  · have hpn : p = n - 1 := by have := hpq.2; omega
    subst hpn
    have hq : q < n := by have := hpq.1; have := hpq.2; omega
    rw [hvO q hq]
    have hpi : ∀ k, k < n → triPI half n v k = 0 := by
      intro k hk
      unfold triPI
      simp only [hk, ↓reduceIte]
      rw [sumIntTri_zero n _ (fun a b hab => by rw [hvI a b hab]; grind)]
      grind
    unfold POInvApply
    simp only [hq, ↓reduceIte]
    rw [sumToG_zero n _ (fun k hk => by rw [hpi k hk]; grind)]
    grind

/-- **Bézout spectral-disjointness root exclusion (`PBH-S` root form):**
if `C v = λ v` on `T_n`, `triP v = 0`, `polyEval f λ = 0`, `h(S_C) = 0` on `I`, and
`U * f + V * h = 1`, then `v = 0` on all of `T_n`. -/
theorem schur_coprime_excludes_root (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 2 ≤ n)
    (C : Nat → Nat → Nat → Nat → α) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n C v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP half n v k = 0)
    (f h U V : RingPoly α)
    (hroot : polyEval f lam = 0)
    (hh : ∀ uI : Nat → Nat → α, ∀ p q, inIntTri n p q →
      evalMat2 (schurOp half n C) h uI p q = 0)
    (hbez : polyEq (polyAdd (polyMul U f) (polyMul V h)) [1]) :
    ∀ p q, inTri n p q → v p q = 0 := by
  have hred := schur_eigen_reduction half hhalf n hn C lam v heig hblind
  have h1 : polyEval (polyAdd (polyMul U f) (polyMul V h)) lam = 1 := by
    rw [polyEval_congr _ [1] hbez lam]
    simp [polyEval]; grind
  rw [polyEval_add, polyEval_mul, polyEval_mul, hroot] at h1
  have hhl_eig : ∀ p q, inIntTri n p q →
      evalMat2 (schurOp half n C) h v p q = polyEval h lam * v p q :=
    evalMat2_eigen (inIntTri n) (schurOp half n C)
      (fun u₁ u₂ hu p q _ => schurOp_congr half n C u₁ u₂ hu p q)
      (fun c u p q _ => schurOp_scale half n C c u p q)
      lam v hred.2.1 h
  have hvI : ∀ p q, inIntTri n p q → v p q = 0 := by
    intro p q hpq
    have h0 := hhl_eig p q hpq
    rw [hh v p q hpq] at h0
    have hmul : (polyEval U lam * 0 + polyEval V lam * polyEval h lam) * v p q = 1 * v p q := by
      rw [h1]
    grind
  exact tri_eq_zero_of_int_zero half n v hred.1 hvI

/-- **Bézout spectral-disjointness eigenvector exclusion (`PBH-S` operator form):**
if `C v = λ v` on `T_n`, `triP v = 0`, `f(C) v = 0` on `T_n`, `h(S_C) v = 0` on `I`, and
`U * f + V * h = 1`, then `v = 0` on all of `T_n` (for ANY commutative ring `α`, even with
zero divisors). -/
theorem schur_coprime_excludes_eigenvector (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 2 ≤ n)
    (C : Nat → Nat → Nat → Nat → α) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n C v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP half n v k = 0)
    (f h U V : RingPoly α)
    (hf : ∀ p q, inTri n p q → evalMat2 (triOp n C) f v p q = 0)
    (hh : ∀ p q, inIntTri n p q → evalMat2 (schurOp half n C) h v p q = 0)
    (hbez : polyEq (polyAdd (polyMul U f) (polyMul V h)) [1]) :
    ∀ p q, inTri n p q → v p q = 0 := by
  have hred := schur_eigen_reduction half hhalf n hn C lam v heig hblind
  have h1 : polyEval (polyAdd (polyMul U f) (polyMul V h)) lam = 1 := by
    rw [polyEval_congr _ [1] hbez lam]
    simp [polyEval]; grind
  rw [polyEval_add, polyEval_mul, polyEval_mul] at h1
  have hfl_eig : ∀ p q, inTri n p q →
      evalMat2 (triOp n C) f v p q = polyEval f lam * v p q :=
    evalMat2_eigen (inTri n) (triOp n C)
      (fun u₁ u₂ hu p q _ => triOp_congr n C u₁ u₂ hu p q)
      (fun c u p q _ => triOp_scale n C c u p q)
      lam v heig f
  have hhl_eig : ∀ p q, inIntTri n p q →
      evalMat2 (schurOp half n C) h v p q = polyEval h lam * v p q :=
    evalMat2_eigen (inIntTri n) (schurOp half n C)
      (fun u₁ u₂ hu p q _ => schurOp_congr half n C u₁ u₂ hu p q)
      (fun c u p q _ => schurOp_scale half n C c u p q)
      lam v hred.2.1 h
  have hvI : ∀ p q, inIntTri n p q → v p q = 0 := by
    intro p q hpq
    have hpt : inTri n p q := ⟨hpq.1, by have := hpq.2; omega⟩
    have hf0 := hfl_eig p q hpt
    rw [hf p q hpt] at hf0
    have hh0 := hhl_eig p q hpq
    rw [hh p q hpq] at hh0
    have hmul : (polyEval U lam * polyEval f lam + polyEval V lam * polyEval h lam) * v p q = 1 * v p q := by
      rw [h1]
    grind
  exact tri_eq_zero_of_int_zero half n v hred.1 hvI

/-- **Bézout reduced-polynomial exclusion (`x * f(x)` annihilates `C`, `λ` regular):**
if `C v = λ v` on `T_n`, `triP v = 0`, `λ` is regular (`∀ x, λ * x = 0 → x = 0`, e.g. `λ ≠ 0`
in a field), `(x * f(x))(C) v = 0` on `T_n`, `h(S_C) v = 0` on `I`, and `U * f + V * h = 1`,
then `v = 0` on all of `T_n`. -/
theorem schur_coprime_excludes_nonzero_eigenvector (half : α) (hhalf : 2 * half = 1) (n : Nat) (hn : 2 ≤ n)
    (C : Nat → Nat → Nat → Nat → α) (lam : α) (hlam : ∀ x : α, lam * x = 0 → x = 0)
    (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n C v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP half n v k = 0)
    (f h U V : RingPoly α)
    (hf : ∀ p q, inTri n p q → evalMat2 (triOp n C) (polyMulX f) v p q = 0)
    (hh : ∀ p q, inIntTri n p q → evalMat2 (schurOp half n C) h v p q = 0)
    (hbez : polyEq (polyAdd (polyMul U f) (polyMul V h)) [1]) :
    ∀ p q, inTri n p q → v p q = 0 := by
  have hred := schur_eigen_reduction half hhalf n hn C lam v heig hblind
  have h1 : polyEval (polyAdd (polyMul U f) (polyMul V h)) lam = 1 := by
    rw [polyEval_congr _ [1] hbez lam]
    simp [polyEval]; grind
  rw [polyEval_add, polyEval_mul, polyEval_mul] at h1
  have hfl_eig : ∀ p q, inTri n p q →
      evalMat2 (triOp n C) (polyMulX f) v p q = polyEval (polyMulX f) lam * v p q :=
    evalMat2_eigen (inTri n) (triOp n C)
      (fun u₁ u₂ hu p q _ => triOp_congr n C u₁ u₂ hu p q)
      (fun c u p q _ => triOp_scale n C c u p q)
      lam v heig (polyMulX f)
  have hhl_eig : ∀ p q, inIntTri n p q →
      evalMat2 (schurOp half n C) h v p q = polyEval h lam * v p q :=
    evalMat2_eigen (inIntTri n) (schurOp half n C)
      (fun u₁ u₂ hu p q _ => schurOp_congr half n C u₁ u₂ hu p q)
      (fun c u p q _ => schurOp_scale half n C c u p q)
      lam v hred.2.1 h
  have hvI : ∀ p q, inIntTri n p q → v p q = 0 := by
    intro p q hpq
    have hpt : inTri n p q := ⟨hpq.1, by have := hpq.2; omega⟩
    have hf0 := hfl_eig p q hpt
    rw [hf p q hpt, polyEval_mulX] at hf0
    have hfv : polyEval f lam * v p q = 0 := hlam _ (by grind)
    have hh0 := hhl_eig p q hpq
    rw [hh p q hpq] at hh0
    have hmul : (polyEval U lam * polyEval f lam + polyEval V lam * polyEval h lam) * v p q = 1 * v p q := by
      rw [h1]
    grind
  exact tri_eq_zero_of_int_zero half n v hred.1 hvI

end SchurReduction


/-! ## 4. Decoupled Two-Sheet Equivalence (`L0 true n ↔ sheetLE ⊕ sheetLIT`) & `λ = 0` Closure -/

section TwoSheetEquivalence

/-- Radial ring weight `r_p = (2p + 1) / (2n)` on `Cone3D(n)`. -/
def coneR (n p : Nat) : Rat :=
  ((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)

/-- Outer face radius `r̂_p = (p + 1) / n` on `Cone3D(n)`. -/
def coneRH (n p : Nat) : Rat :=
  ((p + 1 : Nat) : Rat) / (n : Rat)

/-- Exterior stationary invariant measure `vol_E(p, q)` on `T_n`. -/
def volE (n p q : Nat) : Rat :=
  if p = q then coneR n p / 2 else coneR n p

/-- Interior-transposed stationary invariant measure `vol_I^T(p, q)` on `T_n`. -/
def volIT (n p q : Nat) : Rat :=
  if p = q then coneR n q / 2 else coneR n q

/-- Closed-form exterior sheet generator `L_E` on `T_n` (`decouple2.py:L_E_closed`). -/
def sheetLE (n : Nat) (u : Nat → Nat → Rat) (p q : Nat) : Rat :=
  if q ≤ p ∧ p < n then
    (if p + 1 < n then coneRH n p * (u (p + 1) q / volE n (p + 1) q - u p q / volE n p q) else 0) +
    (if q < p then coneRH n (p - 1) * (u (p - 1) q / volE n (p - 1) q - u p q / volE n p q) else 0) +
    (if q + 1 ≤ p then coneR n p * (u p (q + 1) / volE n p (q + 1) - u p q / volE n p q) else 0) +
    (if 0 < q then coneR n p * (u p (q - 1) / volE n p (q - 1) - u p q / volE n p q) else 0)
  else 0

/-- Closed-form transposed interior sheet generator `L_I^T` on `T_n` (`decouple2.py:L_IT_closed`). -/
def sheetLIT (n : Nat) (u : Nat → Nat → Rat) (p q : Nat) : Rat :=
  if q ≤ p ∧ p < n then
    (if p + 1 < n then coneR n q * (u (p + 1) q / volIT n (p + 1) q - u p q / volIT n p q) else 0) +
    (if q < p then coneR n q * (u (p - 1) q / volIT n (p - 1) q - u p q / volIT n p q) else 0) +
    (if q + 1 ≤ p then coneRH n q * (u p (q + 1) / volIT n p (q + 1) - u p q / volIT n p q) else 0) +
    (if 0 < q then coneRH n (q - 1) * (u p (q - 1) / volIT n p (q - 1) - u p q / volIT n p q) else 0)
  else 0

/-- Matrix kernel of `sheetLE n` on `T_n`. -/
def sheetLEKernel (n p q a b : Nat) : Rat :=
  sheetLE n (fun x y => if x = a ∧ y = b then 1 else 0) p q

/-- Matrix kernel of `sheetLIT n` on `T_n`. -/
def sheetLITKernel (n p q a b : Nat) : Rat :=
  sheetLIT n (fun x y => if x = a ∧ y = b then 1 else 0) p q

/-- Lift any rational triangle kernel `C` to an arbitrary `[Lean.Grind.CommRing α]` via a map `φ : Rat → α`. -/
def liftKernel {α : Type} (φ : Rat → α) (C : Nat → Nat → Nat → Nat → Rat)
    (p q a b : Nat) : α :=
  φ (C p q a b)

private theorem rat_div_pos' {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hbne : b ≠ 0 := by grind
  have hmul : (a / b) * b = a := Rat.div_mul_cancel hbne
  by_cases hgt : 0 < a / b
  · exact hgt
  · exfalso
    have hnn : 0 ≤ (-(a / b)) * b := by
      by_cases hz : a / b = 0
      · rw [hz]; grind
      · exact Rat.le_of_lt (Rat.mul_pos (by grind) hb)
    grind

private theorem rat_mul_ne_zero' {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Rat.mul_eq_zero.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem coneR_pos (n p : Nat) (hn : 1 ≤ n) : 0 < coneR n p := by
  unfold coneR
  exact rat_div_pos' (by exact_mod_cast (by omega : 0 < 2 * p + 1))
    (by exact_mod_cast (by omega : 0 < 2 * n))

theorem coneRH_pos (n p : Nat) (hn : 1 ≤ n) : 0 < coneRH n p := by
  unfold coneRH
  exact rat_div_pos' (by exact_mod_cast (by omega : 0 < p + 1))
    (by exact_mod_cast (by omega : 0 < n))

theorem volE_pos (n p q : Nat) (hn : 1 ≤ n) : 0 < volE n p q := by
  unfold volE
  have hr := coneR_pos n p hn
  split
  · exact rat_div_pos' hr (by decide)
  · exact hr

theorem volIT_pos (n p q : Nat) (hn : 1 ≤ n) : 0 < volIT n p q := by
  unfold volIT
  have hr := coneR_pos n q hn
  split
  · exact rat_div_pos' hr (by decide)
  · exact hr

private theorem sumTo_le_eq_sumTo_succ (n i : Nat) (hi : i < n) (f : Nat → Rat) :
    sumTo n (fun j => if j ≤ i then f j else 0) = sumTo (i + 1) f := by
  have hle : i + 1 ≤ n := by omega
  have hsplit : n = (i + 1) + (n - (i + 1)) := by omega
  rw [hsplit, sumTo_split (i + 1) (n - (i + 1))]
  have h1 : sumTo (i + 1) (fun j => if j ≤ i then f j else 0) = sumTo (i + 1) f := by
    apply sumTo_congr; intro j hj
    simp [show j ≤ i by omega]
  have h2 : sumRange (i + 1) (n - (i + 1)) (fun j => if j ≤ i then f j else 0) = 0 := by
    apply sumRange_zero; intro j hlo _
    simp [show ¬ (j ≤ i) by omega]
  rw [h1, h2]; grind

theorem sumSites_E_eq_sumTri (n : Nat) (f : Nat → Nat → Rat) :
    sumSites n (fun s i j => match s with | Side.E => f i j | Side.I => 0) = sumTri n f := by
  unfold sumSites sumTri
  rw [sumToG_eq_sumTo]
  apply sumTo_congr; intro i hi
  rw [sumToG_eq_sumTo, ← sumTo_le_eq_sumTo_succ n i hi (f i)]
  apply sumTo_congr; intro j _
  split <;> split <;> grind

theorem sumSites_I_eq_sumTri (n : Nat) (f : Nat → Nat → Rat) :
    sumSites n (fun s i j => match s with | Side.E => 0 | Side.I => f j i) = sumTri n f := by
  unfold sumSites sumTri
  rw [sumTo_comm, sumToG_eq_sumTo]
  apply sumTo_congr; intro j hj
  rw [sumToG_eq_sumTo, ← sumTo_le_eq_sumTo_succ n j hj (f j)]
  apply sumTo_congr; intro i _
  split <;> split <;> grind

theorem sumTri_single {α : Type} [Lean.Grind.CommRing α] (n a₀ b₀ : Nat)
    (f : Nat → Nat → α) (ha₀ : a₀ < n) (hb₀ : b₀ ≤ a₀)
    (hz : ∀ a b, inTri n a b → ¬ (a = a₀ ∧ b = b₀) → f a b = 0) :
    sumTri n f = f a₀ b₀ := by
  unfold sumTri
  rw [sumToG_single n a₀ _ ha₀ (fun a ha hne => by
    apply sumToG_zero; intro b hb
    exact hz a b ⟨by omega, ha⟩ (fun h => hne h.1))]
  exact sumToG_single (a₀ + 1) b₀ _ (by omega) (fun b hb hne =>
    hz a₀ b ⟨by omega, ha₀⟩ (fun h => hne h.2))

private theorem colL0_E_to_I_zero (n a b p q : Nat) :
    colL0 true n Side.E a b Side.I p q = 0 := by
  have hIE : Side.I ≠ Side.E := by decide
  unfold colL0 dipole addVec scaleVec unitVec zeroVec
  dsimp only
  split <;> split <;> split <;> split <;> simp [hIE]

private theorem colL0_I_to_E_zero (n a b p q : Nat) :
    colL0 true n Side.I a b Side.E p q = 0 := by
  have hEI : Side.E ≠ Side.I := by decide
  unfold colL0 dipole addVec scaleVec unitVec zeroVec
  dsimp only
  split <;> split <;> split <;> split <;> simp [hEI]

private theorem colL0_E_support' (n a b p q : Nat) (hab : inTri n a b)
    (h : colL0 true n Side.E a b Side.E p q ≠ 0) :
    (a = p ∧ b = q) ∨ (a = p + 1 ∧ b = q) ∨ (q < p ∧ a = p - 1 ∧ b = q) ∨
    (q + 1 ≤ p ∧ a = p ∧ b = q + 1) ∨ (0 < q ∧ a = p ∧ b = q - 1) := by
  exact Classical.byContradiction fun hnone => h <| by
    have h0 : ¬ (p = a ∧ q = b) := fun x => hnone (Or.inl ⟨x.1.symm, x.2.symm⟩)
    have h1 : ¬ (p = a + 1 ∧ q = b) := fun x =>
      have : b ≤ a := hab.1
      hnone (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, x.2.symm⟩)))
    have h2 : ¬ (b < a ∧ p = a - 1 ∧ q = b) := fun x =>
      hnone (Or.inr (Or.inl ⟨by omega, x.2.2.symm⟩))
    have h3 : ¬ (b + 1 ≤ a ∧ p = a ∧ q = b + 1) := fun x =>
      hnone (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, x.2.1.symm, by omega⟩))))
    have h4 : ¬ (0 < b ∧ p = a ∧ q = b - 1) := fun x =>
      have : b ≤ a := hab.1
      hnone (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, x.2.1.symm, by omega⟩))))
    unfold colL0 dipole addVec scaleVec unitVec zeroVec
    dsimp only
    by_cases c1 : a + 1 < n <;> by_cases c2 : b < a <;> by_cases c3 : b + 1 ≤ a <;> by_cases c4 : 0 < b
    all_goals
      simp only [c1, c2, c3, c4, ↓reduceIte, true_and, h0, h1]
      try (have : ¬ (p = a - 1 ∧ q = b) := fun x => h2 ⟨c2, x⟩; simp only [this, ↓reduceIte])
      try (have : ¬ (p = a ∧ q = b + 1) := fun x => h3 ⟨c3, x⟩; simp only [this, ↓reduceIte])
      try (have : ¬ (p = a ∧ q = b - 1) := fun x => h4 ⟨c4, x⟩; simp only [this, ↓reduceIte])
      grind

private theorem colL0_I_support' (n a b p q : Nat) (hab : inTri n a b)
    (h : colL0 true n Side.I b a Side.I q p ≠ 0) :
    (a = p ∧ b = q) ∨ (a = p + 1 ∧ b = q) ∨ (q < p ∧ a = p - 1 ∧ b = q) ∨
    (q + 1 ≤ p ∧ a = p ∧ b = q + 1) ∨ (0 < q ∧ a = p ∧ b = q - 1) := by
  exact Classical.byContradiction fun hnone => h <| by
    have h0 : ¬ (q = b ∧ p = a) := fun x => hnone (Or.inl ⟨x.2.symm, x.1.symm⟩)
    have h1 : ¬ (b + 1 ≤ a ∧ q = b + 1 ∧ p = a) := fun x =>
      hnone (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, x.2.2.symm, by omega⟩))))
    have h2 : ¬ (0 < b ∧ q = b - 1 ∧ p = a) := fun x =>
      have : b ≤ a := hab.1
      hnone (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, x.2.2.symm, by omega⟩))))
    have h3 : ¬ (a + 1 < n ∧ q = b ∧ p = a + 1) := fun x =>
      have : b ≤ a := hab.1
      hnone (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, x.2.1.symm⟩)))
    have h4 : ¬ (b < a ∧ q = b ∧ p = a - 1) := fun x =>
      hnone (Or.inr (Or.inl ⟨by omega, x.2.1.symm⟩))
    unfold colL0 dipole addVec scaleVec unitVec zeroVec
    dsimp only
    by_cases c1 : b + 1 ≤ a <;> by_cases c2 : 0 < b <;> by_cases c3 : a + 1 < n <;> by_cases c4 : b < a
    all_goals
      simp only [c1, c2, c3, c4, ↓reduceIte, true_and, h0]
      try (have : ¬ (q = b + 1 ∧ p = a) := fun x => h1 ⟨c1, x⟩; simp only [this, ↓reduceIte])
      try (have : ¬ (q = b - 1 ∧ p = a) := fun x => h2 ⟨c2, x⟩; simp only [this, ↓reduceIte])
      try (have : ¬ (q = b ∧ p = a + 1) := fun x => h3 ⟨c3, x⟩; simp only [this, ↓reduceIte])
      try (have : ¬ (q = b ∧ p = a - 1) := fun x => h4 ⟨c4, x⟩; simp only [this, ↓reduceIte])
      grind

private theorem coneRH_div_volE (n p q : Nat) (hn : 1 ≤ n) :
    coneRH n p / volE n p q = (if p = q then (2 : Rat) else 1) * radUp true p := by
  unfold coneRH volE radUp
  simp only [↓reduceIte]
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2n0 : ((2 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have h2p1 : ((2 * p + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * p + 1 ≠ 0)
  have hr_ne : coneR n p ≠ 0 := by have := coneR_pos n p hn; grind
  unfold coneR at hr_ne ⊢
  by_cases hpq : p = q
  · simp only [hpq, ↓reduceIte]
    have d1 : ((((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) / 2) ≠ 0 := by grind
    have hmul : (((((p + 1 : Nat) : Rat) / (n : Rat)) /
        ((((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) / 2)) -
        2 * (((2 * (p + 1) : Nat) : Rat) / ((2 * p + 1 : Nat) : Rat))) *
        ((2 * p + 1 : Nat) : Rat) * ((2 * n : Nat) : Rat) = 0 := by
      have a1 : (((p + 1 : Nat) : Rat) / (n : Rat)) * (n : Rat) = ((p + 1 : Nat) : Rat) :=
        Rat.div_mul_cancel hn0
      have a2 : (((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) * ((2 * n : Nat) : Rat) =
          ((2 * p + 1 : Nat) : Rat) := Rat.div_mul_cancel h2n0
      have a3 : (((2 * (p + 1) : Nat) : Rat) / ((2 * p + 1 : Nat) : Rat)) * ((2 * p + 1 : Nat) : Rat) =
          ((2 * (p + 1) : Nat) : Rat) := Rat.div_mul_cancel h2p1
      have a4 : (((((p + 1 : Nat) : Rat) / (n : Rat)) /
          ((((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) / 2))) *
          ((((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) / 2) =
          ((p + 1 : Nat) : Rat) / (n : Rat) := Rat.div_mul_cancel d1
      push_cast at a1 a2 a3 a4 ⊢
      grind
    rcases Rat.mul_eq_zero.mp hmul with hmul1 | h2n
    · rcases Rat.mul_eq_zero.mp hmul1 with hz | h2p
      · grind
      · exact absurd h2p h2p1
    · exact absurd h2n h2n0
  · simp only [hpq, ↓reduceIte]
    have hmul : ((((p + 1 : Nat) : Rat) / (n : Rat)) /
        (((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) -
        1 * (((2 * (p + 1) : Nat) : Rat) / ((2 * p + 1 : Nat) : Rat))) *
        ((2 * p + 1 : Nat) : Rat) * ((2 * n : Nat) : Rat) = 0 := by
      have a1 : (((p + 1 : Nat) : Rat) / (n : Rat)) * (n : Rat) = ((p + 1 : Nat) : Rat) :=
        Rat.div_mul_cancel hn0
      have a2 : (((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) * ((2 * n : Nat) : Rat) =
          ((2 * p + 1 : Nat) : Rat) := Rat.div_mul_cancel h2n0
      have a3 : (((2 * (p + 1) : Nat) : Rat) / ((2 * p + 1 : Nat) : Rat)) * ((2 * p + 1 : Nat) : Rat) =
          ((2 * (p + 1) : Nat) : Rat) := Rat.div_mul_cancel h2p1
      have a4 : ((((p + 1 : Nat) : Rat) / (n : Rat)) /
          (((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat))) *
          (((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) =
          ((p + 1 : Nat) : Rat) / (n : Rat) := Rat.div_mul_cancel hr_ne
      push_cast at a1 a2 a3 a4 ⊢
      grind
    rcases Rat.mul_eq_zero.mp hmul with hmul1 | h2n
    · rcases Rat.mul_eq_zero.mp hmul1 with hz | h2p
      · grind
      · exact absurd h2p h2p1
    · exact absurd h2n h2n0

private theorem coneRH_prev_div_volE (n p q : Nat) (hn : 1 ≤ n) (hp : 0 < p) :
    coneRH n (p - 1) / volE n p q = (if p = q then (2 : Rat) else 1) * radDn true p := by
  unfold coneRH volE radDn
  simp only [↓reduceIte]
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2n0 : ((2 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have h2p1 : ((2 * p + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * p + 1 ≠ 0)
  have hpm1 : ((p - 1 + 1 : Nat) : Rat) = (p : Rat) := by exact_mod_cast (by omega : p - 1 + 1 = p)
  have hr_ne : coneR n p ≠ 0 := by have := coneR_pos n p hn; grind
  unfold coneR at hr_ne ⊢
  rw [hpm1]
  by_cases hpq : p = q
  · simp only [hpq, ↓reduceIte]
    have d1 : ((((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) / 2) ≠ 0 := by grind
    have hmul : (((p : Rat) / (n : Rat)) /
        ((((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) / 2) -
        2 * (((2 * p : Nat) : Rat) / ((2 * p + 1 : Nat) : Rat))) *
        ((2 * p + 1 : Nat) : Rat) * ((2 * n : Nat) : Rat) = 0 := by
      have a1 : ((p : Rat) / (n : Rat)) * (n : Rat) = (p : Rat) := Rat.div_mul_cancel hn0
      have a2 : (((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) * ((2 * n : Nat) : Rat) =
          ((2 * p + 1 : Nat) : Rat) := Rat.div_mul_cancel h2n0
      have a3 : (((2 * p : Nat) : Rat) / ((2 * p + 1 : Nat) : Rat)) * ((2 * p + 1 : Nat) : Rat) =
          ((2 * p : Nat) : Rat) := Rat.div_mul_cancel h2p1
      have a4 : (((p : Rat) / (n : Rat)) /
          ((((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) / 2)) *
          ((((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) / 2) =
          (p : Rat) / (n : Rat) := Rat.div_mul_cancel d1
      push_cast at a1 a2 a3 a4 ⊢
      grind
    rcases Rat.mul_eq_zero.mp hmul with hmul1 | h2n
    · rcases Rat.mul_eq_zero.mp hmul1 with hz | h2p
      · grind
      · exact absurd h2p h2p1
    · exact absurd h2n h2n0
  · simp only [hpq, ↓reduceIte]
    have hmul : (((p : Rat) / (n : Rat)) /
        (((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) -
        1 * (((2 * p : Nat) : Rat) / ((2 * p + 1 : Nat) : Rat))) *
        ((2 * p + 1 : Nat) : Rat) * ((2 * n : Nat) : Rat) = 0 := by
      have a1 : ((p : Rat) / (n : Rat)) * (n : Rat) = (p : Rat) := Rat.div_mul_cancel hn0
      have a2 : (((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) * ((2 * n : Nat) : Rat) =
          ((2 * p + 1 : Nat) : Rat) := Rat.div_mul_cancel h2n0
      have a3 : (((2 * p : Nat) : Rat) / ((2 * p + 1 : Nat) : Rat)) * ((2 * p + 1 : Nat) : Rat) =
          ((2 * p : Nat) : Rat) := Rat.div_mul_cancel h2p1
      have a4 : (((p : Rat) / (n : Rat)) /
          (((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat))) *
          (((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) =
          (p : Rat) / (n : Rat) := Rat.div_mul_cancel hr_ne
      push_cast at a1 a2 a3 a4 ⊢
      grind
    rcases Rat.mul_eq_zero.mp hmul with hmul1 | h2n
    · rcases Rat.mul_eq_zero.mp hmul1 with hz | h2p
      · grind
      · exact absurd h2p h2p1
    · exact absurd h2n h2n0

private theorem coneR_div_volE (n p q : Nat) (hn : 1 ≤ n) :
    coneR n p / volE n p q = if p = q then 2 else 1 := by
  unfold volE
  have hr_ne : coneR n p ≠ 0 := by have := coneR_pos n p hn; grind
  by_cases hpq : p = q
  · simp only [hpq, ↓reduceIte]
    have d1 : coneR n q / 2 ≠ 0 := by grind
    have h1 := Rat.div_mul_cancel d1 (a := coneR n q)
    grind
  · simp only [hpq, ↓reduceIte]
    have h1 := Rat.div_mul_cancel hr_ne (a := coneR n p)
    grind

private theorem coneR_div_volIT (n p q : Nat) (hn : 1 ≤ n) :
    coneR n q / volIT n p q = if p = q then 2 else 1 := by
  unfold volIT
  have hr_ne : coneR n q ≠ 0 := by have := coneR_pos n q hn; grind
  by_cases hpq : p = q
  · simp only [hpq, ↓reduceIte]
    have d1 : coneR n q / 2 ≠ 0 := by grind
    have h1 := Rat.div_mul_cancel d1 (a := coneR n q)
    grind
  · simp only [hpq, ↓reduceIte]
    have h1 := Rat.div_mul_cancel hr_ne (a := coneR n q)
    grind

private theorem coneRH_div_volIT (n p q : Nat) (hn : 1 ≤ n) :
    coneRH n q / volIT n p q = (if p = q then (2 : Rat) else 1) * radUp true q := by
  unfold volIT
  by_cases hpq : p = q
  · subst hpq; simpa [volE] using coneRH_div_volE n p p hn
  · have hne : q ≠ p := fun e => hpq e.symm
    simpa [volE, hne, hpq] using coneRH_div_volE n q p hn

private theorem coneRH_prev_div_volIT (n p q : Nat) (hn : 1 ≤ n) (hq : 0 < q) :
    coneRH n (q - 1) / volIT n p q = (if p = q then (2 : Rat) else 1) * radDn true q := by
  unfold volIT
  by_cases hpq : p = q
  · subst hpq; simpa [volE] using coneRH_prev_div_volE n p p hn hq
  · have hne : q ≠ p := fun e => hpq e.symm
    simpa [volE, hne, hpq] using coneRH_prev_div_volE n q p hn hq

private theorem sheetLE_expand (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
    (p q : Nat) (hpq : inTri n p q) :
    sheetLE n u p q =
      (if p + 1 < n then (radDn true (p + 1)) * u (p + 1) q else 0) +
      (if q < p then (if p - 1 = q then (2 : Rat) else 1) * radUp true (p - 1) * u (p - 1) q else 0) +
      (if q + 1 ≤ p then (if p = q + 1 then (2 : Rat) else 1) * u p (q + 1) else 0) +
      (if 0 < q then u p (q - 1) else 0) -
      ((if p + 1 < n then (if p = q then (2 : Rat) else 1) * radUp true p else 0) +
       (if q < p then radDn true p else 0) +
       (if q + 1 ≤ p then 1 else 0) +
       (if 0 < q then (if p = q then (2 : Rat) else 1) else 0)) * u p q := by
  unfold sheetLE
  simp only [hpq.1, hpq.2, and_self, ↓reduceIte]
  have h1 : (if p + 1 < n then coneRH n p * (u (p + 1) q / volE n (p + 1) q - u p q / volE n p q) else 0) =
      (if p + 1 < n then radDn true (p + 1) * u (p + 1) q else 0) -
      (if p + 1 < n then (if p = q then (2 : Rat) else 1) * radUp true p * u p q else 0) := by
    by_cases c1 : p + 1 < n
    · simp only [c1, ↓reduceIte]
      have hdiv1 : coneRH n p / volE n (p + 1) q = radDn true (p + 1) := by
        have h := coneRH_prev_div_volE n (p + 1) q hn (by omega)
        have hne : ¬ (p + 1 = q) := by have := hpq.1; omega
        simp only [Nat.add_sub_cancel, hne, ↓reduceIte] at h
        grind
      have hdiv2 := coneRH_div_volE n p q hn
      have e1 : coneRH n p * (u (p + 1) q / volE n (p + 1) q) =
          (coneRH n p / volE n (p + 1) q) * u (p + 1) q := by grind
      have e2 : coneRH n p * (u p q / volE n p q) = (coneRH n p / volE n p q) * u p q := by grind
      grind
    · simp [c1]
  have h2 : (if q < p then coneRH n (p - 1) * (u (p - 1) q / volE n (p - 1) q - u p q / volE n p q) else 0) =
      (if q < p then (if p - 1 = q then (2 : Rat) else 1) * radUp true (p - 1) * u (p - 1) q else 0) -
      (if q < p then radDn true p * u p q else 0) := by
    by_cases c2 : q < p
    · simp only [c2, ↓reduceIte]
      have hdiv1 := coneRH_div_volE n (p - 1) q hn
      have hdiv2 : coneRH n (p - 1) / volE n p q = radDn true p := by
        have h := coneRH_prev_div_volE n p q hn (by omega)
        have hne : p ≠ q := by omega
        simp only [hne, ↓reduceIte] at h
        grind
      have e1 : coneRH n (p - 1) * (u (p - 1) q / volE n (p - 1) q) =
          (coneRH n (p - 1) / volE n (p - 1) q) * u (p - 1) q := by grind
      have e2 : coneRH n (p - 1) * (u p q / volE n p q) = (coneRH n (p - 1) / volE n p q) * u p q := by grind
      grind
    · simp [c2]
  have h3 : (if q + 1 ≤ p then coneR n p * (u p (q + 1) / volE n p (q + 1) - u p q / volE n p q) else 0) =
      (if q + 1 ≤ p then (if p = q + 1 then (2 : Rat) else 1) * u p (q + 1) else 0) -
      (if q + 1 ≤ p then u p q else 0) := by
    by_cases c3 : q + 1 ≤ p
    · simp only [c3, ↓reduceIte]
      have hdiv1 := coneR_div_volE n p (q + 1) hn
      have hdiv2 : coneR n p / volE n p q = 1 := by
        have h := coneR_div_volE n p q hn
        have hne : p ≠ q := by omega
        simp [hne] at h; exact h
      have e1 : coneR n p * (u p (q + 1) / volE n p (q + 1)) =
          (coneR n p / volE n p (q + 1)) * u p (q + 1) := by grind
      have e2 : coneR n p * (u p q / volE n p q) = (coneR n p / volE n p q) * u p q := by grind
      grind
    · simp [c3]
  have h4 : (if 0 < q then coneR n p * (u p (q - 1) / volE n p (q - 1) - u p q / volE n p q) else 0) =
      (if 0 < q then u p (q - 1) else 0) -
      (if 0 < q then (if p = q then (2 : Rat) else 1) * u p q else 0) := by
    by_cases c4 : 0 < q
    · simp only [c4, ↓reduceIte]
      have hdiv1 : coneR n p / volE n p (q - 1) = 1 := by
        have h := coneR_div_volE n p (q - 1) hn
        have hne : p ≠ q - 1 := by have := hpq.1; omega
        simp [hne] at h; exact h
      have hdiv2 := coneR_div_volE n p q hn
      have e1 : coneR n p * (u p (q - 1) / volE n p (q - 1)) =
          (coneR n p / volE n p (q - 1)) * u p (q - 1) := by grind
      have e2 : coneR n p * (u p q / volE n p q) = (coneR n p / volE n p q) * u p q := by grind
      grind
    · simp [c4]
  rw [h1, h2, h3, h4]
  by_cases c1 : p + 1 < n <;> by_cases c2 : q < p <;> by_cases c3 : q + 1 ≤ p <;> by_cases c4 : 0 < q <;>
    simp [c1, c2, c3, c4] <;> grind

private theorem sheetLIT_expand (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
    (p q : Nat) (hpq : inTri n p q) :
    sheetLIT n u p q =
      (if p + 1 < n then u (p + 1) q else 0) +
      (if q < p then (if p - 1 = q then (2 : Rat) else 1) * u (p - 1) q else 0) +
      (if q + 1 ≤ p then (if p = q + 1 then (2 : Rat) else 1) * radDn true (q + 1) * u p (q + 1) else 0) +
      (if 0 < q then radUp true (q - 1) * u p (q - 1) else 0) -
      ((if p + 1 < n then (if p = q then (2 : Rat) else 1) else 0) +
       (if q < p then 1 else 0) +
       (if q + 1 ≤ p then radUp true q else 0) +
       (if 0 < q then (if p = q then (2 : Rat) else 1) * radDn true q else 0)) * u p q := by
  unfold sheetLIT
  simp only [hpq.1, hpq.2, and_self, ↓reduceIte]
  have h1 : (if p + 1 < n then coneR n q * (u (p + 1) q / volIT n (p + 1) q - u p q / volIT n p q) else 0) =
      (if p + 1 < n then u (p + 1) q else 0) -
      (if p + 1 < n then (if p = q then (2 : Rat) else 1) * u p q else 0) := by
    by_cases c1 : p + 1 < n
    · simp only [c1, ↓reduceIte]
      have hdiv1 : coneR n q / volIT n (p + 1) q = 1 := by
        have h := coneR_div_volIT n (p + 1) q hn
        have hne : p + 1 ≠ q := by have := hpq.1; omega
        simp [hne] at h; exact h
      have hdiv2 := coneR_div_volIT n p q hn
      have e1 : coneR n q * (u (p + 1) q / volIT n (p + 1) q) =
          (coneR n q / volIT n (p + 1) q) * u (p + 1) q := by grind
      have e2 : coneR n q * (u p q / volIT n p q) = (coneR n q / volIT n p q) * u p q := by grind
      grind
    · simp [c1]
  have h2 : (if q < p then coneR n q * (u (p - 1) q / volIT n (p - 1) q - u p q / volIT n p q) else 0) =
      (if q < p then (if p - 1 = q then (2 : Rat) else 1) * u (p - 1) q else 0) -
      (if q < p then u p q else 0) := by
    by_cases c2 : q < p
    · simp only [c2, ↓reduceIte]
      have hdiv1 := coneR_div_volIT n (p - 1) q hn
      have hdiv2 : coneR n q / volIT n p q = 1 := by
        have h := coneR_div_volIT n p q hn
        have hne : p ≠ q := by omega
        simp [hne] at h; exact h
      have e1 : coneR n q * (u (p - 1) q / volIT n (p - 1) q) =
          (coneR n q / volIT n (p - 1) q) * u (p - 1) q := by grind
      have e2 : coneR n q * (u p q / volIT n p q) = (coneR n q / volIT n p q) * u p q := by grind
      grind
    · simp [c2]
  have h3 : (if q + 1 ≤ p then coneRH n q * (u p (q + 1) / volIT n p (q + 1) - u p q / volIT n p q) else 0) =
      (if q + 1 ≤ p then (if p = q + 1 then (2 : Rat) else 1) * radDn true (q + 1) * u p (q + 1) else 0) -
      (if q + 1 ≤ p then radUp true q * u p q else 0) := by
    by_cases c3 : q + 1 ≤ p
    · simp only [c3, ↓reduceIte]
      have hdiv1 : coneRH n q / volIT n p (q + 1) =
          (if p = q + 1 then (2 : Rat) else 1) * radDn true (q + 1) := by
        have h := coneRH_prev_div_volIT n p (q + 1) hn (by omega)
        simpa [Nat.add_sub_cancel] using h
      have hdiv2 : coneRH n q / volIT n p q = radUp true q := by
        have h := coneRH_div_volIT n p q hn
        have hne : p ≠ q := by omega
        simp [hne] at h; exact h
      have e1 : coneRH n q * (u p (q + 1) / volIT n p (q + 1)) =
          (coneRH n q / volIT n p (q + 1)) * u p (q + 1) := by grind
      have e2 : coneRH n q * (u p q / volIT n p q) = (coneRH n q / volIT n p q) * u p q := by grind
      grind
    · simp [c3]
  have h4 : (if 0 < q then coneRH n (q - 1) * (u p (q - 1) / volIT n p (q - 1) - u p q / volIT n p q) else 0) =
      (if 0 < q then radUp true (q - 1) * u p (q - 1) else 0) -
      (if 0 < q then (if p = q then (2 : Rat) else 1) * radDn true q * u p q else 0) := by
    by_cases c4 : 0 < q
    · simp only [c4, ↓reduceIte]
      have hdiv1 : coneRH n (q - 1) / volIT n p (q - 1) = radUp true (q - 1) := by
        have h := coneRH_div_volIT n p (q - 1) hn
        have hne : p ≠ q - 1 := by have := hpq.1; omega
        simp [hne] at h; exact h
      have hdiv2 := coneRH_prev_div_volIT n p q hn c4
      have e1 : coneRH n (q - 1) * (u p (q - 1) / volIT n p (q - 1)) =
          (coneRH n (q - 1) / volIT n p (q - 1)) * u p (q - 1) := by grind
      have e2 : coneRH n (q - 1) * (u p q / volIT n p q) = (coneRH n (q - 1) / volIT n p q) * u p q := by grind
      grind
    · simp [c4]
  rw [h1, h2, h3, h4]
  by_cases c1 : p + 1 < n <;> by_cases c2 : q < p <;> by_cases c3 : q + 1 ≤ p <;> by_cases c4 : 0 < q <;>
    simp [c1, c2, c3, c4] <;> grind

theorem sheetLE_eq_triOp (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
    (p q : Nat) (hpq : inTri n p q) :
    sheetLE n u p q = triOp n (sheetLEKernel n) u p q := by
  have hker : ∀ a b, inTri n a b →
      sheetLEKernel n p q a b =
        (if a = p + 1 ∧ b = q ∧ p + 1 < n then radDn true (p + 1) else 0) +
        (if a = p - 1 ∧ b = q ∧ q < p then (if p - 1 = q then (2 : Rat) else 1) * radUp true (p - 1) else 0) +
        (if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then (if p = q + 1 then (2 : Rat) else 1) else 0) +
        (if a = p ∧ b = q - 1 ∧ 0 < q then 1 else 0) -
        (if a = p ∧ b = q then
          (if p + 1 < n then (if p = q then (2 : Rat) else 1) * radUp true p else 0) +
          (if q < p then radDn true p else 0) +
          (if q + 1 ≤ p then 1 else 0) +
          (if 0 < q then (if p = q then (2 : Rat) else 1) else 0)
         else 0) := by
    intro a b _
    unfold sheetLEKernel
    rw [sheetLE_expand n hn _ p q hpq]
    by_cases e0 : a = p ∧ b = q <;>
      by_cases e1 : a = p + 1 ∧ b = q <;>
      by_cases e2 : a = p - 1 ∧ b = q <;>
      by_cases e3 : a = p ∧ b = q + 1 <;>
      by_cases e4 : a = p ∧ b = q - 1 <;>
      by_cases c1 : p + 1 < n <;>
      by_cases c2 : q < p <;>
      by_cases c3 : q + 1 ≤ p <;>
      by_cases c4 : 0 < q <;>
      (try omega) <;>
      simp [e0, e1, e2, e3, e4, c1, c2, c3, c4] <;>
      (try simp [show p = a ∧ q = b by omega]) <;>
      (try simp [show ¬ (p = a ∧ q = b) by omega]) <;>
      (try simp [show p + 1 = a ∧ q = b by omega]) <;>
      (try simp [show ¬ (p + 1 = a ∧ q = b) by omega]) <;>
      (try simp [show p - 1 = a ∧ q = b by omega]) <;>
      (try simp [show ¬ (p - 1 = a ∧ q = b) by omega]) <;>
      (try simp [show p = a ∧ q + 1 = b by omega]) <;>
      (try simp [show ¬ (p = a ∧ q + 1 = b) by omega]) <;>
      (try simp [show p = a ∧ q - 1 = b by omega]) <;>
      (try simp [show ¬ (p = a ∧ q - 1 = b) by omega]) <;>
      grind
  unfold triOp
  rw [sumTri_congr n _ _ (fun a b hab => by rw [hker a b hab])]
  have hsplit : sumTri n (fun a b =>
      ((if a = p + 1 ∧ b = q ∧ p + 1 < n then radDn true (p + 1) else 0) +
       (if a = p - 1 ∧ b = q ∧ q < p then (if p - 1 = q then (2 : Rat) else 1) * radUp true (p - 1) else 0) +
       (if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then (if p = q + 1 then (2 : Rat) else 1) else 0) +
       (if a = p ∧ b = q - 1 ∧ 0 < q then 1 else 0) -
       (if a = p ∧ b = q then
         (if p + 1 < n then (if p = q then (2 : Rat) else 1) * radUp true p else 0) +
         (if q < p then radDn true p else 0) +
         (if q + 1 ≤ p then 1 else 0) +
         (if 0 < q then (if p = q then (2 : Rat) else 1) else 0)
        else 0)) * u a b) =
      sumTri n (fun a b => if a = p + 1 ∧ b = q ∧ p + 1 < n then radDn true (p + 1) * u a b else 0) +
      sumTri n (fun a b => if a = p - 1 ∧ b = q ∧ q < p then (if p - 1 = q then (2 : Rat) else 1) * radUp true (p - 1) * u a b else 0) +
      sumTri n (fun a b => if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then (if p = q + 1 then (2 : Rat) else 1) * u a b else 0) +
      sumTri n (fun a b => if a = p ∧ b = q - 1 ∧ 0 < q then u a b else 0) -
      sumTri n (fun a b => if a = p ∧ b = q then
        ((if p + 1 < n then (if p = q then (2 : Rat) else 1) * radUp true p else 0) +
         (if q < p then radDn true p else 0) +
         (if q + 1 ≤ p then 1 else 0) +
         (if 0 < q then (if p = q then (2 : Rat) else 1) else 0)) * u a b else 0) := by
    rw [← sumTri_add, ← sumTri_add, ← sumTri_add, ← sumTri_sub]
    apply sumTri_congr; intro a b _
    split <;> split <;> split <;> split <;> split <;> grind
  rw [hsplit]
  have t1 : sumTri n (fun a b => if a = p + 1 ∧ b = q ∧ p + 1 < n then radDn true (p + 1) * u a b else 0) =
      if p + 1 < n then radDn true (p + 1) * u (p + 1) q else 0 := by
    by_cases c1 : p + 1 < n
    · rw [sumTri_single n (p + 1) q _ c1 (by have := hpq.1; omega)
        (fun a b _ hne => by simp [show ¬ (a = p + 1 ∧ b = q ∧ p + 1 < n) from fun x => hne ⟨x.1, x.2.1⟩])]
      simp [c1]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c1])]
      simp [c1]
  have t2 : sumTri n (fun a b => if a = p - 1 ∧ b = q ∧ q < p then
        (if p - 1 = q then (2 : Rat) else 1) * radUp true (p - 1) * u a b else 0) =
      if q < p then (if p - 1 = q then (2 : Rat) else 1) * radUp true (p - 1) * u (p - 1) q else 0 := by
    by_cases c2 : q < p
    · rw [sumTri_single n (p - 1) q _ (by have := hpq.2; omega) (by omega)
        (fun a b _ hne => by simp [show ¬ (a = p - 1 ∧ b = q ∧ q < p) from fun x => hne ⟨x.1, x.2.1⟩])]
      simp [c2]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c2])]
      simp [c2]
  have t3 : sumTri n (fun a b => if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then
        (if p = q + 1 then (2 : Rat) else 1) * u a b else 0) =
      if q + 1 ≤ p then (if p = q + 1 then (2 : Rat) else 1) * u p (q + 1) else 0 := by
    by_cases c3 : q + 1 ≤ p
    · rw [sumTri_single n p (q + 1) _ hpq.2 c3
        (fun a b _ hne => by simp [show ¬ (a = p ∧ b = q + 1 ∧ q + 1 ≤ p) from fun x => hne ⟨x.1, x.2.1⟩])]
      simp [c3]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c3])]
      simp [c3]
  have t4 : sumTri n (fun a b => if a = p ∧ b = q - 1 ∧ 0 < q then u a b else 0) =
      if 0 < q then u p (q - 1) else 0 := by
    by_cases c4 : 0 < q
    · rw [sumTri_single n p (q - 1) _ hpq.2 (by have := hpq.1; omega)
        (fun a b _ hne => by simp [show ¬ (a = p ∧ b = q - 1 ∧ 0 < q) from fun x => hne ⟨x.1, x.2.1⟩])]
      simp [c4]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c4])]
      simp [c4]
  have t0 : sumTri n (fun a b => if a = p ∧ b = q then
        ((if p + 1 < n then (if p = q then (2 : Rat) else 1) * radUp true p else 0) +
         (if q < p then radDn true p else 0) +
         (if q + 1 ≤ p then 1 else 0) +
         (if 0 < q then (if p = q then (2 : Rat) else 1) else 0)) * u a b else 0) =
      ((if p + 1 < n then (if p = q then (2 : Rat) else 1) * radUp true p else 0) +
       (if q < p then radDn true p else 0) +
       (if q + 1 ≤ p then 1 else 0) +
       (if 0 < q then (if p = q then (2 : Rat) else 1) else 0)) * u p q := by
    rw [sumTri_single n p q _ hpq.2 hpq.1 (fun a b _ hne => by simp [hne])]
    simp
  rw [t1, t2, t3, t4, t0, sheetLE_expand n hn u p q hpq]

theorem sheetLIT_eq_triOp (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
    (p q : Nat) (hpq : inTri n p q) :
    sheetLIT n u p q = triOp n (sheetLITKernel n) u p q := by
  have hker : ∀ a b, inTri n a b →
      sheetLITKernel n p q a b =
        (if a = p + 1 ∧ b = q ∧ p + 1 < n then (1 : Rat) else 0) +
        (if a = p - 1 ∧ b = q ∧ q < p then (if p - 1 = q then (2 : Rat) else 1) else 0) +
        (if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then (if p = q + 1 then (2 : Rat) else 1) * radDn true (q + 1) else 0) +
        (if a = p ∧ b = q - 1 ∧ 0 < q then radUp true (q - 1) else 0) -
        (if a = p ∧ b = q then
          (if p + 1 < n then (if p = q then (2 : Rat) else 1) else 0) +
          (if q < p then 1 else 0) +
          (if q + 1 ≤ p then radUp true q else 0) +
          (if 0 < q then (if p = q then (2 : Rat) else 1) * radDn true q else 0)
         else 0) := by
    intro a b _
    unfold sheetLITKernel
    rw [sheetLIT_expand n hn _ p q hpq]
    by_cases e0 : a = p ∧ b = q <;>
      by_cases e1 : a = p + 1 ∧ b = q <;>
      by_cases e2 : a = p - 1 ∧ b = q <;>
      by_cases e3 : a = p ∧ b = q + 1 <;>
      by_cases e4 : a = p ∧ b = q - 1 <;>
      by_cases c1 : p + 1 < n <;>
      by_cases c2 : q < p <;>
      by_cases c3 : q + 1 ≤ p <;>
      by_cases c4 : 0 < q <;>
      (try omega) <;>
      simp [e0, e1, e2, e3, e4, c1, c2, c3, c4] <;>
      (try simp [show p = a ∧ q = b by omega]) <;>
      (try simp [show ¬ (p = a ∧ q = b) by omega]) <;>
      (try simp [show p + 1 = a ∧ q = b by omega]) <;>
      (try simp [show ¬ (p + 1 = a ∧ q = b) by omega]) <;>
      (try simp [show p - 1 = a ∧ q = b by omega]) <;>
      (try simp [show ¬ (p - 1 = a ∧ q = b) by omega]) <;>
      (try simp [show p = a ∧ q + 1 = b by omega]) <;>
      (try simp [show ¬ (p = a ∧ q + 1 = b) by omega]) <;>
      (try simp [show p = a ∧ q - 1 = b by omega]) <;>
      (try simp [show ¬ (p = a ∧ q - 1 = b) by omega]) <;>
      grind
  unfold triOp
  rw [sumTri_congr n _ _ (fun a b hab => by rw [hker a b hab])]
  have hsplit : sumTri n (fun a b =>
      ((if a = p + 1 ∧ b = q ∧ p + 1 < n then (1 : Rat) else 0) +
       (if a = p - 1 ∧ b = q ∧ q < p then (if p - 1 = q then (2 : Rat) else 1) else 0) +
       (if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then (if p = q + 1 then (2 : Rat) else 1) * radDn true (q + 1) else 0) +
       (if a = p ∧ b = q - 1 ∧ 0 < q then radUp true (q - 1) else 0) -
       (if a = p ∧ b = q then
         (if p + 1 < n then (if p = q then (2 : Rat) else 1) else 0) +
         (if q < p then 1 else 0) +
         (if q + 1 ≤ p then radUp true q else 0) +
         (if 0 < q then (if p = q then (2 : Rat) else 1) * radDn true q else 0)
        else 0)) * u a b) =
      sumTri n (fun a b => if a = p + 1 ∧ b = q ∧ p + 1 < n then u a b else 0) +
      sumTri n (fun a b => if a = p - 1 ∧ b = q ∧ q < p then (if p - 1 = q then (2 : Rat) else 1) * u a b else 0) +
      sumTri n (fun a b => if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then
        (if p = q + 1 then (2 : Rat) else 1) * radDn true (q + 1) * u a b else 0) +
      sumTri n (fun a b => if a = p ∧ b = q - 1 ∧ 0 < q then radUp true (q - 1) * u a b else 0) -
      sumTri n (fun a b => if a = p ∧ b = q then
        ((if p + 1 < n then (if p = q then (2 : Rat) else 1) else 0) +
         (if q < p then 1 else 0) +
         (if q + 1 ≤ p then radUp true q else 0) +
         (if 0 < q then (if p = q then (2 : Rat) else 1) * radDn true q else 0)) * u a b else 0) := by
    rw [← sumTri_add, ← sumTri_add, ← sumTri_add, ← sumTri_sub]
    apply sumTri_congr; intro a b _
    split <;> split <;> split <;> split <;> split <;> grind
  rw [hsplit]
  have t1 : sumTri n (fun a b => if a = p + 1 ∧ b = q ∧ p + 1 < n then u a b else 0) =
      if p + 1 < n then u (p + 1) q else 0 := by
    by_cases c1 : p + 1 < n
    · rw [sumTri_single n (p + 1) q _ c1 (by have := hpq.1; omega)
        (fun a b _ hne => by simp [show ¬ (a = p + 1 ∧ b = q ∧ p + 1 < n) from fun x => hne ⟨x.1, x.2.1⟩])]
      simp [c1]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c1])]
      simp [c1]
  have t2 : sumTri n (fun a b => if a = p - 1 ∧ b = q ∧ q < p then
        (if p - 1 = q then (2 : Rat) else 1) * u a b else 0) =
      if q < p then (if p - 1 = q then (2 : Rat) else 1) * u (p - 1) q else 0 := by
    by_cases c2 : q < p
    · rw [sumTri_single n (p - 1) q _ (by have := hpq.2; omega) (by omega)
        (fun a b _ hne => by simp [show ¬ (a = p - 1 ∧ b = q ∧ q < p) from fun x => hne ⟨x.1, x.2.1⟩])]
      simp [c2]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c2])]
      simp [c2]
  have t3 : sumTri n (fun a b => if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then
        (if p = q + 1 then (2 : Rat) else 1) * radDn true (q + 1) * u a b else 0) =
      if q + 1 ≤ p then (if p = q + 1 then (2 : Rat) else 1) * radDn true (q + 1) * u p (q + 1) else 0 := by
    by_cases c3 : q + 1 ≤ p
    · rw [sumTri_single n p (q + 1) _ hpq.2 c3
        (fun a b _ hne => by simp [show ¬ (a = p ∧ b = q + 1 ∧ q + 1 ≤ p) from fun x => hne ⟨x.1, x.2.1⟩])]
      simp [c3]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c3])]
      simp [c3]
  have t4 : sumTri n (fun a b => if a = p ∧ b = q - 1 ∧ 0 < q then radUp true (q - 1) * u a b else 0) =
      if 0 < q then radUp true (q - 1) * u p (q - 1) else 0 := by
    by_cases c4 : 0 < q
    · rw [sumTri_single n p (q - 1) _ hpq.2 (by have := hpq.1; omega)
        (fun a b _ hne => by simp [show ¬ (a = p ∧ b = q - 1 ∧ 0 < q) from fun x => hne ⟨x.1, x.2.1⟩])]
      simp [c4]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c4])]
      simp [c4]
  have t0 : sumTri n (fun a b => if a = p ∧ b = q then
        ((if p + 1 < n then (if p = q then (2 : Rat) else 1) else 0) +
         (if q < p then 1 else 0) +
         (if q + 1 ≤ p then radUp true q else 0) +
         (if 0 < q then (if p = q then (2 : Rat) else 1) * radDn true q else 0)) * u a b else 0) =
      ((if p + 1 < n then (if p = q then (2 : Rat) else 1) else 0) +
       (if q < p then 1 else 0) +
       (if q + 1 ≤ p then radUp true q else 0) +
       (if 0 < q then (if p = q then (2 : Rat) else 1) * radDn true q else 0)) * u p q := by
    rw [sumTri_single n p q _ hpq.2 hpq.1 (fun a b _ hne => by simp [hne])]
    simp
  rw [t1, t2, t3, t4, t0, sheetLIT_expand n hn u p q hpq]

private theorem dipole_entry (s₁ : Side) (i₁ j₁ : Nat) (s₂ : Side) (i₂ j₂ : Nat) (rate : Rat)
    (s : Side) (i j : Nat) :
    dipole s₁ i₁ j₁ s₂ i₂ j₂ rate s i j =
      (if s = s₂ ∧ i = i₂ ∧ j = j₂ then rate else 0) -
      (if s = s₁ ∧ i = i₁ ∧ j = j₁ then rate else 0) := by
  unfold dipole addVec scaleVec unitVec; grind

private theorem ite_dipole_entry (c : Prop) [Decidable c]
    (s₁ : Side) (i₁ j₁ : Nat) (s₂ : Side) (i₂ j₂ : Nat) (rate : Rat)
    (s : Side) (i j : Nat) :
    (if c then dipole s₁ i₁ j₁ s₂ i₂ j₂ rate else zeroVec) s i j =
      if c then (if s = s₂ ∧ i = i₂ ∧ j = j₂ then rate else 0) -
                (if s = s₁ ∧ i = i₁ ∧ j = j₁ then rate else 0) else 0 := by
  split <;> simp [dipole_entry, zeroVec]

private theorem colL0_E_entry (n a b p q : Nat) :
    colL0 true n Side.E a b Side.E p q =
      let dm : Rat := if a = b then 2 else 1
      (if a + 1 < n then ((if p = a + 1 ∧ q = b then dm * radUp true a else 0) -
                          (if p = a ∧ q = b then dm * radUp true a else 0)) else 0) +
      (if b < a then ((if p = a - 1 ∧ q = b then dm * radDn true a else 0) -
                      (if p = a ∧ q = b then dm * radDn true a else 0)) else 0) +
      (if b + 1 ≤ a then ((if p = a ∧ q = b + 1 then dm else 0) -
                          (if p = a ∧ q = b then dm else 0)) else 0) +
      (if 0 < b then ((if p = a ∧ q = b - 1 then dm else 0) -
                      (if p = a ∧ q = b then dm else 0)) else 0) := by
  unfold colL0
  simp only [addVec, ite_dipole_entry, dipole_entry, true_and]
  grind

private theorem colL0_I_entry (n a b p q : Nat) :
    colL0 true n Side.I b a Side.I q p =
      let dm : Rat := if b = a then 2 else 1
      (if b + 1 ≤ a then ((if q = b + 1 ∧ p = a then dm * radUp true b else 0) -
                          (if q = b ∧ p = a then dm * radUp true b else 0)) else 0) +
      (if 0 < b then ((if q = b - 1 ∧ p = a then dm * radDn true b else 0) -
                      (if q = b ∧ p = a then dm * radDn true b else 0)) else 0) +
      (if a + 1 < n then ((if q = b ∧ p = a + 1 then dm else 0) -
                          (if q = b ∧ p = a then dm else 0)) else 0) +
      (if b < a then ((if q = b ∧ p = a - 1 then dm else 0) -
                      (if q = b ∧ p = a then dm else 0)) else 0) := by
  unfold colL0
  simp only [addVec, ite_dipole_entry, dipole_entry, true_and]
  grind

private theorem colL0_E_eq_sheetLEKernel (n a b p q : Nat) (hn : 1 ≤ n)
    (hab : inTri n a b) (hpq : inTri n p q) :
    colL0 true n Side.E a b Side.E p q = sheetLEKernel n p q a b := by
  unfold sheetLEKernel
  rw [sheetLE_expand n hn _ p q hpq, colL0_E_entry]
  dsimp only
  by_cases e0 : a = p ∧ b = q
  · rcases e0 with ⟨rfl, rfl⟩
    by_cases h1 : a + 1 < n <;> by_cases h2 : b < a <;> by_cases h3 : 0 < b <;> by_cases h4 : a = b
    all_goals
      (try (have ha_sub : a ≠ a - 1 := by omega))
      (try (have hb_sub : b ≠ b - 1 := by omega))
      (try simp only [ha_sub, ↓reduceIte])
      (try simp only [hb_sub, ↓reduceIte])
      simp [h1, h2, h3, h4, show ¬ (a = a + 1) by omega, show ¬ (b = b + 1) by omega,
            show (b + 1 ≤ a) ↔ b < a by omega] <;> grind
  · by_cases e1 : a = p + 1 ∧ b = q
    · rcases e1 with ⟨rfl, rfl⟩
      have c1 : p + 1 < n := hab.2
      have hne : p + 1 ≠ b := by have := hpq.1; omega
      have hlt : b < p + 1 := by have := hpq.1; omega
      have hle : b + 1 ≤ p + 1 := by have := hpq.1; omega
      by_cases d1 : p + 1 + 1 < n <;> by_cases d4 : 0 < b
      all_goals
        (try (have hb_sub : b ≠ b - 1 := by omega))
        (try simp only [hb_sub, ↓reduceIte])
        simp [c1, hne, hlt, hle, d1, d4, show p + 1 - 1 = p by omega,
              show ¬ (p = p + 1) by omega, show ¬ (p = p + 1 + 1) by omega,
              show ¬ (b = b + 1) by omega] <;> grind
    · by_cases e2 : q < p ∧ a = p - 1 ∧ b = q
      · rcases e2 with ⟨hlt, rfl, rfl⟩
        have c1 : (p - 1) + 1 < n := by have := hpq.2; omega
        by_cases d2 : b < p - 1 <;> by_cases d4 : 0 < b <;> by_cases d5 : p - 1 = b
        all_goals
          (try (have hb_sub : b ≠ b - 1 := by omega))
          (try simp only [hb_sub, ↓reduceIte])
          simp [c1, hlt, d2, d4, d5, show (p - 1) + 1 = p by omega,
                show ¬ (p = p - 1) by omega, show ¬ (p = p - 1 - 1) by omega,
                show ¬ (b = b + 1) by omega,
                show ¬ (p = b) by omega, show (b + 1 ≤ p - 1) ↔ b < p - 1 by omega] <;> grind
      · by_cases e3 : q + 1 ≤ p ∧ a = p ∧ b = q + 1
        · rcases e3 with ⟨hle, rfl, rfl⟩
          have hpos : 0 < q + 1 := Nat.succ_pos q
          by_cases d1 : a + 1 < n <;> by_cases d2 : q + 1 < a <;> by_cases d5 : a = q + 1 <;>
            simp [hle, hpos, d1, d2, d5, show (q + 1) - 1 = q by omega,
                  show ¬ (a = a + 1) by omega, show ¬ (a = a - 1) by omega,
                  show ¬ (q = q + 1) by omega, show ¬ (q = q + 1 + 1) by omega,
                  show ¬ (q + 1 = q) by omega, show (q + 1 + 1 ≤ a) ↔ q + 1 < a by omega] <;> grind
        · by_cases e4 : 0 < q ∧ a = p ∧ b = q - 1
          · rcases e4 with ⟨hq0, rfl, rfl⟩
            have hle : (q - 1) + 1 ≤ a := by have := hpq.1; omega
            have hlt : q - 1 < a := by have := hpq.1; omega
            have hne : a ≠ q - 1 := by omega
            by_cases d1 : a + 1 < n <;> by_cases d4 : 0 < q - 1 <;>
              simp [hq0, hle, hlt, hne, d1, d4, show (q - 1) + 1 = q by omega,
                    show ¬ (a = a + 1) by omega, show ¬ (a = a - 1) by omega,
                    show ¬ (q = q - 1) by omega, show ¬ (q = q - 1 - 1) by omega] <;> grind
          · have hcol0 : colL0 true n Side.E a b Side.E p q = 0 :=
              Classical.byContradiction fun hnz => by
                rcases colL0_E_support' n a b p q hab hnz with h | h | h | h | h
                · exact e0 h
                · exact e1 h
                · exact e2 h
                · exact e3 h
                · exact e4 h
            rw [← colL0_E_entry, hcol0]
            have n0 : ¬ (p = a ∧ q = b) := fun h => e0 ⟨h.1.symm, h.2.symm⟩
            have n1 : ¬ (p + 1 = a ∧ q = b) := fun h => e1 ⟨h.1.symm, h.2.symm⟩
            have n2 : ¬ (q < p ∧ p - 1 = a ∧ q = b) := fun h => e2 ⟨h.1, h.2.1.symm, h.2.2.symm⟩
            have n3 : ¬ (q + 1 ≤ p ∧ p = a ∧ q + 1 = b) := fun h => e3 ⟨h.1, h.2.1.symm, h.2.2.symm⟩
            have n4 : ¬ (0 < q ∧ p = a ∧ q - 1 = b) := fun h => e4 ⟨h.1, h.2.1.symm, h.2.2.symm⟩
            simp only [n0, ↓reduceIte]
            by_cases c1 : p + 1 < n <;> by_cases c2 : q < p <;> by_cases c3 : q + 1 ≤ p <;> by_cases c4 : 0 < q
            all_goals
              (try (have h2' : ¬ (p - 1 = a ∧ q = b) := fun h => n2 ⟨c2, h⟩))
              (try (have h3' : ¬ (p = a ∧ q + 1 = b) := fun h => n3 ⟨c3, h⟩))
              (try (have h4' : ¬ (p = a ∧ q - 1 = b) := fun h => n4 ⟨c4, h⟩))
              simp only [c1, c2, c3, c4, n1, ↓reduceIte]
              (try simp only [h2', ↓reduceIte])
              (try simp only [h3', ↓reduceIte])
              (try simp only [h4', ↓reduceIte])
              grind

private theorem colL0_I_eq_sheetLITKernel (n a b p q : Nat) (hn : 1 ≤ n)
    (hab : inTri n a b) (hpq : inTri n p q) :
    colL0 true n Side.I b a Side.I q p = sheetLITKernel n p q a b := by
  unfold sheetLITKernel
  rw [sheetLIT_expand n hn _ p q hpq, colL0_I_entry]
  dsimp only
  by_cases e0 : a = p ∧ b = q
  · rcases e0 with ⟨rfl, rfl⟩
    by_cases h1 : a + 1 < n <;> by_cases h2 : b < a <;> by_cases h3 : 0 < b <;> by_cases h4 : a = b
    all_goals
      (try (have h4' : b = a := h4.symm))
      (try (have h4'' : b ≠ a := fun h => h4 h.symm))
      (try (have ha0 : 0 < a := by have := hpq.1; omega))
      (try (have ha_sub : a ≠ a - 1 := by omega))
      (try (have hb_sub : b ≠ b - 1 := by omega))
      (try (have hle : b + 1 ≤ a := by omega))
      (try (have hnle : ¬ (b + 1 ≤ a) := by omega))
      simp only [h1, h2, h3, h4, ↓reduceIte]
      (try simp only [h4', ↓reduceIte])
      (try simp only [h4'', ↓reduceIte])
      (try simp only [hle, ↓reduceIte])
      (try simp only [hnle, ↓reduceIte])
      (try simp only [ha_sub, ↓reduceIte])
      (try simp only [hb_sub, ↓reduceIte])
      simp [show ¬ (b = b + 1) by omega, show ¬ (a = a + 1) by omega] <;> grind
  · by_cases e1 : a = p + 1 ∧ b = q
    · rcases e1 with ⟨rfl, rfl⟩
      have c1 : p + 1 < n := hab.2
      have hne : b ≠ p + 1 := by have := hpq.1; omega
      have hne' : p + 1 ≠ b := by omega
      have hlt : b < p + 1 := by have := hpq.1; omega
      have hle : b + 1 ≤ p + 1 := by have := hpq.1; omega
      by_cases d1 : p + 1 + 1 < n <;> by_cases d4 : 0 < b
      all_goals
        (try (have hb_sub : b ≠ b - 1 := by omega))
        simp only [c1, hne, hne', hlt, hle, d1, d4, show p + 1 - 1 = p by omega, ↓reduceIte]
        (try simp only [hb_sub, ↓reduceIte])
        simp [show ¬ (b = b + 1) by omega, show ¬ (p = p + 1) by omega,
              show ¬ (p = p + 1 + 1) by omega] <;> grind
    · by_cases e2 : q < p ∧ a = p - 1 ∧ b = q
      · rcases e2 with ⟨hlt, rfl, rfl⟩
        have c1 : (p - 1) + 1 < n := by have := hpq.2; omega
        by_cases d2 : b < p - 1 <;> by_cases d4 : 0 < b <;> by_cases d5 : p - 1 = b
        all_goals
          (try (have d5' : b = p - 1 := d5.symm))
          (try (have d5'' : b ≠ p - 1 := fun h => d5 h.symm))
          (try (have hb_sub : b ≠ b - 1 := by omega))
          (try (have hle : b + 1 ≤ p - 1 := by omega))
          (try (have hnle : ¬ (b + 1 ≤ p - 1) := by omega))
          (try (have hp_sub : ¬ (p = p - 1 - 1) := by omega))
          simp only [c1, hlt, d2, d4, d5, show (p - 1) + 1 = p by omega,
                     show ¬ (p = p - 1) by omega, show ¬ (p = b) by omega, ↓reduceIte]
          (try simp only [d5', ↓reduceIte])
          (try simp only [d5'', ↓reduceIte])
          (try simp only [hle, ↓reduceIte])
          (try simp only [hnle, ↓reduceIte])
          (try simp only [hb_sub, ↓reduceIte])
          (try simp only [hp_sub, ↓reduceIte])
          simp [show ¬ (b = b + 1) by omega] <;> grind
      · by_cases e3 : q + 1 ≤ p ∧ a = p ∧ b = q + 1
        · rcases e3 with ⟨hle, rfl, rfl⟩
          have hpos : 0 < q + 1 := Nat.succ_pos q
          by_cases d1 : a + 1 < n <;> by_cases d2 : q + 1 < a <;> by_cases d5 : a = q + 1
          all_goals
            (try (have d5' : q + 1 = a := d5.symm))
            (try (have d5'' : q + 1 ≠ a := fun h => d5 h.symm))
            (try (have ha_sub : a ≠ a - 1 := by omega))
            (try (have hle2 : q + 1 + 1 ≤ a := by omega))
            (try (have hnle2 : ¬ (q + 1 + 1 ≤ a) := by omega))
            simp only [hle, hpos, d1, d2, d5, show (q + 1) - 1 = q by omega,
                       show ¬ (q = q + 1) by omega, show ¬ (q = q + 1 + 1) by omega,
                       show ¬ (q + 1 = q) by omega, ↓reduceIte]
            (try simp only [d5', ↓reduceIte])
            (try simp only [d5'', ↓reduceIte])
            (try simp only [hle2, ↓reduceIte])
            (try simp only [hnle2, ↓reduceIte])
            (try simp only [ha_sub, ↓reduceIte])
            simp [show ¬ (a = a + 1) by omega] <;> grind
        · by_cases e4 : 0 < q ∧ a = p ∧ b = q - 1
          · rcases e4 with ⟨hq0, rfl, rfl⟩
            have hle : (q - 1) + 1 ≤ a := by have := hpq.1; omega
            have hlt : q - 1 < a := by have := hpq.1; omega
            have hne : q - 1 ≠ a := by omega
            have hne' : a ≠ q - 1 := by omega
            by_cases d1 : a + 1 < n <;> by_cases d4 : 0 < q - 1
            all_goals
              (try (have ha_sub : a ≠ a - 1 := by omega))
              (try (have hq_sub : ¬ (q = q - 1 - 1) := by omega))
              simp only [hq0, hle, hlt, hne, hne', d1, d4, show (q - 1) + 1 = q by omega,
                         show ¬ (q = q - 1) by omega, ↓reduceIte]
              (try simp only [ha_sub, ↓reduceIte])
              (try simp only [hq_sub, ↓reduceIte])
              simp [show ¬ (a = a + 1) by omega] <;> grind
          · have hcol0 : colL0 true n Side.I b a Side.I q p = 0 :=
              Classical.byContradiction fun hnz => by
                rcases colL0_I_support' n a b p q hab hnz with h | h | h | h | h
                · exact e0 h
                · exact e1 h
                · exact e2 h
                · exact e3 h
                · exact e4 h
            rw [← colL0_I_entry, hcol0]
            have n0 : ¬ (p = a ∧ q = b) := fun h => e0 ⟨h.1.symm, h.2.symm⟩
            have n1 : ¬ (p + 1 = a ∧ q = b) := fun h => e1 ⟨h.1.symm, h.2.symm⟩
            have n2 : ¬ (q < p ∧ p - 1 = a ∧ q = b) := fun h => e2 ⟨h.1, h.2.1.symm, h.2.2.symm⟩
            have n3 : ¬ (q + 1 ≤ p ∧ p = a ∧ q + 1 = b) := fun h => e3 ⟨h.1, h.2.1.symm, h.2.2.symm⟩
            have n4 : ¬ (0 < q ∧ p = a ∧ q - 1 = b) := fun h => e4 ⟨h.1, h.2.1.symm, h.2.2.symm⟩
            simp only [n0, ↓reduceIte]
            by_cases c1 : p + 1 < n <;> by_cases c2 : q < p <;> by_cases c3 : q + 1 ≤ p <;> by_cases c4 : 0 < q
            all_goals
              (try (have h2' : ¬ (p - 1 = a ∧ q = b) := fun h => n2 ⟨c2, h⟩))
              (try (have h3' : ¬ (p = a ∧ q + 1 = b) := fun h => n3 ⟨c3, h⟩))
              (try (have h4' : ¬ (p = a ∧ q - 1 = b) := fun h => n4 ⟨c4, h⟩))
              simp only [c1, c2, c3, c4, n1, ↓reduceIte]
              (try simp only [h2', ↓reduceIte])
              (try simp only [h3', ↓reduceIte])
              (try simp only [h4', ↓reduceIte])
              grind

/-- **Exact exterior sheet identification (`L0_E = sheetLE` on `T_n`):**
for all `n ≥ 1`, all `v : Vec`, and all `(p, q) ∈ T_n`. -/
theorem L0_E_eq_sheetLE (n : Nat) (hn : 1 ≤ n) (v : Vec) (p q : Nat) (hpq : inTri n p q) :
    L0 true n v Side.E p q = sheetLE n (fun a b => v Side.E a b) p q := by
  unfold L0 applyCols
  have hI0 : sumSites n (fun s a b => v s a b * colL0 true n s a b Side.E p q) =
      sumSites n (fun s a b => match s with
        | Side.E => v Side.E a b * colL0 true n Side.E a b Side.E p q
        | Side.I => 0) := by
    apply sumSites_congr; intro s a b _
    cases s
    · rfl
    · rw [colL0_I_to_E_zero]; grind
  rw [hI0, sumSites_E_eq_sumTri, sheetLE_eq_triOp n hn (fun a b => v Side.E a b) p q hpq]
  unfold triOp
  apply sumTri_congr; intro a b hab
  rw [colL0_E_eq_sheetLEKernel n a b p q hn hab hpq]; grind

/-- **Exact transposed interior sheet identification (`L0_I^T = sheetLIT` on `T_n`):**
for all `n ≥ 1`, all `v : Vec`, and all `(p, q) ∈ T_n`. -/
theorem L0_I_eq_sheetLIT (n : Nat) (hn : 1 ≤ n) (v : Vec) (p q : Nat) (hpq : inTri n p q) :
    L0 true n v Side.I q p = sheetLIT n (fun a b => v Side.I b a) p q := by
  unfold L0 applyCols
  have hE0 : sumSites n (fun s a b => v s a b * colL0 true n s a b Side.I q p) =
      sumSites n (fun s a b => match s with
        | Side.E => 0
        | Side.I => v Side.I a b * colL0 true n Side.I a b Side.I q p) := by
    apply sumSites_congr; intro s a b _
    cases s
    · rw [colL0_E_to_I_zero]; grind
    · rfl
  rw [hE0, sumSites_I_eq_sumTri, sheetLIT_eq_triOp n hn (fun a b => v Side.I b a) p q hpq]
  unfold triOp
  apply sumTri_congr; intro a b hab
  rw [colL0_I_eq_sheetLITKernel n a b p q hn hab hpq]; grind

/-- **Exact pooled sensor decomposition (`finePooled = triP_E + triP_I`):**
for all `n : Nat`, all `v : Vec`, and all `k : Nat`. -/
theorem finePooled_eq_triP (n : Nat) (v : Vec) (k : Nat) :
    finePooled n v k =
      triP (1 / 2 : Rat) n (fun a b => v Side.E a b) k +
        triP (1 / 2 : Rat) n (fun a b => v Side.I b a) k := by
  by_cases hk : k < n
  · rw [finePooled_eq_sumSites n v k hk]
    have hsplit : sumSites n (fun s i j =>
          ((if i = k then (1 / 2 : Rat) else 0) + (if j = k then (1 / 2 : Rat) else 0)) * v s i j) =
        sumSites n (fun s i j => match s with
          | Side.E => (1 / 2 : Rat) * (((if i = k then (1 : Rat) else 0) + (if j = k then 1 else 0)) * v Side.E i j)
          | Side.I => 0) +
        sumSites n (fun s i j => match s with
          | Side.E => 0
          | Side.I => (1 / 2 : Rat) * (((if j = k then (1 : Rat) else 0) + (if i = k then 1 else 0)) * v Side.I i j)) := by
      rw [← sumSites_add]
      apply sumSites_congr; intro s i j _
      cases s <;> (simp only; split <;> split <;> grind)
    rw [hsplit, sumSites_E_eq_sumTri, sumSites_I_eq_sumTri]
    unfold triP
    simp only [hk, ↓reduceIte]
    rw [← sumTri_mul_left, ← sumTri_mul_left]
  · unfold finePooled margI margJ triP
    simp [hk]

/-! ### Dirichlet Energy Identity & Stationary (`λ = 0`) Closure -/

private theorem sumToG_rat_nonneg (m : Nat) (f : Nat → Rat)
    (h : ∀ i, i < m → 0 ≤ f i) : 0 ≤ sumToG m f := by
  induction m with
  | zero => simp [sumToG]
  | succ m ih =>
    simp only [sumToG]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    grind

private theorem sumToG_rat_nonneg_eq_zero (m : Nat) (f : Nat → Rat)
    (h : ∀ i, i < m → 0 ≤ f i) (hz : sumToG m f = 0) :
    ∀ i, i < m → f i = 0 := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    simp only [sumToG] at hz
    have h1 : 0 ≤ sumToG m f := sumToG_rat_nonneg m f (fun i hi => h i (by omega))
    have h2 : 0 ≤ f m := h m (by omega)
    have hs : sumToG m f = 0 := by grind
    have hm : f m = 0 := by grind
    intro i hi
    by_cases him : i = m
    · subst him; exact hm
    · exact ih (fun j hj => h j (by omega)) hs i (by omega)

private theorem sumTri_rat_nonneg (n : Nat) (f : Nat → Nat → Rat)
    (h : ∀ p q, inTri n p q → 0 ≤ f p q) : 0 ≤ sumTri n f := by
  unfold sumTri
  apply sumToG_rat_nonneg; intro p hp
  apply sumToG_rat_nonneg; intro q hq
  exact h p q ⟨by omega, hp⟩

private theorem sumTri_rat_nonneg_eq_zero (n : Nat) (f : Nat → Nat → Rat)
    (h : ∀ p q, inTri n p q → 0 ≤ f p q) (hz : sumTri n f = 0) :
    ∀ p q, inTri n p q → f p q = 0 := by
  unfold sumTri at hz
  have hp0 := sumToG_rat_nonneg_eq_zero n _ (fun p hp =>
    sumToG_rat_nonneg (p + 1) _ (fun q hq => h p q ⟨by omega, hp⟩)) hz
  intro p q hpq
  exact sumToG_rat_nonneg_eq_zero (p + 1) _ (fun r hr => h p r ⟨by omega, hpq.2⟩)
    (hp0 p hpq.2) q (by have := hpq.1; omega)

private theorem sumTri_rad_reindex (n : Nat) (g : Nat → Nat → Rat) :
    sumTri n (fun p q => if q < p then g (p - 1) q else 0) =
      sumTri n (fun p q => if p + 1 < n then g p q else 0) := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold sumTri
    rw [sumToG_shift m (fun p => sumToG (p + 1) (fun q => if q < p then g (p - 1) q else 0))]
    have hz0 : sumToG (0 + 1) (fun q => if q < 0 then g (0 - 1) q else 0) = 0 := by
      simp [sumToG]
    rw [hz0, show (0 : Rat) + sumToG m (fun i => sumToG (i + 1 + 1) (fun q =>
        if q < i + 1 then g (i + 1 - 1) q else 0)) =
        sumToG m (fun i => sumToG (i + 1) (fun q => g i q)) by
      have hcon : sumToG m (fun i => sumToG (i + 1 + 1) (fun q =>
          if q < i + 1 then g (i + 1 - 1) q else 0)) =
          sumToG m (fun i => sumToG (i + 1) (fun q => g i q)) := by
        apply sumToG_congr; intro i _
        rw [sumToG_succ]
        have h1 : sumToG (i + 1) (fun q => if q < i + 1 then g (i + 1 - 1) q else 0) =
            sumToG (i + 1) (fun q => g i q) := by
          apply sumToG_congr; intro q hq
          simp [hq]
        rw [h1]
        simp
      rw [hcon]; grind]
    rw [sumToG_split_last (m + 1) (by omega)]
    dsimp only
    rw [Nat.add_sub_cancel]
    have hlast : sumToG (m + 1) (fun q => if m + 1 < m + 1 then g m q else 0) = 0 := by
      apply sumToG_zero; intro q _; simp
    have hpref : sumToG m (fun p => sumToG (p + 1) (fun q => if p + 1 < m + 1 then g p q else 0)) =
        sumToG m (fun p => sumToG (p + 1) (fun q => g p q)) := by
      apply sumToG_congr; intro p hp
      apply sumToG_congr; intro q _
      simp [show p + 1 < m + 1 by omega]
    rw [hpref, hlast]; grind

private theorem sumTri_vert_reindex (n : Nat) (g : Nat → Nat → Rat) :
    sumTri n (fun p q => if 0 < q then g p (q - 1) else 0) =
      sumTri n (fun p q => if q + 1 ≤ p then g p q else 0) := by
  unfold sumTri
  apply sumToG_congr; intro p _
  rw [sumToG_shift p (fun q => if 0 < q then g p (q - 1) else 0)]
  have hz0 : (if (0 : Nat) < 0 then g p (0 - 1) else (0 : Rat)) = 0 := by simp
  rw [hz0]
  have h1 : sumToG p (fun q => if 0 < q + 1 then g p (q + 1 - 1) else 0) =
      sumToG p (fun q => g p q) := by
    apply sumToG_congr; intro q _
    simp [Nat.succ_pos q]
  rw [h1, sumToG_succ]
  dsimp only
  have hpref : sumToG p (fun q => if q + 1 ≤ p then g p q else 0) = sumToG p (fun q => g p q) := by
    apply sumToG_congr; intro q hq
    simp [show q + 1 ≤ p by omega]
  have hlast : (if p + 1 ≤ p then g p p else (0 : Rat)) = 0 := by
    simp [show ¬ (p + 1 ≤ p) by omega]
  rw [hpref, hlast]; grind

/-- **Exact rational Dirichlet energy form for `sheetLE`:**
`- ∑_{(p,q) ∈ T_n} (u(p,q) / volE(p,q)) * (L_E u)(p,q) = ∑_{edges} cond * (x_a - x_b)^2`. -/
theorem sheetLE_dirichlet_energy (n : Nat) (u : Nat → Nat → Rat) :
    let x := fun p q => u p q / volE n p q;
    - sumTri n (fun p q => x p q * sheetLE n u p q) =
      sumTri n (fun p q => if p + 1 < n then coneRH n p * (x (p + 1) q - x p q) ^ 2 else 0) +
      sumTri n (fun p q => if q + 1 ≤ p then coneR n p * (x p (q + 1) - x p q) ^ 2 else 0) := by
  intro x
  have hsplit : sumTri n (fun p q => x p q * sheetLE n u p q) =
      sumTri n (fun p q => if p + 1 < n then x p q * coneRH n p * (x (p + 1) q - x p q) else 0) +
      sumTri n (fun p q => if q < p then x p q * coneRH n (p - 1) * (x (p - 1) q - x p q) else 0) +
      sumTri n (fun p q => if q + 1 ≤ p then x p q * coneR n p * (x p (q + 1) - x p q) else 0) +
      sumTri n (fun p q => if 0 < q then x p q * coneR n p * (x p (q - 1) - x p q) else 0) := by
    rw [← sumTri_add, ← sumTri_add, ← sumTri_add]
    apply sumTri_congr; intro p q hpq
    unfold sheetLE
    simp only [hpq.1, hpq.2, and_self, ↓reduceIte]
    split <;> split <;> split <;> split <;> grind
  rw [hsplit]
  have hr2 : sumTri n (fun p q => if q < p then x p q * coneRH n (p - 1) * (x (p - 1) q - x p q) else 0) =
      sumTri n (fun p q => if p + 1 < n then x (p + 1) q * coneRH n p * (x p q - x (p + 1) q) else 0) := by
    have hcongr : sumTri n (fun p q => if q < p then x p q * coneRH n (p - 1) * (x (p - 1) q - x p q) else 0) =
        sumTri n (fun p q => if q < p then
          (fun a b => x (a + 1) b * coneRH n a * (x a b - x (a + 1) b)) (p - 1) q else 0) := by
      apply sumTri_congr; intro p q _
      by_cases h : q < p
      · have hp1 : p - 1 + 1 = p := by omega
        simp [h, hp1]
      · simp [h]
    exact hcongr.trans (sumTri_rad_reindex n (fun a b => x (a + 1) b * coneRH n a * (x a b - x (a + 1) b)))
  have hv2 : sumTri n (fun p q => if 0 < q then x p q * coneR n p * (x p (q - 1) - x p q) else 0) =
      sumTri n (fun p q => if q + 1 ≤ p then x p (q + 1) * coneR n p * (x p q - x p (q + 1)) else 0) := by
    have hcongr : sumTri n (fun p q => if 0 < q then x p q * coneR n p * (x p (q - 1) - x p q) else 0) =
        sumTri n (fun p q => if 0 < q then
          (fun a b => x a (b + 1) * coneR n a * (x a b - x a (b + 1))) p (q - 1) else 0) := by
      apply sumTri_congr; intro p q _
      by_cases h : 0 < q
      · have hq1 : q - 1 + 1 = q := by omega
        simp [h, hq1]
      · simp [h]
    exact hcongr.trans (sumTri_vert_reindex n (fun a b => x a (b + 1) * coneR n a * (x a b - x a (b + 1))))
  rw [hr2, hv2]
  have hneg : ∀ s : Rat, -s = (-1 : Rat) * s := fun s => by grind
  have hrad : - (sumTri n (fun p q => if p + 1 < n then x p q * coneRH n p * (x (p + 1) q - x p q) else 0) +
      sumTri n (fun p q => if p + 1 < n then x (p + 1) q * coneRH n p * (x p q - x (p + 1) q) else 0)) =
      sumTri n (fun p q => if p + 1 < n then coneRH n p * (x (p + 1) q - x p q) ^ 2 else 0) := by
    rw [← sumTri_add, hneg, ← sumTri_mul_left n (-1)]
    apply sumTri_congr; intro p q _
    by_cases h : p + 1 < n <;> simp [h] <;> grind
  have hvert : - (sumTri n (fun p q => if q + 1 ≤ p then x p q * coneR n p * (x p (q + 1) - x p q) else 0) +
      sumTri n (fun p q => if q + 1 ≤ p then x p (q + 1) * coneR n p * (x p q - x p (q + 1)) else 0)) =
      sumTri n (fun p q => if q + 1 ≤ p then coneR n p * (x p (q + 1) - x p q) ^ 2 else 0) := by
    rw [← sumTri_add, hneg, ← sumTri_mul_left n (-1)]
    apply sumTri_congr; intro p q _
    by_cases h : q + 1 ≤ p <;> simp [h] <;> grind
  grind

/-- **Exact rational Dirichlet energy form for `sheetLIT`:**
`- ∑_{(p,q) ∈ T_n} (u(p,q) / volIT(p,q)) * (L_I^T u)(p,q) = ∑_{edges} cond * (y_a - y_b)^2`. -/
theorem sheetLIT_dirichlet_energy (n : Nat) (u : Nat → Nat → Rat) :
    let y := fun p q => u p q / volIT n p q;
    - sumTri n (fun p q => y p q * sheetLIT n u p q) =
      sumTri n (fun p q => if p + 1 < n then coneR n q * (y (p + 1) q - y p q) ^ 2 else 0) +
      sumTri n (fun p q => if q + 1 ≤ p then coneRH n q * (y p (q + 1) - y p q) ^ 2 else 0) := by
  intro y
  have hsplit : sumTri n (fun p q => y p q * sheetLIT n u p q) =
      sumTri n (fun p q => if p + 1 < n then y p q * coneR n q * (y (p + 1) q - y p q) else 0) +
      sumTri n (fun p q => if q < p then y p q * coneR n q * (y (p - 1) q - y p q) else 0) +
      sumTri n (fun p q => if q + 1 ≤ p then y p q * coneRH n q * (y p (q + 1) - y p q) else 0) +
      sumTri n (fun p q => if 0 < q then y p q * coneRH n (q - 1) * (y p (q - 1) - y p q) else 0) := by
    rw [← sumTri_add, ← sumTri_add, ← sumTri_add]
    apply sumTri_congr; intro p q hpq
    unfold sheetLIT
    simp only [hpq.1, hpq.2, and_self, ↓reduceIte]
    split <;> split <;> split <;> split <;> grind
  rw [hsplit]
  have hr2 : sumTri n (fun p q => if q < p then y p q * coneR n q * (y (p - 1) q - y p q) else 0) =
      sumTri n (fun p q => if p + 1 < n then y (p + 1) q * coneR n q * (y p q - y (p + 1) q) else 0) := by
    have hcongr : sumTri n (fun p q => if q < p then y p q * coneR n q * (y (p - 1) q - y p q) else 0) =
        sumTri n (fun p q => if q < p then
          (fun a b => y (a + 1) b * coneR n b * (y a b - y (a + 1) b)) (p - 1) q else 0) := by
      apply sumTri_congr; intro p q _
      by_cases h : q < p
      · have hp1 : p - 1 + 1 = p := by omega
        simp [h, hp1]
      · simp [h]
    exact hcongr.trans (sumTri_rad_reindex n (fun a b => y (a + 1) b * coneR n b * (y a b - y (a + 1) b)))
  have hv2 : sumTri n (fun p q => if 0 < q then y p q * coneRH n (q - 1) * (y p (q - 1) - y p q) else 0) =
      sumTri n (fun p q => if q + 1 ≤ p then y p (q + 1) * coneRH n q * (y p q - y p (q + 1)) else 0) := by
    have hcongr : sumTri n (fun p q => if 0 < q then y p q * coneRH n (q - 1) * (y p (q - 1) - y p q) else 0) =
        sumTri n (fun p q => if 0 < q then
          (fun a b => y a (b + 1) * coneRH n b * (y a b - y a (b + 1))) p (q - 1) else 0) := by
      apply sumTri_congr; intro p q _
      by_cases h : 0 < q
      · have hq1 : q - 1 + 1 = q := by omega
        simp [h, hq1]
      · simp [h]
    exact hcongr.trans (sumTri_vert_reindex n (fun a b => y a (b + 1) * coneRH n b * (y a b - y a (b + 1))))
  rw [hr2, hv2]
  have hneg : ∀ s : Rat, -s = (-1 : Rat) * s := fun s => by grind
  have hrad : - (sumTri n (fun p q => if p + 1 < n then y p q * coneR n q * (y (p + 1) q - y p q) else 0) +
      sumTri n (fun p q => if p + 1 < n then y (p + 1) q * coneR n q * (y p q - y (p + 1) q) else 0)) =
      sumTri n (fun p q => if p + 1 < n then coneR n q * (y (p + 1) q - y p q) ^ 2 else 0) := by
    rw [← sumTri_add, hneg, ← sumTri_mul_left n (-1)]
    apply sumTri_congr; intro p q _
    by_cases h : p + 1 < n <;> simp [h] <;> grind
  have hvert : - (sumTri n (fun p q => if q + 1 ≤ p then y p q * coneRH n q * (y p (q + 1) - y p q) else 0) +
      sumTri n (fun p q => if q + 1 ≤ p then y p (q + 1) * coneRH n q * (y p q - y p (q + 1)) else 0)) =
      sumTri n (fun p q => if q + 1 ≤ p then coneRH n q * (y p (q + 1) - y p q) ^ 2 else 0) := by
    rw [← sumTri_add, hneg, ← sumTri_mul_left n (-1)]
    apply sumTri_congr; intro p q _
    by_cases h : q + 1 ≤ p <;> simp [h] <;> grind
  grind

private theorem rat_sq_eq_zero_of_pos_mul {c d : Rat} (hc : 0 < c) (h : c * d ^ 2 = 0) :
    d = 0 := by
  have hne : c ≠ 0 := by grind
  have hd2 : d ^ 2 = 0 := by
    rcases Rat.mul_eq_zero.mp h with hc0 | hd0
    · exact absurd hc0 hne
    · exact hd0
  have hd2' : d * d = 0 := by
    have : d ^ 2 = d * d := by grind
    rw [← this]; exact hd2
  rcases Rat.mul_eq_zero.mp hd2' with h1 | h2
  · exact h1
  · exact h2

private theorem rat_nonneg_mul_sq {c d : Rat} (hc : 0 < c) : 0 ≤ c * d ^ 2 := by
  have hd : 0 ≤ d * d := by
    by_cases h : 0 ≤ d
    · exact Rat.mul_nonneg h h
    · have hd' : 0 ≤ -d := by grind
      have heq : d * d = (-d) * (-d) := by grind
      rw [heq]; exact Rat.mul_nonneg hd' hd'
  have hsq : d ^ 2 = d * d := by grind
  rw [hsq]
  exact Rat.mul_nonneg (Rat.le_of_lt hc) hd

/-- **`ker(L_E) = span(vol_E)` on `T_n` (`∀ n ≥ 1`).** -/
theorem sheetLE_ker_eq_span_volE (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
    (hker : ∀ p q, inTri n p q → sheetLE n u p q = 0) :
    ∃ c : Rat, ∀ p q, inTri n p q → u p q = c * volE n p q := by
  let x := fun p q => u p q / volE n p q
  have henergy : sumTri n (fun p q => if p + 1 < n then coneRH n p * (x (p + 1) q - x p q) ^ 2 else 0) +
      sumTri n (fun p q => if q + 1 ≤ p then coneR n p * (x p (q + 1) - x p q) ^ 2 else 0) = 0 := by
    rw [← sheetLE_dirichlet_energy n u, sumTri_zero n _ (fun p q hpq => by rw [hker p q hpq]; grind)]
    grind
  have hnn1 : ∀ p q, inTri n p q →
      0 ≤ (if p + 1 < n then coneRH n p * (x (p + 1) q - x p q) ^ 2 else 0) := by
    intro p q _
    by_cases h : p + 1 < n
    · simp only [h, ↓reduceIte]; exact rat_nonneg_mul_sq (coneRH_pos n p hn)
    · simp [h]
  have hnn2 : ∀ p q, inTri n p q →
      0 ≤ (if q + 1 ≤ p then coneR n p * (x p (q + 1) - x p q) ^ 2 else 0) := by
    intro p q _
    by_cases h : q + 1 ≤ p
    · simp only [h, ↓reduceIte]; exact rat_nonneg_mul_sq (coneR_pos n p hn)
    · simp [h]
  have hs1 : sumTri n (fun p q => if p + 1 < n then coneRH n p * (x (p + 1) q - x p q) ^ 2 else 0) = 0 := by
    have a1 := sumTri_rat_nonneg n _ hnn1
    have a2 := sumTri_rat_nonneg n _ hnn2
    grind
  have hs2 : sumTri n (fun p q => if q + 1 ≤ p then coneR n p * (x p (q + 1) - x p q) ^ 2 else 0) = 0 := by
    have a1 := sumTri_rat_nonneg n _ hnn1
    have a2 := sumTri_rat_nonneg n _ hnn2
    grind
  have hz1 := sumTri_rat_nonneg_eq_zero n _ hnn1 hs1
  have hz2 := sumTri_rat_nonneg_eq_zero n _ hnn2 hs2
  have hrad : ∀ p q, inTri n p q → p + 1 < n → x (p + 1) q = x p q := by
    intro p q hpq hlt
    have h := hz1 p q hpq
    simp only [hlt, ↓reduceIte] at h
    have hd := rat_sq_eq_zero_of_pos_mul (coneRH_pos n p hn) h
    grind
  have hvert : ∀ p q, inTri n p q → q + 1 ≤ p → x p (q + 1) = x p q := by
    intro p q hpq hle
    have h := hz2 p q hpq
    simp only [hle, ↓reduceIte] at h
    have hd := rat_sq_eq_zero_of_pos_mul (coneR_pos n p hn) h
    grind
  have hcol0 : ∀ p, p < n → x p 0 = x 0 0 := by
    intro p hp
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [hrad p 0 ⟨Nat.zero_le p, by omega⟩ hp]
      exact ih (by omega)
  have hconst : ∀ p q, inTri n p q → x p q = x 0 0 := by
    intro p q hpq
    have hq : ∀ q', q' ≤ p → x p q' = x p 0 := by
      intro q' hq'
      induction q' with
      | zero => rfl
      | succ q' ih =>
        rw [hvert p q' ⟨by omega, hpq.2⟩ hq']
        exact ih (by omega)
    rw [hq q hpq.1, hcol0 p hpq.2]
  refine ⟨x 0 0, fun p q hpq => ?_⟩
  have hxpq := hconst p q hpq
  change u p q / volE n p q = x 0 0 at hxpq
  have hv_ne : volE n p q ≠ 0 := by have := volE_pos n p q hn; grind
  have hdiv : (u p q / volE n p q) * volE n p q = u p q := Rat.div_mul_cancel hv_ne
  rw [← hdiv, hxpq]

/-- **`ker(L_I^T) = span(vol_I^T)` on `T_n` (`∀ n ≥ 1`).** -/
theorem sheetLIT_ker_eq_span_volIT (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
    (hker : ∀ p q, inTri n p q → sheetLIT n u p q = 0) :
    ∃ c : Rat, ∀ p q, inTri n p q → u p q = c * volIT n p q := by
  let y := fun p q => u p q / volIT n p q
  have henergy : sumTri n (fun p q => if p + 1 < n then coneR n q * (y (p + 1) q - y p q) ^ 2 else 0) +
      sumTri n (fun p q => if q + 1 ≤ p then coneRH n q * (y p (q + 1) - y p q) ^ 2 else 0) = 0 := by
    rw [← sheetLIT_dirichlet_energy n u, sumTri_zero n _ (fun p q hpq => by rw [hker p q hpq]; grind)]
    grind
  have hnn1 : ∀ p q, inTri n p q →
      0 ≤ (if p + 1 < n then coneR n q * (y (p + 1) q - y p q) ^ 2 else 0) := by
    intro p q _
    by_cases h : p + 1 < n
    · simp only [h, ↓reduceIte]; exact rat_nonneg_mul_sq (coneR_pos n q hn)
    · simp [h]
  have hnn2 : ∀ p q, inTri n p q →
      0 ≤ (if q + 1 ≤ p then coneRH n q * (y p (q + 1) - y p q) ^ 2 else 0) := by
    intro p q _
    by_cases h : q + 1 ≤ p
    · simp only [h, ↓reduceIte]; exact rat_nonneg_mul_sq (coneRH_pos n q hn)
    · simp [h]
  have hs1 : sumTri n (fun p q => if p + 1 < n then coneR n q * (y (p + 1) q - y p q) ^ 2 else 0) = 0 := by
    have a1 := sumTri_rat_nonneg n _ hnn1
    have a2 := sumTri_rat_nonneg n _ hnn2
    grind
  have hs2 : sumTri n (fun p q => if q + 1 ≤ p then coneRH n q * (y p (q + 1) - y p q) ^ 2 else 0) = 0 := by
    have a1 := sumTri_rat_nonneg n _ hnn1
    have a2 := sumTri_rat_nonneg n _ hnn2
    grind
  have hz1 := sumTri_rat_nonneg_eq_zero n _ hnn1 hs1
  have hz2 := sumTri_rat_nonneg_eq_zero n _ hnn2 hs2
  have hrad : ∀ p q, inTri n p q → p + 1 < n → y (p + 1) q = y p q := by
    intro p q hpq hlt
    have h := hz1 p q hpq
    simp only [hlt, ↓reduceIte] at h
    have hd := rat_sq_eq_zero_of_pos_mul (coneR_pos n q hn) h
    grind
  have hvert : ∀ p q, inTri n p q → q + 1 ≤ p → y p (q + 1) = y p q := by
    intro p q hpq hle
    have h := hz2 p q hpq
    simp only [hle, ↓reduceIte] at h
    have hd := rat_sq_eq_zero_of_pos_mul (coneRH_pos n q hn) h
    grind
  have hcol0 : ∀ p, p < n → y p 0 = y 0 0 := by
    intro p hp
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [hrad p 0 ⟨Nat.zero_le p, by omega⟩ hp]
      exact ih (by omega)
  have hconst : ∀ p q, inTri n p q → y p q = y 0 0 := by
    intro p q hpq
    have hq : ∀ q', q' ≤ p → y p q' = y p 0 := by
      intro q' hq'
      induction q' with
      | zero => rfl
      | succ q' ih =>
        rw [hvert p q' ⟨by omega, hpq.2⟩ hq']
        exact ih (by omega)
    rw [hq q hpq.1, hcol0 p hpq.2]
  refine ⟨y 0 0, fun p q hpq => ?_⟩
  have hypq := hconst p q hpq
  change u p q / volIT n p q = y 0 0 at hypq
  have hv_ne : volIT n p q ≠ 0 := by have := volIT_pos n p q hn; grind
  have hdiv : (u p q / volIT n p q) * volIT n p q = u p q := Rat.div_mul_cancel hv_ne
  rw [← hdiv, hypq]

private theorem sumToG_odd_eq_sq (n : Nat) :
    sumToG n (fun p => ((2 * p + 1 : Nat) : Rat)) = (n : Rat) * (n : Rat) := by
  induction n with
  | zero => simp [sumToG]
  | succ n ih =>
    rw [sumToG_succ, ih]
    push_cast; grind

private theorem sumToG_coneR_eq (n : Nat) (hn : 1 ≤ n) :
    sumToG n (coneR n) = (n : Rat) / 2 := by
  unfold coneR
  have h2n0 : ((2 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hcongr : sumToG n (fun p => ((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) =
      (1 / ((2 * n : Nat) : Rat)) * sumToG n (fun p => ((2 * p + 1 : Nat) : Rat)) := by
    rw [← sumToG_mul_left]
    apply sumToG_congr; intro p _; grind
  rw [hcongr, sumToG_odd_eq_sq]
  push_cast at h2n0 ⊢
  have h1 := Rat.div_mul_cancel h2n0 (a := (1 : Rat))
  have h2 := Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0) (a := (n : Rat))
  have hdiff : ((1 / (2 * (n : Rat))) * ((n : Rat) * (n : Rat)) - (n : Rat) / 2) * (2 * (n : Rat)) = 0 := by grind
  rcases Rat.mul_eq_zero.mp hdiff with hz | h0
  · grind
  · exact absurd h0 (rat_mul_ne_zero' (by decide) hn0)

theorem triP_volE_zero (n : Nat) (hn : 1 ≤ n) :
    triP (1 / 2 : Rat) n (volE n) 0 = (n : Rat) / 4 := by
  unfold triP
  simp only [show 0 < n by omega, ↓reduceIte]
  have hsum : sumTri n (fun p q => ((if p = 0 then (1 : Rat) else 0) + (if q = 0 then 1 else 0)) * volE n p q) =
      sumToG n (coneR n) := by
    unfold sumTri
    apply sumToG_congr; intro p hp
    rw [sumToG_single (p + 1) 0 _ (Nat.succ_pos p) (fun q _ hne => by
      have hp0 : p ≠ 0 := by omega
      simp [hp0, hne])]
    unfold volE
    by_cases hp0 : p = 0 <;> simp [hp0] <;> grind
  rw [hsum, sumToG_coneR_eq n hn]
  grind

private theorem sumToG_rat_const (m : Nat) (c : Rat) :
    sumToG m (fun _ => c) = (m : Rat) * c := by
  induction m with
  | zero => simp [sumToG]
  | succ m ih => rw [sumToG_succ, ih]; push_cast; grind

theorem triP_volIT_zero (n : Nat) (hn : 1 ≤ n) :
    triP (1 / 2 : Rat) n (volIT n) 0 = 1 / 4 := by
  unfold triP
  simp only [show 0 < n by omega, ↓reduceIte]
  have hsum : sumTri n (fun p q => ((if p = 0 then (1 : Rat) else 0) + (if q = 0 then 1 else 0)) * volIT n p q) =
      (n : Rat) * coneR n 0 := by
    unfold sumTri
    have hinner : sumToG n (fun p => sumToG (p + 1) (fun q =>
        ((if p = 0 then (1 : Rat) else 0) + (if q = 0 then 1 else 0)) * volIT n p q)) =
        sumToG n (fun _ => coneR n 0) := by
      apply sumToG_congr; intro p _
      rw [sumToG_single (p + 1) 0 _ (Nat.succ_pos p) (fun q _ hne => by
        have hp0 : p ≠ 0 := by omega
        simp [hp0, hne])]
      unfold volIT
      by_cases hp0 : p = 0 <;> simp [hp0] <;> grind
    rw [hinner, sumToG_rat_const]
  rw [hsum]
  unfold coneR
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2n0 : ((2 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have h1 := Rat.div_mul_cancel h2n0 (a := ((2 * 0 + 1 : Nat) : Rat))
  push_cast at h1 h2n0 ⊢
  grind

theorem triP_volE_last (n : Nat) (hn : 1 ≤ n) :
    triP (1 / 2 : Rat) n (volE n) (n - 1) = (2 * (n : Rat) - 1) / 4 := by
  unfold triP
  simp only [show n - 1 < n by omega, ↓reduceIte]
  have hsum : sumTri n (fun p q => ((if p = n - 1 then (1 : Rat) else 0) +
      (if q = n - 1 then 1 else 0)) * volE n p q) =
      (n : Rat) * coneR n (n - 1) := by
    unfold sumTri
    rw [sumToG_single n (n - 1) _ (by omega) (fun p hp hne => by
      apply sumToG_zero; intro q hq
      have hqn : q ≠ n - 1 := by omega
      simp [hne, hqn])]
    have hinner : sumToG ((n - 1) + 1) (fun q =>
        ((if n - 1 = n - 1 then (1 : Rat) else 0) + (if q = n - 1 then 1 else 0)) * volE n (n - 1) q) =
        sumToG n (fun _ => coneR n (n - 1)) := by
      rw [show (n - 1) + 1 = n by omega]
      apply sumToG_congr; intro q hq
      unfold volE
      by_cases hqn : q = n - 1
      · subst hqn; simp; grind
      · have hnq : n - 1 ≠ q := fun h => hqn h.symm
        simp [hqn, hnq]
    rw [hinner, sumToG_rat_const]
  rw [hsum]
  unfold coneR
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2n0 : ((2 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have hcast : ((2 * (n - 1) + 1 : Nat) : Rat) = 2 * (n : Rat) - 1 := by
    have : 2 * (n - 1) + 1 + 1 = 2 * n := by omega
    have hnat : ((2 * (n - 1) + 1 + 1 : Nat) : Rat) = ((2 * n : Nat) : Rat) := by exact_mod_cast this
    push_cast at hnat
    grind
  rw [hcast]
  have h1 := Rat.div_mul_cancel h2n0 (a := 2 * (n : Rat) - 1)
  push_cast at h1 h2n0 ⊢
  grind

theorem triP_volIT_last (n : Nat) (hn : 1 ≤ n) :
    triP (1 / 2 : Rat) n (volIT n) (n - 1) = (n : Rat) / 4 := by
  unfold triP
  simp only [show n - 1 < n by omega, ↓reduceIte]
  have hsum : sumTri n (fun p q => ((if p = n - 1 then (1 : Rat) else 0) +
      (if q = n - 1 then 1 else 0)) * volIT n p q) =
      sumToG n (coneR n) := by
    unfold sumTri
    rw [sumToG_single n (n - 1) _ (by omega) (fun p hp hne => by
      apply sumToG_zero; intro q hq
      have hqn : q ≠ n - 1 := by omega
      simp [hne, hqn])]
    rw [show (n - 1) + 1 = n by omega]
    apply sumToG_congr; intro q hq
    unfold volIT
    by_cases hqn : q = n - 1
    · subst hqn; simp; grind
    · have hnq : n - 1 ≠ q := fun h => hqn h.symm
      simp [hqn, hnq]
  rw [hsum, sumToG_coneR_eq n hn]
  grind

/-- **Single-sheet `λ = 0` closure on `L_E` (`∀ n ≥ 1`):**
any state in `ker(L_E) ∩ ker(triP)` vanishes identically on `T_n`. -/
theorem sheetLE_zero_mode_visible (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
    (hker : ∀ p q, inTri n p q → sheetLE n u p q = 0)
    (hblind : ∀ k, k < n → triP (1 / 2 : Rat) n u k = 0) :
    ∀ p q, inTri n p q → u p q = 0 := by
  obtain ⟨c, hc⟩ := sheetLE_ker_eq_span_volE n hn u hker
  have h0 : triP (1 / 2 : Rat) n u 0 = c * triP (1 / 2 : Rat) n (volE n) 0 := by
    rw [triP_congr (1 / 2 : Rat) n u (fun p q => c * volE n p q) hc 0]
    unfold triP
    simp only [show 0 < n by omega, ↓reduceIte]
    have hmul : sumTri n (fun p q => ((if p = 0 then (1 : Rat) else 0) +
        (if q = 0 then 1 else 0)) * (c * volE n p q)) =
        c * sumTri n (fun p q => ((if p = 0 then (1 : Rat) else 0) +
        (if q = 0 then 1 else 0)) * volE n p q) := by
      rw [← sumTri_mul_left]
      apply sumTri_congr; intro p q _; grind
    rw [hmul]; grind
  rw [hblind 0 (by omega), triP_volE_zero n hn] at h0
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc0 : c = 0 := by grind
  intro p q hpq
  rw [hc p q hpq, hc0]; grind

/-- **Single-sheet `λ = 0` closure on `L_I^T` (`∀ n ≥ 1`):**
any state in `ker(L_I^T) ∩ ker(triP)` vanishes identically on `T_n`. -/
theorem sheetLIT_zero_mode_visible (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
    (hker : ∀ p q, inTri n p q → sheetLIT n u p q = 0)
    (hblind : ∀ k, k < n → triP (1 / 2 : Rat) n u k = 0) :
    ∀ p q, inTri n p q → u p q = 0 := by
  obtain ⟨c, hc⟩ := sheetLIT_ker_eq_span_volIT n hn u hker
  have h0 : triP (1 / 2 : Rat) n u 0 = c * triP (1 / 2 : Rat) n (volIT n) 0 := by
    rw [triP_congr (1 / 2 : Rat) n u (fun p q => c * volIT n p q) hc 0]
    unfold triP
    simp only [show 0 < n by omega, ↓reduceIte]
    have hmul : sumTri n (fun p q => ((if p = 0 then (1 : Rat) else 0) +
        (if q = 0 then 1 else 0)) * (c * volIT n p q)) =
        c * sumTri n (fun p q => ((if p = 0 then (1 : Rat) else 0) +
        (if q = 0 then 1 else 0)) * volIT n p q) := by
      rw [← sumTri_mul_left]
      apply sumTri_congr; intro p q _; grind
    rw [hmul]; grind
  rw [hblind 0 (by omega), triP_volIT_zero n hn] at h0
  have hc0 : c = 0 := by grind
  intro p q hpq
  rw [hc p q hpq, hc0]; grind

/-- **Two-sheet `λ = 0` closure on `Cone3D(n)` (`∀ n ≥ 2`):**
any two-sheet state `v` with `L0 true n v = 0` on all valid sites and `finePooled n v = 0`
vanishes identically on all valid sites of `Cone3D(n)` (via `2 × 2` boundary determinant
`(n - 1)^2 / 16 > 0`). -/
theorem cone_L0_ker_cap_finePooled_eq_zero (n : Nat) (hn : 2 ≤ n) (v : Vec)
    (hker : ∀ s i j, validSite n s i j → L0 true n v s i j = 0)
    (hblind : ∀ k, k < n → finePooled n v k = 0) :
    ∀ s i j, validSite n s i j → v s i j = 0 := by
  have hn1 : 1 ≤ n := by omega
  let uE : Nat → Nat → Rat := fun p q => v Side.E p q
  let uI : Nat → Nat → Rat := fun p q => v Side.I q p
  have hkerE : ∀ p q, inTri n p q → sheetLE n uE p q = 0 := by
    intro p q hpq
    rw [← L0_E_eq_sheetLE n hn1 v p q hpq]
    exact hker Side.E p q ⟨hpq.1, hpq.2⟩
  have hkerI : ∀ p q, inTri n p q → sheetLIT n uI p q = 0 := by
    intro p q hpq
    rw [← L0_I_eq_sheetLIT n hn1 v p q hpq]
    exact hker Side.I q p ⟨hpq.1, hpq.2⟩
  obtain ⟨cE, hcE⟩ := sheetLE_ker_eq_span_volE n hn1 uE hkerE
  obtain ⟨cI, hcI⟩ := sheetLIT_ker_eq_span_volIT n hn1 uI hkerI
  have htri_lin : ∀ (k : Nat), k < n →
      finePooled n v k =
        cE * triP (1 / 2 : Rat) n (volE n) k + cI * triP (1 / 2 : Rat) n (volIT n) k := by
    intro k hk
    rw [finePooled_eq_triP n v k,
        triP_congr (1 / 2 : Rat) n _ (fun p q => cE * volE n p q) hcE k,
        triP_congr (1 / 2 : Rat) n _ (fun p q => cI * volIT n p q) hcI k]
    unfold triP
    simp only [hk, ↓reduceIte]
    have mE : sumTri n (fun p q => ((if p = k then (1 : Rat) else 0) +
        (if q = k then 1 else 0)) * (cE * volE n p q)) =
        cE * sumTri n (fun p q => ((if p = k then (1 : Rat) else 0) +
        (if q = k then 1 else 0)) * volE n p q) := by
      rw [← sumTri_mul_left]; apply sumTri_congr; intro p q _; grind
    have mI : sumTri n (fun p q => ((if p = k then (1 : Rat) else 0) +
        (if q = k then 1 else 0)) * (cI * volIT n p q)) =
        cI * sumTri n (fun p q => ((if p = k then (1 : Rat) else 0) +
        (if q = k then 1 else 0)) * volIT n p q) := by
      rw [← sumTri_mul_left]; apply sumTri_congr; intro p q _; grind
    rw [mE, mI]; grind
  have eq0 := htri_lin 0 (by omega)
  rw [hblind 0 (by omega), triP_volE_zero n hn1, triP_volIT_zero n hn1] at eq0
  have eqL := htri_lin (n - 1) (by omega)
  rw [hblind (n - 1) (by omega), triP_volE_last n hn1, triP_volIT_last n hn1] at eqL
  -- Determinant = ((n - 1)^2 / 16) ≠ 0 since n ≥ 2:
  have hdet : ((n : Rat) - 1) * ((n : Rat) - 1) ≠ 0 := by
    have hn_gt : (1 : Rat) < (n : Rat) := by exact_mod_cast (by omega : 1 < n)
    exact rat_mul_ne_zero' (by grind) (by grind)
  have hmul_cE : cE * (((n : Rat) - 1) * ((n : Rat) - 1)) = 0 := by grind
  have hcE0 : cE = 0 := by
    rcases Rat.mul_eq_zero.mp hmul_cE with h | h
    · exact h
    · exact absurd h hdet
  have hcI0 : cI = 0 := by grind
  intro s i j hs
  cases s with
  | E =>
    have hE := hcE i j ⟨hs.1, hs.2⟩
    rw [hcE0] at hE
    simpa [uE] using hE
  | I =>
    have hI := hcI j i ⟨hs.1, hs.2⟩
    rw [hcI0] at hI
    simpa [uI] using hI

end TwoSheetEquivalence


/-! ## 5. Part B — General-`n` `R L = K R + D` Krylov row-space reduction -/

section KrylovRecurrence
variable {α : Type} [Lean.Grind.CommRing α]
variable {V : Type}

/-- Operator iterate `L^j v`. -/
def iterFn (T : V → V) : Nat → V → V
  | 0, v => v
  | j + 1, v => T (iterFn T j v)

/-- Intertwined operator iterate `K^j a` on `Nat → α`. -/
def iterFnK (K : (Nat → α) → (Nat → α)) : Nat → (Nat → α) → (Nat → α)
  | 0, a => a
  | j + 1, a => K (iterFnK K j a)

/-- Commutator / defect operator `D v := R (L v) - K (R v)`. -/
def defectOp (R : V → Nat → α) (L : V → V) (K : (Nat → α) → (Nat → α))
    (v : V) (m : Nat) : α :=
  R (L v) m - K (R v) m

theorem iterFn_zero (T : V → V) (v : V) : iterFn T 0 v = v := rfl

theorem iterFn_succ (T : V → V) (j : Nat) (v : V) :
    iterFn T (j + 1) v = T (iterFn T j v) := rfl

theorem iterFn_succ_apply (T : V → V) (j : Nat) (v : V) :
    iterFn T j (T v) = iterFn T (j + 1) v := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [iterFn, ih]

theorem iterFnK_zero (K : (Nat → α) → (Nat → α)) (a : Nat → α) :
    iterFnK K 0 a = a := rfl

theorem iterFnK_succ (K : (Nat → α) → (Nat → α)) (j : Nat) (a : Nat → α) :
    iterFnK K (j + 1) a = K (iterFnK K j a) := rfl

theorem iterFnK_congr (K : (Nat → α) → (Nat → α)) (n : Nat)
    (hK_congr : ∀ a b : Nat → α, (∀ r, r < n → a r = b r) → ∀ m, m < n → K a m = K b m)
    (j : Nat) (a b : Nat → α) (hab : ∀ r, r < n → a r = b r) :
    ∀ m, m < n → iterFnK K j a m = iterFnK K j b m := by
  induction j with
  | zero => intro m hm; exact hab m hm
  | succ j ih => intro m hm; exact hK_congr _ _ ih m hm

theorem iterFnK_add (K : (Nat → α) → (Nat → α)) (n : Nat)
    (hK_congr : ∀ a b : Nat → α, (∀ r, r < n → a r = b r) → ∀ m, m < n → K a m = K b m)
    (hK_add : ∀ a b : Nat → α, ∀ m, m < n → K (fun r => a r + b r) m = K a m + K b m)
    (j : Nat) (a b : Nat → α) :
    ∀ m, m < n → iterFnK K j (fun r => a r + b r) m = iterFnK K j a m + iterFnK K j b m := by
  induction j with
  | zero => intro m _; rfl
  | succ j ih =>
    intro m hm
    simp only [iterFnK]
    rw [hK_congr _ _ ih m hm, hK_add _ _ m hm]

theorem iterFnK_zero_of_zero (K : (Nat → α) → (Nat → α)) (n : Nat)
    (hK_zero : ∀ a : Nat → α, (∀ r, r < n → a r = 0) → ∀ m, m < n → K a m = 0)
    (j : Nat) (a : Nat → α) (ha : ∀ r, r < n → a r = 0) :
    ∀ m, m < n → iterFnK K j a m = 0 := by
  induction j with
  | zero => intro m hm; exact ha m hm
  | succ j ih => intro m hm; exact hK_zero _ ih m hm

/-- Abstract recurrence `R (L^(j + 1) v) = K (R (L^j v)) + D (L^j v)`. -/
theorem iter_R_L_recur (R : V → Nat → α) (L : V → V) (K : (Nat → α) → (Nat → α))
    (v : V) (j m : Nat) :
    R (iterFn L (j + 1) v) m =
      K (R (iterFn L j v)) m + defectOp R L K (iterFn L j v) m := by
  change R (L (iterFn L j v)) m = K (R (iterFn L j v)) m + (R (L (iterFn L j v)) m - K (R (iterFn L j v)) m)
  grind

/-- Two-step recurrence `R (L^(j + 2) v) = K^2 (R (L^j v)) + K (D (L^j v)) + D (L^(j + 1) v)`. -/
theorem iter_R_L_recur_two (R : V → Nat → α) (L : V → V) (K : (Nat → α) → (Nat → α))
    (n : Nat)
    (hK_congr : ∀ a b : Nat → α, (∀ r, r < n → a r = b r) → ∀ m, m < n → K a m = K b m)
    (hK_add : ∀ a b : Nat → α, ∀ m, m < n → K (fun r => a r + b r) m = K a m + K b m)
    (v : V) (j m : Nat) (hm : m < n) :
    R (iterFn L (j + 2) v) m =
      K (K (R (iterFn L j v))) m +
        K (defectOp R L K (iterFn L j v)) m +
        defectOp R L K (iterFn L (j + 1) v) m := by
  rw [iter_R_L_recur R L K v (j + 1) m]
  have h1 : ∀ r, r < n → R (iterFn L (j + 1) v) r =
      K (R (iterFn L j v)) r + defectOp R L K (iterFn L j v) r := fun r _ =>
    iter_R_L_recur R L K v j r
  rw [hK_congr _ _ h1 m hm, hK_add _ _ m hm]

/-- Blind subspace `W_k := ⋂_{j ≤ k} ker(R L^j)` on observable indices `m < n`. -/
def InBlindFlag (R : V → Nat → α) (L : V → V) (n k : Nat) (v : V) : Prop :=
  ∀ j, j ≤ k → ∀ m, m < n → R (iterFn L j v) m = 0

theorem R_L_eq_D_of_ker_R (R : V → Nat → α) (L : V → V) (K : (Nat → α) → (Nat → α))
    (n : Nat)
    (hK_zero : ∀ a : Nat → α, (∀ r, r < n → a r = 0) → ∀ m, m < n → K a m = 0)
    (v : V) (hv : ∀ m, m < n → R v m = 0) :
    ∀ m, m < n → R (L v) m = defectOp R L K v m := by
  intro m hm
  have h0 : K (R v) m = 0 := hK_zero (R v) hv m hm
  unfold defectOp
  rw [h0]
  grind

/-- Corrected blind-flag theorem (step 1): `u ∈ W_1 → D u = 0` on `m < n`. -/
theorem blind_ker_D_step1 (R : V → Nat → α) (L : V → V) (K : (Nat → α) → (Nat → α))
    (n : Nat)
    (hK_zero : ∀ a : Nat → α, (∀ r, r < n → a r = 0) → ∀ m, m < n → K a m = 0)
    (v : V) (hv : InBlindFlag R L n 1 v) :
    ∀ m, m < n → defectOp R L K v m = 0 := by
  intro m hm
  have h0 : R v m = 0 := hv 0 (by omega) m hm
  have h1 : R (L v) m = 0 := hv 1 (by omega) m hm
  have hK0 : K (R v) m = 0 := hK_zero (R v) (hv 0 (by omega)) m hm
  unfold defectOp
  rw [h1, hK0]
  grind

/-- Corrected blind-flag theorem (all `k`): `u ∈ W_k → ∀ j < k, D (L^j u) = 0` on `m < n`. -/
theorem blind_ker_D (R : V → Nat → α) (L : V → V) (K : (Nat → α) → (Nat → α))
    (n : Nat)
    (hK_zero : ∀ a : Nat → α, (∀ r, r < n → a r = 0) → ∀ m, m < n → K a m = 0)
    (k : Nat) (v : V) (hv : InBlindFlag R L n k v) :
    ∀ j, j < k → ∀ m, m < n → defectOp R L K (iterFn L j v) m = 0 := by
  intro j hj m hm
  have h1 : R (iterFn L (j + 1) v) m = 0 := hv (j + 1) (by omega) m hm
  have hK0 : K (R (iterFn L j v)) m = 0 := hK_zero _ (hv j (by omega)) m hm
  unfold defectOp
  change R (iterFn L (j + 1) v) m - K (R (iterFn L j v)) m = 0
  rw [h1, hK0]
  grind

/-- Shifting `W_k` under `L` drops order by 1. -/
theorem blindFlag_step_L (R : V → Nat → α) (L : V → V) (n k : Nat) (hk : 1 ≤ k)
    (v : V) (hv : InBlindFlag R L n k v) :
    InBlindFlag R L n (k - 1) (L v) := by
  intro j hj m hm
  rw [iterFn_succ_apply]
  exact hv (j + 1) (by omega) m hm

/-- Exact Krylov kernel equivalence for all `k` (`k ≥ 1` in particular):
`⋂_{j ≤ k} ker(R L^j) = ker(R) ∩ ⋂_{j < k} ker(D L^j)`. -/
theorem blindFlag_iff_R_and_D (R : V → Nat → α) (L : V → V) (K : (Nat → α) → (Nat → α))
    (n : Nat)
    (hK_zero : ∀ a : Nat → α, (∀ r, r < n → a r = 0) → ∀ m, m < n → K a m = 0)
    (k : Nat) (v : V) :
    InBlindFlag R L n k v ↔
      (∀ m, m < n → R v m = 0) ∧
        (∀ j, j < k → ∀ m, m < n → defectOp R L K (iterFn L j v) m = 0) := by
  constructor
  · intro hv
    exact ⟨hv 0 (Nat.zero_le k), blind_ker_D R L K n hK_zero k v hv⟩
  · rintro ⟨hR0, hD⟩ j hj
    induction j with
    | zero => exact hR0
    | succ j ih =>
      intro m hm
      have hprev : ∀ r, r < n → R (iterFn L j v) r = 0 := ih (by omega)
      rw [iter_R_L_recur R L K v j m, hK_zero _ hprev m hm, hD j (by omega) m hm]
      grind

end KrylovRecurrence

section KrylovRowSpace
variable {α : Type} [Lean.Grind.CommRing α]
variable {V : Type}

/-- Matrix-vector product `(M a)_m = ∑_{r < n} M_{m, r} a_r`. -/
def matVecG (n : Nat) (M : Nat → Nat → α) (a : Nat → α) (m : Nat) : α :=
  sumToG n (fun r => M m r * a r)

/-- Matrix transpose `(M^T)_{r, m} = M_{m, r}`. -/
def KT (M : Nat → Nat → α) (r m : Nat) : α :=
  M m r

/-- Matrix power iterate `M^p a`. -/
def iterMatG (n : Nat) (M : Nat → Nat → α) : Nat → (Nat → α) → (Nat → α)
  | 0, a => a
  | p + 1, a => matVecG n M (iterMatG n M p a)

/-- Length-`n` inner product `⟨u, w⟩_n = ∑_{r < n} u_r w_r`. -/
def dotG (n : Nat) (u w : Nat → α) : α :=
  sumToG n (fun r => u r * w r)

theorem matVecG_congr (n : Nat) (M : Nat → Nat → α) (a b : Nat → α)
    (hab : ∀ r, r < n → a r = b r) (m : Nat) :
    matVecG n M a m = matVecG n M b m := by
  apply sumToG_congr; intro r hr; rw [hab r hr]

theorem matVecG_add (n : Nat) (M : Nat → Nat → α) (a b : Nat → α) (m : Nat) :
    matVecG n M (fun r => a r + b r) m = matVecG n M a m + matVecG n M b m := by
  unfold matVecG
  rw [← sumToG_add]
  apply sumToG_congr; intro r _; grind

theorem matVecG_sub (n : Nat) (M : Nat → Nat → α) (a b : Nat → α) (m : Nat) :
    matVecG n M (fun r => a r - b r) m = matVecG n M a m - matVecG n M b m := by
  unfold matVecG
  rw [← sumToG_sub]
  apply sumToG_congr; intro r _; grind

theorem matVecG_zero (n : Nat) (M : Nat → Nat → α) (a : Nat → α)
    (ha : ∀ r, r < n → a r = 0) (m : Nat) :
    matVecG n M a m = 0 := by
  apply sumToG_zero; intro r hr; rw [ha r hr]; grind

theorem matVecG_sumToG (n k : Nat) (M : Nat → Nat → α) (F : Nat → Nat → α) (m : Nat) :
    matVecG n M (fun r => sumToG k (fun i => F i r)) m =
      sumToG k (fun i => matVecG n M (F i) m) := by
  induction k with
  | zero =>
    apply matVecG_zero
    intro _ _; rfl
  | succ k ih =>
    simp only [sumToG_succ]
    rw [matVecG_add, ih]

theorem iterMatG_zero (n : Nat) (M : Nat → Nat → α) (a : Nat → α) :
    iterMatG n M 0 a = a := rfl

theorem iterMatG_succ (n : Nat) (M : Nat → Nat → α) (p : Nat) (a : Nat → α) :
    iterMatG n M (p + 1) a = matVecG n M (iterMatG n M p a) := rfl

theorem iterMatG_succ_apply (n : Nat) (M : Nat → Nat → α) (p : Nat) (a : Nat → α) (m : Nat) :
    iterMatG n M p (matVecG n M a) m = iterMatG n M (p + 1) a m := by
  induction p generalizing m with
  | zero => rfl
  | succ p ih =>
    simp only [iterMatG]
    apply matVecG_congr; intro r _; exact ih r

theorem iterMatG_congr (n : Nat) (M : Nat → Nat → α) (p : Nat) (a b : Nat → α)
    (hab : ∀ r, r < n → a r = b r) :
    ∀ m, m < n → iterMatG n M p a m = iterMatG n M p b m := by
  induction p with
  | zero => intro m hm; exact hab m hm
  | succ p ih =>
    intro m _
    simp only [iterMatG]
    exact matVecG_congr n M _ _ ih m

theorem iterMatG_add (n : Nat) (M : Nat → Nat → α) (p : Nat) (a b : Nat → α) (m : Nat) :
    iterMatG n M p (fun r => a r + b r) m = iterMatG n M p a m + iterMatG n M p b m := by
  induction p generalizing m with
  | zero => rfl
  | succ p ih =>
    simp only [iterMatG]
    rw [matVecG_congr n M _ _ (fun r _ => ih r), matVecG_add]

theorem iterMatG_sub (n : Nat) (M : Nat → Nat → α) (p : Nat) (a b : Nat → α) (m : Nat) :
    iterMatG n M p (fun r => a r - b r) m = iterMatG n M p a m - iterMatG n M p b m := by
  induction p generalizing m with
  | zero => rfl
  | succ p ih =>
    simp only [iterMatG]
    rw [matVecG_congr n M _ _ (fun r _ => ih r), matVecG_sub]

theorem iterMatG_zero_of_zero (n : Nat) (M : Nat → Nat → α) (p : Nat) (a : Nat → α)
    (ha : ∀ r, r < n → a r = 0) :
    ∀ m, m < n → iterMatG n M p a m = 0 := by
  induction p with
  | zero => intro m hm; exact ha m hm
  | succ p ih =>
    intro m _
    simp only [iterMatG]
    exact matVecG_zero n M _ ih m

theorem iterMatG_sumToG (n k : Nat) (M : Nat → Nat → α) (p : Nat) (F : Nat → Nat → α) (m : Nat) :
    iterMatG n M p (fun r => sumToG k (fun i => F i r)) m =
      sumToG k (fun i => iterMatG n M p (F i) m) := by
  induction k with
  | zero =>
    change iterMatG n M p (fun _ => 0) m = 0
    induction p generalizing m with
    | zero => rfl
    | succ p _ =>
      simp only [iterMatG]
      apply matVecG_zero n M _
      intro r _
      exact iterMatG_zero_of_zero n M p (fun _ => 0) (fun _ _ => rfl) r (by assumption)
  | succ k ih =>
    simp only [sumToG_succ]
    rw [iterMatG_add, ih]

theorem dotG_congr_left (n : Nat) (u₁ u₂ w : Nat → α)
    (h : ∀ r, r < n → u₁ r = u₂ r) : dotG n u₁ w = dotG n u₂ w := by
  apply sumToG_congr; intro r hr; rw [h r hr]

theorem dotG_congr_right (n : Nat) (u w₁ w₂ : Nat → α)
    (h : ∀ r, r < n → w₁ r = w₂ r) : dotG n u w₁ = dotG n u w₂ := by
  apply sumToG_congr; intro r hr; rw [h r hr]

theorem dotG_add_left (n : Nat) (u₁ u₂ w : Nat → α) :
    dotG n (fun r => u₁ r + u₂ r) w = dotG n u₁ w + dotG n u₂ w := by
  unfold dotG
  rw [← sumToG_add]
  apply sumToG_congr; intro r _; grind

theorem dotG_sub_left (n : Nat) (u₁ u₂ w : Nat → α) :
    dotG n (fun r => u₁ r - u₂ r) w = dotG n u₁ w - dotG n u₂ w := by
  unfold dotG
  rw [← sumToG_sub]
  apply sumToG_congr; intro r _; grind

theorem dotG_sumToG_left (n k : Nat) (F : Nat → Nat → α) (w : Nat → α) :
    dotG n (fun r => sumToG k (fun i => F i r)) w =
      sumToG k (fun i => dotG n (F i) w) := by
  unfold dotG
  rw [show (sumToG n fun r => sumToG k (fun i => F i r) * w r) =
      sumToG n (fun r => sumToG k (fun i => F i r * w r)) from
    sumToG_congr n _ _ (fun r _ => (sumToG_mul_right k (w r) (fun i => F i r)).symm)]
  exact sumToG_comm n k (fun r i => F i r * w r)

theorem dotG_sumToG_right (n k : Nat) (u : Nat → α) (F : Nat → Nat → α) :
    dotG n u (fun r => sumToG k (fun i => F i r)) =
      sumToG k (fun i => dotG n u (F i)) := by
  unfold dotG
  rw [show (sumToG n fun r => u r * sumToG k (fun i => F i r)) =
      sumToG n (fun r => sumToG k (fun i => u r * F i r)) from
    sumToG_congr n _ _ (fun r _ => (sumToG_mul_left k (u r) (fun i => F i r)).symm)]
  exact sumToG_comm n k (fun r i => u r * F i r)

/-- Matrix-vector adjointness `⟨M a, w⟩_n = ⟨a, M^T w⟩_n`. -/
theorem dotG_matVecG_adjoint (n : Nat) (M : Nat → Nat → α) (a w : Nat → α) :
    dotG n (matVecG n M a) w = dotG n a (matVecG n (KT M) w) := by
  unfold dotG matVecG KT
  rw [show (sumToG n fun r => (sumToG n fun s => M r s * a s) * w r) =
      sumToG n (fun r => sumToG n (fun s => M r s * a s * w r)) from
    sumToG_congr n _ _ (fun r _ => (sumToG_mul_right n (w r) (fun s => M r s * a s)).symm)]
  rw [sumToG_comm]
  apply sumToG_congr; intro r _
  rw [← sumToG_mul_left]
  apply sumToG_congr; intro m _
  grind

/-- Iterated matrix-power adjointness `⟨M^p a, w⟩_n = ⟨a, (M^T)^p w⟩_n`. -/
theorem dotG_iterMatG_adjoint (n : Nat) (M : Nat → Nat → α) (p : Nat) (a w : Nat → α) :
    dotG n (iterMatG n M p a) w = dotG n a (iterMatG n (KT M) p w) := by
  induction p generalizing w with
  | zero => rfl
  | succ p ih =>
    simp only [iterMatG_succ]
    rw [dotG_matVecG_adjoint, ih]
    apply dotG_congr_right
    intro r _
    exact iterMatG_succ_apply n (KT M) p w r

private theorem sumToG_tri_swap (k : Nat) (F : Nat → Nat → α) :
    sumToG (k + 1) (fun t => sumToG t (fun j => F t j)) =
      sumToG k (fun j => sumToG (k - j) (fun s => F (j + 1 + s) j)) := by
  induction k with
  | zero =>
    simp only [sumToG]
    grind
  | succ k ih =>
    rw [sumToG_succ (k + 1), ih]
    have hsplit : sumToG (k + 1) (fun j => F (k + 1) j) =
        sumToG k (fun j => F (k + 1) j) + F (k + 1) k := rfl
    rw [hsplit]
    have hadd : sumToG k (fun j => sumToG (k - j) (fun s => F (j + 1 + s) j)) +
          sumToG k (fun j => F (k + 1) j) =
        sumToG k (fun j => sumToG (k + 1 - j) (fun s => F (j + 1 + s) j)) := by
      rw [← sumToG_add]
      apply sumToG_congr; intro j hj
      have hkj : k + 1 - j = (k - j) + 1 := by omega
      have hidx : j + 1 + (k - j) = k + 1 := by omega
      rw [hkj, sumToG_succ, hidx]
    have hlast : sumToG (k + 1 - k) (fun s => F (k + 1 + s) k) = F (k + 1) k := by
      have hk1 : k + 1 - k = 1 := by omega
      rw [hk1, sumToG_succ]
      change 0 + F (k + 1 + 0) k = F (k + 1) k
      grind
    have hfin : sumToG (k + 1) (fun j => sumToG (k + 1 - j) (fun s => F (j + 1 + s) j)) =
        sumToG k (fun j => sumToG (k + 1 - j) (fun s => F (j + 1 + s) j)) +
        sumToG (k + 1 - k) (fun s => F (k + 1 + s) k) := rfl
    rw [hfin, ← hadd, hlast]
    grind

private theorem sumToG_telescope (m : Nat) (g : Nat → α) :
    sumToG m (fun s => g s - g (s + 1)) = g 0 - g m := by
  induction m with
  | zero => simp only [sumToG]; grind
  | succ m ih =>
    rw [sumToG_succ, ih]
    grind

/-- Explicit expansion of `R (L^t v)` in terms of `K^t (R v)` and `D (L^j v)` (`j < t`). -/
theorem iter_R_L_expand_mat (R : V → Nat → α) (L : V → V) (n : Nat) (Kmat : Nat → Nat → α)
    (v : V) (t m : Nat) :
    R (iterFn L t v) m = iterMatG n Kmat t (R v) m +
      sumToG t (fun j => iterMatG n Kmat (t - 1 - j)
        (defectOp R L (matVecG n Kmat) (iterFn L j v)) m) := by
  induction t generalizing m with
  | zero =>
    simp only [iterFn, iterMatG, sumToG]
    grind
  | succ t ih =>
    rw [iter_R_L_recur R L (matVecG n Kmat) v t m]
    have hcongr : matVecG n Kmat (R (iterFn L t v)) m =
        matVecG n Kmat (fun r => iterMatG n Kmat t (R v) r +
          sumToG t (fun j => iterMatG n Kmat (t - 1 - j)
            (defectOp R L (matVecG n Kmat) (iterFn L j v)) r)) m :=
      matVecG_congr n Kmat _ _ (fun r _ => ih r) m
    rw [hcongr, matVecG_add, matVecG_sumToG]
    have hK_step : sumToG t (fun j => matVecG n Kmat (iterMatG n Kmat (t - 1 - j)
          (defectOp R L (matVecG n Kmat) (iterFn L j v))) m) =
        sumToG t (fun j => iterMatG n Kmat ((t + 1) - 1 - j)
          (defectOp R L (matVecG n Kmat) (iterFn L j v)) m) := by
      apply sumToG_congr; intro j hj
      have hidx : (t + 1) - 1 - j = (t - 1 - j) + 1 := by omega
      rw [hidx, iterMatG_succ]
    rw [hK_step]
    have hlast : defectOp R L (matVecG n Kmat) (iterFn L t v) m =
        iterMatG n Kmat ((t + 1) - 1 - t) (defectOp R L (matVecG n Kmat) (iterFn L t v)) m := by
      have hidx : (t + 1) - 1 - t = 0 := by omega
      rw [hidx]; rfl
    have hsum : sumToG (t + 1) (fun j => iterMatG n Kmat ((t + 1) - 1 - j)
          (defectOp R L (matVecG n Kmat) (iterFn L j v)) m) =
        sumToG t (fun j => iterMatG n Kmat ((t + 1) - 1 - j)
          (defectOp R L (matVecG n Kmat) (iterFn L j v)) m) +
        iterMatG n Kmat ((t + 1) - 1 - t) (defectOp R L (matVecG n Kmat) (iterFn L t v)) m := rfl
    rw [hsum, ← hlast]
    change (iterMatG n Kmat (t + 1) (R v) m +
        sumToG t (fun j => iterMatG n Kmat ((t + 1) - 1 - j)
          (defectOp R L (matVecG n Kmat) (iterFn L j v)) m)) +
        defectOp R L (matVecG n Kmat) (iterFn L t v) m = _
    grind

/-- Linear combination of Krylov rows `[R; RL; ...; RL^k]` with weights `w t r` (`t ≤ k`, `r < n`). -/
def evalKrylov (k n : Nat) (R : V → Nat → α) (L : V → V) (w : Nat → Nat → α) (v : V) : α :=
  sumToG (k + 1) (fun t => dotG n (R (iterFn L t v)) (w t))

/-- Linear combination of defect-basis rows `[R; D; DL; ...; DL^(k-1)]` with weights `(w0, u)`. -/
def evalRD (k n : Nat) (R : V → Nat → α) (L : V → V) (Kmat : Nat → Nat → α)
    (w0 : Nat → α) (u : Nat → Nat → α) (v : V) : α :=
  dotG n (R v) w0 +
    sumToG k (fun j => dotG n (defectOp R L (matVecG n Kmat) (iterFn L j v)) (u j))

/-- Triangular change-of-weights `w ↦ w0` mapping `[R; RL; ...; RL^k]` into `[R; D; ...; DL^(k-1)]`. -/
def w0OfKrylov (k n : Nat) (Kmat : Nat → Nat → α) (w : Nat → Nat → α) (r : Nat) : α :=
  sumToG (k + 1) (fun t => iterMatG n (KT Kmat) t (w t) r)

/-- Triangular change-of-weights `w ↦ u` mapping `[R; RL; ...; RL^k]` into `[R; D; ...; DL^(k-1)]`. -/
def uOfKrylov (k n : Nat) (Kmat : Nat → Nat → α) (w : Nat → Nat → α) (j r : Nat) : α :=
  sumToG (k - j) (fun s => iterMatG n (KT Kmat) s (w (j + 1 + s)) r)

/-- Inverse triangular change-of-weights `(w0, u) ↦ w` mapping `[R; D; ...; DL^(k-1)]` into `[R; RL; ...; RL^k]`. -/
def wOfRD (k n : Nat) (Kmat : Nat → Nat → α) (w0 : Nat → α) (u : Nat → Nat → α)
    (t r : Nat) : α :=
  if k = 0 then
    if t = 0 then w0 r else 0
  else
    if t = 0 then w0 r - matVecG n (KT Kmat) (u 0) r
    else if t < k then u (t - 1) r - matVecG n (KT Kmat) (u t) r
    else if t = k then u (k - 1) r
    else 0

/-- Every linear combination of `[R; RL; ...; RL^k]` lies in `span [R; D; DL; ...; DL^(k-1)]`
with explicit weights `(w0OfKrylov, uOfKrylov)`. -/
theorem krylov_span_in_RD (k n : Nat) (R : V → Nat → α) (L : V → V) (Kmat : Nat → Nat → α)
    (w : Nat → Nat → α) (v : V) :
    evalKrylov k n R L w v =
      evalRD k n R L Kmat (w0OfKrylov k n Kmat w) (uOfKrylov k n Kmat w) v := by
  unfold evalKrylov evalRD w0OfKrylov uOfKrylov
  have hexp : sumToG (k + 1) (fun t => dotG n (R (iterFn L t v)) (w t)) =
      sumToG (k + 1) (fun t => dotG n (iterMatG n Kmat t (R v)) (w t)) +
        sumToG (k + 1) (fun t => sumToG t (fun j =>
          dotG n (iterMatG n Kmat (t - 1 - j) (defectOp R L (matVecG n Kmat) (iterFn L j v))) (w t))) := by
    rw [← sumToG_add]
    apply sumToG_congr; intro t _
    have hc := dotG_congr_left n (R (iterFn L t v))
      (fun m => iterMatG n Kmat t (R v) m +
        sumToG t (fun j => iterMatG n Kmat (t - 1 - j)
          (defectOp R L (matVecG n Kmat) (iterFn L j v)) m))
      (w t) (fun m _ => iter_R_L_expand_mat R L n Kmat v t m)
    rw [hc, dotG_add_left, dotG_sumToG_left]
  rw [hexp]
  have h1 : sumToG (k + 1) (fun t => dotG n (iterMatG n Kmat t (R v)) (w t)) =
      dotG n (R v) (fun r => sumToG (k + 1) (fun t => iterMatG n (KT Kmat) t (w t) r)) := by
    rw [dotG_sumToG_right]
    apply sumToG_congr; intro t _
    exact dotG_iterMatG_adjoint n Kmat t (R v) (w t)
  have h2 : sumToG (k + 1) (fun t => sumToG t (fun j =>
        dotG n (iterMatG n Kmat (t - 1 - j) (defectOp R L (matVecG n Kmat) (iterFn L j v))) (w t))) =
      sumToG k (fun j => dotG n (defectOp R L (matVecG n Kmat) (iterFn L j v))
        (fun r => sumToG (k - j) (fun s => iterMatG n (KT Kmat) s (w (j + 1 + s)) r))) := by
    rw [sumToG_tri_swap k (fun t j =>
      dotG n (iterMatG n Kmat (t - 1 - j) (defectOp R L (matVecG n Kmat) (iterFn L j v))) (w t))]
    apply sumToG_congr; intro j hj
    rw [dotG_sumToG_right]
    apply sumToG_congr; intro s _
    have hidx : (j + 1 + s) - 1 - j = s := by omega
    rw [hidx]
    exact dotG_iterMatG_adjoint n Kmat s (defectOp R L (matVecG n Kmat) (iterFn L j v)) (w (j + 1 + s))
  rw [h1, h2]

/-- Every linear combination of `[R; D; DL; ...; DL^(k-1)]` lies in `span [R; RL; ...; RL^k]`
with explicit weights `wOfRD`. -/
theorem RD_span_in_krylov (k n : Nat) (R : V → Nat → α) (L : V → V) (Kmat : Nat → Nat → α)
    (w0 : Nat → α) (u : Nat → Nat → α) (v : V) :
    evalRD k n R L Kmat w0 u v =
      evalKrylov k n R L (wOfRD k n Kmat w0 u) v := by
  unfold evalRD evalKrylov wOfRD
  cases k with
  | zero =>
    simp only [sumToG, ↓reduceIte]
    change dotG n (R v) w0 + 0 = 0 + dotG n (R v) (fun r => if (0 : Nat) = 0 then w0 r else 0)
    have hcongr : dotG n (R v) (fun r => if (0 : Nat) = 0 then w0 r else 0) = dotG n (R v) w0 := by
      apply dotG_congr_right; intro r _; simp
    rw [hcongr]; grind
  | succ k' =>
    have hD : sumToG (k' + 1) (fun j => dotG n (defectOp R L (matVecG n Kmat) (iterFn L j v)) (u j)) =
        sumToG (k' + 1) (fun j => dotG n (R (iterFn L (j + 1) v)) (u j)) -
          sumToG (k' + 1) (fun j => dotG n (R (iterFn L j v)) (matVecG n (KT Kmat) (u j))) := by
      rw [← sumToG_sub]
      apply sumToG_congr; intro j _
      change dotG n (fun m => R (iterFn L (j + 1) v) m - matVecG n Kmat (R (iterFn L j v)) m) (u j) =
        dotG n (R (iterFn L (j + 1) v)) (u j) - dotG n (R (iterFn L j v)) (matVecG n (KT Kmat) (u j))
      rw [dotG_sub_left, dotG_matVecG_adjoint]
    rw [hD]
    have hshift1 : sumToG (k' + 1) (fun j => dotG n (R (iterFn L (j + 1) v)) (u j)) =
        sumToG k' (fun t' => dotG n (R (iterFn L (t' + 1) v)) (u t')) +
        dotG n (R (iterFn L (k' + 1) v)) (u k') := rfl
    have hshift2 : sumToG (k' + 1) (fun j => dotG n (R (iterFn L j v)) (matVecG n (KT Kmat) (u j))) =
        dotG n (R (iterFn L 0 v)) (matVecG n (KT Kmat) (u 0)) +
        sumToG k' (fun t' => dotG n (R (iterFn L (t' + 1) v)) (matVecG n (KT Kmat) (u (t' + 1)))) :=
      sumToG_shift k' _
    have hRHS_shift : sumToG (k' + 1 + 1) (fun t => dotG n (R (iterFn L t v))
          (wOfRD (k' + 1) n Kmat w0 u t)) =
        sumToG (k' + 2) (fun t => dotG n (R (iterFn L t v))
          (fun r => if t = 0 then w0 r - matVecG n (KT Kmat) (u 0) r
           else if t < k' + 1 then u (t - 1) r - matVecG n (KT Kmat) (u t) r
           else if t = k' + 1 then u k' r
           else 0)) := by
      apply sumToG_congr; intro t _
      apply dotG_congr_right; intro r _
      unfold wOfRD
      have hne : k' + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      by_cases ht0 : t = 0 <;> by_cases hlt : t < k' + 1 <;> by_cases heq : t = k' + 1 <;>
        simp [ht0, hlt, heq]
    have hRHS_split : sumToG (k' + 1 + 1) (fun t => dotG n (R (iterFn L t v))
          (wOfRD (k' + 1) n Kmat w0 u t)) =
        (dotG n (R (iterFn L 0 v)) (fun r =>
          if (0 : Nat) = 0 then w0 r - matVecG n (KT Kmat) (u 0) r
          else if (0 : Nat) < k' + 1 then u (0 - 1) r - matVecG n (KT Kmat) (u 0) r
          else if (0 : Nat) = k' + 1 then u k' r else 0) +
        sumToG k' (fun i => dotG n (R (iterFn L (i + 1) v)) (fun r =>
          if i + 1 = 0 then w0 r - matVecG n (KT Kmat) (u 0) r
          else if i + 1 < k' + 1 then u (i + 1 - 1) r - matVecG n (KT Kmat) (u (i + 1)) r
          else if i + 1 = k' + 1 then u k' r else 0))) +
        dotG n (R (iterFn L (k' + 1) v)) (fun r =>
          if k' + 1 = 0 then w0 r - matVecG n (KT Kmat) (u 0) r
          else if k' + 1 < k' + 1 then u (k' + 1 - 1) r - matVecG n (KT Kmat) (u (k' + 1)) r
          else if k' + 1 = k' + 1 then u k' r else 0) := by
      rw [hRHS_shift, show k' + 2 = (k' + 1) + 1 from rfl, sumToG_succ (k' + 1), sumToG_shift k']
    change _ = sumToG (k' + 1 + 1) (fun t => dotG n (R (iterFn L t v))
          (wOfRD (k' + 1) n Kmat w0 u t))
    rw [hRHS_split]
    have hterm0 : dotG n (R (iterFn L 0 v)) (fun r =>
        if (0 : Nat) = 0 then w0 r - matVecG n (KT Kmat) (u 0) r
        else if (0 : Nat) < k' + 1 then u (0 - 1) r - matVecG n (KT Kmat) (u 0) r
        else if (0 : Nat) = k' + 1 then u k' r else 0) =
        dotG n (R v) w0 - dotG n (R v) (matVecG n (KT Kmat) (u 0)) := by
      have hcongr : dotG n (R (iterFn L 0 v)) (fun r =>
          if (0 : Nat) = 0 then w0 r - matVecG n (KT Kmat) (u 0) r
          else if (0 : Nat) < k' + 1 then u (0 - 1) r - matVecG n (KT Kmat) (u 0) r
          else if (0 : Nat) = k' + 1 then u k' r else 0) =
          dotG n (R v) (fun r => w0 r - matVecG n (KT Kmat) (u 0) r) := by
        apply dotG_congr_right; intro r _; simp
      rw [hcongr]
      unfold dotG
      rw [← sumToG_sub]
      apply sumToG_congr; intro r _; grind
    have hmid : sumToG k' (fun i => dotG n (R (iterFn L (i + 1) v)) (fun r =>
        if i + 1 = 0 then w0 r - matVecG n (KT Kmat) (u 0) r
        else if i + 1 < k' + 1 then u (i + 1 - 1) r - matVecG n (KT Kmat) (u (i + 1)) r
        else if i + 1 = k' + 1 then u k' r else 0)) =
        sumToG k' (fun t' => dotG n (R (iterFn L (t' + 1) v)) (u t')) -
          sumToG k' (fun t' => dotG n (R (iterFn L (t' + 1) v)) (matVecG n (KT Kmat) (u (t' + 1)))) := by
      rw [← sumToG_sub]
      apply sumToG_congr; intro i hi
      have hne0 : i + 1 ≠ 0 := by omega
      have hlt : i + 1 < k' + 1 := by omega
      have hcongr : dotG n (R (iterFn L (i + 1) v)) (fun r =>
          if i + 1 = 0 then w0 r - matVecG n (KT Kmat) (u 0) r
          else if i + 1 < k' + 1 then u (i + 1 - 1) r - matVecG n (KT Kmat) (u (i + 1)) r
          else if i + 1 = k' + 1 then u k' r else 0) =
          dotG n (R (iterFn L (i + 1) v)) (fun r => u i r - matVecG n (KT Kmat) (u (i + 1)) r) := by
        apply dotG_congr_right; intro r _; simp [hne0, hlt]
      rw [hcongr]
      unfold dotG
      rw [← sumToG_sub]
      apply sumToG_congr; intro r _; grind
    have hlast : dotG n (R (iterFn L (k' + 1) v)) (fun r =>
        if k' + 1 = 0 then w0 r - matVecG n (KT Kmat) (u 0) r
        else if k' + 1 < k' + 1 then u (k' + 1 - 1) r - matVecG n (KT Kmat) (u (k' + 1)) r
        else if k' + 1 = k' + 1 then u k' r else 0) =
        dotG n (R (iterFn L (k' + 1) v)) (u k') := by
      apply dotG_congr_right; intro r _
      have hne0 : k' + 1 ≠ 0 := by omega
      have hnlt : ¬ (k' + 1 < k' + 1) := by omega
      simp [hne0, hnlt]
    rw [hterm0, hmid, hlast, hshift1, hshift2]
    change dotG n (R v) w0 + ((sumToG k' (fun t' => dotG n (R (iterFn L (t' + 1) v)) (u t')) +
        dotG n (R (iterFn L (k' + 1) v)) (u k')) -
      (dotG n (R v) (matVecG n (KT Kmat) (u 0)) +
        sumToG k' (fun t' => dotG n (R (iterFn L (t' + 1) v)) (matVecG n (KT Kmat) (u (t' + 1)))))) = _
    grind

/-- Exact triangular invertibility on `u`: `uOfKrylov (wOfRD (w0, u)) = u`. -/
theorem krylovToRD_rdToKrylov_u (k n : Nat) (Kmat : Nat → Nat → α)
    (w0 : Nat → α) (u : Nat → Nat → α) :
    ∀ j, j < k → ∀ r, r < n →
      uOfKrylov k n Kmat (wOfRD k n Kmat w0 u) j r = u j r := by
  intro j hj r hr
  unfold uOfKrylov
  have hk_pos : 1 ≤ k := by omega
  have hne0 : k ≠ 0 := by omega
  have hm : k - j = (k - 1 - j) + 1 := by omega
  rw [hm, sumToG_succ]
  have hlast_idx : j + 1 + (k - 1 - j) = k := by omega
  have hlast_w : ∀ s, s < n → wOfRD k n Kmat w0 u k s = u (k - 1) s := by
    intro s _; unfold wOfRD
    have hk_nlt : ¬ (k < k) := by omega
    simp [hne0, hk_nlt]
  have hlast : iterMatG n (KT Kmat) (k - 1 - j) (wOfRD k n Kmat w0 u (j + 1 + (k - 1 - j))) r =
      iterMatG n (KT Kmat) (k - 1 - j) (u (k - 1)) r := by
    rw [hlast_idx]
    exact iterMatG_congr n (KT Kmat) (k - 1 - j) _ _ hlast_w r hr
  have hpref : sumToG (k - 1 - j) (fun s => iterMatG n (KT Kmat) s
        (wOfRD k n Kmat w0 u (j + 1 + s)) r) =
      sumToG (k - 1 - j) (fun s => iterMatG n (KT Kmat) s (u (j + s)) r -
        iterMatG n (KT Kmat) (s + 1) (u (j + s + 1)) r) := by
    apply sumToG_congr; intro s hs
    have hlt_k : j + 1 + s < k := by omega
    have hpos_t : j + 1 + s ≠ 0 := by omega
    have hw : ∀ q, q < n → wOfRD k n Kmat w0 u (j + 1 + s) q =
        u (j + s) q - matVecG n (KT Kmat) (u (j + 1 + s)) q := by
      intro q _; unfold wOfRD
      simp [hne0, hpos_t, hlt_k, show j + 1 + s - 1 = j + s by omega]
    rw [iterMatG_congr n (KT Kmat) s _ _ hw r hr, iterMatG_sub, iterMatG_succ_apply]
    have hidx : j + 1 + s = j + s + 1 := by omega
    rw [hidx]
  rw [show (sumToG (k - 1 - j) fun s =>
        iterMatG n (KT Kmat) s (u (j + s)) r - iterMatG n (KT Kmat) (s + 1) (u (j + s + 1)) r) =
      sumToG (k - 1 - j) (fun s =>
        iterMatG n (KT Kmat) s (u (j + s)) r - iterMatG n (KT Kmat) (s + 1) (u (j + (s + 1))) r) from
    sumToG_congr _ _ _ (fun s _ => by rw [show j + (s + 1) = j + s + 1 by omega])] at hpref
  rw [hpref, sumToG_telescope (k - 1 - j) (fun s => iterMatG n (KT Kmat) s (u (j + s)) r), hlast]
  have hjm : j + (k - 1 - j) = k - 1 := by omega
  rw [hjm]
  change (u (j + 0) r - iterMatG n (KT Kmat) (k - 1 - j) (u (k - 1)) r) +
    iterMatG n (KT Kmat) (k - 1 - j) (u (k - 1)) r = u j r
  have hj0 : j + 0 = j := by omega
  rw [hj0]
  grind

/-- Exact triangular invertibility on `w0`: `w0OfKrylov (wOfRD (w0, u)) = w0`. -/
theorem krylovToRD_rdToKrylov_w0 (k n : Nat) (Kmat : Nat → Nat → α)
    (w0 : Nat → α) (u : Nat → Nat → α) :
    ∀ r, r < n →
      w0OfKrylov k n Kmat (wOfRD k n Kmat w0 u) r = w0 r := by
  intro r hr
  unfold w0OfKrylov
  cases k with
  | zero =>
    rw [sumToG_succ]
    change 0 + wOfRD 0 n Kmat w0 u 0 r = w0 r
    unfold wOfRD
    simp; grind
  | succ k' =>
    rw [sumToG_shift (k' + 1)]
    have h0 : iterMatG n (KT Kmat) 0 (wOfRD (k' + 1) n Kmat w0 u 0) r =
        w0 r - matVecG n (KT Kmat) (u 0) r := by
      change wOfRD (k' + 1) n Kmat w0 u 0 r = _
      unfold wOfRD
      have hne0 : k' + 1 ≠ 0 := by omega
      simp [hne0]
    have htail : sumToG (k' + 1) (fun t => iterMatG n (KT Kmat) (t + 1)
          (wOfRD (k' + 1) n Kmat w0 u (t + 1)) r) =
        matVecG n (KT Kmat) (u 0) r := by
      have hu0 := krylovToRD_rdToKrylov_u (k' + 1) n Kmat w0 u 0 (by omega)
      have hmat : matVecG n (KT Kmat) (u 0) r =
          matVecG n (KT Kmat) (uOfKrylov (k' + 1) n Kmat (wOfRD (k' + 1) n Kmat w0 u) 0) r :=
        matVecG_congr n (KT Kmat) _ _ (fun q hq => (hu0 q hq).symm) r
      rw [hmat]
      unfold uOfKrylov
      have hk0 : k' + 1 - 0 = k' + 1 := by omega
      rw [hk0, matVecG_sumToG]
      apply sumToG_congr; intro s _
      have hs0 : 0 + 1 + s = s + 1 := by omega
      rw [hs0]; rfl
    rw [h0, htail]
    grind

/-- Exact triangular invertibility on `w`: `wOfRD (w0OfKrylov w, uOfKrylov w) = w`. -/
theorem rdToKrylov_krylovToRD (k n : Nat) (Kmat : Nat → Nat → α) (w : Nat → Nat → α) :
    ∀ t, t ≤ k → ∀ r, r < n →
      wOfRD k n Kmat (w0OfKrylov k n Kmat w) (uOfKrylov k n Kmat w) t r = w t r := by
  intro t ht r hr
  unfold wOfRD
  cases k with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [↓reduceIte]
    unfold w0OfKrylov
    rw [sumToG_succ]
    change 0 + w 0 r = w 0 r
    grind
  | succ k' =>
    have hne0 : k' + 1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceIte]
      unfold w0OfKrylov uOfKrylov
      rw [sumToG_shift (k' + 1)]
      have hsub : matVecG n (KT Kmat) (fun q => sumToG (k' + 1 - 0) (fun s =>
            iterMatG n (KT Kmat) s (w (0 + 1 + s)) q)) r =
          sumToG (k' + 1) (fun s => iterMatG n (KT Kmat) (s + 1) (w (s + 1)) r) := by
        have hk0 : k' + 1 - 0 = k' + 1 := by omega
        rw [hk0, matVecG_sumToG]
        apply sumToG_congr; intro s _
        have hs0 : 0 + 1 + s = s + 1 := by omega
        rw [hs0]; rfl
      rw [hsub]
      change (w 0 r + sumToG (k' + 1) (fun i => iterMatG n (KT Kmat) (i + 1) (w (i + 1)) r)) -
        sumToG (k' + 1) (fun s => iterMatG n (KT Kmat) (s + 1) (w (s + 1)) r) = w 0 r
      grind
    · by_cases hlt : t < k' + 1
      · simp only [ht0, hlt, ↓reduceIte]
        unfold uOfKrylov
        have hm1 : k' + 1 - (t - 1) = (k' + 1 - t) + 1 := by omega
        rw [hm1, sumToG_shift (k' + 1 - t)]
        have hsub : matVecG n (KT Kmat) (fun q => sumToG (k' + 1 - t) (fun s =>
              iterMatG n (KT Kmat) s (w (t + 1 + s)) q)) r =
            sumToG (k' + 1 - t) (fun s => iterMatG n (KT Kmat) (s + 1) (w (t + 1 + s)) r) := by
          rw [matVecG_sumToG]
          apply sumToG_congr; intro s _
          rfl
        have htail : sumToG (k' + 1 - t) (fun i => iterMatG n (KT Kmat) (i + 1)
              (w (t - 1 + 1 + (i + 1))) r) =
            sumToG (k' + 1 - t) (fun s => iterMatG n (KT Kmat) (s + 1) (w (t + 1 + s)) r) := by
          apply sumToG_congr; intro s _
          have hidx : t - 1 + 1 + (s + 1) = t + 1 + s := by omega
          rw [hidx]
        have hhead : iterMatG n (KT Kmat) 0 (w (t - 1 + 1 + 0)) r = w t r := by
          have hidx : t - 1 + 1 + 0 = t := by omega
          rw [hidx]; rfl
        rw [hsub, htail, hhead]
        grind
      · have hteq : t = k' + 1 := by omega
        subst hteq
        simp only [hne0, ↓reduceIte, show ¬ (k' + 1 = 0) by omega, show ¬ (k' + 1 < k' + 1) by omega]
        unfold uOfKrylov
        have hm : k' + 1 - (k' + 1 - 1) = 1 := by omega
        rw [hm, sumToG_succ]
        have hidx : k' + 1 - 1 + 1 + 0 = k' + 1 := by omega
        rw [hidx]
        change 0 + w (k' + 1) r = w (k' + 1) r
        grind

/-- Row-space equivalence: a linear functional `Φ : V → α` lies in `rowSpace [R; RL; ...; RL^k]`
iff it lies in `rowSpace [R; D; DL; ...; DL^(k-1)]`. -/
theorem krylov_rowSpace_equiv (k n : Nat) (R : V → Nat → α) (L : V → V)
    (Kmat : Nat → Nat → α) (Φ : V → α) :
    (∃ w : Nat → Nat → α, ∀ v : V, Φ v = evalKrylov k n R L w v) ↔
      (∃ (w0 : Nat → α) (u : Nat → Nat → α), ∀ v : V, Φ v = evalRD k n R L Kmat w0 u v) := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w0OfKrylov k n Kmat w, uOfKrylov k n Kmat w, fun v => ?_⟩
    rw [hw v, krylov_span_in_RD]
  · rintro ⟨w0, u, hwu⟩
    refine ⟨wOfRD k n Kmat w0 u, fun v => ?_⟩
    rw [hwu v, RD_span_in_krylov]

/-- Linear-independence equivalence: nontrivial annihilating weight tuple exists for
`[R; RL; ...; RL^k]` iff one exists for `[R; D; DL; ...; DL^(k-1)]` (all `k`, `k ≥ 1` in particular). -/
theorem krylov_linear_indep_equiv (k n : Nat) (R : V → Nat → α) (L : V → V)
    (Kmat : Nat → Nat → α) :
    (∃ w : Nat → Nat → α, (∃ t r, t ≤ k ∧ r < n ∧ w t r ≠ 0) ∧
        ∀ v : V, evalKrylov k n R L w v = 0) ↔
      (∃ (w0 : Nat → α) (u : Nat → Nat → α),
        ((∃ r, r < n ∧ w0 r ≠ 0) ∨ (∃ j r, j < k ∧ r < n ∧ u j r ≠ 0)) ∧
        ∀ v : V, evalRD k n R L Kmat w0 u v = 0) := by
  constructor
  · rintro ⟨w, ⟨t0, r0, ht0, hr0, hne⟩, hzero⟩
    refine ⟨w0OfKrylov k n Kmat w, uOfKrylov k n Kmat w, ?_, fun v => ?_⟩
    · refine Classical.byContradiction fun hall => hne ?_
      have hw0 : ∀ r, r < n → w0OfKrylov k n Kmat w r = 0 := fun r hr =>
        Classical.byContradiction fun h => hall (Or.inl ⟨r, hr, h⟩)
      have hu : ∀ j, j < k → ∀ r, r < n → uOfKrylov k n Kmat w j r = 0 := fun j hj r hr =>
        Classical.byContradiction fun h => hall (Or.inr ⟨j, r, hj, hr, h⟩)
      have hback := rdToKrylov_krylovToRD k n Kmat w t0 ht0 r0 hr0
      rw [← hback]
      unfold wOfRD
      cases k with
      | zero =>
        have ht0z : t0 = 0 := by omega
        subst ht0z; simp [hw0 r0 hr0]
      | succ k' =>
        have hne0 : k' + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        by_cases htz : t0 = 0
        · subst htz
          have hmz : matVecG n (KT Kmat) (uOfKrylov (k' + 1) n Kmat w 0) r0 = 0 :=
            matVecG_zero n (KT Kmat) _ (hu 0 (by omega)) r0
          simp [hw0 r0 hr0, hmz]; grind
        · by_cases hlt : t0 < k' + 1
          · have hmz : matVecG n (KT Kmat) (uOfKrylov (k' + 1) n Kmat w t0) r0 = 0 :=
              matVecG_zero n (KT Kmat) _ (hu t0 hlt) r0
            simp [htz, hlt, hu (t0 - 1) (by omega) r0 hr0, hmz]; grind
          · have hteq : t0 = k' + 1 := by omega
            subst hteq
            have hk_nlt : ¬ (k' + 1 < k' + 1) := by omega
            simp only [hk_nlt, ↓reduceIte]
            exact hu (k' + 1 - 1) (by omega) r0 hr0
    · rw [← krylov_span_in_RD]; exact hzero v
  · rintro ⟨w0, u, hne, hzero⟩
    refine ⟨wOfRD k n Kmat w0 u, ?_, fun v => ?_⟩
    · refine Classical.byContradiction fun hall => ?_
      have hw : ∀ t, t ≤ k → ∀ r, r < n → wOfRD k n Kmat w0 u t r = 0 := fun t ht r hr =>
        Classical.byContradiction fun h => hall ⟨t, r, ht, hr, h⟩
      have hw0_zero : ∀ r, r < n → w0 r = 0 := by
        intro r hr
        rw [← krylovToRD_rdToKrylov_w0 k n Kmat w0 u r hr]
        unfold w0OfKrylov
        apply sumToG_zero; intro t ht
        exact iterMatG_zero_of_zero n (KT Kmat) t _ (hw t (by omega)) r hr
      have hu_zero : ∀ j, j < k → ∀ r, r < n → u j r = 0 := by
        intro j hj r hr
        rw [← krylovToRD_rdToKrylov_u k n Kmat w0 u j hj r hr]
        unfold uOfKrylov
        apply sumToG_zero; intro s hs
        exact iterMatG_zero_of_zero n (KT Kmat) s _ (hw (j + 1 + s) (by omega)) r hr
      rcases hne with ⟨r, hr, hrne⟩ | ⟨j, r, hj, hr, hjrne⟩
      · exact hrne (hw0_zero r hr)
      · exact hjrne (hu_zero j hj r hr)
    · rw [← RD_span_in_krylov]; exact hzero v

end KrylovRowSpace

/-! ## 6. Direct instantiation to `Cone3D(n)` (`n ≥ 1`, all `k ≥ 1`) -/

section Cone3DKrylov

/-- Column-matrix representation of `K1D false n` (`(coneKmat n)_{m, r} = colK1D false n r m`). -/
def coneKmat (n m r : Nat) : Rat :=
  colK1D false n r m

theorem matVecG_coneKmat_eq_K1D (n : Nat) (a : Nat → Rat) (m : Nat) (hm : m < n) :
    matVecG n (coneKmat n) a m = K1D false n a m := by
  rw [K1D_eq_sum_col false n a m hm]
  unfold matVecG coneKmat
  rw [sumToG_eq_sumTo]
  apply sumTo_congr; intro r _
  grind

theorem defectOp_cone_eq_coneD (n : Nat) (v : Vec) (m : Nat) (hm : m < n) :
    defectOp (finePooled n) (L0 true n) (matVecG n (coneKmat n)) v m = coneD n v m := by
  unfold defectOp
  rw [matVecG_coneKmat_eq_K1D n (finePooled n v) m hm, finePooled_L0_cone_decomp n v m]
  grind

theorem iterFn_L0_eq_iterOp (n j : Nat) (v : Vec) :
    iterFn (L0 true n) j v = iterOp (L0 true n) j v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change L0 true n (iterFn (L0 true n) j v) = L0 true n (iterOp (L0 true n) j v)
    rw [ih]

/-- `Cone3D(n)` recurrence `R(L^(j+1) v) = K1D(R(L^j v)) + D(L^j v)` (all `n`, `j`, `m`). -/
theorem cone_iter_R_L_recur (n j : Nat) (v : Vec) (m : Nat) :
    finePooled n (iterOp (L0 true n) (j + 1) v) m =
      K1D false n (finePooled n (iterOp (L0 true n) j v)) m +
        coneD n (iterOp (L0 true n) j v) m := by
  change finePooled n (L0 true n (iterOp (L0 true n) j v)) m = _
  exact finePooled_L0_cone_decomp n (iterOp (L0 true n) j v) m

/-- Two-step `Cone3D(n)` recurrence (`m < n`). -/
theorem cone_iter_R_L_recur_two (n j : Nat) (v : Vec) (m : Nat) (hm : m < n) :
    finePooled n (iterOp (L0 true n) (j + 2) v) m =
      K1D false n (K1D false n (finePooled n (iterOp (L0 true n) j v))) m +
        K1D false n (coneD n (iterOp (L0 true n) j v)) m +
        coneD n (iterOp (L0 true n) (j + 1) v) m := by
  rw [cone_iter_R_L_recur n (j + 1) v m, K1D_eq_sum_col false n _ m hm,
      K1D_eq_sum_col false n (K1D false n _) m hm, K1D_eq_sum_col false n (coneD n _) m hm]
  rw [← sumToG_eq_sumTo, ← sumToG_eq_sumTo, ← sumToG_eq_sumTo, ← sumToG_add]
  congr 1
  apply sumToG_congr; intro r _
  rw [cone_iter_R_L_recur n j v r]
  grind

/-- Observable blind subspace `W_k` for `Cone3D(n)`. -/
def ConeBlindFlag (n k : Nat) (v : Vec) : Prop :=
  ∀ j, j ≤ k → ∀ m, m < n → finePooled n (iterOp (L0 true n) j v) m = 0

private theorem cone_hK_zero (n : Nat) :
    ∀ a : Nat → Rat, (∀ r, r < n → a r = 0) → ∀ m, m < n → K1D false n a m = 0 :=
  fun a ha m _ => K1D_zero_of_zero false n a ha m

theorem cone_blind_ker_D_step1 (n : Nat) (v : Vec) (hv : ConeBlindFlag n 1 v) :
    ∀ m, m < n → coneD n v m = 0 := by
  have hv' : InBlindFlag (finePooled n) (L0 true n) n 1 v := by
    intro j hj m hm; rw [iterFn_L0_eq_iterOp]; exact hv j hj m hm
  have h1 := blind_ker_D_step1 (finePooled n) (L0 true n) (matVecG n (coneKmat n)) n
    (fun a ha m hm => by rw [matVecG_coneKmat_eq_K1D n a m hm]; exact K1D_zero_of_zero false n a ha m)
    v hv'
  intro m hm
  rw [← defectOp_cone_eq_coneD n v m hm]
  exact h1 m hm

theorem cone_blind_ker_D (n k : Nat) (v : Vec) (hv : ConeBlindFlag n k v) :
    ∀ j, j < k → ∀ m, m < n → coneD n (iterOp (L0 true n) j v) m = 0 := by
  have hv' : InBlindFlag (finePooled n) (L0 true n) n k v := by
    intro j hj m hm; rw [iterFn_L0_eq_iterOp]; exact hv j hj m hm
  have h1 := blind_ker_D (finePooled n) (L0 true n) (matVecG n (coneKmat n)) n
    (fun a ha m hm => by rw [matVecG_coneKmat_eq_K1D n a m hm]; exact K1D_zero_of_zero false n a ha m)
    k v hv'
  intro j hj m hm
  rw [← defectOp_cone_eq_coneD n (iterOp (L0 true n) j v) m hm, ← iterFn_L0_eq_iterOp n j v]
  exact h1 j hj m hm

/-- Exact Krylov kernel equivalence for `Cone3D(n)` (all `n`, all `k ≥ 1`). -/
theorem cone_blindFlag_iff_R_and_D (n k : Nat) (v : Vec) :
    ConeBlindFlag n k v ↔
      (∀ m, m < n → finePooled n v m = 0) ∧
        (∀ j, j < k → ∀ m, m < n → coneD n (iterOp (L0 true n) j v) m = 0) := by
  have heq : ConeBlindFlag n k v ↔ InBlindFlag (finePooled n) (L0 true n) n k v := by
    constructor <;> intro h j hj m hm
    · rw [iterFn_L0_eq_iterOp]; exact h j hj m hm
    · rw [← iterFn_L0_eq_iterOp]; exact h j hj m hm
  rw [heq, blindFlag_iff_R_and_D (finePooled n) (L0 true n) (matVecG n (coneKmat n)) n
    (fun a ha m hm => by rw [matVecG_coneKmat_eq_K1D n a m hm]; exact K1D_zero_of_zero false n a ha m)
    k v]
  constructor
  · rintro ⟨hR0, hD⟩
    refine ⟨hR0, fun j hj m hm => ?_⟩
    rw [← defectOp_cone_eq_coneD n (iterOp (L0 true n) j v) m hm, ← iterFn_L0_eq_iterOp n j v]
    exact hD j hj m hm
  · rintro ⟨hR0, hD⟩
    refine ⟨hR0, fun j hj m hm => ?_⟩
    rw [iterFn_L0_eq_iterOp n j v, defectOp_cone_eq_coneD n (iterOp (L0 true n) j v) m hm]
    exact hD j hj m hm

/-- Krylov row-combination functional on `Cone3D(n)` (`[R; RL; ...; RL^k]`). -/
def evalConeKrylov (k n : Nat) (w : Nat → Nat → Rat) (v : Vec) : Rat :=
  sumToG (k + 1) (fun t => dotG n (finePooled n (iterOp (L0 true n) t v)) (w t))

/-- Defect-basis row-combination functional on `Cone3D(n)` (`[R; D; DL; ...; DL^(k-1)]`). -/
def evalConeRD (k n : Nat) (w0 : Nat → Rat) (u : Nat → Nat → Rat) (v : Vec) : Rat :=
  dotG n (finePooled n v) w0 +
    sumToG k (fun j => dotG n (coneD n (iterOp (L0 true n) j v)) (u j))

theorem evalConeKrylov_eq (k n : Nat) (w : Nat → Nat → Rat) (v : Vec) :
    evalConeKrylov k n w v = evalKrylov k n (finePooled n) (L0 true n) w v := by
  unfold evalConeKrylov evalKrylov
  apply sumToG_congr; intro t _
  rw [iterFn_L0_eq_iterOp]

theorem evalConeRD_eq (k n : Nat) (w0 : Nat → Rat) (u : Nat → Nat → Rat) (v : Vec) :
    evalConeRD k n w0 u v = evalRD k n (finePooled n) (L0 true n) (coneKmat n) w0 u v := by
  unfold evalConeRD evalRD
  congr 1
  apply sumToG_congr; intro j _
  apply dotG_congr_left
  intro m hm
  rw [iterFn_L0_eq_iterOp, defectOp_cone_eq_coneD n _ m hm]

theorem cone_krylov_span_in_RD (k n : Nat) (w : Nat → Nat → Rat) (v : Vec) :
    evalConeKrylov k n w v =
      evalConeRD k n (w0OfKrylov k n (coneKmat n) w) (uOfKrylov k n (coneKmat n) w) v := by
  rw [evalConeKrylov_eq, evalConeRD_eq]
  exact krylov_span_in_RD k n (finePooled n) (L0 true n) (coneKmat n) w v

theorem cone_RD_span_in_krylov (k n : Nat) (w0 : Nat → Rat) (u : Nat → Nat → Rat) (v : Vec) :
    evalConeRD k n w0 u v =
      evalConeKrylov k n (wOfRD k n (coneKmat n) w0 u) v := by
  rw [evalConeRD_eq, evalConeKrylov_eq]
  exact RD_span_in_krylov k n (finePooled n) (L0 true n) (coneKmat n) w0 u v

/-- Exact row-space equivalence on `Cone3D(n)` (`∀ n`, `∀ k`, in particular `n ≥ 1`, `k ≥ 1`). -/
theorem cone_krylov_rowSpace_equiv (k n : Nat) (Φ : Vec → Rat) :
    (∃ w : Nat → Nat → Rat, ∀ v : Vec, Φ v = evalConeKrylov k n w v) ↔
      (∃ (w0 : Nat → Rat) (u : Nat → Nat → Rat), ∀ v : Vec, Φ v = evalConeRD k n w0 u v) := by
  have hk : ∀ w v, evalConeKrylov k n w v = evalKrylov k n (finePooled n) (L0 true n) w v :=
    evalConeKrylov_eq k n
  have hr : ∀ w0 u v, evalConeRD k n w0 u v =
      evalRD k n (finePooled n) (L0 true n) (coneKmat n) w0 u v := evalConeRD_eq k n
  have h1 : (∃ w : Nat → Nat → Rat, ∀ v : Vec, Φ v = evalConeKrylov k n w v) ↔
      (∃ w : Nat → Nat → Rat, ∀ v : Vec, Φ v = evalKrylov k n (finePooled n) (L0 true n) w v) := by
    constructor <;> rintro ⟨w, hw⟩ <;> refine ⟨w, fun v => ?_⟩
    · rw [hw v, hk w v]
    · rw [hw v, ← hk w v]
  have h2 : (∃ (w0 : Nat → Rat) (u : Nat → Nat → Rat), ∀ v : Vec, Φ v = evalConeRD k n w0 u v) ↔
      (∃ (w0 : Nat → Rat) (u : Nat → Nat → Rat),
        ∀ v : Vec, Φ v = evalRD k n (finePooled n) (L0 true n) (coneKmat n) w0 u v) := by
    constructor <;> rintro ⟨w0, u, hwu⟩ <;> refine ⟨w0, u, fun v => ?_⟩
    · rw [hwu v, hr w0 u v]
    · rw [hwu v, ← hr w0 u v]
  rw [h1, h2]
  exact krylov_rowSpace_equiv k n (finePooled n) (L0 true n) (coneKmat n) Φ

/-- Exact linear-independence equivalence on `Cone3D(n)` (`∀ n`, `∀ k`). -/
theorem cone_krylov_linear_indep_equiv (k n : Nat) :
    (∃ w : Nat → Nat → Rat, (∃ t r, t ≤ k ∧ r < n ∧ w t r ≠ 0) ∧
        ∀ v : Vec, evalConeKrylov k n w v = 0) ↔
      (∃ (w0 : Nat → Rat) (u : Nat → Nat → Rat),
        ((∃ r, r < n ∧ w0 r ≠ 0) ∨ (∃ j r, j < k ∧ r < n ∧ u j r ≠ 0)) ∧
        ∀ v : Vec, evalConeRD k n w0 u v = 0) := by
  have hk : ∀ w v, evalConeKrylov k n w v = evalKrylov k n (finePooled n) (L0 true n) w v :=
    evalConeKrylov_eq k n
  have hr : ∀ w0 u v, evalConeRD k n w0 u v =
      evalRD k n (finePooled n) (L0 true n) (coneKmat n) w0 u v := evalConeRD_eq k n
  have h1 : (∃ w : Nat → Nat → Rat, (∃ t r, t ≤ k ∧ r < n ∧ w t r ≠ 0) ∧
        ∀ v : Vec, evalConeKrylov k n w v = 0) ↔
      (∃ w : Nat → Nat → Rat, (∃ t r, t ≤ k ∧ r < n ∧ w t r ≠ 0) ∧
        ∀ v : Vec, evalKrylov k n (finePooled n) (L0 true n) w v = 0) := by
    constructor <;> rintro ⟨w, hne, hw⟩ <;> refine ⟨w, hne, fun v => ?_⟩
    · rw [← hk w v, hw v]
    · rw [hk w v, hw v]
  have h2 : (∃ (w0 : Nat → Rat) (u : Nat → Nat → Rat),
        ((∃ r, r < n ∧ w0 r ≠ 0) ∨ (∃ j r, j < k ∧ r < n ∧ u j r ≠ 0)) ∧
        ∀ v : Vec, evalConeRD k n w0 u v = 0) ↔
      (∃ (w0 : Nat → Rat) (u : Nat → Nat → Rat),
        ((∃ r, r < n ∧ w0 r ≠ 0) ∨ (∃ j r, j < k ∧ r < n ∧ u j r ≠ 0)) ∧
        ∀ v : Vec, evalRD k n (finePooled n) (L0 true n) (coneKmat n) w0 u v = 0) := by
    constructor <;> rintro ⟨w0, u, hne, hwu⟩ <;> refine ⟨w0, u, hne, fun v => ?_⟩
    · rw [← hr w0 u v, hwu v]
    · rw [hr w0 u v, hwu v]
  rw [h1, h2]
  exact krylov_linear_indep_equiv k n (finePooled n) (L0 true n) (coneKmat n)

end Cone3DKrylov

end Obelisk.Readings.ConeReductions


