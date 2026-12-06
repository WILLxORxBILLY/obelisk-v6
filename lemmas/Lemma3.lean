/-!
# Lemma 3 — the first non-invertible symmetry (Ising)

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma3.lean`.

Lines `1, η, N` with the Ising fusion rules (Zhang–Sierra–Molina-Vilaplana, JHEP06(2026)083,
eq. 4.13; the category TY(ℤ₂)):  `η ⊗ η = 1`, `η ⊗ N = N`, `N ⊗ N = 1 ⊕ η`.
(Elsewhere written `1, ψ, σ`.)

Proved here, by counting only (CORE):
1. The rules form a commutative, associative fusion ring with unit `1` (`fus_comm`, `fus_assoc`,
   `fus_unit`).
2. `η` is invertible (`η ⊗ η = 1`), but **`N` has no inverse**: `N ⊗ y` is never `1`
   (`N_no_inverse`). `N ⊗ N` has exactly **two** outcomes, `1` and `η` (`N_N_two`).
3. **`N` has no whole-number size**: no assignment `d` of natural numbers with `d 1 = 1` respects
   the rules (`no_nat_size`), because the rules force `d(N)² = d(1) + d(η) = 2`. The squared sizes
   `1, 1, 2` add to `4` (`total_four`), the paper's `dim(Ising) = 4`.
4. Link to Lemma 2. On the ℤ/2 bulk `ℤ/2 ⊕ ℤ/2` with `q(a,b) = ab/2`, exactly two relabellings of
   the bulk preserve `q`: doing nothing, and the exchange `(a,b) ↦ (b,a)` (`bulk_symmetries`).
   The exchange swaps the two ways the fields can meet (`exchange_swaps_boundaries`) and fixes
   neither (`exchange_fixes_none`).

From the source, not proved here: Kramers–Wannier duality, whose line is `N`, "amounts to
switching the physical boundary condition from Dirichlet to Neumann" (paper §3.1, lines 438–439
of `.arkenos/research/zhang-sierra-molina/paper.txt` in obelisk-v5); and the Ising symmetry has
only one gapped phase (one Lagrangian algebra, paper eq. 4.14), against two for plain ℤ/2
(Lemma 2).

From memory, not checked: that `N` is exactly the boundary end of the bulk exchange in (4)
(TY(ℤ₂) as the ℤ₂-extension of ℤ₂ by the e–m duality of the toric code).
-/
namespace Obelisk.Lemma3

inductive L | one | eta | N
  deriving DecidableEq, Repr

open L

/-- Sum over the three lines. -/
def sumL (f : L → Nat) : Nat := f one + f eta + f N

/-- `fus x y z` = how many times `z` appears in `x ⊗ y`. -/
def fus : L → L → L → Nat
  | one, y, z => if y = z then 1 else 0
  | x, one, z => if x = z then 1 else 0
  | eta, eta, z => if z = one then 1 else 0
  | eta, N, z => if z = N then 1 else 0
  | N, eta, z => if z = N then 1 else 0
  | N, N, z => if z = N then 0 else 1

theorem fus_unit (y z : L) : fus one y z = if y = z then 1 else 0 := by
  cases y <;> cases z <;> rfl

theorem fus_comm (x y z : L) : fus x y z = fus y x z := by
  cases x <;> cases y <;> cases z <;> rfl

theorem fus_assoc (x y z w : L) :
    sumL (fun u => fus x y u * fus u z w) = sumL (fun u => fus y z u * fus x u w) := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

/-- Is `x ⊗ y` exactly the unit line? -/
def isUnit (v : L → Nat) : Bool := v one == 1 && v eta == 0 && v N == 0

theorem eta_inverse : isUnit (fus eta eta) = true := rfl

/-- **`N` has no inverse.** -/
theorem N_no_inverse (y : L) : isUnit (fus N y) = false := by
  cases y <;> rfl

/-- **`N ⊗ N = 1 ⊕ η`: two outcomes.** -/
theorem N_N_two : fus N N one = 1 ∧ fus N N eta = 1 ∧ fus N N N = 0 ∧ sumL (fus N N) = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sq_eq_one (n : Nat) (h : n * n = 1) : n = 1 := by
  rcases n with _ | _ | n
  · simp at h
  · rfl
  · have : 4 ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (show 2 ≤ n + 2 by omega) (show 2 ≤ n + 2 by omega)
    have h' : (n + 2) * (n + 2) = 1 := h
    omega

theorem sq_ne_two (n : Nat) : n * n ≠ 2 := by
  rcases n with _ | _ | n
  · decide
  · decide
  · intro h
    have : 4 ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (show 2 ≤ n + 2 by omega) (show 2 ≤ n + 2 by omega)
    have h' : (n + 2) * (n + 2) = 2 := h
    omega

/-- **No whole-number size for `N`:** the rules force `d(N)² = 2`. -/
theorem no_nat_size :
    ¬ ∃ d : L → Nat, d one = 1 ∧
      ∀ x y, d x * d y = sumL (fun z => fus x y z * d z) := by
  rintro ⟨d, h1, h⟩
  have he : d eta * d eta = 1 := by
    have := h eta eta; simp [sumL, fus, h1] at this; omega
  have hN : d N * d N = 1 + d eta := by
    have := h N N; simp [sumL, fus, h1] at this; omega
  rw [sq_eq_one _ he] at hN
  exact sq_ne_two _ hN

/-- Squared sizes forced by the rules: `d(1)² = d(η)² = 1`, `d(N)² = d(1) + d(η) = 2`. -/
def dsq : L → Nat
  | one => 1
  | eta => 1
  | N => 2

theorem dsq_rules : dsq eta * dsq eta = dsq one ∧ dsq N = dsq one + dsq eta := ⟨rfl, rfl⟩

theorem total_four : sumL dsq = 4 := rfl

/-! ## Link to Lemma 2: the bulk exchange swaps the two boundaries -/

def allPairs : List (Nat × Nat) := [(0, 0), (0, 1), (1, 0), (1, 1)]

def q (x : Nat × Nat) : Nat := x.1 * x.2 % 2

/-- The linear map sending `(1,0) ↦ u`, `(0,1) ↦ v`. -/
def lin (u v : Nat × Nat) (x : Nat × Nat) : Nat × Nat :=
  ((x.1 * u.1 + x.2 * v.1) % 2, (x.1 * u.2 + x.2 * v.2) % 2)

def isSymmetry (u v : Nat × Nat) : Bool :=
  -- bijective: the four images are distinct
  ((allPairs.map (lin u v)).eraseDups.length == 4) &&
  -- preserves q
  allPairs.all (fun x => q (lin u v x) == q x)

/-- **Exactly two relabellings of the ℤ/2 bulk preserve `q`:** identity and the exchange. -/
theorem bulk_symmetries :
    (allPairs.flatMap (fun u => allPairs.map (fun v => (u, v)))).filter
        (fun p => isSymmetry p.1 p.2) =
      [((0, 1), (1, 0)), ((1, 0), (0, 1))] := by
  decide

/-- The two ways the fields meet (Lemma 2, `list_Z2`). -/
def bdryA : List (Nat × Nat) := [(0, 0), (0, 1)]
def bdryB : List (Nat × Nat) := [(0, 0), (1, 0)]

def exch (x : Nat × Nat) : Nat × Nat := (x.2, x.1)

theorem exch_is_lin : allPairs.all (fun x => exch x == lin (0, 1) (1, 0) x) = true := by decide

theorem exchange_swaps_boundaries : bdryA.map exch = bdryB ∧ bdryB.map exch = bdryA := by
  decide

theorem exchange_fixes_none : bdryA.map exch ≠ bdryA ∧ bdryB.map exch ≠ bdryB := by
  decide

end Obelisk.Lemma3

#print axioms Obelisk.Lemma3.fus_comm
#print axioms Obelisk.Lemma3.fus_assoc
#print axioms Obelisk.Lemma3.N_no_inverse
#print axioms Obelisk.Lemma3.N_N_two
#print axioms Obelisk.Lemma3.no_nat_size
#print axioms Obelisk.Lemma3.total_four
#print axioms Obelisk.Lemma3.bulk_symmetries
#print axioms Obelisk.Lemma3.exchange_swaps_boundaries
#print axioms Obelisk.Lemma3.exchange_fixes_none
