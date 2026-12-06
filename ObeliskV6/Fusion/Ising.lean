/-!
# Fusion — the Ising fusion ring: `N ⊗ y ≠ 1` for every basis element `y` (Lemma 3, parts 1–3)

Lean core only. This module was parts 1–3 and the grading of `lemmas/Lemma3.lean`. Definitions
and proofs are unchanged. Part 4 is in `ObeliskV6/Forms/Orthogonal.lean`; part 5 is in
`ObeliskV6/Bridges/IsingExchange.lean`.

Basis elements `1, η, N` ("topological lines" in the source) with the Ising fusion rules
(Zhang–Sierra–Molina-Vilaplana, JHEP06(2026)083, eq. 4.13, JHEP numbering; the arXiv HTML numbers
equations differently; the category TY(ℤ₂)):  `η ⊗ η = 1`, `η ⊗ N = N`, `N ⊗ N = 1 ⊕ η`.
(Elsewhere written `1, ψ, σ`.)

Proved here, by counting only:
1. The rules are the structure constants of a **fusion ring** in the sense of EGNO Def. 3.1.7 (a
   unital based ring of finite rank): non-negative integer structure constants, unit `1`
   (`fus_unit`), commutative (`fus_comm`), associative (`fus_assoc`), and based with every label
   self-dual, `τ(x·y) = δ_{x,y}` (EGNO (3.2); `based_selfdual`).
2. `η` is invertible (`η ⊗ η = 1`, `eta_inverse`), but **no basis element `y` has `N ⊗ y = 1`**
   (`N_no_inverse`). `N ⊗ N` has exactly **two** outcomes, `1` and `η` (`N_N_two`).
3. **No ℕ-valued character**: no map `d : {1, η, N} → ℕ` with `d(1) = 1` and
   `d(x)·d(y) = Σ_z N_{xy}^z d(z)` exists (`no_nat_size`), because the rules force
   `d(N)² = d(1) + d(η) = 2`. The table `dsq = 1, 1, 2` is tied to the rules by
   `dsq_N_from_rules`; it adds to `4` (`total_four`), the arithmetic of the paper's cited values
   `d_N = √2`, `dim(Ising) = 4`.
4. **Grading.** The only non-trivial ℤ/2 grading of the rules puts `N` alone in grade 1
   (`grading_unique`, `grade_counts`): grade 0 is `{1, η}`, grade 1 is `{N}`. The grading is
   faithful (grade 1 is not empty).

From the source, not proved here: Kramers–Wannier duality, whose line is `N`, "amounts to
switching the physical boundary condition from Dirichlet to Neumann" (paper §3.1); and the Ising
symmetry has only one gapped phase (one Lagrangian algebra, paper eq. 4.14), against two for
plain ℤ/2 (`ObeliskV6.Forms.Hyperbolic.count_Z2`).
-/
namespace ObeliskV6.Fusion.Ising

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

/-- Based (EGNO (3.2)), every label self-dual: `1` appears in `x ⊗ y` iff `x = y`. -/
theorem based_selfdual (x y : L) : fus x y one = if x = y then 1 else 0 := by
  cases x <;> cases y <;> rfl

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

/-- `d(N)² = d(1) + d(η)` read off the rules, with `d(1) = d(η) = 1`. -/
theorem dsq_N_from_rules : dsq N = fus N N one * dsq one + fus N N eta * dsq eta := rfl

theorem total_four : sumL dsq = 4 := rfl

/-! ## The only ℤ/2 grading puts `N` alone in grade 1 -/

def allL (f : L → Bool) : Bool := f one && f eta && f N

def mkDeg (a b c : Bool) : L → Bool
  | one => a
  | eta => b
  | N => c

/-- `deg` grades the rules by ℤ/2: every outcome of `x ⊗ y` has degree `deg x + deg y`. -/
def respects (deg : L → Bool) : Bool :=
  allL fun x => allL fun y => allL fun z => fus x y z == 0 || deg z == xor (deg x) (deg y)

/-- **The only non-trivial ℤ/2 grading puts `N` alone in grade 1.** -/
theorem grading_unique (a b c : Bool) (h : respects (mkDeg a b c) = true) :
    (a, b, c) = (false, false, false) ∨ (a, b, c) = (false, false, true) := by
  revert h; cases a <;> cases b <;> cases c <;> decide

def deg : L → Bool := mkDeg false false true

theorem deg_respects : respects deg = true := by decide

def grade (g : Bool) : List L := [one, eta, N].filter (fun x => deg x == g)

theorem grade_counts : grade false = [one, eta] ∧ grade true = [N] := by decide

end ObeliskV6.Fusion.Ising
