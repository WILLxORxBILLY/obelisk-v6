/-!
# Lemma 3 — the Ising fusion ring: a basis element `N` with `N ⊗ y ≠ 1` for every basis element `y`

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma3.lean`.

Vocabulary: technical terms are used in the sense of `DEFINITIONS.md` in this repository
(each with a quoted source and location). Terms it marks UNSOURCED appear only in passages
marked *reading*: physical interpretations, not defined or proved in this file.

Basis elements `1, η, N` ("topological lines" in the source) with the Ising fusion rules (Zhang–Sierra–Molina-Vilaplana, JHEP06(2026)083,
eq. 4.13, JHEP numbering; the arXiv HTML numbers equations differently; the category TY(ℤ₂)):  `η ⊗ η = 1`, `η ⊗ N = N`, `N ⊗ N = 1 ⊕ η`.
(Elsewhere written `1, ψ, σ`.)

Proved here, by counting only (CORE):
1. The rules are the structure constants of a **fusion ring** in the sense of EGNO Def. 3.1.7 (a
   unital based ring of finite rank): non-negative integer structure constants, unit `1`
   (`fus_unit`), commutative (`fus_comm`), associative (`fus_assoc`), and based with every label
   self-dual, `τ(x·y) = δ_{x,y}` (EGNO (3.2); `based_selfdual`).
2. `η` is invertible (`η ⊗ η = 1`), but **no basis element `y` has `N ⊗ y = 1`**
   (`N_no_inverse`). `N ⊗ N` has exactly **two** outcomes, `1` and `η` (`N_N_two`).
3. **No ℕ-valued character**: no map `d : {1, η, N} → ℕ` with `d(1) = 1` and
   `d(x)·d(y) = Σ_z N_{xy}^z d(z)` exists (`no_nat_size`), because the rules force `d(N)² = d(1) + d(η) = 2`. The table
   `dsq = 1, 1, 2` is tied to the rules by `dsq_N_from_rules`; it adds to `4`
   (`total_four`), the arithmetic of the paper's cited values `d_N = √2`, `dim(Ising) = 4`.
4. Link to Lemma 2. The orthogonal group `O(ℤ/2 ⊕ ℤ/2, q)`, `q(a,b) = ab/2`, has exactly two
   elements: the identity and the exchange `(a,b) ↦ (b,a)` (`bulk_symmetries`). The exchange swaps
   the two Lagrangian subgroups (`exchange_swaps_boundaries`) and fixes neither
   (`exchange_fixes_none`).

From the source, not proved here: Kramers–Wannier duality, whose line is `N`, "amounts to
switching the physical boundary condition from Dirichlet to Neumann" (paper §3.1, lines 438–439
of `.arkenos/research/zhang-sierra-molina/paper.txt` in obelisk-v5); and the Ising symmetry has
only one gapped phase (one Lagrangian algebra, paper eq. 4.14), against two for plain ℤ/2
(Lemma 2).

5. **Conditional case split** (`N_sits_at_exchange`). If `cN` is one of the two elements of
   `O(ℤ/2 ⊕ ℤ/2, q)` (`bulk_symmetries`) and a function `simples` gives the identity 2 and gives `cN` 1,
   then `cN` is the exchange. The identification of the grade-1 component `C₁` of the graded
   category with an element of `O(A ⊕ A*)` is the hypothesis, from Etingof–Nikshych–Ostrik
   arXiv:0909.3140 (Cor. 1.2: "BrPic(𝒞) = O(A⊕A*)" for `𝒞 = Vec_A`; Thm. 1.3 and §6: components of
   a `G`-extension are invertible bimodule categories, `g ↦ C_g` a homomorphism; Ex. 9.4:
   Tambara–Yamagami). No bimodule category is defined in this file. Proved here: the only
   non-trivial ℤ/2 grading of the rules puts `N` alone in grade 1 (`grading_unique`, `grade_counts`).
   *Reading:* the non-invertible object `N` corresponds to the exchange of the two Lagrangian
   subgroups of Lemma 2.
   How much of this is proved: `N_sits_at_exchange` is a two-way case split, and the Ising rules
   enter only as `2 ≠ 1` (grade 0 has two basis elements, grade 1 has one). That the grade-1 component is an
   element of `O(ℤ/2 ⊕ ℤ/2, q)` with count 1 is the hypothesis `h_comp`, not proved. ENO's statement also
   needs the grading to be faithful, which holds here (grade 1 is non-empty, `grade_counts`).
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

/-- The two Lagrangian subgroups of `(ℤ/2 ⊕ ℤ/2, ab/2)` (Lemma 2, `list_Z2`). -/
def bdryA : List (Nat × Nat) := [(0, 0), (0, 1)]
def bdryB : List (Nat × Nat) := [(0, 0), (1, 0)]

def exch (x : Nat × Nat) : Nat × Nat := (x.2, x.1)

theorem exch_is_lin : allPairs.all (fun x => exch x == lin (0, 1) (1, 0) x) = true := by decide

theorem exchange_swaps_boundaries : bdryA.map exch = bdryB ∧ bdryB.map exch = bdryA := by
  decide

theorem exchange_fixes_none : bdryA.map exch ≠ bdryA ∧ bdryB.map exch ≠ bdryB := by
  decide

/-! ## `N` sits at the bulk exchange -/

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

def symmetries : List ((Nat × Nat) × (Nat × Nat)) :=
  (allPairs.flatMap (fun u => allPairs.map (fun v => (u, v)))).filter
    (fun p => isSymmetry p.1 p.2)

def identityRel : (Nat × Nat) × (Nat × Nat) := ((1, 0), (0, 1))
def exchangeRel : (Nat × Nat) × (Nat × Nat) := ((0, 1), (1, 0))

/-- **`N` sits at the bulk exchange.** `cN` is the class of the grade-1 component (ENO (b)), an
element of the bulk relabellings preserving `q` (ENO (a)); `simples` counts simple lines of a
class, and the unit class is grade 0 itself (ENO (b)). Then `cN` is the exchange. -/
theorem N_sits_at_exchange
    (simples : (Nat × Nat) × (Nat × Nat) → Nat)
    (cN : (Nat × Nat) × (Nat × Nat))
    (h_in : cN ∈ symmetries)
    (h_unit : simples identityRel = (grade false).length)
    (h_comp : simples cN = (grade true).length) :
    cN = exchangeRel := by
  have hs : symmetries = [exchangeRel, identityRel] := bulk_symmetries
  rw [hs] at h_in
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h_in
  rcases h_in with h | h
  · exact h
  · subst h
    have h1 : (grade false).length = 2 := by decide
    have h2 : (grade true).length = 1 := by decide
    omega

/-- The exchange is the relabelling that swaps the two boundaries (Lemma 2). -/
theorem exchangeRel_is_exch :
    allPairs.all (fun x => exch x == lin exchangeRel.1 exchangeRel.2 x) = true := by decide

end Obelisk.Lemma3

#print axioms Obelisk.Lemma3.fus_comm
#print axioms Obelisk.Lemma3.fus_assoc
#print axioms Obelisk.Lemma3.N_no_inverse
#print axioms Obelisk.Lemma3.based_selfdual
#print axioms Obelisk.Lemma3.N_N_two
#print axioms Obelisk.Lemma3.no_nat_size
#print axioms Obelisk.Lemma3.total_four
#print axioms Obelisk.Lemma3.bulk_symmetries
#print axioms Obelisk.Lemma3.exchange_swaps_boundaries
#print axioms Obelisk.Lemma3.exchange_fixes_none
#print axioms Obelisk.Lemma3.grading_unique
#print axioms Obelisk.Lemma3.grade_counts
#print axioms Obelisk.Lemma3.N_sits_at_exchange
#print axioms Obelisk.Lemma3.exchangeRel_is_exch
