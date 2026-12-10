/-!
# Fusion — the Kramers–Wannier defect on a small periodic Ising chain

Lean core only. **Carried into v6** from obelisk's `quantum-obelisk` repository, branch
`claude/nice-mayer-kr5tpr`, `physics/stochastic_kw.py` (24 November 2026), where these were
numerical checks. Here they are exact, for chains of `N = 3` and `N = 4` sites.

States are `N`-bit numbers `s` (bit `j` = 1 means spin down at site `j`). With the factor
`2^{−N/2}` taken out, the defect is the ±1 matrix
`D(s', s) = (−1)^{Σ_j s'_j (s_j xor s_{j+1})}` (sites mod `N`). `η = ∏ X_j` flips every bit;
`T` is the lattice translation. Proved here, for `N = 3, 4`:
1. `DᵀD = 2^N (1 + η)` (`dtd_three`, `dtd_four`): with the factor restored, `D†D = 1 + η`.
2. `D η = D` (`kills_odd_three`, `kills_odd_four`): `D` annihilates states odd under `η`.
3. `D·D = 2^N (1 + η) T` with `T` the shift `s_j ↦ s_{j+1}` (`square_three`, `square_four`).
4. `D` commutes with the critical Hamiltonian `H = −Σ Z_j Z_{j+1} − Σ X_j` (`commutes_three`,
   `commutes_four`).
Every entry of `D` has absolute value one, so `|D|²` is the uniform doubly stochastic matrix:
the defect's "stochastic shadow" keeps nothing that tells it from any other such matrix.

ESTABLISHED LITERATURE: this is the lattice Kramers–Wannier duality operator (e.g. Aasen–Mong–
Fendley 2016; Seiberg–Shao 2023). The fusion `N × N = 1 + η` of `ObeliskV6.Fusion.Ising` is the
statement that (1) realises on the lattice, up to the translation in (3). The theorem joining
this lattice statement to the invariants is still to be built.
-/

namespace ObeliskV6.Fusion.KramersWannier

def bit (s j : Nat) : Nat := if s.testBit j then 1 else 0

/-- The defect matrix with the factor `2^{N/2}` removed. -/
def D (N s' s : Nat) : Int :=
  let e := (List.range N).foldl (fun acc j => acc + bit s' j * ((bit s j + bit s ((j + 1) % N)) % 2)) 0
  if e % 2 = 0 then 1 else -1

/-- `η = ∏ X_j`: flip every bit. -/
def eta (N s' s : Nat) : Int := if s' = (2 ^ N - 1) ^^^ s then 1 else 0

def one (s' s : Nat) : Int := if s' = s then 1 else 0

/-- The shift `s_j ↦ s_{j+1}`: output bit `j` is input bit `j + 1 mod N`. -/
def shiftState (N s : Nat) : Nat := (List.range N).foldl (fun acc j => acc + bit s ((j + 1) % N) * 2 ^ j) 0
def T (N s' s : Nat) : Int := if s' = shiftState N s then 1 else 0

/-- The critical transverse-field Ising Hamiltonian. -/
def H (N s' s : Nat) : Int :=
  let zz : Int := (List.range N).foldl (fun acc j =>
    acc + (1 - 2 * (bit s j : Int)) * (1 - 2 * (bit s ((j + 1) % N) : Int))) 0
  let diag : Int := if s' = s then -zz else 0
  let flips : Int := (List.range N).foldl (fun acc j => acc + (if s' = s ^^^ 2 ^ j then -1 else 0)) 0
  diag + flips

def mul (M : Nat) (A B : Nat → Nat → Int) (i k : Nat) : Int :=
  (List.range M).foldl (fun acc j => acc + A i j * B j k) 0

def tr (A : Nat → Nat → Int) (i k : Nat) : Int := A k i

def allEq (M : Nat) (A B : Nat → Nat → Int) : Bool :=
  (List.range M).all fun i => (List.range M).all fun k => A i k == B i k

theorem dtd_three : allEq 8 (mul 8 (tr (D 3)) (D 3)) (fun i k => 8 * (one i k + eta 3 i k)) = true := by
  decide +kernel
theorem dtd_four : allEq 16 (mul 16 (tr (D 4)) (D 4)) (fun i k => 16 * (one i k + eta 4 i k)) = true := by
  decide +kernel

theorem kills_odd_three : allEq 8 (mul 8 (D 3) (eta 3)) (D 3) = true := by decide +kernel
theorem kills_odd_four : allEq 16 (mul 16 (D 4) (eta 4)) (D 4) = true := by decide +kernel

theorem square_three :
    allEq 8 (mul 8 (D 3) (D 3)) (fun i k => 8 * mul 8 (fun a b => one a b + eta 3 a b) (T 3) i k) = true := by
  decide +kernel
theorem square_four :
    allEq 16 (mul 16 (D 4) (D 4)) (fun i k => 16 * mul 16 (fun a b => one a b + eta 4 a b) (T 4) i k) = true := by
  decide +kernel

theorem commutes_three : allEq 8 (mul 8 (H 3) (D 3)) (mul 8 (D 3) (H 3)) = true := by decide +kernel
theorem commutes_four : allEq 16 (mul 16 (H 4) (D 4)) (mul 16 (D 4) (H 4)) = true := by decide +kernel

end ObeliskV6.Fusion.KramersWannier
