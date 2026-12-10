import ObeliskV6.Fusion.Rings

/-!
# Fusion — quantum dimensions of the shared rings, exactly

Lean core only. Integer arithmetic in a quadratic ring; every statement is closed by `decide`.

**The ring the dimensions live in.** `Quad p q` is `ℤ[x]/(x² − q x − p)`: pairs `(a, b)` read as
`a + b x`, with `x² = p + q x`. Three cases are used:
* `x = √2` (`p = 2, q = 0`) for Ising;
* `x = φ`, the golden ratio (`p = 1, q = 1`, so `φ² = 1 + φ`) for Fibonacci;
* `x = √n` (`p = n, q = 0`) for `TY(ℤ/n)`.
No real number is used: `√2`, `φ` and `√n` are the generator `x` of the ring, and which real root
it names is the reading.

**A dimension character** of a fusion ring is a map `d` from labels to the ring with `d 1 = 1` and
`d a · d b = Σ_c N_{ab}^c d c` for every pair of labels (`IsCharacter`). Proved, by `decide`:
* `ising_dim`: `d = (1, 1, √2)` on `1, η, N`; global dimension `Σ d² = 4`.
* `fib_dim`: `d = (1, φ)`; global dimension `1 + φ² = 2 + φ`.
* `repS3_dim`: `d = (1, 1, 2)`; global dimension `6 = |S₃|`.
* `tyKlein_dim`: `d = (1, 1, 1, 1, 2)` for `Rep(D₄)`; global dimension `8 = |D₄|`. The mirror of
  `Bridges.MirrorFusion` is the label of dimension 2.
* `ty_dim`: for `TY(ℤ/n)`, `n = 2, …, 5`, `d = (1, …, 1, √n)`; global dimension `2n`.
* `ty_line_sq`: `d_m² = n`, the same number as `Fusion.ty_line_square_count`, the outcome
  count of `m ⊗ m`.
* `fib_tau_sq`: `d_τ² = 1 + d_τ`: the dimension of `τ` is not an integer and not the square root
  of one; Fibonacci is the one ring here whose line is not a Tambara–Yamagami line
  (`Fusion.fib_tau_in_square`).

**Unbiased pairings.** For the line `m` of `TY(ℤ/n)` the four endpoints `m, m, m, m` pair in two
ways, each with a basis of `n` channels (the outcome count). The two bases are mutually unbiased:
every overlap has squared modulus `1/d_m²` (the recoupling matrix of `TY(ℤ/n)` is a character
table divided by `√n`: Tambara–Yamagami 1998, cited, not proved here). `ty_unbiased` states the
part that is fusion data: `1 / d_m² = 1/n` as a rational, with `d_m²` read off the character. So
the angle `arccos(1/√n)` between the two pairings is `d_m` and nothing else: no angle is put in.
-/
namespace ObeliskV6.Fusion

/-- `a + b x` in `ℤ[x]/(x² − q x − p)`. -/
structure Quad (p q : Int) where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Quad

variable {p q : Int}

def add (u v : Quad p q) : Quad p q := ⟨u.a + v.a, u.b + v.b⟩

/-- `(a + b x)(c + d x) = (ac + p bd) + (ad + bc + q bd) x`. -/
def mul (u v : Quad p q) : Quad p q :=
  ⟨u.a * v.a + p * (u.b * v.b), u.a * v.b + u.b * v.a + q * (u.b * v.b)⟩

def ofNat (n : Nat) : Quad p q := ⟨n, 0⟩

/-- `n • u`. -/
def nsmul (n : Nat) (u : Quad p q) : Quad p q := ⟨n * u.a, n * u.b⟩

def zero : Quad p q := ⟨0, 0⟩

/-- `Σ_{c < m} f c`. -/
def sumTo (f : Nat → Quad p q) : Nat → Quad p q
  | 0 => zero
  | m + 1 => add (sumTo f m) (f m)

end Quad

/-- `d` is a dimension character of `F`: `d 0 = 1` and `d a · d b = Σ_c N_{ab}^c d c`. -/
def IsCharacter {p q : Int} (F : FusionRing) (d : Nat → Quad p q) : Bool :=
  d 0 == Quad.ofNat 1 &&
  allTo F.size fun a => allTo F.size fun b =>
    Quad.mul (d a) (d b) == Quad.sumTo (fun c => Quad.nsmul (F.N a b c) (d c)) F.size

/-- `Σ_a d a · d (ā)`, the global dimension. -/
def globalDim {p q : Int} (F : FusionRing) (d : Nat → Quad p q) : Quad p q :=
  Quad.sumTo (fun a => Quad.mul (d a) (d (F.dual a))) F.size

/-! ## The characters -/

/-- Ising: `1, η, N ↦ 1, 1, √2`. -/
def isingDim : Nat → Quad 2 0
  | 2 => ⟨0, 1⟩
  | _ => ⟨1, 0⟩

theorem ising_dim : IsCharacter ising isingDim = true ∧ globalDim ising isingDim = ⟨4, 0⟩ := by
  decide

/-- Fibonacci: `1, τ ↦ 1, φ`. -/
def fibDim : Nat → Quad 1 1
  | 1 => ⟨0, 1⟩
  | _ => ⟨1, 0⟩

theorem fib_dim : IsCharacter fib fibDim = true ∧ globalDim fib fibDim = ⟨2, 1⟩ := by
  decide

theorem fib_tau_sq : Quad.mul (fibDim 1) (fibDim 1) = Quad.add (fibDim 0) (fibDim 1) := by
  decide

/-- `Rep(S₃)`: `1, sgn, std ↦ 1, 1, 2`. -/
def repS3Dim : Nat → Quad 0 0
  | 2 => ⟨2, 0⟩
  | _ => ⟨1, 0⟩

theorem repS3_dim : IsCharacter repS3 repS3Dim = true ∧ globalDim repS3 repS3Dim = ⟨6, 0⟩ := by
  decide

/-- `Rep(D₄)`: the four group labels have dimension 1, the line `4` dimension 2. -/
def tyKleinDim : Nat → Quad 0 0
  | 4 => ⟨2, 0⟩
  | _ => ⟨1, 0⟩

theorem tyKlein_dim :
    IsCharacter tyKlein tyKleinDim = true ∧ globalDim tyKlein tyKleinDim = ⟨8, 0⟩ := by
  decide

/-- `TY(ℤ/n)`: group labels `1`, the line `n ↦ √n`. -/
def tyDim (n : Nat) : Nat → Quad n 0 := fun a => if a = n then ⟨0, 1⟩ else ⟨1, 0⟩

theorem ty_dim :
    IsCharacter ty2 (tyDim 2) = true ∧ globalDim ty2 (tyDim 2) = ⟨4, 0⟩ ∧
    IsCharacter ty3 (tyDim 3) = true ∧ globalDim ty3 (tyDim 3) = ⟨6, 0⟩ ∧
    IsCharacter ty4 (tyDim 4) = true ∧ globalDim ty4 (tyDim 4) = ⟨8, 0⟩ ∧
    IsCharacter ty5 (tyDim 5) = true ∧ globalDim ty5 (tyDim 5) = ⟨10, 0⟩ := by
  decide

/-- `d_m² = n`, equal to the outcome count of `m ⊗ m`. -/
theorem ty_line_sq :
    Quad.mul (tyDim 2 2) (tyDim 2 2) = ⟨(ty2.outcomes 2 2 : Int), 0⟩ ∧
    Quad.mul (tyDim 3 3) (tyDim 3 3) = ⟨(ty3.outcomes 3 3 : Int), 0⟩ ∧
    Quad.mul (tyDim 4 4) (tyDim 4 4) = ⟨(ty4.outcomes 4 4 : Int), 0⟩ ∧
    Quad.mul (tyDim 5 5) (tyDim 5 5) = ⟨(ty5.outcomes 5 5 : Int), 0⟩ := by
  decide

/-- **Unbiased pairings as fusion data.** The squared overlap `1/d_m²` between the two pairings of
`m, m, m, m` in `TY(ℤ/n)` is `1/n`. -/
theorem ty_unbiased :
    (1 : Rat) / (ty2.outcomes 2 2 : Rat) = 1 / 2 ∧ (1 : Rat) / (ty3.outcomes 3 3 : Rat) = 1 / 3 ∧
    (1 : Rat) / (ty4.outcomes 4 4 : Rat) = 1 / 4 ∧ (1 : Rat) / (ty5.outcomes 5 5 : Rat) = 1 / 5 := by
  rw [ty_line_square_count.2.1, ty_line_square_count.2.2.1, ty_line_square_count.2.2.2.1,
    ty_line_square_count.2.2.2.2]
  exact ⟨by simp, by simp, by simp, by simp⟩

end ObeliskV6.Fusion
