import ObeliskV6.Bridges.RelationalCoordinate
import ObeliskV6.Forms.Gauss

/-!
# Games — two agents on two cells: the relation no local game sees, correlation devices, and the
# coupling as a move

Lean core only. Join: the games of `Obelisk.Readings.Games` with the two cells of
`ObeliskV6.Bridges.ManyCells` and `ObeliskV6.Bridges.RelationalCoordinate`. A `2 × 2` matrix is a
function `Bool → Bool → α`; a two-cell matrix is a function of pairs; `kron A B (i,j) (k,l) =
A i k · B j l`. `Q = J ⊗ J` is the relational coordinate.

**1. Invisible to every local game (real slice).** `tr_Q_kron`: `tr(Q (A ⊗ B)) = tr(J A) tr(J B)`
over any commutative ring, and `tr_J_symm`: `tr(J S) = 0` for every symmetric `S`. So
`local_blind`: for every pair of real symmetric local effects (any reading of either agent's ports
in any real basis) the probability of the joint reading is the same for two preparations that
differ only by a multiple of `Q`. Every payoff computed from the agents' local readings (their own
port, or both) is therefore the same: **`J ⊗ J` is invisible to any game played locally**.
**The 3+1 case is different** (`complex_sees_Q`): over `ℚ(i)` the Hermitian effect `(I + Y)/2` has
`tr(J Π) = −i`, so `tr(Q (Π ⊗ Π)) = −1 ≠ 0`: a local `Y` reading on each cell sees `Q`.

**2. Correlation devices.** The agents read a shared state in fixed local bases.
* `product_device`: a product state read locally gives a product law (`P₀₀P₁₁ = P₀₁P₁₀`).
* `bell_coordination`, `bell_hawk_dove`: the entangled Lagrangian's Bell states give the fair
  coordination law `½(P,P) + ½(Q,Q)` and the fair split `½(H,D) + ½(D,H)`; each has
  `P₀₀P₁₁ − P₀₁P₁₀ = ±¼ ≠ 0`, so **no product device reaches them**; `coordination_ce`,
  `hawk_dove_ce`: they are correlated equilibria of the coordination and hawk–dove games.
* `classical_reaches`: each is the even mixture of two deterministic plays: **shared classical
  randomness reaches them too**. For games with no inputs entanglement adds nothing beyond a
  shared coin, in the real slice and in the 3+1 case alike (fixed local readings of any state give
  a classical joint law).
* **With inputs it does.** `chsh_classical`: every deterministic assignment of `±1` answers gives
  `|a₀(b₀ + b₁) + a₁(b₀ − b₁)| = 2`. `chsh_real_bell`: on the real Bell state, with the real
  observables `Z`, `X` on one cell and `Z ± X` (each squaring to `2I`) on the other, the CHSH
  expression is `4`, so the normalised value is `4/√2 = 2√2 > 2`: the real slice already breaks the
  classical bound.

**3. The coupling as a move.** `coupling_reads_Q`: for `U = cI + sK` with `K = J ⊗ X`,
`U Q Uᵀ = (c² − s²) Q − 2cs (I ⊗ Z)`. So the two preparations `(I ± Q)/4` that no local game tells
apart (`RelationalCoordinate.bell_split`) become, after the coupling, a local `Z` reading on the
second cell with bias `∓2cs` (`coupled_bias`). The value of the move in Kelly terms is the shared
information of that reading with the preparation (`ObeliskV6.Analysis.Games.CouplingValue`): it is
positive exactly when `cs ≠ 0`, that is when the coupling actually turns; it pays exactly when
this value exceeds its cost.

Exact certificate: `engine/games/two_cells.py`.
-/
namespace ObeliskV6.Bridges.Games.TwoCells

section Generic
variable {α : Type} [Lean.Grind.CommRing α]

abbrev M2 (α : Type) := Bool → Bool → α
abbrev M4 (α : Type) := Bool × Bool → Bool × Bool → α

def sumB (f : Bool → α) : α := f false + f true

def tr2 (A : M2 α) : α := sumB fun i => A i i
def mul2 (A B : M2 α) : M2 α := fun i k => sumB fun j => A i j * B j k
def kron (A B : M2 α) : M4 α := fun p q => A p.1 q.1 * B p.2 q.2
def tr4 (A : M4 α) : α := sumB fun i => sumB fun j => A (i, j) (i, j)
def mul4 (A B : M4 α) : M4 α := fun p r => sumB fun i => sumB fun j => A p (i, j) * B (i, j) r
def tp4 (A : M4 α) : M4 α := fun p q => A q p

/-- `J = [[0, −1], [1, 0]]`, `X`, `Z`, `I`. -/
def J : M2 α := fun i k => if i = k then 0 else if i then 1 else -1
def X : M2 α := fun i k => if i = k then 0 else 1
def Z : M2 α := fun i k => if i = k then (if i then -1 else 1) else 0
def I2 : M2 α := fun i k => if i = k then 1 else 0

def Q : M4 α := kron J J

theorem tr_Q_kron (A B : M2 α) : tr4 (mul4 Q (kron A B)) = tr2 (mul2 J A) * tr2 (mul2 J B) := by
  simp only [tr4, mul4, Q, kron, tr2, mul2, sumB, J]; simp; grind

theorem tr_J_symm (S : M2 α) (h : S false true = S true false) : tr2 (mul2 J S) = 0 := by
  simp only [tr2, mul2, sumB, J]; simp; grind

/-- **Invisible to every local game.** For symmetric local effects, two preparations differing by
`ε Q` give the same joint reading. -/
theorem local_blind (ρ : M4 α) (ε : α) (A B : M2 α) (hA : A false true = A true false)
    (_hB : B false true = B true false) :
    tr4 (mul4 (fun p q => ρ p q + ε * Q p q) (kron A B)) = tr4 (mul4 ρ (kron A B)) := by
  have h0 := tr_Q_kron A B
  rw [tr_J_symm A hA] at h0
  have e : tr4 (mul4 (fun p q => ρ p q + ε * Q p q) (kron A B)) =
      tr4 (mul4 ρ (kron A B)) + ε * tr4 (mul4 Q (kron A B)) := by
    simp only [tr4, mul4, sumB]; grind
  rw [e, h0]; grind

end Generic

/-! ## The 3+1 case: a local `Y` reading sees `Q` -/

open ObeliskV6.Forms.Gauss

/-- `(I + Y)/2` with `Y = [[0, −i], [i, 0]]`. -/
def piY : M2 GQ := fun i k => if i = k then ⟨1 / 2, 0⟩ else if i then ⟨0, 1 / 2⟩ else ⟨0, -1 / 2⟩

theorem complex_sees_Q : tr2 (mul2 J piY) = ⟨0, -1⟩ ∧ tr4 (mul4 Q (kron piY piY)) = -1 := by
  have e := tr_Q_kron (α := GQ) piY piY
  have h1 : tr2 (mul2 J piY) = ⟨0, -1⟩ := by
    simp only [tr2, mul2, sumB, J, piY]; simp; ext <;> simp <;> grind
  refine ⟨h1, ?_⟩
  rw [e, h1]; ext <;> simp <;> grind

/-! ## 2. Correlation devices -/

/-- A product state read in local bases: amplitudes `α_a β_b`, law `α_a² β_b²`. -/
theorem product_device (a0 a1 b0 b1 : Rat) :
    (a0 * a0 * (b0 * b0)) * (a1 * a1 * (b1 * b1)) - (a0 * a0 * (b1 * b1)) * (a1 * a1 * (b0 * b0)) = 0 := by
  grind

/-- The law of a two-cell state `ψ` read in the local `Z` bases: `ψ_{ab}² / Σ ψ²`. -/
def law (ψ : Bool × Bool → Rat) (a b : Bool) : Rat :=
  ψ (a, b) * ψ (a, b) / (ψ (false, false) * ψ (false, false) + ψ (false, true) * ψ (false, true) +
    ψ (true, false) * ψ (true, false) + ψ (true, true) * ψ (true, true))

def phiPlus : Bool × Bool → Rat := fun p => if p.1 = p.2 then 1 else 0
def psiPlus : Bool × Bool → Rat := fun p => if p.1 = p.2 then 0 else 1

theorem bell_coordination :
    law phiPlus false false = 1 / 2 ∧ law phiPlus true true = 1 / 2 ∧
      law phiPlus false true = 0 ∧ law phiPlus true false = 0 ∧
      law phiPlus false false * law phiPlus true true - law phiPlus false true * law phiPlus true false = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [law, phiPlus] <;> grind

theorem bell_hawk_dove :
    law psiPlus false true = 1 / 2 ∧ law psiPlus true false = 1 / 2 ∧
      law psiPlus false false = 0 ∧ law psiPlus true true = 0 ∧
      law psiPlus false false * law psiPlus true true - law psiPlus false true * law psiPlus true false = -(1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [law, psiPlus] <;> grind

/-- A correlated equilibrium of a symmetric two-port game `u` under the law `P`: told `a`, playing
`a` does at least as well as the other port, against the partner's conditional play. -/
def CE (u : Bool → Bool → Rat) (P : Bool → Bool → Rat) : Prop :=
  ∀ a a', (P a false * u a false + P a true * u a true) ≥ (P a false * u a' false + P a true * u a' true)

/-- Coordination: paid `1` for the same port. -/
def coord : Bool → Bool → Rat := fun a b => if a = b then 1 else 0
/-- Hawk–dove (`a < c`, `b > d`): hawk `false`, dove `true`. -/
def hawkDove : Bool → Bool → Rat := fun a b =>
  match a, b with
  | false, false => -1
  | false, true => 2
  | true, false => 0
  | true, true => 1

theorem coordination_ce : CE coord (law phiPlus) := by
  intro a a'; cases a <;> cases a' <;> simp [coord, law, phiPlus] <;> grind

theorem hawk_dove_ce : CE hawkDove (law psiPlus) := by
  intro a a'; cases a <;> cases a' <;> simp [hawkDove, law, psiPlus] <;> grind

/-- **Shared classical randomness reaches the same laws**: each is the even mixture of two
deterministic plays. -/
theorem classical_reaches (a b : Bool) :
    law phiPlus a b = 1 / 2 * (if (a, b) = (false, false) then 1 else 0) +
        1 / 2 * (if (a, b) = (true, true) then 1 else 0) ∧
      law psiPlus a b = 1 / 2 * (if (a, b) = (false, true) then 1 else 0) +
        1 / 2 * (if (a, b) = (true, false) then 1 else 0) := by
  cases a <;> cases b <;> simp [law, phiPlus, psiPlus] <;> grind

/-- **CHSH, classical**: every deterministic `±1` assignment gives `±2`. -/
theorem chsh_classical : ∀ a0 a1 b0 b1 : Bool,
    let v := fun b : Bool => if b then (1 : Int) else -1
    (v a0 * (v b0 + v b1) + v a1 * (v b0 - v b1)) * (v a0 * (v b0 + v b1) + v a1 * (v b0 - v b1)) = 4 := by
  decide

/-- **CHSH on the real Bell state**: `⟨Z⊗(Z+X)⟩ + ⟨Z⊗(Z−X)⟩ + ⟨X⊗(Z+X)⟩ − ⟨X⊗(Z−X)⟩ = 2⟨ZZ⟩ + 2⟨XX⟩ = 4`,
with each of `Z ± X` squaring to `2I`: normalised, `4/√2 = 2√2 > 2`. -/
theorem chsh_real_bell :
    let ρ : M4 Rat := fun p q => phiPlus p * phiPlus q / 2
    let ZZ := tr4 (mul4 ρ (kron Z Z))
    let XX := tr4 (mul4 ρ (kron X X))
    let ZX := tr4 (mul4 ρ (kron Z X))
    let XZ := tr4 (mul4 ρ (kron X Z))
    ZZ = 1 ∧ XX = 1 ∧ ZX = 0 ∧ XZ = 0 ∧ (ZZ + ZX) + (ZZ - ZX) + (XZ + XX) - (XZ - XX) = 4 ∧
      mul2 (α := Rat) (fun i k => Z i k + X i k) (fun i k => Z i k + X i k) = fun i k => (2 : Rat) * I2 i k := by
  simp only [tr4, mul4, kron, sumB, Z, X, I2, phiPlus]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp; grind
  · simp; grind
  · simp; grind
  · simp; grind
  · simp; grind
  · funext i k; cases i <;> cases k <;> simp [mul2, sumB] <;> grind

/-! ## 3. The coupling as a move -/

section Coupling
variable {α : Type} [Lean.Grind.CommRing α]

/-- `U = c I + s (J ⊗ X)`. -/
def U (c s : α) : M4 α := fun p q => c * kron I2 I2 p q + s * kron J X p q

/-- **The coupling reads `Q`**: `U Q Uᵀ = (c² − s²) Q − 2cs (I ⊗ Z)`. -/
theorem coupling_reads_Q (c s : α) :
    mul4 (mul4 (U c s) Q) (tp4 (U c s)) =
      fun p q => (c * c - s * s) * Q p q - 2 * c * s * kron I2 Z p q := by
  funext p q
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp only [mul4, U, tp4, Q, kron, sumB, I2, J, X, Z] <;> simp <;> grind

/-- After the coupling, the preparation `(I + σQ)/4` gives the local reading `I ⊗ Z` the mean
`−2cs·σ` (times the normalisation `tr((I⊗Z)²) = 4`). -/
theorem coupled_bias (c s σ : α) :
    tr4 (mul4 (fun p q => (c * c - s * s) * (σ * Q p q) - 2 * c * s * (σ * kron I2 Z p q)) (kron I2 Z)) =
      -(2 * c * s * σ) * 4 := by
  simp only [tr4, mul4, Q, kron, sumB, I2, J, Z]; simp; grind

end Coupling

end ObeliskV6.Bridges.Games.TwoCells
