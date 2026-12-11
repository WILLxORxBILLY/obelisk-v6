import ObeliskV6.Bridges.ManyCells

/-!
# Games — a game with no classical strategy, in the real slice: Mermin's game on `X` and `Z`

Lean core only. Integer matrices and bit-coded words of `ObeliskV6.Bridges.ManyCells`; every finite
statement is closed by `decide`.

**The words.** On three cells take the four real signed words `XXX`, `XZZ`, `ZXZ`, `ZZX`, in the two
dualities only (no `Y`, no `i`).
* `words_commute`: they commute pairwise (any two differ, `X` against `Z`, in exactly two cells).
* `product_rule`: `XZZ · ZXZ · ZZX = −XXX`.
* `fixed_direction`: the real vector `ψ = (−1, 1, 1, 1, 1, 1, 1, −1)` has `XXX ψ = ψ` and
  `XZZ ψ = ZXZ ψ = ZZX ψ = −ψ`.

**The game.** A referee asks each of three players for `X` or `Z`, always one of the four
combinations above; each answers `±1`. The players win when the product of the answers is `+1` for
`XXX` and `−1` for the other three.
* `no_classical`: no assignment of answers `x₁, z₁, x₂, z₂, x₃, z₃ ∈ {±1}` meets all four
  conditions (the product of the last three is `x₁x₂x₃`): `classical_three_of_four`: every
  deterministic strategy wins at most `3` of the `4` questions, and some win `3`.
* `quantum_certain`: on `ψ`, measuring each player's own `X` or `Z`, the product of the answers is
  the eigenvalue of the asked word, so the players win every question with certainty.

**Is the real slice enough?** Yes. The usual form of Mermin's game uses `X` and `Y`; the four
words above use only `X` and `Z`, are real symmetric, and their joint fixed direction is real. A
contradiction-type advantage (certain win against at most `3/4`) needs no third generator: the
3+1 setting is not what a paradox of this kind needs, three cells are. (With two cells the
corresponding statement fails: `CHSH.tsirelson_bell` gives `S² ≤ 8` for rational unit vectors.
Equality `S² = 8` has no rational instance, `CHSHDefect.rat_sq_ne_eight`, so two cells do not
give a certain win.)

**The Lagrangian.** In the bit code of `ManyCells` (a word is `(a₁a₂a₃ | b₁b₂b₃)`, `X` is `a`, `Z` is
`b`), `ghzL = ⟨XXX, XZZ, ZXZ⟩` has 8 elements (`ghz_card`) on which the symplectic form vanishes
(`ghz_isotropic`): a Lagrangian subgroup of the three-cell words (order `2³`, maximal). Every
element has an even number of cells carrying `XZ` (`ghz_real`): the subgroup is real symmetric, in
the real slice. `ghz_entangled`: no element other than the identity is supported on one cell
alone, so the subgroup is not a product of one-cell lines and its joint fixed directions are
entangled across all three cells. Exact certificate `engine/games/ghz.py`: of the 135 Lagrangian
subgroups of three cells, 30 are real and 54 are entangled across all three; `ghzL` is one of the
real ones.

**Prior work.** The three-party paradox and its game are Mermin, Phys. Rev. Lett. 65 (1990) 1838
and Am. J. Phys. 58 (1990) 731, recast as a pseudo-telepathy game in Brassard, Broadbent, Tapp,
Found. Phys. 35 (2005) 1877 (arXiv:quant-ph/0407221); the certain win against `3/4` is classical.
What this module adds is a kernel-checked form written only in `X` and `Z`, so that the win lives in
the real slice, together with the reading of its stabiliser as one of the 30 real Lagrangian
subgroups of three cells.
-/
namespace ObeliskV6.Bridges.Games.GHZ
open ObeliskV6.Bridges.ManyCells

def Xm : Mat := oneCell true false
def Zm : Mat := oneCell false true

def w3 (A B C : Mat) : Mat := kron (kron A B) C

def XXX : Mat := w3 Xm Xm Xm
def XZZ : Mat := w3 Xm Zm Zm
def ZXZ : Mat := w3 Zm Xm Zm
def ZZX : Mat := w3 Zm Zm Xm

theorem words_commute :
    mmul XXX XZZ = mmul XZZ XXX ∧ mmul XXX ZXZ = mmul ZXZ XXX ∧ mmul XXX ZZX = mmul ZZX XXX ∧
      mmul XZZ ZXZ = mmul ZXZ XZZ ∧ mmul XZZ ZZX = mmul ZZX XZZ ∧ mmul ZXZ ZZX = mmul ZZX ZXZ := by
  decide +kernel

theorem product_rule : mmul (mmul XZZ ZXZ) ZZX = smulM (-1) XXX := by decide +kernel

/-- Matrix times vector. -/
def mv (A : Mat) (v : List Int) : List Int :=
  A.map fun row => (List.range row.length).foldl (fun acc k => acc + row.getD k 0 * v.getD k 0) 0

/-- The real joint fixed direction. -/
def psi : List Int := [-1, 1, 1, 1, 1, 1, 1, -1]

def neg (v : List Int) : List Int := v.map (fun x => -x)

theorem fixed_direction :
    mv XXX psi = psi ∧ mv XZZ psi = neg psi ∧ mv ZXZ psi = neg psi ∧ mv ZZX psi = neg psi := by
  decide +kernel

/-- `±1` as a sign. -/
def sg (b : Bool) : Int := if b then -1 else 1

/-- **No classical strategy meets all four conditions.** -/
theorem no_classical : ∀ x1 z1 x2 z2 x3 z3 : Bool,
    ¬ (sg x1 * sg x2 * sg x3 = 1 ∧ sg x1 * sg z2 * sg z3 = -1 ∧ sg z1 * sg x2 * sg z3 = -1 ∧
        sg z1 * sg z2 * sg x3 = -1) := by
  decide

/-- The number of the four questions a deterministic strategy wins. -/
def wins (x1 z1 x2 z2 x3 z3 : Bool) : Nat :=
  (if sg x1 * sg x2 * sg x3 = 1 then 1 else 0) + (if sg x1 * sg z2 * sg z3 = -1 then 1 else 0) +
    (if sg z1 * sg x2 * sg z3 = -1 then 1 else 0) + (if sg z1 * sg z2 * sg x3 = -1 then 1 else 0)

theorem classical_three_of_four :
    (∀ x1 z1 x2 z2 x3 z3 : Bool, wins x1 z1 x2 z2 x3 z3 ≤ 3) ∧ wins false false false false false true = 3 := by
  decide

/-- **The quantum strategy wins with certainty**: `ψ` is in the eigenspace of the asked word with
the required sign, so `(I − sign · W) ψ = 0` for each question. -/
theorem quantum_certain :
    (mv XXX psi = psi) ∧ (mv XZZ psi = neg psi) ∧ (mv ZXZ psi = neg psi) ∧ (mv ZZX psi = neg psi) := by
  decide +kernel

/-! ## The Lagrangian subgroup -/

/-- A three-cell word in the bit code: `a₁a₂a₃` (bits 0–2) for `X`, `b₁b₂b₃` (bits 3–5) for `Z`. -/
def sympN3 (v w : Nat) : Bool :=
  (List.range 3).foldl (fun acc i => xor acc (xor (bt v i && bt w (3 + i)) (bt v (3 + i) && bt w i))) false

def xxx : Nat := 7
def xzz : Nat := 1 + 8 * 6
def zxz : Nat := 2 + 8 * 5

def ghzL : List Nat :=
  [0, xxx, xzz, zxz, xxx ^^^ xzz, xxx ^^^ zxz, xzz ^^^ zxz, xxx ^^^ xzz ^^^ zxz]

theorem ghz_card : ghzL.eraseDups.length = 8 := by decide +kernel

theorem ghz_isotropic : ghzL.all (fun v => ghzL.all fun w => !(sympN3 v w)) = true := by decide +kernel

/-- The number of cells carrying `XZ` (both bits). -/
def yCount3 (v : Nat) : Nat := ((List.range 3).filter fun i => bt v i && bt v (3 + i)).length

theorem ghz_real : ghzL.all (fun v => yCount3 v % 2 == 0) = true := by decide +kernel

/-- The cells a word acts on. -/
def support3 (v : Nat) : Nat := ((List.range 3).filter fun i => bt v i || bt v (3 + i)).length

theorem ghz_entangled : ghzL.all (fun v => v == 0 || 2 ≤ support3 v) = true := by decide +kernel

end ObeliskV6.Bridges.Games.GHZ
