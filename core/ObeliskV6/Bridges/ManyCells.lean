import ObeliskV6.Bridges.LadderBoundaries
import ObeliskV6.Bridges.Exchange
import ObeliskV6.Forms.Hermitian

/-!
# Join: many cells, and the gapped boundaries as the maximal sets of dualities that hold together

Lean core only. Bit vectors, integer and Gaussian-integer matrices; the finite statements are
closed by `decide`.

One cell carries the two dualities `X`, `Z` and the sign `ω(a, b) = a₁b₂`
(`Bridges.SignedWords`): `X^a Z^b · X^{a'} Z^{b'} = (−1)^{b a'} X^{a+a'} Z^{b+b'}`. On `n` cells a word
is `⊗ᵢ X^{aᵢ} Z^{bᵢ}`, and the rule applies cell by cell.

**1. The words on `n` cells.** `wordSign a b a' b' = Σᵢ bᵢ a'ᵢ` (mod 2) is the sign of the product,
cell by cell. `commSign_eq_symp`: the sign by which two words fail to commute is
`symp = Σᵢ (aᵢ b'ᵢ + bᵢ a'ᵢ)`, for every `n`; `symp_self` (alternating), `symp_comm`, and
`symp_nondegenerate` (every nonzero `v` pairs to `1` with some basis vector). Up to sign the words
are `(ℤ/2)^{2n}` with this form. `kron_rule`: for `n = 2` the Kronecker products of the integer
matrices satisfy the rule exactly, on all 256 pairs (`W v · W v' = (−1)^{wordSign} W (v + v')`).

**2. Commuting subgroups (n = 2).** `lagrangians` lists the subgroups of order 4 on which `symp`
vanishes. `lagrangian_count`: there are 15. `no_isotropic_eight`: no subgroup of order 8 is
isotropic, and `isotropic_extends`: every word lies in one of them. So the maximal commuting
subgroups of the two-cell words are exactly the 15 Lagrangian subgroups.
`bosonic_count`: 6 of them carry `q(v) = Σ aᵢbᵢ = 0` throughout (every word squares to `+I`,
`sq_sign`), 9 contain a word squaring to `−I`: the bosonic and the fermionic gapped boundaries.

**3. The one-cell picture.** `one_cell`: for `n = 1` the Lagrangian subgroups are the three lines
`⟨X⟩`, `⟨Z⟩`, `⟨XZ⟩`: `⟨X⟩` and `⟨Z⟩` are `Forms.Hyperbolic`'s `L₁` and `L₂` of `ℤ/2 ⊕ ℤ/2`
(`one_cell_hyperbolic`), `⟨XZ⟩` is the spin Lagrangian of `Bridges.Exchange`
(`boundary_is_spin_lagrangian`, the diagonal); they are the three boundaries of
`Bridges.LadderBoundaries` (`gX`, `gZ`, `gXZ`) and the three pairs of ports of
`Forms.ComplexChange.octahedron` (`X`, `Z` and `Y = iXZ`).

**4. Joint fixed directions (n = 2).** With the Hermitian words `h(v) = i^{q(v)} W(v)`, a
Lagrangian `L = ⟨x, y⟩` and signs `ε, ε'`, `4P = (I + ε h x)(I + ε' h y)`. `stabiliser_rank_one`:
for all 15 subgroups and 4 sign choices, `(4P)² = 4 · 4P` and `tr(4P) = 4`: `P` is a projector of
rank one, a single joint fixed direction. `overlap_rule`: for two of them,
`tr(4P · 4P') ∈ {0, 4m}` with `m = |L ∩ L'|`, and for one sign choice on `L` exactly `4/m` sign
choices on `L'` give a nonzero overlap. So two different Lagrangian subgroups share no joint fixed direction (`m ≤ 2`, overlap at
most `1/2`), and the overlap of their joint fixed directions is the size of their intersection
over 4: the boundaries meet as much as their common words. Compare `Forms.CodePair`, where the
annulus between two boundaries of `(ℤ/4)⁴` sees exactly their common words (8); the Ramond sign of
`Forms.RamondSign` is the further sign this count does not see.

**5. Entanglement: no one-cell shadow.** A vector `v` of `ℂ² ⊗ ℂ²` is a product exactly when the
determinant of its `2 × 2` coefficient array is zero (`product_det_zero`, `det_zero_product`);
`det_local`: a local change `g ⊗ k` multiplies it by `det g · det k`, so being a product is kept.
`product_lagrangians`: the joint fixed directions of a Lagrangian subgroup are products exactly
for the 9 subgroups that are products `L₁ × L₂` of one-cell lines; the other 6 (the ones mixing the
two cells, such as `⟨XX, ZZ⟩`) have entangled joint fixed directions, for every sign choice.
-/
namespace ObeliskV6.Bridges.ManyCells

/-! ## 1. Words on `n` cells -/

/-- `Σᵢ bᵢ a'ᵢ`: the sign of the product of two words, cell by cell. -/
def wordSign : List Bool → List Bool → List Bool → List Bool → Bool
  | a :: as, b :: bs, a' :: as', b' :: bs' => xor (b && a') (wordSign as bs as' bs')
  | _, _, _, _ => false

/-- `Σᵢ (aᵢ b'ᵢ + bᵢ a'ᵢ)`. -/
def symp : List Bool → List Bool → List Bool → List Bool → Bool
  | a :: as, b :: bs, a' :: as', b' :: bs' => xor (xor (a && b') (b && a')) (symp as bs as' bs')
  | _, _, _, _ => false

/-- **The commutator sign is the symplectic form**, for every number of cells. -/
theorem commSign_eq_symp (a b a' b' : List Bool) :
    xor (wordSign a b a' b') (wordSign a' b' a b) = symp a b a' b' := by
  induction a generalizing b a' b' with
  | nil => cases b <;> cases a' <;> cases b' <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => cases a' <;> cases b' <;> rfl
    | cons y ys =>
      cases a' with
      | nil => rfl
      | cons x' xs' =>
        cases b' with
        | nil => rfl
        | cons y' ys' =>
          simp only [wordSign, symp]
          rw [← ih]
          cases x <;> cases y <;> cases x' <;> cases y' <;> simp

theorem symp_self (a b : List Bool) : symp a b a b = false := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp only [symp, ih]; cases x <;> cases y <;> rfl

theorem symp_comm (a b a' b' : List Bool) : symp a b a' b' = symp a' b' a b := by
  induction a generalizing b a' b' with
  | nil => cases b <;> cases a' <;> cases b' <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => cases a' <;> cases b' <;> rfl
    | cons y ys =>
      cases a' with
      | nil => rfl
      | cons x' xs' =>
        cases b' with
        | nil => rfl
        | cons y' ys' =>
          simp only [symp]; rw [ih]; cases x <;> cases y <;> cases x' <;> cases y' <;> rfl

def zeros : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zeros n

/-- The basis vector with a single `true` at place `k`. -/
def unit : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, 0 => true :: zeros n
  | n + 1, k + 1 => false :: unit n k

theorem symp_zeros (n : Nat) (a b : List Bool) : symp a b (zeros n) (zeros n) = false := by
  induction n generalizing a b with
  | zero => cases a <;> cases b <;> rfl
  | succ m ih =>
    cases a with
    | nil => rfl
    | cons x xs => cases b with
      | nil => rfl
      | cons y ys => simp only [zeros, symp, ih]; cases x <;> cases y <;> rfl

/-- Pairing with the basis words reads off one coordinate. -/
theorem symp_unit (n : Nat) (a b : List Bool) (ha : a.length = n) (hb : b.length = n) (k : Nat) :
    symp a b (zeros n) (unit n k) = a.getD k false ∧
      symp a b (unit n k) (zeros n) = b.getD k false := by
  induction n generalizing a b k with
  | zero =>
    cases a with
    | nil => cases b with
      | nil => cases k <;> exact ⟨rfl, rfl⟩
      | cons _ _ => simp at hb
    | cons _ _ => simp at ha
  | succ m ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
        cases k with
        | zero =>
          simp only [unit, zeros, symp, symp_zeros, List.getD_cons_zero]
          cases x <;> cases y <;> exact ⟨rfl, rfl⟩
        | succ k =>
          obtain ⟨h1, h2⟩ := ih xs ys ha hb k
          simp only [unit, zeros, symp, h1, h2, List.getD_cons_succ]
          cases x <;> cases y <;> exact ⟨by simp, by simp⟩

/-- **Nondegenerate.** A word with `aₖ = 1` pairs to `1` with `Z_k`; with `bₖ = 1`, with `X_k`. -/
theorem symp_nondegenerate (n : Nat) (a b : List Bool) (ha : a.length = n) (hb : b.length = n)
    (k : Nat) :
    (a.getD k false = true → symp a b (zeros n) (unit n k) = true) ∧
      (b.getD k false = true → symp a b (unit n k) (zeros n) = true) := by
  obtain ⟨h1, h2⟩ := symp_unit n a b ha hb k
  exact ⟨fun h => h1.trans h, fun h => h2.trans h⟩

/-! ## The two-cell words as matrices -/

/-- A two-cell word `(a₁, a₂, b₁, b₂)` as the bits of `v < 16`. -/
def bt (v k : Nat) : Bool := (v / 2 ^ k) % 2 == 1
def a1 (v : Nat) : Bool := bt v 0
def a2 (v : Nat) : Bool := bt v 1
def b1 (v : Nat) : Bool := bt v 2
def b2 (v : Nat) : Bool := bt v 3

def sympN (v w : Nat) : Bool :=
  xor (xor (a1 v && b1 w) (b1 v && a1 w)) (xor (a2 v && b2 w) (b2 v && a2 w))
def signN (v w : Nat) : Bool := xor (b1 v && a1 w) (b2 v && a2 w)
def qN (v : Nat) : Bool := xor (a1 v && b1 v) (a2 v && b2 v)
def addN (v w : Nat) : Nat := v ^^^ w

abbrev Mat := List (List Int)

def mmul (A B : Mat) : Mat :=
  A.map fun row => (List.range B.length).map fun j =>
    (List.range row.length).foldl (fun acc k => acc + row.getD k 0 * (B.getD k []).getD j 0) 0

def kron (A B : Mat) : Mat :=
  A.flatMap fun ra => B.map fun rb => ra.flatMap fun x => rb.map fun y => x * y

def oneCell (a b : Bool) : Mat :=
  match a, b with
  | false, false => [[1, 0], [0, 1]]
  | false, true => [[1, 0], [0, -1]]
  | true, false => [[0, 1], [1, 0]]
  | true, true => [[0, -1], [1, 0]]

def W (v : Nat) : Mat := kron (oneCell (a1 v) (b1 v)) (oneCell (a2 v) (b2 v))

def smulM (c : Int) (A : Mat) : Mat := A.map (·.map (c * ·))

def sgnI (b : Bool) : Int := if b then -1 else 1

/-- **The two-cell product rule, exactly**, on all 256 pairs. -/
theorem kron_rule :
    (List.range 16).all (fun v => (List.range 16).all fun w =>
      mmul (W v) (W w) == smulM (sgnI (signN v w)) (W (addN v w))) = true := by decide +kernel

/-- A real word squares to `(−1)^{q(v)}`. -/
theorem sq_sign :
    (List.range 16).all (fun v => mmul (W v) (W v) == smulM (sgnI (qN v)) (W 0)) = true := by
  decide +kernel

/-! ## 2. The Lagrangian subgroups of two cells -/

/-- The subgroups `{0, x, y, x + y}` of order 4, as sorted lists. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def isort : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (isort xs)

def dedupL {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs => let r := dedupL xs; if r.contains x then r else x :: r

def sub4 (x y : Nat) : List Nat := isort [0, x, y, addN x y]

def isotropic (S : List Nat) : Bool := S.all fun v => S.all fun w => !(sympN v w)

/-- The Lagrangian subgroups: isotropic subgroups of order 4. -/
def lagrangians : List (List Nat) :=
  (((List.range 16).flatMap fun x => (List.range 16).filterMap fun y =>
    if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x < y ∧ isotropic (sub4 x y) then some (sub4 x y) else none)) |> dedupL

theorem lagrangian_count : lagrangians.length = 15 := by decide +kernel

/-- No subgroup of order 8 is isotropic. -/
theorem no_isotropic_eight :
    (List.range 16).all (fun x => (List.range 16).all fun y => (List.range 16).all fun z =>
      let S := [0, x, y, z, addN x y, addN x z, addN y z, addN (addN x y) z]
      (dedupL S).length != 8 || !isotropic S) = true := by decide +kernel

/-- Every word lies in a Lagrangian subgroup. -/
theorem isotropic_extends :
    (List.range 16).all (fun v => lagrangians.any (·.contains v)) = true := by decide +kernel

/-- **6 bosonic, 9 fermionic.** -/
theorem bosonic_count :
    (lagrangians.filter fun S => S.all fun v => !(qN v)).length = 6 ∧
      (lagrangians.filter fun S => S.any qN).length = 9 := by decide +kernel

/-! ## 3. One cell -/

def a1' (v : Nat) : Bool := bt v 0
def b1' (v : Nat) : Bool := bt v 1

/-- **One cell: three lines.** On `(a, b) ∈ (ℤ/2)²` (`v = a + 2b`), the isotropic subgroups of
order 2 for `ab' + ba'` are `⟨X⟩ = {0, (1,0)}`, `⟨Z⟩ = {0, (0,1)}`, `⟨XZ⟩ = {0, (1,1)}`. -/
theorem one_cell :
    ((List.range 4).filter (· ≠ 0)).map (fun x => [0, x]) = [[0, 1], [0, 2], [0, 3]] ∧
      (List.range 4).all (fun v => (List.range 4).all fun w =>
        (v == 0 || w == 0 || v == w) || (xor (a1' v && b1' w) (b1' v && a1' w))) = true := by
  decide

/-- `⟨X⟩` and `⟨Z⟩` are `Forms.Hyperbolic`'s `L₁`, `L₂`; `⟨XZ⟩` is the spin Lagrangian (the
diagonal) of `Bridges.Exchange`; and they are the three boundaries of `Bridges.LadderBoundaries`. -/
theorem one_cell_hyperbolic :
    (∀ a b : Nat, a < 2 → b < 2 → (ObeliskV6.Forms.Hyperbolic.inL 2 1 (a, b) ↔ b = 0)) ∧
      (∀ a b : Nat, a < 2 → b < 2 → (ObeliskV6.Forms.Hyperbolic.inL 2 2 (a, b) ↔ a = 0)) ∧
      (ObeliskV6.Forms.allPairs 2).filter (fun v => v.1 == v.2) = [(0, 0), (1, 1)] := by
  refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_, ObeliskV6.Bridges.Exchange.boundary_is_spin_lagrangian.1⟩
  · simp only [ObeliskV6.Forms.Hyperbolic.inL]
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; subst h; exact ⟨Nat.one_dvd _, by simp⟩
  · simp only [ObeliskV6.Forms.Hyperbolic.inL]
    constructor
    · rintro ⟨h, -⟩; omega
    · intro h; subst h; exact ⟨by simp, by simp⟩

/-! ## 4. Joint fixed directions -/

/-- Gaussian integers `(re, im)`. -/
abbrev GI := Int × Int

def gadd (x y : GI) : GI := (x.1 + y.1, x.2 + y.2)
def gmulE (x y : GI) : GI := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

abbrev GMat := List (List GI)

def gmm (A B : GMat) : GMat :=
  A.map fun row => (List.range 4).map fun j =>
    (List.range 4).foldl (fun acc k => gadd acc (gmulE (row.getD k (0, 0)) ((B.getD k []).getD j (0, 0)))) (0, 0)

def gadd' (A B : GMat) : GMat := (List.range 4).map fun i => (List.range 4).map fun j =>
  gadd ((A.getD i []).getD j (0, 0)) ((B.getD i []).getD j (0, 0))

def gscale (c : GI) (A : GMat) : GMat := A.map (·.map (gmulE c))

def ofInt (A : Mat) : GMat := A.map (·.map fun x => (x, 0))

def gI4 : GMat := ofInt (W 0)

/-- `i^k`. -/
def ipow : Nat → GI
  | 0 => (1, 0)
  | k + 1 => gmulE (0, 1) (ipow k)

/-- The Hermitian word `i^{a₁b₁ + a₂b₂} W(v)`. -/
def hW (v : Nat) : GMat :=
  gscale (ipow ((if a1 v && b1 v then 1 else 0) + (if a2 v && b2 v then 1 else 0))) (ofInt (W v))

def sg (b : Bool) : GI := if b then (-1, 0) else (1, 0)

/-- `4P = (I + ε h x)(I + ε' h y)` for `L = {0, x, y, x + y}`. -/
def fourP (L : List Nat) (e e' : Bool) : GMat :=
  gmm (gadd' gI4 (gscale (sg e) (hW (L.getD 1 0)))) (gadd' gI4 (gscale (sg e') (hW (L.getD 2 0))))

def gtr (A : GMat) : GI := (List.range 4).foldl (fun acc i => gadd acc ((A.getD i []).getD i (0, 0))) (0, 0)

def bools : List Bool := [false, true]

/-- **One joint fixed direction for each Lagrangian subgroup and sign choice.** -/
theorem stabiliser_rank_one :
    lagrangians.all (fun L => bools.all fun e => bools.all fun e' =>
      gmm (fourP L e e') (fourP L e e') == gscale (4, 0) (fourP L e e') &&
        gtr (fourP L e e') == (4, 0)) = true := by decide +kernel

def common (L L' : List Nat) : Nat := (L.filter fun v => L'.contains v).length

/-- **Overlaps are the common words.** `tr(4P · 4P') ∈ {0, 4m}`, and for a fixed sign choice on `L`,
`4/m` of the 4 sign choices on `L'` give `4m` (the others are the same up to the signs). -/
theorem overlap_rule :
    lagrangians.all (fun L => lagrangians.all fun L' =>
      let m := common L L'
      let vals := bools.flatMap fun f => bools.map fun f' => gtr (gmm (fourP L false false) (fourP L' f f'))
      vals.all (fun z => z == (0, 0) || z == (((4 * m : Nat) : Int), 0)) &&
        (vals.filter (· != (0, 0))).length * m == 4) = true := by decide +kernel

/-! ## 5. Entanglement -/

/-- The first nonzero column of a matrix, as a vector `(v₀₀, v₀₁, v₁₀, v₁₁)`. -/
def firstCol (A : GMat) : List GI :=
  let cols := (List.range 4).map fun j => A.map fun r => r.getD j (0, 0)
  (cols.find? fun c => c.any (· != (0, 0))).getD []

/-- `v₀₀ v₁₁ − v₀₁ v₁₀`. -/
def gdet (c : List GI) : GI :=
  gadd (gmulE (c.getD 0 (0, 0)) (c.getD 3 (0, 0))) (gmulE (-1, 0) (gmulE (c.getD 1 (0, 0)) (c.getD 2 (0, 0))))

/-- `L` is a product of one-cell lines: it contains a nonzero word on cell 1 alone. -/
def isProduct (L : List Nat) : Bool := L.any fun v => v != 0 && !(a2 v) && !(b2 v)

/-- **Products and entangled boundaries.** The joint fixed directions are products exactly for the
9 product subgroups, for every sign choice; the other 6 are entangled. -/
theorem product_lagrangians :
    lagrangians.all (fun L => bools.all fun e => bools.all fun e' =>
      (gdet (firstCol (fourP L e e')) == (0, 0)) == isProduct L) = true ∧
      (lagrangians.filter isProduct).length = 9 := by decide +kernel

open ObeliskV6.Forms.Gauss

/-- A product `u ⊗ w` has coefficient determinant zero. -/
theorem product_det_zero (u1 u2 w1 w2 : GQ) :
    (u1 * w1) * (u2 * w2) - (u1 * w2) * (u2 * w1) = 0 := by grind

/-- A nonzero vector with determinant zero is a product. -/
theorem det_zero_product (v00 v01 v10 v11 : GQ) (h : v00 * v11 - v01 * v10 = 0)
    (hv : v00 ≠ 0 ∨ v01 ≠ 0 ∨ v10 ≠ 0 ∨ v11 ≠ 0) :
    ∃ u1 u2 w1 w2 : GQ, v00 = u1 * w1 ∧ v01 = u1 * w2 ∧ v10 = u2 * w1 ∧ v11 = u2 * w2 := by
  by_cases h0 : v00 = 0 ∧ v01 = 0
  · obtain ⟨rfl, rfl⟩ := h0
    exact ⟨0, 1, v10, v11, by grind, by grind, by grind, by grind⟩
  · by_cases h1 : v00 = 0
    · have h01 : v01 ≠ 0 := fun e => h0 ⟨h1, e⟩
      subst h1
      exact ⟨1, v11 / v01, 0, v01, by grind, by grind, by grind, by grind⟩
    · exact ⟨1, v10 / v00, v00, v01, by grind, by grind, by grind, by grind⟩

/-- **A local change multiplies the determinant by `det g · det k`.** -/
theorem det_local (g11 g12 g21 g22 k11 k12 k21 k22 v00 v01 v10 v11 : GQ) :
    let w00 := g11 * (k11 * v00 + k12 * v01) + g12 * (k11 * v10 + k12 * v11)
    let w01 := g11 * (k21 * v00 + k22 * v01) + g12 * (k21 * v10 + k22 * v11)
    let w10 := g21 * (k11 * v00 + k12 * v01) + g22 * (k11 * v10 + k12 * v11)
    let w11 := g21 * (k21 * v00 + k22 * v01) + g22 * (k21 * v10 + k22 * v11)
    w00 * w11 - w01 * w10 =
      (g11 * g22 - g12 * g21) * (k11 * k22 - k12 * k21) * (v00 * v11 - v01 * v10) := by
  intro w00 w01 w10 w11; simp only [w00, w01, w10, w11]; grind

end ObeliskV6.Bridges.ManyCells
