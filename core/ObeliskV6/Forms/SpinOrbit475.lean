/-!
# Forms — non-product four-block odd `ℤ/4` spin code Orbit 475 and its all-weight Witten index `288`

Lean core only. Companion formalization to `research/code-boundaries/` (Sammani & Sebbar,
arXiv:2612.06187v1, open four-block problem at `c = 12`).

In `M_4 = (ℤ/4)⁸` (`d = 4` blocks `(a₁,a₂,a₃,a₄; b₁,b₂,b₃,b₄)`) with quadratic form
`q(a, b) = Σ_{i=1}^4 aᵢ bᵢ mod 4` and bilinear pairing `β(u, v) = Σ_{i=1}^4 (uᵢ v_{4+i} + u_{4+i} vᵢ) mod 4`:

1. **Exact `ℤ/4` code checks (`decide +kernel` over all `4⁴ = 256` codewords):**
   * `orbit475_size`: the five generators `11001100`, `33221100`, `31003100`, `30301010`, `30211001`
     span a subgroup `orbit475` of exact order `256 = 4⁴`.
   * `orbit475_self_dual_odd`: `orbit475` is self-orthogonal for `β` (hence self-dual, `|C|² = 4⁸`)
     and **odd** (`q` takes values `2 mod 4` on `C`: a spin boundary, not bosonic).
   * `orbit475_non_product_chiral_supports`: left chiral `(a; a)` weight-`3/2` supports pair blocks
     `(1, 2)` and `(3, 4)` while right chiral `(a; −a)` supports pair blocks `(1, 3)` and `(2, 4)`,
     so the two chiral matchings are transverse (`orbit475` is not a product of two `d = 2` codes).
   * `orbit475_ramond_shift`: `ν = (0, 0, 0, 0, 0, 2, 2, 0)` satisfies the Ramond parity equation
     `β(ν, c) ≡ q(c) (mod 4)` for all `256` words `c ∈ orbit475`.

2. **Exact all-weight algebraic Witten index (`Z₁₁ = 288`, removing the `(q³, q̄³)` truncation):**
   * `orbit475_monomial_census` and `orbit475_grouped_eq_square`: summing `(-1)^{q(c)/2} Π_{i=1}^4 T_{(cᵢ+νᵢ) mod 4, (c_{4+i}+ν_{4+i}) mod 4}`
     over all `256` words of `orbit475` cancels every odd-coset block `T_{0,1}, T_{1,2}` and
     collapses identically to `8 · ((T₀₀ + T₂₂) · T₀₂ − 2 · T₁₁ · T₁₃)²`.
   * `orbit475_witten_index_all_weights`: substituting the exact `D₃*` half-period theta blocks
     (`A = ϑ₃(2τ)`, `B = ϑ₂(2τ)`, `C = ϑ₄(2τ)`) and Jacobi's identity
     `2 η(τ)⁶ = A · B · (A⁴ − B⁴)`, `C³ C̄³` cancels between `T₀₀` and `T₂₂` and the numerator equals
     **`288 · η⁶² · η̄⁶² = 288 · η(τ)¹² η̄(τ̄)¹²`** identically at **all weights**.
-/
namespace ObeliskV6.Forms.SpinOrbit475

abbrev Word8 := List Nat

def addW (u v : Word8) : Word8 := List.zipWith (fun x y => (x + y) % 4) u v

def smulW (k : Nat) (u : Word8) : Word8 := u.map (fun x => (k * x) % 4)

def q4 (w : Word8) : Nat :=
  (w.getD 0 0 * w.getD 4 0 + w.getD 1 0 * w.getD 5 0 +
   w.getD 2 0 * w.getD 6 0 + w.getD 3 0 * w.getD 7 0) % 4

def beta4 (u v : Word8) : Nat :=
  (u.getD 0 0 * v.getD 4 0 + u.getD 4 0 * v.getD 0 0 +
   u.getD 1 0 * v.getD 5 0 + u.getD 5 0 * v.getD 1 0 +
   u.getD 2 0 * v.getD 6 0 + u.getD 6 0 * v.getD 2 0 +
   u.getD 3 0 * v.getD 7 0 + u.getD 7 0 * v.getD 3 0) % 4

def nu475 : Word8 := [0, 0, 0, 0, 0, 2, 2, 0]

def orbit475Gens : List Word8 :=
  [[1, 1, 0, 0, 1, 1, 0, 0],
   [3, 3, 2, 2, 1, 1, 0, 0],
   [3, 1, 0, 0, 3, 1, 0, 0],
   [3, 0, 3, 0, 1, 0, 1, 0],
   [3, 0, 2, 1, 1, 0, 0, 1]]

/-- Pack an 8-digit base-4 codeword `(c₀, …, c₇)` into a 16-bit `Nat` (`c₀ + 4 c₁ + … + 4⁷ c₇`)
for fast kernel checking, together with the unpacked `[c₀, …, c₇]` view. -/
def getDigit (w i : Nat) : Nat := (w >>> (2 * i)) &&& 3

def addPacked (u v : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc ||| (((getDigit u i + getDigit v i) % 4) <<< (2 * i))) 0

def packWord (l : Word8) : Nat :=
  (List.range 8).foldl (fun acc i => acc ||| ((l.getD i 0 % 4) <<< (2 * i))) 0

def q4P (w : Nat) : Nat :=
  (getDigit w 0 * getDigit w 4 + getDigit w 1 * getDigit w 5 +
   getDigit w 2 * getDigit w 6 + getDigit w 3 * getDigit w 7) % 4

def beta4P (u v : Nat) : Nat :=
  (getDigit u 0 * getDigit v 4 + getDigit u 4 * getDigit v 0 +
   getDigit u 1 * getDigit v 5 + getDigit u 5 * getDigit v 1 +
   getDigit u 2 * getDigit v 6 + getDigit u 6 * getDigit v 2 +
   getDigit u 3 * getDigit v 7 + getDigit u 7 * getDigit v 3) % 4

def orbit475GensP : List Nat := orbit475Gens.map packWord

def expandGenP (words : List Nat) (g : Nat) : List Nat :=
  let g2 := addPacked g g
  let g3 := addPacked g2 g
  words.foldl (fun acc w =>
    let l1 := if acc.contains w then acc else w :: acc
    let w1 := addPacked w g
    let l2 := if l1.contains w1 then l1 else w1 :: l1
    let w2 := addPacked w g2
    let l3 := if l2.contains w2 then l2 else w2 :: l2
    let w3 := addPacked w g3
    if l3.contains w3 then l3 else w3 :: l3) []

/-- The 256 packed codewords of non-product Orbit 475. -/
def orbit475P : List Nat := orbit475GensP.foldl expandGenP [0]

/-- Ramond shift `ν = (0, 0, 0, 0, 0, 2, 2, 0)` packed. -/
def nu475P : Nat := packWord nu475

theorem orbit475_size : orbit475P.length = 256 ∧ orbit475P.Nodup := by
  decide +kernel

theorem orbit475_closed :
    let cs := orbit475P
    let gs := orbit475GensP
    cs.contains 0 = true ∧
    cs.all (fun u => gs.all (fun g => cs.contains (addPacked u g))) = true := by
  decide +kernel

theorem orbit475_self_dual_odd :
    let cs := orbit475P
    let gs := orbit475GensP
    cs.all (fun u => gs.all (fun g => beta4P u g == 0)) = true ∧
    gs.all (fun u => gs.all (fun v => beta4P u v == 0)) = true ∧
    cs.all (fun u => q4P u == 0 || q4P u == 2) = true ∧
    cs.any (fun u => q4P u == 2) = true := by
  decide +kernel

/-- Transverse chiral perfect matchings: left `(a; a)` pairs `(1, 2)` and `(3, 4)`, whereas right
`(a; −a)` pairs `(1, 3)` and `(2, 4)`, with no cross-paired left word `(1, 0, 1, 0; 1, 0, 1, 0)`. -/
theorem orbit475_non_product_chiral_supports :
    let cs := orbit475P
    cs.contains (packWord [1, 1, 0, 0, 1, 1, 0, 0]) = true ∧
    cs.contains (packWord [0, 0, 1, 1, 0, 0, 1, 1]) = true ∧
    cs.contains (packWord [1, 0, 1, 0, 3, 0, 3, 0]) = true ∧
    cs.contains (packWord [0, 1, 0, 1, 0, 3, 0, 3]) = true ∧
    cs.contains (packWord [1, 0, 1, 0, 1, 0, 1, 0]) = false := by
  decide +kernel

theorem orbit475_ramond_shift :
    let cs := orbit475P
    let nu := nu475P
    cs.all (fun c => beta4P nu c == q4P c) = true := by
  decide +kernel

/-! ## All-weight algebraic reduction of the Ramond–Ramond numerator -/

/-- Canonical index `0..6` of the seven distinct `D₃*` block series `T_{a, b}`:
`0 ↦ T₀₀`, `1 ↦ T₂₂`, `2 ↦ T₀₂ = T₂₀`, `3 ↦ T₁₁ = T₃₃`, `4 ↦ T₁₃ = T₃₁`,
`5 ↦ T₀₁ = T₀₃ = T₁₀ = T₃₀`, `6 ↦ T₁₂ = T₂₁ = T₂₃ = T₃₂`. -/
def blockKind (a b : Nat) : Nat :=
  match a % 4, b % 4 with
  | 0, 0 => 0
  | 2, 2 => 1
  | 0, 2 | 2, 0 => 2
  | 1, 1 | 3, 3 => 3
  | 1, 3 | 3, 1 => 4
  | 0, 1 | 0, 3 | 1, 0 | 3, 0 => 5
  | _, _ => 6

/-- Sorted 4-tuple of block kinds `(k₀, k₁, k₂, k₃)` for a Ramond-shifted codeword `c + ν`. -/
def sortInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: sortInsert x ys

def sortList : List Nat → List Nat
  | [] => []
  | x :: xs => sortInsert x (sortList xs)

def wordMonomialP (c : Nat) : List Nat :=
  let s := addPacked c nu475P
  sortList [blockKind (getDigit s 0) (getDigit s 4),
            blockKind (getDigit s 1) (getDigit s 5),
            blockKind (getDigit s 2) (getDigit s 6),
            blockKind (getDigit s 3) (getDigit s 7)]

def wordSignP (c : Nat) : Int := if q4P c == 0 then 1 else -1

def addTerm (m : List Nat) (sgn : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => [(m, sgn)]
  | (k, v) :: rest => if k == m then (k, v + sgn) :: rest else (k, v) :: addTerm m sgn rest

/-- Single-pass accumulation of all 256 Ramond-shifted 4-block monomials of Orbit 475. -/
def monomialCensus : List (List Nat × Int) :=
  (orbit475P.foldl (fun acc c => addTerm (wordMonomialP c) (wordSignP c) acc) []).filter
    (fun kv => kv.2 != 0)

/-- Kernel-checked monomial census: only 6 non-vanishing sorted 4-block monomials survive across
all 256 words, with exact coefficients `8, 16, 8` on `T₀₀² T₀₂², T₀₀ T₂₂ T₀₂², T₂₂² T₀₂²`,
`−32, −32` on `T₀₀ T₀₂ T₁₁ T₁₃, T₂₂ T₀₂ T₁₁ T₁₃`, and `+32` on `T₁₁² T₁₃²`
(all `T₀₁, T₁₂` coefficients cancel to `0`). -/
theorem orbit475_monomial_census :
    monomialCensus.length = 6 ∧
    monomialCensus.contains ([0, 0, 2, 2], 8) = true ∧
    monomialCensus.contains ([0, 1, 2, 2], 16) = true ∧
    monomialCensus.contains ([0, 2, 3, 4], -32) = true ∧
    monomialCensus.contains ([1, 1, 2, 2], 8) = true ∧
    monomialCensus.contains ([1, 2, 3, 4], -32) = true ∧
    monomialCensus.contains ([3, 3, 4, 4], 32) = true := by
  decide +kernel

/-- The `D₃*` half-period theta blocks over `Rat` (`A = ϑ₃(2τ)`, `B = ϑ₂(2τ)`, `C = ϑ₄(2τ)`). -/
def blockT00 (A B C Ab Bb Cb : Rat) : Rat :=
  (A ^ 3 * Ab ^ 3 + 3 * A * Ab * B ^ 2 * Bb ^ 2 + C ^ 3 * Cb ^ 3) / 2

def blockT22 (A B C Ab Bb Cb : Rat) : Rat :=
  (A ^ 3 * Ab ^ 3 + 3 * A * Ab * B ^ 2 * Bb ^ 2 - C ^ 3 * Cb ^ 3) / 2

def blockT02 (A B Ab Bb : Rat) : Rat :=
  B * Bb * (3 * A ^ 2 * Ab ^ 2 + B ^ 2 * Bb ^ 2) / 2

def blockT11 (A B Ab Bb : Rat) : Rat :=
  Ab * B * (3 * A ^ 2 * Bb ^ 2 + Ab ^ 2 * B ^ 2) / 2

def blockT13 (A B Ab Bb : Rat) : Rat :=
  A * Bb * (A ^ 2 * Bb ^ 2 + 3 * Ab ^ 2 * B ^ 2) / 2

/-- The grouped Ramond–Ramond polynomial of Orbit 475 from `orbit475_monomial_census`. -/
def orbit475GroupedPoly (t00 t22 t02 t11 t13 : Rat) : Rat :=
  8 * t00 ^ 2 * t02 ^ 2 + 16 * t00 * t22 * t02 ^ 2 + 8 * t22 ^ 2 * t02 ^ 2 -
    32 * t00 * t02 * t11 * t13 - 32 * t22 * t02 * t11 * t13 + 32 * t11 ^ 2 * t13 ^ 2

/-- **Perfect-square factorization:** the grouped Orbit 475 polynomial is
`8 · ((T₀₀ + T₂₂) · T₀₂ − 2 · T₁₁ · T₁₃)²`. -/
theorem orbit475_grouped_eq_square (t00 t22 t02 t11 t13 : Rat) :
    orbit475GroupedPoly t00 t22 t02 t11 t13 =
      8 * ((t00 + t22) * t02 - 2 * t11 * t13) ^ 2 := by
  unfold orbit475GroupedPoly
  grind

/-- **All-weight Witten index `Z₁₁ = 288` for non-product Orbit 475:**
for all half-period Jacobi theta values `A, B, C, Ab, Bb, Cb` and `eta6, etab6` satisfying
`2 · eta6 = A · B · (A⁴ − B⁴)` and `2 · etab6 = Ab · Bb · (Ab⁴ − Bb⁴)`, the Ramond–Ramond
partition numerator of Orbit 475 equals **`288 · eta6² · etab6²`** (`= 288 · η(τ)¹² η̄(τ̄)¹²`)
identically, with `C³ C̄³` cancelling completely between `T₀₀` and `T₂₂`. -/
theorem orbit475_witten_index_all_weights (A B C Ab Bb Cb eta6 etab6 : Rat)
    (hjac : 2 * eta6 = A * B * (A ^ 4 - B ^ 4))
    (hjacb : 2 * etab6 = Ab * Bb * (Ab ^ 4 - Bb ^ 4)) :
    orbit475GroupedPoly
        (blockT00 A B C Ab Bb Cb)
        (blockT22 A B C Ab Bb Cb)
        (blockT02 A B Ab Bb)
        (blockT11 A B Ab Bb)
        (blockT13 A B Ab Bb) =
      288 * eta6 ^ 2 * etab6 ^ 2 := by
  rw [orbit475_grouped_eq_square]
  unfold blockT00 blockT22 blockT02 blockT11 blockT13
  simp only [Rat.div_def]
  have hsum : (A ^ 3 * Ab ^ 3 + 3 * A * Ab * B ^ 2 * Bb ^ 2 + C ^ 3 * Cb ^ 3) * (2 : Rat)⁻¹ +
      (A ^ 3 * Ab ^ 3 + 3 * A * Ab * B ^ 2 * Bb ^ 2 - C ^ 3 * Cb ^ 3) * (2 : Rat)⁻¹ =
      A * Ab * (A ^ 2 * Ab ^ 2 + 3 * B ^ 2 * Bb ^ 2) := by
    grind
  rw [hsum]
  have hquad : ∀ X Y Xb Yb : Rat,
      (X * Xb + 3 * Y * Yb) * (3 * X * Xb + Y * Yb) -
        (3 * X * Yb + Xb * Y) * (X * Yb + 3 * Xb * Y) =
      3 * (X ^ 2 - Y ^ 2) * (Xb ^ 2 - Yb ^ 2) := by
    intro X Y Xb Yb
    grind
  have hinner :
      A * Ab * (A ^ 2 * Ab ^ 2 + 3 * B ^ 2 * Bb ^ 2) *
        (B * Bb * (3 * A ^ 2 * Ab ^ 2 + B ^ 2 * Bb ^ 2) * (2 : Rat)⁻¹) -
      2 * (Ab * B * (3 * A ^ 2 * Bb ^ 2 + Ab ^ 2 * B ^ 2) * (2 : Rat)⁻¹) *
        (A * Bb * (A ^ 2 * Bb ^ 2 + 3 * Ab ^ 2 * B ^ 2) * (2 : Rat)⁻¹) =
      (3 : Rat) * (2 : Rat)⁻¹ * (A * B * (A ^ 4 - B ^ 4)) * (Ab * Bb * (Ab ^ 4 - Bb ^ 4)) := by
    have hq := hquad (A ^ 2) (B ^ 2) (Ab ^ 2) (Bb ^ 2)
    have hpowA : (A ^ 2) ^ 2 = A ^ 4 := by grind
    have hpowB : (B ^ 2) ^ 2 = B ^ 4 := by grind
    have hpowAb : (Ab ^ 2) ^ 2 = Ab ^ 4 := by grind
    have hpowBb : (Bb ^ 2) ^ 2 = Bb ^ 4 := by grind
    rw [hpowA, hpowB, hpowAb, hpowBb] at hq
    calc
      A * Ab * (A ^ 2 * Ab ^ 2 + 3 * B ^ 2 * Bb ^ 2) *
          (B * Bb * (3 * A ^ 2 * Ab ^ 2 + B ^ 2 * Bb ^ 2) * (2 : Rat)⁻¹) -
        2 * (Ab * B * (3 * A ^ 2 * Bb ^ 2 + Ab ^ 2 * B ^ 2) * (2 : Rat)⁻¹) *
          (A * Bb * (A ^ 2 * Bb ^ 2 + 3 * Ab ^ 2 * B ^ 2) * (2 : Rat)⁻¹)
        = (2 : Rat)⁻¹ * (A * B) * (Ab * Bb) *
            ((A ^ 2 * Ab ^ 2 + 3 * B ^ 2 * Bb ^ 2) * (3 * A ^ 2 * Ab ^ 2 + B ^ 2 * Bb ^ 2) -
             (3 * A ^ 2 * Bb ^ 2 + Ab ^ 2 * B ^ 2) * (A ^ 2 * Bb ^ 2 + 3 * Ab ^ 2 * B ^ 2)) := by
            grind
      _ = (2 : Rat)⁻¹ * (A * B) * (Ab * Bb) * (3 * (A ^ 4 - B ^ 4) * (Ab ^ 4 - Bb ^ 4)) := by
            rw [hq]
      _ = (3 : Rat) * (2 : Rat)⁻¹ * (A * B * (A ^ 4 - B ^ 4)) * (Ab * Bb * (Ab ^ 4 - Bb ^ 4)) := by
            grind
  rw [hinner, ← hjac, ← hjacb]
  grind

end ObeliskV6.Forms.SpinOrbit475
