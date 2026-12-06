/-!
# Lemma 8 — two boundaries in one bulk: the count ties, the sign does not

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma8.lean`
(about two minutes).

Source of the setting: Sammani–Sebbar, *An Enriques Orbifold of the GTVW K3 Model from odd ℤ₄
codes*, arXiv:2612.06187v1 (3 Dec 2026). The bulk is `M_d = (ℤ/4)^(2d)` with `q(a,b) = a·b mod 4`
and `β(x,y) = q(x+y) − q(x) − q(y)`. A **code** is a subgroup `C = C^⊥` for `β`. It is **odd**
when `q ≠ 0` on it (a spin boundary), **even** when `q = 0` (a bosonic boundary, Lemma 2).
This file is the two-block case `d = 2`: 256 words, codes of order 16.

Proved here, by counting only (CORE). Each item is checked by the kernel:
1. **67 self-dual codes: 45 odd, 22 even** (`enumeration`, `counts`; the paper's Table 5 row
   `d = 2`). Two methods agree: chains of index-two extensions (in Lean) and reduction modulo two
   (`lemma8_replay.py`, which wrote the list).
2. Rank: 9 odd codes of residue rank 1 and 36 of rank 2 (`rank_counts`; eq. (A.1)).
3. **Nine orbits** under the block-monomial group `G₂` of order 32, sizes 1, 4, 4, 4, 4, 4, 8, 8, 8
   (`nine_orbits`; Theorem 3.2). The nine representatives of Table 3 are in nine different
   orbits, with the published sizes (`table3_checked`).
4. **Two supersymmetric orbits** (`supersymmetric_codes`; Theorems 4.1, 4.2): GTVW (`M₂|T`,
   1 code) and Enriques (`F₁|M₁`, 8 codes). No code has a matching on one side only.
5. Each odd code meets exactly two even codes in 8 words, and the pairs of even codes that meet
   in 8 words number 45 (`even_neighbours`; Proposition 3.1).
6. **The residual theory is the same for all 45 codes** (`residual_theory_constant`): with `K` the
   even part of `C`, `K^⊥/K` has four labels of order two, with `q = 0, 2, 0, 0`. A defect made
   from the residual theory alone cannot tell two codes apart. This is why items 7–10 use a
   *pair* of codes in the fixed module.
7. **Pairs.** Over the 2025 ordered pairs, `|C ∩ D| = 1, 2, 4, 8, 16` occurs
   432, 720, 612, 216, 45 times (`pair_histogram`). The words of `C` that `β` pairs to 0 with all
   of `D` are exactly `C ∩ D` (`pairing_is_perfect`), so `C/I` and `D/I` are perfectly paired,
   `I = C ∩ D`, each of order `16/|I|`.
8. **GTVW and Enriques.** Each Enriques code meets GTVW in 8 words. It meets the 8 Enriques codes
   in 4 (six times), 8 (once), 16 (itself) (`gtvw_enriques_pairs`). For the published
   representatives `I = ⟨1313, 0022⟩`, with `q = 0` on four words and `q = 2` on four
   (`common_subgroup`; §5.1).
9. **Two labels that anticommute** (`anticommuting_pair`): `x = 0011` (Enriques, not GTVW) and
   `z = 0202` (GTVW, not Enriques) have `β(x,z) = 2`, the phase `−1`. Each quotient has two
   labels. Translation by `x` and the character of `z` on `ℂ[C/I]` are a 2 × 2 pair with
   `XZ = −ZX`.
10. **Ramond sector** (`shifts_exist`, `ramond_rule`, `negative_histogram`, `sign_breaks_tie`).
    The common Ramond labels of `C` and `D` number `|C ∩ D|` again, all with one relative
    parity. The parity is odd exactly when `rank C + rank D + log₂|C ∩ D|` is odd; 432 ordered
    pairs are odd. From an Enriques code, GTVW and one other Enriques code both give the count 8.
    The sign is `+` for GTVW and `−` for the other Enriques code. **The count ties; the sign
    separates.**

**FORMAL CANDIDATE BRIDGE** (a definition and its assumptions; not a theorem here). To a pair
of codes `C, D` in the *same marked module* assign `I = C ∩ D`, the pairing `β : C/I × D/I → ℤ/4`,
and the Ramond sign. Reading: the space on an annulus between the two boundaries has dimension
`|I|`; four junctions between alternating boundaries carry `ℂ[C/I]`, of dimension `4^d/|I|`,
so one junction has squared size `4^d/|I|`. For GTVW–Enriques this is 2, the same number as
`d(N)² = 2` in Lemma 3. Assumptions:
1. Both codes use the same coordinates, `q` and `β`. Two orbits with no relative placement give
   a distribution of values, not one value.
2. Annulus: two boundary circles, no insertions, vacuum total charge, aligned spin structures,
   no parity projection. The sign uses the paper's Ramond parity (eq. (2.8)); an Arf phase on
   one boundary reverses it.
3. Junctions: the count `4^d/|I|` is Kapustin's for *bosonic* boundaries. For odd codes it
   assumes no extra local or Majorana degeneracy at a junction.
4. Nothing here builds the defect category, its associators, or a physical readout.

Cited, not proved (each checked against the paper text on 6 Dec 2026):
* annulus dimension for bosonic boundaries, `hom(1, A_C ⊗ A_D)`: Ai–Kong–Zheng,
  arXiv:1607.08422v3, Theorem 4.10 and Corollary 5.18. For a pointed bulk this is `|C ∩ D|`;
* the spin boundary states: Kawabata–Nishioka–Okuda–Yahagi, arXiv:2502.08084, eq. (2.49)–(2.51);
  for these codes, Sammani–Sebbar eq. (2.6)–(2.8), (3.3)–(3.4). The NS and R counts in item 10
  are the overlaps of those states; that reading is the bridge, not a theorem of either paper;
* junctions: Kapustin, arXiv:1306.4254, §II and §V. Walls between `L` and `L'` are labelled by
  `D/(L + L')`; `2k` alternating segments give degeneracy `(|H₁|/|H₁ ∩ H₂|)^(k−1)`;
* that orbits `M₂|T` and `F₁|M₁` are the GTVW model and its Enriques orbifold: Sammani–Sebbar,
  Proposition 4.3 and Theorem 5.3.

**Four blocks, computed, not kernel-checked** (`python3 lemmas/lemma8_replay.py 4`; exact
arithmetic; output in `lemma8_replay_output.txt`, catalogue in `lemma8_four_block_orbits.tsv`).
The paper's §7 leaves open the classification of supersymmetric four-block codes up to `G₄`.
* 418,951 self-dual codes: 36,766 even and **382,185 odd**, by rank 135, 9,450, 113,400, 259,200
  (eq. (A.1)).
* **935 orbits** under `G₄` (order 6144): 8, 91, 378, 458 by rank.
* **Seven orbits (729 codes) have a perfect matching on both sides**: sizes 3; 48, 96, 6;
  192, 192, 192 at ranks 2; 3; 4. Five have equal left and right matchings, two have different
  ones. No orbit has a perfect matching on one side only. The `B₄` code of Proposition 6.5 is in
  one of the two (size 192; left 12, 34; right 14, 23).
* Pairs: `|C ∩ D|` takes every value 1, 2, …, 256 over the 382,185² ordered pairs. The Ramond
  count equals `|C ∩ D|` and the sign rule of item 10 holds on every pair; 40,790,547,000 pairs
  are odd.
* One probe orbit can separate all seven: 276 of the 935 orbits do. The `B₄` orbit does not (it
  ties the two size-192 orbits with equal matchings).
These numbers agree with an earlier independent run on obelisk-v5 (different program, different
machine). This is a third implementation; it is not a proof.
-/
namespace Obelisk.Lemma8

/-! ## The module `(ℤ/4)⁴`, words `x = a₁ + 4a₂ + 16b₁ + 64b₂` -/

def dig (x j : Nat) : Nat := x / 4 ^ j % 4

/-- The word written `a₁a₂b₁b₂` in the paper's Table 3. -/
def w (a1 a2 b1 b2 : Nat) : Nat := a1 % 4 + 4 * (a2 % 4) + 16 * (b1 % 4) + 64 * (b2 % 4)

def addW (x y : Nat) : Nat :=
  w (dig x 0 + dig y 0) (dig x 1 + dig y 1) (dig x 2 + dig y 2) (dig x 3 + dig y 3)

/-- `q(a,b) = a·b mod 4`. -/
def q (x : Nat) : Nat := (dig x 0 * dig x 2 + dig x 1 * dig x 3) % 4

/-- `β(x,y) = q(x+y) − q(x) − q(y)`. -/
def beta (x y : Nat) : Nat :=
  (dig x 0 * dig y 2 + dig x 2 * dig y 0 + dig x 1 * dig y 3 + dig x 3 * dig y 1) % 4

theorem beta_is_polarization :
    (List.range 256).all (fun x => (List.range 256).all (fun y =>
      (q x + q y + beta x y) % 4 == q (addW x y))) = true := by decide +kernel

/-- A subset of the module: a 256-bit mask and the list of its elements. -/
abbrev Code := Nat × List Nat

def maskOf (es : List Nat) : Nat := es.foldl (fun m e => m ||| (1 <<< e)) 0
def elems (m : Nat) : List Nat := (List.range 256).filter (fun x => m.testBit x)
def mem (C : Code) (x : Nat) : Bool := C.1.testBit x

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys
def sortNat (l : List Nat) : List Nat := l.foldr ins []
def dedupNat (l : List Nat) : List Nat :=
  l.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

/-! ## Every self-orthogonal subgroup of order 16, by chains of index-two extensions

A subgroup `S'` of order `2^(k+1)` in a 2-group has a subgroup `S` of index two, and
`S' = S ∪ (v + S)` for the least element `v` of `S' ∖ S`. If `S'` is self-orthogonal then so is
`S`, `2v ∈ S`, `β(v,v) = 0` and `β(v,s) = 0` on `S`. So four rounds of `next` from `{0}` reach
every self-orthogonal subgroup of order 16, and these are the self-dual codes (`|C|² = |M|`). -/

def extensions (C : Code) : List Code :=
  (List.range 256).filterMap fun v =>
    if !mem C v && mem C (addW v v) && beta v v == 0 &&
        C.2.all (fun s => beta v s == 0 && Nat.ble v (addW v s)) then
      let es := C.2 ++ C.2.map (addW v)
      some (maskOf es, es)
    else none

def insertCode (acc : List Code) (C : Code) : List Code :=
  if acc.any (fun D => D.1 == C.1) then acc else C :: acc

def next (L : List Code) : List Code := (L.flatMap extensions).foldl insertCode []

def level : Nat → List Code
  | 0 => [(1, [0])]
  | k + 1 => next (level k)

def isOdd (C : Code) : Bool := C.2.any (fun x => q x == 2)

/-- Masks of the odd codes and of the even codes, each list sorted. -/
def classify (L : List Code) : List Nat × List Nat :=
  (sortNat ((L.filter isOdd).map (·.1)), sortNat ((L.filter (fun C => !isOdd C)).map (·.1)))

/-- The 45 odd self-dual codes. The list was written by `lemma8_replay.py`, which finds the
codes by reduction modulo two, a different method from `level`. -/
def oddMasks : List Nat := [
  0x0000000000000000000000000000000000000000000000000000aaaa00005555,
  0x0000000000000000000000000000000000000000000000004444111144441111,
  0x0000000000000000000000000000f0f000000000000000000000000000000f0f,
  0x0000000000000000000005050000a0a000000000000000000000a0a000000505,
  0x000000000000000000000a0a00000505000000000000000000000a0a00000505,
  0x000000000000000000000a0a0000a0a000000000000000000000505000000505,
  0x00000000000000000000505000000a0a00000000000000000000a0a000000505,
  0x0000000000000000000050500000505000000000000000000000050500000505,
  0x000000000000000000005a5a000000000000000000000000000000000000a5a5,
  0x00000000000000000000a0a000005050000000000000000000000a0a00000505,
  0x0000000000000000010140400101404000000000000000004040010140400101,
  0x0000000000000000040401010404010100000000000000000404010104040101,
  0x0000000000000000040440400404404000000000000000001010010110100101,
  0x0000000000000000101004041010040400000000000000004040010140400101,
  0x0000000000000000101010101010101000000000000000000101010101010101,
  0x0000000000000000141400001414000000000000000000000000414100004141,
  0x0000000000000000404010104040101000000000000000000404010104040101,
  0x0000000000000f00000000000000000f0000000000000f00000000000000000f,
  0x0000000021840000000084210000000021840000000000000000000000008421,
  0x0000000500000a0000000a00000000050000000500000a0000000a0000000005,
  0x0000000a000000050000000a000000050000000a000000050000000a00000005,
  0x0000000a00000a0000000500000000050000000a00000a000000050000000005,
  0x000005000000000a00000a0000000005000005000000000a00000a0000000005,
  0x0000050000000500000000050000000500000500000005000000000500000005,
  0x0000050a000000000000000000000a050000050a000000000000000000000a05,
  0x00000a00000005000000000a0000000500000a00000005000000000a00000005,
  0x0001040000010400040000010400000100010400000104000400000104000001,
  0x0004000100040001000400010004000100040001000400010004000100040001,
  0x0004040000040400010000010100000100040400000404000100000101000001,
  0x0020000220000200400004000040000400800008800008001000010000100001,
  0x0020080020000008001004001000000400800200800000020040010040000001,
  0x0080000280000200100004000010000400200008200008004000010000400001,
  0x0100000401000004040000010400000101000004010000040400000104000001,
  0x0100010001000100000100010001000101000100010001000001000100010001,
  0x0104000001040000000004010000040101040000010400000000040100000401,
  0x0104000080200000000004010000208080200000010400000000208000000401,
  0x0400010004000100000400010004000104000100040001000004000100040001,
  0x0401000020800000000004010000208020800000040100000000208000000401,
  0x2000000800200800001004001000000480000002008002000040010040000001,
  0x2080000001040000000004010000802001040000208000000000802000000401,
  0x8000000800800800004004004000000420000002002002000010010010000001,
  0x8000020000800002100004000010000420000800002000084000010000400001,
  0x8020000004010000000004010000802004010000802000000000802000000401,
  0x8020000020800000000004010000010420800000802000000000010400000401,
  0x8124000000000000000024810000000000000000812400000000000000002481]

/-- The 22 even self-dual codes (the bosonic boundaries), same source. -/
def evenMasks : List Nat := [
  0x000000000000000000000000000000000000000000000000000000000000ffff,
  0x0000000000000000000000000000000000000000000000000000555500005555,
  0x0000000000000000000000000000000000000000000000001111111111111111,
  0x00000000000000000000000000000f0f00000000000000000000000000000f0f,
  0x0000000000000000000005050000050500000000000000000000050500000505,
  0x00000000000000000000a0a000000a0a00000000000000000000505000000505,
  0x00000000000000000000a5a5000000000000000000000000000000000000a5a5,
  0x0000000000000000010101010101010100000000000000000101010101010101,
  0x0000000000000000404004044040040400000000000000001010010110100101,
  0x0000000000000000414100004141000000000000000000000000414100004141,
  0x000000000000000f000000000000000f000000000000000f000000000000000f,
  0x0000000084210000000084210000000084210000000000000000000000008421,
  0x0000000500000005000000050000000500000005000000050000000500000005,
  0x00000a000000000a000005000000000500000a000000000a0000050000000005,
  0x00000a05000000000000000000000a0500000a05000000000000000000000a05,
  0x0001000100010001000100010001000100010001000100010001000100010001,
  0x0080080080000008004004004000000400200200200000020010010010000001,
  0x0400000404000004010000010100000104000004040000040100000101000001,
  0x0401000004010000000004010000040104010000040100000000040100000401,
  0x2000020000200002400004000040000480000800008000081000010000100001,
  0x2080000080200000000004010000010480200000208000000000010400000401,
  0x2481000000000000000024810000000000000000248100000000000000002481]

/-- **The enumeration.** The chain search finds 67 self-dual codes; 45 are odd, 22 even; and the
two lists are exactly the lists written by the second method. -/
theorem enumeration : classify (level 4) = (oddMasks, evenMasks) := by decide +kernel

theorem counts : oddMasks.length = 45 ∧ evenMasks.length = 22 := by decide +kernel

def oddCodes : List Code := oddMasks.map (fun m => (m, elems m))
def evenCodes : List Code := evenMasks.map (fun m => (m, elems m))

/-- Direct check on the listed codes: order 16, closed under addition, `β = 0` on all pairs. -/
def isSelfDual (C : Code) : Bool :=
  C.2.length == 16 && mem C 0 &&
    C.2.all (fun x => C.2.all (fun y => mem C (addW x y) && beta x y == 0))

theorem listed_codes_self_dual :
    (oddCodes ++ evenCodes).all isSelfDual = true ∧ oddCodes.all isOdd = true ∧
    evenCodes.all (fun C => !isOdd C) = true := by decide +kernel

/-! ## Residue rank (eq. (A.1)): 9 codes of rank 1, 36 of rank 2 -/

/-- `r = dim (C mod 2)`. The words of `C` with `2x = 0` are `2·U^⊥`, of order `2^(4−r)`. -/
def rk (C : Code) : Nat := 4 - Nat.log2 ((C.2.filter (fun x => addW x x == 0)).length)

theorem rank_counts :
    (oddCodes.filter (fun C => rk C == 1)).length = 9 ∧
    (oddCodes.filter (fun C => rk C == 2)).length = 36 := by decide +kernel

/-! ## The block-monomial group `G₂` (order 32) and its nine orbits (Theorem 3.2) -/

/-- `(p, s₁, s₂, n₁, n₂)`: exchange the two blocks, exchange `a ↔ b` in block 1 and in block 2,
negate block 1 and block 2. -/
def act (g : Bool × Bool × Bool × Bool × Bool) (x : Nat) : Nat :=
  let a1 := if g.2.1 then dig x 2 else dig x 0
  let b1 := if g.2.1 then dig x 0 else dig x 2
  let a2 := if g.2.2.1 then dig x 3 else dig x 1
  let b2 := if g.2.2.1 then dig x 1 else dig x 3
  let a1 := if g.2.2.2.1 then 4 - a1 else a1
  let b1 := if g.2.2.2.1 then 4 - b1 else b1
  let a2 := if g.2.2.2.2 then 4 - a2 else a2
  let b2 := if g.2.2.2.2 then 4 - b2 else b2
  if g.1 then w a2 a1 b2 b1 else w a1 a2 b1 b2

def bools : List Bool := [false, true]
def G : List (Bool × Bool × Bool × Bool × Bool) :=
  bools.flatMap fun p => bools.flatMap fun s1 => bools.flatMap fun s2 =>
    bools.flatMap fun n1 => bools.map fun n2 => (p, s1, s2, n1, n2)

theorem group_preserves_q :
    G.length = 32 ∧ G.all (fun g => (List.range 256).all (fun x => q (act g x) == q x)) = true := by
  decide +kernel

def image (g : Bool × Bool × Bool × Bool × Bool) (C : Code) : Nat := maskOf (C.2.map (act g))
def orbit (C : Code) : List Nat := dedupNat (G.map (fun g => image g C))
def canon (C : Code) : Nat := (orbit C).foldl Nat.min (2 ^ 256)

/-- **Nine orbits**, of sizes 1, 4, 4, 4, 4, 4, 8, 8, 8 (sum 45). -/
theorem nine_orbits :
    oddCodes.all (fun C => (orbit C).all oddMasks.contains) = true ∧
    sortNat ((oddCodes.filter (fun C => canon C == C.1)).map (fun C => (orbit C).length))
      = [1, 4, 4, 4, 4, 4, 8, 8, 8] := by decide +kernel

/-- The subgroup generated by a list of words. -/
def span (gens : List Nat) : Code :=
  let es := gens.foldl (fun es g => dedupNat (es ++ es.map (addW g) ++ es.map (addW (addW g g)) ++
    es.map (addW (addW g (addW g g))))) [0]
  (maskOf es, es)

/-- Table 3 of arXiv:2612.06187v1: generators and orbit size, rows
`F₀|M₀, F₀|M₁, F₁|M₁, F₁|M₂, F₂|M₀, F₂|M₁, M₀|T, M₁|T, M₂|T`. -/
def table3 : List (List Nat × Nat) := [
  ([w 0 0 0 1, w 2 0 1 0], 8), ([w 0 0 1 1, w 2 2 0 1], 4), ([w 0 0 1 1, w 1 3 0 2], 8),
  ([w 0 2 1 1, w 1 3 0 2], 4), ([w 0 2 1 0, w 2 0 1 1], 8), ([w 0 2 0 1, w 2 0 1 0], 4),
  ([w 2 0 1 0, w 0 0 0 2, w 0 2 0 0], 4), ([w 0 2 1 1, w 0 0 0 2, w 2 2 0 0], 4),
  ([w 1 1 1 1, w 0 0 2 2, w 0 2 0 2], 1)]

/-- The nine published representatives are odd self-dual codes in nine different orbits, with
the published orbit sizes. -/
theorem table3_checked :
    table3.all (fun t => oddMasks.contains (span t.1).1 && (orbit (span t.1)).length == t.2) = true ∧
    (dedupNat (table3.map (fun t => canon (span t.1)))).length = 9 := by decide +kernel

/-- GTVW is row `M₂|T`; Enriques is row `F₁|M₁` (Proposition 4.3, Theorem 5.3). -/
def gtvw : Code := span [w 1 1 1 1, w 0 0 2 2, w 0 2 0 2]
def enriques : Code := span [w 0 0 1 1, w 1 3 0 2]
def enriquesOrbit : List Code := (orbit enriques).map (fun m => (m, elems m))

/-- Theorem 4.1 at two blocks: a left weight-3/2 field is a word `(a,a)`, a right one `(a,−a)`,
with `a = (1, ±1)`. -/
def leftFull (C : Code) : Bool := mem C (w 1 1 1 1) || mem C (w 1 3 1 3)
def rightFull (C : Code) : Bool := mem C (w 1 1 3 3) || mem C (w 1 3 3 1)

/-- **Two supersymmetric orbits** (Theorem 4.2): a code has the left matching exactly when it has
the right one, and exactly when it is GTVW (1 code) or an Enriques code (8 codes). -/
theorem supersymmetric_codes :
    (orbit gtvw).length = 1 ∧ (orbit enriques).length = 8 ∧
    oddCodes.all (fun C => leftFull C == rightFull C &&
      leftFull C == ((orbit gtvw).contains C.1 || (orbit enriques).contains C.1)) = true := by
  decide +kernel

/-! ## Each odd code has two even neighbours (Proposition 3.1) -/

/-- `|C ∩ D|`. -/
def inter (C D : Code) : Nat := (C.2.filter (mem D)).length

theorem even_neighbours :
    oddCodes.all (fun C => (evenCodes.filter (fun B => inter C B == 8)).length == 2) = true ∧
    (evenCodes.map (fun B => (evenCodes.filter (fun B' => inter B B' == 8)).length)).foldl
      (· + ·) 0 = 2 * 45 := by decide +kernel

/-! ## The residual theory is the same for all 45 codes

`K` = the even part of `C`. `K^⊥/K` has four labels, every one of order two; `q` is 0 on `K`,
2 on `ψ = C ∖ K`, and 0 on the other two cosets. So no datum of `(K^⊥/K, q, ψ)` separates two
codes. -/

def residualOK (C : Code) : Bool :=
  let K := C.2.filter (fun x => q x == 0)
  let Kp := (List.range 256).filter (fun x => K.all (fun k => beta x k == 0))
  K.length == 8 && Kp.length == 32 && Kp.all (fun x => K.contains (addW x x)) &&
    Kp.filter (fun x => q x == 2) == C.2.filter (fun x => q x == 2) &&
    (Kp.filter (fun x => q x == 0)).length == 24

theorem residual_theory_constant : oddCodes.all residualOK = true := by decide +kernel

/-! ## Two boundaries in the fixed module: `|C ∩ D|` -/

def pairsAt (m : Nat) : Nat :=
  (oddCodes.map (fun C => (oddCodes.filter (fun D => inter C D == m)).length)).foldl (· + ·) 0

/-- **The 2025 ordered pairs** by `|C ∩ D| = 1, 2, 4, 8, 16`. -/
theorem pair_histogram : [1, 2, 4, 8, 16].map pairsAt = [432, 720, 612, 216, 45] := by
  decide +kernel

/-- The words of `C` orthogonal to all of `D` are exactly `C ∩ D`. So `β` pairs `C/I` with `D/I`
perfectly, `I = C ∩ D`, and both quotients have order `16/|I|`. -/
theorem pairing_is_perfect :
    oddCodes.all (fun C => oddCodes.all (fun D =>
      C.2.filter (fun c => D.2.all (fun e => beta c e == 0)) == C.2.filter (mem D))) = true := by
  decide +kernel

/-- Each Enriques code meets GTVW in 8 words; it meets the 8 Enriques codes in
4 (six times), 8 (once), 16 (itself). -/
theorem gtvw_enriques_pairs :
    enriquesOrbit.all (fun E => inter E gtvw == 8 &&
      sortNat (enriquesOrbit.map (inter E)) == [4, 4, 4, 4, 4, 4, 8, 16]) = true := by
  decide +kernel

/-- `I = GTVW ∩ Enriques` for the two published representatives. -/
def I : List Nat := gtvw.2.filter (mem enriques)

/-- `I = ⟨1313, 0022⟩` (§5.1), of order 8, with `q = 0` on four words and `q = 2` on four. -/
theorem common_subgroup :
    maskOf I = (span [w 1 3 1 3, w 0 0 2 2]).1 ∧ I.length = 8 ∧
    (I.filter (fun x => q x == 0)).length = 4 ∧ (I.filter (fun x => q x == 2)).length = 4 := by
  decide +kernel

/-- **The pair of labels.** `x = 0011` is in Enriques and not in GTVW; `z = 0202` is in GTVW and
not in Enriques; `β(x,z) = 2`, which is the phase `−1`; and the words of each code that `β`
pairs to 0 with the other label are exactly `I`. So each quotient has two labels and the two
non-trivial labels anticommute. -/
theorem anticommuting_pair :
    mem enriques (w 0 0 1 1) = true ∧ mem gtvw (w 0 0 1 1) = false ∧
    mem gtvw (w 0 2 0 2) = true ∧ mem enriques (w 0 2 0 2) = false ∧
    beta (w 0 0 1 1) (w 0 2 0 2) = 2 ∧
    gtvw.2.filter (fun c => beta (w 0 0 1 1) c == 0) = I ∧
    maskOf (enriques.2.filter (fun c => beta (w 0 2 0 2) c == 0)) = maskOf I := by decide +kernel

/-! ## The Ramond sector: same count, and a sign

`ν_C` is a word with `2ν = 0` and `β(ν,c) = q(c)` on `C` (eq. (2.6)–(2.8) and Prop. 3.1(a)). The
Ramond labels of `C` are `C + ν_C`; the label `c + ν_C` has parity `q(c)/2`. A common Ramond
label of `C` and `D` counts `+1` if its two parities agree and `−1` if not. -/

def twos : List Nat := (List.range 256).filter (fun v => addW v v == 0)
def isShift (C : Code) (v : Nat) : Bool := C.2.all (fun c => beta v c == q c)
def shift (C : Code) : Nat := (twos.filter (isShift C)).headD 0

/-- (number of common Ramond labels with equal parities, number with unequal parities). -/
def rCountWith (nC nD : Nat) (C D : Code) : Nat × Nat :=
  C.2.foldl (fun acc c =>
    let e := addW (addW c nC) nD
    if mem D e then (if q c == q e then (acc.1 + 1, acc.2) else (acc.1, acc.2 + 1)) else acc) (0, 0)
def rCount (C D : Code) : Nat × Nat := rCountWith (shift C) (shift D) C D

/-- Every odd code has a shift, with `q(ν) = 0`. Any two shifts of `C` differ by a word of `C`
with `q = 0`, so the count below does not depend on the choice. -/
theorem shifts_exist :
    oddCodes.all (fun C => isShift C (shift C) && q (shift C) == 0 &&
      (twos.filter (isShift C)).all (fun v =>
        mem C (addW v (shift C)) && q (addW v (shift C)) == 0)) = true := by decide +kernel

/-- **Ramond count and sign, all 2025 pairs.** The common Ramond labels number `|C ∩ D|`, all
with the same relative parity, and the parity is odd exactly when
`rank C + rank D + log₂|C ∩ D|` is odd. -/
theorem ramond_rule :
    oddCodes.all (fun C => oddCodes.all (fun D =>
      let r := rCount C D
      let i := inter C D
      ((r.1 == i && r.2 == 0) || (r.1 == 0 && r.2 == i)) &&
        ((r.2 != 0) == ((rk C + rk D + Nat.log2 i) % 2 == 1)))) = true := by decide +kernel

def negativeAt (m : Nat) : Nat :=
  (oddCodes.map (fun C => (oddCodes.filter (fun D =>
    inter C D == m && (rCount C D).2 != 0)).length)).foldl (· + ·) 0

/-- 432 of the 2025 ordered pairs have the odd sign. -/
theorem negative_histogram : [1, 2, 4, 8, 16].map negativeAt = [0, 288, 72, 72, 0] := by
  decide +kernel

/-- **The sign separates what the count ties.** From an Enriques code, GTVW and one other
Enriques code both give 8. The first has sign `+`, the second sign `−`. -/
theorem sign_breaks_tie :
    enriquesOrbit.all (fun E => rCount E gtvw == (8, 0) && rCount gtvw E == (8, 0) &&
      (enriquesOrbit.filter (fun E' => inter E E' == 8)).all (fun E' => rCount E E' == (0, 8)))
      = true := by decide +kernel

end Obelisk.Lemma8

#print axioms Obelisk.Lemma8.beta_is_polarization
#print axioms Obelisk.Lemma8.enumeration
#print axioms Obelisk.Lemma8.counts
#print axioms Obelisk.Lemma8.listed_codes_self_dual
#print axioms Obelisk.Lemma8.rank_counts
#print axioms Obelisk.Lemma8.group_preserves_q
#print axioms Obelisk.Lemma8.nine_orbits
#print axioms Obelisk.Lemma8.table3_checked
#print axioms Obelisk.Lemma8.supersymmetric_codes
#print axioms Obelisk.Lemma8.even_neighbours
#print axioms Obelisk.Lemma8.residual_theory_constant
#print axioms Obelisk.Lemma8.pair_histogram
#print axioms Obelisk.Lemma8.pairing_is_perfect
#print axioms Obelisk.Lemma8.gtvw_enriques_pairs
#print axioms Obelisk.Lemma8.common_subgroup
#print axioms Obelisk.Lemma8.anticommuting_pair
#print axioms Obelisk.Lemma8.shifts_exist
#print axioms Obelisk.Lemma8.ramond_rule
#print axioms Obelisk.Lemma8.negative_histogram
#print axioms Obelisk.Lemma8.sign_breaks_tie
