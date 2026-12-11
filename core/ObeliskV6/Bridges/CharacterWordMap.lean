import ObeliskV6.Bridges.BoundaryCharacters
import ObeliskV6.Bridges.ConeQuaternionMemory
import ObeliskV6.Bridges.Games.LagrangianSquare
import ObeliskV6.Bridges.PortSquareClass
import ObeliskV6.Bridges.ToricGenerators

/-!
# Join: the boundary group's abelianization `ab` names the port-class words, the Bell Lagrangian, and the two-cell pairings

Lean core only, over `ℚ`. Joins `Bridges.BoundaryCharacters` (`ab : G → (ℤ/2)³`, `dot3`) on
`G = Q₈ × ⟨nappe⟩` to `Forms.SquareClass` (`PortSquareClass.tracelessPart`, `IsPort`, `IsSquare`),
`Bridges.MemoryHolonomy` / `Bridges.Information.MemoryInvariant` (`embed`, `inv`),
`Bridges.PairingGram` (`ncPairings`, `p₁`, `p₂`, `loops`, `gram`), and
`Bridges.Games.LagrangianSquare` (`bosonic`), closing area pairs `1–5`, `2–3`, `2–6`, `2–7`, `2–9`,
`5–6`, and `5–7`.

**The stated choice:** an element `g ∈ G` with `ab g = (a, b, c)` names the one-cell traceless word
`charWord g = anyonWord (b, a)` (`1 ↦ 0`, `i ↦ tX`, `j ↦ tZ`, `k ↦ tXZ`) and the diagonal two-cell
magic-square word `diagSquare g = pack (b, a) (b, a)` (`1 ↦ 0`, `i ↦ XX = 3`, `j ↦ ZZ = 12`,
`k ↦ (XZ)(XZ) = 15`).

**Proved.**
* `char_decides_ports` (`2–3`): for every `g ∈ G`, `(tracelessPart (charWord g).matrix).sq` is `+1`
  (two rational ports) iff `dot3 (true, true, false) (ab g) = true` (`i` and `j` cosets), `−1` (no
  rational port) iff `(ab g).1 = true ∧ (ab g).2.1 = true` (`k` coset), and `0` iff
  `(ab g).1 = false ∧ (ab g).2.1 = false`.
* `holonomy_trace_from_ab` (`2–9`), `char_memory_and_gram` (`2–6`, `2–7`): for `g, h ∈ G` on the
  involution cosets (`dot3 (true, true, false) (ab _) = true`), the holonomy trace of
  `embed ((charWord g).matrix · (charWord h).matrix)` is `2` when `(ab g).1 = (ab h).1` and `0` when
  `(ab g).1 ≠ (ab h).1`; in the distinct-coset case `g_corr = 0`, `𝓘 = 2`, and the three-cell Gram
  determinant vanishes (`d > 0`) iff `4/d²` is `4` or `𝓘(charWord g, charWord h)`.
* `diagSquare_hom_to_bell` (`1–5`): `diagSquare` is a homomorphism `(G, gmul) → ((ℤ/2)⁴, ^^^)` whose
  image on `[0, 2, 1, gmul 1 2]` is `[0, 3, 12, 15]`, a bosonic Lagrangian line in
  `LagrangianSquare.bosonic` (`graphOf idK`), with kernel `{g | (ab g).1 = false ∧ (ab g).2.1 = false}`
  of order `4`.
* `square_lines_memory` (`5–6`): cell-1 generators from the same product line `[0, 1, 2, 3]` commute
  (`inv = 0`), whereas taking `genX1` from row `[0, 1, 2, 3]` and `genZ1` from column `[0, 4, 8, 12]`
  gives cell-1 dualities `tX, tZ` with `inv tX.matrix tZ.matrix = 2`.
* `square_lagrangians_match_pairings` (`5–7`): on two cells (`ncPairings 4 = [p₁, p₂]`), the
  within-cell pairing `p₁` (`loops p₁ p₁ = 2`) matches the `4` local words of `[0, 1, 2, 3]` and
  `[0, 4, 8, 12]`, while the nested crossing pairing `p₂` (`loops p₁ p₂ = 1`) matches the Bell
  Lagrangian `[0, 3, 12, 15]`, whose `3` nonzero words all cross between cell 1 and cell 2.
-/

namespace ObeliskV6.Bridges.CharacterWordMap

open ObeliskV6.Cocycles.Z2xZ2 hiding G
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.SquareClass
open ObeliskV6.Bridges.PortSquareClass
open ObeliskV6.Bridges.QuaternionFourClass
open ObeliskV6.Bridges.BoundaryCharacters
open ObeliskV6.Bridges.SpinBoundary
open ObeliskV6.Bridges.Information.MemoryInvariant
open ObeliskV6.Bridges.Information.FoldedWall (graphOf idK)
open ObeliskV6.Bridges.SelfDualHolonomy (mat app mat_app)
open ObeliskV6.Bridges.MemoryHolonomy
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.ChannelMemory
open ObeliskV6.Bridges.ConeQuaternionMemory
open ObeliskV6.Bridges.Games.LagrangianSquare
open ObeliskV6.Bridges.ToricSquare
open ObeliskV6.Bridges.ToricGenerators
open ObeliskV6.Bridges.Information.AreaLaw (onFirst onSecond)

/-- The one-cell traceless word read off the Galois bits `(a, b)` of `ab g = (a, b, c)`. -/
def charWord (g : G) : Traceless :=
  anyonWord ((ab g).2.1, (ab g).1)

/-- The diagonal two-cell magic-square word `(b, a) ⊗ (b, a)` read off `ab g`. -/
def diagSquare (g : G) : Nat :=
  pack ((ab g).2.1, (ab g).1) ((ab g).2.1, (ab g).1)

private theorem tracelessPart_matrix_sq (A : Traceless) :
    (tracelessPart A.matrix).sq = A.sq := by
  simp only [tracelessPart, Traceless.matrix, T.sq, Traceless.sq]
  grind

/-- **Pair `2–3`:** the character bits of `ab g` decide the exact `SquareClass` square and port
existence of `charWord g`. -/
theorem char_decides_ports (g : G) :
    ((tracelessPart (charWord g).matrix).sq = 1 ↔ dot3 (true, true, false) (ab g) = true) ∧
      ((tracelessPart (charWord g).matrix).sq = -1 ↔
        ((ab g).1 = true ∧ (ab g).2.1 = true)) ∧
      ((tracelessPart (charWord g).matrix).sq = 0 ↔
        ((ab g).1 = false ∧ (ab g).2.1 = false)) ∧
      ((∃ u w : Rat, IsPort (tracelessPart (charWord g).matrix) u w) ↔
        ¬ ((ab g).1 = true ∧ (ab g).2.1 = true)) := by
  rw [port_iff_square _ (by decide), tracelessPart_matrix_sq]
  unfold charWord
  generalize ab g = t
  obtain ⟨a, b, c⟩ := t
  cases a <;> cases b <;> cases c <;>
    simp only [anyonWord, tX, tZ, tXZ, Traceless.sq, dot3, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    constructor
    · intro _; decide
    · intro _; exact ⟨0, by grind⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    constructor
    · intro _; decide
    · intro _; exact ⟨0, by grind⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    constructor
    · intro _; decide
    · intro _; exact ⟨1, by grind⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    constructor
    · intro _; decide
    · intro _; exact ⟨1, by grind⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    constructor
    · intro _; decide
    · intro _; exact ⟨1, by grind⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    constructor
    · intro _; decide
    · intro _; exact ⟨1, by grind⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    constructor
    · intro ⟨u, hu⟩; exfalso; exact rat_negative_not_square (-1) (by decide +kernel) ⟨u, by grind⟩
    · intro h; exfalso; exact h ⟨trivial, trivial⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    constructor
    · intro ⟨u, hu⟩; exfalso; exact rat_negative_not_square (-1) (by decide +kernel) ⟨u, by grind⟩
    · intro h; exfalso; exact h ⟨trivial, trivial⟩

/-- **Pair `2–9`:** on the involution cosets (`dot3 (true, true, false) (ab _) = true`), `ab` reads
the `SelfDualHolonomy` trace of `(charWord g) · (charWord h)` (`2` on equal cosets, `0` on opposite
cosets). -/
theorem holonomy_trace_from_ab (g h : G)
    (hg : dot3 (true, true, false) (ab g) = true)
    (hh : dot3 (true, true, false) (ab h) = true) :
    (mat (app (embed ((charWord g).matrix.mul (charWord h).matrix)))).a.re +
        (mat (app (embed ((charWord g).matrix.mul (charWord h).matrix)))).d.re =
      if (ab g).1 == (ab h).1 then 2 else 0 := by
  rw [mat_app]
  unfold charWord
  generalize h1 : ab g = tg at hg ⊢
  generalize h2 : ab h = th at hh ⊢
  obtain ⟨a1, b1, c1⟩ := tg
  obtain ⟨a2, b2, c2⟩ := th
  cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;> cases b2 <;> cases c2
  all_goals simp only [dot3, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.xor_true] at hg hh
  all_goals try contradiction
  all_goals
    simp only [anyonWord, tX, tZ, Traceless.matrix, M2.mul, embed,
      ObeliskV6.Forms.Gauss.GQ.ofRat, beq_self_eq_true, ite_true]
    try grind

/-- **Pairs `2–6` and `2–7`:** on distinct involution cosets of `G`, `𝓘(charWord g, charWord h) = 2`,
naming the Ising root `d² = 2` of the three-cell Gram determinant. -/
theorem char_memory_and_gram (g h : G) (d : Rat) (hd : 0 < d)
    (hg : dot3 (true, true, false) (ab g) = true)
    (hh : dot3 (true, true, false) (ab h) = true)
    (hne : (ab g).1 ≠ (ab h).1) :
    inv (charWord g).matrix (charWord h).matrix = 2 ∧
      (PairingGram.det (gram d (ncPairings 6)) = 0 ↔
        4 / d ^ 2 = 4 ∨ 4 / d ^ 2 = inv (charWord g).matrix (charWord h).matrix) := by
  have hinv : inv (charWord g).matrix (charWord h).matrix = 2 := by
    unfold charWord
    generalize ab g = tg at hg hne ⊢
    generalize ab h = th at hh hne ⊢
    obtain ⟨a1, b1, c1⟩ := tg
    obtain ⟨a2, b2, c2⟩ := th
    cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;> cases b2 <;> cases c2
    all_goals simp only [dot3, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.xor_true] at hg hh hne
    all_goals try contradiction
    all_goals
      first
      | exact q8_memory.2.1
      | exact q8_memory.2.2.1
  refine ⟨hinv, ?_⟩
  rw [hinv]
  exact three_cell_value d hd

/-- **Pair `1–5`:** `diagSquare : G → (ℤ/2)⁴` is a homomorphism onto the Bell bosonic Lagrangian
`[0, 3, 12, 15]` of the magic square, with kernel of order `4`. -/
theorem diagSquare_hom_to_bell :
    (∀ g h : G, diagSquare (gmul g h) = (diagSquare g ^^^ diagSquare h)) ∧
      [0, 2, 1, gmul 1 2].map diagSquare = [0, 3, 12, 15] ∧
      bosonic.contains [0, 3, 12, 15] = true ∧
      ((List.finRange 16).filter fun g : G => diagSquare g == 0).length = 4 := by
  decide +kernel

/-- **Pair `5–6`:** single-cell words on one product line of the magic square have `𝓘 = 0` (`[A, A] = 0`),
while the cell-1 generators `genZ1 ∈ [0, 1, 2, 3]` and `genX1 ∈ [0, 4, 8, 12]` of intersecting lines
have `𝓘 = 2`. -/
theorem square_lines_memory :
    bosonic.contains [0, 1, 2, 3] = true ∧
      bosonic.contains [0, 4, 8, 12] = true ∧
      ([0, 4, 8, 12] : List Nat).contains genX1 = true ∧
      ([0, 1, 2, 3] : List Nat).contains genZ1 = true ∧
      inv (anyonWord (k1 genX1)).matrix (anyonWord (k1 genX1)).matrix = 0 ∧
      inv (anyonWord (k1 genX1)).matrix (anyonWord (k1 genZ1)).matrix = 2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide, by decide, ?_, ?_⟩
  · simp only [genX1, pack_split, anyonWord_values, inv, comm, sub, trace, M2.mul]
    grind
  · simpa [genX1, genZ1, pack_split, anyonWord_values] using q8_memory.2.1

/-- **Pair `5–7`:** the two non-crossing pairings `[p₁, p₂]` of two cells match the local product
magic-square Lagrangians (`loops p₁ p₁ = 2`, `|onFirst| = |onSecond| = 2`) and the crossing Bell
Lagrangian `graphOf idK = [0, 3, 12, 15]` (`loops p₁ p₂ = 1`, `|onFirst| = |onSecond| = 1`). -/
theorem square_lagrangians_match_pairings :
    ncPairings 4 = [p₁, p₂] ∧
      graphOf idK = [0, 3, 12, 15] ∧
      bosonic.contains (graphOf idK) = true ∧
      loops p₁ p₁ = (onFirst [0, 1, 2, 3]).length ∧
      loops p₂ p₂ = (onFirst [0, 4, 8, 12]).length ∧
      loops p₁ p₂ = (onFirst (graphOf idK)).length ∧
      (onSecond (graphOf idK)).length = 1 := by
  decide +kernel

end ObeliskV6.Bridges.CharacterWordMap
