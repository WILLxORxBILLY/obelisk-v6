import ObeliskV6.Bridges.RelationalCoordinate
import ObeliskV6.Forms.Hermitian
import ObeliskV6.Cited.LocalTomography

/-!
# Join: of the spin factors, local tomography picks `n = 3`

Lean core only; the counts are closed by `decide`. Joins `Bridges.SpinFactor` (the spin factor
`V_n` of dimension `n + 1`) and `Bridges.RelationalCoordinate` (two real cells miss one
coordinate) to the local-tomography literature (`Cited.LocalTomography`).

**Header statement.** Of the real, complex and quaternionic spin factors (`n = 2, 3, 5`), with the
tensor composite of §2, only the complex one, `V_3`, whose strata are `3 + 1` Minkowski space
(`Bridges.LorentzCone`), is locally tomographic: the missing coordinates are `1, 0, 100`. That is
three exact counts, not a statement for every `n`.

**1. A formula in `k`, meaningful only where the algebra exists.** The number `famDim k N` is
the dimension of the `N × N` Hermitian matrices over an algebra of dimension `k` only where such an
algebra and matrix algebra exist: `k = 0, 1, 2, 4` (`n = 1, 2, 3, 5`). At `n = 4` or `n ≥ 6` there is
no such composite, and the composite of two spin factors is a different object (Barnum–Graydon–
Wilce); even at `n = 5`, `famDim 4 4 = 28` is not the composite (`136`, §2), since no composite can
hold fewer than the `36` local products. So the statements below are facts about a quadratic in
`k`, not about composites for every `n`. `V_n` is the `2 × 2` Hermitian matrices over an algebra
of dimension `k = n − 1` (`ℝ`, `ℂ`, `ℍ`: `n = 2, 3, 5`); the same family at size `N` has
dimension `famDim k N = N + k·N(N − 1)/2` (`famDim_two`: `n + 1` at `N = 2`). Two copies compose
to size `N = 4`. `family_iff`: `famDim k 4 = (famDim k 2)²` exactly when `k = 0` or `k = 2`;
`spin_family_iff`: for `n ≥ 1`, `famDim (n − 1) 4 = (n + 1)²` exactly when `n = 1` or `n = 3`;
`spin_family_iff_two`: for `n ≥ 2`, exactly when `n = 3`. `excess`: the composite minus the local
products is `2k − k²`: `1` at `ℝ` (the coordinate of `RelationalCoordinate`), `0` at `ℂ`, `−8`
at `ℍ` (the `4 × 4` quaternionic Hermitian matrices, dimension `28`, are too few to hold the
`36` local products).

**The boundary this draws** (`OPEN.md`, closed routes). "Spanned exactly when `n = 3`" is false
at `n = 1`: `V_1 = ℝ ⊕ ℝ` is the classical bit, and classical composites are locally tomographic
(`famDim 0 N = N`, `4 = 2²`). The true statement: among the spin factors with `n ≥ 2`, exactly
`n = 3`; the classical bit is the one other locally tomographic case, as in Hardy's `r = 1`.

**2. The tensor composite, counted exactly.** The composite of `ManyCells` is the Kronecker
product. A cell is a set of letters `I, X, Z, Y` (codes `0, 1, 2, 3`) with an antilinear map `J`;
its algebra is the Hermitian strings fixed by `J`, and the composite is the Hermitian strings on
both cells fixed by `J ⊗ J`. A Pauli string is sent to `± itself` (`conj_letters`,
`quaternion_letters` on single letters; the sign of a string is the product), so each count is a
count of signs.
* Real (`J = K`, complex conjugation; sign `−` on `Y`): `real_counts`: cell `3`, composite `10`,
  local products `9`, missing `1`: `RelationalCoordinate.strings_9_10`.
* Complex (no `J`): `complex_counts`: cell `4`, composite `16`, local `16`, missing `0`.
* Quaternionic (two letters per cell, `J = (Y ⊗ I)K`, `J² = −1`, `quaternion_J_sq`; sign `−` when
  the first letter is not `I` xor the second is `Y`): `quaternion_counts`: cell `6` (`V_5`),
  composite `136` (`= 6² + 10²`: the real symmetric `16 × 16` matrices, Barnum–Graydon–Wilce),
  local `36`, missing `100`.
In each case composite = `e² + o²`, local = `e²`, missing = `o²`, with `e`, `o` the counts of
fixed and sign-flipped strings on one cell: missing is zero exactly when no string of a cell is
flipped, the complex case. `engine/emergence/tomography.py` checks the three composites with the
full matrices: the span dimensions `10, 16, 136` and `9, 16, 36` by exact rank.

**What is cited, not proved** (`Cited.LocalTomography`): that local tomography with Jordan
systems and one qubit forces complex quantum theory (Barnum–Wilce), and the Bloch ball of
dimension three (Masanes–Müller); `tomography_picks_three` states the reduction: under the
Barnum–Wilce hypothesis the spin factor of a qubit is `V_3`. Two limits: the cited Prop is stated
on free propositions, so it carries no mathematics here; and in Barnum–Wilce "a qubit" is the
Jordan algebra of `2 × 2` complex Hermitian matrices, which is `V_3`, so the cited theorem assumes
one system is `V_3` and cannot pick `n = 3` out of the spin factors. The selection of `n = 3` in
this module is the three counts of §2.
-/
namespace ObeliskV6.Bridges.LocalTomography

/-! ## 1. The family count -/

/-- `dim H_N(𝔽)` with `dim 𝔽 = k`: `N + k·N(N − 1)/2`. -/
def famDim (k N : Nat) : Nat := N + k * (N * (N - 1) / 2)

theorem famDim_two (k : Nat) : famDim k 2 = k + 2 := by simp only [famDim]; omega

theorem famDim_four (k : Nat) : famDim k 4 = 6 * k + 4 := by simp only [famDim]; omega

theorem family_iff (k : Nat) : famDim k 4 = famDim k 2 * famDim k 2 ↔ k = 0 ∨ k = 2 := by
  rw [famDim_two, famDim_four]
  constructor
  · intro h
    rcases Nat.lt_or_ge k 3 with hk | hk
    · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> revert h <;> decide
    · have := Nat.mul_le_mul_right k hk
      have e : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      omega
  · rintro (rfl | rfl) <;> decide

/-- **For every `n`:** the spin factor `V_n` (`k = n − 1`) is locally tomographic in its family
exactly when `n = 1` or `n = 3`. -/
theorem spin_family_iff (n : Nat) (hn : 1 ≤ n) :
    famDim (n - 1) 4 = (n + 1) * (n + 1) ↔ n = 1 ∨ n = 3 := by
  have e : n + 1 = famDim (n - 1) 2 := by rw [famDim_two]; omega
  rw [e, family_iff]; omega

theorem spin_family_iff_two (n : Nat) (hn : 2 ≤ n) :
    famDim (n - 1) 4 = (n + 1) * (n + 1) ↔ n = 3 := by
  rw [spin_family_iff n (by omega)]; omega

/-- The composite minus the local products is `2k − k²`: `famDim k 4 + k² = (famDim k 2)² + 2k`. -/
theorem excess (k : Nat) : famDim k 4 + k * k = famDim k 2 * famDim k 2 + 2 * k := by
  rw [famDim_two, famDim_four]
  have e : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  omega

theorem excess_values :
    famDim 1 4 - famDim 1 2 * famDim 1 2 = 1 ∧ famDim 2 4 = famDim 2 2 * famDim 2 2 ∧
      famDim 4 2 * famDim 4 2 - famDim 4 4 = 8 ∧ famDim 4 4 = 28 ∧ famDim 4 2 = 6 := by decide

/-! ## 2. The tensor composite, counted -/

/-- The letters `I, X, Z, Y` as codes `0, 1, 2, 3`. -/
def letters : List Nat := [0, 1, 2, 3]

/-- Real cell: `J = K`; the sign of a letter is `−` exactly on `Y`. -/
def realOdd (l : Nat) : Bool := l == 3

/-- Quaternionic cell: two letters, `J = (Y ⊗ I)K`; the sign is `−` when the first letter is not
`I`, xor the second is `Y`. -/
def quatOdd (p : Nat × Nat) : Bool := (p.1 != 0) ^^ (p.2 == 3)

def quatCell : List (Nat × Nat) := letters.flatMap fun a => letters.map fun b => (a, b)

/-- Counts for a cell with sign `odd` on `cell`: (cell algebra, composite, local, missing). -/
def counts {β : Type} (cell : List β) (odd : β → Bool) : Nat × Nat × Nat × Nat :=
  let pairs := cell.flatMap fun a => cell.map fun b => (a, b)
  ((cell.filter fun a => !odd a).length,
   (pairs.filter fun p => odd p.1 == odd p.2).length,
   (pairs.filter fun p => !odd p.1 && !odd p.2).length,
   (pairs.filter fun p => odd p.1 && odd p.2).length)

theorem real_counts : counts letters realOdd = (3, 10, 9, 1) := by decide

theorem complex_counts : counts letters (fun _ => false) = (4, 16, 16, 0) := by decide

theorem quaternion_counts : counts quatCell quatOdd = (6, 136, 36, 100) := by decide +kernel

/-- The real count is `RelationalCoordinate.strings_9_10`. -/
theorem real_is_strings_9_10 :
    (counts letters realOdd).2.2.1 = 9 ∧ (counts letters realOdd).2.1 = 10 ∧
      (RelationalCoordinate.strings2.filter fun s => RelationalCoordinate.yCount s = 0).length = 9 ∧
      (RelationalCoordinate.strings2.filter fun s => RelationalCoordinate.yCount s % 2 = 0).length
        = 10 := by
  refine ⟨by decide, by decide, RelationalCoordinate.strings_9_10.1,
    RelationalCoordinate.strings_9_10.2.1⟩

/-! ## The letter signs, from the matrices of `Forms.Hermitian` -/

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (conj)
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Hermitian

/-- Entrywise complex conjugation `K M K`. -/
def cj (M : MC) : MC := ⟨conj M.a, conj M.b, conj M.c, conj M.d⟩

def negM (M : MC) : MC := ⟨-M.a, -M.b, -M.c, -M.d⟩

/-- **Real sign.** `K` fixes `I, X, Z` and flips `Y`. -/
theorem conj_letters : cj Ic = Ic ∧ cj Xc = Xc ∧ cj Zc = Zc ∧ cj Yc = negM Yc := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [cj, negM, Ic, Xc, Zc, Yc, M2.mk.injEq] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [GQ.I] <;> grind

/-- **Quaternionic sign on the first letter.** `Y K` fixes `I` and flips `X, Z, Y`:
`Y σ̄ Y = −σ` for `σ ≠ I`. -/
theorem quaternion_letters :
    (Yc.mul (cj Ic)).mul Yc = Ic ∧ (Yc.mul (cj Xc)).mul Yc = negM Xc ∧
      (Yc.mul (cj Zc)).mul Yc = negM Zc ∧ (Yc.mul (cj Yc)).mul Yc = negM Yc := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [cj, negM, Ic, Xc, Zc, Yc, M2.mul, M2.mk.injEq] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [GQ.I] <;> grind

/-- **`J² = −1`.** `(Y K)(Y K) = Y Ȳ = −I`: the structure is quaternionic. -/
theorem quaternion_J_sq : Yc.mul (cj Yc) = negM Ic := by
  simp only [cj, negM, Ic, Yc, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [GQ.I] <;> grind

/-! ## The cited reduction -/

/-- **Local tomography picks `n = 3`.** Under Barnum–Wilce, with the systems the spin factors
whose qubit is `V_n`, a qubit system is complex quantum, whose spin factor has `n + 1 = 4`
(`famDim 2 2 = 4`); and among `n ≥ 2` that is the only one whose family count is tomographic. -/
theorem tomography_picks_three {Sys : Type} (isJordan lt hasQubit : Prop)
    (isComplexQuantum : Sys → Prop) (dimOf : Sys → Nat)
    (hBW : ObeliskV6.Cited.LocalTomography.JordanLocalTomography isJordan lt hasQubit
      isComplexQuantum)
    (hdim : ∀ s, isComplexQuantum s → dimOf s = famDim 2 2)
    (hJ : isJordan) (hL : lt) (hQ : hasQubit) (s : Sys) :
    dimOf s = 3 + 1 ∧ (famDim (3 - 1) 4 = (3 + 1) * (3 + 1)) := by
  refine ⟨by rw [hdim s (hBW hJ hL hQ s)]; decide, by decide⟩

end ObeliskV6.Bridges.LocalTomography
