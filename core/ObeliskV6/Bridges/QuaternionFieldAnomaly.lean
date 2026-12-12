import ObeliskV6.Bridges.QuaternionDomainWall

/-!
# Join: the finite-group anomaly `β` on `Q₈` expressed through the `[2], [t]` dictionary

Lean core only. Joins the field side (`Cited.QuaternionEmbedding`: over `𝔽₁₁(t)` the obstruction
`(2,t) + (2,2) + (t,t)` vanishes, so `k(√2, √t)` lies in a Galois extension `L/k` with group `Q₈`)
to the boundary anomaly `β = [x ∪ x ∪ y / 2]` of `Bridges.QuaternionClass`.

**The dictionary** (the stated choice of this join). On `Gal(L/k) = Q₈` the two characters cut out
the quadratic subfields: `x ↔ [t]` (`k(√t)`) and `y ↔ [2]` (`k(√2)`). A cup of two characters is a
quaternion symbol: `x ∪ x ↔ (t, t)`, `x ∪ y ↔ (t, 2)`, `y ∪ y ↔ (2, 2)`.

**The obstruction dies on the Galois group** (`w2_dies`). The obstruction class
`x ∪ x + x ∪ y + y ∪ y` (`↔ (t,t) + (t,2) + (2,2)`, `ConeSign.w2_tangent`'s `w₂`) is the coboundary
mod `2` of the explicit 1-cochain `s` (`s = 1` on `i, j, k, −1`): the extension `L` exists exactly
because this class dies.

**`β` in symbols** (`beta_symbols`). Hence, mod `2` and up to the coboundary of `s ∪ y`,
`x ∪ x ∪ y = (x ∪ y + y ∪ y) ∪ y`: the boundary anomaly is
`β = ((2, t) + (2, 2)) ∪ [2]`, the quaternion algebra `(2, t)` (with the split constant `(2, 2)`,
`constant_split`) cupped with the square class `[2]`. `x` does not lift to a homomorphism `Q₈ → ℤ/4` (`Q₈`
abelianizes to `(ℤ/2)²`); `x ∪ x = Sq¹ x` is the Bockstein of `x`, the carry of its `{0,1}`-valued
cochain lift, nonzero exactly because no such lift is a homomorphism. With `w2_dies`, `x ∪ x`
equals `x ∪ y + y ∪ y` on `Q₈`: the extension class of `Q₈ → (ℤ/2)²` read along the characters.
This is the untwisted twin of `Bridges.KummerAnomaly`'s `α ∪ W` (the Kummer carry cupped with a
character).
* `symbol_class_nonzero`: `((x ∪ y + y ∪ y) ∪ y)/2` is not a coboundary over `ℚ/ℤ` on the
  **finite group** `Q₈` (it pairs to a non-integer with the explicit closed group-homology 3-cycle
  `QuaternionClass.cyc`; identifying `cyc` with the geometric fundamental class of `S³/Q₈` is
  standard topology, not formalised here).

**Cohomology caveat (`H³(Q₈)` vs `H³(𝔽₁₁(t))`).** The nonzero class `β` lives in the
**finite-group cohomology** `H³(Q₈, ℚ/ℤ)`. Over the global function field `k = 𝔽₁₁(t)`, the
2-cohomological dimension is `cd₂(k) = 2`, so `H³(k, ℤ/2) = 0`: the inflation map
`q* : H³(Q₈, ℤ/2) → H³(k, ℤ/2)` along `G_k ↠ Q₈` sends `β` to `0` (and similarly the quaternion
symbol `(2, 2)` splits over `k` even though `y ∪ y ≠ 0` in `H²(Q₈, ℤ/2)`). Thus `β` is a
nontrivial finite-group class on the Galois quotient `Q₈`, **not** a nonzero degree-3 arithmetic
symbol in `H³(k, ℤ/2)`.

So, with the field's `Q₈`-extension (Witt, from the vanishing of the obstruction), `β` lives on
the finite quotient `Q₈` with the dictionary `x ↔ [t]`, `y ↔ [2]`. With `QuaternionDomainWall.forced_twist`, `ω` on `Q₈ × ⟨nappe⟩` follows
from `β`. The choices left are naming the nappe as a group factor (`Bridges.NappeChoice`) and the
dictionary `x ↔ [t]`, `y ↔ [2]`. Exchanging the dictionary is the automorphism `i ↔ j` of `Q₈`; by
`Bridges.DictionaryForced`, the forced sign homomorphism on `k[√(−det), √(−1)]` is `y ↔ [−1]`, and
the name `y ↔ [2]` is that same homomorphism only when `−1 = 2 s²` (which does not occur over `ℚ`).
Over `𝔽₁₁` and every characteristic-`11` field extension including `k = 𝔽₁₁(t)`, `−1 = 2 · 4²`, so
`[2] = [−1]` mod squares and `y ↔ [2]` coincides identically with `Bridges.DictionaryForced`'s
forced `y ↔ [−1]` (`Bridges.QuaternionFieldDictionaryJoin`).
-/
namespace ObeliskV6.Bridges.QuaternionFieldAnomaly

open ObeliskV6.Cited.QuaternionEmbedding
open ObeliskV6.Bridges.QuaternionClass (Q mul x y c3 cyc pair3 half bd one posPart negc
  not_coboundary_of δ2)

/-- The 1-cochain trivializing the obstruction on `Q₈`: `1` on `i, j, k, −1`. -/
def s (g : Q) : Nat := if g.val = 1 ∨ g.val = 2 ∨ g.val = 3 ∨ g.val = 4 then 1 else 0

/-- **The obstruction `x² + xy + y²` is `δs` mod `2` on `Q₈`.** -/
theorem w2_dies : ∀ g h : Q,
    (x g * x h + x g * y h + y g * y h + s h + s (mul g h) + s g) % 2 = 0 := by decide

/-- The symbol class `((t,2) + (2,2)) ∪ [2]`: `(x ∪ y + y ∪ y) ∪ y`. -/
def sym (g h k : Q) : Nat := (x g * y h + y g * y h) * y k

/-- `s ∪ y`. -/
def sy (g h : Q) : Nat := s g * y h

/-- **`x ∪ x ∪ y = (x ∪ y + y ∪ y) ∪ y + δ(s ∪ y)` mod `2`.** -/
theorem beta_symbols : ∀ g h k : Q,
    (c3 g h k + sym g h k + sy h k + sy (mul g h) k + sy g (mul h k) + sy g h) % 2 = 0 := by
  decide

/-- `(2, 2)` has square residues: under Faddeev it is split. -/
theorem constant_split : classSign [(1, 0, 1, 0)] = 1 := by decide

theorem sym_pairing : pair3 (half sym) cyc = -3 / 2 := by decide +kernel

/-- **The symbol class `((2,t) + (2,2)) ∪ [2] / 2` is not a coboundary in `H³(Q₈; ℚ/ℤ)`.** -/
theorem symbol_class_nonzero :
    ¬ ∃ η : Q → Q → Rat, ∀ g h k : Q, ∃ m : Int, half sym g h k - δ2 mul one η g h k = m :=
  not_coboundary_of mul one sym cyc QuaternionClass.cyc_closed fun M hM => by
    rw [sym_pairing] at hM
    have h2 : ((-3 : Int) : Rat) = ((2 * M : Int) : Rat) := by push_cast; grind
    have := Rat.intCast_inj.mp h2
    omega

end ObeliskV6.Bridges.QuaternionFieldAnomaly
