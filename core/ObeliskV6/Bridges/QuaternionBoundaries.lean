import ObeliskV6.Bridges.QuaternionFourClass

/-!
# Join: two boundaries no abelian probe tells apart, and the twist that glues them

Lean core only. Builds on `Bridges.QuaternionClass` (`β = [x ∪ x ∪ y / 2] ∈ H³(Q₈; ℚ/ℤ)`, nonzero
and zero on every abelian subgroup) and `Bridges.QuaternionFourClass` (`ω = β ∪ a` on
`G = Q₈ × ℤ/2`, the abelian-blind class of `H⁴`).

**Boundaries.** A gapped boundary of the `3+1`D Dijkgraaf–Witten theory `Z(2Vect^π_G)` of
subgroup type is a pair `(H, ψ)`: a subgroup `H` and a 3-cochain with `δψ = π|_H` (the algebra
`Vect^ψ_H` in `2Vect^π_G`; Xu, arXiv:2411.13367, Cor. 5.12, the case `A = Vect`). An abelian
probe of `(H, ψ)` is the restriction `(A, ψ|_A)` to an abelian `A ≤ H`.

**The pair.** For `H = Q₈` the labels `ψ = 0` and `ψ = β` restrict to the same thing on every
abelian `A` (`QuaternionClass.abelian_blind`). With no twist they are different boundaries: the
pairing of the two boundary states on `N = S³/Q₈` (a sum over the `28` homomorphisms
`Q₈ → Q₈`, `homs_length`, of `β` evaluated on the image of the fundamental class) is
`56` for `(Q₈, 0)` against itself and `−40` for `(Q₈, 0)` against `(Q₈, β)`
(`untwisted_pairings`; `Σ β = 4 − 24 = −20`, `sum_beta`: the `24` automorphisms give `−1`,
the `4` homomorphisms with abelian image give `+1`, `abelian_image_trivial`).

**The twist glues them.** In `Q₈ × ℤ/2` the element `t` is central, and moving a boundary
`(H, ψ)` by `t` changes `ψ` by the slant product `i_t ω` restricted to `H`. On each of the four
subgroups `H_φ = {(q, φ(q))}` isomorphic to `Q₈` (one for each character `φ`), `i_t ω` is
`x ∪ x ∪ y` mod `2` as a cochain (`slant_om`): it is `β`. So with the twist `ω` the boundaries
`(H_φ, ψ)` and `(H_φ, ψ + β)` are the same, and their pairing is `8` in both cases
(`twisted_pairings`). The rule that `t` moves `ψ` by `i_t ω` is cited as a hypothesis: no
theorem states it for 2-categories (the `1`-categorical analogue is the base-point correction
`T_a` of Lin–Wang–Zheng, arXiv:2611.40806, Prop. 2.2; the twists `τ_g(π)` appear in Xu,
Ex. 2.31). The boundary pairing formula is also a reading, not a theorem here.

**Controls** (`slant_pairings`). With no twist the slant is `0` on all four `H_φ`. With the
abelian-detected class `x ∪ a³` the slant pairs to `0` on `H₀`, `H_x` and to `−9/2` (nonzero
mod `ℤ`) on `H_y`, `H_{x+y}`. `ω` gives `−3/2` on all four.
Exact computation: `research/abelian-blind-twist/boundaries.py`.
-/
namespace ObeliskV6.Bridges.QuaternionBoundaries

open ObeliskV6.Bridges.QuaternionClass (Q mul x y c3 cyc pair3 half)
open ObeliskV6.Bridges.QuaternionFourClass (G om xa3 tt)

/-! ## The homomorphisms `Q₈ → Q₈` -/

/-- The map `Q₈ → Q₈` with `i ↦ a`, `j ↦ b`, extended by words. -/
def ext (p : Q × Q) (q : Q) : Q :=
  let k := mul p.1 p.2
  let m := mul p.1 p.1
  match q.val with
  | 0 => 0 | 1 => p.1 | 2 => p.2 | 3 => k
  | 4 => m | 5 => mul m p.1 | 6 => mul m p.2 | _ => mul m k

/-- `ext p` is a homomorphism. -/
def isHom (p : Q × Q) : Bool :=
  (List.finRange 8).all fun g => (List.finRange 8).all fun h =>
    ext p (mul g h) == mul (ext p g) (ext p h)

/-- All homomorphisms `Q₈ → Q₈`, by the images of `i` and `j`. -/
def homs : List (Q × Q) :=
  ((List.finRange 8).flatMap fun a => (List.finRange 8).map fun b => (a, b)).filter isHom

theorem homs_length : homs.length = 28 := by decide +kernel

/-- `β` on the image of the fundamental class of `S³/Q₈` under `ext p`. -/
def bval (p : Q × Q) : Rat := pair3 (half fun g h k => c3 (ext p g) (ext p h) (ext p k)) cyc

/-- The phase `exp(2πi · bval) = ±1`. -/
def bsign (p : Q × Q) : Int := if (bval p).den = 1 then 1 else -1

theorem sum_beta : (homs.map bsign).sum = -20 := by decide +kernel

/-- Every homomorphism with abelian image has `β = +1`. -/
theorem abelian_image_trivial : homs.all (fun p =>
    !(mul p.1 p.2 == mul p.2 p.1) || bsign p == 1) = true := by decide +kernel

/-- The pairing of the boundary states with labels `s₁`, `s₂` on `S³/Q₈`, summed over the two
reductions `1, t` (both fix `H` and every homomorphism, `t` being central); `Ω` is the phase that
`t` carries. -/
def pairing (s₁ s₂ Ω : Q × Q → Int) : Int :=
  (homs.map fun p => s₁ p * s₂ p + s₁ p * s₂ p * Ω p).sum

/-- **No twist: `⟨B₀|B₀⟩ = 56`, `⟨B₀|B_β⟩ = −40`.** -/
theorem untwisted_pairings :
    pairing (fun _ => 1) (fun _ => 1) (fun _ => 1) = 56 ∧
    pairing (fun _ => 1) bsign (fun _ => 1) = -40 := by decide +kernel

/-- **Twist `ω` (`t` carries `β`): both pairings are `8`.** -/
theorem twisted_pairings :
    pairing (fun _ => 1) (fun _ => 1) bsign = 8 ∧ pairing (fun _ => 1) bsign bsign = 8 := by
  decide +kernel

/-! ## The slant of `ω` along `t` -/

/-- The four characters of `Q₈`: `0, x, y, x + y`. -/
def chi (c : Fin 4) (q : Q) : Nat :=
  match c.val with
  | 0 => 0 | 1 => x q | 2 => y q | _ => (x q + y q) % 2

theorem chi_le (c : Fin 4) (q : Q) : chi c q ≤ 1 := by revert c q; decide

/-- `H_φ = {(q, φ(q))}` inside `G`. -/
def emb (c : Fin 4) (q : Q) : G :=
  ⟨8 * chi c q + q.val, by have := chi_le c q; have := q.isLt; omega⟩

/-- The slant product along `t`, mod `2` (signs dropped). -/
def slant (w : G → G → G → G → Nat) (p q r : G) : Nat :=
  w tt p q r + w p tt q r + w p q tt r + w p q r tt

/-- **On each `H_φ`, `i_t ω = x ∪ x ∪ y` mod `2`: the slant of `ω` along `t` is `β`.** -/
theorem slant_om : ∀ c : Fin 4, ∀ p q r : Q,
    slant om (emb c p) (emb c q) (emb c r) % 2 = c3 p q r % 2 := by decide +kernel

/-- The slant on `H_φ`, paired with `cyc`. -/
def slantPair (w : G → G → G → G → Nat) (c : Fin 4) : Rat :=
  pair3 (half fun p q r => slant w (emb c p) (emb c q) (emb c r)) cyc

/-- **The slant pairings: `ω` gives `−3/2` on all four `H_φ`; the null twist `0`; the
abelian-detected `x ∪ a³` gives `0, 0, −9/2, −9/2`.** -/
theorem slant_pairings :
    [slantPair om 0, slantPair om 1, slantPair om 2, slantPair om 3] =
      [-3 / 2, -3 / 2, -3 / 2, -3 / 2] ∧
    [slantPair (fun _ _ _ _ => 0) 0, slantPair (fun _ _ _ _ => 0) 1,
      slantPair (fun _ _ _ _ => 0) 2, slantPair (fun _ _ _ _ => 0) 3] = [0, 0, 0, 0] ∧
    [slantPair xa3 0, slantPair xa3 1, slantPair xa3 2, slantPair xa3 3] =
      [0, 0, -9 / 2, -9 / 2] := by
  decide +kernel

end ObeliskV6.Bridges.QuaternionBoundaries
