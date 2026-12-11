import ObeliskV6.Bridges.QuaternionBoundaries

/-!
# Join: boundaries with braided data that no abelian probe tells apart, under the twist

Lean core only. Builds on `Bridges.QuaternionBoundaries` (boundaries `(H, ψ)` of the `3+1`D
Dijkgraaf–Witten theory of `G = Q₈ × ℤ/2`; with the twist `ω` the pair `(Q₈, 0)`, `(Q₈, β)` is
glued by the central `t`).

**Boundaries with braided data.** In Xu's classification (arXiv:2411.13367, Cor. 5.12) a boundary
carries a non-degenerate braided fusion category `A` with an `H`-action and a `π|_H`-twisted
`H`-crossed extension. Take `H = Q₈` (any `H_φ`), `A` the toric code, and let `Q₈` act with
symmetry fractionalization of `e` of class `η ∈ H²(Q₈; ℤ/2)`, spanned by `x², xy, y²` (`eta`,
a cocycle mod `2`: `eta_cocycle`). `H⁴(Q₈; U(1)) = 0`, so there is no anomaly to match.

**No abelian probe sees `η`** (`eta_blind`). On each of `⟨i⟩, ⟨j⟩, ⟨k⟩` every `η` is the
coboundary mod `2` of `0` or of the sign bit `s` (the carry of `ℤ/4`).

**The twist does not glue them.** Moving a boundary by `t` changes the `H³` part by `β`
(`QuaternionBoundaries.slant_om`) and leaves `η` unchanged, so `(Q₈, TC, η ≠ 0)` and
`(Q₈, TC, 0)` stay different. This is a reading (that the move by `t` acts only on the `H³` part)
and is not proved here.

**The separating invariant** is the boundary pairing, with the toric-code weight
`W(φ) = Σ_a (−1)^{⟨a ∪ φ*η, [N]⟩}`, `a ∈ H¹(N; ℤ/2)` (`W`), and, with the twist, the
phase `β(φ)` in the `t`-sector:
* on `N = S³/Q₈` (`pairing_S3Q8`): untwisted, `224` for `η = 0` and `32` for each `η ≠ 0`;
  twisted, `32` for all four. `ω` hides `η` here: `1 + β` vanishes exactly on the homomorphisms where
  `η` pairs nontrivially.
* on `N = S³/Q₈ # S³/Q₈` (`pairing_connected_sum`), one reduction for both summands: untwisted
  `25088` against `512`; twisted `18944` against `512`. The connected sum separates the pair.
* control (`abelian_sector`): on the homomorphisms with abelian image the weight sum is `16` for
  every `η`.
Exact computation: `research/abelian-blind-twist/set_boundaries.py`. The pairing formula, with the
coupling `(−1)^{∫ a ∪ φ*η}`, is a reading.
-/
namespace ObeliskV6.Bridges.QuaternionSETBoundaries

open ObeliskV6.Bridges.QuaternionClass (Q mul x y cyc)
open ObeliskV6.Bridges.QuaternionBoundaries (homs ext bsign chi)

/-- The fractionalization classes `0, x², xy, y²` in `H²(Q₈; ℤ/2)`. -/
def eta (e : Fin 4) (g h : Q) : Nat :=
  match e.val with
  | 0 => 0 | 1 => x g * x h | 2 => x g * y h | _ => y g * y h

theorem eta_cocycle : ∀ e : Fin 4, ∀ g h k : Q,
    (eta e h k + eta e (mul g h) k + eta e g (mul h k) + eta e g h) % 2 = 0 := by decide

/-- The sign bit. -/
def sbit (g : Q) : Nat := g.val / 4

/-- **On `⟨i⟩, ⟨j⟩, ⟨k⟩` every `η` is `δ(b · s)` mod `2` for some `b ∈ {0, 1}`.** -/
theorem eta_blind : ∀ e : Fin 4,
    [QuaternionClass.ci, QuaternionClass.cj, QuaternionClass.ck].all fun M =>
      [0, 1].any fun b => (List.finRange 8).all fun g => (List.finRange 8).all fun h =>
        !(M g && M h) || (eta e g h + b * sbit h + b * sbit (mul g h) + b * sbit g) % 2 == 0 := by
  decide

/-- `⟨a ∪ φ*η, [S³/Q₈]⟩` mod `2`, with `a` the character `c` of `π₁ = Q₈`. -/
def cupPair (c e : Fin 4) (p : Q × Q) : Int :=
  (cyc.map fun t => t.1 * ((chi c t.2.1 * eta e (ext p t.2.2.1) (ext p t.2.2.2) : Nat) : Int)).sum % 2

/-- The toric-code weight `Σ_a (−1)^{⟨a ∪ φ*η, [N]⟩}`. -/
def W (e : Fin 4) (p : Q × Q) : Int :=
  ((List.finRange 4).map fun c => if cupPair c e p = 0 then 1 else -1).sum

/-- The pairing on `S³/Q₈`, the `t`-sector carrying `Ω`. -/
def pairS3 (e : Fin 4) (Ω : Q × Q → Int) : Int := (homs.map fun p => W e p * (1 + Ω p)).sum

/-- The pairing on `S³/Q₈ # S³/Q₈`, one reduction `g ∈ {1, t}` for both summands. -/
def pairSum (e : Fin 4) (Ω : Q × Q → Int) : Int :=
  let a := (homs.map (W e)).sum
  let b := (homs.map fun p => W e p * Ω p).sum
  a * a + b * b

/-- **On `S³/Q₈`: untwisted `224, 32, 32, 32`; twisted `32` for every `η`.** -/
theorem pairing_S3Q8 :
    [pairS3 0 (fun _ => 1), pairS3 1 (fun _ => 1), pairS3 2 (fun _ => 1), pairS3 3 (fun _ => 1)] =
      [224, 32, 32, 32] ∧
    [pairS3 0 bsign, pairS3 1 bsign, pairS3 2 bsign, pairS3 3 bsign] = [32, 32, 32, 32] := by
  decide +kernel

/-- **On `S³/Q₈ # S³/Q₈`: untwisted `25088` against `512`; twisted `18944` against `512`.** -/
theorem pairing_connected_sum :
    [pairSum 0 (fun _ => 1), pairSum 1 (fun _ => 1), pairSum 2 (fun _ => 1),
      pairSum 3 (fun _ => 1)] = [25088, 512, 512, 512] ∧
    [pairSum 0 bsign, pairSum 1 bsign, pairSum 2 bsign, pairSum 3 bsign] =
      [18944, 512, 512, 512] := by
  decide +kernel

/-- **Control: on the homomorphisms with abelian image the weight sum is `16` for every `η`.** -/
theorem abelian_sector : ∀ e : Fin 4,
    ((homs.filter fun p => mul p.1 p.2 == mul p.2 p.1).map (W e)).sum = 16 := by
  decide +kernel

end ObeliskV6.Bridges.QuaternionSETBoundaries
