import ObeliskV6.Bridges.QuaternionClass
import ObeliskV6.Forms.CyclotomicCarry

/-!
# Join: the Kummer carry of the field is the anomaly that no abelian probe sees

Lean core only. This joins the invariants side (square classes and quaternion algebras of the
field) and the sandwich side (the anomaly of the boundary symmetry).

**The group.** `E = ℤ/4 ⋊ ℤ/4 = ⟨F, C | CFC⁻¹ = F⁻¹⟩`, the Galois group of `𝔽₁₁⁴(t^{1/4})` over
`𝔽₁₁(t)`. `F` moves the fourth root of `t` (the Kummer generator), and `C` is Frobenius. It acts on
`⟨ζ₄⟩` by inversion. As `Fin 16` with `4y + x` standing for `F^x C^y`, it is
`Bridges.QuaternionClass.Twisted.E`.

**The field side.** The Kummer character `I(F^x C^y) = x ∈ ℤ/4` is twisted by `b = y mod 2`:
`I(gh) = I(g) + (−1)^{b(g)} I(h)`. Its integral twisted Bockstein is the carry
`W(g, h) = ((−1)^{b(g)} Ĩ(h) − Ĩ(gh) + Ĩ(g)) / 4`, with `Ĩ` the lift to `{0, 1, 2, 3}`
(`W_integral`).

**The sandwich side.** `ν` is the carry of the `F`-exponent from `Bridges.QuaternionClass`. The
anomaly `(α ∪ ν)/2`, with `α = x mod 2` and coefficients `ℚ/ℤ_α`, is nonzero and vanishes on every
abelian subgroup (`Twisted.not_coboundary`, `Twisted.abelian_blind`).

**The join.**
* `toE_mul`, `toE_onto`: the Gödel lane's `Forms.CyclotomicCarry.E`, with
  `(x, y)(x', y') = (x ± x', y + y')`, is this `E` under `(x, y) ↦ 4y + x`.
* `carry_matches`: its twisted coboundary `d_b Ĩ = db bE Iz` is the numerator `Wnum` here, so the
  carry `W` is the Gödel lane's Kummer carry.
* `carry_is_nu`: `W ≡ ν (mod 2)` at every pair. `W = ν` when the first factor has even
  `C`-exponent, and `W = −ν` when it is odd.
* `kummer_anomaly`: `(α ∪ W)/2` equals `(α ∪ ν)/2` modulo `ℤ`, pointwise. Hence the class that the
  field's Kummer carry defines,
  * is not a coboundary (`kummer_not_coboundary`): no `ℚ`-valued 2-cochain trivializes it modulo
    `ℤ`;
  * is a coboundary on every abelian subset (`kummer_abelian_blind`).

So the carry that the field supplies, through the fourth root of `t` and the action of Frobenius on
`ζ₄`, cupped with the exchange character, is the anomaly of the boundary symmetry `E` that no
abelian (Lagrangian) probe sees.

Cited, not formalized here (stated in the Gödel lane's modules):
* `Br(k)[2] ≅ H²(Γ_k; ℤ/2)`;
* the Galois realisation of `E`;
* `w₂ = [2] ⌣ [d]`.
**The degree shift.** The quaternion algebra `(2, t)` is a class in `Br(k)[2] = H²(Γ_k; ℤ/2)`,
built from the square classes `[2]` and `[t]`. The anomaly is its degree-three partner on `E`: the
twisted Bockstein `β_b` sends the Kummer character `I` to the class of the carry `W` in
`H²(E; ℤ_b)`, and cupping with the exchange character `α` lands in `H³(E; ℚ/ℤ_α)`. So
`(α ∪ W)/2 = α ∪ β_b(I) / 2`. The Brauer side and the anomaly side share the carry `W`; one degree
of Bockstein separates them.
-/
namespace ObeliskV6.Bridges.KummerAnomaly

open ObeliskV6.Bridges.QuaternionClass
open ObeliskV6.Bridges.QuaternionClass.Twisted

/-- The lift `Ĩ(F^x C^y) = x ∈ {0, 1, 2, 3}`. -/
def Itil (g : E) : Int := (g.val % 4 : Nat)

/-- The twist `(−1)^{b(g)}`, `b = y mod 2`. -/
def sgnb (g : E) : Int := if (g.val / 4) % 2 = 0 then 1 else -1

/-- The numerator of the Kummer carry: `(−1)^{b(g)} Ĩ(h) − Ĩ(gh) + Ĩ(g)`. -/
def Wnum (g h : E) : Int := sgnb g * Itil h - Itil (emul g h) + Itil g

/-- The Kummer carry `W = Wnum / 4`. -/
def W (g h : E) : Int := Wnum g h / 4

/-- `W` is an integer: the numerator is divisible by `4`. -/
theorem W_integral : ∀ g h : E, Wnum g h % 4 = 0 := by decide

/-- `W ≡ ν (mod 2)`. -/
theorem carry_is_nu : ∀ g h : E, (W g h - (ν g h : Int)) % 2 = 0 := by decide

/-- `(α ∪ W)/2 − (α ∪ ν)/2` is an integer at every triple. -/
theorem kummer_anomaly (g h k : E) :
    ∃ m : Int, ((α g : Int) * W h k : Rat) / 2 - half Twisted.c3 g h k = m := by
  have hc := carry_is_nu h k
  obtain ⟨q, hq⟩ : ∃ q : Int, W h k - (ν h k : Int) = 2 * q :=
    ⟨(W h k - (ν h k : Int)) / 2, by omega⟩
  refine ⟨(α g : Int) * q, ?_⟩
  have hq' := congrArg (fun z : Int => ((α g : Int) * z : Rat)) hq
  simp only [half, Twisted.c3] at *
  push_cast at hq' ⊢
  grind

/-- The class of the Kummer carry is not a coboundary in `ℚ/ℤ_α`. -/
theorem kummer_not_coboundary :
    ¬ ∃ η : E → E → Rat, ∀ g h k : E,
      ∃ m : Int, ((α g : Int) * W h k : Rat) / 2 - δ2 emul sgα η g h k = m := by
  rintro ⟨η, hη⟩
  apply Twisted.not_coboundary
  refine ⟨η, fun g h k => ?_⟩
  obtain ⟨m1, h1⟩ := hη g h k
  obtain ⟨m2, h2⟩ := kummer_anomaly g h k
  exact ⟨m1 - m2, by push_cast; grind⟩

/-- On every abelian subset of `E` the class of the Kummer carry is a coboundary in `ℚ/ℤ_α`. -/
theorem kummer_abelian_blind (A : E → Bool)
    (hA : ∀ a b, A a = true → A b = true → emul a b = emul b a) :
    ∃ η : E → E → Rat, ∀ g h k : E, A g = true → A h = true → A k = true →
      ∃ m : Int, ((α g : Int) * W h k : Rat) / 2 - δ2 emul sgα η g h k = m := by
  obtain ⟨η, hη⟩ := Twisted.abelian_blind A hA
  refine ⟨η, fun g h k hg hh hk => ?_⟩
  obtain ⟨m1, h1⟩ := hη g h k hg hh hk
  obtain ⟨m2, h2⟩ := kummer_anomaly g h k
  clear hη hA
  refine ⟨m1 + m2, ?_⟩
  push_cast at h2 ⊢
  grind

/-! ## The Gödel lane's presentation -/

namespace Galois
open ObeliskV6.Forms.CyclotomicCarry

/-- `(x, y) ↦ 4y + x`. -/
def toE (g : ObeliskV6.Forms.CyclotomicCarry.E) : Twisted.E := ⟨4 * g.y.val + g.x.val, by omega⟩

theorem toE_mul : ∀ a b c d : Fin 4,
    toE (⟨a, b⟩ * ⟨c, d⟩ : ObeliskV6.Forms.CyclotomicCarry.E) = emul (toE ⟨a, b⟩) (toE ⟨c, d⟩) := by
  decide

theorem toE_onto : ∀ g : Twisted.E, ∃ a b : Fin 4, toE ⟨a, b⟩ = g := by decide

/-- The Gödel lane's twisted coboundary of the Kummer lift is `Wnum`. -/
theorem carry_matches : ∀ a b c d : Fin 4,
    db bE Iz ⟨a, b⟩ ⟨c, d⟩ = Wnum (toE ⟨a, b⟩) (toE ⟨c, d⟩) := by
  decide

end Galois

end ObeliskV6.Bridges.KummerAnomaly
