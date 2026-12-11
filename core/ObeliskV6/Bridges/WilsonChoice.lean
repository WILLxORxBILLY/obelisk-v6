import ObeliskV6.Bridges.WilsonLift

/-!
# Join: why conjugation `b` (and not exchange `a`) is the `e ↔ m` symmetry in `WilsonLift`

Lean core only. Settles the `WilsonLift` choice from the forced-or-chosen audit (`b` rather than
`a` or `a ⊕ b` acting as `e ↔ m` on the Wilson charges `𝒲 = {1, f, m, e}`).

**Forced:** conjugation `b` is the unique nontrivial mod-2 character of `E = ℤ/4 ⋊ ℤ/4` whose
`e ↔ m` exchange self-lifts to a closed Wilson charge, and the unique character of `E` restricting
nontrivially to both ray stabilisers `H` and `J`.

In `E = ℤ/4 ⋊ ℤ/4 = ⟨F, C | F⁴ = C⁴ = 1, CFC⁻¹ = F⁻¹⟩` (`QuaternionClass.Twisted`, `Fin 16` with
`4j + i ↔ F^i C^j`), `[C, F] = F²`, so the mod-2 characters of `E` form the Klein four-group
`{0, a, b, ab}` (`a = i mod 2`, `b = j mod 2`, `ab = (a + b) mod 2`; `chars_of_E`).

For any `{0, 1}`-valued character `χ` of `E`, let `ρOn χ` exchange `e ↔ m` (`m ↦ m + χ(g) f`,
`f ↦ f`) and let `CrossedOn χ q` be the closed Wilson-charge cochain law
`q(gh) = q(g) + ρOn χ g (q(h))`.

**1. Unique self-lifting `e ↔ m` character (`b_unique_self_lift`).**
* `fbit_law_on`: for any `χ`, `fbit (x + ρOn χ g y) ≡ fbit x + fbit y + χ(g) mbit y (mod 2)`.
  So `χ` itself lifts to a closed Wilson charge (`SelfLifts χ`: `∃ q, CrossedOn χ q ∧ mbit ∘ q = χ`)
  only if `χ ∪ χ` is a mod-2 coboundary on `E`.
* `zC_closed`: `zC = [(1, 4), (5, 1)]` (`[F | C] + [FC | F]`) is a 2-cycle on `E` whose faces are
  `[4, 5, 1] ++ [1, 4, 5]`. Both `a ∪ a` and `ab ∪ ab` pair to `1` on `zC`, while `b ∪ b = δs`.
* `a_no_self_lift`, `ab_no_self_lift`, `b_self_lifts`, `b_unique_self_lift`: **among the three
  nontrivial characters `{a, b, ab}` of `E`, `b` is the unique character whose `e ↔ m` symmetry
  lifts to an order-4 closed Wilson charge.**

**2. Unique character active on both ray stabilisers (`b_unique_on_both_stabilisers`).**
* On the real-ray stabiliser `H = ⟨F², C⟩` (`inH`), `a` vanishes identically (`a_zero_on_H`), so
  replacing `b` by `a` collapses the `H`-side obstruction cochain `a ∪ r|_H` to `0`.
* On the conjugate-ray stabiliser `J = ⟨F², FC⟩` (`inJ`), `ab` vanishes identically (`ab_zero_on_J`),
  so replacing `b` by `ab` collapses the `J`-side obstruction cochain `ab ∪ r|_J` to `0`.
* `b_unique_on_both_stabilisers`: **`b` is the unique character of `E` that restricts nontrivially
  to both `H` and `J`** (`b(C) = 1` on `H`, `b(FC) = 1` on `J`).
-/

namespace ObeliskV6.Bridges.WilsonChoice

open ObeliskV6.Bridges.QuaternionClass.Twisted
open ObeliskV6.Bridges.WilsonLift

/-- A `{0, 1}`-valued mod-2 character of `E`. -/
def IsChar (χ : E → Nat) : Prop :=
  (∀ g : E, χ g ≤ 1) ∧ ∀ g h : E, χ (emul g h) = (χ g + χ h) % 2

/-- The product character `(a + b) mod 2`. -/
def ab (g : E) : Nat := (a g + b g) % 2

/-- The zero character. -/
def z0 (_ : E) : Nat := 0

theorem z0_isChar : IsChar z0 := ⟨by decide, by decide⟩
theorem a_isChar : IsChar a := ⟨fun g => by unfold a; omega, a_hom⟩
theorem b_isChar : IsChar b := ⟨fun g => by unfold b; omega, b_hom⟩
theorem ab_isChar : IsChar ab := ⟨fun g => by unfold ab; omega, by decide⟩

def iPart (g : E) : E := ⟨g.val % 4, by omega⟩
def jPart (g : E) : E := ⟨4 * (g.val / 4), by have := g.isLt; omega⟩

theorem e_split : ∀ g : E, emul (iPart g) (jPart g) = g := by decide

/-- Every `{0, 1}`-valued character of `E` is determined by its values on `F = 1` and `C = 4`,
hence equals `z0`, `a`, `b`, or `ab`. -/
theorem chars_of_E (χ : E → Nat) (hχ : IsChar χ) :
    (∀ g, χ g = z0 g) ∨ (∀ g, χ g = a g) ∨ (∀ g, χ g = b g) ∨ (∀ g, χ g = ab g) := by
  obtain ⟨hle, hhom⟩ := hχ
  -- `0 = emul 0 0` forces `χ 0 = 0`.
  have h0 : χ 0 = 0 := by
    have e := hhom 0 0
    have he0 : emul 0 0 = 0 := by decide
    rw [he0] at e
    have := hle 0; omega
  -- `2 = emul 1 1` (`F²`) forces `χ 2 = 0`.
  have h2 : χ 2 = 0 := by
    have e := hhom 1 1
    have he2 : emul 1 1 = 2 := by decide
    rw [he2] at e
    have := hle 1; omega
  -- `3 = emul 2 1` (`F³`) gives `χ 3 = χ 1`.
  have h3 : χ 3 = χ 1 := by
    have e := hhom 2 1
    have he3 : emul 2 1 = 3 := by decide
    rw [he3, h2] at e
    have := hle 1; omega
  -- `8 = emul 4 4` (`C²`) forces `χ 8 = 0`, and `12 = emul 8 4` (`C³`) gives `χ 12 = χ 4`.
  have h8 : χ 8 = 0 := by
    have e := hhom 4 4
    have he8 : emul 4 4 = 8 := by decide
    rw [he8] at e
    have := hle 4; omega
  have h12 : χ 12 = χ 4 := by
    have e := hhom 8 4
    have he12 : emul 8 4 = 12 := by decide
    rw [he12, h8] at e
    have := hle 4; omega
  have hi_val : ∀ g : E, χ (iPart g) = (a g * χ 1) % 2 := by
    intro g
    have : g.val % 4 = 0 ∨ g.val % 4 = 1 ∨ g.val % 4 = 2 ∨ g.val % 4 = 3 := by omega
    have h1 := hle 1
    rcases this with h | h | h | h
    · have eg : iPart g = 0 := Fin.ext (by simp [iPart, h])
      have ea : a g = 0 := by unfold a; omega
      rw [eg, h0, ea]; simp
    · have eg : iPart g = 1 := Fin.ext (by simp [iPart, h])
      have ea : a g = 1 := by unfold a; omega
      rw [eg, ea]; omega
    · have eg : iPart g = 2 := Fin.ext (by simp [iPart, h])
      have ea : a g = 0 := by unfold a; omega
      rw [eg, h2, ea]; simp
    · have eg : iPart g = 3 := Fin.ext (by simp [iPart, h])
      have ea : a g = 1 := by unfold a; omega
      rw [eg, h3, ea]; omega
  have hj_val : ∀ g : E, χ (jPart g) = (b g * χ 4) % 2 := by
    intro g
    have : g.val / 4 = 0 ∨ g.val / 4 = 1 ∨ g.val / 4 = 2 ∨ g.val / 4 = 3 := by
      have := g.isLt; omega
    have h4 := hle 4
    rcases this with h | h | h | h
    · have eg : jPart g = 0 := Fin.ext (by simp [jPart, h])
      have eb : b g = 0 := by unfold b; omega
      rw [eg, h0, eb]; simp
    · have eg : jPart g = 4 := Fin.ext (by simp [jPart, h])
      have eb : b g = 1 := by unfold b; omega
      rw [eg, eb]; omega
    · have eg : jPart g = 8 := Fin.ext (by simp [jPart, h])
      have eb : b g = 0 := by unfold b; omega
      rw [eg, h8, eb]; simp
    · have eg : jPart g = 12 := Fin.ext (by simp [jPart, h])
      have eb : b g = 1 := by unfold b; omega
      rw [eg, h12, eb]; omega
  have hall : ∀ g : E, χ g = (a g * χ 1 + b g * χ 4) % 2 := by
    intro g
    have e := hhom (iPart g) (jPart g)
    rw [e_split g, hi_val g, hj_val g] at e
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle 1) with c1 | c1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle 4) with c4 | c4
  · left; intro g; rw [hall g, c1, c4]; rfl
  · right; right; left; intro g; rw [hall g, c1, c4]; unfold b; omega
  · right; left; intro g; rw [hall g, c1, c4]; unfold a; omega
  · right; right; right; intro g; rw [hall g, c1, c4]; unfold ab; omega

/-! ## Generalised `e ↔ m` action and self-lifting -/

/-- `e ↔ m` action driven by an arbitrary character `χ : E → {0, 1}`. -/
def ρOn (χ : E → Nat) (g : E) (x : W) : W :=
  if χ g = 1 ∧ mbit x = 1 then wadd x 1 else x

/-- Crossed Wilson-charge homomorphism for `ρOn χ`. -/
def CrossedOn (χ : E → Nat) (q : E → W) : Prop :=
  ∀ g h : E, q (emul g h) = wadd (q g) (ρOn χ g (q h))

/-- `χ` lifts its own `e ↔ m` exchange to a closed Wilson charge cochain. -/
def SelfLifts (χ : E → Nat) : Prop :=
  ∃ q : E → W, CrossedOn χ q ∧ ∀ g : E, mbit (q g) = χ g

/-- The `f`-bit law for any `{0, 1}`-valued character `χ`. -/
theorem fbit_law_on (χ : E → Nat) (hχ : ∀ g, χ g ≤ 1) (g : E) (x y : W) :
    fbit (wadd x (ρOn χ g y)) = (fbit x + fbit y + χ g * mbit y) % 2 := by
  have hg := hχ g
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg with h0 | h1
  · have : ∀ u v : W, fbit (wadd u (if False ∧ mbit v = 1 then wadd v 1 else v)) =
        (fbit u + fbit v) % 2 := by decide
    simpa [ρOn, h0] using this x y
  · have : ∀ u v : W, fbit (wadd u (if True ∧ mbit v = 1 then wadd v 1 else v)) =
        (fbit u + fbit v + mbit v) % 2 := by decide
    simpa [ρOn, h1] using this x y

/-- The commutator 2-cycle `[F | C] + [FC | F]` on `E`. -/
def zC : List (E × E) := [(1, 4), (5, 1)]

theorem zC_closed : (faces1 emul zC).Perm ([1, 4, 5] ++ [1, 4, 5]) := by decide

/-- General obstruction: if `χ ∪ χ` pairs oddly with `zC`, `χ` cannot self-lift. -/
theorem no_self_lift_of_zC (χ : E → Nat) (hχ : ∀ g, χ g ≤ 1)
    (hodd : (zC.map fun p => χ p.1 * χ p.2).sum % 2 = 1) : ¬ SelfLifts χ := by
  rintro ⟨q, hq, hm⟩
  have key : ∀ g h : E, (χ g * χ h + d1 emul (fun x => fbit (q x)) g h) % 2 = 0 := by
    intro g h
    have := fbit_law_on χ hχ g (q g) (q h)
    rw [← hq g h, hm h] at this
    simp only [d1]
    have hc1 := hχ g
    have hc2 := hχ h
    have hf1 : fbit (q g) ≤ 1 := by unfold fbit; omega
    have hf2 : fbit (q h) ≤ 1 := by unfold fbit; omega
    have hf3 : fbit (q (emul g h)) ≤ 1 := by unfold fbit; omega
    omega
  have hsum := sum_even _ zC (fun p _ => key p.1 p.2)
  rw [sum_add] at hsum
  have h2 : (zC.map fun p => d1 emul (fun x => fbit (q x)) p.1 p.2).sum % 2 = 0 := by
    have := par2_d1 emul (fun x => fbit (q x)) zC
    simp only [par2, par1] at this
    rw [this, sum_perm _ zC_closed, sum_double]; omega
  omega

/-- Exchange `a` does not self-lift (`a ∪ a` pairs to `1` on `zC`). -/
theorem a_no_self_lift : ¬ SelfLifts a :=
  no_self_lift_of_zC a a_isChar.1 (by decide)

/-- The product character `ab` does not self-lift (`ab ∪ ab` pairs to `1` on `zC`). -/
theorem ab_no_self_lift : ¬ SelfLifts ab :=
  no_self_lift_of_zC ab ab_isChar.1 (by decide)

/-- Conjugation `b` does self-lift (`WilsonLift.qb`). -/
theorem b_self_lifts : SelfLifts b :=
  ⟨qb, b_lifts.1, b_lifts.2⟩

/-- **Among the three nontrivial characters `{a, b, ab}` of `E`, `b` is the unique one that
self-lifts to a closed Wilson charge.** -/
theorem b_unique_self_lift : SelfLifts b ∧ ¬ SelfLifts a ∧ ¬ SelfLifts ab :=
  ⟨b_self_lifts, a_no_self_lift, ab_no_self_lift⟩

/-! ## Restriction to the two ray stabilisers `H` and `J` -/

/-- Exchange `a` vanishes identically on the real-ray stabiliser `H = ⟨F², C⟩`. -/
theorem a_zero_on_H : ∀ g : E, inH g = true → a g = 0 := by decide

/-- The product `ab` vanishes identically on the conjugate-ray stabiliser `J = ⟨F², FC⟩`. -/
theorem ab_zero_on_J : ∀ g : E, inJ g = true → ab g = 0 := by decide

/-- **`b` is the unique character of `E` that restricts nontrivially to both `H` and `J`.** -/
theorem b_unique_on_both_stabilisers (χ : E → Nat) (hχ : IsChar χ)
    (hH : ∃ g : E, inH g = true ∧ χ g ≠ 0)
    (hJ : ∃ g : E, inJ g = true ∧ χ g ≠ 0) : ∀ g : E, χ g = b g := by
  rcases chars_of_E χ hχ with hz | ha | hb | hab
  · obtain ⟨g, _, hne⟩ := hH; exfalso; exact hne (hz g)
  · obtain ⟨g, hgH, hne⟩ := hH; exfalso; exact hne ((ha g).trans (a_zero_on_H g hgH))
  · exact hb
  · obtain ⟨g, hgJ, hne⟩ := hJ; exfalso; exact hne ((hab g).trans (ab_zero_on_J g hgJ))

end ObeliskV6.Bridges.WilsonChoice
