import ObeliskV6.Bridges.BoundaryTwoCategory

/-!
# Join: the characters of the boundary group, and what the twist does to them

Lean core only; every finite statement is closed by `decide`.

`Bridges.BoundaryTwoCategory` states the boundary as `C = 2Vect^ω_G` with `G = Q₈ × ⟨nappe⟩`, and
fixes two identifications: the Galois dictionary `galois : G → (ℤ/2)²` (`x ↔ [t]`, `y ↔ [2]`) and the
nappe bit `nappe : G → ℤ/2`. This module reads them together as one map `ab : G → (ℤ/2)³`.

**Proved.**
* `ab_hom`, `ab_onto`, `ab_kernel`, `commutator`: `ab` is a homomorphism onto `(ℤ/2)³` whose kernel is
  `{1, −1}`, and `−1 = i j i⁻¹ j⁻¹`; so `ab` is the abelianization of `G`.
* `char_classification`, `chars_from_ab`: the homomorphisms `χ : G → ℤ/2` are exactly
  `χ_u(g) = u · ab(g)`, one for each `u ∈ (ℤ/2)³`, so eight in all. These are the one-dimensional
  representations of `G`, its invertible charges. The same eight form the character table that
  `Analysis.Memory.HadamardSylvester` forces on the minimal classical model of seven dualities
  (joined in `Analysis.Memory.BoundaryShadow`). Restricted to `Q₈`, where the nappe bit is `0`, they
  are the four characters `u · galois` of the four-state table.
* `twist_misses_charges`: the slant of the twist `ω = x ∪ x ∪ y ∪ a` along the trivial flux is `0`.
  A charge with no flux sees no twist, so `ω` leaves the eight invertible charges as they are in
  `2Vect_G`. Along the nappe flux the slant is `β ≠ 0` on every `H_φ`
  (`QuaternionBoundaries.slant_om`): the twist sits on the nappe's flux sector, not on the charges.

**Reading.** In 3+1D Dijkgraaf–Witten theory a flux `g` carries the slant `i_g ω` as the cocycle of
its sector; for the pure charges (`g = 1`) the slant is trivial and the charges are `Rep(G)`. See
Kong, Tian and Zhou, "The center of monoidal 2-categories in 3+1D Dijkgraaf–Witten theory",
Adv. Math. 360 (2020) 106928. This module proves the slant fact for this `ω`; the identification of
the charges with `Rep(G)` is that reading, not a theorem here.
-/

namespace ObeliskV6.Bridges.BoundaryCharacters

open ObeliskV6.Bridges.QuaternionFourClass ObeliskV6.Bridges.BoundaryTwoCategory

/-- The abelianization of `G = Q₈ × ⟨nappe⟩`: the Galois dictionary and the nappe bit. -/
def ab (g : G) : Bool × Bool × Bool :=
  ((C.galois g).1 == 1, (C.galois g).2 == 1, C.nappe g == 1)

/-- Addition in `(ℤ/2)³`. -/
def add3 (u v : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor u.1 v.1, xor u.2.1 v.2.1, xor u.2.2 v.2.2)

/-- The dot product on `(ℤ/2)³`. -/
def dot3 (u v : Bool × Bool × Bool) : Bool :=
  xor (xor (u.1 && v.1) (u.2.1 && v.2.1)) (u.2.2 && v.2.2)

theorem ab_hom : ∀ g h : G, ab (gmul g h) = add3 (ab g) (ab h) := by decide

theorem ab_onto : ∀ a b c : Bool, ∃ g : G, ab g = (a, b, c) := by decide

/-- The kernel of `ab` is `{1, −1}`, with `−1 = i²`. -/
theorem ab_kernel : ∀ g : G, ab g = (false, false, false) ↔ (g = 0 ∨ g = gmul 1 1) := by decide

/-- `−1` is the commutator of `i` and `j`: `i j = (−1) j i`. -/
theorem commutator : gmul 1 2 = gmul (gmul 1 1) (gmul 2 1) := by decide

/-- Every element is `i^a j^b t^c (−1)^s`, with `ab = (a, b, c)`. -/
theorem decomp : ∀ g : G, ∃ a b c s : Bool,
    g = gmul (gmul (gmul (if a then 1 else 0) (if b then 2 else 0)) (if c then tt else 0))
      (if s then gmul 1 1 else 0) ∧ ab g = (a, b, c) := by
  decide

/-- A character of `G`: a homomorphism to `ℤ/2`. -/
def IsChar (χ : G → Bool) : Prop := ∀ g h, χ (gmul g h) = xor (χ g) (χ h)

/-- Each `u ∈ (ℤ/2)³` gives a character `g ↦ u · ab(g)`. -/
theorem chars_from_ab (u : Bool × Bool × Bool) : IsChar fun g => dot3 u (ab g) := by
  intro g h
  show dot3 u (ab (gmul g h)) = xor (dot3 u (ab g)) (dot3 u (ab h))
  rw [ab_hom]
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨a1, a2, a3⟩ := ab g
  obtain ⟨b1, b2, b3⟩ := ab h
  cases u1 <;> cases u2 <;> cases u3 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- **Every character is one of the eight:** `χ(g) = (χ(i), χ(j), χ(t)) · ab(g)`. -/
theorem char_classification (χ : G → Bool) (hχ : IsChar χ) :
    ∀ g, χ g = dot3 (χ 1, χ 2, χ tt) (ab g) := by
  have h0 : χ 0 = false := by
    have := hχ 0 0
    rw [show gmul 0 0 = 0 by decide] at this
    cases h : χ 0 <;> simp_all
  have hm : χ (gmul 1 1) = false := by rw [hχ]; cases χ 1 <;> rfl
  have sel : ∀ (x : Bool) (y : G), χ (if x then y else 0) = (x && χ y) := by
    intro x y; cases x <;> simp [h0]
  intro g
  obtain ⟨a, b, c, s, hg, hab⟩ := decomp g
  rw [hab, hg, hχ, hχ, hχ, sel, sel, sel, sel, hm]
  cases a <;> cases b <;> cases c <;> cases s <;> cases χ 1 <;> cases χ 2 <;> cases χ tt <;> rfl

/-- The slant of a `ℤ/2`-valued 4-cochain along an element, mod `2` (signs dropped). -/
def slantAt (w : G → G → G → G → Nat) (g p q r : G) : Nat :=
  w g p q r + w p g q r + w p q g r + w p q r g

/-- **The twist misses the charges:** the slant of `ω` along the trivial flux vanishes. -/
theorem twist_misses_charges : ∀ p q r : G, slantAt om 0 p q r % 2 = 0 := by decide +kernel

end ObeliskV6.Bridges.BoundaryCharacters
