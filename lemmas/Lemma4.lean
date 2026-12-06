/-!
# Lemma 4 — a 4-cocycle on ℤ/2 × ℤ/2 that is not a coboundary over ℚ/ℤ

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma4.lean`.

Vocabulary: technical terms are used in the sense of `DEFINITIONS.md` in this repository
(each with a quoted source and location). Terms it marks UNSOURCED appear only in passages
marked *reading*: physical interpretations, not defined or proved in this file.

Lemma 0 was a 3-cocycle. A class in `H⁴(BG, ℂ×)` is one of the data of a fusion 2-category
(cited below). Theorem A of Décoppet–Huston–Johnson-Freyd–Nikshych–
Penneys–Plavnik–Reutter–Yu, *The Classification of Fusion 2-Categories* (arXiv:2411.05907),
lists among its data a class `π ∈ H⁴(BG, ℂ×)`; and the remark after their Cor. 4.3 says the fusion 2-categories
with non-degenerate `ΩC` are `Mod(A) ⊠ 2Vect_G^π`. *Reading:* a non-trivial 4-cocycle `π` is the analogue of Lemma 0 one categorical level up.

Labels: `G = ℤ/2 × ℤ/2` (pairs of booleans). Values in units of 1/2, compared mod 2.
* `π(a,b,c,d) = a₁·b₂·c₂·d₂` is a 4-cocycle: `δπ ≡ 0` on all 1024 quintuples (`pi_cocycle`).
* A 3-cochain `β` changes `π` by the coboundary `δβ` (`cob`).
* Detector: `slant` (defined here by its formula; that it is the standard slant product `i_g`
  is not cited) turns a 4-cochain into a 3-cochain, and Lemma 0's loop sum
  is then taken over the cyclic subgroup `{0, k}`: `J f g k = Σ_{b ∈ {0,k}} (i_g f)(k, b, k)`.
  1. `J` is exactly zero on every coboundary (`J_kills_coboundary`);
  2. `J π ((1,0),(0,1)) ≡ 1 (mod 2)` (`J_pi`);
  3. hence no integer `β` has `π ≡ δβ` mod 2 (`pi_not_coboundary`);
  4. and over `ℚ/ℤ`: no `β` with any rational values has `π/2 − δβ` integer-valued
     (`JQ_kills_coboundary`, `pi_not_coboundary_Q`). This is the statement that matches a class in
     `H⁴(BG, ℂ×)`; (3) alone does not (see the section over ℚ/ℤ).

The cocycle `π` is a chosen example, not one taken from the paper. The "of the form
`Mod(A) ⊠ 2Vect_G^π`" sentence is the remark right after Cor. 4.3, which points to Example 1.6.

`JQ` is zero on every coboundary and odd on `π`, so `π/2` is not a coboundary over ℚ/ℤ.
*Reading:* the mechanism of Lemma 0, one categorical level up. Counting only: CORE.

From source, not proved here: that `π` enters a fusion 2-category as above (Theorem A, Cor. 4.3).
From memory, not checked: the slant product is the physical "put the 3+1D theory on a circle
with holonomy g"; `H⁴(ℤ/n, U(1)) = 0`, so a product of two groups is the first place a
non-trivial `π` can live.
-/
namespace Obelisk.Lemma4

abbrev G := Bool × Bool

def add (x y : G) : G := (xor x.1 y.1, xor x.2 y.2)

def zero : G := (false, false)

def v (b : Bool) : Int := if b then 1 else 0

def allG : List G := [(false, false), (false, true), (true, false), (true, true)]

/-- The 4-cochain, in units of 1/2. -/
def pi (a b c d : G) : Int := v a.1 * v b.2 * v c.2 * v d.2

def d4 (f : G → G → G → G → Int) (a b c d e : G) : Int :=
  f b c d e - f (add a b) c d e + f a (add b c) d e - f a b (add c d) e + f a b c (add d e)
    - f a b c d

/-- `π` is a 4-cocycle (mod 2), on all 1024 quintuples. -/
theorem pi_cocycle :
    allG.all (fun a => allG.all fun b => allG.all fun c => allG.all fun d =>
      allG.all fun e => d4 pi a b c d e % 2 == 0) = true := by
  decide +kernel

/-- The coboundary of a relabelling `β`. -/
def cob (β : G → G → G → Int) (a b c d : G) : Int :=
  β b c d - β (add a b) c d + β a (add b c) d - β a b (add c d) + β a b c

/-- Slant product: a 4-cochain becomes a 3-cochain. -/
def slant (f : G → G → G → G → Int) (g a b c : G) : Int :=
  f g a b c - f a g b c + f a b g c - f a b c g

/-- Lemma 0's loop sum, on the slant, over the cyclic subgroup `{0, k}`. -/
def J (f : G → G → G → G → Int) (g k : G) : Int :=
  slant f g k zero k + slant f g k k k

/-- **1. Invariance.** Every coboundary has `J = 0`, exactly. -/
theorem J_kills_coboundary (β : G → G → G → Int) (g k : G) : J (cob β) g k = 0 := by
  rcases g with ⟨_ | _, _ | _⟩ <;> rcases k with ⟨_ | _, _ | _⟩ <;>
    simp [J, slant, cob, add, zero] <;> omega

/-- `J` moves by a multiple of 2 when the cochain moves by multiples of 2. -/
theorem J_mod (f f' : G → G → G → G → Int) (g k : G)
    (h : ∀ a b c d, (f a b c d - f' a b c d) % 2 = 0) : (J f g k - J f' g k) % 2 = 0 := by
  have h1 := h g k zero k; have h2 := h k g zero k; have h3 := h k zero g k
  have h4 := h k zero k g; have h5 := h g k k k; have h6 := h k g k k
  have h7 := h k k g k; have h8 := h k k k g
  simp only [J, slant]; omega

/-- **2. Value.** -/
theorem J_pi : J pi (true, false) (false, true) % 2 = 1 := by decide

/-- **3. Not a coboundary.** No relabelling removes `π`. -/
theorem pi_not_coboundary :
    ¬ ∃ β : G → G → G → Int, ∀ a b c d, (pi a b c d - cob β a b c d) % 2 = 0 := by
  rintro ⟨β, hβ⟩
  have hm := J_mod pi (cob β) (true, false) (false, true) hβ
  have hz := J_kills_coboundary β (true, false) (false, true)
  have hv := J_pi
  omega

/-! ## Over ℚ/ℤ: no rational relabelling removes `π/2` either

The integer statement above is weaker than the claim: a mod-2 cocycle that is not a mod-2
coboundary can still be removable over `ℚ/ℤ` (Megatron's review: `x₁⁴ = a₁b₁c₁d₁` is one, removed
by `δ(a₁b₁c₁/4)`). Here `β` takes any rational values and `π` is read as `π/2 ∈ ℚ/ℤ`. -/

def cobQ (β : G → G → G → Rat) (a b c d : G) : Rat :=
  β b c d - β (add a b) c d + β a (add b c) d - β a b (add c d) + β a b c

def slantQ (f : G → G → G → G → Rat) (g a b c : G) : Rat :=
  f g a b c - f a g b c + f a b g c - f a b c g

def JQ (f : G → G → G → G → Rat) (g k : G) : Rat :=
  slantQ f g k zero k + slantQ f g k k k

theorem JQ_kills_coboundary (β : G → G → G → Rat) (g k : G) : JQ (cobQ β) g k = 0 := by
  rcases g with ⟨_ | _, _ | _⟩ <;> rcases k with ⟨_ | _, _ | _⟩ <;>
    simp [JQ, slantQ, cobQ, add, zero] <;> grind

/-- **No relabelling, with any rational values, removes `π/2` modulo integers.** -/
theorem pi_not_coboundary_Q :
    ¬ ∃ β : G → G → G → Rat, ∀ a b c d, ∃ m : Int, (pi a b c d : Rat) / 2 - cobQ β a b c d = m := by
  rintro ⟨β, hβ⟩
  have hz := JQ_kills_coboundary β (true, false) (false, true)
  simp only [JQ, slantQ] at hz
  obtain ⟨m1, h1⟩ := hβ (true, false) (false, true) zero (false, true)
  obtain ⟨m2, h2⟩ := hβ (false, true) (true, false) zero (false, true)
  obtain ⟨m3, h3⟩ := hβ (false, true) zero (true, false) (false, true)
  obtain ⟨m4, h4⟩ := hβ (false, true) zero (false, true) (true, false)
  obtain ⟨m5, h5⟩ := hβ (true, false) (false, true) (false, true) (false, true)
  obtain ⟨m6, h6⟩ := hβ (false, true) (true, false) (false, true) (false, true)
  obtain ⟨m7, h7⟩ := hβ (false, true) (false, true) (true, false) (false, true)
  obtain ⟨m8, h8⟩ := hβ (false, true) (false, true) (false, true) (true, false)
  have p1 : (pi (true, false) (false, true) zero (false, true) : Rat) = 0 := by simp [pi, v, zero]
  have p2 : (pi (false, true) (true, false) zero (false, true) : Rat) = 0 := by simp [pi, v, zero]
  have p3 : (pi (false, true) zero (true, false) (false, true) : Rat) = 0 := by simp [pi, v, zero]
  have p4 : (pi (false, true) zero (false, true) (true, false) : Rat) = 0 := by simp [pi, v, zero]
  have p5 : (pi (true, false) (false, true) (false, true) (false, true) : Rat) = 1 := by simp [pi, v]
  have p6 : (pi (false, true) (true, false) (false, true) (false, true) : Rat) = 0 := by simp [pi, v]
  have p7 : (pi (false, true) (false, true) (true, false) (false, true) : Rat) = 0 := by simp [pi, v]
  have p8 : (pi (false, true) (false, true) (false, true) (true, false) : Rat) = 0 := by simp [pi, v]
  have e : ((2 * (m1 - m2 + m3 - m4 + m5 - m6 + m7 - m8) : Int) : Rat) = 1 := by
    push_cast; grind
  have : (2 * (m1 - m2 + m3 - m4 + m5 - m6 + m7 - m8) : Int) = 1 := by exact_mod_cast e
  omega

end Obelisk.Lemma4

#print axioms Obelisk.Lemma4.pi_cocycle
#print axioms Obelisk.Lemma4.J_kills_coboundary
#print axioms Obelisk.Lemma4.J_mod
#print axioms Obelisk.Lemma4.J_pi
#print axioms Obelisk.Lemma4.pi_not_coboundary
#print axioms Obelisk.Lemma4.JQ_kills_coboundary
#print axioms Obelisk.Lemma4.pi_not_coboundary_Q
