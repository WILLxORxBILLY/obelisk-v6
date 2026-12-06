/-!
# Lemma 4 — one dimension up: a 4-cocycle that no relabelling removes

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma4.lean`.

Lemma 0 was one rung below the target: a 3-cocycle (an associator on boundary lines). The next
rung is the data of a fusion 2-category. Theorem A of Décoppet–Huston–Johnson-Freyd–Nikshych–
Penneys–Plavnik–Reutter–Yu, *The Classification of Fusion 2-Categories* (arXiv:2411.05907),
lists among its data a class `π ∈ H⁴(BG, ℂ×)`; and their Cor. 4.3 says the fusion 2-categories
with non-degenerate `ΩC` are `Mod(A) ⊠ 2Vect_G^π`. So a non-trivial 4-cocycle `π` is the first
new datum one dimension up from Lemma 0.

Labels: `G = ℤ/2 × ℤ/2` (pairs of booleans). Values in units of 1/2, compared mod 2.
* `π(a,b,c,d) = a₁·b₂·c₂·d₂` is a 4-cocycle: `δπ ≡ 0` on all 1024 quintuples (`pi_cocycle`).
* Relabelling by a 3-cochain `β` changes `π` by `δβ` (`cob`).
* Detector: the slant product `i_g` turns a 4-cochain into a 3-cochain, and Lemma 0's loop sum
  is then taken over the cyclic subgroup `{0, k}`: `J f g k = Σ_{b ∈ {0,k}} (i_g f)(k, b, k)`.
  1. `J` is exactly zero on every coboundary (`J_kills_coboundary`);
  2. `J π ((1,0),(0,1)) ≡ 1 (mod 2)` (`J_pi`);
  3. hence no `β` has `π ≡ δβ` (`pi_not_coboundary`).

The Lean statement takes `β` integer-valued (units of 1/2), as Lemma 0 does. The same argument covers
`β` with any real values: `J` is linear, kills every coboundary exactly, and takes whole-number
values on whole-number cochains, while `J(π/2) = 1/2`.

So one dimension up, the same mechanism as Lemma 0 holds: a number that no relabelling removes,
now read by first reducing a dimension (slant) and then summing a loop. Counting only: CORE.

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

end Obelisk.Lemma4

#print axioms Obelisk.Lemma4.pi_cocycle
#print axioms Obelisk.Lemma4.J_kills_coboundary
#print axioms Obelisk.Lemma4.J_mod
#print axioms Obelisk.Lemma4.J_pi
#print axioms Obelisk.Lemma4.pi_not_coboundary
