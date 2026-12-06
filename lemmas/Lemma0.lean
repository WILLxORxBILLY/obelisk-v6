/-!
# Lemma 0 — a 3-cocycle on ℤ/3 that is not a coboundary

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma0.lean`.

Vocabulary: technical terms are used in the sense of `DEFINITIONS.md` in this repository
(each with a quoted source and location). Terms it marks UNSOURCED appear only in passages
marked *reading*: physical interpretations, not defined or proved in this file.

Labels `a ∈ D = ℤ/3`. A 3-cocycle `h : D³ → ℚ/ℤ` is the associativity data of the pointed fusion
category `Vec^h_D` (EGNO, *Tensor Categories*, Ex. 2.3.8, eq. (2.18)–(2.19)). A 2-cochain
`β : D² → ℚ/ℤ` changes `h` by the coboundary `δβ(a,b,c) = β(b,c) − β(a+b,c) + β(a,b+c) − β(a,b)`;
`h` and `h + δβ` give equivalent monoidal structures (cited), so only the cohomology class of `h`
is invariant data. *Reading* (Kapustin–Saulina): `D` labels "boundary Wilson lines" and `h` is
their boundary associator.

The loop sum `I_h(a,c) = Σ_{b ∈ D} h(a,b,c)` is:
1. zero on every coboundary `δβ` (`loop_kills_coboundary`), so a function of the class of `h`;
2. for the 3-cocycle `h(a,b,c) = −(a/3)·⌊(b+c)/3⌋`, equal to `−ac/3` (`loop_value`);
3. hence `h` is not a coboundary for any integer 2-cochain `β`, mod 3 (`h_not_coboundary`,
   `h_not_coboundary_at`), and not over ℚ/ℤ either: no rational `β` makes `h/3 − δβ` integer-valued
   (`h_not_coboundary_QZ`). For ℤ/3 the two are equivalent (unlike Lemma 4's group).

The associator is Kapustin–Saulina's boundary example (arXiv:1008.0654v2, §5.3 "Examples",
second example: `K = (4 −5; −5 4)`, "D ≃ ℤ₉", `q(x) = −(2/9)x²`, "The subgroup L ⊂ D is generated
by the vector (1,−2) and is isomorphic to ℤ₃", "Boundary Wilson lines are labeled by
a ∈ {0,1,2}. The boundary associator is h′_bry(a,b,c) = −(1/3) a [(b+c)/3]"). The loop sum is
this file's own invariant; the paper does not define it. Values are integers in units of 1/3,
compared mod 3.
-/
namespace Obelisk.Lemma0

/-- The boundary associator, in units of 1/3. -/
def h (a b c : Fin 3) : Int := -((a.val : Int) * (if b.val + c.val ≥ 3 then 1 else 0))

/-- It is a 3-cocycle: the pentagon holds for all 81 quadruples (mod 3). -/
theorem h_pentagon : ∀ a b c d : Fin 3,
    (h b c d + h a (b + c) d + h a b c - (h (a + b) c d + h a b (c + d))) % 3 = 0 := by
  decide

/-- The coboundary of a relabelling `β` (in units of 1/3). -/
def cob (β : Fin 3 → Fin 3 → Int) (a b c : Fin 3) : Int :=
  β b c - β (a + b) c + β a (b + c) - β a b

/-- The loop sum over the middle label. -/
def loop (f : Fin 3 → Fin 3 → Fin 3 → Int) (a c : Fin 3) : Int := f a 0 c + f a 1 c + f a 2 c

/-- **1. Invariance.** Every coboundary has zero loop sum, exactly (not only mod 3). -/
theorem loop_kills_coboundary (β : Fin 3 → Fin 3 → Int) (a c : Fin 3) : loop (cob β) a c = 0 := by
  match a, c with
  | 0, 0 => simp [loop, cob] <;> omega
  | 0, 1 => simp [loop, cob] <;> omega
  | 0, 2 => simp [loop, cob] <;> omega
  | 1, 0 => simp [loop, cob] <;> omega
  | 1, 1 => simp [loop, cob] <;> omega
  | 1, 2 => simp [loop, cob] <;> omega
  | 2, 0 => simp [loop, cob] <;> omega
  | 2, 1 => simp [loop, cob] <;> omega
  | 2, 2 => simp [loop, cob] <;> omega

/-- **2. Value.** `I_h(a,c) = −ac/3` (mod 1), i.e. `loop h a c ≡ −a·c (mod 3)`. -/
theorem loop_value : ∀ a c : Fin 3, (loop h a c + (a.val : Int) * c.val) % 3 = 0 := by
  decide

/-- The loop sum shifts by a multiple of 3 when the associator shifts by multiples of 3. -/
theorem loop_mod (f g : Fin 3 → Fin 3 → Fin 3 → Int) (a c : Fin 3)
    (hfg : ∀ b, (f a b c - g a b c) % 3 = 0) : (loop f a c - loop g a c) % 3 = 0 := by
  have h0 := hfg 0; have h1 := hfg 1; have h2 := hfg 2
  simp only [loop]; omega

/-- **3a. Not a coboundary**, read at any `(a,c)` with `a·c ≢ 0 (mod 3)`. -/
theorem h_not_coboundary_at (a c : Fin 3) (hac : ((a.val : Int) * c.val) % 3 ≠ 0) :
    ¬ ∃ β : Fin 3 → Fin 3 → Int, ∀ b, (h a b c - cob β a b c) % 3 = 0 := by
  intro ⟨β, hβ⟩
  have hm := loop_mod h (cob β) a c hβ
  have hz := loop_kills_coboundary β a c
  have hv := loop_value a c
  omega

/-- **3b. Not a coboundary.** No relabelling removes the boundary associator. -/
theorem h_not_coboundary :
    ¬ ∃ β : Fin 3 → Fin 3 → Int, ∀ a b c, (h a b c - cob β a b c) % 3 = 0 :=
  fun ⟨β, hβ⟩ => h_not_coboundary_at 1 1 (by decide) ⟨β, fun b => hβ 1 b 1⟩

/-- Coboundary with rational values (standing for ℚ/ℤ lifts). -/
def cobQ (β : Fin 3 → Fin 3 → Rat) (a b c : Fin 3) : Rat :=
  β b c - β (a + b) c + β a (b + c) - β a b

/-- **3c. Over ℚ/ℤ.** No rational relabelling `β` makes `h/3 − δβ` integer-valued. Read at
`a = c = 1`: the three equations sum to `3·(integer) = −1`. (Proof from Megatron's review,
`.arkenos/research/v6-review/l01/L0Rat.lean` in obelisk-v5.) -/
theorem h_not_coboundary_QZ :
    ¬ ∃ β : Fin 3 → Fin 3 → Rat, ∀ a b c, ∃ z : Int, (h a b c : Rat) / 3 - cobQ β a b c = z := by
  rintro ⟨β, hβ⟩
  obtain ⟨z0, e0⟩ := hβ 1 0 1
  obtain ⟨z1, e1⟩ := hβ 1 1 1
  obtain ⟨z2, e2⟩ := hβ 1 2 1
  have h0 : h 1 0 1 = 0 := by decide
  have h1 : h 1 1 1 = 0 := by decide
  have h2 : h 1 2 1 = -1 := by decide
  have f1 : (1 : Fin 3) + 0 = 1 := by decide
  have f2 : (0 : Fin 3) + 1 = 1 := by decide
  have f3 : (1 : Fin 3) + 1 = 2 := by decide
  have f4 : (1 : Fin 3) + 2 = 0 := by decide
  have f5 : (2 : Fin 3) + 1 = 0 := by decide
  simp only [cobQ, h0, h1, h2, f1, f2, f3, f4, f5] at e0 e1 e2
  have key : ((3 * (z0 + z1 + z2) : Int) : Rat) = ((-1 : Int) : Rat) := by
    push_cast
    grind
  have key' : 3 * (z0 + z1 + z2) = -1 := by exact_mod_cast key
  omega

end Obelisk.Lemma0

#print axioms Obelisk.Lemma0.h_pentagon
#print axioms Obelisk.Lemma0.loop_kills_coboundary
#print axioms Obelisk.Lemma0.loop_value
#print axioms Obelisk.Lemma0.h_not_coboundary_at
#print axioms Obelisk.Lemma0.h_not_coboundary
#print axioms Obelisk.Lemma0.h_not_coboundary_QZ
