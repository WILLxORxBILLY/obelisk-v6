/-!
# Lemma 0 — the boundary's secondary invariant

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma0.lean`.

Boundary lines carry labels in `D = ℤ/3`. Their junctions carry an associator
`h : D³ → ℚ/ℤ`. Relabelling junctions by `β : D² → ℚ/ℤ` changes `h` by the coboundary
`δβ(a,b,c) = β(b,c) − β(a+b,c) + β(a,b+c) − β(a,b)`, so `h` is gauge, not observable.

The loop sum `I_h(a,c) = Σ_{b ∈ D} h(a,b,c)` is:
1. invariant under every relabelling (`loop_kills_coboundary`);
2. for the boundary associator `h(a,b,c) = −(a/3)·⌊(b+c)/3⌋`, equal to `−ac/3` (`loop_value`);
3. hence `h` is not a coboundary (`h_not_coboundary`, `h_not_coboundary_at`).

The associator is Kapustin–Saulina's boundary example (arXiv:1008.0654, §5.3: bulk ℤ/9,
lines ending on the boundary ℤ/3, boundary lines ℤ/3). Values are integers in units of 1/3,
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

end Obelisk.Lemma0

#print axioms Obelisk.Lemma0.h_pentagon
#print axioms Obelisk.Lemma0.loop_kills_coboundary
#print axioms Obelisk.Lemma0.loop_value
#print axioms Obelisk.Lemma0.h_not_coboundary_at
#print axioms Obelisk.Lemma0.h_not_coboundary
