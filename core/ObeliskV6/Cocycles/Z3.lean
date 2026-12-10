import ObeliskV6.Cocycles.Cyclic

/-!
# Cocycles — Lemma 0: the 3-cocycle on `ℤ/3` that is not a coboundary

Layer `Cocycles`: Lean core only. This module replaces `lemmas/Lemma0.lean`. Every statement of
Lemma 0 is the `n = 3` case of `Cocycles.Cyclic`, which proves it for every `n`:

| Lemma 0 | here |
|---|---|
| `h` | `Cyclic.h` at `n = 3`; the formulas agree (`Cyclic.lemma0_h`) |
| `h_pentagon` | `Cyclic.lemma0_pentagon` |
| `loop` | `Cocycles.loop`; over `ℤ/3` it is Lemma 0's three-term sum (`loop_explicit`) |
| `loop_kills_coboundary` | `Cocycles.loop_kills_coboundary` |
| `loop_value` | `Cyclic.lemma0_loop` |
| `h_not_coboundary_at` | `not_coboundary_at` |
| `h_not_coboundary` | `Cyclic.lemma0_not_coboundary` |
| `h_not_coboundary_QZ` | `not_coboundary_QZ` |

Vocabulary: technical terms are used in the sense of `lemmas/DEFINITIONS.md` in this repository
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
2. for the 3-cocycle `h(a,b,c) = −(a/3)·⌊(b+c)/3⌋`, equal to `−ac/3` (`lemma0_loop`);
3. hence `h` is not a coboundary for any integer 2-cochain `β`, mod 3 (`lemma0_not_coboundary`,
   `not_coboundary_at`), and not over ℚ/ℤ either: no rational `β` makes `h/3 − δβ` integer-valued
   (`not_coboundary_QZ`). For ℤ/3 the two are equivalent (unlike Lemma 4's group).
4. the mirror image `−h` has loop sum `+ac/3`, and a relabelling `a ↦ k·a` multiplies the loop
   sum by `k² ≡ 1 (mod 3)`. So `h` and `−h` are different classes, and no relabelling carries one
   to the other (`mirror_not_relabelling`, `mirror_not_cohomologous`): a handedness.

The associator is Kapustin–Saulina's boundary example (arXiv:1008.0654v2, §5.3 "Examples",
second example: `K = (4 −5; −5 4)`, "D ≃ ℤ₉", `q(x) = −(2/9)x²`, "The subgroup L ⊂ D is generated
by the vector (1,−2) and is isomorphic to ℤ₃", "Boundary Wilson lines are labeled by
a ∈ {0,1,2}. The boundary associator is h′_bry(a,b,c) = −(1/3) a [(b+c)/3]"). The loop sum is
this repository's own invariant; the paper does not define it. Values are integers in units of
1/3, compared mod 3.
-/
namespace ObeliskV6.Cocycles.Z3
open ObeliskV6.Sums ObeliskV6.Cocycles ObeliskV6.Cocycles.Cyclic

/-- Over `ℤ/3` the loop sum is Lemma 0's three-term sum. -/
theorem loop_explicit (f : Fin 3 → Fin 3 → Fin 3 → Int) (a c : Fin 3) :
    loop f a c = f a 0 c + f a 1 c + f a 2 c := by
  show (0 : Int) + f a 0 c + f a 1 c + f a 2 c = f a 0 c + f a 1 c + f a 2 c
  omega

/-- **3a. Not a coboundary**, read at any `(a,c)` with `a·c ≢ 0 (mod 3)`. -/
theorem not_coboundary_at (a c : Fin 3) (hac : ((a.val : Int) * c.val) % 3 ≠ 0) :
    ¬ ∃ β : Fin 3 → Fin 3 → Int, ∀ b, (h a b c - cob β a b c) % 3 = 0 :=
  h_not_coboundary_at a c (fun hd => hac (Int.emod_eq_zero_of_dvd hd))

/-- **3c. Over ℚ/ℤ.** No rational relabelling `β` makes `h/3 − δβ` integer-valued. -/
theorem not_coboundary_QZ :
    ¬ ∃ β : Fin 3 → Fin 3 → Rat, ∀ a b c, ∃ z : Int, (h a b c : Rat) / 3 - cob β a b c = z :=
  h_not_coboundary_Q (by decide)

/-! ## 4. Chirality: `h` and its mirror image `−h`

The mirror image of the associator `h` is `−h`. Its loop sum is `+ac` where `h` has `−ac`. A
relabelling `a ↦ k·a` (`k = 1, 2`) multiplies the loop sum by `k²`, and `k² ≡ 1 (mod 3)`. So no
relabelling, and no coboundary on top of it, carries `h` to `−h`: the two are different classes
that are mirror images of each other. -/

/-- Relabel the labels by `a ↦ k·a`. -/
def relabel (k : Fin 3) (f : Fin 3 → Fin 3 → Fin 3 → Int) (a b c : Fin 3) : Int :=
  f (k * a) (k * b) (k * c)

/-- If `g − δβ ≡ 0 (mod 3)` along the middle label, then `3` divides the loop sum of `g`. -/
theorem three_dvd_loop (g : Fin 3 → Fin 3 → Fin 3 → Int) (β : Fin 3 → Fin 3 → Int) (a c : Fin 3)
    (hβ : ∀ b, (g a b c - cob β a b c) % 3 = 0) : (3 : Int) ∣ loop g a c := by
  have hd := fsum_dvd (3 : Int) (fun b => g a b c - cob β a b c)
    (fun b => Int.dvd_of_emod_eq_zero (hβ b))
  have hz : fsum 3 (fun b => cob β a b c) = 0 := loop_kills_coboundary β a c
  have e : fsum 3 (fun b => g a b c - cob β a b c) = loop g a c := by
    rw [fsum_sub, hz]; exact Int.sub_zero _
  rwa [e] at hd

/-- **4. Chirality.** For `k = 1, 2`, the relabelled `h` and the mirror image `−h` differ by no
coboundary (mod 3). -/
theorem mirror_not_relabelling (k : Fin 3) (hk : k ≠ 0) :
    ¬ ∃ β : Fin 3 → Fin 3 → Int,
      ∀ a b c, (relabel k h a b c - (-(h a b c)) - cob β a b c) % 3 = 0 := by
  rintro ⟨β, hβ⟩
  have hd := three_dvd_loop (fun a b c => relabel k h a b c - (-(h a b c))) β 1 1
    (fun b => hβ 1 b 1)
  clear hβ
  revert hd hk
  revert k
  decide

/-- In particular (`k = 1`), `h` and `−h` are different classes. -/
theorem mirror_not_cohomologous :
    ¬ ∃ β : Fin 3 → Fin 3 → Int, ∀ a b c, (h a b c - (-(h a b c)) - cob β a b c) % 3 = 0 := by
  rintro ⟨β, hβ⟩
  have hd := three_dvd_loop (fun a b c => h a b c - (-(h a b c))) β 1 1 (fun b => hβ 1 b 1)
  clear hβ
  revert hd
  decide

end ObeliskV6.Cocycles.Z3
