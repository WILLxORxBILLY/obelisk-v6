import ObeliskV6.Cocycles.Cyclic

/-!
# Cocycles — the 3-cocycle `h` on ℤ/3 admits no braiding (Lemma 10)

Lean core only. This module was `lemmas/Lemma10.lean`. Lemma 10 had its own copy of `h`. It is
gone: `w` is now `ObeliskV6.Cocycles.Cyclic.h` at `n = 3`, divided by 3, and the proof of
`no_braiding` reads `h` through `Cyclic.lemma0_h`. The other definitions and proofs are
unchanged. "Lemma 0" below is `ObeliskV6.Cocycles.Z3`; "Lemma 5" is `ObeliskV6.Cocycles.BraidedZ2`;
"Lemma 2" is `ObeliskV6.Forms.PrimeSquare`.

Lemma 0's associator on `D = ℤ/3`, `h(a,b,c) = −a·⌊(b+c)/3⌋` (units of 1/3), is a non-trivial
3-cocycle. A **braiding** on `Vec^h_D` is a function `c : D × D → ℚ/ℤ` satisfying both hexagon
equations `H1`, `H2` below, a scalar form of the hexagon axioms for `Vec^h_D` (hexagon axioms:
DGNO arXiv:0906.0620 §1.1, citing Joyal–Street; the scalar reduction is not cited). The form is
checked inside this file: the same equations accept the trivial ℤ/3 cocycle and
the twisted ℤ/2 one (`ansatz_table`, `z2_twisted_braids`).
Vocabulary: technical terms are used in the sense of `lemmas/DEFINITIONS.md` (each with a quoted
source and location). Terms it marks UNSOURCED appear only in passages marked *reading*: physical
interpretations, not defined or proved in this module.
*Reading* (not proved): objects that braid can be moved past each other in a plane; objects
that cannot braid are confined to a boundary or need a bulk.

Proved here, by counting only (CORE):
1. **No braiding exists** for Lemma 0's associator, with `c` taking **any rational values** modulo
   integers (`no_braiding`). The proof is a certificate: five hexagon equations, added with integer
   weights `−1, −1, 2, −1, 1`, cancel every value of `c` and leave `2/3`, which is not an integer.
   The certificate was found by exact linear algebra (`.arkenos/runs/lemmas9-11/certificate.py` in
   obelisk-v5) and is checked here by the kernel.
2. **Contrast, ℤ/2:** Lemma 5's twisted associator `ω = abc/2` does admit braidings (`q(1) = ±i`),
   re-checked here with `c(a,b) = ±ab/4` (`z2_twisted_braids`).
3. **Within the ansatz** `ω = w·a·⌊(b+c)/n⌋/n`, `c = t·ab/(2n²)` (the same hexagon equations as
   (1) and Lemma 5, in integer units): for `n = 1, …, 5` there are exactly 2, 4, 3, 8, 5 parameter
   pairs `(w, t)` (at `n = 1` the two pairs give the same braiding, so 1 structure; for `n = 2..5`
   pairs and structures agree);
   for `n = 1, 3, 5` all have `w = 0`; on ℤ/4 half have `w = 2` (`ansatz_table`). These are also
   controls: the same equations accept the trivial ℤ/3 associator and the twisted ℤ/2 one, so
   (1) is not a convention artefact. That for every odd `n` only the trivial associator braids
   (generally: only classes of order ≤ 2) is standard, cited from memory, not proved; (1) is the
   general statement for ℤ/3.

Reading (not proved): Lemma 0's ℤ/3 lines are boundary lines that cannot be lifted to a braided
(2+1D-bulk-free) theory; their anomaly is exactly what forces the ℤ/9 bulk of Lemma 2. That
anomalous symmetries have no braided/symmetric realisation is standard (cited as background:
Kapustin–Saulina arXiv:1008.0654 §5.3; Zhang–Sierra–Molina-Vilaplana JHEP06(2026)083 §3.2).
-/
namespace ObeliskV6.Cocycles.Hexagon

open ObeliskV6.Cocycles.Cyclic

/-- The associator `h` on `ℤ/3` (`Cocycles.Cyclic.h`), as a rational number: `h/3`. -/
def w (a b c : Fin 3) : Rat := (h a b c : Rat) / 3

/-- First hexagon, value in ℚ (must be an integer). -/
def H1 (c : Fin 3 → Fin 3 → Rat) (a b d : Fin 3) : Rat :=
  w b d a + c a (b + d) + w a b d - c a b - w b a d - c a d

/-- Second hexagon. -/
def H2 (c : Fin 3 → Fin 3 → Rat) (a b d : Fin 3) : Rat :=
  -w d a b + c (a + b) d - w a b d - c a d + w a d b - c b d

/-- **No braiding, over ℚ/ℤ.** -/
theorem no_braiding :
    ¬ ∃ c : Fin 3 → Fin 3 → Rat,
      (∀ a b d, ∃ m : Int, H1 c a b d = m) ∧ (∀ a b d, ∃ m : Int, H2 c a b d = m) := by
  rintro ⟨c, h1, h2⟩
  obtain ⟨m1, e1⟩ := h1 1 0 0
  obtain ⟨m2, e2⟩ := h1 1 1 1
  obtain ⟨m3, e3⟩ := h2 1 1 1
  obtain ⟨m4, e4⟩ := h1 1 1 2
  obtain ⟨m5, e5⟩ := h2 2 2 1
  simp only [H1, H2, w, lemma0_h] at e1 e2 e3 e4 e5
  have s1 : (0 : Fin 3) + 0 = 0 := by decide
  have s2 : (1 : Fin 3) + 1 = 2 := by decide
  have s3 : (1 : Fin 3) + 2 = 0 := by decide
  have s4 : (2 : Fin 3) + 2 = 1 := by decide
  rw [s1] at e1
  rw [s2] at e2 e3
  rw [s3] at e4
  rw [s4] at e5
  simp at e1 e2 e3 e4 e5
  have e : ((3 * (-m1 - m2 + 2 * m3 - m4 + m5) : Int) : Rat) = 2 := by
    push_cast; grind
  have : (3 * (-m1 - m2 + 2 * m3 - m4 + m5) : Int) = 2 := by exact_mod_cast e
  omega

/-! ## Contrast: ℤ/2 twisted associator does braid (units of 1/8) -/

def om2 (a b c : Fin 2) : Int := 4 * (a.val * b.val * c.val)

def hex2 (t : Int) : Bool :=
  [0, 1].all fun (a : Fin 2) => [0, 1].all fun (b : Fin 2) => [0, 1].all fun (d : Fin 2) =>
    (om2 b d a + t * a.val * (b + d).val + om2 a b d - (t * a.val * b.val + om2 b a d + t * a.val * d.val)) % 8 == 0 &&
    (-om2 d a b + t * (a + b).val * d.val - om2 a b d - (t * a.val * d.val - om2 a d b + t * b.val * d.val)) % 8 == 0

/-- `q(1) = ±i` (`t = 2, 6`) braid the twisted ℤ/2 associator; `t = 0, 4` do not. -/
theorem z2_twisted_braids : [0, 1, 2, 3, 4, 5, 6, 7].filter hex2 = [2, 6] := by decide +kernel

/-! ## Restricted ansatz on ℤ/n -/

def omN (n w a b c : Nat) : Int := 2 * n * w * a * (if b + c ≥ n then 1 else 0)

def hexN (n w t : Nat) : Bool :=
  let M : Int := 2 * n * n
  (List.range n).all fun a => (List.range n).all fun b => (List.range n).all fun d =>
    (omN n w b d a + (t * a * ((b + d) % n) : Int) + omN n w a b d
      - ((t * a * b : Int) + omN n w b a d + (t * a * d : Int))) % M == 0 &&
    (-omN n w d a b + (t * ((a + b) % n) * d : Int) - omN n w a b d
      - ((t * a * d : Int) - omN n w a d b + (t * b * d : Int))) % M == 0

def ansatz (n : Nat) : List (Nat × Nat) :=
  ((List.range n).flatMap fun w => (List.range (2 * n * n)).map fun t => (w, t)).filter
    fun p => hexN n p.1 p.2

theorem ansatz_table :
    [1, 2, 3, 4, 5].map (fun n => (ansatz n).length) = [2, 4, 3, 8, 5] ∧
    [1, 3, 5].all (fun n => (ansatz n).all (fun p => p.1 == 0)) = true ∧
    ((ansatz 4).filter (fun p => p.1 == 2)).length = 4 := by
  decide +kernel

end ObeliskV6.Cocycles.Hexagon
