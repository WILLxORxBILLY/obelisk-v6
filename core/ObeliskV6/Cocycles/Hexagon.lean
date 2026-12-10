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

Proved here:
1. **No braiding exists** for Lemma 0's associator, with `c` taking **any rational values** modulo
   integers (`no_braiding`). The proof is a certificate: five hexagon equations, added with integer
   weights `−1, −1, 2, −1, 1`, cancel every value of `c` and leave `2/3`, which is not an integer.
   The certificate was found by exact linear algebra outside this repository and is checked here
   by the kernel.
2. **Contrast, ℤ/2:** Lemma 5's twisted associator `ω = abc/2` does admit braidings (`q(1) = ±i`),
   re-checked here with `c(a,b) = ±ab/4` (`z2_twisted_braids`).
3. **Within the ansatz** `ω = w·a·⌊(b+c)/n⌋/n`, `c = t·ab/(2n²)` (the same hexagon equations as
   (1) and Lemma 5, in integer units): for `n = 1, …, 5` there are exactly 2, 4, 3, 8, 5 parameter
   pairs `(w, t)` (at `n = 1` the two pairs give the same braiding, so 1 structure; for `n = 2..5`
   pairs and structures agree);
   for `n = 1, 3, 5` all have `w = 0`; on ℤ/4 half have `w = 2` (`ansatz_table`). These are also
   controls: the same equations accept the trivial ℤ/3 associator and the twisted ℤ/2 one, so
   (1) is not a convention artefact.
4. **No braiding exists for `h` on `ℤ/n`, every `n ≥ 3`** (`no_braiding_all`), with `c` taking any
   rational values modulo integers. `wN`, `H1N`, `H2N` are `w`, `H1`, `H2` with `3` replaced by `n`
   (`wN_three`; `no_braiding_from_all` is (1) again, as the case `n = 3`). Proof: the first hexagon
   at `(1, k, 1)` gives `c(1,k) − k·c(1,1) ∈ ℤ` by induction on `k`, and closing the row at
   `k = n − 1` gives `n·c(1,1) + 1/n ∈ ℤ`; the second hexagon at `(k, 1, 1)` gives
   `n·c(1,1) − 1/n ∈ ℤ` the same way; so `2/n ∈ ℤ`, false for `n ≥ 3`. The proof was written by an
   external agent against the fixed statement and accepted by `lake comparator` (run without its
   sandbox) on 9 Dec 2026.
5. **`k·h` on `ℤ/n` admits a braiding exactly when `n ∣ 2k`** (`braids_iff`; every `n ≥ 1`, every
   integer `k`; `wK`, `H1K`, `H2K` are `wN`, `H1N`, `H2N` with `h` replaced by `k·h`, `wK_one`).
   Only if (`braids_only_if`): the argument of (4) with `k` carried gives `2k/n ∈ ℤ`. If
   (`braids_if`): `c(a,b) = k·a·b/n²` makes the first hexagon `−(2k/n)·a·⌊(b+d)/n⌋` and the second
   `0`. This is a statement about the cocycles `k·h` and these two equations. The fact is in the
   literature in terms of classes: only classes of order ≤ 2 admit a braiding (Galindo–Jaramillo
   arXiv:1606.01414v4, Theorem 4.8 and Corollary 4.9: the classes that admit a solution of the
   hexagon equation number `|A/2A|`; Remark 4.2 writes the braiding `ab/(2n)` of the order-2
   class of `ℤ/n`, `n` even). `[h]` has order `n` (`Cyclic.h_order_exact`), so the two agree.
   The proof was written by an external agent against the fixed statement and accepted by
   `lake comparator` (run without its sandbox) on 9 Dec 2026.
6. **The class decides** (`braidsG_iff_of_cohomologous`): for any functions `ω`, `ω'` of three
   elements of `ℤ/n`, if `ω' − ω − δβ` is integer-valued for some `β` (`δβ` is `Cocycles.cob β`),
   then `ω` admits a braiding exactly when `ω'` does. The braiding moves by
   `c ↦ c − (β(a,b) − β(b,a))`. No cocycle condition is used. With (5): any `ω` that differs from
   `k·h/n` by a coboundary and integers admits a braiding exactly when `n ∣ 2k`
   (`braidsG_iff_dvd`). `H1G`, `H2G`, `BraidsG` are `H1K`, `H2K`, `Braids` for a general `ω`
   (`braids_iff_braidsG`). Proof of `braidsG_iff_of_cohomologous` by the same external agent,
   accepted the same way on 9 Dec 2026; `braids_iff_braidsG` and `braidsG_iff_dvd` are
   compositions written here.
7. **Every 3-cocycle on `ℤ/n` modulo the integers is a multiple of `h` up to a coboundary**
   (`cocycle_is_multiple_of_h`, every `n ≥ 1`): for `ω` whose coboundary is integer-valued there
   are an integer `k` and a `β` with `ω − k·h/n − δβ` integer-valued. With `Cyclic.h_order_exact`
   this is the statement that `[h]` generates a cyclic group of order `n`. Explicitly, with
   `F(c) = Σ_{t<n} ω(1,t,c)`: `n·F(1)` is an integer, `k = −n·F(1)`, and
   `β(a,b) = −Σ_{y<a} ω(1,y,b) + ω(0,0,b) + F(1)·a·b/n`. With (6): a 3-cocycle on `ℤ/n` admits a
   braiding exactly when `n ∣ 2k` for its `k` (`cocycle_braids_iff_dvd`). The recipe was derived in
   this repository's sessions from the cocycle identity and checked exactly for `n ≤ 9`; the Lean
   proof of `cocycle_is_multiple_of_h` was written by the same external agent on 10 Dec 2026;
   `cocycle_braids_iff_dvd` is a composition written here.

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

/-! ## Every `n ≥ 3` -/

/-- The associator `h` on `ℤ/n` (`Cocycles.Cyclic.h`), as a rational number: `h/n`. -/
def wN {n : Nat} (a b c : Fin n) : Rat := (h a b c : Rat) / n

/-- First hexagon on `ℤ/n`, value in ℚ (must be an integer). -/
def H1N {n : Nat} (c : Fin n → Fin n → Rat) (a b d : Fin n) : Rat :=
  wN b d a + c a (b + d) + wN a b d - c a b - wN b a d - c a d

/-- Second hexagon on `ℤ/n`. -/
def H2N {n : Nat} (c : Fin n → Fin n → Rat) (a b d : Fin n) : Rat :=
  -wN d a b + c (a + b) d - wN a b d - c a d + wN a d b - c b d

/-- `wN` written out. -/
theorem wN_eq {n : Nat} (a b d : Fin n) :
    wN a b d = -((a.val : Rat) * (((b.val + d.val) / n : Nat) : Rat)) / n := by
  unfold wN h Q; push_cast; rfl

/-- Addition in `Fin n` without wrap-around. -/
theorem fin_add_mk {n : Nat} (a b : Nat) (ha : a < n) (hb : b < n) (hab : a + b < n) :
    (⟨a, ha⟩ + ⟨b, hb⟩ : Fin n) = ⟨a + b, hab⟩ :=
  Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hab])

/-- `(n − 1) + 1 = 0` in `Fin n`. -/
theorem fin_add_wrap {n : Nat} (ha : n - 1 < n) (hb : 1 < n) :
    (⟨n - 1, ha⟩ + ⟨1, hb⟩ : Fin n) = ⟨0, by omega⟩ :=
  Fin.ext (by simp [Fin.val_add, Nat.sub_add_cancel (by omega : 1 ≤ n)])

/-- `2` is not a multiple of `n` when `n ≥ 3`. -/
theorem two_ne_mul (n : Nat) (hn : 3 ≤ n) (K : Int) : (2 : Int) ≠ (n : Int) * K := by
  intro h
  by_cases hK : K ≤ 0
  · have : (n : Int) * K ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hK
    omega
  · have : (n : Int) * 1 ≤ (n : Int) * K := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- **No braiding for `h` on `ℤ/n`, every `n ≥ 3`, over ℚ/ℤ.** -/
theorem no_braiding_all (n : Nat) (hn : 3 ≤ n) :
    ¬ ∃ c : Fin n → Fin n → Rat,
      (∀ a b d, ∃ m : Int, H1N c a b d = m) ∧ (∀ a b d, ∃ m : Int, H2N c a b d = m) := by
  rintro ⟨c, h1, h2⟩
  have hn1 : 1 < n := by omega
  have hnne : (n : Rat) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hinv : (n : Rat) * (n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hnne
  have hdiv : n / n = 1 := Nat.div_self (by omega)
  have hsub : n - 1 + 1 = n := by omega
  let one : Fin n := ⟨1, hn1⟩
  let x := c one one
  -- the row c(1, k)
  have row : ∀ k (hk : k < n), ∃ m : Int, c one ⟨k, hk⟩ = (k : Rat) * x + m := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨m, hm⟩ := h1 one ⟨0, hk⟩ ⟨0, hk⟩
      rw [H1N, fin_add_mk 0 0 hk hk (by omega), wN_eq, wN_eq, wN_eq] at hm
      simp at hm
      exact ⟨-m, by push_cast; grind⟩
    | succ k ih =>
      intro hk
      obtain ⟨m, hm⟩ := ih (by omega)
      obtain ⟨m', hm'⟩ := h1 one ⟨k, by omega⟩ one
      rw [H1N, fin_add_mk k 1 (by omega) hn1 hk, wN_eq one ⟨k, _⟩ one,
        Nat.div_eq_of_lt hk] at hm'
      exact ⟨m + m', by push_cast; grind⟩
  -- the column c(k, 1)
  have col : ∀ k (hk : k < n), ∃ m : Int, c ⟨k, hk⟩ one = (k : Rat) * x + m := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨m, hm⟩ := h2 ⟨0, hk⟩ ⟨0, hk⟩ one
      rw [H2N, fin_add_mk 0 0 hk hk (by omega), wN_eq, wN_eq, wN_eq] at hm
      simp at hm
      exact ⟨-m, by push_cast; grind⟩
    | succ k ih =>
      intro hk
      obtain ⟨m, hm⟩ := ih (by omega)
      obtain ⟨m', hm'⟩ := h2 ⟨k, by omega⟩ one one
      rw [H2N, fin_add_mk k 1 (by omega) hn1 hk, wN_eq one ⟨k, _⟩ one,
        Nat.div_eq_of_lt hk] at hm'
      exact ⟨m + m', by push_cast; grind⟩
  -- close the row and the column
  obtain ⟨r0, hr0⟩ := row 0 (by omega)
  obtain ⟨r1, hr1⟩ := row (n - 1) (by omega)
  obtain ⟨c0, hc0⟩ := col 0 (by omega)
  obtain ⟨c1, hc1⟩ := col (n - 1) (by omega)
  obtain ⟨a, ha⟩ := h1 one ⟨n - 1, by omega⟩ one
  obtain ⟨b, hb⟩ := h2 ⟨n - 1, by omega⟩ one one
  rw [H1N, fin_add_wrap (by omega) hn1, wN_eq one ⟨n - 1, _⟩ one] at ha
  rw [H2N, fin_add_wrap (by omega) hn1, wN_eq one ⟨n - 1, _⟩ one] at hb
  have hq : (n - 1 + one.val) / n = 1 := by
    show (n - 1 + 1) / n = 1
    rw [hsub, hdiv]
  have hv : ((one.val : Nat) : Rat) = 1 := by
    show ((1 : Nat) : Rat) = 1
    simp
  rw [hq, hv] at ha hb
  have hcast : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
    have h := congrArg (fun m : Nat => (m : Rat)) hsub
    push_cast at h
    grind
  rw [hcast] at hr1 hc1
  have key : (2 : Rat) = (n : Rat) * (((b - c0 + c1) - (a - r0 + r1) : Int) : Rat) := by
    push_cast
    simp at hr0 hc0
    grind
  exact two_ne_mul n hn _ (by exact_mod_cast key)

/-- At `n = 3` the general definitions are the module's own. -/
theorem wN_three (a b c : Fin 3) : wN a b c = w a b c := rfl

/-- The module's `no_braiding` (ℤ/3) is the case `n = 3`. -/
theorem no_braiding_from_all :
    ¬ ∃ c : Fin 3 → Fin 3 → Rat,
      (∀ a b d, ∃ m : Int, H1 c a b d = m) ∧ (∀ a b d, ∃ m : Int, H2 c a b d = m) :=
  no_braiding_all 3 (by omega)

/-! ## Which multiples `k·h` braid: exactly `n ∣ 2k` -/

/-- The class `k·h` on `ℤ/n` (`Cocycles.Cyclic.h`), as a rational number: `k·h/n`. -/
def wK {n : Nat} (k : Int) (a b c : Fin n) : Rat := ((k * h a b c : Int) : Rat) / n

/-- First hexagon for `k·h` on `ℤ/n`, value in ℚ (must be an integer). -/
def H1K {n : Nat} (k : Int) (c : Fin n → Fin n → Rat) (a b d : Fin n) : Rat :=
  wK k b d a + c a (b + d) + wK k a b d - c a b - wK k b a d - c a d

/-- Second hexagon for `k·h` on `ℤ/n`. -/
def H2K {n : Nat} (k : Int) (c : Fin n → Fin n → Rat) (a b d : Fin n) : Rat :=
  -wK k d a b + c (a + b) d - wK k a b d - c a d + wK k a d b - c b d

/-- A braiding for `k·h` on `ℤ/n` exists: some `c` makes both hexagons integer-valued. -/
def Braids (n : Nat) (k : Int) : Prop :=
  ∃ c : Fin n → Fin n → Rat,
    (∀ a b d, ∃ m : Int, H1K k c a b d = m) ∧ (∀ a b d, ∃ m : Int, H2K k c a b d = m)

/-- `wK` written out. -/
theorem wK_eq {n : Nat} (k : Int) (a b d : Fin n) :
    wK k a b d = -((k : Rat) * (a.val : Rat) * (((b.val + d.val) / n : Nat) : Rat)) / n := by
  unfold wK h Q
  generalize (b.val + d.val) / n = q
  push_cast
  grind

/-- `(a + b).val`, cast to `Rat`, is `a + b - n·⌊(a+b)/n⌋`. -/
theorem val_add_cast {n : Nat} (a b : Fin n) :
    ((a + b).val : Rat) = (a.val : Rat) + b.val - (n : Rat) * (((a.val + b.val) / n : Nat) : Rat) := by
  have h := Nat.mod_add_div (a.val + b.val) n
  rw [Fin.val_add]
  have h' := congrArg (fun m : Nat => (m : Rat)) h
  push_cast at h'
  grind

/-- Only if: the row and column sums force `n ∣ 2k`. -/
theorem braids_only_if (n : Nat) (hn : 0 < n) (k : Int) (hb : Braids n k) : (n : Int) ∣ 2 * k := by
  by_cases h1n : n = 1
  · subst h1n; exact ⟨2 * k, by omega⟩
  obtain ⟨c, h1, h2⟩ := hb
  have hn1 : 1 < n := by omega
  have hnne : (n : Rat) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hinv : (n : Rat) * (n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hnne
  have hdiv : n / n = 1 := Nat.div_self (by omega)
  have hsub : n - 1 + 1 = n := by omega
  let one : Fin n := ⟨1, hn1⟩
  let x := c one one
  have row : ∀ j (hj : j < n), ∃ m : Int, c one ⟨j, hj⟩ = (j : Rat) * x + m := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨m, hm⟩ := h1 one ⟨0, hj⟩ ⟨0, hj⟩
      rw [H1K, fin_add_mk 0 0 hj hj (by omega), wK_eq, wK_eq, wK_eq] at hm
      simp at hm
      exact ⟨-m, by push_cast; grind⟩
    | succ j ih =>
      intro hj
      obtain ⟨m, hm⟩ := ih (by omega)
      obtain ⟨m', hm'⟩ := h1 one ⟨j, by omega⟩ one
      rw [H1K, fin_add_mk j 1 (by omega) hn1 hj, wK_eq k one ⟨j, _⟩ one,
        Nat.div_eq_of_lt hj] at hm'
      exact ⟨m + m', by push_cast; grind⟩
  have col : ∀ j (hj : j < n), ∃ m : Int, c ⟨j, hj⟩ one = (j : Rat) * x + m := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨m, hm⟩ := h2 ⟨0, hj⟩ ⟨0, hj⟩ one
      rw [H2K, fin_add_mk 0 0 hj hj (by omega), wK_eq, wK_eq, wK_eq] at hm
      simp at hm
      exact ⟨-m, by push_cast; grind⟩
    | succ j ih =>
      intro hj
      obtain ⟨m, hm⟩ := ih (by omega)
      obtain ⟨m', hm'⟩ := h2 ⟨j, by omega⟩ one one
      rw [H2K, fin_add_mk j 1 (by omega) hn1 hj, wK_eq k one ⟨j, _⟩ one,
        Nat.div_eq_of_lt hj] at hm'
      exact ⟨m + m', by push_cast; grind⟩
  obtain ⟨r0, hr0⟩ := row 0 (by omega)
  obtain ⟨r1, hr1⟩ := row (n - 1) (by omega)
  obtain ⟨c0, hc0⟩ := col 0 (by omega)
  obtain ⟨c1, hc1⟩ := col (n - 1) (by omega)
  obtain ⟨a, ha⟩ := h1 one ⟨n - 1, by omega⟩ one
  obtain ⟨b, hb⟩ := h2 ⟨n - 1, by omega⟩ one one
  rw [H1K, fin_add_wrap (by omega) hn1, wK_eq k one ⟨n - 1, _⟩ one] at ha
  rw [H2K, fin_add_wrap (by omega) hn1, wK_eq k one ⟨n - 1, _⟩ one] at hb
  have hq : (n - 1 + one.val) / n = 1 := by
    show (n - 1 + 1) / n = 1
    rw [hsub, hdiv]
  have hv : ((one.val : Nat) : Rat) = 1 := by
    show ((1 : Nat) : Rat) = 1
    simp
  rw [hq, hv] at ha hb
  have hcast : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
    have h := congrArg (fun m : Nat => (m : Rat)) hsub
    push_cast at h
    grind
  rw [hcast] at hr1 hc1
  have key : ((2 * k : Int) : Rat) = (n : Rat) * (((b - c0 + c1) - (a - r0 + r1) : Int) : Rat) := by
    push_cast
    simp at hr0 hc0
    grind
  exact ⟨_, by exact_mod_cast key⟩

/-- If: `c(a,b) = k·a·b/n²` works whenever `n ∣ 2k`. -/
theorem braids_if (n : Nat) (hn : 0 < n) (k : Int) (hd : (n : Int) ∣ 2 * k) : Braids n k := by
  obtain ⟨s, hs⟩ := hd
  have hnne : (n : Rat) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hinv : (n : Rat) * (n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hnne
  have hsR : (2 : Rat) * k = (n : Rat) * s := by exact_mod_cast hs
  refine ⟨fun a b => (k : Rat) * a.val * b.val / ((n : Rat) * n), ?_, ?_⟩
  · intro a b d
    refine ⟨-(s * a.val * (((b.val + d.val) / n : Nat) : Int)), ?_⟩
    have hbd := val_add_cast b d
    have hcomm : (d.val + a.val) / n = (a.val + d.val) / n := by rw [Nat.add_comm]
    rw [H1K, wK_eq, wK_eq, wK_eq, hcomm]
    generalize (b.val + d.val) / n = q1 at *
    generalize (a.val + d.val) / n = q2 at *
    push_cast
    rw [hbd]
    grind
  · intro a b d
    refine ⟨0, ?_⟩
    have hab := val_add_cast a b
    have hcomm : (d.val + b.val) / n = (b.val + d.val) / n := by rw [Nat.add_comm]
    rw [H2K, wK_eq, wK_eq, wK_eq, hcomm]
    generalize (a.val + b.val) / n = q1 at *
    generalize (b.val + d.val) / n = q2 at *
    push_cast
    rw [hab]
    grind

/-- **`k·h` on `ℤ/n` admits a braiding exactly when `n ∣ 2k`** (`n ≥ 1`, any integer `k`). -/
theorem braids_iff (n : Nat) (hn : 0 < n) (k : Int) : Braids n k ↔ (n : Int) ∣ 2 * k :=
  ⟨braids_only_if n hn k, braids_if n hn k⟩

/-- At `k = 1` the definitions are those of the previous section. -/
theorem wK_one {n : Nat} (a b c : Fin n) : wK 1 a b c = wN a b c := by
  unfold wK wN; simp

/-! ## The class decides -/

/-- First hexagon for any `ω` on `ℤ/n`, value in ℚ (must be an integer). -/
def H1G {n : Nat} (ω : Fin n → Fin n → Fin n → Rat) (c : Fin n → Fin n → Rat) (a b d : Fin n) : Rat :=
  ω b d a + c a (b + d) + ω a b d - c a b - ω b a d - c a d

/-- Second hexagon for any `ω` on `ℤ/n`. -/
def H2G {n : Nat} (ω : Fin n → Fin n → Fin n → Rat) (c : Fin n → Fin n → Rat) (a b d : Fin n) : Rat :=
  -ω d a b + c (a + b) d - ω a b d - c a d + ω a d b - c b d

/-- A braiding for `ω` exists: some `c` makes both hexagons integer-valued. -/
def BraidsG {n : Nat} (ω : Fin n → Fin n → Fin n → Rat) : Prop :=
  ∃ c : Fin n → Fin n → Rat,
    (∀ a b d, ∃ m : Int, H1G ω c a b d = m) ∧ (∀ a b d, ∃ m : Int, H2G ω c a b d = m)

/-- Addition in `Fin n` commutes. -/
theorem fin_add_comm' {n : Nat} (a b : Fin n) : a + b = b + a :=
  Fin.ext (by simp [Fin.val_add, Nat.add_comm])

/-- One direction: gauge by `c' = c − (β(a,b) − β(b,a))`. -/
theorem braidsG_of_cohomologous {n : Nat} (ω ω' : Fin n → Fin n → Fin n → Rat)
    (β : Fin n → Fin n → Rat)
    (hβ : ∀ a b c, ∃ m : Int, ω' a b c - ω a b c - cob β a b c = m) :
    BraidsG ω → BraidsG ω' := by
  rintro ⟨c, h1, h2⟩
  refine ⟨fun a b => c a b - (β a b - β b a), ?_, ?_⟩
  · intro a b d
    obtain ⟨m, hm⟩ := h1 a b d
    obtain ⟨p1, hp1⟩ := hβ b d a
    obtain ⟨p2, hp2⟩ := hβ a b d
    obtain ⟨p3, hp3⟩ := hβ b a d
    refine ⟨m + p1 + p2 - p3, ?_⟩
    have e1 : d + a = a + d := fin_add_comm' d a
    have e2 : b + a = a + b := fin_add_comm' b a
    unfold H1G at hm ⊢
    unfold cob at hp1 hp2 hp3
    rw [e1] at hp1
    rw [e2] at hp3
    dsimp only
    push_cast
    grind
  · intro a b d
    obtain ⟨m, hm⟩ := h2 a b d
    obtain ⟨p1, hp1⟩ := hβ d a b
    obtain ⟨p2, hp2⟩ := hβ a b d
    obtain ⟨p3, hp3⟩ := hβ a d b
    refine ⟨m - p1 - p2 + p3, ?_⟩
    have e1 : d + b = b + d := fin_add_comm' d b
    have e2 : d + a = a + d := fin_add_comm' d a
    unfold H2G at hm ⊢
    unfold cob at hp1 hp2 hp3
    rw [e1] at hp3
    rw [e2] at hp1
    dsimp only
    push_cast
    grind

/-- **Whether a braiding exists depends only on `ω` modulo coboundaries and integers.** -/
theorem braidsG_iff_of_cohomologous {n : Nat} (ω ω' : Fin n → Fin n → Fin n → Rat)
    (β : Fin n → Fin n → Rat)
    (hβ : ∀ a b c, ∃ m : Int, ω' a b c - ω a b c - cob β a b c = m) :
    BraidsG ω ↔ BraidsG ω' := by
  refine ⟨braidsG_of_cohomologous ω ω' β hβ, braidsG_of_cohomologous ω' ω (fun a b => -β a b) ?_⟩
  intro a b c
  obtain ⟨m, hm⟩ := hβ a b c
  refine ⟨-m, ?_⟩
  unfold cob at hm ⊢
  push_cast
  grind

/-- `Braids n k` is `BraidsG` of `k·h/n`. -/
theorem braids_iff_braidsG (n : Nat) (k : Int) : Braids n k ↔ BraidsG (fun a b c : Fin n => wK k a b c) :=
  Iff.rfl

/-- **Any `ω` that differs from `k·h/n` by a coboundary and integers admits a braiding exactly when
`n ∣ 2k`.** -/
theorem braidsG_iff_dvd (n : Nat) (hn : 0 < n) (k : Int) (ω : Fin n → Fin n → Fin n → Rat)
    (β : Fin n → Fin n → Rat)
    (hβ : ∀ a b c, ∃ m : Int, ω a b c - wK k a b c - cob β a b c = m) :
    BraidsG ω ↔ (n : Int) ∣ 2 * k :=
  (braidsG_iff_of_cohomologous (fun a b c => wK k a b c) ω β hβ).symm.trans
    ((braids_iff_braidsG n k).symm.trans (braids_iff n hn k))

/-! ## Every cocycle is a multiple of `h` -/

/-- `x mod n` as an element of `Fin n`. -/
def finMod (n : Nat) (hn : 0 < n) (x : Nat) : Fin n := ⟨x % n, Nat.mod_lt _ hn⟩

/-- `rowSum x c = Σ_{y<x} ω(1, y, c)`; `rowSum n c` is the sum over the whole group. -/
def rowSum {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat) : Nat → Fin n → Rat
  | 0, _ => 0
  | x + 1, c => rowSum hn ω x c + ω (finMod n hn 1) (finMod n hn x) c

/-- `finMod` turns addition of naturals into addition in `Fin n`. -/
theorem finMod_add {n : Nat} (hn : 0 < n) (x y : Nat) : finMod n hn x + finMod n hn y = finMod n hn (x + y) :=
  Fin.ext (by simp [finMod, Fin.val_add, Nat.add_mod])

/-- `finMod (x + n) = finMod x`. -/
theorem finMod_add_n {n : Nat} (hn : 0 < n) (x : Nat) : finMod n hn (x + n) = finMod n hn x :=
  Fin.ext (by simp [finMod])

/-- `finMod n = finMod 0`. -/
theorem finMod_n {n : Nat} (hn : 0 < n) : finMod n hn n = finMod n hn 0 :=
  Fin.ext (by simp [finMod])

/-- `finMod` of the value of `a` is `a`. -/
theorem finMod_val {n : Nat} (hn : 0 < n) (a : Fin n) : finMod n hn a.val = a :=
  Fin.ext (by simp [finMod, Nat.mod_eq_of_lt a.isLt])

/-- `finMod x + b = finMod (x + b)`. -/
theorem finMod_add_fin {n : Nat} (hn : 0 < n) (x : Nat) (b : Fin n) :
    finMod n hn x + b = finMod n hn (x + b.val) :=
  Fin.ext (by simp [finMod, Fin.val_add, Nat.mod_add_mod])

/-- `rowSum` over `x + n` terms is `rowSum x` plus one full sum. -/
theorem rowSum_period {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat) (x : Nat) (c : Fin n) :
    rowSum hn ω (x + n) c = rowSum hn ω x c + rowSum hn ω n c := by
  induction x with
  | zero => simp only [rowSum, Nat.zero_add]; grind
  | succ x ih =>
    rw [show x + 1 + n = (x + n) + 1 by omega]
    simp only [rowSum]
    rw [ih, finMod_add_n]
    grind

/-- `rowSum` over `x + n·q` terms is `rowSum x` plus `q` full sums. -/
theorem rowSum_period_mul {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat) (x q : Nat)
    (c : Fin n) : rowSum hn ω (x + n * q) c = rowSum hn ω x c + (q : Rat) * rowSum hn ω n c := by
  induction q with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; push_cast; grind
  | succ q ih =>
    rw [show x + n * (q + 1) = (x + n * q) + n by rw [Nat.mul_succ]; omega, rowSum_period, ih]
    push_cast
    grind

/-- Step 1, summed over `y < a`. -/
theorem cocycle_row_nat {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
    (hω : ∀ a b c d, ∃ m : Int,
      ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = m)
    (a : Nat) (b c : Fin n) : ∃ m : Int,
    ω (finMod n hn a) b c = ω (finMod n hn 0) b c + rowSum hn ω (a + b.val) c - rowSum hn ω b.val c
      - rowSum hn ω a (b + c) + rowSum hn ω a b + m := by
  induction a with
  | zero => exact ⟨0, by simp only [rowSum, Nat.zero_add]; push_cast; grind⟩
  | succ a ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨m', hm'⟩ := hω (finMod n hn 1) (finMod n hn a) b c
    rw [finMod_add, finMod_add_fin, Nat.add_comm 1 a] at hm'
    rw [show a + 1 + b.val = (a + b.val) + 1 by omega]
    simp only [rowSum]
    exact ⟨m - m', by push_cast; grind⟩

/-- Step 1 for group elements: `ω ≡ ω(0,·,·) − cob β₁ + carry·F`. -/
theorem cocycle_row_fin {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
    (hω : ∀ a b c d, ∃ m : Int,
      ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = m)
    (a b c : Fin n) : ∃ m : Int,
    ω a b c = ω (finMod n hn 0) b c + rowSum hn ω (a + b).val c
      + (((a.val + b.val) / n : Nat) : Rat) * rowSum hn ω n c
      - rowSum hn ω b.val c - rowSum hn ω a.val (b + c) + rowSum hn ω a.val b + m := by
  obtain ⟨m, hm⟩ := cocycle_row_nat hn ω hω a.val b c
  rw [finMod_val] at hm
  have hs : rowSum hn ω (a.val + b.val) c
      = rowSum hn ω (a + b).val c + (((a.val + b.val) / n : Nat) : Rat) * rowSum hn ω n c := by
    rw [Fin.val_add, ← rowSum_period_mul, Nat.mod_add_div]
  exact ⟨m, by rw [hm, hs]; grind⟩

/-- `F = rowSum n` is additive modulo the integers (step 1 at `a = n`). -/
theorem rowTotal_add {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
    (hω : ∀ a b c d, ∃ m : Int,
      ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = m)
    (b c : Fin n) : ∃ m : Int, rowSum hn ω n (b + c) = rowSum hn ω n b + rowSum hn ω n c + m := by
  obtain ⟨m, hm⟩ := cocycle_row_nat hn ω hω n b c
  rw [finMod_n, Nat.add_comm n b.val, rowSum_period] at hm
  exact ⟨m, by grind⟩

/-- `F(j) ≡ j·F(1)`. -/
theorem rowTotal_mul {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
    (hω : ∀ a b c d, ∃ m : Int,
      ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = m)
    (j : Nat) : ∃ m : Int,
    rowSum hn ω n (finMod n hn j) = (j : Rat) * rowSum hn ω n (finMod n hn 1) + m := by
  induction j with
  | zero =>
    obtain ⟨m, hm⟩ := rowTotal_add hn ω hω (finMod n hn 0) (finMod n hn 0)
    rw [finMod_add] at hm
    exact ⟨-m, by push_cast; grind⟩
  | succ j ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨m', hm'⟩ := rowTotal_add hn ω hω (finMod n hn j) (finMod n hn 1)
    rw [finMod_add] at hm'
    exact ⟨m + m', by push_cast; grind⟩

/-- **Every 3-cocycle on `ℤ/n` modulo the integers is `k·h/n` for some integer `k`, up to a
coboundary and integers** (`n ≥ 1`). -/
theorem cocycle_is_multiple_of_h {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
    (hω : ∀ a b c d, ∃ m : Int,
      ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = m) :
    ∃ (k : Int) (β : Fin n → Fin n → Rat),
      ∀ a b c, ∃ m : Int, ω a b c - wK k a b c - cob β a b c = m := by
  have hnne : (n : Rat) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hinv : (n : Rat) * (n : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hnne
  -- `n·F(1)` is an integer.
  obtain ⟨M, hM⟩ : ∃ M : Int, (n : Rat) * rowSum hn ω n (finMod n hn 1) = M := by
    obtain ⟨m0, h0⟩ := rowTotal_mul hn ω hω 0
    obtain ⟨mn, hnn⟩ := rowTotal_mul hn ω hω n
    rw [finMod_n] at hnn
    exact ⟨m0 - mn, by push_cast; grind⟩
  refine ⟨-M, fun a b => -rowSum hn ω a.val b + ω (finMod n hn 0) (finMod n hn 0) b
    + rowSum hn ω n (finMod n hn 1) * a.val * b.val / n, ?_⟩
  intro a b c
  obtain ⟨m1, h1⟩ := cocycle_row_fin hn ω hω a b c
  obtain ⟨m2, h2⟩ := hω (finMod n hn 0) (finMod n hn 0) b c
  have ez : finMod n hn 0 + finMod n hn 0 = finMod n hn 0 := by rw [finMod_add]
  have eb : finMod n hn 0 + b = b := by rw [finMod_add_fin, Nat.zero_add, finMod_val]
  rw [ez, eb] at h2
  obtain ⟨m3, h3⟩ := rowTotal_mul hn ω hω c.val
  rw [finMod_val] at h3
  refine ⟨m1 + m2 + (((a.val + b.val) / n : Nat) : Int) * m3, ?_⟩
  unfold cob wK h Q
  dsimp only
  rw [val_add_cast a b, val_add_cast b c]
  generalize rowSum hn ω n (finMod n hn 1) = x at *
  generalize (a.val + b.val) / n = q1 at *
  generalize (b.val + c.val) / n = q2 at *
  push_cast
  grind

/-- **For a 3-cocycle `ω` on `ℤ/n`: it is in the class of some `k·h`, and it admits a braiding
exactly when `n ∣ 2k`.** -/
theorem cocycle_braids_iff_dvd {n : Nat} (hn : 0 < n) (ω : Fin n → Fin n → Fin n → Rat)
    (hω : ∀ a b c d, ∃ m : Int,
      ω b c d - ω (a + b) c d + ω a (b + c) d - ω a b (c + d) + ω a b c = m) :
    ∃ k : Int, (∃ β : Fin n → Fin n → Rat, ∀ a b c, ∃ m : Int, ω a b c - wK k a b c - cob β a b c = m) ∧
      (BraidsG ω ↔ (n : Int) ∣ 2 * k) := by
  obtain ⟨k, β, hβ⟩ := cocycle_is_multiple_of_h hn ω hω
  exact ⟨k, ⟨β, hβ⟩, braidsG_iff_dvd n hn k ω β hβ⟩

end ObeliskV6.Cocycles.Hexagon
