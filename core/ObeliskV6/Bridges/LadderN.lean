import ObeliskV6.Bridges.LadderFive

/-!
# Join: the sign of `n` anticommuting generators, and its degree-5 class, for every `n`

Lean core only. `Bridges.SpinFactor` proves the main theorem for the spin factor of every
dimension `n + 1`, spanned by `1` and `n` anticommuting generators. The sandwich side is built at
`n = 2` only: `Bridges.SignedWords` (the sign `ω(a, b) = a₁b₂` of the words in `X`, `Z`, a
2-cocycle on `ℤ/2 × ℤ/2`, not a coboundary over `ℚ/ℤ`) and `Bridges.LadderFive` (the degree-5
class `c₁/2 = (ω ⌣ Sq¹ω)/2`, not a coboundary over `ℚ/ℤ`, vanishing on every `ℤ/2` subgroup). Here
the same holds for every `n`.

**The sign of the words.** Write a word in `n` generators in normal order,
`γ^a = γ₁^{a₁} ⋯ γₙ^{aₙ}`, `a ∈ (ℤ/2)ⁿ`. Moving the generators of `γ^b` past those of `γ^a` gives
`γ^a γ^b = (−1)^{ω(a, b)} γ^{a + b}` with `ω(a, b) = Σ_{i > j} aᵢ bⱼ` mod 2 (`omB`, by recursion on
`n`: `ω(a, b) = ω(a', b') + b₀ · par(a')` for the tails `a'`, `b'`).
* `omB_add_left`, `omB_add_right`: `ω` is bilinear. `omB_cocycle`: so it is a 2-cocycle.
* `comm_form`: `ω(a, b) + ω(b, a) = |a||b| + a·b` mod 2. So `γ^a` and `γ^b` anticommute exactly
  when `|a||b| + a·b` is odd.
* The group of signed words `±γ^a` (`SW`, `swMul`): associative (`swMul_assoc`, from the cocycle),
  each generator squares to `1` (`gen_sq`), and two different generators anticommute
  (`gen_anti`). This is the extraspecial group of `n` anticommuting involutions, for every `n`.

**At two generators it is `SignedWords`' sign** (`omI_iota`). With `ι(p, q) = (q, p, 0, …, 0)`,
`ω(ι a, ι b) = SignedWords.omega a b` as integers, inside every `(ℤ/2)^{n + 2}`.

**Nonzero for every `n ≥ 2`, by restriction** (`omega_not_coboundary`, `c1_not_coboundary`).
Cochains pull back along `ι`, and `ι` is a homomorphism (`iota_add`). So a trivialization over
`(ℤ/2)^{n+2}` would restrict to one over `ℤ/2 × ℤ/2`. Hence `ω/2` is not a coboundary over `ℚ/ℤ`
(from `SignedWords.omega_not_coboundary_Q`), and the degree-5 class
`c₁ = ω ⌣ Sq¹ω` (`c1N`, with `Sq¹ω = (δω)/2 mod 2`, `sq1N`) has `c₁/2` not a coboundary over
`ℚ/ℤ` (from `LadderFive.c1_not_coboundary_Q`, through `c1_iota`).

**Every cyclic subgroup is a gapped boundary of it** (`sq1_cyclic`, `c1_cyclic`). For every `n`
and every word `a`, `Sq¹ω` vanishes on the triples of `{0, a}`, so `c₁` vanishes on `⟨a⟩`. This is
`LadderFive.c1_restrictions_vanish` for every `n`. It holds although `ω(a, a)` can be odd
(`γ^a` squares to `−1` for `|a| = 2, 3` mod 4): the class sees only pairs that do not commute.
-/

namespace ObeliskV6.Bridges.LadderN

open ObeliskV6.Cocycles.Z2xZ2

/-! ## Words -/

abbrev V (n : Nat) := Fin n → Bool

def tail {n : Nat} (a : V (n + 1)) : V n := fun i => a i.succ

def vadd {n : Nat} (a b : V n) : V n := fun i => xor (a i) (b i)

def vzero (n : Nat) : V n := fun _ => false

/-- The parity `|a|` mod 2. -/
def par : (n : Nat) → V n → Bool
  | 0, _ => false
  | n + 1, a => xor (a 0) (par n (tail a))

/-- The dot product mod 2. -/
def dotB : (n : Nat) → V n → V n → Bool
  | 0, _, _ => false
  | n + 1, a, b => xor (a 0 && b 0) (dotB n (tail a) (tail b))

/-- **The sign of the words.** `ω(a, b) = Σ_{i > j} aᵢ bⱼ` mod 2. -/
def omB : (n : Nat) → V n → V n → Bool
  | 0, _, _ => false
  | n + 1, a, b => xor (omB n (tail a) (tail b)) (b 0 && par n (tail a))

theorem tail_vadd {n : Nat} (a b : V (n + 1)) : tail (vadd a b) = vadd (tail a) (tail b) := rfl
theorem tail_zero (n : Nat) : tail (vzero (n + 1)) = vzero n := rfl

theorem par_add (n : Nat) (a b : V n) : par n (vadd a b) = xor (par n a) (par n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [par, tail_vadd, ih]
    simp only [vadd]
    cases a 0 <;> cases b 0 <;> cases par n (tail a) <;> cases par n (tail b) <;> rfl

theorem par_zero (n : Nat) : par n (vzero n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [par, tail_zero, ih]; rfl

theorem omB_add_left (n : Nat) (a b c : V n) :
    omB n (vadd a b) c = xor (omB n a c) (omB n b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [omB, tail_vadd, ih, par_add]
    cases c 0 <;> cases omB n (tail a) (tail c) <;> cases omB n (tail b) (tail c) <;>
      cases par n (tail a) <;> cases par n (tail b) <;> rfl

theorem omB_add_right (n : Nat) (a b c : V n) :
    omB n a (vadd b c) = xor (omB n a b) (omB n a c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [omB, tail_vadd, ih]
    simp only [vadd]
    cases b 0 <;> cases c 0 <;> cases omB n (tail a) (tail b) <;> cases omB n (tail a) (tail c) <;>
      cases par n (tail a) <;> rfl

theorem omB_zero_left (n : Nat) (b : V n) : omB n (vzero n) b = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [omB, tail_zero, ih, par_zero]; cases b 0 <;> rfl

theorem omB_zero_right (n : Nat) (a : V n) : omB n a (vzero n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [omB, tail_zero, ih]; rfl

/-- **`ω` is a 2-cocycle**: `ω(b, c) + ω(a + b, c) + ω(a, b + c) + ω(a, b) = 0` mod 2. -/
theorem omB_cocycle (n : Nat) (a b c : V n) :
    xor (xor (xor (omB n b c) (omB n (vadd a b) c)) (omB n a (vadd b c))) (omB n a b) = false := by
  rw [omB_add_left, omB_add_right]
  cases omB n a b <;> cases omB n a c <;> cases omB n b c <;> rfl

/-- **The commutator form.** `ω(a, b) + ω(b, a) = |a||b| + a·b` mod 2. -/
theorem comm_form (n : Nat) (a b : V n) :
    xor (omB n a b) (omB n b a) = xor (par n a && par n b) (dotB n a b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [omB, par, dotB]
    have := ih (tail a) (tail b)
    revert this
    cases a 0 <;> cases b 0 <;> cases omB n (tail a) (tail b) <;> cases omB n (tail b) (tail a) <;>
      cases par n (tail a) <;> cases par n (tail b) <;> cases dotB n (tail a) (tail b) <;> decide

/-! ## The signed words -/

/-- The basis word `γᵢ`. -/
def e {n : Nat} (i : Fin n) : V n := fun j => decide (j = i)

theorem tail_e0 (n : Nat) : tail (e (0 : Fin (n + 1))) = vzero n := by
  funext j; simp [tail, e, vzero, Fin.succ_ne_zero]

theorem tail_es {n : Nat} (j : Fin n) : tail (e j.succ) = e j := by
  funext k; simp [tail, e, Fin.succ_inj]

theorem par_e (n : Nat) (i : Fin n) : par n (e i) = true := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [par, tail_e0, par_zero]; simp [e]
    | succ j => simp only [par, tail_es, ih]; simp [e, (Fin.succ_ne_zero j).symm]

theorem dot_zero_left (n : Nat) (b : V n) : dotB n (vzero n) b = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dotB, tail_zero, ih]; simp [vzero]

theorem dot_zero_right (n : Nat) (a : V n) : dotB n a (vzero n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dotB, tail_zero, ih]; simp [vzero]

theorem dot_e (n : Nat) (i j : Fin n) : dotB n (e i) (e j) = decide (i = j) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [dotB, tail_e0, dot_zero_left]; simp [e]
      | succ k =>
        have hk : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
        simp only [dotB, tail_e0, tail_es, dot_zero_left]; simp [e, hk]
    | succ i' =>
      have hi : (0 : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      cases j using Fin.cases with
      | zero =>
        simp only [dotB, tail_e0, tail_es, dot_zero_right]; simp [e, hi, Fin.succ_ne_zero]
      | succ k =>
        simp only [dotB, tail_es, ih]; simp [e, hi, Fin.succ_inj]

theorem omB_e_self (n : Nat) (i : Fin n) : omB n (e i) (e i) = false := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [omB, tail_e0, omB_zero_left, par_zero]; rfl
    | succ j => simp only [omB, tail_es, ih]; simp [e, (Fin.succ_ne_zero j).symm]

/-- A signed word `±γ^a`. -/
abbrev SW (n : Nat) := Bool × V n

def swMul {n : Nat} (x y : SW n) : SW n := (xor (xor x.1 y.1) (omB n x.2 y.2), vadd x.2 y.2)

theorem vadd_assoc {n : Nat} (a b c : V n) : vadd (vadd a b) c = vadd a (vadd b c) := by
  funext i; simp [vadd]

/-- **The signed words form a group law**: associativity is the cocycle. -/
theorem swMul_assoc {n : Nat} (x y z : SW n) : swMul (swMul x y) z = swMul x (swMul y z) := by
  simp only [swMul, vadd_assoc, Prod.mk.injEq, and_true]
  have h := omB_cocycle n x.2 y.2 z.2
  revert h
  cases x.1 <;> cases y.1 <;> cases z.1 <;> cases omB n x.2 y.2 <;> cases omB n y.2 z.2 <;>
    cases omB n (vadd x.2 y.2) z.2 <;> cases omB n x.2 (vadd y.2 z.2) <;> decide

theorem vadd_self {n : Nat} (a : V n) : vadd a a = vzero n := by funext i; simp [vadd, vzero]

/-- **Each generator squares to `1`.** -/
theorem gen_sq {n : Nat} (i : Fin n) : swMul (false, e i) (false, e i) = (false, vzero n) := by
  simp only [swMul, omB_e_self, vadd_self]; rfl

theorem vadd_comm {n : Nat} (a b : V n) : vadd a b = vadd b a := by
  funext i; simp [vadd, Bool.xor_comm]

/-- **Two different generators anticommute**: `γᵢγⱼ = −γⱼγᵢ`. -/
theorem gen_anti {n : Nat} (i j : Fin n) (h : i ≠ j) :
    swMul (false, e i) (false, e j) = ((swMul (false, e j) (false, e i)).1.not,
      (swMul (false, e j) (false, e i)).2) := by
  have hc := comm_form n (e i) (e j)
  rw [par_e, par_e, dot_e] at hc
  simp only [h, decide_false, Bool.and_self, Bool.xor_false] at hc
  simp only [swMul, vadd_comm (e i) (e j), Prod.mk.injEq, and_true]
  revert hc
  cases omB n (e i) (e j) <;> cases omB n (e j) (e i) <;> decide

/-! ## Restriction to two generators -/

/-- `ι(p, q) = (q, p, 0, …, 0)`. -/
def iota (n : Nat) (a : G) : V (n + 2) := fun i => if i.val = 0 then a.2 else if i.val = 1 then a.1 else false

theorem iota_add (n : Nat) (a b : G) : iota n (add a b) = vadd (iota n a) (iota n b) := by
  funext i; simp only [iota, add, vadd]; split <;> (try split) <;> simp

/-- The integer lift of `ω`. -/
def omI (n : Nat) (a b : V n) : Int := v (omB n a b)

theorem tail_tail_iota (n : Nat) (a : G) : tail (tail (iota n a)) = vzero n := by
  funext i; simp [tail, iota, vzero]

theorem par_tail_iota (n : Nat) (a : G) : par (n + 1) (tail (iota n a)) = a.1 := by
  simp only [par, tail_tail_iota, par_zero]; simp [tail, iota]

/-- **At two generators it is `SignedWords`' sign.** -/
theorem omI_iota (n : Nat) (a b : G) : omI (n + 2) (iota n a) (iota n b) = LadderFive.om a b := by
  simp only [omI, omB, tail_tail_iota, omB_zero_left, par_tail_iota]
  simp only [LadderFive.om, SignedWords.omega]
  simp [tail, iota, par_zero]
  cases a.1 <;> cases b.2 <;> rfl

/-! ## The degree-5 class -/

def d3 {n : Nat} (f : V n → V n → Int) (a b c : V n) : Int :=
  f b c - f (vadd a b) c + f a (vadd b c) - f a b

/-- `Sq¹ω = (δω)/2 mod 2`. -/
def sq1N (n : Nat) (a b c : V n) : Int := (d3 (omI n) a b c / 2) % 2

/-- `c₁ = ω ⌣ Sq¹ω`. -/
def c1N (n : Nat) (a b c d e' : V n) : Int := omI n a b * sq1N n c d e'

theorem c1_iota (n : Nat) (a b c d e' : G) :
    c1N (n + 2) (iota n a) (iota n b) (iota n c) (iota n d) (iota n e') = LadderFive.c1 a b c d e' := by
  simp only [c1N, sq1N, d3, ← iota_add, omI_iota]
  rfl

/-- **`ω/2` is not a coboundary over `ℚ/ℤ`, for every `n ≥ 2`.** -/
theorem omega_not_coboundary (n : Nat) :
    ¬ ∃ β : V (n + 2) → Rat, ∀ a b, ∃ m : Int,
      (omI (n + 2) a b : Rat) / 2 - (β a + β b - β (vadd a b)) = m := by
  rintro ⟨β, hβ⟩
  apply SignedWords.omega_not_coboundary_Q
  refine ⟨fun a => β (iota n a), fun a b => ?_⟩
  obtain ⟨m, hm⟩ := hβ (iota n a) (iota n b)
  refine ⟨m, ?_⟩
  rw [omI_iota, ← iota_add] at hm
  simpa [LadderFive.om] using hm

/-- The coboundary of a 4-cochain on words. -/
def cob5 {n : Nat} (β : V n → V n → V n → V n → Rat) (a b c d e' : V n) : Rat :=
  β b c d e' - β (vadd a b) c d e' + β a (vadd b c) d e' - β a b (vadd c d) e' + β a b c (vadd d e')
    - β a b c d

/-- **`c₁/2 = (ω ⌣ Sq¹ω)/2` is not a coboundary over `ℚ/ℤ`, for every `n ≥ 2`.** -/
theorem c1_not_coboundary (n : Nat) :
    ¬ ∃ β : V (n + 2) → V (n + 2) → V (n + 2) → V (n + 2) → Rat, ∀ a b c d e', ∃ m : Int,
      (c1N (n + 2) a b c d e' : Rat) / 2 - cob5 β a b c d e' = m := by
  rintro ⟨β, hβ⟩
  apply LadderFive.c1_not_coboundary_Q
  refine ⟨fun a b c d => β (iota n a) (iota n b) (iota n c) (iota n d), fun a b c d e' => ?_⟩
  obtain ⟨m, hm⟩ := hβ (iota n a) (iota n b) (iota n c) (iota n d) (iota n e')
  refine ⟨m, ?_⟩
  rw [c1_iota] at hm
  simpa [cob5, LadderFive.cob5Q, iota_add] using hm

/-! ## Every cyclic subgroup is a gapped boundary -/

theorem vadd_zero {n : Nat} (a : V n) : vadd a (vzero n) = a := by funext i; simp [vadd, vzero]
theorem zero_vadd {n : Nat} (a : V n) : vadd (vzero n) a = a := by funext i; simp [vadd, vzero]

/-- An element of `{0, a}`. -/
def pick {n : Nat} (a : V n) (b : Bool) : V n := if b then a else vzero n

/-- **`Sq¹ω` vanishes on every cyclic subgroup**, for every `n`. -/
theorem sq1_cyclic (n : Nat) (a : V n) (x y z : Bool) :
    sq1N n (pick a x) (pick a y) (pick a z) = 0 := by
  have h : d3 (omI n) (pick a x) (pick a y) (pick a z) = 0 := by
    cases x <;> cases y <;> cases z <;>
      simp [d3, pick, omI, vadd_zero, zero_vadd, vadd_self, omB_zero_left, omB_zero_right, v] <;>
      cases omB n a a <;> simp
  simp [sq1N, h]

/-- **`c₁` vanishes on every cyclic subgroup**, for every `n`. -/
theorem c1_cyclic (n : Nat) (a : V n) (x y z w u : Bool) :
    c1N n (pick a x) (pick a y) (pick a z) (pick a w) (pick a u) = 0 := by
  simp [c1N, sq1_cyclic]

end ObeliskV6.Bridges.LadderN
