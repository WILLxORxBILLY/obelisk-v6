import ObeliskV6.Bridges.BosonicCount
import ObeliskV6.Bridges.SpinBoundary

/-!
# Join: the sign of the square is `q` on `n` cells

Lean core only. Extends `Bridges.SpinBoundary` (one cell: `W(a)² = (−1)^{q(a)}`) to `n` cells,
with the coding of `Bridges.LagrangianCount` and `Bridges.BosonicCount`: a word `v < 4ⁿ` carries
the bits `aᵢ = v.testBit (2i)` and `bᵢ = v.testBit (2i + 1)`, the commutator form is `om n` and the
sign of the square is `qf n v = Σ aᵢ bᵢ`.

**Choice.** The words act on the `2ⁿ` basis states `s` (bitstrings, coded as naturals) by the
standard tensor model: `X^x` flips the bits of `x`, `Z^z` multiplies by `(−1)^{z·s}`, and
`W(v) = X^{a} Z^{b}`, so `(W(v) f)(s) = (−1)^{b·(s ⊕ a)} f(s ⊕ a)`.

* `W_square`: `W(v)² = (−1)^{q(v)}`, with `q = qf n` of `Bridges.BosonicCount`.
* `W_comm`: `W(v) W(w) = (−1)^{ω(v, w)} W(w) W(v)`, with `ω = om n` of `Bridges.LagrangianCount`.
* `exterior_iff`, `interior_iff`: a word squares to `+1` (exterior) exactly when `q(v) = 0`,
  and to `−1` (interior) exactly when `q(v) = 1`.
* `bosonic_iff_exterior`: a maximal commuting set is bosonic (`IsBos`) exactly when each of its
  words squares to `+1`. So `Bridges.BosonicCount.bos_count` counts the maximal commuting sets of
  exterior words, `∏_{i<n}(2^i + 1)`, and `singular_count` the exterior words, `(4ⁿ + 2ⁿ)/2`.
-/

set_option linter.unusedSimpArgs false

namespace ObeliskV6.Bridges.SpinBoundaryN

open ObeliskV6.Bridges.LagrangianCount
open ObeliskV6.Bridges.BosonicCount

/-- `(−1)^b`. -/
def sgn (b : Bool) : Int := if b then -1 else 1

theorem sgn_xor (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by
  cases a <;> cases b <;> decide

theorem sgn_sq (a : Bool) : sgn a * sgn a = 1 := by cases a <;> decide

/-- The parity of `z · s` over the first `n` bits. -/
def dot : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, z, s => (z.testBit 0 && s.testBit 0) ^^ dot n (z / 2) (s / 2)

theorem div2_xor (s t : Nat) : (s ^^^ t) / 2 = s / 2 ^^^ t / 2 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two,
    Nat.testBit_div_two]

theorem dot_xor (n z s t : Nat) : dot n z (s ^^^ t) = (dot n z s ^^ dot n z t) := by
  induction n generalizing z s t with
  | zero => rfl
  | succ n ih =>
    simp only [dot]
    rw [div2_xor, ih, Nat.testBit_xor]
    cases z.testBit 0 <;> cases s.testBit 0 <;> cases t.testBit 0 <;>
      cases dot n (z / 2) (s / 2) <;> cases dot n (z / 2) (t / 2) <;> rfl

/-- The bitstring of the `X` part `a` of a word. -/
def xpart : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => (if v.testBit 0 then 1 else 0) + 2 * xpart n (v / 4)

/-- The bitstring of the `Z` part `b` of a word. -/
def zpart : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => (if v.testBit 1 then 1 else 0) + 2 * zpart n (v / 4)

theorem bit_low (c : Bool) (y : Nat) : ((if c then 1 else 0) + 2 * y).testBit 0 = c := by
  rw [Nat.testBit_zero]; cases c <;> simp <;> omega

theorem half_low (c : Bool) (y : Nat) : ((if c then 1 else 0) + 2 * y) / 2 = y := by
  cases c <;> simp <;> omega

/-- `b(w) · a(v)` and `ω`: `ω(v, w) = b(w)·a(v) + b(v)·a(w)`. -/
theorem om_dot (n v w : Nat) :
    om n v w = (dot n (zpart n w) (xpart n v) ^^ dot n (zpart n v) (xpart n w)) := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih =>
    simp only [om, dot, zpart, xpart, bit_low, half_low, om1]
    rw [ih]
    cases v.testBit 0 <;> cases v.testBit 1 <;> cases w.testBit 0 <;> cases w.testBit 1 <;>
      cases dot n (zpart n (w / 4)) (xpart n (v / 4)) <;>
      cases dot n (zpart n (v / 4)) (xpart n (w / 4)) <;> rfl

/-- `q(v) = b(v) · a(v)`. -/
theorem qf_dot (n v : Nat) : qf n v = dot n (zpart n v) (xpart n v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [qf, dot, zpart, xpart, bit_low, half_low, q1]
    rw [ih]
    cases v.testBit 0 <;> cases v.testBit 1 <;> rfl

/-- A state of `n` cells: a function on bitstrings. -/
abbrev State := Nat → Int

/-- `W(v) = X^{a} Z^{b}`: `(W(v) f)(s) = (−1)^{b·(s ⊕ a)} f(s ⊕ a)`. -/
def W (n v : Nat) (f : State) : State :=
  fun s => sgn (dot n (zpart n v) (s ^^^ xpart n v)) * f (s ^^^ xpart n v)

/-- **The sign of the square is `q`**: `W(v)² = (−1)^{q(v)}` on every state. -/
theorem W_square (n v : Nat) (f : State) (s : Nat) : W n v (W n v f) s = sgn (qf n v) * f s := by
  simp only [W]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, dot_xor, qf_dot]
  cases dot n (zpart n v) s <;> cases dot n (zpart n v) (xpart n v) <;>
    simp only [sgn, Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;> omega

theorem xor_swap (s x y : Nat) : s ^^^ x ^^^ y = s ^^^ y ^^^ x := by
  rw [Nat.xor_assoc, Nat.xor_comm x y, ← Nat.xor_assoc]

/-- **The commutator is `ω`**: `W(v) W(w) = (−1)^{ω(v, w)} W(w) W(v)` on every state. -/
theorem W_comm (n v w : Nat) (f : State) (s : Nat) :
    W n v (W n w f) s = sgn (om n v w) * W n w (W n v f) s := by
  simp only [W]
  rw [xor_swap s (xpart n v) (xpart n w), om_dot]
  simp only [dot_xor]
  generalize f (s ^^^ xpart n w ^^^ xpart n v) = F
  cases dot n (zpart n v) s <;> cases dot n (zpart n v) (xpart n v) <;>
    cases dot n (zpart n v) (xpart n w) <;> cases dot n (zpart n w) s <;>
    cases dot n (zpart n w) (xpart n v) <;> cases dot n (zpart n w) (xpart n w) <;>
    simp only [sgn, Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **Exterior**: `W(v)² = +1` exactly when `q(v) = 0`. -/
theorem exterior_iff (n v : Nat) : (∀ f, W n v (W n v f) = f) ↔ qf n v = false := by
  constructor
  · intro h
    have := congrFun (h (fun _ => 1)) 0
    rw [W_square] at this
    revert this; cases qf n v <;> simp [sgn]
  · intro hq f; funext s; rw [W_square, hq]; simp [sgn]

/-- **Interior**: `W(v)² = −1` exactly when `q(v) = 1`. -/
theorem interior_iff (n v : Nat) : (∀ f s, W n v (W n v f) s = - f s) ↔ qf n v = true := by
  constructor
  · intro h
    have := h (fun _ => 1) 0
    rw [W_square] at this
    revert this; cases qf n v <;> simp [sgn]
  · intro hq f s; rw [W_square, hq]; simp [sgn]

/-- **A maximal commuting set is bosonic exactly when each of its words squares to `+1`.** -/
theorem bosonic_iff_exterior (n : Nat) (l : List Bool) :
    IsBos n l ↔ IsLag n l ∧ ∀ v, v < 4 ^ n → mem l v = true → ∀ f, W n v (W n v f) = f := by
  unfold IsBos
  constructor
  · rintro ⟨hl, hq⟩; exact ⟨hl, fun v hv hm => (exterior_iff n v).2 (hq v hv hm)⟩
  · rintro ⟨hl, hq⟩; exact ⟨hl, fun v hv hm => (exterior_iff n v).1 (hq v hv hm)⟩

/-- On one cell the three nonzero words: `X` (`v = 1`) and `Z` (`v = 2`) are exterior, `XZ`
(`v = 3`) interior, as in `Bridges.SpinBoundary.traceless_sign`. -/
theorem one_cell : qf 1 1 = false ∧ qf 1 2 = false ∧ qf 1 3 = true := by decide

end ObeliskV6.Bridges.SpinBoundaryN
