import ObeliskV6.Bridges.Games.GHZ
import ObeliskV6.Cocycles.OrderThree

/-!
# Games — a shared port makes the parity relation, and three cells realise the port

Lean core only. Rational arithmetic on lists of answers (`true` is the answer `−1`).

**The parity law.** For `n` agents and a contrast `ρ`, the law of the answers `s ∈ {±1}ⁿ` is
`P_ρ(s) = 2⁻ⁿ (1 + ρ ∏ sᵢ)` (`law`).
* `par_flip`: changing one answer flips the parity.
* `law_pair` (**every proper marginal is uniform**): for every position `k`,
  `P_ρ(s) + P_ρ(s with sₖ flipped) = 2 · 2⁻ⁿ`. Summing out any one agent removes `ρ`, so every law of
  fewer than all `n` agents is the uniform one, whatever `ρ` is; only the joint law carries the
  relation. (`ObeliskV6.Cocycles.OrderThree.xor_pairwise_blind` is the case `n = 3`, `ρ = 1`.)
* `law_nonneg`: for `|ρ| ≤ 1` the law is a law.

**A shared port generates it.** Give the first `n` agents fair independent bits `u`, and the last
one the port's answer `e ⊕ par u`, where the port's own bit `e` has mean `ρ`
(`P(e = −1) = (1 − ρ)/2`). Each agent answers with what it is given; no agent reads another's
state, and repeated rounds are independent.
* `deliver_iff`: the delivered list is `s` exactly when `u` is all of `s` but its last entry and
  `e = last ⊕ par u`: each answer list has one preimage.
* `par_append`: `par (u ++ [b]) = par u ⊕ b`.
* `port_law`: the delivered law is `P_ρ`: `2⁻ⁿ · P(e = sₙ ⊕ par u) = P_ρ(u ++ [sₙ])`.

**Three cells realise the port.** On the real three-cell direction `ψ` of Mermin's game
(`ObeliskV6.Bridges.Games.GHZ.psi`, fixed by `XXX`), read `X` on each cell: the answer list `s`
has probability `⟨h_s, ψ⟩² / (|h_s|² |ψ|²)`, with `h_s` the product of the `X` eigenvectors
`(1, ±1)`.
* `cells_parity`: that probability is `P_1(s)`: even answer lists at `1/4`, odd at `0`.
* `cells_noisy`: mixing `ψ` with `ψ' = Z₁ψ` (fixed by `−XXX`) in weights `(1 ± ρ)/2` gives `P_ρ`
  for every `ρ`. The port is the joint reading `XXX` of the derivation's Lagrangian `ghzL`; each
  cell's own reading is a fair coin.
-/

namespace ObeliskV6.Bridges.Games.SharedParity

/-- The parity of an answer list: `true` when an odd number of answers are `−1`. -/
def par : List Bool → Bool
  | [] => false
  | b :: l => b ^^ par l

/-- `±1` as a rational. -/
def sq (b : Bool) : Rat := if b then -1 else 1

/-- **The parity law** `P_ρ(s) = 2⁻ⁿ (1 + ρ ∏ sᵢ)`. -/
def law (ρ : Rat) (s : List Bool) : Rat := (1 + ρ * sq (par s)) / 2 ^ s.length

/-- Flip the answer at position `k`. -/
def flipAt : Nat → List Bool → List Bool
  | _, [] => []
  | 0, b :: l => (!b) :: l
  | k + 1, b :: l => b :: flipAt k l

theorem flipAt_length : ∀ (k : Nat) (s : List Bool), (flipAt k s).length = s.length
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | k + 1, _ :: l => by simp [flipAt, flipAt_length k l]

/-- Changing one answer flips the parity. -/
theorem par_flip : ∀ (k : Nat) (s : List Bool), k < s.length → par (flipAt k s) = !par s
  | _, [], h => by simp at h
  | 0, b :: l, _ => by cases b <;> simp [flipAt, par]
  | k + 1, b :: l, h => by
      simp only [flipAt, par]
      rw [par_flip k l (by simp at h; omega)]
      cases b <;> simp

theorem two_pow_pos (n : Nat) : (0 : Rat) < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih (by decide)

/-- **Every proper marginal is uniform**: summing out any one answer removes `ρ`. -/
theorem law_pair (ρ : Rat) (k : Nat) (s : List Bool) (h : k < s.length) :
    law ρ s + law ρ (flipAt k s) = 2 / 2 ^ s.length := by
  have hd : (2 : Rat) ^ s.length ≠ 0 := Rat.ne_of_gt (two_pow_pos _)
  unfold law
  rw [par_flip k s h, flipAt_length]
  cases par s <;> simp [sq] <;>
  · rw [Rat.div_def, Rat.div_def, Rat.div_def, ← Rat.add_mul]; congr 1; grind

/-- For `|ρ| ≤ 1` the parity law is nonnegative. -/
theorem law_nonneg (ρ : Rat) (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) (s : List Bool) : 0 ≤ law ρ s := by
  unfold law
  rw [Rat.div_def]
  apply Rat.mul_nonneg
  · cases par s <;> simp [sq] <;> grind
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (two_pow_pos _))

/-! ## The shared port -/

theorem par_append : ∀ (u : List Bool) (b : Bool), par (u ++ [b]) = (par u ^^ b)
  | [], b => by simp [par]
  | a :: u, b => by simp only [List.cons_append, par, par_append u b, Bool.xor_assoc]

/-- What the port delivers: the agents' own bits, then the port's answer. -/
def deliver (u : List Bool) (e : Bool) : List Bool := u ++ [e ^^ par u]

/-- Each answer list has exactly one preimage. -/
theorem deliver_iff (u : List Bool) (e : Bool) (v : List Bool) (b : Bool) :
    deliver u e = v ++ [b] ↔ u = v ∧ e = (b ^^ par v) := by
  unfold deliver
  constructor
  · intro h
    have h' := List.append_inj' h rfl
    obtain ⟨hu, hb⟩ := h'
    simp at hb
    subst hu
    refine ⟨rfl, ?_⟩
    rw [← hb]; cases e <;> cases par u <;> rfl
  · rintro ⟨rfl, rfl⟩
    cases b <;> cases par u <;> rfl

/-- The port's own bit: `−1` with probability `(1 − ρ)/2`. -/
def portBit (ρ : Rat) (e : Bool) : Rat := (1 + ρ * sq e) / 2

/-- **The delivered law is the parity law.** Fair bits for the first `n` agents (weight `2⁻ⁿ`) and
the port's bit at `e = sₙ ⊕ par u` give `P_ρ(u ++ [sₙ])`. -/
theorem port_law (ρ : Rat) (u : List Bool) (b : Bool) :
    (1 / 2 ^ u.length) * portBit ρ (b ^^ par u) = law ρ (u ++ [b]) := by
  have hd : (2 : Rat) ^ u.length ≠ 0 := Rat.ne_of_gt (two_pow_pos _)
  unfold law portBit
  rw [par_append, List.length_append, List.length_singleton, Rat.pow_succ]
  have hx : (b ^^ par u) = (par u ^^ b) := Bool.xor_comm _ _
  rw [hx]
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  grind

/-! ## Three cells realise the port -/

open ObeliskV6.Bridges.Games.GHZ (psi)

/-- Kronecker product of vectors (first factor on the high bit, as in `ManyCells.kron`). -/
def vk (u v : List Int) : List Int := u.flatMap fun a => v.map (a * ·)

def sgi (b : Bool) : Int := if b then -1 else 1

/-- The product of the `X` eigenvectors `(1, ±1)` for the answers `s₁ s₂ s₃`. -/
def h3 (s1 s2 s3 : Bool) : List Int := vk (vk [1, sgi s1] [1, sgi s2]) [1, sgi s3]

def dot (u v : List Int) : Int := (List.zipWith (· * ·) u v).foldl (· + ·) 0

/-- `ψ' = Z₁ ψ`, fixed by `−XXX`. -/
def psi' : List Int := [-1, 1, 1, 1, -1, -1, -1, 1]

theorem norms : dot psi psi = 8 ∧ dot psi' psi' = 8 ∧
    ∀ s1 s2 s3 : Bool, dot (h3 s1 s2 s3) (h3 s1 s2 s3) = 8 := by decide +kernel

/-- The squared overlaps: `16` on the even (odd) answer lists for `ψ` (`ψ'`), else `0`. -/
theorem overlaps : ∀ s1 s2 s3 : Bool,
    dot (h3 s1 s2 s3) psi ^ 2 = (if par [s1, s2, s3] then 0 else 16) ∧
      dot (h3 s1 s2 s3) psi' ^ 2 = (if par [s1, s2, s3] then 16 else 0) := by decide +kernel

/-- **The `X` readings of `ψ` have the parity law at `ρ = 1`.** -/
theorem cells_parity : ∀ s1 s2 s3 : Bool,
    ((dot (h3 s1 s2 s3) psi ^ 2 : Int) : Rat) / (8 * 8) = law 1 [s1, s2, s3] := by
  intro s1 s2 s3
  rw [(overlaps s1 s2 s3).1]
  cases s1 <;> cases s2 <;> cases s3 <;> simp [law, par, sq] <;> decide +kernel

/-- **Mixing `ψ` and `ψ'` in weights `(1 ± ρ)/2` gives the parity law at every `ρ`.** -/
theorem cells_noisy (ρ : Rat) : ∀ s1 s2 s3 : Bool,
    (1 + ρ) / 2 * (((dot (h3 s1 s2 s3) psi ^ 2 : Int) : Rat) / 64) +
      (1 - ρ) / 2 * (((dot (h3 s1 s2 s3) psi' ^ 2 : Int) : Rat) / 64) = law ρ [s1, s2, s3] := by
  intro s1 s2 s3
  rw [(overlaps s1 s2 s3).1, (overlaps s1 s2 s3).2]
  cases s1 <;> cases s2 <;> cases s3 <;> simp [law, par, sq] <;> grind

/-- The `n = 3`, `ρ = 1` case is the XOR triple of `OrderThree`: pairwise blind. -/
theorem three_is_xor :
    ∀ a b c : Bool, law 1 [a, b, c] = (ObeliskV6.Cocycles.OrderThree.xorW a b c : Rat) / 8 := by
  intro a b c
  cases a <;> cases b <;> cases c <;>
    simp [law, par, sq, ObeliskV6.Cocycles.OrderThree.xorW] <;> decide +kernel

end ObeliskV6.Bridges.Games.SharedParity
