import ObeliskV6.Forms.Traceless
import Obelisk.Readings.Games.TwoPort

/-!
# Games — is the replicator a commutator flow?

Lean core only, over `ℚ`. Join: the games on agents (`Obelisk.Readings.Games`) with the traceless
`2 × 2` matrices of `ObeliskV6.Forms.Traceless`. Statements about motion are stated as first-order
rates (the derivative of a polynomial along a velocity), which needs no limit.

An agent is an exterior element `A`; a *commutator flow* moves it by `dA/dt = [A, B]` and moves
every direction by `dv/dt = −B v` (so `A(t) = e^{−tB} A e^{tB}`).

**1. The algebra.**
* `sq_rate`: along `dA/dt = [A, B]` the rate of `sq A` (`A² = sq A · I`) is `tr(A [A, B]) = 0`; the
  agent stays exterior. `trB_rate`: `tr(AB)` is constant too.
* `fix_rate`: along `dA/dt = [A, B]`, `dv/dt = −Bv`, the rate of `v ∧ Av` is `0` at every `v`, so the
  ports of `A` are carried by `−B`: **the ports move by the action of `B`**.
* `bracket_rate`: the rate of `[p, q]` when both move by `−B` is `−tr(B)·[p, q] = 0`; so every
  bracket, hence the cross-ratio of the ports of any two agents that both move by `B`, is
  constant (`crossNum_rate`). If only one agent moves, its cross-ratio with a fixed agent changes
  at the rate `crossNum_one_rate`, read off the brackets.

**2. The two-port game.** An agent's mix `s` over its two ports is the point `[s : 1 − s]` between
them. Moving that point by `−B` moves `s` at the rate `B.fixPoly s (1 − s)`, a quadratic
(`point_rate`). The replicator of a two-port game moves `s` at `s(1 − s)(β + κ s)` with
`β = b − d`, `κ = a − b − c + d` (`replicator_rate`).
* `commutator_iff` (**the answer**): some `B` moves the mix exactly as the replicator does,
  at every `s`, **exactly when `κ = 0`**, that is when the advantage of one port does not depend on
  the population; then `B = −(β/2)·Z` commutes with the agent `Z` whose ports are the two
  strategies (`commutator_B_commutes`). With `κ ≠ 0` the replicator has the three rest points
  `0, −β/κ, 1` when `−β/κ` is a mix, and the motion of a point under a nonzero `B` has at most
  two: no commutator flow carries it.
* `zeroSum_kappa`: a zero-sum two-port game has `κ = 0`: its replicator is the flow of `−(b/2) Z`
  on the line of mixes, with rest points the two ports and no interior rest point. The
  conservation of relative entropy (`ObeliskV6.Analysis.Games.Replicator`) needs three strategies.

**3. Two splits.** On a `2 × 2` payoff table `M`:
* `portSwap_conj`: exchanging the agent's two ports is conjugation by `X`, the agent whose ports
  `[1 : 1], [1 : −1]` are harmonic to the strategy ports. `portSwap_even_iff`,
  `portSwap_odd_iff`: even exactly when `M` commutes with `X`, odd exactly when it anticommutes.
* `zeroSum_iff_J`, `commonInterest_iff_J`: zero-sum (`M + Mᵀ = 0`) exactly when `M` commutes with
  `J = [[0, 1], [−1, 0]]` and has trace `0`; common interest (`M = Mᵀ`) exactly when
  `J M + M J = tr(M)·J`. **The zero-sum / common-interest split is the split by the interior
  element `J` (`J² = −I`); the exchange of ports is the split by the exterior element `X`.** They
  are different splits; they commute, and together cut every table into its `I, J, X, Z` parts
  (`four_parts`). `zeroSum_portSwap_odd`: every zero-sum table is odd under the exchange of
  ports; `Z` is odd and of common interest, so the converse fails.
* `commutant_split`: for an agent `A` and any `B`, `B = B∥ + B⊥` with
  `B∥ = (tr(AB) / tr(A²))·A` commuting with `A` and `B⊥` anticommuting with it (`AB⊥ + B⊥A = 0`).

**4. The population.** Every agent moves by the commutator with the sum `S` of all of them.
* `total_still`: `[A, S] + [B, S] + [C, S] = [S, S] = 0`: the sum is constant, so `S` is one fixed
  generator and every agent is conjugated by the same `e^{tS}`.
* `pair_rate`: `tr(A_i A_j)` is constant; `triple_rate`: the triple number `tr(A[B, C])` is
  constant. So the triangle game of `Obelisk.Readings.Games.Triangle` keeps its table while the
  ports turn, and its replicator conserves relative entropy on that fixed table
  (`ObeliskV6.Analysis.Games.TriangleFlow`). **Commutator flows are symmetries of every port
  game; the replicator moves within one game.**

Exact certificate: `engine/games/commutator.py` (rational Cayley steps).
-/
namespace ObeliskV6.Bridges.Games.Commutator
open ObeliskV6.Forms.Traceless ObeliskV6.Forms.Traceless.Traceless
open ObeliskV6.Forms.HarmonicQuadruple (M2)

/-- The sum of two traceless elements. -/
def add (A B : Traceless) : Traceless := ⟨A.a + B.a, A.b + B.b, A.c + B.c⟩

/-- The first-order change of `sq A` along a velocity `V`. -/
def sqRate (A V : Traceless) : Rat := 2 * A.a * V.a + A.b * V.c + A.c * V.b

/-! ## 1. The algebra -/

theorem sq_rate (A B : Traceless) : sqRate A (comm A B) = 0 := by
  simp only [sqRate, comm]; grind

theorem trB_rate (A B : Traceless) : trMul (comm A B) B = 0 := by
  simp only [trMul, comm]; grind

/-- The first-order change of `A.fixPoly u w` when `A` moves by `V` and `(u, w)` by `(du, dw)`. -/
def fixRate (A V : Traceless) (u w du dw : Rat) : Rat :=
  V.c * (u * u) - 2 * V.a * (u * w) - V.b * (w * w) + (2 * A.c * u - 2 * A.a * w) * du +
    (-(2 * A.a * u) - 2 * A.b * w) * dw

/-- **The ports move by `−B`.** -/
theorem fix_rate (A B : Traceless) (u w : Rat) :
    fixRate A (comm A B) u w (-(B.app u w).1) (-(B.app u w).2) = 0 := by
  simp only [fixRate, comm, app]; grind

def bracket (p q : Rat × Rat) : Rat := p.1 * q.2 - p.2 * q.1

/-- The rate of `[p, q]` when `p` and `q` move by `dp`, `dq`. -/
def bracketRate (p q dp dq : Rat × Rat) : Rat := bracket dp q + bracket p dq

def mv (B : Traceless) (p : Rat × Rat) : Rat × Rat := (-(B.app p.1 p.2).1, -(B.app p.1 p.2).2)

/-- Both moving by a traceless `B`: every bracket is constant. -/
theorem bracket_rate (B : Traceless) (p q : Rat × Rat) : bracketRate p q (mv B p) (mv B q) = 0 := by
  simp only [bracketRate, bracket, mv, app]; grind

/-- The cross-ratio numerator `[p,r][q,s]` of the ports `p, q` and `r, s` of two agents, all moving
by `B`, is constant (and so is the denominator). -/
theorem crossNum_rate (B : Traceless) (p q r s : Rat × Rat) :
    bracketRate p r (mv B p) (mv B r) * bracket q s + bracket p r * bracketRate q s (mv B q) (mv B s)
      = 0 := by
  rw [bracket_rate, bracket_rate]; grind

/-- One agent moving by `B`, the other fixed: the numerator changes at this rate. -/
theorem crossNum_one_rate (B : Traceless) (p q r s : Rat × Rat) :
    bracketRate p r (mv B p) (0, 0) * bracket q s + bracket p r * bracketRate q s (mv B q) (0, 0) =
      bracket (mv B p) r * bracket q s + bracket p r * bracket (mv B q) s := by
  simp only [bracketRate, bracket]; grind

/-! ## 2. The two-port game -/

/-- Moving the mix point `[s : 1 − s]` by `−B` moves `s` at this rate. -/
def pointRate (B : Traceless) (s : Rat) : Rat :=
  (mv B (s, 1 - s)).1 * (1 - s) - s * (mv B (s, 1 - s)).2

theorem point_rate (B : Traceless) (s : Rat) : pointRate B s = B.fixPoly s (1 - s) := by
  simp only [pointRate, mv, app, fixPoly]; grind

/-- The replicator rate of a two-port game, `s (1 − s)` times the advantage of the first port. -/
def repRate (G : Obelisk.Games.TwoPort) (s : Rat) : Rat :=
  s * (1 - s) * (s * G.a + (1 - s) * G.b - s * G.c - (1 - s) * G.d)

theorem replicator_rate (G : Obelisk.Games.TwoPort) (s : Rat) :
    repRate G s = s * (1 - s) * ((G.b - G.d) + (G.a - G.b - G.c + G.d) * s) := by
  simp only [repRate]; grind

/-- **The answer.** Some commutator flow moves the mix exactly as the replicator does at every `s`
exactly when the advantage of a port does not depend on the population, `κ = 0`. -/
theorem commutator_iff (G : Obelisk.Games.TwoPort) :
    (∃ B : Traceless, ∀ s, pointRate B s = repRate G s) ↔ G.a - G.b - G.c + G.d = 0 := by
  constructor
  · intro ⟨B, hB⟩
    have h0 := hB 0
    have h1 := hB 1
    have h2 := hB (1 / 2)
    have h3 := hB (1 / 3)
    simp only [point_rate, fixPoly, replicator_rate] at h0 h1 h2 h3
    grind
  · intro hk
    refine ⟨⟨-((G.b - G.d) / 2), 0, 0⟩, fun s => ?_⟩
    rw [point_rate, replicator_rate]
    simp only [fixPoly]
    rw [hk]; grind

/-- The generator then commutes with the agent `Z` whose ports are the two strategies. -/
theorem commutator_B_commutes (β : Rat) : comm ⟨1, 0, 0⟩ ⟨-(β / 2), 0, 0⟩ = Traceless.zero := by
  simp only [comm, Traceless.zero, Traceless.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- A zero-sum two-port game has `κ = 0`: its replicator is a commutator flow. -/
theorem zeroSum_kappa (b : Rat) :
    (⟨0, b, -b, 0⟩ : Obelisk.Games.TwoPort).a - (⟨0, b, -b, 0⟩ : Obelisk.Games.TwoPort).b -
      (⟨0, b, -b, 0⟩ : Obelisk.Games.TwoPort).c + (⟨0, b, -b, 0⟩ : Obelisk.Games.TwoPort).d = 0 := by
  simp only; grind

/-! ## 3. Two splits -/

def mul (P Q : M2 Rat) : M2 Rat := P.mul Q
def Xm : M2 Rat := ⟨0, 1, 1, 0⟩
def Jm : M2 Rat := ⟨0, 1, -1, 0⟩
def Zm : M2 Rat := ⟨1, 0, 0, -1⟩
def Im : M2 Rat := ⟨1, 0, 0, 1⟩

/-- The payoff table of a two-port game. -/
def tab (G : Obelisk.Games.TwoPort) : M2 Rat := ⟨G.a, G.b, G.c, G.d⟩

/-- Exchanging the ports is conjugation by `X`. -/
theorem portSwap_conj (G : Obelisk.Games.TwoPort) :
    tab (Obelisk.Games.portSwap G) = mul (mul Xm (tab G)) Xm := by
  simp only [tab, Obelisk.Games.portSwap, mul, M2.mul, Xm, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem portSwap_even_iff (G : Obelisk.Games.TwoPort) :
    Obelisk.Games.portSwap G = G ↔ mul Xm (tab G) = mul (tab G) Xm := by
  cases G
  simp only [Obelisk.Games.portSwap, tab, mul, M2.mul, Xm, M2.mk.injEq, Obelisk.Games.TwoPort.mk.injEq]
  constructor <;> intro h <;> grind

theorem portSwap_odd_iff (G : Obelisk.Games.TwoPort) :
    tab (Obelisk.Games.portSwap G) = (tab G).neg ↔ mul Xm (tab G) = (mul (tab G) Xm).neg := by
  cases G
  simp only [Obelisk.Games.portSwap, tab, mul, M2.mul, Xm, M2.neg, M2.mk.injEq]
  constructor <;> intro h <;> grind

/-- Zero-sum (`M + Mᵀ = 0`) exactly when `M` commutes with `J` and has trace zero. -/
theorem zeroSum_iff_J (M : M2 Rat) :
    (M.a + M.a = 0 ∧ M.b + M.c = 0 ∧ M.d + M.d = 0) ↔ (mul Jm M = mul M Jm ∧ M.a + M.d = 0) := by
  simp only [mul, M2.mul, Jm, M2.mk.injEq]
  constructor <;> intro h <;> grind

/-- Common interest (`M = Mᵀ`) exactly when `J M + M J = tr(M) · J`. -/
theorem commonInterest_iff_J (M : M2 Rat) :
    M.b = M.c ↔ (mul Jm M).b + (mul M Jm).b = (M.a + M.d) * Jm.b ∧
      (mul Jm M).c + (mul M Jm).c = (M.a + M.d) * Jm.c ∧
      (mul Jm M).a + (mul M Jm).a = 0 ∧ (mul Jm M).d + (mul M Jm).d = 0 := by
  simp only [mul, M2.mul, Jm]
  constructor <;> intro h <;> grind

/-- Every table is uniquely `i I + j J + x X + z Z`. -/
theorem four_parts (M : M2 Rat) :
    M = ⟨(M.a + M.d) / 2 + (M.a - M.d) / 2, (M.b - M.c) / 2 + (M.b + M.c) / 2,
      -((M.b - M.c) / 2) + (M.b + M.c) / 2, (M.a + M.d) / 2 - (M.a - M.d) / 2⟩ := by
  cases M; simp only [M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Every zero-sum two-port game is odd under the exchange of ports. -/
theorem zeroSum_portSwap_odd (b : Rat) :
    Obelisk.Games.portSwap ⟨0, b, -b, 0⟩ = ⟨0, -b, b, 0⟩ := by
  simp only [Obelisk.Games.portSwap]

/-- `Z` is odd under the exchange of ports and of common interest: the converse fails. -/
theorem Z_odd_common : Obelisk.Games.portSwap ⟨1, 0, 0, -1⟩ = ⟨-1, 0, 0, 1⟩ := by
  simp only [Obelisk.Games.portSwap]

/-- **The commutant split.** For an agent `A` (`sq A ≠ 0`) and any `B`, the part
`B∥ = (tr(AB)/tr(A²))·A` commutes with `A` and `B⊥ = B − B∥` anticommutes with it. -/
theorem commutant_split (A B : Traceless) (hA : trMul A A ≠ 0) :
    let k := trMul A B / trMul A A
    comm A (Traceless.smul k A) = Traceless.zero ∧
      trMul A ⟨B.a - k * A.a, B.b - k * A.b, B.c - k * A.c⟩ = 0 := by
  intro k
  constructor
  · simp only [comm, Traceless.smul, Traceless.zero, Traceless.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind
  · have hk : k * trMul A A = trMul A B := by
      simp only [k]; rw [Rat.div_mul_cancel hA]
    simp only [trMul] at *
    grind

/-! ## 4. The population -/

/-- The total is still: `[A, S] + [B, S] + [C, S] = 0` when `S = A + B + C`. -/
theorem total_still (A B C : Traceless) :
    add (add (comm A (add (add A B) C)) (comm B (add (add A B) C))) (comm C (add (add A B) C)) =
      Traceless.zero := by
  simp only [add, comm, Traceless.zero, Traceless.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `tr(A B)` is constant when both move by the commutator with `S`. -/
theorem pair_rate (A B S : Traceless) : trMul (comm A S) B + trMul A (comm B S) = 0 := by
  simp only [trMul, comm]; grind

/-- The triple number `tr(A [B, C])` is constant when all three move by the commutator with `S`. -/
theorem triple_rate (A B C S : Traceless) :
    trMul (comm A S) (comm B C) + trMul A (comm (comm B S) C) + trMul A (comm B (comm C S)) = 0 := by
  simp only [trMul, comm]; grind

end ObeliskV6.Bridges.Games.Commutator
