import Obelisk.Readings.Dynamics.MemoryCost

/-!
# A shared random bit and one message bit simulate the four-preparation table; four joint states
# cross the cut

Lean core only. Rationals.

**The stated choice:** allowing sender and receiver one pre-shared uniform random bit `k` in
addition to the one-bit message `m` (so four joint states `(k, m)` cross the cut).

The four preparations `+X, −X, +Z, −Z` of the planar directions at full contrast and the two binary
probes `X`, `Z`: a preparation in the probed direction answers its sign for sure; a preparation in
the other direction answers each sign with chance `½`. `tableHalves b s p o` is twice the chance
that preparation (basis `b`, sign `s`) answers `o` to probe `p` (bases and signs are `Bool`:
`false` = `X` / `+`).

**The protocol.** Sender and receiver share a uniform bit `k`. The sender sends one bit
`m = s` if the preparation is in `X`, and `m = s xor k` if it is in `Z`. The receiver answers
`m` to probe `X` and `m xor k` to probe `Z`.

Proved:
* `protocol_exact`: over the two equally likely values of the shared bit, the protocol's answer has
  exactly the table's chances, for every preparation, probe and answer (counted in halves).
* `joint_states`: what crosses the cut is the pair (shared bit, message bit): four joint states.
  Counting only the message, one bit suffices; counting every register that crosses the cut, four
  states are used. So a free shared seed changes the apparent memory cost of the table from four
  classical states to two; under the contract that every retained register counts, it is four.
-/
namespace ObeliskV6.Bridges.Information.SharedSeed

/-- The four-preparation table at full contrast, in halves: `2 · Pr(answer o)`. -/
def tableHalves (b s p o : Bool) : Nat :=
  if b = p then (if o = s then 2 else 0) else 1

/-- The message bit. -/
def msg (b s k : Bool) : Bool := if b then (s ^^ k) else s

/-- The receiver's answer. -/
def answer (m k p : Bool) : Bool := if p then (m ^^ k) else m

/-- Over the two values of the shared bit, how many give answer `o` (`= 2 · Pr(answer o)`). -/
def simCount (b s p o : Bool) : Nat :=
  (if answer (msg b s false) false p = o then 1 else 0) +
    (if answer (msg b s true) true p = o then 1 else 0)

/-- **The protocol reproduces the table exactly.** -/
theorem protocol_exact : ∀ b s p o : Bool, simCount b s p o = tableHalves b s p o := by
  decide

/-- Everything that crosses the cut: four joint states. -/
def crossing : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

theorem joint_states : (∀ x : Bool × Bool, x ∈ crossing) ∧ crossing.length = 4 := by
  refine ⟨fun x => ?_, rfl⟩
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> decide

/-- Without a shared seed, two classical states cannot hold the four preparations at nonzero
contrast (`Readings.Dynamics.MemoryCost.two_states_fail`), whereas `protocol_exact` and
`joint_states` simulate the full-contrast table using four joint `(seed, message)` states. -/
theorem unseeded_two_states_fail (r : Rat) (x z : Nat → Rat)
    (P : Nat → Nat → Rat) :
    ¬ Obelisk.Readings.Dynamics.MemoryCost.TurnModel 2 r (1 / 2) x z P :=
  Obelisk.Readings.Dynamics.MemoryCost.two_states_fail r (1 / 2) (by grind) x z P

end ObeliskV6.Bridges.Information.SharedSeed
