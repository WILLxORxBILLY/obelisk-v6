/-!
# Cited — twist defects of the toric code under electric–magnetic exchange

Lean core only. Rules of the layer as in `Cited.ENO`. Quotations read from the arXiv HTML version
of arXiv:1004.1838 on 2026-12-10 (the whole text).

## The quotations

**Bombin, "Topological order with a twist: Ising anyons from an abelian model", arXiv:1004.1838.**
Abstract: "showing that a process where defects are braided and fused has the same outcome as if
they were Ising anyons." Introduction: "In this model anyons have no computational power, but we
will show that twists behave as Ising anyons". Section "Generalized charges": "The eigenvalues of
Sγ distinguish two new topological charges: σ+ for Sγ=i and σ− for Sγ=−i." "We have six
generalized topological charges in the model: 1, e, m, ϵ, σ+ and σ−." Eq. (6):
"σ±×σ±=1+ϵ, σ±×σ∓=e+m, σ±×ϵ=σ±, σ±×e=σ±×m=σ∓." Caveat: "These are not the charges of an anyon
model, because anyonic charges are not modified through braiding." "In conclusion, σ+ twists
exactly mimic Ising anyons under braiding and fusion."

**Not found verbatim** in what was read (Barkeshli–Bonderson–Cheng–Wang arXiv:1410.4540 has the
example in its §XI.9.2, which was not reached): the statement that gauging the `e ↔ m` symmetry
gives `Ising × Ising‾`, and the quantum dimension `√2` of the twists. The dimension is proved in
`Bridges.TwistDefects` from the fusion rules; the gauged theory is left uncited.

## What is stated

* `TwistFusion`: Bombin's eq. (6) as a hypothesis about a labelled fusion table: the six charges
  fuse by eq. (6). `Bridges.TwistDefects` checks that its table satisfies it.
-/
namespace ObeliskV6.Cited.TwistDefects

/-- Bombin eq. (6), on labels `0 = 1, 1 = e, 2 = m, 3 = ϵ, 4 = σ+, 5 = σ−`: `N a b c` is the
multiplicity of `c` in `a × b`. -/
def TwistFusion (N : Nat → Nat → Nat → Nat) : Prop :=
  ∀ c, c < 6 →
    N 4 4 c = (if c = 0 ∨ c = 3 then 1 else 0) ∧ N 5 5 c = (if c = 0 ∨ c = 3 then 1 else 0) ∧
    N 4 5 c = (if c = 1 ∨ c = 2 then 1 else 0) ∧
    N 4 3 c = (if c = 4 then 1 else 0) ∧ N 5 3 c = (if c = 5 then 1 else 0) ∧
    N 4 1 c = (if c = 5 then 1 else 0) ∧ N 4 2 c = (if c = 5 then 1 else 0) ∧
    N 5 1 c = (if c = 4 then 1 else 0) ∧ N 5 2 c = (if c = 4 then 1 else 0)

end ObeliskV6.Cited.TwistDefects
