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

**Barkeshli–Bonderson–Cheng–Wang, "Symmetry Fractionalization, Defects, and Gauging of
Topological Phases", arXiv:1410.4540 v4, §XI.I.2 "Electric-magnetic duality symmetry"** (read
from the PDF, pp. 84–86, on 2026-12-10). "The fusion rules indicate that the quantum dimensions of
the defects are d_{σ_s} = √2." After the fusion rules (637)–(645) of the gauged theory and the
identification (646) of its nine charges with pairs `(a_L, a_R)`, and the S-matrix (650),
`S_{(a_L,a_R)(b_L,b_R)} = S^Ising_{a_L b_L} S^Ising_{a_R b_R}`: "This allows us to uniquely
identify the gauged theory as Ising ⊠ \overline{Ising} for κ_σ = 1 and SU(2)_2 ⊠
\overline{SU(2)_2} for κ_σ = −1." (`κ_σ` is the Frobenius–Schur indicator of the twist defects;
the two values are the two classes of `H³(ℤ/2, U(1)) = ℤ/2`.) The PDF's text layer drops
overbars; the bar is fixed by the quoted twists (649), "θ_{(σ±,q)} = q(√κ_σ e^{−iπ/8})^{±1}", read
through (646), "(I_L, σ_R) = (σ+, +)", "(σ_L, I_R) = (σ−, +)": for `κ_σ = 1` the two `σ`'s have
twists `e^{−iπ/8}` and `e^{+iπ/8}`, one factor of each chirality.

## What is stated

* `TwistFusion`: Bombin's eq. (6) as a hypothesis about a labelled fusion table: the six charges
  fuse by eq. (6). `Bridges.TwistDefects` checks that its table satisfies it.
* `GaugedMirror gaugedIs`: BBCW §XI.I.2: gauging the `e ↔ m` symmetry of the toric code gives
  `Ising ⊠ Ising‾` when `κ_σ = 1` and `SU(2)₂ ⊠ SU(2)₂‾` when `κ_σ = −1`. `gaugedIs κ` is the
  (uninterpreted) statement that the gauged theory with indicator sign `κ` (`true` for `+1`) is
  the product named for that sign.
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

/-- BBCW §XI.I.2, as a hypothesis: for each sign of the twist defects' Frobenius–Schur indicator
(`true` for `κ_σ = 1`, giving `Ising ⊠ Ising‾`; `false` for `κ_σ = −1`, giving
`SU(2)₂ ⊠ SU(2)₂‾`), the gauged toric code is that product. -/
def GaugedMirror (gaugedIs : Bool → Prop) : Prop := ∀ κ, gaugedIs κ

end ObeliskV6.Cited.TwistDefects
