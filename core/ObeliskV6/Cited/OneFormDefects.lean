/-!
# Cited — a ℤ/2 1-form symmetry in 3+1 dimensions: global forms, duality and triality defects

Lean core only. Rules of the layer as in `Cited.ENO`. Quotations read from the arXiv HTML
versions on 2026-12-10 (1305.0318 v5; 2204.09025 v2; 2111.01141 v3; 2209.11062 v3).

## The quotations

**Aharony–Seiberg–Tachikawa, arXiv:1305.0318, §1.2 (the example su(2)).** "The weights of the
available line operators of the three choices, SU(2) and SO(3)±". "Alternatively, they can be
described by shifting θ by 2π :" `SO(3)₊^θ = SO(3)₋^{θ+2π}`. "This means that when G=SO(3) the
periodicity of θ is 4π." "This is due to the fact that on spin manifolds" "the instanton number
of SO(3) gauge theories is a multiple of 1/2"; footnote: "On non-spin manifolds there can be
“quarter instantons” and the periodicity of θ is 8π".

**Kaidi–Ohmori–Zheng, arXiv:2111.01141.** Abstract: "the presence of such non-invertible defects
implies self-duality under a particular gauging". Eq. (5), §I.1:
`𝒩(M₃) × 𝒩(M₃) = (1/|H⁰(M₃, ℤ₂)|) Σ_{Σ ∈ H₂(M₃, ℤ₂)} (−1)^{Q(Σ)} L(Σ)`; eq. (13): `𝒩 × 𝒩 = 𝒞`.

**Choi–Córdova–Hsin–Lam–Shao, arXiv:2204.09025.** Abstract: "and duality and triality defects
from gauging in half of spacetime." Duality defect, eq. (1.4): `𝒟̄₂ × 𝒟₂ = 𝒟₂ × 𝒟̄₂ = 𝒞₀`,
`𝒟₂ × 𝒟₂ = 𝒰 × 𝒞₀`; it "can be thought of as the “square root” of the condensation defect".
Triality defect ("we call this defect the triality defect 𝒟3"), `N` even, eq. (1.5):
`𝒟̄₃ × 𝒟₃ = 𝒞₀`, `𝒟₃ × 𝒟̄₃ = 𝒞_{N/2}`, `𝒟₃ × 𝒟₃ = U(1)_N 𝒟̄₃`; eq. (3.11):
`𝒟₃ × 𝒟₃ × 𝒟₃ = U(1)_N 𝒞₀ = U(1)_N 𝒞_{N/2}`. "When N is even, the fusion rule is
non-invertible and non-commutative".

**Kaidi–Ohmori–Zheng, arXiv:2209.11062, §1.4.** The 4+1d Symmetry TFT of a ℤ_N 1-form symmetry
is "again simply a ℤN(1) gauge theory". (Its action with two 2-form fields is in its §6, which
was not read verbatim here; the identification of the derivation's words with its surfaces is
the choice made in `Bridges.OneFormSandwich`, not a quotation.)

## What is stated

These are hypotheses for the theorems that use them; Lean has no defects here. Each is the
combinatorial shadow the source gives:
* `ThreeGlobalForms`: for su(2) there are three global forms, `SU(2)`, `SO(3)₊`, `SO(3)₋`, and
  `θ → θ + 2π` exchanges the two `SO(3)` forms (AST §1.2).
* `SpinDependence`: the periodicity of `θ` for `SO(3)` is `4π` on spin manifolds and `8π` on
  non-spin ones (AST §1.2 and footnote).
* `DualitySquare`, `TrialityCube`: the duality defect squares (up to an invertible factor) to a
  condensation defect, and the triality defect's cube is a TQFT times a condensation defect
  (CCHLS eqs. (1.4), (3.11)). The order of their action on the set of global forms (2 and 3) is a
  reading of those rules (a condensation defect is read as acting trivially on the set of global
  forms), not a quotation.
-/
namespace ObeliskV6.Cited.OneFormDefects

/-- AST §1.2: su(2) has three global forms, and the `2π` theta shift exchanges `SO(3)₊`, `SO(3)₋`.
`forms` is the number of global forms, `tExchangesSO3` the statement about the shift. -/
def ThreeGlobalForms (forms : Nat) (tExchangesSO3 : Prop) : Prop := forms = 3 ∧ tExchangesSO3

/-- AST §1.2: `θ`-periodicity of `SO(3)` is `4π` on spin manifolds and `8π` on non-spin ones
(`periodSpin`, `periodNonSpin` in units of `π`). -/
def SpinDependence (periodSpin periodNonSpin : Nat) : Prop := periodSpin = 4 ∧ periodNonSpin = 8

/-- CCHLS (1.4): the duality defect's action on the global forms has order 2 (its square is a
condensation defect, which acts trivially on them). -/
def DualitySquare (orderOnForms : Nat) : Prop := orderOnForms = 2

/-- CCHLS (3.11): the triality defect's cube is a TQFT times a condensation defect; its action on
the global forms has order 3. -/
def TrialityCube (orderOnForms : Nat) : Prop := orderOnForms = 3

end ObeliskV6.Cited.OneFormDefects
