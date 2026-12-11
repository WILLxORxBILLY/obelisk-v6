import Mathlib

/-!
# The stochastic sector inequality (cited)

Mathlib, over `ℝ` and `ℂ`. A literature fact used by `SpiralMemory`, declared as a `Prop` with its
source, not proved and not an axiom.

* `GeneratorSector k`: every eigenvalue `−a + ib` of a `k`-state Markov generator (off-diagonal
  rates nonnegative, rows summing to zero) has `|b| sin (π/k) ≤ a cos (π/k)`.

Source: E. B. Davies, *Embeddable Markov Matrices*, arXiv:1001.1693v1 (11 January 2010), proof of
Theorem 9, equations (5)–(6), stated for `C − I` with `C` row-stochastic; attributed there to
Dmitriev–Dynkin within Karpelevich's description of the eigenvalues of stochastic matrices. Scope:
a generator `Q` equals `c (C − I)` for a stochastic `C` and `c > 0`, which carries the sector over;
BM-002 (section 5.2) also gives a self-contained polygon proof, not formalised here.
-/

namespace ObeliskV6.Analysis.Memory.SpiralCited

open Real

/-- **The stochastic sector inequality** (cited, not proved): every eigenvalue `−a + ib` of a
`k`-state Markov generator has `|b| sin (π/k) ≤ a cos (π/k)`, i.e. `|b| ≤ a cot (π/k)`.
E. B. Davies, *Embeddable Markov Matrices*, arXiv:1001.1693v1 (11 January 2010), proof of Theorem 9,
equations (5)–(6), stated for `C − I` with `C` row-stochastic and attributed to Dmitriev–Dynkin in
Karpelevich's theory; a generator is `c (C − I)` with `C` stochastic. -/
def GeneratorSector (k : ℕ) : Prop :=
  ∀ Q : Fin k → Fin k → ℝ, (∀ i j, i ≠ j → 0 ≤ Q i j) → (∀ i, ∑ j, Q i j = 0) →
    ∀ (a b : ℝ) (w : Fin k → ℂ), w ≠ 0 →
      (∀ i, ∑ j, (Q i j : ℂ) * w j = ((-a : ℂ) + b * Complex.I) * w i) →
      |b| * sin (π / k) ≤ a * cos (π / k)

end ObeliskV6.Analysis.Memory.SpiralCited
