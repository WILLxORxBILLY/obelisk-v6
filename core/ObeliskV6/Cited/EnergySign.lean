/-!
# Cited — the sign of the electromagnetic energy

Lean core only. Rules of the layer as in `Cited.ENO`. Abstract read on 2026-12-10.

## The quotation

**Itin–Hehl, arXiv:gr-qc/0401016** ("Is the Lorentz signature of the metric of spacetime
electromagnetic in origin?", Ann. Phys. 312 (2004) 60–83). They determine "the Lenz rule (the
relative sign in Faraday's law), and the sign of the electromagnetic energy"; and "In this way,
we get a systematic understanding of the sign rules and the sign conventions in electrodynamics."

The 3 + 1 split used with it is the one of Hehl–Obukhov, *Foundations of Classical
Electrodynamics* (Birkhäuser, 2003), Part B: with a time function `σ`, `F = E ∧ dσ + B`,
`H = −ℋ ∧ dσ + D`, and the energy density 3-form `u = ½ (E ∧ D + B ∧ ℋ)`. (The book was not read
here; the split is the standard one of that book and of the abstract above, stated as the setting,
not quoted.)

## What is stated

* `PositiveEnergy`: the physical responses have positive energy density: for every response `κ`
  that is physical, the energy form of `κ` is positive on every nonzero 2-form. The energy form and
  the notion of physical response are parameters; `Bridges.EnergyOrientation` supplies the energy
  form `u` above in `DualityResponse`'s basis.
-/
namespace ObeliskV6.Cited.EnergySign

/-- Itin–Hehl (arXiv:gr-qc/0401016): the electromagnetic energy has a definite (positive) sign. -/
def PositiveEnergy {Op : Type} (physical positive : Op → Prop) : Prop :=
  ∀ κ, physical κ → positive κ

end ObeliskV6.Cited.EnergySign
