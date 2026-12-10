/-!
# Cited — the light cone from a premetric electromagnetic response

Lean core only. Rules of the layer as in `Cited.ENO`. Abstracts read on 2026-12-10.

## The quotations

**Obukhov–Hehl, arXiv:gr-qc/9904067** (Phys. Lett. B 458 (1999) 466). "The Maxwell equations are
formulated on an arbitrary (1+3)-dimensional manifold." Then, "imposing a (constrained) linear
constitutive relation between electromagnetic field (E,B) and excitation", "we derive the metric
of spacetime therefrom."

**Rubilar, arXiv:0706.2193** ("Linear pre-metric electrodynamics and deduction of the light cone",
Ann. Phys. (Leipzig) 11 (2002) 717). "Closure and symmetry of the constitutive tensor will be
found as conditions which ensure the existence of a conformal metric." "the metric components can
be explicitly deduced from the constitutive tensor".

**Itin–Hehl, arXiv:gr-qc/0401016** (Ann. Phys. 312 (2004) 60). "A local, linear, and symmetric
spacetime relation between H and F is assumed." "if electric/magnetic reciprocity is postulated, a
Lorentzian metric of spacetime" [is found], "thereby excluding Euclidean signature".

**Paznokas, arXiv:2501.14419** ("Non-Invertible SO(2) Symmetry of 4d Maxwell from Continuous
Gaugings"). "Using a non-compact symmetry topological field theory (symTFT) to encode continuous
global symmetries of the boundary theory"; it finds "condensation defects that implement the
non-invertible SO(2) self-duality symmetry." (An `SL(2, ℝ)` action on the doublet of 2-forms was
not found verbatim in the abstracts read; the `SL(2, ℝ)` generators used in `Bridges.DualityResponse`
are the traceless matrices acting on the doublet `(F, H)` by definition, not a quotation.)

## What is stated

* `ClosureSymmetryGivesMetric`: Rubilar's theorem as a hypothesis on a response operator `J` on
  2-forms of a 4-dimensional space: if `J² = −1` (closure) and `J` is self-adjoint for the wedge
  pairing (symmetry), then a conformal class of metrics exists whose Hodge star is `±J`; the
  conclusion is an uninterpreted `Prop` (`lorentzianConformal J`).
* `StarDeterminesConformalClass`: Rubilar's deduction of the metric from the response, as the
  hypothesis that two metrics with the same Hodge star are conformal.
* `ReciprocityExcludesEuclidean`: Itin–Hehl's statement that the signature is Lorentzian, not
  Euclidean, under reciprocity, as the same kind of hypothesis.
-/
namespace ObeliskV6.Cited.PremetricLightCone

/-- Rubilar (arXiv:0706.2193): closure and symmetry of the response give a conformal metric. -/
def ClosureSymmetryGivesMetric {Op : Type} (closure symmetric : Op → Prop)
    (lorentzianConformal : Op → Prop) : Prop :=
  ∀ J, closure J → symmetric J → lorentzianConformal J

/-- Rubilar (arXiv:0706.2193): "the metric components can be explicitly deduced from the
constitutive tensor": a response that is a Hodge star determines the conformal class of its
metric. Proved for diagonal metrics in `Bridges.StarConformal.diag_star_unique`. -/
def StarDeterminesConformalClass {Op Met : Type} (star : Met → Op) (conformal : Met → Met → Prop) :
    Prop :=
  ∀ g g', star g = star g' → conformal g g'

/-- Itin–Hehl (arXiv:gr-qc/0401016): under reciprocity the signature is Lorentzian. -/
def ReciprocityExcludesEuclidean {Op : Type} (reciprocal lorentzian : Op → Prop) : Prop :=
  ∀ J, reciprocal J → lorentzian J

end ObeliskV6.Cited.PremetricLightCone
