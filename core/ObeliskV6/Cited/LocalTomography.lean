/-!
# Cited — local tomography picks the complex qubit

Lean core only. Rules of the layer as in `Cited.ENO`: each fact is a `def … : Prop` with its
source; nothing here is an axiom. Abstracts read on 2026-12-10 (arXiv API).

## The quotations

**Hardy, arXiv:quant-ph/0101012** ("Quantum theory from five reasonable axioms"). "In this paper
it is shown that quantum theory can be derived from five very reasonable axioms." The counting
used: a system with `N` distinguishable states has `K = N^r` parameters, and composites have
`K_AB = K_A K_B` (local tomography); this gives `r = 2` once classical theory (`r = 1`) is set
aside by continuity. (The counting is from the body of the paper, not from the abstract.)

**Wootters**, "Local accessibility of quantum states", in *Complexity, Entropy and the Physics of
Information*, ed. W. H. Zurek (Addison-Wesley, 1990), 39–46. The counting `K_AB = K_A K_B` for
complex quantum theory and its failure for real quantum theory. (Not read here; cited for priority.)

**Masanes–Müller, arXiv:1004.1483** (New J. Phys. 13 (2011) 063001). "the full formalism of
quantum theory can instead be derived from five simple physical requirements"; the derivation
gives "a group-theoretic explanation of the Bloch ball and its three-dimensionality".

**Dakić–Brukner, arXiv:0911.0695** (in *Deep Beauty*, ed. H. Halvorson, CUP 2011, 365–392).
"(2) (Locality) The state of a composite system is completely determined by measurements on its
subsystems." With (1) and (3), "classical probability theory and quantum theory can be
reconstructed".

**Barnum–Wilce, arXiv:1202.4513** ("Local tomography and the Jordan structure of quantum
theory", Found. Phys. 44 (2014) 192). "orthodox finite-dimensional complex quantum mechanics with
superselection rules is the only non-signaling probabilistic theory in which (i) individual
systems are Jordan algebras …, (ii) composites are locally tomographic … and (iii) at least one
system has the structure of a qubit."

**Barnum–Graydon–Wilce, arXiv:1606.09331** (Quantum 4 (2020) 359). "any composite of simple,
non-exceptional EJAs is a direct summand of their universal tensor product"; "the composite of two
complex quantum systems comes with an extra classical bit"; "the information capacity … of a
composite is greater than the product of the capacities of its constituents" in some cases.

## What is stated

* `JordanLocalTomography`: Barnum–Wilce as a hypothesis on a class of systems: if every system is
  a Jordan algebra, composites are locally tomographic, and one system is a qubit, then every
  system is complex quantum.
* `BlochBallThree`: Masanes–Müller as a hypothesis: under their requirements a generalised bit has
  a Bloch ball of dimension three.
* `ReconstructionByLocality`: Dakić–Brukner as a hypothesis: the three axioms with continuous
  reversibility give quantum theory.
-/
namespace ObeliskV6.Cited.LocalTomography

/-- Barnum–Wilce (arXiv:1202.4513): Jordan systems, locally tomographic composites and one qubit
give complex quantum theory. -/
def JordanLocalTomography {Sys : Type} (isJordan locallyTomographic hasQubit : Prop)
    (isComplexQuantum : Sys → Prop) : Prop :=
  isJordan → locallyTomographic → hasQubit → ∀ s, isComplexQuantum s

/-- Masanes–Müller (arXiv:1004.1483): the Bloch ball of a generalised bit is three-dimensional. -/
def BlochBallThree (requirements : Prop) (blochDim : Nat) : Prop :=
  requirements → blochDim = 3

/-- Dakić–Brukner (arXiv:0911.0695): information capacity, locality and continuous reversibility
give quantum theory. -/
def ReconstructionByLocality (capacity locality continuousReversibility isQuantum : Prop) : Prop :=
  capacity → locality → continuousReversibility → isQuantum

end ObeliskV6.Cited.LocalTomography
