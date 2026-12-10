import Guardrails.Obelisk.Apex
import Guardrails.Obelisk.BandInversion
import Guardrails.Obelisk.BaseNorm
import Guardrails.Obelisk.Contraction
import Guardrails.Obelisk.Distinctions
import Guardrails.Obelisk.DomainBoundary
import Guardrails.Obelisk.DualNorms
import Guardrails.Obelisk.EndpointGains
import Guardrails.Obelisk.EndpointKernel
import Guardrails.Obelisk.ExteriorField
import Guardrails.Obelisk.Geometry
import Guardrails.Obelisk.ImpliedBoundary
import Guardrails.Obelisk.Pairs
import Guardrails.Obelisk.Plaquette
import Guardrails.Obelisk.Primitives
import Guardrails.Obelisk.Readings.ArchimedesChart
import Guardrails.Obelisk.Readings.BandIdentity
import Guardrails.Obelisk.Readings.BlindEvolution
import Guardrails.Obelisk.Readings.BlochHalfBall
import Guardrails.Obelisk.Readings.Block
import Guardrails.Obelisk.Readings.Ceiling
import Guardrails.Obelisk.Readings.CellPermanent
import Guardrails.Obelisk.Readings.CellRadical
import Guardrails.Obelisk.Readings.CellTouching
import Guardrails.Obelisk.Readings.CliffordCube
import Guardrails.Obelisk.Readings.ConeJointPBH
import Guardrails.Obelisk.Readings.ConePBHClosure
import Guardrails.Obelisk.Readings.ConeReductions
import Guardrails.Obelisk.Readings.ConeSpectralPBH
import Guardrails.Obelisk.Readings.Counterexamples
import Guardrails.Obelisk.Readings.Distance
import Guardrails.Obelisk.Readings.Dynamics.Agents
import Guardrails.Obelisk.Readings.Dynamics.Closure
import Guardrails.Obelisk.Readings.Dynamics.CommonPort
import Guardrails.Obelisk.Readings.Dynamics.Consolidation
import Guardrails.Obelisk.Readings.Dynamics.Divisible
import Guardrails.Obelisk.Readings.Dynamics.FoldMemory
import Guardrails.Obelisk.Readings.Dynamics.FrameHolonomy
import Guardrails.Obelisk.Readings.Dynamics.Lumpable
import Guardrails.Obelisk.Readings.Dynamics.MemoryCost
import Guardrails.Obelisk.Readings.Dynamics.Observed
import Guardrails.Obelisk.Readings.Dynamics.ParityProcess
import Guardrails.Obelisk.Readings.Dynamics.Policy
import Guardrails.Obelisk.Readings.Dynamics.PooledReading
import Guardrails.Obelisk.Readings.Dynamics.Selection
import Guardrails.Obelisk.Readings.Dynamics.Sufficiency
import Guardrails.Obelisk.Readings.Dynamics.Switching
import Guardrails.Obelisk.Readings.EdgeParity
import Guardrails.Obelisk.Readings.EqualHalfGrid
import Guardrails.Obelisk.Readings.FiniteTransport
import Guardrails.Obelisk.Readings.FoldKernel
import Guardrails.Obelisk.Readings.FortyFive
import Guardrails.Obelisk.Readings.Games.Bayes
import Guardrails.Obelisk.Readings.Games.Cochains
import Guardrails.Obelisk.Readings.Games.Congestion
import Guardrails.Obelisk.Readings.Games.Cubic
import Guardrails.Obelisk.Readings.Games.Hypergraph
import Guardrails.Obelisk.Readings.Games.Linking
import Guardrails.Obelisk.Readings.Games.MeasureGuess
import Guardrails.Obelisk.Readings.Games.Population
import Guardrails.Obelisk.Readings.Games.PortGraph
import Guardrails.Obelisk.Readings.Games.Split
import Guardrails.Obelisk.Readings.Games.Swap
import Guardrails.Obelisk.Readings.Games.Tables
import Guardrails.Obelisk.Readings.Games.Triangle
import Guardrails.Obelisk.Readings.Games.TwoPort
import Guardrails.Obelisk.Readings.Hierarchy
import Guardrails.Obelisk.Readings.Information.SeamCells
import Guardrails.Obelisk.Readings.InteriorGradients
import Guardrails.Obelisk.Readings.IntervalCochains
import Guardrails.Obelisk.Readings.JointReading
import Guardrails.Obelisk.Readings.Locality
import Guardrails.Obelisk.Readings.MatrixChart
import Guardrails.Obelisk.Readings.MeridianSymmetry
import Guardrails.Obelisk.Readings.MirrorCoupling
import Guardrails.Obelisk.Readings.MirrorQuotient
import Guardrails.Obelisk.Readings.NonInvertibility
import Guardrails.Obelisk.Readings.NullPermanent
import Guardrails.Obelisk.Readings.Observability
import Guardrails.Obelisk.Readings.Obstructions
import Guardrails.Obelisk.Readings.PairFold
import Guardrails.Obelisk.Readings.Pairing.CellSites
import Guardrails.Obelisk.Readings.Pairing.Chain
import Guardrails.Obelisk.Readings.Pairing.FMove
import Guardrails.Obelisk.Readings.Pairing.LocalityCounterexamples
import Guardrails.Obelisk.Readings.Pairing.Locked
import Guardrails.Obelisk.Readings.Pairing.Majorana
import Guardrails.Obelisk.Readings.Pairing.NoGate
import Guardrails.Obelisk.Readings.Pairing.NoLink
import Guardrails.Obelisk.Readings.Pairing.PairingCounterexamples
import Guardrails.Obelisk.Readings.Pairing.PairingSpectator
import Guardrails.Obelisk.Readings.Pairing.Pairings
import Guardrails.Obelisk.Readings.Pairing.PauliInstance
import Guardrails.Obelisk.Readings.Pairing.SignOdd
import Guardrails.Obelisk.Readings.Pairing.SingletBridge
import Guardrails.Obelisk.Readings.Pairing.SupportApplied
import Guardrails.Obelisk.Readings.Pairing.ValueSites
import Guardrails.Obelisk.Readings.Pairing.ValueWindow
import Guardrails.Obelisk.Readings.PermanentCone
import Guardrails.Obelisk.Readings.PermanentLevel
import Guardrails.Obelisk.Readings.ProductChannel
import Guardrails.Obelisk.Readings.ReturnedArrival
import Guardrails.Obelisk.Readings.RingChains
import Guardrails.Obelisk.Readings.ScaleCone
import Guardrails.Obelisk.Readings.SealedApex
import Guardrails.Obelisk.Readings.SealedJordan
import Guardrails.Obelisk.Readings.SetpointPairing
import Guardrails.Obelisk.Readings.SetpointSignal
import Guardrails.Obelisk.Readings.SlopeMetric
import Guardrails.Obelisk.Readings.SmoothFold
import Guardrails.Obelisk.Readings.Spectator
import Guardrails.Obelisk.Readings.SurfaceReading
import Guardrails.Obelisk.Readings.VolumeLaws
import Guardrails.Obelisk.Readings.Walk
import Guardrails.Obelisk.Recovery
import Guardrails.Obelisk.ScaleGauge
import Guardrails.Obelisk.SharedPorts
import Guardrails.Obelisk.SlopeFamily
import Guardrails.Obelisk.SlopeOne
import Guardrails.Obelisk.SwapFields
import Guardrails.Obelisk.Symmetry
import Guardrails.Obelisk.ThreeOrders
import Guardrails.ObeliskV6.Analysis.Bethe
import Guardrails.ObeliskV6.Analysis.BetheBlock
import Guardrails.ObeliskV6.Analysis.BetheCited
import Guardrails.ObeliskV6.Analysis.BetheCycle
import Guardrails.ObeliskV6.Analysis.BetheN
import Guardrails.ObeliskV6.Analysis.FoldBit
import Guardrails.ObeliskV6.Analysis.Games.Communication
import Guardrails.ObeliskV6.Analysis.Games.CouplingValue
import Guardrails.ObeliskV6.Analysis.Games.Credit
import Guardrails.ObeliskV6.Analysis.Games.CubicEntropy
import Guardrails.ObeliskV6.Analysis.Games.IsingBoundary
import Guardrails.ObeliskV6.Analysis.Games.Kelly
import Guardrails.ObeliskV6.Analysis.Games.MajorityKelly
import Guardrails.ObeliskV6.Analysis.Games.ParityFit
import Guardrails.ObeliskV6.Analysis.Games.ParityWyner
import Guardrails.ObeliskV6.Analysis.Games.PortKelly
import Guardrails.ObeliskV6.Analysis.Games.Replicator
import Guardrails.ObeliskV6.Analysis.Games.SharedPortKelly
import Guardrails.ObeliskV6.Analysis.Games.TriangleFlow
import Guardrails.ObeliskV6.Analysis.Information.AreaLawN
import Guardrails.ObeliskV6.Analysis.Information.BlochBall
import Guardrails.ObeliskV6.Analysis.Information.BoostTemperature
import Guardrails.ObeliskV6.Analysis.Information.BoundaryEntropy
import Guardrails.ObeliskV6.Analysis.Information.CausalAction
import Guardrails.ObeliskV6.Analysis.Information.Conditional
import Guardrails.ObeliskV6.Analysis.Information.CrossRatioInfo
import Guardrails.ObeliskV6.Analysis.Information.CutBits
import Guardrails.ObeliskV6.Analysis.Information.EntanglementEquilibrium
import Guardrails.ObeliskV6.Analysis.Information.EntropicOrder
import Guardrails.ObeliskV6.Analysis.Information.EquilibriumCited
import Guardrails.ObeliskV6.Analysis.Information.FiniteWedge
import Guardrails.ObeliskV6.Analysis.Information.FirstLaw
import Guardrails.ObeliskV6.Analysis.Information.FoldChannel
import Guardrails.ObeliskV6.Analysis.Information.FormEntropy
import Guardrails.ObeliskV6.Analysis.Information.FormTemperature
import Guardrails.ObeliskV6.Analysis.Information.HiddenVariation
import Guardrails.ObeliskV6.Analysis.Information.HilbertDisk
import Guardrails.ObeliskV6.Analysis.Information.HilbertTriangle
import Guardrails.ObeliskV6.Analysis.Information.LiftChain
import Guardrails.ObeliskV6.Analysis.Information.LumpEntropy
import Guardrails.ObeliskV6.Analysis.Information.MarkovCut
import Guardrails.ObeliskV6.Analysis.Information.MemoryRank
import Guardrails.ObeliskV6.Analysis.Information.OneBitApprox
import Guardrails.ObeliskV6.Analysis.Information.OneBitBarrier
import Guardrails.ObeliskV6.Analysis.Information.OneBitRefine
import Guardrails.ObeliskV6.Analysis.Information.PathChain
import Guardrails.ObeliskV6.Analysis.Information.ScaleAndArea
import Guardrails.ObeliskV6.Analysis.Information.SeamCut
import Guardrails.ObeliskV6.Analysis.Information.SeamShannon
import Guardrails.ObeliskV6.Analysis.Information.SeamSplit
import Guardrails.ObeliskV6.Analysis.Information.ShadowInfo
import Guardrails.ObeliskV6.Analysis.Information.Shannon
import Guardrails.ObeliskV6.Analysis.Information.StabiliserReduction
import Guardrails.ObeliskV6.Analysis.KrylovPBH
import Guardrails.ObeliskV6.Analysis.KrylovPBHSmall
import Guardrails.ObeliskV6.Analysis.LogBarrier
import Guardrails.ObeliskV6.Analysis.Memory.BoundaryMemory
import Guardrails.ObeliskV6.Analysis.Memory.CommonMemory
import Guardrails.ObeliskV6.Analysis.Memory.TriangleDiamond
import Guardrails.ObeliskV6.Analysis.Substrate.AutDimension
import Guardrails.ObeliskV6.Analysis.Substrate.BoundarySymmetry
import Guardrails.ObeliskV6.Analysis.Substrate.BoundarySymmetryAverage
import Guardrails.ObeliskV6.Analysis.Substrate.Circular
import Guardrails.ObeliskV6.Analysis.Substrate.Dual
import Guardrails.ObeliskV6.Analysis.Substrate.Form
import Guardrails.ObeliskV6.Analysis.Substrate.FormalReality
import Guardrails.ObeliskV6.Analysis.Substrate.Harmonic
import Guardrails.ObeliskV6.Analysis.Substrate.HarmonicAgree
import Guardrails.ObeliskV6.Analysis.Substrate.Metric
import Guardrails.ObeliskV6.Analysis.Substrate.Necessity
import Guardrails.ObeliskV6.Analysis.Substrate.PairingClifford
import Guardrails.ObeliskV6.Analysis.Substrate.PairingHalfTurn
import Guardrails.ObeliskV6.Analysis.Substrate.PairingInfinite
import Guardrails.ObeliskV6.Analysis.Substrate.PairingInvariants
import Guardrails.ObeliskV6.Analysis.Substrate.PairingMirrors
import Guardrails.ObeliskV6.Analysis.Substrate.PairingOrder
import Guardrails.ObeliskV6.Analysis.Substrate.PairingSpace
import Guardrails.ObeliskV6.Analysis.Substrate.Polarity
import Guardrails.ObeliskV6.Analysis.Substrate.PrimitivesBridge
import Guardrails.ObeliskV6.Analysis.Substrate.Quadratic
import Guardrails.ObeliskV6.Analysis.Substrate.RevolutionVolumes
import Guardrails.ObeliskV6.Analysis.Substrate.Setpoints
import Guardrails.ObeliskV6.Analysis.Substrate.Spectral
import Guardrails.ObeliskV6.Analysis.Substrate.SpinFactor
import Guardrails.ObeliskV6.Analysis.Substrate.ThreeFixed
import Guardrails.ObeliskV6.Analysis.Substrate.Volumes
import Guardrails.ObeliskV6.Bridges.CausalCommutator
import Guardrails.ObeliskV6.Bridges.CellKernel
import Guardrails.ObeliskV6.Bridges.ConeField
import Guardrails.ObeliskV6.Bridges.ConeSign
import Guardrails.ObeliskV6.Bridges.DefectShadow
import Guardrails.ObeliskV6.Bridges.DefectShadowAll
import Guardrails.ObeliskV6.Bridges.DualityOrientation
import Guardrails.ObeliskV6.Bridges.DualityResponse
import Guardrails.ObeliskV6.Bridges.EnergyOrientation
import Guardrails.ObeliskV6.Bridges.Exchange
import Guardrails.ObeliskV6.Bridges.ExcitationJoin
import Guardrails.ObeliskV6.Bridges.FlowShadow
import Guardrails.ObeliskV6.Bridges.FoldCone
import Guardrails.ObeliskV6.Bridges.FormBoundary
import Guardrails.ObeliskV6.Bridges.FourStates
import Guardrails.ObeliskV6.Bridges.FusionRings
import Guardrails.ObeliskV6.Bridges.FusionShadow
import Guardrails.ObeliskV6.Bridges.Games.CHSH
import Guardrails.ObeliskV6.Bridges.Games.Commutator
import Guardrails.ObeliskV6.Bridges.Games.ComplexPorts
import Guardrails.ObeliskV6.Bridges.Games.Composition
import Guardrails.ObeliskV6.Bridges.Games.CrossRatio
import Guardrails.ObeliskV6.Bridges.Games.GHZ
import Guardrails.ObeliskV6.Bridges.Games.MagicSquare
import Guardrails.ObeliskV6.Bridges.Games.ResponseGame
import Guardrails.ObeliskV6.Bridges.Games.SharedParity
import Guardrails.ObeliskV6.Bridges.Games.ThreeStrategy
import Guardrails.ObeliskV6.Bridges.Games.TwoCells
import Guardrails.ObeliskV6.Bridges.Games.TwoPortGluing
import Guardrails.ObeliskV6.Bridges.GaugedMirror
import Guardrails.ObeliskV6.Bridges.HermitianBoundary
import Guardrails.ObeliskV6.Bridges.HermitianStrata
import Guardrails.ObeliskV6.Bridges.Information.AreaLaw
import Guardrails.ObeliskV6.Bridges.Information.ChiSquare
import Guardrails.ObeliskV6.Bridges.Information.CrossRatioOdds
import Guardrails.ObeliskV6.Bridges.Information.EntropicOrder
import Guardrails.ObeliskV6.Bridges.Information.FoldDefect
import Guardrails.ObeliskV6.Bridges.Information.OneBit
import Guardrails.ObeliskV6.Bridges.Information.OneBitHarmonic
import Guardrails.ObeliskV6.Bridges.Information.ResponseScale
import Guardrails.ObeliskV6.Bridges.Information.SharedSeed
import Guardrails.ObeliskV6.Bridges.Information.TestLadder
import Guardrails.ObeliskV6.Bridges.Information.VacuumWords
import Guardrails.ObeliskV6.Bridges.IsingExchange
import Guardrails.ObeliskV6.Bridges.JunctionPair
import Guardrails.ObeliskV6.Bridges.KramersWannierSeams
import Guardrails.ObeliskV6.Bridges.Ladder
import Guardrails.ObeliskV6.Bridges.LadderBoundaries
import Guardrails.ObeliskV6.Bridges.LadderFive
import Guardrails.ObeliskV6.Bridges.LadderSurface
import Guardrails.ObeliskV6.Bridges.LocalTomography
import Guardrails.ObeliskV6.Bridges.LorentzCone
import Guardrails.ObeliskV6.Bridges.Majority
import Guardrails.ObeliskV6.Bridges.ManyCells
import Guardrails.ObeliskV6.Bridges.Meridian
import Guardrails.ObeliskV6.Bridges.MirrorExtension
import Guardrails.ObeliskV6.Bridges.MirrorFusion
import Guardrails.ObeliskV6.Bridges.MirrorTwoCategory
import Guardrails.ObeliskV6.Bridges.ModularCover
import Guardrails.ObeliskV6.Bridges.NullEnergy
import Guardrails.ObeliskV6.Bridges.NullVacuum
import Guardrails.ObeliskV6.Bridges.OneFormSandwich
import Guardrails.ObeliskV6.Bridges.PermanentBridge
import Guardrails.ObeliskV6.Bridges.PlanarCode
import Guardrails.ObeliskV6.Bridges.PortTransport
import Guardrails.ObeliskV6.Bridges.QuaternionClass
import Guardrails.ObeliskV6.Bridges.ReadingDivides
import Guardrails.ObeliskV6.Bridges.ReadingShadow
import Guardrails.ObeliskV6.Bridges.RelationalCoordinate
import Guardrails.ObeliskV6.Bridges.SharedPortShadow
import Guardrails.ObeliskV6.Bridges.SignedWords
import Guardrails.ObeliskV6.Bridges.SpinBoundary
import Guardrails.ObeliskV6.Bridges.SpinFactor
import Guardrails.ObeliskV6.Bridges.SpinorTwoForms
import Guardrails.ObeliskV6.Bridges.StarConformal
import Guardrails.ObeliskV6.Bridges.SwapShadow
import Guardrails.ObeliskV6.Bridges.ToricAction
import Guardrails.ObeliskV6.Bridges.ToricDatum
import Guardrails.ObeliskV6.Bridges.TwistDefects
import Guardrails.ObeliskV6.Bridges.TwistIsing
import Guardrails.ObeliskV6.Bridges.TwoCategory
import Guardrails.ObeliskV6.Bridges.TwoCategoryDatum
import Guardrails.ObeliskV6.Bridges.UnitaryShadow
import Guardrails.ObeliskV6.Bridges.WindingCondensate
import Guardrails.ObeliskV6.Bridges.WindingReversal
import Guardrails.ObeliskV6.Cited.CausalFermion
import Guardrails.ObeliskV6.Cited.ENO
import Guardrails.ObeliskV6.Cited.EnergySign
import Guardrails.ObeliskV6.Cited.FusionExtensions
import Guardrails.ObeliskV6.Cited.FusionTwo
import Guardrails.ObeliskV6.Cited.HigherDefects
import Guardrails.ObeliskV6.Cited.LocalTomography
import Guardrails.ObeliskV6.Cited.OkadaTachikawa
import Guardrails.ObeliskV6.Cited.OneFormDefects
import Guardrails.ObeliskV6.Cited.PointedBraided
import Guardrails.ObeliskV6.Cited.PremetricLightCone
import Guardrails.ObeliskV6.Cited.TwistDefects
import Guardrails.ObeliskV6.Cited.ZSMV
import Guardrails.ObeliskV6.Cocycles.BraidedZ2
import Guardrails.ObeliskV6.Cocycles.Cyclic
import Guardrails.ObeliskV6.Cocycles.Hexagon
import Guardrails.ObeliskV6.Cocycles.Ladder
import Guardrails.ObeliskV6.Cocycles.Loop
import Guardrails.ObeliskV6.Cocycles.OrderThree
import Guardrails.ObeliskV6.Cocycles.SpinRing
import Guardrails.ObeliskV6.Cocycles.SymmetricZ2
import Guardrails.ObeliskV6.Cocycles.Z2xZ2
import Guardrails.ObeliskV6.Cocycles.Z3
import Guardrails.ObeliskV6.Forms.Bilinear
import Guardrails.ObeliskV6.Forms.BinaryForm
import Guardrails.ObeliskV6.Forms.BoundaryResponse
import Guardrails.ObeliskV6.Forms.CodePair
import Guardrails.ObeliskV6.Forms.ComplexChange
import Guardrails.ObeliskV6.Forms.Diagonal
import Guardrails.ObeliskV6.Forms.Enum
import Guardrails.ObeliskV6.Forms.Gauss
import Guardrails.ObeliskV6.Forms.HarmonicQuadruple
import Guardrails.ObeliskV6.Forms.HarmonicResponse
import Guardrails.ObeliskV6.Forms.Hermitian
import Guardrails.ObeliskV6.Forms.Hyperbolic
import Guardrails.ObeliskV6.Forms.Mu4
import Guardrails.ObeliskV6.Forms.NoRationalPort
import Guardrails.ObeliskV6.Forms.Orthogonal
import Guardrails.ObeliskV6.Forms.PortCrossRatio
import Guardrails.ObeliskV6.Forms.PrimeSquare
import Guardrails.ObeliskV6.Forms.RamondSign
import Guardrails.ObeliskV6.Forms.ResponseSufficiency
import Guardrails.ObeliskV6.Forms.SharedPort
import Guardrails.ObeliskV6.Forms.SignedCycle
import Guardrails.ObeliskV6.Forms.SpinOrbit475
import Guardrails.ObeliskV6.Forms.Traceless
import Guardrails.ObeliskV6.Forms.TracelessThree
import Guardrails.ObeliskV6.Forms.VonStaudt
import Guardrails.ObeliskV6.Fusion.Convolution
import Guardrails.ObeliskV6.Fusion.Dimensions
import Guardrails.ObeliskV6.Fusion.Ising
import Guardrails.ObeliskV6.Fusion.KramersWannier
import Guardrails.ObeliskV6.Fusion.Rings
import Guardrails.ObeliskV6.Fusion.TermCount
import Guardrails.ObeliskV6.Sums
import Guardrails.ObeliskV6.Tables
import Guardrails.Smoke.Wick

/-!
# Guardrails — the one list of results the root stands behind

`lake build` fails if anything registered here changes. Each entry is checked by `#guard_msgs`,
which compares Lean's exact output:

* `#print` of a definition: the definition itself. A theorem about `h` means nothing if `h` moves.
* `#print axioms` of a theorem: its axiom footprint. A new axiom or a `sorry` changes it.
* `#check` of a theorem: its statement, with binder and cast types shown.

Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`, and nothing else.

One guard file for each module, at the mirror path inside the module's own package. The core
package (`core/`, no Mathlib) holds the guard files of its modules: the guard file of
`ObeliskV6.Fusion.Ising` is `core/Guardrails/ObeliskV6/Fusion/Ising.lean`, and `lake build` in
`core/` checks it with no Mathlib present. The guard file of a module of the root package is here:
`Guardrails/ObeliskV6/Analysis/Bethe.lean` for `ObeliskV6.Analysis.Bethe`. The guard module of
`X` is `Guardrails.X` in both packages. A guard file imports its module and nothing else, so Lean
prints a core-only module with core notation, the same with or without Mathlib in the build.
A new module adds a new guard file and one import line here; it edits no other guard file.

The import lines of this file are generated (`python3 -m tools.obelisk guardgen <Module>`, which
`python3 -m tools.obelisk land <Module>` runs): one for each guard file, sorted.

Rules (`scripts/layers.py` checks them):
* no module of `Obelisk` or `ObeliskV6` imports a guard module;
* every module has exactly one guard file, at its mirror path, and that file imports it;
* there is no guard file without a module;
* this file imports every guard file and nothing else;
* every public theorem and definition of a module has its entries in the module's guard file.

`Guardrails/Smoke/` guards the dependency smoke test (`test/Smoke/`), which is not a result.
The guard entries of the archive are in its own package: `archive/ArchiveGuardrails/`.

To add a result: `python3 -m tools.obelisk land <Module>` writes its entries, with the output
Lean prints. Do not put `#print axioms` lists in the modules themselves.
-/
