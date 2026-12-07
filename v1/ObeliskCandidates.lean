-- tracker #222 (2026-11-14). Root of the candidate encodings. reproduce.sh builds its modules (`lake build
-- Obelisk.<M> ...`) and then checks this file with `lake env lean ObeliskCandidates.lean`; the preserved
-- lakefile.toml declares only the library Obelisk, so this root is not a Lake target.
-- Listed here: 57 modules, each an encoding of a candidate record (theory/conjectures/C-*.md) or an added
-- candidate encoding, and the seven modules the record does not settle (ROOTS.json "not_settled"). Listing
-- means compiled and axiom-checked. It adopts nothing, approves nothing and makes nothing a law of the
-- theory; a candidate record's status "proved" means only that its statements are Lean theorems under its
-- stated assumptions. Not imported by the default root Obelisk.lean. What a module header says about "the
-- build root" is of its date; ROOTS.json governs which root lists a module.
import Obelisk.AnyMedium
import Obelisk.ArrivalProfile
import Obelisk.ArrivalShare
import Obelisk.BalancedOrDriven
import Obelisk.CandidateLawFacts
import Obelisk.CastGeometry
import Obelisk.CheckBalancedLoops
import Obelisk.CheckLoopSwitch
import Obelisk.CheckRoundTrip
import Obelisk.CheckStoreMemoryMedium
import Obelisk.CheckWavesInsideCone
import Obelisk.ConeField
import Obelisk.ConeFlow
import Obelisk.ConeFolds
import Obelisk.ConeLitState
import Obelisk.ConeSwitch
import Obelisk.ConeWithStores
import Obelisk.DepartureMeasures
import Obelisk.DriftDiffusion
import Obelisk.DriftDiffusionConvergence
import Obelisk.FieldReadings
import Obelisk.FieldWave
import Obelisk.FixedCells
import Obelisk.FoldBridge
import Obelisk.FoldClosure
import Obelisk.HiddenInformation
import Obelisk.InteriorDynamics
import Obelisk.InteriorStore
import Obelisk.KeepsTime
import Obelisk.LandingKernel
import Obelisk.LatticeDynamics
import Obelisk.LitPatchRests
import Obelisk.MarginFacts
import Obelisk.MediumWalk
import Obelisk.MemoryDivide
import Obelisk.OutAndBack
import Obelisk.OutsideComplexity
import Obelisk.PersuasionCoupling
import Obelisk.PixelNodes
import Obelisk.PlaceLattice
import Obelisk.ProductReply
import Obelisk.RecordSharpenings
import Obelisk.RectangleSplit
import Obelisk.RightAngleLaw
import Obelisk.ShadowKernel
import Obelisk.ShapeNearSwitch
import Obelisk.SignalNoise
import Obelisk.StaleFactspace
import Obelisk.StokesCone
import Obelisk.StoreRestRise
import Obelisk.StoresRoundTheAxis
import Obelisk.SurfaceBook
import Obelisk.SurfaceLoop
import Obelisk.TheWall
import Obelisk.TwoPartState
import Obelisk.WaveOnLattice
import Obelisk.WaveToFlow
