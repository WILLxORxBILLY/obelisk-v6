-- tracker #222 (2026-11-14). Root of the history. reproduce.sh builds its modules (`lake build Obelisk.<M>
-- ...`) and then checks this file with `lake env lean ObeliskHistory.lean`; the preserved lakefile.toml
-- declares only the library Obelisk, so this root is not a Lake target.
-- Listed here: 34 modules that carry a picture a ruling has ended, wholly or in part. The rulings: the
-- angle test from A and the interior built on it (W-091, TC-036); cells that move or turn (W-090, TC-035;
-- W-093); the cylinder as a rule (W-092, TC-037); drawn regions, the tent and the envelope measure (W-085
-- to W-087, TC-032); and the candidate cone-dynamics law, moved out on Will's pasted answer of 2026-11-13
-- (ledger dec-20261113-answers-to-the-list-pasted; records/runs/20261111-seal/CONEDYNAMICS-REVIEW.md).
-- In part (a record names declarations that rest on none of the rulings the module is filed under;
-- ROOTS.json "stands" says which): Aperture, Arrangement, Boundary, CellRules, Cells, CircleSegment,
-- ConeDynamics, Consequences, ContentLink, DiminishingReturns, FactSaturation, InsideToOutside, Interior,
-- Lipschitz, MoveKinds, RelDeparture, VersionReadings2, WedgeLorentz, WeekFacts. Wholly: Attraction,
-- CellAdmissibility, CylinderModel, Expressionspace, FiniteSandwich, GatedSlide, Heredity,
-- InsideInfluence, LevelMotionFacts, NeverRaisesInstances, ReachInSweep, RelDepartureRecovery, SlideLaw,
-- VersionCandidates, Wedges.
-- Listing means compiled and axiom-checked; it retires no theorem and deletes nothing. Modules of the
-- other groups that import one of these reuse its mathematics, not its picture. Not imported by the
-- default root Obelisk.lean. What a module header says about "the build root" is of its date; ROOTS.json
-- governs which root lists a module.
import Obelisk.Aperture
import Obelisk.Arrangement
import Obelisk.Attraction
import Obelisk.Boundary
import Obelisk.CellAdmissibility
import Obelisk.CellRules
import Obelisk.Cells
import Obelisk.CircleSegment
import Obelisk.ConeDynamics
import Obelisk.Consequences
import Obelisk.ContentLink
import Obelisk.CylinderModel
import Obelisk.DiminishingReturns
import Obelisk.Expressionspace
import Obelisk.FactSaturation
import Obelisk.FiniteSandwich
import Obelisk.GatedSlide
import Obelisk.Heredity
import Obelisk.InsideInfluence
import Obelisk.InsideToOutside
import Obelisk.Interior
import Obelisk.LevelMotionFacts
import Obelisk.Lipschitz
import Obelisk.MoveKinds
import Obelisk.NeverRaisesInstances
import Obelisk.ReachInSweep
import Obelisk.RelDeparture
import Obelisk.RelDepartureRecovery
import Obelisk.SlideLaw
import Obelisk.VersionCandidates
import Obelisk.VersionReadings2
import Obelisk.WedgeLorentz
import Obelisk.Wedges
import Obelisk.WeekFacts
