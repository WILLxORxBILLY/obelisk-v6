-- tracker #222 (2026-11-14). The default build: `lake build` compiles this file.
-- Group core (10 modules). A module is listed here because an approved claim of the claim map, or one of
-- the six proved results of the approved text (theory/CURRENT-POSITION.md, W-103), cites a result stated
-- in it: Core, StateLaw, Geometry, Residual, Model and Coverage carry approved claims (the State Law, the
-- reference geometry, normalization, the worked model, cut windows); ConeMirror, FoldCondition,
-- ConeStateSpace and ArrowRate are the own modules of records C-083, C-085, C-082 and C-084, which proved
-- results 4 to 6 cite. Listing means compiled and axiom-checked. It adopts nothing and makes nothing a law
-- of the theory.
-- What it does not mean:
-- - These are not all that the approved text's results use. Results 4 to 6 use declarations of eight
-- candidate modules (CastGeometry, ConeFolds, ConeSwitch, DriftDiffusion, LandingKernel, RectangleSplit,
-- RightAngleLaw, TheWall). Results 1 to 3 are in ObeliskInstrument.lean, and its modules use eleven
-- candidate modules besides (AnyMedium, ArrivalProfile, ConeLitState, ConeSwitch, ConeWithStores,
-- DriftDiffusion, InteriorStore, RecordSharpenings, StoresRoundTheAxis, SurfaceBook, SurfaceLoop). The
-- approved text's "hidden information" is record C-081's (HiddenInformation, a candidate).
-- - Some of what is listed is history as mathematics. In Geometry: `cylinder`, `volume_cylinder`,
-- `volume_room` (no cylinder, W-092); `Placement`, by content and expression, and
-- `Placement.OlderEncodingFixedRay` (content and expression are no longer units, W-018, and there is no
-- content, W-105; the fixed ray was withdrawn, W-017, W-024, W-025, W-090). In Residual:
-- `residualVolume_le_room`, `cylinderNorm`, `cylinderNorm_props`, `change_within_room` (the cylinder of
-- W-088, replaced by W-092).
-- - ConeMirror, FoldCondition, ConeStateSpace and ArrowRate are candidate encodings that adopt nothing, by
-- their own headers, and stay so; the approved text reports their results under the encodings stated with
-- them, which are agents' (W-103).
-- Lean compiles what these modules import: `lake build` compiles 76 of the 107 modules (10 core, 4
-- instrument, 36 candidate, 26 history, Interior among them). Compiling an import does not list it.
-- check_proofs.py requires Interior to stay in that import closure, because the preserved report
-- check/InteriorAxioms.lean imports Obelisk as a whole and prints Interior's declarations.
-- What a module header says about "the build root" is of its date; ROOTS.json governs which root lists a
-- module. The dated notes that stood here until 2026-11-14 are in history/ROOT-NOTES.md. Generated from
-- ROOTS.json by .github/scripts/lean_roots.py.
import Obelisk.ArrowRate
import Obelisk.ConeMirror
import Obelisk.ConeStateSpace
import Obelisk.Core
import Obelisk.Coverage
import Obelisk.FoldCondition
import Obelisk.Geometry
import Obelisk.Model
import Obelisk.Residual
import Obelisk.StateLaw
