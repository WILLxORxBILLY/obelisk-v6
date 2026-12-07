-- tracker #222 (2026-11-14). Root of the instrument. reproduce.sh builds its modules (`lake build
-- Obelisk.<M> ...`) and then checks this file with `lake env lean ObeliskInstrument.lean`; the preserved
-- lakefile.toml declares only the library Obelisk, so this root is not a Lake target.
-- Listed here: the 9 modules of the trunk chain, the whole lean list of record C-080
-- (theory/conjectures/C-080-the-trunk.md), other records' own modules on it included; the core group, by
-- contrast, takes only each cited record's own module. In the approved text's words (W-103), "Items 1 to 3
-- are results about one instrument": each place's sending landing wholly where its two arms reach, and a
-- row of stores on the surface that fill and reply. They are not results about two fields meeting at a
-- boundary.
-- Listing means compiled and axiom-checked. It adopts nothing: the reply, the store law, the answer law,
-- the medium and the laws of motion are not Will's choices (C-080). These modules also use eleven
-- candidate modules (AnyMedium, ArrivalProfile, ConeLitState, ConeSwitch, ConeWithStores, DriftDiffusion,
-- InteriorStore, RecordSharpenings, StoresRoundTheAxis, SurfaceBook, SurfaceLoop) and no history module
-- (term-level scan, records/runs/20261114-lean-roots/usage.md). Not imported by the default root
-- Obelisk.lean. What a module header says about "the build root" is of its date; ROOTS.json governs which
-- root lists a module.
import Obelisk.CoupledMemory
import Obelisk.ReplyConservation
import Obelisk.ReplyCount
import Obelisk.RoundTheAxis
import Obelisk.Trunk
import Obelisk.WholeSystem
import Obelisk.WholeSystemExistence
import Obelisk.WholeSystemFlow
import Obelisk.WholeSystemRuns
