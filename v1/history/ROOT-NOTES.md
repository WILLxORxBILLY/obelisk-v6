# Notes formerly at the top of Obelisk.lean (history)

tracker #222. Moved here word for word on 2026-11-14 (agent-written; alpha-trion for the head session
`b7231f99`), when `Obelisk.lean` was cut down to the modules the approved text rests on and the other
modules were listed in `ObeliskInstrument.lean`, `ObeliskCandidates.lean` and `ObeliskHistory.lean`
(`ROOTS.json`; `records/runs/20261114-lean-roots/`). They are the dated notes of 2026-10-29 to 2026-11-13,
lines 1 to 26 of `Obelisk.lean` at `main` `5b0c7141`, and describe the root as it was then. The
lines are reproduced exactly, with their `--` comment markers.

```text
-- tracker #107 (TC-030; Will, W-071, 2026-10-29): the one build root. It imports every module, so
-- `lake build` checks them all. The original root (the first seven imports only) is kept at
-- history/2026-10-29-canonicle-originals/Obelisk.lean.
-- Note, 2026-11-11 (agent-written; ratchet, tracker #132): "It imports every module" above is no longer
-- true. Since 2026-11-10 new modules stay outside this root by policy (ADDED candidate encodings
-- that adopt nothing); 25 modules under Obelisk/ are not imported here. They are listed in
-- OUT_OF_ROOT_MODULES in .github/scripts/check_proofs.py, and reproduce.sh builds each one with
-- `lake build Obelisk.<M>` and runs its check/<M>Axioms.lean. `lake build` alone checks only the
-- modules imported below.
-- Note, 2026-11-13 (agent-written; alpha-trion for the head session b7231f99, tracker #211,
-- workstream P4): the trunk (Obelisk/Trunk.lean, C-080) is imported here, and with it every
-- module it uses: the 26 modules listed below it that were outside the root (taken off
-- OUT_OF_ROOT_MODULES in .github/scripts/check_proofs.py) and ReplyConservation (C-079), new.
-- 28 imports added; 51 modules under Obelisk/ stay outside the root. Being imported here means a
-- module is compiled by `lake build`; it adopts nothing. The move is the head's reading, not Will's recorded word:
-- his condoned plan (another assistant's text, ledger dec-20261113-trunk-choices-gemini-text-condoned)
-- asked for one core module in the core build, but the session's objections listed only four theory
-- choices as his word, the list he accepted (dec-20261113-accept-objections); it is put to him with
-- the merge question (tracker #211); it is not a theory choice. (Corrected 2026-11-13 by P5 after review R1, finding 259.)
-- Note, 2026-11-13 (agent-written; alpha-trion for the head session b7231f99, tracker #212, #140):
-- ConeDynamics (the candidate cone-dynamics law, in this root since ce12dcf) is no longer imported
-- here. Will's pasted answer of 2026-11-13 (ledger dec-20261113-answers-to-the-list-pasted) accepts
-- the head's pick on its item 8, "move it out and mark it": the module rests on ideas he has ruled
-- out (records/runs/20261111-seal/CONEDYNAMICS-REVIEW.md: 17 of its 70 theorems and lemmas, 15 on
-- moving cells against W-090). Nothing in this root imports it. It is on OUT_OF_ROOT_MODULES in
-- .github/scripts/check_proofs.py and reproduce.sh still builds it and runs its axiom report.
```
