# The original Lean modules, kept as received (2026-10-29)

tracker #107 · change record TC-030 · Will's word W-071 (2026-10-29: he clicked the button "Update
them", whose message, drafted by the head, read "Update the oldest proofs to say what I have said
since, and keep a dated copy of the originals.")

These are the seven original modules and the original build root exactly as they stood before
TC-030 changed them, byte for byte. They are history: they are **not built** (the Lake library
`Obelisk` builds `Obelisk.lean` in the folder above and what it imports, and nothing imports these
files), they are not project Lean files for `.github/scripts/check_proofs.py`, and they are not
the current encoding. The live, current files are `theory/proofs/lean/Obelisk.lean` and
`theory/proofs/lean/Obelisk/*.lean`.

**Where they come from.** Repository commit `02536b9` ("Obelisk: initial import from canonicle
oversight/obelisk (dfc34fa6)"), unchanged in every later commit up to `37b2778`. Upstream:
`canonicledaddy/canonicle` revision `00505c3d3eaceb86e4525227fe8a02deb3d82b35`, directory
`oversight/research/obelisk/formalization/lean/`, as listed in
`theory/proofs/upstream/SOURCE-MANIFEST.json` (keys `lean/Obelisk.lean` and `lean/Obelisk/*.lean`).
The byte-identical historical duplicate `theory/formalization/lean/` holds the same bytes, pinned in
`theory/current-source/PRESERVATION.json`.

**Checksums.** Each sha256 below equals the manifest's pin for that file; `check_proofs.py` checks
the manifest's pins against these copies for the files TC-030 updated, and against both the live
file and this copy for `Coverage.lean`.

| File | sha256 | bytes | live file |
|---|---|---|---|
| `Obelisk.lean` | `00107db229100dfe077d88607a5863e3652f50bab630992812f08d589c682c9a` | 161 | updated by TC-030 |
| `Obelisk/Core.lean` | `30ba2e174774f63557278f474db1a1aa0085e6c3d5060868680affdd8d28bc29` | 4217 | updated by TC-030 |
| `Obelisk/StateLaw.lean` | `14a3fc2c3d4886cf76ee2550e96165c622e9907aa024ec869e26170e386798da` | 16092 | updated by TC-030 |
| `Obelisk/Geometry.lean` | `3ffd8f4b76480edb7e4ea0c233c0118d4c3a35f70dc564825fa42d47871f7c71` | 11067 | updated by TC-030 |
| `Obelisk/Residual.lean` | `415dff12857b8dce794ad8a7af6c2e3cea1115763b825e5aa98640a552930616` | 4000 | updated by TC-030 |
| `Obelisk/Model.lean` | `5fd8a22b142dd1fd40d96960c2be115277e99efa7b41b43c1307fba17108785b` | 4231 | updated by TC-030 |
| `Obelisk/Coverage.lean` | `efd7e3d92393c755f94dbdc64df2c09afb7e2f1ad3124da38c6090c85514413e` | 1447 | unchanged (the live file is still these bytes) |
| `Obelisk/Interior.lean` | `3d351505e0fc471200cf3f62c9062e12aaaa50601992de35deba968d426bea94` | 97059 | updated by TC-030 |

**Check it.** From the repository root:

```sh
shasum -a 256 theory/proofs/lean/history/2026-10-29-canonicle-originals/Obelisk.lean \
  theory/proofs/lean/history/2026-10-29-canonicle-originals/Obelisk/*.lean
python3 .github/scripts/check_proofs.py
```

What changed in the live files, theorem by theorem, is in
`records/runs/20261029-lean-cell-era/THEOREMS.md`; why, in `theory/changes/TC-030-oldest-proofs-into-the-cell-era.md`.
