# Salvaged v1 Zero-`sorry` Lean Proofs (`claude/polarity-axes-488038`)

These four modules were extracted verbatim from `obelisk` v1 branch `claude/polarity-axes-488038` (`theory/proofs/lean/Obelisk/`):

- `FourChannels.lean` — four-channel boundary algebra
- `GapSelection.lean` — signed gap selection & Order-3 threshold
- `MirrorMeasure.lean` — mirror-invariant measure identity
- `Polarity.lean` — primitive angular polarity loop

**Build note:** These four files still import the v1 modules `Obelisk.ConeMirror`, `Geometry`, `Polarity`, `GapSelection`, `Collapse`, `MirrorMeasure`, `Residual`, and `StateLaw`, which are not in this repository, so they are not on the build. Zero `sorry` appears in any of them. The statements that do not need that stack are restated in `ObeliskMathlib/ConeMirror.lean`, `MirrorMeasure.lean`, `Polarity.lean`, `GapSelection.lean`, and `FourChannels.lean`. Which original results that restatement covers, and which it leaves unported, is `theory/lenses/symmetry-correspondence.md`. Renaming the namespace does not supply the missing geometry.
