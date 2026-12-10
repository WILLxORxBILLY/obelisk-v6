import Obelisk
import ObeliskV6

/-!
# The module the blueprint name check loads

`lake exe checkdecls blueprint/lean_decls` imports the root modules of the root package's
libraries and looks every `\lean{...}` name up in that environment. This module imports the two
root files, `Obelisk` (the whole core package, `core/`) and `ObeliskV6` (every layer), and nothing
else, so every live name is there. It states nothing and is imported by nothing.
`scripts/layers.py` checks its two import lines.
-/
