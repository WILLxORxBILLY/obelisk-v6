# Changes to frozen names

A frozen name (`core/names/FROZEN.txt`) is one another repository may bind, with the statement
recorded for it in `core/names/statements.txt`. It is never renamed, removed or restated silently.
Every such change is one line in a file of this folder, and the commit that makes the change holds
that line. `python3 -m tools.obelisk names --check` fails on a change that is not recorded here,
and `names --write-closure` refuses to take a new snapshot until it is.

## The file

One file per landing: `<YYYY-MM-DD>-<slug>.jsonl`, one JSON object per line. Files are only added,
never edited, so parallel lanes never conflict. Fields:

| field | meaning |
|---|---|
| `date` | the day of the change |
| `contract_version` | the version this change enters; one more than `core/names/meta.json` before it |
| `change` | `rename`, `statement`, `remove` or `unfreeze` |
| `name` | the frozen name the line is about (for a rename, the old name) |
| `from`, `to` | for a rename: the old and the new fully qualified name |
| `old_sha256`, `new_sha256` | for a statement change: the `sha256:` of the old and the new statement in `statements.txt` (`--check` and `--write-closure` print the new one) |
| `why` | one sentence: what changed and why |

## A rename

1. Rename the declaration, and in the same module keep the old name as an alias for one contract
   version:
   `@[deprecated NewName (since := "YYYY-MM-DD")] alias OldName := NewName`.
   Core Lean has no `alias` command, so in `core/` write the old name as a deprecated declaration
   standing for the new one, which the check accepts the same way:
   `@[deprecated NewName (since := "YYYY-MM-DD")] theorem OldName : <same statement> := NewName`.
2. In `FROZEN.txt`, replace the old name by the new one.
3. Add the line, e.g.
   `{"date": "2027-01-05", "contract_version": 2, "change": "rename", "name": "Obelisk.Old", "from": "Obelisk.Old", "to": "Obelisk.New", "why": "..."}`.
4. Run `python3 -m tools.obelisk names --write-closure`. It records the new name, drops the old
   one from the snapshot and raises `contract_version` in `meta.json` to the line's version.
   `names --check` then requires the alias for as long as that version is current.

## A changed statement

1. Change the declaration and its guard entry (`tools.obelisk guardgen` or `land`).
2. Add a `statement` line with `name`, `old_sha256`, `new_sha256` and `why`.
3. Run `names --write-closure`; it takes the new snapshot only for the statement whose
   `new_sha256` is recorded, and adds to the closure any new constant the statement mentions.

## Removing a name, or unfreezing it

The declaration stays as an alias, or the name stays in Lean and leaves `FROZEN.txt`; either way a
`remove` or `unfreeze` line comes first, then `names --write-closure`. A name another frozen
statement mentions cannot leave: the closure puts it back.

## Adding a name

No line is needed. Add it to the hand-written part of `FROZEN.txt` and run
`names --write-closure`; the constants its statement mentions are frozen with it.
