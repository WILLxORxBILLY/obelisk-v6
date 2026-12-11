import ObeliskV6.Cited.QuaternionEmbedding

/-! # Guard entries for `ObeliskV6.Cited.QuaternionEmbedding`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.QuaternionEmbedding — `core/ObeliskV6/Cited/QuaternionEmbedding.lean` -/

/--
info: def ObeliskV6.Cited.QuaternionEmbedding.residueSign : Nat × Nat × Nat × Nat → Int :=
fun (s : Nat × Nat × Nat × Nat) =>
  if (s.snd.fst * s.snd.snd.snd + s.fst * s.snd.snd.snd + s.snd.snd.fst * s.snd.fst) % 2 = 0 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Cited.QuaternionEmbedding.residueSign

/--
info: def ObeliskV6.Cited.QuaternionEmbedding.classSign : List (Nat × Nat × Nat × Nat) → Int :=
fun (c : List (Nat × Nat × Nat × Nat)) =>
  List.foldl (fun (x1 x2 : Int) => x1 * x2) 1 (List.map ObeliskV6.Cited.QuaternionEmbedding.residueSign c)
-/
#guard_msgs in
#print ObeliskV6.Cited.QuaternionEmbedding.classSign

/--
info: def ObeliskV6.Cited.QuaternionEmbedding.FaddeevSymbols : (List (Nat × Nat × Nat × Nat) → Prop) → Prop :=
fun (isZero : List (Nat × Nat × Nat × Nat) → Prop) =>
  ∀ (c : List (Nat × Nat × Nat × Nat)), ObeliskV6.Cited.QuaternionEmbedding.classSign c = 1 → isZero c
-/
#guard_msgs in
#print ObeliskV6.Cited.QuaternionEmbedding.FaddeevSymbols

/--
info: def ObeliskV6.Cited.QuaternionEmbedding.obstruction : List (Nat × Nat × Nat × Nat) :=
[(1, 0, 0, 1), (1, 0, 1, 0), (0, 1, 0, 1)]
-/
#guard_msgs in
#print ObeliskV6.Cited.QuaternionEmbedding.obstruction

/--
info: def ObeliskV6.Cited.QuaternionEmbedding.WittQ8 : (List (Nat × Nat × Nat × Nat) → Prop) → Prop → Prop :=
fun (isZero : List (Nat × Nat × Nat × Nat) → Prop) (hasQ8 : Prop) =>
  isZero ObeliskV6.Cited.QuaternionEmbedding.obstruction → hasQ8
-/
#guard_msgs in
#print ObeliskV6.Cited.QuaternionEmbedding.WittQ8
