import ObeliskV6.Forms.Enum

/-! # Guard entries for `ObeliskV6.Forms.Enum`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Forms: finite enumeration — `ObeliskV6/Forms/Enum.lean` -/

/--
info: equations:
@[backward_defeq] theorem ObeliskV6.Forms.subs.eq_1 : ∀ {α : Type}, ObeliskV6.Forms.subs [] = [[]]
@[backward_defeq] theorem ObeliskV6.Forms.subs.eq_2 : ∀ {α : Type} (x_1 : α) (xs : List α),
  ObeliskV6.Forms.subs (x_1 :: xs) =
    List.map (fun (x : List α) => x_1 :: x) (ObeliskV6.Forms.subs xs) ++ ObeliskV6.Forms.subs xs
-/
#guard_msgs in
#print equations ObeliskV6.Forms.subs

/--
info: equations:
theorem ObeliskV6.Forms.choose.eq_1 : ∀ {α : Type} (x : List α), ObeliskV6.Forms.choose 0 x = [[]]
@[backward_defeq] theorem ObeliskV6.Forms.choose.eq_2 : ∀ {α : Type} (n : Nat), ObeliskV6.Forms.choose n.succ [] = []
@[backward_defeq] theorem ObeliskV6.Forms.choose.eq_3 : ∀ {α : Type} (k : Nat) (x_2 : α) (xs : List α),
  ObeliskV6.Forms.choose k.succ (x_2 :: xs) =
    List.map (fun (x : List α) => x_2 :: x) (ObeliskV6.Forms.choose k xs) ++ ObeliskV6.Forms.choose (k + 1) xs
-/
#guard_msgs in
#print equations ObeliskV6.Forms.choose

/--
info: def ObeliskV6.Forms.allPairs : Nat → List (Nat × Nat) :=
fun (n : Nat) => List.flatMap (fun (a : Nat) => List.map (fun (b : Nat) => (a, b)) (List.range n)) (List.range n)
-/
#guard_msgs in
#print ObeliskV6.Forms.allPairs

/--
info: def ObeliskV6.Forms.addP : Nat → Nat × Nat → Nat × Nat → Nat × Nat :=
fun (n : Nat) (x y : Nat × Nat) => ((x.fst + y.fst) % n, (x.snd + y.snd) % n)
-/
#guard_msgs in
#print ObeliskV6.Forms.addP

/--
info: def ObeliskV6.Forms.isoQ : Nat → Nat × Nat → Bool :=
fun (n : Nat) (x : Nat × Nat) => x.fst * x.snd % n == 0
-/
#guard_msgs in
#print ObeliskV6.Forms.isoQ

/--
info: def ObeliskV6.Forms.isSub : Nat → List (Nat × Nat) → Bool :=
fun (n : Nat) (L : List (Nat × Nat)) =>
  L.contains (0, 0) && L.all fun (x : Nat × Nat) => L.all fun (y : Nat × Nat) => L.contains (ObeliskV6.Forms.addP n x y)
-/
#guard_msgs in
#print ObeliskV6.Forms.isSub

/--
info: def ObeliskV6.Forms.isSubgroupOfOrder : Nat → List (Nat × Nat) → Bool :=
fun (n : Nat) (L : List (Nat × Nat)) => L.length == n && ObeliskV6.Forms.isSub n L
-/
#guard_msgs in
#print ObeliskV6.Forms.isSubgroupOfOrder
