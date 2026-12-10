import ObeliskV6.Cited.DijkgraafWitten

/-! # Guard entries for `ObeliskV6.Cited.DijkgraafWitten`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.DijkgraafWitten — `core/ObeliskV6/Cited/DijkgraafWitten.lean` -/

/--
info: def ObeliskV6.Cited.DijkgraafWitten.TrivialOn : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Fin n → Fin n → Rat) → (Fin n → Bool) → Prop :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (α : Fin n → Fin n → Fin n → Rat) (H : Fin n → Bool) =>
  ∃ (ψ : Fin n → Fin n → Rat),
    ∀ (g h k : Fin n),
      H g = true →
        H h = true → H k = true → ∃ (m : Int), α g h k - (ψ h k - ψ (mul g h) k + ψ g (mul h k) - ψ g h) = (↑m : Rat)
-/
#guard_msgs in
#print ObeliskV6.Cited.DijkgraafWitten.TrivialOn

/--
info: def ObeliskV6.Cited.DijkgraafWitten.IsSubgroup : {n : Nat} → 0 < n → (Fin n → Fin n → Fin n) → (Fin n → Bool) → Prop :=
fun {n : Nat} (hn : 0 < n) (mul : Fin n → Fin n → Fin n) (H : Fin n → Bool) =>
  H ⟨0, hn⟩ = true ∧ ∀ (a b : Fin n), H a = true → H b = true → H (mul a b) = true
-/
#guard_msgs in
#print ObeliskV6.Cited.DijkgraafWitten.IsSubgroup

/--
info: def ObeliskV6.Cited.DijkgraafWitten.ModuleCategories : {n : Nat} →
  0 < n → (Fin n → Fin n → Fin n) → (Fin n → Fin n → Fin n → Rat) → ((Fin n → Bool) → Prop) → Prop :=
fun {n : Nat} (hn : 0 < n) (mul : Fin n → Fin n → Fin n) (α : Fin n → Fin n → Fin n → Rat)
    (hasModule : (Fin n → Bool) → Prop) =>
  ∀ (H : Fin n → Bool),
    ObeliskV6.Cited.DijkgraafWitten.IsSubgroup hn mul H →
      (hasModule H ↔ ObeliskV6.Cited.DijkgraafWitten.TrivialOn mul α H)
-/
#guard_msgs in
#print ObeliskV6.Cited.DijkgraafWitten.ModuleCategories

/--
info: def ObeliskV6.Cited.DijkgraafWitten.cgrBeta : {n : Nat} →
  (Fin n → Fin n → Fin n) → (Fin n → Fin n) → (Fin n → Fin n → Fin n → Rat) → Fin n → Fin n → Fin n → Rat :=
fun {n : Nat} (mul : Fin n → Fin n → Fin n) (inv : Fin n → Fin n) (α : Fin n → Fin n → Fin n → Rat) (a h g : Fin n) =>
  α a h g - α h (mul (inv h) (mul a h)) g + α h g (mul (inv (mul h g)) (mul a (mul h g)))
-/
#guard_msgs in
#print ObeliskV6.Cited.DijkgraafWitten.cgrBeta
