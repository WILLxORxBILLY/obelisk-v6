import ObeliskV6.Analysis.Memory.HadamardToric

/-! # Guard entries for `ObeliskV6.Analysis.Memory.HadamardToric`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.HadamardToric — `ObeliskV6/Analysis/Memory/HadamardToric.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.HadamardToric.holds_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardToric.holds_structure

/--
info: ObeliskV6.Analysis.Memory.HadamardToric.holds_structure {n : ℕ} (hn : 0 < n) {V : Fin (n + 1) → Fin n → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  (∀ (j : Fin (n + 1)) (k : Fin n), V j k = 1 ∨ V j k = -1) ∧
    (∀ (j m : Fin (n + 1)), j ≠ m → ∑ k : Fin n, V m k * V j k = -1) ∧
      ∀ (i : Fin n) (s : ℝ) (w : Fin (n + 1) → ℝ),
        ∑ j : Fin (n + 1), w j = 1 →
          (∀ (m : Fin n), ∑ j : Fin (n + 1), w j * V j m = if m = i then s else 0) →
            ∀ (j : Fin (n + 1)), w j = (1 + s * V j i) / ((↑n : ℝ) + 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardToric.holds_structure

/--
info: def ObeliskV6.Analysis.Memory.HadamardToric.anyon : Option (Fin 3) → ℕ × ℕ :=
fun (x : Option (Fin 3)) =>
  match x with
  | none => (0, 0)
  | some k => ![(1, 0), (0, 1), (1, 1)] k
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardToric.anyon

/--
info: def ObeliskV6.Analysis.Memory.HadamardToric.pairBit : ℕ × ℕ → ℕ × ℕ → ℕ :=
fun (x y : ℕ × ℕ) => (x.1 * y.2 + x.2 * y.1) % 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardToric.pairBit

/--
info: def ObeliskV6.Analysis.Memory.HadamardToric.braid : ℕ × ℕ → ℕ × ℕ → ℝ :=
fun (x y : ℕ × ℕ) => if ObeliskV6.Analysis.Memory.HadamardToric.pairBit x y = 0 then 1 else -1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardToric.braid

/--
info: 'ObeliskV6.Analysis.Memory.HadamardToric.braid_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardToric.braid_none

/--
info: ObeliskV6.Analysis.Memory.HadamardToric.braid_none (k : Fin 3) :
  ObeliskV6.Analysis.Memory.HadamardToric.braid (ObeliskV6.Analysis.Memory.HadamardToric.anyon none)
      (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some k)) =
    1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardToric.braid_none

/--
info: 'ObeliskV6.Analysis.Memory.HadamardToric.braid_some' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardToric.braid_some

/--
info: ObeliskV6.Analysis.Memory.HadamardToric.braid_some (a k : Fin 3) :
  ObeliskV6.Analysis.Memory.HadamardToric.braid (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some a))
      (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some k)) =
    if k = a then 1 else -1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardToric.braid_some

/--
info: 'ObeliskV6.Analysis.Memory.HadamardToric.anyon_fourStates' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardToric.anyon_fourStates

/--
info: ObeliskV6.Analysis.Memory.HadamardToric.anyon_fourStates :
  ObeliskV6.Analysis.Memory.HadamardToric.anyon none =
      (ObeliskV6.Bridges.FourStates.neitherS.1.toNat, ObeliskV6.Bridges.FourStates.neitherS.2.toNat) ∧
    ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 0) =
        (ObeliskV6.Bridges.FourStates.isS.1.toNat, ObeliskV6.Bridges.FourStates.isS.2.toNat) ∧
      ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 1) =
          (ObeliskV6.Bridges.FourStates.isNotS.1.toNat, ObeliskV6.Bridges.FourStates.isNotS.2.toNat) ∧
        ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 2) =
          (ObeliskV6.Bridges.FourStates.bothS.1.toNat, ObeliskV6.Bridges.FourStates.bothS.2.toNat)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardToric.anyon_fourStates

/--
info: def ObeliskV6.Analysis.Memory.HadamardToric.trivialWith : ℕ × ℕ → List (ℕ × ℕ) :=
fun (y : ℕ × ℕ) =>
  List.filter (fun (x : ℕ × ℕ) => ObeliskV6.Analysis.Memory.HadamardToric.pairBit x y == 0) (ObeliskV6.Forms.allPairs 2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.HadamardToric.trivialWith

/--
info: 'ObeliskV6.Analysis.Memory.HadamardToric.lagrangian_supports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardToric.lagrangian_supports

/--
info: ObeliskV6.Analysis.Memory.HadamardToric.lagrangian_supports :
  ObeliskV6.Analysis.Memory.HadamardToric.trivialWith (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 0)) ∈
      ObeliskV6.Forms.Hyperbolic.lagrangians 2 ∧
    ObeliskV6.Analysis.Memory.HadamardToric.trivialWith (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 1)) ∈
        ObeliskV6.Forms.Hyperbolic.lagrangians 2 ∧
      ObeliskV6.Analysis.Memory.HadamardToric.trivialWith (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some 2)) ∉
        ObeliskV6.Forms.Hyperbolic.lagrangians 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardToric.lagrangian_supports

/--
info: 'ObeliskV6.Analysis.Memory.HadamardToric.one_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardToric.one_plus

/--
info: ObeliskV6.Analysis.Memory.HadamardToric.one_plus (t : Fin 3 → ℝ) (ht : ∀ (k : Fin 3), t k = 1 ∨ t k = -1)
  (hs : ∑ k : Fin 3, t k = -1) : ∃ (p : Fin 3), ∀ (k : Fin 3), t k = if k = p then 1 else -1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardToric.one_plus

/--
info: 'ObeliskV6.Analysis.Memory.HadamardToric.minimal_model_is_toric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.HadamardToric.minimal_model_is_toric

/--
info: ObeliskV6.Analysis.Memory.HadamardToric.minimal_model_is_toric {V : Fin 4 → Fin 3 → ℝ}
  (hV : ObeliskV6.Analysis.Memory.HadamardStates.HoldsFull V) :
  ∃ (ℓ : Fin 4 → Option (Fin 3)),
    Function.Bijective ℓ ∧
      ℓ 0 = none ∧
        (∀ (j : Fin 4) (k : Fin 3),
            V j k * V 0 k =
              ObeliskV6.Analysis.Memory.HadamardToric.braid (ObeliskV6.Analysis.Memory.HadamardToric.anyon (ℓ j))
                (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some k))) ∧
          ∀ (k : Fin 3) (s : ℝ) (w : Fin 4 → ℝ),
            ∑ j : Fin 4, w j = 1 →
              (∀ (m : Fin 3), ∑ j : Fin 4, w j * V j m = if m = k then s else 0) →
                ∀ (j : Fin 4),
                  w j =
                    (1 +
                        s * V 0 k *
                          ObeliskV6.Analysis.Memory.HadamardToric.braid
                            (ObeliskV6.Analysis.Memory.HadamardToric.anyon (ℓ j))
                            (ObeliskV6.Analysis.Memory.HadamardToric.anyon (some k))) /
                      4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.HadamardToric.minimal_model_is_toric
