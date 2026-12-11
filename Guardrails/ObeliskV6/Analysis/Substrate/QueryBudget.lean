import ObeliskV6.Analysis.Substrate.QueryBudget

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.QueryBudget`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.QueryBudget — `ObeliskV6/Analysis/Substrate/QueryBudget.lean` -/

/--
info: inductive ObeliskV6.Analysis.Substrate.QueryBudget.Tree : Type → Type → Type
number of parameters: 2
constructors:
ObeliskV6.Analysis.Substrate.QueryBudget.Tree.leaf : {Q S : Type} →
  S → ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S
ObeliskV6.Analysis.Substrate.QueryBudget.Tree.node : {Q S : Type} →
  Q →
    ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S →
      ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S → ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.QueryBudget.Tree

/--
info: def ObeliskV6.Analysis.Substrate.QueryBudget.Tree.depth : {Q S : Type} →
  ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S → ℕ :=
fun {Q S : Type} (x : ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S) =>
  ObeliskV6.Analysis.Substrate.QueryBudget.Tree.brecOn x ObeliskV6.Analysis.Substrate.QueryBudget.Tree.depth._f
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.QueryBudget.Tree.depth

/--
info: def ObeliskV6.Analysis.Substrate.QueryBudget.Tree.run : {Q S : Type} →
  (Q → S → Bool) → ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S → S → S :=
fun {Q S : Type} (ans : Q → S → Bool) (x : ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S) (x_1 : S) =>
  ObeliskV6.Analysis.Substrate.QueryBudget.Tree.brecOn (motive :=
    fun (x : ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S) => S → S) x
    (ObeliskV6.Analysis.Substrate.QueryBudget.Tree.run._f ans) x_1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.QueryBudget.Tree.run

/--
info: def ObeliskV6.Analysis.Substrate.QueryBudget.Solves : {Q S : Type} →
  (Q → S → Bool) → ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S → Finset S → Prop :=
fun {Q S : Type} (ans : Q → S → Bool) (t : ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S) (C : Finset S) =>
  ∀ s ∈ C, ObeliskV6.Analysis.Substrate.QueryBudget.Tree.run ans t s = s
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.QueryBudget.Solves

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.card_le_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.card_le_two_pow

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.card_le_two_pow {Q S : Type} [DecidableEq S] (ans : Q → S → Bool)
  (t : ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q S) (C : Finset S) :
  ObeliskV6.Analysis.Substrate.QueryBudget.Solves ans t C → C.card ≤ 2 ^ t.depth
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.card_le_two_pow

/--
info: def ObeliskV6.Analysis.Substrate.QueryBudget.equalityAns : {S : Type} → [DecidableEq S] → S → S → Bool :=
fun {S : Type} [DecidableEq S] (q s : S) => decide (q = s)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.QueryBudget.equalityAns

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.equality_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.equality_card_le

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.equality_card_le {S : Type} [DecidableEq S]
  (t : ObeliskV6.Analysis.Substrate.QueryBudget.Tree S S) (C : Finset S) :
  ObeliskV6.Analysis.Substrate.QueryBudget.Solves ObeliskV6.Analysis.Substrate.QueryBudget.equalityAns t C →
    C.card ≤ t.depth + 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.equality_card_le

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.equality_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.equality_lower

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.equality_lower (n : ℕ)
  (t : ObeliskV6.Analysis.Substrate.QueryBudget.Tree (Fin n → Bool) (Fin n → Bool))
  (h :
    ObeliskV6.Analysis.Substrate.QueryBudget.Solves ObeliskV6.Analysis.Substrate.QueryBudget.equalityAns t
      Finset.univ) :
  2 ^ n - 1 ≤ t.depth
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.equality_lower

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.any_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.any_lower

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.any_lower {Q : Type} {n : ℕ} (ans : Q → (Fin n → Bool) → Bool)
  (t : ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q (Fin n → Bool))
  (h : ObeliskV6.Analysis.Substrate.QueryBudget.Solves ans t Finset.univ) : n ≤ t.depth
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.any_lower

/--
info: def ObeliskV6.Analysis.Substrate.QueryBudget.listTree : {S : Type} →
  S → List S → ObeliskV6.Analysis.Substrate.QueryBudget.Tree S S :=
fun {S : Type} (d : S) (x : List S) => List.brecOn x (ObeliskV6.Analysis.Substrate.QueryBudget.listTree._f d)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.QueryBudget.listTree

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.listTree_depth' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.listTree_depth

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.listTree_depth {S : Type} (d : S) (l : List S) :
  (ObeliskV6.Analysis.Substrate.QueryBudget.listTree d l).depth = l.length
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.listTree_depth

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.listTree_solves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.listTree_solves

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.listTree_solves {S : Type} [DecidableEq S] (d : S) (l : List S) :
  ObeliskV6.Analysis.Substrate.QueryBudget.Solves ObeliskV6.Analysis.Substrate.QueryBudget.equalityAns
    (ObeliskV6.Analysis.Substrate.QueryBudget.listTree d l) (insert d l.toFinset)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.listTree_solves

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.equality_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.equality_upper

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.equality_upper (n : ℕ) :
  ∃ (t : ObeliskV6.Analysis.Substrate.QueryBudget.Tree (Fin n → Bool) (Fin n → Bool)),
    ObeliskV6.Analysis.Substrate.QueryBudget.Solves ObeliskV6.Analysis.Substrate.QueryBudget.equalityAns t Finset.univ ∧
      t.depth = 2 ^ n - 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.equality_upper

/--
info: def ObeliskV6.Analysis.Substrate.QueryBudget.coordAns : {n : ℕ} → Fin n → (Fin n → Bool) → Bool :=
fun {n : ℕ} (i : Fin n) (s : Fin n → Bool) => s i
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.QueryBudget.coordAns

/--
info: @[irreducible] def ObeliskV6.Analysis.Substrate.QueryBudget.coordTree : (n : ℕ) →
  ℕ → (Fin n → Bool) → ObeliskV6.Analysis.Substrate.QueryBudget.Tree (Fin n) (Fin n → Bool) :=
fun (n k : ℕ) (a : Fin n → Bool) => ObeliskV6.Analysis.Substrate.QueryBudget.coordTree._unary n ⟨k, a⟩
-/
#guard_msgs in
#print ObeliskV6.Analysis.Substrate.QueryBudget.coordTree

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.coordTree_depth' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.coordTree_depth

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.coordTree_depth (n k : ℕ) (acc : Fin n → Bool) :
  (ObeliskV6.Analysis.Substrate.QueryBudget.coordTree n k acc).depth = n - k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.coordTree_depth

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.coordTree_run' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.coordTree_run

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.coordTree_run (n : ℕ) (s : Fin n → Bool) (k : ℕ) (acc : Fin n → Bool) :
  (∀ (i : Fin n), (↑i : ℕ) < k → acc i = s i) →
    ObeliskV6.Analysis.Substrate.QueryBudget.Tree.run ObeliskV6.Analysis.Substrate.QueryBudget.coordAns
        (ObeliskV6.Analysis.Substrate.QueryBudget.coordTree n k acc) s =
      s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.coordTree_run

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.coord_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.coord_upper

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.coord_upper (n : ℕ) :
  ∃ (t : ObeliskV6.Analysis.Substrate.QueryBudget.Tree (Fin n) (Fin n → Bool)),
    ObeliskV6.Analysis.Substrate.QueryBudget.Solves ObeliskV6.Analysis.Substrate.QueryBudget.coordAns t Finset.univ ∧
      t.depth = n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.coord_upper

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.separation

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.separation (n : ℕ) :
  (∀ (t : ObeliskV6.Analysis.Substrate.QueryBudget.Tree (Fin n → Bool) (Fin n → Bool)),
      ObeliskV6.Analysis.Substrate.QueryBudget.Solves ObeliskV6.Analysis.Substrate.QueryBudget.equalityAns t
          Finset.univ →
        2 ^ n - 1 ≤ t.depth) ∧
    (∃ (t : ObeliskV6.Analysis.Substrate.QueryBudget.Tree (Fin n → Bool) (Fin n → Bool)),
        ObeliskV6.Analysis.Substrate.QueryBudget.Solves ObeliskV6.Analysis.Substrate.QueryBudget.equalityAns t
            Finset.univ ∧
          t.depth = 2 ^ n - 1) ∧
      (∀ (Q : Type) (ans : Q → (Fin n → Bool) → Bool)
          (t : ObeliskV6.Analysis.Substrate.QueryBudget.Tree Q (Fin n → Bool)),
          ObeliskV6.Analysis.Substrate.QueryBudget.Solves ans t Finset.univ → n ≤ t.depth) ∧
        ∃ (t : ObeliskV6.Analysis.Substrate.QueryBudget.Tree (Fin n) (Fin n → Bool)),
          ObeliskV6.Analysis.Substrate.QueryBudget.Solves ObeliskV6.Analysis.Substrate.QueryBudget.coordAns t
              Finset.univ ∧
            t.depth = n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.separation

/--
info: 'ObeliskV6.Analysis.Substrate.QueryBudget.memory_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Substrate.QueryBudget.memory_lower

/--
info: ObeliskV6.Analysis.Substrate.QueryBudget.memory_lower {M : Type} [Fintype M] (n : ℕ) (m : (Fin n → Bool) → M)
  (hsuff :
    ∀ (s s' : Fin n → Bool),
      m s = m s' →
        ∀ (q : Fin n → Bool),
          ObeliskV6.Analysis.Substrate.QueryBudget.equalityAns q s =
            ObeliskV6.Analysis.Substrate.QueryBudget.equalityAns q s') :
  2 ^ n ≤ Fintype.card M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Substrate.QueryBudget.memory_lower
