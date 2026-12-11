import ObeliskV6.Bridges.PairingCapSurgery

/-!
# Components under deletion of a matching cup

The stated choice is deletion of two specified endpoints and splicing the
other matching across the deleted cup. `CapData` records the endpoint
inclusion and its concrete partner equations; it contains no assumptions
about connected components or loop counts. The component and counting
conclusions are proved from those equations and the matching involutions.
-/

namespace ObeliskV6.Bridges.PairingCapLoops

open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingLoopSemantics

variable {m n : Nat}

/-- The endpoint equations for deleting a cup of P and capping Q. -/
structure CapData
    (P Q : PerfectMatching m) (R S : PerfectMatching n) where
  u : Fin m
  v : Fin m
  distinct : u ≠ v
  cup : P.mate u = v
  embed : Fin n → Fin m
  injective : Function.Injective embed
  avoids_u : ∀ i, embed i ≠ u
  avoids_v : ∀ i, embed i ≠ v
  covers : ∀ x, x = u ∨ x = v ∨ ∃ i, embed i = x
  p_map : ∀ i, embed (R.mate i) = P.mate (embed i)
  q_map : ∀ i, embed (S.mate i) =
    if Q.mate (embed i) = u then Q.mate v
    else if Q.mate (embed i) = v then Q.mate u
    else Q.mate (embed i)

namespace CapData

variable {P Q : PerfectMatching m} {R S : PerfectMatching n}
variable (C : CapData P Q R S)

theorem p_v : P.mate C.v = C.u := by
  have h := P.involutive C.u
  rw [C.cup] at h
  exact h

theorem q_v (hshared : Q.mate C.u = C.v) : Q.mate C.v = C.u := by
  have h := Q.involutive C.u
  rw [hshared] at h
  exact h

/-- Every edge of the capped diagram lifts to a path of at most three edges. -/
theorem lift_connected {i j : Fin n} (h : Connected R S i j) :
    Connected P Q (C.embed i) (C.embed j) := by
  induction h with
  | refl => exact Connected.refl
  | @pStep j h ih =>
    have hnext := Connected.pStep ih
    simpa only [← C.p_map] using hnext
  | @qStep j h ih =>
    rw [C.q_map]
    by_cases hu : Q.mate (C.embed j) = C.u
    · rw [ite_eq_left hu]
      have huPath : Connected P Q (C.embed i) C.u :=
        hu ▸ Connected.qStep ih
      have hvPath : Connected P Q (C.embed i) C.v := by
        simpa only [C.cup] using Connected.pStep huPath
      exact Connected.qStep hvPath
    · rw [ite_eq_right hu]
      by_cases hv : Q.mate (C.embed j) = C.v
      · rw [ite_eq_left hv]
        have hvPath : Connected P Q (C.embed i) C.v :=
          hv ▸ Connected.qStep ih
        have huPath : Connected P Q (C.embed i) C.u := by
          simpa only [C.p_v] using Connected.pStep hvPath
        exact Connected.qStep huPath
      · rw [ite_eq_right hv]
        exact Connected.qStep ih

theorem shared_q_map (hshared : Q.mate C.u = C.v) (i : Fin n) :
    C.embed (S.mate i) = Q.mate (C.embed i) := by
  have hu : Q.mate (C.embed i) ≠ C.u := by
    intro h
    have hi := congrArg Q.mate h
    simp only [Q.involutive, hshared] at hi
    exact C.avoids_v i hi
  have hv : Q.mate (C.embed i) ≠ C.v := by
    intro h
    have hi := congrArg Q.mate h
    simp only [Q.involutive, C.q_v hshared] at hi
    exact C.avoids_u i hi
  simpa only [ite_eq_right hu, ite_eq_right hv] using C.q_map i

theorem shared_reflect_connected
    (hshared : Q.mate C.u = C.v) {i j : Fin n}
    (h : Connected P Q (C.embed i) (C.embed j)) :
    Connected R S i j := by
  have liftBack : ∀ x, Connected P Q (C.embed i) x →
      ∃ k, C.embed k = x ∧ Connected R S i k := by
    intro x hx
    induction hx with
    | refl => exact ⟨i, rfl, Connected.refl⟩
    | @pStep x hx ih =>
      obtain ⟨k, hk, hik⟩ := ih
      refine ⟨R.mate k, ?_, Connected.pStep hik⟩
      rw [C.p_map, hk]
    | @qStep x hx ih =>
      obtain ⟨k, hk, hik⟩ := ih
      refine ⟨S.mate k, ?_, Connected.qStep hik⟩
      rw [C.shared_q_map hshared, hk]
  obtain ⟨k, hkj, hik⟩ := liftBack (C.embed j) h
  have heq : k = j := C.injective hkj
  exact heq ▸ hik

/-- A shared cup is an isolated component with precisely these two vertices. -/
theorem shared_component
    (hshared : Q.mate C.u = C.v) {x : Fin m}
    (h : Connected P Q C.u x) : x = C.u ∨ x = C.v := by
  induction h with
  | refl => exact Or.inl rfl
  | pStep h ih =>
    rcases ih with rfl | rfl
    · exact Or.inr C.cup
    · exact Or.inl C.p_v
  | qStep h ih =>
    rcases ih with rfl | rfl
    · exact Or.inr hshared
    · exact Or.inl (C.q_v hshared)

theorem survivor_index (x : Fin m) (hu : x ≠ C.u) (hv : x ≠ C.v) :
    ∃ i, C.embed i = x := by
  rcases C.covers x with h | h | h
  · exact False.elim (hu h)
  · exact False.elim (hv h)
  · exact h

theorem left_index_exists (hopen : Q.mate C.u ≠ C.v) :
    ∃ i, C.embed i = Q.mate C.u :=
  C.survivor_index _ (Q.noFixed C.u) hopen

theorem right_index_exists (hopen : Q.mate C.u ≠ C.v) :
    ∃ i, C.embed i = Q.mate C.v := by
  apply C.survivor_index _ _ (Q.noFixed C.v)
  intro h
  have h' := congrArg Q.mate h
  simp only [Q.involutive] at h'
  exact hopen h'.symm

noncomputable def leftAnchor (hopen : Q.mate C.u ≠ C.v) : Fin n :=
  Classical.choose (C.left_index_exists hopen)

noncomputable def rightAnchor (hopen : Q.mate C.u ≠ C.v) : Fin n :=
  Classical.choose (C.right_index_exists hopen)

theorem embed_leftAnchor (hopen : Q.mate C.u ≠ C.v) :
    C.embed (C.leftAnchor hopen) = Q.mate C.u :=
  Classical.choose_spec (C.left_index_exists hopen)

theorem embed_rightAnchor (hopen : Q.mate C.u ≠ C.v) :
    C.embed (C.rightAnchor hopen) = Q.mate C.v :=
  Classical.choose_spec (C.right_index_exists hopen)

/-- Collapse the two deleted vertices onto their surviving Q partners. -/
noncomputable def retract (hopen : Q.mate C.u ≠ C.v) (x : Fin m) : Fin n :=
  if hu : x = C.u then C.leftAnchor hopen
  else if hv : x = C.v then C.rightAnchor hopen
  else Classical.choose (C.survivor_index x hu hv)

@[simp] theorem retract_u (hopen : Q.mate C.u ≠ C.v) :
    C.retract hopen C.u = C.leftAnchor hopen := by
  simp [retract]

@[simp] theorem retract_v (hopen : Q.mate C.u ≠ C.v) :
    C.retract hopen C.v = C.rightAnchor hopen := by
  simp [retract, C.distinct.symm]

@[simp] theorem retract_embed (hopen : Q.mate C.u ≠ C.v) (i : Fin n) :
    C.retract hopen (C.embed i) = i := by
  unfold retract
  rw [dite_eq_right (C.avoids_u i), dite_eq_right (C.avoids_v i)]
  apply C.injective
  exact Classical.choose_spec
    (C.survivor_index (C.embed i) (C.avoids_u i) (C.avoids_v i))

theorem anchor_edge (hopen : Q.mate C.u ≠ C.v) :
    S.mate (C.leftAnchor hopen) = C.rightAnchor hopen := by
  apply C.injective
  rw [C.q_map, C.embed_leftAnchor, Q.involutive]
  simp [C.embed_rightAnchor]

theorem anchor_edge_back (hopen : Q.mate C.u ≠ C.v) :
    S.mate (C.rightAnchor hopen) = C.leftAnchor hopen := by
  have h := S.involutive (C.leftAnchor hopen)
  rw [C.anchor_edge hopen] at h
  exact h

theorem retract_p_edge (hopen : Q.mate C.u ≠ C.v) (x : Fin m) :
    Connected R S (C.retract hopen x) (C.retract hopen (P.mate x)) := by
  rcases C.covers x with rfl | rfl | ⟨i, rfl⟩
  · rw [C.cup, C.retract_u, C.retract_v, ← C.anchor_edge hopen]
    exact Connected.qStep Connected.refl
  · rw [C.p_v, C.retract_v, C.retract_u, ← C.anchor_edge_back hopen]
    exact Connected.qStep Connected.refl
  · rw [← C.p_map, C.retract_embed, C.retract_embed]
    exact Connected.pStep Connected.refl

theorem retract_q_edge (hopen : Q.mate C.u ≠ C.v) (x : Fin m) :
    Connected R S (C.retract hopen x) (C.retract hopen (Q.mate x)) := by
  rcases C.covers x with rfl | rfl | ⟨i, rfl⟩
  · rw [← C.embed_leftAnchor hopen, C.retract_embed, C.retract_u]
    exact Connected.refl
  · rw [← C.embed_rightAnchor hopen, C.retract_embed, C.retract_v]
    exact Connected.refl
  · rw [C.retract_embed]
    by_cases hu : Q.mate (C.embed i) = C.u
    · have hei : C.embed i = Q.mate C.u := by
        have h := congrArg Q.mate hu
        simpa only [Q.involutive] using h
      have hi : i = C.leftAnchor hopen :=
        C.injective (hei.trans (C.embed_leftAnchor hopen).symm)
      rw [hu, C.retract_u, hi]
      exact Connected.refl
    · by_cases hv : Q.mate (C.embed i) = C.v
      · have hei : C.embed i = Q.mate C.v := by
          have h := congrArg Q.mate hv
          simpa only [Q.involutive] using h
        have hi : i = C.rightAnchor hopen :=
          C.injective (hei.trans (C.embed_rightAnchor hopen).symm)
        rw [hv, C.retract_v, hi]
        exact Connected.refl
      · have he : C.embed (S.mate i) = Q.mate (C.embed i) := by
          simpa only [ite_eq_right hu, ite_eq_right hv] using C.q_map i
        rw [← he, C.retract_embed]
        exact Connected.qStep Connected.refl

theorem retract_connected (hopen : Q.mate C.u ≠ C.v)
    {x y : Fin m} (h : Connected P Q x y) :
    Connected R S (C.retract hopen x) (C.retract hopen y) := by
  induction h with
  | refl => exact Connected.refl
  | @pStep j h ih =>
    exact connected_trans R S ih (C.retract_p_edge hopen j)
  | @qStep j h ih =>
    exact connected_trans R S ih (C.retract_q_edge hopen j)

theorem reflect_connected {i j : Fin n}
    (h : Connected P Q (C.embed i) (C.embed j)) :
    Connected R S i j := by
  by_cases hshared : Q.mate C.u = C.v
  · exact C.shared_reflect_connected hshared h
  · simpa only [C.retract_embed] using C.retract_connected hshared h

theorem connected_embed_iff (i j : Fin n) :
    Connected P Q (C.embed i) (C.embed j) ↔ Connected R S i j :=
  ⟨C.reflect_connected, C.lift_connected⟩

/-- Inclusion of surviving endpoints induces an injective map of components. -/
def includeClass : Quotient (componentSetoid R S) →
    Quotient (componentSetoid P Q) :=
  Quotient.lift
    (fun i => Quotient.mk (componentSetoid P Q) (C.embed i))
    (fun _ _ h => Quotient.sound (C.lift_connected h))

theorem includeClass_injective : Function.Injective C.includeClass := by
  intro a b hab
  obtain ⟨i, rfl⟩ := Quotient.exists_rep a
  obtain ⟨j, rfl⟩ := Quotient.exists_rep b
  apply Quotient.sound
  exact C.reflect_connected (Quotient.exact hab)

theorem includeClass_surjective (hopen : Q.mate C.u ≠ C.v) :
    Function.Surjective C.includeClass := by
  intro c
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  rcases C.covers x with rfl | rfl | ⟨i, rfl⟩
  · refine ⟨Quotient.mk _ (C.leftAnchor hopen), ?_⟩
    apply Quotient.sound
    change Connected P Q (C.embed (C.leftAnchor hopen)) C.u
    rw [C.embed_leftAnchor]
    exact connected_symm P Q (Connected.qStep Connected.refl)
  · refine ⟨Quotient.mk _ (C.rightAnchor hopen), ?_⟩
    apply Quotient.sound
    change Connected P Q (C.embed (C.rightAnchor hopen)) C.v
    rw [C.embed_rightAnchor]
    exact connected_symm P Q (Connected.qStep Connected.refl)
  · exact ⟨Quotient.mk _ i, rfl⟩

/-- Add the isolated shared-cup component to the surviving components. -/
def includeWithCup : Option (Quotient (componentSetoid R S)) →
    Quotient (componentSetoid P Q)
  | none => Quotient.mk _ C.u
  | some c => C.includeClass c

theorem includeWithCup_injective (hshared : Q.mate C.u = C.v) :
    Function.Injective C.includeWithCup := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      obtain ⟨j, rfl⟩ := Quotient.exists_rep b
      have hc : Connected P Q C.u (C.embed j) := Quotient.exact hab
      rcases C.shared_component hshared hc with hu | hv
      · exact False.elim (C.avoids_u j hu)
      · exact False.elim (C.avoids_v j hv)
  | some a =>
    cases b with
    | none =>
      obtain ⟨i, rfl⟩ := Quotient.exists_rep a
      have hc : Connected P Q C.u (C.embed i) := Quotient.exact hab.symm
      rcases C.shared_component hshared hc with hu | hv
      · exact False.elim (C.avoids_u i hu)
      · exact False.elim (C.avoids_v i hv)
    | some b =>
      exact congrArg Option.some (C.includeClass_injective hab)

theorem includeWithCup_surjective : Function.Surjective C.includeWithCup := by
  intro c
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  rcases C.covers x with rfl | rfl | ⟨i, rfl⟩
  · exact ⟨none, rfl⟩
  · refine ⟨none, ?_⟩
    apply Quotient.sound
    change Connected P Q C.u C.v
    rw [← C.cup]
    exact Connected.pStep Connected.refl
  · exact ⟨some (Quotient.mk _ i), rfl⟩

end CapData

private theorem fin_le_of_injective {a b : Nat}
    (f : Fin a → Fin b) (hf : Function.Injective f) : a ≤ b := by
  have hnodup : (List.ofFn f).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj hij
    have hi' : i < a := by simpa only [List.length_ofFn] using hi
    have hj' : j < a := by simpa only [List.length_ofFn] using hj
    have h' : f ⟨i, hi'⟩ = f ⟨j, hj'⟩ := by
      simpa only [List.getElem_ofFn] using hij
    exact congrArg Fin.val (hf h')
  have hsub : List.ofFn f ⊆ List.finRange b := by
    intro x hx
    exact List.mem_finRange x
  simpa only [List.length_ofFn, List.length_finRange] using
    hnodup.length_le_of_subset hsub

private theorem counted_le {α : Type} {a b : Nat}
    (f : Fin a → α) (hf : Function.Injective f)
    (g : Fin b → α) (hg : Function.Surjective g) : a ≤ b := by
  classical
  let h : Fin a → Fin b := fun i => Classical.choose (hg (f i))
  have hh : ∀ i, g (h i) = f i := fun i => Classical.choose_spec (hg (f i))
  apply fin_le_of_injective h
  intro i j hij
  apply hf
  calc
    f i = g (h i) := (hh i).symm
    _ = g (h j) := congrArg g hij
    _ = f j := hh j

private theorem counted_eq {α : Type} {a b : Nat}
    (f : Fin a → α) (hfi : Function.Injective f) (hfs : Function.Surjective f)
    (g : Fin b → α) (hgi : Function.Injective g) (hgs : Function.Surjective g) :
    a = b :=
  Nat.le_antisymm (counted_le f hfi g hgs) (counted_le g hgi f hfs)

private def optionFin (n : Nat) (i : Fin (n + 1)) : Option (Fin n) :=
  if h : i.val < n then some ⟨i.val, h⟩ else none

private theorem optionFin_injective (n : Nat) : Function.Injective (optionFin n) := by
  intro i j hij
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · have he : (⟨i.val, hi⟩ : Fin n) = ⟨j.val, hj⟩ := by
        simpa only [optionFin, dite_eq_left hi, dite_eq_left hj, Option.some.injEq] using hij
      exact Fin.ext (congrArg (fun z : Fin n => z.val) he)
    · simp [optionFin, hi, hj] at hij
  · by_cases hj : j.val < n
    · simp [optionFin, hi, hj] at hij
    · apply Fin.ext
      have hi' := i.isLt
      have hj' := j.isLt
      omega

private theorem optionFin_surjective (n : Nat) : Function.Surjective (optionFin n) := by
  intro x
  cases x with
  | none => exact ⟨⟨n, by omega⟩, by simp [optionFin]⟩
  | some i =>
    refine ⟨⟨i.val, by have h := i.isLt; omega⟩, ?_⟩
    simp [optionFin, i.isLt]

private theorem option_map_injective {α β : Type}
    (f : α → β) (hf : Function.Injective f) : Function.Injective (Option.map f) := by
  intro a b hab
  cases a with
  | none => cases b <;> simp_all
  | some a =>
    cases b with
    | none => simp at hab
    | some b => exact congrArg Option.some (hf (Option.some.inj hab))

private theorem option_map_surjective {α β : Type}
    (f : α → β) (hf : Function.Surjective f) : Function.Surjective (Option.map f) := by
  intro b
  cases b with
  | none => exact ⟨none, rfl⟩
  | some b =>
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨some a, rfl⟩

private theorem option_counted {α : Type} {n : Nat}
    (f : Fin n → α) (hfi : Function.Injective f) (hfs : Function.Surjective f) :
    ∃ g : Fin (n + 1) → Option α, Function.Injective g ∧ Function.Surjective g := by
  exact ⟨Option.map f ∘ optionFin n,
    (option_map_injective f hfi).comp (optionFin_injective n),
    (option_map_surjective f hfs).comp (optionFin_surjective n)⟩

namespace CapData

variable {P Q : PerfectMatching m} {R S : PerfectMatching n}
variable (C : CapData P Q R S)

/-- Contracting a nonshared cup preserves the existing executable loop count. -/
theorem loops_unshared (hopen : Q.mate C.u ≠ C.v) :
    loops (encode P) (encode Q) = loops (encode R) (encode S) := by
  obtain ⟨f, hfi, hfs⟩ := loops_counts_components P Q
  obtain ⟨g, hgi, hgs⟩ := loops_counts_components R S
  exact counted_eq f hfi hfs (C.includeClass ∘ g)
    (C.includeClass_injective.comp hgi)
    ((C.includeClass_surjective hopen).comp hgs)

/-- Deleting a shared cup removes its one isolated component. -/
theorem loops_shared (hshared : Q.mate C.u = C.v) :
    loops (encode P) (encode Q) = loops (encode R) (encode S) + 1 := by
  obtain ⟨f, hfi, hfs⟩ := loops_counts_components P Q
  obtain ⟨g, hgi, hgs⟩ := loops_counts_components R S
  obtain ⟨h, hhi, hhs⟩ := option_counted g hgi hgs
  exact counted_eq f hfi hfs (C.includeWithCup ∘ h)
    ((C.includeWithCup_injective hshared).comp hhi)
    (C.includeWithCup_surjective.comp hhs)

theorem loops_recurrence :
    loops (encode P) (encode Q) = loops (encode R) (encode S) +
      if Q.mate C.u = C.v then 1 else 0 := by
  by_cases hshared : Q.mate C.u = C.v
  · simpa only [ite_eq_left hshared] using C.loops_shared hshared
  · simpa only [ite_eq_right hshared, Nat.add_zero] using C.loops_unshared hshared

end CapData

/-- The finite endpoint left of the gap. -/
def cupLeft (r : Nat) (hr : r + 1 < m) : Fin m := ⟨r, by omega⟩

/-- The finite endpoint right of the gap. -/
def cupRight (r : Nat) (hr : r + 1 < m) : Fin m := ⟨r + 1, hr⟩

/-- The concrete order-preserving inclusion used by raw cap surgery. -/
def includeEndpoint (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) : Fin m :=
  ⟨PairingCapSurgery.skip r i.val,
    PairingCapSurgery.skip_lt m r i.val hr i.isLt⟩

theorem includeEndpoint_ne_left (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) :
    includeEndpoint r hr i ≠ cupLeft r hr := by
  intro h
  exact PairingCapSurgery.skip_ne_left r i.val (congrArg Fin.val h)

theorem includeEndpoint_ne_right (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) :
    includeEndpoint r hr i ≠ cupRight r hr := by
  intro h
  exact PairingCapSurgery.skip_ne_right r i.val (congrArg Fin.val h)

/-- The actual raw cap, decoded as a proof-carrying matching. -/
def capMatching (P : PerfectMatching m) (r : Nat) (hr : r + 1 < m) :
    PerfectMatching (m - 2) :=
  ofValid (PairingCapSurgery.cap (encode P) r)
    (by simp only [PairingCapSurgery.cap_length, encode_length])
    (PairingCapSurgery.cap_isPairing (encode P) (isPairing_encode P)
      (by simpa only [encode_length] using hr))

@[simp] theorem encode_capMatching (P : PerfectMatching m)
    (r : Nat) (hr : r + 1 < m) :
    encode (capMatching P r hr) = PairingCapSurgery.cap (encode P) r := by
  unfold capMatching
  exact encode_ofValid _ _ _

theorem capMatching_mate_val (P : PerfectMatching m)
    (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) :
    ((capMatching P r hr).mate i).val =
      PairingCapSurgery.capPartner (encode P) r i.val := by
  change partner (PairingCapSurgery.cap (encode P) r) i.val = _
  exact PairingCapSurgery.partner_cap _ _ _
    (by simpa only [encode_length] using i.isLt)

theorem capMatching_embed_val (P : PerfectMatching m)
    (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) :
    (includeEndpoint r hr ((capMatching P r hr).mate i)).val =
      PairingCapSurgery.splice (encode P) r (includeEndpoint r hr i).val := by
  change PairingCapSurgery.skip r ((capMatching P r hr).mate i).val = _
  rw [capMatching_mate_val]
  exact PairingCapSurgery.skip_capPartner (encode P) (isPairing_encode P)
    (by simpa only [encode_length] using hr)
    (by simpa only [encode_length] using i.isLt)

theorem capMatching_map (P : PerfectMatching m)
    (r : Nat) (hr : r + 1 < m) (i : Fin (m - 2)) :
    includeEndpoint r hr ((capMatching P r hr).mate i) =
      if P.mate (includeEndpoint r hr i) = cupLeft r hr then P.mate (cupRight r hr)
      else if P.mate (includeEndpoint r hr i) = cupRight r hr then P.mate (cupLeft r hr)
      else P.mate (includeEndpoint r hr i) := by
  apply Fin.ext
  rw [capMatching_embed_val]
  unfold PairingCapSurgery.splice
  have hright : partner (encode P) (r + 1) = (P.mate (cupRight r hr)).val := by
    simpa only [cupRight] using partner_encode P (cupRight r hr)
  have hleft : partner (encode P) r = (P.mate (cupLeft r hr)).val := by
    simpa only [cupLeft] using partner_encode P (cupLeft r hr)
  rw [partner_encode P (includeEndpoint r hr i), hright, hleft]
  by_cases hu : P.mate (includeEndpoint r hr i) = cupLeft r hr
  · have huv : (P.mate (includeEndpoint r hr i)).val = r := congrArg Fin.val hu
    simp only [ite_eq_left hu, ite_eq_left huv]
  · have huv : (P.mate (includeEndpoint r hr i)).val ≠ r := by
      intro h
      exact hu (Fin.ext h)
    by_cases hv : P.mate (includeEndpoint r hr i) = cupRight r hr
    · have hvv : (P.mate (includeEndpoint r hr i)).val = r + 1 := congrArg Fin.val hv
      simp only [ite_eq_right hu, ite_eq_right huv, ite_eq_left hv, ite_eq_left hvv]
    · have hvv : (P.mate (includeEndpoint r hr i)).val ≠ r + 1 := by
        intro h
        exact hv (Fin.ext h)
      simp only [ite_eq_right hu, ite_eq_right huv, ite_eq_right hv, ite_eq_right hvv]

/-- The actual skip/drop cap satisfies all endpoint equations of CapData. -/
def capData (P Q : PerfectMatching m) (r : Nat) (hr : r + 1 < m)
    (hcup : P.mate (cupLeft r hr) = cupRight r hr) :
    CapData P Q (capMatching P r hr) (capMatching Q r hr) where
  u := cupLeft r hr
  v := cupRight r hr
  distinct := by
    intro h
    have h' := congrArg Fin.val h
    change r = r + 1 at h'
    omega
  cup := hcup
  embed := includeEndpoint r hr
  injective := by
    intro i j hij
    apply Fin.ext
    exact PairingCapSurgery.skip_injective r (congrArg Fin.val hij)
  avoids_u := includeEndpoint_ne_left r hr
  avoids_v := includeEndpoint_ne_right r hr
  covers := by
    intro x
    by_cases hu : x = cupLeft r hr
    · exact Or.inl hu
    · by_cases hv : x = cupRight r hr
      · exact Or.inr (Or.inl hv)
      · have hl : x.val ≠ r := fun h => hu (Fin.ext h)
        have hh : x.val ≠ r + 1 := fun h => hv (Fin.ext h)
        refine Or.inr (Or.inr ⟨⟨PairingCapSurgery.drop r x.val,
          PairingCapSurgery.drop_lt m r x.val hr x.isLt hl hh⟩, ?_⟩)
        apply Fin.ext
        exact PairingCapSurgery.skip_drop r x.val hl hh
  p_map := by
    intro i
    have hback : P.mate (cupRight r hr) = cupLeft r hr := by
      have h := P.involutive (cupLeft r hr)
      rw [hcup] at h
      exact h
    have hu : P.mate (includeEndpoint r hr i) ≠ cupLeft r hr := by
      intro h
      have h' := congrArg P.mate h
      simp only [P.involutive, hcup] at h'
      exact includeEndpoint_ne_right r hr i h'
    have hv : P.mate (includeEndpoint r hr i) ≠ cupRight r hr := by
      intro h
      have h' := congrArg P.mate h
      simp only [P.involutive, hback] at h'
      exact includeEndpoint_ne_left r hr i h'
    simpa only [ite_eq_right hu, ite_eq_right hv] using capMatching_map P r hr i
  q_map := capMatching_map Q r hr

theorem loops_capMatching (P Q : PerfectMatching m)
    (r : Nat) (hr : r + 1 < m)
    (hcup : P.mate (cupLeft r hr) = cupRight r hr) :
    loops (encode P) (encode Q) =
      loops (PairingCapSurgery.cap (encode P) r) (PairingCapSurgery.cap (encode Q) r) +
        if partner (encode Q) r = r + 1 then 1 else 0 := by
  have h := (capData P Q r hr hcup).loops_recurrence
  have htest : Q.mate (cupLeft r hr) = cupRight r hr ↔
      partner (encode Q) r = r + 1 := by
    have hleft : partner (encode Q) r = (Q.mate (cupLeft r hr)).val := by
      simpa only [cupLeft] using partner_encode Q (cupLeft r hr)
    rw [hleft]
    exact ⟨fun he => congrArg Fin.val he, fun he => Fin.ext he⟩
  simpa only [capData, encode_capMatching, htest] using h

/--
The executable loop recurrence for actual raw-list cap surgery.

It assumes only the original matching checks, equal lengths, and a cup of p.
No noncrossing hypothesis and no assumed Gram or loop recurrence is used.
-/
theorem loops_cap (p q : Pairing)
    (hp : isPairing p = true) (hq : isPairing q = true)
    (hlen : q.length = p.length)
    (r : Nat) (hr : r + 1 < p.length) (hcup : partner p r = r + 1) :
    loops p q = loops (PairingCapSurgery.cap p r) (PairingCapSurgery.cap q r) +
      if partner q r = r + 1 then 1 else 0 := by
  have hcup' : (ofValid p rfl hp).mate (cupLeft r hr) = cupRight r hr := by
    apply Fin.ext
    exact hcup
  have h := loops_capMatching (ofValid p rfl hp) (ofValid q hlen hq) r hr hcup'
  rw [encode_ofValid p rfl hp, encode_ofValid q hlen hq] at h
  exact h

end ObeliskV6.Bridges.PairingCapLoops
