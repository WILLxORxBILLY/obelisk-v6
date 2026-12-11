import ObeliskV6.Bridges.PairingCapSurgery

/-! # Guard entries for `ObeliskV6.Bridges.PairingCapSurgery`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingCapSurgery — `core/ObeliskV6/Bridges/PairingCapSurgery.lean` -/

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.partner_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.partner_lt

/--
info: ObeliskV6.Bridges.PairingCapSurgery.partner_lt (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (i : Nat) (hi : i < List.length p) :
  ObeliskV6.Bridges.PairingGram.partner p i < List.length p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.partner_lt

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.partner_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.partner_ne

/--
info: ObeliskV6.Bridges.PairingCapSurgery.partner_ne (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (i : Nat) (hi : i < List.length p) :
  ObeliskV6.Bridges.PairingGram.partner p i ≠ i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.partner_ne

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.partner_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.partner_involutive

/--
info: ObeliskV6.Bridges.PairingCapSurgery.partner_involutive (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (i : Nat) (hi : i < List.length p) :
  ObeliskV6.Bridges.PairingGram.partner p (ObeliskV6.Bridges.PairingGram.partner p i) = i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.partner_involutive

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.partner_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.partner_injective

/--
info: ObeliskV6.Bridges.PairingCapSurgery.partner_injective (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {i j : Nat} (hi : i < List.length p) (hj : j < List.length p)
  (h : ObeliskV6.Bridges.PairingGram.partner p i = ObeliskV6.Bridges.PairingGram.partner p j) : i = j
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.partner_injective

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.nonCrossing_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.nonCrossing_true_iff

/--
info: ObeliskV6.Bridges.PairingCapSurgery.nonCrossing_true_iff (p : ObeliskV6.Bridges.PairingGram.Pairing) :
  ObeliskV6.Bridges.PairingGram.nonCrossing p = true ↔
    ∀ (i : Nat),
      i < List.length p →
        ∀ (j : Nat),
          j < List.length p →
            ¬(i < j ∧
                j < ObeliskV6.Bridges.PairingGram.partner p i ∧
                  ObeliskV6.Bridges.PairingGram.partner p i < ObeliskV6.Bridges.PairingGram.partner p j)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.nonCrossing_true_iff

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.not_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.not_cross

/--
info: ObeliskV6.Bridges.PairingCapSurgery.not_cross (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true) {i j : Nat} (hi : i < List.length p)
  (hj : j < List.length p) (hij : i < j) (hjp : j < ObeliskV6.Bridges.PairingGram.partner p i)
  (hpp : ObeliskV6.Bridges.PairingGram.partner p i < ObeliskV6.Bridges.PairingGram.partner p j) : False
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.not_cross

/--
info: def ObeliskV6.Bridges.PairingCapSurgery.IntervalClosed : ObeliskV6.Bridges.PairingGram.Pairing → Nat → Nat → Prop :=
fun (p : ObeliskV6.Bridges.PairingGram.Pairing) (a b : Nat) =>
  ∀ (i : Nat),
    a ≤ i → i < b → a ≤ ObeliskV6.Bridges.PairingGram.partner p i ∧ ObeliskV6.Bridges.PairingGram.partner p i < b
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapSurgery.IntervalClosed

/--
info: def ObeliskV6.Bridges.PairingCapSurgery.HeightCompatible : {α : Type} →
  ObeliskV6.Bridges.PairingGram.Pairing → (Nat → α) → Prop :=
fun {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing) (H : Nat → α) =>
  ∀ (i : Nat),
    i < List.length p →
      i < ObeliskV6.Bridges.PairingGram.partner p i →
        H i = H (ObeliskV6.Bridges.PairingGram.partner p i + 1) ∧
          H (i + 1) = H (ObeliskV6.Bridges.PairingGram.partner p i)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapSurgery.HeightCompatible

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.arc_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.arc_interior

/--
info: ObeliskV6.Bridges.PairingCapSurgery.arc_interior (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {a x : Nat} (ha : a < List.length p) (hax : a < x) (hxb : x < ObeliskV6.Bridges.PairingGram.partner p a) :
  a < ObeliskV6.Bridges.PairingGram.partner p x ∧
    ObeliskV6.Bridges.PairingGram.partner p x < ObeliskV6.Bridges.PairingGram.partner p a
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.arc_interior

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.arc_interior_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.arc_interior_closed

/--
info: ObeliskV6.Bridges.PairingCapSurgery.arc_interior_closed (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {a : Nat} (ha : a < List.length p) :
  ObeliskV6.Bridges.PairingCapSurgery.IntervalClosed p (a + 1) (ObeliskV6.Bridges.PairingGram.partner p a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.arc_interior_closed

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.interval_tail_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.interval_tail_closed

/--
info: ObeliskV6.Bridges.PairingCapSurgery.interval_tail_closed (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {a b : Nat} (hab : a < b) (hb : b ≤ List.length p) (hc : ObeliskV6.Bridges.PairingCapSurgery.IntervalClosed p a b) :
  ObeliskV6.Bridges.PairingCapSurgery.IntervalClosed p (ObeliskV6.Bridges.PairingGram.partner p a + 1) b
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.interval_tail_closed

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.closed_interval_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.closed_interval_return

/--
info: ObeliskV6.Bridges.PairingCapSurgery.closed_interval_return {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (H : Nat → α) (hH : ObeliskV6.Bridges.PairingCapSurgery.HeightCompatible p H) {a b : Nat} (hab : a ≤ b)
  (hb : b ≤ List.length p) (hc : ObeliskV6.Bridges.PairingCapSurgery.IntervalClosed p a b) : H a = H b
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.closed_interval_return

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.closed_interval_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.closed_interval_parity

/--
info: ObeliskV6.Bridges.PairingCapSurgery.closed_interval_parity (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {a b : Nat} (hab : a ≤ b) (hb : b ≤ List.length p) (hc : ObeliskV6.Bridges.PairingCapSurgery.IntervalClosed p a b) :
  a % 2 = b % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.closed_interval_parity

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.arc_opposite_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.arc_opposite_parity

/--
info: ObeliskV6.Bridges.PairingCapSurgery.arc_opposite_parity (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {a : Nat} (ha : a < List.length p) (hap : a < ObeliskV6.Bridges.PairingGram.partner p a) :
  a % 2 ≠ ObeliskV6.Bridges.PairingGram.partner p a % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.arc_opposite_parity

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.partner_opposite_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.partner_opposite_parity

/--
info: ObeliskV6.Bridges.PairingCapSurgery.partner_opposite_parity (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {a : Nat} (ha : a < List.length p) : a % 2 ≠ ObeliskV6.Bridges.PairingGram.partner p a % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.partner_opposite_parity

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.exists_adjacent_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.exists_adjacent_cup

/--
info: ObeliskV6.Bridges.PairingCapSurgery.exists_adjacent_cup (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (hne : 0 < List.length p) : ∃ (r : Nat), r + 1 < List.length p ∧ ObeliskV6.Bridges.PairingGram.partner p r = r + 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.exists_adjacent_cup

/--
info: def ObeliskV6.Bridges.PairingCapSurgery.skip : Nat → Nat → Nat :=
fun (r k : Nat) => if k < r then k else k + 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapSurgery.skip

/--
info: def ObeliskV6.Bridges.PairingCapSurgery.drop : Nat → Nat → Nat :=
fun (r k : Nat) => if k < r then k else k - 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapSurgery.drop

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.drop_skip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.drop_skip

/--
info: ObeliskV6.Bridges.PairingCapSurgery.drop_skip (r k : Nat) :
  ObeliskV6.Bridges.PairingCapSurgery.drop r (ObeliskV6.Bridges.PairingCapSurgery.skip r k) = k
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.drop_skip

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.skip_ne_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.skip_ne_left

/--
info: ObeliskV6.Bridges.PairingCapSurgery.skip_ne_left (r k : Nat) : ObeliskV6.Bridges.PairingCapSurgery.skip r k ≠ r
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.skip_ne_left

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.skip_ne_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.skip_ne_right

/--
info: ObeliskV6.Bridges.PairingCapSurgery.skip_ne_right (r k : Nat) : ObeliskV6.Bridges.PairingCapSurgery.skip r k ≠ r + 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.skip_ne_right

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.skip_drop' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.skip_drop

/--
info: ObeliskV6.Bridges.PairingCapSurgery.skip_drop (r k : Nat) (hl : k ≠ r) (hr : k ≠ r + 1) :
  ObeliskV6.Bridges.PairingCapSurgery.skip r (ObeliskV6.Bridges.PairingCapSurgery.drop r k) = k
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.skip_drop

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.skip_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.skip_lt

/--
info: ObeliskV6.Bridges.PairingCapSurgery.skip_lt (N r k : Nat) (hr : r + 1 < N) (hk : k < N - 2) :
  ObeliskV6.Bridges.PairingCapSurgery.skip r k < N
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.skip_lt

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.drop_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.drop_lt

/--
info: ObeliskV6.Bridges.PairingCapSurgery.drop_lt (N r k : Nat) (hr : r + 1 < N) (hk : k < N) (hl : k ≠ r) (hh : k ≠ r + 1) :
  ObeliskV6.Bridges.PairingCapSurgery.drop r k < N - 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.drop_lt

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.skip_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.skip_lt_iff

/--
info: ObeliskV6.Bridges.PairingCapSurgery.skip_lt_iff (r i j : Nat) :
  ObeliskV6.Bridges.PairingCapSurgery.skip r i < ObeliskV6.Bridges.PairingCapSurgery.skip r j ↔ i < j
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.skip_lt_iff

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.skip_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.skip_injective

/--
info: ObeliskV6.Bridges.PairingCapSurgery.skip_injective (r : Nat) :
  Function.Injective (ObeliskV6.Bridges.PairingCapSurgery.skip r)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.skip_injective

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.skip_parity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.skip_parity

/--
info: ObeliskV6.Bridges.PairingCapSurgery.skip_parity (r k : Nat) : ObeliskV6.Bridges.PairingCapSurgery.skip r k % 2 = k % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.skip_parity

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.drop_parity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.drop_parity

/--
info: ObeliskV6.Bridges.PairingCapSurgery.drop_parity (r k : Nat) (hl : k ≠ r) (hr : k ≠ r + 1) :
  ObeliskV6.Bridges.PairingCapSurgery.drop r k % 2 = k % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.drop_parity

/--
info: def ObeliskV6.Bridges.PairingCapSurgery.splice : ObeliskV6.Bridges.PairingGram.Pairing → Nat → Nat → Nat :=
fun (p : ObeliskV6.Bridges.PairingGram.Pairing) (r i : Nat) =>
  have j := ObeliskV6.Bridges.PairingGram.partner p i;
  if j = r then ObeliskV6.Bridges.PairingGram.partner p (r + 1)
  else if j = r + 1 then ObeliskV6.Bridges.PairingGram.partner p r else j
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapSurgery.splice

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.splice_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.splice_lt

/--
info: ObeliskV6.Bridges.PairingCapSurgery.splice_lt (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r i : Nat} (hr : r + 1 < List.length p)
  (hi : i < List.length p) : ObeliskV6.Bridges.PairingCapSurgery.splice p r i < List.length p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.splice_lt

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.splice_survives' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.splice_survives

/--
info: ObeliskV6.Bridges.PairingCapSurgery.splice_survives (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r i : Nat} (hr : r + 1 < List.length p)
  (hi : i < List.length p) (hil : i ≠ r) (hir : i ≠ r + 1) :
  ObeliskV6.Bridges.PairingCapSurgery.splice p r i ≠ r ∧ ObeliskV6.Bridges.PairingCapSurgery.splice p r i ≠ r + 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.splice_survives

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.splice_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.splice_involutive

/--
info: ObeliskV6.Bridges.PairingCapSurgery.splice_involutive (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r i : Nat} (hr : r + 1 < List.length p)
  (hi : i < List.length p) (hil : i ≠ r) (hir : i ≠ r + 1) :
  ObeliskV6.Bridges.PairingCapSurgery.splice p r (ObeliskV6.Bridges.PairingCapSurgery.splice p r i) = i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.splice_involutive

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.splice_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.splice_ne

/--
info: ObeliskV6.Bridges.PairingCapSurgery.splice_ne (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r i : Nat} (hr : r + 1 < List.length p)
  (hi : i < List.length p) (_hil : i ≠ r) (_hir : i ≠ r + 1) : ObeliskV6.Bridges.PairingCapSurgery.splice p r i ≠ i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.splice_ne

/--
info: def ObeliskV6.Bridges.PairingCapSurgery.capPartner : ObeliskV6.Bridges.PairingGram.Pairing → Nat → Nat → Nat :=
fun (p : ObeliskV6.Bridges.PairingGram.Pairing) (r k : Nat) =>
  ObeliskV6.Bridges.PairingCapSurgery.drop r
    (ObeliskV6.Bridges.PairingCapSurgery.splice p r (ObeliskV6.Bridges.PairingCapSurgery.skip r k))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapSurgery.capPartner

/--
info: def ObeliskV6.Bridges.PairingCapSurgery.cap : ObeliskV6.Bridges.PairingGram.Pairing →
  Nat → ObeliskV6.Bridges.PairingGram.Pairing :=
fun (p : ObeliskV6.Bridges.PairingGram.Pairing) (r : Nat) =>
  List.map (ObeliskV6.Bridges.PairingCapSurgery.capPartner p r) (List.range (List.length p - 2))
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapSurgery.cap

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.cap_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.cap_length

/--
info: ObeliskV6.Bridges.PairingCapSurgery.cap_length (p : ObeliskV6.Bridges.PairingGram.Pairing) (r : Nat) :
  List.length (ObeliskV6.Bridges.PairingCapSurgery.cap p r) = List.length p - 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.cap_length

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.partner_cap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.partner_cap

/--
info: ObeliskV6.Bridges.PairingCapSurgery.partner_cap (p : ObeliskV6.Bridges.PairingGram.Pairing) (r k : Nat)
  (hk : k < List.length p - 2) :
  ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingCapSurgery.cap p r) k =
    ObeliskV6.Bridges.PairingCapSurgery.capPartner p r k
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.partner_cap

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.capPartner_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.capPartner_lt

/--
info: ObeliskV6.Bridges.PairingCapSurgery.capPartner_lt (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r k : Nat} (hr : r + 1 < List.length p)
  (hk : k < List.length p - 2) : ObeliskV6.Bridges.PairingCapSurgery.capPartner p r k < List.length p - 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.capPartner_lt

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.skip_capPartner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.skip_capPartner

/--
info: ObeliskV6.Bridges.PairingCapSurgery.skip_capPartner (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r k : Nat} (hr : r + 1 < List.length p)
  (hk : k < List.length p - 2) :
  ObeliskV6.Bridges.PairingCapSurgery.skip r (ObeliskV6.Bridges.PairingCapSurgery.capPartner p r k) =
    ObeliskV6.Bridges.PairingCapSurgery.splice p r (ObeliskV6.Bridges.PairingCapSurgery.skip r k)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.skip_capPartner

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.cap_isPairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.cap_isPairing

/--
info: ObeliskV6.Bridges.PairingCapSurgery.cap_isPairing (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r : Nat} (hr : r + 1 < List.length p) :
  ObeliskV6.Bridges.PairingGram.isPairing (ObeliskV6.Bridges.PairingCapSurgery.cap p r) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.cap_isPairing

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.splice_not_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.splice_not_cross

/--
info: ObeliskV6.Bridges.PairingCapSurgery.splice_not_cross (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {r i j : Nat} (hr : r + 1 < List.length p) (hi : i < List.length p) (hj : j < List.length p) (hil : i ≠ r)
  (hir : i ≠ r + 1) (hjl : j ≠ r) (hjr : j ≠ r + 1) (hij : i < j)
  (hji : j < ObeliskV6.Bridges.PairingCapSurgery.splice p r i)
  (hpi : ObeliskV6.Bridges.PairingCapSurgery.splice p r i < ObeliskV6.Bridges.PairingCapSurgery.splice p r j) : False
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.splice_not_cross

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.cap_nonCrossing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.cap_nonCrossing

/--
info: ObeliskV6.Bridges.PairingCapSurgery.cap_nonCrossing (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {r : Nat} (hr : r + 1 < List.length p) :
  ObeliskV6.Bridges.PairingGram.nonCrossing (ObeliskV6.Bridges.PairingCapSurgery.cap p r) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.cap_nonCrossing

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.nonshared_order_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.nonshared_order_cases

/--
info: ObeliskV6.Bridges.PairingCapSurgery.nonshared_order_cases (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {r : Nat} (hr : r + 1 < List.length p) (hshared : ObeliskV6.Bridges.PairingGram.partner p r ≠ r + 1) :
  r + 1 < ObeliskV6.Bridges.PairingGram.partner p (r + 1) ∧
      ObeliskV6.Bridges.PairingGram.partner p (r + 1) < ObeliskV6.Bridges.PairingGram.partner p r ∨
    ObeliskV6.Bridges.PairingGram.partner p (r + 1) < ObeliskV6.Bridges.PairingGram.partner p r ∧
        ObeliskV6.Bridges.PairingGram.partner p r < r ∨
      ObeliskV6.Bridges.PairingGram.partner p r < r ∧ r + 1 < ObeliskV6.Bridges.PairingGram.partner p (r + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.nonshared_order_cases

/--
info: def ObeliskV6.Bridges.PairingCapSurgery.AllHeights : {α : Type} →
  ObeliskV6.Bridges.PairingGram.Pairing → (Nat → α) → Prop :=
fun {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing) (H : Nat → α) =>
  ∀ (i : Nat),
    i < List.length p →
      H i = H (ObeliskV6.Bridges.PairingGram.partner p i + 1) ∧
        H (i + 1) = H (ObeliskV6.Bridges.PairingGram.partner p i)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapSurgery.AllHeights

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.heightCompatible_iff_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.heightCompatible_iff_all

/--
info: ObeliskV6.Bridges.PairingCapSurgery.heightCompatible_iff_all {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (H : Nat → α) :
  ObeliskV6.Bridges.PairingCapSurgery.HeightCompatible p H ↔ ObeliskV6.Bridges.PairingCapSurgery.AllHeights p H
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.heightCompatible_iff_all

/--
info: def ObeliskV6.Bridges.PairingCapSurgery.insertHeight : {α : Type} → (Nat → α) → Nat → α → Nat → α :=
fun {α : Type} (H : Nat → α) (r : Nat) (v : α) (k : Nat) => if k ≤ r then H k else if k = r + 1 then v else H (k - 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingCapSurgery.insertHeight

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.insertHeight_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.insertHeight_left

/--
info: ObeliskV6.Bridges.PairingCapSurgery.insertHeight_left {α : Type} (H : Nat → α) (r : Nat) (v : α) :
  ObeliskV6.Bridges.PairingCapSurgery.insertHeight H r v r = H r
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.insertHeight_left

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.insertHeight_middle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.insertHeight_middle

/--
info: ObeliskV6.Bridges.PairingCapSurgery.insertHeight_middle {α : Type} (H : Nat → α) (r : Nat) (v : α) :
  ObeliskV6.Bridges.PairingCapSurgery.insertHeight H r v (r + 1) = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.insertHeight_middle

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.insertHeight_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.insertHeight_right

/--
info: ObeliskV6.Bridges.PairingCapSurgery.insertHeight_right {α : Type} (H : Nat → α) (r : Nat) (v : α) :
  ObeliskV6.Bridges.PairingCapSurgery.insertHeight H r v (r + 2) = H r
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.insertHeight_right

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.insertHeight_skip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.insertHeight_skip

/--
info: ObeliskV6.Bridges.PairingCapSurgery.insertHeight_skip {α : Type} (H : Nat → α) (r : Nat) (v : α) (k : Nat) :
  ObeliskV6.Bridges.PairingCapSurgery.insertHeight H r v (ObeliskV6.Bridges.PairingCapSurgery.skip r k) = H k
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.insertHeight_skip

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.insertHeight_skip_succ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.insertHeight_skip_succ

/--
info: ObeliskV6.Bridges.PairingCapSurgery.insertHeight_skip_succ {α : Type} (H : Nat → α) (r : Nat) (v : α) (k : Nat) :
  ObeliskV6.Bridges.PairingCapSurgery.insertHeight H r v (ObeliskV6.Bridges.PairingCapSurgery.skip r k + 1) = H (k + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.insertHeight_skip_succ

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.allHeights_cap_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.allHeights_cap_forward

/--
info: ObeliskV6.Bridges.PairingCapSurgery.allHeights_cap_forward {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r : Nat} (hr : r + 1 < List.length p) (H h : Nat → α)
  (hskip : ∀ (k : Nat), H (ObeliskV6.Bridges.PairingCapSurgery.skip r k) = h k)
  (hsucc : ∀ (k : Nat), H (ObeliskV6.Bridges.PairingCapSurgery.skip r k + 1) = h (k + 1)) (hcup : H r = H (r + 2))
  (hc : ObeliskV6.Bridges.PairingCapSurgery.AllHeights p H) :
  ObeliskV6.Bridges.PairingCapSurgery.AllHeights (ObeliskV6.Bridges.PairingCapSurgery.cap p r) h
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.allHeights_cap_forward

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.allHeights_cap_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.allHeights_cap_reverse

/--
info: ObeliskV6.Bridges.PairingCapSurgery.allHeights_cap_reverse {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r : Nat} (hr : r + 1 < List.length p) (H h : Nat → α)
  (hskip : ∀ (k : Nat), H (ObeliskV6.Bridges.PairingCapSurgery.skip r k) = h k)
  (hsucc : ∀ (k : Nat), H (ObeliskV6.Bridges.PairingCapSurgery.skip r k + 1) = h (k + 1)) (hcup : H r = H (r + 2))
  (hc : ObeliskV6.Bridges.PairingCapSurgery.AllHeights (ObeliskV6.Bridges.PairingCapSurgery.cap p r) h)
  (hrArc :
    H r = H (ObeliskV6.Bridges.PairingGram.partner p r + 1) ∧ H (r + 1) = H (ObeliskV6.Bridges.PairingGram.partner p r))
  (hsArc :
    H (r + 1) = H (ObeliskV6.Bridges.PairingGram.partner p (r + 1) + 1) ∧
      H (r + 2) = H (ObeliskV6.Bridges.PairingGram.partner p (r + 1))) :
  ObeliskV6.Bridges.PairingCapSurgery.AllHeights p H
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.allHeights_cap_reverse

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.inserted_allHeights_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.inserted_allHeights_iff

/--
info: ObeliskV6.Bridges.PairingCapSurgery.inserted_allHeights_iff {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r : Nat} (hr : r + 1 < List.length p) (h : Nat → α) (v : α) :
  ObeliskV6.Bridges.PairingCapSurgery.AllHeights p (ObeliskV6.Bridges.PairingCapSurgery.insertHeight h r v) ↔
    ObeliskV6.Bridges.PairingCapSurgery.AllHeights (ObeliskV6.Bridges.PairingCapSurgery.cap p r) h ∧
      (h r = ObeliskV6.Bridges.PairingCapSurgery.insertHeight h r v (ObeliskV6.Bridges.PairingGram.partner p r + 1) ∧
          v = ObeliskV6.Bridges.PairingCapSurgery.insertHeight h r v (ObeliskV6.Bridges.PairingGram.partner p r)) ∧
        v =
            ObeliskV6.Bridges.PairingCapSurgery.insertHeight h r v
              (ObeliskV6.Bridges.PairingGram.partner p (r + 1) + 1) ∧
          h r = ObeliskV6.Bridges.PairingCapSurgery.insertHeight h r v (ObeliskV6.Bridges.PairingGram.partner p (r + 1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.inserted_allHeights_iff

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.inserted_shared_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.inserted_shared_iff

/--
info: ObeliskV6.Bridges.PairingCapSurgery.inserted_shared_iff {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r : Nat} (hr : r + 1 < List.length p)
  (hshared : ObeliskV6.Bridges.PairingGram.partner p r = r + 1) (h : Nat → α) (v : α) :
  ObeliskV6.Bridges.PairingCapSurgery.AllHeights p (ObeliskV6.Bridges.PairingCapSurgery.insertHeight h r v) ↔
    ObeliskV6.Bridges.PairingCapSurgery.AllHeights (ObeliskV6.Bridges.PairingCapSurgery.cap p r) h
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.inserted_shared_iff

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.closed_interval_return_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.closed_interval_return_local

/--
info: ObeliskV6.Bridges.PairingCapSurgery.closed_interval_return_local {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (H : Nat → α) {a b : Nat} (hab : a ≤ b) (hb : b ≤ List.length p)
  (hc : ObeliskV6.Bridges.PairingCapSurgery.IntervalClosed p a b)
  (hH :
    ∀ (i : Nat),
      a ≤ i →
        i < b →
          i < ObeliskV6.Bridges.PairingGram.partner p i →
            H i = H (ObeliskV6.Bridges.PairingGram.partner p i + 1) ∧
              H (i + 1) = H (ObeliskV6.Bridges.PairingGram.partner p i)) :
  H a = H b
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.closed_interval_return_local

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.allHeights_splice_of_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.allHeights_splice_of_cap

/--
info: ObeliskV6.Bridges.PairingCapSurgery.allHeights_splice_of_cap {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) {r : Nat} (hr : r + 1 < List.length p) (H h : Nat → α)
  (hskip : ∀ (k : Nat), H (ObeliskV6.Bridges.PairingCapSurgery.skip r k) = h k)
  (hsucc : ∀ (k : Nat), H (ObeliskV6.Bridges.PairingCapSurgery.skip r k + 1) = h (k + 1))
  (hc : ObeliskV6.Bridges.PairingCapSurgery.AllHeights (ObeliskV6.Bridges.PairingCapSurgery.cap p r) h) {i : Nat}
  (hi : i < List.length p) (hil : i ≠ r) (hir : i ≠ r + 1) :
  H i = H (ObeliskV6.Bridges.PairingCapSurgery.splice p r i + 1) ∧
    H (i + 1) = H (ObeliskV6.Bridges.PairingCapSurgery.splice p r i)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.allHeights_splice_of_cap

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.unaffected_interval_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.unaffected_interval_return

/--
info: ObeliskV6.Bridges.PairingCapSurgery.unaffected_interval_return {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {r : Nat} (hr : r + 1 < List.length p) (h : Nat → α) (v : α)
  (hc : ObeliskV6.Bridges.PairingCapSurgery.AllHeights (ObeliskV6.Bridges.PairingCapSurgery.cap p r) h) {a b : Nat}
  (hab : a ≤ b) (hb : b ≤ List.length p) (hclosed : ObeliskV6.Bridges.PairingCapSurgery.IntervalClosed p a b)
  (havoid : ∀ (i : Nat), a ≤ i → i < b → i ≠ r ∧ i ≠ r + 1) :
  ObeliskV6.Bridges.PairingCapSurgery.insertHeight h r v a = ObeliskV6.Bridges.PairingCapSurgery.insertHeight h r v b
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.unaffected_interval_return

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.nonshared_outer_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.nonshared_outer_return

/--
info: ObeliskV6.Bridges.PairingCapSurgery.nonshared_outer_return {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {r : Nat} (hr : r + 1 < List.length p) (hshared : ObeliskV6.Bridges.PairingGram.partner p r ≠ r + 1) (h : Nat → α)
  (v : α) (hc : ObeliskV6.Bridges.PairingCapSurgery.AllHeights (ObeliskV6.Bridges.PairingCapSurgery.cap p r) h) :
  h r = ObeliskV6.Bridges.PairingCapSurgery.insertHeight h r v (ObeliskV6.Bridges.PairingGram.partner p r + 1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.nonshared_outer_return

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.inserted_nonshared_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.inserted_nonshared_iff

/--
info: ObeliskV6.Bridges.PairingCapSurgery.inserted_nonshared_iff {α : Type} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {r : Nat} (hr : r + 1 < List.length p) (hshared : ObeliskV6.Bridges.PairingGram.partner p r ≠ r + 1) (h : Nat → α)
  (v : α) :
  ObeliskV6.Bridges.PairingCapSurgery.AllHeights p (ObeliskV6.Bridges.PairingCapSurgery.insertHeight h r v) ↔
    ObeliskV6.Bridges.PairingCapSurgery.AllHeights (ObeliskV6.Bridges.PairingCapSurgery.cap p r) h ∧
      v = h (ObeliskV6.Bridges.PairingCapSurgery.drop r (ObeliskV6.Bridges.PairingGram.partner p r))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.inserted_nonshared_iff

/--
info: 'ObeliskV6.Bridges.PairingCapSurgery.dropped_partner_opposite_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingCapSurgery.dropped_partner_opposite_parity

/--
info: ObeliskV6.Bridges.PairingCapSurgery.dropped_partner_opposite_parity (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  {r : Nat} (hr : r + 1 < List.length p) (hshared : ObeliskV6.Bridges.PairingGram.partner p r ≠ r + 1) :
  r % 2 ≠ ObeliskV6.Bridges.PairingCapSurgery.drop r (ObeliskV6.Bridges.PairingGram.partner p r) % 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingCapSurgery.dropped_partner_opposite_parity
