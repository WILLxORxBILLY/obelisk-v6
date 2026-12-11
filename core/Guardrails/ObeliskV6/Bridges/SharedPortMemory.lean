import ObeliskV6.Bridges.SharedPortMemory

/-! # Guard entries for `ObeliskV6.Bridges.SharedPortMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SharedPortMemory — `core/ObeliskV6/Bridges/SharedPortMemory.lean` -/

/--
info: def ObeliskV6.Bridges.SharedPortMemory.ap : ObeliskV6.Forms.Traceless.Traceless → Rat × Rat → Rat × Rat :=
fun (A : ObeliskV6.Forms.Traceless.Traceless) (v : Rat × Rat) => A.app v.fst v.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharedPortMemory.ap

/--
info: def ObeliskV6.Bridges.SharedPortMemory.hol : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → Rat × Rat → Rat × Rat :=
fun (A B : ObeliskV6.Forms.Traceless.Traceless) (v : Rat × Rat) =>
  ObeliskV6.Bridges.SharedPortMemory.ap A (ObeliskV6.Bridges.SharedPortMemory.ap B v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharedPortMemory.hol

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.ap_ap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.ap_ap

/--
info: ObeliskV6.Bridges.SharedPortMemory.ap_ap (A : ObeliskV6.Forms.Traceless.Traceless) (v : Rat × Rat) :
  ObeliskV6.Bridges.SharedPortMemory.ap A (ObeliskV6.Bridges.SharedPortMemory.ap A v) = (A.sq * v.fst, A.sq * v.snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.ap_ap

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.port_alone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.port_alone

/--
info: ObeliskV6.Bridges.SharedPortMemory.port_alone (A : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (v : Rat × Rat) : ObeliskV6.Bridges.SharedPortMemory.ap A (ObeliskV6.Bridges.SharedPortMemory.ap A v) = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.port_alone

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.comm_sq_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.comm_sq_trace

/--
info: ObeliskV6.Bridges.SharedPortMemory.comm_sq_trace (A B : ObeliskV6.Forms.Traceless.Traceless) :
  (A.comm B).sq = A.trMul B * A.trMul B - 4 * A.sq * B.sq
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.comm_sq_trace

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.hol_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.hol_split

/--
info: ObeliskV6.Bridges.SharedPortMemory.hol_split (A B : ObeliskV6.Forms.Traceless.Traceless) (v : Rat × Rat) :
  ObeliskV6.Bridges.SharedPortMemory.hol A B v =
    (A.trMul B / 2 * v.fst + (ObeliskV6.Bridges.SharedPortMemory.ap (A.comm B) v).fst / 2,
      A.trMul B / 2 * v.snd + (ObeliskV6.Bridges.SharedPortMemory.ap (A.comm B) v).snd / 2)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.hol_split

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.share_both_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.share_both_flat

/--
info: ObeliskV6.Bridges.SharedPortMemory.share_both_flat (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) (hc : A.comm B = ObeliskV6.Forms.Traceless.Traceless.zero) (v : Rat × Rat) :
  ObeliskV6.Bridges.SharedPortMemory.hol A B (ObeliskV6.Bridges.SharedPortMemory.hol A B v) = v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.share_both_flat

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.ap_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.ap_add_smul

/--
info: ObeliskV6.Bridges.SharedPortMemory.ap_add_smul (N : ObeliskV6.Forms.Traceless.Traceless) (v : Rat × Rat) (t : Rat) :
  ObeliskV6.Bridges.SharedPortMemory.ap N
      (v.fst + t * (ObeliskV6.Bridges.SharedPortMemory.ap N v).fst,
        v.snd + t * (ObeliskV6.Bridges.SharedPortMemory.ap N v).snd) =
    ((ObeliskV6.Bridges.SharedPortMemory.ap N v).fst + t * N.sq * v.fst,
      (ObeliskV6.Bridges.SharedPortMemory.ap N v).snd + t * N.sq * v.snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.ap_add_smul

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.share_one_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.share_one_square

/--
info: ObeliskV6.Bridges.SharedPortMemory.share_one_square (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) (hs : ObeliskV6.Forms.SharedPort.SharesOne A B) :
  A.trMul B / 2 * (A.trMul B / 2) = 1 ∧
    ∀ (v : Rat × Rat),
      ObeliskV6.Bridges.SharedPortMemory.hol A B (ObeliskV6.Bridges.SharedPortMemory.hol A B v) =
        (v.fst + A.trMul B / 2 * (ObeliskV6.Bridges.SharedPortMemory.ap (A.comm B) v).fst,
          v.snd + A.trMul B / 2 * (ObeliskV6.Bridges.SharedPortMemory.ap (A.comm B) v).snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.share_one_square

/--
info: def ObeliskV6.Bridges.SharedPortMemory.sq2 : ObeliskV6.Forms.Traceless.Traceless →
  ObeliskV6.Forms.Traceless.Traceless → Rat × Rat → Rat × Rat :=
fun (A B : ObeliskV6.Forms.Traceless.Traceless) (v : Rat × Rat) =>
  ObeliskV6.Bridges.SharedPortMemory.hol A B (ObeliskV6.Bridges.SharedPortMemory.hol A B v)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharedPortMemory.sq2

/--
info: def ObeliskV6.Bridges.SharedPortMemory.iter : (Rat × Rat → Rat × Rat) → Nat → Rat × Rat → Rat × Rat :=
fun (f : Rat × Rat → Rat × Rat) (x : Nat) (x_1 : Rat × Rat) =>
  Nat.brecOn (motive := fun (x : Nat) => Rat × Rat → Rat × Rat) x (ObeliskV6.Bridges.SharedPortMemory.iter._f f) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharedPortMemory.iter

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.share_one_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.share_one_iter

/--
info: ObeliskV6.Bridges.SharedPortMemory.share_one_iter (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) (hs : ObeliskV6.Forms.SharedPort.SharesOne A B) (v : Rat × Rat) (n : Nat) :
  ObeliskV6.Bridges.SharedPortMemory.iter (ObeliskV6.Bridges.SharedPortMemory.sq2 A B) n v =
    (v.fst + (↑n : Rat) * (A.trMul B / 2) * (ObeliskV6.Bridges.SharedPortMemory.ap (A.comm B) v).fst,
      v.snd + (↑n : Rat) * (A.trMul B / 2) * (ObeliskV6.Bridges.SharedPortMemory.ap (A.comm B) v).snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.share_one_iter

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.exists_moved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.exists_moved

/--
info: ObeliskV6.Bridges.SharedPortMemory.exists_moved (N : ObeliskV6.Forms.Traceless.Traceless)
  (hN : N ≠ ObeliskV6.Forms.Traceless.Traceless.zero) :
  ∃ (v : Rat × Rat), ObeliskV6.Bridges.SharedPortMemory.ap N v ≠ (0, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.exists_moved

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.port_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.port_scale

/--
info: ObeliskV6.Bridges.SharedPortMemory.port_scale (A : ObeliskV6.Forms.Traceless.Traceless) (u w u' w' : Rat)
  (hp : ObeliskV6.Forms.SharedPort.Port A u' w') (hs : u * w' - w * u' = 0) (hv : u ≠ 0 ∨ w ≠ 0) :
  ObeliskV6.Forms.SharedPort.Port A u w
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.port_scale

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.off_port_moved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.off_port_moved

/--
info: ObeliskV6.Bridges.SharedPortMemory.off_port_moved (A B : ObeliskV6.Forms.Traceless.Traceless)
  (hA : ObeliskV6.Forms.SharedPort.Exterior A) (hs : ObeliskV6.Forms.SharedPort.SharesOne A B) (u w : Rat)
  (hv : u ≠ 0 ∨ w ≠ 0) (hoff : ¬(ObeliskV6.Forms.SharedPort.Port A u w ∧ ObeliskV6.Forms.SharedPort.Port B u w)) :
  ObeliskV6.Bridges.SharedPortMemory.ap (A.comm B) (u, w) ≠ (0, 0)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.off_port_moved

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.on_port_still' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.on_port_still

/--
info: ObeliskV6.Bridges.SharedPortMemory.on_port_still (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) (hs : ObeliskV6.Forms.SharedPort.SharesOne A B) (u w : Rat)
  (pA : ObeliskV6.Forms.SharedPort.Port A u w) (pB : ObeliskV6.Forms.SharedPort.Port B u w) (n : Nat) :
  ObeliskV6.Bridges.SharedPortMemory.iter (ObeliskV6.Bridges.SharedPortMemory.sq2 A B) n (u, w) = (u, w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.on_port_still

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.share_one_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.share_one_unbounded

/--
info: ObeliskV6.Bridges.SharedPortMemory.share_one_unbounded (A B : ObeliskV6.Forms.Traceless.Traceless) (hA : A.sq = 1)
  (hB : B.sq = 1) (hs : ObeliskV6.Forms.SharedPort.SharesOne A B) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0)
  (hoff : ¬(ObeliskV6.Forms.SharedPort.Port A u w ∧ ObeliskV6.Forms.SharedPort.Port B u w)) (n m : Nat) :
  n ≠ m →
    ObeliskV6.Bridges.SharedPortMemory.iter (ObeliskV6.Bridges.SharedPortMemory.sq2 A B) n (u, w) ≠
      ObeliskV6.Bridges.SharedPortMemory.iter (ObeliskV6.Bridges.SharedPortMemory.sq2 A B) m (u, w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.share_one_unbounded

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.interior_no_common' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.interior_no_common

/--
info: ObeliskV6.Bridges.SharedPortMemory.interior_no_common (A B : ObeliskV6.Forms.Traceless.Traceless)
  (h : (A.comm B).sq < 0) (u w : Rat) : ¬(ObeliskV6.Forms.SharedPort.Port A u w ∧ ObeliskV6.Forms.SharedPort.Port B u w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.interior_no_common

/--
info: def ObeliskV6.Bridges.SharedPortMemory.loop : {α : Type} → (α → α) → (α → α) → α → α :=
fun {α : Type} (A B : α → α) (x : α) => A (B x)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharedPortMemory.loop

/--
info: def ObeliskV6.Bridges.SharedPortMemory.pow : {α : Type} → (α → α) → Nat → α → α :=
fun {α : Type} (H : α → α) (x : Nat) (x_1 : α) =>
  Nat.brecOn (motive := fun (x : Nat) => α → α) x (ObeliskV6.Bridges.SharedPortMemory.pow._f H) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharedPortMemory.pow

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.pow_add' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.pow_add

/--
info: ObeliskV6.Bridges.SharedPortMemory.pow_add {α : Type} (H : α → α) (n k : Nat) (x : α) :
  ObeliskV6.Bridges.SharedPortMemory.pow H (n + k) x =
    ObeliskV6.Bridges.SharedPortMemory.pow H n (ObeliskV6.Bridges.SharedPortMemory.pow H k x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.pow_add

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.pow_succ'' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.pow_succ'

/--
info: ObeliskV6.Bridges.SharedPortMemory.pow_succ' {α : Type} (H : α → α) (n : Nat) (x : α) :
  ObeliskV6.Bridges.SharedPortMemory.pow H (n + 1) x = ObeliskV6.Bridges.SharedPortMemory.pow H n (H x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.pow_succ'

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.conj_pow' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.conj_pow

/--
info: ObeliskV6.Bridges.SharedPortMemory.conj_pow {α : Type} (A B : α → α) (hA : ∀ (x : α), A (A x) = x)
  (hB : ∀ (x : α), B (B x) = x) (k : Nat) (x : α) :
  ObeliskV6.Bridges.SharedPortMemory.pow (ObeliskV6.Bridges.SharedPortMemory.loop A B) k
      (A (ObeliskV6.Bridges.SharedPortMemory.pow (ObeliskV6.Bridges.SharedPortMemory.loop A B) k x)) =
    A x
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.conj_pow

/--
info: def ObeliskV6.Bridges.SharedPortMemory.Orb : {α : Type} → (α → α) → (α → α) → Nat → α → α → Prop :=
fun {α : Type} (A B : α → α) (m : Nat) (v x : α) =>
  ∃ (k : Nat),
    k < m ∧
      (x = ObeliskV6.Bridges.SharedPortMemory.pow (ObeliskV6.Bridges.SharedPortMemory.loop A B) k v ∨
        x = ObeliskV6.Bridges.SharedPortMemory.pow (ObeliskV6.Bridges.SharedPortMemory.loop A B) k (A v))
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharedPortMemory.Orb

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.orbit_closed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.orbit_closed

/--
info: ObeliskV6.Bridges.SharedPortMemory.orbit_closed {α : Type} (A B : α → α) (hA : ∀ (x : α), A (A x) = x)
  (hB : ∀ (x : α), B (B x) = x) (m : Nat) (hm : 0 < m)
  (hH : ∀ (x : α), ObeliskV6.Bridges.SharedPortMemory.pow (ObeliskV6.Bridges.SharedPortMemory.loop A B) m x = x)
  (v : α) :
  ObeliskV6.Bridges.SharedPortMemory.Orb A B m v v ∧
    (∀ (x : α),
        ObeliskV6.Bridges.SharedPortMemory.Orb A B m v x → ObeliskV6.Bridges.SharedPortMemory.Orb A B m v (A x)) ∧
      ∀ (x : α), ObeliskV6.Bridges.SharedPortMemory.Orb A B m v x → ObeliskV6.Bridges.SharedPortMemory.Orb A B m v (B x)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.orbit_closed

/--
info: def ObeliskV6.Bridges.SharedPortMemory.diagA : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 1, b := 0, c := 0 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharedPortMemory.diagA

/--
info: def ObeliskV6.Bridges.SharedPortMemory.swapB : ObeliskV6.Forms.Traceless.Traceless :=
{ a := 0, b := 1, c := 1 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.SharedPortMemory.swapB

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.quarter_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.quarter_turn

/--
info: ObeliskV6.Bridges.SharedPortMemory.quarter_turn :
  ObeliskV6.Bridges.SharedPortMemory.diagA.sq = 1 ∧
    ObeliskV6.Bridges.SharedPortMemory.swapB.sq = 1 ∧
      (ObeliskV6.Bridges.SharedPortMemory.diagA.comm ObeliskV6.Bridges.SharedPortMemory.swapB).sq < 0 ∧
        (∀ (v : Rat × Rat),
            ObeliskV6.Bridges.SharedPortMemory.hol ObeliskV6.Bridges.SharedPortMemory.diagA
                ObeliskV6.Bridges.SharedPortMemory.swapB
                (ObeliskV6.Bridges.SharedPortMemory.hol ObeliskV6.Bridges.SharedPortMemory.diagA
                  ObeliskV6.Bridges.SharedPortMemory.swapB v) =
              (-v.fst, -v.snd)) ∧
          ∀ (v : Rat × Rat),
            ObeliskV6.Bridges.SharedPortMemory.pow
                (ObeliskV6.Bridges.SharedPortMemory.hol ObeliskV6.Bridges.SharedPortMemory.diagA
                  ObeliskV6.Bridges.SharedPortMemory.swapB)
                4 v =
              v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.quarter_turn

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.star_memoryless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.star_memoryless

/--
info: ObeliskV6.Bridges.SharedPortMemory.star_memoryless (b c d s : Obelisk.ExteriorField.Port Rat)
  (hb : Obelisk.ExteriorField.bracket b s ≠ 0) (hc : Obelisk.ExteriorField.bracket c s ≠ 0)
  (hd : Obelisk.ExteriorField.bracket d s ≠ 0) (v : Obelisk.ExteriorField.Port Rat) :
  ObeliskV6.Bridges.PortTransport.transport d s b
      (ObeliskV6.Bridges.PortTransport.transport c s d (ObeliskV6.Bridges.PortTransport.transport b s c v)) =
    v
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.star_memoryless

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.triangle_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.triangle_four

/--
info: ObeliskV6.Bridges.SharedPortMemory.triangle_four (a b c : Obelisk.ExteriorField.Port Rat)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  have H := ObeliskV6.Bridges.PortTransport.triangleHol a b c;
  H (H a) = ObeliskV6.Bridges.PortTransport.negP a ∧
    H (ObeliskV6.Bridges.PortTransport.negP a) = ObeliskV6.Bridges.PortTransport.negP (H a) ∧
      H (ObeliskV6.Bridges.PortTransport.negP (H a)) = a ∧
        a ≠ H a ∧
          a ≠ ObeliskV6.Bridges.PortTransport.negP a ∧
            a ≠ ObeliskV6.Bridges.PortTransport.negP (H a) ∧
              H a ≠ ObeliskV6.Bridges.PortTransport.negP a ∧
                H a ≠ ObeliskV6.Bridges.PortTransport.negP (H a) ∧
                  ObeliskV6.Bridges.PortTransport.negP a ≠ ObeliskV6.Bridges.PortTransport.negP (H a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.triangle_four

/--
info: 'ObeliskV6.Bridges.SharedPortMemory.triangle_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SharedPortMemory.triangle_lines

/--
info: ObeliskV6.Bridges.SharedPortMemory.triangle_lines (a b c : Obelisk.ExteriorField.Port Rat)
  (hab : Obelisk.ExteriorField.bracket a b ≠ 0) (hbc : Obelisk.ExteriorField.bracket b c ≠ 0)
  (hca : Obelisk.ExteriorField.bracket c a ≠ 0) :
  Obelisk.ExteriorField.bracket (ObeliskV6.Bridges.PortTransport.triangleHol a b c a) a ≠ 0 ∧
    ObeliskV6.Bridges.PortTransport.triangleHol a b c (ObeliskV6.Bridges.PortTransport.triangleHol a b c a) =
      ObeliskV6.Bridges.PortTransport.negP a
-/
#guard_msgs in
#check ObeliskV6.Bridges.SharedPortMemory.triangle_lines
