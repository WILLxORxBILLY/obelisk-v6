import ObeliskV6.Forms.VonStaudt

/-! # Guard entries for `ObeliskV6.Forms.VonStaudt`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Forms.VonStaudt — `core/ObeliskV6/Forms/VonStaudt.lean` -/

/--
info: def ObeliskV6.Forms.VonStaudt.H : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat → Prop :=
fun (p q r s : Rat × Rat) =>
  ObeliskV6.Forms.HarmonicQuadruple.bracket p r * ObeliskV6.Forms.HarmonicQuadruple.bracket q s +
      ObeliskV6.Forms.HarmonicQuadruple.bracket p s * ObeliskV6.Forms.HarmonicQuadruple.bracket q r =
    0
-/
#guard_msgs in
#print ObeliskV6.Forms.VonStaudt.H

/--
info: 'ObeliskV6.Forms.VonStaudt.H_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.H_map

/--
info: ObeliskV6.Forms.VonStaudt.H_map (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (p q r s : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Forms.HarmonicResponse.act g p)
          (ObeliskV6.Forms.HarmonicResponse.act g r) *
        ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Forms.HarmonicResponse.act g q)
          (ObeliskV6.Forms.HarmonicResponse.act g s) +
      ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Forms.HarmonicResponse.act g p)
          (ObeliskV6.Forms.HarmonicResponse.act g s) *
        ObeliskV6.Forms.HarmonicQuadruple.bracket (ObeliskV6.Forms.HarmonicResponse.act g q)
          (ObeliskV6.Forms.HarmonicResponse.act g r) =
    ObeliskV6.Forms.HarmonicQuadruple.det g * ObeliskV6.Forms.HarmonicQuadruple.det g *
      (ObeliskV6.Forms.HarmonicQuadruple.bracket p r * ObeliskV6.Forms.HarmonicQuadruple.bracket q s +
        ObeliskV6.Forms.HarmonicQuadruple.bracket p s * ObeliskV6.Forms.HarmonicQuadruple.bracket q r)
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.H_map

/--
info: 'ObeliskV6.Forms.VonStaudt.H_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.H_symm

/--
info: ObeliskV6.Forms.VonStaudt.H_symm (p q r s : Rat × Rat) :
  ObeliskV6.Forms.VonStaudt.H p q r s ↔ ObeliskV6.Forms.VonStaudt.H q p r s
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.H_symm

/--
info: 'ObeliskV6.Forms.VonStaudt.H_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.H_swap

/--
info: ObeliskV6.Forms.VonStaudt.H_swap (p q r s : Rat × Rat) :
  ObeliskV6.Forms.VonStaudt.H p q r s ↔ ObeliskV6.Forms.VonStaudt.H r s p q
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.H_swap

/--
info: 'ObeliskV6.Forms.VonStaudt.H_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.H_scale

/--
info: ObeliskV6.Forms.VonStaudt.H_scale (p p' q r s : Rat × Rat) (hp : ObeliskV6.Forms.HarmonicResponse.NZ p)
  (hs : ObeliskV6.Forms.BinaryForm.Same p.fst p.snd p'.fst p'.snd) (hp' : ObeliskV6.Forms.HarmonicResponse.NZ p') :
  ObeliskV6.Forms.VonStaudt.H p q r s ↔ ObeliskV6.Forms.VonStaudt.H p' q r s
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.H_scale

/--
info: 'ObeliskV6.Forms.VonStaudt.nz_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.nz_inf

/--
info: ObeliskV6.Forms.VonStaudt.nz_inf : ObeliskV6.Forms.HarmonicResponse.NZ ObeliskV6.Forms.HarmonicResponse.infP
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.nz_inf

/--
info: 'ObeliskV6.Forms.VonStaudt.H_replace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.H_replace

/--
info: ObeliskV6.Forms.VonStaudt.H_replace (p q r s p' q' r' s' : Rat × Rat) (hp : ObeliskV6.Forms.HarmonicResponse.NZ p)
  (hq : ObeliskV6.Forms.HarmonicResponse.NZ q) (hr : ObeliskV6.Forms.HarmonicResponse.NZ r)
  (hs : ObeliskV6.Forms.HarmonicResponse.NZ s) (hp' : ObeliskV6.Forms.HarmonicResponse.NZ p')
  (hq' : ObeliskV6.Forms.HarmonicResponse.NZ q') (hr' : ObeliskV6.Forms.HarmonicResponse.NZ r')
  (hs' : ObeliskV6.Forms.HarmonicResponse.NZ s') (ep : ObeliskV6.Forms.BinaryForm.Same p.fst p.snd p'.fst p'.snd)
  (eq : ObeliskV6.Forms.BinaryForm.Same q.fst q.snd q'.fst q'.snd)
  (er : ObeliskV6.Forms.BinaryForm.Same r.fst r.snd r'.fst r'.snd)
  (es : ObeliskV6.Forms.BinaryForm.Same s.fst s.snd s'.fst s'.snd) (h : ObeliskV6.Forms.VonStaudt.H p q r s) :
  ObeliskV6.Forms.VonStaudt.H p' q' r' s'
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.H_replace

/--
info: structure ObeliskV6.Forms.VonStaudt.Harmonic (f : Rat × Rat → Rat × Rat) : Prop
number of parameters: 1
fields:
  ObeliskV6.Forms.VonStaudt.Harmonic.nz : ∀ (x : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ x → ObeliskV6.Forms.HarmonicResponse.NZ (f x)
  ObeliskV6.Forms.VonStaudt.Harmonic.lines : ∀ (x y : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ x →
        ObeliskV6.Forms.HarmonicResponse.NZ y →
          ObeliskV6.Forms.BinaryForm.Same x.fst x.snd y.fst y.snd →
            ObeliskV6.Forms.BinaryForm.Same (f x).fst (f x).snd (f y).fst (f y).snd
  ObeliskV6.Forms.VonStaudt.Harmonic.inj : ∀ (x y : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ x →
        ObeliskV6.Forms.HarmonicResponse.NZ y →
          ObeliskV6.Forms.BinaryForm.Same (f x).fst (f x).snd (f y).fst (f y).snd →
            ObeliskV6.Forms.BinaryForm.Same x.fst x.snd y.fst y.snd
  ObeliskV6.Forms.VonStaudt.Harmonic.keeps : ∀ (p q r s : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ p →
        ObeliskV6.Forms.HarmonicResponse.NZ q →
          ObeliskV6.Forms.HarmonicResponse.NZ r →
            ObeliskV6.Forms.HarmonicResponse.NZ s →
              ObeliskV6.Forms.VonStaudt.H p q r s → ObeliskV6.Forms.VonStaudt.H (f p) (f q) (f r) (f s)
constructor:
  ObeliskV6.Forms.VonStaudt.Harmonic.mk {f : Rat × Rat → Rat × Rat}
    (nz : ∀ (x : Rat × Rat), ObeliskV6.Forms.HarmonicResponse.NZ x → ObeliskV6.Forms.HarmonicResponse.NZ (f x))
    (lines :
      ∀ (x y : Rat × Rat),
        ObeliskV6.Forms.HarmonicResponse.NZ x →
          ObeliskV6.Forms.HarmonicResponse.NZ y →
            ObeliskV6.Forms.BinaryForm.Same x.fst x.snd y.fst y.snd →
              ObeliskV6.Forms.BinaryForm.Same (f x).fst (f x).snd (f y).fst (f y).snd)
    (inj :
      ∀ (x y : Rat × Rat),
        ObeliskV6.Forms.HarmonicResponse.NZ x →
          ObeliskV6.Forms.HarmonicResponse.NZ y →
            ObeliskV6.Forms.BinaryForm.Same (f x).fst (f x).snd (f y).fst (f y).snd →
              ObeliskV6.Forms.BinaryForm.Same x.fst x.snd y.fst y.snd)
    (keeps :
      ∀ (p q r s : Rat × Rat),
        ObeliskV6.Forms.HarmonicResponse.NZ p →
          ObeliskV6.Forms.HarmonicResponse.NZ q →
            ObeliskV6.Forms.HarmonicResponse.NZ r →
              ObeliskV6.Forms.HarmonicResponse.NZ s →
                ObeliskV6.Forms.VonStaudt.H p q r s → ObeliskV6.Forms.VonStaudt.H (f p) (f q) (f r) (f s)) :
    ObeliskV6.Forms.VonStaudt.Harmonic f
-/
#guard_msgs in
#print ObeliskV6.Forms.VonStaudt.Harmonic

/--
info: def ObeliskV6.Forms.VonStaudt.pt : Rat → Rat × Rat :=
fun (t : Rat) => (t, 1)
-/
#guard_msgs in
#print ObeliskV6.Forms.VonStaudt.pt

/--
info: 'ObeliskV6.Forms.VonStaudt.nz_pt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.nz_pt

/--
info: ObeliskV6.Forms.VonStaudt.nz_pt (t : Rat) : ObeliskV6.Forms.HarmonicResponse.NZ (ObeliskV6.Forms.VonStaudt.pt t)
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.nz_pt

/--
info: 'ObeliskV6.Forms.VonStaudt.H_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.H_mid

/--
info: ObeliskV6.Forms.VonStaudt.H_mid (a x : Rat) :
  ObeliskV6.Forms.VonStaudt.H ObeliskV6.Forms.HarmonicResponse.infP (ObeliskV6.Forms.VonStaudt.pt a)
    (ObeliskV6.Forms.VonStaudt.pt x) (ObeliskV6.Forms.VonStaudt.pt (2 * a - x))
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.H_mid

/--
info: 'ObeliskV6.Forms.VonStaudt.same_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.same_pt

/--
info: ObeliskV6.Forms.VonStaudt.same_pt (v : Rat × Rat) (hw : v.snd ≠ 0) :
  ObeliskV6.Forms.BinaryForm.Same v.fst v.snd (ObeliskV6.Forms.VonStaudt.pt (v.fst / v.snd)).fst
    (ObeliskV6.Forms.VonStaudt.pt (v.fst / v.snd)).snd
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.same_pt

/--
info: def ObeliskV6.Forms.VonStaudt.phi : (Rat × Rat → Rat × Rat) → Rat → Rat :=
fun (f : Rat × Rat → Rat × Rat) (t : Rat) =>
  (f (ObeliskV6.Forms.VonStaudt.pt t)).fst / (f (ObeliskV6.Forms.VonStaudt.pt t)).snd
-/
#guard_msgs in
#print ObeliskV6.Forms.VonStaudt.phi

/--
info: 'ObeliskV6.Forms.VonStaudt.finite_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.finite_image

/--
info: ObeliskV6.Forms.VonStaudt.finite_image (f : Rat × Rat → Rat × Rat) (hf : ObeliskV6.Forms.VonStaudt.Harmonic f)
  (hinf :
    ObeliskV6.Forms.BinaryForm.Same (f ObeliskV6.Forms.HarmonicResponse.infP).fst
      (f ObeliskV6.Forms.HarmonicResponse.infP).snd 1 0)
  (t : Rat) : (f (ObeliskV6.Forms.VonStaudt.pt t)).snd ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.finite_image

/--
info: 'ObeliskV6.Forms.VonStaudt.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.midpoint

/--
info: ObeliskV6.Forms.VonStaudt.midpoint (f : Rat × Rat → Rat × Rat) (hf : ObeliskV6.Forms.VonStaudt.Harmonic f)
  (hinf :
    ObeliskV6.Forms.BinaryForm.Same (f ObeliskV6.Forms.HarmonicResponse.infP).fst
      (f ObeliskV6.Forms.HarmonicResponse.infP).snd 1 0)
  (a x : Rat) :
  ObeliskV6.Forms.VonStaudt.phi f (2 * a - x) =
    2 * ObeliskV6.Forms.VonStaudt.phi f a - ObeliskV6.Forms.VonStaudt.phi f x
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.midpoint

/--
info: 'ObeliskV6.Forms.VonStaudt.additive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.additive

/--
info: ObeliskV6.Forms.VonStaudt.additive (f : Rat × Rat → Rat × Rat) (hf : ObeliskV6.Forms.VonStaudt.Harmonic f)
  (hinf :
    ObeliskV6.Forms.BinaryForm.Same (f ObeliskV6.Forms.HarmonicResponse.infP).fst
      (f ObeliskV6.Forms.HarmonicResponse.infP).snd 1 0)
  (h0 : ObeliskV6.Forms.VonStaudt.phi f 0 = 0) (x y : Rat) :
  ObeliskV6.Forms.VonStaudt.phi f (x + y) = ObeliskV6.Forms.VonStaudt.phi f x + ObeliskV6.Forms.VonStaudt.phi f y
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.additive

/--
info: 'ObeliskV6.Forms.VonStaudt.nat_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.nat_mul

/--
info: ObeliskV6.Forms.VonStaudt.nat_mul (φ : Rat → Rat) (hadd : ∀ (x y : Rat), φ (x + y) = φ x + φ y) (h0 : φ 0 = 0) (n : Nat)
  (t : Rat) : φ ((↑n : Rat) * t) = (↑n : Rat) * φ t
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.nat_mul

/--
info: 'ObeliskV6.Forms.VonStaudt.fixes_rationals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.fixes_rationals

/--
info: ObeliskV6.Forms.VonStaudt.fixes_rationals (φ : Rat → Rat) (hadd : ∀ (x y : Rat), φ (x + y) = φ x + φ y) (h0 : φ 0 = 0)
  (h1 : φ 1 = 1) (q : Rat) : φ q = q
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.fixes_rationals

/--
info: def ObeliskV6.Forms.VonStaudt.frameMap : Rat × Rat → Rat × Rat → Rat × Rat → ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (p q r : Rat × Rat) =>
  { a := ObeliskV6.Forms.HarmonicQuadruple.bracket p r / ObeliskV6.Forms.HarmonicQuadruple.bracket p q * q.fst,
    b := ObeliskV6.Forms.HarmonicQuadruple.bracket r q / ObeliskV6.Forms.HarmonicQuadruple.bracket p q * p.fst,
    c := ObeliskV6.Forms.HarmonicQuadruple.bracket p r / ObeliskV6.Forms.HarmonicQuadruple.bracket p q * q.snd,
    d := ObeliskV6.Forms.HarmonicQuadruple.bracket r q / ObeliskV6.Forms.HarmonicQuadruple.bracket p q * p.snd }
-/
#guard_msgs in
#print ObeliskV6.Forms.VonStaudt.frameMap

/--
info: def ObeliskV6.Forms.VonStaudt.adj : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat →
  ObeliskV6.Forms.HarmonicQuadruple.M2 Rat :=
fun (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) => { a := g.d, b := -g.b, c := -g.c, d := g.a }
-/
#guard_msgs in
#print ObeliskV6.Forms.VonStaudt.adj

/--
info: 'ObeliskV6.Forms.VonStaudt.adj_act' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.adj_act

/--
info: ObeliskV6.Forms.VonStaudt.adj_act (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (v : Rat × Rat) :
  ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.VonStaudt.adj g) (ObeliskV6.Forms.HarmonicResponse.act g v) =
    (ObeliskV6.Forms.HarmonicQuadruple.det g * v.fst, ObeliskV6.Forms.HarmonicQuadruple.det g * v.snd)
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.adj_act

/--
info: 'ObeliskV6.Forms.VonStaudt.act_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.act_adj

/--
info: ObeliskV6.Forms.VonStaudt.act_adj (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (v : Rat × Rat) :
  ObeliskV6.Forms.HarmonicResponse.act g (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.VonStaudt.adj g) v) =
    (ObeliskV6.Forms.HarmonicQuadruple.det g * v.fst, ObeliskV6.Forms.HarmonicQuadruple.det g * v.snd)
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.act_adj

/--
info: 'ObeliskV6.Forms.VonStaudt.det_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.det_adj

/--
info: ObeliskV6.Forms.VonStaudt.det_adj (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Forms.VonStaudt.adj g) = ObeliskV6.Forms.HarmonicQuadruple.det g
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.det_adj

/--
info: 'ObeliskV6.Forms.VonStaudt.frame_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.frame_det

/--
info: ObeliskV6.Forms.VonStaudt.frame_det (p q r : Rat × Rat) (hpq : ObeliskV6.Forms.HarmonicQuadruple.bracket p q ≠ 0)
  (hpr : ObeliskV6.Forms.HarmonicQuadruple.bracket p r ≠ 0) (hrq : ObeliskV6.Forms.HarmonicQuadruple.bracket r q ≠ 0) :
  ObeliskV6.Forms.HarmonicQuadruple.det (ObeliskV6.Forms.VonStaudt.frameMap p q r) ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.frame_det

/--
info: 'ObeliskV6.Forms.VonStaudt.frame_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.frame_zero

/--
info: ObeliskV6.Forms.VonStaudt.frame_zero (p q r : Rat × Rat) :
  ObeliskV6.Forms.BinaryForm.Same
    (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.VonStaudt.frameMap p q r)
        ObeliskV6.Forms.HarmonicResponse.zeroP).fst
    (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.VonStaudt.frameMap p q r)
        ObeliskV6.Forms.HarmonicResponse.zeroP).snd
    p.fst p.snd
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.frame_zero

/--
info: 'ObeliskV6.Forms.VonStaudt.frame_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.frame_inf

/--
info: ObeliskV6.Forms.VonStaudt.frame_inf (p q r : Rat × Rat) :
  ObeliskV6.Forms.BinaryForm.Same
    (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.VonStaudt.frameMap p q r)
        ObeliskV6.Forms.HarmonicResponse.infP).fst
    (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.VonStaudt.frameMap p q r)
        ObeliskV6.Forms.HarmonicResponse.infP).snd
    q.fst q.snd
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.frame_inf

/--
info: 'ObeliskV6.Forms.VonStaudt.frame_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.frame_one

/--
info: ObeliskV6.Forms.VonStaudt.frame_one (p q r : Rat × Rat) (hpq : ObeliskV6.Forms.HarmonicQuadruple.bracket p q ≠ 0) :
  ObeliskV6.Forms.BinaryForm.Same
    (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.VonStaudt.frameMap p q r)
        ObeliskV6.Forms.HarmonicResponse.oneP).fst
    (ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.VonStaudt.frameMap p q r)
        ObeliskV6.Forms.HarmonicResponse.oneP).snd
    r.fst r.snd
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.frame_one

/--
info: 'ObeliskV6.Forms.VonStaudt.act_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.act_same

/--
info: ObeliskV6.Forms.VonStaudt.act_same (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat) (a b : Rat × Rat)
  (h : ObeliskV6.Forms.BinaryForm.Same a.fst a.snd b.fst b.snd) :
  ObeliskV6.Forms.BinaryForm.Same (ObeliskV6.Forms.HarmonicResponse.act g a).fst
    (ObeliskV6.Forms.HarmonicResponse.act g a).snd (ObeliskV6.Forms.HarmonicResponse.act g b).fst
    (ObeliskV6.Forms.HarmonicResponse.act g b).snd
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.act_same

/--
info: 'ObeliskV6.Forms.VonStaudt.act_same_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.act_same_inv

/--
info: ObeliskV6.Forms.VonStaudt.act_same_inv (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hg : ObeliskV6.Forms.HarmonicQuadruple.det g ≠ 0) (a b : Rat × Rat)
  (h :
    ObeliskV6.Forms.BinaryForm.Same (ObeliskV6.Forms.HarmonicResponse.act g a).fst
      (ObeliskV6.Forms.HarmonicResponse.act g a).snd (ObeliskV6.Forms.HarmonicResponse.act g b).fst
      (ObeliskV6.Forms.HarmonicResponse.act g b).snd) :
  ObeliskV6.Forms.BinaryForm.Same a.fst a.snd b.fst b.snd
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.act_same_inv

/--
info: 'ObeliskV6.Forms.VonStaudt.act_nz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.act_nz

/--
info: ObeliskV6.Forms.VonStaudt.act_nz (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat)
  (hg : ObeliskV6.Forms.HarmonicQuadruple.det g ≠ 0) (a : Rat × Rat) (ha : ObeliskV6.Forms.HarmonicResponse.NZ a) :
  ObeliskV6.Forms.HarmonicResponse.NZ (ObeliskV6.Forms.HarmonicResponse.act g a)
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.act_nz

/--
info: 'ObeliskV6.Forms.VonStaudt.scaled_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.scaled_same

/--
info: ObeliskV6.Forms.VonStaudt.scaled_same (c : Rat) (v : Rat × Rat) :
  ObeliskV6.Forms.BinaryForm.Same (c * v.fst) (c * v.snd) v.fst v.snd
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.scaled_same

/--
info: 'ObeliskV6.Forms.VonStaudt.same_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.same_symm

/--
info: ObeliskV6.Forms.VonStaudt.same_symm (a b : Rat × Rat) (h : ObeliskV6.Forms.BinaryForm.Same a.fst a.snd b.fst b.snd) :
  ObeliskV6.Forms.BinaryForm.Same b.fst b.snd a.fst a.snd
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.same_symm

/--
info: 'ObeliskV6.Forms.VonStaudt.nz_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.nz_zero

/--
info: ObeliskV6.Forms.VonStaudt.nz_zero : ObeliskV6.Forms.HarmonicResponse.NZ ObeliskV6.Forms.HarmonicResponse.zeroP
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.nz_zero

/--
info: 'ObeliskV6.Forms.VonStaudt.nz_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.nz_one

/--
info: ObeliskV6.Forms.VonStaudt.nz_one : ObeliskV6.Forms.HarmonicResponse.NZ ObeliskV6.Forms.HarmonicResponse.oneP
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.nz_one

/--
info: 'ObeliskV6.Forms.VonStaudt.von_staudt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.von_staudt

/--
info: ObeliskV6.Forms.VonStaudt.von_staudt (f : Rat × Rat → Rat × Rat) (hf : ObeliskV6.Forms.VonStaudt.Harmonic f) :
  ∃ (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat),
    ObeliskV6.Forms.HarmonicQuadruple.det g ≠ 0 ∧
      ∀ (x : Rat × Rat),
        ObeliskV6.Forms.HarmonicResponse.NZ x →
          ObeliskV6.Forms.BinaryForm.Same (f x).fst (f x).snd (ObeliskV6.Forms.HarmonicResponse.act g x).fst
            (ObeliskV6.Forms.HarmonicResponse.act g x).snd
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.von_staudt

/--
info: def ObeliskV6.Forms.VonStaudt.swap23 : Rat × Rat → Rat × Rat :=
fun (x : Rat × Rat) =>
  if x.snd ≠ 0 ∧ x.fst / x.snd = 2 then ObeliskV6.Forms.VonStaudt.pt 3
  else if x.snd ≠ 0 ∧ x.fst / x.snd = 3 then ObeliskV6.Forms.VonStaudt.pt 2 else x
-/
#guard_msgs in
#print ObeliskV6.Forms.VonStaudt.swap23

/--
info: 'ObeliskV6.Forms.VonStaudt.incidence_not_enough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Forms.VonStaudt.incidence_not_enough

/--
info: ObeliskV6.Forms.VonStaudt.incidence_not_enough :
  ObeliskV6.Forms.VonStaudt.H ObeliskV6.Forms.HarmonicResponse.infP (ObeliskV6.Forms.VonStaudt.pt 1)
      (ObeliskV6.Forms.VonStaudt.pt 0) (ObeliskV6.Forms.VonStaudt.pt 2) ∧
    ¬ObeliskV6.Forms.VonStaudt.H (ObeliskV6.Forms.VonStaudt.swap23 ObeliskV6.Forms.HarmonicResponse.infP)
        (ObeliskV6.Forms.VonStaudt.swap23 (ObeliskV6.Forms.VonStaudt.pt 1))
        (ObeliskV6.Forms.VonStaudt.swap23 (ObeliskV6.Forms.VonStaudt.pt 0))
        (ObeliskV6.Forms.VonStaudt.swap23 (ObeliskV6.Forms.VonStaudt.pt 2))
-/
#guard_msgs in
#check ObeliskV6.Forms.VonStaudt.incidence_not_enough
