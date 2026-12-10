import ObeliskV6.Bridges.Majority

/-! # Guard entries for `ObeliskV6.Bridges.Majority`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Majority — `core/ObeliskV6/Bridges/Majority.lean` -/

/--
info: def ObeliskV6.Bridges.Majority.dirOf : Rat × Rat → Rat × Rat → Rat × Rat → Rat → Rat × Rat :=
fun (p q r : Rat × Rat) (u : Rat) =>
  ObeliskV6.Forms.HarmonicResponse.act (ObeliskV6.Forms.VonStaudt.frameMap p q r) (u, 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.Majority.dirOf

/--
info: def ObeliskV6.Bridges.Majority.Distinct : Rat × Rat → Rat × Rat → Rat × Rat → Prop :=
fun (p q r : Rat × Rat) =>
  ObeliskV6.Forms.HarmonicQuadruple.bracket p q ≠ 0 ∧
    ObeliskV6.Forms.HarmonicQuadruple.bracket p r ≠ 0 ∧ ObeliskV6.Forms.HarmonicQuadruple.bracket r q ≠ 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Majority.Distinct

/--
info: def ObeliskV6.Bridges.Majority.BelowOneBit : (Rat × Rat →
    Rat × Rat → Rat × Rat → ObeliskV6.Bridges.Information.OneBit.Law) →
  Prop :=
fun (L : Rat × Rat → Rat × Rat → Rat × Rat → ObeliskV6.Bridges.Information.OneBit.Law) =>
  ∀ (p q r : Rat × Rat),
    ObeliskV6.Bridges.Majority.Distinct p q r → (L p q r).Symmetric ∧ 1 / 2 < (L p q r).C ∧ (L p q r).w 1 ≤ 1 / 2
-/
#guard_msgs in
#print ObeliskV6.Bridges.Majority.BelowOneBit

/--
info: 'ObeliskV6.Bridges.Majority.minus_one_is_respond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Majority.minus_one_is_respond

/--
info: ObeliskV6.Bridges.Majority.minus_one_is_respond (p q r : Rat × Rat) (hd : ObeliskV6.Bridges.Majority.Distinct p q r) :
  ObeliskV6.Forms.BinaryForm.Same (ObeliskV6.Bridges.Majority.dirOf p q r (-1)).fst
    (ObeliskV6.Bridges.Majority.dirOf p q r (-1)).snd (ObeliskV6.Forms.HarmonicResponse.respond p q r).fst
    (ObeliskV6.Forms.HarmonicResponse.respond p q r).snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.Majority.minus_one_is_respond

/--
info: 'ObeliskV6.Bridges.Majority.majority_is_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Majority.majority_is_harmonic

/--
info: ObeliskV6.Bridges.Majority.majority_is_harmonic
  (L : Rat × Rat → Rat × Rat → Rat × Rat → ObeliskV6.Bridges.Information.OneBit.Law)
  (hL : ObeliskV6.Bridges.Majority.BelowOneBit L) (p q r : Rat × Rat) (hd : ObeliskV6.Bridges.Majority.Distinct p q r)
  (u : Rat) (hu : 1 / 2 < (L p q r).w u) :
  u = -1 ∧
    ObeliskV6.Forms.BinaryForm.Same (ObeliskV6.Bridges.Majority.dirOf p q r u).fst
      (ObeliskV6.Bridges.Majority.dirOf p q r u).snd (ObeliskV6.Forms.HarmonicResponse.respond p q r).fst
      (ObeliskV6.Forms.HarmonicResponse.respond p q r).snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.Majority.majority_is_harmonic

/--
info: 'ObeliskV6.Bridges.Majority.H_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Majority.H_linear

/--
info: ObeliskV6.Bridges.Majority.H_linear (p q r s : Rat × Rat) :
  ObeliskV6.Forms.HarmonicQuadruple.bracket p r * ObeliskV6.Forms.HarmonicQuadruple.bracket q s +
      ObeliskV6.Forms.HarmonicQuadruple.bracket p s * ObeliskV6.Forms.HarmonicQuadruple.bracket q r =
    ObeliskV6.Forms.HarmonicQuadruple.bracket
      (ObeliskV6.Forms.HarmonicQuadruple.bracket p r * q.fst + ObeliskV6.Forms.HarmonicQuadruple.bracket q r * p.fst,
        ObeliskV6.Forms.HarmonicQuadruple.bracket p r * q.snd + ObeliskV6.Forms.HarmonicQuadruple.bracket q r * p.snd)
      s
-/
#guard_msgs in
#check ObeliskV6.Bridges.Majority.H_linear

/--
info: 'ObeliskV6.Bridges.Majority.harmonic_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Majority.harmonic_unique

/--
info: ObeliskV6.Bridges.Majority.harmonic_unique (p q r s s' : Rat × Rat) (hd : ObeliskV6.Bridges.Majority.Distinct p q r)
  (hs : ObeliskV6.Forms.HarmonicResponse.NZ s) (hs' : ObeliskV6.Forms.HarmonicResponse.NZ s')
  (h : ObeliskV6.Forms.VonStaudt.H p q r s) (h' : ObeliskV6.Forms.VonStaudt.H p q r s') :
  ObeliskV6.Forms.BinaryForm.Same s.fst s.snd s'.fst s'.snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.Majority.harmonic_unique

/--
info: 'ObeliskV6.Bridges.Majority.respond_nz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Majority.respond_nz

/--
info: ObeliskV6.Bridges.Majority.respond_nz (p q r : Rat × Rat) (hd : ObeliskV6.Bridges.Majority.Distinct p q r) :
  ObeliskV6.Forms.HarmonicResponse.NZ (ObeliskV6.Forms.HarmonicResponse.respond p q r)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Majority.respond_nz

/--
info: 'ObeliskV6.Bridges.Majority.H_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Majority.H_self

/--
info: ObeliskV6.Bridges.Majority.H_self (p q : Rat × Rat) : ObeliskV6.Forms.VonStaudt.H p q p p
-/
#guard_msgs in
#check ObeliskV6.Bridges.Majority.H_self

/--
info: 'ObeliskV6.Bridges.Majority.H_self'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Majority.H_self'

/--
info: ObeliskV6.Bridges.Majority.H_self' (p q : Rat × Rat) : ObeliskV6.Forms.VonStaudt.H p q q q
-/
#guard_msgs in
#check ObeliskV6.Bridges.Majority.H_self'

/--
info: 'ObeliskV6.Bridges.Majority.keeps_of_conjugates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Majority.keeps_of_conjugates

/--
info: ObeliskV6.Bridges.Majority.keeps_of_conjugates (F : Rat × Rat → Rat × Rat)
  (nz : ∀ (x : Rat × Rat), ObeliskV6.Forms.HarmonicResponse.NZ x → ObeliskV6.Forms.HarmonicResponse.NZ (F x))
  (lines :
    ∀ (x y : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ x →
        ObeliskV6.Forms.HarmonicResponse.NZ y →
          ObeliskV6.Forms.BinaryForm.Same x.fst x.snd y.fst y.snd →
            ObeliskV6.Forms.BinaryForm.Same (F x).fst (F x).snd (F y).fst (F y).snd)
  (inj :
    ∀ (x y : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ x →
        ObeliskV6.Forms.HarmonicResponse.NZ y →
          ObeliskV6.Forms.BinaryForm.Same (F x).fst (F x).snd (F y).fst (F y).snd →
            ObeliskV6.Forms.BinaryForm.Same x.fst x.snd y.fst y.snd)
  (conj :
    ∀ (p q r : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ p →
        ObeliskV6.Forms.HarmonicResponse.NZ q →
          ObeliskV6.Forms.HarmonicResponse.NZ r →
            ObeliskV6.Bridges.Majority.Distinct p q r →
              ObeliskV6.Forms.BinaryForm.Same (F (ObeliskV6.Forms.HarmonicResponse.respond p q r)).fst
                (F (ObeliskV6.Forms.HarmonicResponse.respond p q r)).snd
                (ObeliskV6.Forms.HarmonicResponse.respond (F p) (F q) (F r)).fst
                (ObeliskV6.Forms.HarmonicResponse.respond (F p) (F q) (F r)).snd)
  (p q r s : Rat × Rat) (hp : ObeliskV6.Forms.HarmonicResponse.NZ p) (hq : ObeliskV6.Forms.HarmonicResponse.NZ q)
  (hr : ObeliskV6.Forms.HarmonicResponse.NZ r) (hs : ObeliskV6.Forms.HarmonicResponse.NZ s)
  (h : ObeliskV6.Forms.VonStaudt.H p q r s) : ObeliskV6.Forms.VonStaudt.H (F p) (F q) (F r) (F s)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Majority.keeps_of_conjugates

/--
info: 'ObeliskV6.Bridges.Majority.majority_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Majority.majority_theorem

/--
info: ObeliskV6.Bridges.Majority.majority_theorem
  (L L' : Rat × Rat → Rat × Rat → Rat × Rat → ObeliskV6.Bridges.Information.OneBit.Law)
  (hL : ObeliskV6.Bridges.Majority.BelowOneBit L) (hL' : ObeliskV6.Bridges.Majority.BelowOneBit L')
  (F : Rat × Rat → Rat × Rat)
  (nz : ∀ (x : Rat × Rat), ObeliskV6.Forms.HarmonicResponse.NZ x → ObeliskV6.Forms.HarmonicResponse.NZ (F x))
  (lines :
    ∀ (x y : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ x →
        ObeliskV6.Forms.HarmonicResponse.NZ y →
          ObeliskV6.Forms.BinaryForm.Same x.fst x.snd y.fst y.snd →
            ObeliskV6.Forms.BinaryForm.Same (F x).fst (F x).snd (F y).fst (F y).snd)
  (inj :
    ∀ (x y : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ x →
        ObeliskV6.Forms.HarmonicResponse.NZ y →
          ObeliskV6.Forms.BinaryForm.Same (F x).fst (F x).snd (F y).fst (F y).snd →
            ObeliskV6.Forms.BinaryForm.Same x.fst x.snd y.fst y.snd)
  (carries :
    ∀ (p q r : Rat × Rat),
      ObeliskV6.Forms.HarmonicResponse.NZ p →
        ObeliskV6.Forms.HarmonicResponse.NZ q →
          ObeliskV6.Forms.HarmonicResponse.NZ r →
            ObeliskV6.Bridges.Majority.Distinct p q r →
              ∀ (u u' : Rat),
                1 / 2 < (L p q r).w u →
                  1 / 2 < (L' (F p) (F q) (F r)).w u' →
                    ObeliskV6.Forms.BinaryForm.Same (F (ObeliskV6.Bridges.Majority.dirOf p q r u)).fst
                      (F (ObeliskV6.Bridges.Majority.dirOf p q r u)).snd
                      (ObeliskV6.Bridges.Majority.dirOf (F p) (F q) (F r) u').fst
                      (ObeliskV6.Bridges.Majority.dirOf (F p) (F q) (F r) u').snd) :
  ∃ (g : ObeliskV6.Forms.HarmonicQuadruple.M2 Rat),
    ObeliskV6.Forms.HarmonicQuadruple.det g ≠ 0 ∧
      ∀ (x : Rat × Rat),
        ObeliskV6.Forms.HarmonicResponse.NZ x →
          ObeliskV6.Forms.BinaryForm.Same (F x).fst (F x).snd (ObeliskV6.Forms.HarmonicResponse.act g x).fst
            (ObeliskV6.Forms.HarmonicResponse.act g x).snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.Majority.majority_theorem
