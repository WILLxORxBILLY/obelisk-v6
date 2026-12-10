import ObeliskV6.Bridges.Information.OneBitHarmonic

/-! # Guard entries for `ObeliskV6.Bridges.Information.OneBitHarmonic`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.OneBitHarmonic — `core/ObeliskV6/Bridges/Information/OneBitHarmonic.lean` -/

/--
info: 'ObeliskV6.Bridges.Information.OneBitHarmonic.harmonic_is_minus_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBitHarmonic.harmonic_is_minus_one

/--
info: ObeliskV6.Bridges.Information.OneBitHarmonic.harmonic_is_minus_one (x : Rat) :
  ObeliskV6.Forms.BinaryForm.Same (-x) 1
    (ObeliskV6.Forms.HarmonicResponse.respond ObeliskV6.Forms.HarmonicResponse.zeroP
        ObeliskV6.Forms.HarmonicResponse.infP (x, 1)).fst
    (ObeliskV6.Forms.HarmonicResponse.respond ObeliskV6.Forms.HarmonicResponse.zeroP
        ObeliskV6.Forms.HarmonicResponse.infP (x, 1)).snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBitHarmonic.harmonic_is_minus_one

/--
info: 'ObeliskV6.Bridges.Information.OneBitHarmonic.one_bit_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBitHarmonic.one_bit_harmonic

/--
info: ObeliskV6.Bridges.Information.OneBitHarmonic.one_bit_harmonic (μ : ObeliskV6.Bridges.Information.OneBit.Law)
  (hsym : μ.Symmetric) (hC : 1 / 2 < μ.C) (hid : μ.w 1 ≤ 1 / 2) :
  ∃ (u : Rat),
    1 / 2 < μ.w u ∧
      (∀ (v : Rat), 1 / 2 < μ.w v → v = u) ∧
        ∀ (x : Rat),
          ObeliskV6.Forms.BinaryForm.Same (u * x) 1
            (ObeliskV6.Forms.HarmonicResponse.respond ObeliskV6.Forms.HarmonicResponse.zeroP
                ObeliskV6.Forms.HarmonicResponse.infP (x, 1)).fst
            (ObeliskV6.Forms.HarmonicResponse.respond ObeliskV6.Forms.HarmonicResponse.zeroP
                ObeliskV6.Forms.HarmonicResponse.infP (x, 1)).snd
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBitHarmonic.one_bit_harmonic
