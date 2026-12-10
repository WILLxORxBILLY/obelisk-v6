import ObeliskV6.Analysis.Information.HilbertTriangle

/-! # Guard entries for `ObeliskV6.Analysis.Information.HilbertTriangle`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.HilbertTriangle — `ObeliskV6/Analysis/Information/HilbertTriangle.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.lamHi_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.lamHi_mul_le

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.lamHi_mul_le {A B C : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) (hC : C.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.lamHi A C ≤
    ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B * ObeliskV6.Analysis.Information.HilbertDisk.lamHi B C
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.lamHi_mul_le

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.dmax_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.dmax_triangle

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.dmax_triangle {A B C : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) (hC : C.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.dmax A C ≤
    ObeliskV6.Analysis.Information.HilbertDisk.dmax A B + ObeliskV6.Analysis.Information.HilbertDisk.dmax B C
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.dmax_triangle

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.hilbert_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.hilbert_symm

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.hilbert_symm {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.hilbert A B = ObeliskV6.Analysis.Information.HilbertDisk.hilbert B A
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.hilbert_symm

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.hilbert_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.hilbert_triangle

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.hilbert_triangle {A B C : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) (hC : C.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.hilbert A C ≤
    ObeliskV6.Analysis.Information.HilbertDisk.hilbert A B + ObeliskV6.Analysis.Information.HilbertDisk.hilbert B C
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.hilbert_triangle

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.hilbert_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.hilbert_self

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.hilbert_self {A : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) : ObeliskV6.Analysis.Information.HilbertDisk.hilbert A A = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.hilbert_self

/--
info: 'ObeliskV6.Analysis.Information.HilbertDisk.ratio_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HilbertDisk.ratio_identity

/--
info: ObeliskV6.Analysis.Information.HilbertDisk.ratio_identity {A B : ObeliskV6.Analysis.Information.HilbertDisk.F}
  (hA : A.Interior) (hB : B.Interior) :
  ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B / ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B +
        ObeliskV6.Analysis.Information.HilbertDisk.lamLo A B / ObeliskV6.Analysis.Information.HilbertDisk.lamHi A B +
      2 =
    4 * ObeliskV6.Analysis.Information.HilbertDisk.lor A B ^ 2 / (A.det * B.det)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HilbertDisk.ratio_identity
