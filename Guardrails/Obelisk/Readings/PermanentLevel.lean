import Obelisk.Readings.PermanentLevel

/-! # Guard entries for `Obelisk.Readings.PermanentLevel`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/PermanentLevel.lean` -/

/--
info: def Obelisk.PermanentCone.perm2 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d : α) => a * d + b * c
-/
#guard_msgs in
#print Obelisk.PermanentCone.perm2

/--
info: def Obelisk.PermanentCone.perm3 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d e f g h k : α) =>
  a * e * k + a * f * h + b * d * k + b * f * g + c * d * h + c * e * g
-/
#guard_msgs in
#print Obelisk.PermanentCone.perm3

/--
info: def Obelisk.PermanentCone.sigma2_3 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d e f g h k : α) =>
  Obelisk.PermanentCone.perm2 a b d e + Obelisk.PermanentCone.perm2 a c d f + Obelisk.PermanentCone.perm2 b c e f +
              Obelisk.PermanentCone.perm2 a b g h +
            Obelisk.PermanentCone.perm2 a c g k +
          Obelisk.PermanentCone.perm2 b c h k +
        Obelisk.PermanentCone.perm2 d e g h +
      Obelisk.PermanentCone.perm2 d f g k +
    Obelisk.PermanentCone.perm2 e f h k
-/
#guard_msgs in
#print Obelisk.PermanentCone.sigma2_3

/--
info: 'Obelisk.PermanentCone.perm2_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.perm2_expand

/--
info: Obelisk.PermanentCone.perm2_expand {α : Type} [Lean.Grind.CommRing α] (s a b c d : α) :
  Obelisk.PermanentCone.perm2 (1 + s * a) (1 + s * b) (1 + s * c) (1 + s * d) =
    2 + s * (a + b + c + d) + s ^ 2 * Obelisk.PermanentCone.perm2 a b c d
-/
#guard_msgs in
#check Obelisk.PermanentCone.perm2_expand

/--
info: 'Obelisk.PermanentCone.perm3_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.perm3_expand

/--
info: Obelisk.PermanentCone.perm3_expand {α : Type} [Lean.Grind.CommRing α] (s a b c d e f g h k : α) :
  Obelisk.PermanentCone.perm3 (1 + s * a) (1 + s * b) (1 + s * c) (1 + s * d) (1 + s * e) (1 + s * f) (1 + s * g)
      (1 + s * h) (1 + s * k) =
    6 + 2 * s * (a + b + c + d + e + f + g + h + k) + s ^ 2 * Obelisk.PermanentCone.sigma2_3 a b c d e f g h k +
      s ^ 3 * Obelisk.PermanentCone.perm3 a b c d e f g h k
-/
#guard_msgs in
#check Obelisk.PermanentCone.perm3_expand

/--
info: def Obelisk.PermanentCone.balanced : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α × α × α × α :=
fun {α : Type} [Lean.Grind.CommRing α] (D u v : α) => (D + u + v, -D + u - v, -D - u + v, D - u - v)
-/
#guard_msgs in
#print Obelisk.PermanentCone.balanced

/--
info: def Obelisk.PermanentCone.blockDet : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (D u v : α) => (D + u) * (D - u) - v * v
-/
#guard_msgs in
#print Obelisk.PermanentCone.blockDet

/--
info: 'Obelisk.PermanentCone.balanced_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.balanced_sum

/--
info: Obelisk.PermanentCone.balanced_sum {α : Type} [Lean.Grind.CommRing α] (D u v : α) :
  have t := Obelisk.PermanentCone.balanced D u v;
  t.fst + t.snd.fst + t.snd.snd.fst + t.snd.snd.snd = 0
-/
#guard_msgs in
#check Obelisk.PermanentCone.balanced_sum

/--
info: 'Obelisk.PermanentCone.balanced_sigma2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.balanced_sigma2

/--
info: Obelisk.PermanentCone.balanced_sigma2 {α : Type} [Lean.Grind.CommRing α] (D u v : α) :
  have t := Obelisk.PermanentCone.balanced D u v;
  Obelisk.PermanentCone.perm2 t.fst t.snd.fst t.snd.snd.fst t.snd.snd.snd = 2 * Obelisk.PermanentCone.blockDet D u v ∧
    Obelisk.PermanentCone.blockDet D u v = D ^ 2 - (u ^ 2 + v ^ 2)
-/
#guard_msgs in
#check Obelisk.PermanentCone.balanced_sigma2

/--
info: 'Obelisk.PermanentCone.balanced_level_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.balanced_level_expansion

/--
info: Obelisk.PermanentCone.balanced_level_expansion {α : Type} [Lean.Grind.CommRing α] (s D u v : α) :
  have t := Obelisk.PermanentCone.balanced D u v;
  Obelisk.PermanentCone.perm2 (1 + s * t.fst) (1 + s * t.snd.fst) (1 + s * t.snd.snd.fst) (1 + s * t.snd.snd.snd) =
    2 + 2 * s ^ 2 * Obelisk.PermanentCone.blockDet D u v
-/
#guard_msgs in
#check Obelisk.PermanentCone.balanced_level_expansion

/--
info: 'Obelisk.PermanentCone.traceless_block_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.traceless_block_square

/--
info: Obelisk.PermanentCone.traceless_block_square {α : Type} [Lean.Grind.CommRing α] (u v : α) :
  u * u + v * v = u ^ 2 + v ^ 2 ∧ u * v + v * -u = 0 ∧ v * v + -u * -u = u ^ 2 + v ^ 2
-/
#guard_msgs in
#check Obelisk.PermanentCone.traceless_block_square

/--
info: 'Obelisk.PermanentCone.sigma2_three_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.sigma2_three_identity

/--
info: Obelisk.PermanentCone.sigma2_three_identity {α : Type} [Lean.Grind.CommRing α] (a b c d e f g h k : α) :
  2 * Obelisk.PermanentCone.sigma2_3 a b c d e f g h k =
    (a + b + c + d + e + f + g + h + k) ^ 2 - ((a + b + c) ^ 2 + (d + e + f) ^ 2 + (g + h + k) ^ 2) -
        ((a + d + g) ^ 2 + (b + e + h) ^ 2 + (c + f + k) ^ 2) +
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 + k ^ 2)
-/
#guard_msgs in
#check Obelisk.PermanentCone.sigma2_three_identity

/--
info: 'Obelisk.PermanentCone.centered_sigma2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.centered_sigma2

/--
info: Obelisk.PermanentCone.centered_sigma2 {α : Type} [Lean.Grind.CommRing α] (a b c d e f g h k : α) (r1 : a + b + c = 0)
  (r2 : d + e + f = 0) (r3 : g + h + k = 0) (c1 : a + d + g = 0) (c2 : b + e + h = 0) (_c3 : c + f + k = 0) :
  2 * Obelisk.PermanentCone.sigma2_3 a b c d e f g h k =
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 + k ^ 2
-/
#guard_msgs in
#check Obelisk.PermanentCone.centered_sigma2

/--
info: 'Obelisk.PermanentCone.balanced_level_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.balanced_level_iff

/--
info: Obelisk.PermanentCone.balanced_level_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (D u v : α) :
  (∀ (s : α),
      have t := Obelisk.PermanentCone.balanced D u v;
      Obelisk.PermanentCone.perm2 (1 + s * t.fst) (1 + s * t.snd.fst) (1 + s * t.snd.snd.fst) (1 + s * t.snd.snd.snd) =
        2) ↔
    D ^ 2 = u ^ 2 + v ^ 2
-/
#guard_msgs in
#check Obelisk.PermanentCone.balanced_level_iff

/--
info: 'Obelisk.PermanentCone.real_centered_level_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.real_centered_level_zero

/--
info: Obelisk.PermanentCone.real_centered_level_zero {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b c d e f g h k : α) (r1 : a + b + c = 0) (r2 : d + e + f = 0)
  (r3 : g + h + k = 0) (c1 : a + d + g = 0) (c2 : b + e + h = 0) (c3 : c + f + k = 0)
  (q : Obelisk.PermanentCone.sigma2_3 a b c d e f g h k = 0) :
  a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ k = 0
-/
#guard_msgs in
#check Obelisk.PermanentCone.real_centered_level_zero

/--
info: 'Obelisk.PermanentCone.complex_centered_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.complex_centered_line

/--
info: Obelisk.PermanentCone.complex_centered_line {α : Type} [Lean.Grind.CommRing α] (i s : α) (hi : i * i = -1) :
  Obelisk.PermanentCone.perm3 (1 + s * 0) (1 + s * (1 + i)) (1 + s * (-1 - i)) (1 + s * (1 - i)) (1 + s * -1)
      (1 + s * i) (1 + s * (-1 + i)) (1 + s * -i) (1 + s * 1) =
    6
-/
#guard_msgs in
#check Obelisk.PermanentCone.complex_centered_line
