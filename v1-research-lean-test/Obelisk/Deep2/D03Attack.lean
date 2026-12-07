import Obelisk.Deep.Breakthrough

/-! W4 attack scratch on D03/G8. PROPOSED research, NOT Obelisk theory.
Triviality witness: the axis of the cone strictly pairs positively with every place below A's
level, whatever its departure or direction. This one-line fact plus continuity is the whole
content of "never fully carved below A's level". -/

namespace Obelisk.Deep2.D03Attack
open Obelisk Obelisk.Research Obelisk.Deep.Breakthrough

theorem axis_strictly_protected (h : ℝ) (hh : h < 1) (p : Point) (hp : p.2 < 1) :
    0 < pair (fromA ((0 : Plane), h)) (fromA p) := by
  show 0 < inner ℝ (0 : Plane) p.1 + (1 - h) * (1 - p.2)
  rw [inner_zero_left, zero_add]
  exact mul_pos (by linarith) (by linarith)

#print axioms axis_strictly_protected

end Obelisk.Deep2.D03Attack
