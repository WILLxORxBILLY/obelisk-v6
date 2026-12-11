import ObeliskV6.Analysis.Memory.PortCostWindow

/-! # Guard entries for `ObeliskV6.Analysis.Memory.PortCostWindow`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.PortCostWindow — `ObeliskV6/Analysis/Memory/PortCostWindow.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.PortCostWindow.invD : ℝ → ℝ → ℝ :=
fun (a m : ℝ) => 2 * a ^ 2 * (1 + Real.cos (2 * Real.pi / m))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PortCostWindow.invD

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.inv_undamped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.inv_undamped

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.inv_undamped (m : ℝ) :
  ObeliskV6.Analysis.Memory.PortCostWindow.invD 1 m = 4 * Real.cos (Real.pi / m) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.inv_undamped

/--
info: def ObeliskV6.Analysis.Memory.PortCostWindow.rot : ℝ → ℝ × ℝ → ℝ × ℝ :=
fun (θ : ℝ) (x : ℝ × ℝ) => (Real.cos θ * x.1 - Real.sin θ * x.2, Real.sin θ * x.1 + Real.cos θ * x.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.PortCostWindow.rot

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.refl_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.refl_refl

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.refl_refl (β γ : ℝ) (x : ℝ × ℝ) :
  ObeliskV6.Analysis.Information.MemoryPolygon.refl β (ObeliskV6.Analysis.Information.MemoryPolygon.refl γ x) =
    ObeliskV6.Analysis.Memory.PortCostWindow.rot (2 * β - 2 * γ) x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.refl_refl

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.refl_invol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.refl_invol

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.refl_invol (β : ℝ) (x : ℝ × ℝ) :
  ObeliskV6.Analysis.Information.MemoryPolygon.refl β (ObeliskV6.Analysis.Information.MemoryPolygon.refl β x) = x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.refl_invol

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.rot_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.rot_rot

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.rot_rot (θ φ : ℝ) (x : ℝ × ℝ) :
  ObeliskV6.Analysis.Memory.PortCostWindow.rot θ (ObeliskV6.Analysis.Memory.PortCostWindow.rot φ x) =
    ObeliskV6.Analysis.Memory.PortCostWindow.rot (θ + φ) x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.rot_rot

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.loop_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.loop_pow

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.loop_pow (m : ℝ) (n : ℕ) (x : ℝ × ℝ) :
  ObeliskV6.Bridges.SharedPortMemory.pow
      (ObeliskV6.Bridges.SharedPortMemory.loop (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0)
        (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / m)))
      n x =
    ObeliskV6.Analysis.Memory.PortCostWindow.rot (-(2 * Real.pi / m) * (↑n : ℝ)) x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.loop_pow

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.loop_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.loop_order

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.loop_order (m : ℕ) (hm : 0 < m) (x : ℝ × ℝ) :
  ObeliskV6.Bridges.SharedPortMemory.pow
      (ObeliskV6.Bridges.SharedPortMemory.loop (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0)
        (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ))))
      m x =
    x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.loop_order

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.deterministic_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.deterministic_cost

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.deterministic_cost (m : ℕ) (hm : 0 < m) (x : ℝ × ℝ) :
  (∀ (y : ℝ × ℝ),
      ObeliskV6.Analysis.Information.MemoryPolygon.refl 0 (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0 y) = y ∧
        ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ))
            (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ)) y) =
          y) ∧
    ObeliskV6.Bridges.SharedPortMemory.Orb (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0)
        (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ))) m x x ∧
      (∀ (y : ℝ × ℝ),
          ObeliskV6.Bridges.SharedPortMemory.Orb (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0)
              (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ))) m x y →
            ObeliskV6.Bridges.SharedPortMemory.Orb (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0)
              (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ))) m x
              (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0 y)) ∧
        (∀ (y : ℝ × ℝ),
            ObeliskV6.Bridges.SharedPortMemory.Orb (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0)
                (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ))) m x y →
              ObeliskV6.Bridges.SharedPortMemory.Orb (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0)
                (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ))) m x
                (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ)) y)) ∧
          ObeliskV6.Analysis.Memory.PortCostWindow.invD 1 (↑m : ℝ) = 4 * Real.cos (Real.pi / (↑m : ℝ)) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.deterministic_cost

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.index_wins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.index_wins

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.index_wins (m k : ℕ) (hk : 0 < k) (hkm : k ≤ m) (hm2 : m ≤ 2 * k) :
  Real.cos (Real.pi / (↑m : ℝ)) ≤ Real.cos (Real.pi / (↑k : ℝ) - Real.pi / (↑m : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.index_wins

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.bisector_wins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.bisector_wins

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.bisector_wins (m k : ℕ) (hk : 0 < k) (hm2 : 2 * k ≤ m) :
  Real.cos (Real.pi / (↑k : ℝ) - Real.pi / (↑m : ℝ)) ≤ Real.cos (Real.pi / (↑m : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.bisector_wins

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.window_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.window_rule

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.window_rule (m k : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) (a : ℝ) (ha : 0 ≤ a)
  (hI : ObeliskV6.Analysis.Memory.PortCostWindow.invD a (↑m : ℝ) ≤ 4 * Real.cos (Real.pi / (↑k : ℝ)) ^ 2) (j l : ℤ)
  (β : ℝ) (hβ : β = 0 ∨ β = Real.pi / (↑m : ℝ)) :
  have α := Real.pi / (2 * (↑m : ℝ)) - Real.pi / (2 * (↑k : ℝ));
  have x :=
    ObeliskV6.Analysis.Information.MemoryPolygon.refl β
      (ObeliskV6.Analysis.Information.MemoryPolygon.v (α + 2 * Real.pi * (↑j : ℝ) / (↑k : ℝ)));
  have n := ObeliskV6.Analysis.Information.MemoryPolygon.v (α + Real.pi / (↑k : ℝ) + 2 * Real.pi * (↑l : ℝ) / (↑k : ℝ));
  n.1 * (a * x.1) + n.2 * (a * x.2) ≤ Real.cos (Real.pi / (↑k : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.window_rule

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.better_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.better_rule

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.better_rule (m k : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) (a : ℝ) (ha : 0 ≤ a)
  (hA :
    a * Real.cos (max (Real.pi / (↑m : ℝ)) (Real.pi / (↑k : ℝ) - Real.pi / (↑m : ℝ))) ≤ Real.cos (Real.pi / (↑k : ℝ))) :
  (∀ (j l : ℤ) (β : ℝ),
      β = 0 ∨ β = Real.pi / (↑m : ℝ) →
        have α := Real.pi / (2 * (↑m : ℝ)) - Real.pi / (2 * (↑k : ℝ));
        have x :=
          ObeliskV6.Analysis.Information.MemoryPolygon.refl β
            (ObeliskV6.Analysis.Information.MemoryPolygon.v (α + 2 * Real.pi * (↑j : ℝ) / (↑k : ℝ)));
        have n :=
          ObeliskV6.Analysis.Information.MemoryPolygon.v (α + Real.pi / (↑k : ℝ) + 2 * Real.pi * (↑l : ℝ) / (↑k : ℝ));
        n.1 * (a * x.1) + n.2 * (a * x.2) ≤ Real.cos (Real.pi / (↑k : ℝ))) ∨
    ∀ (j l : ℤ) (β : ℝ),
      β = 0 ∨ β = Real.pi / (↑m : ℝ) →
        have α := Real.pi / (2 * (↑m : ℝ));
        have x :=
          ObeliskV6.Analysis.Information.MemoryPolygon.refl β
            (ObeliskV6.Analysis.Information.MemoryPolygon.v (α + 2 * Real.pi * (↑j : ℝ) / (↑k : ℝ)));
        have n :=
          ObeliskV6.Analysis.Information.MemoryPolygon.v (α + Real.pi / (↑k : ℝ) + 2 * Real.pi * (↑l : ℝ) / (↑k : ℝ));
        n.1 * (a * x.1) + n.2 * (a * x.2) ≤ Real.cos (Real.pi / (↑k : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.better_rule

/--
info: 'ObeliskV6.Analysis.Memory.PortCostWindow.port_cost_two_backends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.PortCostWindow.port_cost_two_backends

/--
info: ObeliskV6.Analysis.Memory.PortCostWindow.port_cost_two_backends (m k : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) (x : ℝ × ℝ) :
  (ObeliskV6.Analysis.Memory.PortCostWindow.invD 1 (↑m : ℝ) = 4 * Real.cos (Real.pi / (↑m : ℝ)) ^ 2 ∧
      ∀ (y : ℝ × ℝ),
        ObeliskV6.Bridges.SharedPortMemory.Orb (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0)
            (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ))) m x y →
          ObeliskV6.Bridges.SharedPortMemory.Orb (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0)
              (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ))) m x
              (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0 y) ∧
            ObeliskV6.Bridges.SharedPortMemory.Orb (ObeliskV6.Analysis.Information.MemoryPolygon.refl 0)
              (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ))) m x
              (ObeliskV6.Analysis.Information.MemoryPolygon.refl (Real.pi / (↑m : ℝ)) y)) ∧
    ∀ (a : ℝ),
      0 ≤ a →
        ObeliskV6.Analysis.Memory.PortCostWindow.invD a (↑m : ℝ) ≤ 4 * Real.cos (Real.pi / (↑k : ℝ)) ^ 2 →
          ∀ (j l : ℤ) (β : ℝ),
            β = 0 ∨ β = Real.pi / (↑m : ℝ) →
              have α := Real.pi / (2 * (↑m : ℝ)) - Real.pi / (2 * (↑k : ℝ));
              have x :=
                ObeliskV6.Analysis.Information.MemoryPolygon.refl β
                  (ObeliskV6.Analysis.Information.MemoryPolygon.v (α + 2 * Real.pi * (↑j : ℝ) / (↑k : ℝ)));
              have n :=
                ObeliskV6.Analysis.Information.MemoryPolygon.v
                  (α + Real.pi / (↑k : ℝ) + 2 * Real.pi * (↑l : ℝ) / (↑k : ℝ));
              n.1 * (a * x.1) + n.2 * (a * x.2) ≤ Real.cos (Real.pi / (↑k : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.PortCostWindow.port_cost_two_backends
