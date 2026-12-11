import ObeliskV6.Bridges.Games.CHSHDefect

/-! # Guard entries for `ObeliskV6.Bridges.Games.CHSHDefect`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Games.CHSHDefect — `core/ObeliskV6/Bridges/Games/CHSHDefect.lean` -/

/--
info: 'ObeliskV6.Bridges.Games.CHSHDefect.two_dvd_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSHDefect.two_dvd_sq

/--
info: ObeliskV6.Bridges.Games.CHSHDefect.two_dvd_sq (a : Int) (h : 2 ∣ a * a) : 2 ∣ a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSHDefect.two_dvd_sq

/--
info: 'ObeliskV6.Bridges.Games.CHSHDefect.no_sqrt2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSHDefect.no_sqrt2

/--
info: ObeliskV6.Bridges.Games.CHSHDefect.no_sqrt2 (a b : Int) (h : a * a = 2 * (b * b)) : b = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSHDefect.no_sqrt2

/--
info: 'ObeliskV6.Bridges.Games.CHSHDefect.rat_sq_ne_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSHDefect.rat_sq_ne_eight

/--
info: ObeliskV6.Bridges.Games.CHSHDefect.rat_sq_ne_eight (q : Rat) : q * q ≠ 8
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSHDefect.rat_sq_ne_eight

/--
info: 'ObeliskV6.Bridges.Games.CHSHDefect.optimum_hyp_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSHDefect.optimum_hyp_empty

/--
info: ObeliskV6.Bridges.Games.CHSHDefect.optimum_hyp_empty (u0 u1 v0 v1 : Rat × Rat) :
  (ObeliskV6.Bridges.Games.CHSH.dot u0 (v0.fst + v1.fst, v0.snd + v1.snd) +
        ObeliskV6.Bridges.Games.CHSH.dot u1 (v0.fst - v1.fst, v0.snd - v1.snd)) *
      (ObeliskV6.Bridges.Games.CHSH.dot u0 (v0.fst + v1.fst, v0.snd + v1.snd) +
        ObeliskV6.Bridges.Games.CHSH.dot u1 (v0.fst - v1.fst, v0.snd - v1.snd)) ≠
    8
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSHDefect.optimum_hyp_empty

/--
info: 'ObeliskV6.Bridges.Games.CHSHDefect.R_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSHDefect.R_add

/--
info: ObeliskV6.Bridges.Games.CHSHDefect.R_add (u v : Rat × Rat) :
  ObeliskV6.Bridges.Games.CHSH.add2 (ObeliskV6.Bridges.Games.CHSH.R u) (ObeliskV6.Bridges.Games.CHSH.R v) =
    ObeliskV6.Bridges.Games.CHSH.R (u.fst + v.fst, u.snd + v.snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSHDefect.R_add

/--
info: 'ObeliskV6.Bridges.Games.CHSHDefect.R_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSHDefect.R_sub

/--
info: ObeliskV6.Bridges.Games.CHSHDefect.R_sub (u v : Rat × Rat) :
  ObeliskV6.Bridges.Games.CHSH.sub2 (ObeliskV6.Bridges.Games.CHSH.R u) (ObeliskV6.Bridges.Games.CHSH.R v) =
    ObeliskV6.Bridges.Games.CHSH.R (u.fst - v.fst, u.snd - v.snd)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSHDefect.R_sub

/--
info: 'ObeliskV6.Bridges.Games.CHSHDefect.expect_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSHDefect.expect_add

/--
info: ObeliskV6.Bridges.Games.CHSHDefect.expect_add (ψ : Bool × Bool → Rat) (A B : ObeliskV6.Bridges.Games.TwoCells.M4 Rat) :
  ObeliskV6.Bridges.Games.CHSH.expect ψ (ObeliskV6.Bridges.Games.CHSH.add4 A B) =
    ObeliskV6.Bridges.Games.CHSH.expect ψ A + ObeliskV6.Bridges.Games.CHSH.expect ψ B
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSHDefect.expect_add

/--
info: 'ObeliskV6.Bridges.Games.CHSHDefect.chsh_expect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSHDefect.chsh_expect

/--
info: ObeliskV6.Bridges.Games.CHSHDefect.chsh_expect (u0 u1 v0 v1 : Rat × Rat) :
  ObeliskV6.Bridges.Games.CHSH.expect ObeliskV6.Bridges.Games.CHSH.phi
      (ObeliskV6.Bridges.Games.CHSH.C (ObeliskV6.Bridges.Games.CHSH.R u0) (ObeliskV6.Bridges.Games.CHSH.R u1)
        (ObeliskV6.Bridges.Games.CHSH.R v0) (ObeliskV6.Bridges.Games.CHSH.R v1)) =
    2 *
      (ObeliskV6.Bridges.Games.CHSH.dot u0 (v0.fst + v1.fst, v0.snd + v1.snd) +
        ObeliskV6.Bridges.Games.CHSH.dot u1 (v0.fst - v1.fst, v0.snd - v1.snd))
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSHDefect.chsh_expect

/--
info: 'ObeliskV6.Bridges.Games.CHSHDefect.optimum_unnormalised' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSHDefect.optimum_unnormalised

/--
info: ObeliskV6.Bridges.Games.CHSHDefect.optimum_unnormalised (u0 u1 v0 v1 : Rat × Rat)
  (hu0 : ObeliskV6.Bridges.Games.CHSH.dot u0 u0 = 1) (hu1 : ObeliskV6.Bridges.Games.CHSH.dot u1 u1 = 1)
  (hv0 : ObeliskV6.Bridges.Games.CHSH.dot v0 v0 = 2) (hv1 : ObeliskV6.Bridges.Games.CHSH.dot v1 v1 = 2)
  (heq :
    (ObeliskV6.Bridges.Games.CHSH.dot u0 (v0.fst + v1.fst, v0.snd + v1.snd) +
          ObeliskV6.Bridges.Games.CHSH.dot u1 (v0.fst - v1.fst, v0.snd - v1.snd)) *
        (ObeliskV6.Bridges.Games.CHSH.dot u0 (v0.fst + v1.fst, v0.snd + v1.snd) +
          ObeliskV6.Bridges.Games.CHSH.dot u1 (v0.fst - v1.fst, v0.snd - v1.snd)) =
      16) :
  ObeliskV6.Bridges.Games.CHSH.dot v0 v1 = 0 ∧ ObeliskV6.Bridges.Games.CHSH.dot u0 u1 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSHDefect.optimum_unnormalised

/--
info: 'ObeliskV6.Bridges.Games.CHSHDefect.optimum_at_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSHDefect.optimum_at_eight

/--
info: ObeliskV6.Bridges.Games.CHSHDefect.optimum_at_eight (u0 u1 v0 v1 : Rat × Rat)
  (hu0 : ObeliskV6.Bridges.Games.CHSH.dot u0 u0 = 1) (hu1 : ObeliskV6.Bridges.Games.CHSH.dot u1 u1 = 1)
  (hv0 : ObeliskV6.Bridges.Games.CHSH.dot v0 v0 = 2) (hv1 : ObeliskV6.Bridges.Games.CHSH.dot v1 v1 = 2)
  (hv :
    ObeliskV6.Bridges.Games.CHSH.expect ObeliskV6.Bridges.Games.CHSH.phi
          (ObeliskV6.Bridges.Games.CHSH.C (ObeliskV6.Bridges.Games.CHSH.R u0) (ObeliskV6.Bridges.Games.CHSH.R u1)
            (ObeliskV6.Bridges.Games.CHSH.R v0) (ObeliskV6.Bridges.Games.CHSH.R v1)) =
        8 ∨
      ObeliskV6.Bridges.Games.CHSH.expect ObeliskV6.Bridges.Games.CHSH.phi
          (ObeliskV6.Bridges.Games.CHSH.C (ObeliskV6.Bridges.Games.CHSH.R u0) (ObeliskV6.Bridges.Games.CHSH.R u1)
            (ObeliskV6.Bridges.Games.CHSH.R v0) (ObeliskV6.Bridges.Games.CHSH.R v1)) =
        -8) :
  ObeliskV6.Bridges.Games.CHSH.dot v0 v1 = 0 ∧ ObeliskV6.Bridges.Games.CHSH.dot u0 u1 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSHDefect.optimum_at_eight

/--
info: 'ObeliskV6.Bridges.Games.CHSHDefect.derivation_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Games.CHSHDefect.derivation_attains

/--
info: ObeliskV6.Bridges.Games.CHSHDefect.derivation_attains :
  ObeliskV6.Bridges.Games.CHSH.dot (0, 1) (0, 1) = 1 ∧
    ObeliskV6.Bridges.Games.CHSH.dot (1, 0) (1, 0) = 1 ∧
      ObeliskV6.Bridges.Games.CHSH.dot (1, 1) (1, 1) = 2 ∧
        ObeliskV6.Bridges.Games.CHSH.dot (-1, 1) (-1, 1) = 2 ∧
          ObeliskV6.Bridges.Games.CHSH.expect ObeliskV6.Bridges.Games.CHSH.phi
                (ObeliskV6.Bridges.Games.CHSH.C (ObeliskV6.Bridges.Games.CHSH.R (0, 1))
                  (ObeliskV6.Bridges.Games.CHSH.R (1, 0)) (ObeliskV6.Bridges.Games.CHSH.R (1, 1))
                  (ObeliskV6.Bridges.Games.CHSH.R (-1, 1))) =
              8 ∧
            ObeliskV6.Bridges.Games.CHSH.dot (1, 1) (-1, 1) = 0 ∧ ObeliskV6.Bridges.Games.CHSH.dot (0, 1) (1, 0) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Games.CHSHDefect.derivation_attains
