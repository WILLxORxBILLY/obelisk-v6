import Obelisk.Readings.Pairing.PairingIsingPathCoordinates

/-! # Guard entries for `Obelisk.Readings.Pairing.PairingIsingPathCoordinates`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.PairingIsingPathCoordinates — `core/Obelisk/Readings/Pairing/PairingIsingPathCoordinates.lean` -/

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer : Bool →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge :=
fun (x : Bool) =>
  match x with
  | false => Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
  | true => Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outerSigma' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outerSigma

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outerSigma (a : Bool) :
  Obelisk.Readings.Pairing.PairingIsing.Charges.Edge (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
    Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outerSigma

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaOuter' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaOuter

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaOuter (a : Bool) :
  Obelisk.Readings.Pairing.PairingIsing.Charges.Edge Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
    (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaOuter

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.edge_outer' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.edge_outer

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.edge_outer (a : Bool)
  (b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
  (h :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Edge (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      b) :
  b = Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.edge_outer

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter : {n : Nat} →
  {b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    (a : Bool) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 1)
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a) b →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Path n Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
          b :=
fun {n : Nat} {b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (a : Bool)
    (p :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 1)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a) b) =>
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path.casesOn (motive :=
    fun (a_1 : Nat) (a_2 a_3 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (t : Obelisk.Readings.Pairing.PairingIsing.Charges.Path a_1 a_2 a_3) =>
    n + 1 = a_1 →
      Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a = a_2 →
        b = a_3 →
          p ≍ t →
            Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
              Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma b)
    p (fun (a_1 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) (h : n + 1 = 0) => False.elim ⋯)
    (fun {n_1 : Nat} {a_1 c c_1 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
        (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a_1 c)
        (p_1 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n_1 c c_1) (h_1 : n + 1 = n_1 + 1) =>
      Nat.Internal.elimOffset n n_1 1 h_1 fun (x : n = n_1) =>
        Eq.ndrec (motive := fun {n_2 : Nat} =>
          (p_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n_2 c c_1) →
            Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a = a_1 →
              b = c_1 →
                p ≍ Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h p_2 →
                  Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                    Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma b)
          (fun (p_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n c c_1)
              (h_2 : Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a = a_1) =>
            Eq.ndrec (motive := fun {a_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} =>
              (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a_2 c) →
                b = c_1 →
                  p ≍ Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h p_2 →
                    Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma b)
              (fun
                  (h :
                    Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
                      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a) c)
                  (h_3 : b = c_1) =>
                Eq.ndrec (motive := fun {c_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} =>
                  (p_3 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n c c_2) →
                    p ≍ Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h p_3 →
                      Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma b)
                  (fun (p_3 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n c b)
                      (h_4 : p ≍ Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h p_3) =>
                    have he := ⋯;
                    Eq.ndrec (motive := fun {c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} =>
                      Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
                          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a) c →
                        Obelisk.Readings.Pairing.PairingIsing.Charges.Path n c b →
                          Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                            Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma b)
                      (fun
                          (h :
                            Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
                              (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
                              Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma)
                          (p :
                            Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                              Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma b) =>
                        p)
                      ⋯ h p_3)
                  h_3 p_2)
              h_2 h)
          x p_1)
    ⋯ ⋯ ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.splitSigma : {n : Nat} →
  {c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 1)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma c →
      (b : Bool) ×
        Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b) c :=
fun {n : Nat} {c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (p :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 1)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma c) =>
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path.casesOn (motive :=
    fun (a : Nat) (a_1 a_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge)
      (t : Obelisk.Readings.Pairing.PairingIsing.Charges.Path a a_1 a_2) =>
    n + 1 = a →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma = a_1 →
        c = a_2 →
          p ≍ t →
            (b : Bool) ×
              Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b) c)
    p (fun (a : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) (h : n + 1 = 0) => False.elim ⋯)
    (fun {n_1 : Nat} {a b c_1 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
        (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b)
        (p_1 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n_1 b c_1) (h_1 : n + 1 = n_1 + 1) =>
      Nat.Internal.elimOffset n n_1 1 h_1 fun (x : n = n_1) =>
        Eq.ndrec (motive := fun {n_2 : Nat} =>
          (p_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n_2 b c_1) →
            Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma = a →
              c = c_1 →
                p ≍ Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h p_2 →
                  (b : Bool) ×
                    Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b) c)
          (fun (p_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c_1)
              (h_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma = a) =>
            Eq.ndrec (motive := fun {a : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} =>
              (h : Obelisk.Readings.Pairing.PairingIsing.Charges.Edge a b) →
                c = c_1 →
                  p ≍ Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h p_2 →
                    (b : Bool) ×
                      Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b) c)
              (fun
                  (h :
                    Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
                      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma b)
                  (h_3 : c = c_1) =>
                Eq.ndrec (motive := fun {c_2 : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} =>
                  (p_3 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c_2) →
                    p ≍ Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h p_3 →
                      (b : Bool) ×
                        Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b) c)
                  (fun (p_3 : Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c)
                      (h_4 : p ≍ Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons h p_3) =>
                    Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.casesOn (motive :=
                      fun (t : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge) =>
                      b = t →
                        (b : Bool) ×
                          Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                            (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b) c)
                      b
                      (fun (h_5 : b = Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) =>
                        Eq.ndrec (motive := fun {b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} =>
                          Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
                              Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma b →
                            Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c →
                              (b : Bool) ×
                                Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                                  (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b) c)
                          (fun
                              (h :
                                Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
                                  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
                                  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one)
                              (p :
                                Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                                  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one c) =>
                            ⟨false, p⟩)
                          ⋯ h p_3)
                      (fun (h_5 : b = Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma) =>
                        Eq.ndrec (motive := fun {b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} =>
                          Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
                              Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma b →
                            Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c →
                              (b : Bool) ×
                                Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                                  (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b) c)
                          (fun
                              (h :
                                Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
                                  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
                                  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma)
                              (p :
                                Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                                  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma c) =>
                            ⋯.elim)
                          ⋯ h p_3)
                      (fun (h_5 : b = Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi) =>
                        Eq.ndrec (motive := fun {b : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} =>
                          Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
                              Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma b →
                            Obelisk.Readings.Pairing.PairingIsing.Charges.Path n b c →
                              (b : Bool) ×
                                Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                                  (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b) c)
                          (fun
                              (h :
                                Obelisk.Readings.Pairing.PairingIsing.Charges.Edge
                                  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
                                  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi)
                              (p :
                                Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
                                  Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi c) =>
                            ⟨true, p⟩)
                          ⋯ h p_3)
                      ⋯)
                  h_3 p_2)
              h_2 h)
          x p_1)
    ⋯ ⋯ ⋯ ⋯
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.splitSigma

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.joinSigma : {n : Nat} →
  {c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} →
    (b : Bool) ×
        Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b) c →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 1)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma c :=
fun {n : Nat} {c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
    (q :
      (b : Bool) ×
        Obelisk.Readings.Pairing.PairingIsing.Charges.Path n
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b) c) =>
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯ q.snd
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.joinSigma

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter_cons' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter_cons

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter_cons {n : Nat}
  {c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (a : Bool)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path n Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma c) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter a
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯ p) =
    p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter_cons

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.cons_tailOuter' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.cons_tailOuter

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.cons_tailOuter {n : Nat}
  {c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (a : Bool)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 1)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a) c) :
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter a p) =
    p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.cons_tailOuter

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.splitSigma_cons' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.splitSigma_cons

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.splitSigma_cons {n : Nat}
  {c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge} (b : Bool)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path n (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b)
      c) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.splitSigma
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯ p) =
    ⟨b, p⟩
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.splitSigma_cons

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.joinSigma_split' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.joinSigma_split

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.joinSigma_split {n : Nat}
  {c : Obelisk.Readings.Pairing.PairingIsing.Charges.Charge}
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (n + 1)
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma c) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.joinSigma
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.splitSigma p) =
    p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.joinSigma_split

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom : (n : Nat) →
  (a : Bool) →
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * n + 1)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma :=
fun (x : Nat) (x_1 : Bool) (x_2 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (x_3 : Bool) →
      Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * x + 1)
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer x_3)
          Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma)
    x Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddWord : (n : Nat) →
  (a : Bool) →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * n + 1)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma →
      Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n :=
fun (x : Nat) (x_1 : Bool)
    (x_2 :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * x + 1)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer x_1)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (x_3 : Bool) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * x + 1)
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer x_3)
          Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma →
        Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x)
    x Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddWord._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddWord

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddWord_oddFrom' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddWord_oddFrom

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddWord_oddFrom (n : Nat) (a : Bool)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddWord n a
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom n a w) =
    w
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddWord_oddFrom

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom_oddWord' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom_oddWord

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom_oddWord (n : Nat) (a : Bool)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * n + 1)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom n a
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddWord n a p) =
    p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom_oddWord

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom : (n : Nat) →
  (a c : Bool) →
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c) :=
fun (x : Nat) (x_1 x_2 : Bool) (x_3 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (x_4 x_5 : Bool) →
      Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x →
        Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (x + 1))
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer x_4)
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer x_5))
    x Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom._f x_1 x_2 x_3
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord : (n : Nat) →
  (a c : Bool) →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c) →
      Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n :=
fun (x : Nat) (x_1 x_2 : Bool)
    (x_3 :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (x + 1))
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer x_1)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer x_2)) =>
  Nat.brecOn (motive := fun (x : Nat) =>
    (x_4 x_5 : Bool) →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (x + 1))
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer x_4)
          (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer x_5) →
        Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x)
    x Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord._f x_1 x_2 x_3
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenTail : (n : Nat) →
  (c : Bool) →
    Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n →
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * n + 1)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c) :=
fun (x : Nat) (x_1 : Bool) (x_2 : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord x) =>
  match x, x_1, x_2 with
  | 0, c, x =>
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.nil
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c))
  | n.succ, c, (b, w) =>
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom n b c w)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenTail

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_eq_cons' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_eq_cons

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_eq_cons (n : Nat) (a c : Bool)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom n a c w =
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenTail n c w)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_eq_cons

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter_evenFrom' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter_evenFrom

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter_evenFrom (n : Nat) (a c : Bool)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter a
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom n a c w) =
    Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenTail n c w
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.tailOuter_evenFrom

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord_cons' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord_cons

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord_cons (n : Nat) (a b c : Bool)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c)) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord (n + 1) a c
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯
        (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯ p)) =
    (b, Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord n b c p)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord_cons

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord_evenFrom' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord_evenFrom

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord_evenFrom (n : Nat) (a c : Bool)
  (w : Obelisk.Readings.Pairing.PairingIsing.Basis.BitWord n) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord n a c
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom n a c w) =
    w
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord_evenFrom

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_evenWord' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_evenWord

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_evenWord (n : Nat) (a c : Bool)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c)) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom n a c
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord n a c p) =
    p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_evenWord

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Cube n →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one :=
fun (n : Nat) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom n false false
    (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one →
    Obelisk.Readings.Pairing.PairingIsing.Cube n :=
fun (n : Nat)
    (p :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) =>
  Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n
    (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord n false false p)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube_vacuumPath' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube_vacuumPath

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube_vacuumPath (n : Nat)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube n
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n x) =
    x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube_vacuumPath

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath_vacuumCube' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath_vacuumCube

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath_vacuumCube (n : Nat)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath n
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube n p) =
    p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath_vacuumCube

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath_prepend' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath_prepend

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath_prepend (n : Nat) (b : Bool)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath (n + 1)
      (Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b x) =
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.one_sigma
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom n b false
          (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x)))
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumPath_prepend

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube_cons' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube_cons

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube_cons (n : Nat) (b : Bool)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer b)
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube (n + 1)
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons
        Obelisk.Readings.Pairing.PairingIsing.Charges.Edge.one_sigma
        (Obelisk.Readings.Pairing.PairingIsing.Charges.Path.cons ⋯ p)) =
    Obelisk.Readings.Pairing.PairingIsing.Endpoint.prepend b
      (Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord n b false p))
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.vacuumCube_cons

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiPath : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Cube n →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi :=
fun (n : Nat) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom n false true
    (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiPath

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiCube : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi →
    Obelisk.Readings.Pairing.PairingIsing.Cube n :=
fun (n : Nat)
    (p :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi) =>
  Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n
    (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenWord n false true p)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiCube

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiCube_psiPath' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiCube_psiPath

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiCube_psiPath (n : Nat)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiCube n
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiPath n x) =
    x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiCube_psiPath

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiPath_psiCube' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiPath_psiCube

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiPath_psiCube (n : Nat)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.psi) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiPath n
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiCube n p) =
    p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.psiPath_psiCube

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaPath : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Cube n →
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * n + 1)
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma :=
fun (n : Nat) (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) =>
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom n false
    (Obelisk.Readings.Pairing.PairingIsing.Basis.ofCube n x)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaPath

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaCube : (n : Nat) →
  Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * n + 1)
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma →
    Obelisk.Readings.Pairing.PairingIsing.Cube n :=
fun (n : Nat)
    (p :
      Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * n + 1)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma) =>
  Obelisk.Readings.Pairing.PairingIsing.Basis.toCube n
    (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddWord n false p)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaCube

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaCube_sigmaPath' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaCube_sigmaPath

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaCube_sigmaPath (n : Nat)
  (x : Obelisk.Readings.Pairing.PairingIsing.Cube n) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaCube n
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaPath n x) =
    x
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaCube_sigmaPath

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaPath_sigmaCube' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaPath_sigmaCube

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaPath_sigmaCube (n : Nat)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * n + 1)
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.one
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma) :
  Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaPath n
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaCube n p) =
    p
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.sigmaPath_sigmaCube

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom_injective' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom_injective

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom_injective (n : Nat) (a : Bool) :
  Function.Injective (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom n a)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom_injective

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_injective' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_injective

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_injective (n : Nat) (a c : Bool) :
  Function.Injective (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom n a c)
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom_injective

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths : (n : Nat) →
  (a : Bool) →
    List
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * n + 1)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma) :=
fun (n : Nat) (a : Bool) =>
  List.map (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddFrom n a)
    (Obelisk.Readings.Pairing.PairingIsing.Basis.words n)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths

/--
info: def Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths : (n : Nat) →
  (a c : Bool) →
    List
      (Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c)) :=
fun (n : Nat) (a c : Bool) =>
  List.map (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenFrom n a c)
    (Obelisk.Readings.Pairing.PairingIsing.Basis.words n)
-/
#guard_msgs in
#print Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_nodup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_nodup

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_nodup (n : Nat) (a : Bool) :
  (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths n a).Nodup
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_nodup

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_nodup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_nodup

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_nodup (n : Nat) (a c : Bool) :
  (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths n a c).Nodup
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_nodup

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_complete

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_complete (n : Nat) (a : Bool)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * n + 1)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma) :
  p ∈ Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths n a
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_complete

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_complete' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_complete

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_complete (n : Nat) (a c : Bool)
  (p :
    Obelisk.Readings.Pairing.PairingIsing.Charges.Path (2 * (n + 1))
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c)) :
  p ∈ Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths n a c
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_complete

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_length

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_length (n : Nat) (a : Bool) :
  (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths n a).length = 2 ^ n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.oddPaths_length

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_length

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_length (n : Nat) (a c : Bool) :
  (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths n a c).length = 2 ^ n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.evenPaths_length

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_outer_sigma_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_outer_sigma_length

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_outer_sigma_length (n : Nat) (a : Bool) :
  (Obelisk.Readings.Pairing.PairingIsing.Charges.paths (2 * n + 1)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma).length =
    2 ^ n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_outer_sigma_length

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_outer_outer_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_outer_outer_length

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_outer_outer_length (n : Nat) (a c : Bool) :
  (Obelisk.Readings.Pairing.PairingIsing.Charges.paths (2 * (n + 1))
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c)).length =
    2 ^ n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_outer_outer_length

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_sigma_sigma_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_sigma_sigma_length

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_sigma_sigma_length (n : Nat) :
  (Obelisk.Readings.Pairing.PairingIsing.Charges.paths (2 * n)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma).length =
    2 ^ n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_sigma_sigma_length

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_sigma_outer_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_sigma_outer_length

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_sigma_outer_length (n : Nat) (c : Bool) :
  (Obelisk.Readings.Pairing.PairingIsing.Charges.paths (2 * n + 1)
        Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
        (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c)).length =
    2 ^ n
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_sigma_outer_length

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_outer_sigma_empty' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_outer_sigma_empty

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_outer_sigma_empty (n : Nat) (a : Bool) :
  Obelisk.Readings.Pairing.PairingIsing.Charges.paths (2 * n)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma =
    []
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_outer_sigma_empty

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_sigma_outer_empty' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_sigma_outer_empty

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_sigma_outer_empty (n : Nat) (c : Bool) :
  Obelisk.Readings.Pairing.PairingIsing.Charges.paths (2 * n) Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c) =
    []
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_even_sigma_outer_empty

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_outer_outer_empty' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_outer_outer_empty

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_outer_outer_empty (n : Nat) (a c : Bool) :
  Obelisk.Readings.Pairing.PairingIsing.Charges.paths (2 * n + 1)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer a)
      (Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.outer c) =
    []
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_outer_outer_empty

/--
info: 'Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_sigma_sigma_empty' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_sigma_sigma_empty

/--
info: Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_sigma_sigma_empty (n : Nat) :
  Obelisk.Readings.Pairing.PairingIsing.Charges.paths (2 * n + 1)
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma
      Obelisk.Readings.Pairing.PairingIsing.Charges.Charge.sigma =
    []
-/
#guard_msgs in
#check Obelisk.Readings.Pairing.PairingIsing.PathCoordinates.paths_odd_sigma_sigma_empty
