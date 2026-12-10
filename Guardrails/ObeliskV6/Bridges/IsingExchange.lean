import ObeliskV6.Bridges.IsingExchange

/-! # Guard entries for `ObeliskV6.Bridges.IsingExchange`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Bridges: the grade-1 component of the Ising ring sits at the exchange (Lemma 3, part 5) — `ObeliskV6/Bridges/IsingExchange.lean` -/

/--
info: 'ObeliskV6.Bridges.IsingExchange.N_sits_at_exchange' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.IsingExchange.N_sits_at_exchange

/--
info: ObeliskV6.Bridges.IsingExchange.N_sits_at_exchange (c1 : (Nat × Nat) × Nat × Nat)
  (h : ObeliskV6.Cited.ENO.GradeOneClass c1 (ObeliskV6.Fusion.Ising.grade true).length) :
  c1 = ObeliskV6.Forms.Orthogonal.exchangeRel
-/
#guard_msgs in
#check ObeliskV6.Bridges.IsingExchange.N_sits_at_exchange

/--
info: 'ObeliskV6.Bridges.IsingExchange.exchange_satisfies' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.IsingExchange.exchange_satisfies

/--
info: ObeliskV6.Bridges.IsingExchange.exchange_satisfies :
  ObeliskV6.Cited.ENO.GradeOneClass ObeliskV6.Forms.Orthogonal.exchangeRel (ObeliskV6.Fusion.Ising.grade true).length
-/
#guard_msgs in
#check ObeliskV6.Bridges.IsingExchange.exchange_satisfies
