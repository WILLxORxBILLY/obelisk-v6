# Bridge notes (2026-12-08)
- seam_fermion.py: free-fermion chain, weak bond t' between two leads at T_L,T_R (scattering steady state).
  Per mode k: e = m + D(b||fL) + D(a||fR), exact (err 1e-15), a=T fL+R fR, b=R fL+T fR,
  e = T(fL-fR)(ln fL/(1-fL) - ln fR/(1-fR)) = entropy production, m = s(a)+s(b)-s(fL)-s(fR) = L-R mutual info.
  MI across seam is volume-law, slope = int dk/2pi m(k) (fit matches to 6 digits). t'=1: slope 0 (log only).
  m symmetric under T<->R; heat only ~T. MI rate / entropy production: 0 (t'=1), .12 (.8), .47 (.5), .88 (.2), .99 (.05).
- Next: modular commutator in two-temperature state; topological bit between two edges U(1)_2.
- (Superseded by the CORRECTION two lines below: the first run had a convention bug, and the corrected run verifies the prediction.) modcomm.py RESULT: my CFT prediction J_mod=(pi/3)[eta(beta_l)-eta(beta_r)] FAILED on lattice. J_num ~1.5-1.8 (O(1), nearly T-independent), zero at TL=TR, odd under TL<->TR. Predicted ~ -0.02. Do NOT claim modular-commutator = geometric x heat current. Cause unknown (guess: band-edge modes; untested).
- Topological bit (U(1)_2 annulus, p_a ∝ Z_a(T1)Z_a(T2)): I -> exactly 1 bit when L*T/v >~ 5 on both rims; 0.60 bit at x=1; ->0 at low T. m=3 -> log2(3).
- CORRECTION: first modcomm run had a convention bug (paired C with conj of [h1,h2]; rho~exp(-c^dag H c) needs H=(ln((1-C)/C))^T). Fixed in modcomm2.py.
  VERIFIED: J_mod = i<[K_AB,K_BC]> = (pi c/3)[eta(beta_r) - eta(beta_l)], c=1, A left/B middle/C right, right-movers at T_l.
  eta(beta)=sinh(pi a/v beta) sinh(pi c/v beta)/(sinh(pi(a+b)/v beta) sinh(pi(b+c)/v beta)), v=2.
  ratios num/pred: 0.976,0.911(a=6),1.003,0.993,0.985,1.0004 (improves as T->0, sizes up). Zero at T_l=T_r; odd under swap.
  Small-interval expansion: J_mod ≈ (4 pi^2/3 v^2) * abc(a+b+c)/((a+b)(b+c)) * J_E, J_E=(pi c/12)(T_l^2-T_r^2); equal l: pi^2 (l/v)^2 J_E. c cancels.
- firstlaw.py / firstlaw2.py: NON-thermal state (right of a seam with bond t', right-movers a(k)=T fL + R fR, left-movers fR).
  J_mod / [(4 pi^2/3v^2) g J_E], g=abc(a+b+c)/((a+b)(b+c)): at l*T small -> 0.9925 (t'=1), 0.9936 (.6), 0.9960 (.3), 0.9970 (.15) at TL=.008;
  0.9987 (t'=1), 0.99956 (t'=.3) at TL=.004. So J_mod(small intervals) = geometry x heat current holds beyond thermal states (free fermions, numerics only).
- Literature status: two-temperature J formula = Zou et al Eq.(11) (already known). Small-interval reduction to heat current + non-thermal test: mine; Zou body has no "heat"/"energy current" outside reference titles (grep).
- Per-mode e=m+D+D is ELB(2010)/Micadei identity applied per scattering mode; T->0 limit of m matches Fraenkel-Goldstein Eq.(8) form; not stated in the 6 papers read by task_232.
