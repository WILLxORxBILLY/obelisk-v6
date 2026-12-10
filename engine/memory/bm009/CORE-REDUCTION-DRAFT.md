# Centered common-face core with both identity off-diagonals free

This is a restricted core, not an assumption about unrestricted competitors.
Set t=1+r, L=s-2r, d=s-r and

    C0=[[t,h],[-k,t]], CA=d*S0-r*S1, CB=-r*S0+d*S1.

With physical maps LA=C0^-1 CA, LB=C0^-1 CB, set R(tau)=I-LA-tau(LB-LA).
For the two determinant roots tau0,tau1, the exact pencil relation is

    tr(R(tau0)R(tau1))-1
      = L^2*((h+k)^2+4*t^2)/(2*(t^2+h*k)^2)-1.

Thus the centered shared-support condition F=0 becomes

    2*(t^2+h*k)^2 = L^2*((h+k)^2+4*t^2).

Put u=(h+k)/2, v=(h-k)/2 and w=sqrt(t^2+u^2). In the positive-determinant
regime the same equation is

    t^2+h*k = sqrt(2)*L*w,
    v^2 = w*(w-sqrt(2)*L).

The relation is symmetric in h,k. Preparation/readout capacity need not be.
This algebra therefore does not establish a symmetry of the full target.

For each reconstructed centered triangle with common positive pi and q1_x=1,
let W=C0*[1,Q]^-1's last two rows. Uniform scaling of Q by alpha requires

    alpha >= lambda*max_kj |W_kj|/pi_j,
    alpha <= 1/max_jc |Q_jc|.

Hence exact feasibility of that shape and gate pair is equivalent to

    lambda*max_kj |W_kj|/pi_j * max_jc |Q_jc| <= 1,

provided the reconstructed gates are nonnegative. The first computation only
samples this necessary/sufficient core capacity condition. It does not claim
exhaustive global coverage.
