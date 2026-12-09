# A flat interface can fit both dipole readings

A homogeneous flat interface with one tilted, grounded plane can match the two absolute cone dipole readings with the same masks, coefficient and unit gains. Adding the wall changes the surroundings. A third, independently calibrated source type tests that change.

## Fit both returns with two wall parameters

Put the private and shared pads a distance $D=\sqrt2(q-p)$ apart along the flat coordinate $s$, with centers at 0 and $D$. One side of a grounded plane contains both pads. Their perpendicular distance to the wall at any point is $d(s)=\beta(B+s)$, where the unit wall normal has tangential component $-\beta$ and component $\gamma=\sqrt{1-\beta^2}$ along the dipole. Continue the flat transmitting surface only on the accessible side of the wall. The wall and the interface can meet well outside the pads.

To set the potential to zero at the wall, subtract the free-space potential of the reflected source in the monopole Green function and differentiate in the original source's dipole direction. For a sender at $y$ and a receiver at $x$ on the flat interface, the direct dipole term is zero, leaving the image kernel

$$K(x,y)=-\frac{2\gamma d(x)}{4\pi[\rho^2+4d(x)d(y)]^{3/2}},\qquad \rho=|x-y|.$$

The forward/reverse magnitude ratio is a weighted average of $(B+s_q)/(B+s_p)$ over the two pads. Take $2\le B/D\le4$. At the left endpoint every such ratio exceeds 1.49. At the right endpoint every ratio is below 1.26. These straddle the entire certified cone interval.

For any such $B$ the reverse return can be made equal to the cone's by a continuous choice of tilt. On $10^{-10}\le\beta\le0.01$, the checker bounds the derivative of the log of the pointwise kernel magnitude with respect to $\log\beta$ below by 0.9. The reverse magnitude at the two ends brackets the cone value uniformly in $B$. It follows that the matching tilt exists uniquely **in this interval** and depends continuously on $B$. The directional ratio at this tilt crosses the cone target by the intermediate value theorem. The same argument works in a disjoint family by using $\gamma$ as the small parameter. [Rational bracketing and numerical fits](backing.py) · [Certificate](certificate.json)

For the nearly parallel fit, $B/D≈2.99999762$ and $\beta≈2.20752\times10^{-7}$. The wall lies about $1.17\times10^{-7}$ model lengths from the private center. For the nearly perpendicular fit $B/D≈3.00010662$ and $\gamma≈7.57258\times10^{-5}$. That wall is about 0.53035 model lengths from the same center. Independent image integration reproduces the target in both directions. A very close wall is only one realization.

## One calibrated additional drive

Keep the same two masks and send ordinary **monopole flux** in place of the potential jump. Let $M$ be the other patch's averaged potential. For the same positive coefficient and calibrated flux, every homogeneous flat fixture with passive grounded Dirichlet obstacles satisfies

$$M_{\rm flat,grounded}\ \le\ M_{\rm flat,free}\ <\ M_{\rm cone,free}.$$

The first inequality follows from the maximum principle for the positive Green function: removing a grounded obstacle allows a greater or equal potential from a positive source. Equivalently, for a single wall the positive image monopole is subtracted. Both patches must remain accessible. The second follows because a straight line in the common developed chart lifts to a curve of the same length on the cone. The ambient chord is strictly shorter whenever the two azimuths differ. These pairs have positive measure, and both mask weights are positive.

The ordinary return is about $4.29306\times10^{-7}$. The exact bounds put the cone's excess over the free plane between $4\times10^{-19}$ and $5\times10^{-19}$. Direct integration of the difference gives $4.47971\times10^{-19}$, about one part in $10^{12}$ of the return. This is ordinary distance measurement. The absolute inequality rules out both wall fits with the coefficient fixed, even though either wall matches the two dipole tests. The nearly parallel wall's own monopole return is about $5.02116\times10^{-19}$, and this is the return in the presence of the wall. [Exact gap bounds](check.py) · [Numerical replay](replay.py)

Changing one more assumption gives another exact rival. If the flat medium's constant coefficient $\kappa$ is unknown, a prescribed physical flux gives $M(\kappa)=M(1)/\kappa$. Multiplying the coefficient on both sides leaves the prescribed-jump dipole solution unchanged. For **either** wall fit set $\kappa_{\rm flat}/\kappa_{\rm cone}=M_{\rm wall}(1)/M_{\rm cone}(1)>0$. It matches all three calibrated measurements. It is about $1.17\times10^{-12}$ for the nearly parallel wall and **0.857148** for the nearly perpendicular one. The latter needs only about a 14.3% change in conductivity. This freedom disappears when both models must use the same independently measured coefficient. The three numbers alone do not establish that equality.
