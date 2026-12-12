# Sharp necessity at the witness weights

Suppose six vertices in the five-cube enclose \(cB_1^5\), and the origin weights of the simplex are, up to permutation,
\[
             p=(1,1,1,1,1,c)/(5+c).
\]
Then \(c\le a=3-4\sqrt3/3\). Equality is attained by the table in `six_simplex.md`. The weight hypothesis alone suffices. No cyclicity, sign pattern or equality of primal and dual vectors is assumed.

**Proof.** Suppose \(c>a\) and set \(h=1-c\), so \(0\le h<1/3\). Use the barycentric dual rows \(q_j\), primal rows \(v_j\) and matrices \(x=(v+q)/2\), \(z=(v-q)/2\) as in `six_universal.md`. Thus \(x_j\cdot x_k-z_j\cdot z_k=c(\delta_{jk}/p_j-1)\), both weighted means vanish and \(x^\top \operatorname{diag}(p)x-z^\top \operatorname{diag}(p)z=cI\).

The last row satisfies \(q_6\cdot v_6=5\), so it saturates every entry of both vectors with matching signs. Flip coordinates to make it all negative. In the ordinary five-by-five block, write \(X,Z\) for any corresponding row or any corresponding column of \(x,z\). For rows use the cross product with the last row, in both directions, and the diagonal identity. For columns use the weighted means and the diagonal of the weighted covariance. In either case
\[
 \sum X_i=c,\qquad \sum Z_i=0,\qquad
 \|X\|^2-\|Z\|^2=N=c(4+c)>3+\tfrac52 h^2.
\]
The strict inequality is exactly \(3c^2-18c+11<0\).

Each such \(X\) has exactly two negative and three positive entries. If at most one is negative, the positives sum to at most \(1+c\) and the total squared norm is at most \(2+c^2\). If at most two are positive, the negative magnitudes sum to at most \(2-c=1+h\), giving squared norm at most \(3+h^2\). Both are impossible. These estimates use that numbers in \([0,1]\) of sum at most \(1+u\), \(0\le u\le1\), have sum of squares at most \(1+u^2\), by concentrating mass at the endpoints.

The five column sign pairs are distinct. Indeed equal signs in two columns \(k,l\), including the common last row, imply for every row
\[
 x_{jk}x_{jl}-z_{jk}z_{jl}\ge |x_{jk}|+|x_{jl}|-1
\]
since \(|z_{ji}|\le1-|x_{ji}|\). The weighted sum on the left is zero, while on the right it is at least \(2c-1>0\). Every ordinary row is negative twice, so the five pairs constitute a simple 2-regular graph on five ordinary rows. It must be a five-cycle. Order the ordinary rows accordingly.

For each column on these five rows, write \(X=(-A,-B,P,Q,R)\) up to cyclic shift, with magnitudes in \([0,1]\). Write \(D=\min(P,Q,R)\), and let \(T(Y)=\sum_i Y_iY_{i+1}\) cyclically. We will prove
\[
                 T(X)-T(Z)>-c.
\]
Since \(\sum Z_i=0\), the five-cycle Fourier eigenvalues give \(T(Z)\le\cos(2\pi/5)\|Z\|^2\le\|Z\|^2/2\). Indeed the symmetric matrix representing \(T\) averages the two cyclic neighbors, so the eigenvalue at frequency \(k\) is \(\cos(2\pi k/5)\), and the constant coefficient vanishes.

The key identity is
\[
 1+T(X)=(1-A)(1-B)+B(1-P)+A(1-R)+Q(P+R).
\]

* If \(A,B\ge D\), the right side is at least \(2D\). Also \(A+B\le2+D-c=1+D+h\), so
\[
 \|Z\|^2=\|X\|^2-N\le 3+D^2+(D+h)^2-N
 <(D-h/2)(2D+3h).
\]
Here the square bound still holds if \(D+h>1\), by the trivial bound of two. In particular \(D>h/2\). Since \(2D+3h<3\), we get \(T(Z)<2D-h\).
* If exactly one of \(A,B\) is below \(D\), the identity gives \(1+T(X)\ge D(1+D)\). Now \(\|X\|^2\le3+2D^2\), which implies \(D>h\) and \(T(Z)<D^2\).
* If both are below \(D\), then \(1+T(X)\ge2D^2\). Now \(\|X\|^2\le2+3D^2\le3+2D^2\), giving \(D^2>1/3>h\) and \(T(Z)<D^2\).

All cases give the claimed strict inequality. But summing over the five columns gives precisely \(-5c\), since the cross identity on each of the five adjacent pairs of ordinary rows is \(-c\). This contradiction proves the bound.

The [global classification](six_sharp.md) derives these weights for every optimal simplex.
