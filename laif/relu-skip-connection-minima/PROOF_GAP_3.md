# A gap in the stationary losses of absolute-value networks in dimension three

Let \(X\) have the standard Gaussian distribution in \(\mathbb R^3\), with coordinate vectors \(e_1,e_2,e_3\). Write \(K_w=|w\cdot X|\). For a finite list of rows \(w_i\in\mathbb R^3\), put
\[
 V=\sum_{j=1}^3 K_{e_j},\qquad S=\sum_i K_{w_i},\qquad
 r=S-V,\qquad F=\tfrac12\mathbb E r^2.
\]
We use the Gaussian \(L^2\) inner product and norm for random variables. Angles are between lines, so they lie in \([0,\pi/2]\). Define
\[
 t_j=\min_{i:w_i\ne0}\tan\angle(e_j,w_i),
\]
with value \(+\infty\) for a perpendicular line or an empty minimum.

**Theorem.** Suppose the first derivative of \(F\) vanishes in every nonzero row. If \(F>0\), then
\[
 F>0.0016,\qquad \max_j t_j>0.195.
\]
If at least one coordinate axis occurs among the rows, the maximum exceeds \(0.24375\). If two occur, it exceeds \(0.27\).

The hypothesis includes every local minimum, even when some rows vanish. The proof uses a function for each axis whose inner product with \(K_u\) is nonnegative outside a prescribed cap. Its inner product with the teacher is negative. We estimate the cost of using three such functions together.

## 1. Stationarity and two lower bounds

For \(w\ne0\) the derivative of \(K_w\) along \(a\) is \((a\cdot X)\operatorname{sgn}(w\cdot X)\) in \(L^2\). Indeed, the difference quotients converge almost surely and are bounded by \(|a\cdot X|\). Hence for every unit representative \(u\) of a nonzero row,
\[
 \langle r,(a\cdot X)\operatorname{sgn}(u\cdot X)\rangle=0
 \qquad(a\in\mathbb R^3).
\]
Taking the radial derivatives and adding with the row lengths as weights gives
\[
 J:=\langle r,S\rangle=0.
\]

Put \(T=0.27\). When all \(t_j\le T\), choose a nearest row line for each axis, represented by \(e_j+t_jv_j\) with \(v_j\) a perpendicular unit vector. Set
\[
 E_j=|X_j|-X_j\operatorname{sgn}(X_j+t_jv_j\cdot X),\qquad E=\sum_j E_j.
\]
Then \(\langle r,V-E\rangle=0\), so \(J=\|r\|^2+\langle r,E\rangle\).

For each axis we construct \(Q_j(t)\) for any \(0\le t\le T\) with
\[
 \langle Q_j(t),K_u\rangle\ge0\quad\text{if }\tan\angle(e_j,u)\ge t,
 \qquad \langle Q_j(t),V\rangle=-c(t)t^3.
\]
For slopes \(\tau_j\le\min(t_j,T)\) in this range, write \(Q=\sum_j Q_j(\tau_j)\) and \(g=\sum_j c(\tau_j)\tau_j^3\). Then \(\langle r,Q\rangle\ge g\) by nonnegativity on every row. We use
\[
 \begin{aligned}
 J&\ge g-\tfrac14\|Q-E\|^2,\\
 2F&\ge 2ag-a^2\|Q\|^2\qquad(a\ge0).
 \end{aligned} \tag{1}
\]
For the first inequality expand \(\|r+(E-Q)/2\|^2\) and use the identity for \(J\). We use this bound with all \(\tau_j=t_j\le T\). The second follows from \(\|r-aQ\|^2\ge0\) and needs only the cap restrictions. In particular we may use just one cap by taking the other slopes zero.

## 2. A function for one cap

Fix an axis \(e_j\) and write \(x=X_j,\ U=|x|,\ \rho=|X-xe_j|,\ z=U/\rho\), using Euclidean length for vectors. Put
\[
 k=2/\pi,\quad L=13/10,\quad h=3L/\pi,\quad C=2|X|/3.
\]
The Gaussian direction is uniform on the sphere and independent of the radius, whose mean square is 3. A signed coordinate on the unit sphere is uniform on \([-1,1]\), by the area of spherical strips. Thus \(\langle C,K_u\rangle=1\) for unit \(u\) and \(\|C\|^2=4/3\). Since \(U/|X|=z/\sqrt{1+z^2}\), we have
\[
 \mathbb E[\rho^2 g(z,\phi)]
 =3\int_0^\infty \operatorname{avg}_\phi g(z,\phi)\,(1+z^2)^{-5/2}\,dz,
\]
where \(\phi\) is uniform azimuth and any dependence on the sign of \(x\) is averaged first.

For \(0\le t\le T\) set
\[
 \begin{aligned}
 s&=\sqrt{1+t^2}, &p&=1-\arctan(t)/t,\\
 A&=\frac{h(s-13t/12)}{1+ktp-ks}, &B&=h+kA,\\
 H&=L\rho(t-z)_+(1+z^2)^{5/2}, &Q_j(t)&=H+t^2(AU-BC).
 \end{aligned}
\]
Here \(a_+=\max(a,0)\), and \(p(0)=0\). At \(t=0\) we have \(Q_j(0)=0\) and a zero gap gives \(E_j=0\). The scalar verification in Section 6 gives
\[
 2.67<A<3.43,\qquad B>2.94. \tag{2}
\]

Let \(t>0\), let \(u\) be unit and write \(b=\sqrt{1-(u\cdot e_j)^2}\). The cap condition is \(b\ge t/s\). We have
\[
 \langle U,K_u\rangle=k(b+\sqrt{1-b^2}\arccos b).
\]
Indeed, with \(\theta=\arcsin b\), polar integration in the plane of the two lines gives \(2/\pi\) times the integral of \(|\cos v\cos(v-\theta)|\) over \([-\pi/2,\pi/2]\). Splitting at \(\theta-\pi/2\) gives \(\sin\theta+(\pi/2-\theta)\cos\theta\) for this integral.

On \(0\le z\le t\), put \(w=z\sqrt{1-b^2}/b\le1\). Splitting the azimuthal integral at the zeros gives
\[
 m(w)=\operatorname{avg}_\phi|\cos\phi+w|
 =k(\sqrt{1-w^2}+w\arcsin w)\ge k(1+w^2/2).
\]
This follows from \(m'(0)=0\) and \(m''(w)=k/\sqrt{1-w^2}\ge k\) in the interior. The factor in \(H\) cancels the density, giving
\[
 \langle H,K_u\rangle=3Lb\int_0^t(t-z)m(w)\,dz.
\]
Integrating the two terms in the lower bound yields
\[
 t^{-2}\langle Q_j(t),K_u\rangle\ge
 P(b)=h\left(b+\frac{t^2}{12}(1/b-b)\right)
       +Ak(b+\sqrt{1-b^2}\arccos b)-B.
\]
The first term at \(b=t/s\) is \(13ht/(12s)\) and the coefficient of \(A\) there is \((1+ktp)/s\). Thus the choices of \(A,B\) give \(P(t/s)=P(1)=0\). At \(b=1\) the bound is exact.

To check the whole interval, put \(D(b)=b\arccos b/\sqrt{1-b^2}\). Then
\[
 P'(b)=h[1-t^2(1+b^{-2})/12]-AkD(b).
\]
On \([t/s,0.3]\) this is at least \(h[1-(1+2T^2)/12]-3.43\cdot0.3>0\), since \(\arccos b/\sqrt{1-b^2}\le\pi/2\) by concavity of sine. Also
\[
 D'(b)=\frac{\int_b^1 2\sqrt{1-v^2}\,dv}{(1-b^2)^{3/2}}\ge\frac23,
\]
by inserting a factor \(v\) in the numerator. Thus on \([0.3,1)\),
\(P''(b)\le hT^2/(6\cdot0.3^3)-2Ak/3<0\).
Concavity gives \(P\ge0\) up to 1.

Finally \(\langle H,U\rangle=3L\int_0^t(t-z)z\,dz=Lt^3/2\). The other two teacher terms vanish against \(Q_j(t)\) by equality at the equator. Therefore
\[
 c(t)=\frac{B-A}{t}-\frac L2
 =\frac{13h/12-A(t/(1+s)-kp)}s-\frac L2. \tag{3}
\]
The second expression follows from \(sB=13ht/12+A(1+ktp)\) and gives the limit at zero.

## 3. Norms for one axis

Write \(Z=t^2\) and suppress the argument \(t\). When \(E_j\) is used, its slope is \(t\). Define
\[
\begin{aligned}
 q&=L^2(1+Z/4+2Z^2/35)
  +t[(A-B)^2+B^2/3+AtL-2BL(1+2Z/25)],\\
 e&=\frac8\pi(1/3-2Z/5+3Z^2/7),\\
 d&=q+(1-AZ)e-\frac{12L}\pi(\pi/8-2/9)
       +2tB(1/2-3Z/8+5Z^2/16).
\end{aligned}
\]
We will use
\[
 \|Q_j\|^2\le qt^3,\qquad \|Q_j-E_j\|^2\le dt^3. \tag{4}
\]
For \(t>0\) the integration rule gives
\[
 \begin{aligned}
 \|H\|^2&=3L^2\int_0^t(t-z)^2(1+z^2)^{5/2}\,dz
 \le L^2t^3(1+Z/4+2Z^2/35),\\
 \langle H,C\rangle&=2L\int_0^t(t-z)\sqrt{1+z^2}\,dz
 \ge Lt^2(1+2Z/25).
 \end{aligned}
\]
Indeed on \([0,T^2]\) we have \((1+y)^{5/2}\le1+5y/2+2y^2\) by the second derivative bound and \(\sqrt{1+y}\ge1+0.48y\) by squaring. Expanding \(\|Q_j\|^2\) now gives the first estimate, since \(\|AU-BC\|^2=(A-B)^2+B^2/3\).

On the set where the two signs disagree \(E_j=2U\), and elsewhere \(E_j=0\). In the plane of \(e_j,v_j\) the disagreement consists of two sectors of angle \(\arctan t\). Measuring angle from the line \(x=0\) and using mean squared planar radius 2 gives
\[
 \|E_j\|^2=\frac8\pi\int_0^{\arctan t}\sin^2\theta\,d\theta
 =\frac{8t^3}\pi\int_0^1\frac{y^2}{(1+Zy^2)^2}\,dy\le et^3.
\]
We have \(2\langle U,E_j\rangle=\|E_j\|^2\). For fixed \(z\le t\) disagreement has azimuthal fraction \(\arccos(z/t)/\pi\), and for \(z>t\) it is impossible. Hence
\[
 \begin{aligned}
 \langle H,E_j\rangle&=\frac{6Lt^3}\pi\int_0^1(1-y)y\arccos y\,dy
 =\frac{6Lt^3}\pi(\pi/8-2/9),\\
 \langle C,E_j\rangle&=\frac{4t^2}\pi\int_0^1\frac{y\arccos y}{(1+Zy^2)^2}\,dy
 \le t^2(1/2-3Z/8+5Z^2/16).
 \end{aligned}
\]
Here we used \((1+w)^{-2}\le1-2w+3w^2\) for \(w\ge0\) in both upper bounds, and integration by parts gives
\(\int_0^1 y^n\arccos y\,dy=(n+1)^{-1}\int_0^{\pi/2}\sin^{n+1}\theta\,d\theta\).
The second square equals
\(\|Q_j\|^2+(1-AZ)\|E_j\|^2-2\langle H,E_j\rangle+2t^2B\langle C,E_j\rangle\).
Since \(1-AZ>0\), this proves (4), including the trivial case \(t=0\).

Section 6 verifies the following bounds on the entire interval \(0\le t\le T\).
\[
 4c-d>0.78-2.4t,\qquad 0.9c-0.45^2 q>0.166. \tag{5}
\]

## 4. Terms involving two axes

For distinct \(i,j\) and arbitrary slopes \(t_i,t_j\) in \([0,T]\), we claim
\[
 \langle Q_i,Q_j\rangle\le0.24t_i^2t_j^2,\qquad
 \langle E_i,E_j\rangle\le0.56t_i^2t_j^2,\qquad
 \langle Q_i,E_j\rangle\ge0. \tag{6}
\]
We may assume both slopes are positive.

### The two functions \(Q_i,Q_j\)

On the unit sphere the two signed coordinates \(x,y\) along the axes have density \(1/(2\pi\sqrt{1-x^2-y^2})\) on the unit disc, by adding the area elements of the two hemispheres. There
\[
 H_i=L(t_i\sqrt{1-x^2}-|x|)_+(1-x^2)^{-5/2}
 \le L(t_i-|x|)_+(1-x^2)^{-5/2}.
\]
The corresponding bound for \(H_j\) restricts the product to the rectangle \(|x|\le t_i,\ |y|\le t_j\). On it,
\[
 (1-x^2-y^2)^{-1/2}\le(1+0.6x^2)(1+0.6y^2),\qquad
 (1+0.6x^2)(1-x^2)^{-5/2}\le1+4x^2.
\]
Indeed \((1-w)^{-1/2}\le1+0.6w\) up to \(2T^2\), and \((1+0.6w)(1-w)^{-5/2}\le1+4w\) up to \(T^2\). Both left sides are convex, so the endpoint comparisons suffice. Using \(\int_{-t}^t(t-|x|)(1+4x^2)\,dx=t^2(1+2t^2/3)\) and restoring the mean squared radius gives
\[
 \frac{\langle H_i,H_j\rangle}{t_i^2t_j^2}
 \le\frac{3L^2}{2\pi}(1+2T^2/3)^2.
\]
We have \(\langle H_i,U_j\rangle=ht_i^2\), \(\langle H_i,C\rangle\ge Lt_i^2\) and \(\langle U_i,U_j\rangle=k\). Thus the remaining terms in \(\langle Q_i,Q_j\rangle/(t_i^2t_j^2)\) are at most
\[
 h(A_i+A_j)-L(B_i+B_j)+kA_iA_j-A_iB_j-A_jB_i+4B_iB_j/3.
\]
Substituting \(kA_i=B_i-h\) and its counterpart gives the total bound
\[
 \frac{\pi h^2}6(1+2T^2/3)^2+
 (4/3-\pi/2)B_iB_j+\tfrac L2(B_i+B_j)-\pi h^2/2.
\]
It decreases in each variable for \(B_i,B_j\ge2.94\), and at \(B_i=B_j=2.94\) it is less than \(0.24\).

### The two disagreements

Let \(x=X_i/X_\ell,\ y=X_j/X_\ell\) where \(\ell\) is the remaining index. The density for integration with weight \(X_\ell^2\) is
\[
 \frac{3}{2\pi}(1+x^2+y^2)^{-5/2}.
\]
Indeed the substitution \((X_i,X_j,X_\ell)=(rx,ry,r)\) has Jacobian \(r^2\), and the fourth moment of a standard Gaussian is 3. On the common disagreement set,
\[
 |x|\le t_i|a+by|\le t_i\sqrt{1+y^2},\qquad
 |y|\le t_j|c+dx|\le t_j\sqrt{1+x^2},
\]
where \(a^2+b^2=c^2+d^2=1\). Bounding the larger absolute ratio first gives \(\max(|x|,|y|)\le TD\), \(D=(1-T^2)^{-1/2}\), and then \(|x|\le t_iD,\ |y|\le t_jD\).

If \(|a|>|b|TD\), the sign of \(a+by\) is fixed. Disagreement forces \(x\) to have the opposite sign, up to null sets. The integral of \(2|x|\) over the resulting half interval is \(t_i^2D^2\). Otherwise \(|x|\le2t_iTD\), and both signs together give an integral at most \(8t_i^2T^2D^2\le t_i^2D^2\). In either case this enclosing interval is independent of \(y\). The identical argument for \(y\) gives a rectangle containing the common set. Integrating \(4|xy|\) there with the density bounded by \(3/(2\pi)\) proves the second estimate, since \(3D^4/(2\pi)<0.56\).

### The mixed term

Use \(t,A,B\) for axis \(i\). For unit \(u\) put \(y=(u\cdot e_i)^2,\ b=\sqrt{1-y}\). By symmetry \(f(y)=t^{-2}\langle Q_i,K_u\rangle\) depends only on \(y\). In the range \(0\le y\le T^2/(1+T^2)\) we have
\[
 f(y)=\frac{3L}{t^2}\int_0^t(t-z)b\,m(w)\,dz
       +Ak(b+\sqrt y\arcsin\sqrt y)-B,\qquad w=z\sqrt y/b .
\]
Here \(w\le T^2<1\). The integrand is smooth in \(y\) up to zero since \(m\) is even and analytic near zero. Using \(m(w)-wm'(w)=k\sqrt{1-w^2}\), differentiation gives
\[
 (2y\partial_y-1)[b\,m(w)]=-k\sqrt{1-w^2}/b,\qquad
 (2y\partial_y-1)[b+\sqrt y\arcsin\sqrt y]=-b.
\]
It follows that
\[
 2yf'(y)-f(y)\ge B-Akb-h/b=(1-b)(Ak-h/b)\ge0
\]
by (2) and \(2.67k>h\sqrt{1+T^2}\).

At \(v=e_j+t_jv_j\) we have \(y=(v\cdot e_i)^2/|v|^2\) in this range. The derivative of \(t^2|v|f(y)\) along \(e_j\) is \(t^2(f(y)-2yf'(y))/|v|\), since \(v\cdot e_j=1\) and \(i\ne j\). This is \(\langle Q_i,X_j\operatorname{sgn}(v\cdot X)\rangle\). Subtracting it from \(\langle Q_i,K_{e_j}\rangle=0\) proves the last part of (6).

## 5. Combining the bounds

If some \(t_j\ge T\), use only that cap at slope \(T\) in the second part of (1). With \(a=0.45\), (4) and (5) give
\[
 2F>0.166T^3>0.0032.
\]
The angle conclusion is immediate. This covers infinite gaps, including the empty student.

We now treat all \(t_j\le T\), including equality for the stronger conclusions about axes. Write \(S_m=\sum_j t_j^m\) and \(b=(S_3/3)^{1/3}\). If \(S_3=0\), then \(E=0\) and \(0=J=\|r\|^2\). Suppose \(S_3>0\). By (1), (4) and (6),
\[
 4\sum_j c(t_j)t_j^3\le\|Q-E\|^2
 \le\sum_j d(t_j)t_j^3+0.8\sum_{i\ne j}t_i^2t_j^2.
\]
Both mixed terms have negative signs in each ordered pair. By (5) at least one summand gives a strict inequality, so
\[
 0.78S_3<2.4S_4+0.8\sum_{i\ne j}t_i^2t_j^2
 =0.8(2S_4+S_2^2).
\]

For \(n\) positive entries,
\[
 2S_4+S_2^2\le(n+2)(S_3/n)^{1/3}S_3\le5bS_3 .
\]
Indeed, maximize the left side at fixed \(S_3>0\) over \(n\) nonnegative entries. A maximum exists by compactness. On the face of its positive entries, Lagrange multipliers make \(2t_i+S_2/t_i\) constant. Distinct positive entries \(a,d\) would give \(2ad=S_2\ge a^2+d^2\), an impossibility. For \(m\) equal positive entries the ratio to \(S_3^{4/3}\) is \((m+2)/m^{1/3}\), increasing for \(m=1,2,3\).

Consequently \(\max_j t_j\ge b>0.78/4=0.195\). With two positive entries the maximum exceeds \(0.78/(0.8\cdot4)=0.24375\). A single positive entry would exceed \(0.325\), impossible in this range. This proves the stronger angle conclusions as well.

Finally Cauchy's inequality gives \(S_4\ge S_2^2/3\), and the power mean inequality gives \(S_2\le3b^2\). Hence
\[
 \sum_{i\ne j}t_i^2t_j^2=S_2^2-S_4\le2S_2^2/3\le2bS_3.
\]
Apply the second part of (1) with all three caps and \(a=0.45\). By (4), (5) and (6),
\[
 2F>0.166S_3-0.45^2\cdot0.24\sum_{i\ne j}t_i^2t_j^2
 \ge3b^3(0.166-2\cdot0.45^2\cdot0.24b)>0.0032.
\]
The polynomial increases on \([0.195,0.27]\) and its value at the left endpoint is \(0.00327098312775\). This proves the theorem.

## 6. Exact scalar verification

All terminating decimals denote rationals. The accompanying [`sim/certify_gap_3.py`](sim/certify_gap_3.py) verifies (2) and (5) by interval arithmetic on the closed intervals
\([i/10000,(i+1)/10000]\), \(0\le i<2700\). It also checks the fixed numerical comparisons used above. Run it with standard Python 3 and assertions enabled.

Endpoints are integers in units of \(1/M\), \(M=10^{15}\). Addition and negation are exact. Products use all four endpoint products, rounding the minimum down and the maximum up after division by \(M\). Reciprocals use \(M^2\) divided by the endpoints in reverse order, with a check that the lower endpoint is positive. For a square root the program multiplies the endpoints by \(M\) and takes integer square roots, adding one unit at the upper end. Every strict comparison separates the two closed intervals.

For \(z=t^2\), the alternating series gives
\[
 \frac{\arctan t}{t}\in\sum_{j=0}^8\frac{(-z)^j}{2j+1}
       +[-z^9/19,0],
\]
including the limit at zero. The program evaluates the polynomial by Horner's rule and then adds the remainder interval. For \(\pi\) it uses \(16\arctan(1/5)-4\arctan(1/239)\). Indeed the tangent of \(4\arctan(1/5)\) is \(120/119\), and subtracting \(\arctan(1/239)\) gives an angle in the first quadrant with tangent 1. Each arctangent is enclosed between its first twelve and first thirteen alternating terms.

## Consequences

**Positive measures.** The theorem also holds for \(S=\int K_u\,d\mu(u)\) with a finite positive measure on the space of lines, using unit representatives. Assume the stationarity equations of Section 1 for almost every line and take the gaps over the support. The equations extend to the support by dominated convergence in local choices of orientation. Their radial parts integrate to \(J=0\). The support is compact, and every nonnegative cap pairing integrates to a nonnegative number. These are all the properties of a finite list used in the proof. For the zero measure take all gaps infinite.

**ReLU students.** Let the teacher be \(\sum_j(X_j)_+\) and the student \(\sum_i(w_i\cdot X)_++\ell\cdot X\) with a learned linear term. By \(x_+=(|x|+x)/2\) and orthogonality of even and odd functions, the half mean squared loss is
\[
 \frac F4+\frac12\left|\ell+\frac12\left(\sum_i w_i-\sum_j e_j\right)\right|^2.
\]
At stationarity in \(\ell\) the square vanishes, and its derivatives in the rows vanish too. Thus the loss at the best linear term is \(F/4\). Every positive-loss stationary student has loss greater than \(0.0004\) and satisfies the same angle bounds.

