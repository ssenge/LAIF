# A loss threshold that does not depend on the size of the problem

Let $X$ be standard Gaussian in $\mathbb R^d$, $1\le k\le d$, and let $e_1,\ldots,e_k$ be orthonormal. Use any finite number of rows $z_i\in\mathbb R^d$ and either pair of functions
$$
\begin{array}{c|c|c}
 &f& f_*\\ \hline
\text{absolute value}&\sum_i |z_i|\,|z_i^TX|&\sum_a |e_a^TX|\\
\text{ReLU}& b^TX+\sum_i |z_i|(z_i^TX)_+&
 b_*^TX+\sum_a(e_a^TX)_+
\end{array}
$$
where $b_*$ is arbitrary. Use $\mathcal L=\mathbb E(f-f_*)^2/2$ and Euclidean gradient flow in all student parameters, including $b$ when present.

**Theorem.** There are absolute constants $c,c',C>0$ such that at every parameter with $\mathcal L\le c$,
$$
 \|\nabla\mathcal L\|\ge c' k^{-\alpha}\mathcal L^{3/4},
 \qquad
 \alpha=\begin{cases}1/4&\text{absolute value},\\3/4&\text{ReLU}.\end{cases}
$$
From any time $t_0$ in this sublevel the parameters converge to an exact fit and
$$
 \mathcal L(t)\le
 [\mathcal L(t_0)^{-1/2}+(c')^2 k^{-2\alpha}(t-t_0)/2]^{-2}
 \quad(t\ge t_0),
$$
with value zero for zero initial loss. In particular reaching $2^{-584}k^{-110}$ takes at most $Ck^{113/2}$ additional time.

## Proof

Use $C$ for increasing absolute upper bounds. Write $\phi(x)=|x^TX|$, $\mu=\sqrt{2/\pi}$, $\bar f=f-\mathbb Ef$, $F(x)=\overline{\phi(x)}=\phi(x)-\mu|x|$. Put
$$
 w_i=|z_i|z_i=r_i u_i,\quad r_i=|z_i|^2,\quad S=\sum_i r_i,\quad
 G=\sum_i\phi(w_i),\quad G_*=\sum_a\phi(e_a),\quad
 g=G-G_*,\quad\delta=\|g\|_2,\quad L=\delta^2/2 .
$$
Here $u_i=z_i/|z_i|$ for nonzero rows. Zero rows have zero output and derivative and are omitted. For $x\ne0$ the Gaussian $L^2$ derivative is
$D\phi(x)y=\operatorname{sign}(x^TX)y^TX$ by dominated convergence, with the difference quotient error dominated by $2|X|$ for unit increments. It is homogeneous of degree zero under positive dilation. The row derivative at zero follows from $\|\phi(w_i)\|_2=r_i$.

We first work with $L$, freely reversing individual rows by orthogonal changes of parameters. For $0<\delta\le c_0$ we will construct a parameter vector $D$ such that
$$
 \|g-DG[D]\|_2\le .8\delta,\qquad
 \|D\|^2\le C\sqrt k\,\delta .                                      \tag{1}
$$
Indeed $\langle\nabla L,D\rangle\ge .2\delta^2$ then gives the asserted even bound.

### Kernel and moments

For nonzero $x,y$ put $q=\widehat x\cdot\widehat y$, hats denoting normalization. Then
$$
 K(x,y)=\langle F(x),F(y)\rangle
 =\mu^2|x||y|J(q),\qquad J(q)=\sqrt{1-q^2}+q\arcsin q-1 .
$$
For unit vectors at angle $\theta$, the Gaussian planar squared radius has mean two. Splitting at the zeros gives the integral of $|\cos t\cos(t-\theta)|$ over a period $2\pi$ as $2(\sin\theta+(\pi/2-\theta)\cos\theta)$. This gives the formula including collinear pairs by continuity or direct evaluation. Since $J'=\arcsin$, the series of $J$ has positive even coefficients starting with $1/2,1/24$ in degrees two and four, by integrating the binomial series of $(1-q^2)^{-1/2}$ twice. The sum at one is finite by monotone convergence. In particular $0\le J(q)\le Cq^2$.

For fixed unit $y$, $K(\cdot,y)$ has uniformly Lipschitz Hessian on $1/2\le |x|\le2$. Indeed with $u=\widehat x$, $v=y-qu$, its gradient divided by $\mu^2$ is $uJ(q)+v\arcsin q$, and its Hessian divided by $\mu^2$ is
$$
 |x|^{-1}\left[(|v|-1)(I-uu^T)+vv^T/|v|\right].
$$
The last quotient extends by zero and is Lipschitz by its bounded derivative away from zero and continuity through zero. The gradient formula extends continuously, and integrating on lines across a pole gives the displayed Hessian there as well (on the polar line the radial second derivative is zero). The gradient is jointly Lipschitz in the two unit directions since $\arcsin q$ is $\pi/2$ minus spherical distance and that distance is bounded by $\pi/2$ times chord length.

Squaring the uncentered residual using the series gives
$$
 |S-k|+\sum_{j=2,4}\left\|\sum_i r_i u_i^{\otimes j}-\sum_a e_a^{\otimes j}\right\|_F
 \le C\delta .
$$
Indeed the constant term is $\mu^2(S-k)^2$ and each power contributes its coefficient times $\mu^2$ times the squared tensor error. Thus $D_a=\sum_i r_i u_{ia}^2(1-u_{ia}^2)$, $u_{ia}=u_i\cdot e_a$, has $\ell^2$ norm at most $C\delta$ by the two diagonals.

Take the closed caps $I_a$ about the lines $e_a$ with $u_{ia}^2\ge(1+h_0^2)^{-1}$, $h_0=1/16$, and let $I_*$ be their complement. They are disjoint by orthogonality. Orient both sides toward $e_a$ and write on $I_a$
$$
 u_i=c_i(e_a+v_i),\quad v_i\perp e_a,\quad s_i=|v_i|\le h_0,\quad
 c_i=(1+s_i^2)^{-1/2},\qquad p_i=r_i c_i .
$$
Put $P_a=\sum_{I_a}p_i$, $Z_a=\sum_{I_a}p_i v_i$, $E_a=\sum_{I_a}p_i s_i^2$,
$V=\sum_{a,i\in I_a}p_i v_i v_i^T$, $V_*=\sum_{I_*}r_i u_i u_i^T$. With Euclidean norms on families, including vector families,
$$
 \|P-\mathbf1\|_2+\|Z\|_2+\|E\|_2+\|V\|_F+\|V_*\|_F\le C\delta.       \tag{2}
$$
In fact $\sum_{i\notin I_a}r_i u_{ia}^2+\sum_{I_a}r_i s_i^2\le C D_a$ by the fixed cutoff. This gives the mass and square bounds from the quadratic diagonal since $|c_i^j-c_i|\le Cs_i^2$ for $j=2,4$. Project the fourth error with three slots fixed at $e_a$ onto $e_a^\perp$ in its last slot. Outside the cap the norm contribution is bounded by $\sum_{i\notin I_a}r_i |u_{ia}|^3$, inside the result differs from $Z_a$ by at most $CD_a$. These slices have sum of squared norms bounded by the squared tensor norm. In the quadratic expansion the coefficients $\sum_{I_a}r_i c_i^2-1$ and $\sum_{I_a}r_i c_i^2v_i$ therefore have family norms $O(\delta)$. Multiplying by $e_a$ in one slot preserves these norms after summation. The remaining matrix $V_*+\sum_{a,i\in I_a} r_i c_i^2v_i v_i^T$ has Frobenius norm $O(\delta)$ and dominates both $V_*$ and $V/2$. Here and below $0\preceq B\preceq A$ implies $\|B\|_F^2\le\operatorname{tr}(AB)\le\|A\|_F\|B\|_F$.

### A common scale

For $t=h_0 2^{-l}$, $l\ge0$, let $m_a(t)$ be the sum of $p_i$ in $I_a$ with $t/2<s_i\le t$. Then
$$
 \sum_{a,t} t^3m_a(t)^2\le C\delta^2 .                                 \tag{3}
$$
Write $\rho$ for the standard normal density and take $\chi(y)=16(y-1)^2(2-y)^2$ on $[1,2]$, zero elsewhere. Use the tests $t^{-2}\chi''(x/t)/\rho(x)$ in $x=e_a^TX$. Their norms are at most $Ct^{-3/2}$ by integration on $[t,2t]$. They are mutually orthogonal by disjoint interiors for one coordinate and by independence and zero integrals against $\rho$ for distinct coordinates. Conditional on $Y=X-xe_a$, each teacher is affine on this interval. Integration twice by parts, using the vanishing endpoint values and first derivatives, gives for student $i$ with $u_{ia}\ne0$ the pairing
$2r_i|u_{ia}|\mathbb E\chi(-u_i^TY/(tu_{ia}))$, and zero otherwise. All terms are nonnegative. On the specified shell the argument is normal with standard deviation in $[1/2,1]$, so the expectation is bounded below by an absolute positive constant by integration on $[5/4,7/4]$. Bessel's inequality for the normalized tests proves (3).

For a small $\epsilon\in(0,1/4)$ take a dyadic $h\le\min(\epsilon,1/32)$ from the same sequence. Put
$$
 N_a=\{i\in I_a:s_i\le h\},\quad
 (R_a,M_a,A_a)=\sum_{N_a}p_i(1,v_i,s_i^2),\qquad B_a=P_a-R_a .
$$
We can choose $h$ simultaneously for all axes so that
$$
 \|A\|_2/\sqrt h+\sqrt h\,\|M\|_2+h^{3/2}\|B\|_2\le\epsilon\delta,\quad
 \max_a|R_a-1|\le\epsilon .                                             \tag{4}
$$
Indeed put $d_a(t)=t^{3/2}m_a(t)$. The three quantities before taking family norms are bounded respectively by
$$
 \sum_{t\le h}(t/h)^{1/2}d_a(t),\qquad
 \sqrt h\,|Z_a|+\sum_{t>h}(h/t)^{1/2}d_a(t),\qquad
 \sum_{t>h}(h/t)^{3/2}d_a(t).
$$
Zero slopes contribute only to mass. Each shifted sequence in the scale index has joint $\ell^2(a,h)$ norm at most $\|d\|_2$ after zero extension. The geometric weights are summable and $\sum_h h\le2h_0$. Thus the sum over $h$ of the squares of the first left side in (4) is at most $C\delta^2$. Among the first $N>C/\epsilon^2$ eligible scales one works. With $h_{\min}$ the last of these scales, $\|R-\mathbf1\|_2\le(C+\epsilon h_{\min}^{-3/2})\delta$ by (2). Take $c_0$ sufficiently small for the second bound and $\sqrt{c_0}\le h_{\min}$. We specify $\epsilon$ below with constants independent of the scales.

### Two tests on a cap

For $v\perp e_a$, $s=|v|\le h$, put
$$
 q_a(v)=\phi(e_a+v)-\phi(e_a)-D\phi(e_a)v,\quad
 w_a(v)=q_a(v)-\tfrac12Dq_a(v)v,\quad
 b_a(v)=q_a(v)-(s/h)^2q_a(hv/s),
$$
all zero at zero. Let $Q_a,W_a,T_a$ be the sums of $q_a,w_a,b_a$ with weights $p_i$ on $N_a$, respectively, and $U^2=\sum_a\|Q_a\|_2^2$. We claim
$$
 \|W_a\|_2\le .51\|Q_a\|_2,\qquad
 \|\bar T_a-Q_a\|_2\le C A_a/\sqrt h .                                   \tag{5}
$$
Conditional on $Y=X-(e_a^TX)e_a$, write $l=|v^TY|$, $x=|e_a^TX|$. On the side opposite to $v^TY$ and $0<x<l$, the functions $q,w$ are $2(l-x),l-2x$ and elsewhere zero almost surely. For lengths $l\le l'$ on the same side, integration in Lebesgue measure gives products with integrals
$$
 I_w=l^3/3,\qquad I_q=2l^2l'-2l^3/3,\qquad
 I_w\le I_q/4,\qquad \int |ww'|\le l^2l'\le I_q .
$$
Here primes on functions denote the second interval. Opposite sides have zero product. To account for the normal density integrate the transverse Gaussian in the span of the two slopes, of dimension $n=1,2$ for nonzero slopes. At fixed transverse direction write the radius as $R$ and $x=Ry$. The product and differential supply $R^3$, so integrating $R^{n+2}\exp(-(1+y^2)R^2/2)$ gives the factor $(1+y^2)^{-(n+3)/2}$ relative to using the coordinate density at zero. On the common interval $0\le y\le h$ this lies between $1-5h^2/2$ and one. Hence each $w$ pairing is at most
$$
 \frac{1/4+5h^2/2}{1-5h^2/2}<.51^2
$$
times the corresponding $q$ pairing for $h\le1/32$. Sum with positive weights.

The bounded density gives $\|q_a(v)\|_2^2\le C\mathbb E l^3\le Cs^3$ and $\mathbb E q_a(v)\le Cs^2$. Subtracting the scaled triangles of length parameter $h$ costs $C A_a/\sqrt h$ in norm and centering costs $CA_a$, proving (5). For $y\perp e_a$ we also have
$$
 \|Dq_a(v)y\|_2^2\le C\mathbb E[l(y^TY)^2]\le Cs|y|^2,\qquad
 |\langle\bar b_a(v),D\phi(e_a)y\rangle|\le Cs^2|y|.
$$
The first follows from the sign change interval. For the second, $D\phi(e_a)y$ has zero mean, and the integral against one triangle is bounded by $C\mathbb E[l^2|y^TY|]\le Cs^2|y|$ by Cauchy-Schwarz. The rescaled triangle has the same bound.

### Pairings on different lines

For either centered test $\bar b_a(v),\bar w_a(v)$ with $v=sn$, $s>0$, $|n|=1$, let $\Pi$ project onto $\operatorname{span}(e_a,n)$. Its pairing $f_a(y)$ with $\phi(y)$ is obtained from $f(t)=K(e_a+tn,y)$ by one of
$$
 f(s)-f(0)-sf'(0)-(s/h)^2[f(h)-f(0)-hf'(0)],\qquad
 f(s)-f(0)-s(f'(s)+f'(0))/2.
$$
Both vanish on quadratics, including lower degrees. The Taylor remainders for value and derivative at $t$ are bounded by $Ct^3$ and $Ct^2$ times the Lipschitz constant of $f''$. Thus $|f_a(y)|\le Chs^2|y|$ by the kernel regularity. Whenever $1/2\le |y|\le2$ and the correlations for $0\le t\le h$ stay a fixed absolute distance from $\pm1$,
$$
\begin{aligned}
 |f_a(y)|&\le Chs^2|\Pi y|^2,\\
 |\partial_z f_a(y)|&\le Chs^2(|\Pi y|\,|\Pi z|+|\Pi y|^2|z|),\\
 |\partial_z^2 f_a(y)|&\le Chs^2(|\Pi z|^2+|\Pi y|^2|z|^2).
\end{aligned}                                                             \tag{6}
$$
Indeed $J(q)=q^2 j(q)$ with smooth $j$ on this compact interval. In $K(x,y)$ factor out $(x\cdot y)^2$. Three $t$ derivatives retain two factors bounded by $C|\Pi y|$. Each $y$ derivative may replace one by a factor bounded by $C|\Pi z|$. Derivatives on the remaining smooth factor cost at most an absolute constant for unit increments by the chain rule for norms and inner products. Absorb the mixed product in the last bound by $2ab\le a^2+b^2$.

For two tests at distinct axes with slopes $sn,tm$ the pairing is bounded in modulus by
$$
 Ch^2s^2t^2\big((n\cdot e_b)^2+(m\cdot e_a)^2+(n\cdot m)^2\big).
$$
Indeed the correlations are at most $2h+h^2$ in modulus. Apply the Taylor bounds successively, using the derivative of order three in each variable. Each of the two numerator factors and its derivatives is bounded by the sum of the three absolute inner products by expanding $(e_a+\xi n)\cdot(e_b+\eta m)$. Put
$$
 V_N=\sum_{a,i\in N_a}p_i v_i v_i^T,\quad
 D_A=\sum_a A_a e_a e_a^T,\quad H_0=D_A+V_N=\sum_{a,i\in N_a}p_i s_i^2\Pi_i ,
$$
omitting zero slopes in the projection sum. The weighted cross bound sums to at most
$Ch^2(2\operatorname{tr}(V_N D_A)+\operatorname{tr}(V_N^2))\le Ch^2\delta^2$
by (2), since $V_N\preceq V$ and $A_a\le E_a$. The same holds with extra factors $1/R_a,1/R_b$ by (4). Adding the diagonal blocks using (5) and contraction under centering gives
$$
 \left\|\sum_a\bar T_a\right\|_2\le U+C(\epsilon+h)\delta,\qquad
 \left\|\sum_a\bar W_a/R_a\right\|_2\le .51 U/(1-\epsilon)+Ch\delta .       \tag{7}
$$

We next show
$$
 \left|\sum_a\left\langle\bar T_a,\,
 g-\sum_{I_a}p_i\phi(e_a+v_i)+\phi(e_a)\right\rangle\right|
 \le Ch\delta^2 .                                                         \tag{8}
$$
The outside rows have angular separation at least $\arctan h_0-\arctan(h_0/2)>0$ from both test poles. Their cost by (6) is at most $Ch\operatorname{tr}(H_0 V_*)$. For another cap $b\ne a$ expand $f_a(e_b+v_j)$ at $e_b$ through degree one. The correlations along the segments are bounded by $h+h_0+hh_0$. With $d_b=e_b^TH_0 e_b$, the summed constant term after subtracting teachers costs at most $Ch\sum_b d_b|P_b-1|$. For the remainder use
$|\Pi(e_b+\xi v_j)|^2\le2|\Pi e_b|^2+2|\Pi v_j|^2$ for $0\le\xi\le1$. The sum costs at most
$$
 Ch\left(\sum_b d_b E_b+\operatorname{tr}(H_0 V)\right).
$$
These bounds are $O(h\delta^2)$ since $\|d\|_2\le\|H_0\|_F\le C\delta$.

In the linear term $\partial_{Z_b} f_a(e_b)$ separate $J(q)=q^2/2+q^4 j_4(q)$. The second term retains at least three projection factors by the proof of (6), and so costs at most $Ch\sum_b d_b|Z_b|$. For the first term the test yields $y^TH_i y/|y|$, where $H_i$ is the functional on $\mu^2xx^T/(2|x|)$, $x=e_a+tn$. It is supported on $\Pi_i$ and has operator norm at most $Chs_i^2$ by the Taylor bound applied to unit quadratic forms. Thus $H=\sum p_i H_i$ over all near tests has $\|H\|_F\le Ch\|H_0\|_F$ since the sums of the positive and negative parts are each dominated by $ChH_0$. As $Z_b\perp e_b$, including all pairs gives
$$
 \left|2\sum_b Z_b^T H e_b\right|\le 2\|Z\|_2\|H\|_F .
$$
Deleting the same-axis terms costs at most $Ch\sum_b A_b|Z_b|$. This proves (8).

On its own cap the near sum minus teacher is
$Q_a+(R_a-1)\phi(e_a)+D\phi(e_a)M_a$. The remaining cap rows and the last two explicit terms together cost in the pairing at most
$$
 C\sum_a [h A_a(B_a+|R_a-1|)+A_a|M_a|]\le C(\epsilon+h)\delta^2 .
$$
Here we used the uniform pairing bound, the derivative estimate after (5), $|R_a-1|\le |P_a-1|+B_a$, and paired $\|A\|_2/\sqrt h$ with $h^{3/2}\|B\|_2$ and $\sqrt h\|M\|_2$. By (5) replacing $\bar T_a$ by $Q_a$ against $Q_a$ costs at most $C\epsilon\delta U$ in sum. Hence (7), (8) and Cauchy-Schwarz give
$$
 U^2\le\delta[U+C(\epsilon+h)\delta]+C\epsilon\delta U+C(\epsilon+h)\delta^2,
 \qquad U\le (1+C\epsilon)\delta ,
$$
the latter by division by $U$ when $U>\delta$.

### Centered derivatives

Let $\lambda_i=p_i/R_a$ on $N_a$. For $y_a\perp e_a$ we have
$$
 \left\|\sum_{a,i\in N_a}\lambda_i
 [DF(e_a+v_i)-DF(e_a)]y_a\right\|_2^2
 \le C(h+\delta)\sum_a|y_a|^2 .                                           \tag{9}
$$
Within each axis use Jensen, contraction under centering and the derivative estimate after (5). This gives $Ch\sum_a|y_a|^2$. For the other pairs let $x_i=u_i$, $x_i^0=e_{a(i)}$ and form matrices $B,B^0$ of columns $\sqrt{\lambda_i}x_i,\sqrt{\lambda_i}x_i^0$. Then $\|B^0\|_{\rm op}=1$ and
$$
 (B-B^0)(B-B^0)^T\preceq C(D_A+V_N),\qquad
 \|B-B^0\|_{\rm op}\le C\sqrt\delta ,
$$
by $x_i-x_i^0=(c_i-1)e_a+c_i v_i$, $(1-c_i)^2\le s_i^2$ and (4). In particular $B$ has bounded operator norm. For either list on each side, denoted $\xi_i,\eta_j$, put $q_{ij}=\xi_i\cdot\eta_j$. Then
$$
 \sum_{j:a(j)\ne a(i)}\lambda_j q_{ij}^2\le C(h^2+\delta)
$$
uniformly in $i$, and likewise for columns. Indeed the axis list on the right gives at most $h^2$ by orthogonality and the squared error is bounded by $\|(B-B^0)^T\xi_i\|^2$.

By homogeneity of $DF$ use the unit lists in the mixed derivatives of $K$. Write $y_i=y_{a(i)}$ for label indices and $Y_0^2=\sum_a|y_a|^2$. The quadratic kernel is $\mu^2/2$ times the matrix inner product of $xx^T/|x|$ and its counterpart. Its derivative feature at unit $x$ is
$$
 T(x,y)=yx^T+xy^T-(x\cdot y)xx^T .
$$
The matrix $\sum_i\lambda_i[T(x_i,y_i)-T(x_i^0,y_i)]$ has Frobenius norm at most $C\sqrt\delta\,Y_0$. For the first two terms multiply $B-B^0$ by the transpose of the matrix of columns $\sqrt{\lambda_i}y_i$, of Frobenius norm $Y_0$, and transpose the product. The last term vanishes at the axes. Multiply $B$ by the transpose of the matrix with columns $\sqrt{\lambda_i}(x_i\cdot y_i)x_i$, of squared norm at most $\max_a(A_a/R_a)Y_0^2\le C\delta Y_0^2$. Thus the full quadratic contribution is at most $C\delta Y_0^2$. Restriction to distinct axes subtracts a sum of squared matrix norms, so this upper bound persists.

For the remainder $q^4 j_4(q)$ each mixed derivative on distinct axes is at most $Cq_{ij}^2|y_i||y_j|$ in modulus, since $|q_{ij}|\le2h+h^2$ and at most two powers are lost. For each of the four choices of lists, sum with $\lambda_i\lambda_j$ using $2|y_i||y_j|\le |y_i|^2+|y_j|^2$ and the row and column estimates. This costs $C(h^2+\delta)Y_0^2$ and proves (9).

### Approximation in the derivative range

Write $x_i=e_a+v_i$ now, $m_a=M_a/R_a$, and set
$$
 H_a=\sum_{N_a}\lambda_i\left[\phi(x_i)-\tfrac12D\phi(x_i)(v_i+m_a)\right],
 \qquad G_a=\sum_{N_a}\lambda_i\phi(x_i).
$$
Expanding $q_a$ and using $\sum\lambda_i v_i=m_a$ gives
$$
 \bar H_a-F(e_a)=\bar W_a/R_a
 -\tfrac12\sum_{N_a}\lambda_i[DF(x_i)-DF(e_a)]m_a .
$$
By (4), (7), (9), $\delta\le h$ and the bound on $U$, the sum of these errors has norm at most
$[.51(1+C\epsilon)/(1-\epsilon)+C\epsilon]\delta$.

Put $\gamma_a=(\mu-\mathbb E H_a)/\mathbb E G_a$. The denominator is at least $\mu$ and $|\gamma_a|\le CA_a$. Indeed $\mathbb E\phi(x_i)=\mu\sqrt{1+s_i^2}$ and $\mathbb E D\phi(x_i)(v_i+m_a)=\mu(s_i^2+v_i\cdot m_a)/|x_i|$, with $|m_a|^2\le A_a/R_a$ by Jensen. The centered correction satisfies
$$
 \left\|\sum_a\gamma_a\bar G_a\right\|_2^2
 \le C\sum_{i,j}\lambda_i\lambda_j|\gamma_{a(i)}\gamma_{a(j)}|(u_i\cdot u_j)^2
 \le C\|\gamma\|_2^2 .
$$
Indeed $|x_i|\le2$, $J(q)\le Cq^2$ and the full weighted row sums are $\|B^Tu_i\|^2\le C$ in the notation of (9). Use twice the product bounded by the sum of squares. Thus $H=\sum_a(H_a+\gamma_a G_a)$ has the exact teacher mean and
$$
 \|H-G_*\|_2\le [ .51(1+C\epsilon)/(1-\epsilon)+C\epsilon]\delta .
$$
All constants here are independent of $\epsilon,h,c_0$ under the stated restrictions. First choose $\epsilon$ so the bracket is below $.8$, then fix the first eligible scale and $N$ in (4), then take $0<c_0\le1$ small enough for (4), $\sqrt{c_0}\le h_{\min}$ and $S\le2k$ by the mean bound. The selected $h$ can vary with the configuration. Constants below may absorb fixed powers of $h_{\min}^{-1}$.

For $w(z)=|z|z$ the derivative at a nonzero row is $J_i=\sqrt{r_i}(I+u_i u_i^T)$, invertible with $\|J_i^{-1}\|_{\rm op}\le r_i^{-1/2}$. In the oriented coordinates put
$$
 d_i=\lambda_i[(1+\gamma_a)x_i-(v_i+m_a)/2]\quad(i\in N_a),
 \qquad d_i=0\quad\text{otherwise}.
$$
Since $w_i=p_i x_i$ on the near rows and $D\phi(x_i)x_i=\phi(x_i)$, $\sum D\phi(w_i)d_i=H$. Undoing a reversal negates both $w_i,d_i$, preserving the derivative value. As $J_i z_i/2=w_i$, take the parameter direction $D_i^{\rm par}=J_i^{-1}(w_i-d_i)$ on nonzero rows and zero elsewhere. Its image is $G-H$. On near rows its squared length is bounded by
$$
 C r_i[(R_a-1)^2+\gamma_a^2+s_i^2+|M_a|^2]
$$
by subtraction and (4). Since $\|R-\mathbf1\|_2+\|M\|_2+\|\gamma\|_2\le C\delta$ with the scales fixed and $\sum_{N_a}r_i\le 2R_a$, the sum costs at most $C(\delta^2+\sum_a A_a)\le C\sqrt k\,\delta$. Elsewhere the squared length is $r_i/4$ and
$$
 \sum_{i\notin\cup_a N_a}r_i\le S-\sum_a R_a
 \le |S-k|+\sqrt k\,\|R-\mathbf1\|_2\le C\sqrt k\,\delta .
$$
This proves (1) with $D=D^{\rm par}$, hence $\|\nabla L\|\ge c' k^{-1/4}L^{3/4}$, also true at zero.

### ReLU and flow

Use the original signed rows and put
$$
 \zeta=b-b_*+\tfrac12(\sum_i w_i-\sum_a e_a).
$$
By $t_+=(|t|+t)/2$ and orthogonality of even and odd functions,
$$
 \mathcal L=L/4+|\zeta|^2/2,\qquad
 \nabla_b\mathcal L=\zeta,\qquad
 \nabla_{z_i}\mathcal L=\nabla_{z_i}L/4+J_i^T\zeta/2
$$
with $J_i=0$ at zero. Thus $\|\nabla L\|/4\le(1+\sqrt S)\|\nabla\mathcal L\|$. Choose $c\le\min(c_0^2/8,1/2)$ so $\delta\le c_0$ in both models and $|\zeta|\le1$ for ReLU. Now $\mathcal L^{3/4}\le L^{3/4}+|\zeta|$ for ReLU. Using $S\le2k$ and the trained linear gradient gives the stated exponent $3/4$ on $k$ after decreasing $c'$.

For completeness the vector field is locally Lipschitz. With $h(u)=\langle g,\phi(u)\rangle$ on the unit sphere, the even row gradient is
$\sqrt{r_i}(2h(u_i)u_i+\nabla_s h(u_i))$
by radial and angular differentiation. The kernel and its angular gradient are bounded and jointly Lipschitz on unit pairs by the formulas above, including the constant mode. Source rows carry squared length and the evaluated row carries length, so local Lipschitz continuity through zero follows from
$|y|\,|\widehat x-\widehat y|\le2|x-y|$ for nonzero vectors. The same holds for $J_i$ and hence the odd field. Local existence and uniqueness follow, and zero rows stay zero. Along the solution $\dot{\mathcal L}=-\|\nabla\mathcal L\|^2$. The mean bound controls $S$ and the odd residual then controls $b$, giving global existence by continuation.

The sublevel persists. While the loss is positive,
$$
 (\mathcal L^{-1/2})'\ge (c')^2 k^{-2\alpha}/2,\qquad
 -(\mathcal L^{1/4})'\ge(c'/4) k^{-\alpha}\|\nabla\mathcal L\| .
$$
The first gives the decay bound and the stated time since $55+2\alpha\le113/2$. The second gives finite remaining path length in the full parameter space. At zero loss the flow is stationary. Thus the parameters converge and by continuity their limit fits exactly in $L^2$, hence everywhere by continuity of the functions and full Gaussian support.
