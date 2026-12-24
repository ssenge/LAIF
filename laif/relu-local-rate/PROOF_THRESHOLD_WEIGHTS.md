# A uniform loss threshold for weighted orthogonal teachers

Let $X$ have the standard Gaussian law on $\mathbb R^d$. Let $1\le k\le d$ and let $e_1,\ldots,e_k$ be orthonormal. Fix $\kappa\ge1$ and weights $\kappa^{-1}\le\omega_a\le\kappa$. Write $\omega=(\omega_a)_{a=1}^k$ and $A_*=\sum_a\omega_a$. For any finite family of rows $z_i\in\mathbb R^d$, consider either of the following pairs of student and teacher functions, evaluated at $X$. Here $t_+=\max(t,0)$ and $|\cdot|$ denotes Euclidean length or absolute value.
$$
\begin{array}{c|c|c}
 &f& f_*\\ \hline
\text{absolute value}&\sum_i |z_i|\,|z_i^TX|&\sum_a\omega_a |e_a^TX|\\
\text{ReLU}& b^TX+\sum_i |z_i|(z_i^TX)_+&
 b_*^TX+\sum_a\omega_a(e_a^TX)_+
\end{array}
$$
In the second model $b_*\in\mathbb R^d$ is arbitrary and $b\in\mathbb R^d$ is trained. Let $\theta$ denote all student parameters and set
$$
 \mathcal L=\tfrac12\mathbb E[(f-f_*)^2],\qquad
 \dot\theta=-\nabla\mathcal L(\theta)
$$
with the Euclidean gradient.

**Theorem.** There are constants $c,c',C>0$ depending only on $\kappa$ such that whenever $\mathcal L\le c$,
$$
 \|\nabla\mathcal L\|\ge c' k^{-\alpha}\mathcal L^{3/4},
 \qquad
 \alpha=\begin{cases}1/4&\text{absolute value},\\3/4&\text{ReLU}.\end{cases}
$$
From every initial parameter the flow has a unique solution for all forward times. If $\mathcal L(t_0)\le c$, the remaining path has finite length and the parameters converge to an exact fit. For $t\ge t_0$,
$$
 \mathcal L(t)\le
 \left[\mathcal L(t_0)^{-1/2}+\tfrac12(c')^2 k^{-2\alpha}(t-t_0)\right]^{-2},
$$
where the right side is zero if $\mathcal L(t_0)=0$. Within $Ck^{113/2}$ additional time the loss is at most $2^{-584}k^{-110}$. For $\kappa=1$ the weights are all one and the constants are absolute.

## Proof

Write $\|\cdot\|_2$ for the Gaussian $L^2$ norm and also for the Euclidean norm of a finite family, with squared lengths summed for vector entries. Write $\|\cdot\|_F$ for the Frobenius norm and $\|\cdot\|_{\rm op}$ for the Euclidean operator norm. The letter $C$ denotes positive upper bounds which may increase from line to line and depend only on $\kappa$.

For a random variable $Y$ write $\bar Y=Y-\mathbb EY$. Put
$$
 \phi(x)=|x^TX|,\qquad \mu=\mathbb E|e_1^TX|=\sqrt{2/\pi},\qquad
 F(x)=\overline{\phi(x)}=\phi(x)-\mu|x|.
$$
Define
$$
\begin{aligned}
 w_i&=|z_i|z_i,\qquad r_i=|z_i|^2=|w_i|,\qquad S=\sum_i r_i,\\
 G&=\sum_i\phi(w_i),\qquad G_*=\sum_a\omega_a\phi(e_a),\\
 g&=G-G_*,\qquad \delta=\|g\|_2,\qquad L=\delta^2/2 .
\end{aligned}
$$
On nonzero rows $u_i=z_i/|z_i|$ and $w_i=r_i u_i$. For $x\ne0$ the derivative into $L^2$ is
$$
 D\phi(x)y=\operatorname{sign}(x^TX)y^TX .
$$
Indeed, the linearization error divided by the increment length tends to zero whenever $x^TX\ne0$ and is bounded by $2|X|$. Dominated convergence applies to its square. The derivative is unchanged by positive dilation of $x$. At $z_i=0$ the map $z_i\mapsto\phi(w_i)$ has zero derivative since $\|\phi(w_i)\|_2=r_i$. The same holds for $z_i\mapsto w_i$. Omit zero rows in sums involving directions.

We first treat the even loss $L$. Reversing any subset of rows preserves $G$ and acts orthogonally on the parameters. For $0<\delta\le c_0$, where $c_0$ will depend only on $\kappa$, we shall construct a row direction $\Delta$ such that
$$
 \|g-DG[\Delta]\|_2\le 0.8\delta,\qquad
 \|\Delta\|^2\le C\sqrt k\,\delta .                                      \tag{1}
$$
Here $DG$ differentiates in the parameters $z_i$. Then
$\langle\nabla L,\Delta\rangle=\langle g,DG[\Delta]\rangle\ge 0.2\delta^2$,
so $\|\nabla L\|\ge 0.2 C^{-1/2} k^{-1/4}\delta^{3/2}$.

We shall approximate $G_*$ by a function $H$ in the range of $DG$. Low moments control the mass and directions in caps about the teacher lines. Tests at a common scale inside these caps control the error near the hyperplanes $e_a^TX=0$. We estimate the centred error first and match the mean separately. Finally we realize $G-H$ as $DG[\Delta]$ with the length bound in (1).

### Kernel and moments

For nonzero $x,y$ let $\widehat x=x/|x|$, $\widehat y=y/|y|$ and $q=\widehat x\cdot\widehat y$. Then
$$
 K(x,y)=\langle F(x),F(y)\rangle
 =\mu^2|x||y|J(q),\qquad J(q)=\sqrt{1-q^2}+q\arcsin q-1 .
$$
Indeed, for unit vectors at angle $\vartheta\in(0,\pi)$, the planar Gaussian has mean squared radius two and independent uniform angle. On $[-\pi/2,\pi/2]$ the second cosine in $\cos t\cos(t-\vartheta)$ changes sign at $\vartheta-\pi/2$. Integrating $(\cos\vartheta+\cos(2t-\vartheta))/2$ with this sign and doubling gives
$$
 \int_0^{2\pi}|\cos t\cos(t-\vartheta)|\,dt
 =2\big(\sin\vartheta+(\pi/2-\vartheta)\cos\vartheta\big).
$$
Multiplying by $2/(2\pi)$ and subtracting $\mu^2$ gives the formula. For collinear unit vectors the uncentred product has expectation one, giving the same result.

Since $J(0)=J'(0)=0$, $J'=\arcsin$ and $J''(q)=(1-q^2)^{-1/2}$ in the interior, integration of the binomial series gives
$$
 J(q)=\sum_{m\ge1} a_{2m}q^{2m},\qquad
 a_{2m}=\frac{\binom{2m-2}{m-1}}{4^{m-1}(2m-1)(2m)},\qquad
 a_2=\tfrac12,\quad a_4=\tfrac1{24}.
$$
By monotone convergence $\sum_m a_{2m}=J(1)=\pi/2-1$. Thus the series holds also at both endpoints and $0\le J(q)\le J(1)q^2$.

For fixed unit $y$ the Hessian of $K(\cdot,y)$ is uniformly Lipschitz in operator norm on $1/2\le |x|\le2$. To see this, put $u=\widehat x$, $v=y-qu$ and $P=I-uu^T$. Since $Du=P/|x|$ and $\nabla q=v/|x|$, differentiation gives
$$
 \mu^{-2}\nabla_x K=uJ(q)+v\arcsin q,\qquad
 \mu^{-2}\nabla_x^2 K=|x|^{-1}\left[(|v|-1)P+\frac{vv^T}{|v|}\right].
$$
Here $J-qJ'=|v|-1$. The last quotient extends by zero at $v=0$. Its derivative off zero in direction $z$ has operator norm at most $3|z|$, by the product rule. Integration on segments, splitting at zero if necessary, proves Lipschitz continuity. All other factors are bounded and Lipschitz on the annulus. The gradient extends continuously to the poles by the first formula and differentiability of $\phi$ away from zero. Integrating the Hessian formula for the gradient on short segments across a pole gives the same derivative there by continuity. On a segment of the annulus lying on the polar line the gradient is constant and the displayed Hessian annihilates the radial direction. On unit pairs the gradient is jointly Lipschitz since $\arcsin q$ equals $\pi/2$ minus spherical distance, and spherical distance is at most $\pi/2$ times chord length.

Write
$$
 \mathcal E_j=\sum_i r_i u_i^{\otimes j}-\sum_a\omega_a e_a^{\otimes j}.
$$
The identity $\langle u^{\otimes j},v^{\otimes j}\rangle=(u\cdot v)^j$ and absolute convergence give
$$
 \delta^2=\mu^2\left((S-A_*)^2+\sum_{m\ge1}a_{2m}\|\mathcal E_{2m}\|_F^2\right).
$$
In particular $|S-A_*|\le\delta/\mu$, $\|\mathcal E_2\|_F\le\sqrt2\,\delta/\mu$ and $\|\mathcal E_4\|_F\le\sqrt{24}\,\delta/\mu$. With $u_{ia}=u_i\cdot e_a$ put
$$
 D_a=\sum_i r_i u_{ia}^2(1-u_{ia}^2)
 =\langle\mathcal E_2,e_a^{\otimes2}\rangle-\langle\mathcal E_4,e_a^{\otimes4}\rangle .
$$
The diagonal tensors are orthonormal at each order, so $\|D\|_2\le C\delta$.

Set $h_0=1/16$ and $I_a=\{i:u_{ia}^2\ge(1+h_0^2)^{-1}\}$. These caps about the lines are disjoint since $(1+h_0^2)^{-1}>1/2$. Denote their complement by $I_*$. Orient each row in $I_a$ towards $e_a$ and write
$$
 u_i=c_i(e_a+v_i),\quad v_i\perp e_a,\quad s_i=|v_i|\le h_0,\quad
 c_i=(1+s_i^2)^{-1/2},\qquad p_i=r_i c_i .
$$
Define
$$
 (P_a,Z_a,E_a)=\sum_{i\in I_a}p_i(1,v_i,s_i^2),\quad
 V=\sum_a\sum_{i\in I_a}p_i v_i v_i^T,\quad V_*=\sum_{i\in I_*}r_i u_i u_i^T .
$$
We claim that
$$
 \|P-\omega\|_2+\|Z\|_2+\|E\|_2+\|V\|_F+\|V_*\|_F\le C\delta .       \tag{2}
$$
Outside $I_a$, $1-u_{ia}^2\ge1/257$. Inside, $u_{ia}^2(1-u_{ia}^2)=s_i^2/(1+s_i^2)^2$. Hence
$$
 \sum_{i\notin I_a}r_i u_{ia}^2+\sum_{i\in I_a}r_i s_i^2\le257D_a .
$$
This bounds $E_a$ and, since $|c_i^j-c_i|\le Cs_i^2$ for $j=2,4$, bounds the difference between $P_a-\omega_a$ and $e_a^T\mathcal E_2 e_a$ by $CD_a$.

Contract $\mathcal E_4$ with $e_a$ in three slots and project the last slot onto $e_a^\perp$. The teacher gives zero. The rows outside $I_a$ contribute at most $\sum_{i\notin I_a}r_i|u_{ia}|^3\le257D_a$ in norm. The inside contribution $\sum_{i\in I_a}r_i c_i^4 v_i$ differs from $Z_a$ by at most $CD_a$. The projected slices have sum of squared lengths at most $\|\mathcal E_4\|_F^2$ by orthogonality in the first three slots. This proves the bound for $Z$.

Put $\beta_a=\sum_{i\in I_a}r_i c_i^2-\omega_a$ and $\xi_a=\sum_{i\in I_a}r_i c_i^2 v_i$. The same coefficient comparison gives $\|\beta\|_2+\|\xi\|_2\le C\delta$. Now
$$
 \mathcal E_2=\sum_a(\beta_a e_a e_a^T+e_a\xi_a^T+\xi_a e_a^T)
       +V_*+\sum_a\sum_{i\in I_a}r_i c_i^2 v_i v_i^T .
$$
The three sums in parentheses have Frobenius norms $\|\beta\|_2,\|\xi\|_2,\|\xi\|_2$ separately. The remaining matrix thus has Frobenius norm at most $C\delta$ and dominates both $V_*$ and $V/2$ in positive semidefinite order, since $c_i\ge1/2$. This proves (2), using
$$
 0\preceq B\preceq A\quad\Longrightarrow\quad
 \|B\|_F^2\le\operatorname{tr}(AB)\le\|A\|_F\|B\|_F
$$
by nonnegativity of $\operatorname{tr}(B^{1/2}(A-B)B^{1/2})$.

### A common scale

For $t=h_0 2^{-l}$, $l=0,1,\ldots$, let $m_a(t)$ be the sum of $p_i$ in $I_a$ with $t/2<s_i\le t$. We first prove
$$
 \sum_{a,t} t^3m_a(t)^2\le C\delta^2 .                                 \tag{3}
$$
Write $\rho$ for the standard normal density and set $\chi(y)=16(y-1)^2(2-y)^2$ on $[1,2]$, zero elsewhere. With $x=e_a^TX$ use the tests
$$
 \psi_{a,t}=t^{-2}\chi''(x/t)/\rho(x),\qquad
 \|\psi_{a,t}\|_2^2=t^{-3}\int_1^2\frac{\chi''(y)^2}{\rho(ty)}\,dy\le Ct^{-3}.
$$
The second derivative is taken almost everywhere. Each test has mean zero since $\chi'$ vanishes at both endpoints. The tests are orthogonal by disjoint interiors for one coordinate and by independence for distinct coordinates.

Condition on $Y=X-xe_a$. Each teacher summand is affine in $x$ on $[t,2t]$, and hence pairs to zero. Integration by parts twice, splitting at the corner of the absolute value and using the vanishing endpoint values of $\chi,\chi'$, gives, for $u_{ia}\ne0$,
$$
 \langle r_i\phi(u_i),\psi_{a,t}\rangle
 =2r_i|u_{ia}|\,\mathbb E\chi\left(-\frac{u_i^TY}{tu_{ia}}\right).
$$
For $u_{ia}=0$ the pairing is zero. All contributions are nonnegative. On the indicated shell the argument is normal with standard deviation $s_i/t\in(1/2,1]$. On $[5/4,7/4]$ its density is at least $\rho(7/2)$ and $\chi\ge9/16$. Thus $\langle g,\psi_{a,t}\rangle\ge c_1 m_a(t)$ for an absolute $c_1>0$. Summing the squared pairings with the normalized tests gives (3) by Bessel's inequality.

Let $0<\epsilon<1/4$. For a scale $h$ in the same sequence with $h\le\min(\epsilon,1/32)$ define
$$
 N_a=\{i\in I_a:s_i\le h\},\qquad
 (R_a,M_a,A_a)=\sum_{i\in N_a}p_i(1,v_i,s_i^2),\qquad B_a=P_a-R_a .
$$
For sufficiently small $\delta$ we can select one such $h$ for all axes with
$$
 \frac{\|A\|_2}{\sqrt h}+\sqrt h\,\|M\|_2+h^{3/2}\|B\|_2\le\epsilon\delta,
 \qquad \max_a|R_a-\omega_a|\le\epsilon/\kappa .                         \tag{4}
$$
Indeed, write $d_a(t)=t^{3/2}m_a(t)$. The shell bounds and $M_a=Z_a-\sum_{i\in I_a\setminus N_a}p_i v_i$ give
$$
\begin{aligned}
 A_a/\sqrt h&\le\sum_{t\le h}(t/h)^{1/2}d_a(t),\\
 \sqrt h\,|M_a|&\le\sqrt h\,|Z_a|+\sum_{t>h}(h/t)^{1/2}d_a(t),\\
 h^{3/2} B_a&=\sum_{t>h}(h/t)^{3/2}d_a(t).
\end{aligned}
$$
Among $R_a,M_a,A_a,B_a$, zero slopes contribute only to $R_a$. In the joint $\ell^2(a,h)$ norm, each shift of the scale sequence extended by zero has norm at most $\|d\|_2$. The weights of these shifts are geometric with ratios $2^{-1/2}$ or $2^{-3/2}$, and $\sum_h h\le2h_0$. By the triangle inequality, (2) and (3), the sum over $h$ of the squares of the left side of the first inequality in (4) is at most $C_1\delta^2$, with $C_1$ independent of $\epsilon$. Among the first $N>C_1/\epsilon^2$ eligible scales at least one therefore satisfies the first inequality.

Let $h_{\min}$ be the last of these $N$ scales. For the selected scale, (2) implies
$$
 \|R-\omega\|_2\le(C_2+\epsilon h_{\min}^{-3/2})\delta .
$$
It suffices to impose $(C_2+\epsilon h_{\min}^{-3/2})c_0\le\epsilon/\kappa$ and $0<c_0\le h_{\min}^2$. Then $\delta\le h$ and
$$
 (1-\epsilon)\omega_a\le R_a\le(1+\epsilon)\omega_a,\qquad
 1/R_a\le2\kappa,\qquad \omega_a/R_a\le(1-\epsilon)^{-1}.
$$
We shall fix $\epsilon$ after deriving estimates uniform in these scales.

### Two tests on a cap

For $v\perp e_a$, $0<s=|v|\le h$, set
$$
\begin{aligned}
 q_a(v)&=\phi(e_a+v)-\phi(e_a)-D\phi(e_a)v,\\
 \mathfrak w_a(v)&=q_a(v)-\tfrac12Dq_a(v)v,\\
 b_a(v)&=q_a(v)-(s/h)^2q_a(hv/s).
\end{aligned}
$$
Set all three to zero at $v=0$. Let $Q_a,W_a,T_a$ be the respective sums with weights $p_i$ at $v_i$ for $i\in N_a$, and put $U^2=\sum_a\|Q_a\|_2^2$. We claim
$$
 \|W_a\|_2\le 0.51\|Q_a\|_2,\qquad
 \|\bar T_a-Q_a\|_2\le C A_a/\sqrt h .                                  \tag{5}
$$
Condition on $Y=X-(e_a^TX)e_a$ and write $\ell=|v^TY|$, $x=|e_a^TX|$. When $e_a^TX$ has sign opposite to $v^TY$ and $0<x<\ell$, the sign change gives $q_a(v)=2(\ell-x)$ and $Dq_a(v)v=2\ell$, so $\mathfrak w_a(v)=\ell-2x$. Elsewhere both tests $q_a(v),\mathfrak w_a(v)$ vanish almost surely.

For two intervals on the same side of zero with $\ell\le\ell'$, the unweighted product integrals are
$$
\begin{aligned}
 I_w&=\int_0^\ell(\ell-2x)(\ell'-2x)\,dx=\ell^3/3,\\
 I_q&=4\int_0^\ell(\ell-x)(\ell'-x)\,dx=2\ell^2\ell'-2\ell^3/3 .
\end{aligned}
$$
Thus $I_w\le I_q/4$. Also $\int_0^\ell |(\ell-2x)(\ell'-2x)|\,dx\le\ell^2\ell'\le I_q$. Opposite sides give zero product.

For nonzero slopes project $Y$ onto their span, of dimension $n=1$ or $2$. At fixed direction $\sigma$ in this span write the projection as $R\sigma$ and set $x=Ry$. The two lengths scale with $R$ and their order and sides are fixed. The product and differential contribute $R^3$. Integration of the radial factor gives
$$
 \frac{\int_0^\infty R^{n+2}\exp(-(1+y^2)R^2/2)\,dR}
      {\int_0^\infty R^{n+2}\exp(-R^2/2)\,dR}
 =(1+y^2)^{-(n+3)/2}.
$$
Thus the product integrals for the lengths at radius one acquire this weight, up to a common positive factor. On the overlap $0\le y\le h$ the weight lies between $1-\eta$ and $1$, with $\eta=5h^2/2$, by convexity. The signed integral for $\mathfrak w$ is at most $I_w+\eta I_q$ by the absolute product bound, and the integral for $q$ is at least $(1-\eta)I_q$. Since $h\le1/32$,
$$
 \frac{1/4+\eta}{1-\eta}\le\frac{512+5}{2048-5}
 =\frac{517}{2043}<0.253060<0.2601=0.51^2 .
$$
Integrating over directions and summing over pairs with positive weights proves the first inequality in (5).

The bounded coordinate density gives $\|q_a(v)\|_2^2\le C\mathbb E\ell^3\le Cs^3$ and $\mathbb E q_a(v)\le Cs^2$. In particular $\|T_a-Q_a\|_2\le C\sum_{i\in N_a}p_i(s_i/h)^2h^{3/2}=CA_a/\sqrt h$. Since centring is a contraction and $\mathbb E Q_a\le CA_a$, this proves the second inequality in (5).

For $y\perp e_a$ we also have
$$
 \|Dq_a(v)y\|_2^2\le C\mathbb E[\ell(y^TY)^2]\le Cs|y|^2,\qquad
 |\langle\bar b_a(v),D\phi(e_a)y\rangle|\le Cs^2|y|.
$$
The derivative difference is bounded by $2|y^TY|$ on the sign change interval and vanishes elsewhere. Also $D\phi(e_a)y$ has mean zero. The area of the triangle for $q_a(v)$ is $\ell^2$, giving a pairing bounded by $C\mathbb E[\ell^2|y^TY|]\le Cs^2|y|$. The rescaled triangle satisfies the same bound. These expectation bounds follow from Cauchy-Schwarz and $\mathbb E(y^TY)^4=3|y|^4$.

### Pairings on different lines

Fix a centred test $\bar b_a(v)$ or $\overline{\mathfrak w_a(v)}$ with $v=sn$, $s>0$, $|n|=1$. Let $\Pi$ project onto $\operatorname{span}(e_a,n)$. Its pairing $f_a(y)$ with $\phi(y)$ is obtained by applying one of the following functionals to $f(t)=K(e_a+tn,y)$.
$$
\begin{aligned}
 \mathcal B_s f&=f(s)-f(0)-sf'(0)-(s/h)^2[f(h)-f(0)-hf'(0)],\\
 \mathcal W_s f&=f(s)-f(0)-s(f'(s)+f'(0))/2 .
\end{aligned}
$$
Here $\mathcal B_s$ corresponds to $b_a(v)$ and $\mathcal W_s$ to $\mathfrak w_a(v)$. Both annihilate polynomials of degree at most two. If $f''$ has Lipschitz constant $M$ on $[0,h]$, subtraction of the quadratic Taylor polynomial at zero leaves value and derivative bounded by $Mt^3/6$ and $Mt^2/2$ at $t$. Thus
$$
 |\mathcal B_s f|\le M(s^3+s^2h)/6,\qquad
 |\mathcal W_s f|\le M s^3(1/6+1/4).
$$
The kernel Hessian bound and homogeneity in $y$ give $|f_a(y)|\le Chs^2|y|$ even at collinearity.

Whenever $1/2\le |y|\le2$ and the correlations for $0\le t\le h$ stay a fixed absolute distance from $\pm1$, directional derivatives in $y$ satisfy
$$
\begin{aligned}
 |f_a(y)|&\le Chs^2|\Pi y|^2,\\
 |\partial_z f_a(y)|&\le Chs^2(|\Pi y|\,|\Pi z|+|\Pi y|^2|z|),\\
 |\partial_z^2 f_a(y)|&\le Chs^2(|\Pi z|^2+|\Pi y|^2|z|^2).
\end{aligned}                                                             \tag{6}
$$
Indeed $J(q)=q^2 j(q)$ with $j$ smooth on the compact correlation interval. Write $K(x,y)=\mu^2(x\cdot y)^2 j(q)/(|x||y|)$, $x=e_a+tn$. After three $t$ derivatives each surviving numerator factor from $(x\cdot y)^2$ is either $x\cdot y$ or $n\cdot y$, bounded by $2|\Pi y|$. Each $y$ derivative may replace one by a factor bounded by $2|\Pi z|$. Derivatives of the remaining smooth factor are bounded for unit increments by the chain rule for norms and inner products, uniformly in dimension. Apply the functional bounds with the supremum of the third $t$ derivative and use $2ab\le a^2+b^2$ for the mixed product in the last estimate.

For two centred tests at distinct axes $a,b$ with slopes $sn,tm$ the pairing is bounded in modulus by
$$
 Ch^2s^2t^2\big((n\cdot e_b)^2+(m\cdot e_a)^2+(n\cdot m)^2\big).
$$
Indeed the correlations are at most $2h+h^2$ in modulus. Apply the functional bounds successively to $K(e_a+\xi n,e_b+\eta m)$, using its derivative of order three in each variable. The two numerator factors are copies of
$$
 \xi(n\cdot e_b)+\eta(m\cdot e_a)+\xi\eta(n\cdot m).
$$
Each copy and all its derivatives on $[0,h]^2$ are bounded by the sum of the three absolute inner products. Squaring this bound gives the claim.

Write $\sum_{a,i\in N_a}$ for $\sum_a\sum_{i\in N_a}$. Define
$$
 V_N=\sum_{a,i\in N_a}p_i v_i v_i^T,\quad
 D_A=\sum_a A_a e_a e_a^T,\quad H_0=D_A+V_N=\sum_{a,i\in N_a}p_i s_i^2\Pi_i ,
$$
where $\Pi_i$ projects onto $\operatorname{span}(e_a,v_i)$ for $s_i>0$ and zero slopes are omitted from the projection sum. By (2), $V_N\preceq V$ and $A_a\le E_a$ give $\|H_0\|_F\le C\delta$. Summing the cross bound with weights $p_i p_j$ and extending the nonnegative sums to all pairs gives at most
$$
 Ch^2\big(2\operatorname{tr}(V_N D_A)+\operatorname{tr}(V_N^2)\big)
 \le Ch^2\delta^2 .
$$
For example the first trace sums $p_i(v_i\cdot e_b)^2 A_b$ over near rows $i$ and all $b$. The bound also holds with extra factors $\omega_a/R_a,\omega_b/R_b$ by (4). The diagonal blocks for $\bar T_a$ have joint norm at most $U+C\|A\|_2/\sqrt h$ by (5). For $\bar W_a$ use contraction under centring and (5). Taking square roots gives
$$
\begin{aligned}
 \left\|\sum_a\bar T_a\right\|_2&\le U+C(\epsilon+h)\delta,\\
 \left\|\sum_a\omega_a\bar W_a/R_a\right\|_2&\le 0.51 U/(1-\epsilon)+Ch\delta .
\end{aligned}                                                             \tag{7}
$$

We next prove
$$
 \left|\sum_a\left\langle\bar T_a,\,
 g-\sum_{i\in I_a}p_i\phi(e_a+v_i)+\omega_a\phi(e_a)\right\rangle\right|
 \le Ch\delta^2 .                                                         \tag{8}
$$
The rows in $I_*$ have angular separation at least $\arctan h_0-\arctan(h_0/2)>0$ from both signs of each test direction $\widehat{e_a+tn}$, $0\le t\le h$. By (6) their total contribution is at most $Ch\operatorname{tr}(H_0 V_*)\le Ch\delta^2$ in modulus.

For each near test $i\in N_a$ with $s_i>0$ use $f_a$ for its pairing, and consider a cap $b\ne a$. Expand $f_a(e_b+v_j)$ at $e_b$ through degree one. The correlations along the segments are bounded by $h+h_0+hh_0$. After summing on $I_b$ and subtracting the teacher, the constant and linear terms are
$$
 (P_b-\omega_b) f_a(e_b)+\partial_{Z_b} f_a(e_b).
$$
Put $d_b=e_b^TH_0 e_b$. The total constant term is bounded by $Ch\sum_b d_b|P_b-\omega_b|$. For each remainder, (6) and
$|\Pi_i(e_b+\xi v_j)|^2\le2|\Pi_i e_b|^2+2|\Pi_i v_j|^2$ for $0\le\xi\le1$ give the bound
$$
 Chs_i^2\left(|\Pi_i v_j|^2+|\Pi_i e_b|^2 s_j^2\right),
$$
since $s_j\le1$. Summation with weights $p_i p_j$ gives at most
$$
 Ch\left(\operatorname{tr}(H_0 V)+\sum_b d_b E_b\right).
$$
Both estimates are at most $Ch\delta^2$ by (2) and $\|d\|_2\le\|H_0\|_F$.

For the linear term split $J(q)=q^2/2+q^4 j_4(q)$, with $j_4$ smooth away from the endpoints. In the second term at least three factors from $(x\cdot y)^4$ retain a projection of $e_b$ after one $y$ derivative and three $t$ derivatives. Since $|\Pi_i e_b|\le1$, its contribution per test is at most $Chs_i^2|\Pi_i e_b|^2|Z_b|$. The total is at most $Ch\sum_b d_b|Z_b|\le Ch\delta^2$.

For the quadratic term the test yields $y^T \mathcal H_i y/|y|$, where
$$
 \mathcal H_i=\mathcal B_{s_i}\left[t\mapsto\frac{\mu^2 xx^T}{2|x|}\right],
 \qquad x=e_a+tn,\qquad n=v_i/s_i .
$$
Set $\mathcal H_i=0$ at zero slope. We have $\mathcal H_i=\Pi_i \mathcal H_i\Pi_i$ for nonzero slopes and $\|\mathcal H_i\|_{\rm op}\le Chs_i^2$ by applying the functional bound to unit quadratic forms. The positive and negative spectral parts $\mathcal H_i^\pm$ are each dominated by $Chs_i^2\Pi_i$. Thus
$$
 0\preceq\sum_{a,i\in N_a}p_i \mathcal H_i^\pm\preceq ChH_0,\qquad
 \left\|\mathcal H\right\|_F\le Ch\|H_0\|_F,\qquad
 \mathcal H=\sum_{a,i\in N_a}p_i \mathcal H_i .
$$
Here the Frobenius bound follows by applying positive semidefinite monotonicity separately to the two sums. Since $Z_b\perp e_b$, the derivative of $1/|y|$ vanishes at $e_b$ in direction $Z_b$. Including all pairs in the quadratic term therefore gives
$$
 \left|2\sum_b Z_b^T\mathcal H e_b\right|
 \le 2\|Z\|_2\left(\sum_b|\mathcal H e_b|^2\right)^{1/2}
 \le 2\|Z\|_2\|\mathcal H\|_F .
$$
Removing the terms with $a=b$ changes the sum by at most $Ch\sum_b A_b|Z_b|$. Both bounds are at most $Ch\delta^2$, proving (8).

### Control of the triangles by the residual

On its own cap the near sum minus teacher equals
$$
 Q_a+(R_a-\omega_a)\phi(e_a)+D\phi(e_a)M_a .
$$
In the pairing with $\bar T_a$, the other rows in $I_a$ and the last two explicit terms contribute in total at most
$$
 C\sum_a\left[h A_a(B_a+|R_a-\omega_a|)+A_a|M_a|\right]
 \le C(h+\epsilon^2)\delta^2 .
$$
Indeed use $|f_a(y)|\le Chs_i^2|y|$ and the derivative pairing after (5). Then $|R_a-\omega_a|\le |P_a-\omega_a|+B_a$, and $h\|A\|_2\|P-\omega\|_2\le Ch\delta^2$ by (2). The remaining products pair $\|A\|_2/\sqrt h$ with $h^{3/2}\|B\|_2$ and $\sqrt h\|M\|_2$ in (4). Replacing $\bar T_a$ by $Q_a$ against $Q_a$ changes the sum by at most $C\epsilon\delta U$ by (5). Combining (7), (8) and Cauchy-Schwarz yields
$$
 U^2\le\left\|\sum_a\bar T_a\right\|_2\delta+C\epsilon\delta U+C(h+\epsilon^2)\delta^2
 \le (1+C\epsilon)\delta U+C\epsilon\delta^2 .
$$
If $U>\delta$ divide by $U$. In all cases $U\le(1+C\epsilon)\delta$.

### Centred derivatives

Let $a(i)$ denote the axis of a near row and set $\lambda_i=p_i/R_a$ on $N_a$, so $\sum_{i\in N_a}\lambda_i=1$. The derivative $DF(x)y$ is the centred $D\phi(x)y$ since centring is a bounded linear map. Mixed derivatives in the two arguments of $K$ are therefore inner products of the corresponding derivatives of $F$. For $y_a\perp e_a$ we claim
$$
 \left\|\sum_{a,i\in N_a}\lambda_i
 [DF(e_a+v_i)-DF(e_a)]y_a\right\|_2^2
 \le C(h+\delta)\sum_a|y_a|^2 .                                           \tag{9}
$$
Put $Y_0^2=\sum_a|y_a|^2$. Within each axis the squared norm of the average is bounded by the average of squared norms. Centring is a contraction and the estimate for $Dq_a$ after (5) gives a total at most $Ch Y_0^2$ for these blocks.

For the other pairs use $DF(e_a+v_i)=DF(u_i)$ by homogeneity. Form matrices $\mathsf B,\mathsf B^0$ of columns $\sqrt{\lambda_i}u_i,\sqrt{\lambda_i}e_{a(i)}$ over the near rows. Then
$$
 \mathsf B^0(\mathsf B^0)^T=\sum_a e_a e_a^T,\qquad
 (\mathsf B-\mathsf B^0)(\mathsf B-\mathsf B^0)^T\preceq 4\kappa(D_A+V_N).
$$
Indeed $u_i-e_a=(c_i-1)e_a+c_i v_i$, $(1-c_i)^2\le s_i^2$ and $\lambda_i\le2\kappa p_i$. Apply $(r+s)^2\le2r^2+2s^2$ in each quadratic form. Hence
$$
 \|\mathsf B^0\|_{\rm op}=1,\qquad
 \|\mathsf B-\mathsf B^0\|_{\rm op}^2\le4\kappa\|H_0\|_F\le C\delta,\qquad
 \|\mathsf B\|_{\rm op}\le C .
$$
Choose independently on either side one of the lists $(u_i)$ and $(e_{a(i)})$, denoting the choices by $(\xi_i)$ and $(\eta_j)$. Write $q_{ij}=\xi_i\cdot\eta_j$. Uniformly in $i$,
$$
 \sum_{j:a(j)\ne a(i)}\lambda_j q_{ij}^2
 \le 2\sum_{b\ne a(i)}(\xi_i\cdot e_b)^2+2\|(\mathsf B-\mathsf B^0)^T\xi_i\|^2
 \le C(h^2+\delta).
$$
The first sum before the factor two is at most $h^2$ by orthogonality and the slope bound. Interchanging the lists gives the column estimate.

For the quadratic part of the kernel use the feature $xx^T/|x|$, whose matrix inner product with the corresponding feature of the other argument is multiplied by $\mu^2/2$. Its derivative at unit $x$ is
$$
 T(x,y)=yx^T+xy^T-(x\cdot y)xx^T .
$$
Let $\widetilde y_i=y_{a(i)}$. Write $Y$ and $Z'$ for the matrices with columns $\sqrt{\lambda_i}\widetilde y_i$ and $\sqrt{\lambda_i}(u_i\cdot\widetilde y_i)u_i$ respectively. Then
$$
 \|Y\|_F=Y_0,\qquad
 \|Z'\|_F^2\le\sum_a(A_a/R_a)|y_a|^2\le C\delta Y_0^2,
$$
using $|u_i\cdot y_a|\le s_i|y_a|$ and (2), (4). Put
$$
 \mathcal T_a=\sum_{i\in N_a}\lambda_i[T(u_i,y_a)-T(e_a,y_a)] .
$$
Since $e_a\cdot y_a=0$,
$$
 \sum_a \mathcal T_a=(\mathsf B-\mathsf B^0)Y^T+Y(\mathsf B-\mathsf B^0)^T-\mathsf B(Z')^T .
$$
The inequality $\|PQ^T\|_F\le\|P\|_{\rm op}\|Q\|_F$ and invariance under transposition bound this sum in Frobenius norm by $C\sqrt\delta\,Y_0$. The contribution of the quadratic kernel for distinct axes is exactly
$$
 \tfrac{\mu^2}{2}\left(\left\|\sum_a \mathcal T_a\right\|_F^2-\sum_a\|\mathcal T_a\|_F^2\right)
 \le C\delta Y_0^2 .
$$

For the remainder $q^4 j_4(q)$ we have $|q_{ij}|\le2h+h^2$ on distinct axes. Each mixed derivative of the corresponding kernel in directions $\widetilde y_i,\widetilde y_j$ is bounded by $Cq_{ij}^2|\widetilde y_i||\widetilde y_j|$ since at most two powers of $q$ are lost. For each of the four list choices, sum with weights $\lambda_i\lambda_j$ using $2|\widetilde y_i||\widetilde y_j|\le|\widetilde y_i|^2+|\widetilde y_j|^2$. The row and column estimates give $C(h^2+\delta)Y_0^2$. Together with the within-axis estimate this proves (9).

### Approximation in the derivative range

On $N_a$ put $x_i=e_a+v_i$, $\nu_a=M_a/R_a$ and set
$$
 H_a=\sum_{i\in N_a}\lambda_i\left[\phi(x_i)-\tfrac12D\phi(x_i)(v_i+\nu_a)\right],
 \qquad G_a=\sum_{i\in N_a}\lambda_i\phi(x_i).
$$
Expanding $\mathfrak w_a(v_i)$ and using $\sum_{i\in N_a}\lambda_i v_i=\nu_a$ gives
$$
 \bar H_a-F(e_a)=\bar W_a/R_a
 -\tfrac12\sum_{i\in N_a}\lambda_i[DF(x_i)-DF(e_a)]\nu_a .
$$
Multiply by $\omega_a$ and sum. In (9) take $y_a=\omega_a \nu_a$. The second term has norm at most
$$
 C\sqrt{h+\delta}\,\|M\|_2\le C\epsilon\delta
$$
by (4) and $\delta\le h$. By (7) and the bound on $U$ the resulting norm of $\sum_a\omega_a(\bar H_a-F(e_a))$ is at most
$[0.51(1+C\epsilon)/(1-\epsilon)+C\epsilon]\delta$.

To match the mean put $\gamma_a=(\mu-\mathbb E H_a)/\mathbb E G_a$. We have $\mathbb E G_a\ge\mu$ and
$$
 \mathbb E\phi(x_i)=\mu\sqrt{1+s_i^2},\qquad
 \mathbb E D\phi(x_i)(v_i+\nu_a)=\mu(s_i^2+v_i\cdot \nu_a)/|x_i| .
$$
Since $\sqrt{1+s_i^2}-1\le s_i^2/2$ and
$\sum_{i\in N_a}\lambda_i |v_i\cdot \nu_a|\le\sqrt{A_a/R_a}\,|\nu_a|\le A_a/R_a$,
we obtain $|\gamma_a|\le 3A_a/(2R_a)$. Thus $\Gamma_a=\omega_a\gamma_a$ satisfies $\|\Gamma\|_2\le C\|A\|_2\le C\epsilon\delta$ by (4). The centred correction obeys
$$
 \left\|\sum_a\Gamma_a\bar G_a\right\|_2^2
 \le C\sum_{i,j}\lambda_i\lambda_j|\Gamma_{a(i)}\Gamma_{a(j)}|(u_i\cdot u_j)^2
 \le C\|\Gamma\|_2^2 ,
$$
where $i,j$ range over near rows. Indeed $|x_i|\le2$ and $J(q)\le Cq^2$. The full weighted row sums $\sum_j\lambda_j(u_i\cdot u_j)^2=\|\mathsf B^Tu_i\|^2$ are bounded by $C$, so the second inequality follows by bounding twice each absolute product by the sum of squares. Consequently
$$
 H=\sum_a\omega_a(H_a+\gamma_a G_a),\qquad
 \mathbb E H=\mu A_*=\mathbb E G_*,\qquad
 \|H-G_*\|_2\le\left[0.51\frac{1+C\epsilon}{1-\epsilon}+C\epsilon\right]\delta .
$$

All constants in this last bound are independent of $\epsilon,h,c_0$ under the stated restrictions. First fix $\epsilon$ so the bracket is below $0.8$, possible since it tends to $0.51$. Take $N=\lfloor C_1/\epsilon^2\rfloor+1$ and the corresponding $h_{\min}$ from (4). Choose
$$
 0<c_0\le\min\left\{h_{\min}^2,\frac{\epsilon}{\kappa(C_2+\epsilon h_{\min}^{-3/2})},\mu\right\}.
$$
Then $S\le A_*+\delta/\mu\le2\kappa k$. The selected $h$ may vary with the rows. From here on constants may absorb fixed powers of $h_{\min}^{-1}$.

### A direction in the row parameters

For $w(z)=|z|z$ the derivative at a nonzero row is $J_i=\sqrt{r_i}(I+u_i u_i^T)$, with $\|J_i^{-1}\|_{\rm op}\le r_i^{-1/2}$ and $J_i z_i/2=w_i$. Set $J_i=0$ at zero. In oriented coordinates put
$$
 d_i=\omega_a\lambda_i[(1+\gamma_a)x_i-(v_i+\nu_a)/2]\quad(i\in N_a),
 \qquad d_i=0\quad\text{otherwise}.
$$
Since $w_i=p_i x_i$ on near rows and $D\phi(x_i)x_i=\phi(x_i)$, we have $\sum_{i:r_i>0} D\phi(w_i)d_i=H$. Undoing a reversal negates both $w_i,d_i$ and leaves $J_i$ unchanged, preserving this identity. Take
$$
 \Delta_i=J_i^{-1}(w_i-d_i)\quad(r_i>0),\qquad \Delta_i=0\quad(r_i=0).
$$
Then $DG[\Delta]=G-H$ and $\|g-DG[\Delta]\|_2=\|H-G_*\|_2\le0.8\delta$.

For a near row, in oriented coordinates,
$$
 w_i-d_i=\lambda_i\left[(R_a-\omega_a-\omega_a\gamma_a)x_i+
                 \tfrac12\omega_a(v_i+\nu_a)\right],\qquad
 \lambda_i\le 2\kappa r_i .
$$
It follows that
$$
 |\Delta_i|^2\le C r_i[(R_a-\omega_a)^2+\gamma_a^2+s_i^2+|M_a|^2].
$$
By (2), (4) and the fixed lower bound on $h$, $\|R-\omega\|_2+\|M\|_2+\|\gamma\|_2\le C\delta$. Since $r_i\le2p_i$ in the caps and $R_a\le(1+\epsilon)\kappa$, the sum over near rows is at most
$$
 C(\delta^2+\sum_a A_a)\le C(\delta^2+\sqrt k\,\|A\|_2)\le C\sqrt k\,\delta .
$$
On every other row $\Delta_i=z_i/2$, and
$$
 \sum_{i\notin\cup_a N_a}r_i\le S-\sum_a R_a
 \le |S-A_*|+\sqrt k\,\|R-\omega\|_2\le C\sqrt k\,\delta .
$$
This proves (1). Since $\delta^{3/2}=2^{3/4}L^{3/4}$, there is $c_L>0$ depending only on $\kappa$ such that $\|\nabla L\|\ge c_L k^{-1/4}L^{3/4}$ for $\delta\le c_0$, including $\delta=0$.

### ReLU

Use the original signed rows and put
$$
 \zeta=b-b_*+\tfrac12\left(\sum_i w_i-\sum_a\omega_a e_a\right).
$$
By $t_+=(|t|+t)/2$ the residual is $g/2+\zeta^TX$. The two terms are orthogonal by parity and $\mathbb E(\zeta^TX)^2=|\zeta|^2$. Therefore
$$
 \mathcal L=L/4+|\zeta|^2/2,\qquad
 \nabla_b\mathcal L=\zeta,\qquad
 \nabla_{z_i}\mathcal L=\nabla_{z_i}L/4+J_i^T\zeta/2 .
$$
Since $\|J_i\|_{\rm op}\le2\sqrt{r_i}$, the stacked odd contribution to the row gradient has squared norm at most $S|\zeta|^2$. With $D_*=\|\nabla\mathcal L\|$, we have
$$
 |\zeta|\le D_*,\qquad \|\nabla L\|/4\le D_*+\sqrt S\,|\zeta|\le(1+\sqrt S)D_* .
$$
Choose $c=\min(c_0^2/8,1/2)$. At $\mathcal L\le c$ we have $\delta\le c_0$ in both models and $|\zeta|\le1$ for ReLU. Subadditivity of the power $3/4$ and $S\le2\kappa k$ give for ReLU
$$
 \mathcal L^{3/4}\le L^{3/4}+|\zeta|
 \le\left[4c_L^{-1}k^{1/4}(1+\sqrt{2\kappa k})+1\right]D_*
 \le C k^{3/4}D_* .
$$
Taking $c'$ small enough for both models proves the gradient inequality.

### Existence and convergence of the flow

The gradient field is locally Lipschitz. At each parameter fix $g$ and define $h_g(u)=\langle g,\phi(u)\rangle$ for unit $u$. Applying $\langle g,\cdot\rangle$ to the radial and angular derivatives of the row output $|z_i|^2\phi(u_i)$ yields
$$
 \nabla_{z_i}L=|z_i|\left(2h_g(u_i)u_i+\nabla_{\!S}h_g(u_i)\right)
 \qquad(z_i\ne0),
$$
where $\nabla_{\!S}$ denotes the tangential gradient. In dimension one its value is zero. On unit pairs the uncentred kernel is $K+\mu^2$. It and its tangential gradient are bounded and jointly Lipschitz by the kernel formulas and the Lipschitz dependence of the tangent projection on the direction.

In the row gradient each student summand thus has the form $|z_i||z_j|^2$ times a bounded Lipschitz function of $u_i,u_j$, and each teacher summand has the factor $|z_i|\omega_a$. For nonzero $x,y$,
$$
 |y|\,|\widehat x-\widehat y|\le |x-y|+\big||x|-|y|\big|\le2|x-y| .
$$
Consequently $|x|^p$ times a bounded Lipschitz function of $\widehat x$ extends by zero to a locally Lipschitz function for $p=1,2$. Applying this in each slot separately covers also $i=j$ by restriction to the diagonal. Thus the even field is locally Lipschitz through zero, as is $J_i$ by the same estimate. The formulas for $\zeta$ and the ReLU gradients give the result for the full field.

Local existence and uniqueness follow from the finite-dimensional existence and uniqueness theorem for locally Lipschitz vector fields. Zero rows have zero velocity and remain zero by uniqueness. Along the solution
$$
 \dot{\mathcal L}=-\|\nabla\mathcal L\|^2,\qquad
 S\le A_*+\delta/\mu,\qquad \delta^2\le8\mathcal L .
$$
The row parameters are therefore bounded on the forward interval of existence. In the ReLU case $|b-b_*|\le|\zeta|+(S+A_*)/2$ and $|\zeta|\le\sqrt{2\mathcal L}$. A bounded trajectory stays in a compact ball on which the field is bounded, so it has a limit at any finite terminal time and can be continued there. This gives global forward existence.

If $\mathcal L(t_0)\le c$, the sublevel persists. While the loss is positive,
$$
\begin{aligned}
 (\mathcal L^{-1/2})'
 &=\frac{\|\nabla\mathcal L\|^2}{2\mathcal L^{3/2}}
 \ge \tfrac12(c')^2 k^{-2\alpha},\\
 -(\mathcal L^{1/4})'
 &=\frac{\|\nabla\mathcal L\|^2}{4\mathcal L^{3/4}}
 \ge \tfrac14 c' k^{-\alpha}\|\nabla\mathcal L\|.
\end{aligned}
$$
At zero loss the gradient vanishes and the flow is stationary. Integrating the first inequality proves the stated decay bound. For $\tau=2^{-584}k^{-110}$ and positive loss at $t_0$, the additional time until $\mathcal L\le\tau$ is at most
$$
 \frac{2k^{2\alpha}}{(c')^2}
 \left(\tau^{-1/2}-\mathcal L(t_0)^{-1/2}\right)_+
 \le \frac{2^{293}}{(c')^2}k^{55+2\alpha}
 \le \frac{2^{293}}{(c')^2}k^{113/2}.
$$
For zero loss this time is zero. Integrating the second inequality, up to the first zero if necessary, bounds the remaining length by
$$
 \int_{t_0}^\infty\|\dot\theta(t)\|\,dt
 \le 4k^\alpha\mathcal L(t_0)^{1/4}/c' .
$$
Thus the parameters are Cauchy at infinity. By continuity and the decay bound their limit has zero loss. The student and teacher functions then agree everywhere by continuity in the input and full Gaussian support. $\square$
