# Mass near every teacher line and a small gradient imply convergence

Let $X\sim N(0,I_d)$, let $e_1,\ldots,e_k$ be orthonormal, $1\le k\le d$, and let $b_*$ be arbitrary. Use any finite number of rows and train all student parameters by Euclidean gradient flow for
$$
 \mathcal L=\tfrac12\mathbb E(f-f_*)^2,\qquad
 f=b^TX+\sum_i |z_i|(z_i^TX)_+,\qquad
 f_*=b_*^TX+\sum_a(e_a^TX)_+ .
$$
Write $r_i=|z_i|^2$, $S=\sum_i r_i$, and $u_i=z_i/|z_i|$ for nonzero rows. Omit zero rows in directional sums.

**Theorem.** There are absolute constants $\eta,c_1,c>0$ such that
$$
 \min_{a\le k}\sum_{i:\ |u_i\cdot e_a|\ge(1+\eta^2)^{-1/2}}r_i\ge1-\eta,
 \qquad \|\nabla\mathcal L\|\le c_1/k                         \tag{A}
$$
imply $\mathcal L\le c$. From any state with $\mathcal L\le c$ the parameters converge to an exact fit. The sublevel can be taken inside any prescribed smaller absolute basin by decreasing $c,c_1$. Both poles count together. There is no separate upper mass, sign or transverse covariance hypothesis.

## Normalization

Let $\mu=\sqrt{2/\pi}$, $\phi(x)=|x^TX|/\mu$, $w_i=|z_i|z_i$, and put
$$
 G=\sum_i\phi(w_i),\quad G_*=\sum_a\phi(e_a),\quad
 g=G-G_*,\quad D=\|g\|_{L^2},\quad
 \sigma=\|\nabla_Z(D^2/2)\|,\qquad
 \zeta=b-b_*+(\sum_i w_i-\sum_a e_a)/2.
$$
Write $\mathrm d$ for differentials. At a nonzero row $J_i=\mathrm dw_i=\sqrt{r_i}(I+u_i u_i^T)$, and at zero $J_i=0$. The even row output also has derivative zero at zero by its quadratic norm bound. Elsewhere $\mathrm d\phi(x)y=\operatorname{sign}(x^TX)y^TX/\mu$ in $L^2$ by dominated convergence. Parity gives
$$
 \mathcal L=\mu^2 D^2/8+|\zeta|^2/2,\qquad
 \nabla_b\mathcal L=\zeta,\qquad
 \nabla_{z_i}\mathcal L=\tfrac{\mu^2}4\nabla_{z_i}(D^2/2)+J_i^T\zeta/2.
$$
Consequently $\sigma\le C(1+\sqrt S)\|\nabla\mathcal L\|$. All $C$ below are absolute and may increase. We may reverse rows independently in the even calculation.

For $q=\widehat x\cdot\widehat y$ (hats mean normalization),
$$
 \langle\phi(x),\phi(y)\rangle=|x||y|(1+J(q)),\quad
 J(q)=\sqrt{1-q^2}+q\arcsin q-1,\quad b_J=J(1)=\pi/2-1 .
$$
Indeed in the Gaussian plane the squared radius has mean two and the integral of $|\cos t\cos(t-\theta)|$ over a period is $2(\sin\theta+(\pi/2-\theta)\cos\theta)$ by splitting at the zeros, for $\theta=\arccos q$. Collinear pairs follow directly. Integrating $J'=\arcsin$ gives positive even coefficients starting with $1/2,1/24$, summing to $b_J$ by continuity and monotone convergence. Thus $q^2/2\le J(q)\le b_J q^2$. Use the isometric representation
$$
 \phi(x)=\left(|x|,\ \frac{xx^T}{\sqrt2|x|},\ F_H(x)\right),\qquad
 H(q)=J(q)-q^2/2,
$$
where $F_H$ has kernel $|x||y|H(q)$. Take the direct sum of $|x|\widehat x^{\otimes j}$ weighted by the square roots of the coefficients for $j\ge4$. Equality of Gram matrices gives an isometry on the closed feature span, hence also for derivatives. Centring (denoted by a bar) removes the first component. In particular with $C_z=\sum_i r_i u_iu_i^T$, $\Pi_T=\sum_a e_ae_a^T$ and $E=C_z-\Pi_T$,
$$
 |S-k|+\|E\|_F+
 \left\|\sum_i r_i u_i^{\otimes4}-\sum_a e_a^{\otimes4}\right\|_F\le CD.       \tag{1}
$$

## Preliminary bounds

For unit $u$ put $h(u)=\langle g,\phi(u)\rangle=S-k+\sum_i r_iJ(u\cdot u_i)-\sum_a J(u\cdot e_a)$. Radial and angular differentiation gives
$$
 \sigma^2=\sum_i r_i(4h_i^2+|\nabla_s h_i|^2),\qquad h_i=h(u_i),
$$
where $\nabla_s$ is spherical. In particular $h_i\ge S-k-b_J$. If $S>2k$ this implies $\sigma\ge(1-b_J)S^{3/2}$, incompatible with the comparison $\sigma\le C(1+\sqrt S)\|\nabla\mathcal L\|$ for sufficiently small $c_1$. Under (A) we therefore have $S\le2k$ and $\sigma\le Cc_1/\sqrt k$.

For now assume only the mass hypothesis and $\sigma\le\eta$, with $\eta$ sufficiently small. Call the indicated caps inner caps. They are disjoint, so $S\ge(1-\eta)k$ and $S-k\le b_J+C\eta$. We establish
$$
 \Lambda=\|C_z\|_{\rm op}\le C,\quad |S-k|\le C\eta,\quad
 \left|\sum_{\text{inner }a}r_i-1\right|
 +\sum_{i\notin\text{inner }a}r_i u_{ia}^2\le C\eta,\qquad u_{ia}=u_i\cdot e_a. \tag{2}
$$

Take a unit top eigenvector $n$, $t_i=u_i\cdot n$, $q_{ij}=u_i\cdot u_j$. Pair the gradient of $x\mapsto\langle g,\phi(x)\rangle$ at each $u_i$ with $r_i t_i n$ and sum. Its absolute value is at most $\sigma\sqrt\Lambda$ by Cauchy-Schwarz, since the gradient at $u_i$ is $h_iu_i+\nabla_sh_i$. The gradient equals
$$
 (S-k)u_i+\sum_j r_j[(\sqrt{1-q_{ij}^2}-1)u_i+\arcsin(q_{ij})u_j]
 -\sum_a[(\sqrt{1-u_{ia}^2}-1)u_i+\arcsin(u_{ia})e_a].
$$
The student arcsine sum contributes at least $|\sum r_i t_i u_i|^2=\Lambda^2$, since each higher power is a tensor Gram matrix with positive coefficient. The term $(S-k)u_i$ gives $(S-k)\Lambda\ge-(k-S)_+\Lambda$. The student square root costs at most $2(k-S+b_J)\Lambda+\sigma\sqrt\Lambda$ by $\sum_jr_j q_{ij}^2\le2(h_i+k-S+b_J)$ and $\sum r_i t_i^4\le\Lambda$. The teacher square root helps. The teacher linear term costs at most $\Lambda$ and its arcsine remainder at most $C\Lambda$, since $|\arcsin y-y|\le C|y|^3$ and
$$
 \sum_i r_i(\sum_a |n\cdot e_a|\,|u_{ia}|^3)^2
 \le\sum_a(n\cdot e_a)^2\sum_i r_i u_{ia}^2\le\Lambda .
$$
Thus $\Lambda\le C(1+(k-S)_+)$ by division when $\Lambda\ge1$.

Let $C_0\ge1$ be the absolute constant in $\Lambda\le C_0(1+(k-S)_+)$ from the preceding paragraph, and assume
$$
 \eta\le\eta_0:=\min\Big\{\tfrac12,\ \frac1{6(1+C_0)}\Big\}.
$$
Put $x_0=(k-S)_+$. The constants below are chosen in this order: $C_0$, then $\eta_0$, then $C_1,C_2$; none of them depends on $k$, $d$ or the number of rows. Every later smallness requirement on $\eta$ only decreases $\eta$, so it is compatible with what follows.

*A row with small residual in each inner cap.* Fix $a$ and let $\varrho_a$ be the sum of $r_i$ over inner cap $a$, so $\varrho_a\ge1-\eta\ge\frac12$. Since $\sum_i r_ih_i^2\le\sigma^2/4\le\eta^2/4$, the inner cap $a$ contains a row $i_a$ with $h_{i_a}^2\le\eta^2/(4\varrho_a)\le\eta^2/2$. Otherwise every row of the cap would have $h_i^2>\eta^2/(4\varrho_a)$ and the sum of $r_ih_i^2$ over the cap would exceed $\eta^2/4$.

*The spherical gradient of $h$.* Since $J'=\arcsin$, for unit $u$
$$
 \nabla_s h(u)=(I-uu^T)\Big[\sum_i r_i\arcsin(u\cdot u_i)\,u_i-\sum_a\arcsin(u\cdot e_a)\,e_a\Big].
$$
For a unit vector $n$, the Cauchy-Schwarz inequality and $|\arcsin y|\le\frac\pi2|y|$ give
$$
 \Big|n\cdot\sum_i r_i\arcsin(u\cdot u_i)u_i\Big|
 \le\frac\pi2\Big(\sum_ir_i(u\cdot u_i)^2\Big)^{1/2}\Big(\sum_ir_i(n\cdot u_i)^2\Big)^{1/2}\le\frac\pi2\Lambda,
$$
and the teacher part has norm at most $\frac\pi2(\sum_a(u\cdot e_a)^2)^{1/2}\le\frac\pi2$. Hence $|\nabla_sh|\le\frac\pi2(1+\Lambda)$ on the whole sphere. The function $h$ is even, and of class $C^1$ on the sphere because $J\in C^1[-1,1]$. The row $i_a$ lies in the inner cap, so its geodesic distance to the nearer of $\pm e_a$ is at most $\arctan\eta\le\eta$. Therefore
$$
 |h(e_a)|\le|h_{i_a}|+\tfrac\pi2(1+\Lambda)\eta\le3\eta(1+\Lambda)\qquad(\text{all }a).
$$

*Averaging over the axes.* For orthonormal $e_a$ and unit $u_i$ we have $\sum_bJ(e_a\cdot e_b)=b_J$ and $\sum_aJ(u_{ia})\le b_J\sum_au_{ia}^2\le b_J$. Hence
$$
 \sum_a h(e_a)=k(S-k)+\sum_ir_i\sum_aJ(u_{ia})-kb_J\le(S-k)(k+b_J).
$$
Dividing by $k$ and using the bound on $|h(e_a)|$,
$$
 -3\eta(1+\Lambda)\le(S-k)(1+b_J/k).
$$
If $S\ge k$ then $x_0=0$. If $S<k$ the inequality gives $x_0\le x_0(1+b_J/k)\le3\eta(1+\Lambda)\le3\eta(1+C_0+C_0x_0)$. Since $3C_0\eta\le\frac12$ we can absorb the term with $x_0$ on the right:
$$
 x_0\le C_2\eta,\quad C_2:=6(1+C_0),\qquad \Lambda\le C_0(1+x_0)\le2C_0,
$$
where $x_0\le C_2\eta\le1$ by the choice of $\eta_0$. Consequently $|h(e_a)|\le C_1\eta$ with $C_1:=3(1+2C_0)$.

*The field at the axes.* By the definition of $h$ and $J(e_a\cdot e_b)$,
$$
 \sum_ir_iJ(u_{ia})=b_J-(S-k)+h(e_a).\qquad(\ast)
$$
For rows of the inner cap $a$ we have $|u_{ia}|\ge(1+\eta^2)^{-1/2}$. The function $J$ is even and increasing on $[0,1]$ with $J'\le\pi/2$, and $1-(1+\eta^2)^{-1/2}\le\eta^2/2$, so $J(u_{ia})\ge b_J-\pi\eta^2/4=:b_J-\beta$, and $b_J-\beta>0.37$ because $\eta\le\frac12$. All other rows contribute non-negatively to $(\ast)$. With $\varrho_a\ge1-\eta$ the left side of $(\ast)$ is at least $(1-\eta)(b_J-\beta)$ from the inner cap alone, and the right side is at most $b_J+(C_1+C_2)\eta$. This gives the four bounds of (2):

* $S-k=b_J+h(e_a)-\sum_ir_iJ(u_{ia})\le b_J+C_1\eta-(1-\eta)(b_J-\beta)\le(C_1+2)\eta$. Together with $k-S\le x_0\le C_2\eta$ this gives $|S-k|\le(C_1+C_2+2)\eta$.
* $\varrho_a(b_J-\beta)\le b_J+(C_1+C_2)\eta$, hence $\varrho_a-1\le(C_1+C_2+1)\eta/0.37\le3(C_1+C_2+1)\eta$. With $\varrho_a\ge1-\eta$ this bounds $|\varrho_a-1|$.
* $\sum_{i\notin\text{inner }a}r_iJ(u_{ia})\le b_J+(C_1+C_2)\eta-(1-\eta)(b_J-\beta)\le(C_1+C_2+2)\eta$, and $J(y)\ge y^2/2$ gives $\sum_{i\notin\text{inner }a}r_iu_{ia}^2\le2(C_1+C_2+2)\eta$.
* $\Lambda\le2C_0$.

This proves (2), with an absolute constant $C$ that depends only on $C_0$.

## Moments and a common scale

Take fixed disjoint caps $I_a$ of slope at most $h_0=1/16$, and call their complement $I_*$. Orient each cap toward its axis and write
$$
 u_i=c_i(e_a+v_i),\quad v_i\perp e_a,\quad s_i=|v_i|,\quad
 c_i=(1+s_i^2)^{-1/2},\quad p_i=r_i c_i.
$$
Set $(P_a,Z_a,E_a)=\sum_{I_a}p_i(1,v_i,s_i^2)$, $V=\sum_{a,i\in I_a}p_i v_i v_i^T$, $V_*=\sum_{I_*}r_i u_i u_i^T$. Use $\ell^2$ norms for indexed families, equivalently Frobenius norms for vector columns. We have
$$
 \|P-\mathbf1\|_2+\|Z\|_2+\|(E_a)_a\|_2+\|V\|_F+\|V_*\|_F\le CD.       \tag{3}
$$
Indeed $d_a=\sum_i r_i u_{ia}^2(1-u_{ia}^2)$ has family norm $O(D)$ by diagonal subtraction in (1). It controls $\sum_{i\notin I_a}r_i u_{ia}^2+\sum_{I_a}r_i s_i^2$ up to an absolute factor. This and the quadratic diagonal bound the masses and second moments. The fourth tensor slices with three slots fixed at $e_a$, projected off $e_a$ in the fourth, differ from $Z_a$ by $O(d_a)$ since $|c_i^4-c_i|\le Cs_i^2$ and outside $|u_{ia}|^3\le u_{ia}^2$. The squared slice norms sum to $O(D^2)$. In the quadratic expansion the axial and cross terms thus have combined Frobenius norm $O(D)$ after subtracting $\Pi_T$, using $|c_i^2-c_i|\le Cs_i^2$ and orthogonality in one slot. What remains dominates $V_*+V/2$ in positive semidefinite order, which preserves the Frobenius norm inequality by taking traces.

For dyadic $t=h_0 2^{-l}$, $l\ge0$, let $m_a(t)$ sum $p_i$ in $t/2<s_i\le t$. Then
$$
 \sum_{a,t}t^3m_a(t)^2\le CD^2.                                          \tag{4}
$$
Take $\chi(y)=16(y-1)^2(2-y)^2$ on $[1,2]$, zero elsewhere, and $\rho$ the normal density. The tests $t^{-2}\chi''(x/t)/\rho(x)$ in $x=e_a^TX$ have norm at most $Ct^{-3/2}$ and are orthogonal by disjoint interiors or independence and zero mean. Conditional on $Y=X-xe_a$, teachers are affine on the test interval. Integrating by parts twice, the pairing with a student row is
$2r_i|u_{ia}|\mathbb E\chi(-u_i^TY/(tu_{ia}))/\mu$
or zero if $u_{ia}=0$. All contributions are nonnegative and on the shell the normal argument has standard deviation in $[1/2,1]$. Bessel's inequality gives (4).

Fix small $\epsilon>0$. At a dyadic scale $h\le\min(\epsilon,1/32)$ write
$$
 N_a=\{i\in I_a:s_i\le h\},\quad
 (R_a,M_a,A_a)=\sum_{N_a}p_i(1,v_i,s_i^2),\qquad B_a=P_a-R_a .
$$
Among the first $\lceil C/\epsilon^2\rceil$ eligible scales one can choose a common $h$ with
$$
 \|A\|_2/\sqrt h+\sqrt h\,\|M\|_2+h^{3/2}\|B\|_2\le\epsilon D.            \tag{5}
$$
Indeed with $d_a(t)=t^{3/2}m_a(t)$ the three entries before family norms are bounded by
$$
 \sum_{t\le h}(t/h)^{1/2}d_a(t),\quad
 \sqrt h|Z_a|+\sum_{t>h}(h/t)^{1/2}d_a(t),\quad
 \sum_{t>h}(h/t)^{3/2}d_a(t).
$$
Their joint $\ell^2(a,h)$ norms are $O(D)$ by the triangle inequality for shifted sequences and the geometric series, using (3),(4). Average the squares. Denote the last candidate by $h_{\min}$. Require $\eta\le h_{\min}^2$. By (2), since $u_{ia}^2\ge1/2$ on $I_a$,
$$
 |P_a-1|+|R_a-1|+B_a+E_a\le C\eta\le\epsilon .                         \tag{6}
$$
Here the inner slopes contribute at most $\eta^2$ times the inner mass to $E_a$.

## Controlling the trapezoidal error

For $v\perp e_a$, $s=|v|\le h$, define
$$
 Q(v)=\phi(e_a+v)-\phi(e_a)-\mathrm d\phi(e_a)v,\quad
 W(v)=Q(v)-\tfrac12\mathrm dQ(v)v,\quad
 T(v)=Q(v)-(s/h)^2 Q(hv/s)
$$
with zeros at $v=0$. Denote their $p_i$-weighted sums over $N_a$ by $Q_a,W_a,T_a$, respectively. We prove
$$
 \left\|W\right\|\le(.51+C\epsilon)D,\qquad W=\sum_a\bar W_a/R_a.         \tag{7}
$$

With $Y$ as above, put $l=|v^TY|$. On the side opposite to $v^TY$ and $0<|x|<l$, the functions $\mu Q(v),\mu W(v)$ equal $2(l-|x|),l-2|x|$, respectively, vanishing elsewhere almost surely. For lengths $l\le l'$ on the same side, the two Lebesgue product integrals are $I_Q=2l^2l'-2l^3/3$ and $I_W=l^3/3\le I_Q/4$, with absolute product integral for $W$ at most $l^2l'\le I_Q$. Opposite sides give zero. In the span of the two slopes of dimension $n=1,2$ integrate the transverse radius $R$ at fixed direction, setting $|x|=Ry$. Relative to using the density at $x=0$, the integral of $R^{n+2}\exp(-(1+y^2)R^2/2)$ gives a factor $(1+y^2)^{-(n+3)/2}$ between $1-5h^2/2$ and one on the support. Thus each $W$ pairing is at most $(1/4+5h^2/2)/(1-5h^2/2)<.51^2$ times the $Q$ pairing. Positive weights give $\|W_a\|\le .51\|Q_a\|$.

The triangles also give $\|Q(v)\|\le Cs^{3/2}$ and $\mathbb E Q(v)\le Cs^2$ by bounded density. Consequently
$$
 \|\bar T_a-Q_a\|\le CA_a/\sqrt h,\quad
 \|\mathrm dQ(v)y\|^2\le Cs|y|^2,\quad
 |\langle\bar T(v),\mathrm d\phi(e_a)y\rangle|
 +|\langle\bar W(v),\mathrm d\phi(e_a)y\rangle|\le Cs^2|y|
 \quad (y\perp e_a).                                                   \tag{8}
$$
For the derivative use the sign change interval and $\mathbb E[l(y^TY)^2]\le Cs|y|^2$. The pairings use $\mathbb E[l^2|y^TY|]\le Cs^2|y|$ and the same bound after rescaling.

Here are the cross estimates needed to recover $U^2=\sum_a\|Q_a\|^2$ from $D$. Pair either centred test at $v=sn$, $|n|=1$, with $\phi(y)$, obtaining $f_i(y)$ for test index $i$. This applies one of the functionals
$$
 f(s)-f(0)-sf'(0)-(s/h)^2[f(h)-f(0)-hf'(0)],\qquad
 f(s)-f(0)-s(f'(s)+f'(0))/2
$$
to $f(t)=K(e_a+tn,y)$ with $K(x,y)=|x||y|J(\widehat x\cdot\widehat y)$. Both kill quadratics, so Taylor's formula bounds them by $Chs^2\operatorname{Lip}(f'')$. For unit $y$ the Hessian in $x$ is
$$
 |x|^{-1}[(|v'|-1)(I-uu^T)+v'v'^T/|v'|],\quad
 u=\widehat x,\quad v'=y-(u\cdot y)u .
$$
This follows by differentiation and extends through the poles by continuity along lines, with the quotient zero at zero. The quotient is Lipschitz by bounded derivative off zero. Hence $|f_i(y)|\le Chs^2|y|$ everywhere. When $1/2\le|y|\le2$ and correlations along the segment are bounded away from $\pm1$, let $\Pi_i$ project onto $\operatorname{span}(e_a,n)$. Then
$$
 |f_i(y)|\le Chs^2|\Pi_i y|^2,\qquad
 |\partial_z^2 f_i(y)|\le Chs^2(|\Pi_i z|^2+|\Pi_i y|^2|z|^2).
$$
Indeed factor $(x\cdot y)^2$ from $K$. Three $t$ derivatives retain two factors bounded by $C|\Pi_i y|$, each replaceable by $C|\Pi_i z|$ on differentiation in $y$. The remaining smooth factor has bounded derivatives on this region. For the part from $H$ one can factor four powers, giving $|\partial_z f_i^H(y)|\le Chs^2|\Pi_i y|^2|z|$.

For two tests on distinct axes with slopes $sn,tm$ the pairing is bounded by
$$
 Ch^2s^2t^2[(n\cdot e_b)^2+(m\cdot e_a)^2+(n\cdot m)^2]
$$
by applying both Taylor bounds to the mixed derivative of order three in each variable. Each dot product factor or its derivatives is bounded by the sum of those three absolute inner products. Correlations are at most $2h+h^2$. Set
$H_0=\sum_{a,i\in N_a}p_i s_i^2\Pi_i=\sum_a A_a e_a e_a^T+V_N$
with $V_N=\sum_{a,i\in N_a}p_i v_i v_i^T\preceq V$, ignoring zero slopes. By (3), $\|H_0\|_F\le CD$. The weighted cross bound sums to $O(h^2 D^2)$ by expanding $\operatorname{tr}(H_0^2)$, also with factors $1/R_a,1/R_b$ by (6). From the diagonal bounds and (5),
$$
 \|\sum_a\bar T_a\|\le U+C\epsilon D,\qquad
 \|W\|\le .51 U/(1-\epsilon)+ChD .                                      \tag{9}
$$

In $\sum_a\langle\bar T_a,g\rangle$ the total contribution from outside the respective fixed caps, including the other teachers, is $O(hD^2)$. To see this, $I_*$ has fixed angular separation from the test segments since $h\le h_0/2$, and costs at most $Ch\operatorname{tr}(H_0 V_*)$. For other caps $b\ne a$ expand $f_i(e_b+v_j)$ through degree one at $e_b$, with correlations at most $h+h_0+hh_0$. Write $d_b'=e_b^TH_0 e_b$. The constant terms after teacher subtraction and the second order remainders cost at most
$$
 Ch\left[\sum_b d_b'(|P_b-1|+E_b)+\operatorname{tr}(H_0 V)\right],
$$
by the projected bounds above and $|\Pi_i(e_b+\xi v_j)|^2\le2|\Pi_i e_b|^2+2|\Pi_i v_j|^2$ for $0\le\xi\le1$. The linear part from $H$ costs $Ch\sum_b d_b'|Z_b|$. For the quadratic kernel each test gives $y^T L_i y/|y|$ with $L_i$ the functional applied to $xx^T/(2|x|)$. Its positive and negative parts are each dominated by $Chs_i^2\Pi_i$ by support and Taylor's bound. Thus $L'=\sum p_i L_i$ has $\|L'\|_F\le Ch\|H_0\|_F$. Including all axes the linear term is $2\sum_b Z_b^T L'e_b$ since $Z_b\perp e_b$. Deleting equal axes costs at most $Ch\sum_b A_b|Z_b|$. These are all $O(hD^2)$ by (3).

On axis $a$ the near sum minus teacher equals $Q_a+(R_a-1)\phi(e_a)+\mathrm d\phi(e_a)M_a$. The last two terms and remaining same-cap rows cost in total at most
$$
 C\sum_a[h A_a(|R_a-1|+B_a)+A_a|M_a|]\le C\epsilon D^2
$$
by the uniform test estimate, (8), $|R_a-1|\le |P_a-1|+B_a$, (3) and (5). Against $Q_a$, replacing $\bar T_a$ by $Q_a$ costs $C\epsilon DU$ in sum by (8). Thus
$U^2\le D(U+C\epsilon D)+C\epsilon(D^2+DU)$.
Dividing by $U$ if $U>D$ gives $U\le(1+C\epsilon)D$, proving (7) by (9).

## The coherent displacement

Let $\mathcal P$ be the orthogonal projection in the feature space onto the sum of the subspaces $\mathrm dF_H(e_a)e_a^\perp$. They are mutually orthogonal since $H'(0)=H''(0)=0$ by mixed differentiation. For $y\perp e_a$ the squared tangent norm is $b_J|y|^2$, by subtracting the quadratic tangent norm $|y|^2$ from $|y|^2/\mu^2$. Define column matrices
$$
 Y_a=b_J^{-1}\sum_i r_i H'(u_{ia})(u_i-u_{ia}e_a),\qquad
 m_a=M_a/R_a,\qquad t=\|\mathcal P g\|.
$$
Pairing with the tangents gives $t^2=b_J\|Y\|_F^2$. The teacher gives zero and row reversal preserves this formula. We need
$$
 \|\mathcal P W\|\le C\epsilon D,\qquad
 \|mm^T-YY^T\|_F\le C\sqrt\eta\,D .                                      \tag{10}
$$

For the first bound, pairing a single $\bar W(v)$ with the same-axis high degree tangent of a unit argument costs $Cs^2$ by (8) after subtracting the quadratic component, which costs $Cs^3$ by the trapezoidal Taylor bound on the smooth matrix feature. On a different axis $b$, for $y\perp e_b$ the function tested along $x=e_a+\xi n$ is
$H'(\xi(n\cdot e_b)/|x|)\,x\cdot y$.
Its value and first derivative vanish at zero. At $s$ its value and $s$ times its derivative are bounded by $Cs^3|n\cdot e_b|^3|y|$ since $H''(q)=O(q^2)$ near zero. Summing gives a bound $C(A_b+h e_b^T V e_b)$ for the pairing on each axis with unit argument. Take the family norm and use (3),(5).

For the second bound write $|Q|_4=\|QQ^T\|_F^{1/2}$. Trace Cauchy-Schwarz gives $\|QR^T\|_F\le |Q|_4|R|_4$, hence the triangle inequality by expansion. Jensen gives $mm^T\preceq C V$. We show $|Y-m|_4\le C\sqrt{\eta D}$.

* On $N_a$ the difference has column $\sum p_i[H'(c_i)/b_J-1/R_a]v_i$. The bracket is $O(s_i+\eta)$ since $\arcsin c_i=\pi/2-\arctan s_i$. Its weighted square sum is $O(\eta)$ by (6). Weighted Cauchy-Schwarz against any vector gives $QQ^T\preceq C\eta V$ for this difference matrix. The same holds for $I_a\setminus N_a$ by $B_a\le C\eta$.
* For $I_*$ first omit the projections off $e_a$. For any $x$, $|x\cdot Q_a|^2\le C\eta\sum_{I_*}r_i u_{ia}^4(x\cdot u_i)^2$ by $|H'(q)|\le C|q|^3$ and (2). Summing gives $QQ^T\preceq C\eta V_*$. Restoring projections costs at most a factor two in $|\cdot|_4$ since $\sum_a|e_a^TQ_a|^4\le\sum_a|Q_a|^4\le\|Q^TQ\|_F^2$.
* For other fixed caps $I_b$, $b\ne a$, split $u_i=c_i(e_b+v_i)$ in the vector factor. The transverse part before projection has $QQ^T\preceq C\eta V$ by the preceding Cauchy-Schwarz argument with $c_i v_i$ replacing that factor, and projections cost at most two again. The axial matrix in teacher coordinates has absolute column sums bounded by $C\sum_{b\ne a,i\in I_b}r_i|u_{ia}|^3$, at most both $C\eta$ by (2) and $Ce_a^TVe_a$. Absolute row sums are at most $C\sum_{I_b}r_i s_i^2\le C\eta$ by (6). Its operator norm is therefore $O(\eta)$ by weighted Cauchy-Schwarz, and its Frobenius norm is $O(D)$ by (3). Their product bounds its squared $|\cdot|_4$.

This proves the claimed difference bound by (3). Since $|m|_4\le C\sqrt D$, expanding the product difference proves (10).

## A direction in parameter space

For $i\in N_a$ put $\lambda_i=p_i/R_a$, $x_i=e_a+v_i$. Define
$$
 G_a=\sum_{N_a}\lambda_i\phi(x_i),\quad
 H_a=\sum_{N_a}\lambda_i[\phi(x_i)-\tfrac12\mathrm d\phi(x_i)(v_i+m_a)],
 \quad\gamma_a=(1-\mathbb E H_a)/\mathbb E G_a,\quad
 H_{\rm app}=\sum_a(H_a+\gamma_a G_a).
$$
Here $|\gamma_a|\le CA_a$ since $\mathbb E G_a\ge1$, $\mathbb E\phi(x)=|x|$, and $|m_a|^2\le A_a/R_a$. The mean is exact. Writing $F=\bar\phi$, expand the trapezoidal expression using $\sum_{N_a}\lambda_i v_i=m_a$ to get
$$
 H_{\rm app}-G_*=W-\tfrac12\sum_{a,i\in N_a}\lambda_i
 [\mathrm dF(x_i)-\mathrm dF(e_a)]m_a+\sum_a\gamma_a\bar G_a .              \tag{11}
$$
The last sum has norm $O(\epsilon D)$ by (5). Indeed $\sum\lambda_i u_i u_i^T\preceq C C_z$ has bounded operator norm, hence the $\lambda_j$-weighted row sums of $(u_i\cdot u_j)^2$ are bounded. Apply $J(q)\le Cq^2$, $|x_i|\le2$ and $2|\gamma_a\gamma_b|\le\gamma_a^2+\gamma_b^2$.

In the derivative difference sum the high degree component has squared norm at most $Ch\|m\|_F^2$. Within each axis use Jensen and (8). Across distinct axes, for either list of unit inputs $u_i$ or $e_{a(i)}$ on either side, the mixed derivative of the high degree kernel costs $Cq^2|m_a||m_b|$ for correlation $q$, since $|q|\le2h+h^2$ and $H$ vanishes to fourth order. The weighted sums of $q^2$ over other axes in each row and column are $O(h^2+\eta)$. At $e_a$ this follows by (2) or orthogonality, and moving to $u_i$ costs at most a factor two and $Ch^2$ by bounded covariance. Use $2|m_a||m_b|\le |m_a|^2+|m_b|^2$ and $\eta\le h^2$. By (5),(6) this component costs $C\epsilon D$ in norm.

The matrix derivative at unit $u$ on $y$ is
$[yu^T+uy^T-(u\cdot y)uu^T]/\sqrt2$,
unchanged under positive scaling of the base point. In the first two terms replace $u_i-e_a$ by $v_i$. The error is $O(h^2\|m\|_F)$ in Frobenius norm since $u_i-e_a-v_i=(1-1/c_i)u_i$. Multiply the bounded operator with columns $\sqrt{\lambda_i}u_i$ by the transpose of the matrix with columns $\sqrt{\lambda_i}(1-1/c_i)m_a$. Likewise the last term costs $Ch\|m\|_F$ since $|u_i\cdot m_a|\le h|m_a|$. Thus the matrix part of the sum before the factor $-1/2$ equals $\sqrt2\,mm^T+O_F(\epsilon D)$.

Pair (11) with $g$, whose matrix component is $E/\sqrt2$. By (7),(10), (1) and $E\succeq-I$,
$$
\begin{aligned}
 \langle g,H_{\rm app}-G_*\rangle
 &\le .51D\sqrt{D^2-t^2}-\tfrac12\operatorname{tr}(EYY^T)
        +C(\epsilon+\sqrt\eta)D^2\\
 &\le .51D\sqrt{D^2-t^2}+t^2/(2b_J)+C(\epsilon+\sqrt\eta)D^2 .
\end{aligned}
$$
For $D>0$ the leading coefficient after division by $D^2$ is at most
$1/(2b_J)+.51^2 b_J/2<.952$
by completing the square in $\sqrt{1-t^2/D^2}$. All error constants so far are independent of the smallest scale. Choose $\epsilon$ small, then the finite list in (5), then $\eta$ small for (2),(6), $\eta\le h_{\min}^2$ and a total coefficient at most $.98$. The resulting inequality
$$
 \langle g,G-H_{\rm app}\rangle\ge .02 D^2                              \tag{12}
$$
also holds for $D=0$.

In oriented coordinates take $d_i=\lambda_i[(1+\gamma_a)x_i-(v_i+m_a)/2]$ on $N_a$, zero elsewhere. Since $w_i=p_i x_i$ there and $\mathrm d\phi(x_i)x_i=\phi(x_i)$, these increments in $w$ give $H_{\rm app}$. Undo the orientations by reversing the corresponding increments as well. Set $D_i^{\rm par}=J_i^{-1}(w_i-d_i)$ on nonzero rows and zero otherwise. Then $\mathrm dG[D^{\rm par}]=G-H_{\rm app}$. As $|d_i|\le Cr_i$, $\|J_i^{-1}\|_{\rm op}\le r_i^{-1/2}$ and $S\le k+C\eta$, we have $\|D^{\rm par}\|\le C\sqrt k$. Pairing gives
$$
 D^2\le C\sqrt k\,\sigma .
$$
Under (A) choose $c_1$ last, small enough that $\sigma\le Cc_1/\sqrt k\le\eta$. Then $\mathcal L\le C c_1+c_1^2/2$, as small as any fixed positive threshold requires.

## Convergence on an absolute sublevel

For completeness the same construction gives the local gradient bound. Here neither the mass hypothesis nor a gradient hypothesis is made. The first step is that (1) alone gives (2) when $D$ is small.

*(2) from (1).* Let $K_1:=1+\sqrt2+\sqrt{24}<8$; by the isometric representation, the three terms on the left of (1) are at most $D$, $\sqrt2\,D$ and $\sqrt{24}\,D$, so (1) holds with constant $K_1$. Write $T_4=\sum_ir_iu_i^{\otimes4}-\sum_ae_a^{\otimes4}$, fix $\eta\le h_0=1/16$ and assume
$$
 D\le D_0:=\eta^3/K_1 .
$$
Then $|S-k|\le K_1D\le\eta^3$ and $\Lambda\le\|\Pi_T\|_{\rm op}+\|E\|_F\le1+K_1D\le2$. For the rest put $d_a=\sum_ir_iu_{ia}^2(1-u_{ia}^2)=E_{aa}-(T_4)_{aaaa}$, where $E_{aa}=e_a^TEe_a=\sum_ir_iu_{ia}^2-1$. Then $|d_a|\le\|E\|_F+\|T_4\|_F\le K_1D$. Let $I_a$ be the fixed cap of slope at most $h_0$ and $\delta_a:=\sum_{i\notin I_a}r_iu_{ia}^2+\sum_{i\in I_a}r_is_i^2$. Outside $I_a$ we have $1-u_{ia}^2\ge1/257$, and inside $u_{ia}^2(1-u_{ia}^2)=s_i^2/(1+s_i^2)^2\ge0.99\,s_i^2$, so
$$
 \delta_a\le257\,d_a\le257K_1D .
$$
Since $u_{ia}^2=1/(1+s_i^2)$ on $I_a$, we have $0\le\sum_{I_a}r_i-\sum_{I_a}r_iu_{ia}^2=\sum_{I_a}r_is_i^2/(1+s_i^2)\le\delta_a$, and $\sum_{I_a}r_iu_{ia}^2=1+E_{aa}-\sum_{i\notin I_a}r_iu_{ia}^2$. Hence
$$
 \Big|\sum_{I_a}r_i-1\Big|\le K_1D+2\delta_a\le515K_1D .
$$
The inner cap of slope $\eta$ is contained in $I_a$, and the rows of $I_a$ outside it have $s_i>\eta$, so their total $r_i$ is at most $\eta^{-2}\sum_{I_a}r_is_i^2\le\eta^{-2}\delta_a$. Therefore, using $D\le\eta^3/K_1$ and $\eta\le1/16$,
$$
 \Big|\sum_{\text{inner }a}r_i-1\Big|\le515K_1D+257K_1\eta^{-2}D\le260\eta,\qquad
 \sum_{i\notin\text{inner }a}r_iu_{ia}^2\le\delta_a+\eta^{-2}\delta_a\le259\eta .
$$
With $|S-k|\le\eta$ and $\Lambda\le2$ this is (2), with $C=520$. Only (1) was used, and the constants do not depend on $k$.

*The rest.* The gradient hypothesis and the mass hypothesis enter the proof only through (2), in the section Preliminary bounds. From (3) to (12) the proof uses (2) (in (6), in the three bullets after (10), in the bound for the derivative difference sums, in the bound for the last sum of (11), and through $S\le k+C\eta$ in the bound for $D^{\rm par}$) and the kernel estimates. The constants are fixed in this order: $\epsilon$ with $C\epsilon\le0.014$ (the $C$ of the last estimate before (12), which uses the $C$ of (2)), then the finite list of scales in (5) and its last member $h_{\min}$, then $\eta\le\min\{\eta_0,h_0,h_{\min}^2\}$ so small that (6) holds and $C\sqrt\eta\le0.014$, and only then the smallness $D\le D_0=\eta^3/K_1$. The constant $C$ of (2) is the larger of the two constants obtained in the section Preliminary bounds and in the present one. All of these are absolute numbers. Since $\mathcal L\ge\mu^2D^2/8$, we have $D^2\le4\pi\mathcal L$, and $D\le D_0$ holds whenever
$$
 \mathcal L\le c_{\rm sub}:=\min\Big\{\frac12,\ \frac{\eta^6}{256\pi}\Big\}.
$$
The constant $c$ of the theorem is taken at most $c_{\rm sub}$ (and at most the threshold of Theorem 5 of the README), and $c_1$ is chosen afterwards so that $Cc_1+c_1^2/2\le c$ and $Cc_1/\sqrt k\le\eta$. On $\{\mathcal L\le c_{\rm sub}\}$ we also have $S\le k+K_1D\le2k$ and $|\zeta|^2\le2\mathcal L\le1$, as used below.

Now constants may depend on the fixed scales. By (3),(5), $\|R-\mathbf1\|_2+\|M\|_2+\|\gamma\|_2\le CD$. On near rows subtraction gives
$$
 |D_i^{\rm par}|^2\le Cr_i[(R_a-1)^2+\gamma_a^2+s_i^2+|M_a|^2].
$$
Their sum is at most $C(D^2+\sum_a A_a)\le C\sqrt k D$. Elsewhere the squared length is $r_i/4$ and the remaining mass is bounded by $S-\sum_a R_a\le C\sqrt k D$. Thus (12) gives $\sigma\ge c' k^{-1/4}D^{3/2}$. For $\mathcal L\le c$ sufficiently small, $S\le2k$, $|\zeta|\le1$ and the comparison $\sigma\le C(1+\sqrt S)\|\nabla\mathcal L\|$ yields
$$
 \|\nabla\mathcal L\|\ge c'' k^{-3/4}\mathcal L^{3/4}.
$$

The flow is locally unique. The kernel and spherical gradient are jointly Lipschitz on unit pairs since $\arcsin(u\cdot v)$ equals $\pi/2$ minus spherical distance. The row factors $r_i$ at sources and $\sqrt{r_i}$ at evaluation give local Lipschitz bounds through zero by $|y||\widehat x-\widehat y|\le2|x-y|$. The same argument applies to $J_i$. Zero rows remain zero. Dissipation $\dot{\mathcal L}=-\|\nabla\mathcal L\|^2$ bounds $S$ via the mean and then $b$ via $\zeta$, giving global existence. Within the sublevel the gradient bound forces the limiting loss to be zero. While positive, $-(\mathcal L^{1/4})'\ge(c''/4)k^{-3/4}\|\nabla\mathcal L\|$, giving finite remaining path length. At zero loss the flow is stationary. The limit fits in $L^2$ and hence everywhere by continuity and full Gaussian support.
