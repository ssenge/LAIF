# A gap at stationary points for orthonormal teachers

## Statement

Let $1\le k\le d$, let $m$ be any finite nonnegative integer and let $X\sim N(0,I_d)$. By orthogonal invariance take the orthonormal teacher rows to be $e_1,\ldots,e_k$. For $W$ with rows $w_i^T$ put
$$
 f_V(X)=\sum_{j=1}^k|X_j|,\qquad
 f_W(X)=\sum_{i=1}^m|w_i^TX|,\qquad
 f=f_W-f_V,\qquad F(W)=\tfrac12\mathbb E f^2 .
$$
A stationary point is a point of differentiability with zero gradient in all row coordinates. We prove the result under the weaker condition
$$
 \mathbb E[f(X)\operatorname{sign}(w_i^TX)X]=0
 \qquad\text{for every }i\text{ with }w_i\ne0. \tag{1}
$$
Call these rows active. Zero rows impose no condition in (1) and determine no line. Use the smaller angle between lines, with $\tan(\pi/2)=+\infty$ and $\min\varnothing=+\infty$. Put
$$
 t_j=\min_{i:w_i\ne0}\tan\angle(\mathbb R e_j,\mathbb R w_i),
 \qquad \tau_k=\frac{.234}{\max(k,3)}.
$$

**Theorem.** If (1) holds and $F(W)>0$, then
$$
 \boxed{\displaystyle \max_{j\le k}t_j>\tau_k,\qquad F(W)>.056\,\tau_k^3.}
$$
This holds in particular at stationary points and local minima. At positive loss neither can have a zero row.

## Consequences

For $k=3$ the bounds are $.078$ and $.000026574912$. For every $k$, any stationary point with $F\le .056\,\tau_k^3$ is exact.

Let $\sigma(z)=\max(z,0)$. For the student $\sum_i\sigma(w_i^TX)+a^TX$ and teacher $\sum_{j\le k}\sigma(X_j)+a_V^TX$, take $a$ free and $a_V$ fixed. The residual is $f/2+b_a^TX$ with
$$
 b_a=a-a_V+\tfrac12\Big(\sum_i w_i-\sum_{j\le k}e_j\Big).
$$
Indeed $2\sigma(z)=|z|+z$. Even and odd functions are orthogonal, so the half mean squared loss is $F/4+\|b_a\|^2/2$. Optimizing the linear term gives exactly $F/4$. The change from $(W,a)$ to $(W,b_a)$ is invertible and affine. Thus at joint stationary points and local minima $b_a=0$, and the same angular conclusion holds at positive loss, with loss bound $.014\,\tau_k^3$.

## Notation

Write $w_i=r_i u_i$ on active rows, with $r_i>0$ and $\|u_i\|=1$. Either orientation gives the same absolute value and preserves (1). We use $i$ for students and $j,l$ for teachers. For random variables use $\langle g,h\rangle=\mathbb E[gh]$ and $\|g\|^2=\langle g,g\rangle$. Write $z_+=\max(z,0)$. All finite decimals are rational. Put
$$
 c=\sqrt{2/\pi},\quad \delta=1-c^2,\quad
 q=.234,\quad T=.078,\quad L=3.4,\quad b=.4,\quad \lambda=1.1 .
$$
Thus $\tau_k\le T$. For a standard normal $Z$, the sign is uniform and independent of $x=|Z|$, which has density $c e^{-x^2/2}$ on $[0,\infty)$. Write $\mathbb E_x$ for integration with this density. Integration of $x e^{-x^2/2}$ gives $\mathbb E x=c$. Integration by parts gives $\mathbb E x^n=(n-1)\mathbb E x^{n-2}$ for $n\ge2$. The moments of orders $2,3,4,5,6,8$ are $1,2c,3,8c,15,105$.

## Proof

### 1. Stationarity and the residual

The derivative in an active row is the left side of (1). Indeed $w_i^TX$ is almost surely nonzero, and the difference quotient of the absolute value in a unit direction is bounded by $\|X\|$. Locally the residual is bounded by a constant times $\|X\|$, giving dominated convergence and continuity of the active partial gradients. This proves (1) also at minima. Taking scalar products with $w_i$ and summing gives
$$
 \langle f,f_W\rangle=0,\qquad
 \sum_{j\le k}\langle f,|X_j|\rangle=-\|f\|^2. \tag{2}
$$
At positive loss some summand is negative. Moving a zero row to $s e_j$ for that $j$ changes $F$ by $|s|\langle f,|X_j|\rangle+s^2/2$, excluding both differentiability and local minimality. At zero loss the bound on output increments by $\sum_i\|\Delta w_i\|\|X\|$ gives differentiability with zero gradient even with zero rows.

We first construct a test detecting $t_j\ge t$ for $0<t\le T$. We then suppose every $t_j\le\tau_k$ and use (1) to bound the residual by functions associated with the nearest lines. The tests will force all these functions to vanish.

### 2. A centered test in one coordinate

Set $p=2/(3L)$ and define on $[0,L]$
$$
 H(y)=(1-y/2)_+^2-p,\qquad K(y)=\int_0^y H(v)\,dv .
$$
Extend both by zero outside this interval. For nonnegative integers $n,a$, substitution of $y=2v$ followed by $a$ integrations by parts gives
$$
 J_{n,a}=\int_0^2 y^n(1-y/2)^a\,dy
 =\frac{2^{n+1}n!a!}{(n+a+1)!}.
$$
Hence, with integrals over $[0,L]$,
$$
 I_n=\int y^nH=J_{n,2}-\frac{pL^{n+1}}{n+1},\qquad
 V_n=\int y^nH^2=J_{n,4}-2pJ_{n,2}+\frac{p^2L^{n+1}}{n+1}.
$$
We have $I_0=0$, and $H$ changes sign once from positive to negative. Thus $K\ge0$, $K(0)=K(L)=0$, $\int K=-I_1=.8$ and $\int yK=-I_2/2$.

Let $U(y)=\mathbb E|Z+y|$. Differentiation under the expectation gives
$s(y)=U'(y)=\mathbb E\operatorname{sign}(Z+y)=c\int_0^y e^{-v^2/2}\,dv$. Put
$$
 A=\int H(y)(U(y)-y)\,dy,\quad B=\int K s=.8-A,\qquad
 \beta_t=\sqrt{1+t^2}\,B .
$$
The identity for $B$ follows by parts. For $0<t\le T$ define, with $x=|X_j|$,
$$
 Q_j(t)=t e^{x^2/2} H(x/t)+\beta_t t^3(X_j^2-1). \tag{3}
$$
Both terms are centered, the first by cancellation of the density and $I_0=0$. Tests on distinct coordinates are therefore orthogonal. We use
$$
 .19823<A<.19825,\qquad .6<\beta_t<.605,\qquad
 c(.8-\beta_t)>.15669 . \tag{4}
$$
The scalar inequalities at the end give the bounds, including the more precise upper estimate on $\beta_t$ used in the last one.

### 3. What the test detects

For $0<t\le T$ and $t\le t_j$ we claim
$$
 \langle f,Q_j(t)\rangle>.15669\,t^3,\qquad
 \|Q_j(t)\|^2<.217\,t^3. \tag{5}
$$
The norm bound holds for every $0<t\le T$ regardless of $t_j$.

For a unit direction $u$ put $a=|u^Te_j|$. If $a>0$ for a student, then $r=\sqrt{1-a^2}/a\ge t$. Given $|X_j|=x$, the mean of $|u^TX|$ is $ar U(x/r)$ by independence and symmetry. Its derivative is $a s(x/r)$. For $a=0$ the derivative is zero. For $0\le x\le Lt$,
$$
 \sqrt{1+r^2}\,s(x/r)\le\sqrt{1+t^2}\,s(x/t). \tag{6}
$$
For $x>0$ the logarithmic derivative of the left side in $r$, multiplied by $r$, is $r^2/(1+r^2)-v s'(v)/s(v)$ with $v=x/r$. It suffices that $v s'(v)/s(v)\ge x^2/(v^2+x^2)$ for $0<v\le L$. Put $z=(LT)^2$. Up to $v=3$, $s(v)\le cv$ and
$(1+v^2/z)e^{-v^2/2}\ge1$ by concavity of $\log(1+w/z)-w/2$ in $w=v^2$ and its endpoint values. From $3$ to $L$, $s(v)\le1$ and $cv e^{-v^2/2}\ge cL e^{-L^2/2}>z/9$. This proves (6), also immediate at zero.

Put $M_j=\sum_i r_i(u_i^Te_j)^2$ over active rows. Since $1/a=\sqrt{1+r^2}$, (6) bounds the conditional student derivative by $M_j\sqrt{1+t^2}\,s(x/t)$. The conditional teacher derivative is one. Thus for $g(x)=\mathbb E[f\mid |X_j|=x]$, pairing with the first term of (3) gives
$$
 ct^2\int H(y)g(ty)\,dy=-ct^3\int K(y)g'(ty)\,dy
 \ \ge\ ct^3(.8-\beta_t M_j).
$$
For any unit $u$, conditioning on $Z=u^TX$ gives $\mathbb E[X_j^2-1\mid Z]=a^2(Z^2-1)$ by orthogonal decomposition. Consequently $\langle |u^TX|,X_j^2-1\rangle=ca^2$ by the third and first absolute moments. The second term of (3) contributes $ct^3\beta_t(M_j-1)$. The sum gives the first bound of (5).

The first term of (3) paired with $X_j^2-1$ gives $ct^4 I_2<0$. Since $\mathbb E(X_j^2-1)^2=2$, dropping the mixed term gives
$$
 t^{-3}\|Q_j(t)\|^2\le c\int e^{t^2y^2/2}H^2\,dy+2\beta_t^2 t^3
 \le c(V_0+.52T^2 V_2)+2(.605)^2 T^3<.217 .
$$
Here $e^{w/2}\le1+.52w$ for $0\le w\le z$ by convexity and the endpoint bound. The Cauchy-Schwarz inequality now gives
$$
 F>\frac{(.15669)^2}{2(.217)}\,t^3>.056\,t^3
 \qquad (0<t\le\min(t_j,T)). \tag{7}
$$

### 4. Convexity on half lines

Assume henceforth $t_j\le\tau_k$ for every $j$. For $t=t_j>0$ orient a nearest row along $e_j+t v_j$ with $v_j$ unit and orthogonal to $e_j$. Write $Y=v_j^TX$, independent of $X_j$ and standard normal. For $x=|X_j|$ put
$$
 D_j=x-X_j\operatorname{sign}(X_j+tY).
$$
This is $D=2x\mathbf1_{\{x<h\}}$, $h=t|Y|$, when the sign of $X_j$ opposes that of $Y$, and zero on the other sign, up to null sets. For $t_j=0$ set $D_j=G_j=Q_j=0$, using $Q_j=Q_j(t_j)$ otherwise. Testing the chosen row in direction $e_j$ in (1), also for an exact line, gives $\langle f,|X_j|\rangle=\langle f,D_j\rangle$. Thus
$$
 \|f\|^2+\sum_j\langle f,D_j\rangle=0 . \tag{8}
$$

Fix the other coordinates and the sign of $X_j$. Then $f$ is convex in $x\ge0$, since the teacher is affine and the student a sum of absolute values of affine functions. On the opposing sign we construct $G_j$ as follows. For $h>b$ take $G_j=D$. For $0<h\le b$ let $P$ be orthogonal projection in the half-normal law onto $1,x$, and put
$$
 B_h=2(\lambda h^2-x)_+,\qquad A_h=P(D+B_h),\qquad G_j=A_h-B_h .
$$
Use zero on the other sign or at $h=0$. In all cases the moments against $1,x$ on each half line are preserved.

Denote the moments of $D$ by $m_h,n_h$ and those of $D+B_h$ by $m',n'$. Direct integration gives, for every $h\ge0$,
$$
\begin{aligned}
 m_h&=2c(1-e^{-h^2/2}),&
 ch^2(1-h^2/4)&\le m_h\le ch^2,\\
 n_h&=2c\int_0^h x^2e^{-x^2/2}\,dx,&
 (2c/3)h^3(1-.3h^2)&\le n_h\le(2c/3)h^3 .
\end{aligned} \tag{9}
$$
The bounds integrate $1-x^2/2\le e^{-x^2/2}\le1$. Inverting the Gram matrix with diagonal $1,1$ and off-diagonal $c$ gives
$$
 A_h(x)=\frac{m'-cn'+(n'-cm')x}{\delta}.
$$
For $0<h\le b$, $m'-m_h\le c\lambda^2 h^4$ by the area of the triangle. Also $n'/m'\le 2h/3$. Indeed multiplying a measure by a decreasing density can only lower its mean, since the covariance of the identity and a decreasing function is nonpositive by averaging the product of their differences on two independent copies. The means for $2x$ on $[0,h]$ and for $B_h$ before this weighting are $2h/3$ and $\lambda h^2/3$, respectively, by integration. This argument also gives $n_h/m_h\le 2h/3$.

Thus $A_h$ decreases strictly and $\delta A_h(h)\ge m'(1-2ch/3-ch)>0$. Moreover $\lambda^2 h\le(2c/3)(1-.3h^2)$ implies $m'-m_h\le cn_h$, so $A_h(0)\le ch^2/\delta<2\lambda h^2$. Since $\lambda h^2<h$, $D+B_h\ge2\lambda h^2$ on $[0,h)$ and vanishes on $[h,\infty)$. Hence $D-G_j$ has signs $+,-,+$ with breaks at $h$ and the root of $A_h$ beyond $h$. Subtract from $f$ its secant through these two arguments. Convexity makes the difference nonpositive between them and nonnegative outside. The secant pairs to zero with $D-G_j$ by the two moments. Therefore $\langle f,D_j\rangle\ge\langle f,G_j\rangle$ after averaging. With $G=\sum_j G_j$, (8) yields
$$
 \|f\|^2+\langle f,G\rangle\le0,\qquad \|2f+G\|\le\|G\|. \tag{10}
$$

### 5. Size and second moment of one replacement

For $t=t_j>0$ put $g_j=G_j/t^2$. We prove
$$
 \|g_j\|^2\le 2.629-4.5t,\qquad
 -.84\le\langle g_j,X_j^2-1\rangle\le0. \tag{11}
$$
Consider first the opposing sign with $0<h\le b$. The decomposition $G_j=PD-(I-P)B_h$ is orthogonal. Thus
$$
\begin{aligned}
 \mathbb E_x G_j^2
 &\le \frac{m_h^2-2cm_h n_h+n_h^2}{\delta}
        +c(2\lambda)^3h^6/6\\
 &\le \frac{c^2h^4}{\delta}(1-4ch/3+4h^2/9)+c(2\lambda)^3h^6/6.
\end{aligned} \tag{12}
$$
The first line uses the inverse Gram matrix and $c\int_0^{\lambda h^2}4(\lambda h^2-x)^2\,dx$. For the second, Taylor's formula gives
$m_h/(ch^2)\le1-h^2/4+h^4/24\le1-.24h^2$.
By (9), $n_h/m_h\ge(2h/3)(1-.3h^2)$. Dividing $m_h^2-2cm_h n_h$ by $c^2h^4$ therefore gives at most
$$
 (1-.24h^2)^2(1-4ch/3+.4ch^3)\le1-4ch/3 .
$$
Indeed $1-4ch/3>0$, and the reduction in this term from the squared factor is at least
$$
 h^2(.24)(2-.24b^2)(1-4cb/3)>.4cbh^2\ge .4ch^3 .
$$
The bound for $n_h^2$ follows directly from (9).

The last line of (12) is nonnegative for all $h$, since its quadratic is $(2h/3-c)^2+\delta$. Average it over all $Y$ with sign probability $1/2$ and divide by $t^4$. Using the fourth through sixth moments gives
$$
 \frac{3c^2}{2\delta}-\frac{16c^4}{3\delta}t
 +\frac{15}{2}\left(\frac{4c^2}{9\delta}+\frac{c(2\lambda)^3}{6}\right)t^2
 \le 2.629-5.94t+16.47t^2.
$$
For $h>b$ add the full bound $\mathbb E_x D^2\le4ch^3/3$. With $a=b/t$, integration of $y^3e^{-y^2/2}$ gives
$\mathbb E[|Y|^3\mathbf1_{\{|Y|>a\}}]=c(a^2+2)e^{-a^2/2}$. The additional cost after averaging and division is at most
$$
 \frac{2c^2}{3t}(a^2+2)e^{-a^2/2}=t\,R(a),\qquad
 R(a)=\frac{2c^2}{3b^2}a^2(a^2+2)e^{-a^2/2}.
$$
For $a\ge a_*=b/T$, the logarithmic derivative is $2/a+2a/(a^2+2)-a<4/a-a<0$, and $R(a_*)<.011$. This proves the norm bound in (11).

For $0<h\le b$ the moment against $X_j^2-1$ on the opposing sign is
$$
 c(n'-cm')/\delta+\mathbb E_x[B_h(1-x^2)] .
$$
Indeed $\mathbb E_x[x(x^2-1)]=c$. The triangle ends before $1$, so its displayed contribution lies in $[0,c\lambda^2h^4]$. The whole moment is at least $-c^3h^2(1+\lambda^2b^2)/\delta$ by the upper bound on $m'$. Divided by $ch^2$ it is at most
$$
 \frac{c(2b/3-c)(1-b^2/4)}{\delta}+\lambda^2 b^2<-.9 ,
$$
using $n'/m'\le 2b/3<c$ and the lower bound on $m_h$. For $h>b$ the moment lies between $-ch^2$ and $ch^4/2$ by separately integrating $-D$ and $x^2D$ with density bounded by $c$. After sign averaging and division by $t^2$, the lower bound is $-\max\{c^3(1+\lambda^2 b^2)/(2\delta),c/2\}>-.84$, since $\mathbb E Y^2=1$. For the upper bound use
$\mathbb E[Y^2\mathbf1_{\{|Y|>a\}}]\le3/a^2<.12$ by the fourth moment. The result is at most $(c/2)[-.9(1-.12)+3T^2/2]<0$. This proves (11).

### 6. Two different teacher coordinates

For distinct $j,l$ with $t_j,t_l>0$ we prove
$$
 \langle g_j,g_l\rangle\le1.51 . \tag{13}
$$
Let $P_j$ project onto functions affine in the signed $X_j$ with coefficients depending on the remaining coordinates. It takes the conditional moments against $1,X_j$ as coefficients, since these are orthonormal in that coordinate. The projections $P_j,P_l$ commute by integration in independent variables. Write $L_j=P_jg_j$ and $R_j=g_j-L_j$. With $t=t_j$, $Y=v_j^TX$ and $h=t|Y|$, preservation of both half-line moments gives
$$
 L_j=M(Y)+X_jN(Y),\quad M=\frac{m_h}{2t^2},\qquad
 N=-\frac{\operatorname{sign}(Y)n_h}{2t^2}.
$$
Here the factor $1/2$ is the sign probability. Put $M^0=cY^2/2$. By (9),
$$
 0\le M^0-M\le ct^2Y^4/8,\qquad |N|\le ct|Y|^3/3 .
$$
Orthogonality of $M(Y)$ and $X_jN(Y)$ and the Gaussian moments imply
$$
\begin{aligned}
 \|L_j\|^2&\le 3c^2/4+15c^2T^2/9<.486,\\
 \|L_j-M^0\|^2&\le105c^2T^4/64+15c^2T^2/9<(.086)^2,\\
 \|L_j\|^2&\ge(c^2/4)(3-7.5t^2)\ge.1591(3-7.5t^2),\qquad
 \|R_j\|<1.48 .
\end{aligned} \tag{14}
$$
For the lower bound use $M^2\ge(M^0)^2-2M^0(M^0-M)$, then subtract from (11) for $R_j$.

Two orthogonal functions in the kernel of $P_j$ are
$$
 U_1=c^2-c|X_j|,\qquad
 U_2=\operatorname{sign}(X_j)(1-c|X_j|)Y .
$$
Indeed parity gives orthogonality and the remaining vanishing moments are $\mathbb E U_1=0$ and $\mathbb E_x[x(1-cx)]=0$. Their squared norms are $c^2\delta,\delta$, by expansion. Both belong to the range of $P_l$, since $Y$ is linear in the other coordinates. Their inner products with $R_j$ equal those with $g_j$. Again using the two preserved moments,
$$
\begin{aligned}
 \langle g_j,U_1\rangle
 &=\mathbb E[c^2m_h-cn_h]/(2t^2)
 \ge(c^3/2)(1-4t/3-.75t^2),\\
 -\langle g_j,U_2\rangle
 &=\mathbb E[|Y|(m_h-cn_h)]/(2t^2)
 \ge c^2(1-t-t^2).
\end{aligned}
$$
In the first line (9) gives $(c^3/2)(1-3t^2/4)-(c^2t/3)(2c)$. In the second it gives $(c/2)(2c-8ct^2/4)-(c^2t/3)3$. Both lower bounds are positive. Subtracting the squared projections onto $U_1,U_2$ from the bound for $\|R_j\|^2$ yields
$$
\begin{aligned}
 \|(I-P_l)R_j\|^2
 &\le 2.629-4.5t-.1591(3-7.5t^2)\\
 &\quad-.2788(1-4t/3-.75t^2)^2-1.115(1-t-t^2)^2<.76 .
\end{aligned}
$$
Here the exact projection coefficients in the lower bounds are $c^4/(4\delta)$ and $c^4/\delta$. For the final inequality use $(1-u)^2\ge1-2u$ and $t^2\le Tt$.

By commutation and self-adjointness,
$$
 \langle R_j,R_l\rangle
 =\langle (I-P_l)R_j,(I-P_j)R_l\rangle\le.76 .
$$
Writing $Y=sX_l+Y'$ where $s=v_j^Te_l$ and $Y'$ uses neither coordinate $j$ nor $l$, we have $(I-P_l)M^0=(c/2)s^2(X_l^2-1)$. Hence $\langle M^0,R_l\rangle=(c/2)s^2\langle X_l^2-1,g_l\rangle\le0$ by (11). Each mixed product $\langle L_j,R_l\rangle$ is therefore at most $.086(1.48)$ by (14). The contribution from $\langle L_j,L_l\rangle$ is at most $.486$ by Cauchy-Schwarz. Thus the sum is at most $.486+.76+2(.086)(1.48)<1.51$, proving (13).

### 7. Summing the replacements

Let $S=\sum_j t_j^3$. By (11), (13) and $2t_j^2t_l^2\le t_j^4+t_l^4$,
$$
 \|G\|^2\le\sum_j[2.629-4.5t_j+1.51(k-1)]t_j^4\le .414 S. \tag{15}
$$
Indeed the bracket times $t_j$ increases up to $\tau_k$, since $2.629-9T>0$. For $k\le3$ its endpoint value is largest at $3$. For $k\ge3$ that value is
$$
 1.51q+(2.629-1.51)(q/k)-4.5(q/k)^2 .
$$
It increases in $q/k$ up to $T$ since $2.629-1.51>9T$. Thus $k=3$ suffices throughout.

### 8. Pairing the replacements with the tests

We claim, for positive $t_j,t_l$,
$$
 \langle g_j,Q_l\rangle\ge0\quad(j\ne l),\qquad
 \langle g_j,Q_j\rangle\ge-1.7t_j^3. \tag{16}
$$
For $j\ne l$ only $M(Y)$ contributes, by integrating in $X_j$. Put $t=t_j$, $s=v_j^Te_l$, $D_0=1+t^2(1-s^2)$. Conditionally on $X_l=x$, $Y$ has the law of $sx+\sqrt{1-s^2}Z$. Completing the square in the combined exponent $-(Z^2+t^2Y^2)/2$ gives
$$
 Z^2+t^2Y^2=D_0\left(Z+\frac{t^2sx\sqrt{1-s^2}}{D_0}\right)^2+
 \frac{t^2s^2x^2}{D_0}.
$$
Thus the conditional mean of $M$ is even and equals
$$
 m(x)=\frac{c}{t^2}\left(1-D_0^{-1/2}e^{-t^2s^2x^2/(2D_0)}\right).
$$
For $x\ge0$ its derivative is at most $cs^2x$, since the remaining multiplier is $D_0^{-3/2}$ times the exponential. With $u=t_l$, integration by parts as in Step 3 bounds the pairing with the first term of $Q_l$ below by $-c^2s^2u^4|I_2|/2$. For the second term, condition instead on $Y$. The conditional mean of $X_l^2-1$ is $s^2(Y^2-1)$. Scaling the Gaussian integral gives $\mathbb E[e^{-t^2Y^2/2}Y^n]=(1+t^2)^{-(n+1)/2}$ for $n=0,2$. Hence
$$
 \langle M,X_l^2-1\rangle=cs^2(1+t^2)^{-3/2}.
$$
The correction covers the possible negative pairing since $cT|I_2|/2<.6/(1+T^2)^{3/2}$.

On the diagonal the correction costs at most $.605(.84)t^3$ by (11). For the first term the density exponential cancels. On the opposing sign with $h\le b$ the affine part is decreasing, so it pairs nonnegatively by $K\ge0$. Since $H\le1-p$ and $\int_0^\infty B_h\,dx=\lambda^2h^4$, the triangle costs at most
$$
 \frac{ct}{2t^2}(1-p)\lambda^2\,\mathbb E h^4
 =c(1-p)\lambda^2(3/2)t^3 .
$$
For $h>b$ use $|H|\le1$ and $\int_0^h 2x\,dx=h^2$. With $a=b/t$ the cost is at most
$$
 \frac{ct}{2}\mathbb E[Y^2\mathbf1_{\{|Y|>a\}}]
 \le\frac{c^2t}{2a}(a^2+2)e^{-a^2/2}
 =t^3\frac{3R(a)}{4a}<.002t^3 ,
$$
using the third tail moment from Step 5. Adding the three costs proves (16).

### 9. Conclusion

Let $Q=\sum_j Q_j$. By centering and independence $\|Q\|^2\le.217 S$. From (5) and (16), $\langle f,Q\rangle\ge.15669 S$ and $\langle G,Q\rangle\ge-1.7\sum_j t_j^5$. Thus (10) and (15) give
$$
 [2(.15669)-1.7T^2]S\le\langle 2f+G,Q\rangle
 \le\sqrt{.414(.217)}\,S .
$$
The left coefficient is strictly larger. Hence $S=0$, so $G=0$ and (10) gives $F=0$. This proves the angular conclusion by contraposition. At positive loss choose $j$ with $t_j>\tau_k$ and apply (7) at $t=\tau_k$. This proves the loss bound. The argument includes dimension one since a transverse unit vector is used only for a finite strictly positive tangent.

## Scalar inequalities

Use the lower endpoints for positive factors in lower bounds and the upper endpoints in upper bounds. Reverse these choices for reciprocals and negated factors.

**S1. Gaussian constant.** We have $q=3T$, $0<T<b<1$, $L>3$, $.056T^3=.000026574912$ and $.056/4=.014$. Use
$$
 c_- = .79788<c<c_+=.79789,\qquad
 \delta_-=1-c_+^2<\delta<1-c_-^2=\delta_+ .
$$
Indeed $\pi/4=\arctan(1/2)+\arctan(1/3)$ by the addition formula, since the sum is in $(0,\pi/2)$ and has tangent one. For each argument $x$ use $D(x)=\sum_{j=0}^{23}(-1)^j x^{2j+1}/(2j+1)$ and $D(x)+x^{49}/49$ as lower and upper bounds, by integrating the geometric expansion of $1/(1+x^2)$. Four times the respective sums give $\pi_-,\pi_+$ with $c_-^2\pi_+<2<c_+^2\pi_-$.

For exponentials below, let $E(x)=\sum_{j=0}^{48}x^j/j!$. For $0<x<50$,
$$
 E(x)<e^x<E(x)+\frac{x^{49}}{49!(1-x/50)}
$$
by bounding successive ratios in the tail by $x/50$.

**S2. Test integrals.** We have $0<p<1-p<1$, $I_0=0$, $I_1=-.8$, $I_2<0$, $V_0=2/5-4/(9L)$ and $0<V_2<.476$. Put
$$
 D_A=\sum_{j=0}^{39}\frac{(-1)^j I_{2j+2}}{2^j j!(2j+1)(2j+2)},\qquad
 \epsilon=\frac{c_+L^{83}}{2^{40}40!\,81\cdot82}.
$$
Taylor's formula for $e^{-v^2/2}$ through degree $39$ in $v^2/2$ bounds the error by $v^{80}/(2^{40}40!)$. Integrate twice from zero using $U(0)=c$, $U'(0)=0$, then against $H$. Since $|H|\le1$ and $I_0=0$, $|A-.8-cD_A|\le\epsilon$. With $\beta_*=1.00304(.8-.19823)$ the rational inequalities are
$$
\begin{gathered}
 D_A<0,\qquad .19823<.8+c_+D_A-\epsilon,\qquad
 .8+c_-D_A+\epsilon<.19825,\\
 1+T^2<(1.00304)^2,\quad
 .6<.8-.19825<\beta_*<.605,\\
 c_-(.8-\beta_*)>.15669 .
\end{gathered}
$$

**S3. Derivative and norm.** For $z=(LT)^2$,
$$
\begin{gathered}
 e^{9/2}<1+9/z,\qquad (z/9)e^{L^2/2}<c_-L,\qquad e^{z/2}<1+.52z,\\
 c_+(V_0+.52T^2(.476))+2(.605)^2 T^3<.217,\qquad
 (.15669)^2>2(.217)(.056).
\end{gathered}
$$

**S4. Projection on a half line.** Put $u=2/3$. Then
$$
\begin{gathered}
 \lambda b<1,\quad ub<c_-,\quad (1+u)c_+ b<1,\quad c_+<2\lambda\delta_-,\\
 \lambda^2 b<uc_-(1-.3b^2),\qquad 1/4-b^2/24>.24,\\
 1-.24b^2>0,\quad 1-2uc_+b>0,\quad
 .24(2-.24b^2)(1-2uc_+b)>.4c_+b .
\end{gathered}
$$

**S5. Size and moment.** Put $C=2.629$, $D=4.5$, $a_*=b/T$. Then
$$
\begin{gathered}
 \frac{3c_+^2}{2\delta_-}<C,\qquad
 \frac{16c_-^4}{3\delta_+}>5.94,\qquad
 \frac{15}{2}\left(\frac{4c_+^2}{9\delta_-}+\frac{c_+(2\lambda)^3}{6}\right)<16.47,\\
 a_*>5,\quad \frac{2c_+^2(a_*^2+2)}{3T^2 E(a_*^2/2)}<.011,\quad
 5.94-16.47T-.011>D,\\
 \frac{c_-(ub-c_-)(1-b^2/4)}{\delta_+}+\lambda^2 b^2<-.9,\quad
 \max\left(\frac{c_+^3(1+\lambda^2 b^2)}{2\delta_-},\frac{c_+}{2}\right)<.84,\\
 3(T/b)^2<.12,\qquad 3T^2/2<.9(1-.12).
\end{gathered}
$$

**S6. Two projections.** Write $\mu=.1591$, $v=.2788$, $w=1.115$, $N_*=15c_+^2T^2/9$. Then
$$
\begin{gathered}
 c_-^2/4>\mu,\qquad c_-^4/(4\delta_+)>v,\qquad c_-^4/\delta_+>w,\\
 3c_+^2/4+N_*<.486,\quad 105c_+^2T^4/64+N_*<(.086)^2,\quad
 C-\mu(3-7.5T^2)<(1.48)^2,\\
 7.5T^2<3,\qquad 4T/3+.75T^2<1,\qquad T+T^2<1,\\
 C-3\mu-v-w<.76,\qquad
 -D+7.5\mu T+2v(4/3+.75T)+2w(1+T)<0,\\
 .486+.76+2(.086)(1.48)<1.51 .
\end{gathered}
$$

**S7. Sum.** We have
$$
 C>C-1.51>2DT,\qquad [C+2(1.51)-DT]T<.414 .
$$

**S8. Pairings and conclusion.** We have
$$
\begin{gathered}
 T|I_2|(1+T^2)(1.00304)/2<.6,\qquad 3(.011)/(4a_*)<.002,\\
 .605(.84)+c_+(1-p)\lambda^2(3/2)+.002<1.7,\\
 2(.15669)-1.7T^2>0,\qquad [2(.15669)-1.7T^2]^2>.414(.217).
\end{gathered}
$$
