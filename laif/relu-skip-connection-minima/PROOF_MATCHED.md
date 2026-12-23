# Orthonormal teachers with up to eleven neurons at matched width

## Statements

Let $1\le k\le d$, $m\ge k$, $X\sim N(0,I_d)$, and
$$
 F(W)=\tfrac12\mathbb E\left(\sum_{i=1}^m|w_i^TX|-\sum_{j=1}^k|X_j|\right)^2 .
$$
All $md$ parameters are free. By orthogonal invariance this covers any orthonormal teacher. Count distinct nonzero **unoriented** student lines, merging by summing lengths, and write $n$ for their number. The teacher space is the span of the first $k$ axes.

**Theorem.** If $k\le11$, every local minimum with $n\le k$ is exact. In particular this covers $m=k\le11$. In the teacher space, for $2\le k\le11$, any $k$ independent nonzero stationary rows with positive semidefinite Hessian are signed coordinate vectors in some order.

The finite rational inequalities are checked by [`sim/certify_matched.py`](sim/certify_matched.py). Run `python3 -B certify_matched.py` in `sim`. It uses only the Python standard library.

## Proofs

### Reduction and notation

Use the kernel, zero-row, merging and confinement arguments and the rank theorem in [PROOF_ORTHONORMAL.md](PROOF_ORTHONORMAL.md), through its proof of Theorem 1. In particular at a positive-loss minimum there are no zero rows, the rows span precisely the teacher space, and the merged rows are a local minimum there. Hence $n\ge k$ and $n=k$ gives independence. For $k=1$ the only possible line is the teacher line and optimizing the total length gives one. At zero loss the outputs agree everywhere by continuity. There can be no extra line, since at a generic point of its perpendicular hyperplane the student has a kink and the teacher is linear locally (in dimension one there is only one line).

Work with $PF$, $P=\pi/2$, and the nonzero merged rows $w_i=r_i u_i$ in $\mathbb R^k$, with $\|u_i\|=1$. Write
$$
\begin{gathered}
 \gamma=P-1,\quad s(t)=\sqrt{1-t^2},\quad \alpha(t)=\arcsin t,\quad
 \phi(t)=s(t)+t\alpha(t)-1,\quad T(t)=\alpha(t)-t=t b(t),\\
 b(0)=0,\quad U=(u_i^T)_i,\quad G=UU^T,\quad
 R=\sum r_i,\quad \delta=k-R,\quad a=1+\delta/\gamma,\\
 A_i=\sum_l\phi(u_{il}),\quad D_i=\sum_l u_{il}^2 b(u_{il}),\quad
 Z_i=T(u_i)-D_i u_i,\quad V_i=\|Z_i\|^2,\\
 O_i=\sum_{j\ne i}r_j G_{ij}\alpha(G_{ij}),\quad h_i=P r_i+O_i,\quad
 L_{ii}=-O_i,\quad L_{ij}=r_j\alpha(G_{ij})\quad(i\ne j).
\end{gathered}
$$
Vector functions act entrywise. By the kernel derivatives in the cited proof, stationarity is equivalent to
$$
 \gamma r_i=\delta+A_i-\sum_{j\ne i}r_j\phi(G_{ij}),\qquad Z=LU. \tag{1}
$$
We record the scalar facts used below. For $p\in[0,1]$,
$$
 b(\sqrt p)=\sum_{l\ge1}c_l p^l,\quad
 \phi(\sqrt p)/p=1/2+\sum_{l\ge1}c_l p^l/(2l+2),\quad
 c_l=\binom{2l}l/(4^l(2l+1)).
$$
These follow by integrating the binomial series, with endpoints by continuity. Thus $1/2\le A_i\le\gamma$, $r_i\le a$, $T'\ge3b$ in the interior, and
$$
 .12D_i\le A_i-1/2\le D_i/4,\qquad
 2\phi(t)\le t\alpha(t)\le(P/\gamma)\phi(t),\qquad h_i\le Pa.
$$
For the first lower bound the coefficient ratios $1/(2l+2)$ decrease, so the ratio of the two series for $\phi(\sqrt p)/p-1/2$ and $b(\sqrt p)$ is at least its value $(\gamma-1/2)/\gamma$ at one. This follows by cross multiplication and pairing indices. Likewise the ratios for $t\alpha(t)$ to $\phi(t)$ increase from 2, giving the second upper bound. The last bound follows from (1).
Moreover,
$$
 x\alpha(x)-T(x)\ge\phi(x)/\gamma\quad (0\le x\le1).
$$
Indeed the difference is zero at both ends, its derivative starts at zero and its second derivative $[1/(1+x)-(1/\gamma-1)]/s(x)$ changes sign once from positive to negative. Hence with $M_i=\sum_j r_j|T(G_{ij})|$,
$$
 h_i-D_i-M_i\ge (\delta+A_i)/\gamma-D_i. \tag{2}
$$

### Uniform scalar estimates

For a unit row let $p=x^2$ be its largest squared coordinate, $B=b(x)$, $x\ge0$, and put
$$
 V_0(p)=B^2\begin{cases}1/4&p\le1/2,\\ p(1-p)&p\ge1/2.\end{cases}
$$
Omit row indices. With probabilities equal to the squared entries, $D$ and $V$ are the mean and variance of $b$. Thus $V\le D(B-D)\le V_0$ since $D\ge pB$. We use
$$
 V_0<.0975^2,\quad A\ge.5+3.6V_0,\quad
 \gamma-A\ge.8V_0+90V_0^2,\quad A/\gamma-B\ge1-\gamma+23V_0. \tag{3}
$$
The last inequality gives (2) with right side $a-\gamma+23V_i$. The following three further scalar checks will be used. For $0\le t<1$,
$$
 \min(.026,1-t)\left((1+t)^2/s(t)-1\right)-2T(t)<.011. \tag{4}
$$
With $A_0=\phi(x)+(1-p)/2$ and $s=s(x)$, for $0<p\le.956^2$,
$$
\begin{aligned}
 &\max(.875,(A_0-.0102)/.571)\,[s(1-s)-(1-3p)_+ B]\\
 &\qquad>\frac{[1.06+(.79B+.155)/.4725]V_0
 +(1-5p/3)_+ B(1.481-.875p)}{1-p}. \tag{5}
\end{aligned}
$$
Finally
$$
 4.083\sqrt{V_0}-pB+V_0/.4725+E(p)<.25,\qquad
 E(p)=\begin{cases}.04&p\le.5,\\.025&.5<p\le.6,\\.014&p>.6.\end{cases} \tag{6}
$$

Here are details certifying these scalar inequalities. Positive coefficients give
$$
 A_0\le A\le\min(.5+.071p,\phi(x)+\phi(s)).
$$
For the second upper bound combine the remaining squared entries using superadditivity of positive integer powers. For $p\le.1$, $B\le.177p$ by the series at $.1$, $A_0\ge.5+p^2/24$. Substitution proves (3),(6). In (5), divide by $p$ and use $s/(1+s)>.486$. The left side is at least $.875(.486-.177)$ and the right at most $1.481\cdot.177+1.7\cdot.177^2\cdot.1/(4\cdot.9)$.
For $s\le.02$, $V_0\le.327s^2$, $A_0\ge\gamma-P(1-x)\ge\gamma-.79s^2$,
$$
 \gamma-A\ge (P-.021)(1-x)-.501s^2\ge .273s^2,\qquad
 \gamma-B=(\alpha(s)-P(1-x))/x\ge .98s .
$$
Here $1-x=s^2/(1+x)$, $\alpha(s)\le.021$ and $\phi(s)\le.501s^2$ by the series. These imply (3),(6).

For the rest the function `scalar` checks rational bounds on closed cells. The bounds $1.57079632679<P<1.57079632680$ follow, for example, by 20 alternating terms each in $8\arctan(1/5)-2\arctan(1/239)$ with next-term errors (the tangent addition formula gives the identity). Square roots are bracketed by integer square root after scaling by $10^{28}$ and taking the floor, then adding one to the result for the upper bracket, both divided by $10^{14}$. On $p\le1/2$ evaluate $1+b(\sqrt p)$ through degree 50 by Horner, rounding coefficients and products down in units $10^{-14}$. The error is below six units since the rounding errors sum to at most four units and the tail is at most $.571\cdot2^{-51}$. Above $1/2$ use $\alpha(\sqrt p)=P-\alpha(\sqrt{1-p})$. The same rules suffice for fixed interior scalar evaluations throughout.

Use $p=.1,.1001,\ldots,.96$, then $p=1-s^2$ for $s=.1999,.1998,\ldots,.0200$. On a cell $[p,q]$ use monotonicity of $A_0,B,\phi$ and the upper bound $B(q)^2$ times the variance factor at $p$ (here $B(q)=b(\sqrt q)$). For $A$ use the upper bound $.5+.071q$, tightened when $p\ge.5$ by $\phi(\sqrt q)+\phi(\sqrt{1-p})$. In (5) take the smaller endpoint value for $s(1-s)$ by concavity, and bound the other factors separately as in the code. For (4) use cells of width $.0001$, bounding both increasing functions $(1+t)^2/s(t)$ and $T(t)$ at the appropriate endpoints. The first cell follows by dropping $-2T$ and evaluating the bracket at $.0001$, and in the last use $(1-t)(1+t)^2/s(t)\le4\sqrt{1-t}$. This proves (3)–(6) by the finite checks.

### The least singular direction

Assume $n=k$, $2\le k\le11$, and independence. Summation of (1) gives
$$
 (k+\gamma)\delta=\sum_i(\gamma-A_i)+\sum_{i\ne j}r_j\phi(G_{ij})\ge0. \tag{7}
$$
Write $\lambda=\lambda_{\min}(G)$, $v$ a unit eigenvector, $w_i'=v_i^2$ (write $w_i'$ only for this scalar), $d_i=\sum_{j\ne i}G_{ij}^2$. If $r_i\ge r\ge0$ for every $i$, then
$$
\begin{aligned}
 V_i&\ge\lambda\|L_{i,:}\|^2
 \ge\lambda(O_i^2+r O_i)\ge\lambda r^2 d_i(1+d_i),\\
 (1-\lambda)^2 w_i'&\le d_i(1-w_i'),\qquad
 k^{-1}\sum d_i\ge (1-\lambda)^2/(k-1). \tag{8}
\end{aligned}
$$
Indeed $|\alpha(c)|\ge|c|$ and $O_i\ge r d_i$. The eigenvector equation gives the first inequality on the second line by Cauchy–Schwarz. The last follows by summing squared eigenvalues of $G-I$, with the other $k-1$ eigenvalues summing to $1-\lambda$.

We prove the following dichotomy by scalar estimates on $\lambda$.
* If $\lambda\le.54$ then $\lambda\le.13$, and the move $v_i z$ with $z=U^Tv/\sqrt\lambda$ has strictly negative curvature.
* For $\lambda>.54$ we will use a rotation.

First derive the curvature bound to be checked. For any common unit direction $z$ let $H_{ij}=z^T(\nabla^2 PF)_{ij}z$, $t_i=u_i^Tz$. By formula (3) in PROOF_ORTHONORMAL.md, for $i\ne j$, $c=G_{ij}$,
$$
\begin{aligned}
 H_{ij}&=\alpha(c)+E_{ij},\qquad E_{ij}=[2t_it_j-c(t_i^2+t_j^2)]/s(c),\\
 r_i H_{ii}&\le Pr_i-(h_i-D_i)(1-t_i^2)+\sum_{j\ne i}r_j J_{ij},
 \qquad J_{ij}=(t_j-ct_i)^2/s(c).
\end{aligned} \tag{9}
$$
The inequality drops teacher sine denominators, using the zero continuous extension at parallelism.

For the specified move $t_i=\sqrt\lambda v_i$. Suppose $t_i^2+t_j^2\le.026$ for each pair. The two-row principal submatrix gives $\lambda\le1-|c|$. Then
$$
 J_{ij}+(|T(c)+E_{ij}|-2|t_it_j|)_+-|T(c)|\le t_j^2+.011. \tag{10}
$$
Orient the pair with $c\ge0$, flipping $t_j$ if necessary. For $J+E$ the coefficients of $t_i^2,t_j^2,2t_it_j$ are $(c^2-c,1-c,1-c)/s(c)$, which suffice. For $J-E-2T(c)$ subtract $t_j^2+2|t_it_j|$. The diagonal coefficients remaining are $(c^2+c)/s(c)$ and $(1+c)/s(c)-1$, the former larger since $s(c)\ge1-c^2$. The mixed term is bounded by the latter coefficient times $t_i^2+t_j^2$. Apply (4). For the zero choice inside the positive part, $J-t_j^2$ is at most $(t_i^2+t_j^2)(c^2+c)/s(c)$ by the same diagonal comparison. The additional check in the same loop as (4) is
$\min(.026,1-c)(c^2+c)/s(c)-T(c)<.011$.
Use the same endpoints, with $2\sqrt{1-c}$ bounding the product in the last cell and direct substitution of $.0001$ in the increasing factor for the first.

Set $S_v=\sum w_i'/r_i$, $\beta=\sum (w_i')^2/(r_i S_v)$. For any $0\le\rho\le1$ with $r_i\ge\rho a$,
$$
 \frac{v^THv}{a S_v}
 \le \frac{\gamma}{a}-1+4\lambda+.011\frac{k-\rho}{a}
 +\lambda\beta [1.571-3\rho-23\rho^2(1-\lambda)^2]. \tag{11}
$$
Indeed subtract $G$, retaining $v^TGv=\lambda$, and first bound $|T+E|$ by $2|t_it_j|+(|T+E|-2|t_it_j|)_+$. The first term in the mixed quadratic form costs $2\lambda(1-\sum(w_i')^2)$ exactly after taking absolute values. Charge only the nonnegative remainder by $2|v_i v_j|\le w_i' r_j/r_i+w_j' r_i/r_j$, then use (10). The self term $\gamma r_i$ is included in $M_i$. Use (2),(3). The $t_j^2$ terms cost at most $\lambda(a S_v-\sum (w_i')^2)$. The constant costs $.011(R S_v-1)$. The diagonal correction costs at most $Pa\lambda\beta S_v$ and (8) gives $V_i\ge\lambda(\rho a)^2(1-\lambda)^2 w_i'$. Use $S_v\ge1/a$, $1/S_v\ge\rho a$, $a\ge1$, and $\sum(w_i')^2\ge\rho a S_v\beta$.

Here is the finite check in the function named spectrum. Cover $[0,.54]$ by closed cells $[l,h]$ of width $.0005$, and put $K=11$, $g=.571$, $v_*=.0975^2$, $e=(1-h)^2/(K-1)$. Start lower bounds $r=0$ on all lengths and $d=0$ on $\delta$. For $l\ge.025$ repeat the following 16 times.

1. By (8), $O_i\le o=(\sqrt{r^2+4v_*/l}-r)/2$. Minimize $3.6l w(w+r)-w/2$ over $[0,o]$ by clipping $1/(14.4l)-r/2$ to this interval. If the minimum is $m_0$, increase $r$ to the larger of its old value and $(d+.5+m_0)/g$ rounded down. Indeed $\gamma r_i\ge\delta+.5+3.6V_i-O_i/2$ by (1),(3). A negative candidate cannot improve zero.
2. Put $v_0=l r^2 e(1+e)$. Update $d$ to
$$
 \frac K{K+g}(r e/2+.8v_0+90v_0^2)
$$
rounded down. Indeed (8) and convexity give an average $V_i$ at least $v_0$, and (7),(3) give this bound with $K$ replaced throughout by $k$. Each power $(k-1)^{-j}k/(k+g)$ for $j\ge1$ decreases with $k$, justifying $K$.

Since $r$ never decreases and the second update increases with $r$, $d$ never decreases. Put $a_0=1+d/g$ and use $\rho=r/a_0$ in (11). This needs $r_i/a\ge r/a_0$, which is trivial for $r=0$. For $r>0$ consider the step that set the current $r$, let $d_*\le d$ be the bound on $\delta$ before that step, and put $C=.5+m_0$. Then $C>0$ since $o<.617$ for $l\ge.025$ gives $m_0\ge-o/2>-.31$, and
$$
 \gamma r_i\ge\delta+C,\qquad gr\le d_*+C.
$$
As $\gamma<g$, it follows that
$$
 r_i\ge\delta/\gamma+C/g\ge r+\delta/\gamma-d_*/g\ge r+a-a_0 .
$$
Moreover $r\le(d+.5)/g\le a_0$ since $m_0\le0$, and $a\ge a_0$. Hence $r_i/a\ge1-(a_0-r)/a\ge r/a_0$. Rounding lower bounds uses six decimal places, and upper square roots use the successor of the scaled integer square root at six places.

Discard cells with $v_0>v_*$ by (3). Every remaining cell has $h\le.13$. For $h>.026$ the check verifies
$$
 2hD/(D+(1-h)^2)\le.026,\qquad D=(\sqrt{1+4v_*/(lr^2)}-1)/2.
$$
This suffices by (8), since $d_i\le D$. For $h\le.026$ use $\sum t_i^2=\lambda$. Finally $\rho/K\le\beta\le1$ by Cauchy–Schwarz and the length bounds. Thus with $C=1.571-3\rho-23\rho^2(1-h)^2$ an upper bound in (11) is
$$
 g/a_0-1+4h+.011(K-\rho)/a_0+
 \begin{cases}Ch&C\ge0,\\Cl\rho/K&C<0.\end{cases}
$$
This is strictly negative in every remaining cell, proving the dichotomy.

### A rotation at a stationary point

Suppose now $\lambda>.54$. The following bounds hold.
$$
 r_i\ge.875a,\quad a\le1/.875,\quad
 \|L_{i,:}\|<.133,\quad \sqrt{d_i}<.152,\quad
 O_i\le V_i/.4725<.0202. \tag{12}
$$
Indeed by (8) $\|L_{i,:}\|<.133$, hence $O_i<.133$ and (1) gives $r_i>.75a$. Then $V_i\ge.54\cdot.75 O_i$ so $3.6V_i\ge O_i/2$ and $\gamma r_i\ge\delta+.5$. This proves the first bound, the second follows from $R\le k$, and the others follow from (8). For off-diagonal $c=G_{ij}$, $|T(c)|\le.004|c|$ by the series. Absolute row sums of $G-I$ are below $\sqrt{10}\cdot.152<.481$, or $.456$ on deletion of a row and column. The corresponding bounds on Gram operator norms are $1.481,1.456$.

If a row is an axis, $Z_i=0$ forces $L_{i,:}=0$ by independence. Every other row vanishes on its coordinate. If any non-axis rows exist, take their largest absolute coordinate $x$, by signs and permutations positive in position $(1,1)$. Set
$$
 u=u_1,\ e=e_1,\ p=x^2,\ s=\sqrt{1-p},\ B=b(x),\quad
 f=(e-xu)/s,\quad c_j=u_j^Tu,\quad y_j=u_j^Te,\quad
 Q=\sum_{j>1}r_j c_j^2,\quad Y=\sum_{j>1}r_j y_j^2 .
$$
Thus $Q\le O_1\le V_1/.4725$, $Y\le a(1.481-.875p)$ by the column norm. Axis rows other than row 1 have $c_j=y_j=0$.

Rotate all rows with unit speed in the $u,f$ plane, taking $u$ toward $f$. Student interactions stay constant. The second derivative of attraction $\sum r_j\sum_l\phi(u_{jl})$ must be nonpositive at a stationary point with positive semidefinite loss Hessian. Subtract the constant quadratic part, so its expression is
$$
 \sum_{jl}r_j[T'(u_{jl})\dot u_{jl}^2+T(u_{jl})\ddot u_{jl}].
$$
The axes are fixed. Row 1 contributes at least
$r_1[s(1-s)+3p(D_1-pB)/s^2-D_1]$.
For another row write $c=c_j,y=y_j$. Its first-coordinate velocity is $(c-xy)/s$ and acceleration vector is $-[(c-xy)u+(y-xc)e]/s^2$. The term containing $xy\,T(u_j)\cdot u$ must be kept. Stationarity under common infinitesimal rotations makes $\sum_j r_j u_j T(u_j)^T$ symmetric, so
$$
 \sum_{j>1} r_j y_j T(u_j)\cdot u
 =r_1 x(B-D_1)+\sum_{j>1}r_j c_j T(y_j).
$$
Keep only the first-coordinate velocity term in those other rows, using $T'\ge3b$. After this summation the polynomial multiplying $b(y)$ is
$$
 3(c-xy)^2-y^2+2xcy=3(c-2xy/3)^2+(5p/3-1)y^2.
$$
The gain $r_1p(B-D_1)/s^2$ changes the row 1 bound to
$r_1[s(1-s)+(3p-1)(D_1-pB)/s^2]$. Thus the total attraction curvature is at least
$$
 r_1[s(1-s)-(1-3p)_+ B]-
 \frac{(1-5p/3)_+ B Y+\sum_{j>1}r_j c_j T(u_j)\cdot u}{s^2}. \tag{13}
$$

To control the sum put $W_c=\sum_{j>1}r_j c_j u_j$. Replacing $c_j$ there by $\alpha(c_j)$ gives $Z_1+O_1 u$ by (1). The difference has norm at most $.004\sqrt{1.456a Q}$ by the Gram bound. Since $O_1^2\le .0202 V_1/.4725$,
$$
 \|W_c\|^2\le1.06 V_1
$$
by the triangle inequality and $Z_1\perp u$. Expand $T(u_j)=D_j u_j+\sum_h L_{jh}u_h$. For $j,h>1$ replacing off-diagonal $\alpha(G_{jh})$ by $G_{jh}$ costs at most $.004\cdot.456a Q$ by $2|c_j c_h|\le c_j^2+c_h^2$ and symmetry. Completing the diagonal gives $\|W_c\|^2$, leaving the coefficient $D_j-O_j-r_j$ on $r_j c_j^2$. The column $h=1$ costs at most $1.004r_1 Q$. But
$$
 r_j\ge a-.143+.21D_j
$$
by $A_j\ge.5+.12D_j$ and (12),(1). For $c_j\ne0$, $D_j\le B$. Consequently
$$
 \sum_{j>1}r_j c_j T(u_j)\cdot u\le1.06V_1+(.79B+.155)Q.
$$
Since $r_1/a\ge\max(.875,(A_0-.0102)/.571)$ by (1),(12) and $A_0\le\gamma$, (5) now makes (13) positive for every $x\le.956$. This contradicts the Hessian assumption.

### The column containing a large entry

Suppose $.956<x<1$. Then $r_1\ge a-.05\ge.95a$ by (1),(12) and $A_0$ at $.956$ (it increases with $x$). For $j>1$, $|c_j|\le.133/r_1$ by column 1 of $L$, so $|y_j|\le s+x|c_j|<.44$. Put
$$
 t=x\sum_{j>1}r_j\alpha(c_j)y_j=x Z_{11}+p O_1,\qquad
 W_y=\sum_{j>1}r_j y_j u_j .
$$
By monotonicity,
$$
 x Z_{11}=p(B-D_1)\ge p s^2[B-b(s)]>.289s^2.
$$
On the other hand $x Z_{11}=x\sum_{j>1}r_j\alpha(c_j)(y_j-xc_j)$ is at most $1.004x\sqrt{Q\cdot1.456a s^2}$ by the Gram bound on the remaining rows. Thus
$$
 t/s^2\ge .289+.056/a>.337. \tag{14}
$$

Multiplying coordinate 1 of (1)'s tangential equation for $j>1$ by $r_j y_j$ and summing gives
$$
 r_1 t=\sum_{j>1}r_j y_j^2[b(y_j)-D_j+O_j]
 -\sum_{j\ne h;\ j,h>1} r_j r_h\alpha(G_{jh})y_jy_h. \tag{15}
$$
We need two upper bounds on this expression.

First, the off-diagonal part costs at most $\sum_{j>1} r_j y_j^2\,4.083\sqrt{V_j}$ by symmetry, at most nine remaining indices and $\|L_{j,:}\|\le\sqrt{V_j/.54}$. For any coordinate $|y|\le.44$ in a row of largest square $p'$ we have
$$
 b(y)-D+V/.4725+4.083\sqrt V<.25. \tag{16}
$$
Indeed use (6) at $p'$ with $B'=b(\sqrt{p'})$. For $p'\le.5$ simply use $b(y)<.04$. Otherwise $y$ is separate from the largest entry. Put $z=y^2$, $b_y=b(y)\le.2z$ by the series. In addition to $D\ge p'B'+zb_y$ we have
$$
 V\le V_0(p')-zb_y(2p'B'-b_y).
$$
To see this expand the second moment minus $D^2$, bounding the squared $b$ values on all remaining entries by $B'$ times their $b$ values and using $2p'\ge1$. By concavity of the square root and $\sqrt{V_0}<.0975$, the net extra over $4.083\sqrt{V_0}-p'B'+V_0/.4725$ is at most
$$
 b_y[1-z(1+4.083(2p'B'-.04)/.195)] .
$$
For $p'>.5$ use $B'>.11$, and for $p'>.6$ use $B'>.143$. With $b_y\le.2z$ when the bracket is positive, maximizing the quadratic gives bounds $.025,.014$ respectively. This proves (16). Equations (12),(15) give $r_1t\le.25Y$.

Second, replace $\alpha(G_{jh})$ by $G_{jh}$ in (15) at cost at most $.004\cdot.456a Y$ and complete the diagonal. Then
$$
 r_1 t\le dY-\|W_y\|^2,\qquad d=a-.07\le r_1. \tag{17}
$$
Indeed $r_j+O_j\le(\delta+A_j)/\gamma+(1-1/P)O_j$ from (1) and the upper ratio for $t\alpha(t)/\phi(t)$. Use $A_j\le.5+D_j/4$, $b(y_j)<.04$ and (12) to obtain the coefficient $d$.

Now $x\sum_{j>1}r_j c_j y_j\le t+.004\sqrt{p QY}\le1.002t+.002Y$ because $pQ\le t$. Projecting $W_y$ on $e-xu$ gives
$$
 .998Y\le1.002t+s\sqrt{dY-r_1t}
 \le1.002t+(ds^2+Y-t)/2 .
$$
Hence $.996Y\le1.004t+ds^2$. By (14),
$$
 \frac{r_1t}{Y}\ge\frac{.996\cdot.95}{1.004/a+(1-.07/a)/.337}
 \ge\frac{.996\cdot.95}{1.004+.93/.337}>.25,
$$
contradicting the first bound. This excludes every non-axis row. Independence now makes the axes distinct and (1) gives $r_i=a$ for all $i$, forcing $\delta=0$. This proves the theorem.
