# Three arbitrary weights

For three orthonormal teachers with weights in a fixed compact subinterval of $(0,\infty)$, we prove the population convergence, finite-time empirical accuracy and continuum learning-time conclusions of Theorem 1 for $|x|$ and ReLU under the initialization and width assumptions there. In a longer list satisfying the partition and gap requirements of Theorem 1, a piece of three lines with sufficiently small trailing weight may occur at any position and have arbitrary internal date gaps. The main estimate is a strict inequality for each coordinate of a reflected measure satisfying the support and mass conditions of Proposition 3.

We write CG, CP, CW and CT for `PROOF_CLOSE_GROUPS.md`, `PROOF_CLOSE_PAIR.md`, `PROOF_CLOSE_WEIGHTS.md` and `PROOF_CLOSE_TRIPLES.md`, respectively. All decimal constants in inequalities are rational.

## 1. Finite networks

Let $e_1,\ldots,e_k$ be orthonormal in $\mathbb R^D$ and let $X$ be standard Gaussian there. With $v_+=\max(v,0)$ use
$$
\begin{array}{c|c|c}
 & f_\Theta(X)& f_*(X)\\ \hline
 |x|&\sum_l |z_l|\,|z_l^TX|&\sum_i a_i|e_i^TX|\\
 \mathrm{ReLU}&\mathbf b^TX+\sum_l |z_l|(z_l^TX)_+
 &\mathbf b_*^TX+\sum_i a_i(e_i^TX)_+
\end{array}\tag{1}
$$
where $\mathbf b_*$ is arbitrary. Train all parameters in the Euclidean metric, summing squared lengths over the rows. Draw independent $Y_l\sim N(0,S_0 I_D/(mD))$, $1\le l\le m$. Start with the $m$ rows $Y_l$ for absolute values and the $2m$ rows $\pm Y_l/\sqrt2$ and $\mathbf b_0=\mathbf b_*+\tfrac12\sum_i a_i e_i$ for ReLU. There are no subsequent constraints. In the uniform continuum integrate over uniform spherical probability with the corresponding $L^2$ metric and initial row $\sqrt{S_0}\,\omega$ for label $\omega$.

For independent copies $X_j$ of $X$, independent also of the initialization, put
$$
 \mathcal L=\tfrac12\mathbb E(f_\Theta-f_*)^2,\qquad
 \mathcal L_N=\tfrac1{2N}\sum_{j=1}^N(f_\Theta(X_j)-f_*(X_j))^2 .
 \tag{2}
$$
Use negative gradient flow in physical time $s_{\rm phys}$. For empirical flow allow any absolutely continuous solution with negative formal gradient almost everywhere, taking slopes independently at each kink for each row and observation in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. The differential at a zero row is zero. Also allow the smaller inclusion using the closed convex hull of limits of ordinary gradients at nearby differentiability points. Full batch descent subtracts the step size times any formal gradient at each step.

Let $\mu=\sqrt{2/\pi}$ and let $\ell=1,1/2$ respectively. For $\kappa\ge1$ use natural logarithms and set
$$
 \alpha=\pi/2,\qquad \beta=\alpha-1,\qquad
 t=\ell^2\mu^2s_{\rm phys},\qquad t_i=\frac{\log D}{2a_i},\qquad
 t_0=(\kappa+1)\log D .
 \tag{3}
$$
In the continuum let $M$ integrate $|z|^2\delta_u$ for $u=z/|z|$, omitting zero rows. Write $u_i=e_i^Tu$, denote the projection to the teacher coordinates by $M_{\rm proj}$ and let $\pi_i$ give equal shares of unit mass to the two poles of line $i$.

**Theorem 1.** For orthonormal teachers and the activations $|x|$ and ReLU in (1), the three conclusions below hold for $k=3$ under (4) alone, with the powers depending only on $\kappa$ and, for the empirical powers, the requested accuracy exponent.

For general fixed $k$, fix the constants $K(n,h)\ge1$ of CG (11) for $3\le n\le6$ and integers $h\ge0$, increasing them if necessary to be nondecreasing in $h$. For each fixed integer $k\ge1$ there is $b_*=b_*(k)>0$ such that for every $\kappa\ge1$ there are $0<\eta\le\rho<G<\infty$ and $0<P<\infty$ depending only on $k,\kappa$ with the following property. Fix $c_1,c_2>0$. Allow deterministic data varying with $D$ such that
$$
 1/\kappa\le a_i\le\kappa,\qquad c_1/D\le S_0\le c_2D .
 \tag{4}
$$
Order the lines by increasing date $t_i$. Require a partition of the whole list into consecutive nonempty pieces with adjacent gaps between pieces at least $G$. Each piece must satisfy at least one of the following conditions.

1. It has at most two members.
2. Its last date minus its first is at most $\rho$.
3. It has $n\in\{3,4,5,6\}$ members. With $a_+,a_-$ its largest and smallest weights, $r$ the number of lines before the piece and $h$ the number after it, require
$$
 s_D=a_+(t_{\rm last}-t_{\rm first})
     =\frac{(a_+-a_-)\log D}{2a_-},\qquad
 r\ge K(n,h)(1+s_D)^2 .
 \tag{5}
$$

4. It has $n\ge3$ members, some $n-1$ of its dates have diameter at most $\eta$, and the total weight of all lines after the piece is at most $b_*a_-$, where $a_-$ is the smallest weight in the piece.
5. It has three members and the total weight after it is at most $b_*a_-$, where $a_-$ is the smallest weight in the piece.

Counts and trailing sums refer to the whole ordered list. Condition 5 places no restriction on the earlier lines or on the dates within the piece. Condition 4 leaves the exceptional date unrestricted. For $k=3$ the single piece of size three always satisfies condition 5.

Then as $D\to\infty$ the following assertions hold.

1. **Population flow.** For every $m\ge\lceil D^P\rceil$ the loss at normalized time $t_0$ is $o(1)$ in probability. With probability $1-o(1)$ the parameters converge to an exact fit. In the uniform continuum the loss at $t_0$ is $o(1)$ and for each sufficiently large $D$ it tends to zero as time tends to infinity.
2. **Finite samples and full batch descent.** Take $m=\lceil D^P\rceil$. For fixed $A>0$ there are $T,C_{\rm s}>0$ depending only on $k,\kappa,A$ such that with joint probability $1-o(1)$, simultaneously for both models and every prefix $N\ge\lceil D^{C_{\rm s}}\rceil$, all empirical flows have **population loss** at most $D^{-A}$ at physical time $D^T$. Both inclusions admit global solutions. Every full batch descent with step $D^{-C_{\rm s}}$ has this accuracy at index $\lfloor D^{C_{\rm s}+T}\rfloor$.
3. **Learning times.** In the uniform continuum, for fixed $1/2<q<1$ and $0<\theta<1$, the first normalized time with $M\{u_i^2\ge q\}\ge\theta a_i$ is $t_i+O(1)$. The same estimate holds for first simultaneous attainment within an exact tie. For a cut after a distinct date let $I$ contain all lines through it. At times with diverging delay after that date and diverging time remaining to the next distinct date, requiring only the delay for the final cut,
$$
 M_{\rm proj}=\sum_{i\in I}a_i\pi_i+\sum_{j\notin I}a_j\delta_0+o(1),
 \qquad \frac{\mathcal L}{\ell^2\mu^2}=\frac\beta2\sum_{j\notin I}a_j^2+o(1).
 \tag{6}
$$
The measure error is weak.

The asymptotics are uniform over the indicated deterministic data and population widths. Events may depend on the data. Dimension thresholds may depend on $c_1,c_2$ and time offsets also on $q,\theta$. The empirical assertions concern the specified finite times.

## 2. Incoming blocks

We use CT (7) to (11) in units with common new weight one. For common weight $a>0$, divide weights, masses and potentials by $a$, energy by $a^2$ and multiply translated time by $a$. The incoming factors are unchanged.

Let $d\ge0$ denote the number of old lines with weights $a_l\ge1$. There are $n$ new lines and a reserve $b\ge0$. All lines are mutually orthogonal. Write $\pi_l^{\rm o}$ for the old pole pairs and identify the new closed unit ball with the hemisphere $u=(x,y)$, $y=\sqrt{1-|x|^2}$. The origin denotes zero projection. With $\nu$ a positive measure on this ball invariant under each coordinate reflection, put
$$
\begin{aligned}
 N&=n+b,\qquad M_*=\sum_l a_l\pi_l^{\rm o}+\sum_i\pi_i+b\delta_0,
 &M&=\sum_l m_l\pi_l^{\rm o}+\nu,\\
 R&=\nu(1),\qquad \delta_l=m_l-a_l,
 &c&=R-N+\sum_l\delta_l .
\end{aligned}\tag{7}
$$
Use projected dot products in the orthogonal sum, even for self interaction. Set
$$
\begin{aligned}
 J(z)&=\sqrt{1-z^2}+z\arcsin z-1,\qquad U(z)=\arcsin(z)/z,\quad U(0)=1,\\
 E&=\tfrac12\iint(1+J(X\cdot V))\,d(M-M_*)(X)\,d(M-M_*)(V),\\
 Q(x)&=\int J(x\cdot v)d\nu(v),\qquad f(x)=\sum_iJ(x_i)-Q(x),\\
 h(x)&=c-f(x),\qquad h_l^{\rm o}=c+\beta\delta_l,\\
 B_i&=\int v_i^2d\nu,\qquad F_i=1-B_i,\qquad
 D_i=f(e_i),\qquad H_i=\alpha-\int v_i\arcsin v_i\,d\nu .
\end{aligned}\tag{8}
$$
Here $h$ and $h_l^{\rm o}$ are the potential on the new ball and the old poles. Use the spherical gradient $\nabla_s$ on the lift, extending evenly across $y=0$. Derivatives in $x$ use the continuous first derivatives up to the boundary.

Take independent standard normal labels $g_i$ with joint law $\mathbb P$. An incoming block is an entire solution with bounded total mass, positive differentiable $m_l$ and measurable labelled paths $u(t,g),w(t,g)$ with $\nu_t=x(t,\cdot)_\#(w(t,\cdot)d\mathbb P)$. On a common set of full probability the paths are differentiable with $y,w>0$ at every finite time. With $p=x/y$ the equations are
$$
 \dot u=\nabla_s f,\qquad \dot x=(I-xx^T)\nabla f,\qquad
 \dot y=-y\,x\cdot\nabla f,\qquad
 (\log w)'=4(f(x)-c),\qquad (\log m_l)'=-4h_l^{\rm o}.
 \tag{9}
$$
Dots and primes refer to normalized time. For $\tau_i\ge0$ with $\min_i\tau_i=0$ put $\lambda_i=e^{-\tau_i}$. Require for some $\gamma>0$ at $-\infty$ and on the same set of labels
$$
\begin{gathered}
 m_l\to a_l,\qquad \nu\rightharpoonup N\delta_0,\qquad
 |c|+\max_i B_i=O(e^{\gamma t}),\qquad e^{-t}p_i(t,g)\to\lambda_i g_i,\\
 w(t,g)=N\exp\left(4\int_{-\infty}^t[f(v,x(v,g))-c(v)]\,dv\right).
\end{gathered}\tag{10}
$$
The weight identity holds at every time. Weak convergence uses continuous tests.

Call a block successful if, as $t\to+\infty$,
$$
\begin{gathered}
 E(t)\to0,\qquad m_l(t)\to a_l,\qquad
 \nu(t)\rightharpoonup\sum_i\pi_i+b\delta_0,\qquad M(t)\rightharpoonup M_*,\\
 \|h(t)\|_{C^2}+\|f(t)\|_{C^2}\to0,\qquad
 h_l^{\rm o}(t)\to0,\qquad c(t)-D_i(t)\to0,\qquad D_i(t)\to0 .
\end{gathered}\tag{11}
$$
The norms use the spherical lift.

**Theorem 2.** There is an absolute $b_0>0$ such that for $n=3$ every incoming block with arbitrary finite offsets, any $d\ge0$, arbitrary old weights $a_l\ge1$ and $0\le b\le b_0$ satisfies (11).

Theorem 2 gives no general result for larger groups with several different offsets or for large reserve.

**Proposition 3.** Let $n=3$ and let $\nu$ be a finite positive measure on the closed unit ball invariant under the coordinate reflections. Use (8) and suppose that $B_i>0$ for every $i$, $R=3+Lc$ for some $L\ge1$, $c>0$, and $f=c$, $\nabla_s f=0$ on the support. Then for each $i$,
$$
\begin{gathered}
 A=\int(1-|v|^2)d\nu(v),\qquad m_i=\beta(H_i/\alpha-F_i),\qquad
 \theta=(4\beta-1)/2,\\
 c<\theta(m_i+\beta A/2).
\end{gathered}\tag{12}
$$
The indices on $m_i$ here and below refer to new coordinates, distinct from the old indices on $m_l$ in (7).

## 3. Selection of a support point

**Proof of Proposition 3.** For $0\le z\le1$ put
$$
 J_z=J(\sqrt z),\quad U_z=U(\sqrt z),\quad
 l(z)=\beta z-J_z,\quad m(z)=\beta z(1-U_z/\alpha). \tag{13}
$$
Thus $J_z'=U_z/2$ in the squared variable. Write $l_i=\int l(v_i^2)
d\nu=D_i-\beta F_i$, $m_i=\int m(v_i^2)d\nu$ and
$V_i=\int v_i^2(1-v_i^2)d\nu$. We use
$$
\begin{gathered}
 0\le l(z)\le\min(.071z,.215z(1-z),.342m(z)),\qquad
 m(z)\ge .207z\sqrt{1-z},\\
 \sum F_i=A-Lc,\qquad \beta F_i\ge c-m_i .
\end{gathered}\tag{14}
$$
Indeed, in CG (14) the $l$ series uses $\eta_n(z-z^n)$ for $n\ge2$,
and $m$ uses the same terms times $2n\beta/\alpha$. Dropping
$1-z^{n-1}$ decreases the weighted mean of $n$ by monotonicity,
giving $l/m\le(\beta-1/2)/[\beta(1-1/\alpha)]<.342$ when defined.
The other upper bounds use $1-z^{n-1}\le1$ and
$\le(n-1)(1-z)$, with $\sum(n-1)\eta_n=\alpha/2-\beta$.
Here $\sum\eta_n=\beta$ and $\sum 2n\eta_n=\alpha$ by CP (12).
The ratios of coefficients of $U_z-1$ to those of $1-\sqrt{1-z}$
are $(2n-1)/(2n+1)$ for $n\ge1$, increasing. Normalizing at one
and pairing differences gives $U_z-1\le\beta(1-\sqrt{1-z})$.
Hence $m(z)\ge(\beta^2/\alpha)z\sqrt{1-z}$ with $\beta^2/\alpha>.207$. The trace identity follows from $\sum B_i=R-A$.
The last inequality in (14) is $\beta F_i+m_i=\beta H_i/\alpha\ge c$ by CG Lemma 4, whose proof for present
coordinates, CG (21) to (27), uses only these support conditions.

Let $\Delta=\nu-\sum\pi_i$. Since $\int J(x\cdot v)d\Delta(v)=-f(x)$, its integral against $\Delta$ is $\sum D_i-Rc$. Hence
$$
\begin{gathered}
 2e:=Lc^2+\iint J(x\cdot v)d\Delta(x)d\Delta(v)\\
 =\sum D_i-3c=\beta A+\sum l_i-(3+\beta L)c .
\end{gathered}\tag{15}
$$
Here $2e>0$ for $c>0$ and $2e\ge\sum F_i^2/2$ by the tensor
expansion CG (14). At a limit covered by CT (13) with $b=0$ we have $L=1+d/\beta$ and old mass errors $-c/\beta$, so $c^2+\beta\sum_l\delta_l^2=Lc^2$ even when $d=0$.
Also $Rc\le\beta\sum B_i-\sum B_i^2/2$ by integrating
$f=c$ and using $J_z\le\beta z$ for teachers and $J_z\ge z/2$ for sources. The second moment matrix is diagonal by reflections. Cauchy's inequality gives $\sum B_i\le6\beta$.

Fix $i$ and assume (12) fails. The other indices are $j,k$. The subtracted term $(3+\beta L)c$ is at least $(3+\beta)\theta(m_i+\beta A/2)$ since $A,m_i\ge0$. Use $l_i\le.342m_i$. Since
$(3+\beta)\theta-.342>1.94$ and
$\beta((3+\beta)\theta/2-1)>.082$, we have
$$
\begin{gathered}
 2e\le \int [l(t)+l(h)-1.94m(u)-.082(1-t-h-u)]\,d\nu(x),\\
 t=x_j^2,\quad h=x_k^2,\quad u=x_i^2.
\end{gathered}\tag{16}
$$
Call a support point with strictly positive bracket a selected point.
There is one by strict positivity of $2e$. Order $t\ge h$ locally and use reflections to take
nonnegative coordinates. At $t=0,1$ both $l$ terms vanish. Thus $0<t<1$ and we put $s=1-t$, $y=u/s$.
At every selected point
$$
 u<.178,\quad u<t,\qquad
 y\le1/2\quad\text{or}\quad (t>.95,\ y<.62).                    \tag{17}
$$
Indeed $.401u\sqrt{1-u}<.071(t+h)\le.071(1-u)$, and
$.153(t+h)>.082(1-u)$, so $u<.071/.401<.178$ and $t>.082(1-.178)/.306>.178$. The function
$\mathcal L(t)=l(t)/(1-t)$ increases by the series, with
$$
 \mathcal L(.7)<.082,\quad \mathcal L(.9)<.130,\quad
 \mathcal L(.95)<.149,\quad\mathcal L(.97)<.170 .                \tag{18}
$$
If $y>1/2$ then $\mathcal L(t)+.071(1-y)>.401y\sqrt{1-u}$.
First $t>.9$ since $.130+.0355<.401\sqrt{.822}/2$, then
$t>.95$ since $.149+.0355<.401\sqrt{.9}/2$. Now use $\mathcal L(t)\le.215t$ and $u\le s<.05$ to get
$y<.286/(.401\sqrt{.95}+.071)<.62$.

## 4. Kernel estimates

For a test $T=1+\sum b_l x_l\partial_l$ write $K_T(v)$ for the
average over independent source signs of $T J(x\cdot v)$.
All coefficients are held fixed under differentiation. A pure term involves only one coordinate, and all other terms are called mixed.
The pure part for a coordinate of squared test length $0\le z<1$, squared source
component $p$ and coefficient $b$ contributes at least
$$
 (J_z+bzU_z)p-\mathcal B(z,b)p(1-p),\qquad
 \mathcal B(z,b)=\sum_{n\ge2}(n-1)\eta_n z^n(1+2nb)_+.          \tag{19}
$$
Indeed the pure terms are $\sum_{n\ge1}\eta_n z^np^n(1+2nb)$ by CG (14). Subtract the value at $p=1$ times $p$ and use
$p-p^n\le(n-1)p(1-p)$. For $b\ge0$, $z\le.5$,
$$
 \mathcal B(z,b)=zU_z/2-J_z+b(z/\sqrt{1-z}-zU_z)/2
 \le .061z^2+.304bz^2 .                                         \tag{20}
$$
Differentiate the series for $J_z$ and use $2zU_z'=(1-z)^{-1/2}-U_z$. Both coefficients divided by $z^2$ increase by the series, giving the bounds at $.5$.
For $0<t<1$ and $d'\ge0$ use
$$
 \mathcal B(t,-d')\le B_*:=\tfrac{t^2}{24}(1-4d')_+
 +(tU_t/2-J_t-t^2/24)(1-6d')_+.                                \tag{21}
$$

Here $\eta_2=1/24$ and $1-2nd'\le1-6d'$ for $n\ge3$.

As before, $s=1-t$. For two nonnegative dot product contributions $a,w$ with
$a^2/t+w^2/s\le1$, put
$$
 C=\tfrac12[J(a+w)+J(a-w)]-J(a)-J(w),\quad P=aC_a,\quad Q=wC_w. \tag{22}
$$
The series gives $C\ge a^2w^2/4$, $P,Q\ge a^2w^2/2$. We need
$$
 P\le\frac{1+\sqrt s}{2s}Q,\qquad
 P-(t/s)Q\le W a^2w^2\quad(t\ge1/3),                           \tag{23}
$$
where $W=0$ for $t\ge.75$, and for $1/3\le t<.75$, with $a_*=1-\sqrt s$,
$$
 W=s^{-3/2}\left[\tfrac12-a_*+
 \frac{(.75-2a_*)_+^2}{4(a_*-.125)}\right]_+ . \tag{24}
$$
For the proof set $A_1\pm A_2=\arcsin(a\pm w)$,
$M=\cos A_1$, $N=\cos A_2$. Then $a=N\sin A_1$, $w=M\sin A_2$,
$A_1,A_2\ge0$, $A_1+A_2\le\alpha$, and $M\ge\sqrt s$.
Indeed take unit tests $(\pm\sqrt t,\sqrt s,0)$ and a unit source
starting with $(a/\sqrt t,w/\sqrt s)$. The difference of their
angular distances to the source is $2A_1$ in absolute value, at
most $2\arcsin\sqrt t$. Bounding the integrand in
$A_1-\arcsin a=\int_N^1 \sin A_1/\sqrt{1-r^2\sin^2 A_1}\,dr$
from above by $\sin A_1/M$ and its analogue for $A_2$ from below
by $\sin A_2$ gives
$$
 \frac{P}{a^2w^2}\le\frac1{NM^3(1+N)},\qquad
 \frac{Q}{a^2w^2}\ge\frac1{MN^2(1+M)} . \tag{25}
$$
Indeed $P=a(A_1-\arcsin a)$ and $Q=w(A_2-\arcsin w)$. The ratio of the bounds is $N(1+M)/(M^2(1+N))\le(1+\sqrt s)/(2s)$. This gives the first bound of (23), which also suffices for
$t\ge.75$. For the second, put $z=1/N\ge1$ and use
$(t/s)M^2/(1+M)\ge1-\sqrt s$. The difference divided by $a^2w^2$
is at most $M^{-3}[z^2/(1+z)-a_*z^2]$. Bound the first term by its linear Taylor polynomial at one plus $(z-1)^2/8$ using the second derivative $\le1/4$, then maximize the
quadratic on $z\ge1$. In powers of $z-1$ its coefficients are $1/2-a_*$, $.75-2a_*$ and $.125-a_*<0$. Take the positive part before replacing $M^{-3}$ by $s^{-3/2}$. This gives (23). Zero factors follow directly.

## 5. Exclusion of selected points with $h>0$

Define $H=\min(t,s-u)$, so $h\le H\le\min(t,1-t)\le.5$ and $u\le H$ when
$y\le1/2$. Here $H$ is a squared coordinate, unrelated to $H_i$.
In this section $D,E$ are local scalar parameters and $h$ denotes $x_k^2$. Use coefficients $(-d',b_k,b_i)$ in order $j,k,i$.
For $y\le1/2$ put
$$
\begin{gathered}
 D=\frac{J_t-J_H}{U_t+(H/s)U_H},\quad d'=D/t,\quad
 E=D,\quad b_i=E/s,\\
 g=J_H+D(H/s)U_H=J_t-DU_t,\quad g_i=J_u+EyU_u .
\end{gathered}\tag{26}
$$
If $y>1/2$ use instead
$$
\begin{gathered}
 g_i=g=\frac{J_t/U_t+J_H/U_H+J_u/U_u}{1/U_t+1/U_H+1/U_u},\\
 D=(J_t-g)/U_t,\quad d'=D/t,\quad
 E=(g-J_u)/(yU_u),\quad b_i=E/s.
\end{gathered}\tag{27}
$$
In both cases $b_k=(g-J_h)/(hU_h)$. Thus $0\le g_i\le g$ and $D\ge0$.
In (26) use $u\le H$ and monotonicity of $J_z,zU_z$. In (27) we have $g>J_u$ from
$t>.95$, $u<.05$ and $g\ge J_t/(3\alpha)$. At $H$ the coefficient
$b_H=(g-J_H)/(HU_H)$ equals $b_i$ in (26), and is at least $b_i$
in (27) since $H\le u$. In particular
$$
 b_k h\ge b_i H+(H-h)/2                                      \tag{28}
$$
since $(J_H-J_h)/U_h\ge(H-h)/2$ and $U_h\le U_H$. In particular $b_k\ge b_i\ge0$.

On the unit sphere necessarily $h=s-u=H$. Then $b_k=b_H$ and $-D+b_k h+b_i u=0$. In (26) this follows from $h+u=s$, and in (27) the sum is $\sum_{z=t,H,u}(g-J_z)/U_z$ with multiplicities. Thus $(b_l x_l)_l$ is tangent and $Tf=c$ by lifted stationarity. Every point with $h<H$ lies in the interior, as does $h=H=t<s-u$. There $(I-xx^T)\nabla f=0$ gives $\nabla f=0$ and again $Tf=c$. The formulae never divide by $u$ when $u=0$.

Here are the numerical bounds used in this section. Put
$$
 C_*=\begin{cases}
 tH/4 &t<1/3,\\
 H(t/4-DW)&1/3\le t<.95,\\
 t[H/4+(E-.612d')(1-y)/2]&t\ge.95 .
 \end{cases} \tag{29}
$$
Then
$$
\begin{gathered}
 g\le.270,\quad B_*\le.025,\quad
 .183-.817g+.320(g-g_i)>.025,\\
 C_*>B_*+H(.304g-.075H),\qquad E\ge.612d'\quad(t\ge.95).
\end{gathered}\tag{30}
$$
For $t<1/3$ we have $s-u>1-2t>t$ by (17), so $H=t$, $D=0$, $g=J_t\le.556t$
by $U_{.5}<1.112$. Also $B_*\le.061t^2$ by (20) at $b=0$. These suffice since $.183-.817(.556/3)>.025$ and $1/4-.061-.304\cdot.556+.075>0$. Section 6 treats the other ranges.

Write $p=v_j^2$, $q=v_k^2$, $r=v_i^2$. The teacher values under $T$ are $J_t-DU_t=g$, $J_h+b_k hU_h=g$ and $J_u+b_i uU_u=g_i$. The total mixed part of
$K_T$ is at least $C_*pq$. To see this first put the coefficient
$b_i$ on **both** smaller coordinates. Group them into
$w=|\sqrt{hq}\pm\sqrt{ur}|$, with $a=\sqrt{tp}$.
Cauchy gives $a^2/t+w^2/s\le1$. The mixed part within the group
is nonnegative by the series. The interaction with $j$ is the sign
average of $C-d'P+b_iQ$, since the common derivative scales the
whole group. For $1/3\le t<.95$, (23) gives at least
$(1/4-d'W)a^2w^2$, with positive coefficient by (30) since $g\ge H/2$ and $B_*\ge0$.
For $t<1/3$ use $a^2w^2/4$. For $t\ge.95$, (23) and (30) give
at least $[1/4+(E-.612d')/(2s)]a^2w^2$ since
$(1+\sqrt{.05})/2<.612$. In each case average $w^2$ to $hq+ur$
and retain $hq$.

Restoring $b_k$ adds at least $(b_k-b_i)thpq/2$ to the mixed part
by the degree four term and nonnegativity of the derivatives of mixed terms
under coordinate scaling. In fact sign averaging retains precisely even powers in each component and the term $thpq/4$ has scaling derivative $thpq/2$ in $k$. The series arguments extend to contact
by absolute convergence of the first derivative series, since $\sum 2n\eta_n=\alpha$ by CP (12) and $\sum_l |x_lv_l|\le1$. By (28)
this addition is at least $t(H-h)(1/4+b_i/2)pq$. The coefficient of $thpq$ retained above is at most $1/4+b_i/2$ in every range. We can therefore replace $h$ by $H$, giving
$C_*pq$ (in the last case $H/s=1-y$).

For $z=h,u$, both at most $.5$ by (17) and $h\le H$, (20) gives
$\mathcal B(z,b)\le .304gz-.091z^2<.025$ since
$bz\le g-z/2$ and $(.304\cdot.270)^2/(4\cdot.091)<.025$. At $h$ this is at most $H(.304g-.075H)$.
Indeed for $x=h/H$ use $.304(g/H)(1-x)+.091x^2\ge.075$
by minimizing $.152(1-x)+.091x^2$. Thus (30) absorbs the two $pq$ terms in (19).
Writing $a_v=1-p-q-r$, the remaining pure losses cost at most
$.025a_v(p+q+r)+.050r(p+q)\le.025a_v+.050r(1-r)$ by expanding each $p(1-p)$ and its analogues.
We have proved the all-source bound
$$
 K_T(v)\ge g(p+q)+g_i r-.025a_v-.050r(1-r).                    \tag{31}
$$

By reflection invariance $TQ(x)=\int K_T(v)d\nu(v)$ with $Q(x)$ as in (8). Integrate (31) and subtract from the sum of the teacher values, using $Tf=c$. With $z=(g-g_i)/\beta\ge0$, (14) gives
$$
\begin{aligned}
 c&\le g(A-Lc)-(g-g_i)F_i+.025A+.050V_i\\
 &\le(g+.025)A-(g+z)c+(z+.050/.207)m_i .
\end{aligned} \tag{32}
$$
Here $V_i\le m_i/.207$ and $Lc\ge c$.
But $.183(1+g+z)>g+.025$ by (30) and $.183/\beta>.320$,
and $.641(1+g+z)>z+.050/.207$ since $z\le.270/\beta$.
Since $\theta>.641$ and $\theta\beta/2>.183$, this contradicts $c>0$ and $c\ge.183 A+.641m_i$, including
when both terms vanish.

## 6. Bounds for the coefficients in (30)

We give interval bounds on closed rectangles. The last two columns bound
$S_1=.183-.817g+.320(g-g_i)$ and
$S_2=C_*-B_*-H(.304g-.075H)$ from below. The first four rows
use (26) and the last uses (27).

| range of $t$ | range of $y$ | boxes | upper $g$ | upper $B_*$ | lower $S_1$ | lower $S_2$ |
|---|---|---:|---:|---:|---:|---:|
| $1/3$ to $.5$ | $0$ to $.5$ | 2500 | .265 | .016 | .038 | .0023 |
| $.5$ to $.75$ | $0$ to $.5$ | 3750 | .266 | .016 | .038 | .0034 |
| $.75$ to $.95$ | $0$ to $.5$ | 3000 | .261 | .009 | .043 | .0038 |
| $.95$ to $1$ | $0$ to $.5$ | 750 | .244 | .005 | .054 | .024 |
| $.95$ to $1$ | $.5$ to $.62$ | 180 | .153 | 0 | .057 | .0077 |

The integer arithmetic for this table is given in `sim/check_three_weights.py`. The script prints the grid indices and the computed extrema of the interval bounds. It verifies the weaker rounded bounds displayed here.
Use mesh $1/300$ in $t$, $1/100$ in $y$. Enclose each operation by
rounding out to multiples of $10^{-15}$, using integer square root
with one extra unit above, and division via a positive reciprocal. For products use the least and greatest of the four endpoint products, rounding down and up respectively. Minimum and positive part act monotonically on endpoints. Use
$s=1-t$, $u=ys$, $H=\min(t,s(1-y))$, $H/s=\min(t/s,1-y)$
below $.5$ and $1-y$ thereafter. This also evaluates the limiting
boxes at $t=1$. Evaluate $U_z,J_z,zU_z/2-J_z-z^2/24$ by their
endpoint ranges since all have nonnegative series. At an endpoint
$z\le.5$ use 50 terms of $U_z$ with coefficients
$\binom{2n}n/(4^n(2n+1))$ starting at zero, plus $[0,2]z^{50}$.
The tail bound follows by comparison with the geometric series. Above $.5$ use $(\alpha-\sqrt{1-z}U_{1-z})/\sqrt z$.
Use $J_z=\sqrt{1-z}+zU_z-1$. The enclosure
$1.570796326794896\le\alpha\le1.570796326794897$ follows from
32 and 33 terms for each arctangent in
$\alpha=2(\arctan(1/2)+\arctan(1/3))$.

In (26) use $(J_t-J_H)_+$ and the expression for $g$ at $H$.
Use (21), the definition of $W$ and (30) directly. On the last two rows the interval lower bound on $E-.612d'$ is also nonnegative on every box. The cuts at $.5,.75,.95$ in $t$ and $.5$ in $y$ are mesh lines. Adjacent formulae can be evaluated on their own closed rectangles, even if only one is required at a common endpoint. The table covers (17) for $t\ge1/3$, allowing extra points. It gives (30) since the last two columns exceed $.025$ and zero respectively. The same endpoint arithmetic gives (18), (20) and the scalar estimates below.

## 7. When every selected point has $h=0$

We allow $jk$ mixing away from the selected points. At
unselected points the bracket in (16) is nonpositive. At selected
points $h=0$ and
$l(t)\le.215t(1-t)\le.215(1-t-u)+.215u(1-u)$.
Since $1.94m(u)\ge.401u\sqrt{1-u}\ge.215u(1-u)$, the bracket is everywhere at most $.133(1-|x|^2)$ on the support. Consequently
$$
 0<2e\le.133A .                                                  \tag{33}
$$
Fix a selected point. It satisfies
$$
 \mathcal L(t)>.082(1-y)+.401ty \tag{34}
$$
by $\sqrt{1-u}\ge1-u\ge t$. Since $\mathcal L(t)\le.215t$, we must have $.215t>.082$ since $.401t>.215t$. Thus $t>.38$, $.401t>.082$ and $\mathcal L(t)>.082$. By (18) we have $t>.7$ and
$$
\begin{array}{c|ccc}
 t&(.7,.9]&(.9,.97]&(.97,1)\\ \hline
 y\text{ upper bound}&.25&.32&.42
\end{array}                                                     \tag{35}
$$
by bounding $y$ by $(\mathcal L(t)-.082)/(.401t-.082)$, using (18) and the left endpoint in the denominator in the first two ranges and $.215t$ in the numerator in place of $\mathcal L(t)$ in the last range, where
$(.215t-.082)/(.401t-.082)$ increases. The point is interior.
Also $u>0$. Otherwise differentiation on the axis gives
$\frac{d}{dz}f(ze_j)=\arcsin z-\int v_j\arcsin(zv_j)d\nu=\arcsin(z)\varphi_j(z)$
for $0<z<1$, with $\varphi_j$ as in CG (30). This is the identity CP (18), whose derivation uses only one coordinate. The factor $\varphi_j$ is nondecreasing by the argument preceding CT (25) and vanishes at $\sqrt t$ by stationarity. Integration from zero would give $c\le0$.

### A sign and a stronger two-coordinate test

Write $r=\sqrt t$,
$\psi=\arcsin r$. Each bound in (35) gives
$y\le1-\exp(-\psi^2/3)$ by checking the left endpoint with
$e^z\ge1+z+z^2/2+z^3/6$. For a source $\mathbf v$ write $v=|v_j|$. For $0<v<1$ and $w=|x_i v_i|$,
$$
 w^2\le y(1-t)(1-v^2)
 \le\cos^2(v\psi)\left(1-\frac{v^2r^2}{\sin^2(v\psi)}\right). \tag{36}
$$
Indeed $1/z-\cot z\ge z/3$ on $(0,\alpha)$ by differentiating
$\sin z-z\cos z-z^2\sin z/3$, whose derivative is $z(\sin z-z\cos z)/3\ge0$. Thus
$\log(\sin(v\psi)/(v\sin\psi))\ge(1-v^2)\psi^2/6$.
Hence $1-v^2r^2/\sin^2(v\psi)\ge1-e^{-(1-v^2)\psi^2/3}\ge(1-v^2)y$ by concavity of $1-e^{-z}$. Use also $\cos^2(v\psi)\ge1-t$.
In the angle calculation leading to (23) with $a=rv$ we have
$w^2=(1-X)(1-a^2/X)$ at $X=\sin^2 A_1\le a$ since
$A_1+A_2\le\alpha$. The expression increases up to $X=a$.
Hence $A_1\le v\psi$, automatically if $\sin^2(v\psi)>a$.
The endpoints $v=0,1$ are immediate. Averaging $v_j\arcsin(x\cdot\mathbf v)$ over the signs gives $vA_1$ in this scalar notation. Integrating over
sources and using the interior derivative equation gives
$\psi=\partial_j Q(x)\le B_j\psi$, so $F_j\le0$.
Here $Q(x)$ is the student field in (8).

Now use $b_j=-1/4$, $b_i=(1+\sqrt s)/(8s)$, $b_k=0$ at the
same point. The mixed part $C-P/4+b_iQ$ is nonnegative by (23).
The large coordinate has zero loss in (19) and teacher coefficient
$J_t-tU_t/4>0$ since $J_t\ge t/2$ and $\alpha<2$.
On $i$, $u=sy\le.075$, $U_u<1.03$, so
$$
\begin{gathered}
 J_u+b_i uU_u\le1.03y(s/2+(1+\sqrt s)/8)<.10,\\
 \mathcal B(u,b_i)\le.061s^2y^2+.038(1+\sqrt s)sy^2<.002 .
\end{gathered}\tag{37}
$$
Substitute $(s,y)=(.3,.25),(.1,.32),(.03,.42)$ respectively from (35).
Put $F=F_i$, $m=m_i$. Integrate (19) against the whole law and use $Tf=c$ at this interior point. We use $F_j\le0$, $V_i\le m/.207$ and $A>0$ from (33), so $.10 F_+\ge.183 A+.631m>0$ and $F=F_+$. Thus
$$
 .183 A+.641m\le c\le.10 F_+ +.002V_i
 \le .10 F_+ +.010m,\qquad F\ge1.8A+6m>0.                       \tag{38}
$$

### The maximum of coordinate $i$

From (33),(38),
$F^2/2\le(.133/1.8)(F-6m)$. Hence $F<.15$ and $m<.007$
by maximizing $F-(.9/.133)F^2$. At a support point maximizing
$x_i$ put $z=1-x_i^2$. By (14),
$$
 m\ge.207(1-F)\sqrt z,\qquad z\le.23m. \tag{39}
$$
Indeed $1-v_i^2\ge z$ throughout the support by reflections and $.007/(.207\cdot.85)^2<.23$.
Both other coordinates may occur at this new point. Set
$a=x_i|v_i|$, $w=|x_jv_j\pm x_kv_k|$. Averaging over the sign
of $i$ increases $J(a)$ by at most
$(2/3)w^2/\sqrt{1-a^2}$, by integrating $J''(a\pm rw)$ with
weight $1-r$ on $[0,1]$ and using
$1-(a\pm rw)^2\ge(1-r)(1-a^2)$. At $a=1$ the increase is zero.
The other sign average of $w^2$ is at most $z(v_j^2+v_k^2)$.
For $b=v_j^2+v_k^2\le1-v_i^2$,
$b/\sqrt{1-v_i^2}\le b+v_i^2$ with the zero convention. Thus,
using $\beta-J_{1-z}\le\alpha z/2$, $J(a)\le J(v_i)$ and dropping the two smaller teacher terms,
$$
 D_i-c\le z\big(\alpha/2+(2/3)\sum B_l\big)\le3.1z . \tag{40}
$$
But $D_i-c\ge\beta F-c\ge(\beta-.10)F-.010m$ by (38), strictly
larger than $3.1\cdot.23m$ even if $m=0$. This last contradiction
proves (12). $\square$


## 8. Incoming blocks with three new lines

**Proof of Theorem 2.** For $d\ge r_*$ use CT (11) for triples with that old count (CT Theorem 3), with $b_0\le b_{\rm tr}$. Henceforth $d<r_*$. By CG (14) the energy decreases to $e\ge0$. If $e=0$, at every limit the old errors and $c$ vanish and the second and fourth moments of each new coordinate are one. Thus $v_i^2(1-v_i^2)=0$ almost everywhere. The ball constraint, reflections and mass identity give precisely $\sum_i\pi_i+b\delta_0$. Compactness for a fixed block and the lifted kernel continuity of CP Lemma 2 give all of (11). Indeed the separate lift axes of CP (11) work in every fixed dimension, giving uniform convergence through two spherical derivatives.

Suppose there is failure. By CW (35), $e\ge e_0=\varepsilon_{\rm gap}(3)>0$. The trajectory approaches its compact set of limits at positive infinity, by bounded mass and weak compactness. At every such limit CT (13), (14) give
$$
\begin{gathered}
 f=c,\quad \nabla_s f=0\quad\text{on }\operatorname{supp}\nu,\qquad
 R=3+b+Lc,\quad L=1+d/\beta,\quad m_l=a_l-c/\beta,\\
 \sum D_i=(3+b)c+2e,\qquad c\le\beta^2/2,\qquad
 R B_i\ge(3/(16\alpha))^2 .
\end{gathered} \tag{41}
$$

There exist absolute $b_1>0$, $0<\theta'<\theta$ and $\delta>0$ such that at all these limits for $0\le b\le b_1$,
$$
 c\le\theta'(m_i+\beta A/2)-3\delta\qquad\text{for every }i .
 \tag{42}
$$
First seek a uniform positive lower bound on $\theta(m_i+\beta A/2)-c$ as $b\to0$. Otherwise take a sequence with upper limit at most zero and fix $d,i$ on a subsequence. The mass formula, $R\ge0$ and the upper bound on $c$ together bound both $c$ and $R$. Extract convergence of $c$ and weak convergence of the new measures. Reflections and the positive lower bounds on $RB_i$ persist. The fields and lifted gradients converge uniformly by CP Lemma 2. Every neighbourhood of a limiting support point eventually has positive mass, so the support equations pass to the limit. No upper bound on the old weights is involved.

In the resulting state $R=3+Lc$ and $\sum D_i-3c\ge2e_0$. For $c>0$ apply Proposition 3. For $c<0$ positivity of the difference follows from $m_i,A\ge0$. At $c=0$ equality requires $A=m_i=0$. Thus the measure lies on the unit sphere and $|v_i|$ is zero or one by (14). Presence and reflections give a pole pair on $i$ and $f(e_i)=0$ gives it mass one. The remaining measure has mass two on the perpendicular unit circle with both coordinates present. The removed pair and teacher cancel, and tangential stationarity restricts to angular stationarity there. CT Lemma 8 with $R'=2,c=0$ gives the other two unit pairs. This contradicts the positive energy bound. Thus there is uniform slack. The uniform bounds on $m_i,A$ now allow a slight decrease in $\theta$, giving (42).

### Integrals up to a time with nonpositive axial integral

Restrict $b$ further by $b\sqrt{3\beta}\le e_0/2$ and $b\le e_0/6$ for CT (20). Write bars for integrals from zero and use CT (18), (21) with $z_0<1$ sufficiently close to one. In particular put
$$
\begin{gathered}
 C=\bar c,\quad X=-C,\quad P_j=\bar F_j,\qquad
 I_j=\overline{\varphi_j(z_0)},\qquad
 \varphi_j(z)=1-\int v_j^2 U(zv_j)/U(z)d\nu,\\
 p_j=\beta P_j,\qquad N_j=\beta(I_j-P_j),\qquad a=\beta\bar A .
\end{gathered} \tag{43}
$$
Here $p_j$ denotes a rescaled integral, replacing the path notation of (9). Both $a$ and $N_j$ are nondecreasing by CG (30). For the fixed block choose $z_0$ large enough also that $\theta'|N_j'-m_j|\le\delta$ at all times. This follows from uniform continuity and bounded mass since $\beta(\varphi_j(1)-F_j)=m_j$. By approach to the limit set, (42) holds with $2\delta$ in place of $3\delta$ at sufficiently late times. Hence for all $v\ge0$,
$$
 C(v)\le\theta'(N_j(v)+a(v)/2)-\delta v+O(1).
 \tag{44}
$$
Errors hereafter can depend on the block and $z_0$.

By CT (31) there are arbitrarily large times $t$ with $I_i(t)\le0$ for some $i$. Fix such a time and index and call the other indices $j,k$. Use maxima over $[0,t]$,
$$
 Z_l=\max p_l,\qquad Q=\max C,\qquad Z=\max(C-N_i). \tag{45}
$$
All include zero. At $t$ we have $p_i\le-N_i$ and $X\ge-O(1)$ by CT (21) since $r_i=\max_{[0,t]}\overline{D_i-c}\ge0$. For $0\le v\le t$ the interval inequality of CT (21) gives
$$
 p_i(v)\le\beta I_i(t)-C(t)+C(v)-N_i(v)+O(1),
 \qquad Z_i\le X(t)+Z+O(1). \tag{46}
$$
Put $\lambda=4\beta$, $\kappa_0=\beta+d$. Multiplying CT (23) by $\beta$ and bounding the maxima through $v$ by those through $t$ gives, for each index $l$,
$$
 \lambda(p_l(v)-C(v))\le\sum_{m\ne l} Z_m+O(\log(2+t)). \tag{47}
$$
The bounded initial interval is absorbed in the error in (47). Apply this at the separate maximizers for $j,k$ and add. Apply it again at $t$ and add, now using CT (19),
$\sum_l p_l=a-\beta bt+\kappa_0 X+O(1)$. Suppressing the argument $t$ we obtain
$$
\begin{aligned}
 (\lambda-1)(Z_j+Z_k)&\le2\lambda Q+2Z_i+O(\log(2+t)),\\
 \lambda[a-\beta bt+N_i+(\kappa_0+2)X]
 &\le2Z_i+Z_j+Z_k+O(\log(2+t)).
\end{aligned} \tag{48}
$$
Substitute the first upper bound into the second and multiply by $(\lambda-1)/(2\lambda)$. Since $\theta=(\lambda-1)/2$ the right side becomes $Q+Z_i$ up to the error. By (46),
$$
 \theta(a+N_i)+[\theta(\kappa_0+2)-1]X
 \le Q+Z+\theta\beta bt+O(\log(2+t)). \tag{49}
$$
By (44) and monotonicity,
$Q\le\theta'(N_i+a/2)+O(1)$ and $Z\le\theta'a/2+O(1)$ since $\theta'<1$. Put $\xi=\min(\theta-\theta',\theta(\beta+2)-1)>0$. Since $X$ is bounded below at these times and $d<r_*$,
$$
 \xi(a+N_i+X)\le\theta\beta bt+O(\log(2+t)),\qquad
 a+N_i+X\ge\delta t-O(1). \tag{50}
$$
The second inequality follows from (44) at $t$. Choose $b_0>0$ satisfying all the preceding restrictions, including $b_0\le b_1$, and $\theta\beta b_0<\xi\delta/2$. This choice uses only absolute constants fixed before the choice of $z_0$. The inequalities exclude the unbounded times supplied by CT (31), proving Theorem 2. $\square$

## 9. Partitions and finite networks

Return to weights before division by the common new weight $a$. Use the ranges of CW (64), (65) with $o$ old and $m'$ new lines,
$$
 o,m'\le k',\quad 1/\kappa\le a\le\kappa,\quad
 a\le a_l\le\kappa,\quad b\in\{0\}\cup[1/\kappa,k'\kappa],\qquad
 u_i^{\rm date}=-a^{-1}\log\lambda_i .
 \tag{51}
$$
The offsets are ordered starting at zero. Write $\Delta_J$ for the diameter of the offsets of a piece $J$. Choose $\rho$ by CW Lemma 13, assertion 1, for $k'=2k$. Take
$$
 b_*=\min\big(\{b_0,b_{\rm tr}\}\cup\{b_n:3\le n\le k\}\big)
 \tag{52}
$$
where $b_n,b_{\rm tr}$ are as in CT (55). Thus we may decrease CT (55) and keep $\rho$ and the $\eta$ of CT Lemma 10. We choose the separating gap $G$ afresh. The constants $K(n,h)$ and all the powers in the finite network comparisons are unchanged. There is no old count restriction in condition 5.

**Lemma 4.** There exists $G>\rho$ such that every block in (51) for $k'=k$ succeeds if its offsets admit a partition into consecutive nonempty pieces separated by gaps at least $G$ with the following property. For each piece $J$ of size $n$, let $p,l$ count the new lines before and after it and put $B=b/a+l$. Require at least one of the following conditions.

1. $n\le2$ or $\Delta_J\le\rho$,
2. $3\le n\le6$ and for some integer $0\le h\le k$,
$$
 B\le h,\qquad o+p\ge K(n,h)(1+a\Delta_J)^2 ,
 \tag{53}
$$
3. $n\ge3$, some $n-1$ offsets in $J$ have diameter at most $\eta$, and $B\le b_*$,
4. $n=3$ and $B\le b_*$.

**Proof.** If no such gap suffices, take unsuccessful blocks with separating gaps tending to infinity. Fix counts, partition, types, indicated subsets and integers $h$ by extraction and take all limits required by CW Lemma 12. Every class of finite limiting differences lies inside a single piece. The induced block belongs to (51) with $k'=2k$, since the old and new counts together are at most $2k$ and the induced reserve adds at most $k$ new weights to the original limiting reserve. For a piece remaining whole the induced old count is $o+p$, the normalized reserve is $\lim B$ and the normalized spread is $\lim a\Delta_J$, using the first offset in that piece as origin.

Singletons and pairs succeed by CP (9). A piece of spread at most $\rho$ stays together and succeeds by CW Lemma 13. A piece using (53) stays together since $K\ge1$, $o+p\le2k$ and $a\ge1/\kappa$ bound its spread. The closed inequalities pass to the limit, so CG (11), (12) give success. A whole piece of type 3 succeeds by CT Lemma 10. If it splits, the specified $n-1$ stay together with diameter at most $\eta\le\rho$, so CW Lemma 13 applies to them with the induced reserve, and the other class is a singleton. A whole piece of type 4 succeeds by Theorem 2, while a split piece of that type gives only singletons or pairs. Thus every induced class succeeds, contradicting CW Lemma 12. $\square$

**Proof of Theorem 1.** For $k=3$ use the whole list as one piece of condition 5. We prove the assertion for the general partition. Take any sequence of the stated data as $D\to\infty$. Extract fixed ordering, tie pattern, partition, types and specified subsets, limits of all weights and extended limits of all date differences. Group dates with finite limiting differences. Each class has a common limiting weight $a$ since
$$
 |a_i-a_j|=2a_i a_j|t_i-t_j|/\log D .
 \tag{54}
$$
Gaps between classes diverge even if successive limiting weights coincide.

Starting with no old lines, apply CW (41) of Proposition 9 inductively. Once all earlier classes succeed, translation by the first date $t_*$ of the current class gives subsequential incoming blocks with all earlier lines old and
$$
 b=\sum_{j\ \mathrm{in\ later\ classes}}\lim a_j,\qquad
 \lambda_i=\exp\{-a\lim(t_i-t_*)\}.
 \tag{55}
$$
Here the sum runs over lines after the class. The limiting full energy is the block energy plus $\beta/2$ times the sum of squares of the later limiting weights. The block satisfies (51) for $k'=k$.

Intersect the original partition with this class. Nonempty intersections have intervening gaps at least $G$ in the limit. Small spreads remain whole, as do pieces using (5) since $s_D\le\sqrt k$. A truncated pair or triple has size at most two. If a larger piece of condition 4 is cut, its specified subset remains together with spread at most $\eta\le\rho$ and the exceptional line gives a singleton. For whole pieces write $o,p,l$ as in Lemma 4. The original earlier count is $o+p$. For (5) we have $a\Delta_J=\lim s_D$ and $b/a+l\le h$ since later limiting weights are at most $a$. For conditions 4 and 5,
$$
 b/a+l=\lim\frac{\sum_{j\ {\rm after}\ J}a_j}{a_-}\le b_* .
 \tag{56}
$$
The specified diameter in condition 4 passes to the limit. Thus Lemma 4 gives success of the entire class, including when several pieces have finite gaps between them. This proves the induction without assuming convergence to a fit at a finite translated time.

We detail the passage to the assertions about time. A cut with the indicated diverging delays cannot split a class. Between classes CW Proposition 9 at CW (41) gives (6) by CW Lemma 3. After the last class compare energy at a diverging delay with its value at a fixed positive shift from the first date of that class. By monotonicity and (55), letting the shift tend to infinity gives zero limiting energy. Mass is bounded by CW (10), so CW (11) at individual times gives the final projected law by the second and fourth moments and reflections, also for arbitrarily late observation times. Since $t_i\le(\kappa/2)\log D$, the continuum loss at $t_0$ is $o(1)$.

For first attainment use the Gaussian labels on the product set of CW (43). The omitted mass is $o(1)$ uniformly through the class centre by the Gaussian tails there and the polynomial mass multiplier bound from CW (9), (10). Through time one the ratios on this set tend uniformly to zero by CW (45), since the waiting label norm is $O_k(\log D)$ and $e^{-a(t_*-t)}=O_\kappa(D^{-1/2})$ with $a$ here the actual largest waiting weight. Hence the cap contains no retained label then. From time one through the earlier waiting intervals use CW (47). On the last waiting interval integrate CW (45) on the same product set, using CW (44) integrated against $2u\,du$ to bound the weighted second moment of the waiting labels. Thus for some sufficiently large fixed $L_0$ and all $1\le t\le t_*-L_0$,
$$
 M\{u_i^2\ge q\}\le q^{-1}\int u_i^2dM
 \le q^{-1}\big(C e^{-2a(t_*-t)}+o(1)\big)<\theta a_i
 \qquad(1\le t\le t_*-L_0).
 \tag{57}
$$
If attainment were absent or delayed by a diverging amount, take a smaller diverging delay from the class centre, at most half the gap to the next centre when present. By (6) the required masses then exceed their levels simultaneously since the cap boundaries have zero limiting mass. This works also for an exact tie. Weak continuity makes each closed cap mass upper semicontinuous in time, so first times exist. The within-class date offsets are bounded on this extraction. Any failure of uniformity would persist on a sequence and all its subsequences, choosing unbounded errors for the time estimates. This contradicts the extraction.

Finally take $P$ from CW Lemma 15, which uses only (4). It gives the finite population comparison at $t_0$ and entry with probability tending to one into the fixed small loss sublevel of CW (72). By CW (72) the loss is nonincreasing there and, while positive, $-\frac{d}{ds_{\rm phys}}\mathcal L^{1/4}\ge\gamma_*\|\dot\Theta\|/4$ and $\frac{d}{ds_{\rm phys}}\mathcal L^{-1/2}\ge\gamma_*^2/2$. This gives finite remaining length and zero limiting loss as in CW (73). Continuity and full Gaussian support give an exact fit at the parameter limit. At fixed sufficiently large $D$ the continuum is strictly inside that sublevel at $t_0$. CW Lemma 15 at that and each fixed later time passes CW (73) to the continuum as width tends to infinity, giving its long time conclusion.

For empirical training take the powers in CW (74), (79), in particular $T>2+3A/2$. CW Lemma 15 and the continuum estimate give loss at most half the sublevel threshold at $t_0$ for every perturbed path of CW (67) reaching that time on the common event. For such perturbations CW (75) and (66) give $S_Z+|\mathbf b-\mathbf b_0|=O(D)$ up to the horizon, where $S_Z=\sum_l|z_l|^2$ and the linear term is omitted for absolute values. Put $a_0=D^{-A}/2$. On $a_0\le\mathcal L\le\epsilon_*$, with $\epsilon_*$ from CW (72), CW (67), (72), (74) and this size bound give $d\mathcal L/ds_{\rm phys}\le-\gamma_*^2a_0^{3/2}/2$. Thus the loss reaches the lower sublevel within $O(D^{3A/2})$ additional physical time and stays there through $D^T$, including the last unit of time. The global existence argument for both inclusions in CW Proposition 17, preceding CW (76), uses only finite data and the two gradient conventions. The estimates CW (77), (78) apply on the same simultaneous event for both models and all stated prefixes, giving CW (67) for the empirical paths and the linear interpolations of descent, with the size bound from CW (75) preventing exit from the comparison region. The stated floor index is in that last unit of time. This gives assertion 2 with the indicated dependences and completes the proof. $\square$
