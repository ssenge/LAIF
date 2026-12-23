# Population gradient flow for orthogonal ridge functions

Let $1\le k\le d$ be integers, $e_1,\ldots,e_k$ orthonormal in $\mathbb R^d$, and $X$ standard Gaussian in $\mathbb R^d$. Use the half mean squared error $\mathcal L$ and Euclidean gradient flow in the displayed student parameters. We consider the following two pairs of student and teacher functions.

$$
\begin{array}{c|c|c}
 &\text{student}&\text{teacher}\\ \hline
\text{absolute value}&\sum_i |z_i|\,|z_i^TX|&\sum_a |e_a^TX|\\
\text{ReLU}&b^TX+\sum_i |z_i|(z_i^TX)_+&
 b_*^TX+\sum_a(e_a^TX)_+
\end{array}
$$

Here $|z|$ is Euclidean length. In the second model $b_*$ is arbitrary, $V=\sum_a e_a$, and we initialize $b(0)=b_*+V/2$. We train $b$ and all the rows together at the same rate.

Use the standard Euclidean norms and the Frobenius norm on arrays of rows. For the continuum replace sums over rows by integrals over labels $\omega$ with uniform probability on the unit sphere, use the gradient for the corresponding $L^2$ metric on rows, and start with $z(0,\omega)=\sqrt{S_0}\,\omega$. For the linear coefficient the metric is still Euclidean. Write
$$
 \epsilon_0=2^{-584}k^{-110},\qquad
 c_{\rm loc}=2^{-152}k^{-28}/\sqrt{1+k}.
$$

**Theorem I.** For every $S_0>0$ the continuum loss tends to zero. For $0<\epsilon<1$ the first time with $\mathcal L\le\epsilon$ is at most
$$
 C k d\,\epsilon^{-1}\{\log(Ck/\epsilon)+|\log(S_0/k)|\}.
 \tag{A}
$$
For each real $B\ge1$, if $d^{-B}\le S_0\le Bd$, it is also at most
$$
 C_B\log(2d)+C_B(k/\epsilon)^{C_B}.
$$

**Theorem II.** Fix $B\ge1$, $d^{-B}\le S_0\le Bd$ and $0<\xi<1$. Initialize the $m$ rows independently, either all centred Gaussian with covariance $S_0 I_d/(md)$ or all uniform on the sphere of radius $\sqrt{S_0/m}$. If
$$
 m\ge \xi^{-1}(2d)^{C_B}\exp(C_B k^{C_B}),
 \tag{B}
$$
the parameters converge to an exact fit with probability at least $1-\xi$.

In both theorems, from any time $t_0$ with $\mathcal L(t_0)\le\epsilon_0$,
$$
 \mathcal L(t)\le
 [\mathcal L(t_0)^{-1/2}+c_{\rm loc}^2(t-t_0)/2]^{-2}
 \quad(t\ge t_0),
 \tag{C}
$$
with right hand side zero for zero initial loss. All times in these statements use the original gradient flow clock. There is an absolute $C\ge2$ and for each $B\ge1$ there is a $C_B\ge2$ such that the statements hold simultaneously for both models and all the other data, including all integer widths satisfying (B). In the proof these letters and their positive lower bound counterparts $c,c_B$ can vary between inequalities. All logarithms are natural and $\log_+ x=\max(0,\log x)$, with $\log_+0=0$.

## Normalization and equations

Put $\mu=\sqrt{2/\pi}$, $\lambda=1$ for absolute values and $\lambda=1/2$ for ReLU. Use time $\tau=\lambda^2\mu^2 t$ and primes for this time. In the estimates below time arguments and durations use this normalized clock unless specified otherwise. For a row put $r=|z|^2$, $u=z/|z|$ if $r>0$, and $w=|z|z$. Use $\int_i$ for the sum or the label integral. Define
$$
 \psi_u=|u^TX|/\mu,\qquad
 \mathcal F(Z)=\int_i r_i\psi_{u_i},\quad F_*=\sum_a\psi_{e_a},
 \qquad S=\int_i r_i .
$$
A zero row contributes zero. The normalized residual is
$$
 \mathcal R=(\mathcal F(Z)-F_*,\,(\int_i w_i+2(b-b_*)-V)/\mu),
$$
where the second component is omitted for absolute values. Indeed $x_+=(|x|+x)/2$ and odd and even functions are orthogonal. Thus the normalized loss $\mathcal L/(\lambda^2\mu^2)$ is $\|\mathcal R\|^2/2$ in $L^2$ or $L^2\oplus\mathbb R^d$, and generates the flow in $\tau$.

For $q=u^Tv$, polar integration gives
$$
 K(q)=\langle\psi_u,\psi_v\rangle=\sqrt{1-q^2}+q\arcsin q=1+J(q),
 \qquad \beta=J(1)=\pi/2-1 .
$$
Indeed the planar squared radius has mean two, and splitting the angular integral of $|\cos x\cos(x-\theta)|$ at its zeros gives $2(\sin\theta+(\pi/2-\theta)\cos\theta)$ over a full period for $\theta=\arccos q$. Collinear vectors give the endpoint values directly. Integrate the positive power series for $\arcsin q$ on $[0,1]$ and use parity to get
$$
 q^2/2+q^4/24\le J(q)\le q^2/2+(\beta-1/2)q^4,\qquad
 |\arcsin q-q|\le\beta |q|^3 .
 \tag{1}
$$
The upper bounds use the sums of the remaining coefficients at one.

Let $M$ denote the measure of directions weighted by $r_i$, and $\nu=M/S$ for $S>0$. Write $F=\int\psi_v\,dM(v)$, $E=\|F-F_*\|_2^2/2$ and
$$
 h(u)=\langle F-F_*,\psi_u\rangle=S-k+Q(u)-T(u),\qquad
 Q(u)=S\int J(u^Tv)d\nu(v),\quad T(u)=\sum_a J(u_a),\quad u_a=e_a^Tu .
$$
For the even loss $E$, the row gradient is $\sqrt r(2hu+\nabla_s h)$, where $\nabla_s$ denotes spherical gradient. This follows by varying radius and direction separately. Hence the even flow satisfies
$$
 u'=-\nabla_s h,\qquad r'=-4rh,\qquad
 S'=-4\int h\,dM,\quad 2E=\int h\,dM-\sum_a h(e_a),
 \qquad E'=-\int(4h^2+|\nabla_s h|^2)\,dM .
 \tag{2}
$$
The fourth identity pairs the residual with itself. Since $0\le Q\le\beta S$ and $0\le T\le\beta$,
$$
 4S(k-(1+\beta)S)\le S'\le4S(k+\beta-S).
 \tag{3}
$$

We give details about the flows. With $v$ fixed and $w_0=v-qu$, the spherical gradient and Hessian of $J(u^Tv)$ are
$$
 (\arcsin q)w_0,\qquad
 w_0w_0^T/\sqrt{1-q^2}-q(\arcsin q)I_{\rm tan}.
 \tag{4}
$$
Differentiate using $\nabla_s^2 q=-q I_{\rm tan}$. The first Hessian term extends by zero at a pole since its norm is $|w_0|$. Integration along geodesics gives the same derivatives there. The map $w_0\mapsto w_0w_0^T/|w_0|$ is Lipschitz by its bounded derivative off zero and continuity at zero. Also $\arcsin q=\pi/2-\operatorname{dist}(u,v)$ in spherical distance. Thus the gradient is jointly Lipschitz and the Hessian is uniformly Lipschitz under parallel transport, since a parallel unit vector varies in ambient norm at speed at most one along a unit speed geodesic.

These bounds give a locally Lipschitz row field on bounded sets, including zero rows. Indeed each angular factor in the gradient is bounded and Lipschitz, and multiplying by the radius gives a Lipschitz function at and across zero by
$|\widehat z-\widehat y|\le 2|z-y|/|y|$ for nonzero vectors, where hats denote normalization. The source rows in the kernel carry a squared radius. The odd part uses the derivative $|z|(I+uu^T)$ of $w$, extended by zero, also locally Lipschitz. The same arguments apply in the supremum norm on continuous label functions. Picard iteration gives uniqueness and local existence. The differentiations of the loss follow also by dominated convergence, since the derivative of $|u^TX|$ is $\operatorname{sign}(u^TX)X$ off a null hyperplane and the row output is quadratic in size at zero. Zero rows stay zero. Positive lengths remain positive on finite intervals with bounded residual and mass by the linear bound on speed in the length. The even flow is global by (3) and (2). For the full finite flow the mean of the even residual gives $|S-k|\le\|\mathcal R\|$, and loss decreases. This bounds rows and then $b$ through the odd residual, proving global existence. In dimension one all angular equations have zero velocity.

The continuum even flow is equivariant under signed teacher permutations and the orthogonal group on the complement, by uniqueness and the uniform start. In particular opposite labels stay opposite with equal mass, so $\int_i w_i=0$. With $b=b_*+V/2$ the odd residual then vanishes throughout. This gives the full continuum solution also for ReLU by uniqueness. We work with this deterministic even flow until the finite comparison.

## A neighbourhood of a teacher

Let $P$ project onto the teacher span and $\alpha=\int |Pv|^2d\nu(v)$. Reflections kill all off-diagonal entries of the second moment in an adapted orthonormal basis. Permutations within each block equalize its diagonal entries. The eigenvalues are $\alpha/k$ and $(1-\alpha)/(d-k)$, omitting empty blocks throughout. Put $R=S/k$, $x=\int T\,d\nu\le\beta$. The common value at the teachers satisfies
$$
 h_0=R(k+x)-(k+\beta),\qquad -h_0=2E/k+S'/(4k)
 \tag{5}
$$
by $Q(e_a)=Rx$ and (2).

The stabilizer of $e_a$ contains independent sign changes and permutations of the other teachers and orthogonal transformations on the complement. Thus the gradient vanishes and the tangent Hessian is scalar on each of these two blocks with no mixed terms. Write its eigenvalues as $\lambda_j$. Then
$$
 \lambda_{\rm in}\ge\beta-Rx\ge-\gamma_{\rm in}h_0,\qquad
 \lambda_{\rm out}\ge1+\beta-R(x+\alpha)\ge-\gamma_{\rm out}h_0,
 \quad
 (\gamma_{\rm in},\gamma_{\rm out})=\frac{(\beta,1+\beta)}{k+\beta}.
 \tag{6}
$$
Indeed $-T$ contributes $1+\beta$ minus one on the other teacher directions and $1+\beta$ on the complement. In (4) the positive term from $Q$ contributes at least $R\alpha$ inside and zero or more outside. The negative term costs at most $R(x+\alpha)$ since $q\arcsin q=J(q)+1-\sqrt{1-q^2}\le J(q)+q^2$. After multiplying by $k+\beta$, the margins in the second inequalities are $Rk(\beta-x)$ and $R[(k-1)(\beta-x)+(k+\beta)(1-\alpha)]$.

Fix $0<\epsilon<1$ as a threshold for $E$. Suppose $S(s)\le4k$, hence $S\le4k$ thereafter by (3). For a sufficiently small absolute $c_0>0$ put $\rho=c_0\epsilon/k^3$. While $E\ge\epsilon$ from $s$ onwards, any label within chord distance $\rho$ of $e_a$ at $s$ stays within $C\rho$ and satisfies
$$
 \log(r(s+t)/r(s))\ge4\epsilon t/k-4 .
 \tag{7}
$$
To see this use the tangent projection $y$ of $u$ in the chart $u=e_a\sqrt{1-|y|^2}+y$, $|y|\le1/4$. The projected field has derivative $-\nabla_s^2h(e_a)$ at zero and its derivative has Lipschitz constant $Ck$ by (4), since the chart has uniformly bounded first three derivatives there. The $j$th block vanishes when $y_j=0$ by reflection. Integrating its derivative in that variable gives
$$
 (\log |y_j|)'\le-\gamma_j(2E/k+S'/(4k))+Ck|y|
$$
for nonzero blocks, and zero blocks stay zero. Thus $|y_j|\exp(\gamma_j S/(4k))$ decreases for $|y|\le c\epsilon/k^3$, since $\gamma_j\ge c/k$. Each multiplier lies between $1$ and $e$, so choosing $c_0$ small precludes exit. This argument allows either sign of $S'$. Chord distance is at most $2|y|$. Now $|h(u)-h_0|\le Ck|y|^2$ by (4), and integrating $-4h$ with (5) gives (7).

If one such cap has mass $M_0>0$ at $s$, entry into $E\le\epsilon$ takes at most a further
$$
 \frac{k}{4\epsilon}\{5+\log(4k/M_0)\}.
 \tag{8}
$$
Otherwise (7) would give more than $4k$ mass from those labels alone.

## Arbitrary initial mass

Take the first $s$ with $k/4\le S(s)\le4k$. Below this interval $S'\ge2kS$ and above it $S'\le-2S^2$. Integration gives
$$
 s\le C(1+\log_+(k/S_0))/k,\qquad
 \int_0^s(S+k)\,d\tau\le C(1+|\log(S_0/k)|)=:D_0 .
$$
For the upper range use $S\le-(\log S)'/2$. By (4) the angular field has Lipschitz constant $C(S+k)$ and fixes the axis. Also $|(\log r)'|\le C(S+k)$. Thus labels initially in the cap of radius $c\rho e^{-CD_0}$ land in the required cap with weights at least $S_0e^{-CD_0}$. A uniform cap of chord radius $0<r<1$ has probability at least $(cr)^d$. For $d\ge2$ integrate $\sin^{d-2}\theta$ from $r/2$ to $r$, using $\sin\theta\ge2\theta/\pi$ there and denominator at most $\pi$. For $d=1$ use probability $1/2$. Substitution in (8) proves (A) in normalized variables.

## A faster bound from a uniform start

Assume $d^{-B}\le S_0\le Bd$. Whenever $d\le C_B(k/\epsilon)^{C_B}$ for any fixed such polynomial, (A) already gives the asserted bound. We may therefore impose finitely many polynomial lower bounds on $d$, starting with $d\ge2k$. We shall obtain enough relative mass in the cap at
$$
 s=\log(\sqrt d/H)\ge1,\qquad H=L_B\sqrt k,
$$
where $L_B\ge2$ will be fixed below.

Set $p=|Pu|$, $p_0=|P\omega|$, $a=|u_1|$. Use ambient first derivatives, with endpoint values by continuity. The coordinate derivatives of $Q$ have the signs of the corresponding coordinates, allowing zero, by convexity of $J$ and invariance under each coordinate reflection. One can extend $J$ linearly past the endpoints to see this in the ambient space. Coordinate hyperplanes are invariant by uniqueness. The second moment formula and (1) give
$$
 0\le Q\le u^T\nabla Q\le CS(\alpha p^2/k+1/d),\qquad
 |Q_1|\le CS(\alpha p/k+\sqrt{\alpha/(kd)}).
 \tag{9}
$$
Indeed $q\arcsin q\le(1+\beta)q^2$ and for the last bound apply the Cauchy-Schwarz inequality to $v_1$ and $u^Tv$. Since $u'=(I-uu^T)\nabla(T-Q)$ and $\arcsin u_j/u_j\le1+\beta p^2$ for a nonzero teacher coordinate,
$$
 (\log |u_j|)'\le1+C f,\qquad |T-Q|\le C f,\qquad
 f=(1+S/k)p^2+S/d .
 \tag{10}
$$
The first bound holds for $\log p$ when defined, by averaging. Put $w(t)=\exp(4\int_0^t(T-Q)\,d\tau)$ along a label. The normalized measure $\nu$ is the image of the label probability weighted by $w/\mathbb E_\omega w$, since the other factor in $r$ is common.

By (3), $S\le4k$ after time one and $\int_0^1 S\le C_B(k+\log(2d))$. For $p_0\le d^{-1/4}$ we claim that throughout $0\le t\le s$,
$$
 p(t)\le Cp_0e^t,\qquad \int_0^t f\le C_B(1+\log_+(p_0e^t)).
 \tag{11}
$$
On the first unit interval temporarily impose $p\le4e p_0$. Then $\int f$ is at most
$C_B[d^{-1/2}(1+\log(2d)/k)+(k+\log(2d))/d]$,
as small as desired. Integration of (10) precludes first equality and yields $p(1)\le2e p_0$. Zero projections stay zero. From time one until $p_0e^t=c$ impose $p\le4p_0 e^t$. The integral of $f$ on this part is at most $40c^2+4ks/d$. Fix $c$ small and $d$ sufficiently large to make the error in the logarithm less than $\log 2$. This again closes the estimate, with $ep_0<c$ initially. Subsequently use $p\le1$ and the remaining duration at most $\log_+(p_0e^t/c)$. This proves (11). It follows that
$$
 w^{\pm1}\le C_B(1+p_0e^t)^{C_B},\qquad
 |u_j(t)|\le C_B|\omega_j|e^t(1+p_0e^t)^{C_B}\quad(j\le k).
 \tag{12}
$$

For other labels $w\le e^{4\beta t}\le d^{2\beta}$. Separating a Gaussian into radius and direction gives, for positive integers $l$,
$$
 \mathbb E p_0^{2l}=\prod_{j=0}^{l-1}\frac{k+2j}{d+2j},
$$
since the radial moments in dimension $n$ are $\prod_{j=0}^{l-1}(n+2j)$ by integration by parts. The exceptional weighted expectation is at most $C_l d^{2\beta} k^l d^{-l/2}\le d^{-2}$ for $l=20$, $d\ge C k^8$. On the set $p_0\le2\sqrt{k/d}$, of probability at least $3/4$, (12) gives $w\ge c_B$. Since $e^t\sqrt{k/d}\le1$, the moment formula bounds every fixed moment of $p_0e^t$ by a constant times the corresponding power of $e^t\sqrt{k/d}$, using higher even moments if needed. Apply (11) and (12) to obtain
$$
 c_B\le\mathbb E w\le C_B,\qquad
 \alpha(t)=\mathbb E(wp^2)/\mathbb E w\le C_B k e^{2t}/d .
 \tag{13}
$$
All constants so far are uniform for $H\ge2\sqrt k$ with $s\ge1$.

Consider the labels
$$
 Y/\sqrt d\le\omega_1\le2Y/\sqrt d,\qquad
 |(\omega_2,\ldots,\omega_k)|\le\eta/\sqrt d
$$
with $Y\ge H$, $0<\eta\le1$, $3Y/\sqrt d\le d^{-1/4}$ and $2Y/\sqrt d<1/2$. Here $a=u_1>0$. Put $D^2=p^2-a^2$ and $A=a/\sqrt{1-a^2}$. The axis is fixed, so these labels cannot reach it in finite time by backwards uniqueness. Equation (9) gives
$$
 (\log a)'\ge1-Cp^2-C(S/k)(\alpha p/a+\sqrt{\alpha k/d}/a).
 \tag{14}
$$
For a sharper estimate the teacher contributes $(1-a^2)\arcsin a-a\sum_{j=2}^k u_j\arcsin u_j$ to $a'$. The student contributes at least $-(1-a^2)Q_1$ by the coordinate signs. Dividing by $a(1-a^2)$ gives
$$
 (\log A)'\ge1-CD^2/(1-a^2)-C(S/k)(\alpha p/a+\sqrt{\alpha k/d}/a).
 \tag{15}
$$

Fix the constants in (12) and (13) first. Write $D\le K_B\eta e^t(1+3Y/H)^N/\sqrt d$ by (12), with $N$ depending only on $B$. We choose $L_B$ sufficiently large, then
$$
 Y=100H/\rho,\quad A_*=10/\rho,\qquad
 \eta=c_B\rho^2(1+3Y/H)^{-N-2}
$$
with $c_B$ sufficiently small, and finally increase the dimension threshold. To justify this order consider the interval from zero while
$Y e^t/(2\sqrt d)\le A\le A_*$. On it
$$
 D/a\le2K_B\eta(1+3Y/H)^N(1+A_*)/Y\le1,\qquad
 \sqrt{\alpha k/d}/a\le C_B k(1+A_*)/(Y\sqrt d).
$$
Hence $p/a\le2$. The three integrated errors in (15) are bounded respectively by
$$
 C_B(1+A_*^2)\eta^2(1+3Y/H)^{2N}/H^2,\quad
 C_B[(k+\log(2d))/d+k/H^2],\quad
 C_B k(1+A_*)(1+\log(2d))/(Y\sqrt d).
$$
The middle estimate integrates (13) separately before and after time one. The last uses $\int_0^s S/k\le C_B(1+\log(2d))$. The term $C_B k/H^2$ is made small by $L_B$ independently of $Y,\eta$. The first error is made small by $c_B$ and the remaining terms by $d$. Make the sum strictly less than $\log 2$. The lower barrier cannot be crossed, and $Y e^s/(2\sqrt d)=50/\rho>A_*$, so $A$ reaches $A_*$ by $s$.

On any subsequent interval with $A_*/2\le A\le A_*$ we have $a\ge1/2$, $p/a\le2$ and may replace the last integrated bound by $C_B\sqrt{k/d}(1+\log(2d))$. Again the sum is less than $\log 2$, ruling out a descent across this interval. Thus $A(s)\ge A_*/2$, giving chord distance $\sqrt{2(1-a)}\le1/A(s)\le\rho$.

The probability of these labels is at least
$$
 c\exp(-CY^2)(c\eta/\sqrt k)^{k-1}.
$$
Indeed before normalizing a standard Gaussian restrict the first coordinate to $[1.3Y,1.5Y]$, the remaining teacher coordinates in absolute value to $\eta/(2\sqrt k)$, and the complementary norm to $[0.9,1.1]\sqrt d$. The last event has probability at least $1/2$ by the mean $d-k$ and variance $2(d-k)$ of its square. The total norm lies between $0.9\sqrt d$ and $1.3\sqrt d$ for sufficiently large $d$, and integration of the independent densities gives the bound. The empty set of other teacher coordinates costs a factor one. By (12) the chosen weights $w(s)$ are at least $c_B(1+3Y/H)^{-C_B}$. Thus by (13) the relative cap mass is at least $\exp(-C_B(k/\epsilon)^{C_B})$.

If $S(s)<k/4$, wait for it to reach $k/4$. By (3) the wait costs at most $C_B\log(2d)/k$, since the lower boundary cannot be crossed downwards and $S_0\ge d^{-B}$. During the wait $h_0\le-k/2$, so (6) and the chart estimate give $(\log|y_j|)'\le-c$ for every nonzero block. The chord distance decreases with $|y|$. Also
$$
 (\log(r/S))'=4\left(\int h\,d\nu-h(u)\right)\ge-CS-Ck|y|^2
$$
by $T\le\beta$, $Q\ge0$ and the quadratic bound at the axis. Here $\int S\le1/8$ during the wait by $S'\ge2kS$, and $\int k|y|^2\le Ck\rho^2$. The relative mass therefore loses at most a constant factor. Now (8) gives the faster time bound. Every dimension restriction is polynomial in $k/\epsilon$, since $\rho^{-1},H,Y,\eta^{-1}$ are polynomially bounded and $\log(2d)\le C d^{1/4}$. Finally $\mathcal L=\lambda^2\mu^2 E$ on the continuum and $t=\tau/(\lambda^2\mu^2)$, proving both time bounds in Theorem I.

## Comparison at finite width

Write $\Theta$ for all finite parameters and $\mathcal A$ for the student map with components $\mathcal F(Z)$ and, in the ReLU case, $(\sum_i w_i+2b)/\mu$. The second target is $(V+2b_*)/\mu$. Write $\overline{\mathcal A}$ for the deterministic continuum student and $G$ for its normalized residual, with zero odd part. Let $\Upsilon$ start at the actual initialization and evolve by
$$
 \Upsilon'=-D\mathcal A(\Upsilon)^*G .
$$
Its linear coefficient is constant when present. Its rows $Y_i$ are independent since the forcing is deterministic. Each follows the continuum direction for its initial label, with squared length $r(\tau,\omega_i)U_i/m$ where $U_i$ is independent of the label and is one or a chi-square variable with $d$ degrees of freedom divided by $d$. Thus $\mathbb E U_i=1$, $\mathbb E U_i^2\le3$ and $\mathbb E\mathcal A(\Upsilon)=\overline{\mathcal A}$, including the odd component by antipodal symmetry.

For deterministic horizon $t$ in normalized time define
$$
 n=\begin{cases}k&d=k\ \text{or}\ d\ge2k,\\1&k<d<2k,\end{cases}
 \quad A_0=1+|S-k|+S/n,\qquad I=\int_0^t A_0\,d\tau ,
$$
where $S$ always refers to the continuum. We need an upper bound on the Hessian of $-|z|^2h(\widehat z)$. The second moment has norm at most $1/n$. Consequently $|h|\le CA_0$ by (1), and $|\nabla_s h|\le C(1+S/n)$ by testing the ambient gradients on unit vectors, using $|\arcsin q|\le(1+\beta)|q|$ and the Cauchy-Schwarz inequality. In the Hessian of $-Q$ discard the negative projected terms of (4), leaving at most $CS/n$ times the identity. For $T$ the positive terms with $|u_a|\le1/2$ sum to at most twice the identity by orthogonality on tangent vectors. At most four remaining terms each have norm at most one. Differentiating in the radial and tangential frame gives the Hessian of $|z|^2h(\widehat z)$ as
$$
 \begin{pmatrix}2h&(\nabla_s h)^T\\ \nabla_s h&2hI+\nabla_s^2h\end{pmatrix}.
$$
Thus the largest eigenvalue of the negative of this matrix is at most $CA_0$. Segment integration, splitting at zero where the gradient is continuous, gives the corresponding one-sided difference inequality for $-D\mathcal A(\cdot)^*G$. The odd component adds zero to this field.

Put $\Delta=\Theta-\Upsilon$, $D=\|\Delta\|$ and $N=\|\mathcal A(\Upsilon)-\overline{\mathcal A}\|$. We have
$$
 \|\mathcal A(\Theta)-\mathcal A(\Upsilon)-D\mathcal A(\Theta)\Delta\|
 \le C(\|Z\|^{1/2}D^{3/2}+D^2),\qquad
 \|D\mathcal A(\Theta)\|\le C(1+\|Z\|).
 \tag{16}
$$
Here and below matrix norms on row arrays are Frobenius norms. For the even component the row derivative on $v$ is
$|z|\operatorname{sign}(z^TX)X^T(I+uu^T)v/\mu$.
For directions at angle $\theta$ the difference of the signs times $X^Tv$ has norm at most $C\sqrt\theta |v|$. The discrepancy occupies planar wedges of probability $\theta/\pi$, independent of planar radius and orthogonal coordinates. The collinear cases follow directly. For a displacement $l$ of length at most $|z|/2$, the angle is at most $C|l|/|z|$, so the derivative changes by at most $C\sqrt{|z||l|}$. For larger displacements use $C|l|$ by the derivative size bound. The odd row derivative changes by at most $C|l|$ by normalization, and the linear coefficient contributes no remainder. Integrate along segments and use Hölder's inequality $\sum_i |z_i|^{1/2}|l_i|^{3/2}\le\|Z\|^{1/2}\|l\|^{3/2}$. This proves (16), including at zero.

Subtracting the two flows gives
$$
 \begin{aligned}
 (D^2)'/2&\le CA_0D^2-
 \langle D\mathcal A(\Theta)\Delta,\mathcal A(\Theta)-\overline{\mathcal A}\rangle\\
 &\le CA_0D^2+C(N^2+\|Z\|D^3+D^4).
 \end{aligned}
 \tag{17}
$$
Indeed the derivative in the pairing equals the output difference there up to an error of norm at most $N$ plus the remainder in (16). Complete the negative square. In particular this estimate retains the coupling through the trained linear coefficient.

As $r(\tau,\omega)\le S_0 e^{CI}$ for $\tau\le t$ by (2), independence and the row output norm bound $CrU_i/m$ give
$$
 \mathbb E\left[N(t)^2+\int_0^t N^2\,d\tau\right]
 \le C(1+t)S_0^2 e^{CI}/m.
 \tag{18}
$$
The centred cross terms vanish and the bounded second moments justify integration. Except on a set of probability at most $2/m$, $\sum_i U_i/m\le2$ by Chebyshev's inequality. On this event the initial normalized residual has norm at most $C(S_0+k)$, since the initial linear term cancels the odd target. Loss monotonicity and the even mean give $\sup_{\tau\le t}\|Z\|\le M=C\sqrt{S_0+k}$ for an absolute choice of $C$.

Until $D=1/(1+M)$ the last two powers in (17) are bounded by $CA_0 D^2$. Since $D(0)=0$, Gronwall's inequality gives $\sup D^2\le C e^{CI}\int_0^t N^2$ up to this stop. Hence for $0<\delta,\xi<1$,
$$
 m\ge C\xi^{-1}\delta^{-2}(1+M)^2(1+t)(1+S_0)^2e^{CI}
 \ \Longrightarrow\
 \mathbb P\{\|\mathcal A(\Theta(t))-\overline{\mathcal A}(t)\|>\delta\}\le\xi .
 \tag{19}
$$
Indeed by (18) and Markov's inequality we can require $N(t)\le\delta/2$ and $Ce^{CI}\int_0^t N^2\le c^2\delta^2/(1+M)^2$ outside probability $\xi/2$, reserving the other half for the mass event. Choose $c<1$ sufficiently small. Continuity excludes the stop and integrating the derivative bound on the final segment gives output difference from $\Upsilon$ at most $\delta/2$.

For $n=k$ the covariance estimate and (2) give
$|(\log S)'-4(k-S)|\le C(1+S/k)$.
Thus almost everywhere
$$
 (|\log(S/k)|)'\le-4|S-k|+C(1+S/k).
$$
Also $\int_0^t S\le4kt+C\log_+(S_0/k)$ by (3), integrating separately above $4k$. It follows that $I\le C(t+|\log(S_0/k)|)$ when $d=k$ or $d\ge2k$. When $k<d<2k$ use $I\le C(1+k)t+C\log_+(S_0/k)$.

Choose $t$ to be the deterministic first time $E\le\epsilon_0/8$. The faster bound and the initialization range give
$$
 I+t\le C_B\log(2d)+C_B k^{C_B},
$$
since in the middle range $\log(2d)\le\log(4k)$. Take $\delta=\sqrt{\epsilon_0}/2$. Increasing $C_B$ in (B) covers (19), including its polynomial factors. With probability at least $1-\xi$ the full normalized finite residual has norm at most $\sqrt{2\epsilon_0/8}+\delta=\sqrt{\epsilon_0}$. Its original loss is at most $\lambda^2\mu^2\epsilon_0/2$. We finish by proving the required local result.


## Local decay and convergence

In this section use original time. We give the local argument for orthonormal teachers. Write $\phi_v=|v^TX|$, $g=\sum_i\phi_{w_i}-\sum_a\phi_{e_a}$, $\delta=\|g\|_2$ and $L=\delta^2/2$. For the even calculation orient each nonzero row towards a nearest teacher line, breaking ties arbitrarily. Denote the resulting raw vector still by $w_i=r_i u_i$, its teacher index by $a(i)$, and put $c_i=u_i^Te_{a(i)}\ge0$, $s_i=\sqrt{1-c_i^2}$. Reversing a row changes the sign of its even gradient and preserves its norm. Omit zero rows.

First,
$$
 M_2=\sum_i r_i s_i^2\le10 k\delta .
 \tag{20}
$$
Indeed $H_4(x)=x^4-6x^2+3$ satisfies $\mathbb E H_4(X_1)^2=24$ and $\mathbb E H_4(X_1)|X_1|=-\mu$ by Gaussian moments. Conditional expectation given $u^TX$ sends $H_4(e_a^TX)$ to $u_a^4H_4(u^TX)$ by expanding the fourth power with independent Gaussian noise. Thus pairing $g$ with $(1+\sum_a H_4(e_a^TX))/\mu$ gives $\sum_i r_i(1-\sum_a u_{ia}^4)$, since each teacher pairs to zero. This dominates $M_2$ by $\sum_a u_{ia}^4\le c_i^2$, and the test norm is at most $10k$.

For $0<h\le1/2$ we also have
$$
 \sum_{s_i\le h} r_i s_i^2\le 2^{22} k\sqrt h\,\delta .
 \tag{21}
$$
Fix $a$, write $X=xe_a+Y$ with independent components and average $g$ over $Y$. The resulting function of $x$ has Gaussian norm at most $\delta$. For $0<t\le h$ pair it in Lebesgue measure with $t^{-2}\chi''(x/t)$, where $\chi(y)=16(y-1)^2(2-y)^2$ on $[1,2]$ and zero elsewhere. The pairing is bounded in absolute value by $80\delta t^{-3/2}$ by the Cauchy-Schwarz inequality, since $|\chi''|\le32$ almost everywhere and the Gaussian density on $[0,1]$ exceeds $1/5$. All teachers are affine on this interval of integration for fixed $Y$ by orthogonality. The bump and its derivative vanish at both ends. Two integrations by parts across each student kink give nonnegative contributions
$$
 2r_i|c|\,\mathbb E_Y\chi(-u_i^TY/(tc)),\qquad c=u_i^Te_a\ne0,
$$
and zero for $c=0$. Finite first moments justify averaging. For $a(i)=a$, $t/2<s_i\le t$, one has $c\ge\sqrt3/2$ and the argument has standard deviation in $[1/2,2]$. It lies in $[5/4,7/4]$ with probability at least $\exp(-49/8)/(4\sqrt{2\pi})>1/5000$ by the density bound. There $\chi\ge9/16$. The shell mass in this group is therefore at most $10^6\delta t^{-3/2}$. Multiply by $t^2$ and sum over $t=h2^{-j}$ for $j\ge0$ and all groups, using $\sum_j2^{-j/2}<4$. This proves (21).

Put $B_a=\sum_{a(i)=a}w_i-e_a$ and $f=\sum_a\operatorname{sign}(e_a^TX)B_a^TX$. Then $g-f\ge0$ and its mean is $\mu\sum_i r_i(1-c_i)\le\mu M_2$ by Gaussian conditioning. Consequently $\|f\|_1\le\delta+\mu M_2$. To recover a row write $B_a=l e_a+v$, $v\perp e_a$. For fixed $Y$ as above,
$$
 f=C(Y)+xD(Y)+l|x|+\operatorname{sign}(x)v^TY
$$
almost everywhere, since other teacher signs are independent of $x$. Pair on $[-1,1]$ in Lebesgue measure with $\operatorname{sign}(x)-3x/2$ and $|x|-1/2$. Both are bounded by one and annihilate $1,x$. The pairings are $v^TY/2$ and $l/6$ by direct integration. Take absolute values before averaging and use the density lower bound $1/5$. Thus $\|f\|_1\ge\mu|v|/10$ and $\|f\|_1\ge|l|/30$. In particular
$$
 \|B\|\le2^{10}k^{3/2}\delta,\qquad
 g(X)\ge-\sum_a|B_a^TX| .
 \tag{22}
$$

Take $h=2^{-72}k^{-6}$ and assume $\delta\le2^{-152}k^{-13}$. Keep the rows with $s_i\le h$ in each group and write $R_a$ for their mass. The other rows have total mass at most $M_2/h^2$. Projecting $B_a$ on $e_a$ gives
$$
 |R_a-1|\le |B_a|+M_2+M_2/h^2\le D_0\delta,\qquad D_0=2^{150}k^{13}.
$$
Hence $R_a\ge1/2$. Put $w_i'=r_i e_a/R_a$ on the retained rows in group $a$ and zero elsewhere. These raw rows give a fit. Splitting the difference at $r_i e_a$ and using $|u_i-e_a|^2\le2s_i^2$ gives
$$
 \sum_i |w_i-w_i'|^2/r_i
 \le (h^{-2}+4)M_2+2\sum_a(R_a-1)^2/R_a
 \le 2^{153} k^{14}\delta ,
 \tag{23}
$$
since $|R_a-1|\le R_a$.

The derivative of the even student in the raw directions $w_i-w_i'$ is $g+Q_0$, where
$$
 Q_0=\sum_{\rm kept}(r_i/R_{a(i)})q_i,\qquad
 q_i=\phi_{e_{a(i)}}-\operatorname{sign}(u_i^TX)e_{a(i)}^TX\ge0 .
$$
Conditioning on $u_i^TX$ gives $\mathbb E q_i=\mu(1-c_i)$. Thus $\mathbb E Q_0\le 2^{23}k\sqrt h\,\delta$ by (21). For each $q_i$,
$\mathbb E[|v^TX|q_i]\le3|v|\mathbb E q_i$.
Indeed its dependence is on a projection of dimension one or two. The independent perpendicular part costs at most $\mu|v|\mathbb E q_i$. In the projection, homogeneity and independence of radius and direction give the ratio of the second radial moment to the first, $1/\mu$ or $2\mu$, both at most two. It follows from (22) that
$$
 \mathbb E[g Q_0]\ge-3\sqrt k\|B\|\mathbb E Q_0\ge-\delta^2/2 .
$$
Write $d_i$ for the raw gradient of $L$. Since the row derivative of $w$ has least singular value at least $\sqrt{r_i}$,
$$
 \|\nabla_Z L\|(2^{153}k^{14}\delta)^{1/2}
 \ge \sum_i\langle d_i,w_i-w_i'\rangle
 =\delta^2+\mathbb E[gQ_0]\ge\delta^2/2
$$
by the weighted Cauchy-Schwarz inequality and (23). This yields $\|\nabla_Z L\|\ge 2^{-78} k^{-7}L^{3/4}$, also at zero.

For ReLU restore the actual row signs and put $\zeta=b-b_*+(\sum_i w_i-V)/2$. Then $\mathcal L=L/4+|\zeta|^2/2$. In either model $\mathcal L\le\epsilon_0$ implies $\delta\le\sqrt{8\epsilon_0}\le2^{-152}k^{-13}$ and the mean gives $S\le k+\delta/\mu\le k+1$. In the ReLU case the linear gradient is $\zeta$, and the odd row gradient is $\sqrt{r_i}(I+u_i u_i^T)\zeta/2$. Thus
$$
 |\zeta|\le\|\nabla\mathcal L\|,\qquad
 \|\nabla_Z L\|/4\le(1+\sqrt S)\|\nabla\mathcal L\|.
$$
Since $|\zeta|\le1$, we have $\mathcal L^{3/4}\le L^{3/4}+|\zeta|$. Combining the estimates gives, in both models,
$$
 \|\nabla\mathcal L\|\ge c_{\rm loc}\mathcal L^{3/4}.
$$
The derivative of the loss is the negative squared gradient norm, so integration gives (C). Integrating the derivative of $\mathcal L^{1/4}$ bounds the remaining path length by $4\mathcal L^{1/4}/c_{\rm loc}$ until zero loss or infinite time. A zero loss is stationary. Completeness and continuity now give convergence to a fit, proving Theorem II.

For the continuum fix any $S_0>0$. At each fixed finite time (19) gives convergence in probability of finite losses to the continuum value as $m\to\infty$. This holds jointly at any two fixed times by a union bound. If the continuum starts the comparison strictly below $\epsilon_0$, the finite inequality (C) therefore passes to the limit by continuity, including at zero. At equality the continuum loss decreases strictly. Indeed the time dependent angular field is Lipschitz on each bounded time interval, so solving backwards gives a surjective characteristic map. Positive continuous weights give full support. Vanishing dissipation in (2) would imply $h=0$ everywhere, hence $E=0$ by (2). Apply the strict sublevel result at times decreasing to the equality time. This proves (C) and completes Theorem I.
