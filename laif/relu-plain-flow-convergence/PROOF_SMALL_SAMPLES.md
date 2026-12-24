# Finite samples and full batch gradient descent at nearly logarithmic rank

**Overview.** We compare all perturbed paths with a single evolution of the even part of the output. At the lower ranks we sample a deterministic distribution of rows. Near the upper endpoint the amplification of sampling error could be too large. There we compare directly with the exact finite flow. A bound on the time until every teacher line has acquired a fixed amount of mass keeps the integrated curvature along that flow logarithmic in the dimension. The comparison uses the whole residual, so it allows opposite rows to separate. Once the loss is small, a gradient inequality controls it on a full time interval. A uniform estimate for Gaussian observations then covers both empirical flows and the linear interpolation of gradient descent.

## 1. Statement

**Theorem 1.** Consider orthonormal teachers and the activations $|x|$ and ReLU.
Fix $B_0\ge1$ and $0<c_-\le c_+<\infty$. For every sufficiently large fixed $P$ depending only on these bounds, take
$$
 m=\lceil d^P\rceil,\qquad D=\log m,\qquad
 (\log d)(\log\log d)^{110}\le k\le D^2,\qquad H=\log k . \tag{1}
$$
Logarithms are natural and the rank $k$ is an integer. Fix deterministic orthonormal vectors $e_1,\ldots,e_k$ in $\mathbb R^d$, any deterministic list $\omega_i\in[c_-,c_+]$ including repetitions, a deterministic $d^{-B_0}\le S_0\le B_0d$ and any deterministic $b_*\in\mathbb R^d$. Take independent $y_j\sim N(0,S_0 I_d/(md))$ for $1\le j\le m$. Write $x_+=\max(x,0)$. For student parameters $\Theta$ the student, teacher and initial rows are
$$
\begin{array}{c|c|c}
 f_\Theta(X)&f_*(X)&\text{initial rows}\\ \hline
 \sum_{j=1}^m |z_j|\,|z_j^TX| & \sum_{i=1}^k\omega_i|e_i^TX| & z_j=y_j\\
 b^TX+\sum_{j=1}^{2m}|z_j|(z_j^TX)_+ &
 b_*^TX+\sum_{i=1}^k\omega_i(e_i^TX)_+ & z_j=-z_{m+j}=y_j/\sqrt2\quad(j\le m).
\end{array} \tag{2}
$$
For ReLU start $b$ at $b_{\rm in}=b_*+\frac12\sum_i\omega_i e_i$. Train all parameters freely in the Euclidean metric. Write $L=\frac12\mathbb E(f_\Theta(X)-f_*(X))^2$ for $X\sim N(0,I_d)$. Independently of initialization draw an infinite sequence of independent copies of $X$ with noiseless teacher outputs. Let $L_n$ be half the mean squared error on the first $n$ observations, kept fixed during a run. A dot denotes differentiation in physical time $s$.

Let $\mathcal D_n$ be the set of gradients of the empirical formula allowing separate slope choices at zero for every observation and row, in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. A whole zero row has derivative zero. We consider two empirical inclusions, $\dot\Theta\in-\mathcal D_n$ and the inclusion obtained by replacing $\mathcal D_n$ by the closed convex hull of limiting gradients of $L_n$ at differentiability points approaching $\Theta$. An empirical flow is a locally absolutely continuous path satisfying either inclusion almost everywhere. A full batch step of size $h$ subtracts $h g_n$ for any $g_n\in\mathcal D_n$.

For each fixed $A>0$ there are positive fixed exponents $T,H_{\rm err},C_{\rm emp}$ depending only on the data bounds, $P$ and $A$ with the following properties.

1. On one initialization event of probability $1-o(1)$, every absolutely continuous path of either model from (2) with the specified linear start when present, on $[0,d^T]$ satisfying almost everywhere
$$
 \dot\Theta=-\nabla L+\mathfrak e,\qquad
 |\mathfrak e_j|\le d^{-H_{\rm err}}|z_j|,\qquad
 |\mathfrak e_b|\le d^{-H_{\rm err}}\quad\text{when present}, \tag{3}
$$
has $L\le d^{-A}$ throughout $[d^T-1,d^T]$. It reaches $L\le 2^{-584}k^{-110}$ for absolute values or one quarter of this bound for ReLU within $O(\log d+k^{100})$ time. Errors may depend on the path and separate the pairs. The exact population flows, with zero error, converge in parameters to functions agreeing with the teachers everywhere.
2. With joint probability $1-o(1)$, simultaneously for both models and every integer $n\ge\lceil d^{C_{\rm emp}}\rceil$, all empirical flows from (2) with the specified linear start when present have $L\le d^{-A}$ at $d^T$. Every full batch run from the same initialization with $h=d^{-C_{\rm emp}}$ has this population accuracy at index $\lfloor d^{C_{\rm emp}+T}\rfloor$, counting the initial point as index zero. For every finite sample of positive size both inclusions admit global solutions and allow continuation at finite endpoints. A prescribed single-valued slope flow is covered whenever it exists.

For fixed $P,A$ the supremum of failure probabilities over the stated deterministic choices, including the rank, tends to zero as $d\to\infty$. Events may depend on those choices. Both models use the same draws. The lower bound on $P$ is independent of $k$ and $A$.

## 2. Units and regularity

Use Euclidean lengths, the Frobenius norm on row arrays and the corresponding product norm on parameters. Sums over $i$ run over the teachers and sums over $j$ over the student rows unless otherwise specified. Use the Gaussian $L^2$ norm on scalar outputs and the Hilbert sum norm when a vector component is included. Operator norms are induced by these norms. The letters $C,c$ denote positive bounds which may change and depend only on the data bounds and previously fixed constants. Omit the linear parameter and odd component throughout for absolute values.

Put $\mu=\sqrt{2/\pi}$, $\ell=1$ for absolute values and $\ell=1/2$ for ReLU, $a_*=\min_i\omega_i$, $a_i=\omega_i/a_*$ and $R=c_+/c_-$. Thus $1\le a_i\le R$. For unit $u$ put $\psi_u=|u^TX|/\mu$. Write $\widehat z=z/|z|$ for $z\ne0$, with terms weighted by zero length omitted. Define $\theta=(Z,\xi_b)$ by $Z_j=z_j/\sqrt{a_*}$ and $\xi_b=(b-b_{\rm in})/\sqrt{a_*}$. Set
$$
 \mathcal A(\theta)=\left(\sum_j |Z_j|^2\psi_{\widehat Z_j},
 \frac{\sum_j |Z_j|Z_j+2\xi_b/\sqrt{a_*}}{\mu}\right),\qquad
 \mathcal A_*=\left(\sum_i a_i\psi_{e_i},0\right). \tag{4}
$$
Denote a differential by $\mathrm d$ and its adjoint by a superscript $*$.

**Lemma 2 (row derivatives and exact motion).** The output map is continuously differentiable. For normalized parameter arrays $\theta,Y$ let $\Delta=\theta-Y$ and $x=\|\Delta\|$. Then
$$
 \begin{aligned}
 \|\mathrm d\mathcal A(\theta)\|&\le C(1+\|Z\|),\\
 \|\mathcal A(\theta)-\mathcal A(Y)-\mathrm d\mathcal A(\theta)\Delta\|
 &\le C(\|Z\|^{1/2}x^{3/2}+x^2).
 \end{aligned} \tag{5}
$$
With a prime denoting differentiation in normalized time $t$, (3) becomes
$$
 \begin{aligned}
 L&=\tfrac12\ell^2\mu^2a_*^2\|\mathcal A-\mathcal A_*\|^2,\qquad
 t=\ell^2\mu^2a_*s,\\
 \theta'&=-\mathrm d\mathcal A(\theta)^*(\mathcal A(\theta)-\mathcal A_*)+E,
 \qquad E=\mathfrak e/(\ell^2\mu^2 a_*^{3/2}).
 \end{aligned} \tag{6}
$$
The exact flows exist uniquely for all forward times. In normalized time the exact ReLU rows are the exact absolute rows multiplied by $\pm1/\sqrt2$ and $\xi_b=0$.

**Proof.** The even feature of a normalized row $Z_j$ is $|Z_j|\,|Z_j^TX|/\mu$. For $Z_j\ne0$ its derivative along a unit vector $w$ is
$$
 \mu^{-1}\big[(\widehat{Z_j}^Tw)|Z_j^TX|+|Z_j|\operatorname{sign}(Z_j^TX)w^TX\big]. \tag{7}
$$
Indeed the pointwise remainder divided by displacement length tends to zero off a Gaussian null hyperplane and is bounded locally by $C(1+|Z_j|)|X|$. Apply dominated convergence to its square. The derivative norm is at most $C|Z_j|$, and the feature norm is $|Z_j|^2/\mu$, giving derivative zero at zero.

For any nonzero vectors $z,\tilde z$ one has
$$
 |z-\tilde z|^2=(|z|-|\tilde z|)^2+|z||\tilde z|\,|\widehat z-\widehat{\tilde z}|^2 . \tag{8}
$$
For a displacement $v$ from $z=Z_j$ to $\tilde z=z+v$, $|v|<|z|/2$, changes of lengths and directions in (7) cost $C|v|$ in operator norm. A sign change occurs on planar wedges of angular fraction equal to the angle divided by $\pi$, at most half the chord and hence $O(|v|/|z|)$. The second moment of $w^TX$ restricted to these wedges is at most a constant times their fraction. Indeed the squared planar projection is bounded by the squared planar radius of mean two, independent of angle, and the orthogonal projection is independent of the plane. Collinear directions in this case coincide. Thus the derivative change costs at most $C(|v|+\sqrt{|z||v|})$. For larger displacements the two derivative sizes suffice. The derivative of $|z|z$ is $|z|(I+\widehat z\widehat z^T)$, Lipschitz through zero by (8), and the offset is linear. Integrate along the row segments and use
$\sum_j |Z_j|^{1/2}|\Delta_j|^{3/2}\le\|Z\|^{1/2}x^{3/2}$.
Summing the derivative bounds by Cauchy-Schwarz proves (5).

For ReLU use $v_+=(|v|+v)/2$. The linear part of the residual has coefficient
$\zeta=b-b_{\rm in}+\frac12\sum_j|z_j|z_j$.
Thus for residual components $(r_e,r_o)=\mathcal A-\mathcal A_*$ the physical residual is $\ell\mu a_*(r_e+r_o^TX)$. Parity gives orthogonality and the Gaussian linear map is an isometry. This proves the loss identity. Each parameter scales by the same $\sqrt{a_*}$, giving physical gradient $\ell^2\mu^2a_*^{3/2}\mathrm d\mathcal A^*(\mathcal A-\mathcal A_*)$ and hence (6).

For local Lipschitz continuity of the even loss gradient use the kernel of `PROOF_LISTS_SMALL.md` Lemma 2, (F4) and (F5a). For unit vectors $u,w$ put $q=u^Tw$. The kernel is
$$
 \langle\psi_u,\psi_w\rangle=1+J(q),\qquad J(q)=\sqrt{1-q^2}+q\arcsin q-1 . \tag{9}
$$
The value and spherical gradient in $u$ are bounded and Lipschitz in both directions. Indeed $\arcsin q$ is $\pi/2$ minus spherical distance, which is bounded by $\pi/2$ times the chord between its arguments. The gradient is $\arcsin(q)(w-qu)$. Each source direction carries squared length, and the row gradient at the test direction carries one factor of length by differentiating $|z|^2$ times the kernel evaluated at $\widehat z$. Thus (8) gives local Lipschitz continuity even at zero rows, by paying the smaller length for a direction change. The odd part has locally Lipschitz gradient by the derivative formula above. This proves local existence and uniqueness. Along exact solutions $L$ decreases, and the residual mean $\ell\mu(\sum_j|z_j|^2-\sum_i\omega_i)$ bounds total squared length on each sublevel. Also $|\zeta|\le\sqrt{2L}$, bounding the offset there. This gives global continuation.

At fixed even residual the row gradient is odd and positively homogeneous of degree one. The proposed pairs reproduce the even output, cancel in the odd component and have the indicated scaled velocities. Substitution in (6) and uniqueness prove the assertion. The exact ReLU loss at the corresponding time is divided by four and the physical time multiplied by four. $\square$

**Lemma 3 (bounds on prefixes).** Write $S_z=\sum_j|z_j|^2$. On any available prefix of (3),
$$
 S_z+|b-b_{\rm in}|\le C(k+\sqrt L),\qquad
 \dot L\le-\tfrac12\|\nabla L\|^2+\tfrac12d^{-2H_{\rm err}}(S_z+1). \tag{10}
$$
If $2H_{\rm err}>T+5$, on an initialization event of probability at least $1-2/(md)$, every such prefix through physical time at most $d^T$ satisfies
$$
 S_z+|b-b_{\rm in}|\le Cd,\qquad \|Z\|\le C\sqrt d,\qquad
 \|E\|\le C d^{1/2-H_{\rm err}} . \tag{11}
$$

**Proof.** Use the residual mean and, for ReLU, the bound on $|\zeta|$ in Lemma 2, with $|b-b_{\rm in}|\le|\zeta|+S_z/2$. Pair (3) with the gradient and bound $2\langle\nabla L,\mathfrak e\rangle$ by $\|\nabla L\|^2+\|\mathfrak e\|^2$. Initially $S_z/S_0$ in both models is the same average of $m$ independent $\chi_d^2/d$ variables, with mean one and variance $2/(md)$ for the average. Take the event $S_z(0)\le2S_0$. Then $L(0)\le Cd^2$ by (4) and (6). Up to a first increase by one above $L(0)$ the first bound of (10) is $O(d)$, so the possible rise is $O(d^{T+1-2H_{\rm err}})=o(1)$. This excludes contact and proves (11) by (6). $\square$

## 3. Comparison with a prescribed residual

Let $\overline{\mathcal A}(t)$ be a reference output with even part a finite positive mass integral of $\psi_u$ and odd part zero. Set $R_t=\overline{\mathcal A}(t)-\mathcal A_*$. On $[0,t_*]$ let $Y$ start at $\theta(0)$ and solve $Y'=-\mathrm d\mathcal A(Y)^*R_t$. Define
$$
 N(t)=\|\mathcal A(Y)-\overline{\mathcal A}\|,\qquad
 \mathcal V_t(u)=\langle (R_t)_e,\psi_u\rangle . \tag{12}
$$
Write $\nabla_S,\nabla_S^2$ for the spherical gradient and Hessian. For a twice continuously differentiable potential $V$ put
$\|V\|_{(2)}=\sup_u(|V(u)|+|\nabla_S V(u)|+\|\nabla_S^2 V(u)\|)$.
Set $G(t)=4\|\mathcal V_t\|_{(2)}$. These derivatives exist by (9) and `PROOF_LISTS_SMALL.md` (F5a). In both uses the reference evolves continuously with finite mass bounded on the time interval.

**Lemma 4 (distance estimate).** Suppose $t_*\le d$ and the corresponding physical time is at most $d^T$. On (11) stop $x=\|\theta-Y\|$ at its first contact with $d^{-4}$ or at $t_*$ if earlier. Then
$$
 \sup_{\rm stopped} x^2\le C\exp\left(2\int_0^{t_*}G(t)\,dt\right)
 \left(\int_0^{t_*}N(t)^2\,dt+d^{3-2H_{\rm err}}\right). \tag{13}
$$
If the right side is below $d^{-8}$, the endpoint output differs from $\overline{\mathcal A}(t_*)$ by at most $N(t_*)+C\sqrt d\,\sup x$.

**Proof.** With $R_t$ fixed, the row field is the negative gradient of $|z|^2\mathcal V_t(\widehat z)$ and the offset field vanishes. In the radial and tangent splitting the Hessian of $|z|^2\mathcal V_t(\widehat z)$ is
$$
 \begin{pmatrix}
 2\mathcal V_t&(\nabla_S\mathcal V_t)^T\\
 \nabla_S\mathcal V_t&2\mathcal V_t I+\nabla_S^2\mathcal V_t
 \end{pmatrix}. \tag{14}
$$
This follows by differentiating $|z|(2\mathcal V_t\widehat z+\nabla_S\mathcal V_t)$ as in `PROOF_LISTS_SMALL.md` (27a). Integrate on each row segment, splitting at zero since the gradient tends to zero there. A constant zero segment contributes zero. The pairing of the prescribed field difference with $\Delta$ is therefore at most $Gx^2$.

Insert the prescribed field at $\theta$ in (6). In the derivative of $x^2/2$ the other terms are $\langle E,\Delta\rangle-\langle V_1,V_2\rangle$, where
$V_1=\mathrm d\mathcal A(\theta)\Delta$ and $V_2=\mathcal A(\theta)-\overline{\mathcal A}$.
Both include the full odd component when present. Since $-2\langle V_1,V_2\rangle\le\|V_1-V_2\|^2$, (5) and (11) give
$$
 (x^2)'\le [2G+(1+t_*)^{-1}+C(\sqrt d\,x+x^2)]x^2
       +CN^2+C(1+t_*)d^{1-2H_{\rm err}} . \tag{15}
$$
Here $2x\|E\|\le x^2/(1+t_*)+(1+t_*)\|E\|^2$. The integral of the bracket apart from $2G$ is at most $1+Cd(\sqrt d\,d^{-4}+d^{-8})\le2$. Integrating with the scalar integrating factor from $x(0)=0$ proves (13), extending the nonnegative integrals to the whole reference. If contact is excluded, the segment at the endpoint has row norm at most $C\sqrt d+x$ by (11). Integrate the derivative bound in (5) along it and add $N(t_*)$. $\square$

## 4. Sampling the continuum

Put $U=\log d+\sqrt k$.

**Lemma 5 (lower ranks).** There is $K\ge1$ depending only on the data bounds such that, for fixed $P$ in (1), a deterministic reference and endpoint satisfy
$$
 t_*\le1+2C_T U+k^{100},\qquad \|R_{t_*}\|\le C H k^{-99},\qquad
 \int_0^{t_*}G(t)\,dt\le C U . \tag{16}
$$
Here $C_T$ and the curvature constant are independent of $P$. Suppose $T>101$ and $2H_{\rm err}>T+5$. On the event of Lemma 3, apart from a further exceptional set of probability at most $1/d$, we have
$$
 \sup_{\rm stopped}x^2+N(t_*)^2\le e^{KU}(e^{-D}+d^{-2H_{\rm err}}) . \tag{17}
$$

**Proof.** Use the true continuum of `PROOF_LISTS_SMALL.md` Lemmas A1, A10 and A11. Its initial directions are uniform on the sphere and squared lengths are $S_0/a_*$. The entire distribution follows its own field, including labels removed from auxiliary sets. Take its integral output with zero odd part. The time in (6) for the absolute model agrees with the units of `PROOF_LISTS_SMALL.md` Lemma 2, (F4). Its (A0c) gives the time scale $C_T U$ after the initial unit. Lemma A11 gives a deterministic endpoint within $2C_T U+k^{100}$ of that unit, with the stated norm by averaging `PROOF_LISTS_SMALL.md` (25) on the last interval. Equation (27) of `PROOF_LISTS_SMALL.md` in the proof of Lemma A12 bounds the integral of the global potential and its first two spherical derivatives through that endpoint. Its proof uses Lemma A1 before reset, the moment bounds during learning and (25) and (26) of that file on the extension. It is independent of the width condition for the finite sample conclusion of Lemma A12.

These estimates hold at or above the lower endpoint in (1) for $k\le C_0(\log d)^2$ with any fixed $C_0$. In particular the coefficient in `PROOF_LISTS_SMALL.md` (27) is independent of $C_0$. For the time scale in (A0c), eventually $H\le3\log\log d$ and
$$
 \frac{k}{U}\ge\tfrac12\min(k/\log d,\sqrt k)\ge c H^{110}. \tag{18}
$$
Thus the required $2C_T U\le k/H^{105}$ holds for each fixed $C_T$ of the continuum argument. Take $C_0=(P+1)^2$. The onset can depend on $P$. This gives (16) and $t_*\le d$ eventually.

For each $y_j$ take its direction and $\rho_j=m|y_j|^2/S_0$. The directions are independent and uniform, independent of the radial factors, which are independent with law $\chi_d^2/d$. In $Y$ multiply the transported continuum row for this direction by $\sqrt{\rho_j/m}$. For ReLU take its two copies with further factors $\pm1/\sqrt2$ and set $\xi_b=0$. Homogeneity as in Lemma 2 gives the prescribed equation and the same start as $\theta$. The two copies form one draw. Their even contributions sum to that of the original row and their odd contributions cancel.

The derivative of the logarithm of the squared length of an unscaled row is $-4\mathcal V_t(u)$ by the radial gradient formula in Lemma 4. Its squared length is bounded by $(S_0/a_*)\exp(4\int_0^{t_*}\sup|\mathcal V_t|\,dt)\le e^{CU}$. The sampled output is an average of independent even features weighted by $\rho_j$ with mean equal to the reference, since $\mathbb E\rho_j=1$. The second moment of each summand before averaging is at most $3e^{2CU}/\mu^2$ since $\mathbb E\rho_j^2=1+2/d$ and $\|\psi_u\|=1/\mu$. Centred cross terms vanish. Integrating the second moment and including the deterministic endpoint gives
$$
 \mathbb E\left[N(t_*)^2+\int_0^{t_*}N(t)^2\,dt\right]
 \le C(1+t_*)e^{CU}/m . \tag{19}
$$
Markov's inequality with factor $d$ and (13) give (17), absorbing fixed constants and powers of $d$ using $U\ge\log d$. This choice of $K$ uses no bound depending on $P$. $\square$

Set
$$
 M=K+20,\qquad \eta=1/(4M^2),\qquad P\ge2M . \tag{20}
$$
For $k\le\eta D^2$, $MU\le MD/P+M\sqrt\eta D\le D$. Also $U\le(P+2)\log d$ eventually. Thus if $2H_{\rm err}>K(P+2)+20$, the two terms in (17) are each at most $d^{-20}$. This excludes contact and the endpoint output error is $O(d^{-19/2})=o(k^{-100})$ by Lemma 4.

## 5. Curvature of the exact finite flow

**Lemma 6 (two estimates for potentials).** For a positive direction measure $\nu$ of finite mass put $Q=\int ww^T\,d\nu(w)$. Then
$$
 \left\|\int J(\,\cdot\,^Tw)\,d\nu(w)\right\|_{(2)}
 \le C\|Q\| . \tag{21}
$$
For two even outputs that are positive mass integrals of $\psi_w$, let $\epsilon$ be their Gaussian $L^2$ distance and $K_m\ge1$ an upper bound on the sum of their masses. If their potentials against the same target are $V,\widetilde V$, then
$$
 \|V-\widetilde V\|_{(2)}\le C(\epsilon+\sqrt{K_m\epsilon}). \tag{22}
$$

**Proof.** In (9), $|J(q)|\le Cq^2$ and $|J'(q)|\le C|q|$. The value is bounded by $Cu^TQu$ and the derivative on a unit tangent $\xi$ by $C\sqrt{u^TQu\,\xi^TQ\xi}$. The second derivative on the great circle with this initial tangent is
$$
 \frac{(\xi^Tw)^2}{\sqrt{1-q^2}}-q\arcsin q,\qquad q=u^Tw . \tag{23}
$$
Indeed $q''=-q$ along the circle. The quotient tends to zero at the poles since $(\xi^Tw)^2\le1-q^2$, giving the continuous second derivative there. For $|q|\le1/2$ bound the quotient by $2(\xi^Tw)^2$, and otherwise by one on a set of mass at most $4u^TQu$. The other term costs $Cq^2$. This proves (21) by the quadratic form characterization of the symmetric Hessian norm.

The potential difference and its tangent derivatives are bounded by $C\epsilon$ by testing with $\psi_u$ and $\operatorname{sign}(u^TX)\xi^TX/\mu$. Along a unit speed great circle (23) is Lipschitz with universal constant. Indeed its quotient is the tangent quadratic form of $vv^T/|v|$ for $v=w-qu$. This matrix is Lipschitz through zero by (8), and $v$ and the tangent have bounded speed. The other term uses the spherical distance formula for $\arcsin q$. The second derivative of the difference therefore has Lipschitz constant $CK_m$. The difference quotient of its first derivative over length $r\le1$ bounds the initial second derivative in modulus by $C(\epsilon/r+K_m r)$. Take $r=\min(1,\sqrt{\epsilon/K_m})$ for $\epsilon>0$. For $\epsilon=0$ the two potentials coincide. This proves (22). $\square$

**Lemma 7 (upper ranks).** Fix $\eta$ as in (20) and take $P$ sufficiently large in terms of $\eta$ and the data bounds. Suppose $\eta D^2\le k\le D^2$. Use the exact finite flow as $Y$ and set $\overline{\mathcal A}=\mathcal A(Y)$. With probability $1-o(1)$ there is an endpoint, possibly random, with
$$
 N\equiv0,\qquad t_*\le C_{\eta,P}\log d+k^{100}\le d,\qquad
 \|R_{t_*}\|\le Ck^{-99},\qquad \int_0^{t_*}G(t)\,dt\le C_{\eta,P}\log d . \tag{24}
$$

**Proof.** By Lemma 2 it suffices to study the exact absolute flow. Use the joint event in the proof of `PROOF_LISTS_SMALL.md` Proposition B1, with its lower factor $\eta_{\rm low}=\eta$. Its range (B1) includes this entire interval since $D^2<D^{2.99}$ eventually. The B and F labels below refer to `PROOF_LISTS_SMALL.md`. Unprefixed equation numbers refer to the present proof. The normalized initial rows are exactly those of Lemma B6, since $\sqrt{md/S_0}\,y_j$ are independent standard Gaussian vectors. We use the intermediate estimates of Lemmas B6, B7, B18 and B19 to control the curvature of this finite flow.

The auxiliary output used in those lemmas consists of a background integral of $\psi_w$ and masses $p_i$ at the teacher lines, called poles. The positive background measure $\nu$ weights directions by squared length and is invariant under coordinate reflections in a completed teacher frame and permutations of the complementary coordinates. This follows from the symmetric restrictions and evolution of Lemmas B6 and B7. Write $\mathbb S^{d-1}$ for the unit sphere. For the moments of (F6) put
$$
 \begin{aligned}
 B_i&=\int(e_i^Tw)^2\,d\nu(w),\qquad B=\sum_i B_i,\qquad
 c_o=\frac{\nu(\mathbb S^{d-1})-B}{d-k},\\
 S&=\nu(\mathbb S^{d-1})+\sum_i p_i,\qquad
 \Lambda=2\left(\sum_i a_i-S\right).
 \end{aligned} \tag{25}
$$
In (1) we have $k<d$ eventually. The symbols $B_i$ and $\Lambda$ denote respectively $b_i$ and $l$ of (F6). Let $\mathcal H$ be the inner product of the auxiliary output minus the target with $\psi_u$, as a function of $u$. Its constant kernel contribution is $-\Lambda/2$. For the nonconstant kernel apply (21) to the background and separately to the positive and negative parts of the measure with masses $p_i-a_i$ at $e_i$. Each of the last two second moment matrices has norm at most $\max_i|p_i-a_i|$. All three matrices are diagonal, so the triangle inequality gives
$$
 \|\mathcal H\|_{(2)}\le
 C\left(|\Lambda|+\max_i B_i+c_o+\max_i|p_i-a_i|\right). \tag{26}
$$
Keeping the constant contribution together avoids summing absolute mass errors in that term. Let $\epsilon$ be the norm of the difference between the exact finite output and the auxiliary output. We apply (22) to pass from (26) to $\mathcal V_t$. This $\epsilon$ enters only the curvature estimate. The comparison in Lemma 4 has $N=0$.

**Up to reset.** Lemma B6 uses a restricted Gaussian background with no poles until $t_b=C_b\log d$. Its (B38) controls the integral of $|\Lambda|$ and the maximum of the absolute deviations, which are $B_i-a_i$ on the teachers and $c_o$ on the complement. Thus (26) integrates to $O(\log d)$, adding at most $CRt_b$. The auxiliary mass is $O(d)$ by the mass bound between (B35) and (B36) in Lemma B6, and the exact mass is $O(d)$ by (10) on the initial mass event. We intersect with that event throughout.

For the initial score cutoff $\eta_o>0$ of Lemma B6, throughout this interval
$$
 \epsilon\le d^{C_1}\big(e^{-0.7\eta_o D}+e^{-D/4}\big) . \tag{27}
$$
Indeed in the comparison proving (B42) in Lemma B6, the sampled background output differs from its integral by at most $e^{-D/4}$ uniformly in time. Omitted actual mass is at most $d^C e^{-0.7\eta_oD}$. The integrated distance estimate following (B42) bounds the Frobenius distance on retained rows by $d^C$ times the sum of those errors. The sampled comparison mass is $O(d)$ by its output mean, since $\mathbb E\psi_u=1$. Hence the row distance costs at most $C\sqrt d$ times that distance in output norm by (5), and the omitted output costs at most its mass divided by $\mu$. This gives (27). The powers of $d$ in the comparison of Lemma B6 are independent of large $P$ for fixed lower factor, as required in choosing $C_1$. Impose
$P\min(0.7\eta_o,1/4)>C_1+7$.
Then $\epsilon\le d^{-6}$ and (22) adds only $O(d^{-5/2}\log d)$ to the integrated bound.

**From reset to the last hit.** Measure elapsed time from $t_b$ by $\tau$. The comparison of Lemma B7, (B43) to (B45), restricts the background further at reset and makes subsequent grid deletions. The retained labels evolve in the auxiliary field. Let $A_c$ and $s_c$ be the assignment exponent and score threshold of (B43), both fixed positive multiples of $\lfloor H^{3/2}\rfloor$. The coefficient denoted by $\eta$ in (B43) is chosen separately from our $\eta$, which stands for $\eta_{\rm low}$ in (B1). An excluded sampled row is assigned when its direction first has chord distance at most $e^{-A_c}$ from a signed teacher direction. Assigned comparison rows point along the signed axes with their actual radii. Their total squared lengths on each line give $p_i$. A line waits until its first hit, when $p_i\ge1/10$ for the first time, as defined after (F8) and used in Lemma B3. Denote the last hit time from reset by $t_f$. Lemma B18 gives $t_f\le k^2$ and the comparison bounds up to that time. They include incoming limits, simultaneous assignments before a grid deletion and freezing after the last assignments before any further deletion. The exact rows always follow the original equation.

By Lemma B3, (B10), $|\Lambda|+\max_i(B_i+p_i)+c_o\le C$, so (26) is bounded and $S=O(k)$. The uniform sampling estimate between (B50) and (B51) in Lemma B7 bounds the sampled background output error by $e^{-D/5}$ even on the histories selected by the sample. This includes the choice of endpoint side at a cut. Adding the same poles leaves that bound unchanged. The mean of the sampled output therefore bounds the total sampled comparison mass by $O(k)$. By the tests of Lemma B7 following (B44), closed in Lemma B18, the joint Frobenius distance on compared rows is at most $e^{-3A_c}$ and the unassigned excluded mass at most $e^{-10A_c}$. Thus the actual mass is $O(k)$ as well. Integration of (5) on the compared segment gives
$$
 \epsilon\le e^{-D/5}+C\sqrt k\,e^{-3A_c}+C e^{-10A_c}. \tag{28}
$$
With $K_m=O(k)$, (22) adds $o(1)$ pointwise.

We need a shorter duration than $k^2$. Define, for a line waiting through $v$,
$$
 \mathcal T_i(v)=\int_0^v\frac{(a_i-p_i(\tau))B_i(\tau)}{B(\tau)}\,d\tau
 \ \ge\ c_{\rm w}v/k . \tag{29}
$$
This is the clock in Lemma B11, since the clock $\lambda$ defined before Lemma B4 is $\int d\tau/B$. Its numerator is bounded below by a positive constant by (B25), and $B\le Ck$ by (B10). For the fixed bin margin $0<\delta_1<0.1$ of Lemma B10 the index $j_0=\lfloor 0.8D\rfloor$ lies between $s_c$ and $(1-\delta_1)D$ since $s_c=o(D)$. Put $v=C_2 k/D$. For the fixed tolerance $\epsilon_1$ and square threshold $\rho_1>0$ of Lemma B11 take $c_{\rm w}C_2>3(1+\epsilon_1)/(2\cdot0.79)$. If $t_f>v$, a last line satisfies $\mathcal T_i(v)>(1+\epsilon_1)3/(2j_0)$ eventually. By (B62), with $\beta=\pi/2-3/2>0$,
$$
 4\beta a_i(\tau-v)\le j_0+C_R(H+1/\rho_1+A_c+1)
 \quad(v\le\tau<t_f). \tag{30}
$$
Take the incoming limit, including when an assignment causes the hit. Together with the case $t_f\le v$ this yields $t_f=O(k/D+D)=O(D)$ since $k\le D^2$. Thus the whole integral on this interval is $O(D)$.

**After the last hit.** Lemma B19 freezes memberships and evolves the auxiliary background and poles autonomously. Each pole is split among its assigned rows in the current proportions with their assigned signs. There is no jump in the distance, and subsequent comparison radii may differ from actual radii. For elapsed time $v$ after the last hit, (B92) bounds (26) by $C/(1+v)$ and gives $S=O(k)$. The sampling family of Lemma B7 includes this continuation by the curvature and variation estimates between (B92) and (B93) in Lemma B19. The two bounds proved at (B93) keep the compared distance and omitted actual mass each at most $e^{-A_c}$. The mean and segment argument of (28) now gives
$$
 K_m=O(k),\qquad \epsilon\le e^{-D/5}+C(1+\sqrt k)e^{-A_c},
 \qquad 0\le v\le k^{100}. \tag{31}
$$
Since $A_c/H$ and $D/H$ both tend to infinity, even $k^{100}(\epsilon+\sqrt{k\epsilon})=o(1)$. The main integral is $O(1+H)$. Lemma B19 gives the actual endpoint residual norm $O(k^{-99})$ at $t_*=t_b+t_f+k^{100}$. Combining the three intervals and using $D\le(P+1)\log d$ eventually proves (24). $\square$

**Corollary 8 (entry).** For fixed $P$ satisfying (20) and Lemma 7, there is $K_1$ depending only on the data bounds and previous choices including $P$ such that if
$$
 T>101,\qquad 2H_{\rm err}>\max\{T+5,K(P+2)+20,K_1+20\}, \tag{32}
$$
then on one initialization event of probability $1-o(1)$ every path of (3) from the stated start satisfies $L\le C H^2 k^{-198}$ by physical time $O(\log d+k^{100})$.

**Proof.** For $k\le\eta D^2$ use Lemma 5 and (20). Otherwise use Lemma 7. Both normalized endpoints correspond to physical times inside the horizon by (6). In the second case (13) is at most $d^{K_1-2H_{\rm err}}$, for example with $K_1=4+2C_{\eta,P}$ using the integral constant in (24). This excludes contact and costs $O(d^{-19/2})$ in output. In either case the normalized residual norm is at most $CHk^{-99}$ since $k\le D^2$. Apply (6). The events involve only the initial mass and the respective reference, and the endpoint in normalized time is common to both models and all errors. Since $H^2 k^{-88}\to0$, this gives both entry levels of Theorem 1. $\square$

## 6. Accuracy in physical time

**Lemma 9 (small loss).** There are $c_*,c_g>0$ depending only on the weight bounds such that for both models at any finite width and $1\le k\le d$,
$$
 \|\nabla L\|\ge c_g k^{-3/4}L^{3/4}\qquad (L\le c_*). \tag{33}
$$
Under (32), if also
$$
 T>1+3(1+A)/2,\qquad H_{\rm err}>2+3(1+A)/4, \tag{34}
$$
then on the event of Corollary 8 every path of Theorem 1 satisfying (3) has loss at most $d^{-A}/2$ throughout $[d^T-1,d^T]$. On this event the exact flows from the stated starts converge in parameters to exact fits.

**Proof.** Write $L_e$ for the physical absolute loss on the given rows and $\delta=\sqrt{2L_e}$ for the norm of its output residual $g_e$. For $\kappa=\max(1,c_+,1/c_-)$ the weights are in $[\kappa^{-1},\kappa]$. By `PROOF_THRESHOLD_WEIGHTS.md` (1), for $0<\delta\le c_0$ with $c_0$ depending only on $\kappa$, there is a row direction of norm at most $Ck^{1/4}\delta^{1/2}$ whose output differential differs from $g_e$ by at most $0.8\delta$. Pairing with $g_e$ gives at least $0.2\delta^2$, hence $\|\nabla L_e\|\ge c k^{-1/4}L_e^{3/4}$, also true at zero.

For ReLU, by parity and the coefficient $\zeta$ in Lemma 2,
$$
 L=L_e/4+|\zeta|^2/2,\qquad \nabla_b L=\zeta,\qquad
 \|\nabla L_e\|/4\le(1+\sqrt{S_z})\|\nabla L\| . \tag{35}
$$
Indeed the row differential of $|z|z/2$ has norm at most $|z|$, so the stacked odd gradient costs at most $\sqrt{S_z}|\zeta|$. Take $c_*=\min(c_0^2/8,1/2)$. Then $\delta\le c_0$, $S_z\le Ck$ by (10), and $|\zeta|\le1$ when present. Subadditivity gives $L^{3/4}\le L_e^{3/4}+|\zeta|$ for ReLU, proving (33) by (35). For absolute values weaken $k^{-1/4}$ to $k^{-3/4}$.

The entry bound is below $c_*/2$ eventually. Put $a_{\rm acc}=d^{-A}/2$. On $a_{\rm acc}\le L\le c_*$, (3), (10), (33) and (34) imply
$$
 \|\mathfrak e\|\le Cd^{1/2-H_{\rm err}}
 \le \tfrac12 c_g d^{-3/4}a_{\rm acc}^{3/4}\le\tfrac12\|\nabla L\|,
 \qquad \dot L\le-\tfrac12\|\nabla L\|^2\le-c d^{-3(1+A)/2}. \tag{36}
$$
Integration inside this band excludes escape through $c_*$ and gives descent to $a_{\rm acc}$ within $O(d^{3(1+A)/2})$ additional time if needed. From a value at or below $a_{\rm acc}$, an open excursion above it would start at equality. Integration from that left endpoint to an interior point before reaching $c_*$ contradicts (36). Entry and descent together take $o(d^T)$ time by (32) and (34).

For an exact flow the loss is nonincreasing. After entry, as long as $L>0$,
$$
 \frac{d}{ds}L^{-1/2}\ge\tfrac12 c_g^2 k^{-3/2},\qquad
 -\frac{d}{ds}L^{1/4}\ge\tfrac14 c_g k^{-3/4}\|\dot\Theta\| . \tag{37}
$$
These follow from $\dot L=-\|\nabla L\|^2$ and (33). At zero loss the flow is stationary by uniqueness. Thus the loss tends to zero and the remaining length is finite, giving a parameter limit of zero loss by continuity. The limiting function and teacher are continuous and the Gaussian law has full support, so they agree everywhere. This proves part 1. $\square$

## 7. Empirical solutions and a common observation event

**Lemma 10 (continuation).** For every finite sample of positive size both empirical inclusions have global solutions from any starting point. Every solution can be continued at any finite terminal time.

**Proof.** We give the argument of `PROOF_WEIGHTS_SAMPLES.md` Lemma 13 for the present models. Discard zero inputs from the arrangement of preactivation hyperplanes since they contribute zero loss and gradient, keeping the divisor $n$. On an open cell of this finite arrangement all signs are fixed. Its gradient formula extends continuously to the closure. For the row feature $|z|F(z^TX)$ with either activation, take $z\ne0$, $u=\widehat z$ and a unit vector $w$. The derivative along $w$ when $u^TX\ne0$, and the linear form evaluated on $w$ for a chosen slope when $u^TX=0$, are given by
$$
 |z|[(u^Tw)F(u^TX)+(w^TX)\sigma(u^TX)] , \tag{38}
$$
where $\sigma$ is the corresponding slope. Its modulus is bounded by $2|z||X|$ and the derivative at a whole zero row vanishes. At a face the limiting formulas use the incident slopes. At a differentiability point on the face each incident value agrees with the gradient, since on an open cone of directions into that cell the directional derivatives agree, determining a linear functional. Thus every limiting gradient is incident by passage to a fixed cell subsequence, and each incident value is approached from the interior.

The smaller gradient set is consequently the convex hull of finitely many incident values. Incidence is closed for each cell, so limits of convergent convex combinations lie in the set at the limit point by compactness of the coefficient simplex. For $\mathcal D_n$ the slope graphs are closed and the slope values are bounded, and the gradient at a given parameter is affine in the slopes. Taking subsequences of the slopes and using (38) at vanishing rows gives closed graph here as well. This set contains all incident values and their convex hull. Both negative velocity sets are locally bounded, nonempty, compact and convex valued, and upper semicontinuous by closed graph and local boundedness.

For either inclusion take a closed ball around the start and a uniform bound on speeds there. Choose a positive time so short that the speed bound times the duration is less than the radius. Form Euler polygons with mesh tending to zero, choosing velocities at the left endpoints. They stay in the ball and a subsequence converges uniformly by equicontinuity. At each time of the limit path, upper semicontinuity places all nearby polygon velocities for sufficiently fine meshes in the velocity set there enlarged by any given closed ball of positive radius about zero. This enlargement is closed and convex. It therefore contains the averaged velocities and then the limit difference quotients over sufficiently short intervals. Differentiate the Lipschitz limit almost everywhere and shrink the enlargement to obtain a local solution.

Along a solution each scalar preactivation has derivative zero almost everywhere on its zero set, by differentiability at almost every point and the difference quotients along accumulating zeros. There are finitely many preactivations. Thus the chain rule gives the same derivative of $L_n$ using every allowed slope almost everywhere, including at zero rows by the quadratic size of their features. The loss is locally absolutely continuous along the path by local Lipschitz continuity. Pairing with the chosen velocity yields
$$
 \dot L_n=-\|\dot\Theta\|^2,\qquad
 \int_{s_1}^{s_2}\|\dot\Theta\|\,ds\le\sqrt{(s_2-s_1)L_n(0)}
 \quad(0\le s_1\le s_2). \tag{39}
$$
This gives a limit at a finite endpoint and hence continuation by local existence. On any fixed finite horizon the length bound confines the solution to a compact ball, so the local construction on a slightly larger ball gives a common positive continuation time there. This yields global solutions. $\square$

**Lemma 11 (all prefixes).** Fix $K_s>H_{\rm err}+10$ and put $n_0=\lceil d^{2K_s+16}\rceil$. With probability $1-o(1)$ over the observations, for every $n\ge n_0$ the empirical means of
$$
 F(u^TX)(w^TX)\sigma(v^TX),\quad
 F(t)\in\{|t|,t_+,t\},\qquad
 \sigma\in\{\operatorname{sign},{\bf1}_{(0,\infty)},1\} \tag{40}
$$
differ from expectations by at most $d^{-K_s}$ simultaneously for all unit $u,v,w$ and all permitted choices at kinks. The functions are fixed for a test, with kink slopes allowed to vary by observation.

**Proof.** We prove the estimate of `PROOF_WEIGHTS_SAMPLES.md` (73) and (74) independently of rank. A fixed unit direction has zero population probability of a kink. Truncate at $|X|\le d$, using the common discarded envelope $U_X=|X|^2{\bf1}_{|X|>d}$. The moment generating function $(1-2t)^{-d/2}$ of $|X|^2$ and its first two derivatives at $t=1/4$, multiplied by $e^{-d^2/4}$, give $\mathbb E U_X+\mathbb E U_X^2\le e^{-c d^2}$ eventually.

Set $r_s=d^{-K_s-4}$. For each integer $j\ge0$ consider the centred partial sums of the envelope through $2^{j+1}n_0$. The probability that the absolute sum ever reaches $2^jn_0 r_s$ is at most $2^{j+1}n_0\mathbb E U_X^2/(2^jn_0r_s)^2$. Indeed condition on each first crossing, for which the future increments are independent and centred, so the expected terminal square on the crossing event dominates the squared threshold times its probability. Summing costs at most $4\mathbb E U_X^2/(n_0r_s^2)=o(1)$. On the complementary event every discarded average for $n\ge n_0$ is bounded in absolute value by $\mathbb E U_X+r_s$.

Take a Euclidean sphere net of mesh $\delta_s=d^{-2K_s-12}$ with at most $(1+2/\delta_s)^d$ points, by packing disjoint balls of radius $\delta_s/2$ about a maximal separated set. Use fixed slopes on the net. On the truncated ball, replacing the three directions by nearest net points costs at most
$$
 C\delta_s d^2+2d^2{\bf1}_{|v_{\rm net}^TX|\le d\delta_s}. \tag{41}
$$
The first two factors in (40) are Lipschitz in the projections. A change of sign or a kink at the chosen direction requires the indicated band, whose probability is $O(d\delta_s)$ by the normal density. This covers data dependent slope choices.

For truncated products bounded by $d^2$ and band indicators, Hoeffding's inequality at tolerance $r_s$ and a union over all net tests and prefixes cost at most
$$
 C(1+2/\delta_s)^{3d}
 \frac{\exp(-c n_0 d^{-2K_s-12})}{1-\exp(-c d^{-2K_s-12})}=o(1). \tag{42}
$$
The initial exponent has order $d^4$, the log net cost is $O_{K_s}(d\log d)$ and the reciprocal denominator is polynomial. The sum of sampling, tail and replacement errors for empirical means and expectations is bounded by
$C(r_s+\mathbb E U_X+\delta_s d^2+d^2(d\delta_s+r_s))=o(d^{-K_s})$.
The countable tests above define one measurable event implying all the claims. $\square$

## 8. Transfer to empirical training

**Lemma 12 (gradients and steps).** On the intersection of the events of Corollary 8 and Lemma 11, under (32) and (34), part 2 of Theorem 1 holds for
$$
 p=10,\qquad C_{\rm emp}>\max\{2K_s+16,2p+H_{\rm err}+4\}. \tag{43}
$$

**Proof.** Work in the region $S_z+|b-b_{\rm in}|\le d^4$. Write $g=\nabla L$. After combining the linear terms, the residual is a sum of unit direction features of the types $F$ in (40), with sum of absolute coefficients bounded by
$S_z+2c_+k+|b-b_{\rm in}|\le Cd^4$.
Indeed $b-b_*=(b-b_{\rm in})+\frac12\sum_i\omega_i e_i$, so this bound is independent of $b_*$. In (38) the radial feature satisfies $F(u^TX)=(u^TX)\sigma(u^TX)$ even at zero. Use (40) with $v=w=u$ for that term, $v=u$ and arbitrary unit $w$ for the other, and $\sigma=1$ for the linear parameter. Expanding the residual and taking the supremum over variations shows that for all $g_n\in\mathcal D_n$, $n\ge n_0$,
$$
 |(g_n)_j-g_j|\le Cd^{4-K_s}|z_j|\le d^{-H_{\rm err}-2}|z_j|,
 \qquad |(g_n)_b-g_b|\le Cd^{4-K_s}\le d^{-H_{\rm err}-2}. \tag{44}
$$
This includes zero rows by (38). By Lemma 10 the smaller set is contained in the larger. Thus every empirical flow from the specified start satisfies (3) up to first contact with the boundary. Initially the defining quantity is $O(d)$, and (11) keeps it $O(d)$ on every such prefix. This excludes contact through $d^T$.

For interpolation consider two physical configurations in the region at distance $J_d=\|\Theta-\widetilde\Theta\|$. Their residuals have modulus at most $Cd^4|X|$ and their difference at most $C(1+d^2)J_d|X|$. Indeed a row feature changes by at most $(|z|+|\tilde z|)|z-\tilde z||X|$ by the activation Lipschitz bound, and summing uses Cauchy-Schwarz. For these two fixed configurations and almost every $X$ under the Gaussian law, the difference of the row derivatives in (38) costs at most
$$
 C|X|\left(|z-\tilde z|+\min(|z|,|\tilde z|)
 {\bf1}_{\text{different signs}}\right). \tag{45}
$$
For the smooth factors use (8), paying the smaller radius for direction changes, and use bounded slopes for the last term. If a row is zero, omit the last term. For nonzero rows sign disagreement has probability angle divided by $\pi$, at most half the chord and independent of $|X|$. By (8) the smaller radius times the chord is at most the row distance. Multiply (45) by the first residual, and multiply the residual difference by the derivative at the second point. Using $\mathbb E|X|^2=d$ gives
$$
 |g_j-\tilde g_j|\le C(d^5 |z_j-\tilde z_j|+d^3|\tilde z_j|J_d),
 \qquad |g_b-\tilde g_b|\le Cd^3J_d . \tag{46}
$$
Also (38) bounds the row gradient by $Cd^5|z_j|$ and the coefficient gradient by $Cd^5$. By (44) these bounds hold for empirical speeds too, with full norm $O(d^7)$ since $\sqrt{S_z}\le d^2$. Thus $d^p$ bounds all the speed coefficients, the full speed and both coefficients in (46) eventually.

Linearly interpolate the full batch steps of length $h=d^{-C_{\rm emp}}$ through $d^T$, using the step ending at or just beyond it. Until first contact with the boundary, displacement from a step start is at most $d^p h$ in full norm and $d^p h$ times the starting radius on each row. Zero rows remain zero. For positive starting radii the ratio of current to starting radius lies between $1-d^p h$ and $1+d^p h$. In (46) take the tilded point to be the step start. The gradient change is bounded by $Cd^{2p}h$ times the starting radius per row and $Cd^{2p}h$ on the coefficient. Combining with (44) at the step start and converting to current lengths bounds the relative row and absolute coefficient errors by
$$
 2\big(d^{-H_{\rm err}-2}+Cd^{2p-C_{\rm emp}}\big)\le d^{-H_{\rm err}} . \tag{47}
$$
Thus (3) holds almost everywhere through the proposed contact, even on a partial step. Again (11) excludes contact. No continuity of the empirical gradient along the interpolant is needed.

By (43) the stated sample sizes are at least $n_0$, and
$$
 0\le d^T-d^{-C_{\rm emp}}\lfloor d^{C_{\rm emp}+T}\rfloor
 <d^{-C_{\rm emp}}<1 . \tag{48}
$$
Lemma 9 covers both this grid time and the continuous endpoint. This proves the lemma. $\square$

**Conclusion of the proof of Theorem 1.** Intersect the mass event of Lemma 3 with the sampling event of Lemma 5 for $k\le\eta D^2$, or the event of Lemma 7 otherwise. Intersect also with Lemma 11 for the empirical conclusions. The lower range uses the deterministic bounds of `PROOF_LISTS_SMALL.md` Lemma A11 and (27), with failure probability at most $1/d$ for the sampling bound obtained from (19). In the upper range the event of `PROOF_LISTS_SMALL.md` Proposition B1 and Lemmas B6 to B19 has uniform failure probability $o(1)$. Adding the bounds of Lemmas 3 and 11 gives uniform failure probability $o(1)$ for each fixed $P,A$. The same Gaussian rows supply the reference arrays for both models, by the sampling construction in Lemma 5 or the exact pairing in Lemma 2. The comparison and observation inequalities hold simultaneously for all the allowed paths, slopes and steps, without taking a union over choices of deterministic data. Lemmas 9, 10 and 12 give the conclusions. $\square$

The result concerns the specified starts and deterministic data chosen before initialization. The perturbation statement applies to paths satisfying (3) and makes no existence assertion for arbitrary feedback laws. The empirical conclusions concern finite time on a fixed prefix. No limit in growing $P$ or $A$ is asserted. For $D^2\le k\le d$, `PROOF_LOG2_SAMPLES.md` Corollary 1 gives exact population convergence and entry, the perturbed final unit guarantee and the empirical conclusions for sufficiently large fixed $P$ as there.

## 9. Order of choice of constants

| Order | Constants | Choice |
|---|---|---|
| 1 | $B_0,c_-,c_+,R,\kappa$ | Fix the data bounds, $R=c_+/c_-$ and $\kappa=\max(1,c_+,1/c_-)$. Take $c_*,c_g$ from (33). |
| 2 | $C_T$, continuum curvature bound, $K$ | Use `PROOF_LISTS_SMALL.md` (A0c), Lemma A11 and (27) for (16). Take $K$ from (13) and (19) for (17), independently of the upper constant $C_0$. |
| 3 | $M,\eta$ | Use (20) before any choice in the upper rank comparison. |
| 4 | Constants of `PROOF_LISTS_SMALL.md` Proposition B1 | Use the fixed lower factor $\eta$ in (B1). Choose the moment and bin constants of Lemmas B3 to B11 and the strict savings of Lemma B17, with the crossing coefficient below both the initial mass margin and the saving margin. Use the resulting $\eta_o,C_b$ of Lemma B6 and the final comparison of Lemma B19. |
| 5 | $C_1,C_2,P$ | Take $C_1$ from (27) and $C_2$ from (29) to (30). Fix any sufficiently large $P$ for Proposition B1, $P\ge2M$ and $P\min(0.7\eta_o,1/4)>C_1+7$. |
| 6 | $K_1$ | Use $4+2C_{\eta,P}$ from (24) and (13). |
| 7 | $A,T$ | Given any fixed $A>0$, take $T>\max\{101,1+3(1+A)/2\}$. |
| 8 | $H_{\rm err}$ | Take $H_{\rm err}>\max\{(T+5)/2,2+3(1+A)/4,(K(P+2)+20)/2,(K_1+20)/2\}$. |
| 9 | $K_s,p,C_{\rm emp}$ | Take $K_s>H_{\rm err}+10$, then $p=10$ and (43). Finally take $d$ sufficiently large for all the fixed choices. |
