# Learning orthonormal teachers with separated positive weights

## Theorem 1

Consider orthonormal teachers and the activations $|x|$ and ReLU. Fix $\kappa\ge1$, $\Delta>0$ and $c_1,c_2>0$. Allow any nonempty finite $\mathcal A\subset[\kappa^{-1},\kappa]$ with distinct elements at distance at least $\Delta$, varying with $d$. Call $\mathcal A$ the alphabet. We may take it to consist of the occupied weights. Write $q$ for their number. Summing consecutive gaps gives $q\le|\mathcal A|\le Q_{\max}=1+\lfloor(\kappa-\kappa^{-1})/\Delta\rfloor$. The alphabet bounds are the interval, separation and this upper bound on the number of values. There exists a finite positive $P_0$ depending only on $\kappa,c_1,c_2$, uniform over these alphabets. The dimension required for a given tolerance may depend also on $\Delta$. For each fixed $P\ge P_0$ put $m=\lceil d^P\rceil$. Take deterministic orthonormal $e_1,\ldots,e_k\in\mathbb R^d$, $1\le k\le d$ integral, deterministic $\omega_i\in\mathcal A$, $c_1/d\le S_0\le c_2d$ and $b_*\in\mathbb R^d$, with $S_0,b_*$ deterministic. List only occupied weights in decreasing order, with positive multiplicities $n_1,\ldots,n_q$ summing to $k$. With natural logarithms put $x=\log d$, $H=\log k$.

Take independent $y_j\sim N(0,S_0 I_d/(md))$, shared by the models. Write $v_+=\max(v,0)$. Use

$$
\begin{array}{c|c|c}
 f_\Theta(X)&f_*(X)&\text{initial rows}\\ \hline
 \sum_{j=1}^m |z_j|\,|z_j^TX| & \sum_{i=1}^k\omega_i|e_i^TX| & z_j=y_j\\
 b^TX+\sum_{j=1}^{2m}|z_j|(z_j^TX)_+ &
 b_*^TX+\sum_{i=1}^k\omega_i(e_i^TX)_+ & z_j=-z_{m+j}=y_j/\sqrt2\quad(j\le m).
\end{array} \tag{1}
$$
For ReLU start $b$ at $b_{\rm in}=b_*+\frac12\sum_i\omega_i e_i$. Train all parameters freely in the Euclidean metric. Write $L=\frac12\mathbb E(f_\Theta(X)-f_*(X))^2$ for $X\sim N(0,I_d)$. Independently of initialization draw an infinite sequence of independent copies of $X$ with noiseless teacher outputs. Let $L_n$ be half the mean squared error on the first $n$ observations, kept fixed during a run. A dot denotes differentiation in physical time $s$.

Let $\mathcal D_n$ be the set of gradients of the empirical formula allowing separate slope choices at zero for every observation and row, in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. A whole zero row has derivative zero. We consider two empirical inclusions, $\dot\Theta\in-\mathcal D_n$ and the inclusion obtained by replacing $\mathcal D_n$ by the closed convex hull of limiting gradients of $L_n$ at differentiability points approaching $\Theta$. An empirical flow is a locally absolutely continuous path satisfying either inclusion almost everywhere. A full batch step of size $h$ subtracts $h g_n$ for any $g_n\in\mathcal D_n$.

As $d\to\infty$ the following conclusions hold.

* With probability $1-o(1)$ both population flows $\dot\Theta=-\nabla L$ converge in parameters to functions agreeing with their teachers everywhere. Within physical time $O(x+k^{100})$ they reach $L\le2^{-584}k^{-110}$ for absolute values and one quarter of this bound for ReLU.
* For each fixed $A_{\rm acc}>0$ there exist positive fixed $T,H_{\rm err},C_{\rm emp}$ depending only on $\kappa,c_1,c_2,P,A_{\rm acc}$. With probability $1-o(1)$ over initialization, every absolutely continuous path from the stated start of either model on $[0,d^T]$ satisfying a.e.
$$
 \dot\Theta=-\nabla L+\mathfrak e,\qquad
 |\mathfrak e_j|\le d^{-H_{\rm err}}|z_j|,\qquad
 |\mathfrak e_b|\le d^{-H_{\rm err}}\quad\text{when present} \tag{2}
$$
has $L\le d^{-A_{\rm acc}}$ throughout $[d^T-1,d^T]$. Errors may separate partners. For $k<x(\log x)^{110}$ the early entry bounds above apply to these paths as well. The exact flows satisfy $L_{\rm ReLU}(4s)=L_{\rm abs}(s)/4$.
* With joint probability $1-o(1)$, simultaneously for both models and every prefix $n\ge\lceil d^{C_{\rm emp}}\rceil$, all empirical flows have population loss $L\le d^{-A_{\rm acc}}$ at $d^T$, and every full batch run with $h=d^{-C_{\rm emp}}$ has this accuracy at index $\lfloor d^{C_{\rm emp}+T}\rfloor$ starting at zero. Both inclusions admit global solutions and continuation at finite endpoints for every positive finite sample size. A prescribed slope flow is covered whenever it exists. These empirical assertions concern finite time.

For fixed $\kappa,c_1,c_2,\Delta,P,A_{\rm acc}$ the supremum of failure probabilities over the indicated deterministic data tends to zero. The constant in the early time bound may depend on $\kappa,c_1,c_2,\Delta,P$. Events may depend on the data. In particular $P_0$ is independent of rank and accuracy. Choose $P_0$ first, then $P$, then $A_{\rm acc}$, then the time, error and sample exponents.

## Overview

Rows with an unusually large initial projection on a teacher direction can grow fast enough to limit the time the other rows have to move towards it. We first follow a continuous distribution of rows. The larger weights act earlier. By the time the last few small groups arrive, much of the mass is already near earlier teacher lines.

The difficulty is to know how much of each remaining row is available to learn the next group. We track the ratios of its earlier coordinates to its length outside the teacher span. During an arrival we compare with a problem on just the arriving coordinates. Between arrivals we follow the adjustment of the masses on the earlier lines and show that the ratios keep the required form. Some exceptional rows can gain substantial mass near a new line. We keep their output and bound their mass times the squared distance to a learned line.

Finally we sample the continuous distribution. A comparison in the space of outputs gives a small population loss at finite width. Local descent then gives convergence and tolerates the errors from using a fixed sample and discrete steps.

## How the ranges fit together

Take $C_x=C_*$ from `PROOF_FINITE_WEIGHTS.md` Theorem 1. By `PROOF_FINITE_WEIGHTS.md` (1) the earlier theorem covers the union
$$
 x\ge kH^{C_x},\qquad\text{or}\qquad
 \max_{\max(1,q-1)\le j\le q}n_j\ge H^{100},\qquad\text{or}\qquad
 k\ge x(\log x)^{110}.
$$
The models, starts, sample convention and error bounds are exactly those of `PROOF_FINITE_WEIGHTS.md` (2) and `PROOF_FINITE_WEIGHTS.md` (3). This includes bounded ranks eventually. We need only the remaining sequences in
$$
 k\to\infty,\qquad k<x(\log x)^{110},\qquad x\le kH^{C_x}.
 \tag{3}
$$
Call a group large if its size is at least $H^{100}$. Since eventually $k>qH^{100}$, there is a last large group. In the uncovered case at least two small groups follow it. The argument below works for any nonempty final string following the last large group in (3). In particular $x\gg k^{.99}$, $x\le k^2$ eventually and $\log x\sim H$.

## Population dynamics in the remaining range

Put $a_{\min}=\min_i\omega_i$, $a_i=\omega_i/a_{\min}\in[1,R_0]$ with $R_0=\kappa^2$, $A_{\rm tot}=\sum_i a_i$. Write $\mu_0=\sqrt{2/\pi}$ and $\ell_0=1$ for absolute values, $1/2$ for ReLU. Divide rows and linear displacement by $\sqrt{a_{\min}}$ and use time $t=a_{\min}\ell_0^2\mu_0^2 s$. Exact ReLU pairs stay opposite since the odd residual vanishes there and the even gradient is homogeneous of degree one in a row. Splitting $v_+=(|v|+v)/2$ shows that the normalized pair is the corresponding absolute row times $\pm1/\sqrt2$. Uniqueness follows from `PROOF_FINITE_WEIGHTS.md` Lemma 1 and local Lipschitz continuity of the gradient of the odd loss, since $z\mapsto |z|z$ has locally Lipschitz differential. This gives the time and loss identity in Theorem 1.

Start the absolute continuum with squared length $a_{\min}^{-1}S_0$ and direction $u=q/|q|$ for a standard Gaussian mark $q$ in a completed teacher frame. In the continuum estimates $q$ denotes marks, also restricted to a specified block. In the uniformity argument it again denotes the number of occupied weights. Integrals use the original probability weighted by current squared row length, without renormalizing subsets. Write $M_f$ for this measure, $S_f$ for its mass and $l=2(A_{\rm tot}-S_f)$. Put $\psi_u=|u^TX|/\mu_0$. With Gaussian output inner product, let
$$
 R_t=\int\psi_u\,dM_f-\sum_i a_i\psi_{e_i},\quad
 \mathcal H(u)=\langle\psi_u,R_t\rangle,\qquad E=\|R_t\|^2/2 .
$$
By `PROOF_FINITE_WEIGHTS.md` Lemma 1 the motion exists uniquely, $u'=-\nabla_s\mathcal H$ and the log squared length rate is $-4\mathcal H$, with $\nabla_s$ the spherical gradient. Thus full energy decreases. Reflections, permutations within groups and rotations off the span preserve the full law. A maximum of nonnegative quantities over an empty set is zero. Component log equations are used on nonzero components. Zero components remain zero by reflection and uniqueness, and their multiplicative comparisons have the corresponding zero values. A restricted class need only have coordinate reflections and permutations off the span to have diagonal covariance with equal complementary entries.

Use the centred kernel and constants of `PROOF_FINITE_WEIGHTS.md` (4) and `PROOF_FINITE_WEIGHTS.md` (5),
$$
 J(t)=\sqrt{1-t^2}+t\arcsin t-1=\sum_{j\ge1}\eta_j^{\rm ker} t^{2j},
 \quad b=J(1),\quad \alpha=\pi/2,\quad \beta=b-1/2,\quad
 G_0=2b,\quad\theta=1-1/G_0,\quad G(t)=\arcsin(t)/t-1 .
$$
The continuous quotient at zero gives $G(0)=0$. Write $U_{\rm W}=1+G$ and $J_4(t)=J(t)-t^2/2$. The positive series gives $\eta_1^{\rm ker}=1/2,\eta_2^{\rm ker}=1/24$ and $\sum 2j\eta_j^{\rm ker}=\alpha$. Squared centred output norm is the sum of squared moment tensor errors weighted by $\eta_j^{\rm ker}$ at orders $2j$, by expanding the double integral. Conditional expectation on a set of axes replaces each direction by its projection in these tensors, since independent copies of the unobserved inputs give the projected dot product. We lift projected tests and sources with unused lengths on mutually orthogonal extra axes.

A positive measure of covariance operator norm $N$ contributes at most $CN$ to the centred field through spherical order two. For value and gradient use $J(t)\le bt^2$, $|J'(t)|\le\alpha|t|$ and Cauchy-Schwarz. For the Hessian use `PROOF_FINITE_WEIGHTS.md` (6) on $|t|>1/2$, of mass at most $4N$, and bounded $J''$ elsewhere. Furthermore if the covariance norms are bounded and the residual norm tends to zero, its field tends uniformly to zero through order two. Indeed the values tend to zero by pairing. The second derivatives along unit great circles are uniformly Lipschitz. For $v$ a dot product along the circle use $v''=-v$ to bound the third derivative by $C(v^2+(v')^2)$ for $|v|\le1/2$, and the uniform Lipschitz bound in `PROOF_FINITE_WEIGHTS.md` (6) elsewhere. Integrate and use second differences.

The date of weight $a$ is $t_a=x/(2a)$. Distinct dates are separated by at least $\Delta x/(2\kappa^3)$ since $|t_{a_i}-t_{a_j}|/x=a_{\min}|\omega_i-\omega_j|/(2\omega_i\omega_j)$. Use actual weights and dates throughout. Replacing waiting teachers $W$ by their means gives reduced energy
$$
 E^r=E-\frac b2\sum_{W}a_i^2+\sum_{W}a_i\int J(u_i)dM_f
$$
by `PROOF_FINITE_WEIGHTS.md` (7). Any increase costs at most $C B_W$ at the endpoint, where $B_W=\int |u_W|^2dM_f$. Unless specified otherwise, constants $c,C$ may change and depend on the alphabet and start bounds and earlier choices. In the other size range below the bounds may also use an upper bound on $K$ along a bounded subsequence. All estimates up to a stated time apply on available prefixes, except conclusions requiring the stated duration.

Let $O$ contain all lines through the last large group, including any earlier small groups. Thus $p=|O|=k-O(H^{101})$. Let $I$ contain the lines already treated in the final string. We keep the assigned classes on $O$ fixed up to specified exclusions. We redefine classes near $I$ at each arrival.

## Centred estimates

Use a reflected measure $\nu$ of mass $R_\nu$, a projection $z$ on
$s\ge1$ axes, and lift by $r=(1-|z|^2)^{1/2}$ (in this proof $r$ in local
calculations is a directional length). Use the centred kernel
$J(z\cdot v)$ and positive target weights $a'_i\in[1/2,2R_0]$.
Write $w$ for residual norm, $h$ for field and
$g^2=\int(4h^2+|\nabla_s h|^2)d\nu$, using the spherical gradient on
the lift. Write $B_i=\int z_i^2d\nu$, $D_i=\int z_i^2(1-z_i^2)d\nu$,
$Q=\sum D_i$. For sufficiently small $w$,
$$
 \|(B_i-a'_i)\|_2+\|(D_i)\|_2\le Cw,\quad
 g\ge c s^{-1/4}w^{3/2},\qquad
 |h(e_i)|\le C(g+w^{1/3}D_i),\quad a'_i-B_i\le Cg .              \tag{4}
$$

These are `PROOF_FINITE_WEIGHTS.md` Lemma 2 in the centred projected case and the diagonal tensor bounds just proved. For the latter subtract the fourth diagonal from the second. In particular $Q\le C\sqrt{s}\,w$. Only reflections, finite mass and the displayed weight interval are required. Also $h(e_i)\le b(B_i-a'_i)-D_i/24$ by the series.

We need two simple consequences. With $J_i=J(z_i)$,
$$
 h=\sum h(e_i)J_i/b+W_+,\qquad W_+\ge0 .                         \tag{5}
$$
Indeed the mixed powers after sign averaging are nonnegative and
$J(st)-J(s)J(t)/b$ is $b$ times the covariance of $s^{2j},t^{2j}$
under probabilities $\eta_j^{\rm ker}/b$. Thus the negative field
is at most $C(g+w^{4/3})$. At sufficiently small $|z|$, the derivative
of the pure difference in $|z_i|$ is nonnegative, since
$2j|z_i|^{2j-1}$ decreases and $|v_i|^{2j}$ decreases. The mixed
terms increase radially. Consequently for $\phi=\arcsin|z|$ small,
$\partial_\phi h\ge-C(g+w^{4/3})\phi$. We give the corresponding estimate near a pole in (16) below.

One more identity will be useful. For the unprojected row equation,
the contribution of this field to the log speed of a row component
outside the block is $\mathcal C_h=z\cdot\partial h-2h$ by differentiating squared length times the field.
It satisfies
$$
 \int r^2|\mathcal C_h|\,d\nu\le C(\sqrt Q\,g+w Q).              \tag{6}
$$
Indeed $r^2|z\cdot\partial h|\le r|z||\nabla_s h|$,
$r^2|z|^2\le\sum z_i^2(1-z_i^2)$ and
$|h(z)|\le Cw|z|^2$ by the feature norm $\sqrt{J(|z|^2)}$.

## Labels and the first start

The following notation for size bounds is local to this proof.
$P_H$ in estimates denotes a possibly different fixed power of $H$
at each occurrence. Write $E_H=\exp((\log H)^{C})$ with the exponent
also allowed to increase a finite number of times. Thus $E_H=k^{o(1)}$.
An error called a power saving is $O(k^{-\delta})$ for some fixed
$\delta>0$, allowed to decrease finitely many times. A negligible
discard has mass $O(\exp(-k^\gamma))$ for some $\gamma>0$.

### Preparation through the last large group

Write $y$ for directional length outside the teacher span. For each group in the final string take $t_s=t_a-FH/a$, with $F$ chosen last among the preparation constants. Use the full start of `PROOF_FINITE_WEIGHTS.md` (16) through `PROOF_FINITE_WEIGHTS.md` (18) and the extension `PROOF_FINITE_WEIGHTS.md` (59) and `PROOF_FINITE_WEIGHTS.md` (60). In detail, use the initial interval of `PROOF_FINITE_WEIGHTS.md` (11) with $x\le k^2$ and a fixed horizon exponent $U>12+C_x$. Include every group through $O$ and omit only the final string from moment, score and competitor tests from reset. Keep all weights in the mean. The required omitted length bound through the first $t_s$ follows on the original good set from `PROOF_FINITE_WEIGHTS.md` (10) applied coordinate by coordinate. Indeed the norm is at most $C\sqrt k x^{3/2}k^{-F}$, so one may use $F-1$ for the omission power in the full start. Each fixed omission precision is available by increasing $F$. The designated group has at least $H^{100}$ simultaneous hits, so the freeze with the additional teacher sum cut applies. By `PROOF_FINITE_WEIGHTS.md` (58) and the waiting duration bound accompanying `PROOF_FINITE_WEIGHTS.md` (18), activation is within $O_U(H)$ of each earlier date and hit follows within $C\sqrt k$. These strips are disjoint for large $k$. The field through spherical order two is bounded from reset to the first small start, and its integrated norm through reset is $O(x)$ by the initial interval estimate at `PROOF_FINITE_WEIGHTS.md` (11).

There are between one and $C H^{100}$ units of weight remaining, and $k/H^{114}$ units of time fit before $t_s$. Thus `PROOF_FINITE_WEIGHTS.md` (64) and `PROOF_FINITE_WEIGHTS.md` (65) apply, with $x\le k^2$ and any required fixed precision for pole chords and unassigned mass. Write $M^0,b_i^0$ for the retained complementary and old moments, and $p_i$ for old assigned masses. We have
$$
 L_0=M^0+\sum_O b_i^0\in[c/H,H^{120}],\quad M^0\ge k^{-C_0},
 \quad \max b_i^0+|l|+\max |p_i-a_i|\le C H^{120}/k .           \tag{7}
$$
The polynomial floor follows from the floor on $\sqrt{M^0/L_0}$ in `PROOF_FINITE_WEIGHTS.md` (65). Its exponent depends on the fixed horizon and data, independently of the final assignment precision and $F$.

### Independence at each start

For our classifications restrict further to the product set where each teacher group norm is at most $x$, $||q_o|/\sqrt d-1|\le d^{-1/4}/4$ on the complement, and $\max_{j>k}q_j^2\le x^3$. This implies the good conditions of `PROOF_FINITE_WEIGHTS.md` (11) since there are finitely many groups. Failure costs $O(e^{-c x^2})$ by the chi-square exponential moment at $1/4$, $x^2/k\to\infty$, and a union bound. The same bound with smaller $c$ holds for the mass through our endpoint. Indeed the starting mass is at most $Ce^x$ and the integrated supremum of the field is $O(x)$, initially as above and subsequently on the bounds proved below. We include the mass bound as a provisional test on each prefix.

Let $W$ be all lines still waiting at the start under consideration. By `PROOF_FINITE_WEIGHTS.md` (10), through $t_s$ on the product set $|u_W|/y\le Cx e^{-a(t_a-t)}$. Consequently
$$
 B_W(t)\le C S_f(t)x^2 e^{-2a(t_a-t)}+O(e^{-c x^2}),
 \qquad u_j(t_s)/y(t_s)=k^{-F}q_j(1+O(k^{-N_0}))\quad(j\text{ arriving}).
 \tag{8}
$$
Here $N_0$ is any required fixed precision. Indeed by `PROOF_FINITE_WEIGHTS.md` (9), $\int_0^{Cx} S_f=O(kx+x)$ and $S_f\le Ck$ after time one. Integrating `PROOF_FINITE_WEIGHTS.md` (8) gives nonlinear cost $O(x^3 k^{-2F})$, student cost $O((kx+x)xk^{-F}+e^{-cx})$ and complementary cost $O((kx+x)/\sqrt{d-k})$. The initial relative error is $O(d^{-1/4})$.

For a reference trajectory set the marks in $W$ to zero at initialization, renormalize the initial direction, keep the same initial squared radius and evolve in the same actual field. At $t_s$ the normalized projection on all earlier axes plus complement differs from the reference direction by at most $k^{-N_0}$, and the log squared lengths differ by at most this much. We prove this inductively using only completed intervals.

On the first unit the angular Hessian has bounded integral by the initial interval at `PROOF_FINITE_WEIGHTS.md` (11), since the constant part has no angular derivatives. The projection velocity is the tangential projection divided by the projection length. The forcing due to the missing axes is bounded by $C(k+S_f)|u_W/y|$. Starting at equal restricted directions, integrate the distance inequality and then the log mass and intervening log ratio differences. All errors at time one cost at most a polynomial in $k,x$ times $d^{-1/2}$. Indeed the divided velocities have Lipschitz bound $C(k+S_f)$ by `PROOF_FINITE_WEIGHTS.md` (6), integrating the component derivative from its reflected zero on a face and dividing directly away from the face. Use the fixed complementary meridian by full rotations.

After time one this Lipschitz bound is $Ck$. Away from strips about earlier dates let $\mathcal I$ consist of learned axes and complement, and $\mathcal J$ of earlier axes still to arrive. Compare by $d_{\mathcal I}+\sqrt{\sigma}\,l_{\mathcal J}$, where $d_{\mathcal I}$ is spherical distance on the normalized restriction and $l_{\mathcal J}$ is maximum difference of log absolute ratios to complement. Take $\sigma=k^{-C_2}$ with $Ck\sqrt\sigma<1/8$. Here the bound $Ck$ for divided rates is a Lipschitz bound as well. In a chart $u=(\sin\phi,\cos\phi\,v)$ about the relevant equator, divide the angular derivative by $\sin\phi$ by integrating its derivative from zero. The spherical Hessian is Lipschitz with constant $Ck$ by the formula in `PROOF_FINITE_WEIGHTS.md` (6), since the rank one term is Lipschitz in the projected vector and arcsine is Lipschitz in angle. Off the chart the denominator is bounded below. For $y$ use the same complementary meridian on both paths. The intervening ratio norms are at most $\sigma$ on both paths by `PROOF_FINITE_WEIGHTS.md` (10) outside strips with sufficiently large $C_F H$ margins. Their difference is at most $2\sigma l_{\mathcal J}$. Reconstruction adjoins the ratios times the complementary length and normalizes. Its first two derivatives are bounded, so the derivative of the restricted velocity differs from the zero-ratio derivative by $O(k\sigma)$ for these intervening coordinates. Treat $W$ separately as forcing. The resulting growth coefficient is at most the restricted Hessian norm plus $1/8$, with forcing $Ckx e^{-a(t_a-t)}$. In a strip include the arriving axes in the distance and retain weighted logs of the later intervening ratios. The Hessian there is bounded by the covariance estimates, and the weighted logs add at most $Ck\sqrt\sigma$. Switches cost at most polynomial factors since the remaining ratios are small. Zero marks may be omitted.

The total strip length is $o(x)$, using $O_F(H+\sqrt k)$ for each date through the last large group. For subsequent completed dates include the entire window and the date with the same logarithmic margins, of total length $O_F(H)+\sum_j O(k^{\xi_j})$. On the intervening intervals through the large hits the restricted Hessian has integral $O(H)+o(x)$. Indeed before the first date the restriction to the complementary sphere is constant. Otherwise use `PROOF_FINITE_WEIGHTS.md` (24) and `PROOF_FINITE_WEIGHTS.md` (30) for the integrated maximum learned background moment and pole error. Indeed $M$ and its reciprocal have polynomial bounds in the full start, so the logarithm in the integral bound is $O_U(H)$. The maximum costs at most the sum over the bounded number of distinct weights. Combine this with the covariance estimate on the restriction, negligible chord, tail and complementary errors and zero contribution from waiting teachers. After the last large hit use `PROOF_FINITE_WEIGHTS.md` (60) and `PROOF_FINITE_WEIGHTS.md` (64). After small exits the restricted Hessian is $o(1)$ pointwise by the reduced norm and the second difference estimate above.

For the first small start, average `PROOF_FINITE_WEIGHTS.md` (64) in the middle third of the preceding gap. At one time the pole error norm is $O(\sqrt k H/x)$, the centred background squared norm is $O((N+kH/x)H/x)+o(1)$ by trace times maximum, where $N$ is the remaining weight, and the mean is $O(H/x)$. Hence the reduced norm is $o(1)$. By `PROOF_FINITE_WEIGHTS.md` (7) and the waiting trace in (8) this persists through the final third. Thus on the final fraction in every case the restricted Hessian is below $1/8$. Up to this fraction the growth kernel is bounded by $\exp((t-v)/4+o(x))$ including switches. Since $a\ge1$, the initial and earlier forcing errors are exponentially small even after propagation to $t_s$. On the final fraction $\mathcal J$ is empty. If $v_0$ is its left endpoint, the distance at $t$ is at most its initial value there times $e^{(t-v_0)/8}$ plus $Ckx e^{-a(t_a-t)}$ by integration. The contribution at $t_s$ from times before $v_0$ is exponentially small since $t_s-v_0\gtrsim x$ and the earlier forcing decays backwards at rate $a$. Integrate the log mass difference using $Ck$ times the sum of the distance and the omitted ratio norm. The cost is $k^{O(1)}k^{-F}$, with polynomial exponent independent of $F$. This proves the claimed accuracy.

Consequently any reference class measurable in past and complementary data, including an old-mark indicator, has its new-mark mass bounded on both sides by its reference mass times the product Gaussian measure on the cut, times $1+O(k^{-N_0})$. This follows by integration of the log radius comparison. Normalizing the truncated Gaussian costs exponentially little. Situations requiring lower bins below use bins inside the cut. For a clock assignment selected later only the upper bound on the initial witness set is used.

### Fixed classes and exclusions

On the product set take the original survivors through freeze as the core before raw exclusions. Survival depends only on old and complementary marks since the moments and the grid are deterministic. The score cut $q_i^2/2\ge H^5$ costs at most $Ck e^{-H^5}$ in probability. For the length tests `PROOF_FINITE_WEIGHTS.md` (19) and the separate teacher cut immediately following it the exponential moment `PROOF_FINITE_WEIGHTS.md` (48) and the $H^{98}$ mass floor give failure $O(e^{-cH^{98}})$ at fixed tolerance for the full sum through hit. For the separate teacher sum the test is imposed only when its expectation divided by the maximum moment is at least $H^{40}$. Scaling the weights by their maximum in the same exponential moment gives failure $O(e^{-cH^{40}})$, also at freeze where the ratio is at least $cH^{100}$ by simultaneous hits. There are polynomially many tests. The retained mass is $(1+O(H^{-8}))L_0$ by `PROOF_FINITE_WEIGHTS.md` (67), with individual squared lengths $L_0(1+O(H^{-8}))$ on the raw restrictions below. Indeed `PROOF_FINITE_WEIGHTS.md` (42) and `PROOF_FINITE_WEIGHTS.md` (43) compare the retained lift moduli to the marks with relative error $O(H^{-10})$ as in `PROOF_FINITE_WEIGHTS.md` (66), and squared length to $Z^2$ with the same error. The raw group sums below and (7) give $Z^2/L_0=1+O(H^{-8})$.

On the other labels assign to signed old poles by the reference direction within chord $k^{-D}$, choosing $N_0>10D+100$ and original precision much higher than $D$. This includes every original assignment on the product set and adds at most the unassigned mass, by the reference comparison and the chord and tail bounds of the extension at `PROOF_FINITE_WEIGHTS.md` (60). The core is left unchanged. Only eligibility outside the core and the reference direction are used for the new assignments, irrespective of how an original assignment was selected. Actual chords are at most $2k^{-D}$. The leftover class $\mathcal B$ has mass at most $k^{-D}$. These assignments and the two other classes remain fixed subject to the following exclusions.

Impose two raw restrictions only on the core and $\mathcal B$. Require $\max_O q_i^2\le k^{.01}$ and, on each old group of size at least $k^{1/2}$, mean square within $k^{-.05}$ of one. Failure has probability at most $e^{-k^{c_r}}$ for any sufficiently small $0<c_r<.01$ by `PROOF_FINITE_WEIGHTS.md` (48). This is negligible in mass too. For survivors use the polynomial length bound from `PROOF_FINITE_WEIGHTS.md` (42) and the retained comparison. On unassigned tails the gain estimate at `PROOF_FINITE_WEIGHTS.md` (57) has exponent $(1-\kappa_A)w$ at score level $w$, of probability at most $\exp(-(1-\zeta)w)$ up to polynomial factors with $\zeta<\kappa_A/2$. Below $k^{c_r}/2$ use raw failure probability, above it sum with this strict saving. The initial interval costs only polynomial mass on the good set by the reset comparison at `PROOF_FINITE_WEIGHTS.md` (11), and the extension costs a polynomial by `PROOF_FINITE_WEIGHTS.md` (64) and `PROOF_FINITE_WEIGHTS.md` (60).

At each start remove $|q_N|>k^\epsilon$ for the arriving block $N$ from every still represented class, including the fixed old assignments. The reference law gives mass cost $Ck\,2^{|N|/2}e^{-k^{2\epsilon}/4}\le e^{-c k^{2\epsilon}}$. All prior decisions defining the fixed classes on the product set concern only past and complementary marks. Recalculate masses after removal, leaving the ratio weights below unchanged. The resulting jumps are exponentially small. Keep the actual contribution of every excluded class, including its mean, in the field. Only these mark failures, the raw failures and the original product failure are set aside. A label leaving a retained background during an arrival stays in the represented measure. Write $\nu$ for the measure on the core and $\mathcal B$ together.

## Quantities passed between windows

On $\nu$ put $z=u_I$, $r^2=1-|z|^2$, $L=\int r^2d\nu$,
$m_i=\int u_i^2d\nu$ for $i\in O$, $B=\sum_O m_i$.
The unlearned coordinates on a plateau through the next start
are as small as any prescribed fixed power by (8), `PROOF_FINITE_WEIGHTS.md` (10).
On a transition include its arriving coordinates in $z$ when
measuring the outgoing $r$. Write $\eta_i=p_i-a_i$ for the
fixed old classes and $d_i=m_i+\eta_i$.
Keep deterministic numbers $v_i$ initially $b_i^0/M^0$, evolving by
$$
 (\log v_i)'=-2d_i,\quad f_0=(1+\sum v_i)^{-1}=\lambda^2,
 \quad f_i=f_0 v_i .                                             \tag{9}
$$
They are constant within equal old groups. We will maintain
$$
 \begin{split}
 &\max f_i\le E_H/k,\qquad \lambda\ge k^{-C_3},\\
 &|u_i|/y=\sqrt{v_i}|q_i|\exp(O(H^{-8}))\quad\text{on the core},\\
 &|u_i|/y\ge\sqrt{v_i}|q_i|\exp(-O(H^{-8})-w_i)
     \quad\text{on }\mathcal B,\qquad w_i\ge0,\quad\sum w_i\le C H .
 \end{split}                                                     \tag{10}
$$
Initially the retained log comparison follows from `PROOF_FINITE_WEIGHTS.md` (42) and `PROOF_FINITE_WEIGHTS.md` (43) as used at `PROOF_FINITE_WEIGHTS.md` (66). For other labels the complementary modulus still has relative error $O(H^{-10})$. In the old modulus equation only the term $-(p_i-a_i)_+G(u_i)$ can cause additional loss, bounded in integral by $w_i=C\int (p_i-a_i)_+u_i^2$. Its sum is $O(H)$ by `PROOF_FINITE_WEIGHTS.md` (30) and `PROOF_FINITE_WEIGHTS.md` (64), using the common learned maximum bound from the damped equation `PROOF_FINITE_WEIGHTS.md` (31) on learned intervals (or summing the maxima for the finitely many groups). For the first line at initialization $f_i=b_i^0/L_0$ and $f_0=M^0/L_0$ by (7). At later times we use the following implication under (10). By the raw cuts, $\sum f_i q_i^2=\sum f_i+O(k^{-.04})$
uniformly for all such weights. In fact groups of size at least $k^{1/2}$ contribute at most $k^{-.05}\sum f_i$ to the sum of absolute group errors. The other groups contribute at most $Q_{\max}k^{1/2}(1+k^{.01})E_H/k=o(k^{-.4})$. The loss from the $w_i$ is at
most $2\max f_i\,k^{.01}\sum w_i$. Thus with $r_0^2=y^2+|u_O|^2$,
$$
 y/r_0=(1+O(H^{-8}))\lambda,\quad
 \max_O u_i^2/r_0^2\le k^{-.98}\quad\text{on the core},\qquad
 y/r_0\le(1+O(H^{-8}))\lambda\quad\text{on }\mathcal B.            \tag{11}
$$
This holds even in a small-pole cap. At a start $r_0/r=1+O(k^{-N_0})$
by the ratio estimate. When a stronger bound on the maximum is
needed under a bootstrap we will use $k^{-.98}$, so no little-oh
precision in the raw comparison beyond (10) is needed.

For a set of small lines $I$ define
$T_I=\min(1,\min_{i\in I}(1-u_i^2))$ (one for the empty set).
We maintain
$$
 \int_{\mathcal B} T_I\,d\nu\le k^{-D'},\qquad
 \rho_O\le k^{-D'},                                              \tag{12}
$$
where $\rho_O$ is the maximum old assigned chord and $D'$ is a
large precision allowed to decrease. In particular
$\int_{\mathcal B} r^2d\nu\le k^{-D'}$. This weighted quantity remains useful after some of $\mathcal B$ has joined a new pole. At a start and a transition exit require
$$
 E_H^{-1}\le L\le P_H,\quad R_\nu\le P_H,\quad
 |l|+\max|\eta_i|\le k^{-1}E_H,\quad
 w_I\le k^{-\delta},                                           \tag{13}
$$
where $w_I$ is the centred norm of (4) on $\nu$ with the true weights
on $I$ (zero on the empty set). At the first start take $D'=D-1$ and $\delta=.01$. These estimates follow from (7) and the tail precision. For $I=\varnothing$ put $Q=w_I=0$ and omit assertions about poles and gradient for the empty problem.

We carry also the fixed core and $\mathcal B$ membership, $q_i^2\le2H^5$ on the core, the two old raw restrictions on both classes, and the symmetries and past-mark measurability on the product set. For every $i\in O$ require
$$
 L^{-1}\int_{\rm core}{\bf1}_{1/2\le |q_i|\le2}\,r^2d\nu\ge E_H^{-1}.
$$
Initially this holds by the probability and individual length estimates above. At exit use the outgoing $r$. Keep the prior field and strip estimates for the next reference comparison and the separate exclusion bounds. All positive $v_i$ continue through each window by (9).

## One small arrival

Assume these inputs with $\delta\le .01$. Denote the arriving block by $N$, of size $n$ and weight $a$. Choose $\epsilon$ small compared with $\delta$ and make the mark cut above. Use a window of length at most $k^\xi$, $\xi$ small compared with $\epsilon$ and every earlier discard exponent. In this window $E_H$ can absorb fixed products of earlier $E_H$ and $P_H$ factors.

Use the reference classification above on $\nu$. Assign to previous
small poles at chord $\le k^{-\delta/8}$ and take as principal
the core with previous small length $\le k^{-\delta/8}$.
All others are ordinary tails for this transition. By (4), the
square $>1/2$ cut costs $O(\sqrt{|I|}\,w_I)$ in summed mass
error and squared chord, and the remaining integrated small
square is at most $2Q$. These inequalities follow by bounding
$|{\bf1}_{u_i^2>1/2}-u_i^2|\le2u_i^2(1-u_i^2)$ and summing.
Apply them before the reference cuts, transferring moments
by (8) and the reference accuracy. Markov's inequality at half the cutoff and (12)
give summed assigned mass errors, integrated squared chords,
ordinary tail mass and discrepancy of principal mass from $L$
all $\le k^{-\delta/2}$ for large $k$. The ordinary tails from
$\mathcal B$ alone have mass $\le k^{-D'+1}$, by the threshold
and (12). Since these are reference classes, the corresponding Gaussian upper bounds hold with the
same prefactors up to a factor two by reference independence.
All start cuts are on the product set, so lower bin bounds use
the actual Gaussian law there. On principal labels $y/\lambda=
1+O(H^{-8})$ and on all of $\nu$, $y\le(1+O(H^{-8}))\lambda r_0$.
In particular on a previous small assignment the new ratios to its
axis start at most $Ck^{-F}|q|\lambda$ times its actual chord.
On fixed old assignments use the same estimate without $\lambda$.

### Comparison estimates

Write $\mu$ for $\nu$ outside the previous small assignments.
Use $z_N=u_N$, $r_N=\sqrt{1-|z_N|^2}$ and set
$$
 R_\mu=\int d\mu,\qquad h_N(z)=\int J(z\cdot v_N)d\mu(v)-a\sum_{j\in N} J(z_j).
$$
Write $w_N$ for its centred residual norm. Use $r_N$ as the complementary coordinate in this projected problem. The previous small assignments are temporary, with maximum chord $\rho_I$. At the end of the window we use all of $\nu$ again.

Put $\sigma=\delta/100$, take $\epsilon<\sigma/100$ and
$\xi<\epsilon/1000$. Test previous small chords, their individual
mass errors and $\int |u_I|^2d\mu$ at $k^{-\sigma}$, old chords
at $k^{-D'+C_3+5}$, (12)'s integral with $I\cup N$ at $k^{-D'+4}$,
$R_\nu\le k^{2\xi}$, and $|l|+\max|\eta_i|\le k^{-.8}$.
Also test the change in each log ratio $|u_i|/y$ on $\nu$ for
$i\in O$ at $k^{-.2}$. These tests start strictly since $T_{I\cup N}\le T_I$. Use the incoming weights in (11) with the log change test, and $u_i^2\le T_{I\cup N}$ on $\mathcal B$. Thus
$m_i\le k^{-.98}R_\nu+k^{-D'+4}$ by (11) with slack. Old pole averaging
gives
$$
 p_i'=2p_i(l-G_0\eta_i-m_i+e_i),\qquad
 |e_i|\le C\int u_i^4d\nu+O(k^2\rho_O)+\text{negligible}.         \tag{14}
$$
Indeed $2J(t)=t^2+O(t^4)$ and pole tests are stationary by
reflection. All new second moments are bounded by a fixed constant
by `PROOF_FINITE_WEIGHTS.md` (7), permutation within $N$ and the quadratic tensor bound, since at entry
the reduced energy including $N$ is $bna^2/2+o(1)$. In fact the degree two estimate gives $\sum_{j\in N}(B_j-a)^2\le Cn$ for full moments $B_j$, which are equal by symmetry. The energy can subsequently rise by at most the negligible later trace times a constant.
For the entry estimate use (13), the pole $\ell^2$ errors,
and the projection bound below. Later ratios are exponentially
small by `PROOF_FINITE_WEIGHTS.md` (10). The other covariance entries are bounded by the
tests, giving fixed field bounds by the covariance estimate. On $O$ the
log ratio change improves by `PROOF_FINITE_WEIGHTS.md` (8), since the extra term costs
$C\sqrt{R_\nu m_i}$ plus $O(k^2\rho_O)$ after collapsing old poles.
This proves (10) with additional log errors of order $O(k^{-.2})$ also from (9).
For (14) one may bound the fourth moment by $m_i$. For the pole equations centre $l$ at $T_0/(p/G_0+1/2)$ and $\eta_i$ at that value divided by $G_0$, where $T_0=l/2+\sum\eta_i=A_{\rm tot}-\sum_O a_i-R_\nu$ up to discards. We have $|R_\nu'|\le CR_\nu$ and the summed forcing is $O(R_\nu+k^3\rho_O)$ since $\sum m_i\le R_\nu$. The centred system has positive transport between the centre and the leaves, with zero sum. The unit contraction proved below for (20) gives sum norm $O(E_H+k^{2\xi})$. The centre has damping $ck$ and each leaf constant damping, so scalar integration with the bound on $m_i$ gives $|l|+\max|\eta_i|\le k^{-.95}$. The same proof gives
$k^{-1}E_H$ when $R_\nu\le P_H$ and (12) holds with the enlarged
set, since by (10) and the original score cut $q_i^2\le 2H^5$
on the core, $m_i\le E_H R_\nu/k+k^{-D'+4}$.
We use this sharper core bound below too.

On the tests, projected value, angular velocity, log mass and
divided spherical rates have error $\le k^{-\sigma/10}$ in
the comparison with $h_N$, after removing later centred teachers.
Indeed collapse previous assignments at cost $C P_H k^{-\sigma}$
in value, old assignments at cost $Ck\rho_O$, and use orthogonality
or $\sum J(u_i)\le b$ on pole errors. For $\mu$ the omission costs
$C\sqrt{R_\nu(\max m_i+k^{-\sigma}+S_f/(d-k))}$ plus exponentially
small terms by covariance and Cauchy-Schwarz. The Lipschitz bound on spherical
second derivatives on great circles is $O(1+R_\nu)$ by `PROOF_FINITE_WEIGHTS.md` (6) on the lift, interpolating only the omitted student part. Taking second and first differences at step
$k^{-\sigma/7}$, and integrating from the equators by reflection,
gives the claimed bound. The two costs in the second difference are $O(k^{-\sigma/2+\xi+2\sigma/7}+k^{2\xi-\sigma/7})=o(k^{-\sigma/10})$. The collapsed pole terms already satisfy the required estimate through order two by the kernel Hessian and the covariance bound. On good labels the later terms cost
exponentially little even in the $r_N$ average since $|u_{\rm later}|^2/r_N^2\le |u_{\rm later}|^2/y^2$ and we can use `PROOF_FINITE_WEIGHTS.md` (10).
For a reflected error field of spherical $C^2$ norm $b_e$, the spherical gradient component divided by the corresponding coordinate is $O(b_e)$ by integration along a meridian from its equator. For $r_N$ average these log rates with weights $u_j^2/r_N^2$ outside $N$. The omitted teacher terms in this average and in the common angular subtraction are negligible by the ratio bound. These divided estimates concern spherical rates or their differences. In particular all previous components and $y$ divided by $r_N$
have absolute log speed at most $C k^{-\sigma/10}$.
For mass, $|(\int d\mu)'|\le Cn+Ck^{-\sigma/10}R_\nu$ since
$|h_N|\le C|z_N|^2$ by the new covariance bound. Previous small
pole mass errors improve by their individual damped equations
as in (14), with forcing bounded by $C(|l|+\int |u_I|^2d\mu+
P_H\rho_I^2+k^2\rho_O)$, using Taylor at the poles for both
tests and sources. Here $\rho_I$ is their maximum chord. Use
the improved projection and chord bounds below for this forcing.
For clarity, the full norm comparison used at entry and exit
with (13) follows by first collapsing the old assignments
(norm cost $Ck\rho_O$ by the feature derivative), then charging
their mass errors by $C\sqrt k\max|\eta_i|$ and the mean by
$|l|/2$. For the remaining $\nu$, conditioning on the small
axes loses squared norm at most
$C R_\nu^{3/2}\sqrt{\max m_i+S_f/(d-k)+B_W}$, where $B_W$
is the trace on still omitted lines. This follows by subtracting
the student kernel double integrals, applying the Lipschitz bound
for $J$ and then Cauchy-Schwarz with the omitted covariance.
At entry include the arriving lines in the omitted set for this
estimate, then use `PROOF_FINITE_WEIGHTS.md` (7) to restore them. At exit omit only
future lines. The norm comparison for the enlarged small block follows by orthogonal projection. Indeed the squared conditional projection error on $\mu$ costs
at most $C R_\nu^{3/2}(\int |u_I|^2d\mu)^{1/2}$, and previous
assignments cost $C P_H$ times chord plus summed mass error.
All estimates are on prefixes.

### Incoming estimates

Freeze $L,\lambda$ at entry for the window scales $K=L+n+2$ and $s=t-t_a+a^{-1}\log\lambda$. In particular $e^{as(t_s)}=\lambda k^{-F}$. Write $q$ now for the arriving marks. By sign pairing as in `PROOF_FINITE_WEIGHTS.md` (8), relative to $r_N$ each new angular log rate is $a U_{\rm W}(u_i)$ minus the projected student quotient up to $O(k^{-\sigma/10})$. The quotient is nonnegative. A trial bound $C|q|e^{as}$ on $|z_N|/r_N$ gives integrated excess over $a$ at most $C(|q|^2e^{2as}+k^{-\sigma/11})$ until $|q|e^{as}=c_0$ for small fixed $c_0$. This improves the trial bound. The same bound controls absolute log mass change. After crossing, the remaining time to an incoming endpoint is $O(1+\log_+(|q|e^{as}))$ at bounded rates. Thus the mass multiplier is at most $C(1+|q|e^{as})^C$. Integrating against the initial Gaussian marginal gives trace $\int |z_N|^2d\mu\le CK^2 e^{2as}$ when $ne^{2as}\ll1$, since all fixed moments of $|q|/\sqrt n$ are bounded. At small ratio the projected arcsine arguments stay away from the endpoints and the quotient is at most $C\int v_i^2d\mu$. For $|q|e^{as_0}\le c_0$ integration to $s_0$ gives
$$
 \frac{u_i(s_0)}{r_N(s_0)}= f q_i e^{as_0}\exp O((|q|^2+K^2)e^{2as_0}+k^{-\sigma/11}),
 \qquad f=y(t_s)/(\lambda r_N(t_s)) .                            \tag{15}
$$
Here $f=1+O(H^{-8})$ on the principal class and $f\le1+O(H^{-8})$
elsewhere in $\mu$. The same factor occurs in every coordinate, even when it is arbitrarily small. A zero factor stays zero.

### Arrival with a diverging effective size

Pass to subsequences at each start. If $K\to\infty$ and $L\ge1$ put $h=\log K$. For $L<1$ put $h=\log K+\log(1/L)+\log\log H$ and use this argument if $K\ge h^{1000}$. In both cases $\log K\le h\le(\log H)^C$, $K\ge h^{1000}$ eventually and $e^{-h}\le L\le K$. We give the clock argument for these scales. The clock measures the accumulated growth of a lifted coordinate while the new poles have little mass. A bin of large marks gives an upper bound on the time still available once the clock passes a specified value. This bound will control the mass of all large marks together.

Start at $s_0=-F_1h/a$. Set $J_c=D_c h$ and use grid spacing $K^{-6}$. Keep as background the principal rows with $|q|\le K^2$, $|\sum q_i^2-n|\le h^{-12}\max(n,K{\bf1}_{n<K/4})$ and every score $s_i=q_i^2/2<h^5$. All other rows of $\mu$ are tails. Only failure of $|q|\le K^2$ or of the displayed sum test makes a tail ineligible for insertion. A score at least $h^5$ excludes a principal row from the background and still permits insertion if these two tests pass. Each other tail may be inserted once, into a class near a new signed pole. Write $M_c,b_c$ for the background moments of $r_N$ and each new coordinate respectively, $L_c=M_c+nb_c$, and $p_{\rm new}$ for the inserted mass per axis. All axes have equal moments and inserted masses by symmetry. Activate at $b_c=1/4$ and stop inserting at the first hit $p_{\rm new}\ge .1$, including a jump to this level.

Use the lift
$$
 u_i=\sqrt{b_c}\,y_i/Z,\quad r_N=\sqrt{M_c}\,y_o/Z,\qquad
 Z^2=M_c y_o^2+b_c\sum_i y_i^2,\quad Z(s_0)=\sqrt{M_c(s_0)}.
$$
Write $V=\int_{\rm background}J_4(z_N\cdot v_N)d\mu(v)$, $d_c=b_c+p_{\rm new}-a$ and
$$
 \mathcal C=(a-p_{\rm new})\sum_i(2J_4(u_i)-u_iJ_4'(u_i))-2V+z_N\cdot\partial V .
$$
Represent inserted rows by poles for estimates only. The resulting field is $d_c|z_N|^2/2-(a-p_{\rm new})\sum J_4(u_i)+V$. Thus each physical new component has log rate
$$
 -d_c+(a-p_{\rm new})G(u_i)-\partial_i V/u_i+\mathcal C
$$
and each complementary component has common rate $\mathcal C$, up to representation and outer errors for the lifted motion. For actual future coordinates use only their negligible contribution to the complementary average. This follows by adding $-2h_N$ to the spherical component log rate. Choose $Z'/Z$ to cancel the common angular subtraction, so that
$$
 (\log|y_i|)'=(a-p_{\rm new})G(u_i)+\epsilon_i,\quad
 (\log y_o)'=\epsilon_o,\qquad
 (\log(\text{row length}/Z))'=\mathcal C+\text{representation and outer errors}.
$$
Here $\epsilon_i$ includes $-\partial_iV/u_i$ and the subtracted half log moment error. At each active grid insert eligible unassigned tails for which
$$
 |y_i|\ge e^{J_c}\max(1,\max_{j\ne i}|y_j|).
$$
Use the incoming values. We prove strict improvements on a provisional horizon $C_{F_1}h+C'\sqrt K$ through hit. The charge is the mass of each tail at first insertion or current truncation, summed once per label.

**Initial bounds.** At $s_0=-F_1h/a$ the large-mark and sum-failure costs, including tilt and pre-hit gain, are $O(e^{-cK/h^{24}})$ times the initial prefactor. Indeed for $n\ge K/4$ use tolerance $nh^{-12}$, otherwise $Kh^{-12}$, by the exponential moment `PROOF_FINITE_WEIGHTS.md` (48), and for $|q|>K^2$ use $e^{-c K^4}$ against the polynomial tilt. Cauchy-Schwarz can halve either exponent. The gain $e^{C(F_1h+\sqrt K)}$ is absorbed. Initial score deletion costs $O(K(1+h^5)e^{-h^5})$ in relative moments up to a constant by direct integration. The retained squared radius multiplier from the incoming part is $1+o(h^{-20})$, and (15) has relative error $o(h^{-20})$ there including $H^{-8}$. This yields $M_c=(1+o(h^{-20}))L$, $b_c=(1+o(h^{-20}))Le^{-2F_1 h}$. Use $Z(s_0)=\sqrt{M_c(s_0)}$ in the lift. The initial complementary modulus is $1+o(h^{-20})$, and the absolute values of the other moduli on eligible labels are $|q_i|(1+o(h^{-20}))$ on principal labels and $f|q_i|(1+o(h^{-20}))$ on ordinary tails. The incoming mass comparison is relative to each label's initial mass. The small prefactors need no lower bound.

**Moment bounds.** Test the projected moment and retained individual rate errors in supremum and absolute integral at $h^{-10}$, the integral $\int b_c/L_c$ at $h^{-25}$, assignment charge at $e^{-10J_c}$, chords at $e^{-J_c/2}$. All further assignments use incoming grid values, with no background deletions after the one sum cut. The projected field has no mean or complementary ambient derivative. Let the individual errors on retained rows be the deviations of the component log rates from $-d_c$ and zero respectively. By averaging squared components, and at inserted poles by evaluating $-2h_N(e_i)$, the half log rates of $M_c,b_c,p_{\rm new}$ have main parts $0,a-p_{\rm new}-b_c,G_0(a-p_{\rm new})-b_c$ between insertions. Denote the last error by $f^p$ on positive pole mass. Before hit, collapsing the inserted rows and omitting unassigned tails costs $O(K e^{-J_c/2}+e^{-10J_c})$ through order two on these tests, since $p_{\rm new}\le .1$ before the hitting jump. By reflection this also bounds the divided errors. Then $M_c\asymp L$, $b_c,p_{\rm new}$ are bounded above by negative drift, activation takes $O_{F_1}(h)$ with $\int_{\rm pre} b_c\le C$, and $b_c\ge c$ from activation to hit by the positive drift below $.25$. Below $.1$ the log pole/background ratio gains at least a constant, so $\int_{\rm waiting}p_{\rm new}\le C$. After hit the sum floor and this ratio on excursions give a pole floor. Indeed while waiting the half log rate of $b_c$ is positive below $.25$ and bounded away from zero. On positive pole mass the half log ratio rate is $(G_0-1)(a-p_{\rm new})$ up to the rate errors and insertions only increase the ratio. Integrate backwards from the last waiting value using $b_c\asymp1$ on the active interval. The hit jump is at most the charge. After hit, on excursions of $p_{\rm new}$ below $.1$ the background stays above a constant if it started there, or the sum $b_c+p_{\rm new}$ has positive drift below $.25$. Thus the sum has a constant floor, and the increasing ratio on each such excursion gives a constant pole floor.

Either $n\ge K/4$ or $M_c\gtrsim K$. Hence $b_c/L_c\le C/K$ and $L_c\asymp K$ while active through hit. The integral of $b_c/L_c$ is $O((F_1h+C'\sqrt K)/K)=o(h^{-25})$ on the proposed prefix, without assuming the deadline. The sum cut controls $M_c+b_c\sum q_j^2$ to $O(h^{-12}L_c)$ throughout. Log subtraction then gives retained mass multiplier comparable to $L_c/L$, and square $\le Ch^5 b_c/L_c$. The mixed moment costs $Cb_c^2/L_c$ by integrating $q_i^2q_j^2$ with the starting factor $L$ cancelling. In the sign estimate `PROOF_FINITE_WEIGHTS.md` (15) on the projected coordinates the sign tail is at most $CK e^{-cK/h^5}$. In detail, for retained rows the tested individual errors give physical squared components comparable to $b_c q_i^2/L$ and $M_c/L$ times starting mass. Summing and using the sum cut proves the length comparison on the same prefix. The series gives $|\mathcal C|\le C\sum u_i^4+C|z_N\cdot\partial V|+2V$. Sign pairing as in `PROOF_FINITE_WEIGHTS.md` (15) gives $0\le \partial_iV/u_i\le C b_c^2/L_c$ plus the sign tail, using the mixed moment for each transverse square, also with equal indices. Indeed the paired bound averages $Cv_i^2\sum u_j^2v_j^2$ where both signed arguments are within $1/2$, and the exceptional probability follows by the sign exponential moment with maximum square $Ch^5/K$. These bounds apply to arbitrary eligible tests for the divided student term. For retained rows use $nb_c^2/L_c^2\le b_c/L_c$. The common, own and paired costs are $O(h^{10-25}),O(h^{5-25}),O(h^{-25})$, respectively, with pointwise improvement too. Pole averaging costs the paired bound and chord and charge errors. The outer comparison error integrated even over $e^{8h}$ is smaller than every $e^{-C'h}$. This verifies the rate tests on their own prefixes.

**Insertion.** In the lift $Z^2\gtrsim M_c\gtrsim e^{-h}$ on eligible labels. Up to $b_c=e^{-C_{\rm pre}h}$ the cubic test for twice the initial modulus costs at most $Ce^{(5-C_{\rm pre})h}(F_1h+C'\sqrt K)$ using $|q|\le K^2$. From there activation takes $O(h)$ with constant independent of $F_1$. Choose $C_{\rm pre}>15$, later $2F_1>C_{\rm pre}+2$. Thus the preactivation bounds cost $e^{Ch}$ independently of $F_1$. At insertion all other modulus ratios and the reciprocal start at most $e^{-J_c}$. The witness retains at least $1-o(1)$ times its insertion modulus by the lift equation. Test each competing modulus divided by the witness modulus at $e^{-.9J_c}$. Its directional square is at most $e^{-1.8J_c}$, so its positive log gain is $o(1)$ on the proposed horizon by the lift equation. This improves the ratios. The complementary modulus stays bounded, and $M_c/b_c\le CK$ from activation through hit. This gives chord $\le e^{-.8J_c}$ for large $D_c$.

**Deadline.** Put $\mathcal T(v)=\int_{s_{\rm act}}^v (a-p_{\rm new})b_c/L_c\,ds$, integrating from activation up to $v$ while waiting. The bin for axis $i$ uses $q_i^2/2\in[j,j+1]$, $h^5\le j\le K/h^{14}$, other scores $\le10h$ and the sum cut on the other $n-1$ squares about $n-1$ with half the original tolerance. The remaining Gaussian failure is $o(1)$ conditional on the bin by the same exponential moment and $Ke^{-10h}=o(1)$. Even the designated square fits the whole-sum tolerance. Integrating the density $e^{-s}/\sqrt{\pi s}$ and using $L\ge e^{-h}$ gives mass $\ge e^{-j-O(h)}$. The incoming and product errors are relative here. Let $Z_{-i}^2=Z^2-b_c y_i^2$. While $Z_{-i}^2\ge L_c/2$ and the other moduli are at most twice their initial sizes, their log changes cost $O(h\int b_c/L_c+h^{-10})=o(1)$. The omitted mean fraction is $O(1/K)$. Thus $Z_{-i}^2=(1+o(1))L_c$, improving both tests. For any eligible coordinate the errors $\epsilon_i,\epsilon_o$ in the lift have absolute integral $O(h^{-10})$ by the divided estimate for $V$, the subtracted moment errors and the chord and charge bounds. The exact reciprocal equation is
$$
 (3/y_i^2)'=-\frac{6G(u_i)}{u_i^2}\frac{(a-p_{\rm new})b_c}{Z^2}-2\epsilon_i(3/y_i^2).
$$
The integrating factor for the last term is $1+O(h^{-10})$. Up to square $\rho$, the decrement of $3/y_i^2$ from the lift equation after the integrating factor is at least $(1-o(1))(1-\rho)(a-p_{\rm new})b_c/L_c$. For fixed slack $\zeta>0$ choose $\rho$ small. A clock value above $(1+\zeta)3/(2j)$ at $v$ forces this crossing by $v$ or at activation if already above. If the crossing preceded activation, the same reciprocal identity from $s_0$ gives a decrement at most $O_{F_1}(h/K)$ before activation, using $Z_{-i}^2\asymp L_c$ and bounded $G(u_i)/u_i^2$. The initial reciprocal is $\gtrsim h^{14}/K$, whereas at crossing it is $O(b_c/L_c)=O(1/K)$. Hence the crossing is in the active interval. Then $y_i^2\gtrsim K$, and the same reciprocal inequality with $b_c\gtrsim1$, $Z_{-i}^2\le CK$ gives square $\ge1/2$ in bounded additional time if available. The lift equation then gives a positive log growth rate up to integrably small errors, and hence assignment within $O(J_c+h)$. No transverse competitor can assign earlier.

Until assignment the previous failed grid test, or the preactivation bound, bounds $\log|y_i|$ above by $O(J_c+h)$. Hence $\int u_i^2\le C(J_c+h)$ by $G(u_i)\ge u_i^2/6$. The other fourth powers integrate to $O(h^2\int nb_c^2/L_c^2)$. With $\mathcal C\ge-C\sum u_i^4$, $Z^2\gtrsim e^{-h}$, $Z(s_0)^2\le CK$, this loses at most $O(J_c+h)$ in log mass. After assignment subtract the log $b_c$ equation from the individual log mass equation. The gain is $4\beta(a-p_{\rm new})$ up to integrable errors, $\beta=b-1/2>0$. The waiting pole integral and endpoint $b_c$ logs are bounded. Comparing with the bounded pole mass proves $4\beta a(t-v)\le j+O_\zeta(h^4)$ through waiting, also if the delay alone uses the available time. For $j=\lceil\sqrt K\rceil$ the clock grows at least $c/K$ while active. This forces hit on the proposed horizon for large fixed $C'$.

**Upper charge.** For the upper charge use level $w=\max(\lceil h^5/2\rceil,\sum_{s_i\ge h^5}\lfloor s_i\rfloor)$. For any small $\zeta'>0$ the exponential moment of the sum of counted floors at $1-\zeta'/4$ is bounded by $(1+C_{\zeta'}e^{-\zeta'h^5/4})^n=1+o(1)$. Hence a counted level $w$ costs $\le e^{-(1-\zeta')w}$ up to its prefactor. For $w\ge K/(3h^{14})$ bounded pre-hit rates cost $o(w)$ in log gain. Otherwise use $f=1$ for principal rows and divide all new ordinary moduli by $f$ for the lower comparison. They lose $1+o(1)$ at most by positivity of $a-p_{\rm new}$, and $M_c y_o^2/f^2\ge(1-o(1))M_c$. Thus $Z^2/f^2\ge(1-o(1))L_c$. Small scores stay within twice their initial upper bound by the cubic test. For a counted coordinate take as threshold the first of $u_i^2=\rho_A$ and $|y_i|=e^{J_c/2}$, with $\rho_A$ sufficiently small in terms of $\zeta$. It cannot occur before activation since the adjusted reciprocal $3f^2/y_i^2$ has decrement $O_{F_1}(h/K)=o(1/w)$ and terminal value $O(1/K+e^{-J_c})$. Up to threshold $6G(u_i)/u_i^2\le1+C\rho_A$. Integration of the adjusted reciprocal therefore gives clock $\ge(1-\zeta)3/(2s_i)$, $s_i=q_i^2/2$, for the counted coordinate. For levels below $K/(3h^{14})$ the bin $\lceil(1+4\zeta)s_i\rceil$ is eligible and gives the deadline from this threshold since $(1-\zeta)(1+4\zeta)>1+\zeta$.

Before the first cutoff $\max|y_i|=e^{J_c}$, the log gain is $O(J_c+h)$ by $Z\le C\sqrt K e^{J_c}$, the lower initial bound, and the upper bound $\mathcal C\le C b_c^2/L_c$ plus negligible errors from sign pairing, costing $C\int b_c/L_c+o(1)$. After cutoff only counted indices can matter since the witness retains at least $1-o(1)$ times its cutoff modulus and the uncounted moduli stay $O(h^{5/2})$. Their squared directions are then $O(h^5e^{-2J_c})$. The adverse quadratic part of the log mass rate integrates to $O(1)$. Indeed $d_c'/2=-(b_c+G_0p_{\rm new})d_c+(G_0-1)p_{\rm new} b_c$ up to integrably small errors and positive jumps, with $b_c\gtrsim1$. The remaining cost per counted index is at most $4\beta a\int u_i^4$. Before the threshold this costs $o(1)$ per index after cutoff because $Z^2\gtrsim e^{2J_c}$ and $|y_i|\le e^{J_c/2}$. From threshold to first entry into square at least $1-\gamma_A$, apply the deadline and save the factor $(1-\gamma_A)^2$. At first entry into this cap after cutoff every competitor has actual modulus ratio $O(\sqrt{\gamma_A})$, and the lift gives log ratio derivative $\le(C\gamma_A-.9/6)u_i^2+|\epsilon_i|+|\epsilon_j|$. This remains strictly contracting in integrated square even on cap exits for small $\gamma_A$. The cutoff witness supplies $|y_i|\gtrsim e^{J_c}$ at that cap. Indeed while competitor ratios are at most twice this initial bound, $G(u_j)\le C\gamma_A u_i^2$ and $G(u_i)\ge u_i^2/6$. Integration improves the ratio bound, and the modulus $|y_i|$ of the cap coordinate itself grows at log rate at least $.9u_i^2/6$ up to the lift error. Within another $C(J_c+h)$ integrated square, assignment is forced at the next grid if still available. The final partial step costs at most $K^{-6}$ in integrated square. Hence the total log gain is at most
$$
 (1-\gamma_A)^2(1+4\zeta)\sum_{\rm counted}s_i+
 O_\zeta((h^4+J_c)\#\mathrm{counted}+J_c+h).
$$
Choose $\gamma_A$ then $\zeta$ so the coefficient is below one. Since $\#\mathrm{counted}\le w/(h^5-1)$ and $\sum s_i\le w+\#\mathrm{counted}$, the gain is $\le(1-\kappa_A)w$. Take $\zeta'<\kappa_A/2$. At the artificial floor with no counted score the cubic estimate precludes cutoff. The upper bound before cutoff then costs $e^{Ch}$ in mass. For the principal class the counted levels cost at most $CL e^{O(h)}\sum_{w\ge h^5/2} e^{-\kappa_A w/2}$. The only other principal failures are the large-mark and sum failures. For the two ordinary tails retain their separate initial Gaussian upper prefactors $k^{-\delta/2}$ and $k^{-D'+1}$ up to fixed factors, even at the no-score floor and for the ineligible failures. The principal cost is $o(e^{-10J_c})$ and each ordinary cost is at most its own prefactor times $e^{Ch}$, also $o(e^{-10J_c})$. These estimates cover both the sum of incoming insertion masses and the unassigned mass at any truncation. They use Gaussian bounds before the assignment choice.

**Extension.** At every grid include the proposed charges on the incoming side. The chord bound controls the new pole error on the outgoing side, and the injected mass is within the charge bound. The other moments of the retained class do not jump. The strict rate improvements above apply on both sides. There are finitely many grids and the bounds are uniform up to contact. Freeze at hit, with no further insertion. In the extension the common mean term in the projected problem is zero. The row dependent term $\mathcal C$ remains in the rate errors, so eliminating the pole deviation between the two moment equations gives
$$
 (\log (b_c/p_{\rm new}^{1/G_0}))'/2=-\theta b_c+\text{integrably small error}.
$$
By the pole bounds, integrating the reciprocal gives $b_c\asymp(1+t)^{-1}$ from hit. The pole deviation solves a damped equation with input $O(b_c+|f^p|)$, hence $\int (b_c+|p_{\rm new}-a|)=O(h)$ through $e^{8h}$. The sum cut and log subtraction still bound the retained squares by $Ch^5/K$. In absolute integral the common maximum error on the extension tests costs $O(h^6/K)$ plus exponentially small errors. In fact the own and common teacher corrections are bounded by $C|a-p_{\rm new}|h^5/K$ using the retained maximum square, and the student corrections by $C b_c h^5/K$ plus the sign tail. Thus the time factor for these bounds is supplied by $\int (|a-p_{\rm new}|+b_c)$, even if $e^{8h}$ exceeds every fixed power of $K$. Here test the retained and moment errors at $h^{-5}$ in supremum and absolute integral, chords and unassigned mass at $e^{-J_c/3}$. Indeed the retained coordinate bound gives $\sum u_i^4\le Ch^5/K$, and the paired term costs $C h^5 b_c/K$ plus the sign tail. Pole replacement and unassigned errors cost $O(K e^{-J_c/3})$ per unit through spherical order two by `PROOF_FINITE_WEIGHTS.md` (6). The covariance estimate for the background and the remaining pole errors gives integrated field $O(h)$, so unassigned gain and chord gain are $\le e^{Ch}$ with coefficient independent of $D_c,F_1$. This improves the $h^{-5},e^{-J_c/3}$ tests for large $D_c$. In the last half select $b_c+|p_{\rm new}-a|\le Ch e^{-8h}$. Summing pole discrepancies and using $\sqrt b\, n b_c$ as an upper bound on the centred background norm gives $w_N\le C e^{-6h}$ including chord and unassigned errors. The mass is $O(K)$, and integrating the relative $M_c$ error gives $M_c\ge L/2$. This extension need not be polynomial in $K$. Its logarithm is $8h$, exactly the quantity used in the estimates.

Choose $D_c$ above the fixed preactivation, chord and extension losses, then $F_1$ sufficiently large. Constants multiplying $h$ in the preactivation modulus and extension growth bounds are independent of $F_1$. All comparisons on the grid and extension thus close by first contact.

### The other size range

In the remaining case take a bounded-$K$ subsequence or $L<1$, $K<h^{1000}$. Then $L\le C$ and $n,\log_+(1/L)\le(\log H)^C$. Choose $R=r_{\rm test}=(\log H)^{C'}\to\infty$ so large that
$$
 n^4+\log_+(1/L)+1\le R .
$$
At $s_b=-1000\log R/a$ the bin $R^{50}\le q_1\le2R^{50}$, $|q_j|\le R^{-200}$ otherwise, costs $O(R^{100}+n\log R+\log_+(1/L))$ in negative log mass. Its marks are inside the cut. At $s_c=-10\log R/a$ the integrated trace from $s_b$ is $O(K^2R^{-20})=O(R^{-18})$, the mass is bounded, and the paired quotient in `PROOF_FINITE_WEIGHTS.md` (8) bounds the integrated student quotient by $O(\sqrt{\log R}\,R^{-9})$. Thus the first ratio reaches $R^{40}/2$ by (15) and $U_{\rm W}\ge1$. Apply (15) first at $s_b$ and integrate the lower log rate from there, losing $o(1)$ in the logarithm to the student quotient. Each other ratio is $O(R^{-260})$ at $-60\log R/a$, then grows by at most $C R^{50\pi/2}$. The mass at $s_c$ with $v=r_N+\sum_{j>1}|u_j|\le R^{-20}$ is at least $e^{-R^{120}}$ after bounded rates over $O(\log R)$.

Put $E_N=w_N^2/2$ for the centred projected energy on $\mu$, and write $D_p=-h_N(e_1)$, $F_p=a-\int z_1^2$, $H_p=\alpha a-\int z_1\arcsin z_1$, $\alpha=\pi/2$. The kernel series gives $F_p\le D_p/b\le H_p/\alpha$ since $J(t)\le bt^2$ and $tJ'(t)/J(t)\le\alpha/b$ by monotonicity of the tilted mean degree. Here integrals of features are against $\mu$. The identity $2E_N=\int h_N d\mu+naD_p$ uses equal new moments by symmetry. Take local entry at the first $s\ge s_c$ with $E_N\le1/R$, including $s_c$ if appropriate. Before this entry, on every available prefix,
$$
 \int_{s_c}^s D_p
 =\frac{2\int E_N}{na}+\frac{R_\mu(s)-R_\mu(s_c)}{4na}+o(1)
 \ge c(s-s_c)/R^2-C .
$$
The perturbation costs $O(k^{2\xi-\sigma/10}R^{400})=o(1)$. Both $H_p$ and $H_p-F_p$ have positive prefix slopes of this order, without pointwise positivity. The angular subtraction differs from its pole value by $O(nv)$ using angle Lipschitz continuity on sources of length at least $1/2$ with mass $O(n)$, and a quadratic bound on shorter sources. The paired quotient in `PROOF_FINITE_WEIGHTS.md` (8) bounds transverse growth by $F_p+O(v^2)$ before subtraction. More explicitly the log rates of $r_N$ and $|u_j|$ for $j>1$ are at most $-H_p$ and $F_p-H_p$ respectively, plus $Cnv+O(k^{-\sigma/10})$. Since $H_p-F_p\ge(1-1/\alpha)H_p$ and $H_p\ge\alpha D_p/b$, both main parts have negative integrated upper bounds of the required order. On $v\le R^{-10}$ the $O(R^{-9})$ rate error is smaller than the slope. Integrating gives $v\le C R^{-20}e^{-c(s-s_c)/R^2}$. The value differs from $-D_p$ by $O(nv)$ plus the outer error. Hence at $R^{400}$ the gain would be at least $\exp(cR^{398}-C)$, contradicting the linear mass bound. All this works with no transverse indices for $n=1$. On earlier truncated intervals one uses only the bounded rates. Hence $w_N\le\sqrt{2/R}$ at entry. All bounded-rate multipliers after $s_b$ up to this entry are at most $E_H$.

### Local continuation and the simultaneous tests

We record the pole estimate corresponding to (5) used for weighted tails.
For a small fixed angular cap about any signed pole of the projected
block, with outward angle $\phi$,
$$
 \partial_\phi h\ge -C(g+w^{4/3})\phi .                           \tag{16}
$$
The pole terms in (5) have derivative bounded in absolute value by $C\phi\max_i |h(e_i)|$, using $|J'(t)|\le\alpha |t|$ on the transverse coordinates and $|(\cos\phi)'|\le\phi$ on the pole coordinate. Apply (4). The pure difference has nonnegative derivative in small
coordinates as above, and nonpositive derivative in a coordinate
$t$ sufficiently close to one. Indeed after division by $\arcsin t$
the latter derivative is the difference of expectations of $v^{2j}$
under probabilities proportional to $j\eta_j^{\rm ker} t^{2j}$ and $\eta_j^{\rm ker}$.
Their mass differences have successive signs $-,+,-$ by unimodality
and the strict signs at indices 1 and 2 for $t$ near one
($\sum j\eta_j^{\rm ker}/b=\pi/(4b)\in(1,2)$). Thus differences of upper
tails starting at 2 go from positive to negative at most once.
Their sum is positive since the first mean tends to infinity by
$J''(t)$ and the second is finite. Weighting by $v^{2(j-2)}$
preserves nonnegativity, proving the claim by summation by parts.

For the mixed part, condition on transverse signs and write
$A_1=|v_i|\cos\phi$, $d_1=|v_{\rm tr}\cdot u'|\sin\phi$
with $|u'|\le1$. The mixed part on the transverse coordinates
alone is increasing. For the remaining
$[J(A_1+d_1)+J(A_1-d_1)]/2-J(A_1)-J(d_1)$, away from $|v_i|=1$
the series gives a positive derivative term
$\ge c\cot\phi\,A_1^2d_1^2$ and total adverse term
$\le C\tan\phi\,A_1^2d_1^2$ by absolute convergence. Near one put
$P=\arcsin(A_1+d_1)-\arcsin(A_1-d_1)$ and
$N=\arcsin(A_1+d_1)+\arcsin(A_1-d_1)-2\arcsin A_1$.
Then $2\arcsin d_1\le .05P$ by the large derivative there, and
$N/P\le(\sqrt2-1)d_1/(1-A_1)$ for $d_1>0$. Indeed dropping
$(1+t)^{-1/2}$ in the two half integrals increases the upper to
lower ratio, and the resulting difference-to-sum ratio divided
by $v=d_1/(1-A_1)$ equals $2/[(2+S)S]$,
$S=\sqrt{1+v}+\sqrt{1-v}\ge\sqrt2$. Since
$A_1\tan^2\phi/(1-A_1)\le(1+\cos\phi)/\cos\phi$, the derivative
$[d_1\cot\phi(P-2\arcsin d_1)-A_1\tan\phi\,N]/2$ is nonnegative.
Continuity handles zero. This proves (16).

Continue the centred new comparison until $w_N\le k^{-\xi/3}$,
stopping immediately if already there. By (4) and the rate error
the derivative of $w_N^2/2$ is at most $-g^2/2$ above this level.
Indeed the projected row velocity error is $O(k^{-\sigma/10}\sqrt{R_\mu})=o(g)$ there. Integrating $2w_N/g^2$, $2w_N/g$ and $2w_N^{7/3}/g^2$ against decreasing norm from the entry norm $w_b$ gives
$$
 \text{duration}\le C\sqrt n\,k^{\xi/3},\quad
 \int g\le C n^{1/4}\sqrt{w_b},\qquad
 \int w_N^{4/3}\le C\sqrt n\,w_b^{1/3}.                          \tag{17}
$$
These fit the window and both integrals are bounded. In the clock they cost $O(K^{1/4} e^{-3h})$ and $O(\sqrt K e^{-2h})$, and otherwise $O((n/R)^{1/4})$ and $O(\sqrt n R^{-1/6})$ by the choice $R\ge n^4$.
In the clock case the row path length on $\mu$ is
$\le C K^{1/4} e^{-3h}+o(e^{-2h})$ by the rate comparison, so
the square root of the $r_N^2$ moment stays $\gtrsim\sqrt L$.
In the other case restrict the principal marks to a ball of radius
$\exp(-C r_{\rm test}^{401})$. By (15) and bounded log speeds to
entry this leaves arbitrarily small new length and mass at least
$E_H^{-1}$ since an inscribed cube gives probability at least $\exp(-C n(R^{401}+\log(n+1)))$ and the incoming log mass and later rates give the same lower scale.
The small-angle estimate after (5) and the bounds (17) keep the new length
small. For the mass lower bound use
$h\le C(g+w_N^{4/3})+C\phi\partial_\phi h$ at small $\phi$.
Indeed in (5) the mixed terms grow as powers of $\sin\phi$ of
degree at least four, and the pure difference at small $t$ is
$\le C t^2 v^2(1-v^2)$ by the kernel series and the finite endpoint
derivative, with derivative $\ge c t v^2(1-v^2)$ by the pair
1,2 in the covariance. The pole terms satisfy the bound in (4).
Integrate using $\phi'=-\partial_\phi h+O(k^{-\sigma/10})$, which gives $\int\phi\partial_\phi h\le\phi_{\rm in}^2/2+O(k^{\xi-\sigma/10})$.
Thus this mass stays $\gtrsim E_H^{-1}$.
The integral of the previous small squared projection on $\mu$ is bounded by a negative power of $k$
as proved next, so both lower bounds give $L_{\rm out}\ge E_H^{-1}$.
The mass upper bound is polynomial in $H$ by the clock exit
or the linear bound to $r_{\rm test}^{400}$ and the row length
estimate (17).

### Closing the window estimates

1. For the previous small and fixed old assignments compare
   transverse components to the assigned axis. Components outside
   $N$ other than future coordinates have ratio changes by at most
   a factor two by the divided comparison, and future coordinates
   are negligible relative to $y$. For new coordinates up to the
   incoming comparison endpoint use upper log rate
   $a+C|z_N|^2+O(k^{-\sigma/10})$ by `PROOF_FINITE_WEIGHTS.md` (8). Thus the factor
   on the initial chord is at most $C k^\epsilon$ on previous
   small assignments and $C k^\epsilon/\lambda$ on fixed old
   ones, using (8),(11) and the shift. After this, in the clock
   case the upper rate is
   $a-p_{\rm new}-b_c+(a-p_{\rm new})(U_{\rm W}(u_j)-1)$ plus
   $O(e^{-J_c/5}+k^{-\sigma/10})$. The linear part integrates
   from the incoming point to at most
   $\tfrac12\log(C/b_c(s_0))+O(1)=O_{F_1}(h)$ by integrating the background equation.
   The own term costs $o(1)$ on the chord tests. In the other
   case bounded rates cost $E_H$ in multiplier. In the local
   continuation the upper rate is $Cg+C|z_N|^2+O(k^{-\sigma/10})$
   by (4), `PROOF_FINITE_WEIGHTS.md` (8). Thus the two initial factors above lose at
   most $E_H$ and the chord tests strictly improve. Assigned
   mass multipliers are at most two by the value comparison and
   $|h_N|\le C|z_N|^2$.
2. On principal labels the contribution to $\int |u_I|^2d\mu$
   is at most $C k^{-\delta/4}R_\nu$ by the divided comparison.
   For ordinary tails use the integrated incoming tilt, then
   the positive half log speed of mass
   times $r_N^2$ costs $O(h)$ through the clock extension by the upper bound on $\mathcal C$ and the integrated extension field, even after insertion. In the other case
   use bounded rates over $O(r_{\rm test}^{400}+\log r_{\rm test})$.
   This bounds the previous small square through entry.
   During (17) mass growth is bounded by (5), (17) and the integrated outer error. For an inserted label let $\phi$ be its angle to the assigned signed new pole and put $U=\min(\phi,\phi_0)^2$ for the fixed cap radius $\phi_0$. Both $|u_I|^2$ and $T_{I\cup N}$ are at most $C U$. Inside the cap, $\sin^2\phi$ is the sum of all transverse squares, so the error in its log rate is $O(k^{-\sigma/10})$ by the divided equations, with the future teacher contribution bounded using $y\le\sin\phi$. Thus the positive log rate of mass times $U$ is at most $C(g+w_N^{4/3}+k^{-\sigma/10})$ there and outside, almost everywhere. At entry this truncated cost is bounded
   by the insertion mass times $E_H$ by the next paragraph.
   Uninserted tails use their entry mass. These estimates give
   strict improvement of the previous square test, and hence also
   of the previous pole equations.
3. For an inserted tail in the clock, the squared physical
   transverse components, summed, cost at most $e^{Ch}$ times
   its insertion mass up to local entry. Indeed until hit the
   off-block components use item 2. On the other new coordinates
   add $a-p_{\rm new}-b_c+(a-p_{\rm new})G(u_j)$ as an upper
   rate to the common correction by the component equation and sign pairing. The first part
   integrates to $O(h)$ on any suffix from insertion by the
   active floor and the background equation, the own term is negligible by the
   assignment chord bound. On extension use the integrated field bound.
   This proves the claimed cost. For (12) the previous assignments
   from $\mathcal B$ use item 1 on their actual squared chords,
   losing at most $k^{2\epsilon} E_H$. The other $\mathcal B$
   labels use the charge with prefactor $k^{-D'+1}$ up to insertion
   or truncation, then this transverse estimate and the local
   argument of item 2. The nonclock case uses only the incoming
   tilt and $E_H$ multipliers before (17). Thus (12)'s test
   strictly improves. No Gaussian estimate on the total mass
   after insertion is used.

For first contact, before $s_0$ or $s_b$ use (15) and its preceding upper bounds, including the integrated Gaussian tilt. In the clock argument up to hit use the charge at the current truncation and the transverse estimates from insertion up to that truncation. During extension use the same estimates with the integral of the field only up to the current time. In the other case use bounded rates after $s_b$ up to the earlier of entry and $R^{400}$. Neither the selected late extension point nor the contradiction at $R^{400}$ is needed to improve the outer tests on these prefixes. The linear mass estimate up to hit or in the other case, the clock moment bounds on extension and (17) on local prefixes give $R_\nu\le P_H$ in succession. All comparisons therefore close by first contact and the incoming tests on the
clock grid. They yield (10) to (13) with enlarged $I$, decreased
precision in (12), and a new power saving, for example
$\delta_{\rm out}=\xi/10$ by the norm comparison and (17).
For (13)'s sharper old star estimate use the polynomial-in-$H$
mass bound on prefixes through entry (linear before hit, then
the clock moments and pole bounds on extension), and (17) after
entry. The full reduced norm is
bounded by a negative power of $k$ as well by (13) and the covariance
projection bound. For the last arrival it is the full norm.

## Estimates on a gap

The gap begins at the exit in the window argument and ends at the next $t_s$.
Its length is $\asymp x\le C kH^{C_x}$. Now $\tau\ge1$ is the
weight still waiting, $A_I=\sum_I a_i$. We prove (10) to (13) at
the end. All polynomially small input errors are with fixed exponents.
Throughout, errors of size $k^{-10}$ in rates are harmless.
Choose the precision of omitted waiting coordinates and old chords
much higher, say $k^{-40}$ after summation. The gap proof is
on the following provisional bounds, with strict improvements
given below.

* Use $E_H^{-1}\le L\le P_H$, $R_\nu\le P_H$,
  $\max f_i\le E_H/k$, (10) with enlarged constants, and (12)
  with a decreased large exponent. Test the polynomial floor for $\lambda$ with slack. Test also
  $\int(|l|+\max m_i+\max|\eta_i|)\le C_4 H$ and
  $|l|+\max|\eta_i|\le k^{-1} E_H$.
* Use a centred norm bounded by a negative power of $k$ on $I$, for example
  $k^{-\delta_{\rm out}/2}$, allowing the weight change below.
  At entry the full reduced norm is bounded by a negative power of $k$, and `PROOF_FINITE_WEIGHTS.md` (7)
  and `PROOF_FINITE_WEIGHTS.md` (10) also preserve this latter conclusion directly.
  Thus the whole covariance and field are bounded independently
  of all test powers, by the quadratic tensor and the covariance estimate. On negligible discards without a waiting cut use the
  original $e^{-c x^2}$ estimate. On the other negligible
  discards we prove polynomial mass multipliers below.

By (10),(11), the score cut and (12), on the core the old squares
are at most $E_H r^2/k$ and $\max m_i\le E_H/k$. In estimates
below let $a_*=k^{-1}E_H$ denote an upper error scale with powers
increased to absorb any fixed products of $E_H,P_H$. Put
$$
 \ell={\tau+A_I-R_\nu+B/G_0\over p/G_0+1/2},\qquad c_*=-\ell/2 .
                                                                    \tag{18}
$$
In (4) to (6) use the shifted weights $a'_i=a_i-c_*/b$ on $I$.
Thus the true mean and projected small centred field together are
$h+c_* F+(\ell-l)/2$, where $F=1-\sum_I J(z_i)/b$.
The shift is $O(a_*)$, so the weights stay in $[1/2,2R_0]$ and the norm shift costs $C\sqrt{|I|}a_*$ by orthogonality. Here $Q$ uses $I$ only.

### Mixed terms

The following estimates are uniform in the test direction. The off-span dot product can be omitted at value cost $O(k/\sqrt{d-k})$ by covariance. Interpolate with the $O(k)$ Lipschitz Hessian from `PROOF_FINITE_WEIGHTS.md` (6) by second differences at $(d-k)^{-1/8}$ to obtain $O(k(d-k)^{-1/8})$ through order two. Moving waiting source components to an orthogonal extra direction costs $C\int |u_W|dM_f$ through order two. Use (8) and `PROOF_FINITE_WEIGHTS.md` (10). For divided rates integrate from the reflected zero or use `PROOF_FINITE_WEIGHTS.md` (8) for the actual complement. On good tests waiting teachers cost $O(|u_W|^2)$ in value, $O(|u_W|)$ in gradient and $O(|u_W|^2/r^2)$ in the off-block log average. These and the old chord errors fit $k^{-20}$. We keep the waiting teachers separately on unrestricted tests. Replace old assignments by poles. The remaining student term from $\nu$ differs from its small
projection by the sign average of $J(s+t)-J(s)$,
$s=z\cdot v_I$, $t=u_O\cdot v_O$. Put $r_v^2=1-|v_I|^2$.
With additive errors at most $k^{-10}$ we obtain
$$
 \begin{array}{ll}
 \text{value difference} &\le C a_* r^2,\\
 \text{gradient difference on the lifted }(z,r)\text{ sphere}
                  &\le C a_* r |z|,\\
 0\le \displaystyle\int_\nu {\partial_{u_i}J(s+t)\over u_i}\,d\nu
             -m_i &\displaystyle\le C a_*(\sqrt Q+a_*)\quad(i\in O).
 \end{array}                                                       \tag{19}
$$
In the last line the integral notation includes sign averaging.
In the second line fix the direction of the off-block part when
varying its length. The same value and gradient bounds hold for
$\sum_O\eta_i J(u_i)$ by the maximum error bound, differentiating
on this lift.

Here are details. On $\mathcal B$ removal of $v_O$ costs
$C\int_{\mathcal B} r_v\,d\nu$ through two spherical derivatives
by `PROOF_FINITE_WEIGHTS.md` (6) on an orthogonal lift, negligible by (12), and `PROOF_FINITE_WEIGHTS.md` (8)
bounds its old quotient by the same quantity. For core sources
write $\omega=E_H/k$, so $v_i^2\le\omega r_v^2$. Conditional
on the small signs, $t$ has variance $\le\omega r^2 r_v^2$
and subgaussian tails with that parameter by multiplying the sign exponential moments.
$D_1=1-|s|\ge (r^2+r_v^2)/2$. The event $|t|>D_1/2$
has probability $\le 2e^{-c/\omega}$, also when testing both
signs of one old coordinate with a changed absolute constant.
Bound value and gradient there directly, using `PROOF_FINITE_WEIGHTS.md` (8) for paired
quotients. On the rest Taylor expansion through the linear term
gives value cost $C\omega r^2 r_v^2/\sqrt{D_1}$. In the gradient
the coefficient of $\nabla s$ costs
$C\omega r^2 r_v^2/D_1^{3/2}$ and $|\nabla s|\le\sqrt{2D_1}$.
The term with $\nabla t$ costs $C\omega r r_v^2 |z|/\sqrt{D_1}$
since $t=r t_0$ and $|\nabla r|=|z|$. For $|z|\le1/2$ the first
coefficient gains $C|z|$ by oddness of the averaged arcsine
difference in $s$ and Taylor for its derivative on $|t|\le1/4$,
the rest having exponential tails. This proves the first two
bounds. For the last line use the paired formula `PROOF_FINITE_WEIGHTS.md` (8).
On the good event the excess over $v_i^2$ is bounded by
$C v_i^2(s^2+t_+^2+t_-^2)/\sqrt{D_1}$, with the two signed
arguments' old parts $t_\pm$. Average and use
$\int r_v |v_I|^2d\nu\le \sqrt{Q\int |v_I|^2d\nu}$.
Polynomial factors in $H$ have been absorbed into $a_*$.
For example, the $s^2$ part in the last line costs at most $C\omega\int r_v |v_I|^2d\nu$, since $r_v^2/\sqrt{D_1}\le C r_v$. The two old squares cost at most $C\omega^2 R_\nu$ by the sign second moment, averaging the two signs together. This proves (19), also at faces by continuity. The full angular
velocity on $\nu$ differs from the velocity of $h$ lifted with
off-block orientation held fixed by at most $C a_*$. In particular
the additional rotation of the off-block direction contributes at
most $C a_*$ in full spherical norm. To see this, use the last quotient in
(19) and the old pole terms. Below we use the sharper second
line for the motion seen in the small projection.

### The star and the small energy

Equation (14) holds with
$\sum|e_i|\le k^{-1}E_H$ by the fourth moments and (12).
The total equation gives $l/2+\sum\eta_i=\tau+A_I-R_\nu$ up
to negligible errors. Centre the star at $\ell/2$ and
$(\ell-m_i)/G_0$. With $t$ now elapsed from exit, we claim
$$
 |l-\ell|+\max_i|\eta_i-(\ell-m_i)/G_0|
 \le a_* e^{-c t}+k^{-1-\delta_2},\qquad
 |\ell'|\le a_* (g+a_*)                                          \tag{20}
$$
for some $\delta_2>0$. Indeed
$|R_\nu'|+\sum|m_i'|\le E_H(g+a_*)$ by Cauchy-Schwarz in rows,
(19) and the actual velocity bound, including the radial part.
This gives the derivative estimate. On the norm test $g$ is
bounded by a negative power of $k$ since value and first spherical derivatives cost
$Cw$ by pairing with the feature and its first derivative, both bounded by the finite first moment of the kernel series. The centring forcing in sum norm is therefore
bounded by a negative power of $k$, including the pole errors, and initial sum norm
$\le E_H$. For clarity put $x_0=(l-\ell)/2$, $x_i=\eta_i-(\ell-m_i)/G_0$. Then up to negligible discards the sum is zero and
$$
 x_i'=4p_i x_0-2G_0p_i x_i+2p_i e_i-(\ell'-m_i')/G_0,\qquad x_0'=-\sum x_i' .
$$
The homogeneous transport is positive and preserves the sum. Starting with any unit column, the central mass satisfies $z_0'\ge c(1-z_0)-Ckz_0$. Thus $z_0\gtrsim1/k$ in the second half of a unit interval, and every leaf receives at least $c'/k$ at its end since $p_i\asymp1$. Subtract this common lower column. On zero-sum data the remaining operator contracts the sum norm by a fixed factor. Between unit times it is nonexpanding. Integrate the forcing with this contraction to get sum norm
$\le E_H e^{-ct}+k^{-2\delta_2}$ with $\delta_2$ small enough.
The centre has damping $ck$ and input bounded by this expression
plus the polynomially small forcing. Each individual leaf has constant
damping, centring derivative $\le |\ell'|+C|m_i'|$ up to constants.
For the individual bound use
$|m_i'|\le (E_H/k)(g+a_*)+O(k^{-10})$ as follows. On the core use
$u_i^2\le E_H/k$ for radial and small-block angular subtraction
in the following form. The small-block contribution to $(u_i^2)'$
is $2(u_i/r)^2 r r'$ with $|r'|\le|\nabla_s h|+Ca_*$, and
$u_i^2/r^2\le E_H/k$. The extra rotation has component rate
$O(a_*)$ by (19), with the same bound after subtracting the
weighted off-block average (waiting ratios are negligible).
On $\mathcal B$ use (12) and bounded velocities. Also
$\max|e_i|\le k^{-2}E_H$ by the core bound. Scalar integration
proves (20), reducing $\delta_2$ if necessary. Negligible total
errors in the star can equivalently be included in the centring
with their negligible derivatives.

We next show
$$
 \int g+\int w^{4/3}\le k^{-\delta_3},\qquad
 w\le 2k^{-.9}\quad\text{on the last half of the gap}             \tag{21}
$$
for some $\delta_3>0$. Differentiate the projected energy along
the actual rows of $\nu$. Forcing by $c_*F$ and the old terms
in (19) costs $C a_*(\sqrt Q\,g+w Q)$. For the angular terms use
$\int r^2|z|^2\le Q$ and $|\nabla F|\le C r|z|+C\sqrt{\sum z_i^2(1-z_i^2)}$
by Taylor at poles and at zero, with bounded derivatives elsewhere.
For the radial term $F\le C(r^2+\sum z_i^2(1-z_i^2))$ by splitting
at maximum square $1/2$, and $|h|\le Cw|z|^2$.
The mean remainder costs $E_H |l-\ell|g$.
For sufficient decay below the initial transient one needs the
convolution bound corresponding to (20). From the same unit contraction
and central damping, with forcing $E_H(g+a_*)$ in sum norm,
$$
 |l-\ell|\le a_* e^{-ct}+a_* (K_c*g)+a_*^2 ,
 \qquad K_c(t)=e^{-ct}+k e^{-ckt}\quad(t\ge0),                   \tag{22}
$$
with constants absorbed, taking a smaller $c$. Here and below
convolutions are causal. The moving target costs
$E_H w|\ell'|$ by orthogonality. Consequently, with $a_*$ enlarged,
$$
 (w^2/2)'\le -g^2+
 C a_* (\sqrt Q\,g+w^2+w g+a_* w)
 +C(a_*e^{-ct}+a_* K_c*g+a_*^2)g+k^{-9}.                        \tag{23}
$$
No smallness of total old background beyond its individual
covariances was used.

For precision, absorb the convolution by adding to $w^2/2$ a
memory term $M$ using a constant upper choice of $a_*$ on
the gap. To avoid a factor $k$ at zero use the primitive tail kernel
$J_c(t)=\int_t^\infty K_c(v)dv$, i.e.
$M=C_5 a_*^2 J_c*g^2$. Then $M'=O(C_5a_*^2)g^2-
C_5a_*^2 K_c*g^2$ and $J_c\le C K_c$.
Young's inequality and $(K_c*g)^2\le C K_c*g^2$ give, with
$W^2=w^2+2M$ and $C_5$ sufficiently large,
$$
 (W^2/2)'\le -c(g^2+M)+E_H(k^{-1}w^2+k^{-2}w+
                         k^{-2}e^{-ct}+k^{-4}).                  \tag{24}
$$
For $t\le H^2$ this gives polynomially small $W$ and polynomially small
integrals in (21) by integration and Cauchy-Schwarz. Afterwards
while $W\ge k^{-.9}$ the positive terms are absorbed by (4),
since $\sqrt{g^2+M}\ge c |I|^{-1/4} W^{3/2}$ for $W\le1$.
Use (17)'s integration with $W,\sqrt{g^2+M}$ in place of
$w_N,g$. This takes at most $P_H k^{.9}$ time and both integrals
are bounded by a negative power of $k$. Below the threshold there is no return, and
integrating (24) over $k P_H$ gives
$\int g\le \sqrt{k P_H}\,O(k^{-.9+o(1)})$ there, while
$\int w^{4/3}\le P_H k^{-.2}$. This proves (21) and improves
the norm test on every prefix. At $t\le H^2$ the improvement
also follows from (24) with the actual smaller entry norm.
The last half is available by (3).

## The distributed old coordinates on the gap

It remains to close the scalar and label tests. We give the
argument since even a residual of order $P_H/\sqrt k$ would
allow an uncontrolled distribution of $y$ without these steps.

By (19) and the quotient calculation `PROOF_FINITE_WEIGHTS.md` (8), on every retained
nonassigned label
$$
 (\log(|u_i|/y))'=-d_i-\eta_i G(u_i)+O(a_*(\sqrt Q+a_*)+k^{-10})
                       \qquad(i\in O),                            \tag{25}
$$
where $G=U_{\rm W}-1$. By the polynomially small norm test
and (4) the integrated error is bounded by a negative power of $k$, since the duration
is $k P_H$. On the core the own term also has polynomially small integral.
On $\mathcal B$ the sum of adverse log losses is
$\le C\int\max|\eta_i|$ (only the own term is summed).
This continues (10) subject to the integral bound.

We need the averaged equation
$$
 \frac{L'}{2L}=l-\sum_{i\in O}d_i m_i/L+e_L,\qquad
                   \int |e_L|\le k^{-\delta_4}.                  \tag{26}
$$
To verify it differentiate $r^2$ times mass on the lifted sphere.
The actual mean gives $l$ in the half rate. The centred small
contribution of $h$ costs (6). The adjustment
$-c_*\sum J_i/b$ costs $C a_* Q$ in the integral by
$|r'|\le C a_* r|z|^2$ for this adjustment (differentiate $r$
on the lift). The extra terms of (19) and the old pole terms
cost at most $C a_* Q$ in the angular part by
$|\nabla_s r|=|z|$. In the radial part their value is
$\sum d_i u_i^2/2$ up to integrated error
$\le C a_*(Q+a_*)$ after multiplication by $r^2$.
Indeed old pole fourth powers use the core maximum and (12).
For the student term subtract $\mathbb E t^2/2$ in (19).
For $|z|\le1/2$ Taylor on $|t|\le1/4$ gives remainder
$C\mathbb E(t^2 s^2+t^4)$ using sign symmetry, with exponential
tails on core sources. For $|z|>1/2$ the first bound of (19)
suffices after multiplication by $r^2$. The bad-source term is
negligible as there. Replacing $r^2$ by one in the quadratic
costs $C a_* Q$. In particular, before division by $L$ the integral over labels of the absolute error is bounded at each time by
$$
 C(\sqrt Q\,g+wQ+a_*Q+a_*^2)+O(k^{-9}).
$$
Here the fourth moment of $t$ under signs is at most $3\omega^2 r^4r_v^4$ by expanding the fourth power. Use $Q\le C\sqrt{|I|}w$ and $wQ\le P_H w^{4/3}$ in (21). The integral of $a_*Q$ is polynomially small by the norm test and the duration bound. Division by $L\ge E_H^{-1}$ still gives (26).

Use proxies
$$
 M=L f_0,\qquad b_i=L f_i,\qquad B_*=\sum b_i .
$$
They need not be moments of an independently reweighted Gaussian.
By (10),(11), equal-group symmetry, and the raw group cuts,
$$
 \sum_O |m_i/L-f_i|\le C H^{-8}.                                 \tag{27}
$$
In fact sum first within each group on each core label with
weight $r^2$, using the common factor in (11) and the raw sum
estimate with absolute errors summed over the groups. Small
old groups cost $O(k^{-.4})$. Then integrate, using (12) and
$r_0/r=1+O(k^{-N_0})$. The group sums give the absolute sum
because both lists are constant within a group.
For the individual upper bound we also have
$m_i\le C H^5 b_i+k^{-D'}$ by the score cut.
For groups of size $\ge k^{1/2}$ the same proof gives
$m_i\asymp b_i$ up to an additive $k^{-D'}$.
For the smaller groups we will need a separate observation below.

From (9),(25) to (27) and (20),
$$
 \begin{split}
 (\log M)'/2&=l+e,\qquad
 (\log b_i)'/2=\theta(l-m_i)+e+e_i',\\
 l&=\frac{\tau-M-\theta B_*}{p/G_0+1/2}+e_0,\qquad
 \int(|e|+\max |e_i'|+|e_0|)=o(1).
 \end{split} \tag{28}
$$
Here $e_i'$ is a new error symbol. Indeed $(\log f_0)'/2=\sum f_i d_i$ by (9), giving the first equation upon substitution of (26). Subtracting $d_i$ and using (20) gives the second.
The common error in (26) after substitution costs
$O(H^{-8}\int\max|d_i|)=o(1)$. For the last line use
$|R_\nu-L-A_I|\le C\sqrt{|I|}w+O(P_H a_*)$ by (4),
and (27) with $L$ replaced by $B_*+M$. More precisely
$|B-B_*|\le C H^{-8}B_*+O(k^{-.35})$ by the same raw comparison,
since the only absolute errors come from small groups, waiting
and (12). Its cost after division by $p$ is $o(1)$ because
$B_*\le 2B+O(k^{-.35})$, $B/k\le\max m_i$.
The star transient costs $o(1)$ by (20).
All the errors are controlled in absolute integral on prefixes.

**Individual comparison, including singleton old groups.**
The score cut alone would put a factor $H^5$ in the exponent when integrating the differential inequality. Put
$$
 c_i(t)=L^{-1}\int_{\rm core}q_i^2 r^2d\nu .
$$
We claim that $c_i$ starts each gap at least $E_H^{-1}$ and on
that gap
$$
 c_i(t)=(1+o(1))c_i(0),\qquad
 m_i=(1+o(1))c_i(0)b_i+O(k^{-D'}).                               \tag{29}
$$
In the second formula use (10),(11) after proving the first.
For a fixed core weight $0\le \chi\le 2H^5$, redo (26) with
$L_\chi=\int_{\rm core}\chi r^2d\nu$ and correspondingly
weighted $m_i$. Before division the absolute integrated errors
are still bounded by a negative power of $k$, since the proof used absolute integrals.
Pointwise on core labels
$$
 \left|\sum d_i(u_i^2/r^2-f_i)\right|
                    \le C H^{-8}\max |d_i|
$$
by the group cuts since $d_i$ is constant within groups. Take the group sums before absolute values even if $\chi$ breaks symmetry. In the weighted equation replace $\sum d_i u_i^2$ by $r^2\sum d_i f_i$ using this bound. In the unweighted equation the same replacement on $\mathcal B$ costs at most $2\max|d_i|\int_{\mathcal B} r^2d\nu$. The mass of this class without the factor $r^2$ need not be small.
Thus $(L_\chi/L)'$ is bounded in absolute value by
$C H^{-8}\max |d_i|\,(L_\chi/L)$ plus an error of polynomially small
absolute integral. This proves relative preservation on prefixes
whenever the starting fraction is $\ge E_H^{-1}$.

We verify the starting bound inductively for the indicator
$1/2\le |q_i|\le2$, which suffices for $q_i^2$. At the first
start it has a fixed positive fraction by the survival probability
and the uniform mass comparison after the raw cut.
Suppose it has fraction at least $E_H^{-1}$ before a transition.
On the principal class it has mass $\ge E_H^{-1}$ by the
polynomially small losses in the window argument (the previous small caps contribute
only $O(Q)$ in $r^2$). Its mark law is the same relative
Gaussian comparison, since the indicator uses only old data.
In the nonclock case apply the small ball argument following
(17) to this subclass. In the clock case use the retained
mark cut, of Gaussian probability $1-o(1)$. At the selected
extension point on each such principal survivor the new
length is $o(1)$ and the mass multiplier is bounded below by
a constant. Indeed the lift comparison on the clock extension gives mass multiplier comparable to $L_c/L$
and new square at most $C b_c\sum q_j^2/L_c$ using the arriving
marks, with $L_c\gtrsim L\ge e^{-h}$, $b_c\le C h e^{-8h}$.
The incoming comparison here is on $|q|\le K^2$. Thus the
small-angle and mass lower argument after (17) applies to these
survivors as well, regardless of the initial fraction. The old
small square on $\mu$ costs a power saving. The outgoing fraction
is therefore at least $E_H^{-1}$ in both cases (increase the
fixed exponent). This proves the claim without any assertion
that these old marks are independent of later survival.

### Closing the bounds

Use $b_i^\dagger=c_i(0)b_i$, $D(t)=\exp(2\int_0^t l)$.
By (28),(29), variation of the reciprocal gives
$$
 M(t)\asymp M(0)D(t),\qquad
 b_i^\dagger(t)\asymp
 \frac{D(t)^\theta}{1/b_i^\dagger(0)+\int_0^t D(v)^\theta dv}.
                                                                    \tag{30}
$$
Indeed write $m_i=\alpha_i b_i^\dagger+O(k^{-D'})$ with $1/2\le\alpha_i\le2$. Absorb the additive remainder in the log error. For $F_i=D^\theta\exp(2\int_0^t(e+e_i'+O(k^{-D'})))$ the identity is
$$
 F_i(t)/b_i^\dagger(t)=1/b_i^\dagger(0)+2\theta\int_0^t\alpha_i(v)F_i(v)\,dv .
$$
The constants are uniform since the nonlinear
coefficient multiplying $b_i^\dagger$ lies between $1/2$ and
two, and all additive log errors have integral $o(1)$.
The same estimates hold on subintervals with multiplier reset and the same $c_i(0)$ throughout the gap.
The maximum in (30) is bounded by the same expression with
maximum initial value. Its time integral is bounded by a constant times $\log(1+\max_i b_i^\dagger(0)\int D^\theta)$ by differentiating the logarithm of the denominator. Since $M(0)\ge k^{-C}$ by the incoming
(10),(13) and $M\le P_H$ provisionally, the multiplier is at most
$k^{C+1}$. Integrating that common upper formula gives
$\int\max m_i\le C' H$, with $C'$ depending only on the incoming
polynomial floor and fixed data. On $M\le\tau$,
$l_-\le C B_*/k+|e_0|$ by (28), of integral $\le C H$
by (27) and this bound. On $M>\tau$, $l_+\le |e_0|$, and
integrating the derivative of $(\log(M/\tau))_+$ gives the
same negative-part bound. Thus $\int |l|\le C H$ by the signed
upper bound on $\int l$. Equation (20) gives
$\int\max|\eta_i|\le C H$ as well. This improves the integral
test independently of its provisional constant and supplies
$M\ge k^{-C}$ and the new polynomial floor for $\lambda$.

For the sizes, $l\le C\tau/k+e_0$ gives
$\max b_i^\dagger\le E_H/k$ by scalar comparison in (28),(29)
(remove integrated log errors first), since the initial bound
is of this order. Hence $\max b_i\le E_H/k$. By (28) $L=M+B_*$
has negative main derivative whenever
$L>2\tau/\theta$, since then the main part of $l$ is negative.
The absolute integral of the remaining relative errors is
$o(1)$. Thus $L\le C(L(0)+\tau)$, and $R_\nu\le L+A_I+o(1)$
by (4). For the lower bound use a terminal interval with
$L\le1/2$, starting at the last crossing or the gap start.
On this interval $l\ge e_0$. Thus $M$ cannot decrease by more
than a constant factor. In (30) all earlier multipliers are
bounded by a constant times the terminal one, and the terminal
one is bounded below by a constant. Each $b_i$ is therefore at
least its initial value on the interval divided by
$C(1+kH^{C_x}\max b_i^\dagger(\text{interval start}))\le E_H$.
This proves $L\ge E_H^{-1}$ and $\max f_i\le E_H/k$.
All the size bounds here depend on incoming powers only. In
particular (20) now improves the individual star tests, by
(18) and the improved $m_i$ bounds. For the initial transient
in (20), its coefficient from the homogeneous star uses only
the initial sum and centre bounds. The polynomially small forcing
there is smaller than $1/k$ after central damping, as proved
above. The enlarged constants in (10) suffice by (25).

Finally we justify transport of (12) and the negligible mass
estimates over the entire gap. Apply the decomposition (5) and
the derivative argument of (16) to the projected field on
$O\cup I$, now keeping the mean separately. That proof bounds
the adverse radial derivative in every fixed small pole cap
by $C\phi$ times the maximum absolute centred pole value, and
the adverse field everywhere by the same maximum without $\phi$.
The centred pole values on $O$ cost $C(\max|\eta_i|+\max m_i)$
plus negligible errors by (14), and on $I$ cost
$C(g+w^{4/3}+|\ell|)$ by (4),(18). Their integral and that of
the mean are $O(H)$ by (20),(21),(28),(30).
The omitted waiting teachers cost negligible value on good
labels and negligible relative angular speed for the chord
in a cap, since their length is negligible relative to $y$,
which is at most the sine of the cap angle. Student omission
errors are small in spherical second derivatives by the omission estimate above and vanish in angular gradient at poles. Thus all these
labels have mass multiplier at most $k^C$. Old assigned chords
grow by at most $k^C$ by (16)'s proof. For (12) differentiate
the squared angle to the nearest small pole truncated at the
fixed cap radius, times mass, using (16)'s proof inside and
the mass bound outside. This quantity is comparable to $T_I$
times mass and grows by at most $k^C$, also at a truncation by
absolute continuity. This proves the needed estimates, including
the polynomial multiplier on the previously negligible classes
having waiting control. The constants in these losses depend on
the incoming polynomial floor alone for the fixed data.

All bounds used on the gap therefore improve on every prefix.
One may choose provisional upper powers in order by first
using (30) and the signed bound for the integral constants,
then the size bounds for $L,R_\nu,\max b_i,\max f_i$, then the
individual star bounds, and taking the log and discard budgets
with slack. More explicitly, any provisional $E_H$ powers in
(19) to (26) occur only in terms with a strict power saving after
integration or in the homogeneous transient of (20), whose
coefficient is an input. In (27) to (30) the absolute errors
$O(k^{-.35})$ absorb those powers. The lower bound for $c_i(0)$
is an input. Thus the improved bounds determine finite choices
without dependence on the provisional powers. First contact
proves the gap assertion. At the end remove the weight shift
by (18) and orthogonality to obtain (13) for the next start.

## End of the continuum argument

The indicator bound is renewed at each exit by the subclass argument for (29) and preserved on gaps by the weighted estimate obtained from (26). On a window (9) changes log weights by $O(k^{-.8+\xi})$. Hence each $f_i$ and $\lambda$ changes by a factor $1+O(k^{-.8+\xi})$. For (12) one may take the outgoing exponent $D'-C_3-5$ and subtract the gap multiplier exponent and one further unit on the gap. A start cut changes all the bounded integrals by at most a polynomial times its exponentially small mass. In particular the indicator fractions retain their lower bounds with an enlarged $E_H$, and the positive proxies are never reset. On the gap the bounds just proved supply the next input, including a power saving for the true centred norm by (21) and the norm shift. The initial start has $\delta=.01$. Use $\delta=\min(.01,\xi/20)$ at the next start. There are only finitely many stages and the total duration of their windows is $o(x)$.

For explicit control of the polynomial losses, given $\lambda\ge k^{-C_3}$ at a window start, $M$ begins the gap above $k^{-2C_3-1}$. In (30) we can use $D(t)\le k^{2C_3+2}$ since $\log E_H=o(H)$. The coefficient of $H$ in the integral bound depends only on this exponent, $x\le k^2$ and the fixed data. If $C_4$ bounds the resulting coefficient for $\int(|l|+\max m_i+\max|\eta_i|)$, then $M\ge k^{-2C_3-2-2C_4}$ suffices and we may use $C_3'=C_3+C_4+3$ next. The gap multiplier exponent for chords and weighted mass depends only on this integral coefficient and the fixed derivative constants. Therefore all losses can be reserved before choosing $D$ and $F$.

For a discard of mass $\le e^{-c k^\gamma}$ with waiting control, take all window exponents $\xi_j$ from its exclusion onwards smaller than $\gamma$. Its subsequent mass through the endpoint is bounded by
$$
 \exp(-c k^\gamma+C\sum_j k^{\xi_j}+O(H))\le e^{-c' k^\gamma}
$$
by bounded rates in windows and polynomial multipliers on gaps. The original product failure has its separate $e^{-c x^2}$ bound. This closes the exclusion tests on prefixes. No small total mass assumption on $\mathcal B$ enters after the first arrival.

At the final exit the reduced target is the full target. Denote the exit by $t_e$ and set $G_b(t)=4\|\mathcal H(t)\|_{C^2}$, using the supremum of the sum of absolute value, gradient norm and Hessian norm. We have
$$
 \|R_{t_e}\|=o(1),\qquad t_e=O(x),\qquad \int_0^{t_e}G_b(t)\,dt\le C_G x .
 \tag{31}
$$
Take $C_G$ depending only on $\kappa,c_1,c_2$. Use the integrated estimate up to reset and the pointwise field bound from reset through the large hit and extension proved at `PROOF_FINITE_WEIGHTS.md` (104). During each window the estimate after (14) gives $\sum_{j\in N}(B_j-a)^2\le C_{R_0} n$ with equal entries, so each new moment is bounded in terms of $R_0$ alone. The tests bound the mean error by one, and the old and previous small moments by $R_0+1$ eventually, using the chord and projection bounds. Use (8) on future lines and $S_f/(d-k)$ off span. On gaps the small reduced norm gives the same covariance and mean bounds by the quadratic tensor estimate. Restoring waiting teachers costs at most $C R_0$ through spherical order two by covariance. Integrate this common field bound over the total elapsed time after reset, at most $2x$ eventually since the last date is $x/2$ and the window lengths sum to $o(x)$. For the other lower ranks `PROOF_FINITE_WEIGHTS.md` (104) allows time $O(x+k^6)$ and still bounds the integrated field by $C_G x$.

## Finite width and samples in the new range

Return to physical loss $L$ and the notation of Theorem 1. In this section abbreviate $a_{\min},\ell_0,\mu_0$ by $a_*,\ell,\mu$ respectively.

### Comparison in the full output space

Use $Z_j=z_j/\sqrt{a_*}$, $\xi_b=(b-b_{\rm in})/\sqrt{a_*}$, $\theta=(Z,\xi_b)$ and the Hilbert sum of Gaussian output and linear coefficient. In this section $\mathcal A(\theta)$ denotes the output map, distinct from the alphabet $\mathcal A$. For absolute values omit the second component. Define

$$
 \mathcal A(\theta)=\left(\sum_j |Z_j|^2\psi_{\widehat Z_j},
 \frac{\sum_j |Z_j|Z_j+2\xi_b/\sqrt{a_*}}{\mu}\right),\qquad
 \mathcal A_*=\left(\sum_i a_i\psi_{e_i},0\right). \tag{32}
$$
Denote a differential by $\mathrm d$ and its adjoint by a superscript $*$.

By parity the physical loss is $\ell^2\mu^2a_*^2\|\mathcal A-\mathcal A_*\|^2/2$. By `PROOF_SMALL_SAMPLES.md` (6) the normalized equation is $\theta'=-\mathrm d\mathcal A(\theta)^*(\mathcal A(\theta)-\mathcal A_*)+\mathfrak e/(\ell^2\mu^2a_*^{3/2})$, and the derivative and Taylor bounds `PROOF_SMALL_SAMPLES.md` (5) hold. These are row identities independent of rank.

Put $S_z=\sum|z_j|^2$. Pairing the even residual with one controls $S_z\le C(k+\sqrt L)$, and for ReLU the odd residual controls $|b-b_{\rm in}|\le C(\sqrt L+S_z)$. The event $S_z(0)\le2S_0$ fails with probability at most $2/(md)$ by variance. On it $L(0)\le Cd^2$. Since $\dot L\le-\|\nabla L\|^2/2+\|\mathfrak e\|^2/2$, the possible rise before an increase by one is $O(d^{T+1-2H_{\rm err}})=o(1)$ for $2H_{\rm err}>T+5$. Hence
$$
 S_z+|b-b_{\rm in}|\le Cd \tag{33}
$$
on every available prefix through $d^T$. This estimate is conditional only on the stated initial mass event.

Prescribe the continuum residual $R_t$ with zero odd part and let $Y'=-\mathrm d\mathcal A(Y)^*R_t$ from the normalized start. Independent uniform continuum labels with multipliers $\sqrt{\xi_j/m}$, $\xi_j\sim\chi_d^2/d$ independent, give exactly this Gaussian start, using opposite pairs divided by $\sqrt2$ for ReLU. The multipliers persist by homogeneity and the pairs cancel in this prescribed field. Individual continuum squared lengths are at most $(S_0/a_*)e^{C_G x}\le d^{C_8}$ eventually with $C_8=C_G+2$ by (31). With $N=\|\mathcal A(Y)-\mathcal A_*-R_t\|$, independence and $\mathbb E\xi_j^2\le3$ give
$$
 \mathbb E[N(t_e)^2+\int_0^{t_e}N^2]\le C(1+t_e)d^{2C_8-P}.
$$
Thus the bracket is $\le d^{C_9-P}$ with probability $1-o(1)$ for fixed $C_9>2C_8+2$. Both constants precede $P$.

The comparison time satisfies $t_e\le d$ and its physical time is below $d^T$. We derive the distance bound directly for this reference and (33). Stopping $J_0=\|\theta-Y\|$ at $d^{-4}$, the prescribed part has Lipschitz bound $G_b$ by the radial and tangential Hessian blocks $2\mathcal H,\nabla_s\mathcal H,2\mathcal H I+\nabla_s^2\mathcal H$, splitting segments through zero. The other gradient pairing with $v=\mathrm d\mathcal A(\theta)(\theta-Y)$ is at most
$$
 -\|v\|^2+\|v\|(N+C(d^{1/4}J_0^{3/2}+J_0^2))
$$
by `PROOF_SMALL_SAMPLES.md` (5) on both components. Complete the square and bound the perturbation pairing by $C d^{-1}J_0^2+C d^{2-2H_{\rm err}}$. The nonlinear coefficient $C(\sqrt d J_0+J_0^2)$ integrates to $o(1)$ before stopping. Integration gives
$$
 \sup_{\rm stopped} J_0^2\le C d^{2C_G}(d^{C_9-P}+d^{3-2H_{\rm err}}). \tag{34}
$$
Choose $P_0$ then $H_{\rm err}$ making this $<d^{-10}$. This excludes contact and gives endpoint output error $\le N(t_e)+C\sqrt d\,d^{-5}=o(1)$ simultaneously for all paths. The endpoint in physical time is $O(x)$.

### Local descent and exact fit

By `PROOF_SMALL_SAMPLES.md` (33) for these two models at all ranks and widths there are fixed $c_*,c_g>0$ depending only on the weight bounds with $\|\nabla L\|\ge c_g k^{-3/4}L^{3/4}$ for $L\le c_*$. The preceding endpoint gives $L<c_*/2$. Take $A'=\max(A_{\rm acc},112)$, $T>101+3(1+A')/2$ and $H_{\rm err}>2+3(1+A')/4$ in addition to the earlier bounds. On $d^{-A'}/2\le L\le c_*$ the error norm is at most $Cd^{1/2-H_{\rm err}}\le\|\nabla L\|/2$. Hence
$$
 \dot L\le-c k^{-3/2}L^{3/2}. \tag{35}
$$
Integration precludes escape and gives the final-unit bound, since time in the band is $O(d^{3(1+A')/2})$ and no upward excursion from its lower boundary is possible. The common early target $2^{-586}k^{-110}$ exceeds $d^{-A'}/2$ eventually. Integrating the derivative of $L^{-1/2}$ to that target when necessary takes $O(k^{113/2})$ additional time. For exact flow while $L>0$,
$$
 (L^{-1/2})'\ge c_g^2 k^{-3/2}/2,\qquad
 -(L^{1/4})'\ge(c_g/4)k^{-3/4}\|\dot\Theta\|
$$
in physical time. At zero loss uniqueness gives stationarity. Loss tends to zero and remaining path length is finite for each problem. Continuity and Gaussian full support give equality everywhere at the parameter limit.

### All sample prefixes and full batch steps

For every finite sample of positive size `PROOF_SMALL_SAMPLES.md` Lemma 10 gives existence, continuation and inclusion of the limiting gradient hull in $\mathcal D_n$. The all-prefix estimate of `PROOF_SMALL_SAMPLES.md` Lemma 11 uses only independent standard Gaussian inputs, with arbitrary directions and slopes. Take $K_s>H_{\rm err}+10$ and $n_0=\lceil d^{2K_s+16}\rceil$.

On the common observation event `PROOF_SMALL_SAMPLES.md` (40) holds to $d^{-K_s}$ for every prefix $n\ge n_0$. The bound covers products of one unit direction feature with a slope times a unit linear feature, including linear terms and the choices at zero. In particular signs can be chosen after observing the sample. In $S_z+|b-b_{\rm in}|\le d^4$ the residual has sum of absolute feature coefficients at most $S_z+2k\max\mathcal A+|b-b_{\rm in}|\le Cd^4$ with the maximum here over the alphabet.

A radial derivative uses $F(t)=t\sigma(t)$ including at zero and the angular term uses a unit linear feature times the slope. Thus for every empirical choice the row error is at most $Cd^{4-K_s}|z_j|$ and the coefficient error at most $Cd^{4-K_s}$. This gives (2) until first boundary contact and (33) excludes contact.

For steps use $C_{\rm emp}>\max(2K_s+16,24+H_{\rm err})$.

Write $g=\nabla L$ and $p=10$ in the following estimates.

For interpolation consider two physical configurations in the region at distance $J_d=\|\Theta-\widetilde\Theta\|$. Their residuals have modulus at most $Cd^4|X|$ and their difference at most $C(1+d^2)J_d|X|$. Indeed a row feature changes by at most $(|z|+|\tilde z|)|z-\tilde z||X|$ by the activation Lipschitz bound, and summing uses Cauchy-Schwarz. For these two fixed configurations and almost every $X$ under the Gaussian law, the difference of the row derivatives in `PROOF_SMALL_SAMPLES.md` (38) costs at most
$$
 C|X|\left(|z-\tilde z|+\min(|z|,|\tilde z|)
 {\bf1}_{\text{different signs}}\right). \tag{36}
$$
For the smooth factors use `PROOF_SMALL_SAMPLES.md` (8), paying the smaller radius for direction changes, and use bounded slopes for the last term. If a row is zero, omit the last term. For nonzero rows sign disagreement has probability angle divided by $\pi$, at most half the chord and independent of $|X|$. By `PROOF_SMALL_SAMPLES.md` (8) the smaller radius times the chord is at most the row distance. Multiply (36) by the first residual, and multiply the residual difference by the derivative at the second point. Using $\mathbb E|X|^2=d$ gives
$$
 |g_j-\tilde g_j|\le C(d^5 |z_j-\tilde z_j|+d^3|\tilde z_j|J_d),
 \qquad |g_b-\tilde g_b|\le Cd^3J_d . \tag{37}
$$
Also `PROOF_SMALL_SAMPLES.md` (38) bounds the row gradient by $Cd^5|z_j|$ and the coefficient gradient by $Cd^5$. By the preceding empirical estimate these bounds hold for empirical speeds too, with full norm $O(d^7)$ since $\sqrt{S_z}\le d^2$. Thus $d^p$ bounds all the speed coefficients, the full speed and both coefficients in (37) eventually.

Linearly interpolate the full batch steps of length $h=d^{-C_{\rm emp}}$ through $d^T$, using the step ending at or just beyond it. Until first contact with the boundary, displacement from a step start is at most $d^p h$ in full norm and $d^p h$ times the starting radius on each row. Zero rows remain zero. For positive starting radii the ratio of current to starting radius lies between $1-d^p h$ and $1+d^p h$. In (37) take the tilded point to be the step start. The gradient change is bounded by $Cd^{2p}h$ times the starting radius per row and $Cd^{2p}h$ on the coefficient. Combining with the preceding empirical estimate at the step start and converting to current lengths bounds the relative row and absolute coefficient errors by
$$
 2\big(d^{-H_{\rm err}-2}+Cd^{2p-C_{\rm emp}}\big)\le d^{-H_{\rm err}} . \tag{38}
$$
Thus (2) holds almost everywhere through the proposed contact, even on a partial step. Again (33) excludes contact. No continuity of the empirical gradient along the interpolant is needed.

By the choice of $C_{\rm emp}$ the stated sample sizes are at least $n_0$, and
$$
 0\le d^T-d^{-C_{\rm emp}}\lfloor d^{C_{\rm emp}+T}\rfloor
 <d^{-C_{\rm emp}}<1 . \tag{39}
$$

The bound on the final unit of time gives both empirical conclusions.

## Uniformity

Use common exponents for the two ranges. To see the freedom in this choice, take the constants in `PROOF_FINITE_WEIGHTS.md` Theorem 1 for the chosen width and accuracy. We can increase $T$ for the conclusion on the final unit of time by applying the perturbed path assertion of `PROOF_FINITE_WEIGHTS.md` Theorem 1 first with accuracy $A'=\max(A_{\rm acc},112)$ and using the local band argument above for the extra time. Indeed restrict a longer path to the original time interval. At its endpoint $L\le d^{-A'}$, and the descent estimate on $[d^{-A'}/2,c_*]$ prevents any later rise above $d^{-A'}$. The mass argument applies with the increased $T$ and $H_{\rm err}$. A larger error exponent restricts the allowed paths. The observation and interpolation arguments use only this path assertion and the common mass bound, so they apply with any sufficiently large common sample exponent. In the earlier ranges `PROOF_FINITE_WEIGHTS.md` Theorem 1 gives early entry for the exact flows and, when $k<x(\log x)^{110}$, also for paths with the smaller perturbations.

For fixed $P,A_{\rm acc}$ any failure of uniformity gives a sequence with failure bounded below. Restrict to one range. In the new range fix $q$ and the ordered large-group flags by extraction, and pass to converging occupied values in the compact ordered box with consecutive gaps at least $\Delta$. The limit preserves strict order. At each actual start extract a subsequence with bounded or diverging $K$ and the indicated size alternative. For the other size range choose $C\ge1$ from the incoming bounds so that $\log_+(1/L)\le(\log H)^C$ and, when $L<1$, $h\le(\log H)^C$. On a bounded subsequence $K\le\log H$ eventually, and in the remaining case here $K<h^{1000}$. Thus $C'>4000C+1$ suffices for $R=(\log H)^{C'}$ in both cases. The number of extractions is bounded in terms of $Q_{\max}$. A subsequence bound on $K$ may affect constants in the comparison and the dimension required. The constants $C_G,C_8,C_9$ in the estimates leading to (34) use only $\kappa,c_1,c_2$. The proved probabilities contradict the lower bound. The same initialization and observation events work for both models. This proves Theorem 1. $\square$

## Constants in order of choice

| Order | Constants | Choice |
|---|---|---|
| 1 | Data, $C_x,U$ | Fix the interval, separation, count and start bounds. Take $C_x=C_*$ from `PROOF_FINITE_WEIGHTS.md` Theorem 1 and $U>12+C_x$. Use the corresponding full-start polynomial floor and the fixed radii for (4) and (16). |
| 2 | $C_0,C_3,C_4$ | Begin with (7), $\lambda^2=M^0/L_0$. Propagate the polynomial floors and integral coefficients by (30) as above for at most $Q_{\max}$ stages. Reserve the resulting gap multipliers. |
| 3 | $P_H,E_H$, arrival constants | Start with (7) and the initial indicator fraction. For each stage choose $\gamma_A$, then $\zeta$ for a strict saving $\kappa_A$, then $\zeta'<\kappa_A/2$. Take $C_{\rm pre}>15$, $D_c$ above the fixed losses, then $F_1$ with $2F_1>C_{\rm pre}+2$. In the other branch choose $C'$ for $R\ge n^4+\log_+(1/L)+1$ from the incoming bounds. Enlarge the powers after each window and gap by (17), (29), (30). |
| 4 | $D,N_0,F$ | Take $D$ above 101 plus all chord and weighted losses, including $C_3+5$ and 4 per window, and above the initial length losses. Take $N_0>10D+100$ above all omission powers. Choose the full-start assignment precision for this horizon and these errors, then $F$ for omissions, (8) and reference accuracy. |
| 5 | $\delta,\sigma,\epsilon,\xi$ | Start with $.01$, take $\sigma=\delta/100$, $\epsilon<\sigma/100$ and below one tenth of all prior discard exponents, $\xi<\epsilon/1000$. Repeat with $\delta=\min(.01,\xi/20)$. |
| 6 | $C_G,C_8,C_9,P_0,P$ | Use (31) and the length bound, then $C_9>2C_8+2$. Choose $P_0>2C_G+C_9+12$ at least the threshold in `PROOF_FINITE_WEIGHTS.md` Theorem 1. Fix any $P\ge P_0$. |
| 7 | $A_{\rm acc},A',T,H_{\rm err}$ | Fix accuracy, take $A'=\max(A_{\rm acc},112)$, $T>101+3(1+A')/2$, $H_{\rm err}>\max((T+5)/2,2+3(1+A')/4,C_G+8)$, increasing in this order for `PROOF_FINITE_WEIGHTS.md` Theorem 1 at $A'$. |
| 8 | $K_s,C_{\rm emp}$ | Take $K_s>H_{\rm err}+10$, then $C_{\rm emp}>\max(2K_s+16,24+H_{\rm err})$. Finally take $d$ sufficiently large. |
