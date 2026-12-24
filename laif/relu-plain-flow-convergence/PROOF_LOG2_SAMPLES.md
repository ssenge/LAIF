# Perturbed flows and finite samples from log-squared rank

**Overview.** We first compare the even output with a symmetric distribution of rows and masses on the teacher lines. This comparison tolerates small extra row velocities. For ReLU we must also control the linear part produced when opposite rows separate. We estimate the response to each coordinate of this part, allowing a larger bound on a small set of destination lines. Summing in order of arrival keeps the loss of precision polynomial. A local gradient inequality then gives the accuracy on a whole time interval needed for discrete steps.

## 1. Statement

**Theorem 1.** Consider orthonormal teachers and the activations $|x|$ and ReLU. Fix $B_0\ge1$ and $0<c_-\le c_+<\infty$. For every sufficiently large fixed $P$ depending only on these bounds, put
$$
 m=\lceil d^P\rceil,\qquad D=\log m,\qquad H=\log k,\qquad D^2\le k<D^{2.99}. \tag{1}
$$
Logarithms are natural. Put $R=c_+/c_-$. Take deterministic orthonormal $e_1,\ldots,e_k$ in $\mathbb R^d$, any deterministic list $\omega_i\in[c_-,c_+]$, a deterministic $d^{-B_0}\le S_0\le B_0d$ and any deterministic $b_*\in\mathbb R^d$. Use independent standard Gaussian vectors $q^1,\ldots,q^m$ and put $y_j^0=\sqrt{S_0/(md)}\,q^j$. Write $v_\pm=\max(\pm v,0)$. The student $f$, teacher $f_*$ and initial rows are
$$
\begin{array}{c|c|c}
 f(X)&f_*(X)&\text{initial rows}\\ \hline
 \sum_{j=1}^m|z_j|\,|z_j^TX|&\sum_i\omega_i|e_i^TX|&z_j=y_j^0\\
 b^TX+\sum_{j=1}^{2m}|z_j|(z_j^TX)_+&
 b_*^TX+\sum_i\omega_i(e_i^TX)_+& z_j=-z_{m+j}=y_j^0/\sqrt2\quad(j\le m).
\end{array} \tag{2}
$$
For ReLU start $b$ at $b_{\rm in}=b_*+\sum_i\omega_i e_i/2$. Train all parameters $\Theta$ freely in the Euclidean metric. Use $L=\mathbb E(f(X)-f_*(X))^2/2$ for standard Gaussian $X$. Independently of initialization, draw a sequence of independent copies of $X$ with their noiseless teacher outputs. Let $L_n$ be half the mean squared error on the first $n$ observations.

Let $\mathcal D_n$ consist of the gradients of the empirical formula allowing separate slopes for each observation and row at zero, in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. The derivative at a whole zero row is zero. Population gradient flow means $\dot\Theta=-\nabla L$. An empirical flow solves $\dot\Theta\in-\mathcal D_n$ almost everywhere and is absolutely continuous on compact time intervals. We also consider the smaller velocity set obtained by taking the negative of the closed convex hull of limiting gradients at differentiability points. A full batch step of size $h$ subtracts $h g_n$ for any $g_n\in\mathcal D_n$.

**1.** With probability $1-o(1)$ both population gradient flows converge in parameters to exact fits. The absolute loss reaches $2^{-584}k^{-110}$ or less within $O(\log d+k^{100})$ time. The ReLU loss reaches one quarter of this level at four times the corresponding absolute time.

**2.** **The width exponent $P$ does not depend on the accuracy.** For every fixed $A>0$ there exist fixed $T,H_{\rm err},C_{\rm emp}>0$, allowed to depend also on $P,A$, with the following properties. On one initialization event of probability $1-o(1)$ every absolutely continuous trajectory of either model from (2) on $[0,d^T]$ satisfying almost everywhere
$$
 \dot\Theta=-\nabla L+\mathfrak e,\qquad
 |\mathfrak e_j|\le d^{-H_{\rm err}}|z_j|,\qquad
 |\mathfrak e_b|\le d^{-H_{\rm err}}\quad\text{when present} \tag{3}
$$
has $L\le d^{-A}$ throughout $[d^T-1,d^T]$. Errors may depend on the samples and separate the partners.

**3.** Jointly over initialization and observations, with probability $1-o(1)$ simultaneously for both models and every integer $n\ge\lceil d^{C_{\rm emp}}\rceil$, all empirical flows from (2) have this population accuracy at $d^T$, and all full batch runs of step $d^{-C_{\rm emp}}$ at index $\lfloor d^{C_{\rm emp}+T}\rfloor$. Both inclusions admit global solutions for every finite sample. A prescribed slope flow is covered whenever it exists.

Failure bounds are uniform over the deterministic data as $d\to\infty$. The events may depend on those data. The empirical conclusions concern finite time and the indicated initialization.

**Corollary 1.** The same assertions hold for every integer $D^2\le k\le d$.

Indeed `PROOF_WEIGHTS_SAMPLES.md` Theorem 1(II) gives the upper interval with this ratio bound. Take the larger threshold for $P$ and choose common exponents satisfying `PROOF_WEIGHTS_SAMPLES.md` (71), (77) and the bounds below. Both proofs allow larger $T$ followed by sufficiently accurate errors and steps. We prove Theorem 1 on (1), where $H\asymp\log D$ and $d$ dominates every fixed power of $k$.

## 2. Units and comparison up to reset

Use Euclidean lengths, Frobenius norms on arrays, operator norms on linear maps and Gaussian $L^2$ norms on outputs. Primes denote derivatives in the normalized time defined below. Constants in $\lesssim,\asymp,O(\cdot)$ may depend on the fixed bounds and earlier choices. A power denoted by $C$ may increase between occurrences. All estimates on an elapsed interval apply also to shorter available intervals, with both limits at jumps. Integrals without limits extend over the interval under consideration. Differential inequalities for norms and positive parts hold almost everywhere between jumps. A deadline excludes continued waiting only if the stated time is available.

Put $a_*=\min_i\omega_i$, $a_i=\omega_i/a_*\in[1,R]$, $\mu=\sqrt{2/\pi}$. Until we return to original units write $z=z^{\rm orig}/\sqrt{a_*}$, $r=|z|^2$, $u=\widehat z=z/|z|$ for a nonzero row, $\psi_u=|u^TX|/\mu$. Set
$$
 G=\sum r\psi_u-\sum_i a_i\psi_{e_i},\quad
 \beta_b=(b-b_{\rm in})/a_*,\quad \mu^2\Omega=\sum |z|z+2\beta_b,\quad
 T_z=|z|(I+uu^T). \tag{4}
$$
Zero rows contribute zero and $T_0=0$. Omit the odd variables for absolute values. Splitting the positive part gives ReLU residual $a_*(\mu G+\mu^2\Omega^TX)/2$. By parity and differentiation as in `PROOF_WEIGHTS_SAMPLES.md` (5), (6),
$$
\begin{array}{c|cc}
 &L&t\\ \hline
 \text{absolute}&\mu^2 a_*^2\|G\|^2/2&\mu^2a_*t_{\rm orig}\\
 \text{ReLU}&\mu^2a_*^2(\|G\|^2+\mu^2|\Omega|^2)/8&\mu^2a_*t_{\rm orig}/4 .
\end{array} \tag{5}
$$
In normalized time the even velocity is the negative row gradient of $\|G\|^2/2$. Since $D_z(|z|z)=T_z$, ReLU adds $-T_z\Omega$ and $\beta_b'=-2\Omega/a_*$ up to direct errors. The Euclidean offset is $\sqrt{a_*}\beta_b$. The relative row errors in (3) acquire factors $1/(\mu^2a_*)$ or $4/(\mu^2a_*)$, and the offset error in $\beta_b$ a factor $4/(\mu^2a_*^2)$. Exact pairs stay opposite with zero offset by uniqueness and give the absolute rows divided by $\sqrt2$ at quarter speed in original time. Part 1 follows directly from `PROOF_LISTS_LOG2.md` Theorem 1, whose (1) to (3) agree with our data and models.

**Lemma 2 (finite runs and reset).** Suppose $2H_{\rm err}>T+5$. On an event of probability $1-o(1)$ every prefix of (3) satisfies, in original units with total squared row length $S_{\rm real}$,
$$
 S_{\rm real}+|b-b_{\rm in}|\lesssim k+\sqrt L=O(d),\qquad
 \dot L\le-\|\nabla L\|^2/2+d^{-2H_{\rm err}}(S_{\rm real}+1)/2. \tag{6}
$$
At normalized time $t_b=C_b\log d$ of `PROOF_LISTS_LOG2.md` Lemma 6, for any fixed $J$ chosen after $P$, the distance and maximum relative row error from the exact finite flow are at most $d^{-J}$ for sufficiently large $H_{\rm err}$.

**Proof.** The residual mean is $\mu(S_{\rm real}-\sum\omega_i)$ times one or one half. The odd coefficient has norm at most $\sqrt{2L}$. This proves the mass and offset estimate. Pair (3) with the gradient. Initially the mass is $O(d)$ by Gaussian concentration and $L=O(d^2)$. Before a rise of one the possible increase is $O(d^{T+1-2H_{\rm err}})=o(1)$. Relative speeds are bounded on finite intervals by the row derivative bound $2|z||X|$, so positive lengths persist. For an even residual $G$ its potential is $u\mapsto\langle G,\psi_u\rangle$. In curvature estimates we take the Hessian of the negative squared length times the potential, with the residual fixed.

We use the following rank independent calculation of `PROOF_WEIGHTS_SAMPLES.md` (8), (9). For two finite runs let $J_d$ be the normalized Euclidean distance, $\Delta_j$ the row distance divided by base length and $\epsilon$ a common bound for normalized direct errors in their respective units. Put $\Phi(u)=\langle G_{\rm base},\psi_u\rangle+u^T\Omega_{\rm base}$, omitting the last term when appropriate. For a nonnegative upper Hessian bound $a$ on $-|z|^2\Phi(\widehat z)$ along joining segments,
$$
\begin{aligned}
 (J_d^2)'/2&\le aJ_d^2+C(\sqrt d J_d^3+J_d^4)+C(1+\sqrt d)\epsilon J_d,\\
 \Delta_j'&\le(a+2|\Phi(\widehat z_j^{\rm base})|+C\epsilon)\Delta_j+
 C(1+\Delta_j)((1+\sqrt d)J_d+\epsilon).
\end{aligned} \tag{7}
$$
Indeed the product output has components $\sum r\psi_u$ and $(\sum |z|z+2\beta_b)/\mu$. The difference minus its differential at the moving array on the displacement has norm $O(d^{1/4}J_d^{3/2}+J_d^2)$ by `PROOF_LISTS_LOG2.md` (40), the Lipschitz derivative of $|z|z$ and linearity in the offset. Pair minus the output difference with that differential and complete the square. The fixed field costs $aJ_d^2$. For one row use the output difference bound $C(1+\sqrt d)J_d$ and differentiate the base denominator. For even fields of mass including targets at most $K_m$, discrepancy $\xi$ in value and spherical gradient costs at most
$$
 C(\xi+\sqrt{K_m\xi}) \tag{8}
$$
in row Hessian. Compare transported first differences of gradients at distance $\min(1,\sqrt{\xi/K_m})$ using the jointly Lipschitz spherical Hessian in `PROOF.md` (4), then the radial blocks in `PROOF_LISTS_LOG2.md` (41). Equality of fields handles $\xi=0$. The odd term costs $C|\Omega|$.

Complete the frame to an orthonormal basis. Use this basis for all coordinates. For a label $q$ write $s_i=q_i^2/2$ for its teacher scores. Use the deterministic Gaussian background of `PROOF_LISTS_LOG2.md` Lemma 6 with original probabilities on retained labels, without renormalizing after cuts and starting unscaled rows at $\sqrt{S_0/(a_*d)}q$. Its cuts require $q_j^2\le4D$, teacher square sum within $.1k$ of $k$, complementary sum within a factor two of $d-k$ and square sum at least $c_R k$ on every subset of at least $k/(400R)$ teachers for sufficiently small $c_R>0$. These tests hold on all sampled labels with high probability. The extra restriction $s_i\le\eta_oD$ for all teachers with fixed $0<\eta_o<.05$ is for the background only. The background rows follow the even velocity computed by integrating their outputs against this label law. An excluded test still follows that field. The coarse length and square estimates below concern the background support and all sampled tests. The refined errors and the reciprocal estimate concern sampled tests, including exclusions. Let $v_i$ be the background coordinate second moments, $S$ their sum, $z^*$ the unscaled deterministic test at $t_b$. By `PROOF_LISTS_LOG2.md` (33) to (39), for any fixed small $\varepsilon_s>0$ and sufficiently large fixed $P$,
$$
\begin{aligned}
 &|z^*|^2\asymp k,\quad (z_i^*)^2=v_i(t_b)q_i^2(1+O(\varepsilon_s)),\quad
 \Lambda_i=D^2\int_0^{t_b}a_i v_i/S\,dt\le\varepsilon_s D\quad(i\le k),\\
 &3D^2 v_i(t_b)/(z_i^*)^2=3D^2/(2s_i)-\Lambda_i+
 O_c(1+D^3 k^{-1}\sqrt{D/k})\qquad(s_i\ge cD).
\end{aligned} \tag{9}
$$
The first square estimate in (9) includes complementary coordinates. The relative square errors on samples are also $O((1+q_i^2)D/k)$ on teachers and $O(D/k)$ elsewhere. The ordered teacher squares satisfy $q_{(j)}^2\lesssim\log(ek/j)+D/j$ by the subset bound in the proof of `PROOF_LISTS_LOG2.md` (34). In (9) the small tolerance is fixed. The sign error $CS e^{-ck/D}$ in `PROOF_LISTS_LOG2.md` (35) is $(S/k)O_N(k^{-N})$ for each fixed $N$, even during the initial mass transient. The integrated ratio error in (36) there and $t_b CD/k$ are at most $C(C_b+1)/P+o(1)$. At $k\sim D^2$, $D\log d/k\to1/P$. We choose $P$ so that the log ratio error fits the fixed tolerance, $42R t_b(CD/k)<R/2$ with the rate constant of that proof, and $\Lambda_i\le\varepsilon_s D$. We keep the entire deterministic shift.

On the deterministic tests, including exclusions, the absolute value of the potential and the largest eigenvalue of the negative row Hessian have a common upper bound with integral $O(\log d)$ by `PROOF_LISTS_LOG2.md` (38), (41). The exact finite base differs in field value and spherical gradient by at most $d^C e^{-.4\eta_oD}$ by the sampling, omitted fraction $e^{-.7\eta_oD}$ and distance estimates in the proof of `PROOF_LISTS_LOG2.md` (42). Exact pairs have the same even field and zero odd field. By (8) the curvature change integrates to $o(1)$ for large $P$. Moving the direction costs at most $Cd$ times relative error by `PROOF.md` (4), including the exact test error and segments stopped at $d^{-10}$. Stop $J_d$ there too. In (7) the nonlinear square coefficient integrates to $o(1)$. Young's inequality with coefficient $(1+t_b)^{-1}$ and integration first of the square and then of the relative inequalities cost $d^{O(1)}$ on direct precision. Initial differences are zero. Increasing $H_{\rm err}$ improves the stops and proves the assertion with any fixed factors to spare. $\square$

Reset the clock to zero at $t_b$. Each sampled comparison row has divisor $\sqrt m$ or, on the two signed copies, $\sqrt{2m}$ with labels $q,-q$. The relative error on every test and aggregate error on retained rows are $O(e^{-.4\eta_oD}+d^{-J})$ by Lemma 2 and `PROOF_LISTS_LOG2.md` Lemma 6. We take $J>P$.

## 3. The even comparison with extra velocities

Use the reference of `PROOF_LISTS_LOG2.md` (4) to (8). Its background is the transported Gaussian label law on survivors, weighted on directions by unscaled squared radius, denoted by $\nu$. It is invariant under separate coordinate reflections and permutations off the span. All background integrals use the original label probabilities, with zero integrand on exclusions. Add masses $p_i$ on the teacher lines, called poles. Their paths may be prescribed, preserving these symmetries by uniqueness. Write $u_o$ for the complementary block. Unless indicated, coordinate sums run over teachers. Put
$$
\begin{gathered}
 b_i=\int w_i^2\,d\nu(w),\quad c_o=\int w_j^2\,d\nu(w)\ (j>k),\quad
 kn_o=(d-k)c_o,\quad B=\sum b_i,\quad X_i=b_i+p_i,\quad d_i=X_i-a_i,\\
 l=2(\sum a_i-\sum X_i-kn_o),\quad
 J_4(v)=\sqrt{1-v^2}+v\arcsin v-1-v^2/2,\quad G_4(v)=J_4'(v)/v,\\
 \beta=J_4(1),\quad\delta=2\beta=\pi-3,\quad g=1+\delta,\quad b_0=\pi/2-1,\quad
 Z_i=b_i+gp_i-ga_i,\quad\alpha_i=(a_i-p_i)b_i .
\end{gathered} \tag{10}
$$
Off span use $b_j=d_j=c_o$ in coordinate formulae and omit terms involving teacher weights or poles. Quotients at zero use continuous limits. For $V(u)=\int J_4(u\cdot w)d\nu(w)$ and $V_j=\partial_j V$ the reference potential and coordinate rates are
$$
\begin{aligned}
 \mathcal H(u)&=-l/2+\tfrac12\sum_{\rm all} d_j u_j^2-\sum_i(a_i-p_i)J_4(u_i)+V(u),\\
 C(u)&=\sum_i(a_i-p_i)(2J_4(u_i)-u_iJ_4'(u_i))-2V+u\cdot\nabla V,\\
 R_j(u)&=(a_j-p_j)G_4(u_j)-V_j/u_j+C(u),\qquad z_j'=(l-d_j+R_j)z_j .
\end{aligned} \tag{11}
$$
Here $z_j$ is a coordinate of a background row. The even field on any row is the gradient of $-|z|^2\mathcal H(\widehat z)$ with the reference fixed. We use $0\le J_4(v)\le\beta v^4$, $v^2/6\le G_4(v)\le b_0v^2$ and $6G_4(v)/v^2=1+O(v^2)$ by `PROOF_WEIGHTS.md` (10) in the notation of `PROOF_LISTS_LOG2.md` (5). In particular the direction velocity is $-\nabla_s\mathcal H$ and the log mass rate is $-4\mathcal H$, where $\nabla_s$ is spherical differentiation. Let $f_j$ be the average of $R_j$ weighted by $w_j^2d\nu$ and divided by $b_j$, written $f_o$ off span. Define $f_i^p$ by the pole equation when nonempty and use $-2V(e_i)$ otherwise. Between events
$$
 b_i'=2b_i(l-d_i+f_i),\quad n_o'=2n_o(l-c_o+f_o),\quad
 p_i'=2p_i(l-Z_i+f_i^p). \tag{12}
$$

Start with $p_i=0$. A line waits until its first hit $\sigma_i$ at $p_i\ge.1$, then remains learned. A missing hit has time infinity. Waiting estimates include the incoming limit. Learning ends at the last hit $t_f$. Define
$$
\begin{gathered}
 S_1=\lfloor H^{3/2}\rfloor,\quad s_c=\eta S_1,\quad A_c=\alpha s_c,\quad H_*=c_0 S_1 H^2,\quad
 n(t)=\inf_{[0,t]}B,\quad F=K s_c/n(t),\\
 \lambda(t)=\int_0^t ds/B(s),\quad x=D^2\lambda,\quad
 C_i(t)=\int_0^t\alpha_i\,d\lambda,\qquad L_q(t)=\sum b_i(t)q_i^2 .
\end{gathered} \tag{13}
$$
Use a large fixed upper bound $L_{\rm clk}/S_1$ for the clock $\lambda$. All constants here are fixed as in the final table. In particular $H=o(A_c)$ and $A_c=o(D)$. At reset restrict the background and sampled part further to scores $<s_c$. Starting at zero, every $k^{-6}$ time units form $\widetilde b_i=k^{-6}\lfloor k^6 b_i\rfloor$ before deletion and retain only $\sum\widetilde b_i q_i^2\ge .8\sum\widetilde b_i$. Cuts remove both copies of a draw. All excluded physical rows are called tails. Assign each tail once on reaching chord distance $\le e^{-A_c}$ to a signed axis $\pm e_i$, using its actual mass in $p_i$ thereafter. Assignments are separate for each physical row and precede simultaneous cuts. At the last hit omit any further cut. A cap on $i$ means $U_i=u_i^2\ge1-\gamma$ with fixed small $\gamma>0$.

Let $\mathcal E$ be the supremum discrepancy in value and spherical gradient between $\langle G,\psi_u\rangle$ and $\mathcal H(u)$. Let $M_u$ be unassigned tail mass and $J_0$ the joint Frobenius distance on sampled survivors and assigned rows, the latter compared to their signed axes at actual radii during learning.

**Lemma 3 (forced comparison).** On a single initialization event of probability $1-o(1)$ consider every absolutely continuous extension of a reset array of Lemma 2 with any measurable additional row velocity of norm at most $\tau|z|$, $\tau=e^{-30A_c}$, relative to the actual even flow. Write $\mathcal E_{\rm tot}=\mathcal E+\tau$. On every available learning prefix,
$$
\begin{gathered}
 t\le k^2,\quad \lambda\le L_{\rm clk}/S_1,\quad B\ge4H_*,\quad \int F\le1/2,\quad
 |R_j|_{\rm survivors},\ |f_j|,\ |f_i^p|\le F,\\
 M_u+\text{cumulative assignment mass}\le e^{-10A_c},\quad
 J_0\le k^C e^{-6A_c},\qquad \mathcal E\le e^{-5A_c}.
\end{gathered} \tag{14}
$$
Individual retained errors relative to comparison lengths are at most $e^{-A_c}$ and assigned chords at most $e^{-A_c/2}$. The last hit occurs by $k^2$ if this much time is available. For another $k^{100}$ time units freeze membership and evolve the reference autonomously. At the end $\|G\|=O(k^{-99})$.

**Proof.** We give the prefix argument in stages, recording the estimates needed below.

**Moments and support.** Use the tests `PROOF_LISTS_LOG2.md` (44) with $L_{\rm clk}$ for its clock constant. During the argument impose the time, clock and rate tests of (14), but require only $B\ge H_*$, each mass budget separately, $J_0\le e^{-3A_c}$, $\mathcal E\le e^{-2A_c}$ and the stated individual tests. These are provisional bounds through first contact. Allow total grid loss in mass and cumulative absolute log loss per background coordinate at most $k^{-1000}e^{-20A_c}$. Use the rate bounds for measurable errors almost everywhere. At every time test the modulus of the pole error without the extra velocity, increased by $\tau$, since the actual additional half log rate is the mass average of $\langle z,\mathrm{extra\ velocity}\rangle/|z|^2$ almost everywhere. On pieces of constant membership the unforced part of this test is continuous. The other equations in (12) are exact for the prescribed history. A deletion decreases the background moments by total mass equal to the deletion, and an injection increases the corresponding pole. These change $l$ by twice the deletion and minus twice the injection respectively.

The score restriction costs $O(k e^{-.8s_c})$ mass and $O(e^{-.8s_c})$ relatively in each moment by (9) and Gaussian integration. Thus `PROOF_LISTS_LOG2.md` Lemma 6 gives $|l|+\max_i|d_i|+n_o+c_o=o(1)$ initially and $n_o(0)\asymp1/\log d$. The grid starts after the score restriction. The tested envelope has supremum $O(H^{-2})$. Hence (12) meets `PROOF_LISTS_LOG2.md` Lemmas 3 to 5, which allow precisely these signed jumps and bounded errors. Their proofs use differential inequalities almost everywhere and integrated log rates, so measurable errors suffice. In particular, by (10), (19), (23) to (26) there,
$$
\begin{aligned}
 &c\le X_i\le C,\quad |l|\le C,\quad \int l_+\le C,\quad
 |\{t:|l|>h\}|\le C_h\quad(h>0),\\
 &b_i\ge c,\quad \alpha_i\ge c,\quad p_i(v)\le C e^{-c(t-v)}
       \quad(0\le v\le t\le\sigma_i,\ \text{waiting}),\\
 &p_i\ge c,\quad b_i(t)\lesssim(1+t-\sigma_i)^{-1}
       \quad(t\ge\sigma_i),\qquad b_i(t)\lesssim b_i(v)\quad(v\le t),\\
 &b_i,\ n_o/n_o(0)\gtrsim (1+t)^{-C},\quad kn_o=o(B),\quad
 \int(|l|+\max_i(d_i)_-)\lesssim1+H,\quad \int\max_i(Z_i)_+\lesssim1,\\
 &\int_{\sigma_i}^{\rm end}|a_i-p_i|+\int|\alpha_i-a_i^2{\bf1}_{t<\sigma_i}|\lesssim1+H,\quad
 \int_{\rm waiting}(d_i)_+\lesssim1,\quad
 \max_i(d_i)_-\le Ch_0+e(t),\quad \int e\le C_{h_0}.
\end{aligned} \tag{15}
$$
Here $h_0>0$ is any fixed small level, $e\ge0$, and missing intervals contribute zero. The backward estimate `PROOF_LISTS_LOG2.md` (29) gives $B\ge4H_*$ for small $c_0$ when $B\le k^{1/4}$, and otherwise this is automatic. Since $B\lesssim n$, $\int F\le CK\eta L_{\rm clk}$.

The support calculation `PROOF_LISTS_LOG2.md` (45), (46) now applies. Indeed subtract half the moment log rates in (12) from the coordinate log rates in (11) and integrate using the errors and deletion logs. For every fixed rounded vector the unrestricted Gaussian mass failing its test is at most $e^{-cH_*}$ by (46) there. Thus for the realized vector the continuum loses at most $Ce^{-cH_*/2}$ relatively per coordinate by fourth moments. Even summing over $1+k^8$ cuts improves the grid budget. Rounding and interpolation cost $O(k^{-5})$ by the teacher norm cut and bounded speeds. On unscaled survivors this gives
$$
 z_j^2\asymp b_j q_j^2,\quad L_q\ge .79B,\quad cB\le r\le Ck,\quad
 \max_j u_j^2\le C s_c/B=:Q_b,\qquad
 \int w_j^2w_h^2\,d\nu\lesssim b_j b_h/B . \tag{16}
$$
The complement uses $Dc_o=o(1)$. The last estimate integrates $z_j^2z_h^2/r$. By `PROOF_LISTS_LOG2.md` Lemma 2 and the sixth moment calculation of its Lemma 7, on arbitrary tests
$$
 |V_j/u_j|+|V|+|u\cdot\nabla V|+|f_j|+|f_i^p|\lesssim1/B. \tag{17}
$$
Indeed the sign tail is $Ck e^{-cH^2}$, the averaged fourth sum costs $C\sum b_i^2/B^2$, and the pole error differs from $-2V(e_i)$ by at most $k^C e^{-A_c/2}+\tau$. Individual $R_j$ on support cost $Cs_c/B$. Large $K$ then small $\eta$ improve the rate and integral tests.

**Sampling and distance.** Use the deterministic class in the proof of `PROOF_LISTS_LOG2.md` (50). It has a fixed start, lists of at most $1+k^8$ rounded cuts, nonnegative prescribed poles of polynomial variation and polynomial upper and lower surviving lengths. Variation follows already from bounded rates and total injections. Allow a final interval without cuts with the deterministic bounds proved below. For identical cuts the squared label distance of two backgrounds satisfies (50) there. Its proof pairs the negative background output difference with its differential as in (7), adding at most $C\sqrt k$ times distance times the sum of absolute pole differences. Common cuts decrease the square. The upper curvature on diffuse relative segments is bounded by
$$
 G_0=C(|l|+\max_i(d_i)_-+\max_i(Z_i)_++F),\qquad \int G_0\lesssim1+H \tag{18}
$$
by `PROOF_LISTS_LOG2.md` (47), (15) and (16). At distance and relative stops $k^{-110}$ the nonlinear coefficient has negligible integral even through $2k^{100}$. Integrating the norm and then individual distances gives a bound $k^C$ times the integrated pole difference for sufficiently close histories.

With mesh $e^{-.3D}$ for times and pole values and matching cut lists and endpoint sides, the integrated pole difference is $\le k^C e^{-.3D}$ by spacing times variation, rounding and endpoint fragments. The log count is $O(k^9\log k)+k^C e^{.3D}$. Use one deterministic representative per occupied cell. As in `PROOF_LISTS_LOG2.md` Lemma 7 the sampled output has expected norm error at most $k^C/\sqrt m$ and bounded differences $k^C/m$. The negative log failure at $e^{-D/5}/4$ is at least $e^{.6D}/k^C$, so interpolation gives $e^{-D/5}$ uniformly. The two retained sign copies give exactly the original sampled even output. We sample independent draws, without discretizing extra velocities.

Sampled mass is $O(k)$ by the output mean. The assigned radial and angular upper rates in the half squared distance derivative are $l-Z_i$ and $d_i+\max_j(d_j)_--b_0(a_i-p_i)$ up to $O(F+k e^{-A_c/2})$ by `PROOF_LISTS_LOG2.md` (48), (49). Their sum cancels $Z_i$ since $d_i-b_0(a_i-p_i)=Z_i+(\delta-b_0)(a_i-p_i)$. Both the sum and the angular rate alone are bounded above by (18) plus the chord error, using $g(p_i-a_i)_+\le(Z_i)_+$. In `PROOF_LISTS_LOG2.md` (51) the assigned differential is projected tangentially, removing a radial term of size $O(r|u-e|^2)$ for signed axis $e$. The assigned term on the displacement is $rD\psi_u[(I-uu^T)(u-e)]$ for the output differential. The total Taylor remainder is at most $C(k^{1/4}J_0^{3/2}+J_0^2)$ by the same estimate as in (7) with mass $O(k)$. Pair the negative output discrepancy with the sum of the retained and assigned differentials. The remainder, sampling error and omitted mass enter squared after completing the square. The radial field discrepancy costs $C\mathcal E J_0^2$, which fits the chord error coefficient. The additional pairing, including the radial change of the chord weight, costs
$$
 C\tau(\sqrt k J_0+J_0^2)\le C k^{-100}J_0^2+C k^{101}\tau^2 \tag{19}
$$
by Cauchy-Schwarz. Thus in $(J_0^2)'$ the other terms are bounded by $C(G_0+k e^{-A_c/2}+\sqrt k J_0+J_0^2)J_0^2+C(e^{-2D/5}+M_u^2)$. Assignment square jumps sum to $\le e^{-12A_c}$ and deletions help. Integration gives $J_0\le k^C e^{-6A_c}$ and $\mathcal E\lesssim\sqrt k J_0+M_u+e^{-D/5}\le e^{-5A_c}$. Integrate individual retained absolute errors in unscaled units and divide by polynomially bounded below lengths. Integrate assigned chords with the angular rate alone from $e^{-A_c}$. The forcing in either estimate is at most $k^C\mathcal E_{\rm tot}$, improving both tests.

**Caps and directions.** In the larger cap $U_i\ge1-\gamma_0$ the advantage over each transverse coordinate is at least
$$
 .9(1-\gamma_0)/6-Rb_0\gamma_0-(d_i)_+-\max_j(d_j)_--C/B \tag{20}
$$
while waiting, by `PROOF_LISTS_LOG2.md` (52). Choose the constant part above $.12$. By (15) the costs integrate to at most $.04a+C$ on any waiting interval of length $a$ for small $h_0$. In the ratio of transverse norm to axial modulus the projection cancels and the additive error is at most $C\mathcal E_{\rm tot}$. From entry at $v$ the ratio is therefore at most $Ce^{-.08(t-v)}\sqrt{(1-U_i(v))/U_i(v)}+C(e^{-2A_c}+\tau)$. Choose the smaller cap $\gamma$ to prevent exit. Chord has bounded integral to hit, and assignment occurs within $O(1+A_c)$ unless hit or truncation intervenes, since retained rows are diffuse. The axis log mass rate is $2(l-d_i+\delta(a_i-p_i)-2V(e_i))$. The difference costs $C(1-U_i+1/B+\mathcal E_{\rm tot})$. By (15), (17) and `PROOF_LISTS_LOG2.md` (24) the gain to a waiting endpoint is $4\beta a_i(t-v)+O(1+H)$, including time after assignment.

On every physical row, even while retained, set $\lambda_i=b_i$ on teachers and $\lambda_j=n_o(t)/n_o(0)$ off span. Use the scale of `PROOF_LISTS_LOG2.md` (54),
$$
 B_j^{\rm ang}=-d_j+(a_j-p_j)G_4(u_j)-V_j/u_j,\qquad
 Z(0)=|z^*|,\quad Z'/Z=l+\sum_{\rm all}U_jB_j^{\rm ang},\qquad
 n_j=Zu_j=\sqrt{\lambda_j}y_j . \tag{21}
$$
Keep $Z,n_j$ continuous at jumps. Write $Z_o^2=\sum_{j>k}n_j^2$. Write $h_z$ for the additional physical velocity. Relative to the reference, the angular error is
$$
 -\nabla_s(\langle G,\psi_u\rangle-\mathcal H(u))+(I-uu^T)h_z/|z|
$$
and the log length rate error is $-2(\langle G,\psi_u\rangle-\mathcal H(u))+u^Th_z/|z|$. The velocity terms have norm at most $\tau$ separately from the field terms, so both errors are $O(\mathcal E_{\rm tot})$. Substitution gives
$$
\begin{aligned}
 y_j'&=[(a_j-p_j)G_4(u_j)-V_j/u_j-f_j]y_j+\zeta_j,\qquad
 |\zeta|\le k^C\mathcal E_{\rm tot}|y|,\\
 (\log(\sqrt r/Z))'&=C(u)+O(\mathcal E_{\rm tot}),\qquad
 |C(u)|\lesssim\sum_i U_i^2+1/B .
\end{aligned} \tag{22}
$$
Indeed the angular error is multiplied by $Z/\sqrt{\lambda_j}$ and the factors and inverses cost powers of $k$ by (15). The initial additive error relative to the deterministic lift is $\le k^C(e^{-.4\eta_o D}+d^{-J})$ on teachers and in complementary norm by Lemma 2, (9) and the initial factor floors. The score and grid restrictions change the initial teacher moments by negligible relative amounts.

Call the first time $|y|\ge k^{L_{\rm cut}}$ the cutoff, with a large fixed exponent. Before cutoff all integrated forcing costs even with fixed polynomial factors are $o(e^{-1.5A_c})$. The diagonal rates are bounded below by $-C(1/B+\max_i(Z_i)_+)$ and above on the complement by $C/B$. Cuts increase moduli with negligible total log change. Thus
$$
 |y_i|\ge c|q_i|-e^{-A_c}\ (i\le k),\qquad Z^2\gtrsim L_q,\qquad Z_o^2\le Ckn_o+e^{-A_c}. \tag{23}
$$
Use the teacher norm cut and polynomial moment floors to absorb the summed additive errors. On excursions below $2|q_i|$ the relative lower loss beyond reset is at most $C(\lambda+\sup_{s\le t}q_i^2/L_q(s))$ plus the same absolute allowance, by integrating the adverse teacher term using (15). For upper bounds $h=|y_i|+e^{-A_c}$ satisfies $h'\le(C/B+k^{-110})h+Ch^3/L_q$. Removing the linear factor and log jumps and integrating $h^{-2}$ bounds $|y_i|$ by $C(|q_i|+e^{-.9A_c})$ when $s_i\int dt/L_q$ is sufficiently small. A transverse raw sum with polynomial floor suffices as denominator.

After cutoff the ratio $h=|y_i|/|y|$ or the corresponding block ratio satisfies `PROOF_LISTS_LOG2.md` (57) with $\mathcal E_{\rm tot}$, by subtracting the mean diagonal rate in (22). The direction square is $\le k^{C_1}h^2$, the cubic coefficient $\le k^{C_2}$ and the additive term $\le k^{C_2}\mathcal E_{\rm tot}$ with exponents independent of cutoff. At a large multiple of $k^{21-L_{\rm cut}}+e^{-A_c}$ the cubic coefficient times squared modulus integrates negligibly for large $L_{\rm cut}$ and the linear coefficient has bounded integral. Indeed it suffices to make $k^{C_2+2}(k^{21-L_{\rm cut}}+e^{-A_c})^2=o(1)$ and $k^{C_1}(k^{21-L_{\rm cut}}+e^{-A_c})^2=o(k^{-20})$. Thus a modulus $\le k^{21}$ at cutoff gives square $\le k^{-20}$ thereafter. Before cutoff, for teacher moduli bounded below, differentiation gives
$$
 (3/y_i^2)'=-\alpha_i(6G_4(u_i)/U_i)/Z^2+O(1/B)(3/y_i^2)+O(k^{-100}),\qquad
 (\log|y_i|)'\ge .9 U_i/6-C/B-O(k^{-100})\quad\text{while waiting}. \tag{24}
$$
The forcing in the reciprocal costs at most $6|\zeta_i|/|y_i|^3$. Throughout, including after cutoff, the log mass gain on any interval is at most
$$
 C(1+H)+4\int\sum_i(a_i-p_i)_+J_4(u_i) \tag{25}
$$
by integrating $-4\mathcal H+O(\mathcal E_{\rm tot})$ with (15). Thus the estimates of `PROOF_LISTS_LOG2.md` Lemma 9 used below hold with the total trajectory error.

**Deadlines.** Fix small positive constants $\delta_0,\delta_1,\varepsilon,\epsilon_1,\rho_1$ with $\delta_1<.1$, $\varepsilon<.05$, and a large $R_{\rm test}$ as in the final table. For a designated column $i$, the transverse scores and transverse raw sum refer to the other teachers and to $\sum_{j\ne i}b_j q_j^2$, respectively. All counts in `PROOF_LISTS_LOG2.md` Lemma 10 are counts of the original draws. Its proof uses the score law, the norm cuts, bounded moment speeds and negligible grid losses on $t\le k^2$, with a simultaneous mesh of bounded weights. These hypotheses hold by (12) to (16). In particular the scores $\ge s_c$ on any draw sum to at most $(1+\delta_0)D$. For each column and each integer $s_c\le j\le(1-\delta_1)D$ at least $m e^{-j-O(H)}$ draws have designated score in $[j,j+1]$, transverse scores $\le10H$ and transverse raw sum within $\varepsilon B$ of $B$ throughout. For a line waiting through $t\ge v$ we obtain
$$
 C_i(v)>(1+\epsilon_1)3/(2j)
 \quad\Longrightarrow\quad
 4\beta a_i(t-v)\le j+C_R(H+1/\rho_1+A_c+1). \tag{26}
$$
Indeed in `PROOF_LISTS_LOG2.md` (62) the transverse part of $Z^2$ is $(1+O(\varepsilon+\varepsilon_s)+o(1))B$ by (23), the excursion bounds and $H\lambda+H/H_*=o(1)$. Until $U_i=\rho_1$ divide this by $1-\rho_1$ for an upper bound. In (24) the decrement factor $6G_4/U_i\ge1$ forces this crossing by $v$ for small $\rho_1,\varepsilon,\varepsilon_s$. At crossing $y_i^2\gtrsim\rho_1 B_{\rm entry}$ with $B_{\rm entry}$ the current $B$. Before cap $Z^2\lesssim B_{\rm entry}$ by the fixed gap and forward comparison in (15). At this point the reciprocal is $O(1/(\rho_1 B_{\rm entry}))$, and until cap its leading decrement rate is at least $c/B_{\rm entry}$ by (15). The integrating factor costs $1+o(1)$, so the cap must be reached within $O_R(1/\rho_1)$ time if still waiting. These bounds and (15) exclude cutoff before cap. Up to cap (24) gives $\int U_i\lesssim1+H$, and the transverse fourth sum costs $O(H\lambda)$. By (22) the cap mass is at least $k^{-C}/(2m)$ using just one copy per draw. Once the assignment delay is available, summing the cap gains gives $C\ge p_i(t)\ge\tfrac12\exp(-j+4\beta a_i(t-v)-O_R(H+1/\rho_1+1))$. The factor two costs only $\log 2$. Shorter intervals fit the travel and assignment allowances directly.

The consequences of `PROOF_LISTS_LOG2.md` Lemma 11 now follow on any prefix by taking a line waiting at its endpoint, possibly just incoming. At $\lambda=L_{\rm clk}/(2S_1)$ use $j=S_1$ since $C_i\ge c\lambda$. The remaining $O(S_1)$ time costs $O(S_1/H_*)=o(1/S_1)$ in clock, excluding both time limits since $B\le Ck$. From $B\le R_{\rm test}w$ for $w=O(D)$ take $j=\lceil\sqrt w\rceil$ to leave $O_{R,R_{\rm test}}(\sqrt w)$ time, including the time to the antecedent by forward comparison. Here $w\gtrsim H_*\gg S_1^2$. For a small fixed $b_{\rm cut}>0$ truncate at the first $B\le b_{\rm cut}D^2$ or the current endpoint, calling the result $T_b$. Put $\Delta=D^{.999}$ and $T_b'=(T_b-10\Delta)_+$. Then
$$
 B\gtrsim b_{\rm cut}D^2,\quad x\le C_{b_{\rm cut}}D\quad(t\le T_b),\qquad
 \text{duration after crossing}\le C_R\sqrt{b_{\rm cut}}D+o(D). \tag{27}
$$
At $\lambda=C/D$ use $j=\lfloor.8D\rfloor$ to leave $O(D)$ time. At the small crossing use $j=\lceil\sqrt{b_{\rm cut}}D\rceil$ with $C_i'\gtrsim1/(b_{\rm cut}D^2)$ forward, as in `PROOF_LISTS_LOG2.md` (63). The leading constant is independent of $b_{\rm cut}$.

**Passages and translation.** In the remainder of this step constants may depend on $b_{\rm cut}$ and constants in vanishing errors also on fixed $P$. The rectangle and prefix estimates `PROOF_LISTS_LOG2.md` Lemma 12, (65) to (68), concern the raw squares with arbitrary common coefficients. They use $B\asymp n$, (27) and forward comparison, all available here. In particular discard the worst $\lceil D^{1.99}\rceil$ draws at both ends of each halving block of $n$ and for the prefix integrals at block ends, using both limits at jumps. This discards $O(D^{1.99}\log D)$ draws. Call all remaining draws good. For each of them
$$
 L_q\asymp B,\qquad
 \int_0^{x(t)}|L_q/B-1|\,dx\lesssim D\sqrt{D/n(t)}+D^{.006}\quad(t\le T_b). \tag{28}
$$
Both signs have the same $L_q$. Call scores $>.95D$ marks. Write $M_i$ for the maximum score in column $i$, and call its maximizing draw the winner. The same lemma gives at most one mark per draw and $M_i=D+O(\log D)$ with transverse scores $O(\log D)$ on the winning draws. Exclude from the prediction the winner columns of discarded draws and **both possible assignment destinations** of each discarded draw on this prefix. This still costs $O(D^{1.99}\log D)$ columns.

Put $Q_i(x)=a_i^2x+\Lambda_i$, $\xi_i=3D^2/(2M_i)$ and $E_{\rm pass}(n)=D\sqrt{D/n}+D^{.006}+D^2(1+H)/n$. On good copies through $T_b$ count activation at the first waiting $U_i\ge D^{-.1}$ or $|y_i|\ge k$ before or at cutoff. Use both sides of jumps. By `PROOF_LISTS_LOG2.md` Lemma 13, (70) to (75), with (22) to (24), activation at $z$ requires $s_i\ge cD$ for small fixed $c=c(b_{\rm cut})$ and gives
$$
\begin{aligned}
 Q_i(x(z))&\ge 3D^2/(2s_i)-O(E_{\rm pass}(n(z))+D^{2.1}/n(z)+D^2/k^2),\\
 3D^2/y_i^2&=3D^2/(2s_i)-Q_i(x)+O(E_{\rm pass}(n)).
\end{aligned} \tag{29}
$$
The second line is for good winners and good bin draws with designated score $\ge cD$ and transverse scores $O(\log^2D)$ until cap or hit. To see the scope of this calculation, small scores are excluded by the cubic estimate using (28), (27). On the other entries (23) gives modulus $\gtrsim\sqrt D$. The lower excursion bound with the refined square error of (9) gives exactly `PROOF_LISTS_LOG2.md` (73), since all additional errors even after summation are $o(k^{-100})$. Its weighted fourth sum (74) uses only ordered squares. The relative loss $O((1+\log^2 D)/D)$ costs $O(1+\log^2D)$ in $dx$, and (28) controls replacement of $B/L_q$. The series error in (24) and replacing $\alpha_i$ by $a_i^2$ cost $O(D^2(1+H)/n)$ by (24), (15). The terminal reciprocal is at most $C D^{2.1}/n+3D^2/k^2$ by the two activation tests. For the second line the transverse upper estimate uses the same cubic inequality and $kn_o/B=O_P(1/D)$ by `PROOF_LISTS_LOG2.md` (27), (28) and reset. The fixed gap excludes cutoff. The deterministic shift in (9) is common to both copies. With $x'\gtrsim D^2/n(z)$ forward, the time error for passage of $Q_i=\xi_i$ after activation is at most
$$
 C\left(\sqrt{n/D}+nD^{-1.994}+1+H+D^{.1}+n/k^2\right)=o(\Delta). \tag{30}
$$
The first two terms are at most $O(D^{.995}+D^{.996})$. Conversely at passage a still waiting uncapped good winner has reciprocal $3D^2/y_i^2=O(E_{\rm pass}(n))$ and $Z^2\lesssim n$ forward until cap using $n$ at passage. Equation (24) forces cap within the same allowance if available.

Use `PROOF_LISTS_LOG2.md` Lemma 14 with $x$ rounded down to multiples of $D^{-3}$ at spacing $D^{.998}$ through $T_b$. Write $x_w$ for the record at time $w$. Let $\mathcal P(t)$ contain columns whose proposed dates all exceed $t$. These dates are the time of the first record with $Q_i(x_w)\ge\xi_i$ plus $D/(4\beta a_i)$ and, at any record $w$ with $r_i(w)=3D^2/(2Q_i(x_w))\le D-3D^{.96}$, the time $w+r_i(w)/(4\beta a_i)$. A zero denominator gives infinity. With $U(t)=\{i:\sigma_i>t\}$, off the exclusions,
$$
 \mathcal P(t+\Delta)\subset U(t)\subset\mathcal P(t-\Delta)\quad(0\le t\le T_b). \tag{31}
$$
For the first deadline a single winning copy suffices. By (30) it caps by the record plus $o(\Delta)$ if the line still waits. The mass floor $k^{-C}/(2m)$ follows from (22) as in (26), since the integral of the transverse maximum square is $O(\log^2 D/D)$. Waiting until the proposed date plus $\Delta$ would allow assignment and give mass at least $\exp(4\beta a_i(\Delta-o(\Delta))-O(1+H))$, contradicting (15). For the second date use one copy per good draw in bin $\lceil r_i(w)+D^{.96}\rceil$. The binomial estimate in the proof of `PROOF_LISTS_LOG2.md` (76) leaves $m e^{-j-O(\log D)}$ such draws with small transverse scores after polynomial discards, since $r_i(w)\gtrsim D$ and $j\le D-D^{.96}$. The threshold saving of order $D^{.96}$ exceeds $E_{\rm pass}=O(D^{.51})$, forcing cap by the record if still waiting. Summing the cap gains as in (26) forces hit by the date plus $O(D^{.96}+H+1+A_c)=o(\Delta)$. The factor two in mass fits this slack.

Conversely every contributor at a nonexcluded hit, including an incoming assignment, is good and activated on the destination. An unactivated entry at cutoff cannot assign there while waiting. By the score sum bound of `PROOF_LISTS_LOG2.md` Lemma 10, competing scores are $\le(1-c/2)D$ for $\delta_0<c/4$. For each competing activation on a waiting line $j$, the good bin at $\lceil s_j+5D^{.96}\rceil$ has capped by then by (29), even on an excluded competing column. The same lower mass sum bounds the competing log gain from activation to hit or endpoint by $s_j+O(D^{.97})$. Smaller scores together cost $O(D\lambda)$ by their maximum square, and each of the bounded number of large scores costs $O(1+H)$ before activation and after hit by (24), (15). For each specification of large scores use `PROOF_LISTS_LOG2.md` (67) on draws. Multiplying by at most two physical copies and by $Ck/m$ for initial mass, (25) gives the bound in `PROOF_LISTS_LOG2.md` (77) with the maximum taken over both signs,
$$
 2\exp\{-\lfloor s_i\rfloor+\max_{\rm group}4\beta a_i(t-z)+O(D^{.97})\}. \tag{32}
$$
Here $z$ is the destination activation. Polynomially many groups supply at least $.1$, so some contributor has $4\beta a_i(t-z)\ge s_i-O(D^{.97})$ and $t-z\gtrsim D$. For $s_i\ge D-10D^{.96}$ some record reaches the first threshold by $z+o(\Delta)$ by (30), allowing $O(D^{-3}k/D^2)$ and two grid steps. Otherwise at the next record $r_i\le s_i+O(D^{.51})$ by (29), giving the second date. These records are available. This proves (31) also with ties by the slack.

Conditional only on the marks and absences, `PROOF_LISTS_LOG2.md` Lemma 15, (78), applies. The shifts are deterministic and the last $LD$ time units with one predecessor suffice for fixed $L>1/(4\beta)+1$ since qualification persists and delays are bounded. The log count remains $O(D^{.002}\log D+\log k)$. The arbitrary deletion allowance there covers the enlarged exclusions, with no conditioning on paths or assignments. In particular, for any predicted set $I$ and the excluded set $E_{\rm col}$ we have $\sum_{i\in I\setminus E_{\rm col}}a_iq_i^2\ge\sum_{i\in I}a_i-o(|I|+D^2)$ simultaneously on every draw. Consequently `PROOF_LISTS_LOG2.md` Lemma 16, (79) to (82), gives on **every** draw
$$
 L_q(t)\gtrsim D^2,\qquad \int_0^t ds/L_q(s)\le\lambda(t)+o(1/D)
 \quad(t\le T_b'),\qquad L_q(t)\gtrsim B(t+8\Delta)\quad(0\le t\le T_b',\ T_b\ge10\Delta). \tag{33}
$$
Indeed off exclusions $U(t+5\Delta)\subset\mathcal P(t+3\Delta)\subset U(t+\Delta)$. At $t+8\Delta$ earlier hits cost $O(k/\Delta)=O(D^{1.991})$. The common waiting envelope `PROOF_LISTS_LOG2.md` (24) and positive envelope for $b_i-a_i$ in (80) there give (81) there, with integrated envelope cost $O((1+H)/D^2)$. Translation costs at most $C\Delta/D^2=o(1/D)$ on each prefix. For $T_b<10\Delta$ only zero occurs and the norm cut suffices.

**Mass and events.** We apply the charge calculation `PROOF_LISTS_LOG2.md` Lemma 17, (83) to (89), to each physical tail through assignment or endpoint. Here are the details of its dependence on the trajectory. A draw is bad at integer level $\lceil s_c/2\rceil\le v\le\lfloor D/5\rfloor$ if $|L_q/B-1|>\varepsilon$ somewhere with $B\ge R_{\rm test}v$. Those bad at the highest level form a set of at most $k^{20}$ draws by `PROOF_LISTS_LOG2.md` Lemma 10. Call the other tails regular and use level $w$ of `PROOF_LISTS_LOG2.md` (61), the maximum of $\lceil s_c/2\rceil$, the sum of floors of scores $\ge s_c$ and one plus the largest bad level (zero if missing). There are at most $m e^{-(1-2\delta_0)w}$ such draws of level $w$.

Work up to the first $B\le R_{\rm test}w$, using the incoming limit if a cut crosses the level and charging the remaining time from that cut. On this part the lower excursions before cutoff give $Z^2\ge(1-O_R(\varepsilon+\varepsilon_s+1/R_{\rm test})-o(1))B$ by `PROOF_LISTS_LOG2.md` (83) since scores are $\le w+1$ and $L_q\ge(1-\varepsilon)B$. Later time costs $O(\sqrt w)$ by (26). Count scores $\ge s_c$. The smaller entries cost $O(1)$ together in (25) since $s_c\lambda\le\eta L_{\rm clk}$ is small. On the highest bad class instead work through $T_b'$ and count scores $\ge\omega D$ for sufficiently small $\omega$. Use (33) and (23) to get $Z^2\ge(1-O(\varepsilon_s)-o(1))L_q$ before cutoff. Smaller entries cost $O_{b_{\rm cut}}(1)$ together. Up to any waiting endpoint there,
$$
 \int\alpha_i(1/L_q-1/B)\,dt\le a_i^2 o(1/D)+O_{b_{\rm cut}}((1+H)/D^2) \tag{34}
$$
by subtracting $a_i^2$ and using (15), (27), (33) on the remainder.

Fix $\mu_1>0$ with $R\mu_1<.01$. For this charge define activation of a counted entry by the first waiting $U_i\ge\rho_1$ or $|y_i|\ge k$ through cutoff, using both limits at jumps. If it is still waiting and unactivated at cutoff, its later square is negligible by the normalized estimate after (23). If activation occurs on the part being charged, write $z$ for its first time. Then (24) gives $C_i(z)\ge(1-\epsilon_1)3/(2s_i)$ as in `PROOF_LISTS_LOG2.md` (85). Indeed the series factor is $\le1+C\rho_1$, the linear integral is $o(1)$ and the terminal reciprocal costs $\le C/(\rho_1 B)+3/k^2$ or $\le C_{b_{\rm cut}}/(\rho_1D^2)+3/k^2$ respectively. The initial relative error is $O(\varepsilon_s)$ and (34) bounds the signed excess. Take the small tolerances first, then $R_{\rm test}$ large. For a counted score $s_i\le(1-\mu_1)D$ the bin $\lceil(1+4\epsilon_1)s_i\rceil$ is in range and satisfies the strict test (26) since $(1+\epsilon_1)/(1+4\epsilon_1)<1-\epsilon_1$ for small $\epsilon_1$. Before cap $J_4\le\beta(1-\gamma)^2$, yielding total cost per such entry at most
$$
 (1-\gamma)^2(1+4\epsilon_1)s_i+C_R(1+H+1/\rho_1+A_c). \tag{35}
$$
This includes preactivation by (24), after hit by (15), and cap to assignment or hit by (20).

There is at most one higher score. If it occurs on $i$, pay the rate $4\beta R$ once on the union of the other counted waiting intervals after activation, since $\sum U_j^2\le1$. Their deadlines cost at most $R(1+4\epsilon_1)(\mu_1+\delta_0)D$ plus the per-entry errors. Outside the union before the high cap or hit, `PROOF_LISTS_LOG2.md` (87) follows by subtracting the direction-square mean in (21). For $|u_i|\ge k^{-10}$ the own term in $(\log|u_i|)'$ is at least $.9\gamma U_i/6$, with costs bounded by
$C_R((d_i)_++\max(d_j)_-+\sum_{j\ne i}(a_j-p_j)_+U_j^2+1/B+k^{10}\mathcal E_{\rm tot})$.
Clip at $-10H$. Endpoints cost $O(H)$ per component and ignored fourth powers at most $k^{-40}k^2$. The additional velocity costs $Ck^{12}\tau$ in total. The transverse terms here have only the smaller-entry, preactivation and learned costs already bounded. This leaves the union cost free of any inverse cap gap.

The sum of counted scores on the regular part is at most $w(1+1/(s_c-1))$ by restoring floors, and on the highest bad class it is at most $(1+\delta_0)D$. Without a high score the leading coefficient in (35) is strictly below one. With a high score the union costs at most $R(1+4\epsilon_1)(\mu_1+\delta_0)D$ to leading order, with $w\ge(1-\mu_1)D-1$ on the regular class. Thus the saving $\kappa_R$ in `PROOF_LISTS_LOG2.md` (88), (89) applies since $H=o(s_c)$ and $A_c=\alpha s_c$ with small $\alpha$. This bounds the log gain by $(1-\kappa_R)w$ on the regular class and by $(1-\kappa_R)D$ through $T_b'$ on the highest bad class. The last strip costs $O(\Delta)$ and (27) leaves half the saving for small $b_{\rm cut}$. Counting both copies gives a single upper bound
$$
 2Ck\sum_{w\ge s_c/2}e^{-(\kappa_R-2\delta_0)w}
 +2Ck^{21}e^{-\kappa_R D/2}=o(e^{-10A_c}). \tag{36}
$$
It includes past injections at their incoming radii, proposed assignments, remaining tails and sampled survivors failing a proposed cut on the incoming vector. Such failures already qualify by score or bad level. All estimates start at reset even for later deletions.

At reset the counts and initial mass bound give the tests strictly, with no caps. On a continuous prefix allow equality at first contact. The preceding estimates improve all tests. At simultaneous events use (36) before changing membership, treating a jump-caused hit as still waiting. Inject first with the square cost above, leaving $b_i$ unchanged, then cut if still learning. Deletion decreases distance and newly removed rows are diffuse. The improved field and rate bounds apply again with the new masses. This is the closure of `PROOF_LISTS_LOG2.md` Lemma 18 with at most $2m$ assignments, $k$ first hits and $1+k^8$ cuts. Equation (26) excludes premature time stops.

**Autonomous interval.** Split each reference pole at $t_f$ in the current proportions with the assigned signs, without a distance jump. The deterministic proof of `PROOF_LISTS_LOG2.md` Lemma 19, (90) to (92), uses just the initial bounds now obtained. In detail the envelope $K_+ Q_+/(1+.001v)$ at age $v=t-t_f$, $Q_+=s_c/B(t_f)$, has integral $O(K_+ Q_+H)=o(1)$. Equations (12), (15) continue with exact poles. The reciprocal formula (91) there and (16) at $t_f$ bound the maximum surviving square by $C Q_+$. Age gives $\max b_i+n_o+c_o+k^{-1}\sum p_i b_i\lesssim(1+v)^{-1}$. Successive convolution in `PROOF_LISTS_LOG2.md` (32), then (14) there, gives from bounded initial data
$$
 |l|+\max |d_i|+\max |a_i-p_i|+\max b_i+n_o+c_o\lesssim(1+v)^{-1}. \tag{37}
$$
This improves the envelope by `PROOF_LISTS_LOG2.md` (9) for large $K_+$. The global absolute potential and upper negative row Hessian have the same decay by `PROOF_LISTS_LOG2.md` (41) and the proof of its Lemma 19. These deterministic estimates give polynomial lengths, pole variation and integrated curvature $O(1+H)$ as required for sampling above.

At distance and omitted mass stops $e^{-A_c}$ the field discrepancy is at most $C(\sqrt k e^{-A_c}+e^{-D/5})$. Hence $M_u\le k^C e^{-10A_c}$ by the log mass rate including $2\tau$. Now all compared rows follow their respective fields up to the extra physical force. The square calculation `PROOF_LISTS_LOG2.md` (93) gains (19), of bounded coefficient integral and integrated source $O(k^{201}\tau^2)$. Polynomial propagation improves both stops. At $v=k^{100}$ the reference norm is at most $C(\sum|a_i-p_i|+B+kn_o)=O(k^{-99})$ by (37), and sampling, distance and omission cost $o(k^{-100})$. This proves Lemma 3. $\square$

## 4. Variation of the moments

**Lemma 4.** On learning prefixes put $d_j^*=l-d_j$, $D_+=\max_{\rm all}(d_j^*)_+$. Including atoms in total variation,
$$
 \int D_++\int\max_i(Z_i-l)_+\lesssim1,\qquad
 \max_i({\rm TV}\,b_i+{\rm TV}\,p_i)\lesssim1,\qquad
 \max_{\rm all}\int |d_j^*|\lesssim1+H. \tag{38}
$$

**Proof.** The last assertion uses `PROOF_LISTS_LOG2.md` (24) with waiting endpoint at hit or truncation, backward decay in (15), then $d_i=b_i-(a_i-p_i)$ and (15) after hit. Off span $c_o\lesssim k/d$.

Use the variables of `PROOF_WEIGHTS_SAMPLES.md` (24),
$$
 D_i=b_i+gp_i,\quad c_i=D_i/X_i,\quad s_i^*=\delta p_i b_i/D_i,\quad
 x_i=c_i(d_i-s_i^*)=d_i-\delta p_i(a_i-p_i)/X_i. \tag{39}
$$
The denominators have fixed positive floors. By `PROOF_LISTS_LOG2.md` (15) to (22), $\operatorname{TV}s_i^*\lesssim1$ and $\int_{\sigma_i}^{\rm end} b_i(|l|+|d_i|+b_i+F)\lesssim1$. Indeed the product bound there is $C(1+\int l_+^2)$, bounded by (15) here. Thus $b_i$ has bounded variation after hit. Before hit $\int|p_i'|\lesssim\int p_i\lesssim1$. The derivative of $c_i=1+\delta p_i/X_i$ costs $Cp_i$ before hit and $C(b_i|p_i'|+|b_i'|)$ afterwards, integrable since $|p_i'|\lesssim |l|+|d_i|+b_i+F$. Jumps cost $C$ times the component jumps. Addition in (12) gives $X_i'=2X_i(l-x_i)+O(F)$. Differentiating (39) leaves
$$
 dx_i=2D_i(l-x_i)\,dt+dE_i,\qquad \|dE_i\|_{\rm TV}\lesssim1 . \tag{40}
$$
Here the remaining terms use bounded factors times $dc_i,ds_i^*$, the integrable errors and the jump differences.

Let $\bar l(0)=l(0)$ and $\bar l'=4\sum X_i(x_i-\bar l)$. Between jumps
$$
 (l-\bar l)'=-4\sum X_i(l-\bar l)+4kn_o(c_o-l)+O(kF). \tag{41}
$$
The signed complement equation gives $\int n_o(c_o+l_-)\le n_o(0)/2+\int n_o(l_++F)$ since cuts decrease $n_o$. The damping is at least $ck$ and total jumps are $o(1)$. Thus $\int|l-\bar l|\lesssim1$ and $\sup|l-\bar l|=o(1)$ by $n_o=o(1)$, bounded $l$ and $\sup F=o(1)$. Substitute $\bar l$ in (40) at bounded variation cost per line.

We use the argument of `PROOF_WEIGHTS_SAMPLES.md` (27). Freeze the coefficients $2D_i,4X_i\in[c,C]$. Scalar integration gives a positive constant-preserving homogeneous evolution. Over one unit each line column contributes $\ge c'/k$ to every row. Indeed a unit input on line $j$ remains $\ge e^{-C}$ there, forces the centre to at least $c''/k$ during the second half and hence every terminal line to at least $c'/k$. Removing these common weights contracts oscillation by a fixed factor. For a unit centre impulse the centre is bounded by $e^{-ckt}+M(t)$ with running line maximum $M(t)\le C\int_0^t(e^{-ckv}+M(v))dv$. Thus both first-unit integrated mean disagreement and terminal oscillation are $O(1/k)$. Contraction sums the tail. For a unit line impulse subtract the isolated decay $\exp(-\int 2D_j)$ on that line. It contributes $O(1/k)$ directly to integrated mean disagreement and forces only the centre by at most $Ce^{-ct}$. These bounds apply on truncated intervals. Superposing data and measures of total size $O(k)$ gives
$$
 \int k^{-1}\sum|x_i-\bar l|\lesssim1,\qquad \sum{\rm TV}\,x_i\lesssim k. \tag{42}
$$
The second bound uses (40). The centre input $\sum X_ix_i/\sum X_i$ has bounded variation since normalized weight derivatives are $O(1/k)$ and sum to zero, permitting subtraction of $\bar l$ there. Weight jumps cost $C\sum|\Delta X_i|/k$. For $dy=\lambda_*(v-y)dt+dE$ with $\lambda_*\ge0$, integration of the absolute difference gives $\int\lambda_*|v-y|\le|v(0)-y(0)|+{\rm TV}\,v+\|dE\|_{\rm TV}$. Apply first to the centre and then to each line. Recover $X_i=a_i+s_i^*+x_i/c_i$ and split using pre-hit variation of $p_i$ and post-hit variation of $b_i$.

Finally for $w_i=\bar l-d_i$ and $h_i=(Z_i-\bar l)_+$, (12) gives
$$
\begin{aligned}
 w_i'&=\bar l'-2X_iw_i-2\delta p_i(a_i-p_i)+O(F+|l-\bar l|),\\
 h_i'&\le-2gp_i h_i+C(D_++F+|l-\bar l|+|\bar l'|).
\end{aligned} \tag{43}
$$
In the first inequality for positive parts the adverse pole term costs $C\max_j(Z_j)_+$ since $g(p_i-a_i)=Z_i-b_i$. Convolve with a common exponential of rate $2\inf X_i>0$, using the maximum initial value and total deletions. Its integral is bounded by (15), (41) and variation of $\bar l$. Restore $l$ and use $l_+$ off span to obtain $\int D_+\lesssim1$.

The second line uses $(b_i')_+\lesssim D_++F$. On waiters $b_i-a_i\le E_+$ with a common bounded nonnegative envelope of bounded integral, by damping at least two on its positive part and forcing $C(l_++F)$ with downward cuts. Hence $Z_i\le E_+-\epsilon_0$ where $\epsilon_0=\delta-.1g>0$. Thus $h_i\le E_++|l-\bar l|+C{\bf1}_{l<-\epsilon_0}$ there, with bounded integral by (15). Use a fixed damping below the learned floor of $2gp_i$ everywhere, adding that damping times this common waiting envelope to the forcing. Positive jumps cost at most $g$ times total injections. A single convolution from reset and restoration of $l$ give the remaining maximum in (38). $\square$

## 5. The interval for the odd response

For ReLU provisionally stop after reset at $|\Omega|=d^{-H_{\rm stop}}$. Choose the precision so $2d^{-H_{\rm stop}}$ plus the normalized direct error is strictly below $\tau$. By (4) and Lemma 2 the initial odd vector is below the stop for sufficiently large $J$. Lemma 3 applies through contact since $\|T_z\|\le2|z|$. On the learning portion of this prefix truncate at the first $B\le K_{\rm end}D^2$, including a possible crossing at reset. Denote the truncated endpoint by $t_e$ and set $u_f=(t_e-10\Delta)_+$. Here $K_{\rm end}$ is a large fixed constant. The remaining learning duration is $O_{K_{\rm end}}(D)$. Indeed from a crossing $B\lesssim K_{\rm end}D^2$ forward, so on a line waiting at the tested endpoint it takes at most $O_{K_{\rm end}}(D)$ to the threshold of (26) with $j=\lfloor.8D\rfloor$, followed by $O(D)$ waiting time. Trimming costs at most $10\Delta$. If $u_f=0$ we use the symmetry argument of Section 8 directly from reset.

**Lemma 5 (small coordinates).** Suppose $u_f>0$. Then $u_f\le T_b'$, $\lambda(u_f)=O(1/D)$ and $u_f=O(k/D)$. Call a teacher with $s_i>.95D$ a leader of the draw. Only a leader can cap through $u_f$, and each draw has at most one. For every other teacher $|y_i|\le C(|q_i|+e^{-.9A_c})$ before cutoff, and the maximum nonleader direction square, even over draws, has bounded integral.

**Proof.** The time bounds follow from (27) and $B\le Ck$. Through $t_e$ we have $B\gtrsim K_{\rm end}D^2$ including the negligible crossing jump. For a line waiting through $v\le u_f$ use $j=\lfloor(1-\varepsilon')D\rfloor$ with $\delta_1<\varepsilon'$ and $1.5(1+\epsilon_1)/(1-\varepsilon')<1.51$. The threshold in (26) scaled by $D^2$ is below $1.51D$. Once strictly exceeded, at most $O(D)$ waiting time remains, adding at most $CD/K_{\rm end}$ by bounded $\alpha_i$. Take $K_{\rm end}$ large and approach equality by continuity. Thus $D^2 C_i(v)\le1.52D$. For any $v\le u_f$, $v_0=\min(v,\sigma_i)$, (15), (27), (33) give
$$
 D^2\int_0^v(\alpha_i)_+\,dt/L_q
 \le D^2 C_i(v_0)+a_i^2D^2\int_0^{v_0}(1/L_q-1/B)\,dt+O(1+H)
 \le1.52D+o(D). \tag{44}
$$
The remainder uses both floors after subtracting $a_i^2$ while waiting.

By the lower excursions after (23), $Z^2\ge(1-O(\varepsilon_s)-o(1))L_q$ before cutoff since $\max q_i^2/L_q=O(1/D)$. Stop a nonleader modulus at a fixed large multiple of $|q_i|+e^{-.9A_c}$. Until contact $U_i=O(1/D)$, so for $w=|y_i|+e^{-A_c}$,
$$
 w'\le(C/B+o(k^{-100}))w+(1+o(1))(\alpha_i)_+ w^3/(6Z^2). \tag{45}
$$
The linear integral and cumulative log jumps are $o(1)$. Removing these factors, the relative decrement in $w^{-2}$ is at most $(1+O(\varepsilon_s)+o(1))\,1.9(1.52)/3$ by (9), (44). The numerical factor is $361/375$. Choose the fixed tolerance to keep this strictly below one. This improves the multiple even at tiny moduli. After cutoff the square is at most $k^{-20}$ by Lemma 3. Thus the maximum is bounded by $CD/B(t+8\Delta)+k^{-20}$ using (33), with bounded integral by (27). Uniqueness of a possible leader follows from the mark event of `PROOF_LISTS_LOG2.md` Lemma 12. $\square$

For a path $Y$ let $H_Y$ be the row Hessian of $-|Y|^2\mathcal H(\widehat Y)$ with the reference fixed, and $P_Y(t,v)$ the propagator of $X'=H_Y X$. For partners $z,z'$ take either as base and put
$$
 Y=\sqrt2 z,\qquad x_{\rm pair}=(z+z')/\sqrt2,\qquad U_0=\int_0^{u_f}|\Omega|,\qquad E_1=E+U_0 . \tag{46}
$$
Here $E\le d^{-J}$ bounds normalized direct errors, initial offset and maximum relative pair discrepancy at reset, using the spare factors in Lemma 2.

**Lemma 6 (relative propagation).** On physical bases and retained comparisons while used,
$$
 \|P_Y(t,v)\|\,|Y(v)|/|Y(t)|\le k^{C_0}\qquad(0\le v\le t\le u_f), \tag{47}
$$
with a constant bound from waiting cap to hit. The maximum relative discrepancy $|x_{\rm pair}|/|Y|$ is at most $k^C E_1$. For any fixed $N'$ the zero initial response
$$
 X'=H_Y X-T_Y\Omega \tag{48}
$$
represents $x_{\rm pair}$ within $k^CE+k^{-N'}U_0$ in relative units. The same absolute error bound holds for the sum of pair outputs in (4) using $T_Y X$. One may use the prescribed even trajectory from the physical base at reset or, while retained, the transported sample.

**Proof.** In `PROOF_LISTS_LOG2.md` (41) the quadratic part of the negative row Hessian has upper bound $D_+$. The higher teacher contribution has norm at most $C\max_i|a_i-p_i|U_i$. Indeed $J_4''(v)=O(v^2)$ for $|v|\le1/2$, and on at most four larger entries a unit tangent $\xi$ has $\xi_i^2\le1-u_i^2$. Values and gradients fit by the series bounds after (11). Drop the nonpositive projected Hessian of $-V$ and use (17) for the other terms. On survivors this gives upper bound $D_++CF$ with polynomial radius ratios by (16).

On physical rows continue (21) beyond cutoff. The lower log rate of $|y|$ is at least $-C(1/B+\max_i(Z_i)_+)-k^C e^{-2A_c}$ by (22), with favourable jumps. The polynomial factor bounds give $Z(t)/Z(v)\ge k^{-C}$. Before its cap or hit a leader stays above $c\sqrt D$ in modulus. The cap gap bounds $Z^2$ by the transverse sum divided by $\gamma$, polynomial by Lemma 5 and (23). Thus $|y|$ is polynomially bounded there with exponent independent of $L_{\rm cut}$, excluding cutoff for large $L_{\rm cut}$. Equation (24) gives $\int U_i\lesssim1+H$ on this piece. After hit integrate $|a_i-p_i|$ by (15). Thus outside the waiting cap the higher teacher maximum integrates to $O(1+H)$. It controls also the absolute teacher term in $C(u)$ by (11). With (38), (22) and the lower $Z$ ratio this proves (47) outside the cap.

From cap to hit subtract the actual log radius rate. At the pole the relative radial and mixed blocks vanish up to field errors. The transverse upper bound by (21) is $d_i+\max_j(d_j)_--b_0(a_i-p_i)+O(F)$. Its positive part integrates to a constant by (15), taking $Ch_0<.9b_0$. At chord $\rho$ the change in this upper estimate costs $C\rho+O(F+\mathcal E_{\rm tot})$ by `PROOF.md` (4) on the single large teacher term and the quadratic, the $O(\rho^2)$ transverse teacher bound and the upper estimate for $-V$. Lemma 3 bounds $\int\rho$. This proves the constant bound, and concatenation gives (47).

Taylor expansion gives $|z|z+|z'|z'=T_Yx_{\rm pair}+O(|x_{\rm pair}|^2)$. Expand the common even velocity between $z$ and $-z'$ using oddness in the row. Its field replacement error multiplies the discrepancy by (8). The odd term is $-(T_z+T_{z'})\Omega/\sqrt2$. Thus for running maximum relative discrepancy $d_x$, the error in (48) per base length and the resulting integral bound are, as in `PROOF_WEIGHTS_SAMPLES.md` (36), (37),
$$
 C(E+\sqrt k e^{-A_c}d_x+k d_x^2+|\Omega|d_x),\qquad
 d_x\le k^{C_1}\{E_1+(e^{-A_c}+d_x+U_0)d_x\}. \tag{49}
$$
Here the quadratic remainder uses `PROOF.md` (4) with total mass $O(k)$ and the odd term uses Lipschitz continuity of $T_z$. Since $U_0\le Ck d^{-H_{\rm stop}}$, absorption at $k^{-L_{\rm rel}}$, $L_{\rm rel}>C_1+10$, gives $d_x\le k^CE_1$ before any grouping. Substitute back, using $E_1^2=E_1E+E_1U_0$ and $k^C e^{-A_c}\to0$ for every fixed $C$. This gives the claimed precision with spare powers for summing outputs of mass $O(k)$.

The prescribed base from the same initial state differs relatively by $k^C e^{-2A_c}$ by the same stopping argument with additive velocity error $C\mathcal E_{\rm tot}$. Retained replacements have error $O(e^{-A_c})$ by Lemma 3. For either replacement $\bar Y$ use
$$
 P_{\bar Y}(t,v)-P_Y(t,v)=
 \int_v^t P_Y(t,w)(H_{\bar Y(w)}-H_{Y(w)})P_{\bar Y}(w,v)\,dw . \tag{50}
$$
The Hessian change costs $Ck$ times relative error. Its integral times (47) is negligible, so absorption gives polynomial propagation and difference $k^C e^{-A_c}$ in relative units. The change in $T_Y$ has the same relative control. All replacement errors in the zero initial response multiply $U_0$. $\square$

## 6. Transverse impulses

Let $t_i$ be the first time $p_i\ge k^{-L_0}$ through $u_f$, called the switch, with $t_i=\infty$ if missing. The fixed exponent $L_0$ will be large. By (14) the overshoot is $o(k^{-L_0})$, so the line waits at switch. Backward decay in (15) from any subsequent waiting endpoint bounds the remaining waiting duration by $C_{L_0}H$ even if the pole later falls below its switch value.

Use the discarded draws of (28) through $T_b$. Mark as exceptional targets all their assignment destinations through $u_f$ on either copy. Put $r_i^{\rm imp}=1$ on ordinary targets and $r_i^{\rm imp}=\sqrt{(1+H)k}/D$ on exceptional ones.

**Lemma 7.** For a base assigned to $i$ by $t_i\le u_f$ and $t_j\le v<t_i$, $j\ne i$,
$$
 \frac{|P_Y(t_i,v)T_{Y(v)}e_j|}{|Y(t_i)|}
 \le C r_i^{\rm imp}\sqrt{B(t_j)/B(t_i)},\qquad
 \sum_i r_i^{\rm imp}\lesssim k . \tag{51}
$$
The constants are independent of fixed sufficiently large $L_0$ eventually.

**Proof.** The exceptional contribution divided by $k$ is at most $C D^{1.99}\log D\sqrt{1+H}/(D\sqrt k)=o(1)$ by (1). Each discarded draw supplies at most two destinations. The highest bad class in the mass estimate plays no role here.

Use $M=L_q$ along the entire history up to this row's cap, including any retained part. By (15), (27), (33) and the ordered squares,
$$
 M(t)\lesssim M(v)\ (v\le t),\quad D\int dt/M\lesssim1,\quad
 cD^2\le M\lesssim (1+H)B,\qquad D(1+H)^2/\inf M=o(1). \tag{52}
$$
Indeed filling the largest squares first with bounded weights gives $M\lesssim (1+H)B+D(1+H)$. Ordinary targets have $M\asymp B$ on each contributing base by (28). Also $kn_o\lesssim_P k/D=o(D^2)$ by reset, (12) and $\int(l_++F)\lesssim1$. The last ratio is $O_P(k/D^3)$.

The base has capped on $i$ while waiting, so $i$ is its unique leader. Before cap, $\xi=u_i^2\le1-\gamma$ and
$$
 Z^2\asymp M,\qquad b_i\asymp1,\qquad |y_i|\gtrsim\sqrt D,\qquad
 |n_p|\lesssim\sqrt{D b_p}\quad(p\ne i,\ p\le k). \tag{53}
$$
Use Lemma 5 and (23) on the transverse sum, the complement estimate just obtained and the fixed gap for the upper bound. These estimates hold also on the prescribed replacement of Lemma 6 with half the gap. In (21) the background enters as $u\cdot\nabla V$, so there is no division by small coordinates. The ambient kernel first derivative is Hölder of exponent $1/2$ by the arcsine formula. A direction error $\epsilon$ therefore costs at most $Ck(\epsilon+\sqrt\epsilon)$ per time in log scale. Integration and the polynomial floors preserve (53).

We need the two-sided row Hessian bound $C/B$ for the contribution of $V$. Smooth only $J_4$ in the test field $V$ outside $[-1/2,1/2]$ by an even extension with four bounded derivatives, keeping $f_j$, all moment paths and cuts fixed. By the sign tail in `PROOF_LISTS_LOG2.md` Lemma 2, (16) and `PROOF.md` (4), the errors in value, ambient first derivative and spherical derivatives through order two are at most $Ck e^{-c/Q_b}$. This beats every fixed inverse power of $k$ since $B/s_c\gtrsim H^2$. For the smooth quotient $A_p=V_p/u_p$ pair sign $p$ as in `PROOF_WEIGHTS_SAMPLES.md` (43) to obtain the integral against $\nu$ of
$$
 \frac{w_p^2}{2}\int_{-1}^1 J_{4,\rm sm}''\left(\sum_{j\ne p}u_jw_j+s u_pw_p\right)\,ds . \tag{54}
$$
Its value costs $C/B$ by the quadratic bound for the second derivative, sign averaging and (16). Its integrated second derivative in $u_j$ costs $C\int w_p^2 w_j^2d\nu\le C/B$, including $j=p$. Evenness therefore gives $|\partial_{u_j^2}A_p|\le C/B$ through zero. The ambient Hessian beyond $\operatorname{diag}A_p$ has entries bounded by $C|u_pu_j|/B$, giving the operator bound by Cauchy-Schwarz. Transfer back by the spherical estimates and `PROOF_LISTS_LOG2.md` (41). The smoothed prescribed test changes the response by a negligible coefficient times the impulse by Lemma 6 and (50), using the original Hessian for changes of direction. The ambient first derivative estimate also preserves the log scale comparison.

On this test $Y_1=y_i^2\exp(C\int_0^t ds/B)$ satisfies $Y_1'\ge c\xi Y_1$ with favourable jumps by (22), (54). For $w\le t$, $\xi(w)\lesssim Y_1(w)/M(t)$ by (52), (53). Thus $\int^t\xi^2\lesssim Y_1(t)/M(t)\lesssim1$ and log integration gives $\int^t\xi\lesssim1+H$.

For an impulse before cap use dots for variations in its amplitude, freezing the times and coefficients. Put $P_y=3/y_i^2$ and $L_\perp=\sum_{p\ne i}|n_p\dot n_p|$ including the complement. The impulse $-T_Ye_j$ changes direction by $-e_j+u_ju$ and log length by $-2u_j$. Choose $\dot n(v)=-Z(v)e_j$, giving precisely this direction variation, $\dot P_y(v)=0$ and initial variation $-u_j$ of $\log(|Y|/Z)$. The unprojected equation is
$$
 n_p'=[d_p^*+(a_p-p_p)G_4(u_p)-A_p]n_p . \tag{55}
$$
The teacher term is absent off span. Differentiation follows by subtracting the integral equations on each piece and using bounded derivatives inside the gap for fixed dimension. Since $n_i^2=3b_i/P_y$, differentiating $Z^2$ and the direction squares gives
$$
 |\dot Z/Z|+\sum_{\rm all}|\dot U_p|
 \lesssim L_\perp/M+M\xi^2|\dot P_y| . \tag{56}
$$
We derive the inequalities of `PROOF_WEIGHTS_SAMPLES.md` (44) under (52), (53),
$$
\begin{aligned}
 (|\dot P_y|)'&\le C(F+1/B)|\dot P_y|+C L_\perp/M^2,\\
 L_\perp(t)&\le C\sqrt{M(v)D}\,b_j(t)/\sqrt{b_j(v)}
 +CM(t)D\int_v^t (L_\perp/M^2+\xi^2|\dot P_y|)\,dw .
\end{aligned} \tag{57}
$$
For $N=\sum_{p\ne i} n_p^2\asymp M$ the main reciprocal term is
$-6b_i(a_i-p_i)(1-\xi)G_4(\sqrt\xi)/(\xi N)$.
The coefficients $\binom{2r}r4^{-r}/(2r+1)$ for powers $\xi^{r-1}$, $r\ge1$, of $G_4(\sqrt\xi)/\xi$ decrease, so multiplication by $1-\xi$ gives a decreasing function. At fixed $N$, $\xi$ decreases with $P_y$, giving a nonpositive derivative of the main term since $a_i-p_i>0$. At fixed $P_y$ its derivative in $N$ costs $C/M^2$. The remaining term $2P_y(A_i+f_i)$ uses (56) times $CP_y/B$ and $P_y\lesssim1/D$, $P_y\xi\lesssim1/M$, $M/B\lesssim1+H$. In particular $P_y/(BM)\lesssim M^{-2}$. The cut multiplier on $\dot P_y$ is $b_i^+/b_i^-\le1$, where the superscripts indicate outgoing and incoming limits.

For transverse teachers variation of the numerator in $G_4$ adds homogeneous rate $O(D/M)$ of bounded integral. The normalization and $A_p$ variations cost at most
$C(D/M+1/B)(L_\perp/M+M\xi^2|\dot P_y|)\le CD(L_\perp/M^2+\xi^2|\dot P_y|)$
in log rate. The complement uses only $A_p$. Variation of constants bounds the forced part by $C|n_p(t)|$ times the last integrated bound, valid at zeros by the linear equation. The homogeneous impulse in $j$ costs $CZ(v)\sqrt{b_j(t)/b_j(v)}$ by (12), (55), integrable excess and negligible log losses. Multiply by $|n_p(t)|$ and sum using (53). This proves (57).

For $I(t)=\int_v^t L_\perp/M^2$ we have $|\dot P_y|\le CI$ and $\int_v^t\xi^2 I\le CI(t)$. Gronwall's inequality in $D\,dt/M$ gives
$$
 I(t)\lesssim\sqrt{M(v)D}\int_v^t\frac{b_j(w)}{\sqrt{b_j(v)}M(w)^2}\,dw
 \lesssim\sqrt{M(v)}M(t)^{-3/2}. \tag{58}
$$
Before source hit the relative cost is at most $C_{L_0}H\sqrt{D/M(t)}=o(1)$ since $v\ge t_j$. On the learned part $\int b_j(w)^2dw\lesssim b_j(v)$ by integrating the squared minimum of $Cb_j(v)$ and $C/(1+w-\sigma_j)$. Use $\int_v^t M^{-4}\lesssim1/(D M(t)^3)$ by (52) and Cauchy-Schwarz.

The leader log variation costs $CM(t)\xi(t)I(t)$ by $n_i^2=3b_i/P_y$, and transverse variation divided by $Z$ costs $C(\sqrt{M(v)/M(t)}+DI(t))$ by the scalar integration above. The derivative of $2J_4(u)-uJ_4'(u)$ in $u^2$ is $O(u^2)$ inside the fixed gap. Thus (22), (54), (56) bound the varied log length ratio rate by
$$
 C(\xi+D/M)(L_\perp/M+M\xi^2 I). \tag{59}
$$
The direct part of $\int\xi L_\perp/M$ costs $C\sqrt{M(v)D(1+C_{L_0}H)}/M(t)$ by the two square integrals, its remainder $CDI(t)(1+H)$. The $DL_\perp/M^2$ integral is $DI(t)$. The other terms use $M(w)I(w)\lesssim\sqrt{M(v)/M(t)}$ and $\int\xi^2\lesssim1$. By (52) all these costs, including the initial variation, are bounded by $C\sqrt{M(v)/M(t)}$. This bounds the relative response since $Y=(|Y|/Z)n$.

Take $t$ at cap. From cap to switch use the constant estimate (47), also for impulses occurring there. Forward comparison gives (51) on ordinary targets. Otherwise $M(v)\lesssim(1+H)B(t_j)$ and $M(t)\gtrsim D^2\gtrsim B(t_i)D^2/k$. This proves (51) without any lower bound on time since cap. $\square$

## 7. Separation and damping of the odd output

**Lemma 8 (response equation).** Put $\Omega_i=e_i^T\Omega$, $W_i=\int_0^{u_f}|\Omega_i|$. The odd output admits the representation (63) below by scalar sources on the switched coordinates and a residual satisfying (64). For fixed realized coefficients each coordinate source has output only on its own coordinate. The response $\Omega^{(0)}$ to the residual $r_0$ alone satisfies $\sup|\Omega^{(0)}|+\int|\Omega^{(0)}|\le k^C\sup|r_0|$ with exponent independent of $L_0$.

**Proof.** At $t_i$ form a group from the pairs with a member assigned to line $i$ by then. Include each such pair once. Use such a member as base throughout its past. No pair can contribute to two different groups since the assigned chords persist and Lemma 6 gives relative proximity to opposites. Both members leave the sampled background together. A later assignment of the other member creates no new state. Group mass in $Y$ units is comparable to $k^{-L_0}$ by the omission and injection budgets. The omitted assigned mass on unswitched lines is $\le k^{1-L_0}$ and omitted unassigned mass $\le e^{-10A_c}$. After switch outside assignments to that line cost in total at most $k^{C(L_0)}e^{-10A_c}$ even after growth. Indeed the remaining waiting duration is $\le C_{L_0}H$ and after hit the absolute pole log integral is $O(1+H)$ by (15), $Z_i=b_i-g(a_i-p_i)$ and the age bound. At switch place the bases on their signed axes without changing lengths. Continue with prescribed log length rate $l-Z_i-2V(e_i)$, writing $\tilde p_i$ for their summed squared lengths, zero before switch. The actual assigned log rate differs by $\le k^C e^{-A_c/2}$ by the field and chord tests. Twice one member's mass differs relatively from pair total by $O(k^CE_1)$. Unassigned partners cost at most the unassigned budget. This gives the estimate of `PROOF_WEIGHTS_SAMPLES.md` (51),
$$
 \sup_{t\ge t_i}|\tilde p_i-p_i|\le k^{C(L_0)}e^{-A_c/2}+k^CE_1,\qquad
 {\rm TV}\,\tilde p_i\lesssim1 . \tag{60}
$$
For variation, $\tilde p_i$ is zero before the switch. From $t_i$ onwards the derivative difference between jumps is bounded by a constant times the displayed error plus $k^Ce^{-A_c/2}$. Its integral over $O(k)$ time is negligible. Add switch and injection jumps and use (38).

By reflection the transverse pole Hessian is diagonal with entries
$d_p^*-(b_0-\delta)(a_i-p_i)+O(1/B)$, $p\ne i$, since the higher axial contribution is $(2J_4(1)-J_4'(1))(a_i-p_i)$ and (54) gives the two-sided background bound. The positive maximum has bounded integral by (38) and $g(p_i-a_i)=Z_i-b_i$. Initial transverse discrepancies have summed squared norm $\le k^{C+1-L_0}E_1^2$ by Lemma 6, hence discarding them costs $\le k^{C-L_0/2}E_1$ in output by bounded propagation and coupling norm $O(\sqrt k)$. Here $C$ is independent of $L_0$.

The radial rate equals the log length rate, so the fixed-coordinate quotient $\langle e_i,X\rangle/|Y|$ in (48) has derivative $-2\Omega_i$ at either sign since $T_Ye_i=2|Y|e_i$. Its output is twice the quotient times squared length, and the proportions stay fixed. With the sum over group bases at switch set
$$
 c_i^{\rm sw}=\frac{\sum |Y|\langle e_i,x_{\rm pair}\rangle}{\sum |Y|^2},\qquad
 f_i^{\rm sw}(t)=2\tilde p_i(t)\left(c_i^{\rm sw}-2\int_{t_i}^t\Omega_i\right)
 \quad(t\ge t_i),\qquad J_i=|c_i^{\rm sw}|+W_i . \tag{61}
$$
Sources vanish earlier and for missing switches. Their supremum plus variation including switch is $\le CJ_i$ by (60) and the definition of $W_i$.

For the background use `PROOF_WEIGHTS_SAMPLES.md` (54), the operator on unscaled labels
$$
 {\bf1}_{\{\text{retained at }t\}}\, T_{Y(t)}P_Y(t,v)T_{Y(v)},\qquad v\le t. \tag{62}
$$
Terminal retention implies retention throughout. In sample units the two degree-one factors and degree-zero propagator give exactly $1/m$. The cells used in Lemma 3 with both endpoints and cut sides specified work for this operator. Indeed (47) and the polynomial radii bound the kernel and endpoint speeds within pieces by $k^C$. On common survivors the integrated pole discrepancy and supremum relative trajectory errors are $\le k^C e^{-.3D}$ by `PROOF_LISTS_LOG2.md` (50) as applied in Lemma 3. Integrating the jointly Lipschitz Hessian of `PROOF.md` (4) over the common label sets gives the same bound up to powers of $k$ for the integrated Hessian discrepancy. The radial blocks in `PROOF_LISTS_LOG2.md` (41) cost at most a constant times mass times rotation angle for the change of frame. Apply (50) here to the propagator. Endpoint fragments cost polynomial times length and terminal indicators agree. Use deterministic representatives satisfying the retained bounds. Two $1/4$ sphere nets add $O(d)$ in log count. Hoeffding's inequality at $e^{-D/5}/10$ has exponent $\gtrsim e^{.6D}/k^C$, beating this and the cell count for large $P$. The operator norm is at most twice the bilinear net supremum. Interpolation gives error $\le e^{-D/5}$ simultaneously, hence output error $\le e^{-D/5}U_0$ against the realized input.

Take the orthogonal sum of vector $L^2$ on the Gaussian labels, $e_i^\perp$ for each line and the Euclidean coefficient space. Use homogeneous blocks $\mathcal A$ equal to the retained Hessians, exact switched transverse Hessians and zero, and coupling $\mathcal V$ with blocks $T_Y,\sqrt{\tilde p_i}(I-e_i e_i^T),2I/\sqrt{a_*}$. Inactive blocks are zero, freezing deleted states. The forced transverse equations combine this way because the lengths have constant proportions and the forced solution per initial length is common. A grouped pair enters (61) with its physical difference, which includes the entire earlier response. Thus with zero initial state
$$
 \mathsf X'=\mathcal A \mathsf X-\mathcal V\Omega,\qquad
 \mu^2\Omega=\mathcal V^*\mathsf X+\sum f_i^{\rm sw}e_i+r_0 . \tag{63}
$$
Solve the first equation for the actual input and define $r_0$ by the second, including both limits at changes of representation. We obtain
$$
 \sup |r_0|\le k^{C(L_0)}E+
 [k^{C+1-L_0}+k^{C-L_0/2}
 +k^{C(L_0)}(e^{-cA_c}+e^{-D/5}+E_1)]U_0 .
 \tag{64}
$$
Indeed initial coefficient offset and integrated direct coefficient error cost $k^CE$. Each omitted pair costs its mass times $Ck^CE_1$ by Lemma 6. This and the discarded transverse cost above use no radius conversion. For switched bases compare against the actual difference. By (49) and the chord and log length comparisons the integrated relative error before conversion is bounded by $k^C[E+(e^{-cA_c}+E_1)E_1]$. The Hessian error is $k^C e^{-cA_c}$ by `PROOF.md` (4) and multiplies the actual difference, and the change in $T_Y$ multiplies the input. The Taylor remainder in the output is quadratic in the difference. Radial propagation cancels in quotient units. Transverse conversions between pole radii cost at most $k^{C(L_0)}$ by the waiting duration and learned log integral used for outside arrivals. Summing with mass $O(k)$, using $E_1^2=E_1 E+E_1 U_0$ and adding the sampling error proves (64). No conversion factor multiplies the two negative powers from omissions and discarded data.

Freeze all coefficients and sources. Substitution gives a bounded linear integral equation with unique absolutely continuous state by iteration. A coordinate reflection $R_e$ acts on label states by $\mathsf X(q)\mapsto R_e\mathsf X(R_e q)$ and on finite blocks by $R_e$. All cuts are invariant, $\mathcal A$ commutes with these actions and $\mathcal V$ intertwines them. Uniqueness under reflections fixing $e_i$ forces a source on $i$ to have output only on $i$. The upper bound for $\mathcal A$ has positive part of bounded integral by (38), (16) and the transverse estimate above. For residual input alone drop the nonpositive feedback $-\mathcal V\mathcal V^*/\mu^2$ in the state energy and use $\|\mathcal V\|\lesssim\sqrt k$ and duration $O(k)$. This gives the residual bound independently of $L_0$. $\square$

**Lemma 9 (gain at one line).** With the sources and coefficients of Lemma 8 fixed, the output $\Omega^{(i)}$ due to $f_i^{\rm sw}e_i$ alone satisfies
$$
 \int_0^{u_f}|\Omega_i^{(i)}|\le C(1+H)J_i/k .
 \tag{65}
$$
The constant is independent of fixed sufficiently large $L_0$ eventually.

**Proof.** We use the energy calculation of `PROOF_WEIGHTS_SAMPLES.md` (57) to (64). Work from $t_i$ including the initial atom. Put $v=\mathcal V e_i$, $a=\|v\|^2$. Since $(I+uu^T)^2=I+3uu^T$,
$$
 a=4/a_*+B+kn_o+3b_i+\sum_{j\ne i}\tilde p_j
   =\sum_j a_j+O(1)\asymp k .
 \tag{66}
$$
Indeed the difference is $4/a_*+3b_i-l/2-p_i+\sum_{j\ne i}(\tilde p_j-p_j)$ with last sum $o(1)$ by (60) and the unswitched bound. Let $Q$ be diagonal with entries $(-d_p^*)_+$ on retained background coordinates $p$, the same with $(b_0-\delta)(a_j-p_j)_+$ added on switched transverse pole $j$, and zero on unused blocks and the coefficient. Then
$$
 \mathcal A=-Q+\mathcal A_1,\qquad
 \int\|\mathcal A_1\|\lesssim1,\qquad
 \int\|Q^{1/2}v\|^2\lesssim k(1+H).
 \tag{67}
$$
The remainder costs $C(D_++F+1/B+\max_j(p_j-a_j)_+)$ by (16), the two-sided estimate from (54) and the transverse pole formula, integrable by (15), (38). The principal components in the square integral cost $Ck\int|d_i^*|$. The background term $Y_i u$ costs $C\int b_i\lesssim k$ by bounded rates and duration. The additional sum is bounded by $C\sum_j\int_{t_j}^{u_f}\tilde p_j|a_j-p_j|$ over observed switches. For each waiting portion use $\int p_j\lesssim1$ from backward decay and (60), including a missing hit. Afterwards use (15). This gives $O(k(1+H))$ regardless of switch spacing.

We next show
$$
 {\rm TV}\,a\lesssim k,\qquad dv=d\mathfrak m+w\,dt,\qquad
 \|d\mathfrak m\|_{\rm TV}\lesssim\sqrt k,\qquad
 \int\|Q^{-1/2}w\|^2\lesssim k(1+H) .
 \tag{68}
$$
The inverse is used only on the range. Variation of $a$ uses the first expression in (66), (38), (60) and bounded positive variation of $n_o$ by (12) and $\int(l_++F)\lesssim1$, with only downward cuts. Switch jumps of $v$ cost $O(k^{1-L_0/2})$. Deletion jumps cost at most twice the sum of square roots of deleted masses, negligible by the separate score cost and Cauchy-Schwarz over the grid.

The log derivative of $\sqrt{\tilde p_j}$ after switch is $l-Z_j-2V(e_j)$. Its negative part costs $O(\sqrt k)$ in combined variation by (38) and the $V$ bound. For $j\ne i$ put in $w$ on coordinate $i$ of that pole the term
$$
 \sqrt{\tilde p_j}\min\{(l-Z_j)_+,g(a_j-p_j)_+\}.
 \tag{69}
$$
Since $l-Z_j=l-b_j+g(a_j-p_j)$ the rest costs $O(\sqrt k)$ by $\int(l_++F)\lesssim1$. The inverse square cost of (69) is at most $C\tilde p_j(a_j-p_j)_+$ since $b_0>\delta$. This was integrated in (67).

On retained labels $Y_i u$ has derivative in label norm $\lesssim\sqrt{b_i}$ by (11) and bounded angular speed. From $t_i$ the waiting cost is $O_{L_0}(H)=o(\sqrt k)$ and the learned cost $O(\sqrt k)$ by age and duration. For $|Y|e_i$ differentiate the norm and use $|Y|\gtrsim\sqrt B$ and $\|Y_j^2\|_{L^2}\lesssim b_j$ by (16) and Gaussian fourth moments. Its derivative norm is bounded by
$$
 C\sqrt k F+C B^{-1/2}
 \left(\sum_j b_j|d_j^*|+kn_o|l-c_o|\right).
 \tag{70}
$$
Between cuts the teacher sum equals $-B'/2+2\sum b_j(d_j^*)_++O(BF)$ by (12). Dividing by $\sqrt B$ makes the first integral the continuous drop of $\sqrt B$, bounded above by its initial value since all jumps are down. The rest costs $C\sqrt k\int(D_++F)$. For the complement replace $1/\sqrt B$ by the larger $C/\sqrt{kn_o}$ using (15) and repeat with $l_+$. This proves (68).

Write $f=f_i^{\rm sw}$, $\mathsf X$ for the single-source state and $y=\mathsf X+vf/a$. By diagonality $\mu^2\Omega_i^{(i)}=\langle v,y\rangle$. Its state equation is
$$
 dy=(\mathcal A-vv^*/\mu^2)y\,dt+d(vf/a)-\mathcal A vf\,dt/a .
 \tag{71}
$$
By (66), (68) we have $\operatorname{TV}(1/a)\le(\inf a)^{-2}\operatorname{TV}a\lesssim1/k$. The forcing in (71) is a measure of variation $O(J_i/\sqrt k)$ plus $Q^{1/2}g_1\,dt$, where $g_1=(Q^{-1/2}w+Q^{1/2}v)f/a$ and $\int\|g_1\|^2\lesssim J_i^2(1+H)/k$. This follows by the product rule, charging jumps of the product by suprema times variations, and using (67) for $\mathcal A_1$. Pair with $2y$, drop the negative feedback and absorb half the $Q$ dissipation by Young's inequality. Each squared norm jump costs at most twice the supremum norm times the jump size, including the initial shift. An integrating factor for $2\|\mathcal A_1\|$ thus bounds the supremum square plus integrated dissipation by $C\sup\|y\|J_i/\sqrt k+C J_i^2(1+H)/k$. Absorb the first term and subtract the shift using (67) to obtain
$$
 \sup\|\mathsf X\|^2+\int\|Q^{1/2}\mathsf X\|^2\lesssim J_i^2(1+H)/k .
 \tag{72}
$$
Differentiate $\langle v,\mathsf X\rangle+f$. The state is continuous. The damping is $-a\Omega_i^{(i)}\,dt$ and the remaining variation is at most
$$
 C(J_i+\sqrt k\sup\|\mathsf X\|)+
 (\|Q^{-1/2}w\|_{L^2}+\|Q^{1/2}v\|_{L^2})\|Q^{1/2}\mathsf X\|_{L^2}
 \lesssim(1+H)J_i .
 \tag{73}
$$
Integrate the absolute value inequality starting at zero before the source atom. Since $a\gtrsim k$, this proves (65). $\square$

## 8. Summation and entry

**Lemma 10.** For sufficiently accurate direct errors the provisional odd stop cannot occur up to the end of Lemma 3. Both original losses reach $o(1)$ within $O(\log d+k^{100})$ original time.

**Proof.** Freeze all functions on the response prefix. For observed switches put
$$
 D_0=E+\sup|r_0|+k^{-N'}U_0,\qquad Z_i^{\rm sw}=\sqrt{B(t_i)}J_i. \tag{74}
$$
In (61) the approximation of $x_{\rm pair}(t_i)$ from Lemma 6 is
$$
 -\int_0^{t_i}P_Y(t_i,v)T_{Y(v)}\Omega(v)\,dv . \tag{75}
$$
A source at $t_i$ has zero output earlier by uniqueness, and its endpoint value has zero Lebesgue integral. Thus only strictly earlier sources enter, besides the residual and approximation error, even at simultaneous switches. The realized sources may depend on the solution. We use linearity only after fixing them. The residual contributes $\le k^C\sup|r_0|$ in relative units by (47) and Lemma 8. Integrate (51) against (65) for the other inputs, using coordinate separation, then take the convex average of the fixed-coordinate quotients in (61). This loses no inverse group mass. Also $W_i\le k^C\sup|r_0|+C(1+H)J_i/k$. Absorb the last term into $J_i$ and multiply by $\sqrt{B(t_i)}$ to get
$$
 Z_i^{\rm sw}\le k^C D_0+\frac{C(1+H)}k r_i^{\rm imp}
 \sum_{t_j<t_i} Z_j^{\rm sw}. \tag{76}
$$
Order by switch time, breaking ties arbitrarily. The running sum increases by at most $k^C D_0$ plus the previous sum times $C(1+H)r_i^{\rm imp}/k$. The product of the resulting factors is at most $\exp(C(1+H)\sum r_i^{\rm imp}/k)=k^{O(1)}$ by (51). The floor on $B$ gives $J_i\le k^C D_0$. Summing all single-source norms and the residual bound gives $U_0\le k^{C_3}D_0$ also for an empty switch set. The exponent is independent of $L_0,N'$ by Lemmas 6 to 9.

Choose $N',N_r>C_3+5$, reserving spare powers for summing and weighting the errors of Lemma 6. Take $L_0$ large enough that the first two coefficients in brackets in (64) sum to at most $\tfrac12 k^{-N_r}$. For this fixed choice the rest fit the same bound since $A_c/H\to\infty$ and $E_1\le d^{-J}+Ck d^{-H_{\rm stop}}$. Therefore
$$
 U_0\le k^{C_3}\big[(1+k^{C(L_0)})E+(k^{-N_r}+k^{-N'})U_0\big],\qquad
 U_0+\sup|\Omega|+\max_{\rm pairs}\sup |x_{\rm pair}|/|Y|\le k^{C(L_0)} E . \tag{77}
$$
For the second inequality absorb the $U_0$ term, use Lemma 6 and then (4) with total mass $O(k)$ and the integrated offset equation. In particular sampling the response operator costs a multiple of the input, allowing $E$ arbitrarily small compared with the even comparison tolerance.

From $u_f$ compare the run with its image under negation and interchange of partners and negation of the coefficient offset. This is an isometry preserving (5) and the direct error bounds. Starting distance and relative errors are $\le k^{C(L_0)}E$ by (77) and the offset equation, or by reset precision if $u_f=0$. On the remaining $O(D)$ learning segment the global absolute reference potential and upper negative row Hessian are $O(1)$ by (11), (15), the teacher estimate in Lemma 6 and (17) after dropping the favourable projected term. The actual correction by (8) costs $O(e^{-2A_c}+\sqrt k e^{-A_c}+d^{-H_{\rm stop}})$. During continuation the reference integral is $O(1+H)$ by (37) and the correction integrates to at most
$$
 C k^{100}(\xi+\sqrt{k\xi}+d^{-H_{\rm stop}})=o(1),\qquad
 \xi=C(\sqrt k e^{-A_c}+e^{-D/5}). \tag{78}
$$
Stop distance and maximum relative error at $d^{-L_{\rm sym}}$ for $L_{\rm sym}>\max(T,H_{\rm stop})+10$. In (7) the nonlinear coefficient then integrates to $o(1)$. Young's inequality with coefficient reciprocal to one plus duration costs at most one in integrated square coefficient. Integration first of distance then of each relative inequality costs $d^{O_P(1)}$ on initial errors and direct precision, including $\exp(O(D))$. By (4) the odd vector is at most $C(1+\sqrt k)$ times symmetry distance since it changes sign under the isometry. Choose $J$ and then $H_{\rm err}$ large enough to improve both stops and exclude contact strictly. The truncation at $t_e$ can be made anew for every proposed contact, including during continuation. Hence Lemma 3 applies through entry. For absolute values the direct precision alone suffices. At the final comparison time both original losses are $o(1)$ by (5). $\square$

## 9. Accuracy and training observations

**Lemma 11 (last unit).** In original units take
$$
 T>\max\{101,1+3(1+A)/2\},\qquad
 2H_{\rm err}>T+5,\qquad H_{\rm err}>2+3(1+A)/4 \tag{79}
$$
in addition to the entry precisions. Then part 2 of Theorem 1 holds.

**Proof.** The gradient inequality from the theorem of `PROOF_THRESHOLD_WEIGHTS.md`, used in `PROOF_WEIGHTS_SAMPLES.md` Lemma 12 before (72), holds for arbitrary finite width and $1\le k\le d$ with $\kappa=\max(1,c_+,1/c_-)$. The threshold theorem used there has exactly the models (2) with the linear coefficient trained in the ReLU case. Weakening the absolute exponent $1/4$ to $3/4$ gives $\|\nabla L\|\ge c' k^{-3/4}L^{3/4}$ for $L\le c$ in both models. Entry below $c/2$ occurs within $O(\log d+k^{100})$ by Lemma 10. On $a=d^{-A}/2\le L\le c$, (6), (79) give
$$
 |\mathfrak e|\le C d^{1/2-H_{\rm err}}\le\tfrac12 c'd^{-3/4}a^{3/4},\qquad
 \dot L\le-\|\nabla L\|^2/2\le-c_1 d^{-3(1+A)/2}. \tag{80}
$$
Pair directly with the gradient. If necessary the lower level is reached in $O(d^{3(1+A)/2})$ time. Integrating from the left endpoint of any proposed upward excursion excludes it. More than one unit remains by (79). $\square$

**Lemma 12 (observations and steps).** For sufficiently large fixed $C_{\rm emp}$ part 3 holds.

**Proof.** Apply `PROOF_WEIGHTS_SAMPLES.md` Lemma 13 to (2). Its proof is finite dimensional for any sample and width. Both velocity sets are locally bounded and upper semicontinuous with compact convex nonempty values, by the incident cell gradients for the smaller inclusion and the closed slope intervals and affinity in slopes for the larger. The row derivative tends to zero at a zero row. Local solutions follow by limits of Euler polygons. On the zero set of an absolutely continuous preactivation its derivative vanishes almost everywhere, so every admitted gradient gives the same chain-rule pairing. Thus $\dot L_n=-\|\dot\Theta\|^2$ and the path length through time $t$ is at most $\sqrt{tL_n(0)}$, permitting continuation at every finite endpoint.

The proof of `PROOF_WEIGHTS_SAMPLES.md` Lemma 14 uses only $k\le d$, (6) and the last unit. In detail take $K_s>H_{\rm err}+10$, $n_0=\lceil d^{2K_s+16}\rceil$. By `PROOF_WEIGHTS_SAMPLES.md` (73), (74) on one observation event the empirical means of
$$
 F_1(a^TX)(w^TX)s(v^TX),\quad F_1(t)\in\{|t|,t_+,t\},\quad
 s\in\{\operatorname{sign},{\bf1}_{(0,\infty)},1\} \tag{81}
$$
differ from expectations by at most $d^{-K_s}$ simultaneously for all unit $a,v,w$, all $n\ge n_0$ and all allowed slopes at zeros. This estimate concerns only standard Gaussian inputs. Its truncation at $|X|\le d$ controls the tails on all dyadic prefixes by the maximal second moment bound. Nets of mesh $d^{-2K_s-12}$ include the band of width $d$ times mesh about each kink, so arbitrary choices there are covered. The initial concentration exponent of order $d^4$ dominates the log net size $O_{K_s}(d\log d)$ and the polynomial factor from summing over sample sizes.

Combine linear terms first. The absolute coefficient sum in unit features is at most $S_{\rm real}+2c_+k+|b-b_{\rm in}|$, independently of $b_*$. The row derivative along unit $w$ is $|z|[(u^Tw)F_1(u^TX)+(w^TX)s(u^TX)]$ for the corresponding activation and slope. The radial feature uses equal slope and multiplier directions $u$ in (81) and the coefficient uses $s=1$. Hence on $S_{\rm real}+|b-b_{\rm in}|\le d^4$ the gradient errors are $\le d^{-H_{\rm err}-2}$ in relative row or absolute coefficient units. The zero row derivative vanishes.

On this region use the speed and Lipschitz exponent $p$ of `PROOF_WEIGHTS_SAMPLES.md` (76). For two configurations at distance $J_d$ the row gradient difference is at most $d^p(|z_j-\tilde z_j|+|\tilde z_j|J_d)$ and the coefficient difference at most $d^p J_d$. Indeed the residual difference is bounded by $C(1+d^2)J_d|X|$. In the row derivative difference the extra cost on sign disagreement is bounded by the smaller length times $C|X|$. The disagreement angle divided by $\pi$ gives its probability independently of $|X|$, and smaller length times chord is at most row distance. Integrate using $\mathbb E|X|^2=d$ and sum squares using the mass bound. These estimates give polynomial bounds $d^p$ also for full speeds, relative row speeds and absolute coefficient speeds, including empirical speeds by the gradient comparison.

Choose
$$
 C_{\rm emp}>\max(2K_s+16,2p+H_{\rm err}+4). \tag{82}
$$
Interpolate each step linearly through the first grid point at or beyond $d^T$. Before exit the displacement in array norm and relative to each starting nonzero row is $\le d^{p-C_{\rm emp}}$. Zero rows stay zero and other lengths stay within a factor two. Evaluating the population gradient at an interpolated point adds $O(d^{2p-C_{\rm emp}})$ in the required units. Thus flows and interpolations obey (3) up to exit, excluded by (6). Since $0\le d^T-d^{-C_{\rm emp}}\lfloor d^{C_{\rm emp}+T}\rfloor<d^{-C_{\rm emp}}$, Lemma 11 covers the step index and the flow endpoint. All observation tests are simultaneous. This proves Lemma 12 and Theorem 1. $\square$

## 10. Order of constants

The probability event is the intersection of the simultaneous initialization tests of Lemmas 2, 3 and 8 and, for part 3, the independent observation event of Lemma 12. There is no union over force paths. The table uses $C,c$ for the fixed bounds in the respective estimates.

| Order | Constants | Choice |
|---|---|---|
| 1 | $B_0,c_-,c_+,R$ | Fix the data bounds and ratio. |
| 2 | Moment bounds, $h_0,h$ | Use `PROOF_LISTS_LOG2.md` Lemma 3, (10) to (22). Fix the box and excursion floors first, then $h_0$ for product damping and (20) here, then $h$ for absorption in (22) there. Fix (15) and the backward estimate. |
| 3 | $\gamma_0,\gamma,L_{\rm clk},c_0$ | Use the $.12$ and $.04$ margins in (20) and fit the entry cap inside the larger cap after propagation. Take the clock constant large by (15), (26) with $\epsilon_1<.1$, then $c_0$ small by `PROOF_LISTS_LOG2.md` (29). |
| 4 | $K,\eta,L_{\rm cut}$ | Dominate (16), (17), take $CK\eta L_{\rm clk}<1/2$ and $\eta L_{\rm clk}$ small for the cubic estimate. Take the cutoff exponent large for (23) and Lemma 6 using the polynomial factor floors and fixed cap gap. A factor two at reset and fixed reserve in (45) suffice here. |
| 5 | $\eta_o,C_b$ | Choose the initial cuts and settling time under the preliminary margins of `PROOF_LISTS_LOG2.md` Lemma 6, (35) to (38). |
| 6 | $\mu_1,\epsilon_1,\delta_1,\varepsilon',\kappa_R$ | Take $R\mu_1<.01$, fit the bin of (35) and make its leading coefficient less than one. Require $\delta_1<\varepsilon'$ and $1.5(1+\epsilon_1)/(1-\varepsilon')<1.51$. Reserve a smaller saving than both leading margins of `PROOF_LISTS_LOG2.md` Lemma 17. |
| 7 | $\rho_1,\varepsilon,\varepsilon_s,R_{\rm test}$ | Take the first three small for (26), (35) and the $361/375$ margin. Take the last large for the counts and reciprocal error. |
| 8 | $\alpha,b_{\rm cut},\omega,c(b_{\rm cut}),\delta_0$ | Take $\alpha$ small for per-entry costs and $10\alpha<\kappa_R/5$. Take $b_{\rm cut}$ small for (27), then small score fractions for cubic bounds and bins, then $\delta_0<c(b_{\rm cut})/4$ with $2\delta_0<\kappa_R/2$. |
| 9 | $K_+,K_{\rm end}$ | Choose the autonomous envelope large by (37), then $K_{\rm end}$ large for (44). |
| 10 | $C_0,C_1,L_{\rm rel},C_3,N',N_r,L_0$ | Fix propagation exponents and $L_{\rm rel}>C_1+10$ in (49). Fix the summation exponent in (77), take $N',N_r>C_3+5$, then $L_0$ large for (64). The factors $C_{L_0}H/\sqrt D$ and $C_{L_0}H/\sqrt k$ vanish for each fixed choice. |
| 11 | $P$ | Take any sufficiently large fixed width exponent for `PROOF_LISTS_LOG2.md` Lemma 6, including (36) there, the maximum test, shift, Gaussian unions and start precision, and for (62) here. For Corollary 1 also impose `PROOF_WEIGHTS_SAMPLES.md` Theorem 1(II). The complementary ratios $O_P(1/D)$ and $O_P(k/D^3)$ vanish for fixed $P$. |
| 12 | $A,T,H_{\rm stop},L_{\rm sym},J$ | Only now specify accuracy and take $T$ as in (79). Take $H_{\rm stop}>30P+2$ large enough for (49), (64), then $L_{\rm sym}>\max(T,H_{\rm stop})+10$. Choose $J>P$ large enough to cover the stops and the $d^{O_P(1)}$ losses in Lemma 10. |
| 13 | $H_{\rm err},K_s,p,C_{\rm emp}$ | Impose reset and direct precision and (79), then $K_s>H_{\rm err}+10$, the speed exponent and (82). Take $d$ large after all fixed choices. |
