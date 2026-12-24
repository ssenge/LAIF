# Finite samples for orthogonal teachers with bounded positive weights

The even part of the output determines a comparison by a diffuse population and masses on the teacher lines. We first transfer this comparison to individually perturbed rows. For opposite pairs we must also control the linear, odd part of the output. We prove a variation estimate for the weighted moments, estimate the effect of a transverse impulse on an arriving row, and separate the damped response into contributions from individual lines. Summing these contributions gives polynomial stability up to entry into a fixed loss neighbourhood. Uniform sampling and interpolation then give the finite training times.

## 1. Models and result

Fix $B_0\ge1$, $0<c_-\le c_+<\infty$ and $1\le R<\infty$. Use natural logarithms and put
$$
 m=\lceil d^P\rceil,\quad D=\log m,\quad H=\log k,\quad D^{2.99}\le k\le d,
 \qquad d^{-B_0}\le S_0\le B_0d .
 \tag{1}
$$
Fix orthonormal $e_1,\ldots,e_k$ in $\mathbb R^d$, positive weights $\omega_i\in[c_-,c_+]$ and, for ReLU, any $b_*\in\mathbb R^d$. Put $a_*=\min_i\omega_i$, $a_i=\omega_i/a_*\le R$. These data are deterministic. For independent standard Gaussian vectors $q^1,\ldots,q^m$ put $y_j^0=\sqrt{S_0/(md)}\,q^j$. With $v_+=\max(v,0)$ and $v_-=(-v)_+$, the student, target and initialization are
$$
\begin{array}{c|c|c}
 f(X)&f_*(X)&\text{initial rows}\\ \hline
 \sum_{j=1}^m|z_j|\,|z_j^TX|&\sum_i\omega_i|e_i^TX|&z_j=y_j^0\\
 b^TX+\sum_{j=1}^{2m}|z_j|(z_j^TX)_+&
 b_*^TX+\sum_i\omega_i(e_i^TX)_+& z_j=-z_{m+j}=y_j^0/\sqrt2\quad(j\le m)
\end{array}
\qquad b(0)=b_{\rm in}:=b_*+\tfrac12\sum_i\omega_i e_i .
\tag{2}
$$
The coefficient occurs only for ReLU. All parameters $\Theta$ are trained freely with the Euclidean metric, using the Frobenius norm on arrays. Write $L=\mathbb E(f-f_*)^2/2$ for standard Gaussian $X$. For an independent sequence of independent copies $X_1,X_2,\ldots$, let $L_n$ use the first $n$ observations with equal weights.

Let $\mathcal D_n$ be the set of gradients of the empirical formula allowing a separate slope at each zero for each observation and row, in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. The differential at a whole zero row is zero. An empirical flow is an absolutely continuous solution of $\dot\Theta\in-\mathcal D_n$ almost everywhere. Include also the inclusion using the closed convex hull of limiting gradients at differentiability points. A full batch step of size $\eta_{\rm step}$ subtracts $\eta_{\rm step}g_n$ for any $g_n\in\mathcal D_n$.

Call $H>(\log D)^{40}$ the large range and its complement the intermediate range. The list condition of PROOF_WEIGHTS.md (1) to (3) is as follows.

* In the large range at least $\exp(H^{.62})$ indices satisfy $a_i-1\le C_{\rm band}/D$, with fixed $C_{\rm band}>0$ (in particular $C_{\rm band}=1$ is allowed), or
$$
 \mathcal N^{-1}(D^{-2})-\mathcal N^{-1}(4\lceil D^{50}\rceil)\le H^{-.58},
 \quad \mathcal N(x)=\sum_i F_s(3/(2R_0(a_i^2x/D^2)))^m .
 \tag{3}
$$
Here $F_s$ is the distribution function of half the square of a standard normal and $R_0$ is the scalar primitive with tangent extension of PROOF_WEIGHTS.md (2), Lemma 3.
* In the intermediate range set $h=D^{1/200}$. At least $2\lceil D^3/h^8\rceil$ indices satisfy $a_i-1\le h^2/D$. In the large range use $h=H$.

**Theorem 1.** For every sufficiently large fixed $P$ the following two assertions hold as $d\to\infty$.

**(I)** Under the list condition, both models in (2) have conclusions (a) to (c) below.

**(II)** For every list satisfying the fixed bounds, both models have the same conclusions, using PROOF_LISTS.md Theorem 1 and the estimates of its Lemmas 2 to 17 on elapsed histories.

**(a)** With probability $1-o(1)$ population gradient flow for absolute values enters $L\le2^{-584}k^{-110}$ within $O(\log d+k^{100})$ and converges in parameters to an exact fit. For ReLU the level is one quarter as large and the time bound four times as large, with the same convergence.

**(b)** For every fixed $q_{\rm acc}>0$ there exist fixed $T,H_{\rm err},C_{\rm emp}>0$. On one initialization event of probability $1-o(1)$ every absolutely continuous trajectory of either model from (2) on $[0,d^T]$ satisfying almost everywhere
$$
 \dot\Theta=-\nabla L+\mathfrak e,\qquad
 |\mathfrak e_j|\le d^{-H_{\rm err}}|z_j|,\qquad
 |\mathfrak e_b|\le d^{-H_{\rm err}}\quad\text{when present}
 \tag{4}
$$
has $L\le d^{-q_{\rm acc}}$ throughout $[d^T-1,d^T]$. The errors may depend on the entire sample and may separate the partners.

**(c)** Jointly over initialization and observations, with probability $1-o(1)$ simultaneously in both models and for every integer $n\ge\lceil d^{C_{\rm emp}}\rceil$, all empirical flows from (2) have this population accuracy at $d^T$ and all full batch runs of constant step $d^{-C_{\rm emp}}$ at index $\lfloor d^{C_{\rm emp}+T}\rfloor$. Both inclusions admit global solutions. A prescribed slope rule in continuous time is covered whenever a solution exists.

Failure bounds are uniform over the indicated deterministic data. Events may depend on the data. The lower bound on $P$ depends only on the fixed bounds, including any band constant used. The exponents in (b) may also depend on $P,q_{\rm acc}$. The empirical assertions concern finite time and the indicated initialization.

## 2. Units, energy and comparison at the start

Where two references are given as alternatives, the estimates of PROOF_WEIGHTS.md apply in (I) and those of PROOF_LISTS.md in (II). All uses of PROOF_LISTS.md are confined to (II). Constants in $\lesssim,\asymp,O(\cdot)$ may depend on fixed bounds and earlier fixed choices. A power denoted by $C$ may increase between occurrences. All bounds during a stopped argument apply on every prefix up to the indicated tests.

**Lemma 2 (normalization and parity).** In normalized units use $z=z^{\rm orig}/\sqrt{a_*}$, $\mu=\sqrt{2/\pi}$ and $\psi_u(X)=|u^TX|/\mu$. For a row put $r=|z|^2$, $u=\widehat z=z/|z|$ when nonzero. Define the even residual and the normalized coefficient and odd vector by
$$
 G=\sum r\psi_u-\sum_i a_i\psi_{e_i},\quad
 \beta_b=(b^{\rm orig}-b_{\rm in})/a_*,\quad
 \mu^2\Omega=\sum |z|z+2\beta_b,\qquad T_z=|z|(I+uu^T).
 \tag{5}
$$
Use $T_0=0$ and omit the odd variables for absolute values. In Gaussian $L^2$ norm the original losses and normalized times are
$$
 \begin{array}{c|cc}
 &L&t\\ \hline
 \text{absolute}&\mu^2 a_*^2\|G\|^2/2&\mu^2a_*t_{\rm orig}\\
 \text{ReLU}&\mu^2a_*^2(\|G\|^2+\mu^2|\Omega|^2)/8&\mu^2a_*t_{\rm orig}/4 .
 \end{array}
 \tag{6}
$$
Primes below denote normalized time derivatives unless original time is specified. The even velocity is the negative row gradient of $\|G\|^2/2$. In the second clock the extra row velocity is $-T_z\Omega$ and $\beta_b'=-2\Omega/a_*$ up to direct errors. The Euclidean coordinate is $\sqrt{a_*}\beta_b$.

**Proof.** Splitting the positive part into half the sum of absolute value and identity gives residual $a_*(\mu G+\mu^2\Omega^TX)/2$. The terms are orthogonal. Differentiating half the squared normalized product norm uses $D(|z|z)=T_z$. The two changes of variable in gradient dynamics cost $1/a_*$ and $1/a_*^2$ respectively before changing time. Thus the coupling to the Euclidean coefficient is $2I/\sqrt{a_*}$ and its contribution to damping is $4/a_*$. Direct errors in (4) cost factors $4/(\mu^2a_*)$ in relative row units and $4/(\mu^2a_*^2)$ in $\beta_b$ units. The absolute case has relative factor $1/(\mu^2a_*)$.

On exact opposite pairs with zero offset, $\Omega=0$. Each first row in original units has gradient $1/(4\sqrt2)$ times the absolute gradient at $\sqrt2$ times that row, by the two half factors in the even loss derivative and homogeneity of the row derivative. Its partner has opposite gradient. Uniqueness by PROOF_THRESHOLD_WEIGHTS.md, Theorem, preserves this solution. Hence (a) follows from PROOF_WEIGHTS.md Theorem 1 in (I) and PROOF_LISTS.md Theorem 1 in (II). $\square$

**Lemma 3 (bounds and initial precision).** Suppose $2H_{\rm err}>T+5$. With probability $1-o(1)$ on every prefix in (4) the original total row mass $S_{\rm real}$ satisfies
$$
 S_{\rm real}+|b-b_{\rm in}|\lesssim k+\sqrt L=O(d),\qquad
 L'\le-\|\nabla L\|^2/2+d^{-2H_{\rm err}}(S_{\rm real}+1)/2
 \tag{7}
$$
in original time. Omit the offset in the absolute case. In the normalized clock reset time to zero at $t_b=k^{1/4}$ in the large range or $C_b\log d$ in the intermediate range as in PROOF_WEIGHTS.md Lemma 7. For trajectories reaching reset and any fixed $J$ chosen after $P$, by increasing $H_{\rm err}$ the distance and maximum relative row error at reset from the exact finite flow are at most $d^{-J}$.

**Proof.** The residual mean is $\mu(S_{\rm real}-\sum\omega_i)$ times one or one half. The odd coefficient $b-b_{\rm in}+\sum |z|z/2$ has norm at most $\sqrt{2L}$. This proves the first inequality. Pair (4) with the gradient for the second. Initially $S_{\rm real}=O(d)$ by Gaussian concentration and $L=O(d^2)$ by the triangle inequality. Before $L(0)+1$ the increase is at most $O(d^{T+1-2H_{\rm err}})=o(1)$, excluding contact. Bounded relative speeds follow from the row derivative bound $2|z||X|$ and Cauchy-Schwarz. Positive rows remain positive at finite times.

We give the distance calculation also for later use. Let $J_d$ be the distance between two finite runs in the normalized Euclidean variables and $\Delta_j$ their row difference in norm divided by the base length. Suppose both direct errors are bounded by $\epsilon$ in the units of (4) after rescaling. Write $\Phi$ for the base potential $\langle G,\psi_u\rangle+u^T\Omega$, omitting the last term when appropriate. Let $a\ge0$ bound the upper Hessian of $-|z|^2\Phi(\widehat z)$ on the joining segments. Then
$$
\begin{aligned}
 (J_d^2)'/2&\le aJ_d^2+C(\sqrt d J_d^3+J_d^4)+C(1+\sqrt d)\epsilon J_d,\\
 \Delta_j'&\le(a+2|\Phi(\widehat z^{\rm base}_j)|+C\epsilon)\Delta_j+
 C(1+\Delta_j)((1+\sqrt d)J_d+\epsilon).
\end{aligned}\tag{8}
$$
Indeed the product output has components $\sum r\psi_u$ and $(\sum |z|z+2\beta_b)/\mu$. The difference minus its differential at the moving array has norm at most $C(d^{1/4}J_d^{3/2}+J_d^2)$ by PROOF.md (16), the Lipschitz derivative of $|z|z$ and linearity in the coefficient. Pair the negative difference with that differential on the displacement and complete the square. For an individual row the output difference costs $C(1+\sqrt d)J_d$ per unit length. Differentiating the denominator adds the base log speed as in PROOF_POLY.md (7). This proves (8) including two forced runs. On a polynomial interval of duration $t_0$ with integral of $a+\max_j|\Phi|$ bounded by $O(\log d)$, stop both errors at sufficiently small inverse powers of $d$. Take the distance exponent greater than the duration exponent plus ten. Young's inequality with coefficient $(1+t_0)^{-1}$ and integration first of the square and then of the individual inequalities cost only $d^{O(1)}$ on initial errors and $\epsilon$, improving the stops for sufficiently accurate inputs.

For two even fields with mass plus targets bounded by $K_m$, discrepancy $\xi$ in value and spherical gradient gives row Hessian discrepancy
$$
 C(\xi+\sqrt{K_m\xi}).
 \tag{9}
$$
Indeed use transported gradient differences over length $\min(1,\sqrt{\xi/K_m})$ and PROOF.md (4) for the Lipschitz Hessian, then the radial and tangential blocks of PROOF_POLY.md (8). Zero discrepancy follows by equality. The odd part costs $C|\Omega|$.

Apply PROOF_WEIGHTS.md Lemma 7 to the exact finite trajectory, using Lemma 2 for pairs. Equations PROOF_WEIGHTS.md (29),(31),(32) give the required integral on the deterministic tests including omissions. All have small direction squares there. The exact finite field differs by $d^C e^{-.4\eta_oD}$ at most, with $\eta_o$ the initial score fraction in that lemma, by the sampled output estimate, omission bound and (32). By (9) its added integral is $o(1)$ for large $P$. Moving on relative segments costs at most $Cd\max\Delta_j$ by PROOF.md (4), negligible at a sufficiently small stop. The base odd potential vanishes. Thus (8) gives the claimed precision, including the pair discrepancy and coefficient offset up to fixed factors. In the comparison with the continuum we retain PROOF_WEIGHTS.md (26) to (29) with the extra $O(d^{-J})$ actual error absorbed using the strict estimates from PROOF_WEIGHTS.md (32). $\square$

## 3. The even comparison on perturbed histories

Complete the frame to an orthonormal basis. Use PROOF_WEIGHTS.md (8) to (14) with the following notation. Write $q$ for a single Gaussian label and use subscripts on it for coordinates in the completed frame. For a single row the same convention applies to $z,u$ and its lifts. Indices on an array of rows label whole rows. Set $J_4(v)=\sqrt{1-v^2}+v\arcsin v-1-v^2/2$, $G_4(v)=J_4'(v)/v$ by continuity, $\beta=J_4(1)$, $b_0=\pi/2-1$, $\delta=2\beta$, $g=1+\delta$, $\theta=\delta/g$. The continuum consists of labels $q$ of standard Gaussian law, restricted without renormalization. Its transported rows are unscaled, starting before settling at $\sqrt{S_0/(a_*d)}q$. The mass measure $\nu$ on directions weights the retained law by squared length. It is invariant under separate coordinate reflections and permutations off the span. Write
$$
\begin{gathered}
 b_i=\int w_i^2\,d\nu(w)\ (i\le k),\quad c_o=\int w_j^2\,d\nu(w)\ (j>k),
 \quad kn_o=(d-k)c_o,\quad B=\sum_i b_i,\quad L_q=\sum_i b_i q_i^2,\\
 X_i=b_i+p_i,\quad d_i=X_i-a_i,\quad S=\sum_i X_i+kn_o,\quad
 l=2(\sum_i a_i-S),\quad Z_i=b_i+gp_i-ga_i,\quad \alpha_i=(a_i-p_i)b_i .
\end{gathered}\tag{10}
$$
Sums over lines run to $k$. Complement quantities are zero and corresponding tests omitted for $k=d$. Here $p_i$ is the total actual mass assigned to line $i$, initially zero. The reference field uses this mass on the line and the retained continuum. Its potential is
$$
 \mathcal H(u)=-l/2+\tfrac12\sum_i d_i u_i^2+c_o|u_o|^2/2
 -\sum_i(a_i-p_i)J_4(u_i)+V(u),\qquad V(u)=\int J_4(u^Tw)\,d\nu(w).
 \tag{11}
$$
Here $u_o$ denotes projection off the span. The continuum follows the negative gradient of $|z|^2\mathcal H(\widehat z)$ with field held fixed in differentiation. A sampled retained row is represented by its transported label divided by $\sqrt m$, or the two signed copies divided by $\sqrt{2m}$. A removed sample joins the tail. Assign an individual tail row once at chord distance at most $e^{-A}$ from a signed teacher, using its current radius. A cap is the wider direction test $u_i^2\ge.9$ unless specified otherwise. A hit $\sigma_i$ is the first $p_i\ge.1$. A line waits until hit. Missing times are infinite. Put
$$
 U(t)=\{i:\sigma_i>t\},\quad h_t=|U(t)|,\quad
 \lambda(t)=\int_0^t B^{-1},\quad x(t)=D^2\lambda(t),\quad
 C_i(t)=\int_0^t\alpha_i\,d\lambda .
 \tag{12}
$$
The origin is reset. A column consists of one teacher coordinate over the draws. Its scores are $q_i^2/2$ and their maximum is $M_i$. A winner attains this maximum. An entry with score above $.95D$ is a leader.

**Lemma 4 (transfer).** Use Lemma 3 at reset with $d^{-J}$ small enough to preserve the strict start estimates, in particular $d^{-J}\le e^{-D}$ in normalized array and relative units. During learning and the subsequent $k^{100}$ normalized time units allow a measurable force in addition to the actual even velocity, of norm at most $e^{-30A}|z|$ on each row, with the current exponent $A$ below. On one initialization event of probability $1-o(1)$ the following comparisons hold up to any elapsed endpoint with this allowance.

1. In (I) use PROOF_WEIGHTS.md (36) to (39) and PROOF_WEIGHTS.md Lemmas 10 to 22, including their support, timing, budget and distance bounds. Set $A=A_o$ equal to $\alpha_o D$ in the large range and $D/h^{34}$ otherwise, with $\alpha_o$ as in PROOF_WEIGHTS.md Lemma 12. The first interval ends at $t_L$, the first time $h_t\le N$, with $N=\lceil D^3H^{1.1}\rceil$ or $\lceil D^3/h^8\rceil$ respectively. In the large range $t_f=t_L+T_+$, $T_+=D H^{.54}$. In the intermediate range let $\tau_i$ be the first cap on line $i$. Use $t_f=\max(t_L,\max_i\tau_i)+(D+D/h^{30})/(4\beta)$ as in PROOF_WEIGHTS.md Lemma 19.
2. In (II) use PROOF_LISTS.md Lemmas 2 to 16 with their tests. The first interval ends at $s$, the first time $h_t\le N_s$, with $N_s=\lceil D^{50}\rceil$ or $\lceil D^{2.96}\rceil$ respectively. Use the old exponent $A_o$ as above with the constants of PROOF_LISTS.md Lemma 4. From $s$ use the small positive constants $\zeta,\eta,\alpha,c_0$ and scales of PROOF_LISTS.md (21) to (24),
$$
 S_1=\lfloor\min(H^{3/2},\zeta D)\rfloor,\quad s_c=\eta S_1,\quad
 A=A_c=\alpha s_c,\quad H_*=c_0 S_1 H^2 .
 \tag{13}
$$
New caps require $u_i^2\ge1-\gamma$, $Rb_0\gamma<.02$, $0<\gamma<.01$. Keep old entries. Learning ends at the last hit $t_f$.
3. In both cases learning takes $O(k^2)$ time or less. Throughout learning the unassigned tail mass $M_u$ and cumulative mass at assignment are at most $e^{-10A}$ each. The actual even potential and spherical gradient differ from (11) by at most $e^{-2A}$. The comparison error on each retained sample row relative to its comparison length is at most $e^{-A}$, and assigned chords are at most $e^{-A/2}$. For the moment equations let $f_i,f_o$ denote the averages of the excess log coordinate rates over $l-d_i,l-c_o$, weighted by the corresponding squared coordinates on the retained background as in PROOF_WEIGHTS.md (12). Write $f_i^p$ for the excess pole half log rate over $l-Z_i$. Between jumps we have
$$
 b_i'=2b_i(l-d_i+f_i),\quad c_o'=2c_o(l-c_o+f_o),\quad
 p_i'=2p_i(l-Z_i+f_i^p).
 \tag{14}
$$
These errors and the individual retained remainders in PROOF_WEIGHTS.md (12) are bounded by the envelope $F$ of PROOF_WEIGHTS.md (38) or PROOF_LISTS.md Lemmas 4 and 5, with $\sup F=o(1)$ and $\int F\le1$. PROOF_WEIGHTS.md (16),(21) to (23) hold with the cut convention of PROOF_LISTS.md Lemma 2 in (II), and $\sup |l|=o(1)$. At $t_f$ cease cuts and assignments and keep the last $A$. At elapsed time $k^{100}$ thereafter $\|G\|=O(k^{-99})$.

**Proof.** We verify the transfer of the estimates on stopped prefixes. At no stage do we prescribe an order of events from an unperturbed solution.

**Labels and multiplicity.** Use PROOF_WEIGHTS.md Lemmas 6 and 7 on the original $m$ draws. In (I) use PROOF_WEIGHTS.md Lemmas 8 and 9 including the indicated list tests. In (II) use the order and cuts of PROOF_LISTS.md Lemma 4, which use only the general band and subset bounds of PROOF_WEIGHTS.md Lemma 8 before the first crossing. In particular, at reset retain the score and norm restrictions of PROOF_WEIGHTS.md Lemma 7, with the additional intermediate score and subset cuts there. For (I) impose the ordered set cuts of PROOF_WEIGHTS.md Lemma 8(c) at minimum size $N/3$, and for (II) those of PROOF_LISTS.md Lemma 4 at $N_s/3$. These last cuts remove no samples on the event in question. The initial tail fraction is at most $e^{-.7\eta_o D}$ in the large range and $e^{-.9D/h^{30}}$ in the intermediate range by PROOF_WEIGHTS.md Lemmas 6 and 7. Multiplication by $Ck$ bounds its mass by the reset norm estimate, strictly within the first budget. Put $n_z=m$ for absolute values and $n_z=2m$ for pairs. A pair gives exactly the same sampled even function before comparison errors. Its two physical rows have reset mass $(1+o(1))|z^*|^2/(2m)$ apiece where $z^*$ is the deterministic unscaled reset test. Follow each separately, reversing the Gaussian label for the negative sign. All squares, scalar square tests, order statistics and bin counts are on draws. For a lower deadline one may use one copy per draw, losing $\log 2$ in log mass. For upper sums count both. The positive integrated errors of PROOF_WEIGHTS.md (35),(54) to (56) use common square sums and initial modulus bounds for both signs. The scalar solution of PROOF_WEIGHTS.md (2) is odd in the label by uniqueness, so reversing the label reverses the signed comparison. Rank a common majorant on draws, reducing each discarded fraction by a fixed factor if necessary. The near maximum counts in PROOF_WEIGHTS.md Lemma 6 leave the required choices. When a draw fails, remove its leader and winner columns where required and up to two actual destinations. All exceptional counts change by bounded factors. The first cap and the hit are taken over the actual copies and their aggregate mass respectively.

**Moments and distance.** Retained labels are transported without forcing. Only the pole half log rates in (14) receive the direct force, averaged with actual masses. Its cost is at most $e^{-30A}$. For a continuous upper test between events use the modulus of the error without that term plus its bound, also on empty poles where the unforced error is $-2V(e_i)$. A deletion of continuum mass $m_c$ decreases moments with $\sum|\Delta b_i|+|\Delta(kn_o)|=m_c$, increases $l$ by $2m_c$ and decreases $Z_i$. Thus PROOF_WEIGHTS.md (17) to (20) pay $O(m_c)$ and the log equations pay cumulative relative losses. Positive pole injections have exactly the jumps of PROOF_WEIGHTS.md Lemma 4. These facts give PROOF_WEIGHTS.md Lemmas 4 and 5 or PROOF_LISTS.md Lemmas 2 and 3 under their provisional tests. In particular $b_i(t)\lesssim b_i(v)$ for $v\le t$, $p_i$ has half log speed above $.05$ while positive and waiting, and $\int_0^{\sigma_i}p_i\le1$ on available times.

For (II) at $s$ first use the entering comparisons and the new chord threshold, then restrict to scores below $s_c$. At times $s+j k^{-6}$ starting with $j=0$ use PROOF_LISTS.md (22) with moments rounded down at $k^{-6}$. The pre-cut estimate $z_i^2\asymp b_i q_i^2$ of PROOF_LISTS.md (25) follows by subtracting half moment log rates, with the cumulative relative losses. Gaussian integration costs $O(e^{-.8s_c})$ relatively for the score cut. Separately, by PROOF_LISTS.md (12),(24) the clock test gives $B\ge4H_*$. For each rounded vector the Gaussian negative exponential moment bounds the failing probability by $e^{-c_R H_*}$. Fourth moments bound the relative cost by $Ce^{-c_RH_*/2}$, integrating on the original label law for that vector. The $1+k^8$ grid costs together in mass and relative log losses are at most $k^{-1000}e^{-20A_c}$. This proves the pre-cut comparison inductively. Bounded moment speeds, rounding and the norm cut preserve $L_q\ge.79B$ on survivors. PROOF_WEIGHTS.md (40) and PROOF_LISTS.md (24),(25) now give averaged errors $O(1/B)$ and individual errors $O(s_c/B)$ on the new part. The pole perturbation fits the averaged bound. For the rate of relaxation keep the sum of errors weighted by $b_i,p_i,kn_o$ as in the proof of PROOF_LISTS.md Lemma 5. Divided by $k$, the added term is at most $C e^{-30A_c}$ since $\sum p_i=O(k)$. Hence the old bounds $O(D^{-3})$ and $O(D^{-.024})$ for $|l|$ persist in their respective ranges. Also $kn_o/B=o(1)$ by the geometric mean estimate following PROOF_LISTS.md (25). The new envelope integrates to $O(100K\eta)+o(1)$ with $K$ from PROOF_LISTS.md (23), within the shared allowance.

For the distance tests impose the provisional bounds of PROOF_WEIGHTS.md (39) and the tests following it in (I), or PROOF_LISTS.md Lemmas 4 and 5 in (II), including both mass budgets. Write $J_0$ for the array distance on retained and assigned rows, the latter compared to their signed axes with actual radii. Use PROOF_WEIGHTS.md (69) to (71) or PROOF_LISTS.md (26) to (27). The required sampling event is uniform over deterministic pole paths of polynomial variation by (14) and the injection bound. For clarity, fix a list of cuts and mesh time, switch, endpoints and pole values at $\Delta_F=e^{-.3D}$. Write $M_0=d$ in the large range and $k$ otherwise. Total variation times spacing plus integrated rounding bounds the integrated path discrepancy by $M_0^C\Delta_F$. Align times from $s$ on the new piece, recording the side of every endpoint cut. Unmatched fragments cost polynomial speed times length. By PROOF_WEIGHTS.md (69a) or PROOF_LISTS.md (26a) common deletions decrease squared distance, so integration and the individual comparison give relative and output discrepancies at most $M_0^C\Delta_F$. The log count is at most
$$
 M_0^C e^{.3D}+\log(k!)+k\exp(O(h^{27})){\bf1}_{\rm intermediate}
       +O(k^9\log k){\bf1}_{\rm (II)} .
 \tag{15}
$$
The two old list bounds are those of PROOF_WEIGHTS.md Lemma 8. Form the family using deterministic continuum bounds, cut lists and pole variation alone, before testing the draws. Choose a deterministic representative in every occupied cell of this family. At tolerance $e^{-D/5}/4$ the negative log failure for output sampling is at least $e^{.6D}/M_0^C$ by PROOF_WEIGHTS.md Lemma 21, since excluded labels contribute zero. This proves precision $e^{-D/5}$ after interpolation, including the autonomous piece. No force paths have to be meshed.

The field discrepancy is $O(\sqrt k J_0+M_u+e^{-D/5})$. The assigned angular and radial terms are PROOF_WEIGHTS.md (70). The pairing of assigned angular and retained full output differentials gives PROOF_WEIGHTS.md (70a) on the expanded array by summing their squared errors. The force adds at most
$$
 Ce^{-30A}(\sqrt k J_0+J_0^2)\le Ck^{-100}J_0^2+Ck^{101}e^{-60A}
 \tag{16}
$$
to the half square derivative, by projection on assigned directions and Cauchy-Schwarz. Assignments add at most $e^{-2A}$ times incoming mass to $J_0^2$. Deletions decrease it. Integration as in PROOF_WEIGHTS.md (71) gives $J_0\le M_0^C e^{-6A}$ on the old piece and throughout (I). On the new piece of (II) it gives $J_0\le k^C e^{-6A_c}$ since $100S_1<A_o$ and $P$ absorbs the old polynomial losses. The angular and individual inequalities with the improved field error give the strict chord and relative tests. This argument uses the two budgets provisionally.

**Actual lifts.** For each row, including a later deletion, take $\lambda_i=b_i$ on teachers and $c_o$ off span if $d\le2k$. Otherwise use the block factor $n_o(t)/n_o(0)$ there. Define
$$
 Z(0)=|z^*|,\quad y_i(0)=Z(0)u_i(0)/\sqrt{\lambda_i(0)},\quad
 n_i=\sqrt{\lambda_i}y_i,\quad Z=|n|,\quad u=n/Z .
 \tag{17}
$$
The initial projection is the actual one on the whole complement too. In PROOF_WEIGHTS.md (41) one may change complement factors by fixed initial scalings, since $Z$ is unchanged. For $d>2k$ at mass entry in PROOF_WEIGHTS.md Lemma 7, $n_o\asymp1$ and the geometric mean of the $b_i$ is comparable to $k/d$. That mean stays bounded above and ends comparable to one at reset. Divide numerator and denominator of PROOF_WEIGHTS.md (24) by the final geometric factor and use the bounded integrated averaged errors there. This gives $n_o(0)\gtrsim(1+t_b)^{-1}$. For $d\le2k$ use PROOF_WEIGHTS.md (26). By PROOF_WEIGHTS.md (21) to (24) the factors and their inverses cost only powers of $k$. The block initialization error is $O(\sqrt k e^{-.4\eta_o D})$ up to the extra precision of Lemma 3.

Write $V_i=\partial_i V$ and take $Z'/Z=l+\sum_{\rm all}u_i^2[-d_i+(a_i-p_i)G_4(u_i)-V_i/u_i]$, using $d_i=c_o$ and omitting teacher terms off span. Quotients at zero use reflection as in PROOF_WEIGHTS.md (12). Undoing projection gives
$$
\begin{aligned}
 y_i'&=[(a_i-p_i)G_4(u_i)-V_i/u_i-f_i]y_i+\zeta_i,\qquad
 |\zeta|\le k^C(e^{-2A}+e^{-30A})|y|,\\
 (\log(\sqrt r/Z))'&=\sum_i(a_i-p_i)(2J_4(u_i)-u_iJ_4'(u_i))-2V+u^T\nabla V
                   +O(e^{-2A}+e^{-30A}).
\end{aligned}\tag{18}
$$
Use $f_o$ off span. Indeed the additional tangent velocity and half log mass error are each at most $e^{-30A}$. Multiply the tangent discrepancy by $Z/\sqrt{\lambda_i}$ componentwise. At cuts keep $n,Z$ continuous and multiply $y_i$ by $\sqrt{\lambda_i^-/\lambda_i^+}$. Use a cutoff $k^{L_{\rm cut}}$ on $|y|$ with fixed sufficiently large $L_{\rm cut}$. In (I) the proof of PROOF_WEIGHTS.md (44a) applies with powers of $k$ by (17), the block bound and the duration. Before cutoff the added force on any piece integrates to at most $k^{C+L_{\rm cut}+2}e^{-30A}$, and the total tangent error to at most $Ck^{C+L_{\rm cut}+2}e^{-2A}$. Thus the integrated additive error, even with the required fixed polynomial multipliers, fits PROOF_WEIGHTS.md (43) or PROOF_LISTS.md (29). Beyond cutoff divide by $|y|$ as in PROOF_WEIGHTS.md (44a) or PROOF_LISTS.md (29a). The diagonal lower bound is $-C(F+\max_i(Z_i)_+)$ with bounded integral. Thus the same normalized tests hold. On lower excursions below $2|q_i|$ the adverse teacher cost is bounded by the maximum excursion square in direction times $C\int\max(Z_i)_+$. Tiny moduli use the additive floor in PROOF_WEIGHTS.md (44b). Cap contraction PROOF_WEIGHTS.md (45) or PROOF_LISTS.md (21a) adds only $Ce^{-30A}$ to the transverse inequality. Old waiting caps retain their age advantage until entering the narrower cap in bounded additional time. The mass identities PROOF_WEIGHTS.md (46) to (48) and PROOF_LISTS.md (31) gain at most $O(e^{-30A})$ per unit time.

**First interval and completion in (I).** Use PROOF_WEIGHTS.md Lemmas 10 to 16 on these tests. The signed transverse error in PROOF_WEIGHTS.md (54) uses $L_r$ from (53a) there, with divisor $1+|q_i|$. The leader reciprocal in PROOF_WEIGHTS.md (53) uses a rescaled lift of modulus $\gtrsim\sqrt D$, so the added derivative costs at most $6D^2$ times the added speed divided by the cubed modulus. The clock and moment estimates concern the reference with actual injections. Thus the timing bounds hold for each sign with the same integrated error tests. Use the arriving copy for one inequality and either winner copy for the other. The factor two in counts adds $O(1)$ to PROOF_WEIGHTS.md (58), which applies at observed times through hit with $p_i\ge1/h$. Use the enclosures on both sides of hits. The shell estimates PROOF_WEIGHTS.md (59) to (61a) therefore apply. Continue to $t_L$ even when the last first cap occurred earlier.

In (I) use PROOF_WEIGHTS.md Lemmas 17 and 18 for the crossing, then PROOF_WEIGHTS.md Lemmas 19 and 20 for completion and budgets. The large extension uses support scale $W_e=N/(1+T_+)$ with $DT_+/W_e=O(H^{-.02})$. Intermediate time remaining after $t_L$ is at most $D/h^{5.5}+(D+D/h^{30})/(4\beta)$. The bin and path tests count draws, with each mass charged at its own assignment or current endpoint. The strict exponential savings in PROOF_WEIGHTS.md Lemmas 12 and 20 absorb the copy factors. This proves the continuous estimates for (I).

**Completion in (II).** Through $s$ use PROOF_LISTS.md Lemma 4, including its (16) to (20). In the intermediate range, outside the exceptional columns of PROOF_LISTS.md Lemma 4, use (20) there at any observed time through hit, including when $D^{-2}\le p_i<1/h$. The extra factor two in the count adds at most $\log 2$ to the exponent, so $p_i\ge D^{-2}$ still forces the lower delay $L_i-O(h^9)$ with $L_i=D/(4\beta a_i)$. For the early large refinement use the paragraph after the proof of PROOF_LISTS.md Lemma 4, which needs only the first scale of PROOF_WEIGHTS.md (54),(56),(60),(61). In the intermediate range while a cap is missing use PROOF_WEIGHTS.md (57), and once all caps have appeared use the remaining delay of PROOF_WEIGHTS.md Lemma 12. Neither argument uses a lower count near the minimum.

Use the constants of PROOF_LISTS.md Lemmas 7, 8 and 16. Let $\delta_0$ be the count slack, $\delta_1$ the fractional gap of the upper comparison bin below $D$, $\epsilon_1$ the reciprocal slack, $\rho_1$ the small fixed direction square for passage, and $\mu_1$ the fractional gap defining a high score. Take the old score cut $s_{\rm old}=\eta_oD$ in the large range or $D/h^{30}$ otherwise. For the new part take the provisional clock and time limits $\lambda\le100/S_1$, $t\le k^2$ of PROOF_LISTS.md Lemma 5.

* PROOF_LISTS.md Lemma 7 is simultaneous over moment vectors and paths with the stated speed and jump bounds. In particular the exceptional draws are those failing the raw sum test just before PROOF_LISTS.md (31a) at level $\lfloor D/5\rfloor$. The exceptional count $\le k^{20}$ and the comparison bins apply to our paths by (14). On a comparison row for bin $j$ the modulus stays $\gtrsim\sqrt j$ to cap by (18). In the derivative of $3/y_i^2$ the extra term is bounded by $6|\zeta_i|/|y_i|^3$. The transverse scores $\le10H$ give relative lift change $O(H/S_1)+o(1)$ up to additive errors. Thus integration to the fixed square $\rho_1$, travel in $O_R(1/\rho_1)$ and cap mass $\gtrsim k^{-C}/(2m)$ give PROOF_LISTS.md (33) with its fixed slack. Explicitly, on a line waiting through $t\ge v$, for integers $s_c\le j\le(1-\delta_1)D$,
$$
 C_i(v)>(1+\epsilon_1)3/(2j)
 \quad\Longrightarrow\quad
 4\beta a_i(t-v)\le j+C_R(H+1/\rho_1+A_c+A_o{\bf1}_{j+1\ge s_{\rm old}}).
 \tag{18a}
$$
Indeed at least $m\exp(-j-O(H))$ comparison draws are available. Multiply their cap mass lower bound by the exponential of $4\beta a_i$ times the available growth duration up to $O(1+H)$ in the exponent by (18) and contraction. Allow the time to reach the chord threshold. A violation would give assigned mass above $.1$. Growth includes the period before assignment. The old assignment allowance is used only for bins touching or above the old cut. Taking $j=S_1$ at $\lambda=4/S_1$ leaves $O(S_1)$ time, costing $o(1/S_1)$ in clock by $B\ge4H_*$. This excludes the clock and time stops. With $b_{\rm low}>0$ the small constant of PROOF_LISTS.md (34), truncate the current prefix at the first $B\le b_{\rm low}D^2$ from $s$ and denote this endpoint by $t_*$, using the prefix end if earlier. The $.8D$ and $\sqrt{b_{\rm low}}D$ bins give PROOF_LISTS.md (34),(35), with the additive allowances in PROOF_LISTS.md (35).
* Use the revelation in PROOF_LISTS.md Lemma 9, only the locations and values above $.95D$. It determines the column maxima on the good revelation event. In the large range take $I$ to be the first $\lceil D^{51}\rceil$ in decreasing inverse clock order of PROOF_LISTS.md (14). Recent hits and waiters lie there by the old all-row timing and band estimates. The bound $M_i=D+O(\log D)$ there uses the deterministic lightest columns as in PROOF_LISTS.md Lemma 9. In the intermediate range $I$ is all columns and $M_i=D+O(h)$ by PROOF_WEIGHTS.md Lemma 6. The unrevealed entries are independent truncated normals conditionally on the revelation alone. In particular we do not condition on the switch, the errors or any successful path test. For fine rows with score at least $D-D^{.56}$ in $I$, use the simultaneous column count before using row log cost $J_r=CD^{.56}$ in PROOF_LISTS.md (39). Otherwise $J_r=CD$.
* For $a$ selected draws and $z$ columns in one domain, omit the revealed entries and centre the other tests at their conditional means. The signed sum bound in the proof of PROOF_LISTS.md (39) is $C(\sqrt{za T_r}+T_r)$ with $T_r=aJ_r+zK_r$, $K_r=C(\log D+\log |I|)$ inside and $C(\log D+H)$ outside. Integrating the layers of absolute coefficients of bounded height $A'$ and mass at most $m'B$ with bounded $m'$ gives, after division by $aB$,
$$
 C\left(\sqrt{A'm'J_r/B}+A'J_r/B+
 m'\sqrt{K_r/a}+m'K_r/a+D/B+D^{-28}\right).
 \tag{19}
$$
Indeed $\int z\le m'B$, $\int\sqrt z\le\sqrt{A'm'B}$, separating signs. The last terms cover a revealed or omitted entry and the scalar mesh. Both column costs require the absolute sum. Apply this bound to actual histories as follows. In PROOF_LISTS.md Lemma 10 the extra factor in PROOF_LISTS.md (41a) from pole errors is $\exp(O(k^2 e^{-30A}))$ per piece. The same damping $2gp_i$ and backward ratios therefore give PROOF_LISTS.md (40) to (42). More explicitly, set $\mathcal R(t)=\exp(2\theta\int_0^t l)$ and $K_t(v)=\mathcal R(t)/(2\theta\int_v^t\mathcal R)$. For $\ell=1,2$ the coefficient $K_t(\min(\sigma_i,v_*))^\ell$ is the baseline $K_t(0)^\ell$ plus the integral of $\mathbf{1}_{i\in U(v)}$ against $d(K_t(v)^\ell)$ up to $v_*$. The total over lines is $O(B(t))$ for $v_*\le t-D^{1.3}$ by PROOF_LISTS.md (42). Off $I$ the layers clipped at $s-D^{10}$ use the old prefix estimates, with signed remainder of height $O(D^{-11})$ and relative absolute sum $O(1/D)$ by PROOF_LISTS.md Lemma 11. Use (19) on that remainder. Halving the running minimum $B_{\min}(t)=\inf_{s\le v\le t}B(v)$ and using forward comparison gives PROOF_LISTS.md (44), including integrated raw error $O_{b_{\rm low}}(D^{.51})$ off $O(D^{1.998}\log D)$ draws. Worst averages may be integrated before selecting the draws.
* Through $B_{\min}\ge D^{2.72}$ use PROOF_LISTS.md Lemmas 12 and 13. In PROOF_LISTS.md (48a) the continuum mesh requires only $\sum |b_i'|+\sum b_i|p_i'|\lesssim B$, bounded scalar speeds and negligible jumps, all supplied by (14). The exponent $D^{2.72-.12-2}=D^{.60}$ suffices for the polynomial mesh in $D$ for each deterministic history. In PROOF_LISTS.md (49),(50) the added transverse errors have bounded propagation exponent $O(D\lambda)$ and the reciprocal errors have the leader bound above, with jumps costing $O(D)|\Delta\log b_i|$. These are negligible. Keep the multiplier in PROOF_LISTS.md (50a) on the short large interval. The preliminary errors $O(D^{.16}),O(D^{-.07})$ thus give the same enclosures. For the final fine estimate use the positive approximation of PROOF_LISTS.md (51) for $b_i,b_i^2$ on $I$, with age cutoff $D^{1.3}$. Its old layers use the old outer sets, the new large layers through $B_{\min}\ge D^{3.2}$ use the preliminary cap enclosures, and later layers cost $O(D^{3.2-1.3})$ in mass. The recent-hit and artificial contributions on each dyadic block of scale $n'$ cost $O(D^2 D^{1.3}/n')$ in integrated relative error for the initial strip and the same for recent arrivals, by counting each departure over at most $D^{1.3}$ units. The earlier intermediate delay sets include the full $O(h^{-17})$ rounding allowance. All these estimates use actual hits and (14). Thus the signed remainder has $D^{-1}\int m'\,dx=O_{b_{\rm low}}(D^{-.024})$ by PROOF_LISTS.md (51). The fine scalar difference gains $D^{-.44}$ by the truncation in that lemma. The critical integrated column term in (19) is $D^{.001+o(1)}D^{-.024}=o(D^{-.016})$ at $a=\lceil D^{1.998}\rceil$. Rank errors afresh as in PROOF_LISTS.md (52). The larger preliminary and short interval exceptions are used only for their own estimates.
* In PROOF_LISTS.md Lemma 14 use the first activation of each copy at the indicated square or modulus, testing also at the change of threshold. To activation PROOF_LISTS.md (55) pays $O_{b_{\rm low}}(D^{.1})$ in terminal inverse and $O_{b_{\rm low}}(D^{.9})$ in series error. The refinement uses the lower log derivative from (18) to integrate the designated square to $O_{b_{\rm low}}(\log D)$ from $s$. The added errors in PROOF_LISTS.md (56) remain negligible also for the extended scalar family. Use the time conversions only in the windows of PROOF_LISTS.md Lemma 14. In the intermediate window before $s$ the current $B$ is $O(D^{3.005})$, and from $s$ use $B_{\min}$. In the large range start at the first $B\le D^{3.008}$ from $s$, truncated at $t_*$. Carry an earlier shortfall to the left endpoint by monotonicity. Convert a shortfall at activation using the scale there and a remaining winner reciprocal at continuous passage using the scale at passage. Forward comparison gives the multiplier $O(B/D^2)$ at the respective time. Thus above $D^{2.72}$ the cost is $O(D^{3.008-2-.016})=O(D^{.992})$, and below it is at most $D^{.721+o(1)}$ by PROOF_LISTS.md (56). Only then round the clock and allow two grid spacings $D^{.999}$. For the reverse bins of PROOF_LISTS.md (57),(58) first obtain at least $\exp(D^{.96}-O(\log D))$ draws with the transverse score restrictions, using the conditional bin counts there. Only polynomially many of these need be discarded for the path tests by (19) and PROOF_LISTS.md (43),(44) and the fourth moment estimate in the proof of (57) there. Starting with $r/Z^2=(1+o(1))/n_z$, (18) gives cap mass at least $D^{-C(b_{\rm low})}/(2m)$ on these rows. For upper charges the sign $2J_4(v)-vJ_4'(v)\le0$ and $\int\max(p_i-a_i)_+\lesssim1$ give the same old large upper bound $D^C/m$ at $s$ for large range contributions still to be counted after the earlier caps have been treated, as in the paragraph following PROOF_LISTS.md (59). The transverse upper bound and the cap gap give $Z^2(s)\le D^{O(1)}$ there. In the intermediate range use $e^{O(H)}/m$ and account separately for the earlier caps by (59) there. Each other activation costs at most its score plus $O_{b_{\rm low}}(D^{.97})$ by PROOF_LISTS.md (60). Summing both copies per specification changes the log bound by at most $\log 2$. Use the rounded clock records of PROOF_LISTS.md (53) but exact dates relative to each grid origin. For each fixed record take all successive threshold sets including both limits, at most $2|I|+2$ per origin, intersecting for two origins. Thus even tied dates fit the log count $O_{b_{\rm low}}(D^{.001}\log D+\log|I|)$. This gives PROOF_LISTS.md (54) with its final $O(D^{1.998}\log^C D)$ exceptions, from $s$ in the intermediate range and only from $u_*+C_2D$ in the large range, where $u_*$ is the truncated crossing of $D^{3.008}$ and $C_2$ is the window constant there.
* Write $\Delta_t=D^{.9995}$. By PROOF_LISTS.md Lemma 15 through $\max(s,t_*-10\Delta_t)$ on every sample,
$$
 L_q\gtrsim_{b_{\rm low}}D^2,\qquad
 \int_0^v dt/L_q\le\lambda(v)+o_{b_{\rm low}}(1/D).
 \tag{20}
$$
In the intermediate range for $t\ge s$, $t+8\Delta_t\le t_*$, we also have PROOF_LISTS.md (63),
$$
 B(t+8\Delta_t)\le(1+o(1))\exp(2\theta\int_t^{t+8\Delta_t}l_+)L_q(t)+o(D^2).
 \tag{21}
$$
Indeed the old subtraction costs $O(D^{1.985})$, recent hits $O(D^{2.975}/\Delta_t)$ and the remaining estimate uses PROOF_LISTS.md (62a). The exponential excess costs $O_{b_{\rm low}}(\Delta_t/D^2)$ by integration in the opposite order. In the large range the positive layers in PROOF_LISTS.md Lemma 15 use only the preceding enclosures and age estimates. For the first translated interval of PROOF_LISTS.md (65) apply (64) there at the terminal layer relative to its target, with additive $O(D^{3.005})=o(D^{3.008})$. This works even if the earlier mass is much larger. For the second translated interval use the predicted terminal set with additive $o(D^2)$. In the transition strips use (67a) there without a terminal sum. The strips cost $O(D^{2.004}/D^{3.008})=o(1/D)$ by that lemma. Elsewhere the translated intervals are disjoint and their extra right extensions cost $O_{b_{\rm low}}(D^{1.002}/D^{3.008}+\Delta_t/D^2)=o(1/D)$. In using (20) on a waiting line subtract $a_i^2$ from $\alpha_i$ in both integrals. The absolute replacement cost is
$$
 O((1+H)/N_s)+O_{b_{\rm low}}((1+\log D)/D^2)=o(1/D)
 \tag{22}
$$
by PROOF_WEIGHTS.md (22),(23) and PROOF_LISTS.md Lemma 3 on the new interval of length at most $D^{52}$. Only the constant term uses the signed inequality.
* Apply PROOF_LISTS.md Lemma 16 on the entire current prefix. At fixed square $\rho_1$ or the modulus stop the extra inverse error in PROOF_LISTS.md (69) is negligible by (18). The bin $\lceil(1+4\epsilon_1)q_i^2/2\rceil$ in PROOF_LISTS.md (70) cancels the weight and leaves factor $(1-\gamma)^2(1+4\epsilon_1)<1$. For a score above $(1-\mu_1)D$ charge the whole gain on the union of other activated intervals, with remaining score at most $(\mu_1+2\delta_0)D$ and $R\mu_1<.01$. Outside this union PROOF_LISTS.md (71) adds at most $k^{10}e^{-30A}$ per time on the clipped angle. On nonexceptional draws of level $w$ in PROOF_LISTS.md (31a) use regularity only up to the first $B\le R_{\rm test}w$. From there the $\lceil\sqrt w\rceil$ bin leaves $O_{R,R_{\rm test}}(\sqrt w)=o(w)$ time by the consequence of (33) there, since $w\gtrsim H_*\gg S_1^2$ at such a crossing. On exceptional draws use (20),(22) through the shortened endpoint, pay the last strip by $O(\Delta_t)$ and the remaining duration by PROOF_LISTS.md (35). Its leading term is $O_R(\sqrt{b_{\rm low}}D)$ and the additive allowances are chosen separately. Thus PROOF_LISTS.md (72) bounds each budget by twice the sum there, still $o(e^{-10A_c})$. Classification is made anew at the endpoint and counts each injection once at its actual mass.

**Jumps and continuation.** In either part apply the continuous estimates first up to possible contact under the provisional tests. At simultaneous assignments charge all continuous incoming masses on the left with any newly hit line still waiting. Add the entire increment to $p$, its negative double in total to $l$, and the square costs above. Use the count estimates on both sides at that clock. In (II) if the switch is triggered use old omissions for immediate assignments and then perform the score and initial grid restrictions even if learning ends there. At a grid use the pre-deletion weights. Newly removed rows are diffuse, remain physically continuous and incur the charge at that time. The moment and field estimates apply again on the resulting sets. Finitely many jumps and strict improvement exclude first contact as in PROOF_WEIGHTS.md Lemmas 19 to 22 or PROOF_LISTS.md Lemmas 5, 8 and 16. All deadline implications require only available durations.

From $t_f$ split each reference pole in the current mass proportions and evolve all reference rows autonomously. PROOF_WEIGHTS.md Lemma 22 applies in (I). In (II) PROOF_LISTS.md (73),(74) apply to the unforced reference with $Q_+=s_c/B(t_f)$ and $Q_+H=O(1/H)$ by (13) and PROOF_LISTS.md (24). Both give a global absolute potential and upper negative row Hessian bound $C/(1+t-t_f)$. Stop distance and omitted mass at $e^{-A}$ each. The field error is $O(\sqrt k e^{-A}+e^{-D/5})$, of negligible integral. Omitted mass stays $\le k^C e^{-10A}$ by the log speed. In PROOF_WEIGHTS.md (72a) or PROOF_LISTS.md (75) add (16) to the differential inequality, with integrated source at most $Ck^{201}e^{-60A}$ before polynomial propagation. The nonlinear coefficient has negligible integral at the stops. Thus both improve and the final discrepancy in output is $o(k^{-100})$. The reference residual is $O(k^{-99})$ by summing PROOF_WEIGHTS.md (72) or PROOF_LISTS.md (74). This proves Lemma 4. $\square$

## 4. Variation of the weighted moments

**Lemma 5.** On every learning prefix of Lemma 4 put $d_i^*=l-d_i$ on teachers and $d_i^*=l-c_o$ on complement coordinates. Let $D_+=\max_{\rm all}(d_i^*)_+$. With total variation including atoms,
$$
 \int D_++\int\max_{i\le k}(Z_i-l)_+\lesssim1,\qquad
 \max_{i\le k}({\rm TV}\,b_i+{\rm TV}\,p_i)\lesssim1,\qquad
 \max_{\rm all}\int|d_i^*|\lesssim1+H .
 \tag{23}
$$

**Proof.** The last assertion follows before hit from PROOF_WEIGHTS.md (22),(23) and the waiting pole integral, afterwards from $d_i=b_i-(a_i-p_i)$ and PROOF_WEIGHTS.md (21),(22), and off span from PROOF_WEIGHTS.md (21),(24). In (II) use the same bounds with deletions by PROOF_LISTS.md Lemma 2.

Introduce local variables
$$
 D_i=b_i+gp_i,\quad c_i=D_i/X_i,\quad s_i^*=\delta p_i b_i/D_i,\qquad
 x_i=c_i(d_i-s_i^*)=d_i-\delta p_i(a_i-p_i)/X_i .
 \tag{24}
$$
By PROOF_WEIGHTS.md (16) both $X_i,D_i$ are bounded above and away from zero. The proof of PROOF_WEIGHTS.md (18),(18a) gives bounded variation of $s_i^*$ and, after hit, bounded integral of $b_i(|l|+|d_i|+b_i+F)$, with downward cuts charged by their masses in the product estimates. For $c_i=1+\delta p_i/X_i$ the derivative costs $Cp_i$ before hit, and $C(b_i|p_i'|+|b_i'|)$ afterwards, integrable by (14) and the product bound. Atoms cost bounded multiples of their masses. Since $D_i(d_i-s_i^*)=X_i x_i$, addition in (14) gives $X_i'=2X_i(l-x_i)+O(F)$. Differentiating (24) therefore yields
$$
 dx_i=2D_i(l-x_i)\,dt+dE_i,\qquad \|dE_i\|_{\rm TV}\lesssim1 .
 \tag{25}
$$
Indeed the remaining terms use bounded factors times $dc_i,ds_i^*$ and the integrable errors, with the jump differences included directly.

Write $S_T=\sum X_i$. Let $\bar l(0)=l(0)$ and $\bar l'=4\sum X_i(x_i-\bar l)$. Between jumps
$$
 (l-\bar l)'=-4S_T(l-\bar l)+4kn_o(c_o-l)+O(kF).
 \tag{26}
$$
The signed complement equation gives $\int n_o(c_o+l_-)\le n_o(0)/2+\int n_o(l_++F)$ since deletions are downward. By $S_T\gtrsim k$, PROOF_WEIGHTS.md Lemma 4 and the tiny total jumps, $\int|l-\bar l|\lesssim1$ and $\sup|l-\bar l|=o(1)$, the latter by the vanishing suprema in the forcing divided by $k$. Replace $l$ by $\bar l$ in (25) at bounded additional variation cost on each line.

We claim
$$
 \int k^{-1}\sum_i|x_i-\bar l|\lesssim1 .
 \tag{27}
$$
Fix the realized coefficient functions. In the homogeneous system each $x_i$ tracks the centre $\bar l$ at rate $\lambda_i^*=2D_i\in[c,C]$, and the centre tracks the $x_i$ at rates $4X_i\in[c,C]$ per line. The scalar integral equations give nonnegative evolution matrices preserving constants. Over one time unit every row has at least $c'/k$ in each line column. Indeed a unit initial value on line $j$ remains at least $e^{-C}$ there, hence the centre is at least $c''/k$ during the second half by its scalar equation. Integration gives the assertion for every line at the end. Removing these common weights contracts maximum minus minimum by a fixed factor below one. Oscillation cannot increase on shorter intervals.

For a unit initial centre impulse use elapsed time $t$ and let $M(t)$ be the running maximum of all line values. The centre is at most $e^{-ckt}+M(t)$ and $M(t)\le C\int_0^t(e^{-ckv}+M(v))\,dv$. Hence $M(1)\lesssim1/k$ and both the integral and terminal value of the centre on the first unit are $O(1/k)$. Oscillation contraction sums the subsequent mean absolute disagreement at the same cost. For a unit impulse on line $j$, subtract the isolated solution supported there of value $\exp(-\int\lambda_j^*)$ from the impulse time. It contributes $O(1/k)$ directly to (27) and forces only the centre of the remaining system by at most $Ce^{-ct}$. Variation of constants proves the same integrated bound. These arguments apply also on truncated intervals. Superpose the bounded initial data and the measures of total norm $O(k)$, including atoms. This proves (27).

It follows that $\sum{\rm TV}\,x_i\lesssim k$. The input $v=\sum X_ix_i/S_T$ to the centre has bounded variation. The $x_i$ terms cost $C/k$ times their total variation. The normalized weights have derivatives bounded by $C/k$ which sum to zero. Subtract $\bar l$ in this term and apply (27). Weight jumps cost $C\sum|\Delta X_i|/k$ per jump. For a scalar filter $dy=\lambda(v-y)dt+dE$, $\lambda\ge0$, integrating the absolute difference inequality gives $\int\lambda|v-y|\le|v(0)-y(0)|+{\rm TV}\,v+\|dE\|_{\rm TV}$. Thus $\bar l$ has bounded variation, then so does each $x_i$ by (25). By $X_i=a_i+s_i^*+x_i/c_i$ the same holds for $X_i$. Use increasing $p_i$ before hit and the post-hit variation of $b_i$ just proved to separate the two terms.

For $w_i=\bar l-d_i$ we have
$$
 w_i'=\bar l'-2X_i w_i-2\delta p_i(a_i-p_i)+O(F+|l-\bar l|).
 \tag{28}
$$
The adverse part of the pole term is bounded by $C\max_j(Z_j)_+$ since $g(p_i-a_i)=Z_i-b_i$. Convolve positive parts with a common exponential of rate one, using the maximum initial value and the sum of adverse cut masses. Integration uses PROOF_WEIGHTS.md (22), bounded variation of $\bar l$ and (26). Restoring $l$ and bounding the complement by $l_+$ proves the first integral for $D_+$. While waiting and at hit $p_i\le.1+o(1)$ and $Z_i\le.01-\delta(a_i-2p_i)$ by PROOF_WEIGHTS.md (16), so $\bar l-Z_i>0$. After hit
$$
 (\bar l-Z_i)'=\bar l'-b_i'-2gp_i(\bar l-Z_i)+O(F+|l-\bar l|).
 \tag{29}
$$
Here $2gp_i\ge.2g$ and $(b_i')_+\lesssim D_++F$. Convolve negative parts from zero at each hit. They are all bounded by the same convolution from reset with all adverse pole atoms included. Restore $l$ using (26). This bounds the integral of the simultaneous maximum and proves (23). $\square$

## 5. The interval for the odd response

For ReLU stop provisionally from reset at $|\Omega|=d^{-H_{\rm stop}}$, with the exponent chosen so that twice this bound plus the normalized direct error is strictly below $e^{-30A}$ on both pieces. Thus Lemma 4 applies through contact. In fact $\|T_z\|\le2|z|$, so the odd velocity and the direct error together meet the allowance. The following estimates are made on the learning part of any such prefix. For a prefix ending during autonomous evolution use the whole preceding learning history.

**Lemma 6 (shortening the interval).** If the prefix ends before the first crossing, take $u_f$ to be its endpoint. Otherwise in (I) take $u_f$ to be the prefix endpoint in the large range, and truncate at $t_L$ in the intermediate range. In (II) retain the prefix through $s$. Truncate the part from $s$ at the first $B\le K_{\rm end}D^2$, for a sufficiently large fixed $K_{\rm end}$, and remove up to $10\Delta_t$ from the end of that part. Call the resulting endpoint $u_f$. Then $u_f=O(k)$ and the omitted learning duration is $O(D)$. Up to $u_f$ only a leader can cap, and on every sample before the lift cutoff
$$
 |y_i|\le C(|q_i|+e^{-.9A})\quad(q_i^2/2\le.95D)
 \tag{30}
$$
with the normalized small-square bound after cutoff. The integral of the maximum nonleader direction square is bounded. Here and below a lift cutoff is the first time its norm reaches the large polynomial bound of PROOF_WEIGHTS.md (43),(44a) or PROOF_LISTS.md Lemma 6, including a jump across that bound.

**Proof.** In (I) use PROOF_WEIGHTS.md Lemmas 11, 18 and 19 and PROOF_WEIGHTS.md (37),(63a), including $D T_+/W_e=O(H^{-.02})$ in the large range. In (II) the new endpoint lies within (20) and PROOF_LISTS.md (34), so $\lambda(u_f)=O(1/D)$ and $B\le2Rk$ gives the duration bound. After crossing $K_{\rm end}D^2$ forward comparison bounds $B$ by $C K_{\rm end}D^2$. On a waiter $C_i'\ge.7/B$, so the $.8D$ bin in PROOF_LISTS.md (33) gives at most $O_{K_{\rm end}}(D)$ more time including its delay. These arguments concern only durations already available.

Continue with (II). On each waiting line through $u_f$ we have $a_i^2 x\le1.52D$. Before $s$ use PROOF_WEIGHTS.md (57) with delay as in PROOF_LISTS.md Lemma 4. From $s$ use PROOF_LISTS.md (33) with bin $\lfloor(1-\varepsilon)D\rfloor$ and slack $\epsilon_1$ chosen so $1.5(1+\epsilon_1)/(1-\varepsilon)<1.51$. By (22) the replacement of $D^2 C_i$ by $a_i^2 x$ costs $o(D)$. The remaining delay adds at most $C D/K_{\rm end}$, absorbed by choosing $K_{\rm end}$ last. If already above threshold at $s$, use the old bound there with this same remaining delay. By (20),(22), before hit and then with the absolute post-hit integral from PROOF_WEIGHTS.md (21),(22) and PROOF_LISTS.md Lemma 3,
$$
 D^2\int_0^v(\alpha_i)_+\,dt/L_q\le1.52D+o(D)\qquad(v\le u_f).
 \tag{31}
$$
The post-hit cost is $O(D^2(1+H)/N_s+1+\log D)$. During a lower excursion the loss in (18) is $o(1)$ by the floor in (20), hence $Z^2\ge(1-o(1))L_q$ up to cutoff. At a proposed large multiple in (30), the cubic comparison of PROOF_WEIGHTS.md (44b) with the additive floor loses at most $1.9(1.52)/3+o(1)<1$ of the initial inverse square. This improves the multiple on every row. Use PROOF_LISTS.md (29a) after cutoff. Finally $D\int dt/L_q=O(1)$ by (20) in (II), or by PROOF_WEIGHTS.md (39),(63a) and the extension duration in (I). This integrates the maximum on each row, including the negligible normalized bound. Even for a maximum over draws one can use a common lower bound for $L_q$. On the first interval use $c_3B$ and on the large extension of (I) a fixed multiple of $W_e$. On the new interval of (II) in the intermediate range use a fixed multiple of $B(t+8\Delta_t)$ by (21), the floor and $\int l_+\lesssim1$. In the large range use the translated $B$ of PROOF_LISTS.md (65) away from the transition strips and the floor of order $D^{2.006}$ on strips of total length $O(D^{1.002})$ by (67a) there. The translated integrals cost $O(1/D)$ by the clock bound and the strips cost $O(D^{-1.004})$. $\square$

Write $H_Y$ for the Hessian of $-|Y|^2\mathcal H(\widehat Y)$ with the reference history fixed, and $P_Y(t,v)$ for the propagator of $X'=H_Y X$ from $v$ to $t$ along a specified base path $Y$. Put $A_{\min}=\min A$ over the learning scales in use.

**Lemma 7 (relative propagation and pair difference).** For actual base rows and retained transported rows through $u_f$,
$$
 \|P_Y(t,v)\|\,|Y(v)|/|Y(t)|\le k^{C_0}\qquad(0\le v\le t\le u_f)
 \tag{32}
$$
on the portion where that base is used. From a waiting cap to hit the bound is constant. For physical partners $z,z'$ take
$$
 Y=\sqrt2 z,\qquad x_{\rm pair}=(z+z')/\sqrt2,\qquad
 U_0=\int_0^{u_f}|\Omega|,\qquad E_1=E+U_0 ,
 \tag{33}
$$
where $E\le d^{-J}$ bounds normalized direct errors, the coefficient offset and maximum relative pair discrepancy at reset. Either member can be chosen as base. Then $\sup|x_{\rm pair}|/|Y|\le k^C E_1$. For any required fixed $N'$ the response with zero initial data
$$
 X'=H_Y X-T_Y\Omega
 \tag{34}
$$
represents the pair difference up to error in relative units at most $k^C E+k^{-N'}U_0$. The same error bound holds for the row sum in $\mu^2\Omega$, using $T_Y X$ for a pair and keeping $2\beta_b$ separately. One may use the prescribed-field trajectory from the base's own reset state or, while retained, the transported sample. These precision assertions hold by taking $P,H_{\rm stop},J$ sufficiently large in that order.

**Proof.** The quadratic part has upper curvature $D_+$. The sum of the higher teacher terms in the row Hessian has norm at most $C\max_i (|a_i-p_i|u_i^2)$. Indeed use $J_4''(v)=O(v^2)$ near zero, bound the vector of first derivatives by the same maximum times $C$, and on $|u_i|>1/2$ use $\xi_i^2\le1-u_i^2$ for a unit tangent $\xi$. The radial blocks then have the stated bound. For $-V$ drop its nonpositive projected ambient Hessian and use PROOF_WEIGHTS.md (40) for the other blocks, costing $O(F)$. On retained labels the maximum square is $O(F)$ and radius ratios are polynomial by PROOF_WEIGHTS.md (40) and the norm and support cuts, or PROOF_LISTS.md (24),(25). This proves (32) there.

On actual rows continue the scalar $Z$ equation even beyond cutoff. From (18) the lower log rate of $|y|$ is at least $-C(F+\max_i(Z_i)_+)-k^C e^{-2A}$. Factor jumps increase $|y|$ and leave $Z$ fixed. The polynomial factor bounds in (17) imply $Z(t)/Z(v)\ge k^{-C}$. Before its cap or hit a leader stays above $c\sqrt D$ in lift modulus and below a power of $k$, since the transverse squared norm is polynomial by (30) and the complement estimate $O(c_o(d-k+D)+e^{-A})$ from (18), and the cap gap is fixed. The cutoff cannot precede this cap or hit. Its lower log derivative $.9u_i^2/6-CF-k^C e^{-A}$ gives $\int u_i^2\lesssim1+H$ there. After hit use $\int|a_i-p_i|\lesssim1+H$. Together with Lemma 6 these estimates integrate the higher curvature and the absolute right side of the second identity in (18) outside the waiting cap interval. Using the lower $Z$ ratio in that identity pays for dividing by the radius.

From cap to hit subtract the actual log radius rate from the homogeneous matrix. At the pole the radial and mixed blocks vanish in this relative equation up to field errors, and the transverse upper bound by PROOF_WEIGHTS.md (70) is
$$
 d_i+\max_j(d_j)_--b_0(a_i-p_i)+O(F)
 \le .02+.1\delta-.9b_0+O(F)<0 .
 \tag{35}
$$
At distance $\rho$ the change costs $C\rho+O(F)$ by the single large teacher block, PROOF.md (4) and the small transverse blocks, dropping the favourable projected term of $-V$. Contraction PROOF_WEIGHTS.md (45) or PROOF_LISTS.md (21a) integrates $\rho$ to a constant. This proves (32), including a bounded passage into a narrower cap.

The physical pair contributes $|z|z+|z'|z'=T_Yx_{\rm pair}+O(|x_{\rm pair}|^2)$. The common even velocity is odd in the row. Expand it between $z$ and $-z'$. The odd velocity in the sum is $-(T_z+T_{z'})\Omega/\sqrt2$. By (9), PROOF.md (4) and Lipschitz continuity of $T$, the difference from (34) divided by $|Y|$ is at most
$$
 C(E+\sqrt k e^{-A}\Delta+k\Delta^2+|\Omega|\Delta),
 \qquad \Delta=|x_{\rm pair}|/|Y|.
 \tag{36}
$$
In particular field replacement multiplies the difference. Variation of constants and (32) give for the running maximum $d_x$ of $\Delta$
$$
 d_x\le k^{C_1}\{E_1+(e^{-A_{\min}}+d_x+U_0)d_x\}.
 \tag{37}
$$
Stop at $k^{-L_{\rm rel}}$ with $L_{\rm rel}>C_1+10$. Since $U_0\lesssim k d^{-H_{\rm stop}}$, absorption improves this stop and proves proximity. This precedes any use of common assignments.

The actual base follows the prescribed field up to relative error $O(e^{-2A})$. The same Taylor argument from equal initial data gives relative discrepancy $k^C e^{-2A_{\min}}$. For a retained transported sample use Lemma 4 instead. If $\bar Y$ denotes either replacement, then
$$
 P_{\bar Y}(t,v)-P_Y(t,v)=
 \int_v^t P_Y(t,w)(H_{\bar Y(w)}-H_{Y(w)})P_{\bar Y}(w,v)\,dw .
 \tag{38}
$$
The Hessian difference costs $Ck$ times relative discrepancy. In radius units its integrated coefficient times (32) is negligible, so (38) gives polynomial propagation and difference $k^C e^{-A_{\min}}$ in those units. Changes of $T$ have the same relative control. All coefficient changes thus multiply $U_0$ or the actual difference. Initial data and direct forces cost $k^CE$. Summing Taylor errors costs $Ck d_x^2$ by the mass bound. Using $E_1^2=E_1 E+E_1 U_0$ proves the assertions with arbitrarily small polynomial coefficient of $U_0$. $\square$

## 6. A transverse impulse

Fix a large constant $L_0$. Let $s_i$ be the first observed time $p_i\ge k^{-L_0}$ through $u_f$, called the switch of line $i$. Use $+\infty$ for an unobserved switch. By the injection bound we can require $p_i(s_i)=k^{-L_0}+o(k^{-L_0})$ by taking $P$ large. In particular the line waits at its switch. Positive growth leaves at most $C_{L_0}H$ time before hit or the endpoint. Call switches in the first interval early and the others late.

**Lemma 8.** Take a base assigned to $i$ by $s_i$ and an impulse $-T_{Y(v)} e_j$ at $s_j\le v<s_i$, $j\ne i$. Measure the response at $s_i$ divided by $|Y(s_i)|$. For an early target it is bounded by
$$
 C\sqrt{B(s_j)/B(s_i)} .
 \tag{39}
$$
For two late switches in the large range it is bounded by $D^C$. For two late switches in the intermediate range of (II) it is bounded by
$$
 C\sqrt{(1+H)B(s_j)/B(s_i)}
 \tag{40}
$$
on bases whose own cap occurred by $s_i-8\Delta_t$. All other bases in this last case together have mass at switch at most $Ce^{-.8D}$ with probability $1-o(1)$. The constants in the impulse bounds can be taken independent of fixed sufficiently large $L_0$ eventually.

**Proof.** Freeze all times, cuts and prescribed masses. We detail the weighted calculation corresponding to PROOF_SAMPLES.md (50) to (52). Use $M=B$ for (39), $M=L_q$ along the given row for (40), including its early history. In either calculation
$$
 M(t)\lesssim M(v)\ (v\le t),\quad D\int dt/M\lesssim1,\quad
 M\lesssim(1+H)B,\qquad D(1+H)^2/\inf M=o(1).
 \tag{41}
$$
For (39) use PROOF_WEIGHTS.md (39),(59) or PROOF_LISTS.md (16),(17), so $L_q\asymp B$ and $B\gtrsim N$ or $N_s$. In the large range of (I) the last ratio is $O(H^{.9}/D^2)$. For (40) use PROOF_WEIGHTS.md (21), (20) and $H\le(\log D)^{40}$. Integrating the arbitrary subset bound of PROOF_WEIGHTS.md Lemma 8(b) over the layers of $b_i$ gives $L_q\le C((1+H)B+D)$, sufficient by the lower bound on $B$.

Before this base's own cap on $i$ write $\xi=u_i^2$, $P_i=3/y_i^2$ in (17). Then
$$
 Z^2\asymp M,\quad |n_p|\lesssim\sqrt{D b_p}\ (p\ne i,\ p\le k),\quad
 b_i\asymp1,\quad |y_i|\gtrsim\sqrt D .
 \tag{42}
$$
Indeed $i$ must be the unique leader. Use the excursion lower estimate and (30) for the transverse sum, then divide by $1-\xi$ bounded below by the cap gap. The complement costs $O(kn_o+Dc_o)$ up to negligible error by the norm cut and (18). This is $O(B)$ before the early cap exclusion time $c k/D$ by PROOF_WEIGHTS.md Lemma 11, and $O(D)$ later by PROOF_WEIGHTS.md (21). The same estimates hold up to the physical cap time for the unforced prescribed test of Lemma 7. Its log $Z$ changes negligibly by integration of the scalar equation for $Z'/Z$ just before (18) using the direction error and the Lipschitz bound for the ambient first derivatives on the sphere from the arcsine formula. Allow half the fixed gap in this comparison.

We record the regularity needed to differentiate. Let $W_s=B$ except on the large extension in (I), where $W_s=W_e$. On retained labels PROOF_WEIGHTS.md (40) or PROOF_LISTS.md (25) and the density lower bound give $\int w_p^2 w_j^2\,d\nu\lesssim1/W_s$ by Gaussian fourth moments, including complement indices. Smooth $J_4$ only in $V$ outside $[-1/2,1/2]$, with an even extension of bounded derivatives through order four. The discrepancy in spherical value, gradient and Hessian is $\le Ck e^{-c/Q_b}$, where $Q_b$ bounds retained direction squares, by the sign tail of PROOF_WEIGHTS.md (13) and bounded projected kernel derivatives of PROOF.md (4). Here $1/Q_b\gg H$ by PROOF_WEIGHTS.md Lemma 10 or PROOF_LISTS.md (24),(25). Thus the error beats every required power of $k$. For the smooth quotient $A_p=V_p/u_p$ pairing sign $p$ gives an integral of
$$
 \frac{w_p^2}{2}\int_{-1}^1 J_{4,\rm sm}''\left(\sum_{j\ne p}u_jw_j+t u_pw_p\right)\,dt .
 \tag{43}
$$
Reflection makes the first derivative in $u_j$ vanish at zero, and the second is bounded by $Cw_p^2w_j^2$ before integration over magnitudes, also for $j=p$. Hence $|A_p|+|\partial_{u_j^2}A_p|\lesssim1/W_s$, using the small argument second derivative and sign averaging for the value as in PROOF_WEIGHTS.md (13). The matrix beyond the diagonal in the ambient Hessian has entries bounded by $C|u_pu_j|/W_s$, so its norm costs $C/W_s$ without a dimension factor. This proves a two-sided row Hessian bound $C/W_s$ for the contribution of the original $V$ by the radial block formula. In the impulse calculation smooth only the test field, keeping moment paths fixed. The velocity and derivative errors in radius units are negligible by the spherical estimates. Lemma 7's comparison and (38), using the original Hessian for changes of direction, therefore change the response by a negligible coefficient times the impulse. The lift scale has the same log comparison as above.

On this test $Y_1=y_i^2\exp(C\int_0^t dt/B)$ has $Y_1'\ge c\xi Y_1$ by (18), with favourable jumps. For $w\le t$, $\xi(w)\lesssim Y_1(w)/M(t)$ by (41),(42). Thus $\int^t \xi^2\lesssim Y_1(t)/M(t)\lesssim1$. We also have $\int\xi\lesssim1+H$ by the log estimate in Lemma 7.

Use dots for derivatives in impulse amplitude on the unforced test with smoothed $V$. In (18) for this test there is no additive error and the moment rates are fixed. The impulse changes the direction by $-e_j+u_j u$ and the physical log length by $-2u_j$. Choose the initial variation of the auxiliary scale to be $\dot Z/Z=-u_j$ at $v$. Then $\dot n=-Z(v)e_j$ gives the required direction change and $\dot P_i=0$ since $j\ne i$. The initial variation of $\log(\sqrt r/Z)$ is $-u_j$. The unprojected equation is $n_p'=[d_p^*+(a_p-p_p)G_4(u_p)-A_p]n_p$, with no teacher term off span. All coefficients are differentiable on the tested angular region with bounded derivatives for fixed dimension. The variational equations follow by subtraction of integral equations and Gronwall's inequality on each piece. Put $L_\perp=\sum_{p\ne i}|n_p\dot n_p|$ including the complement. Then
$$
\begin{aligned}
 (|\dot P_i|)'&\le C(F+1/B)|\dot P_i|+C L_\perp/M^2,\\
 L_\perp(t)&\le C\sqrt{M(v)D}\,b_j(t)/\sqrt{b_j(v)}
 +CM(t)D\int_v^t (L_\perp/M^2+\xi^2|\dot P_i|)\,dw .
\end{aligned}\tag{44}
$$
To see the first bound, $n_i^2=3b_i/P_i$ gives
$$
 \sum_p|\dot{(u_p^2)}|+|\dot Z/Z|\lesssim L_\perp/M+M\xi^2|\dot P_i|.
 \tag{45}
$$
The main term of $P_i'$ is $-6 b_i(a_i-p_i)(1-\xi)G_4(\sqrt\xi)/(\xi\sum_{p\ne i} n_p^2)$. Its derivative in $P_i$ at fixed transverse norm is nonpositive. Indeed the coefficients $\binom{2r}{r}4^{-r}/(2r+1)$ for powers $\xi^{r-1}$, $r\ge1$, of $G_4(\sqrt\xi)/\xi$ decrease, so multiplication by $1-\xi$ gives a decreasing function, and $\xi$ decreases with $P_i$. The derivative in transverse squared norm costs $C/M^2$. The remaining term $2P_i(A_i+f_i)$ uses (45) times $CP_i/B$, with $P_i\lesssim1/D$, $P_i\xi\lesssim1/M$ and $M/B\lesssim1+H\lesssim D$. At a cut $\dot P_i$ is multiplied by $b_i^+/b_i^-\le1$.

For a transverse teacher the derivative of $G_4$ as a function of its squared argument is bounded there. The diagonal variation of the numerator adds a homogeneous rate $O(D/M)$, of bounded integral. All remaining log rate variations are at most
$$
 C(D/M+1/B)(L_\perp/M+M\xi^2|\dot P_i|)
 \le CD(L_\perp/M^2+\xi^2|\dot P_i|).
 \tag{46}
$$
The complement uses only $A_p$. Integrating the scalar equation bounds the inhomogeneous contribution by the current $C|n_p(t)|$ times the integral of (46), also at zeros by the linear equation. The homogeneous impulse in coordinate $j$ propagates by at most $C\sqrt{b_j(t)/b_j(v)}$ by (14),(18) and the bounded cumulative log losses. Multiply by $|n_j(t)|$ and sum the other terms using (42). This proves (44).

For $I(t)=\int_v^t L_\perp/M^2$, (44) gives $|\dot P_i|\le CI$ and $\int_v^t\xi^2 I\le CI(t)$. Gronwall in $D\,dt/M$ yields
$$
 I(t)\lesssim\sqrt{M(v)D}\int_v^t\frac{b_j(w)}{\sqrt{b_j(v)}M(w)^2}\,dw
 \lesssim\sqrt{M(v)}M(t)^{-3/2}.
 \tag{47}
$$
Before hit the cost relative to the last bound is at most $C_{L_0}H\sqrt{D/M(t)}=o(1)$ and $b_j(v)\asymp1$ if this portion occurs. After hit $b_j(w)\lesssim\min(b_j(v),(1+w-\sigma_j)^{-1})$. Splitting at age $1/b_j(v)$ bounds the square integral by $Cb_j(v)$. Also $\int M^{-4}\lesssim1/(D M(t)^3)$ by (41). Cauchy-Schwarz proves (47).

The leader log variation costs $CM(t)\xi(t)I(t)$, the transverse norm variation divided by $Z$ at most $C(\sqrt{M(v)/M(t)}+DI(t))$ by the scalar integration. In (18) the derivative of $2J_4(u)-uJ_4'(u)$ in $u^2$ is $O(u^2)$ below the fixed cap gap. The varied log ratio rate thus costs
$$
 C(\xi+D/M)(L_\perp/M+M\xi^2 I).
 \tag{48}
$$
For $\int\xi L_\perp/M$ the direct part in (44) costs at most $C\sqrt{M(v)D(1+C_{L_0}H)}/M(t)$ by the square integrals. The rest costs $CDI(t)(1+H)$. The term with $DL_\perp/M^2$ integrates to $DI(t)$. For the other terms apply (47) at each integration point and $\int\xi^2\lesssim1$. By (41) these bounds, (45) and the initial log variation together cost $C\sqrt{M(v)/M(t)}$, with the factors depending on $L_0$ absorbed eventually. From cap to switch use (35), also for impulses occurring there. Forward comparison proves (39).

For (40) let $t_c$ be the base row's cap time. If $t_c\le s$ use $L_q(t_c)\asymp B(t_c)$. Otherwise for $t_c+8\Delta_t\le s_i$ use (21),(20) and forward comparison to obtain $B(s_i)\lesssim L_q(t_c)$. Since $M(v)\lesssim(1+H)B(s_j)$ this proves (40). The ignored late caps all require leaders. In the intermediate range $H=o(D)$, so by Markov's inequality at most $m e^{-.9D}$ draws have a leader with probability $1-o(1)$. The mass per copy at cap is at most $k^C/m$ by (18),(30),(42) and the integrated leader bound. The next $8\Delta_t=o(D)$ time costs $o(D)$ in log mass by (11). This proves the exceptional mass assertion.

Finally on a large late interval before cap the transverse squared norm is polynomial in $D$ by PROOF_WEIGHTS.md (59) or PROOF_LISTS.md (16) at crossing, forward comparison, (30) and the complement bound. The fixed gap gives the same upper bound for $Z^2$ and the lower bound comes from PROOF_WEIGHTS.md (63a) or (20). The waiting leader lift therefore has log range $O(1+\log D)$ and its direction square integrates to that order. In (32) use (23) for the quadratic upper cost and (18) with these endpoint bounds to pay for radius division. The total log cost is $O(1+\log D)$ until cap and bounded afterwards. This proves the large late assertion. $\square$

## 7. Separation of the odd output

We use the decomposition of PROOF_SAMPLES.md (53) to (56) with the weighted pole rates and the coefficient metric of Lemma 2. In this section $X$ denotes a response state.

**Lemma 9 (response equation).** Put $U_i=\int_0^{u_f}|\Omega_i|$ where $\Omega_i=e_i^T\Omega$. There are scalar sources $f_i^{\rm sw}$, zero before $s_i$ and identically zero for missing switches, and a response in a fixed Hilbert space satisfying
$$
 X'=\mathcal A X-\mathcal V\Omega,\qquad X(0)=0,\qquad
 \mu^2\Omega=\mathcal V^*X+\sum_i f_i^{\rm sw}e_i+r_0 .
 \tag{49}
$$
For each switched line there is an initial radial average $c_i^{\rm sw}$ with
$$
 \sup|f_i^{\rm sw}|+{\rm TV}\,f_i^{\rm sw}\le C J_i,\qquad
 J_i=|c_i^{\rm sw}|+U_i,\qquad
 \sup|r_0|\le k^{C(L_0)}E+k^{-N_r}U_0 .
 \tag{50}
$$
The vector $r_0$ collects the errors of the representation. Here $N_r$ can be prescribed before $L_0$ and the precision choices. For fixed realized coefficients the output response to each coordinate source is supported on that coordinate. The response $\Omega^{(0)}$ to $r_0$ alone satisfies $\sup|\Omega^{(0)}|+\int|\Omega^{(0)}|\le k^C\sup|r_0|$ with exponent independent of $L_0$.

**Proof.** At $s_i$ take each pair once if a member is assigned to $i$ by then. Choose such a member for $Y$ over its entire past. By Lemma 7 and the continuing chord test two assigned members cannot belong to distinct lines. One may still be unassigned. Both leave the sampled background together, since cuts depend only on the common draw. Charge an unassigned partner by the current unassigned budget or the entire pair to the assigned member within a fixed factor. Before switch the omitted mass assigned to unswitched lines totals at most $k^{1-L_0}$. At switch the group mass is comparable to $k^{-L_0}$ by the injection and omission bounds. Subsequent assignments on that line from outside the group cost at most $k^{C(L_0)}e^{-10A_{\min}}$ in mass at any time. Indeed the pre-hit duration is at most $C_{L_0}H$ and after hit the absolute pole log integral is $O(1+H)$ by PROOF_WEIGHTS.md (21),(22) and (14). These estimates also cover truncated histories. A pair's odd output is bounded by its mass times $Ck^C E_1$. Changing the base used for its expansion costs $O(|x_{\rm pair}|^2)$.

At switch put each base on its signed pole at its current length and evolve with exact prescribed pole log length rate $l-Z_i-2V(e_i)$. Let $\tilde p_i$ be the sum of these squared lengths, zero before switch. The assigned log discrepancy is bounded by $k^C e^{-A/2}$ by the chord and field tests. Twice the chosen member's mass differs from the physical pair total by $O(k^CE_1)$ relatively. Accounting also for partners still unassigned and later outside assignments gives
$$
 \sup_{t\ge s_i}|\tilde p_i-p_i|\le k^{C(L_0)}e^{-A_{\min}/2}+k^CE_1,
 \qquad {\rm TV}\,\tilde p_i\lesssim1 .
 \tag{51}
$$
Indeed the continuous derivative difference costs a constant times the displayed error plus $k^C e^{-A_{\min}/2}$, integrable over $O(k)$ time. Add the jumps and use (23), including the switch atom.

By reflection the pole Hessian is diagonal. Its transverse rate on coordinate $p\ne i$ is
$$
 d_p^*-(b_0-\delta)(a_i-p_i)+O(F).
 \tag{52}
$$
The higher axial contribution is $(2J_4(1)-J_4'(1))(a_i-p_i)$ and the two-sided $V$ bound follows from (43). The positive part is integrable uniformly by (23) and $(p_i-a_i)_+\le(Z_i)_+/g$. Discard the initial transverse differences in absolute norm. Their summed squared norm at switches is at most $k^{C+1-L_0}E_1^2$ by Lemma 7 and group mass. Their propagation is bounded and the output operator norm is $O(\sqrt k)$. Thus this costs $k^{C-L_0/2}E_1$ with $C$ independent of $L_0$.

The radial homogeneous rate equals the log length rate. Hence in (34) the fixed-coordinate quotient $\langle e_i,X\rangle/|Y|$ has derivative $-2\Omega_i$ at either sign. Its output is twice this quotient times the base squared length. With $\ell$ indexing group members at the switch, define
$$
 c_i^{\rm sw}=\frac{\sum_\ell |Y_\ell|\langle e_i,x_{{\rm pair},\ell}\rangle}
                        {\sum_\ell |Y_\ell|^2}\bigg|_{s_i},\qquad
 f_i^{\rm sw}(t)=2\tilde p_i(t)\left(c_i^{\rm sw}-2\int_{s_i}^t\Omega_i\right)
 \quad(t\ge s_i).
 \tag{53}
$$
The proportions are constant after switch. Equation (51) gives the variation bound in (50), with the atom at switch. In estimating the average for (40) one may omit late caps from its numerator at cost $k^{C+L_0}e^{-.8D}E_1$ by Lemma 8, retaining the full denominator and all later forcing.

For the background response sample the operator
$$
 {\bf1}_{\{\text{retained at }t\}}\, T_{Y(t)} P_Y(t,v) T_{Y(v)},\qquad v\le t ,
 \tag{54}
$$
on unscaled continuum labels. Retention at $t$ implies retention throughout the impulse interval. Before deletion use the whole response. After deletion freeze the continuum state, with zero homogeneous block and coupling. A physical pair subsequently used in (53) retains its entire past through Lemma 7. A transported sampled pair gives exactly (54) divided by $m$, since $Y=\sqrt2 z$, $T$ has degree one and the propagator has degree zero under constant rescaling.

Here are the additional sampling details for (54). Use the cells of (15) with both impulse endpoints and cut sides specified. Restrict representatives to histories with the bounds of Lemma 7 for the continuum. On surviving labels the kernel and its endpoint Lipschitz bounds within pieces are $k^C$ by (32), the norm cuts and PROOF_WEIGHTS.md (40). For two histories in a cell the integrated Hessian discrepancy is $M_0^C\Delta_F$. Indeed the individual relative errors and integrated pole discrepancy have this bound by PROOF_WEIGHTS.md (69a) or PROOF_LISTS.md (26a). Integrate the jointly Lipschitz transported Hessian of PROOF.md (4) over the common labels, paying for the change in radial blocks by the rotation angle times mass. Use (38), splitting at the switch and aligning elapsed grids. Unmatched fragments cost polynomial times their length. The terminal retained set agrees within the cell, so no interpolation across a jump of the indicator is needed. Two $1/4$-nets of the unit sphere add $O(d)$ to the logarithm in (15). For fixed representatives and net vectors Hoeffding's inequality at $e^{-D/5}/10$ gives negative log failure $\gtrsim e^{.6D}/k^C$. This dominates (15) plus $O(d)$ for large $P$. The operator norm is at most twice the net supremum by approximation on both sides. Interpolation gives precision $e^{-D/5}$ simultaneously. Integration against the realized input costs $e^{-D/5}U_0$.

The space in (49) is the orthogonal sum of vector $L^2$ on the original Gaussian label law, one $e_i^\perp$ for each line and a Euclidean coefficient space. The blocks of $\mathcal A$ are $H_Y$ on retained labels, (52) with its exact Hessian on switched transverse spaces, and zero on the coefficient. Those of $\mathcal V$ are $T_Y$, $\sqrt{\tilde p_i}(I-e_i e_i^T)$ and $2I/\sqrt{a_*}$. Inactive blocks are zero. The group transverse equations combine with these factors because lengths have fixed proportions and the forced solution per initial length is common. The coefficient state starts at zero, so the offset at reset and integrated direct coefficient error enter $r_0$ with fixed factors.

Define $r_0$ by the algebraic equation at each time, using both limits at changes of representation. By (36) to (38), (51) and the omissions,
$$
 \sup |r_0|\le k^{C(L_0)}E+
 \left[k^{C+1-L_0}+k^{C-L_0/2}
 +k^{C(L_0)}(e^{-cA_{\min}}+e^{-D/5}+E_1)\right]U_0 .
 \tag{55}
$$
In detail, replace switched coefficients against the actual difference. Relative errors after integration cost $k^C[E+(e^{-cA_{\min}}+E_1)E_1]$ before radius conversions. Radial propagation cancels in relative units. For transverse propagation conversion between pole radii costs $k^{C(L_0)}$ by the switch to hit duration and the post-hit log integral. Such conversions apply only to direct and replacement errors. The pre-switch omission and discarded transverse data used no such conversion. Summing uses total mass $O(k)$ and $E_1^2=E_1 E+E_1 U_0$. This gives (55) and hence (50) by choosing $L_0$ after $N_r$, then the precisions. No variation of $r_0$ is required.

Fix all realized coefficients and sources. Substituting the output equation gives a bounded linear integral equation with unique absolutely continuous state by iteration. Each coordinate reflection $R_e$ acts on label states by $X(q)\mapsto R_e X(R_e q)$ and on finite blocks by $R_e$. All cuts are invariant. The homogeneous operator commutes with these actions and the coupling intertwines them. Uniqueness forces the response to $f_i^{\rm sw}e_i$ to have output only on coordinate $i$. This uses no permutation of teachers. On retained labels the positive upper bound for $\mathcal A$ is $D_++CF$ by the small squares, and on poles add $C\max(Z_j)_+$ by (52). The integral is bounded by (23) and PROOF_WEIGHTS.md (22). For residual input alone drop the nonpositive feedback $-\mathcal V\mathcal V^*/\mu^2$ in the state energy and use $\|\mathcal V\|\lesssim\sqrt k$, duration $O(k)$. This gives the last bound of the lemma. $\square$

## 8. Damping and summation

**Lemma 10 (gain at one line).** With the sources and coefficients of Lemma 9 fixed, the output $\Omega^{(i)}$ due to $f_i^{\rm sw}e_i$ alone satisfies
$$
 \int_0^{u_f}|\Omega_i^{(i)}|\le C(1+H)J_i/k .
 \tag{56}
$$
The constant is independent of fixed sufficiently large $L_0$ eventually.

**Proof.** We prove the weighted form of PROOF_SAMPLES.md (57) to (59). Work from $s_i$ including its initial atom. Put $v=\mathcal V e_i$, $a=\|v\|^2$. Since $(I+uu^T)^2=I+3uu^T$,
$$
 a=4/a_*+B+kn_o+3b_i+\sum_{j\ne i}\tilde p_j
   =\sum_j a_j+O(1)\asymp k .
 \tag{57}
$$
Use (10),(51) and the unswitched mass bound. Let $Q$ be diagonal with entries $(-d_p^*)_+$ on retained background coordinates $p$, the same with $(b_0-\delta)(a_j-p_j)_+$ added on switched transverse pole $j$, and zero on unused blocks and the coefficient. Then
$$
 \mathcal A=-Q+\mathcal A_1,\qquad
 \int\|\mathcal A_1\|\lesssim1,\qquad
 \int\|Q^{1/2}v\|^2\lesssim k(1+H).
 \tag{58}
$$
The remainder uses (23), the retained small squares, (43),(52) and $\int\max_j(p_j-a_j)_+\lesssim1$. For the last integral the principal direction costs $Ck\int|d_i^*|$. The background term $|Y|uu^Te_i$ costs $C\int b_i\lesssim k$ by bounded rates and duration. Additional pole terms cost $C\sum_j\int_{s_j}^{u_f}\tilde p_j|a_j-p_j|$ over observed switches. Apply (51), the bounded waiting integral up to hit or endpoint, and PROOF_WEIGHTS.md (22) after hit.

We next show
$$
 {\rm TV}\,a\lesssim k,\qquad dv=d\mathfrak m+w\,dt,\qquad
 \|d\mathfrak m\|_{\rm TV}\lesssim\sqrt k,\qquad
 \int\|Q^{-1/2}w\|^2\lesssim k(1+H) .
 \tag{59}
$$
The inverse is used only on the range. For $a$ use (57),(23),(51) and bounded positive variation of $n_o$ by (14) and $\int(l_++F)\lesssim1$, with only downward cuts. Switch jumps of $v$ cost $O(k^{1-L_0/2})$. Deletions cost at most twice the sum of square roots of deleted continuum masses. This is negligible by the separate score cost $O(k e^{-.8s_c})$ and Cauchy-Schwarz with the $1+k^8$ grid cuts and their total budget in (II).

The log derivative of $\sqrt{\tilde p_j}$ after switch is $l-Z_j-2V(e_j)$. Its negative part costs $O(\sqrt k)$ in combined variation by (23) and the $V$ bound. For $j\ne i$ put in $w$ on coordinate $i$ of that pole the term
$$
 \sqrt{\tilde p_j}\min\{(l-Z_j)_+,g(a_j-p_j)_+\}.
 \tag{60}
$$
Since $l-Z_j=l-b_j+g(a_j-p_j)$ the rest costs $O(\sqrt k)$ by $\int(l_++F)\lesssim1$. The inverse square cost of (60) is at most $C\tilde p_j(a_j-p_j)_+$ since $b_0>\delta$. This was integrated in (58).

For the retained background part $Y_i u$ the derivative in label norm costs $C\sqrt{b_i}$ by PROOF_WEIGHTS.md (12),(40) and bounded angular speed. Before hit from $s_i$ this integrates to $O_{L_0}(H)=o(\sqrt k)$ and subsequently to $O(\sqrt k)$ by the square root of the age bound PROOF_WEIGHTS.md (21). For $|Y|e_i$ the derivative norm is at most
$$
 C\sqrt k F+C W_s^{-1/2}
 \left(\sum_j b_j|d_j^*|+kn_o|l-c_o|\right).
 \tag{61}
$$
Indeed differentiate the norm, use the lower squared density $c W_s$ and $\|Y_j^2\|_{L^2}\lesssim b_j$ from PROOF_WEIGHTS.md (40) and Gaussian fourth moments, likewise off span. Between cuts the teacher sum is $\le-B'/2+CB(D_++F)$ by (14). With $W_s=B$ the integral costs $O(\sqrt k)$ because downward jumps reduce the continuous drop available for $\sqrt B$. The complement uses the same calculation with $\sqrt{kn_o}$ since $kn_o\lesssim B$ before the early cap exclusion time and $kn_o\lesssim D$ subsequently on these intervals, where $B\gtrsim D^2$. On the large extension in (I) the constant denominator $\sqrt{W_e}$ and $B\lesssim N$ give cost $O((N+D)/\sqrt{W_e})=o(\sqrt k)$ since $k$ exceeds every fixed power of $D$. This proves (59).

Write $f=f_i^{\rm sw}$, $X$ for the single-source state and $y=X+vf/a$. By diagonality $\mu^2\Omega_i^{(i)}=\langle v,y\rangle$. Its state equation is
$$
 dy=(\mathcal A-vv^*/\mu^2)y\,dt+d(vf/a)-\mathcal A vf\,dt/a .
 \tag{62}
$$
By (50),(57),(59) we have $\operatorname{TV}(1/a)\lesssim1/k$. The forcing in (62) is a measure of variation $O(J_i/\sqrt k)$ plus $Q^{1/2}g_1\,dt$, where $g_1=(Q^{-1/2}w+Q^{1/2}v)f/a$ and $\int\|g_1\|^2\lesssim J_i^2(1+H)/k$. This follows by the product rule, charging jumps of the product by suprema times variations, and using (58) for $\mathcal A_1$. Pair with $2y$, drop the negative feedback and absorb half the $Q$ dissipation by Young's inequality. Each squared norm jump costs at most twice the supremum norm times the jump size, including the initial shift. An integrating factor for $2\|\mathcal A_1\|$ thus bounds the supremum square plus integrated dissipation by $C\sup\|y\|J_i/\sqrt k+C J_i^2(1+H)/k$. Absorb the first term and subtract the shift using (58) to obtain
$$
 \sup\|X\|^2+\int\|Q^{1/2}X\|^2\lesssim J_i^2(1+H)/k .
 \tag{63}
$$
Differentiate $\langle v,X\rangle+f$. The state is continuous. The damping is $-a\Omega_i^{(i)}\,dt$ and the remaining variation is at most
$$
 C(J_i+\sqrt k\sup\|X\|)+
 (\|Q^{-1/2}w\|_{L^2}+\|Q^{1/2}v\|_{L^2})\|Q^{1/2}X\|_{L^2}
 \lesssim(1+H)J_i .
 \tag{64}
$$
Integrate the absolute value inequality starting at zero before the source atom. Since $a\gtrsim k$, this proves (56). $\square$

**Lemma 11 (sum and final interval).** The provisional odd stop cannot occur for sufficiently accurate inputs. At the end of Lemma 4 both models have original loss $o(1)$.

**Proof.** Freeze all functions on the current response prefix. A source at $s_j$ gives no response earlier and no impulse to a continuous state at $s_j$. Hence in computing $c_i^{\rm sw}$ only strictly earlier sources enter in addition to the residual response and Lemma 7's error. No ordering of ties is needed. By Lemmas 9 and 10
$$
 U_i\le k^C\sup|r_0|+C(1+H)J_i/k .
 \tag{65}
$$
Absorb the self term in $J_i$. For a fixed precision $N'$ use Lemma 7 with additional powers to spare and put
$$
 D_0=E+\sup|r_0|+k^{-N'}U_0,\qquad Z_i^{\rm sw}=\sqrt{B(s_i)}J_i .
 \tag{66}
$$
For early switches, integrating each impulse in (39) against (56) and averaging with the fixed proportions of (53) gives
$$
 Z_i^{\rm sw}\le k^C D_0+\frac{C(1+H)}k\sum_{s_j<s_i}Z_j^{\rm sw}.
 \tag{67}
$$
Here residual impulses use (32), and $\sqrt{B(s_i)}$ cancels the target denominator. Iterating over at most $k$ switches costs at most $\exp(C(1+H))=k^{O(1)}$. All powers in this estimate are independent of $L_0$.

For late targets charge earlier first-interval sources once using (32) and (67). In the large range at most $O(N)$ or $O(D^{50})$ late switches remain since every unswitched line waits at crossing. By Lemma 8 the coefficient on the maximum late $J_i$ from all late sources is at most $D^C(1+H)/k=o(1)$ including their count. In the intermediate range only (II) has late switches. Use (40) and the full denominator in (53), charging the exceptional numerator within $k^C D_0$ by its exponential mass and $H=o(D)$. The coefficient on the maximum late $Z_i^{\rm sw}$ is at most
$$
 C(1+H)^{3/2}D^{2.96}/k=o(1)
 \tag{68}
$$
by $H\le(\log D)^{40}$ and (1). Thus all observed $J_i\le k^C D_0$. By the triangle inequality, (56) and the residual bound, $U_0\le k^{C_3}D_0$ for $C_3$ independent of $L_0,N',N_r$. Choose $N',N_r>C_3+5$, then $L_0$ to absorb the first two small coefficients in (55), then the exponential and direct precisions. Substitution of (50) in (66) and absorption give
$$
 U_0+\sup|\Omega|+\max_{\rm pairs}\sup |x_{\rm pair}|/|Y|\le k^{C(L_0)}E .
 \tag{69}
$$
Indeed Lemma 7 gives the pair bound, and (5) with the integrated coefficient equation and mass $O(k)$ gives the supremum. All losses depending on radius conversions in (55) multiply $E$ or coefficients still adjustable after $L_0$.

The bound in (69) retains the input accuracy because all errors from sampling or replacing the even field multiply the odd input or the pair discrepancy. The even allowance alone need not be smaller than $d^{-J}$.

At $u_f$ compare the physical trajectory with its image under negation and interchange of partners and negation of the coefficient offset. This is an isometry preserving (6), so the image satisfies the same gradient equation with isometrically transformed direct errors. The distance and maximum relative error are $\le k^{C(L_0)}E$ by (69). During the remaining $O(D)$ learning time the absolute reference potential and global upper negative row Hessian are bounded by a constant. Use (11), PROOF_WEIGHTS.md (16), the teacher block calculation of Lemma 7 and covariance Cauchy-Schwarz for $V$ and its gradient, dropping the nonpositive projected Hessian of $-V$. By (9) the actual field adds $O(e^{-2A}+\sqrt k e^{-A}+|\Omega|)$. Thus (8) costs $e^{O(D)}$ times a polynomial in $d$. During autonomous evolution the reference integral is $O(1+H)$ by Lemma 4, and with $\xi=C(\sqrt k e^{-A}+e^{-D/5})$ the added integral is bounded by
$$
 C k^{100}(\xi+\sqrt{k\xi}+d^{-H_{\rm stop}})=o(1).
 \tag{70}
$$
The cost of (8) is again polynomial. By (5) the odd vector is at most $C(1+\sqrt k)$ times the symmetry distance, since the reflected output changes sign. Choosing $J$ and then $H_{\rm err}$ large excludes the proposed contact strictly. This reasoning applies even if the prefix ends before any switch or within the removed strip, since Lemma 4 held through that endpoint under the provisional bound. For absolute values Lemma 4 applies directly. Equation (6) and the final bound of Lemma 4 give the assertion. $\square$

## 9. Accuracy and training observations

Return to original units throughout this section, with $X$ again denoting a Gaussian observation.

**Lemma 12 (last unit).** For fixed $q_{\rm acc}>0$ take
$$
 T>\max\{101,1+3(1+q_{\rm acc})/2\},\qquad
 2H_{\rm err}>T+5,\qquad H_{\rm err}>2+3(1+q_{\rm acc})/4 ,
 \tag{71}
$$
in addition to the entry precisions. Then conclusion (b) holds.

**Proof.** The theorem of PROOF_THRESHOLD_WEIGHTS.md with $\kappa=\max(1,c_+,1/c_-)$ gives constants $c,c'>0$ such that $\|\nabla L\|\ge c' k^{-3/4}L^{3/4}$ for $L\le c$ in either model, weakening the absolute exponent $1/4$. The ReLU coefficient is trained as required. By Lemma 11 entry below $c/2$ occurs within $O(\log d+k^{100})$ including the bounded unit changes. Put $a=d^{-q_{\rm acc}}/2$. On $a\le L\le c$, (7),(71) give
$$
 |\mathfrak e|\le d^{-H_{\rm err}}\sqrt{S_{\rm real}+1}
 \le\tfrac12 c'd^{-3/4}a^{3/4},\qquad
 L'\le-\tfrac12\|\nabla L\|^2\le-c_1 d^{-3(1+q_{\rm acc})/2}.
 \tag{72}
$$
Pair directly with the gradient for this inequality. If needed the lower level is reached in $O(d^{3(1+q_{\rm acc})/2})$. Integrating from the left endpoint of any proposed upward excursion above $a$, up to first contact with $c$ or any earlier point, excludes the excursion. More than one unit remains by (71). $\square$

**Lemma 13 (empirical flows).** For every finite sample both empirical inclusions admit global solutions.

**Proof.** Ignore zero observations. On open cells of the finite arrangement of preactivation hyperplanes the gradient extends continuously to each closure, since the row derivative tends to zero at a zero row. At a differentiability point on a face all incident limits equal the gradient by testing directions in open cones entering the cells. Thus the smaller inclusion has the convex hull of finitely many incident values, is locally bounded and upper semicontinuous, and has nonempty compact convex values. The same holds for the larger by closed slope graphs, bounded slopes, affinity in slopes and the zero row bound. It contains the smaller by limits and convexity.

On a ball of bounded speeds, Euler polygons for either inclusion have a uniformly convergent subsequence on a common short interval. Near each limit point all velocities lie in the convex closed enlargement of the velocity set there by any prescribed positive ball, by upper semicontinuity. Passing to difference quotients on short intervals and differentiating the Lipschitz limit proves the inclusion almost everywhere. Along a solution each scalar preactivation has derivative zero almost everywhere on its zero set. Thus the derivative of the empirical loss equals the pairing with every admissible gradient almost everywhere, including at a whole zero row. Consequently $L_n'=-\|\dot\Theta\|^2$. Path length through time $t$ is at most $\sqrt{tL_n(0)}$, giving a limit at any finite terminal time and permitting continuation. $\square$

**Lemma 14 (all sample sizes and steps).** For a sufficiently large fixed $C_{\rm emp}$ conclusion (c) holds on the intersection of the preceding initialization event with an event on the observations of probability $1-o(1)$.

**Proof.** Fix $K_s>H_{\rm err}+10$ and $n_0=\lceil d^{2K_s+16}\rceil$. For unit $a,v,w$ test
$$
 F(a^TX)(w^TX)s(v^TX),
 \quad F(t)\in\{|t|,t_+,t\},\qquad
 s\in\{\operatorname{sign},{\bf1}_{(0,\infty)},1\},
 \tag{73}
$$
where each function is chosen for the whole test and slopes at zero may vary by observation as in (2). We claim uniform error $\le d^{-K_s}$ for all $n\ge n_0$.

Truncate at $|X|\le d$. For $U=|X|^2{\bf1}_{|X|>d}$ the chi-square exponential moment gives $\mathbb E U+\mathbb E U^2\le e^{-c d^2}$. For the centred sums through $2^{j+1}n_0$ use the maximal second moment inequality at threshold $2^jn_0d^{-K_s-4}$. It follows by stopping at the first crossing of either sign and bounding the expected terminal square below by the stopped square on the crossing event, using independence of subsequent increments. Summing over $j\ge0$ costs at most $4d^{2K_s+8}\mathbb E U^2/n_0$ in failure probability.

Take sphere nets of mesh $\eta_s=d^{-2K_s-12}$ and size at most $(1+2/\eta_s)^d$ by packing. Use fixed slopes at zero on the nets. Replacement on the truncated ball costs $C\eta_s d^2$ plus $2d^2$ times the indicator of $|v_{\rm net}^TX|\le d\eta_s$, covering all kink choices. The band probability is $O(d\eta_s)$. Hoeffding's inequality for products bounded by $d^2$ and for band indicators at tolerance $d^{-K_s-4}$ gives total failure at most
$$
 C(1+2/\eta_s)^{3d}\sum_{n\ge n_0}\exp(-c n d^{-2K_s-12})=o(1).
 \tag{74}
$$
The initial exponent has order $d^4$. Empirical and mean replacements including tails cost $o(d^{-K_s})$. This proves the claim without any restriction on how the directions are selected.

Combine linear terms first. The absolute coefficient sum of the residual in unit features is at most $S_{\rm real}+2c_+k+|b-b_{\rm in}|$. The row derivative along unit $w$ at $z=|z|u$ is
$$
 |z|[(u^Tw)F(u^TX)+(w^TX)s(u^TX)] .
 \tag{75}
$$
Taking $v=w=u$ for the second factor in (73) includes the radial feature. The linear derivative uses $s=1$. Expanding the empirical gradient therefore gives error at most twice the coefficient sum times $d^{-K_s}|z|$ per row, and the same without the row factor for the coefficient. At zero the row error vanishes. On $S_{\rm real}+|b-b_{\rm in}|\le d^M$ for any fixed $M>0$ the coefficient sum is $O(d^M+d)$. With $K_s>H_{\rm err}+M+6$ and the corresponding sample threshold the errors are at most $d^{-H_{\rm err}-2}$ in relative row and absolute coefficient units, independently of $b_*$. For the flows and interpolation take $M=4$ with the choice of $K_s$ above. The empirical flows satisfy (4) up to exit from this region, which (7) excludes.

For interpolation write $g=\nabla L$ in this section only. On this same region there is a fixed $p$ such that the full gradient and empirical speeds, relative row speeds and absolute coefficient speeds are bounded by $d^p$ in their respective units. For configurations at distance $J_d$,
$$
 |g_j-\tilde g_j|\le d^p(|z_j-\tilde z_j|+|\tilde z_j|J_d),\qquad
 |g_b-\tilde g_b|\le d^p J_d .
 \tag{76}
$$
Indeed the residual is bounded by the coefficient sum times $|X|$, its difference by $C(1+d^2)J_d|X|$ by Cauchy-Schwarz. In the derivative difference pay $C|X|$ times row distance plus $C|X|$ times the smaller length on sign disagreement. The smaller length times chord is at most row distance. For nonzero rows the disagreement probability is angle divided by $\pi$, independent of $|X|$, and angle is at most $\pi/2$ times chord. Integrating with $\mathbb E|X|^2=d$ proves (76), also at zero by (75). Summing squares using the mass bound and applying the sampling estimate gives the speed assertions.

Choose
$$
 C_{\rm emp}>\max(2K_s+16,2p+H_{\rm err}+4).
 \tag{77}
$$
Linearly interpolate each empirical step through the first grid point at or beyond $d^T$. Before exit the displacement from the starting point of a step is at most $d^{p-C_{\rm emp}}$ in array norm and this times the starting length for each row. Lengths stay within a factor two. Evaluating the population gradient at the moving point by (76) adds $O(d^{2p-C_{\rm emp}})$ in the same units. Together with the empirical error this gives (4) through the horizon, since (7) again excludes exit. The requested grid time satisfies $0\le d^T-d^{-C_{\rm emp}}\lfloor d^{C_{\rm emp}+T}\rfloor<d^{-C_{\rm emp}}$. Lemma 12 covers it and the flow endpoint. All observation tests are simultaneous and independent of the initialization. This proves Lemma 14 and Theorem 1. $\square$

## 10. Order of constants

All choices are fixed before taking the dimension large. In the table $C_A$ bounds $A/D$ on all pieces. The powers used in (32), (56) and (67) are independent of $L_0$ for each fixed sufficiently large $L_0$ eventually.

| Order | Constants | Choice |
|---|---|---|
| 1 | Fixed data and moment bounds | Fix $B_0,c_-,c_+,R$ and any band constant. Use PROOF_WEIGHTS.md Lemmas 4 and 5, with integral allowance one and small face tolerance, or PROOF_LISTS.md Lemmas 2 and 3 in (II). Reserve fractions of the allowance for learning and continuation. |
| 2 I | Cuts, clocks, envelopes, $C_b,A_o$ | Use PROOF_WEIGHTS.md Lemmas 6 to 22 in the order of the constants for PROOF_WEIGHTS.md (30),(37),(38),(45),(47),(57),(65),(71a). Choose norm and subset constants, settling and clock slack, then large envelope constants and small $\eta_o$, the cutoff and delay, then small $\alpha_o$ with $12\alpha_o<.4\eta_o$ and the budget slack. |
| 2 II | Caps and score margins | Use PROOF_LISTS.md Lemmas 4 to 17. First take $\gamma,\mu_1$ as in Lemma 4 above and reserve the savings of PROOF_LISTS.md (70) to (72). Choose $b_{\rm low}$ small for the leading cost in PROOF_LISTS.md (35), then the small score fractions for PROOF_LISTS.md (55),(68) and the extended scalar truncation. |
| 3 II | Tolerances, old and new scales | Take count slack $\delta_0$ smaller than the savings and score fractions. Choose bin slack $\delta_1,\epsilon_1,\varepsilon$ for PROOF_LISTS.md (33),(45),(70) and Lemma 6, then the transverse tolerance, $\rho_1$ and $R_{\rm test}$. Fix old cuts, settling, clocks, envelopes, delay and $\alpha_o$ as in PROOF_LISTS.md Lemma 4. Take $\zeta$ for scale separation and bin availability, $c_0$ for PROOF_LISTS.md (12), large envelope constant then small $\eta$ for PROOF_LISTS.md (23). Fix the time windows of PROOF_LISTS.md Lemmas 13 to 15, continuation constant and lift cutoff, then small $\alpha$ for PROOF_LISTS.md (27),(35),(58),(70),(72). Take $K_{\rm end}$ large for (31). |
| 4 | Propagation and summation | Fix the polynomial bounds of Lemmas 5 to 11, including $C_1$ of (37) and $C_3$ after (68). Take $L_{\rm rel}>C_1+10$ in (37), $N',N_r>C_3+5$ with spare powers in Lemma 7, then $L_0$ large enough for both negative multiples in (55). |
| 5 | Width $P$ | Take $P$ large for all Gaussian unions, (15),(54), and the fixed polynomial losses including (55),(70). Old large errors multiplying $d^C$ use $A_o=\alpha_o D$. In the intermediate range $A_o/H\to\infty$. In (II) $S_1/H\ge\min(\sqrt H,\zeta P)-1/H$, so $A_c/H$ can exceed every required fixed bound. Only fixed small bounds on $H/D\le1/P$ are used. |
| 6 | $q_{\rm acc},T,H_{\rm stop},J$ | After fixing $P$, take $T$ by (71). Choose $H_{\rm stop}>30 C_A P+2$ large enough for the relative and residual stops. Take $J$ larger than $H_{\rm stop}$ plus all polynomial losses through entry, including $e^{O(D)}=d^{O_P(1)}$ in Lemma 11. Require also $d^{-J}\le e^{-D}$ as in Lemma 4. |
| 7 | $H_{\rm err},K_s,p,C_{\rm emp}$ | Take $H_{\rm err}$ for Lemma 3, $E\le d^{-J}$ after all fixed unit changes and (71). Then take $K_s>H_{\rm err}+10$, the speed exponent $p$ in (76) and $C_{\rm emp}$ by (77). |
