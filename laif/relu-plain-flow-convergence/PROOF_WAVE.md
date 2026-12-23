# Simultaneous concentration along the ReLU gradient flow

## Theorem

Fix $B\ge1$ and a constant width exponent $P\ge10^6(B+2)$. One may also take any fixed $P>4(H_B+2)$ where $H_B$ bounds all the dimension exponents specified for the comparison through restart in [R](PROOF_RELU.md) under “Uniform evolution and restriction”. Let the integers $d\to\infty$, $k\to\infty$ satisfy $1\le k\le d$. Take $m=\lceil d^P\rceil$ and $d^{-B}\le S_0\le Bd$. Set
$$
 D_m=\log m,\quad L=k/D_m^2,\quad W=(1+L)\log k,\quad
 \beta=\pi/2-3/2,\quad
 t_b=\log\frac{\sqrt d}{C_B\sqrt k},\qquad T_c=\frac{3k}{2D_m}+\frac{D_m}{4\beta},
$$
where $C_B$ is the fixed restart constant in [II](PROOF_POLY.md) (10). All logarithms are natural. For orthonormal $e_1,\ldots,e_k$ in $\mathbb R^d$, $b_*\in\mathbb R^d$ and $X\sim N(0,I_d)$, let
$$
 f(X)=b_{\rm tr}^TX+\sum_{i=1}^m|z_i|(z_i^TX)_+,\qquad
 f_*(X)=b_*^TX+\sum_{j=1}^k(e_j^TX)_+,\qquad
 \mathcal L=\tfrac12\mathbb E(f-f_*)^2.
$$
Run Euclidean gradient flow of $\mathcal L$ in all the student parameters from
$$
 b_{\rm tr}=b_0=b_*+\tfrac12\sum_j e_j,\qquad
 z_i\ \text{independent with law}\ N(0,S_0 I_d/(md)).
$$
Use time $\tau_{\rm flow}=t_{\rm original}/(2\pi)$. Write $r_i=|z_i|^2$, $u_i=z_i/|z_i|$ and
$$
 \mathcal M_j=\sum_{\min_{\pm}|u_i\pm e_j|\le 2k^{-1/10}}r_i .
$$

Fix the deterministic parameters and teachers before drawing the initial rows. Suppose $\log\log k\le L$ and $(\log L)^2=o(\log k)$. With probability $1-o(1)$ over the initial rows there are a time $\tau_0$ and a set $I$ of teacher indices such that
$$
 |\tau_0-t_b-T_c|\le CW,\qquad
 |I|\ge k-o(k),\qquad \max_{j\in I}|\mathcal M_j(\tau_0)-1|=o(1),
 \qquad \sup_{s\ge\tau_0}\mathcal L(s)=o(k).
$$
The time and set may depend on the draw. The constant $C$ and the vanishing error bounds are deterministic. Each line includes both poles.

For every fixed $\epsilon>0$ there is $c_\epsilon>0$ such that throughout
$$
 \log\log k\le L\le\exp(c_\epsilon\sqrt{\log k})
$$
with probability $1-o(1)$ the same time bound holds with
$$
 |I|\ge (1-\epsilon)k,\qquad
 \max_{j\in I}|\mathcal M_j(\tau_0)-1|\le C(\epsilon)/\sqrt L,\qquad
 \sup_{s\ge\tau_0}\mathcal L(s)\le\epsilon k .
$$
Here the failure probability tends to zero uniformly in this range for fixed $B,P,\epsilon$ as $k\to\infty$.

## Equations and scales

Write [I](PROOF.md) and [Ptl](PROOF_PARTIAL.md) for the other references. By R under “The joint equations and comparison” and the regularity argument after I (4), the solution exists globally and the radii stay positive almost surely. Put $Z=[z_i]$, $S=\sum r_i$, $C_z=ZZ^T$, $p_z=\sum r_i u_i$, $\ell=2(k-S)$, $\mu=\sqrt{2/\pi}$,
$$
 Q=-2(b_{\rm tr}-b_0),\qquad \mu^2\omega=p_z-Q,\qquad Q'=4\omega .
$$
Let $\mathsf P$ take teacher coordinates, $P_T=\mathsf P^T\mathsf P$. Set
$$
 K_{\rm hi}(t)=\sqrt{1-t^2}+t\arcsin t-1-t^2/2,\quad
 b=K_{\rm hi}'(1)=\pi/2-1,\quad \delta=2\beta,\quad g=1+\delta,\quad c=b-\delta .
$$
By Ptl (2) to (4),
$$
 z_i'=(\ell I+P_T-C_z)z_i+T_i^{\rm hi}
       -|z_i|(\omega+u_i(u_i^T\omega)),\qquad
 \mu^2\omega'= -((S+4)I+3C_z)\omega+\mathcal F .
$$
Here $T_i^{\rm hi}$ is the raw velocity from $K_{\rm hi}$ in Ptl (3), and $\mathcal F$ is the even contribution to $p_z'$. Equivalently $\mathcal F$ sums the even velocities times the radii $|z_i|$ plus $|z_i|z_i$ times the even half log mass speeds. We use Euclidean, operator and Frobenius norms, denoting the last by $\|\cdot\|_F$. Upper bounds on norm derivatives use upper right derivatives.
Primes refer to normalized time, allowing translations of its origin. Write $\widehat v=v/|v|$ for $v\ne0$. Identify teacher coordinates with $\mathbb R^k$ in the given basis and use $e_j$ also for the corresponding coordinate vector. Adding a scalar to a square matrix means adding that multiple of the identity. Constants $C,c'>0$ in estimates may vary. The coefficient $c=b-\delta$ is fixed. Equation numbers without a source refer to this proof.

For $L\le(\log k)^{.8}$ use Ptl since $(\log k)^{.8}=o(\log k/\log\log k)$. On its deterministic interval Ptl (15), (20), the bound on $|Re_j|$ at the end of “Closing the matrix and angle tests”, and Ptl (29) give $e_j^TC_z e_j=1+O(1/\log k)+O(k^{-.11})$ uniformly. A direction in the larger caps contributes at least $(1-2k^{-.2})^2$ times its mass to this diagonal entry. Together with the lower bound of Ptl this gives both cap bounds, since $1/\log k=O(1/\sqrt L)$ here. The upper loss estimate of Ptl applies for all subsequent times. The restart verification below supplies the width condition used in that proof.

For the rest of the proof take $L\ge(\log k)^{.8}$ and initially $(\log L)^2=o(\log k)$. Fix $0<\varepsilon<.05$. Constants may depend on this tolerance. Define
$$
 \lambda=L^{-1},\quad J=\log L,\quad H=\eta=\lambda J,\quad
 B_*=\min\{J,(\log k/J^2)^{1/8}\},\qquad \rho_1=HB_*,\quad \rho_2=HB_*^3 .
$$
Then $B_*\to\infty$, $W=O(\lambda^{-2.25})$ and $W^C=k^{o(1)}$ for every fixed $C$. We reserve $q=D_m/k$ for the initial comparison.

## Width through restart

In both ranges, including the fixed tolerance range with $c_\epsilon\le1$, $D_m=\sqrt{k/L}=k^{1/2-o(1)}$ and $\log d\sim D_m/P$, so $d$ exceeds every fixed power of $k$ and $d\ge2k$ eventually. We use the uniform continuum in R up to $t_b$. Write $S$ in this paragraph for its mass, $h$ for its even field as in I (2), and $A_0=1+|S-k|+S/k$.
In [I](PROOF.md) before (16), $n=k$ here, and the negative
Hessian upper bound can be taken to be $100 A_0$.
Indeed the normalized continuum covariance has norm at most $1/k$ by symmetry. Thus $|h|\le A_0$ by the covariance bound and $K_{\rm hi}(y)+y^2/2\le y^2$, the gradient costs
$2(1+S/k)$, and for the spherical Hessian use the at most
six units of teacher projected curvature from I and
$2(1+S/k)$ for the spherical correction. The log mass
error after I (19) is at most $4(1+S/k)$. Above $4k$
the scalar inequality gives $(\log S)'\le-2S$ for large $k$.
Thus $\int S\le4kt_b+\log_+(S_0/k)$ and integration of
$(|\log(S/k)|)'\le-4|S-k|+4(1+S/k)$ gives
$I=\int A_0\le 20(B+2)\log d$.
The density is at most $S_0 e^{4I}$, so for the sampled product discrepancy $N$ of R, I (18) with
the odd feature and Markov give
$N(t_b)^2+\int N^2\le d^4 e^{8I}m^{-9/10}$ with high
probability. Intersect with the event of initial real mass at most $2S_0$ from I after (18). Loss decrease then bounds the real Frobenius norm by $O_B(\sqrt d)$, and the sampled norm is bounded by the real norm plus the joint distance. In R (1) stop the joint distance at $d^{-3}$,
making the nonlinear coefficient in its squared derivative
at most one for large $d$ since the real norm is $O_B(\sqrt d)$.
Its linear rate including that one is at most $201 A_0$.
Consequently the distance is at most $d^4 e^{110I}m^{-9/20}$.
The individual relative rate from curvature and field is
at most $102 A_0$, and the extra forcing coefficient has
integral at most $d^7 e^{110I}m^{-9/20}$ by R (1) and
the Cauchy-Schwarz inequality, with the real norm bound in place of
$\sqrt k$. The additional coefficient has integral $o(1)$, so Gronwall bounds the maximum relative error by
$2d^7e^{212I}m^{-9/20}$. Indeed $7+4240(B+2)<P/4$ for the numerical choice. These bounds exclude the distance stop and give joint and relative errors at most $m^{-1/5}$ in sum. For the alternative width use R directly through restart. The sampled mass differs from the continuum mass by at most $N(t_b)$ by the even mean. Thus II (10) and the mass estimate in its proof give real mass $O(k)$ at restart, and loss decrease gives the same order subsequently as in Ptl after (5). In Ptl the width restriction is used for this coupling and the scales in “Scales and equations”. Its order of constants allows the stated widths once these bounds hold.

## Assignment of the rows

Use the construction of Ptl through the continuation to $t_i$. We give the data and the range checks. Realize the initial rows as $\sqrt{S_0 \mathcal U_i/m}\,\theta_i$ with independent uniform directions and independent multipliers $\mathcal U_i\sim\chi_d^2/d$. In any sampled continuum use the same labels with evolving density multiplied by $\mathcal U_i/m$. Denote the length of the teacher projection of a direction by $p_T$, its normalized teacher part by $v$ and original values by a superscript $0$. The coordinate scores are $s_j=k(v_j^0)^2/2$ and the leading score is $s=\max_j s_j$. Ties have probability zero.

Restart at $t_b$. The background consists of labels satisfying
$$
 p_T^0/\sqrt{k/d}\in[1/2,2],\qquad s\le\eta_b D_m,\qquad
 \sum_{j\in I}(v_j^0)^2\ge c_5\quad (|I|\ge k/2),
$$
with small fixed $\eta_b,c_5$ of II (11). Evolve this restriction of the uniform continuum alone, retaining the original weights. Write $\bar\ell,\bar b,\bar c$ for its mean variable, common teacher second moment and per-coordinate complement moment. Use the fixed $\lambda_b$ of Ptl under “Tail comparison and capture”, chosen after $\eta_b$ and the saving there. In time from restart put
$$
 t_s=T_c-\lambda_b D_m/(4\beta),\qquad t_i=T_c-C_iW .
$$
Keep as group $j$ the nonbackground rows first reaching $(u_i^Te_j)^2\ge.99$ by $t_s-\eta_b D_m/(32\beta)$ on that axis, recording the sign $\sigma_i$. The remaining nonbackground rows are called omitted. They continue in the real flow. Groups and signs remain fixed. Let $a_j$ be the sum of group $j$ masses, $M=\sum_j a_j$, and $m_o$ the omitted mass.

Here $D_m=k^{1/2-o(1)}$, $qD_m=1/L$, $k\log(2k)=o((\log d)^3)$, $W=o(D_m)$ and $k^{3/4}\gg D_m$. Both cutoffs in II equal $D_m$ eventually. Through $100k/D_m$ the estimates of Ptl (6) hold, with density comparable to $k$. Use the events in Ptl under “Original sample events” for bin masses, projections, multipliers and the sampled background, with $D=D_m$. In particular the original projections have relative error at most $k^{-1/8}$ and each unit tail bin starting at an integer $x$ has restart mass at most $k^C e^{-x}$. The projection, subset and multiplier exclusions cost $O(m(e^{-c'd}+e^{-c'k^{3/4}}))=o(1)$, and the coordinate tail gives the score cutoff $D_m+C\log k$ with failure $O(k^{1-C})$. The bin bound fails with probability $O((D_m+1)k^{-3})$ by the Markov argument there. The time mesh for the sampled output has log size $O(D_m+\log k)$, within the bounded differences bound in Ptl. Before $t_s$ the comparison exponent costs $O(\log k+qt_s)=O(\log k)$. In Ptl (8) rounding score bins costs $O(1+L)$ and extending to the maximum costs $O(W)$, since $s+6\beta k/s$ is decreasing on the tail with derivative $O(1+L)$ in modulus. The upper bound on the tail mass through $t_s$ is
$$
 e^{-\eta_bD_m+O(\log k)}+e^{-\lambda_bD_m+O(W)} .
$$
This improves the tail test $e^{-.95\lambda_b D_m}$. Under this test Ptl (5) improves the distance and relative tests $k^{-10},k^{-2}$ and gives field and angular errors at most $e^{-.9\lambda_b D_m}$. The saving outside the caps in Ptl (8) gives omitted mass at most $e^{-(\lambda_b+\kappa_b)D_m}$ at $t_s$ with $4\lambda_b<\kappa_b<\eta_b/1600$, as at the end of that subsection. In the continuation use the tests $k^{-40},k^{-20},k^{-18}$ on tail mass, distance and relative error in Ptl under “Initial data for the remaining interval”. From $t_s$ to $t_i$ the integrated comparison coefficients are $O(qD_m)$ and the log gain on groups is $4\beta(t_i-t_s)+O(1)$. Choose the fixed strip width below before taking $C_i$ large enough that $4\beta C_i>C+41$ for the following bound. The exponent for the total tail then has upper bound $(C-4\beta C_i)W+O(1)$ with $C$ independent of $C_i$.

Reset time to zero at $t_b+t_i$. On an event of probability $1-o(1)$ we have
$$
 M(0)\le k^{-40},\quad m_o(0)\le e^{-c_0D_m},\quad
 \max_{\rm groups}|u_i-\sigma_i e_j|\le k^{-15}
$$
for a fixed $c_0>0$. The background Frobenius and maximum relative errors from the sampled prescription, $|b_{\rm tr}-b_0|$ and $|\omega|$ are at most $k^{-14}$. These estimates use Ptl through the paragraph preceding its (10), with the scale checks above.

## A common clock for the groups

Take a strip $|s-s_c|\le A_0\log k$, $s_c=D_m-\tfrac12\log D_m$, with a new large fixed $A_0$ covering the upper sample cutoff. Every strip row is grouped on its original leading axis with its original sign by Ptl (7) and the travel estimate preceding Ptl (9). Indeed the travel time to a fixed small square $x_0$ is $3k/(2s)+O(\log k+L)$ and $t_s-3k/(2s)=(1-\lambda_b)D_m/(4\beta)+O(W)$. We prove uniformly for these rows
that the log mass at zero is
$$
 -2\delta t_*+6\beta k(1/s_c-1/s)+O(1).                         \tag{1}
$$
Here $t_*$ is deterministic and common to the strip. To compute it, temporarily use time from restart, so that the mass in (1) is evaluated at $t_i$. For a strip row put $z=v_j^2$ and let $T_j$ be its first time at $z=x_0$. Up to $T_j$,
$$
 \sum_{l\ne j}v_l^4=(1-z)^2(3+O(k^{-.09}))/k .
$$
sphere law and the centred $2h$ moments $O_h(k^h)$ of sums of
squares and fourth powers of independent normals, taking $h$
large against the polynomial expected strip count. In fact a deviation of $k^{.9}$ in either sum has probability $O_h(k^{-.8h})$, and the expected strip count is $O(k^{A_0+1})$. The other
squares are $O(\log k/k)$ by the conditional sphere tail and the same union bound. At restart II (10) gives relative errors $O(q)$ in the prescribed normalized teacher coordinates. The real coupling adds an absolute $O(m^{-1/5})$. Up to $T_j$ the other squares stay $O(\log k/k)$ as in the argument before Ptl (9). For $l\ne j$ put $\widetilde v_l=v_l/\sqrt{1-z}$. By Ptl (7) the common rate cancels on normalizing this vector. Each remaining multiplicative rate differs from its weighted mean by $O(\log k/k)$, with additive error $O(e^{-.9\lambda_bD_m})$ since $1-z\ge1-x_0$. Variation of constants therefore changes the initial normalized entries by relative $O(q+\log k/D_m)$ plus exponentially small absolute errors, proving the fourth moment estimate.

In this calculation $u$ denotes the test direction and $w$ a direction in the restricted continuum. For $V(u)=\int K_{\rm hi}(u\cdot w)\,d\mu_{\rm bg}(w)$ as defined after Ptl (6), with current background mass measure $\mu_{\rm bg}$, the contribution to $\partial_j V(u)/u_j$ from the cubic term of $K_{\rm hi}'(y)=\arcsin y-y$
is
$\tfrac12\int w_j^2(u\cdot w)^2-\tfrac13 u_j^2\int w_j^4$
with mass weights. The first term is independent of $j$ up to $O(u_j^2/k)$
by signs, permutations and II's mixed fourth moments. The
remainder costs $O(q/k)$ by pairing the $j$ sign as in II (5).
Indeed rotate the test complement onto one coordinate, discard
source modulus there above $d^{-1/4}$ at exponentially small
cost by sphere tails. Conditional sign variance is $O(q)$,
so the fourth sign moment is at most $Cq$ times the second,
whose integral with $w_j^2$ is $O(1/k)$. This uses the
$O(y^4)$ derivative of the remainder for paired arguments
below $1/2$ in modulus. The other signs cost $O(k e^{-c'/q})$
by the sign tail and II's bounded paired quotient.

Thus for $F_z(z)=2z(1-z)K_{\rm hi}'(\sqrt z)/\sqrt z$, with $p_T$ the
teacher projection length, retain the student quotients $V_l^*=\partial_lV(u)/u_l$ in Ptl (7). With $F_0(y)=K_{\rm hi}'(y)/y$ extended at zero, II (4) gives
$$
 \frac{z'}{2z}=(1-z)F_0(p_T\sqrt z)-\sum_{l\ne j}v_l^2 F_0(p_T v_l)
       - V_j^*+\sum_l v_l^2 V_l^*+O(e^{-.9\lambda_b D_m}/\sqrt z).
$$
The contribution from the other teacher entries inside the weighted average is $p_T^2(1-z)^2(3+O(k^{-.09}))/(6k)$ by $K_{\rm hi}'(w)/w=w^2/6+O(w^4)$. The common student term cancels, leaving $O((z+q)/k)$ before division by $(1-z)K_{\rm hi}'(\sqrt z)/\sqrt z$. Hence
$$
 z'/F_z=p_T^2-3/(kz)+O\left((1-p_T^2)z+
 (1-p_T^2+z+k^{-.09}+q)/(kz)\right).
$$
The errors integrate to $O(1)$ by the odds estimate before Ptl (9),
$z\gtrsim q$, $T_j=O(1/q)$ to $x_0$, and $Lk^{-.09}=o(1)$.
Integrating $z'/z^3$ with
$3z'/z^2=1+O(z+1-p_T^2+1/(kz))$ gives
$\int_0^{T_j}1/(kz)=3/(2kz(0)^2)+O(1)=3k/(8s_c^2)+O(1)$
(using restart as origin just here), since $L\log k/D_m=o(1)$.
In the preceding integration the error from $1/(kz)$ in $3z'/z^2$ costs $O(L/D_m)$, and $z+1-p_T^2$ costs $O((\log k)/D_m)$ after multiplication by $1/(kz)$. The odds comparison before Ptl (9) gives $\int_0^{T_j}(1-p_T^2)=\int_0^{3k/(2D_m)} y_c+O(1)$ with the deterministic $y_c$ there. Since $1/F_z=3/z^2+33/(20z)+O(1)$ as in the argument before Ptl (9), integration gives
$$
 T_j=\frac{3k}{2s}+\frac{33}{20}\log\frac{k}{2D_m}
       +\int_0^{3k/(2D_m)} y_c(t)\,dt+\frac{9k}{8s_c^2}+O(1).
$$
The positive correction comes from moving $-3/(kz)$ to the other side. The restart error in $3/z(0)$ is $O(qk/s)=O(1)$. The log gain estimates before Ptl (9) have bounded errors since the prehit higher teacher integral is bounded and $q(t_s-T_j)=O(1)$. With $C_s$ the deterministic expression following Ptl (9), define
$$
 -2\delta t_*=C_s-4\beta\frac{9k}{8s_c^2}
               +4\beta(t_i-t_s)-6\beta k/s_c .
$$
The extra travel time costs $4\beta$ times its length in log mass. This proves (1), with $t_*=C_iW+O(W)$ where the error constant is independent of increasing $C_i$. By the bin sum following Ptl (10), the mass of grouped rows below the strip at zero is at most $\exp(-2\delta t_*-c'A_0L\log k)$. Indeed the difference of $s+6\beta k/s$ between the lower edge and $s_c$ is at least $c'A_0L\log k$ with room for $O(\log k+L)$, and the other tail bound has exponential slack in $D_m$.
Henceforth time zero is again $t_b+t_i$.

## Counts of predicted arrivals

Among all original draws, call $s$ a leading score on axis $j$ if $j$ is its maximizing coordinate. For each axis $j$ let $s_j^*$ be the largest leading score on that axis, and take the sign of the original coordinate attaining it as the winning sign. Call the axis close when a distinct leading score there lies within $C_*\lambda J$ of $s_j^*$, with $C_*$ fixed sufficiently large. The density of one coordinate score is bounded by $Cy^{-1/2}e^{-y}$ and comparable to this on $[1,3D_m]$ by II. Given a strip score, the other normalized coordinates are uniform on the sphere of dimension $k-2$. In particular the chance that another coordinate beats it is $o(1)$ uniformly there. By independence of draws the probability that any axis misses $[s_c-3\log\log k,s_c-3\log\log k+1]$ in leading scores is at most $k e^{-c'(\log k)^3}$. Simultaneously, in the bins $[s_c-n-1,s_c-n)$ meeting the strip, for all integers $n$ of either sign, each axis has at most $C(\log k)^2(1+e^n)$ hits by the binomial exponential bound of Ptl under “Original sample events”, since the mean per bin is at most $Ce^n$. Thus every maximum exists in the strip on our event.

Put
$$
 T(s)=t_*-\frac{6\beta}{2\delta}k(1/s_c-1/s),\qquad
 t_j=-\frac{\log a_j(0)}{2\delta}.
$$
Then $t_j=T(s_j^*)+O(J)$ on every axis. Indeed $|T'|\asymp L$ and counting the top two bins from the actual maximum costs at most $O(\log\log k)=O(J)$ in the mass logarithm. Deeper bins at distance at least $n-1$ have at most $C(\log k)^5 e^n$ terms and suppression $e^{-c'L(n-1)}$. The below-strip bound is negligible even at the all-axis lower cutoff. For rows of the given group outside the $C_*\lambda J$ neighbourhood the relative mass is at most $\lambda^{200}$ by the same sum, on increasing $C_*$. Indeed for rows in the first two bins but outside this neighbourhood the individual suppression is at most $C\exp(-c' C_*J)$ with a fixed positive rate $c'$, and $(\log k)^5\le\exp(6.25J)$. Count every group member from below the strip in the error, whatever its original leader. In particular on an axis which is not close the winning row has fraction at least $1-\lambda^{200}$. With at most two rows in the neighbourhood the time error is $O(1)$ by (1).

Define $u(t)=\min(1,\exp(s_c-T^{-1}(t)))$, extending the inverse by its endpoint values outside the image of the strip, and $u_+(t)=\max(u(t),\lambda^{40})$. This scalar $u$ is nondecreasing and $|(\log u)'|\le C\lambda$ almost everywhere. Fix a large $C_\varepsilon$ and put $t_e=t_*+C_\varepsilon L$. Uniformly for $0\le t\le t_e+L$ the fraction of $t_j$ in any unit interval starting at $t$ is at most $Cu_+(t)\lambda$, and the fraction of all axes that are close and have $t_j$ there is at most $Cu_+(t)\lambda^2J$. The cumulative fraction with $t_j\le t$ is comparable to $u(t)$ for $u(t)\ge\lambda^{40}$ and at most $C\lambda^{40}$ earlier.

To prove the local assertions use a deterministic unit grid relative to $t_*$. Cover arbitrary unit intervals by two cells. Enlarge cells by fixed margins covering the bounded time error in the case of at most two nearby scores. With at most two rows in the neighbourhood a leading score must lie in a specified interval of width $O(\lambda)$ and on a close axis a distinct one in a surrounding interval of width $O(\lambda J)$. Otherwise at least three scores lie in a specified interval of width $O(\lambda J)$ by the coarse time error. The intervals are obtained by inverting $T$ on the enlarged cells, allowing $O(J)$ time error for the third test. The expected counts per axis of single hits, ordered pairs and triples are bounded by
$$
 Cu_+\lambda,\qquad Cu_+^2\lambda^2 J,\qquad Cu_+^3\lambda^3 J^3,
$$
respectively, by independence across labels and the density bound. Here the inverse is at least $s_c-O_\varepsilon(1)$ and changes by $O(\lambda J)$ under the time enlargements. Empty cells beyond the possible range can be dropped.

For each of these three tests count the axes where the indicated configuration exists. The indicators have nonpositive pairwise covariance. Condition on the number of draws leading on the first axis in its full specified interval. Given this number the marks inside it are independent of the remaining draws. The first event has increasing conditional probability in this count, the second decreasing, since a draw has just one leader. This proves the covariance assertion. Chebyshev gives additive error $k^{-.2}$ in fractions with failure $O(k^{-.6})$ per test, sufficient over $O(1+W)$ grid cells. This error is negligible compared with the displayed bounds. For the cumulative lower and upper tests shift the cell endpoints by $-CJ$ and $+CJ$ respectively. Each test uses a leading hit above the inverse threshold, with probability $1-(1-p_{\rm hit})^m$ where $mp_{\rm hit}\asymp\exp(s_c-T^{-1}(t))$ in the relevant range. Only thresholds with $u(t)\ge\lambda^{40}$ are needed, since monotonicity bounds all earlier counts by the one at equality. These thresholds are inside the strip with room for the shifts, which change log intensities by $O(\lambda J)$. The same variance bound gives the cumulative estimates. These tests are made on the original draws, before intersecting with any other events.

Choose $C_\varepsilon$ large enough that by $t_*+(C_\varepsilon-1)L$ the cumulative fraction exceeds $1-\varepsilon/3$ by the miss probability $(1-p_{\rm hit})^m\le\exp(-mp_{\rm hit})$ and concentration. Indeed the inverse there is $s_c-2(C_\varepsilon-1)/3+o(1)$ and the intensity grows without bound as the fixed choice of $C_\varepsilon$ increases. In sums of future weights decaying at any fixed positive exponential rate from $t\le t_e$, the fraction beyond $t_e+L$ contributes less than any fixed power of $\lambda$. Since $J=o(\log k)$, $t_0=T(s_c+20J)$ is positive with the previous choice of $C_i$, and $u(t_0)=\lambda^{20}$. Then $t_e-t_0=O(LJ)$ and $t_e=O(W)$.
The clock, strip and grid are deterministic. The events just constructed concern scores only. The estimates on the actual $t_j$ then follow pathwise on intersection with the comparison events.

## Reference arrays and first contacts

Stop successfully at $M=(1-\varepsilon)k$. Work through first contact with this level, $t_e$ or any test below, including the operator tests specified later. Use the background prescription $Y^0$ sampled at $t_i$. Scale it by $A_f$ diagonal in the teacher coordinates and scalar on their complement, with $A_f(0)=I$. Let $b_j,c_o$ be the corresponding scaled **continuum** moments per teacher and per complement coordinate. Define
$$
 X_j=a_j+b_j,\quad E_j=X_j-1,\quad E=\operatorname{diag}(E_j),\qquad
 E_f=\operatorname{diag}(E,c_o I),\qquad R_f=C_z-P_T-E_f .
$$
Use $A_f'=(\ell I-E_f)A_f$, so $b_j'=2(\ell-E_j)b_j$ and $c_o'=2(\ell-c_o)c_o$. These positive scalar equations continue on every bounded real trajectory by their negative quadratic terms. Define $Y_f,U,N_f$ by
$$
 \begin{array}{c|ccc}
 &Y_f&U&N_f\\ \hline
 \text{background}&A_fY^0&Z-Y_f&0\\
 i\text{ in group }j&|z_i|\sigma_i e_j&|z_i|x_i&z_i-(Y_f)_i-(U)_i
 \end{array}
 \qquad x_i=(I-e_je_j^T)u_i .
$$
Extend these arrays by zero on omitted labels. On background set $w_i=|Y_i^0|^2$, $y_i=Y_i^0/\sqrt{w_i}$ and $d_i=|z_i-(Y_f)_i|/\sqrt{w_i}$. Let $Q_j$ keep group $j$, project the background orthogonally onto $(Y^0)^Te_j$, and kill all other labels. Set
$$
 J_0=\|U\|_F,\quad h_4^4=\sum_{\rm bg} w_i d_i^4,\quad
 l_j^2=|U^Te_j|^2+\|UQ_j\|_F^2,\quad l=\max_j l_j,\quad
 \alpha=\max_{\rm groups}|x_i|,\quad F=k^{-.04}.
$$
Require original hemispheres and
$$
 \begin{gathered}
 -.05\le\ell\le10F,\qquad .9\le X_j\le1+\delta a_j+16F,\qquad
 b_j+ga_j\le g+16F,\qquad b_j\ge W^{-10},\\
 \|C_z\|\le K_0,\quad\sqrt k|\omega|\le K_1,\quad
 m_o\le e^{-c_0D_m/2},\quad J_0\le k^{.01},\quad
 h_4\le k^{-.14},\quad l\le k^{-.13},\quad \alpha\le k^{-.10}.
 \end{gathered}
$$
The initial estimates give strict inequalities for sufficiently large $K_0,K_1$, using $l\le\sqrt2 J_0$ and the sampling estimates below.

## Basic estimates on the stopped interval

The scalar bounds give $a_j\le1+16F/g$, $E_j\le\delta\min(a_j,1-a_j)+16F\le.08$. Since $b_j(0)=1+O(q)$ and $FW=o(1)$, the scales are at most two and $(d-k)c_o=O(kq)$. By $b_j\ge W^{-10}$ each teacher scale is at least a constant times $W^{-5}$. Since the teacher projection is bounded below by Ptl (6), each background ratio $|A_fy_i|$ is at least $c'W^{-5}$. Apply Ptl (13), (14) with these scales. The covariance and trace errors there and all three reversal sums are exponentially small uniformly in the scales, by the mesh in that proof. Write $\xi=e^{-c'D_m}$ with $c'$ small enough to include omission errors and polynomial multiples.

For $a=2,3,p_m,3p_m$, $p_m=\lceil W^2\rceil$, uniformly on unit vectors $w$,
$$
 \sum_{\rm bg}w_i(w^T y_i)^{2a}\le k(Ca/k)^a .
$$
In the continuum expand in signs. Only even multiplicities remain, so on the teacher space each monomial is bounded by its sphere counterpart times $C^{2a}$ by Ptl (6), with density at most $Ck$. The sphere moment is $\prod_{i=1}^a\frac{2i-1}{k+2i-2}$. The complement uses rotation invariance in dimension $d-k$. Combine the two estimates using $|x+y|^{2a}\le 2^{2a-1}(|x|^{2a}+|y|^{2a})$. Concentrate the sampled tensors before testing, as in Ptl (13), since $|y_i^{\otimes 2a}|=1$ and $p_m\log k=o(D_m)$. Thus the estimates include arbitrary sample-dependent directions.

By Ptl (15), (16), (20) and the label projection identities in Ptl before (20),
$$
 \begin{aligned}
 R_f&=UY_f^T+Y_fU^T+UU^T+R_N,\\
 \|R_N\|&\le C\alpha^2+\xi,\qquad \|R_N\|_F\le C\alpha J_0+\xi,\qquad
 \|R_f\|_F\le C J_0+\xi,\quad |R_f e_j|\le C(l_j+\alpha^2)+\xi,\\
 \sum_j E_j&=-\ell/2-(d-k)c_o+O(\sqrt k J_0+\xi),\\
 Q_jY_f^Te_j&=Y_f^Te_j,\qquad Y_fQ_j=e_je_j^TY_f+O_F(\xi).
 \end{aligned}
$$
Here $O_F$ denotes a Frobenius estimate. Ptl (17) holds with factor $CW^{30}$ by the length bound. In particular for any source list $(s_l,\nu_l)$ of mass $O(k)$ and bounded covariance the double sum
$$
 \sum_{i\in{\rm bg},l}r_i s_l(u_i^T\nu_l)^6
 \le CW^{30}(k^{-1}+h_4^4)
$$
is $O(k^{-.54})$, and the same bound holds for one unit source. Indeed good rows with $d_i\le|A_fy_i|/2$ use the sixth moment and the increment bound $CW^{30}d_i^6$ by covariance, while on the other rows $r_i\le Cw_i d_i^2\le CW^{10}w_i d_i^4$. By Ptl (3) and the estimate before Ptl (17) this gives $O(k^{-.27})$ in Frobenius norm for higher velocities involving background in either order and per radius for the field and velocity from background at a single test.

Put $Y_j=1-a_j$. For $i$ in group $j$, the proofs of Ptl (18), (19) with the preceding sixth moment bounds give
$$
 \begin{aligned}
 \tfrac12(\log r_i)'&=\ell-E_j+\delta Y_j+O(k^{-.1}),\\
 T_i^{\rm hi}&=|z_i|\big[-cY_j u_i+
 b\sigma_i(e_j-\sum_{l\in j}\sigma_l r_l u_l)\big]+T_i^{\rm err},
 \qquad \|[T_i^{\rm err}]\|\le C(\alpha+k^{-.27}).
 \end{aligned}
$$
The same half log speed estimate holds for $a_j$. The mean equation Ptl (26) reads
$$
 \ell'=-4\left[S\ell-\sum E_j-\sum E_j^2+
                \delta\sum a_jY_j+o(kF^2)\right].
$$
The errors fit since $\sqrt k J_0+k\alpha+\sqrt k=o(kF^2)$. Thus the inward scalar derivatives in Ptl under “Closing the scalar tests” apply to all its common faces. They use just the displayed trace and mean equations, $(d-k)c_o=O(kq)$, $q=o(F^2)$ and the half log errors $o(F)$. In particular at the upper mean face the bracket exceeds $3kF$ and at the lower it is negative since $\delta/4<.036$.

As $|p_z|\le C(1+K_1)(1+W)/\sqrt k$, the covariance test following Ptl (19) gives at a largest eigenvalue $\Lambda=K_0$ a half derivative at most $(1-\Lambda)\Lambda+C\sqrt\Lambda+o(1)$ with absolute $C$. Choose $K_0$ large. Then $|\mathcal F|\le C(K_0)\sqrt k$ by the bounded even fields and velocity operator norms, so the odd equation excludes contact for sufficiently large $K_1$. Bounded log speeds exclude the omission face by $W=o(D_m)$.

The norm $\|Z^T(I-P_T)\|$ is $O(k^{-.26})$. Indeed for
fixed unit $v$ perpendicular to teachers, test
$|Z^Tv|^2+(v^T Q)^2/4$.
In the half derivative the common odd term combines with
$Q'=4\omega$ to give
$-(v^T\omega)v^T(p_z-Q)=-\mu^2(v^T\omega)^2$.
The quadratic part gives $\ell |Z^Tv|^2-|C_zv|^2$.
In Ptl (19) the leading teacher term vanishes, the block mean
is nonpositive, student coefficient errors multiply on the
right with norm $O(\alpha)$ by the weighted Schur proof,
and the scalar upper rate is $O(F+\alpha)$. All ambient teacher terms vanish against $v$, including coefficient errors. For student errors the right multiplier acts on $Z^Tv$, so their cost is $O(\alpha)|Z^Tv|^2$.
The diagonal odd rate is at most $|\omega|$. Background and
omitted costs are $O(k^{-.27})|Z^Tv|$. Integrate the square
root from $O(k^{-14})$ and take the supremum. The initial bound follows from $c_o(0)=O(kq/(d-k))$, covariance sampling, the background Frobenius error and $M(0)+m_o(0)=O(k^{-40})$. The integrated upper rate is $O(W(F+\alpha+k^{-1/2}))=o(1)$ using the stops.

## Scalar estimates by age

Until first hitting $.1$, Ptl (27) gives
$\log a_j=2\delta(t-t_j)+O(1)$ and the inequality $a_j\ge.1$ persists after the hit. Indeed the prehit half log speed is at least $-.05+.8\delta-16F-O(k^{-.1})>.05$. This bounds the prehit integral of $a_j$ by one. Subtract the log speed of $b_j$, which stays in $[.8,2]$ before the hit, to obtain the stated formula.
At age $v$ after hitting,
$$
 (\log(b_j/a_j^{1/g}))'=2\delta(\ell-b_j)/g+O(k^{-.1}),
 \qquad b_j\le C/(1+v).
$$
For the provisional lower bound let $R_0=\exp((2\delta/g)\int_0^t\ell)$.
Ptl (28) gives $b_j\gtrsim R_0/(1+t)$
by starting the reciprocal formula at the hit and multiplying numerator and denominator by $R_0$ at the hit. The denominator is $O(1+t)$ since $R_0\le2$ and $Wk^{-.1}=o(1)$. Before the hit use $b_j\ge.8$ directly.
By the trace formula the geometric mean of the $b_j$ is
comparable to $R_0^{(g/\delta)(1+1/(2k))}$, since
$W(q+k^{.01}/\sqrt k)=o(1)$. Thus $R_0^{(1+g/(2k))/\delta}\gtrsim(1+t)^{-1}$, so $R_0\gtrsim(1+t)^{-\delta}$
and the provisional face is excluded.

A hit means first reaching $.1$ and its time is $t_j+O(1)$ whenever reached. While unhit a group has $t_j\ge t-O(1)$ and $a_j\le C\exp(2\delta(t-t_j))$.
Before $t_0$, $M/k=O(\lambda^{20})$ by the counts and prehit
exponential estimate (use monotonicity of $u$ and
$|(\log u)'|\le C\lambda$). From $t_0$ onwards $M/k\asymp u$ by counting predictions up to $t-C$ for a lower bound and up to $t+C$ plus the weighted future tail for the upper bound. Here $C$ exceeds the hit time error, so the first set has hit and each contributes at least $.1$. The shifts change $u$ by factors $1+O(\lambda)$,
and $t_e-t_0=O(LJ)$. In this interval
$$
 |\ell|\le C H,\qquad
 .11a_jY_j-CH\le E_j\le\delta\min(a_j,Y_j)+16F,\quad
 Y_j=1-a_j,\qquad
 Y_j+CH\asymp (1+v)^{-1}+H                                      \tag{2}
$$
after hits for the last assertion, with sufficiently large
constant on the left. Before $t_0$ the first two estimates
hold with $\lambda^{20}$ replacing $H$.
For the mean estimate use the following argument. In the lower mean test only
$\delta\sum a_jY_j/k+o(F)$ can force $-\ell$ by the trace
identity, dropping the favourable square term. With
$H_*=\sup_{s\le t}(-\ell(s))_+$, the equation
$a_j'=2a_j(\ell+gY_j-b_j+O(k^{-.1}))$
gives $Y_j\le H_*/g+C/(1+v)$ by integrating on the last
half of the age. The excess over $H_*/g$ has damping rate $2ga_j\ge.2g$ and forcing $O((1+v)^{-1}+k^{-.1})$ there, with $k^{-.1}=o(1/(1+v))$. Sum by unit age bins using the counts,
including exponentially small prehit masses and the earlier
$O(\lambda^{20})$ fraction. This gives
$H_*\le(\delta/g)(1+o(1))H_*+C\lambda J$
by scalar mean damping. More explicitly the contribution of the last half-age transient sums to at most $C\lambda\sum_{a\le O(W)}(1+a)^{-1}=O(H)$, and the unhit contribution is $O(\lambda)$ by the exponential estimate. The coefficient $\delta/g$ uses $\sum a_j\le k$ for the term $a_jH_*/g$, and $S/k=1+O(1/k)$ in the damping. The initial $|\ell|$ is $O(q+k^{-13})$. Before $t_0$ use just $M/k$.
The lower $E_j$ bound follows from
$E_j'/2=(1+E_j)(\ell-E_j)+\delta a_jY_j+O(k^{-.1})$.
First obtain $E_j\ge-CH$ by scalar comparison, then subtract $.11(a_jY_j)'/2$,
at most $.11\delta a_jY_j+O(H)$ for $a_j\le1/2$ and
$O(H)$ above by the upper barrier. Use
$.11(1.08+\delta)<\delta$. At the initial time $E_j=O(q+k^{-40})$ and $a_j\le k^{-40}$. These comparisons work with the smaller error up to $t_0$ and with $H$ on the whole interval. Finally $b_j\gtrsim1/(1+v)$
for $v\le 1/H$ by the reciprocal formula over that age,
and $b_j\le gY_j+16F$. This proves (2).

## Equations in teacher space

Let $B_g$ have disjoint unit columns with entries
$\sigma_i\sqrt{r_i/a_j}$ on group $j$ of assigned signs $\sigma_i$.
Use
$$
 A=\operatorname{diag}\sqrt{a_j},\quad Y=I-A^2,\quad
 \mathcal C=bI-\delta Y,\quad H_d=(bI-2\delta Y)A,\quad
 R=\mathsf P R_f\mathsf P^T,\quad D=\mathsf P Z B_g-A,\quad V=\mathsf P Z\Pi,\quad
 \Pi=I_{\rm groups}-B_g B_g^T .
$$
Here $I_{\rm groups}$ is the diagonal projection onto grouped labels. Let $Y_L,E_L$ repeat the diagonal entries of $Y,E$ on grouped labels, zero elsewhere.
From here on write $s$ for the vector of all lengths $|z_i|$ divided by $\sqrt k$,
$f=B_g^Ts$, $d_s=\Pi s$, $p=|f|^2$, $h=1-p\ge\varepsilon$,
$\Omega=\sqrt k\mathsf P\omega$. Use $T$ below for a matrix distinct from the scalar prediction function $T(s)$. Write $\mathrm{sym}$ for averaging
with transpose. Up to operator errors $O(k^{-.08})$,
$$
\begin{aligned}
 D'&=(\ell-E-R)D-RA-D\mathcal C-\Omega f^T,\\
 V'&=(\ell-E-R)V-cVY_L-\Omega d_s^T,\\
 R'/2&=(\ell-1)R-ER-RE-R^2-\mathrm{sym}(D H_d)
               -D\mathcal C D^T-cVY_LV^T .
\end{aligned} \tag{3}
$$
Indeed $B_g'=O(k^{-.1})$ by the within-group speed errors.
Each column derivative has entries equal to the column entries times differences of half log speeds, with disjoint supports, so $\|\Pi'\|=O(k^{-.1})$ too. The higher velocity on groups in Ptl (19) is
$[\delta AY-D\mathcal C]B_g^T-cVY_L$ to this accuracy, since $cY+bA^2=\mathcal C$.
Multiply by $B_g,\Pi$ or by $(\mathsf P Z)^T$ and symmetrize,
subtracting $A'$ or $E'/2$ in the relevant equations.
In the covariance equation the even quadratic term is $(\ell I-E-R)(I+E+R)$ up to the complement error. Subtracting $E'/2$ cancels $(\ell I-E)(I+E)$ and the diagonal higher term $\delta A^2Y$. The cross term is $\mathrm{sym}(D(\delta Y-\mathcal C)A)=-\mathrm{sym}(DH_d)$. The common odd force pairs with $p_z$ in the covariance and
the complement error is covered above. The diagonal odd multiplier costs $O(|\omega|)$ and the complement block in the quadratic product costs $O(k^{-.52})$. Always
$I+E+R\succeq(A+D)(A+D)^T+VV^T$.

Since $p+|d_s|^2=M/k$, the following bounds ensure $p>0$ from $t_0$ onwards. On this interval put $n=f/\sqrt p$, $N=nn^T$, $Q_n=I-N$.
The clock implies
$$
 p\asymp u,\quad |p'|\le C Hp,\quad
 |d_s|^2\le C p\lambda J,\quad
 |(Y_L+CH I)d_s|\le C\sqrt p\,\lambda \sqrt J.                         \tag{4}
$$
Indeed within-group fractions vary by factors
$\exp(O(Wk^{-.1}))$ so $|d_s|^2$ counts at most the mass
fraction on close pairs plus $O(\lambda^{200})$.
In summing the pair counts use $\int_0^t u(s)\mathbf 1_{\{u(s)\ge\lambda^{40}\}}\,ds\le C_\varepsilon L u(t)$ by the inverse slope and the fixed endpoint. Each close axis contributes at most $a_j/k$, since $|d_s|^2=\sum_j (a_j/k)(1-(\sum_{i\in j}\sigma_i r_i/a_j)^2)$. The corresponding future sum uses the exponential prehit bound and the log slope of $u$. The earlier cumulative contribution is $O(\lambda^{40})$. This gives $|d_s|^2\le CuH$ and hence $p\asymp u$. In the weighted square use
$$
 C u(t)\lambda^2J\sum_{a\ge0}(1+a)^{-2}
   +C H^2u(t)\lambda J+O(\lambda^{40})
$$
from unit age bins and (2), with the same first bound for future bins by exponential decay. This gives the last bound of (4). The mass-weighted first moment of $|Y_j|+|E_j|$ divided by $k$ is $O(pH)$ by the single counts and (2), since $\log(2+W)=O(J)$. The group speeds give $|p'|\le CpH$ by differentiating $f_j=\sqrt{a_j/k}\sum_{i\in j}\sigma_i r_i/a_j$. In particular $p$ remains comparable to a nondecreasing function.

The odd equation gives, with a scalar $|\phi|\le CH$,
$$
 \Omega=-bDf+(A+D)(2\delta Y-E+\phi I)f
       +V[(\delta-c)Y_L-E_L+\phi I]d_s+O(k^{-.07}).                 \tag{5}
$$
To check it, $\mathsf P\mathcal F$ divided by $\sqrt k$ is the teacher projection of the sum of the
even raw velocity matrix against $s$ and the student matrix
against $s_i$ times the individual even half log speeds
(here $s_i=|z_i|/\sqrt k$).
The common left matrix on $Zs$ is negligible since $|Zs|=|p_z|/\sqrt k$. The second
list on groups uses $\ell-E_j+\delta Y_j$.
The common $\ell$ in the second list gives $\ell\mathsf P Zs$ after including the background and omissions, hence is negligible. The quadratic
scalar $u_i^T(C_z-P_T)u_i$ may be replaced in weighted
root mean square by a common $\phi$ to $O(k^{-.07})$.
The $R_f$ part costs $C J_0/\sqrt k$ by covariance.
Replacing the scaled scalars $|z_i|u_i^TE_f u_i$ by those
on $Y_f$ costs the same by Lipschitz continuity. For the
comparison background, conditional on the unordered teacher
magnitudes, the assignment to coordinates in the continuum
is uniform by permutation symmetry. For any bounded diagonal
weights the variance of their sum against these permuted
squares is at most $C\sum y_{ij}^4$ by sampling without
replacement, $y_i=Y_i^0/\sqrt{w_i}$. Its weighted average
is $O(1/k)$ after division by initial background mass, by Ptl (13) summed over the teacher axes. Apply this to numerator and denominator
of the scaled quotient. The unscaled teacher length squared
is $1+O(q)$ and the complement contributes $O(q)$ by II (11).
Thus take $\phi=\sum E_j b_j/\sum b_j$, since initial
teacher moments agree. Division loses at most powers of $W$,
and $|\phi|\le CH$ by (2), the age counts and
$\sum b_j\ge\varepsilon k/2$ by trace. These second-moment
estimates transfer uniformly by the tensor concentration in the proof of Ptl (13) and the covariance estimate before Ptl (14). Indeed the numerator minus $\phi$ times denominator has teacher part a bounded diagonal form with zero trace in the original coordinates of $y_i$, since $b_j(0)$ is common. The complement costs $O(q)$ pointwise. Testing the fourth tensor against the square of this form loses only $O(k)$ on the exponentially small sampling error.
The high background costs follow from the sixth moment estimate.
Now $\mathsf P Z_{\rm bg}s_{\rm bg}=-(A+D)f-Vd_s+O(k^{-.4})$.
The signed contribution from the higher velocity and the second list after removing the common $\ell$ is
$$
 (\delta AY-D\mathcal C )f+(A+D)(\delta Y-E)f
 =-bDf+(A+D)(2\delta Y-E)f .
$$
The transverse contribution is $V((\delta-c)Y_L-E_L)d_s$ and the remaining background multiple is $-\phi\mathsf P Z_{\rm bg}s_{\rm bg}$. This gives the right side of (5) for $\mathsf P\mathcal F/\sqrt k$. The displayed main
terms have bounded derivatives up to fixed powers of $W$
by (3), the scalar speeds, $B_g'$ and the formula for $\phi$.
The equation for $\Omega$ has forcing $k\mathsf P\mathcal F/\sqrt k$ after multiplication by $\mu^2$, and $k/(S+4)=1+O(k^{-1})$. All entries of the length vector have bounded log speeds, so $|s'|=O(1)$. Convolution at rate $(S+4)/\mu^2$ loses $k^{-1+o(1)}$,
the $3C_z$ term is negligible and the initial discrepancy
is negligible. This derivation works before $t_0$ too
(with $|\phi|\le CH$ by the early scalar bounds and $M/k=O(\lambda^{20})$).

## Rank one terms and the three correction vectors

Before $t_0$ use the unshifted tests $\|R\|\le r$,
$\|D\|\le d_r=r/(b-r)+.01r^2$, $r=\lambda^3$.
Here the odd stop gives $\|\Omega f^T\|=O(\lambda^{10})$,
and $\|V\|=O(W\lambda^{10})$ by (3), since
the left upper rate is $O(r+\lambda^{20})$ by (2), the right upper rate is $O(F)$ and $rW=o(1)$ with $W=O(\lambda^{-2.25})$.
In this paragraph the odd forcing is bounded using $|f|+|d_s|=O(\lambda^{10})$. The initial norms are $O(k^{-13})$ by the array estimates, since the total initial group mass is at most $k^{-40}$ and $\|R_f(0)\|_F\le CJ_0(0)+\xi$. The contacts for these tests are treated below.

For $0\le p\le1-\varepsilon$, define $x$ by
$$
 x^2/h-1=bh(1-x)/x,\qquad \sqrt h\le x\le1,\qquad
 \tau=1-x,\qquad \nu=x^2/h-1 .
$$
The left side increases and the right side decreases, with the endpoint inequalities in opposite directions. The root is unique and smooth, and $\tau=p/(2+b)+O(p^2)$ at zero. Thus $\tau\asymp\nu\asymp p$ and
$$
 \nu x=bh\tau,\qquad \nu(1+\nu)=bx\tau .
$$
From $t_0$ onwards use the decomposition
$$
 R=\nu N+vn^T+nv^T+G,\qquad
 D=-\tau N+q_s n^T+n z^T+T .                                      \tag{6}
$$
With zero data at $t_0$ solve the following auxiliary
system. Write $\mathscr D u=u'+K_d H u$ for a fixed sufficiently
large $K_d$. This damping is only in the comparison.
$$
\begin{aligned}
 \mathscr D v&=-2(I+E+\nu I)v-H_d z-b(2x-1)q_s
       -2\nu E n+\tau(H_d-bI)n-\nu n',\\
 \mathscr D z&=-(\mathcal C+\nu I)z-A v-\nu(A-I)n-\tau\delta Y n+\tau n',\\
 \mathscr D q_s&=-(E+bh I)q_s-xv+
         \tau E n-pA(2\delta Y-E)n+\tau n'.
\end{aligned} \tag{7}
$$
No orthogonal projection is used here. For any teacher vector $w$ put
$y(w)=w^T(Y+K H I)w$, $y_a(w)=w^T(A^2Y+K H I)w$
with $K$ fixed large for (2). Both forms are positive definite. In particular $E\succeq .11 A^2Y-CH I$ and $y_a(w)\le C y(w)$. In (7) and below $v,z$ denote vectors, separate from the scalar age and the earlier squared coordinate.
For each of $v,z,q_s$ (denoted $u_1$) we claim
$$
 |u_1|\le C\sqrt{\eta p},\quad
 |n^Tu_1|\le C\eta,\quad
 |w^Tu_1|\le C\sqrt{\eta y_a(w)}.                                 \tag{8}
$$
For $n'$ and $Mn$ with $M$ here denoting any of $Y,E,A-I,\mathcal C-bI,H_d-bI$
the same estimates hold with $\sqrt\eta$ in the first
bound. All these bounds hold for bounded diagonal multiples, with
absolute coordinate values in the inner product bounds. For example, the last bound controls $\sum_j|w_j(u_1)_j|$.

For the homogeneous triple at each coordinate
use weights $1,b,w_0$ on $v,z,q_s$ respectively. Up to the first hit of a small fixed $p_0$
take $w_0=b$ and subsequently take
$w_0=\sqrt{b^2(2x-1)^2+\epsilon_1^2 h^2}/x$ with fixed small
$\epsilon_1>0$. Writing $V_1,Z_1,Q_1$ for the three coordinate values, the half derivative of $V_1^2+bZ_1^2+w_0Q_1^2$ before artificial damping and the derivative of the weight is
$$
 \begin{aligned}
 &-2(1+E_j+\nu)V_1^2-b(\mathcal C_{jj}+\nu)Z_1^2-w_0(E_j+bh)Q_1^2\\
 &\qquad -2\sqrt{a_j}\mathcal C_{jj}V_1Z_1-(b(2x-1)+w_0x)V_1Q_1 .
 \end{aligned}
$$
Completing the $Z_1$ square costs at most
$a_j \mathcal C_{jj}^2/[b(\mathcal C_{jj}+\nu)]\le1+O(F)$ on $V_1^2$.
The $Q_1$ square costs at most
$(b(2x-1)+w_0 x)^2/(4w_0(bh-O(H)))$.
With $w_0=b$ this is $(3x-1)^2/(4h)+O(H)=1-(3/(2+b)-1)p+O(p^2+H)$.
For the other weight it is at most $x(2x-1)_+/h+C\epsilon_1+O_\varepsilon(H)$
by $\sqrt{a^2+d^2}\le |a|+d$ for $d\ge0$.
This has a fixed gap below one away from zero $p$, since
$h-x(2x-1)=(1-x)(x-bh^2/x)>0$.
The first completion in fact costs at most $1-Y_j+O(F)$.
Hence reserving a sufficiently small fraction
$c'(p+(Y_j)_+)$ of each damping still leaves that order
of damping on $v$, up to $O(H)$ errors. Dividing the
completion costs by one minus this fraction raises them
by at most $C c'(p+(Y_j)_+)$. Fix $p_0$ small enough for the expansion with $w_0=b$. After the switch $p$ stays bounded below
by a fixed constant by (4) and monotonicity of $u$. This lower bound is independent of $\epsilon_1$ and $K_d$, so choose $\epsilon_1$ small enough to preserve a fixed gap over this range. Derivatives
of weights cost $O(Hp)$. Thus choosing $K_d$ large gives
coordinate propagator bound
$C\exp(-c'\int (p+|Y_j|+H))$, with a fixed factor for
the possible switch.

For explicit summation put $m_j=\sqrt{a_j/(kp)}$.
We have $|n_j|\le m_j$ and
$|n'_j|\le C m_j(|Y_j|+H)$ by the group speeds and (4).
In fact $|(r_i/a_j)'|\le Ck^{-.1}r_i/a_j$, and differentiating the signed fractions gives the asserted bound on $n'_j$. The forcing in (7) is bounded by $C p m_j(|Y_j|+H)$.
For earlier times $t_0\le s\le t$, $p(s)m_j(s)\le C p(t)m_j(t)$
by the prehit speed and persistence. More precisely integration
gives
$$
 |(u_1)_j(t)|\le C m_j(t)\min(p(t),|Y_j(t)|+K H).             \tag{9}
$$
For the first bound integrate the forcing using the
$|Y_j|+H$ part of the propagator. For the second, it remains
to consider $p(t)>H$ after hitting. Integrate on the last
$\min(v(t)/2,1/H,t-t_0)$ units where $p(s)\asymp p(t)$
and the forcing envelope is bounded by the current one up
to constants by (2). For earlier times the exponential kernel
gives a factor $C\exp(-c'p(t)\min(v(t)/2,1/H))$ multiplying
the first bound, which suffices by $x e^{-c'x}\le C$.
Squaring the minimum and bounding by $p(|Y_j|+KH)$
gives the first estimate in (8) since
$\sum m_j^2(|Y_j|+KH)=O(H)$.
For the weighted estimate divide squares by
$a_jY_j+KH$. After hitting the sum is $O(H)$.
Before hitting restrict first to predictions within $C'J$
in the future. For unhit axes $Y_j\ge.9$ and $t_j\ge t-O(1)$. Cancelling $a_j$ leaves at most $C/(kp)$ per axis on $O(kp\lambda J)$ axes
by the counts, using $C' J=o(L)$ and $u_+\asymp p$ within this window. Further out use the exponential mass bound
and the denominator $KH/2$, increasing $C'$ to beat
$\lambda^{20}$ and all fixed powers needed here.
For the vectors $n'$ and $Mn$ the same sums use $Cm_j(|Y_j|+H)$ directly, since $|E_j|\le C(|Y_j|+H)$ and $|1-\sqrt{a_j}|\le |Y_j|$. Inner products with $n$ cost $O(H)$ by the first moment bound.
This proves (8) including the simpler diagonal and derivative
cases. In particular, for $D_a^*=A^2Y+KH I$ and any matrix $B_1$ with $k$ rows,
$$
 |u_2^T B_1|\le C\sqrt{\eta}\,\|(D_a^*)^{1/2}B_1\|_F             \tag{10}
$$
for all the vectors covered by (8), denoted by $u_2$. Apply the weighted estimate to each column and sum its square.

## Operator tests and dispersion

From $t_0$ up to the first $p_0$ hit by $p$ use $r=\rho_1$ and
$$
 \|G\|\le r,\qquad \|T S_x\|\le d_r,\qquad S_x=I-.68pN.
$$
After that hit use $r=\rho_2$, $Q_n=I-N$ and
$$
 \|Q_nGQ_n\|\le r,\quad \|Q_nTQ_n\|\le d_r,\quad
 |Gn|+|Tn|+|T^Tn|\le r/B_*.                                        \tag{11}
$$
Here $d_r=r/(b-r)+.01r^2$ for every active scale. At both switches the new bounds start strict by the scale
ratios and $p(t_0)=O(\lambda^{20})$. In detail, at $t_0$ the vectors vanish and both rank one terms are $O(\lambda^{20})$. At the second switch $\|S_x^{-1}\|$ is bounded, so all new quantities are $O(\rho_1)=o(\rho_2/B_*)$. Continue (7) without resetting its vectors. On either interval
$R\succeq -C r I$ by completing the square with $\nu N$
and (8). Indeed the mixed term costs at most $\nu |n^Tw|^2/2+C|v|^2/\nu$ on a unit vector, and $|v|^2/\nu=O(H)$.

For any fixed small $\kappa>0$ and unit $w$ we have
$$
 -O(F)\le c w^TVY_LV^Tw
 \le \kappa r|V^Tw|^2+o(r^2)+o(r)p|n^Tw|^2.                       \tag{12}
$$
In fact the upper estimate holds without its last term. Also $\|V Y_L d_s\|+\|V E_L d_s\|=O(r\sqrt\eta)$.
For a proof take the list with $cY_j(t)>\kappa r$ at
the endpoint. Every hit on this list is within $C_\kappa/r$
of the endpoint by (2). We give details for a bin of ages
$[a,2a)$, $a\ge1$ dyadic, putting ages below one and the
unhit axes together at $a=1$. The norm of the restricted
$d_s$ throughout the last $C(a+J)$ time units is at most
$D_a=C\lambda\sqrt{Jpa}$ by the pair counts, prehit
decay, and the negligible fractions on separated lines.
For a hit bin the predictions at the endpoint $t$ lie in $[t-2a-O(1),t-a+O(1)]$, with an enlarged bounded interval for ages below one. This gives at most $Cku_+(t)\lambda^2Ja$ close axes there and $a_j\le2$ throughout. For the unhit list this follows by summing future bins with
exponential mass decay. Start at $t_0$ or $C(a+J)$ units
back, whichever is later, with $C$ sufficiently large.
The restricted initial $V$ costs $O(\lambda^7)$ there. At $t_0$ this follows from the early estimate, and otherwise
all columns have had $Y_j\ge.9$ up to that start, with
exponentially small prehit mass there (choose $C$ large).
In the latter case every such prediction at the start $s_0$ is at least $s_0+(C-2)(a+J)-O(1)$. Thus the restricted $|d_s|$ is bounded by $C'\exp(-\delta(C-2)(a+J))$ from the prehit mass estimate. For $s_0>t_0$ combine in (3) the left upper rate $O(r)$ and the right upper rate $-.9c$ up to $s_0$ and integrate from time zero, using the earlier unshifted bounds before $t_0$. Errors $O(k^{-.08})$
are negligible. On the interval used, $r$ in this argument
can be the endpoint scale even across the switch.

The homogeneous equation has a left propagator with norm bounded by $\exp(Cr\Delta t)$ and a right diagonal propagator bounded by $\exp(CF\Delta t)$. By variation of constants the initial matrix and the operator
error in (3) contribute $O_\kappa(\lambda^7)$ in operator
norm, since $r(a+J)=O_\kappa(1)$. For the part forced by
$-\Omega d_s^T$ alone with zero initial data use Frobenius
norms. Split it as $n X+U_b$ with $n^TU_b=0$. Let $X_*$
be the supremum of the row norm of $X$, and put
$A_*=C(a+J)$, $e_*=\sqrt{\eta A_*}=o(1)$.
The notation $D_a^*$ in (10) always denotes the time dependent matrix $A^2Y+KH I$, independent of the bin parameter $a$. Define
$$
 U_*^2=\sup\|U_b\|_F^2+
       \int\|(D_a^*)^{1/2}U_b\|_F^2
$$
over this interval. We claim $X_*+U_*\le C_\kappa\sqrt p D_a$.
Use the endpoint $p$ in $D_a$. Throughout this interval $p$ stays comparable to that value by (4).
In the $X$ equation the scalar left rate is at most
$-c'p+C r$ by (6),(8), and the right diagonal upper rate
is $O(F)$. In (5) use just bounded $\|V\|$ and (4) to get
$|n^T\Omega|\le C\sqrt p(p+\eta+r)$ by (8).
In the longitudinal component $n^TDn=-\tau+O(H+r)$ and $n^T(A+D)(2\delta Y-E+\phi I)n=O(H+r)$ by (8). The $V$ term here is bounded by $C\sqrt p(\lambda\sqrt J+H\sqrt H)$ using (2) and (4). The integral of $(p+r)\exp((-c'p+Cr)s)$ from zero to $A_*$ is $O_\kappa(1)$ because $rA_*=O_\kappa(1)$, with the constants adjusted for comparability of $p$. Thus this forcing integrates to $O_\kappa(\sqrt p D_a)$.
The coupling against $U_b$ has rows $n',En,v$ up to signs
and an $O(r)$ row from $G$. Integrated norms of the first
three products are bounded by $Ce_* U_*$ by (10) and
Cauchy-Schwarz in time.

In particular the integrated row estimate through $s$ is
$$
 X_*(s)\le C_\kappa\left(\sqrt p D_a+e_*U_*(s)
                    + r\int_{\rm start}^s\|U_b\|_F\right).
$$
For $U_b$ retain the diagonal left $\ell-E$ and right
$-cY_L$ rates, giving in the half squared norm derivative
at most $CH\|U_b\|_F^2-.11\|(D_a^*)^{1/2}U_b\|_F^2$.
Terms against $X$ are $-Q_n(E n+v+Gn)-n'$ times $X$.
Here $Gn$ may cost $O(r)$ and is integrated directly.
The terms involving $U_b$ beyond the diagonal are
$-Q_nG U_b+n(n^TE-n'^T)U_b$ with the last term orthogonal.
Finally $Q_n\Omega$ is a sum of vectors from (8) times
$O(\sqrt p)$ and an arbitrary vector of length $O(r\sqrt p)$,
by (4), (5), (6). In detail, after division by $\sqrt p$ the transverse part of $-bDn$ uses $q_s$ and $Tn$, and $A(2\delta Y-E+\phi I)n$ uses (8) and a vector of size $O(H)$. The base term of $D$ points along $n$ and its corrections acting on $(2\delta Y-E+\phi I)n$ cost $O(H+r)$. The term containing $V$ costs $O(H)$ by (4), using $\|V\|=O(1)$ from covariance. The polynomial error is negligible since $p\gtrsim\lambda^{20}$. Projections can be dropped in this pairing.
By (10) and Young's inequality the first vectors and the
analogous terms against $X$ cost half the reserved damping
plus $C\eta(|X|^2+p D_a^2)$. The $O(r)$ terms cost
$C r(\|U_b\|_F^2+|X|^2+pD_a^2)$.
Squaring the integrated $X$ estimate, using $r A_*=O_\kappa(1)$
on its $O(r)$ integral, and adding the integrated $U_b$
estimate yields for running quantities through $s$
$$
 X_*^2(s)+U_*^2(s)\le C_\kappa p D_a^2+
 C_\kappa e_*^2(X_*^2(s)+U_*^2(s))+
 C_\kappa r\int_{\rm start}^s(X_*^2+U_*^2).                       \tag{13}
$$
Absorb and use Gronwall. Here $e_*^2=O_\kappa(H/r+HJ)=o(1)$ and $rA_*=O_\kappa(1)$. Since $|Y_j(t)|\le C/a$ on each
bin, the absolute-weight quadratic form costs at most
$C_\kappa\lambda^2 J p^2+O_\kappa(\lambda^{14})$ per bin.
This sums over $O(J)$ bins to $O_\kappa(H^2)=o(r^2)$.
Thus (12) follows even without its last term, keeping the
remaining columns at cost $\kappa r|V^Tw|^2$.
The same proof with $|E_j|\le C/a$ on these bins and
$|E_j|\le C_\kappa r$ elsewhere gives the asserted estimates against $d_s$. On the recent list use Cauchy-Schwarz, using $|E_j|\le C(|Y_j|+H)\le C_\kappa |Y_j|$ there. One factor is at most $C_\kappa H$ from the absolute-weight quadratic form and the other is at most $C\sqrt\eta$ by (4). The remaining columns cost $C_\kappa r|d_s|$ by bounded $\|V\|$.

## Residual equations and their precision

Let $A_x=A-\tau N$, $C_x=\mathcal C-bpN$, $H_x=H_d-2b\tau N$.
On either stopped interval after $t_0$,
$$
\begin{aligned}
 T'&=-(E+\nu N+G)T-GA_x-T C_x+L_T,\\
 G'/2&=-G-(E+\nu N)G-G(E+\nu N)-G^2
       -\mathrm{sym}(T H_x)-T\mathcal C T^T-cVY_LV^T+L_G .
\end{aligned} \tag{14}
$$
With $a(w)=p|n^Tw|^2$ the error bounds for arbitrary unit
$u,w$ are
$$
\begin{aligned}
 |u^TL_T w|&=o(r)\{r+y_a(u)+y(w)+a(u)+a(w)\},\\
 |w^TL_G w|&=o(r)\{r+y(w)+a(w)\}.
\end{aligned} \tag{15}
$$
All little $o$ bounds are uniform on the stopped interval and over the indicated unit vectors. In particular both operator errors are $o(r)$ since $L_G$ is symmetric.
We verify the weighted precision in (15).

First substitute $R=\nu N$, $D=-\tau N$. In (3),(5)
replace $An,\mathcal C n,H_dn,En$ by $n,bn,bn,0$ and ignore
$\ell,\phi,V$ and derivatives. Constant terms cancel by
$\nu x=bh\tau$ and $\nu(1+\nu)=bx\tau$.
Restoring one diagonal deviation or $n'$ gives in the
$R'$ equation $F_v n^T+nF_v^T$, and in $D'$
$F_q n^T+nF_z^T$, where the $F$'s are precisely the
inhomogeneous terms in (7). For example the $D'$ terms
after subtracting $(-\tau N)'$ and setting aside $\tau' N$ are $\tau En n^T-\nu N(A-I)-\tau\delta NY-pA(2\delta Y-E)N+\tau N'$.
The auxiliary damping in (7) leaves terms $K_d H$
times a correction vector paired with $n$ in either order.
By (8) they cost $C H\sqrt{\eta y_a(w)}$ on the vector
side, fitting (15) since $H=\eta=o(r)$.
The extra terms parallel to $N$ cost $O(p\eta)$ by
(4),(8) and $|\ell|+|\phi|\le CH$, including derivatives
of $\nu,\tau$. The $\phi A$ term also has a deviation
$O(pH)(A-I)n n^T$.
Linearizing on $vn^T+nv^T,q_s n^T+n z^T$ and applying
diagonal operators on the $n$ side at their constant
values gives exactly the homogeneous terms of (7)
if inner products with $n$ are set to zero.
For example the contribution from $-(vn^T+nv^T)A_x$ at this precision is
$-x v n^T-nv^TA$, and $-2\mathrm{sym}((q_sn^T+nz^T)H_x)$
gives $-[b(2x-1)q_s+H_d z]n^T$ plus transpose.
The terms linear in $G,T$ from the base matrices are as
in (14), except that replacing $\mathcal C N$ by $bN$ in the
cross products costs terms involving $(\mathcal C-bI)n$.

An exact expansion up to the polynomial errors of (3), (5) makes the remaining terms explicit. Write
$$
 \begin{gathered}
 R_b=\nu N,\quad D_b=-\tau N,\quad R_c=vn^T+nv^T,\quad D_c=q_s n^T+n z^T,\quad
 U_R=R_c+G,\quad U_D=D_c+T,\\
 B_y=2\delta Y-E+\phi I,\quad B_l=(\delta-c)Y_L-E_L+\phi I,\quad
 \Delta C=\mathcal C-bI,\qquad
 \begin{aligned}
 \mathcal T(R,D)&=-(E+\nu N)D-RA_x-DC_x,\\
 \mathcal G(R,D)&=-R-(E+\nu N)R-R(E+\nu N)-\mathrm{sym}(D H_x).
 \end{aligned}
 \end{gathered}
$$
In the following identities $F_v,F_z,F_q$ are as above. The remainders in (14) are
$$
 \begin{aligned}
 L_T={}&\mathcal T(R_c,D_c)+F_q n^T+nF_z^T-D_c'
    +\tau' N+\ell D-p\phi A N-pD B_y N -V B_l d_s f^T\\
 &-U_R U_D+GT,\\
 L_G={}&\mathcal G(R_c,D_c)+(F_v n^T+nF_v^T-R_c')/2
       -\nu' N/2+\ell R-\tau^2 N\Delta C N\\
 &+\tau (U_D\Delta C N+N\Delta C U_D^T)
       -U_R^2+G^2-U_D\mathcal C U_D^T+T\mathcal C T^T .
 \end{aligned}
$$
Indeed in the first equation the odd term $bpDN$ combines with $-D\mathcal C$, and in the second the cross terms with $D_b$ supply $2b\tau\,\mathrm{sym}(U_DN)$ and the displayed $\Delta C$ terms. The two constant coefficients on $N$ are $bh\tau-\nu x$ and $-\nu(1+\nu)+b\tau-b\tau^2$, respectively.

For clarity the following list bounds the discarded terms,
with bounded numerical or diagonal factors understood.
Write $u_1,u_2$ as in (8), (10), allowing $u_1$ also in
the second class. Put $m(w)=\sqrt{y_a(w)}$, which is
$O(\sqrt{y(w)})$.
* Products $u_1u_2^T$ in either order, including derivatives
of the outer $n$ in the corrections, cost
$C\eta m(u)m(w)$. Contractions with $n$ in terms carrying
a factor $O(p)$ cost $O(p\eta)N$ or
$O(p\eta)u_2 n^T$ and transposes. Products of two
corrections can also give $O(\eta p)N$ by their norms.
These fit (15) by $2ab\le a^2+b^2$. A contraction of size $O(\eta)$ without a $p$ factor leaving one free correction and one free $n$ costs $C\eta\sqrt{\eta y_a}$ on the correction side, as for the auxiliary damping.
* The remaining odd term with $D(2\delta Y-E+\phi I)f f^T$
has the same bounds for the base and vectors. In particular
$|z^T(2\delta Y-E)n|\le C\eta$ and
$|n^T(2\delta Y-E)n|\le C\eta$. Its part with $T$ costs
$C r p\sqrt\eta |n^Tw|$. The $V$ term in (5) after
multiplication by $f^T$ costs $C r\sqrt{\eta p}|n^Tw|$
by (12) and (4). Both are $o(r)(r+a(w))$.
* In products of a correction with $G,T$, a free vector
$u_1$ costs $C r\sqrt\eta\,m(w)$ on its testing side,
and a free $n$ costs $C r\sqrt{\eta p}|n^Tw|$ by the
norm of the contracted vector. The $\mathcal C N$ replacement
costs $C r p\sqrt\eta |n^Tw|$ in a quadratic form.
These bounds and $O(Hr)$ for the omitted scalar rates
give (15). This enumeration follows by expanding the two
quadratics in $R'$ and the product $RD$ in (3). For example $R_cD_c$ equals
$$
 v(n^Tq_s)n^T+vz^T+(v^Tq_s)N+n(v^Tn)z^T .
$$
Here $|n^Tq_s|+|v^Tn|=O(\eta)$ and $|v^Tq_s|=O(\eta p)$. In the terms with $N$ in $\mathcal T,\mathcal G$, each extra contraction against $n$ carries $\nu,\tau$ or $p$, all $O(p)$.
For the estimates involving $r$, $r\sqrt{\eta y}\le\tfrac12 r\sqrt{\eta/r}(r+y)$, and the same inequality applies to $a$ and $y_a$.
The same $T$ estimate holds after right multiplication
by $S_x$, including $TS_x'$ and the commutator with $C_x$
when writing the equation for $T S_x$. The new terms
are bounded by $C r p(\sqrt\eta |n^Tw|+\sqrt{\eta y(w)}+H)$ by (4),(8), and $S_x w$ has
$y$ form at most $C(y(w)+\eta a(w))$.

We also need the covariance constraint. With $W_g=A+D$,
$$
 I+E+R\succeq W_g(I+(p/h)N)W_g^T+
 (V+W_g f d_s^T/h)(V+W_g f d_s^T/h)^T-O(k^{-.3})I.             \tag{16}
$$
Indeed $Zs=p_z/\sqrt k$ and projecting the other labels
onto their radii adds at least the square of
$W_g f+Vd_s$ divided by $h-|d_s|^2+O(1/k)$ up to negligible
error. In fact $h-|d_s|^2=1-M/k\ge\varepsilon$ and $|Zs|=O((1+W)/k)$. Completing the square gives the right multiplier $I+d_s d_s^T/(h-|d_s|^2)\succeq I$ on the shifted $V$.
In particular $|V^T n|=o(1)$ for $p$ bounded below, since
$A_x(I+(p/h)N)A_x=I-Y+\nu N$ up to $O(\sqrt\eta)$,
and $|Yn|+|En|=O(\sqrt\eta)$.
For later use the error in this identity on a unit $w$
is at most $C(\sqrt{\eta p}\sqrt{a(w)}+p\eta)$ by
expansion. Indeed, writing $d_n=(A-I)n$, the difference from $I-Y+\nu N$ is
$$
 (px/h-\tau)(d_n n^T+n d_n^T)+(p/h)d_n d_n^T ,
$$
since $x^2/h=1+\nu$. Use $|d_n|=O(\sqrt\eta)$. Testing (16) at $n$ therefore gives $|V^T n|^2=O_\varepsilon(\sqrt\eta+r)$ after accounting for the shift, whose operator norm is $O_\varepsilon(\sqrt\eta)$.

## Closing the operator bounds

At a first contact a fixed maximizing singular pair, or an eigenvector with the appropriate sign, must give a nonnegative outward left derivative. This remains true at a multiple extremum. Before $t_0$ use the following formal substitutions only in the contact estimates. Set $p=\nu=\tau=0$, $x=h=1$,
$G=R,T=D,S_x=I$ and use (3) directly, with errors $o(r^2)$
and $H,\eta$ replaced throughout these contact estimates by $\lambda^{20}$.
In this use of the formulas take $a(w)=0$ and omit terms containing $n$. The correction terms vanish. The actual $p$ need not be zero. The odd forcing costs $O(\lambda^{10})=o(r^2)$ and the mean terms cost $O(\lambda^{20}r)$. The dispersion term is $o(r^2)$ by the early estimate on $V$, and one uses the direct inequality $I+E+R\succeq(A+D)(A+D)^T+VV^T$ in place of (16).

For small $p$ put $s_x=1-.68p$. Since
$\tau=p/(2+b)+O(p^2)$, choose $p_0$ sufficiently small that
$$
 (xs_x)^2\le1-2.05p,\qquad ((2x-1)/s_x)^2\le1-.1p .
$$
The derivatives at zero of the two left sides are $-2(.68+1/(2+b))<-2.05$ and $-2(2/(2+b)-.68)<-.1$.
For unit $w$, $z_w=w^TYw$, expansion gives
$$
\begin{aligned}
 |A_x S_x w|^2&\le1-z_w-2.05a(w)+O(\sqrt{\eta p}\sqrt{a(w)}+p\eta),\\
 |S_x^{-1}H_x w/b|^2
 &\le |H_dw/b|^2-.1a(w)+O(\sqrt{\eta p}\sqrt{a(w)}+p\eta).
\end{aligned}
$$
Indeed all discrepancies contain the factor $O(p)$ times
a deviation of a diagonal applied to $n$ and a factor $n^Tw$,
or a factor $O(p)$ times two diagonal deviations, each
$O(\sqrt\eta)$. After multiplication by $r$
these errors fit $o(r)(r+a(w))$ by Young's inequality.
At a top singular pair $u,w$ of $TS_x$ at $d_r$,
the derivative tested on this fixed pair by (14) is at most
$$
 (r-b+\delta z_w+b a(w)-.11 y_a(u)-\nu|n^Tu|^2)d_r
 +r(1-z_w/2-1.025 a(w))
 +o(r)(r+y_a(u)+y(w)+a(u)+a(w)).
$$
Here the left matrix contributes $-u^T(E+\nu N+G)u\,d_r$, and the right contributes $-w^TC_xw\,d_r$. The forcing from $G$ is at most $r|A_x S_x w|$. Replacing $z_w$ by $y(w)$ costs $O(rH)=o(r^2)$. The coefficient of $r a(w)$ tends to $1-1.025<0$. The derivative is negative by $\delta/b<1/2$, $\nu\gtrsim p$
and $(r-b)d_r+r=-.01(b-r)r^2$.

At an eigenvector $w$ with $Gw=\pm r w$ write
$e=w^TEw$, $l_s=S_xT^Tw$, $H_s=S_x^{-1}H_x/b$.
We have $|V^Tw|^2\le C(y(w)+a(w)+r)$ by (16) or
the simpler projection, since the rank deviations tested
on $w$ cost $C a(w)+C\sqrt{\eta p}|n^Tw|+C\eta$.
For $Gw=\gamma r w$, $\gamma=\pm1$, (14) gives
$$
 \frac{\gamma}2 w^TG'w=
 -r(1+2e+2\nu|n^Tw|^2)-\gamma r^2
 -\gamma b l_s^TH_s w
 -\gamma w^T(T\mathcal C T^T+cVY_LV^T)w
 +\gamma w^TL_Gw .
$$
Using (12) with sufficiently small fixed $\kappa$,
$|H_s w|\le 1-z_w/2-.05a(w)$ up to the above errors,
and $e\ge-CH$, the estimates for the two possible signs
at any non-inward contact force
$y(w)+a(w)=O(r)$. Indeed the adverse linear product costs
at most $bd_r|H_s w|$, the $G,T$ squares cost $O(r^2)$, dispersion costs at most $C\kappa r(y(w)+a(w)+r)+o(r^2)$,
and $\kappa$ can be chosen to lose less than half the
two stated linear deficits. The constant in the bound for $|V^Tw|^2$ is independent of $\kappa$. Then saturation of
Cauchy-Schwarz forces $l_s=\mp(r/b)w+o(r)$, since
$H_s w=w+o(1)$. Hence $T^Tw=\mp(r/b)w+o(r)$ and
$w^TT\mathcal C T^Tw=r^2/b+o(r^2)$. Since $bd_r=r+(1/b+.01b)r^2+O(r^3)$, $\tfrac12w^TG' w$ at $+r$
is at most
$$
 -r-r^2+bd_r-r^2/b+o(r^2)<0 .
$$
On the negative face define $w_{\rm low}$ by zeroing all entries of $w$ except those with
$Y_j\le.001$. Put $z_0=w_{\rm low}^TYw_{\rm low}$, $z_1=z_w-z_0$.
Then $|w-w_{\rm low}|=O(\sqrt r)$.
Apply (16), or the direct projection inequality before $t_0$, on $w_{\rm low}$ and $w$. The signed base cancels
by $x^2/h=1+\nu$. The vector corrections in the tested
forms cost $o(r)$ by (8), since $a(w_{\rm low})=O(r)$,
$y(w_{\rm low})=O(r)$, and $|w-w_{\rm low}|=O(\sqrt r)$.
Explicitly a term with $n$ on the tested side costs
$C\sqrt{r/p}\sqrt{\eta p}$ for $p>0$, and one with
$u_1$ costs $C\sqrt{\eta r}$. The squared norms of the vector
correction matrices are $O(\eta p)$.
For $\widetilde w=w,w_{\rm low}$, $\|(A-I)\widetilde w\|=O(\sqrt r)$ and $p|n^T\widetilde w|=O(\sqrt r)$. Hence $(I+(p/h)N)A_x\widetilde w=\widetilde w+O_\varepsilon(\sqrt r)$, and $T^T\widetilde w=(r/b)\widetilde w+o(r)$ by saturation and $\|T\|=O(r)$. The mixed term with $T$ is $2r/b+o(r)$ on both vectors,
and $w_{\rm low}^TGw_{\rm low}=-r+o(r)$. The shift inside the dispersion
square has norm $O(\sqrt\eta)$, hence changes a square
of size $O(r)$ by $o(r)$. Using $E_j\le\delta Y_j+16F$ on the left after cancelling the base terms, and dropping the nonnegative square on $w_{\rm low}$, we obtain
$$
 (1+\delta)z_0\ge(1+2/b)r+o(r),\qquad
 |V^Tw|^2\le(1+\delta)z_w-r-2r/b+o(r).
$$
Also $e\ge.10z_0-o(r)$ by (2) since $.11a_j\ge.11(.999)$ on the retained indices. We have
$|H_s w|\le1-.994z_0-.5z_1+o(r)$ by expanding
$(1-Y_j)(1-2\delta Y_j/b)^2$ and taking the tangent
bound for the square root. In fact for $0\le Y\le.001$ the deficit of the squared factor is at least $1.988 Y$, and negative $Y$ costs $O(F)$. Indeed the deficit divided by $Y>0$ equals $1+4\delta/b-(4\delta/b+4\delta^2/b^2)Y+(4\delta^2/b^2)Y^2$. For the discarded coordinates use the deficit $Y$ alone. At $-r$ the required inward sign is positive for the unmultiplied derivative. Thus
$\tfrac12 w^TG'w$
is at least
$$
 -(1+2/b+.01b)r^2+r(1.194z_0+.5z_1)
 -\kappa r((1+\delta)z_w-r-2r/b)+o(r^2)>0 ,
$$
since for $\kappa=0$ the lower coefficient of $r^2$ is at least $(1+2/b)(1.194/g-1)-.01b>0$. For small fixed $\kappa$ this coefficient and the coefficient of $rz_1$ remain positive. This proves both
tests through the switch.

For larger $p$ first improve the last bound of (11).
Set $v_s=Q_nGn,z_s=Q_nT^Tn,q_*=Q_nTn$,
$v_0=n^TGn,u_0=n^TTn$. The first triple obeys the
homogeneous part of (7) with $(v,z,q_s)=(v_s,z_s,q_*)$ (moving the artificial damping
into the error costs $O(Hr)$). The scalars obey
$$
 v_0'=-2(1+2\nu)v_0-2b(2x-1)u_0,\qquad
 u_0'=-(\nu+bh)u_0-xv_0,
$$
all with errors $o(r/B_*)$. Indeed in (14) the diagonal
deviations and derivatives of $n$ cost $O(r\sqrt\eta)$,
quadratics $O(r^2)$, and (15)'s proof gives
$O(\eta+r\sqrt\eta)=o(r/B_*)$ in norm at $r=\rho_2$. For dispersion use
the recent-bin bound $o(r^2)$ and on the remaining list
$C r|V^Tn|$ with $|V^Tn|=O_\varepsilon((\sqrt\eta+r)^{1/2})$
by (16). These errors are $o(r/B_*)$ because $B_*\le J$, $B_*H/r=B_*^{-2}$ and $J^a H^\gamma\to0$ for fixed $a,\gamma>0$. The triple has fixed damping as proved above.
Use the weight $w_0$ from the triple energy and weights $1,2w_0$ for the scalar pair. Completing the
second square costs at most twice the $q_s$ cost in (7),
strictly below two. Indeed the cross coefficient in the half energy derivative is $-2(b(2x-1)+w_0x)$ and the damping of $u_0^2$ is $2w_0(\nu+bh)$. Both energy inequalities therefore have a fixed damping rate after the switch, since $p$ stays bounded below and the weight derivatives are $O(H)$. The initial values are $O(\rho_1)$, so integration gives $o(r/B_*)$.

The improved bounds on the three components imply strictness for their sum in (11). Compress (14) to $Q_n$ on both sides and repeat the two
contacts with $S_x=I$ on $n^\perp$. We spell out the error
precision here. At a contact use fixed maximizing vectors of the compressed matrices in the full space. They lie in $n^\perp$ at that instant. Products with two removed components cost
$O((r/B_*)^2)$. A derivative of the projector or a diagonal
across the split gives a factor $n',En,(A-I)n,(\mathcal C-bI)n$
or $(H_d-bI)n$ paired with a testing vector. By (8) the
cost is bounded by $C(r/B_*)\sqrt{\eta y_a(u)}$ on that side,
fitting (15) without $a$. The dominant terms $A_x,H_x$
on testing vectors reduce to $A,H_d$ and orthogonal
projection cannot increase their norms. The same first
contact proof now gives $y(w)=O(r)$ and saturation on
the eigenvalue faces, with $Gw=\pm r w+o(r)$,
$T^Tw=\mp(r/b)w+o(r)$ in full space. In (16) for $w_{\rm low}$
one still has $a(w_{\rm low})=O(r)$ and $1/h\le1/\varepsilon$.
The change in the mixed term on replacing $w$ by $w_{\rm low}$ is $O(r^{3/2})$, since $\|T\|=O(r)$. Thus both inequalities on $z_0,V$ and the strict derivative bounds continue to hold. This closes (11).

## Closing the distance and background tests

With $r$ the current scale, the conclusions needed from
the operator argument are
$$
 R_f\succeq-C r I,\quad \ell-\min(0,\min E_j)\le Cr,\qquad
 \int_0^{t_e} r\le C(\lambda^3 W+J^2 B_*^3)=o(\log k) .              \tag{17}
$$
Integrals here and below are truncated at the current endpoint.
Use the complement bound, (2), and complete the square with
$\nu N$ in (6). Thus any fixed polynomial in $W$ times
$\exp(C\int r)$ is $k^{o(1)}$. Indeed $J^2 B_*^3/\log k\le(J^2/\log k)^{5/8}$ and $\lambda^3 W=o(1)$. For the full lower matrix bound the off-diagonal block between teachers and their complement is $O(k^{-.26})$ by the complement estimate and bounded $\|Z\|$. The complement block is bounded below by $-c_o I$.

Let $\mathcal P$ leave background columns fixed and project each group column off its own axis. On omitted labels set it equal to zero. By Ptl (22),
$$
 U'=(\ell I-E_f)U-\mathcal P(R_f(Y_f+U))-U B_2+H_f+O_z,
$$
where $O_z$ is the projected odd velocity, $B_2$ vanishes outside groups and has block $cY_jI+b c_jc_j^T$ with $(c_j)_i=\sigma_i|z_i|$ in group $j$. Thus $B_2$ commutes with $Q_j$ and is bounded below by $-CFI$. The error $H_f$ contains the projected higher errors on groups, background higher velocities and $-\mathcal P(R_f N_f)$. It satisfies
$$
 \|H_f\|_F\le C(\alpha J_0+k^{-.27}),\quad
 |H_f^T e_j|+\|H_f Q_j\|_F
 \le C(\alpha l+\alpha^2+k^{-.27}).
$$
For the first bound use the Gram matrix expansion in Ptl (23), with the
background errors already proved. For the second, the
squared off-group correlations at any group or target
test, summed with mass weights, cost $C(l^2+\alpha^2)$
by expanding the test about its axis, using bounded
covariance on the increment and the off-axis coordinate
row bound $l$. This works in both orders. The weighted
Schur bound in Ptl (23) for the cross coefficient operator is therefore $C\alpha(l^2+\alpha^2)$.
For the Frobenius norm restricted to one group use the per radius bound $C\alpha^2$ from the sixth sum as in Ptl after (23), and the bounded mass of that group. The projected own errors multiply transverse columns in
their blocks at cost $C\alpha$, and $R_fN_f$ costs
$C\alpha^2$ in either local norm.

For the global pairing the two $R_f$ terms together give
$$
 -\tfrac12\|R_f\|_F^2-\tfrac12\langle R_f,UU^T\rangle+
 \tfrac12\langle R_f,R_N\rangle
$$
by the covariance decomposition, with $\|R_N\|_F\le C\alpha J_0+e^{-c'D_m}$.
The right damping has negative part $O(F)$, the left
upper rate is $Cr$ and the odd forcing is bounded.
Absorb the $R_N$ pairing against the negative square. Using $\|O_z\|_F\le C\sqrt k|\omega|$ gives
$$
 (J_0^2)'/2\le C(r+\alpha+F)J_0^2+C J_0+C\xi^2 .
$$
Integrating for $(J_0^2+\xi^2)^{1/2}$ by (17) gives $J_0\le k^{o(1)}$.

In the local energy $l_j^2/2$ pair the entire row term
$-R_f(Y_f+U)$ and only the reference term $-R_fY_f$
on the right projection. Their total is
$$
 -|R_fe_j|^2+\langle R_fe_j,R_N e_j\rangle+O(e^{-c'D_m}l_j).
$$
Indeed the row pairing supplies $(Y_f+U)U^Te_j$, the label
pairing $UY_f^Te_j$ by the sampling identity of Ptl before (20), and projection off the assigned axes changes neither.
The remaining $-R_f U$ on the right costs $Cr l_j^2$.
For the common odd term in the row test,
$|e_j^TUs|\le C(1+J_0)/\sqrt k$ since $Zs=p_z/\sqrt k$,
the axial and longitudinal terms use just the own group,
and on comparison background replacing true radii by comparison
radii costs $CJ_0/\sqrt k$ by bounded operator norm, followed
by reversal sampling. Likewise $\|Q_js\|\le C(1+J_0)/\sqrt k$
using the reversal sum with $Y_i^0$ in Ptl (14). The diagonal
odd term has Frobenius norm $O(|\omega|)$ by covariance. The common odd velocity is $-\sqrt k\,\omega s^T$ before projection. Projection deletes only entries with zero row test, and commutes with the right test. Its contribution to the row pairing is bounded by $C(1+J_0)/\sqrt k$, and to the right pairing by $C l_j(1+J_0)/\sqrt k$.
With $l_0=(l^2+k^{-.36})^{1/2}$ this gives
$$
 l_0'\le Cr l_0+C k^{-.19},\qquad
 \alpha'\le Cr\alpha+C l_0+C k^{-.19}.
$$
Indeed in the first estimate absorb the mixed $R_N$ term
against the square leaving $O(\alpha^4+e^{-c'D_m})$.
In particular $\alpha l+\alpha^2=O(k^{-.20})$ in the local forcing. Here $\alpha^4/l_0\le k^{-.22}$, and the common odd cost divided
by $l_0$ is at most $k^{-.32+o(1)}$. The second is the angular test following Ptl (24), pairing $-R_f$ on the transverse vector
with itself by (17), and using $|R_fe_j|$ on the axial
forcing. The remaining rate $E_j-bY_j$ is at most $O(F)$,
the mean forcing costs $Cl$, the other costs
$C(\alpha^2+k^{-.27}+|\omega|)$ as there.
At the initial time $l_0=O(k^{-.18})$. Successive integration gives $l_0+\alpha\le k^{-.18+o(1)}$, strictly improving both tests and excluding hemisphere exit.

Finally fix any stopped endpoint. By the sampled $2p_m$
moment, the weighted $2p_m$ norm with weights $w_i$ of
$|R_f A_f y_i|$ is bounded by
$k^{1/(2p_m)} C\sqrt{p_m/k}\|R_f\|_F$ by Minkowski on
squared singular components. On ideal tests
$\widehat{A_f y_i}$ the same norm of the square root of
the sixth sum against students and teachers is bounded by
$W^C\sqrt k\, k^{1/(2p_m)}(Cp_m/k)^{3/2}$
by the $6p_m$ moment and the lower length bound.
These tests are uniform in the source directions. Integrate
by Minkowski to obtain $k^{-1/2+o(1)}$ and $k^{-1+o(1)}$, respectively, then use Markov on the weighted labels. Outside initial weight
$\exp(-c'p_m\log k)$ the two integrals are at most
$k^{-.44}, k^{-.6}$, respectively. On the excluded list
$d_i\le C e^{CW}$ by bounded log speeds, harmless for the
fourth norm since $p_m\ge W^2$. For example, the first exceptional weight is at most $(k^{-.06+o(1)})^{2p_m}$, and the second is at most $(k^{-.4+o(1)})^{2p_m}$. No label is removed from the flow.
On each remaining row stop provisionally at $d_i=k^{-.41}$.
For a list of students and teachers with masses $s_l$ and directions $\nu_l$, put $\mathcal B(v)=(\sum_l s_l|v^T\nu_l|^6)^{1/2}$. Then
$$
 \mathcal B(u_i)\le 4\mathcal B(\widehat{A_f y_i})+CW^{15}d_i^3 .
$$
Indeed $\mathcal B^{1/3}$ satisfies the triangle inequality and $\mathcal B(v)\le C|v|^3$ by covariance. Use $|u_i-\widehat{A_f y_i}|\le C W^5 d_i$ and $(x+y)^3\le4(x^3+y^3)$ for nonnegative $x,y$.
For $D_i=z_i-A_fY_i^0$, the background equation is
$$
 D_i'=(\ell I-E_f-R_f)D_i-R_f A_fY_i^0+T_i^{\rm hi}
             -|z_i|(\omega+u_i(u_i^T\omega)).
$$
The raw velocity bound preceding Ptl (17) applies with $|z_i|/\sqrt{w_i}\le2+d_i$. After division by $\sqrt{w_i}$ the norm inequality has upper rate
$Cr+W^C k^{-.82}$ by (17), with integrated forcing
$C(k^{-.44}+k^{-.6}+W/\sqrt k)$, from covariance, high
and odd terms respectively. The initial value is at most $k^{-14}$. By (17) the resulting bound $k^{-.44+o(1)}$ improves the provisional
test. Thus $h_4\le Ck^{1/4-.41}+o(k^{-1})<k^{-.14}$.
This proves the estimate at every stopped endpoint. The excluded list may depend on the endpoint, since the argument uses only the uniform initial moment bounds.

## Completion of the proof

All tests hold through first contact. The basic stopped bounds
give (2) to (5) and exclude the lower length, scalar, covariance,
odd and omission faces independently of the operator estimates.
Assuming the applicable operator tests through contact, we obtain (8) to (10) and (12) to (16). These estimates exclude contact with the operator bounds, including (11) after the switch. Only then do we use (17) for the other distances. All estimates involving earlier times include the preceding intervals, and the new tests start strictly inside at
both switches. If success coincides with contact all the
bounds used for the conclusion hold there.

If the tests continue to $t_e$ without success, the counts give age at least $L/2$ on more than $(1-\varepsilon/3)k$ axes, since their predictions are at most $t_e-L$ and the hit time error is bounded. Each would have mass $1-O(H)$ by (2). Their sum alone would exceed $(1-\varepsilon)k$. Thus success occurs by continuity, and it occurs after $t_0$ by the early mass bound.

At this first success time $t$ let $I$ be the set of axes hit at least $\sqrt L$ earlier. The younger hits have predictions in $[t-\sqrt L-O(1),t+O(1)]$ and number $O(k\lambda(1+\sqrt L))$. Unhit groups have predictions at least $t-O(1)$, and summing their masses by unit bins through $t+L/2$ gives at most $Ck\lambda\sum_{n\ge0}e^{-2\delta n}$. The rest cost $O(ke^{-\delta L})$. Therefore
$$
 (1-\varepsilon)k=M(t)\le (1+16F/g)|I|+o(k).
$$
For $j\in I$, (2) and the reciprocal estimate imply $|1-a_j|+b_j+|E_j|\le C/\sqrt L$. Every assigned row has distance at most $2\alpha$ from its pole. Since all real rows enter $C_z$,
$$
 1-C/\sqrt L\le a_j\le\mathcal M_j
 \le\frac{e_j^TC_z e_j}{(1-2k^{-.2})^2}
 \le\frac{1+E_j+C(l_j+\alpha^2)+\xi}{(1-2k^{-.2})^2}
 \le 1+C'/\sqrt L .
$$

By the orthogonal expansion in Ptl under “Upper loss and later times”, $4\pi\mathcal L$ is the sum of $(S-k)^2$, $\mu^2|\omega|^2$, $\|C_z-P_T\|_F^2/2$ and the squared residual for $K_{\rm hi}$. The first two terms are bounded and the third is $O(\varepsilon k)+o_\varepsilon(k)$ by the covariance decomposition, the scalar bounds on all axes, the estimates on old axes, $J_0\le k^{.01}$ and $(d-k)c_o^2=o(1)$. For the higher residual of the groups against the teachers, the squared norm is at most
$$
 \beta\sum_j (1-a_j)^2+Ck\alpha^2 .
$$
Indeed within each group use $K_{\rm hi}\le\beta$ and against the own teacher use $K_{\rm hi}\ge\beta-C\alpha^2$. Cross-group terms cost $C\alpha^2\operatorname{tr}(C_z^2)$ and the other teacher pairings have favourable sign. For the background the squared norm is at most $\beta$ times the weighted fourth sum of correlations, bounded by $C\sqrt k\,k^{-.27}$ by Cauchy-Schwarz on the second and sixth sums. The omitted norm is $O(m_o)$. Consequently
$$
 \mathcal L\le C_{\rm loss}\varepsilon k+o_\varepsilon(k)
$$
with absolute leading constant, since the exceptional axes have absolutely bounded moments and masses. This bound persists by dissipation.

Choose the width and restart constants as above, the background cuts, $x_0$, the capture saving and $\lambda_b$ as in Ptl,
the strip and $C_i$, then $C_*$ and $C_\varepsilon$ for fixed $\varepsilon$, the covariance and odd thresholds
in that order, and $K$ in the age weights. Take $p_0$
small for both scalar inequalities and the triple energy,
then $\epsilon_1$ small for the range bounded away from
zero, $K_d$ sufficiently large and $\kappa$ small for the contacts. Take $k$ large
last. For the first assertion let $\varepsilon$ decrease along a sufficiently
slow deterministic sequence. For example take $\varepsilon_n=1/(n+21)$. Along any admissible sequence, choose increasing thresholds beyond which the failure probability is at most $1/n$, the cap error is at most $1/n$, the exceptional fraction is at most $2\varepsilon_n$ and the loss fraction is at most $(C_{\rm loss}+1)\varepsilon_n$ on the good event for that $n$. Use the largest threshold passed, increasing thresholds further for the time bound below.
The time in the original normalized clock is $t_b+t_i+t$ with $0\le t\le t_e$. The time constant can be kept fixed since for each fixed
$\varepsilon$, $C_\varepsilon L=o(W)$.
All probability statements are consequences of initialization.

For the fixed-tolerance assertion choose the proof tolerance
$\varepsilon$ so small that $2\varepsilon<\epsilon$ and
$2C_{\rm loss}\varepsilon<\epsilon$ for the absolute leading loss
constant. The deterministic proof on the initial events
then gives the stated conclusions for all sufficiently large $k$ with
$J^2/\log k\le c_\epsilon^2$ for some $0<c_\epsilon\le1$ in the large $L$ range. Fix the constants in the final time and cap bounds with slack, before this choice.
Indeed otherwise one could choose a sequence of counterexamples
violating the fixed cap count with error $C(\varepsilon)/\sqrt L$, the time window or the loss estimate on those events with $k\to\infty$ and $J^2/\log k\to0$.
The bounds above give a contradiction on that very sequence,
since the old-axis estimates have fixed constants depending only on the proof tolerance and the preceding choices. The events used for this argument are the
quantitative bounds on restart, counts and sampling, and the fixed initial error bounds. In particular these events impose no test involving $B_*\to\infty$ or (17). Their probability
tends to one throughout $J\le\sqrt{\log k}$ by the same
initial estimates, since $W^C=k^{o(1)}$ uniformly there, $p_m\log k=o(D_m)$ and the count tests have total Chebyshev error $O((1+W)k^{-.6})$. The range $L\le(\log k)^{.8}$ has already been covered by Ptl. This argument fixes $c_\epsilon$ last
and makes no uniform claim as $\epsilon$ tends to zero.

## Profile and displacement

In the range $L\ge(\log k)^{.8}$, $(\log L)^2=o(\log k)$ the following additional conclusions hold for the same flow.
Set $t=t_*+L\sigma$ in the clock
with origin at $t_b+t_i$. On any fixed compact $\sigma$ interval,
uniformly with high probability,
$$
 p=M/k+o(1)=P_\infty(\sigma)+o(1),\qquad
 P_\infty(\sigma)=1-\exp(-e^{2\sigma/3}/\sqrt\pi).
$$
The same profile holds for the fraction of $.1$ hits.
Indeed the sphere density at $s_c+y$ times $m$ tends to
$e^{-y}/\sqrt\pi$ on bounded $y$. Normalize the density
of II by dominated convergence and use $D_m^2/k\to0$.
The tail beyond a fixed $y$ follows by the exponential
upper bound, and other coordinates beating the specified
one are negligible by the conditional sphere tail.
Thus the fraction with $s_j^*\ge s_c+y$ tends to
$1-\exp(-e^{-y}/\sqrt\pi)$ by the nonpositive covariance
argument above. Use a finite grid and monotonicity for
uniform convergence in probability. Equation (1) gives
$(t_j-t_*)/L=-3(s_j^*-s_c)/2+o(1)$ on bounded score
offsets. Monotonicity of the prediction with $O(J)$ error
also handles the tails. The estimates through each stopped
endpoint give the claimed profile by discarding a window
of width $\sqrt L$ about current predictions, using (2)
on older hits and prehit decay on later ones. Take
$\varepsilon$ so small that the limiting fraction stays
strictly below $1-\varepsilon$ on the compact interval,
enlarging $C_\varepsilon$ to include it. The hit fraction and $M/k$ are bounded above throughout earlier stopped times by the cumulative prediction fraction at the right endpoint plus $o(1)$, by persistence, the $O(1)$ hit error and the unhit mass estimate. Thus success cannot
interrupt the calculation there or earlier by that
upper cumulative bound. On axes still waiting by at least
$\sqrt L$, $b_j=1+O(H)$ by (2) and the upper scalar face.
Thus the late lines still have an order-one background moment.

Let $n_{\rm win}$ denote the normalized vector of winning
signs on the axes with $t_j\le t$, zero elsewhere.
Then $|n-n_{\rm win}|=o(1)$ by the same window,
the close-pair count, and persistence of winning fractions.
Combining (4), (5), (6), (8) and the applicable operator tests on either side of the switch at $p_0$ gives the following norm limits.
$$
 \mathsf P Z B_g=A-(1-x)N+o(1),\qquad
 \mathsf P C_z\mathsf P^T=I+E+\nu N+o(1),\qquad
 \Omega=b(1-x)\sqrt p\,n+o(1).
$$
These are operator norm estimates for the matrices and a Euclidean norm estimate for the vector. For $\sigma_1\le\sigma_2$ in
the compact interval the two winner vectors have inner
product $\sqrt{P_\infty(\sigma_1)/P_\infty(\sigma_2)}+o(1)$
by nesting, since each winning sign is fixed throughout.
Consequently on any fixed nontrivial interval $[\sigma_1,\sigma_2]$
the displacement of the trained linear coefficient has norm
$\Theta(L/\sqrt k)$ between the two endpoints, since $b_{\rm tr}=b_0-Q/2$. The upper bound follows from the odd
stop and the lower by integrating $\mathsf P Q'=4\Omega/\sqrt k$
against the terminal winner vector, since $b(1-x)\sqrt p$ and the limiting inner products have positive minima on the interval.
