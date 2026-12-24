# Polynomial accuracy under perturbations and empirical training

## Theorem

Let $B\ge1$ be fixed. There exists $P=P(B)>0$ such that for each $A>0$ there exist $T,H,C>0$ depending only on $B,A$ with the following properties. For integers $1\le k\le d$ fix an orthonormal system $e_1,\ldots,e_k$ in $\mathbb R^d$, $d^{-B}\le S_0\le Bd$ and $m=\lceil d^P\rceil$. Draw independent $y_i\sim N(0,S_0 I_d/(md))$, $1\le i\le m$. Write $v_+=\max(v,0)$ and use Euclidean length $|\cdot|$. Let $f_\Theta$ and $f_*$ denote the student and teacher functions, respectively, in either of the following models.

* Absolute values use $\sum_{i\le m}|z_i|\,|z_i^TX|$ and $\sum_{j\le k}|e_j^TX|$, with $z_i(0)=y_i$.
* ReLU uses $b^TX+\sum_{i\le 2m}|z_i|(z_i^TX)_+$ and $b_*^TX+\sum_{j\le k}(e_j^TX)_+$ for arbitrary $b_*\in\mathbb R^d$. Start $z_i(0)=y_i/\sqrt2$ and $z_{m+i}(0)=-z_i(0)$ for $1\le i\le m$, and $b(0)=b_*+\sum_{j=1}^k e_j/2$. Train all parameters freely.

Write $\Theta$ for all student parameters with the Euclidean metric, using the Frobenius norm on the row array. For $X\sim N(0,I_d)$ and independent copies $X_1,X_2,\ldots$ independent of initialization, set
$$
 L(\Theta)=\tfrac12\mathbb E[(f_\Theta(X)-f_*(X))^2],\qquad
 L_n(\Theta)=\tfrac1{2n}\sum_{\nu=1}^n(f_\Theta(X_\nu)-f_*(X_\nu))^2.
$$
Define $\mathcal D_n(\Theta)$ by differentiating $L_n$, allowing separate slopes in $[-1,1]$ for absolute values and $[0,1]$ for positive parts at zero, independently for each row and observation. The differential of a zero row's entire output is zero. An empirical flow is an absolutely continuous solution of $\dot\Theta\in-\mathcal D_n(\Theta)$ almost everywhere. We include flows for the smaller inclusion using the closed convex hull of limits of gradients at nearby differentiability points. Gradient descent with step $\eta$ means $\Theta_{l+1}=\Theta_l-\eta g_l$ with any $g_l\in\mathcal D_n(\Theta_l)$. All runs start as specified above.

**Stability.** On a single initialization event of probability $1-o(1)$ as $d\to\infty$, for both models every absolutely continuous trajectory from the indicated initialization on $[0,d^T]$ satisfying
$$
 \dot\Theta=-\nabla L(\Theta)+\mathfrak e,\qquad
 |\mathfrak e_i|\le d^{-H}|z_i|,\qquad |\mathfrak e_b|\le d^{-H}\quad\text{when present}
$$
a.e. has $L\le d^{-A}$ throughout the last unit of time. The errors can depend arbitrarily on the initialization and trajectory.

**Empirical corollary.** With probability $1-o(1)$ jointly over initialization and inputs, simultaneously for both models and every integer $n\ge\lceil d^C\rceil$, every empirical flow has $L\le d^{-A}$ at time $d^T$ and every full batch empirical gradient descent run with constant step $d^{-C}$ has $L\le d^{-A}$ at index $\lfloor d^{C+T}\rfloor$. The two inclusions admit global solutions. A prescribed single-valued slope rule is covered for any solution that exists. No pairing constraint is imposed after initialization.

The failure bounds tend to zero uniformly over the stated choices of $k,S_0$, the teacher frame and the linear target. The initialization event can depend on these fixed parameters. The empirical assertion uses a single sequence of inputs and all its indicated prefixes. It therefore applies also to each fixed sample size in this range. For $B<1$ with a nonempty initialization interval one can apply the result with $B=1$, and for $A\le0$ one can use any positive accuracy exponent.

## Proof

The row derivative of the student output is homogeneous of degree one. The loss gradient also involves the changing residual, so the sampling argument controls products of two features. In the small range a comparison with the exact finite population trajectory suffices. For larger $k$ we transfer the stopped comparison of PROOF_ALL.md directly. For ReLU the central extra estimate is (46). It bounds the odd residual by separating the response to each learned line. The proof uses the decay of transverse moments in (52) and the trained linear coefficient in the dissipative equation (54). The two estimates needed to sum over lines are (50) and (57).

### Empirical velocities

Write $b_0=b_*+\sum e_j/2$, omit linear terms for absolute values, and use $S=\sum|z_i|^2$. The loss $L_n$ is locally Lipschitz. On each open cell of the finite hyperplane arrangement given by the nonzero observations the ordinary gradient extends continuously to the closure, including at a zero row since the row derivative vanishes there. Zero observations make no contribution. At a differentiability point on a face every incident cell gives the same gradient, by testing directional derivatives in an open cone into that cell.

The multifunction $-\mathcal D_n$ is locally bounded and upper semicontinuous with compact convex values by the closed slope graphs, the vanishing derivative bound at zero and affinity in slopes. Its values contain the smaller velocity sets by limits and convexification. Local solutions exist for either inclusion. Indeed Euler polygons on a ball with common speed bound have a uniformly convergent subsequence on a common short interval. Near each limit point all velocities lie in any prescribed convex closed enlargement by a positive ball of the velocity set there, by upper semicontinuity. Passing to difference quotients over sufficiently short intervals and then differentiating proves the assertion. For the smaller inclusion, the convex hull of gradients from incident cells is compact and upper semicontinuous since only finitely many cells occur and each such gradient is continuous on its closed cell. Along a solution the chain rule gives $L_n'=-|\dot\Theta|^2$ a.e., since each scalar preactivation has derivative zero a.e. on its zero set and the output of a zero row has zero differential. Indeed the derivative along the curve equals the pairing with every allowed gradient at such a time. Thus finite-time length is bounded by $\sqrt{t L_n(0)}$, permitting continuation. We assert no uniqueness or existence for a *prescribed single-valued* kink convention in continuous time. No kink convention is needed for the population gradient.

### Uniform sampling

For any fixed $R,H>0$ there is $C_0(R,H)$ such that with probability $1-o(1)$, simultaneously for every prefix length $n\ge d^{C_0(R,H)}$, every allowed empirical gradient on
$S+|b-b_0|\le d^R$ differs from the population one by at most $d^{-H}|z_i|$ per row and $d^{-H}$ in the coefficient. The event is independent of the width requirement.

Indeed use unit vectors $a,v,w$ and the scalar products of two features
$$
 F_a(X)\, (w\cdot X)\,s(v\cdot X),
$$
where $F_a$ is absolute value, positive part or identity on $a\cdot X$ and $s$ is 1, sign or the indicator of a positive argument, allowing arbitrary kink slopes per observation. This includes products with a second absolute value or positive part by taking $w=v$. For any fixed $K>0$ we prove uniform accuracy $d^{-K}$ for all the averages when $n\ge n_0=\lceil d^{2K+16}\rceil$.

Set each product to zero outside $|X|\le d$. For $U=|X|^2{\bf1}_{|X|>d}$, $\mathbb E U+\mathbb E U^2\le e^{-\kappa d^2}$ by the chi-square exponential moment. Markov's inequality controls the discarded empirical envelope for each $n$. For simultaneous control on prefixes apply the maximal inequality for centred independent sums to $U-\mathbb E U$ up to $2^{j+1}n_0$, at threshold $2^j n_0 d^{-K-4}$. The sum of the failure bounds for $j\ge0$ is at most $4d^{2K+8}\mathbb E U^2/n_0$. The maximal inequality follows by stopping at the first crossing of either sign and bounding the expected terminal square below by the expected square at that stop on the crossing event, using independence of the remaining increments.

Use Euclidean nets of mesh $\eta=d^{-2K-12}$ on each sphere, size at most $(1+2/\eta)^d$ by packing. Fix one admissible slope at zero for net tests. On the truncated ball replacement costs $C\eta d^2$ plus $2d^2$ times the indicator of $|v_{\rm net}\cdot X|\le d\eta$. The band has probability $O(d\eta)$ and covers even arbitrary kink choices. Hoeffding on the net products bounded by $d^2$ and the net band indicators to tolerance $d^{-K-4}$ has failure at most
$$
 C(1+2/\eta)^{3d}\sum_{n\ge n_0}\exp(-\kappa n d^{-2K-12})=o(1).
$$
The empirical and mean replacement costs, including the band and tails, are then $o(d^{-K})$. On a nonzero row $z=ru$ with $r$ denoting length here only, the directional derivative of its output in a unit direction $w$ is
$$
 r[(u\cdot w) F_u(X)+(w\cdot X)s(u\cdot X)] .
$$
Expand the residual with sum of absolute coefficients at most $S+2k+|b-b_0|$ by combining the linear terms first. The coefficient derivative uses $s=1$. Thus the row error is at most $2r(S+2k+|b-b_0|)d^{-K}$ and at a zero row it vanishes. Take $K>H+R+4$. This event refers only to the inputs and involves no count of rows, iterates or slope patterns.

### Polynomial bounds and interpolation

Write $g=\nabla L$. On the same region there is $Q=d^{O_R(1)}$, uniform in width, such that $|g_i|\le Q|z_i|$, $|g_b|\le Q$, and for two configurations at Euclidean distance $J$,
$$
 |g_i-\widetilde g_i|\le Q(|z_i-\widetilde z_i|+|\widetilde z_i|J),\qquad
 |g_b-\widetilde g_b|\le QJ .
$$
Indeed residuals are bounded by $(S+2k+|b-b_0|)|X|$, differences by $C(1+d^{R/2})J|X|$ by Cauchy-Schwarz, and row derivatives by $2|z_i||X|$. In their difference the bound is $C|X|$ times row distance plus $C|X|$ times smaller length on sign disagreement. This follows by adding and subtracting the direction factors, since smaller length times chord is at most row distance. For nonzero rows disagreement has probability angle divided by $\pi$, independent of radius, and angle is at most $\pi/2$ times chord. Integrate with $\mathbb E|X|^2=d$. This proves the bounds also at coinciding directions, opposite directions and zero rows. Differentiation follows by dominated convergence. The field is jointly Lipschitz with polynomial constant by summation.

Fix a polynomial horizon $d^T$. On the initialization event $S(0)\le2Bd$ (chi-square concentration), $L(0)=O_B(d^2)$. For any absolutely continuous perturbed population descent
$$
 \dot\Theta=-g+\mathfrak e,\qquad |\mathfrak e_i|\le\epsilon |z_i|,\quad |\mathfrak e_b|\le\epsilon,                 \tag{P}
$$
one has
$$
 L'\le-|g|^2/2+\epsilon^2(S+1)/2,\qquad
 S+|b-b_0|\le C(k+\sqrt L).
$$
The residual mean is $\lambda\sqrt{2/\pi}(S-k)$ for $\lambda=1$ or $1/2$ respectively. For ReLU the norm of the odd residual vector $b-b_0+\sum |z_i|z_i/2$ is at most $\sqrt{2L}$ by orthogonality and the sum has norm at most $S$ before division by two. This proves the second bound. Stop at $L(0)+1$ to exclude that contact for $\epsilon=d^{-H}$, $2H>T+5$. Thus $S+|b-b_0|=O_B(d)$ throughout. Indeed the possible increase in loss before contact is $O_B(d^{T+1-2H})$. Positive initial lengths stay positive by integrating the bounded logarithmic velocity, and zero rows stay zero by Gronwall. For the empirical flow take the sampling event with $R=4$ and stop on exiting this region, which is thereby excluded.

For a gradient descent step of length $h=d^{-C}$ use linear interpolation. On the region with $R=4$ take sampling precision $d^{-H-2}$. The speed is polynomial and each row speed at most a polynomial times its starting length. Up to the region exit, displacements from the grid point are thus at most $h$ times these bounds. Row lengths remain within a factor two of their grid values for large $C$. The preceding gradient estimates show that (P) holds on the segment with $\epsilon\le 2d^{-H-2}+h d^{O(1)}\le d^{-H}$ by increasing $C$. This excludes exit as before. In particular no smoothness of the empirical field has been assumed.

For example if the speed bounds, including the relative ones, are $d^q$ and $Q\le d^q$, the gradient difference along the segment is bounded by $2h d^{2q}$ times the starting length per row and by $h d^{2q}$ for the coefficient. It suffices to take $C>2q+H+4$ in addition to the sampling requirement. Interpolate through the first grid point at or beyond the horizon and use only the part up to the horizon. Indeed $0\le d^T-d^{-C}\lfloor d^{C+T}\rfloor<d^{-C}\le1$, so the stated grid point lies in the last unit.

The data event will be intersected with the initialization event. Both the empirical flows and the interpolants then satisfy the very same population differential inequalities, with no restriction on the dependence of their errors on past or future observations.

### From entry to arbitrary accuracy

Use the pointwise gradient inequality in the theorem of [PROOF_THRESHOLD.md](../relu-local-rate/PROOF_THRESHOLD.md) with its absolute constants $c,c'>0$. It applies to arbitrary finite configurations, with the coefficient trained for ReLU, and gives $|g|\ge c' k^{-\alpha} L^{3/4}$ for $L\le c$, where $\alpha=1/4$ for absolute values and $\alpha=3/4$ for ReLU. Suppose $L\le c/2$ at some time $t_0$ in the original clock. Set $a=d^{-A}/2<c/2$. On $a\le L\le c$ we have
$$
 |g|\ge c'd^{-3/4}a^{3/4},\qquad
 |\mathfrak e|\le d^{-H}\sqrt{S+1}\le |g|/2
$$
for $H>2+3(1+A)/4$ and large $d$. Hence $L'\le-|g|^2/2\le-(c')^2 d^{-3/2}a^{3/2}/2$ almost everywhere there. If starting above $a$, integrate up to first contact with either endpoint. The upper endpoint is excluded and the lower one is reached within $O(d^{3(1+A)/2})$ provided that much time is available. Once at or below $a$, integrate from the left endpoint of any component of $\{L>a\}$ up to first contact with $c$ or any earlier point of the component. Strict decrease contradicts the excursion. Thus the loss remains at most $a$ up to the horizon. We shall leave more than one unit after this time. This uses only the pointwise inequality from that theorem.

## Transfer through entry

Write I, II, III and IV for PROOF.md, PROOF_POLY.md, PROOF_ALL.md and PROOF_RELU.md respectively. We invoke the indicated lemmas and estimates with their local notation. In particular, when a scalar function is denoted by $G(x)$ it is distinguished by its argument from the even residual $G$. All logarithms are natural. Upper constants denoted by $C$ may increase, and $\lesssim,\asymp$ denote a bound up to a constant and mutual such bounds. We use $B_0$ for the initialization bound when $B$ denotes a moment sum. The local final cap time $T$ in III is distinct from the horizon exponent, and the complement moment $c$ in III is distinct from the threshold constant. Write $r=|z|^2$ for mass, $u=z/|z|$, $\psi_u=|u^TX|/\mu$, $\mu=\sqrt{2/\pi}$ and $G=\sum r\psi_u-\sum_j\psi_{e_j}$. The even field of residual $G$ is $h(u)=\langle G,\psi_u\rangle$. Its row potential is $|z|^2 h(\widehat z)$ with the field held fixed. Absolute values use time $\mu^2 t_{\rm original}$ and objective $\|G\|^2/2$. Conversion to the normalized clocks multiplies $\epsilon$ by at most an absolute constant. In ReLU use the product residual notation of IV
$$
 \mu=\sqrt{2/\pi},\quad p_z=\sum r u,\quad \omega=(p_z+2(b-b_0))/\mu^2,
 \quad \mathcal R=(G,\mu\omega).
$$
By orthogonality $L=\mu^2\|\mathcal R\|^2/8$. Time is $\mu^2 t_{\rm original}/4$ and the objective in this time is $\|\mathcal R\|^2/2$. Thus the extra row velocity is $-|z|(I+uu^T)\omega$ and $b'=-2\omega$ up to the forcing. With zero odd field, identical opposite copies of mass half each are precisely the absolute-value dynamics, by the paired corollary of II. Indeed $\sqrt2$ times a row has the corresponding absolute velocity in the normalized clock, since the even velocity is homogeneous of degree one at fixed field. The odd terms above follow from $D(|z|z)=|z|(I+uu^T)$ and differentiation in $b$. All the even estimates below allow these copies (sum their masses for sampling). We use $d^{-H}$ with $H$ chosen after the width exponent. We may require $d^{-H}$ to be smaller than any fixed finite list of inverse powers of $d$.

### Two distance rules

1. In I (17), II (7) or IV (1), the extra term on the right of the half squared distance inequality is at most
$C\epsilon(1+\sqrt{S_{\rm real}})J_0$ by Cauchy-Schwarz, with $J_0$ the distance. For comparison row $Y_i$ put $\Delta_i=|z_i-Y_i|/|Y_i|$. The relative inequality gains $C\epsilon(1+\Delta_i)$. Thus on duration at most $T_0$ we may add $(1+T_0)^{-1}$ to the linear coefficient and $C(1+T_0)(1+S_{\rm real})\epsilon^2$ to the source by Young's inequality. In angular and log mass comparisons the errors are at most $C\epsilon$ by projection and differentiation. These statements also hold for an arbitrary rowwise force without a common potential. All differential inequalities in this proof are integrated a.e., using regularized norms or the absolute continuity of norms at zeros.
2. We can also follow an exact finite paired or absolute run $Y$, holding its own field fixed in the segment term. Use I (16),(17) with zero sampling discrepancy, including the coefficient in the distance. Suppose on a polynomial interval the upper negative row Hessian on the joining segments is bounded by a common nonnegative function of integral $O(\log d)$ up to an individual relative stop $d^{-R_1}$. Suppose also the absolute base potential $|\Phi(\widehat Y_i)|$, with $\Phi=h$ in the even case, has such a bound. Then starting at distance and maximum relative error $\le d^{-H_1}$, the distance and relative errors remain $\le d^{C_1}(d^{-H_1}+\epsilon)$ for sufficiently large $H_1,H$. Indeed stop also the distance at $d^{-R_2}$ with $R_2$ exceeding the duration exponent plus 10, absorb the cubic and quartic as in rule 1 using $S_{\rm real}=O_B(d)$, integrate, then use the individual calculation in II (7) or IV (1) with field difference $O((1+\sqrt d)J_0)$ by I (16). This excludes both stops. Exponents may depend on $P$ here. To verify the segment bound one can use the Hessian at the exact row plus $O(k+d)$ times relative distance by I (4) and the radial block formula in I for the even part, adding $O(|\omega|)$ for the odd part when present. To replace a finite field by an even comparison field in an upper Hessian estimate, a value and spherical gradient discrepancy $\xi$ gives an extra $O(\xi+\sqrt{K\xi})$ if both masses plus $k$ are $\le K$. Indeed the spherical Hessians are $CK$-Lipschitz under parallel transport by I, so difference quotients of the gradient along geodesics with length $\sqrt{\xi/K}$ give this bound. This argument also works with $K=O(k)$ independently of $d$.

More explicitly, for two runs with the second as base, use its potential $\Phi=h+u\cdot\omega$ in the joint case. Put $D_1=D\mathcal A(\Theta)(\Theta-Y)$ for the product student map of I. The field difference term in the distance calculation is
$$
 -\langle D_1,\mathcal A(\Theta)-\mathcal A(Y)\rangle
 \le -\tfrac12\|D_1\|^2+C(\sqrt{S_{\rm real}}J_0^3+J_0^4).
$$
The remaining field term is bounded by the upper Hessian of the negative potential, with zero coefficient block. If the second run is forced as well, use the sum of force bounds in rule 1, including $O(\epsilon)$ in the base log length derivative. With $a$ the common nonnegative curvature bound, the individual inequality becomes
$$
 \Delta_i'\le (a+2|\Phi(\widehat Y_i)|+C\epsilon)\Delta_i+
 C(1+\Delta_i)((1+\sqrt d)J_0+\epsilon).
$$
Thus the same polynomial estimate applies. In the Hessian replacement one may truncate the difference quotient length at one, since a discrepancy $\xi\ge K$ already pays for the full Hessian. The odd potential adds curvature of norm $O(|\omega|)$ directly. These estimates concern the Hessian with the residual fixed. The variation of the residual itself was included in the pairing.

In particular, on an interval of length $\le d^p$ with upper bounds $a$ and $\sup_i|\Phi(\widehat Y_i)|$ of integral at most $K_0\log d$, the first integration uses
$$
 (J_0^2)'\le (2a+C\sqrt d\,d^{-R_2}+Cd^{-2R_2}+(1+d^p)^{-1})J_0^2+
 C(1+d^p)(1+d)\epsilon^2 .
$$
For $R_2>p+10$ this gives $J_0\le d^{C(p,K_0)}(J_0(0)+\epsilon)$. Substitution in the individual estimate and integration while $\Delta_i\le d^{-R_1}$ gives the same form of bound with enlarged exponent and initial maximum relative error added. Taking input errors smaller than both tests divided by these factors excludes first contact. The inequalities hold on every prefix on which the hypotheses hold.

### Bounded and small range, both models

For bounded $k$ use the uniform continuum of I. Stop it at the deterministic first time $\|G\|\le\delta_0$ with $\delta_0=\min(1/4,\sqrt c/4)$. By Theorem I of I with absolute loss tolerance $\mu^2\delta_0^2/2$, and the integral bound after I (19) with $d\ge2k$ eventually, its duration $t$ and $\int_0^t A_0$ are bounded by $C_{B_0}\log(2d)+O_{B_0,k,c}(1)$. Use its sampled characteristics as in I (16) to (19). Each independent pair contributes exactly the original even sample and zero odd sample. On $S(0)\le2B_0d$ use the common energy bound and stop the distance at $d^{-2}$. The added nonlinear coefficient integrates to $o(1)$. By rule 1 and I (17) the supremum squared distance is at most
$$
 C_{B_0,k,c}d^{C_{B_0}}\left(\int_0^t N^2+\epsilon^2\right).
$$
By I (18) the integral and $N(t)^2$ are together at most $C_{B_0,k,c}d^{C_{B_0}+1}/m$ except with probability $d^{-1}$. Increase $P,H$ so the distance is $o(d^{-2})$. This excludes the stop and gives endpoint residual norm at most $2\delta_0$ by I (16), hence $L\le c/2$. Only the additive constant in the bound on $t+\int A_0$ depends on the bound for $k$ along a bounded subsequence. Exponentiation therefore leaves the powers of $d$ independent of this bound.

Now let $k\to\infty$ in II's range $k\log(2k)\le(\log d)^3$. We show that rule 2 applies over the whole run through II's common endpoint. Thus in this range even the full parameter error can be made smaller than any prescribed inverse power of $d$. It suffices to check integrated upper curvature and absolute potential along the exact finite run. Opposite copies trace it exactly in normalized time. Use II with $D=\min(\sqrt k,\log m)$, $q=D/k$, $W_0=(1+k/D^2)\log k$, $t_b=\log(\sqrt d/(C_B\sqrt k))$ and $t_s=3k/(2h_c)+(h_c-\lambda D)/(4\beta)$ after $t_b$, where $h_c=\min(\sqrt{6\beta k},\log m)$ and $\beta=(\pi-3)/2$. The duration $T_p$ starts at $t_s$ and ends when the largest reference axis mass reaches $k^{-10}$.

* To $t_b$ use I's bound $CA_0$ with integral $O_B(\log d)$ as in II. In passing to the exact finite field, the output discrepancy from the continuum is at most $N+C(1+\sqrt d)J_0$ by I (16). The integral of its square is $d^{O_B(1)}m^{-9/10}$ by the uniform start proof in II. The sampled reference mass is also $O_{B_0}(d)$ by the distance bound and the exact sample mass bound. Indeed $\int\sqrt{K\xi}\le \sqrt K\,t_b^{3/4}(\int\xi^2)^{1/4}$, with $K=O_{B_0}(d)$ and $\xi$ bounded by a constant times the output discrepancy. Thus rule 2 costs a negligible additional integral for large $P$.
* From restart to $t_s$ the exact field differs from II's (11) field by at most $e^{-.9\lambda D}$ in value and spherical gradient by the comparison through (13), including the omitted mass. The Hessian replacement with $K=O(k)$ costs $o(1)$ in integral as $\log k=o(D)$. At any direction the upper negative row curvature and absolute potential in this field are bounded by
$$
 C((1+t)^{-1}+q+\max_{j\le k} u_j^2).
$$
Use II (3),(5),(11) and the block proof of II (9), inserting the actual test maximum in the higher teacher terms. Use II (8) when that maximum exceeds $1/4$. If $k/D^2\le10$ the duration is $O(D)$, covering exceptional rows too. Otherwise $D=\log m$, exceptional rows are absent and every nonbackground score is $\le D+C\log k$. In II's scalar upper comparison before (16) use the same initial maximum $2(D+C\log k)(1+Cq)/k$ for every tail row. Its integral to $x_0$ is $O(\log k)$ by the cubic-coordinate estimate $x'=x^2/3+C x^3+C x/k\ge x^2/3$ for the scalar solution. Travel time is at least $3k/(2D)-O(W_0)$ by (16). Since $h_c=D$, at most $O(D+W_0)$ time remains. Background directions obey the $O(q)$ bound by (11) and relative coupling. This controls the integral of the simultaneous maximum, even if different rows are large at different times.
* During the interval of length $T_p$ after grouping the duration is $O(D+W_0)$ and the comparison field is globally bounded as in II (8) and (21)'s proof. After that hit use (27) in (8), of integral $O(W_0+\log k)$. In both intervals II's transfer gives exponentially small output discrepancy (the pre-hit bounds on $M,J_0,N$ and the final displayed transfer bounds), so rule 2's Hessian replacement is integrably negligible. The comparison covers all omitted rows by the global bound. Here $W_0=O(D)$ and $D\le\log m=O_P(\log d)$. In both uses of exponential discrepancy the durations are at most polynomial in $k$, and $\log k=o(D)$ absorbs the factors of $k$ from the Hessian estimate.

This verifies rule 2, taking $R_1$ larger than the horizon exponent plus 10. The selection, grouping, separate mass tests and sampling of II are applied solely to the exact run. At $t_s+k^{100}/2$ after $t_b$ the transfer in II gives vanishing endpoint loss, so the perturbed loss is below $c/2$ by I (16).

### Intermediate and large ranges for the even system

Outside II's range put $D=\log m$, $h=\log k$. The intermediate range is $h\le(\log D)^{40}$ and the large range is its complement. Indeed $kh^2/D^3>(\log d/D)^3h^2/(h+\log2)\to\infty$. Thus $D\le\sqrt k$ eventually. In the intermediate range $D$ exceeds every fixed power of $h$ and $d$ every fixed power of $k$. In the large range $k$ exceeds every fixed power of $D$, including when $k=d$. Use III's scales, calling its angular exponent $A_r$. In the large range $M=d$, $A_r=\alpha D$, $N=\lceil D^3h^{1.5}\rceil$, $N_1=\lceil D^{12}\rceil$. In the intermediate range $M=k$ after the uniform start, $s_0=D/h^{30}$, $A_r=D/h^{34}$, $N=\lceil D^3/h^8\rceil$. Use III's background cuts, scored labels, reference, clocks, envelopes and stopping table. We specify the modifications to the estimates below. Up to reset use (P). After reset a rowwise force bounded by
$$
                         e^{-30 A_r}|z_i|                                      \tag{45}
$$
suffices through the end of III Lemma 17, even if it is only given on a prefix. Here and below references to (1) to (44) and Lemmas 1 to 17 are to III unless otherwise indicated. The transfer means strict improvement of the tests up to the available endpoint and the stated conclusions for any stages completed by then. In the large range $P$ is large enough that fixed powers of $M=d$ used in III are absorbed with its stated slack. In the intermediate range $M=k$ and $A_r/\log k\to\infty$. Use the actual $O(k)$ mass bound on this interval. For (P) this follows from $L=O(k^2)$ at reset and the common energy inequality above thereafter, or by the comparison stops. For (45) alone use the comparison stops, since the retained mass is bounded by the reference mass, sampling and distance and the omitted mass by its test.

#### Starts, Lemmas 1 to 3

All label events and deterministic comparisons are unchanged. Use rule 2 up to reset for both models. In the large range Lemma 2 gives the integrated upper bound $O_{B_0}(\log d)$ on segments near the tests, including the tail. The even field discrepancy of the exact finite run is bounded by $d^{O(1)}e^{-.4\eta D}$ from the background distance, omitted mass and sampling in that lemma. Its Hessian replacement costs $o(1)$ in integral. In the intermediate range use the uniform argument for II up to $t_b$. For the subsequent restricted start the scalar solution in Lemma 3 bounds the simultaneous maximum and has integral $O(h)$. Thus II (3),(5),(8),(9) give an integrated bound $O(h)$ as in the small range, with $q_0=D/k$ replacing $q$. The field replacement on this interval costs $k^{O(1)}e^{-.35s_0}$ by Lemma 3. In detail the scalar bound for the maximum normalized teacher square uses $x(0)\le2(D+Ch)(1+O(q_0))/k$ and $x^\prime=x^2/3+Cx^3+Cx/k$ through $t_*=3k/(2D)-C_*kh/D^2$. Its integrated value is $O(h)$, while $\int_0^{t_*}((1+t)^{-1}+q_0)\,dt=O(h)$. Only the uniform part of II is used before this restart, in the range justified at the beginning of Lemma 3. In both ranges we can therefore require distance and maximum relative error from the exact finite run at reset below $d^{-J}$ for any fixed $J$ chosen after $P$, by increasing $H$. This includes the coefficient in the paired case.

#### Reset data

The tests $d^{-10}$ in Lemma 2 and the uniform and restricted start stops of Lemma 3 need only be run on the exact trajectory. Add $O(d^{-J})$ at reset to the actual Frobenius and relative errors and to the direction errors. The start proofs have slack before weakening to $e^{-.4\eta D}$ or $e^{-.6s_0}$, respectively. Log mass errors change by $O(d^{-J})$. In (6) to (8), the moduli are at least a constant times $\sqrt{s_0/k}$ for the indicated scores, so the additional reciprocal error is $\le k^{O(1)}d^{-J}$, also after scaling. This is $o(h^{-10})$. In the unscaled one-sided (7) enlarge its constant by one. The other coordinates in (8) gain at most $\sqrt k\,O(d^{-J})$, absorbed by the additive slack. For (5) use the deterministic test unchanged, with the additional relative error charged at the initial lift in (19). These errors are smaller than the required exponential tolerances for $J$ sufficiently large. No variable in a deterministic cut is recomputed from a perturbed direction.

In the large range the labels are the original independent standard normal vectors $q$ and scores are $q_j^2/2$. In the intermediate range the scores are $k(v_j^0)^2/2$ with $v^0=q_T/|q_T|$ the initial normalized teacher projection. In both ranges order columns by increasing $\max_i q_{ij}^2/2$, and write $I_z$ for the prefix of size $z$. Restrict the original background of Lemma 2 or 3 further by the prefix and subset cut preceding (9), with the original integration weights. It retains all sampled background labels on the event of Lemma 1. Its cost $M^C e^{-c_2N}$ in moments is negligible. The order and all deterministic background initial data are fixed for the subsequent comparison, even if the actual directions lose all sign symmetry.

#### Reference and moment tests

Keep the original Gaussian order and prefix cuts. Transport the background with the current assigned line masses. Assign a real tail row once at its first chord distance $\le e^{-A_r}$ from a signed teacher, using its current and subsequent actual squared length. Only comparison rows are placed on the lines. Let $a_j$ be these masses summed on line $j$, $b_j$ the teacher second moments of the background, $B=\sum b_j$, $c$ the common complement moment, $kn=(d-k)c$, $X_j=a_j+b_j$ and $l=2(k-S)$ with $S$ now the reference total. Use zero for $n,c$ if $k=d$. Write $\tau_j$ for the first cap ($u_j^2\ge .9$) on axis $j$, $\sigma_j$ for the first $a_j\ge .1$, $t_L$ for the first time at most $N$ lines remain unlearned, $T=\max_j\tau_j$ in the intermediate range, and $t_f$ for the learning endpoint of III. All these times use the perturbed rows. Measure field error by the sum of the uniform even field discrepancy and a constant times the relative force bound, so it controls the log mass and projected velocity errors together. In (11) the extra half-log error is $O(e^{-30A_r})$, already inside $O(M^Ce^{-A_r/2})$. The assigned masses are absolutely continuous between jumps, with the same polynomial variation bound. Lemmas 4 and 5, including subtraction of cumulative jumps, moving faces, integral tests, support cuts and (17), use only these errors and deterministic background equations. The sharper averaged envelope in Lemma 8 still applies. If the relative force is $\lambda_0$, the additional angular velocity is $P_{u_i^\perp}\mathfrak e_i/|z_i|$ and the half log mass error is $u_i\cdot\mathfrak e_i/|z_i|$. Both have norm at most $\lambda_0$. Thus every use of a uniform field error in a real velocity bound can include $\lambda_0$, leaving the field itself unchanged for output pairings. No derivative of a perturbation is taken.

More explicitly, $Q_j^0=q_j^2$ or $k(v_j^0)^2$ respectively, $L_v=\sum b_jQ_j^0$, $h_t=\#\{j:\sigma_j>t\}$ and $W=B$ in interval 1. In the large range interval 1 ends at $t_L$, with the time and clock limits (9). Write $B_*=\inf_{0\le v\le t}B(v)$. Then
$$
 F=K(1+\eta D)/B_*+K_2(D/k)e^{-.001t}.
$$
For the following $T_+=D h^{.65}$ time units use $W=N/(1+T_+)$ and $F=K'D/W$, ending at $t_f=t_L+T_+$. In the intermediate range interval 1 ends at $\min(T,t_L)$ and has clock limit $D^2\int dt/B\le C_{15}h$. If $t_L<T$, allow at most $D/h^6$ further units to $T$ with $W=N/(1+D/h^6)$. From $T$ use $W=D^2/h^6$ until $t_f=T+(D+s_0)/(4\beta)$ with $\beta=(\pi-3)/2$. Throughout these intermediate intervals put $q_0=D/k$, $W_0=kh/D^2+D$ and
$$
 F=K(q_0+s_0/\inf_{0\le v\le t}W(v)).
$$
These definitions apply as the indicated endpoints are reached. The constants are those of III. The provisional mass and envelope tests give $S\le 2k$, $B\ge .75 h_t$ on interval 1 and $\int F\le\iota$. The moment calculation under these tests has exactly the form
$$
 a_j'=2a_j(l+g(1-a_j)-b_j+\epsilon^a_j),\quad
 b_j'=2b_j(l+1-X_j+f_j),\quad c'=2c(l-c+f_o).
$$
Here $g=\pi-2$, $f_j,f_o$ are the squared coordinate weighted averages of (3)'s remainders and $\epsilon_j^a$ is the mass weighted average of the deviations of assigned half log rates from $l+g(1-a_j)-b_j$. At an empty line take the reference pole correction. Subtracting accumulated injection adds at most $M^C e^{-10A_r}$ to drifts. Thus the tolerance $2F$ for the adjusted equations in Lemma 4 covers (45), since $F\gtrsim1/k$. By (12) each waiting axis has $b_j\ge .799$, so $B\ge .799h_t$. The support argument uses (10) on interval 1, the bounds at crossing thereafter and (40) if intermediate interval 2 occurs. It improves $|R_i|,|f_i|,|f_o|,|\epsilon_j^a|\le F$ with the same envelope choices. At reset the omitted sample mass is bounded by the tail count times the maximum mass from the start, and the initial field test follows from this, the initial distance and the sampling estimate at zero. These estimates are conditional on the distance, support and budget tests, which will be improved on the same prefix.

#### Sampling and distance

Lemma 6's path family, interpolation stops and net are deterministic, with the same variation and density bounds. The endpoint and forcing mesh $e^{-.3D}$ and the two deterministic interpolation stops $M^{-110}$ need no enlargement. Here $J_0$ includes the sampled background differences and the differences from the signed poles at actual length on assigned rows, with all other tail rows omitted. For the actual squared distance, background forcing costs $C\sqrt k e^{-30A_r}J_0$. On assigned rows differentiating $r|u-e|^2/2$ adds at most $Ce^{-30A_r}r(|u-e|^2+|u-e|)$ per row. Sum by Cauchy-Schwarz and apply rule 1 with $T_0=2k^{100}$, adding at most $M^{O(1)}e^{-60A_r}$ to the squared source. The negative output square uses only the even field difference and is unchanged. Individual angles and background relative comparisons gain $O(e^{-30A_r})$ and $O((1+\Delta_i)e^{-30A_r})$ respectively. More explicitly the extra terms before Young's inequality are bounded by $C e^{-30A_r}(\sqrt k J_0+J_0^2)$. After it the added linear coefficient has bounded integral. Together with the original nonlinear terms at the $e^{-3A_r}$ stop, this yields
$$
 \sup J_0^2\le M^C\left(J_0(0)^2+e^{-2A_r}I_{\rm inj}
       +k^{100}(e^{-2D/5}+\sup M_u^2+M^C e^{-60A_r})\right)
$$
where $I_{\rm inj}$ is cumulative injection and $M_u$ unassigned tail mass, both tested at $e^{-10A_r}$. Thus $J_0\le M^Ce^{-6A_r}$, effective field error $\le e^{-5A_r}$, and the same strict improvements hold. At jumps the squared cost is still at most injected mass times $e^{-2A_r}$.

In particular the angular inequality in Lemma 6, integrated from each assignment, gives chord distance $\le M^C(e^{-A_r}+e^{-5A_r})<e^{-A_r/2}$. The background comparison after multiplying by $\sqrt m$ gives relative error at most $M^C(e^{-12A_r}+e^{-5A_r})<e^{-A_r}$, using the lower density bound and, for the paired sample, a fixed factor $\sqrt2$. On the provisional $J_0$ stop the nonlinear coefficient costs $O(k^{100}(\sqrt k e^{-3A_r}+e^{-6A_r}))=o(1)$ in integral. In particular these estimates use no decrease of the finite loss.

#### Lifts and clocks

For a tail direction put $u_p=\sqrt{d_p}y_p/Z$, $Z^2=\sum_p d_p|y_p|^2$. The scales $d_p$ are $b_p,c$ in the two blocks in the large range, and $b_p(t)/b_p(0),n(t)/n(0)$ in the intermediate range. Omit an empty complement. The initial $Z$ is the unscaled deterministic test length in (5) or $\sqrt k$ respectively. Choose $Z^\prime/Z$ as in Lemma 7. The diagonal rate of $y_p$ is $(1-a_p)G(u_p)-V_p/u_p-f_p$, with the teacher term omitted and the corresponding complement errors off the span. Here $G(x)=\arcsin(x)/x-1$ with $G(0)=0$ and $V$ is the background integral of the higher order kernel as in III. Equation (19) gains a vector of norm $\le M^Ce^{-30A_r}|y|$ by the same $Z/\sqrt{d_i}$ projection. It lies inside the existing allowance with the field test. All uses before cutoff use the absolute error $e^{-1.8A_r}$, and after cutoff the normalized bound in Lemma 7. The log ratio of radius to $Z$ in Lemmas 8 and 12 gains $O(e^{-30A_r})$ since the angular error is tangent. The pre-cap integrals, scalar comparisons (20), (22), contraction, gain and delay (23),(38),(39) thus retain their errors. In Lemma 9 the transposition argument (24),(25) concerns only the background driven by line masses bounded as there. The real cubic comparisons (27),(28) and reciprocal derivatives (30),(31) are before cutoff with inverse-polynomial or larger leader modulus. The additive lift error is already allowed there. The same applies to the winner comparison in Lemma 11, and Lemmas 13 to 15 through (41) in the intermediate range. The common clocks use actual reference moments and need no time derivative of their errors. Lemmas 10 and 15 are deterministic implications of those estimates and the original Gaussian events, including the exceptions chosen after integration. In particular, for a reciprocal $K_1/y_i^2$ the direct extra derivative is bounded by $2K_1 M^C e^{-30A_r}|y|/|y_i|^3$. For the timed leaders $K_1\le 3M^2$, $|y|\le M^{L_{\rm cut}}$ and $|y_i|\ge M^{-C}$. The integrated cost is below $e^{-10A_r}$ by the choice of $P$. The upper log rate for $|y_i|+e^{-A_r}$ at small coordinates pays at most $e^{A_r}$ times the additive error. Beyond cutoff the bound on normalized small coordinates is a fixed multiple of $M^{1-L_{\rm cut}}+e^{-A_r}$ by the cubic inequality in Lemma 7, with the added force included in the existing $M^C e^{-2A_r}$ term. The error in (27) from the added force uses the bounded scalar stability factor on the other coordinates. Consequently the precisions $D^{-1.94},h^{-1.08}$ in (26), $h^{-.90}$ in Lemma 11 and $h^{-4}$ in Lemma 14 are retained. The common clocks use the new moments in their denominators. For clarity the large range clock is $x(0)=0$, $x^\prime=D^2/(B\mu(x))$ with $\mu(x)$ the expectation of the truncated function $\phi_x$ in Lemma 1. The intermediate cap clock is $\mathcal X(t)=D^2t_*/k-9/8+D^2\int_0^t ds/B$, extended constantly to negative times. In particular the delay shift $D/(4\beta)$ with uncertainty $O(h)$ in (38),(39) still costs $O(D^2 h/N)$ in the intermediate clock. The early count and all waiting tests close on the stopped prefix.

For the early large range count, the scalar inequality for $Y=|y_j|+e^{-A_r}$ up to $Y^2=D^4$ still has coefficients $C/k$ and $(1+C/D)/(6k)$ on $Y$ and $Y^3$. It forces a score $\ge D+\kappa C_E\log D$ for reaching $d^{-20}$ in axis mass by $E_0+k/D^2$, where $E_0=3k/(2D)-C_Ek\log D/D^2$. The upper count is strictly below $kD^{-50}$ on the event of Lemma 8. The log ratio test at one in Lemma 9 concerns matched deterministic labels, giving $O(D/k)$ from the integrated inequality there. Neither calculation relies on comparison between two perturbed directions by reflection.

The timing estimates concern a row up to the first cap on its axis by any row. If a line has learned, apply the estimate at its first cap. For a line still waiting, apply the winner inequality at the earlier time guaranteed free of caps by (23) or (38). In the large range moving back $C_4D$ costs $O(D^3/n_*)$ in the clock, with $n_*=N_1$ or $N$. In the intermediate range the clock is evaluated at $(t-D/(4\beta))_+$ and the uncertainty costs $O(D^2 h/N)$. Use (39) only for an observed hit in interval 1. Thus (32) and the inclusions in Lemma 15 apply on both sides of any proposed crossing. The age sums in Lemmas 10 and 15 then improve $L_v\ge c_3B$ and give $B\asymp h_t$ and the sampled upper bound $L_v\le CB$. In particular $h_{t_L}\sim N$ at a crossing in interval 1. The clock stops are excluded by the survival estimate in Lemma 10 and the uncapped winner estimate in Lemma 15. With the crossing data the remaining cap times in the large extension and intermediate interval 2 are bounded respectively by $O(D h^{.60})$ and $O(D/h^7)$, less than $T_+=D h^{.65}$ and $D/h^6$. These implications are used only if the corresponding times are available. The mass delays fit within the large extension or the intermediate interval of length $(D+s_0)/(4\beta)$ after $T$.

#### Mass budgets and switches

The direct perturbation changes the log gain bounds used in Lemmas 8 and 16 by at most $O(k^{100}e^{-30A_r})$. The exceptional-set grid in Lemma 16 uses the same bounded speed of $b_i$. Activation and comparison-row calculations (42),(43) use (19) with the same lower modulus and additive slack. The exclusions are uniform in the weights, followed by the time grid of the realized continuous $b_i$. Hence the bound $k^{11}$ on exceptional labels holds over the whole past of each endpoint. The lower mass bound for the comparison rows integrates growth from cap entry, including the period before assignment. The reverse clock comparison for the rows at score $1.01\lfloor s_j\rfloor$ saves $(\tfrac32(1-1/1.01)+o(1))k/s_j$ in (42). Thus the bound in (43) uses the same $O(h+1/\rho)$ allowance, $\rho=h^{-40}$. The log gain estimates $.9\sum_{\mathcal J}\lfloor s_i\rfloor$ on regular rows and $.92D$ on exceptional rows retain their slack. Thus the original bin sum gives the bound $e^{-.05s_0}$ in Lemma 16. In the large range the upper log gain before assignment remains $C\log d+C A_r$, giving the budget by the same choice of $\alpha$. At a proposed jump apply these mass bounds through its left history, count all incoming rows in that budget, allow the full jump in distance and adjusted moments, then apply the waiting estimates on both sides, exactly in the order of III's stopping table. No use of post-switch bounds is needed to justify a switch.

#### Continuation

At $t_f$ cease assignment, split each line in its current proportions and use autonomous comparison radii. The tests on $F_+$ in Lemma 17 and the autonomous calculation (44) do not involve the real field. The omitted log gain has additional integral $O(k^{100}e^{-30A_r})$. Apply rule 1 to the last squared inequality of Lemma 17 adding $M^{O(1)}e^{-60A_r}$ inside its braces. Both $e^{-A_r}$ stops still improve and the transfer error is $o(k^{-100})$. The normalized even residual is $O(k^{-99})$ at this endpoint by (44).

All comparisons on stopped intervals apply also to two opposite initial copies of half mass per draw in the even system, with separate errors satisfying (45). Use $D=\log m$ as before. Counts and squared mass bounds use the independent labels, each duplicated at most twice. For (2) rank the integrated upper bounds from (29) or Lemma 14 once per independent label. They depend only on that label and the common history. Mark both copies of each exceptional label. The exceptional column count is unchanged since a label can contribute on only one candidate column in these estimates. In the grid argument allow twice the exception count. The first cap can use either copy and the winner estimate can use a fixed one. In Lemma 1 the order omitting one draw omits both copies. Halving starting masses changes log gains required by at most $\log 2$, absorbed in the stated delays. The background interpolation uses the exact duplicate average. These changes allow separate assignment times for the two copies. In particular the comparison at a cap only needs one copy of each selected label for lower mass bounds.

## Opposite pairs in the two remaining ranges

Use the even comparison conditional on a stop for $\omega$ in the learning interval. The difficulty is that an exponentially small mass at assignment can subsequently gain an exponential factor. We keep the fractional difference of the two masses through this growth. An imbalance can feed later arrivals via $\omega$, so a polynomial bound on each individual response alone would be insufficient.

In this section put $h=\log k$ and keep $D=\log m$ of III. Work from reset until $t_f$ in the large range, and until the earlier of $T,t_L$ in the intermediate range. The remainder of the intermediate learning time is $O(D)$ and will be handled separately. Write $B$ for the moment sum, $F$ for III's envelope, and $A_r$ for the angular precision exponent. The following convention clarifies the precision requirements. A negligible coefficient means bounded by $k^{-R}$ with a fixed arbitrarily large required exponent $R$, chosen **before** increasing $P$. Constants and exponents in polynomial-in-$k$ estimates below are independent of sufficiently large $P$. Indeed $D\le k^{1/2}$ here, the durations from reset under consideration here are $O(k)$, $h\le D$, and the estimates will use no dimension factors. Thus $k^C e^{-c_1 A_r}$ for any fixed $C,c_1>0$ can be made negligible. For the input at reset and direct forcing we may demand any fixed inverse power of $d$ after fixing $P$, by rule 2 and (P).

In this section (1) to (44) refer to III by default. Write $\mathcal H(u)$ for its prescribed even potential on the sphere and $V$ for its higher order background term. In particular
$$
 \mathcal H(u)=-l/2+\tfrac12\sum_{j\le k}(X_j-1)u_j^2+
 \tfrac c2|u_o|^2-\sum_{j\le k}(1-a_j)H(u_j)+V(u).
$$
Here $H(x)=\sqrt{1-x^2}+x\arcsin x-1-x^2/2$, $G(x)=H'(x)/x$ by continuous extension, $\beta=H(1)$, $\delta=2\beta$, $g=1+\delta$, and $\beta_1=\pi/2-1$ in scalar formulae. These local functions and constants are distinct from the forcing exponent, residual vector and linear target. $V$ integrates $H(u\cdot w)$ against the background mass measure. A waiting axis $i$ has not yet reached $\sigma_i$. The first interval ends at $t_L$ in the large range and at $\min(T,t_L)$ in the intermediate range. The large extension lasts $T_+=D h^{.65}$ and uses $W=N/(1+T_+)$. On the first interval $W=B$. The envelope $F$ of III has bounded integral and dominates $1/W$.

Stop provisionally at $|\omega|=d^{-H_0}$ with $H_0$ large enough for (45) and all smallness conditions below. The even row equations have relative forcing at most $2|\omega|+C d^{-H}$. This is within (45). Thus the even transfer applies through the current stopped prefix, including the distance and field estimates. In particular we may use the bounds for completed stages and all conditional bounds up to the current endpoint. We will prove on every such prefix
$$
 \int|\omega|+\sup|\omega|\le k^{C} E,                                      \tag{46}
$$
where $E$ bounds the relative direct row forcing and absolute coefficient forcing, $|b-b_0|$ at reset and the maximum relative difference $|z_i+z_{m+i}|/|z_i|$ there. Use for $E$ the maximum of these bounds, including the normalized forcing tolerances, so that $E\le d^{-J}$ can be secured for any prescribed fixed $J$ by increasing the input precision. In particular this stop can be excluded. All arguments below are pathwise on these prefixes except for one additional uniform sampling estimate.

### Some variation bounds for the even comparison

Put $d_j^*=l+1-X_j$ on teachers and $l-c$ on the complement, $D_+=\max_j(d_j^*)_+$ including the complement. On this interval
$$
 \int D_+\le C,\quad
 \max_j({\rm TV}\,a_j+{\rm TV}\,b_j)\le C,\qquad
 \int |d_j^*|\le C(1+h) .                                               \tag{47}
$$
The last estimate uses (14),(15) and $\int^{\sigma_j} a_j=O(1)$ before learning, and $|X_j-1|\le |a_j-1|+b_j$ with (13),(14) afterwards. Off the span use $\int c=O(h)$ from the reciprocal formula following (13). We detail the stronger positive-part estimate. We use that a scalar filter $x'=p(t)(v-x)+e$, $p\ge0$, tracks a bounded variation input with $\int p|v-x|\le |v(0)-x(0)|+{\rm TV}\,v+\int|e|$, by differentiating $|v-x|$ (include jumps by the triangle inequality). Its variation is at most this bound plus $\int |e|$. Additive jumps of the output cost at most twice their variation.

Filter $l$ by keeping in its equation in Lemma 4 only the rate $4(S+1/2)$ and target
$$
 v=\frac{\sum(X_j-1)^2-\delta\sum a_j(1-a_j)-kn(1-c)}{S+1/2}.
$$
Call the result $\bar l$ with the same initial value. The omitted error is $O(kF)$ and total jumps negligible, so $\int|l-\bar l|\le C$ by damping. Put $U={\rm TV}\,\bar l$, $V_x,V_a,V_b$ the maximum individual variations of $X,a,b$. Here $n,c$ have bounded variation since their positive log rates when present are bounded by $C F$ by (11),(12), and they are bounded. All variations are finite on a prefix. In differentiating the denominator use $S=\sum X_j+kn$. In fact $|v|\le .05$ eventually by (12), $n=o(1)$ and $\max |X_j-1|\le .101$ (the square term and negative $a_j(1-a_j)$ part beyond one are small). Indeed $\max|X_j-1|^2\le .101^2$, $\delta a_j(1-a_j)\le\delta/4$ with negative part $O(F)$, and $S=k+O(1)$. Differentiating the numerator costs at most $.202 k V_x+(\delta+o(1))k V_a+O(k)$ in variation. The denominator contributes at most $(.05+o(1))V_x+O(1)$ after division. These bounds apply along linear interpolations at jumps as well. Filtering gives
$$
 U\le C+.26 V_x+.15 V_a .
$$
For $X_j$ the target at rate $2X_j$ is $1+\bar l+\delta a_j(1-a_j)/X_j$ up to integrable errors. Indeed $X_j^\prime=2X_j(l+1-X_j)+2\delta a_j(1-a_j)+O(F)$ between injections. The last term of the target has partial derivatives bounded by $.16$ in $a_j$ and $.045$ in $X_j$ by (12). For $a_j$ at rate $2g a_j$ the target is $1+(\bar l-b_j)/g$. Thus
$$
 .955 V_x\le C+U+.16 V_a,\qquad V_a\le C+(U+V_b)/g .
$$
Finally $w_j=1+\bar l-X_j$ satisfies $w_j'\le\bar l'-2X_jw_j+C(F+|l-\bar l|)$ since $a_j(1-a_j)\ge-CF$, with downward jumps. Compare all positive parts to the same convolution with rate $1.798$ and forcing $|\bar l'|+C(F+|l-\bar l|)$. Hence $\int D_+\le C+U/1.798$ using also $\int l_+=O(1)$. Since $b_j\le1-(1-\delta)a_j+CF\le1+o(1)$ by (12), $(b_j^\prime)_+\le2(1+o(1))(D_++F)$. Twice the positive variation plus the initial value gives $V_b\le C+2.24 U$. The coefficient on substituting these bounds in the inequality for $U$ is
$$
 \frac{.26}{.955}\left(1+.16\frac{3.24}{g}\right)+.15\frac{3.24}{g}<.823 .
$$
This proves (47).

### Linear response conventions and crude estimates

For a pair write $z,\tilde z$ for either member and the negative of its partner, fixing this choice throughout a response calculation. Set $x=(z-\tilde z)/\sqrt2$, and use $Y=\sqrt2 z$ as base row, of mass $r=|Y|^2$. The odd output of this pair is
$$
 T(Y)x+O(|x|^2),\qquad T(Y)=|Y|(I+uu^T),\quad u=\widehat Y .
$$
Indeed $|z|z-|\tilde z|\tilde z=T(z)(z-\tilde z)+O(|z-\tilde z|^2)$ and $T(\sqrt2 z)=\sqrt2 T(z)$. Interchanging the physical rows leaves $x$ unchanged. Their actual even field is common and even in direction, so the two even velocities in the difference equation are values of the same odd vector field at $z,\tilde z$. The two odd forces add with the same sign after subtraction. With $H_Y$ the Hessian of the negative row potential of the even reference at $Y$, the difference equation to first order is
$$
 x'=H_Y x-T(Y)\omega .                                                    \tag{48}
$$
In the rest of the proof we keep track of the errors in using (48). Use $\epsilon$ for the direct normalized error bound, excluding the odd term. On any prefix put $U_0=\int|\omega|$, $E_1=E+U_0$. The actual finite even field has value and gradient error $\le e^{-2A_r}$, so by rule 2 its Hessian error is $O(\sqrt k e^{-A_r})$. Taylor errors in (48), divided by $|Y|$, are bounded by
$$
 C\epsilon+C\sqrt k e^{-A_r}|x|/|Y|+
 Ck(|x|/|Y|)^2+C|\omega||x|/|Y| .
$$
Indeed use I's Lipschitz Hessian on directions and the Lipschitz derivative of $|z|z$. The estimate for the actual odd force follows from $(T(z)+T(\tilde z))/\sqrt2=T(Y)+O(|x|)$ in operator norm. The same estimates allow replacing the base trajectory in the homogeneous propagator by the solution driven by the prescribed reference field from its own reset value, provided the relative displacement is negligible.

We bound the homogeneous propagators needed for linearization. On background rows the upper row curvature is bounded by $C(D_++F)$ by the proof of III Lemma 6, using the exact diagonal quadratic part. The actual background directions have the same square bound up to a constant by the relative test. Relative propagation costs at most a polynomial in $k$ since the squared norms relative to reset vary by polynomial factors by (16) of III or the intermediate moment representation. On tail rows through our interval only one teacher coordinate $i$ can be large, by Lemmas 8 and 12. All others have squared maximum with bounded integral by (18),(20),(37) and the cutoff. Up to the first cap of this row or learning of $i$, whichever is earlier, $\int u_i^2=O(1+h)$ by (19) up to cutoff and the lower lift estimate (use $M=d$ in the large range only with the refinement below). After learning use $\int|1-a_i|=O(1+h)$. Outside the interval from cap to learning the higher teacher Hessian costs $C\max_j (|1-a_j|u_j^2)$ by the block proof of II (8) (when a square is large use the bounded pole estimate). To divide a homogeneous propagator from $s$ to $t$ by the length growth, add $\log(|Y(s)|/|Y(t)|)$ to its log norm bound. Before cap or learning this is $O(1+h)$ by the log mass identity of Lemmas 8 and 12, since $Z$ is polynomial above and below and the higher terms have integral $O(1+h)$. This uses the signed change of log radius and so includes the quadratic excesses $X_j-1$. After learning we need only an upper bound on this log ratio. The lower bound on $Z(t)/Z(s)$ proved below suffices, even beyond cutoff, since the higher terms now cost $O(1+h)$ by (14) and the transverse square estimates. For rows with no possible leader cutoff cannot occur. From cap to learning the upper **relative** curvature (upper Hessian plus $2\mathcal H(u)$) is bounded by $C(D_++F+|u-e|)$ with $e$ the signed pole, by the radial and tangential blocks and the pole inequality of Lemma 6. Here the variation from the pole costs $C|u-e|$ for the quadratic and teacher terms, by I (4) for the single large teacher term and the small-coordinate block bounds for the others. For $V$ drop its favourable projected Hessian and use (4) of III. In particular at the pole before learning the relative tangential block has upper bound $X_i-1+\max_p(1-X_p)_+-\beta_1(1-a_i)+O(F)<0$ by (12), the relative radial block is zero and the mixed block vanishes. The distance has bounded integral by contraction. These estimates apply on any subinterval.

Here is a dimension independent justification of the lift bounds used for this propagation. For the given direction and tangent error continue the scalar equation $Z^\prime/Z=l+\lambda$ with $\lambda$ the scalar removed in the projection of Lemma 7, even beyond the cutoff used in III for coordinate estimates. Define the lift by $y_p=Zu_p/\sqrt{d_p}$, so (19) continues to hold. In the large range retain $d_j=b_j$ on teachers and rescale the entire complement by $d_o=c(t)/c(0)$ when present. Its initial lift vector has entries $\sqrt{c(0)}q_p(1+O(k^{-1/2}))$, $p>k$, up to the sample coupling error in norm. The deterministic norm squared is $\le C D k n(0)$ by (5). The ratio $c(t)/c(0)$ and its inverse are polynomial in $k$ by (11),(14) and $\int c=O(h)$. Its diagonal errors are bounded in operator norm by (17), even without rotation symmetry. Also $b_j\ge k^{-C}$ by (13) and $R\ge k^{-C}$. At reset the error relative to the deterministic test in these lift coordinates has norm at most $k^C e^{-.4\eta D}$ after allowing the additional reset precision. The factors $1+O(k^{-1/2})$ of (5) remain in the deterministic initial data. In the intermediate range use the block convention of Lemma 7. All scales and their inverses in either representation are now at most $k^C$.

Every diagonal rate in (19) is bounded below by $-CF$, since $(a_j-1)_+\le CF$, and the transformed tangent error has norm at most $k^C e^{-2A_r}|y|$. Hence
$$
 (\log|y|)'\ge-CF-k^C e^{-2A_r},\qquad Z(t)/Z(s)\ge k^{-C}\quad(s\le t).
$$
This uses no upper bound on the leader lift after learning. The identity for $\log(\sqrt r/Z)$ in Lemma 12 follows by cancelling the common projection scalar and remains valid beyond cutoff. Prior to cap or learning, the other teacher lifts are $O(\sqrt D)$ by (20) or (37), and the complement contribution is polynomial in $k$ by its linear rate bound. The original cutoff cannot intervene here by Lemma 7. Since $u_i^2\le .9$, $Z$ and the leader lift are polynomial from above as well. The lower lift estimate gives $|y_i|\gtrsim\sqrt D$ for a possible leader. Integration of $(\log|y_i|)'\ge .9u_i^2/6-CF-k^C e^{-2A_r}$ proves the claimed $O(1+h)$ integral. If there is no possible leader, all teacher squares have integrable maximum and the same lower ratio bound suffices. For backgrounds, ratios of squared lengths are polynomial by (16) and the intermediate coordinate comparison, since the density is $\gtrsim W$ and at most polynomial in $k$. Thus these estimates introduce no $\log d$ in place of $h$.

Writing $P_Y(t,s)$ for the homogeneous propagator in (48), we have proved $\|P_Y(t,s)\||Y(s)|/|Y(t)|\le k^C$ on any subinterval. One may use the actual radius for this division, since its additional log drift has negligible integral. This also proves that the true maximum relative pair difference is $\le k^C E_1$. To see this, stop at $k^{-L}$ with $L$ larger than the propagator exponent plus 10, apply variation of constants to (48), absorb the linearized errors, then take $H_0$ and input precision sufficiently large. Comparing the base row to the prescribed-field trajectory by the identical Taylor argument gives relative error $k^C e^{-2A_r}$, from equal initial data. For backgrounds one can instead use the transported sample by the relative test. Consequently in relative responses and in summed odd output, errors from these replacements, initial data and direct forces cost at most
$$
                    k^{C} E+\text{negligible}\cdot U_0 .                  \tag{49}
$$
This follows by variation of constants once more, using the Lipschitz Hessian, $S=O(k)$ and the polynomial horizon. In particular the unforced test can be used to calculate the derivative of a tail trajectory with respect to a velocity impulse. Reversing a base direction preserves the bounds.

For example, writing $q_x=\sup |x|/|Y|$, Duhamel's formula before the relative stop gives
$$
 q_x\le k^{C_0}\{E_1+(e^{-A_r}+q_x+U_0)q_x\}
$$
with all duration factors included. Here $U_0\le Ck d^{-H_0}$. Choose the stop exponent greater than $C_0+10$ and take $P,H_0$ and the reset precision sufficiently large. This proves $q_x\le 2k^{C_0}E_1$. With the same argument for the change of base, each coefficient difference of size $\nu$ contributes at most $k^C\nu E_1$ to the response error. The summed Taylor remainder is at most $Ckq_x^2$. Both estimates give (49) since $E_1$ is small on the provisional stop. In these calculations one freezes the entire realized reference history when varying an impulse. There is no differentiation of its dependence on the rows or of hitting times.

For the replacement by a prescribed trajectory $\bar Y$, the relative displacement satisfies the same estimate with input $e^{-2A_r}$, since $Y$ follows the reference field up to that relative velocity error times an absolute constant. If $P_{\bar Y}$ denotes its propagator, the identity
$$
 P_{\bar Y}(t,s)-P_Y(t,s)=\int_s^t P_Y(t,v)(H_{\bar Y(v)}-H_{Y(v)})P_{\bar Y}(v,s)\,dv
$$
with the same radius weights gives a polynomial bound for $P_{\bar Y}$ in relative units and a difference at most $k^C e^{-2A_r}$ in those units. Indeed the Hessian difference is bounded by $Ck$ times the relative displacement, and its integrated product with the propagator bound is $o(1)$. For the transported background base one uses the relative test $e^{-A_r}$ instead. In particular these replacement errors in the response to $\omega$ multiply $U_0$. An absolute error of size $e^{-A_r}$ alone would not give (49).

### A transverse impulse before arrival

We prove the estimate needed to pass from one axis to another. Call the first interval of III (with $W=B$) the first interval here as well. In this interval $B$ is forward comparable from above, $B\gtrsim N$, $\int dt/B\le C/D$. For a tail row which reaches a cap on $i$ before its learning and in this interval, consider an impulse of unit time-integrated $\omega_j$ on another teacher coordinate $j$ at time $s$ before this cap. Require that $a_j$ has already reached $k^{-L_0}$, $L_0$ any fixed large constant. At a later time $t$ through this cap, or subsequently while $i$ is still waiting in this interval, the relative response is bounded by
$$
                       C\sqrt{B(s)/B(t)} .                               \tag{50}
$$
Here the cap time is that of this row, which can be later than $\tau_i$. The same estimate holds up to a still pre-cap endpoint for a possible leader $i$ while waiting, restricting to candidates of Lemma 13 in the intermediate range. It is important here to allow a change of time of arrival, even when the transverse coordinates themselves remain small.

We supply the details. Use the unforced test above, with $d_p=b_p$ on teachers in the large range, $d_p=b_p(t)/b_p(0)$ there in the intermediate range, and the complement scales of Lemma 7. Use its lift as in (19), writing $n_p=\sqrt{d_p} y_p$ for its components, $Z=|n|$, and $x=u_i^2$. This $n$ denotes a vector only in this calculation. Up to the cap, $Z^2\asymp B$, $|n_p|\le C\sqrt{D b_p}$ on other teachers, and $b_i\asymp1$. For the transverse sum use (20) and the sampled bound $\sum b_pq_p^2\le CB$ in Lemma 10 throughout the first interval in the large range. In the intermediate range use (37) and (41) for candidates. In the intermediate range a row used for a switch in this interval must have entered its own cap before learning, so is a candidate by Lemma 13. The upper bound on $Z^2$ follows by bounding the transverse sum and dividing by $1-x\ge .09$. It uses (20) or (37) through this individual cap, with no timing assertion for a later cap. For intermediate candidates the initial transverse teacher lifts are $O(\sqrt h)$ and the weighted sum uses the original Gaussian coordinates by Lemma 3. Complement squared norm is $O(D)$ there. In the large range the complement contribution is $\le C Dkn+o(1)$ by (5),(19),(20) and $\sum_{p>k}q_p^2\le4D(d-k)$. This is $O(B)$ since through $E_0$ one has $B\asymp k$, $n=O(k^{-1/4})$, and later $n\le C/(1+t)$. All estimates transfer to the unforced base by the preceding relative bound. For the lift, integrate the diagonal lift with no error, observing that the scalar defining $Z$ changes in log by at most $k^C e^{-2A_r}$ by the angular comparison. In the large range the initial exponentially small additive error in the other teacher lifts can be absorbed in $C\sqrt D$. The estimates hold up to the actual cap time with $x\le .91$. For a leader, $y_i^2\gtrsim D$ by (5) or Lemma 3 and the lower rate. Also
$$
 \int x^2\le C .
$$
Indeed $(y_i^2)'\ge c x y_i^2-CF y_i^2$. Remove the integrable linear term and use $x\le C y_i^2/B(t)$ at all earlier times by forward comparability. More precisely, for $Y_1=y_i^2\exp(C\int_0^v F)$ one has $Y_1^\prime\ge c xY_1$ and $x(v)\le C Y_1(v)/B(t)$ for $v\le t$. Integrating $x^2\le C Y_1^\prime/B(t)$ costs at most $C y_i(t)^2/B(t)\le C$.

For differentiating the paired potential we record a useful detail. In the diagonal lift rates the terms $V_p/u_p$ can be treated as functions of the squared coordinates with partial derivatives bounded by $C/B$ up to negligible operator errors. More precisely replace $H$ in $V$ by a smooth even function agreeing on $[-1/2,1/2]$ and having bounded derivatives through order four on $[-1,1]$. The spherical value, gradient and Hessian errors are negligible by the sign tail bound of III (4), since the projected singular Hessian of each kernel is bounded by I (4). The quotient error itself is negligible by the reflected arcsine bound in III (4). For this impulse calculation use the smoothed $V$ in the unforced test, leaving the background and moment paths unchanged. The change in the actual Euclidean test velocity per unit length and its row derivative is negligible by the spherical estimates and radial block formula. Thus the trajectory and its relative linear response change negligibly by the same polynomial propagation and Taylor argument as for (49), comparing Hessians at different directions using the original field. The lift scale also changes negligibly in log before cap by integrating its scalar equation (the ambient first derivatives on the sphere are Lipschitz by the arcsine angle formula). This avoids differentiating any singular ambient quotient. For the smooth part, pairing sign $p$ writes the quotient as $w_p^2$ times an average of $H''$ along the reflected interval. Pairing sign $q$ and using bounded fourth derivative bounds its derivative in $u_q^2$ by $Cw_p^2 w_q^2$, also for $p=q$ by symmetry of the interval. Integrate and use III (17)'s mixed moment proof. In the intermediate range for two teacher indices the same $C/B$ follows from the lower density $\gtrsim B$ on retained labels by (10), (11) and the moment representation in Lemma 5, with fourth moments of $\sqrt k v^0$ bounded. Complement indices cost at most $c=O(k/d)$ by rotation symmetry. These arguments also bound the tangential restriction of the ambient Hessian of the smoothed $V$ in norm by $C/B$ on this interval, using the quotient bound $C/B$ (pair signs as in III (4) with the mixed moments just proved) and the matrix bound $C|u_p u_q|/B$ for the remaining entries. On the large-range extension use $C/W$ instead. Negligible operator errors throughout this calculation are harmless by the crude polynomial propagator since the smoothed Euclidean response differs by less than any required inverse power of $k$.

In detail, for the smoothed function write $A_p=V_p/u_p$ and $t_q=u_q^2$. The sign average defining $A_p$ is the integral of
$$
 \frac{w_p^2}{2}\int_{-1}^1 H_{\rm sm}''\left(\sum_{q\ne p}u_q w_q+\theta u_p w_p\right)d\theta
$$
averaged over the remaining signs. The first derivative in $u_q$ vanishes at zero and the second is bounded by $Cw_p^2w_q^2$ before integration over magnitudes. This proves the bound for $\partial_{t_q}A_p$ including zero by taking limits. The Hessian is $\operatorname{diag}(A_p)+(2u_pu_q\partial_{t_q}A_p)_{pq}$, whose second term costs $C/W$ by Cauchy-Schwarz, with no factor $d$. For the original potential use spherical derivatives from I (4), subtracting the quadratic term, and the radial block formula. There is no need to evaluate an ambient second derivative at a pole. The exceptional sign error is bounded by $Ck e^{-\kappa/Q}$ plus the complement tail of III (4) where applicable, for support square bound $Q$. Here $Q\lesssim (1+\eta D)/W$ in the large range and $Q\lesssim s_0/B$ in the intermediate range. Thus $1/Q\gg h$ throughout. This also supplies the two-sided row Hessian bound $O(1/W)$ for the contribution of $V$ below.

Freeze the history, including $a,b,c$ and all switching times. The linear response to a unit impulse at $s$ means propagation with initial vector $-T(Y(s))e_j$ at $s$. In a neighbourhood of this unforced path up to the indicated pre-cap endpoint the smoothed lift has bounded first derivatives, with $Z$ bounded away from zero and all teacher squares bounded away from one. The variational equations follow by subtracting the integral equations, dividing by the impulse size and using bounded convergence and Gronwall. Choose the initial change in $n$ at the impulse to be $-Z(s)e_j$, projecting by normalization (the change of log radius is $-2u_j(s)$ and the direction change is $-e_j+u_j(s)u(s)$). Evolve thereafter by the unprojected lift rates
$$
 n_p'=[d_p^*+(1-a_p)G(u_p)-V_p/u_p]n_p
$$
with teacher term omitted off the span. Use dots for variations. Put $P_i=3/y_i^2$ with $\dot P_i(s)=0$, $L=\sum_{p\ne i}|n_p\dot n_p|$. In this computation $L$ denotes the indicated sum, primes differentiate time and dots differentiate the impulse amplitude at zero. For $s\le v\le t$ before cap, with arguments suppressed,
$$
 |\dot P_i|'\le CF|\dot P_i|+C L/B^2,\qquad
 L(v)\le C\sqrt{B(s)D}\,{b_j(v)\over\sqrt{b_j(s)}}
       +C B(v)D\int_s^v (L/B^2+x^2|\dot P_i|)\,du .                    \tag{51}
$$
The following calculation is for the smoothed test. Returning to the original response costs a negligible additive operator error as above. To verify the first inequality differentiate the leading term
$-b_i^*(1-a_i)(6G(\sqrt x)/x)(1-x)/\sum_{p\ne i} n_p^2$
in $P_i'$, where $b_i^*=d_i$ is the lift scale. At fixed transverse norm it is nonincreasing in $P_i$ because $(1-x)G(\sqrt x)/x$ decreases by the decreasing positive coefficients of the arcsine series after the linear term. Indeed the coefficients of $G(\sqrt x)/x$ are $\binom{2r}{r}4^{-r}/(2r+1)$ for powers $x^{r-1}$, $r\ge1$. At fixed $P_i$, the derivatives in the transverse squared norm cost $C/B^2$ on $x\le .91$. The other term is $2P_i(V_i/u_i+f_i)$. Use
$\sum|\dot{(u_p^2)}|\le C(L/B+B x^2|\dot P_i|)$,
$P_i x\le C/B$ and the derivative bound just proved. In fact $n_i^2=3d_i/P_i$ gives $|\dot{(n_i^2)}|\le C B^2 x^2|\dot P_i|$, and $\sum_{p\ne i}|\dot{(n_p^2)}|=2L$. Division by $Z^2\asymp B$ bounds both the normalized square variations and $|\dot Z/Z|$. The error $P_i\sum|\dot{(u_p^2)}|/B$ is bounded by $C L/B^2+C|\dot P_i|/B$ since $P_i\lesssim 1/D$ and $P_ix^2\le C/B$. For the second inequality separate the direct diagonal term in the variation of $G(u_p)$ on a transverse teacher. Writing $G(u_p)=g_2(u_p^2)$, this term in $\dot n_p'$ is $2(1-a_p)g_2'(u_p^2)u_p^2\dot n_p$. Put it in the scalar homogeneous propagator. It costs a bounded factor since $|g_2'|\le C$ there and $\int D/B\le C$. The remaining normalization term in the log rate costs at most $C u_p^2|\dot Z/Z|$ with $|\dot Z/Z|\le C(L/B+B x^2|\dot P_i|)$. Thus the remaining variation of each transverse log rate is at most
$CD(L/B^2+x^2|\dot P_i|)$
by $u_p^2\le CD/B$ on transverse teachers and the paired bound. Integrating the linear equation gives a contribution to $|\dot n_p(v)|$ bounded by $C|n_p(v)|$ times the integral of this last bound, since the extra homogeneous term has bounded absolute integral. The same holds at zeros directly. Multiply by $|n_p(v)|$ and sum, using $Z^2(v)\le C B(v)$. The direct impulse term is bounded using $|n_j(v)|\le C\sqrt{D b_j(v)}$ and the propagator of the scalar transverse equation bounded by $C\sqrt{b_j(v)/b_j(s)}$ by (11),(19) and $\int D/B=O(1)$. This proves (51).

With $I(v)=\int_s^v L/B^2$ we have $|\dot P_i|\le C I$ and the integral in (51) is $\le C I(v)$ by $\int x^2\le C$. Gronwall in $D\,dv/B$ therefore gives
$$
 I(t)\le C\sqrt{B(s)D}\int_s^t {b_j(v)\over\sqrt{b_j(s)} B(v)^2}\,dv
       \le C\sqrt{B(s)}\, B(t)^{-3/2}.                                   \tag{52}
$$
For the last inequality, the part of $[s,t]$ preceding $\sigma_j$ has at most $C_{L_0}\log k$ time units by positive growth and $b_j(s)\asymp1$ if this part occurs. Its cost satisfies the bound since $B(t)\gtrsim N\gg D h^2$. After the hit use $\int b_j(v)^2\,dv\le C b_j(s)$ by the minimum of forward comparability and the age bound (13), and $\int_s^t B^{-4}\le C/(D B(t)^3)$. Indeed for $v\ge\max(s,\sigma_j)$,
$$
 b_j(v)\le C\min\{b_j(s),(1+v-\sigma_j)^{-1}\}.
$$
Splitting the age integral at $1/b_j(s)$ proves the first square estimate. Forward comparability gives $B(v)\gtrsim B(t)$, hence the second estimate from $\int B^{-1}\le C/D$. Cauchy-Schwarz cancels both $\sqrt{b_j(s)}$ and $\sqrt D$ in (52). The part before learning contributes at most $C_{L_0}\sqrt{B(s)D}\,h/B(t)^2$ and is absorbed uniformly for fixed $L_0$.

Now $|\dot n_i/n_i|\le C B(t)x(t) I(t)$. The norm of the transverse variation divided by $Z(t)$ is at most $C(\sqrt{B(s)/B(t)}+D I(t))$ by the integrated log rate calculation. This proves the angular bound. For the radius use III Lemma 12's identity for $\log(\sqrt r/Z)$. The variation of its right hand side is bounded by
$$
 C(x+D/B)(L/B+B x^2 I).
$$
Indeed $2H(u)-uH'(u)$ has derivative $O(u^2)$ in $u^2$ up to square $.91$, and the $V$ terms use the paired derivative bounds. To integrate the $xL/B$ term, (51) gives $L/B\le C\sqrt{B(s)D}/B+CD I$, and Cauchy-Schwarz applied to the impulse term gives
$\int x\,\sqrt{B(s)D}\, b_j/(\sqrt{b_j(s)}B)\le C\sqrt{B(s)/B(t)}$,
using $\int x^2\le C$, $\int b_j^2/b_j(s)\le C_{L_0}(1+h)$ and $D(1+h)\lesssim B(t)$. In particular the factor $C_{L_0}\sqrt{D(1+h)/B(t)}$ can be bounded by one eventually. The remaining $D I(t)\int x$ is bounded as desired since $\int x=O(1+h)$ and $D(1+h)\lesssim B(t)$. Use (52) at the integration point and $\int x^2\le C$ for the $B x^2 I$ terms, and $D I(t)$ for $D L/B^2$. The initial variation of $\log(\sqrt r/Z)$ is $-u_j(s)$. Adding the variation of $\log Z$ proves (50). From the individual cap to learning, or the end of the available interval, relative propagation costs only a constant by (47), the integrable angular distance and the pole block estimate above. This also handles impulses after cap, since $B(t)\le C B(s)$ and $\|T(Y(s))\|\le2|Y(s)|$. The pre-cap assertion in the intermediate range is used only for the indicated candidates.

On the large-range extension from $t_L$ to $t_f$, relative propagation for a possible leader still waiting, up to cap and then learning, costs at most $D^C$. If the row has not reached its cap at the crossing, the norm of the transverse components of $n$ there is $O(\sqrt N+D)$ by the weighted bound of Lemma 10 and the complement estimate, and remains so up to a constant by (20) and forward comparability. Before cap the leader lift is therefore $\le D^C$ since $b_i\gtrsim1$ and it starts at least $\gtrsim\sqrt D$. Thus $\int u_i^2=O(\log D)$ there. The weighted norm $Z$ stays between inverse and positive powers of $D$ before cap by the preceding bounds and Lemma 7. The log radius identity and the curvature argument for (48) give the asserted bound, since the upper Hessian is bounded by $C(D_++F+u_i^2+D/W)$ before cap. Its integral and the signed change of log radius are $O(1+\log D)$ there. From cap to learning use the constant relative bound, also if the cap preceded the crossing. In particular (50) through the crossing followed by this factor suffices for late targets. When applying the relative bound to a homogeneous perturbation at the crossing, a perturbation of log radius alone stays constant and an angular perturbation is covered by the same row propagator.

### Reduction to a diagonal response with signed sources

From here on $s_i$ denotes a time and $f_i$ a signed source, superseding the score and averaged error notation of III. Choose a fixed large $L_0$ and let $s_i$ be the first time $a_i\ge k^{-L_0}$, using only observed times. Before $s_i$ discard the assigned pairs on that axis from the odd output calculation. Their difference at $s_i$ will be included. At $s_i$ keep all pairs with at least one member assigned to $i$ by then, called the group on $i$. Choose such a member as the base in (48) over its entire past. This is possible even for a switch at a jump. Since $a_i(s_i)\le k^{-L_0}+e^{-10A_r}<.1$, the axis is still waiting. The reversed members are close to the same signed pole by the pair bound, and cannot be assigned elsewhere. Prior to this switching time each group member with an assignment has entered its cap before learning. Hence the other member is close to the pole at the switch too. At $s_i$ the total mass of this group is $\le k^{-L_0}+O(e^{-10A_r})$ by the injection and unassigned budgets. The mass of assignments on $i$ from outside this group after the switch is subsequently at most $k^{C(L_0)}e^{-10A_r}$. Their odd output, summed by whole pairs, is thus bounded by this mass times $k^C E_1$. In fact between switch and learning there are at most $C_{L_0}h$ units by (12), and afterwards the absolute pole log rate has integral $O(1+h)$ by (13),(14). Assigned log rates differ by $O(k^C e^{-A_r/2})$. These arguments apply also to a truncated prefix. The unassigned mass is already negligible. Throughout this proof when summing pairs with one omitted member use the relative pair bound to charge the whole pair to the counted member up to a factor three.

At the switch place each base row $Y$ of the group on its signed pole and evolve by the exact pole rate in the prescribed reference. This changes relative coefficients negligibly by Lemma 6, the pair proximity and integration of the log rate difference. In particular the sum $\tilde a_i$ of the resulting squared lengths differs from $a_i$ by a negligible amount (including the difference between $2|z|^2$ and the actual pair total, bounded by $k^C E_1$ times mass). For each pair the chosen base is an assigned row and stays within the assigned direction test for the rest of the prefix. After the switch $\tilde a_i$ follows the exact pole rate with no subsequent jumps. For the portion assigned at switch the log length discrepancy is at most $k^Ce^{-A_r/2}$ by integrating the assigned direction and field tests. Unassigned partners contribute at most the unassigned budget at any time they remain unassigned. Together with the later injection bound and (49), this gives
$$
 \sup_{t\ge s_i}|\tilde a_i(t)-a_i(t)|
 \le k^{C(L_0)}e^{-A_r/2}+k^C E_1 .
$$
The variation is bounded by (47), since the difference in continuous derivatives is bounded by a constant times this error plus $k^C e^{-A_r/2}$, and the jumps have bounded total size. Extending $\tilde a_i$ by zero before switching gives variation $O(1)$ uniformly for any fixed sufficiently large $L_0$ eventually. Homogeneous transverse propagation in (48) at a pole has upper rate
$$
 d_p^*-(\beta_1-\delta)(1-a_i)+O(F)\quad(p\ne i),
$$
At $e_i$ the higher teacher term in the tangential row block contributes $(2H(1)-H'(1))(1-a_i)=(\delta-\beta_1)(1-a_i)$. This is a two-sided estimate by the projected Hessian bound for $V$ above and the block formula. Reflection symmetry makes the blocks diagonal. Its positive part integrates to $O(1)$ by (47). The initial transverse differences at switches may thus be discarded with total output error $\le k^{C-L_0/2} E_1$ by the small mass at switching, Cauchy-Schwarz, and the crude bound before switches. Here $C$ is independent of $L_0$. More explicitly the sum of the switched squared transverse initial errors is at most $k^{C+1-L_0}E_1^2$, and the subsequent transverse propagators have bounded norm. The final output operator has norm $O(\sqrt k)$. Equivalently apply (48) after switch with pole coefficients, charging the small changes in the coefficients times the actual differences by (49). Radial propagation in relative units has no growth. In particular no loss depending on $L_0$ multiplies the $k^{-L_0/2}$ error.

Keep the radial difference as a signed source $f_i(t)e_i$ starting at $s_i$. At a pole the radial component of $x$ divided by $|Y|$ in the fixed coordinate $e_i$ for either pole sign has derivative $-2\omega_i$ by (48), because the radial homogeneous rate is exactly the log length rate. Its output is twice this quotient times the base squared length in coordinate $i$. Thus, up to (49), with $U_i=\int|\omega_i|$,
$$
 f_i=2\tilde a_i(t)\left(c_i-2\int_{s_i}^t\omega_i\right),\qquad
 |c_i|\le \max_{\rm group}|x(s_i)|/|Y(s_i)|,\qquad
 \sup|f_i|+{\rm TV}\, f_i\le C(|c_i|+U_i).                              \tag{53}
$$
The average $c_i$ uses the fixed mass proportions at switching. In particular if $Y_\nu$ are the group bases at switching, $c_i=\sum_\nu |Y_\nu|\langle e_i,x_\nu\rangle/\sum_\nu |Y_\nu|^2$ there. Extend $f_i$ by zero before $s_i$ and take zero for missing switches. Jumps are included. Constants here can be taken independent of $L_0$ for large $d$.

For backgrounds use the linear response (48) with transported sample bases. We can replace the resulting odd output operator by its continuum counterpart, with error negligible times $U_0$, uniformly on the histories used here. We give details because the forcing and arrival order are sample dependent. If $P_Y(t,s)$ is the homogeneous propagator, the impulse kernel being averaged is
$$
                    T(Y(t))P_Y(t,s)T(Y(s)) .
$$
Here $Y$ is the continuum row before sample scaling. Include zero on excluded labels and the same truncated radial multiplier as in III Lemma 6. The kernel has norm and endpoint Lipschitz bounds $k^C$ by (47), the background density bounds and the Hessian bound $O(k)$. For the large range the upper density in III (16) can be taken polynomial in $k$ since $\sum b_j q_j^2\le 4DB$ and $c\sum_{j>k}q_j^2\le4Dkn$. Relative density lower bounds follow from the support cut as there. For histories in the same mesh cell in Lemma 6, individual labels are within relative $M^C e^{-.3D}$ by its interpolation proof. Hessians differ in operator norm by at most $M^{C'}e^{-.3D}$ in integrated norm. To see this, integrate the jointly Lipschitz transported kernel Hessian of I (4) against the two measures, using the individual relative errors and the integrated line discrepancy. The joint estimate follows directly from I (4), since $w_0w_0^T/|w_0|$ is Lipschitz in $w_0$ and spherical distance is Lipschitz in either argument. The identification of ambient radial blocks costs at most a constant times rotation angle per unit mass. Variation of constants between the two polynomially bounded propagators proves the same interpolation bound with a changed polynomial. Mesh both endpoints as in Lemma 6. For fixed paths and times test bilinear forms on two $1/4$-nets of the sphere, whose log sizes are $O(d)$, using Hoeffding at $e^{-D/5}/10$ with negative log failure $\gtrsim e^{.6D}/k^C$. Approximation by the nets bounds operator norm by twice the supremum. The log count of Lemma 6 plus $O(d)$ is still negligible compared with this exponent for large $P$. The truncation bias is $k^C e^{-c_2 d}$ in the intermediate range. As there, restrict representatives to deterministic paths satisfying the proved bounds, now including (47). This proves the claimed replacement. No union over the forcing $\omega$ itself is required.

Explicitly, on a fixed order use the path cells of III Lemma 6 with mesh $e^{-.3D}$ and choose representatives within the family satisfying the bounds. For two histories in a cell, the log density and direction errors on common times are $O(M^C e^{-.3D})$, and the integral of the sum of absolute differences in line masses has the same bound. In the propagator comparison integrate
$$
 P_1(t,v)(H_1(v)-H_2(v))P_2(v,s)
$$
over $v$ from $s$ to $t$, where the $H_i$ here are the respective row Hessians. Short unmatched endpoint intervals cost $k^C e^{-.3D}$ by the endpoint bounds. The kernel average therefore differs from its continuum value by at most $e^{-D/5}$ on the simultaneous event, using $\log(k!)+M^C e^{.3D}+O(d)$ for the logarithm of the number of tests. Both factors $T$ are homogeneous of degree one and the propagator is of degree zero under constant positive row scaling, so a sampled pair contributes precisely the kernel divided by $m$ with the one radial multiplier where applicable. Integration against the actual input costs at most $e^{-D/5} U_0$.

Consequently, in a Hilbert space consisting of the continuum background rows with original label probability, the switched transverse pole variables and the linear coefficient, we have
$$
 X'=\mathcal H X-\mathcal V\omega,\quad X(0)=0,\qquad
 \mu^2\omega=\mathcal V^*X+f+r_0 .                                       \tag{54}
$$
Here $X$ denotes response variables only and $\mathcal H$ in (54) denotes the block operator. The Hilbert norm is the sum in quadrature of the background $L^2$ norm, the Euclidean norms on the spaces $e_i^\perp$ and the coefficient norm. The blocks of $\mathcal H$ are $H_Y$, the transverse pole Hessians, and zero respectively. Those of $\mathcal V$ are $T(Y)$, $\sqrt{\tilde a_i}(I-e_i e_i^T)$ and $2I$. The pole group is combined by its fixed proportions (the transverse solution per initial length is common). Use zero coupling and zero state before switch. The coefficient block evolves from zero by $-2\omega$ and $r_0$ includes twice the initial coefficient offset and twice the integrated direct force. Equations (48),(49),(53) and the omissions prove
$$
                 \sup |r_0|\le k^{C}E+k^{-R}U_0                            \tag{55}
$$
for any fixed required $R$, first choosing $L_0$ large enough, then $P,H_0$ large enough. The exponent on $E$ may be enlarged. In particular the discarded assigned masses before switches cost $O(k^{C+1-L_0}E_1)$ using the crude pair estimate independent of $L_0$. The discarded transverse states cost $k^{C-L_0/2}E_1$. On switched rows replace coefficients in (48) using the actual solution in the error terms. In units of the pole radius these errors cost at most $k^C(E+(e^{-A_r/2}+E_1)E_1)$ after integration, since radii of the base and pole agree relatively to $O(k^C e^{-A_r/2})$. The homogeneous radial factor cancels in relative units. The transverse factor is bounded in absolute units, and converting between any two pole radii costs at most $k^{C(L_0)}$ by the switch to hit duration and (14). Thus this last loss multiplies only direct errors or terms with an additional small coefficient. Sum using the $O(k)$ bound on total mass. The estimate for discarded transverse initial data uses absolute units throughout and incurs no such loss. Explicitly, in bounding the residual one may take
$$
 \sup|r_0|\le k^{C(L_0)}E+
 \left[k^{C+1-L_0}+k^{C-L_0/2}
 +k^{C(L_0)}(e^{-A_r/2}+e^{-D/5}+E_1)\right]U_0 .
$$
Here $k^C$ in the first two powers is fixed by the crude propagation and mass bounds. This estimate uses $E_1^2=E_1 E+E_1 U_0$ and the provisional bound $E_1\le E+Ck d^{-H_0}$. All statements are estimates for the actual input $\omega$ in the linear equation, so the residual $r_0$ need not be independent of that input.

Fix the realized coefficients, the functions $f_i$ of (53) and the residual $r_0$. Substitution of the algebraic equation gives a linear equation with bounded measurable operator coefficients on each finite interval. Picard iteration of its integral form gives a unique absolutely continuous state, including through the switches. We use the algebraic equation pointwise with the chosen representatives of the inputs.

Coordinate reflections commute with the homogeneous evolution and intertwine $\mathcal V$ with those reflections in output space. For the background, reflect simultaneously the label and the response vector, using invariance of all cuts under signs. For transverse poles use the diagonal Hessian. Thus the response to a single input coordinate in (54) has output only on that coordinate, since the reflected impulse kernel commutes with every coordinate reflection. For a reflection $R$, let $\mathcal U_R$ act by $X(q)\mapsto R X(Rq)$ on the background and by $R$ on coefficient and transverse vectors. Then $\mathcal U_R\mathcal V=\mathcal V R$ and $\mathcal U_R\mathcal H=\mathcal H\mathcal U_R$. The reflected closed equation has the reflected input, so uniqueness gives the same conclusion for that equation. This symmetry concerns the continuum response operator alone. In particular the solution decomposes into the response to $r_0$ and separate responses to $f_i$. The former has
$$
       \int|\omega^{(0)}|+\sup|\omega^{(0)}|\le k^C \sup|r_0|              \tag{56}
$$
by substituting in (54), dropping $-\mathcal V\mathcal V^*/\mu^2$ in the energy estimate, and using $\|\mathcal V\|\le C\sqrt k$, $\mathcal H\le C(D_++F)I$ and (47). Indeed $\|X\|^\prime\le C(D_++F)\|X\|+C\sqrt k |r_0|$ in this equation and its duration is $O(k)$. There is no dimension factor.

### Gain of a single signed source

For a scalar source $f_i$ vanishing before $s_i$, with $J=\sup|f_i|+{\rm TV}(f_i)$ including its initial jump, we claim
$$
                  \int|\omega_i^{(i)}|\le C(1+h)J/k .                    \tag{57}
$$
We prove this stronger estimate in detail. Write $v=\mathcal V e_i$, $H=\mathcal H$ on the response space, and $f=f_i$. We have $\|v\|^2\asymp k$ since $\|v\|^2=4+B+kn+3b_i+\sum_{j\ne i}\tilde a_j=k+O(1)$, using $\tilde a_j=0$ before switch and the discarded mass bounds. There is a nonnegative diagonal operator $Q$ and a remainder $H_1$ such that
$$
 H=-Q+H_1,\qquad \int\|H_1\|\le C,\qquad
 \int\langle v,Qv\rangle\le Ck(1+h) .                                    \tag{58}
$$
Indeed on the background take $Q$ with entries $(-d_p^*)_+$ and on transverse pole $j$ add $(\beta_1-\delta)(1-a_j)_+$ to those entries. Take zero on the coefficient and on unused pole coordinates until their switch (set $H=0$ on them too). The background higher teacher blocks cost $O(F)$ by the small squares, the $V$ Hessian costs $O(F)$ as shown above, and the positive parts cost $O(D_++F)$. For the last integral the principal background component in direction $i$ costs $Ck\int |d_i^*|$. The remaining $uu^T e_i$ part costs $C\int b_i\max|d_p^*|\le Ck$ since duration is $O(k)$. The transverse poles cost $Ck\int|d_i^*|+C\sum_j\int_{s_j} \tilde a_j |1-a_j|$, bounded as asserted by (14) and $\int^{\sigma_j} a_j\le C$.

In this last estimate $\int_{s_j}^{\sigma_j}\tilde a_j=O(1)$ even for a prefix ending before the hit, by the positive growth of $a_j$ below $.1$ and the uniform approximation of $\tilde a_j$. All such integrals end at the current endpoint if the indicated hit has yet to occur.

We also need the following derivative estimates, on $[s_i,t]$ through the current endpoint. There is a decomposition of $dv$ as a vector measure of total variation $\le C\sqrt k$ plus $w\,dt$, with
$$
 \int |Q^{-1/2}w|^2\le Ck(1+h),\qquad
 {\rm TV}(\|v\|^2)\le Ck .                                                 \tag{59}
$$
Here inverses act on the range only. The last bound follows from the background identity $\int_{\rm bg}|T(Y)e_i|^2=\sum b_j+kn+3b_i$, (47), bounded variation of $n$, and the switched pole variations. Switch jumps of $v$ cost at most $Ck\, k^{-L_0/2}$. The derivative of the pole entry $\sqrt{\tilde a_j}$ is that entry times
$l+1-X_j+\delta(1-a_j)-2V(e_j)=l-b_j+g(1-a_j)-2V(e_j)$.
The $V$ term costs $O(\sqrt k)$ in total variation by $\int F=O(1)$.

For a switched transverse pole $j\ne i$ put $r_j=l-b_j+g(1-a_j)$. Use
$$
 (r_j)_+\le CF+g(1-a_j)_+.
$$
Place $\sqrt{\tilde a_j}\min\{(r_j)_+,g(1-a_j)_+\}$ in $w$ in coordinate $i$ of this block. Its squared cost after applying $Q^{-1/2}$ is at most $C\tilde a_j(1-a_j)_+$ since $\beta_1-\delta>0$. This term lies in the range of $Q^{1/2}$, and integration and summation use (58). The remaining positive terms contribute variation $O(\sqrt k)$ by $\int F=O(1)$.

The negative parts have integrable simultaneous maximum. For $a_j\le .1$ the upper face $X_j\le1+\delta\min(a_j,1-a_j)+CF$ in (12) gives $b_j\le1-(1-\delta)a_j+CF$, hence $r_j\ge-.051+\delta(1-2a_j)-CF>0$. After learning put $q_j=\bar l-b_j+g(1-a_j)$, with $\bar l$ of (47). Then
$$
 q_j'=\bar l'-b_j'-2ga_j q_j+O(F+|l-\bar l|).
$$
Here $(b_j')_+\le C(D_++F)$, and $2ga_j\ge .2g$. At learning $a_j=.1+o(1)$ because each jump is at most the injection budget. More precisely the overshoot is at most $e^{-10A_r}$. Substituting the same upper face of (12) and $\bar l\ge-.052$ gives
$$
 b_j=X_j-a_j\le1-(1-\delta)a_j+CF,\qquad
 q_j\ge -.052+\delta(1-2a_j)-CF>.06
$$
for sufficiently large $d$, since $.8(\pi-3)-.052>.061$ and the filter for $\bar l$ starts at $l(0)\ge-.051$ with target of modulus at most $.05$. Between injections the displayed equation for $q_j$ holds almost everywhere and each injection on $j$ decreases $q_j$ by $g$ times its size. If $dI$ is the total injection measure then for $t\ge\sigma_j$
$$
 (-q_j(t))_+\le\int_{[0,t]} e^{-.2g(t-v)}
 \left[(|\bar l^\prime|+C(D_++F+|l-\bar l|))\,dv+g\,dI(v)\right].
$$
The right hand side is common to all learned axes and has bounded integral by (47) and its proof. There is no sum of initial deficits at the different learning times. Restoring $l$ proves the assertion, so these pole terms cost $C\sqrt k$ in variation.

For the background, write $v=|Y|e_i+|Y|u_i u$. The derivative of the second term has $L^2$ norm at most $C\sqrt{b_i}$ by (3) of III and bounded rates, including at a zero coordinate. Its integral from $s_i$ is $O(\sqrt k)$ by the age bound $b_i\lesssim(1+t-\sigma_i)^{-1}$ after the hit and the $O_{L_0}(h)$ pre-hit time, which is $o(\sqrt k)$ for fixed $L_0$. For the first term the derivative norm is bounded by
$$
 C\sqrt k F+C W^{-1/2}\left(\sum b_j |d_j^*|+kn|l-c|\right).
$$
Indeed $|Y|\gtrsim\sqrt W$ on retained labels by the moment representation and the support cut (in the intermediate range the reset densities are comparable to $k$). The latter comparability follows in Lemma 3 from bounded integrated pairwise log density differences. Each $Y_j^2$ has label $L^2$ norm $O(b_j)$ by (16) or its normalized intermediate version and the initial fourth moments. The complement squared block has norm $O(kn)$ by summing in the large range. In the intermediate range it is comparable across retained labels by the odds and density comparisons at reset and the block log equation thereafter. In fact (3) gives $\left|(|Y|)^\prime\right|\le CF|Y|+(\sum_{j\le k}Y_j^2|d_j^*|+|Y_o|^2|l-c|)/|Y|$. Taking the label norm gives the display. On the first interval the teacher sum is at most $-B'/2+C B(D_++F)$ by (11), and division by $\sqrt B$ gives integral $O(\sqrt k)$. On the large extension integrate the same inequality with constant $W$, using $B\le C N$ and $\int(D_++F)=O(1)$. The cost is $O(N/\sqrt W)=O(\sqrt k)$ since $k$ exceeds every fixed power of $D$. For the complement on the first interval $kn\le CB$. In the large range use $B\asymp k$ up to $E_0$ and $kn\le CD$ thereafter by $n\lesssim (1+t)^{-1}$, and in the intermediate range $kn=O(D)$. Thus $kn/\sqrt B\le C\sqrt{kn}$, and integration uses the same derivative argument on $\sqrt{kn}$ via (11), namely $\sqrt{kn}|l-c|\le-(\sqrt{kn})^\prime+C\sqrt{kn}(D_++F)$ when the complement is present. On the extension use $kn\le CD$ and the same bounds or the polynomial-in-$D$ length. This proves (59) with the original $C\sqrt k$ bound.

For the single input $f e_i$ the symmetry gives $\mathcal V^*X=e_i\langle v,X\rangle$. Now set $y=X+vf/\|v\|^2$ in the single-source solution of (54), with $r_0=0$. Then $\mu^2\omega_i^{(i)}=\langle v,y\rangle$, and
$$
 dy=(H y-v\langle v,y\rangle/\mu^2-Hvf/\|v\|^2)\,dt+d(vf/\|v\|^2).
$$
By (58),(59) the forcing here is a measure of variation $O(J/\sqrt k)$ plus $Q^{1/2}g_1\,dt$ with $\int |g_1|^2\le C J^2(1+h)/k$. Indeed for $a=\|v\|^2\asymp k$ one has $\operatorname{TV}(1/a)\le C/k$. In $d(vf/a)$ all terms except $wf/a\,dt$ have variation at most $C J/\sqrt k$ by the product inequality, including switch jumps and the initial jump. The term $-H_1vf/a$ has this same integrated bound. The remaining terms are $Q^{1/2}(Q^{-1/2}w+Q^{1/2}v)f/a\,dt$. Taking the energy pairing with $y$ and absorbing half the $Q$ dissipation by Young's inequality gives
$$
 \sup\|X\|^2+\int\langle X,Q X\rangle\le C J^2(1+h)/k .
$$
Indeed use an integrating factor for $2\|H_1\|$, charge variation by twice the supremum of $\|y\|$ times total variation including jumps, absorb by the supremum inequality, and subtract the shift using (58). In detail, for $Y_*=\sup\|y\|$ this gives
$$
 Y_*^2+\int\|Q^{1/2}y\|^2\le C Y_*J/\sqrt k+C J^2(1+h)/k
$$
including the initial shift from the zero state. Young's inequality absorbs the first term. The shift itself has squared supremum $O(J^2/k)$ and integrated $Q$ energy $O(J^2(1+h)/k)$. Finally differentiate $\mu^2\omega_i^{(i)}=\langle v,X\rangle+f$. The damping is $\|v\|^2\ge c_3' k$ on $\omega_i^{(i)}$. The other terms are $df,\langle dv,X\rangle,\langle v,H X\rangle dt$. Their combined variation is at most
$$
 J+C\sqrt k\sup\|X\|+
 \left(\|Q^{-1/2}w\|_{L^2(dt)}+\|Q^{1/2}v\|_{L^2(dt)}\right)
 \|Q^{1/2}X\|_{L^2(dt)}
 \le C(1+h)J .
$$
The state $X$ is continuous, so this includes all jumps. Including the initial jump in $df$, the damped absolute value inequality gives $c_3^\prime k\int|\omega_i^{(i)}|\le C(1+h)J$. This proves (57).

### Closing the odd estimate without a future assumption

Here are details of the resulting triangular inequalities. The response to $f_j$ vanishes before $s_j$. Write $J_j=|c_j|+U_j$ for observed switches. The integrals $U_j$ use the full current prefix. Although $f_j$ itself uses $\omega$, we fix its realized values in the linear decomposition. Only its variation estimate in (53) introduces $U_j$ on the right. The crude response bound and (56) cost at most $k^{C_2}\sup|r_0|$ in any initial fractional offset, with $C_2$ independent of $L_0$. Initial and linearization errors cost (49). By (53),(57),
$$
 U_i\le k^{C_2}\sup|r_0|+ C(1+h)J_i/k
$$
on a switched axis. For first-interval switches in order, put $Z_i=\sqrt{B(s_i)}J_i$. By (50) applied to each earlier coordinate impulse up to $s_i$, and forward comparability of $B$,
$$
 Z_i\le k^{C_3}(E+\sup|r_0|)+ k^{-R'} U_0+
        C(1+h)k^{-1}\sum_{s_j<s_i} Z_j .                                 \tag{60}
$$
The self term from $U_i$ was absorbed. A source at $s_i$ changes no state instantaneously, so ties need no ordering. The $k^{-R'}$ term allows arbitrary fixed precision for (49). The input from the axis $i$ itself before its switch can only be from the residual response (56). Only pairs already assigned by $s_i$ or their reversals are needed, so the candidate restriction in (50) applies. The group base in (48) is a member assigned by $s_i$. Its partner may have a different cap time. The value of $x$ does not depend on the choice, and the change in $T(Y)x$ on interchanging the members is $O(|x|^2)$ since $T$ is even and Lipschitz. All estimates were uniform in the base choice. In detail, an impulse at $v\in[s_j,s_i)$ costs at most $C\sqrt{B(v)/B(s_i)}$ in a group member's relative response. Multiplying by $\sqrt{B(s_i)}$ leaves at most $C\sqrt{B(s_j)}$. Integrating (57) on that coordinate gives exactly the summand in (60). The estimate also uses $\sqrt{B(s_i)}\le C\sqrt k$ on the errors in (49) so we take their precision larger than $R^\prime+2$. This uses the full variation on the stopped prefix even when the fractional offset is measured earlier. Iteration costs at most $(1+C(1+h)/k)^k\le k^{C_4}$.

We verify the order of the choices involving $L_0$. In (50),(57),(60) their multiplicative constants can all be taken independent of fixed $L_0$ eventually. The pre-hit length $C_{L_0}h$ in (52) is absorbed using $D h^2/N=o(1)$ (in the intermediate range $D h^2/N=h^{10}/D^2$). In the radius estimate involving $\int b_j^2/b_j(s)$ use the same slack. In (59) the pre-hit length is $o(\sqrt k)$, and jumps of $v$ contribute $O(k^{1-L_0/2})$. The remaining multiplicative constants use (47), (14) or the fixed forward comparability and support bounds. Thus $C_4$ is independent of $L_0$.

If there is a large-range extension, at most $N$ additional switches are possible since an unswitched line has not learned. For such an offset, the input from all first-interval sources may now be charged with the crude $k^C$ factor, using their already proved bounds. Inputs from other late switches cost at most $D^C$ times their integrated response, by the extension estimate after (52). Thus the extra coefficient on the maximum late $J_i$ is $\le C N D^C(1+h)/k=o(1)$ and can be absorbed. This argument also holds for a prefix ending before any further switch.

For example put $D_0=E+\sup|r_0|+k^{-R^\prime}U_0$. Iteration of (60) gives $\max_{\rm first}J_i\le k^C D_0$ as $B(s_i)\gtrsim N$. For the late maximum $J_{\rm late}$, taken as zero if empty, the resulting inequality is
$$
 J_{\rm late}\le k^C D_0+C(1+h)k^{-1}(1+ND^C)J_{\rm late}.
$$
Here the exponent on $D$ comes only from propagation between two late times. For an earlier source the crude polynomial bound applies to impulses anywhere in its history. Since $h\le D$ and $k$ exceeds every fixed power of $D$ in this range, the late maximum is at most $2k^C D_0$. By the triangle inequality $U_0\le k^C\sup|r_0|+C(1+h)k^{-1}\sum_j J_j$ with the sum over observed switches only.

Summing the source bounds and (56), we obtain
$$
 U_0\le k^{C_5}(E+\sup |r_0|)+k^{C_5-R'}U_0 .
$$
Here $C_5$ is independent of $L_0$ and of the requested residual precision. Choose $R,R'>C_5+5$, then $L_0$ and the exponential precisions in (49),(55) as above. Absorb the $U_0$ terms. The supremum estimate follows from (54) and the polynomial propagator bound as in (56), or from the crude relative pair estimate and $b'=-2\omega+O(\epsilon)$. This proves (46) with a fixed polynomial loss. At a proposed odd stop, all even estimates have been proved through that prefix under (45), so (46) gives a strict improvement for sufficiently small $E$. Conversely the conditional even proof improves its tests with only the provisional odd bound. This closes the simultaneous stops, also at assignments, with the jump ordering of the absolute proof.

### Finishing the paired comparison

In the intermediate range the time left from this endpoint through $t_f$ is at most $C D$ by III. Compare the actual configuration to its image under the orthogonal symmetry swapping and negating partners and negating $b-b_0$. Both follow (P) with transformed errors because the population loss is invariant. Their initial distance and maximum relative error here are $k^C E$ by (46) and the crude pair estimate. Use the calculation of rule 2 between these two trajectories, adding both forcing errors. Freeze the actual field of the transformed trajectory in the segment term. This field has upper negative Hessian and absolute potential bounded by a constant by II (8), (12) of III, the effective field test, rule 2's Hessian replacement, and the odd row potential, of curvature $O(|\omega|)$. This holds under the provisional odd stop. The global bound of II (8) uses only diagonal covariance for the background, as in the final curvature calculation of III Lemma 17. It applies to all directions, including omitted rows. Thus the growth factor is at most $e^{O(D)}=d^{O_P(1)}$. The relative inequality uses the same common bound and the product residual difference. Taking $E$ sufficiently small excludes the odd stop through $t_f$ by $|\omega|\le C(1+\sqrt k)$ times symmetry distance (by I (16) and the opposite odd outputs). This argument does not require single-leader behaviour in interval 3.

From $t_f$ the same symmetry comparison works in both ranges through Lemma 17. On the provisional odd stop use the conditional even transfer on each prefix, giving effective field error $O(\sqrt k e^{-A_r}+e^{-D/5})$ there, and use (44) and the global curvature bound in that lemma. The integrated upper curvature and absolute potential are $O(1+h)$ by rule 2, since $k^{100}(\xi+\sqrt{k\xi}+d^{-H_0})=o(1)$ for $\xi=C(\sqrt k e^{-A_r}+e^{-D/5})$. Thus only another polynomial factor is needed to exclude the stop. In these two symmetry comparisons take distance and relative stops at sufficiently high inverse powers as in rule 2, using the estimate on the preceding interval before starting the next one. At entry both $G=o(1)$ and $\omega=o(1)$, proving the joint loss bound.

## Order of choices and conclusion

1. Use the fixed constants of I, II and III in their stated orders up to the final enlargement of $P$. In III take the Gaussian and integral constants first, then the early clock and waiting constants, then the intermediate timing and candidate constants. Choose the initial envelope coefficients before $\eta$, then the remaining envelope and continuation constants. Take $L_{\rm cut}$ after the moment powers and the delay constants before $\alpha$, as in III, Scales and order of choices. The $O(1)$ bounds above are for these fixed choices. For ReLU the two copies per independent draw use only fixed factors in the tail counts and fixed additive delays, so allow these in the delay constants of III before choosing the angular precision.
2. In (47) to (60) first fix all crude relative propagation exponents, the constant in (57), the first-interval transfer constant and the power in the large extension. These are uniform for every fixed sufficiently large $L_0$ eventually as shown after (60). This fixes the polynomial losses through (60) and its summation. Choose residual and offset precision exponents $R,R'$ as after (60), then the switching exponent $L_0$. This fixes the remaining polynomial losses on exponentially small errors. The pre-switch discarded mass and the transverse initial errors have powers $-L_0$ and $-L_0/2$ with losses independent of $L_0$.
3. Choose a single $P$ sufficiently large for I to III, the extra kernel sampling estimate and the finite list of exponential smallness requirements above. In III's large range this uses $A_r=\alpha\log m$ and $\log k\le\log d$. In its intermediate range $A_r/\log k\to\infty$ and all post-reset precision requirements on $e^{-A_r}$ are in powers of $k$, including the sampling replacement after taking the net. The initial $d$-dependent comparisons use the same choice of large $P$ as before or a fixed enlargement. No exponent in the odd summation requires $P$ to dominate an expression growing with $P$.
4. Choose the fixed original-time exponent $T$ larger, with room for rounding and the clock changes, than the entry exponents of the three proofs and $3(1+A)/2+1$. The bounded-$k$ comparisons work with the same exponents along each bounded subsequence since the extra factors there are fixed constants. Fix the odd stop exponent $H_0$ to imply (45) with room for the direct force, the relative linearization stops, and the error tolerances after switching. Increase the required precision of $E$ to beat the polynomial losses in (46), the two symmetry comparisons and the odd stop. Finally choose $H$ large enough for that reset precision by rule 2, the absolute comparisons, the bounded and small range comparisons, $2H>T+5$, and the final gradient inequality. More explicitly one may bound the total loss of precision from reset through entry in the symmetry estimates by $d^{p_1}$, and the loss up to reset by $d^{p_2}$ with $p_1,p_2$ fixed after $P,T$, including the amplification in (46) in $p_1$. Take $J>H_0+p_1+10$ also exceeding the reset data requirements, then $H>J+p_2+10$ in addition to the other lower bounds. The choice of $H_0$ can include $H_0>30P+10$ for (45). No bound on a propagator depends on $H$. The entry time plus the additional $O(d^{3(1+A)/2})$ time is $o(d^T)$, so persistence gives the asserted bound on the final unit. For empirical training choose $C$ last for sampling with $R=4$ and precision exponent $H+2$, and the interpolation error. Enlarging $C$ only improves the bounds.
5. The events used are the initial Gaussian events and uniform samplings in I to III for the applicable range, the extra deterministic-family sampling event above, and the independent uniform data estimate. They impose no condition on how a trajectory selects its errors. Their failure probabilities tend to zero uniformly by the same subsequence argument as in III (a bounded subsequence or one tending to infinity in one of the three ranges). The data estimate holds simultaneously for all the indicated prefixes by the two summable bounds in the sampling proof. Both models can use the same independent labels and the same data by intersection. In particular the choice of $P$ precedes every requirement involving the accuracy $A$. $\square$
