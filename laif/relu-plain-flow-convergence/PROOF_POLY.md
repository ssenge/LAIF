# Polynomial width for population gradient flow with orthonormal teachers

## Theorem

Let $B\ge1$ be fixed. There are constants $P,C$ depending only on $B$ with the following property. Let $1\le k\le d$, let $e_1,\ldots,e_k$ be orthonormal, and suppose
$$
 k\log(2k)\le(\log d)^3,\qquad m\ge d^P,\qquad d^{-B}\le S_0\le Bd .
$$
Start the rows independently with law $N(0,S_0 I_d/(md))$. Run Euclidean gradient flow in the rows $z_i$ for
$$
 L=\tfrac12\mathbb E\left(\sum_{i=1}^m |z_i|\,|z_i^TX|
                         -\sum_{j=1}^k |e_j^TX|\right)^2,\qquad X\sim N(0,I_d).
$$
With probability $1-o(1)$ as $d\to\infty$, the loss reaches $2^{-584}k^{-110}$ or less by time $d^C$, and the rows converge to an exact fit. The probability bound is uniform over the displayed data. All logarithms are natural.

We compare the network first with a symmetric distribution of directions and then with a distribution having a separate mass on each teacher line. The second comparison allows for random differences in the times at which the lines acquire appreciable mass. The key estimate is a lower bound on the background second moments in many teacher directions during this interval.

## Preliminaries and scales

We use the absolute value model of PROOF.md. Its section "Normalization and equations", in particular (1) to (4) there, gives the kernel, the flow equations and the regularity used below. We use its Theorem II for bounded $k$, and the finite parameter conclusion of "Local decay and convergence" for arbitrary $k$. We give the other references at the points of use. Equation numbers without a source refer to the present proof.

Use time $\tau=(2/\pi)t_{\rm original}$, writing primes for differentiation in this clock. For $r=|z|^2$ and $u=z/|z|$ the normalized row output is $r\psi_u$ where $\psi_u=|u^TX|/\sqrt{2/\pi}$. Integrate against the mass measure $\mu$ of directions, with total mass $S$. Write $G=\int\psi_u\,d\mu-\sum_j\psi_{e_j}$, $E=\|G\|_2^2/2=(\pi/2)L$ and $h(u)=\langle G,\psi_u\rangle$. Then
$$
 \langle\psi_u,\psi_w\rangle=1+J(u\cdot w),\qquad
 J(x)=\sqrt{1-x^2}+x\arcsin x-1,
$$
$$
 u'=-\nabla_s h,\qquad (\log r)'=-4h,\qquad
 4S(k-(\pi/2)S)\le S'\le 4S(k+\pi/2-1-S).
 \tag{1}
$$
Here $\nabla_s$ denotes spherical gradient. On a continuous label space $r$ is density per original probability label. Restrictions of the initial law retain the original integration weights. All our deterministic comparisons have compact label sets, taking closures where needed, and possibly finitely many atoms. The gradient of the kernel is jointly Lipschitz on the two spheres. The sup norm Picard argument applies to directions and densities, since the total mass bound bounds the logarithmic speeds on finite intervals. This gives existence, uniqueness and preservation of the stated symmetries. We represent a mass on a line by equal masses at its two poles whenever we want reflection symmetry. Only the sum of those masses enters the field.

For $k$ in any fixed finite range, Theorem II, (B) of PROOF.md, with failure probability $d^{-1}$ suffices for all sufficiently large $d$ with the same $P$ larger than its dimension exponent plus two. Indeed $\exp(C_B k^{C_B})$ is bounded in that range. The final time estimate in "Comparison at finite width" in PROOF.md gives entry into the stated loss sublevel in time $O_B(\log(2d)+k^{C_B})$. We henceforth work along arbitrary sequences with $k\to\infty$. This suffices for uniformity by subsequence extraction. Dimension exceeds every fixed power of $k$ eventually. In particular $d\ge 2k$ eventually. Use
$$
 D=\min(\sqrt k,\log m),\quad q=D/k,\quad
 W_0=(1+k/D^2)\log k,\qquad J_1=\log k+(k/D^2)\log\log k .
$$
We shall use
$$
 \log k=o(D),\quad W_0/D\le P^{-3}+o(1),\quad
 qW_0=o(1),\quad J_1=o(D),\quad J_1^3\log k/k=o(1).
 \tag{2}
$$
For $D=\sqrt k$ these follow by substitution. Otherwise $D^3\ge P^3 k\log(2k)$, $qW_0\le2\log k/D$, and the last bound follows from
$k^2(\log\log k)^3\log k/D^6\le(\log\log k)^3/(P^6\log k)$.
Thus $W_0/D$ can be required to be smaller than any fixed positive constant by increasing $P$. Constants below may depend on $B$ and fixed choices in the proof, independently of $P$ once its indicated lower bounds hold. In particular, no limit of zero for $W_0/D$ is assumed.

## Fields and comparison estimates

Put $H(x)=J(x)-x^2/2$, $\beta=H(1)=\pi/2-3/2$, $\delta=2\beta$, $g=1+\delta$, $\theta=\delta/g$. In particular $.141<\delta<.142$. Let $p$ be the length of the projection of $u$ on the teacher span, $v$ its normalized projection when defined, $x=\max_j v_j^2$, and $U=\sum_j H(u_j)$, with $u_j=u\cdot e_j$. The series for $\arcsin$ gives $0\le H(y)\le\beta y^4$ and $y^2/6\le H'(y)/y\le (\pi/2-1)y^2$. We use continuous limits of these scalar quotients at zero.

Let the reference consist of masses $a_j$ on teacher lines and a background invariant under teacher sign changes and all orthogonal maps on the complement. Write
$$
 b_j=\int w_j^2\,d\mu_{\rm bg},\quad kn=\int(1-p(w)^2)\,d\mu_{\rm bg},
 \quad c_o=kn/(d-k),\quad X_j=a_j+b_j,\quad l=2(k-S).
$$
Its covariance is diagonal and its axes are stationary in angle. With $V(u)=\int H(u\cdot w)\,d\mu_{\rm bg}$,
$$
 h=-l/2+\tfrac12\sum_j(X_j-1)u_j^2+\tfrac12 c_o(1-p^2)
      -\sum_j(1-a_j)H(u_j)+V .
 \tag{3}
$$
Writing $V_j$ for an ambient partial derivative gives
$$
 (\log|z_j|)'=l+1-X_j+R_j,\qquad
 R_j=(1-a_j)H'(u_j)/u_j-V_j/u_j+
 \sum_i(1-a_i)(2H(u_i)-u_iH'(u_i))-2V+u\cdot\nabla V .
 \tag{4}
$$
Indeed the projection adds $u\cdot\nabla h$ to $-2h-\partial_jh/u_j$, cancelling the quadratic terms common to coordinates. For a complement coordinate replace $1-X_j$ by $-c_o$ and omit the first term of $R_j$. Reflections preserve coordinate zeros. For a zero coordinate, use the corresponding multiplicative bounds on its derivative without division. On an axis $(\log a_j)'=2[l+g(1-a_j)-b_j-2V(e_j)]$.

Suppose $S\le2k$, $\max b_j=O(1)$ and the background teacher squares are at most $Q$, with $1/k\le Q\le k^{-c}$ for fixed $c>0$. Uniformly for all test directions and coordinates,
$$
 |V_j/u_j|+|V|+|u\cdot\nabla V|\le C Q(\max b_i+c_o)+O(k^{-500}).
 \tag{5}
$$
To prove this, fix a complement basis. Outside mass $O(k^{-1000})$ its coordinates have squares at most $d^{-1/2}$ by the normalized Gaussian representation and the exponential lower tail of the squared radius. In fact the mass lost is at most $Ckd e^{-c\sqrt d}$, by taking a union bound in a basis of the complement of dimension at least $d/2$. Condition on magnitudes and average independent signs. Pair the two signs at $j$, with $s$ the signed sum of the other products and $t=|u_jw_j|$. For $|s|+t\le1/2$ the paired quotient is bounded by $Cw_j^2(s^2+t^2)$ by $H''(y)\le Cy^2$ there. Everywhere it is bounded by a constant since $\arcsin(u\cdot w)$ is $\pi/2$ minus spherical distance and reflection of the test coordinate moves $u$ through $2\arcsin |u_j|$. Since $t\le\sqrt Q$ and the sum of squared coefficients in $s$ is at most $Q$, the exceptional sign probability is at most $2e^{-c/Q}$ by $\cosh y\le e^{y^2/2}$. The conditional second moment of $s$ is at most $Q$. Integration proves the derivative estimate and summing with weights $u_j^2$ and using convexity gives $0\le V\le u\cdot\nabla V$. A sign and rotation invariant discarded mass $M$ adds at most $CM$ to this estimate. For test teacher squares at most $Q$, (4), its complement error including $-c_o$, and $2V(e_j)$ thus have error bound
$$
 C Q(\max|1-a_i|+\max b_i)+O(k^{-500})+CM .
 \tag{6}
$$
Here $c_o=O(k/d)$ and the errors in (4) refer to $R_j$.

Let $Y$ be rows driven by the reference field, $Z$ the corresponding real rows, $J_0=\|Z-Y\|_F$, $N$ the output norm discrepancy of $Y$ from the reference, and $M$ the mass of additional real rows omitted from $Z$. With masses $O(k)$, if $\mathcal A_i$ is the smallest nonnegative upper bound for the largest eigenvalue of the Hessian of $-|z|^2 h(\widehat z)$ on the nonzero part of the corresponding segment and $A=\max \mathcal A_i$, then
$$
 \tfrac12(J_0^2)'\le A J_0^2+C(N^2+M^2+\sqrt k J_0^3+J_0^4),
 \quad
 \Delta_i'\le(\mathcal A_i+2h(\widehat Y_i))\Delta_i+C(1+\Delta_i)(N+M+\sqrt k J_0)
 \tag{7}
$$
for $\Delta_i=|Z_i-Y_i|/|Y_i|$. Indeed, writing $\mathcal F$ for the row output map, the extra term in the first inequality before estimation is
$-\langle D\mathcal F(Z)(Z-Y),\mathcal F(Z)-\mathcal F(Y)+B_1\rangle$,
where $\|B_1\|_2\le N+CM$. Completing the square and using the remainder in (16) of PROOF.md gives the bound. More explicitly, put $D_1=D\mathcal F(Z)(Z-Y)$. The pairing is at most
$$
 -\|D_1\|_2^2+\|D_1\|_2\{C(k^{1/4}J_0^{3/2}+J_0^2)+N+CM\}.
$$
The field of the reference is held fixed in the segment estimate. Split a segment at zero if necessary, using continuity of the row gradient there. The field error in value and spherical gradient is at most $C(N+M+\sqrt k J_0)$ by the row derivative bound and the bounded feature derivative on the sphere. Division by $|Y_i|$ gives the second inequality, also in upper derivative form at zero error. These are pathwise estimates. The relative estimate uses $|Z_i|\le(1+\Delta_i)|Y_i|$ and $(\log|Y_i|)'=-2h(\widehat Y_i)$.

A global upper bound for $\mathcal A_i$ and $|h|$ is
$$
 C(|l|+\max|1-a_j|+\max b_j+c_o).
 \tag{8}
$$
Indeed the radial and tangential blocks for $|z|^2 h$ are $2h,\nabla_s h,2hI+\nabla_s^2 h$. Discard the nonpositive projected ambient Hessian of $-V$ and bound its scalar and first derivative terms by covariance using $|H'(y)|\le C|y|$. For the teacher terms, on a unit tangent vector $\xi$ one has $\xi_j^2\le1-u_j^2$, cancelling the singularity of $J''$ at a pole. There are at most four coordinates above $1/2$ in modulus and the others have bounded second derivative. For segments whose normalized directions and the background both have teacher squares at most $Q$ and $0\le a_j\le1$, (5) with no discarded mass improves the bound to
$$
 C(|l|+\max|1-X_j|+c_o+Q).
 \tag{9}
$$
If $|l|+\max|1-X_j|+\max a_j+Q=o(1)$, within $o(1)$ of a signed axis we have $\mathcal A_i\le 2\beta+o(1)$. In fact $h=-\beta+o(1)$ and the spherical gradient is $o(1)$. The spherical Hessian of $-U$ there is $(\pi/2-1)I+o(1)$ by the pole estimate and $H''(y)=O(y^2)$ on the remaining small coordinates. The discarded ambient term still has the favourable sign. The radial block for the flow thus contributes $2\beta+o(1)$ to the upper bound, and the tangential block contributes at most $2\beta-(\pi/2-1)+o(1)$.

## The uniform start

Run the deterministic uniform continuum of total initial mass $S_0$ up to
$$
 t_b=\log(\sqrt d/(C_B\sqrt k))
$$
for a sufficiently large fixed $C_B$. A sample of the reference uses independent uniform initial directions and independent multipliers $\chi_d^2/d$ on the masses divided by $m$. With probability tending to one the relative errors of all real rows from this sample at $t_b$ are at most $m^{-1/5}$. Indeed $d\ge2k$ and the integral $I$ defined in "Comparison at finite width" in PROOF.md is $O_B(\log d)$ by the bound following (19) there. By (18) there and Markov's inequality, $\int N^2\le d^{C(B)}m^{-9/10}$ except with probability $O(m^{-1/10})$. With probability $1-O(1/m)$ the initial real mass is at most $2S_0$. Stop the Frobenius distance at $1/(1+\sqrt{2S_0+4k})$. Equation (17) there gives $\sup J_0\le d^{C(B)}m^{-9/20}$, excluding the stop. In the individual estimate (7) use $C\sqrt{S_0+k}$ in place of $C\sqrt k$ by this distance bound and (1), and the global curvature and value bound $C A_0$ of that section whose integral is $CI$. The Cauchy-Schwarz inequality and integration give the asserted relative precision for large $P$. To make the choice of width explicit in terms of these estimates, choose $H_B$ so that both error bounds before imposing the target precision are at most $d^{H_B}m^{-9/20}$. Such an exponent absorbs $e^{CI}$, all factors of $1+S_0+k$ and $1+t_b$, and both integrations. It suffices that $P>4(H_B+2)$, which also excludes the distance stop.

Write $p_0,v^0$ for the original projection length and normalized teacher part. Call $p_0\in[1/2,2]\sqrt{k/d}$ ordinary, and set $s=k\max_j(v_j^0)^2/2$. For ordinary labels with $s\le A_1D$, for any fixed $A_1$, at $t_b$ we have
$$
 c\le p\le1-c,\qquad v_j=(1+O_{A_1}(q))v_j^0,\qquad ck\le r\le Ck .
 \tag{10}
$$
Here and below the continuum density excludes the sample multiplier. We give the details to control the effect on arrival times.

Equations (9) to (13) in "A faster bound from a uniform start" in PROOF.md apply since $d$ exceeds any required polynomial in $k$. Here $H=C_B\sqrt k\ge2\sqrt k$ and $t_b\ge1$. They give $p(t)\le Cp_0e^t$ for $p_0\le d^{-1/4}$, and the mass average $\alpha$ of $p^2$ is at most $C_B'ke^{2t}/d$, with constants uniform in the large coefficient defining $t_b$. Choose it so $p\le1/4$ on ordinary labels. The teacher contribution to $(\log p)'$ is at least $1-p^2$. The student contribution is bounded below by
$-CS(\alpha/k+\sqrt{\alpha/(kd)}/p)$
by testing the ambient gradient in direction $v$ and using the two covariance blocks. Until $p=p_0 e^t/2$ the integrals of $p^2$ and $S\alpha/k$ are $O(C_B^{-2})+o(1)$ using $\int_0^1 S\le C(B)(k+\log d)$ and $S\le4k$ subsequently. The cross term costs $O((k+1)\log d/\sqrt{kd})$. These exclude that contact for sufficiently large $C_B$. For the integral of $S\alpha/k$ after time one use $Ck\int_1^{t_b} e^{2t}/d\,dt\le C/C_B^2$. The loss from the cross term uses $\sqrt{\alpha/(kd)}/p\le C/\sqrt{kd}$ up to contact.

The scalar parts and the quadratic cancel in teacher log ratios. By (12) of PROOF.md the test teacher squares are at most $Cqke^{2t}/d$. Repeat the sign pairing for (5) with variance bound $Q_t=Cqke^{2t}/d+d^{-1/2}$ from these test coordinates and the complement of the integration direction. The teacher derivative quotients of the high order student part are bounded by
$C Q_t S\alpha/k+CS Q_t^{10}+O(d^{-3})$
using $e^{-c/Q_t}\le C Q_t^{10}$. Their integral is $O(q)$, since after time one the growing exponential terms cost $O(q+kq^{10})$, and all terms with a free negative power of $d$ absorb polynomial factors in $k,\log d$. The teacher terms integrate to $O(q)$ as well. Normalizing proves the ratio estimate.

By (1) $S\asymp k$ on the last unit interval, since below $k/4$ the log growth rate is at least $2k$ and $(B\log d+\log k)/(2k)< t_b-1$ eventually, and the uniform continuum estimate $|(\log S)'-4(k-S)|\le C(1+S/k)$ from "Comparison at finite width" in PROOF.md gives $S(t_b)=k+O(1)$ by damping at rate at least $ck$ on that interval. The relative weight $w$ in (12) of PROOF.md is bounded above and below by constant multiples of one on ordinary labels, and its mean is comparable to one. For $p_0\le d^{-1/4}$ we have $w\le C(1+p_0e^{t_b})^C$, with $\mathbb E p_0^{2h}=\prod_{i=0}^{h-1}(k+2i)/(d+2i)$, and otherwise $w\le d^{2(\pi/2-1)}$ on a set of probability at most $C_h k^h d^{-h/2}$. Taking $h$ large proves $\mathbb E w^2=O(1)$. This proves (10) and $\mathbb E r^2=O(k^2)$.

## The background and the sample

Restart the clock at $t_b$. Retain as background ordinary labels with $s\le\eta D$, requiring also that every set of at least $k/2$ teacher indices carries at least $c_5$ of the squared norm of $v^0$. Here $\eta,c_5>0$ are sufficiently small constants. The projection and subset exclusions cost $Ce^{-ck}$ in probability. Indeed a sum of $h$ independent squared standard normals has exponential moment $(1-2t)^{-h/2}$, giving exponential tails for fixed relative deviations by Markov's inequality. Except with probability $e^{-ck}$ fewer than $k/4$ teacher normals have absolute value below a sufficiently small fixed constant by a union bound over subsets, and the full squared norm of all $k$ teacher normals is at most $2k$.

For a fixed teacher coordinate $s_j=k(v_j^0)^2/2$ the density is proportional to $y^{-1/2}(1-2y/k)^{(k-3)/2}$ on $(0,k/2)$ by polar integration. The normalizing integral is bounded above and below by constants by integrating on $[0,1]$ and using the exponential upper bound. The density is at most $Cy^{-1/2}e^{-y}$ for $0<y<k/2$ and at least $c(A_1)y^{-1/2}e^{-y}$ for $1\le y\le A_1 D+2$, by expanding the logarithm and using $D^2\le k$. Thus the deterministic removed mass is exponentially small in $D$ by the second moment bound. Call failures of the projection or subset cuts, or labels with $s>A_1D$, exceptional. If $D=\log m$ none occur with high probability by a union bound for large $A_1$. Otherwise their sampled restart mass is at most $e^{-A_2D}$ with high probability for any prescribed fixed $A_2$ by choosing $A_1$ sufficiently large and using the second moment estimate and Markov's inequality. Indeed the removed probability is at most $Ce^{-ck}+Ck e^{-\eta D}$ and for the exceptional probability replace $\eta$ by $A_1$. For the latter the expected sampled mass is bounded by $Ck$ times the square root of the probability. One may take $A_1>2A_2+4$ and $A_1>2$. Here and in the bin estimates the sampled masses are those driven by the uniform continuum. The actual restart masses differ by factors $1+O(m^{-1/5})$ on the coupling event.

Run the retained continuum alone, without changing its weights. Throughout $0\le t\le100k/D$,
$$
 x\le4\eta q,\qquad p\ge c,\qquad
 1-p^2+|l|+|1-b|\le C((1+t)^{-1}+q),\qquad b=b_j=S/k-n .
 \tag{11}
$$
Indeed permutation symmetry gives the last identity. By (1) $S\le2k$, and while $x\le4\eta q$ the log ratios of teacher coordinates have speeds at most $C(\eta q+1/k)$ by (4) and (5). Integration from (10) strictly improves the bound on $x$ since $x(0)\le(2+o(1))\eta q$ and the ratio of any two nonzero coordinate growth factors is at most $\exp(C(\eta+1/D))$. Choosing $\eta$ small keeps $|v_j|$ comparable to $|v_j^0|$. Write $y=1-p^2$. The radial equation gives
$$
 (\log S)'=-4(S-k)+2(1-b)\mathbb E_{\mu/S}p^2+O(q).
$$
Hence $|S-k|\le C$ by the signs at the two boundaries. The log odds $\log(p/\sqrt y)$ have derivative $n+O(q)$ by (4). Since $qt\le100$, $p$ stays bounded below and the odds on all labels remain comparable. Thus $n\asymp y$, and $y'\le-cy^2+Cqy$ gives the asserted decay above the level $2Cq/c$. Integrating the damped equation for $S-k$ at rate at least $ck$ proves (11). Indeed $(\log(p/\sqrt y))'=-y'/(2y(1-y))$ and the error in the integrated log odds is uniformly bounded. For the last damping estimate the source in $(S-k)'$ is bounded by $Ck((1+t)^{-1}+q)$, using $1-b=n+O(1/k)$. Split the convolution at $t/2$.

In fact all densities stay comparable to $k$. Two values of $h$ on the support differ by $O(q+(n+1/k)\max y)$ with bounded integral by (11). Use (10), the mass bound and the fact that the retained probability tends to one to recover the absolute density bounds. Consequently $\int w_j^4\,d\mu_{\rm bg}\le C/k$ by the sphere fourth moment $3/(k(k+2))$. In the pairing for (5), integrate $w_j^2(s_{\rm pair}^2+t_{\rm pair}^2)$ after sign averaging. Every teacher pair has $\int w_j^2 w_i^2\le C/k$ by the Cauchy-Schwarz inequality and a mixed pair costs at most $c_o$. This improves $|V_j/u_j|$ to $C/k$ for all test directions on teacher coordinates.

Set
$$
 h_c=\min(\sqrt{6\beta k},\log m),\quad T_c=3k/(2h_c)+h_c/(4\beta),
 \qquad t_s=T_c-\lambda D/(4\beta).
$$
Here $\sqrt{6\beta}D\le h_c\le D$ and $t_s$ lies between fixed positive multiples of $k/D$ below $100k/D$ for small $\lambda>0$. With probability tending to one the following assertions hold together.

* In each integer unit bin $[y,y+1)$ meeting $[\eta D,A_1D]$ the nonexceptional sample has restart mass at most $k^C e^{-y}$ and no label has $s>\log m+C\log k$ among these bins. This follows by the density bound, (10), Markov's inequality and a union bound. There are $O(D+1)$ bins with expected masses bounded by $Ck^2e^{-y}$. A factor $k^3$ above the expectation bound suffices. The probability of exceeding the upper endpoint for $s$ is at most $Cmk\exp(-\log m-C'\log k)$ for endpoint coefficient $C'>2$.
* For every $j$ the unit interval starting at $h_c-C_1\log k$ contains labels in $s_j$ of total restart mass at least $e^{-h_c-C\log k}$ with ordinary projection, the subset condition, multiplier in $[1/2,2]$, other teacher squares of $v^0$ at most $C\log k/k$ and their fourth powers summing to at most $C/k$. Call labels with these properties selected for that interval. Given $s_j$, the remaining normalized direction is uniform. The last two tests succeed jointly with probability at least $1/2$ by the density estimate and sphere fourth moments. Projection and multiplier are independent of $v^0$, and the absolute subset exclusion is negligible. The probability of selection is at least $c D^{-1/2} e^{-h_c} k^{C_1}$, since $e^{-ck}$ is negligible even compared with this probability. The expected count exceeds $k^5$ for large fixed $C_1$ since $m\ge e^{h_c}$. Chebyshev's inequality for independent rows and a union bound give at least half the expectation on every axis. Each such row contributes at least $ck/m$.
* If $k/D^2>10$, then $h_c=D=\log m$. Put $s_\pm=D-\frac12\log D\pm10\log\log k$. For every axis there is a selected row in the unit interval starting at $s_-$. The expected count per axis is at least $c(\log k)^{10}$, using the factor $y^{-1/2}$, so independence bounds the probability of zero by the exponential of minus this expectation. Across all axes the expected number of pairs of rows and coordinates above $s_+$ is at most $Ck/(\log k)^{10}$. Hence with high probability fewer than $k/\log^2 k$ rows have $s>s_+$. The bounds use $m D^{-1/2}e^{-s_\pm}=(\log k)^{\mp10}$. Markov's inequality bounds the last failure probability by $C/(\log k)^8$.

We record the concentration estimate used for the background. Include its deterministic evolution to $t_s$ and all continuations formed by adding any admissible vector in $[0,1]^k$ of exact axis masses at $t_s$. The admissible bounds will be deterministic. Suppose on a common interval of length at most a fixed power of $k$ all background densities are bounded by $\exp(o(D))$ uniformly and total masses by $2k$. Then simultaneously the sampled background alone has output discrepancy
$$
 N\le e^{-D/5}
 \tag{12}
$$
with probability tending to one. Sample all original rows, assigning zero to excluded labels. Truncate multipliers at two. The expected excess is $O(e^{-cd})$ by Gaussian exponential moments, so its empirical average and deterministic contribution are negligible uniformly by Markov's inequality. At fixed parameters and time the mean norm error about the truncated expectation is at most $\exp(o(D))/\sqrt m$ by independence in the Hilbert space. Changing one row changes the norm by at most $\exp(o(D))/m$. Exposing rows successively, each centred martingale increment with conditional range length $b$ has exponential moment at most $e^{\lambda^2 b^2/8}$, since the second derivative of the log moment is a tilted variance at most $b^2/4$. Optimization gives a tail at $e^{-D/5}/4$ at most $2\exp(-\exp((3/5-o(1))D))$.

The sup norm Lipschitz coefficient of the system of directions, densities and axis masses is at most $\exp(o(D))$ by the bounded kernel and its Lipschitz spherical gradient. Thus the logarithm of the sensitivity factor over polynomial time is at most $\exp(o(D))$ by Gronwall's inequality. The same bound applies to the log Lipschitz constants of truncated outputs and their means, and speeds are at most $\exp(o(D))$. Use cubes in the axis parameters and time with side $e^{-H_0}$ where $H_0=\exp(o(D))$ dominates these logarithms plus $2D$. One deterministic representative per occupied cube suffices, with at most $\exp(\exp(o(D)))$ representatives since $\log k=o(D)$. This proves (12) even for a subsequent sample dependent choice. For the evolution before $t_s$ alone the density hypothesis already follows from (11). In detail, for density bound $R_0\ge1$ the vector field has Lipschitz constant $C(k+R_0)$ in the maximum norm, by integrating against the original probability and summing $k$ atoms. Between two solutions one can use this estimate directly, regardless of the admissibility of intervening parameters. The logarithm of the number of cubes is at most $(k+1)(H_0+C\log k)$, negligible against $\exp((3/5-o(1))D)$. A time mesh for the interval preceding the addition of the atoms can be used separately.

## The first arrivals

We next show that at $t_s$ one can group real rows by signed teacher line with angle at most $e^{-.8\lambda D}$, total mass $a_j^s$ on each line and remaining nonbackground mass $M$ satisfying
$$
 |\log a_j^s+\lambda D|\le C W_0,\qquad M\le e^{-(\lambda+\kappa)D}.
 \tag{13}
$$
Here $\kappa>4\lambda$ can be secured by taking $\lambda$ small enough. The background Frobenius and individual relative errors are at most $e^{-.9\lambda D}$. In addition there is a set $I$ missing at most $k/\log^2 k$ indices such that
$$
 \max_{i\in I}\log a_i^s-\min_j\log a_j^s\le C J_1 .
 \tag{14}
$$

First stop at total real nonbackground mass $e^{-.95\lambda D}$, background $J_0=k^{-10}$ or a background relative error $k^{-2}$. These tests start strictly by (10), the sample bounds, the early coupling and the bin sum. At the restart $J_0\le C\sqrt k\,m^{-1/5}$, by summing the squared relative bounds and using (1) for the real mass at $t_b$. Until contact the connecting segments have normalized teacher squares at most $Cq$. By (9), (11) and (12) the integrated linear coefficients in (7) are $O(\log k)$, with the nonlinear terms absorbed at additional cost $O(k^{-2})$ per unit time. Integration first for $J_0$ and then for each row gives errors at most $k^C e^{-.95\lambda D}$, excluding both background stops. Indeed, writing $H=e^{-.95\lambda D}$, the squared distance is at most
$$
 k^C(km^{-2/5}+t_s(e^{-2D/5}+H^2)),
$$
and each relative error is at most $k^C(m^{-1/5}+t_s(e^{-D/5}+H+\sqrt k\sup J_0))$. Here $m\ge e^D$ and $t_s=O(k)$, so either estimate leaves room for any fixed power of $k$ when weakening $.95$ to $.9$. Every other real row therefore sees the deterministic field with additive value and angular velocity errors at most $e^{-.9\lambda D}$. When exceptional rows can be present $D=\sqrt k$ and $t_s=O(D)$. Their log mass speed is bounded by an absolute constant from (3), (5) and (11), so choose $A_2$ large enough to keep their mass below $e^{-2D}$. This choice precedes that of $A_1$. For example, take $A_2>3+100C$ if $C$ bounds the log mass speed.

Consider a nonexceptional tail label, $\eta D<s\le A_1D$. For $\varphi=\arcsin p$ its angular speed is bounded below by
$(n-Cq)\sin\varphi\cos\varphi-e^{-.9\lambda D}$
by (4), (5) and positivity of $H'(y)/y$. The scalar equation without the additive error has odds comparable to the background by (10) and (11), and its Lipschitz coefficient has integral $O(\log k)$. A lower comparison thus gives
$$
 p\ge c,\qquad 1-p^2\le C((1+t)^{-1}+q).
 \tag{15}
$$
The inequality need only be used below the comparison angle, avoiding the pole. On the interval in question the deterministic contribution to the log odds is the difference of the mean teacher and complement log speeds, with the mean weighted by $v_j^2$. The common terms cancel, leaving $1-b+c_o$ plus a nonnegative teacher term and $O(q)$. The angular comparison costs at most $e^{C\log k}t_s e^{-.9\lambda D}$.

Up to $x=x_0$ for a small fixed $x_0$, the normalized teacher coordinate velocity is $v_j$ times
$$
 H'(pv_j)/(pv_j)-\sum_i v_i^2 H'(pv_i)/(pv_i)+O(1/k)
$$
plus an exponentially small additive error, by the improved derivative estimate after (11). Using $H'(y)/y=y^2/6+O(y^4)$ we obtain almost everywhere
$$
 x'\le x^2/3+C x^3+C x/k ,
$$
absorbing the exponential error since $x\ge1/k$. Start the increasing scalar solution at the actual $x(0)=(2s/k)(1+O(q))$ from (10) and the relative coupling. Its time $t_*$ to $x_0$ satisfies
$$
 |t_*-3k/(2s)|\le C(\log k+k/D^2) = B_0 .
 \tag{16}
$$
Indeed the difference between $3/x^2$ and the reciprocal speed is bounded by $C(1/x+1/(kx^3))$. The initial relative error costs $O(qk/s)=O(1)$. The integral of the scalar solution up to $t_*$ is $O(\log k)$. Since $U\le\beta x$ before that time and $U\le\beta$ afterwards, and $|h+U|$ has integral $O(\log k)$ by (11), each such row satisfies
$$
 \log(r(t)/r(0))\le4\beta(t-3k/(2s))_++C B_0 .
 \tag{17}
$$
For each unit of time after $t_*$ with $\max u_i^2\le.99$ one saves $.04\beta$ on the right, since $\sum u_i^4\le.99$ there. More precisely the upper bound before using (16) is $4\beta(t-t_*)_++C\log k$ less the stated saving. This distinction will allow summation even when $k/D^2$ exceeds $\log k$.

For a selected label the designated coordinate attains raw square $.99$ by $3k/(2s)+C B_0$ provided the comparison lasts that long. In fact all other normalized coordinates stay bounded by twice their initial moduli plus an exponentially small error until the designated coordinate reaches normalized square $x_0$. This follows by integrating the upper relative speed $C v_i^2+C/k$ with additive forcing, since $(\log k/k)t_s=o(1)$. For example, stop the other moduli at $2|v_i(0)|+e^{-.85\lambda D}$, with time zero at the restart. The integrated coefficient is $O(\log k/D)=o(1)$ and the integrated forcing is $O(k e^{-.9\lambda D})$, so the bound is strict. Their fourth powers sum to $O(1/k)$. Hence $z=v_j^2$ satisfies
$$
 z'\ge p^2 z^2/3-Cz^3-Cz/k-e^{-.8\lambda D}\ge c z^2
$$
for small enough $x_0$, by (15) and $kz(0)\to\infty$. Integrate the inequality for $(1/z)'$. The integrals of $z$ and $1-p^2$ are $O(\log k)$ by the lower speed and (15), and that of $1/(kz)$ is $O(k/s^2)$. This proves the reverse travel bound. From $x_0$ to $.995$ the leading speed is $2z(1-z)H'(p\sqrt z)/(p\sqrt z)$ with $O(1/k)$ error, bounded below by a positive constant for large $k$. The small coordinate bounds persist over this bounded extra time. Equation (16) gives $t\ge c(A_1)k/D$ at capture, so (15) gives the raw square bound. For the inverse estimate explicitly,
$$
 1/z(t)\le 1/z(0)-t/3+
 C\int_0^t(1-p^2+z+1/(kz)+e^{-.8\lambda D}/z^2).
$$
Here $z\ge z(0)\asymp D/k$, and the integral of $z$ is bounded by $C\log(z(t)/z(0))$. The lower bound on $z'$ follows first while $z\ge z(0)/2$ and then excludes exit there.

Any nonexceptional tail row entering the cap has already passed $x_0$, so (16) gives the same lower time bound. From then on $|l|+|1-b|=O(q)$. Once the raw square is at least $.99$, every transverse coordinate has unperturbed log speed relative to the leader bounded above by a negative constant, by (4), (5) and the bounds on $H'(y)/y$. The leader gains at least $.99/6$ in the nonlinear teacher term, while every other teacher gains at most $.01(\pi/2-1)$. Taking the norm of the transverse component divided by the leader gives exponential contraction up to additive $C e^{-.9\lambda D}$, including at a transverse zero by upper derivatives. The cap is invariant until the stop. After capture $\beta-U$ has bounded integral by Lipschitz continuity and contraction. Thus at $t_s$ selected labels have the reverse bound
$$
 \log(r(t_s)/r(0))\ge4\beta(t_s-3k/(2s))-C B_0
 \tag{18}
$$
whenever capture has occurred by then.

To exclude the mass stop, minimize $f(s)=s+6\beta k/s$ on $(0,\log m]$. Its minimum is $f(h_c)=4\beta T_c$ by differentiation. Extending the endpoint by $C\log k$, rounding bins and moving the selected interval by $C_1\log k$ cost $O(W_0)$ since $|f'|\le C(1+k/D^2)$ in the relevant range. For $t\le t_*$ use the more precise estimate after (17), giving $O(\log k)$ for log growth. For $t>t_*$ use (16) to bound log growth by $4\beta t-6\beta k/s+C B_0$, even if the first two terms sum to a negative number. Each bin of the latter rows costs at most $\exp(4\beta t-f(h_c)+CW_0)$ including its restart mass. Summing the $O(D+1)$ bins of both types gives total nonexceptional tail mass at most
$$
 e^{-\lambda D+C W_0}+e^{-\eta D+C\log k}
$$
through $t_s$. Take $\lambda\ll\eta$ and require $CW_0\le\lambda D/1000$ by (2). This strictly excludes the stop, so the lower comparisons are available for the full interval.

Rows with $t_s-t_*<\eta D/(16\beta)$ contribute at most $e^{-\eta D/2}$ in total by the scalar integral estimate and the bin sum. Here we used $4\beta\eta D/(16\beta)=\eta D/4$ and the polynomial growth factor before $t_*$. Of the others, rows failing to enter the cap by $t_s-\eta D/(32\beta)$ save at least $.04\beta\,\eta D/(32\beta)$ in (17). The saving is $\eta D/800$. Group the early entrants by line, retaining the sign of each pole. Taking $\lambda$ sufficiently small compared with these fixed savings and the fixed contraction over $\eta D/(32\beta)$ gives the angle bound and the bound on $M$ in (13) with $\kappa>4\lambda$. For selected labels,
$$
 t_s-3k/(2s)=(h_c-\lambda D)/(4\beta)+O(W_0)
$$
also for the interval at $s_-$ when used. Thus they enter early for sufficiently small $\eta$, and (18) and the first selected mass bound give the lower half of (13).

If $k/D^2\le10$ then $W_0=O(J_1)$ and (14) follows. Otherwise omit from $I$ any group receiving a row with $s>s_+$. The preceding count controls the number omitted, regardless of which axis received a row. The function $f$ decreases up to $s_++1$ since $6\beta k/D^2>4$. For each remaining group the bin sum gives
$$
 \log a_i^s\le4\beta t_s-f(s_+)+O(B_0).
$$
Rounding costs $O(1+k/D^2)$ and the zero positive part terms are negligible by (2) and $\eta>\lambda$, taking the fixed bound on $W_0/D$ small. Every group has the lower bound $4\beta t_s-f(s_-)-O(B_0)$ in logarithms by (18) and one selected row of mass at least $ck/m$, since $D-s_-=O(\log k)$. The difference of the two costs is $O((1+k/D^2)\log\log k)$, proving (14). All sample estimates were made on the original rows. Group membership and the set $I$ can depend on the whole sample.

## A reference with separate masses

At $t_s$ add arbitrary axis masses satisfying (13) and (14) to the deterministic background of (11). Only the inequalities on masses define the admissible set here. The exact moment equations are
$$
 \begin{split}
 a_j'&=2a_j(l+g(1-a_j)-b_j+\xi_j),\\
 b_j'&=2b_j(l+1-X_j+f_j),\qquad n'=2n(l+f_o),\\
 S&=\sum_j X_j+kn .
 \end{split}
 \tag{19}
$$
Here $\xi_j=-2V(e_j)$ and $f_j,f_o$ are the errors of (4) and its complement version averaged with the corresponding squared coordinate weights. In particular
$$
 l'=-4\left[Sl+\sum_j X_j(1-X_j)+\delta\sum_j a_j(1-a_j)
             +\sum_j(a_j\xi_j+b_j f_j)+kn f_o\right].
 \tag{20}
$$

At the addition of the axes the jump in $S$ is at most $k e^{-\lambda D+C W_0}=o(q)$, and $b_j,n$ are unchanged. First wait for the largest $a_j$ to reach $k^{-10}$. Until that hit or time $\lambda D/(2\beta)$ the teacher squares stay $O(q)$ and $n+|l|+\max|X_j-1|=O(q)$. To see this, stop also at four times the initial upper bound $Cq$ for squares, twice the upper bound $Cq$ for $n$, $b_j$ leaving $[1/2,2]$, or $|l|$ reaching a small fixed constant. By (6), the spread of $\log b_j$ stays $O(q)$ since its derivative at extrema is at most $-2(b_{\max}-b_{\min})+Cq$. Now
$$
 \sum(X_j-1)=-kn-l/2,\qquad \sum X_j(1-X_j)=kn+l/2-\sum(X_j-1)^2 .
$$
Thus the mean and spread and (20) give $|l|\le C(q+\sup n)$ by the inward derivative at that level, and $b_j=1+O(q)$. The spread inequality uses $b_{\max}-b_{\min}\ge\frac12\log(b_{\max}/b_{\min})$ on the proposed interval. The log speeds of $n$ and all individual coordinate ratios are $O(q)$, so the integrated bounds are at most $C\lambda/(2\beta)$ since $qD\le1$. Make this less than $(\log 2)/2$, also allowing a factor two for squares. A uniform bound on ratios of coordinate growth factors bounds the growth of any normalized coordinate by the same factor. This closes both remaining tests. These constants depend only on (11) and the fixed upper bounds at the start. Densities change by bounded factors by (3). Since $(\log a_j)'=4\beta+O(q)$, the hit occurs at
$$
 T_p=\lambda D/(4\beta)+O(W_0)
$$
within the proposed interval by (2). Reset time to zero there. We have
$$
 e^{-C W_0}\le a_j(0)\le k^{-10},\qquad b_j(0)=1+O(q),\qquad
 n(0)+|l(0)|=O(q).
 \tag{21}
$$
The bound (14) persists with a changed constant since log growth differences cost $O(qD)$. Also $n(0)\ge k^{-C}$ since the log odds in (11) change by $O(\log k)$ and here by $O(1)$. Each background teacher coordinate in modulus is comparable to $|v_j^0|$ by (10), (11) and the ratio estimates. More explicitly the largest initial log mass at $t_s$ is $-\lambda D+O(W_0)$, and all log increments up to the hit are $4\beta T_p+O(qD)$. The target log mass is $-10\log k$. At the proposed upper time the leading increment would be $2\lambda D$, so the hit must occur first.

## Control of the moments

Let $t_0$ be the first time an axis in $I$ has $a_j=.1$. Put $J_2=C_4 J_1$, $W=t_0+J_2$, $T=k^{100}$, and $\varepsilon=.001$. Use the following envelope for the absolute errors in (19),
$$
 F(t)=
 \begin{cases}
 K_0 q,&t<t_0,\\
 K_0 q e^{-\varepsilon(t-t_0)}
 +K_1 J_2^2\log k/[k(1+\varepsilon(t-W)_+)],&t\ge t_0 .
 \end{cases}
 \tag{22}
$$
Before the hit impose a time limit $C_* W_0$. If the time limit is reached before the hit use just the first branch up to that limit. For every endpoint $t\le T$ respecting the time limit we have $\sup_{[0,t]} F+\int_0^t F=o(1)$ by (2), since $J_2\gtrsim\log k$ and the integral after the hit costs $O(q+J_2^3\log k/k)$ for fixed constants. The jump at $t_0$ is upwards and elsewhere $|F'|\le\varepsilon F$ almost everywhere. We first derive bounds conditional on the moment errors staying below $F$, valid up to every stopped endpoint. All constants in these bounds can be taken independently of fixed large $K_0,K_1$ for sufficiently large $k$.

We claim
$$
 -.05\le l\le10F,\qquad .9\le X_j\le1+\delta a_j+16F,\qquad b_j+ga_j\le g+16F.
 \tag{23}
$$
Initially these are strict for large $K_0$ by (21). Until contact $n\le Cq$ since $(\log n)'\le22F$. The upper bounds imply $a_j\le1+16F/g$ and $X_j-1\le\delta\min(a_j,1-a_j)+16F\le.08$. At $X_j=.9$ both growth rates are positive. At $b_j+ga_j=g+16F$ the two drifts before adding $l$ and errors are at most $-16F+\delta(16F/g)$. This beats $11F$ and the downward barrier speed $16\varepsilon F$. At $X_j-\delta a_j=1+16F$ half its derivative is
$$
 (X_j-\delta a_j)(l+1-X_j)+(1-\delta)\delta a_j(1-a_j)
       +(1-\delta)a_j \xi_j+b_j f_j .
$$
Substituting $1-X_j=-\delta a_j-16F$ gives at most $-5F(1+16F)$, also sufficient. At $l=-.05$ the bracket in (20) is negative by $n=o(1)$ and $\delta/4<.036$. For the other face put $P_+=\sum(X_j-1)_+$, $A_*=\sum a_j(1-a_j)$. Then
$$
 \sum(X_j-1)^2\le .18P_+ +.1(kn+l/2),\qquad
 P_+\le2\delta A_*+22kF,\qquad A_*\ge-15kF .
$$
The first estimate uses the positive and negative bounds $.08,.1$. For the second use $\min(a,1-a)\le2a(1-a)$ on $[0,1]$. Above one the excess is $(a-1)(2a-1)$ and $a-1\le16F/g$. These bounds also give the third estimate. At $l=10F$ the bracket is therefore at least
$$
 9SF+.9(kn+l/2)+.64\delta A_*-3.96kF\ge3kF ,
$$
which beats the barrier speed. This proves (23). At the upper face for $l$, $S=k-5F$ and $9-3.96-.64\cdot .142\cdot15>3$. At the lower face use $\sum X_j(1-X_j)\le kn+l/2$ and $S=k+.025$. The moving bounds are continuous except at the upward jump of $F$, which relaxes all affected constraints. At $W$ the estimate using the speed $16\varepsilon F$ covers either one-sided derivative of the moving upper bounds on the moments.

For $a_j\le.1$ half its log derivative is at least $-.05+\delta(1-2a_j)-17F$, uniformly positive. Thus $t_0<C_*W_0$ by (21) for sufficiently large $C_*$. Until any axis first reaches $.1$ it has $\int a_j\le C$ and $.8\le b_j\le2$. Subtraction in (19) gives on this interval
$$
 \log(a_j(t)/b_j(t))=\log(a_j(0)/b_j(0))+2\delta t+O(1).
$$
Comparing with the first hit in $I$ using (14) at time zero shows that all axes reach $.1$ by $W$ for sufficiently large fixed $C_4$. The same lower growth rate prevents a return below $.1$. In detail, the difference of the two log derivatives is $2\delta(1-a_j)+O(F)$. Until a first hit of $.1$ the log growth rate of $a_j$ is at least $.1$ for large $k$, whence $\int a_j\le1$. At $t_0$ all indices still below $.1$ therefore have $\log a_j\ge-CJ_1$, using $b_j\ge.8$ and (14). A further $C_4J_1$ suffices. These arguments apply only up to the current endpoint. They rule out missing the indicated hits if the endpoint reaches the respective time limits.

Define
$$
 B_g=(\prod b_j)^{1/k},\quad R(t)=\exp(2\theta\int_0^t l),\qquad Y_j=b_j/a_j^{1/g}.
$$
Two cancellations in (19) give
$$
 (\log Y_j)'=2\theta(l-b_j)+O(F),\qquad
 (\log B_g)'=2[(1+1/(2k))l+n]+O(F).
 \tag{24}
$$
In the first, the terms in $1-a_j$ cancel. In the second use the sum of $1-X_j$. Subtracting the second divided by $1+1/(2k)$ from $(\log n)'$ leaves $-2n/(1+1/(2k))+O(F)$, whence
$$
 n\le Cq B_g^{1/(1+1/(2k))}.
 \tag{25}
$$
For $t\ge W$ put $\rho(t)=R(t)/R(W)$ and $u_*(t)=\int_W^t\rho(v)\,dv$. Then
$$
 b_j(t)\asymp\frac{\rho(t)}{1/b_j(W)+u_*(t)} .
 \tag{26}
$$
Indeed, if $\zeta_j$ denotes the error in the first equation of (24), putting $P_j=\rho\exp(\int_W^t\zeta_j)$ gives $(P_j/Y_j)^\prime=2\theta a_j^{1/g}P_j$. Use $.1\le a_j\le2$ and $\int F=o(1)$. Since $\rho(t)\le2\rho(s)$ for $W\le s\le t$ by (23), we obtain $\max b_j\le C/(1+t-W)$ and hence $n\le Cq/(1+t-W)$ by (25) and $T=k^{100}$. Indeed $u_*(t)\ge(t-W)\rho(t)/2$. The fractional power in (25) costs at most $(1+T)^{1/(2k+1)}$ in the decay bound.

In particular
$$
 |l|+\max |1-a_j|+\max b_j+n\le C/(1+(t-W)_+).
 \tag{27}
$$
For the remaining bounds put $D_a=\max(1-a_j)_+$. Equation (20) implies
$$
 l'\ge-4(S+1/2)l-4k(n+\delta D_a+2F).
$$
For $t\ge W$ use $D_a\le H_0(t)$ and $l\ge-H_0(t)/2$ with $H_0(t)=C_3/(1+\varepsilon(t-W))$. At the latter contact the preceding lower bound is at least $ckH_0$ for large $C_3$ by $\delta<.142$ and the estimates on $n,F$. At the former, $a_j'\ge2a_j((g-1/2)H_0-b_j-F)$ dominates $\varepsilon H_0$ since $a_j\ge.1$. The upper excess is bounded by (23), giving (27). Here $(1+\varepsilon(t-W))F(t)=o(1)$ uniformly after $W$, so $C_3$ can be fixed independently of the envelope coefficients. At $W$ both new inequalities hold strictly by (23) for large $C_3$.

## Preventing concentration of the background

Whenever individual errors in (4), including the complement error, are bounded by $F$ for a label up to $t$, integration and (19) give
$$
 z_j(t)^2=z_j(0)^2\frac{b_j(t)}{b_j(0)}e^{O(\int_0^t F)},\qquad
 |P_T^\perp z(t)|^2=|P_T^\perp z(0)|^2\frac{n(t)}{n(0)}e^{O(\int_0^t F)} ,
 \tag{28}
$$
where $P_T^\perp$ projects off the teacher span. Until $t_0$ stop at a normalized teacher square $C_0 q$ or equality in a moment error test. Under the moment tests, (23) gives $b_j\ge.8$ on $I$ through $t_0$. Provided the individual errors are at most $F$, the subset cut, (21) and (28) then give a constant lower bound for the teacher squared norm relative to the starting mass. Every numerator in (28) relative to that mass is at most $Cq$, so the normalized teacher squares are at most $C'q$. Here $C'$ is independent of $C_0,K_0$, since we may use $\int F\le1$ for sufficiently large $k$. Take $C_0>2C'$ also large enough for strict initial bounds by (21) and the coordinate comparison following it. Choose $K_0$ to dominate (6) at $Q=C_0q$ with a strict margin, using the boundedness in (23) and allowing also for the initial errors in (21). On the stopped interval (6) therefore gives the required individual bounds and strictly improves the moment tests. Equation (28) now strictly improves the square test. Zero components remain zero by reflection, so we used only continuous square and moment tests. Continuity on the compact support proves the bounds up to $t_0$, including the left limit. Also the mass per label stays polynomial by (28), (23) and $n(t)/n(0)\le e^{22\int F}$.

At $t_0$ all $b_j,n$ are at least $k^{-C}$. Indeed the integrating factor in (24) from time zero gives $Y_j(t)\ge c R(t)/(1+t)$ since $Y_j(0)\ge c$, $R\le2$ and $a_j\le2$. For $a_j\ge.1$ this gives $b_j\ge cR/(1+t)$ and otherwise $b_j\ge.8$. By (24) and $qW_0=o(1)$,
$$
 B_g(t)\asymp R(t)^{(1+1/(2k))/\theta}
 \ \ge\ c(cR(t)/(1+t))^{1/\log^2 k}
$$
up to a constant in the inequality, using the bound on $I$. The exponent $(1+1/(2k))/\theta-1/\log^2 k$ is bounded below by one and $1+t$ is polynomial. Thus $R\ge k^{-C}$ and integration of the $n$ equation from (21) gives the claim. After $t_0$, under just the moment tests, (8), (19) and (27) imply
$$
 \min(n,\min b_j)\ge k^{-C}e^{-CJ_2},\qquad
 \sup_{\rm labels} r_{\rm bg}\le k^C e^{CJ_2}.
 \tag{29}
$$
In fact the integrals of the absolute log speeds from $t_0$ are $O(J_2+\log k)$ since $W-t_0=J_2$.

We prove that at each $t\in[t_0,W]$ at least $\gamma k/\log k$ indices have
$$
 b_j(t)\ge c/J_2,\qquad \gamma=1/10 .
 \tag{30}
$$
Fix such an endpoint under the moment tests. For $t_0\le s\le t$ put $r_s=R(s)/R(t)\ge1/2$ and $u_s=\int_s^t r_v\,dv$. The same integrating factor as in (26), now using just $a_j\le2$, gives
$$
 1/Y_j(t)\le C(r_s/Y_j(s)+u_s).
$$
If $a_j(t)\ge.1$ then $Y_j(t)\le Cb_j(t)$, so $u_s b_j(t)\le c_4$ for small $c_4$ implies $b_j(s)\le C r_s b_j(t)$. For $a_j(t)<.1$ this holds unconditionally by $b_j(t)\ge.8$. Indeed multiply the inverse inequality by $Y_j(t)$, absorb $Cu_s Y_j(t)\le1/2$, and use $b_j(s)\le C Y_j(s)$. In all cases $b_j(s)/b_j(t)\le C(r_s+u_s)$ since $b_j(s)\le2$.

Suppose (30) fails with $c=c_4/(2M_0)$ for a large fixed $M_0$. Work backwards while $r_s\le M_0$, so $u_s\le M_0 J_2$. Except on fewer than $\gamma k/\log k$ indices the stronger ratio bound applies. Taking geometric means yields
$$
 B_g(s)/B_g(t)\le C r_s(1+2M_0J_2)^{\gamma/\log k}\le C' r_s .
$$
The final constant is independent of fixed $M_0$ for sufficiently large $k$, since $J_2\le k$. By (24) the ratio is comparable to $r_s^{(1+1/(2k))/\theta}$ because $\int_s^t(n+F)=o(1)$. This bounds $r_s$ independently of $M_0$. The comparison constants here can be taken uniform because $qJ_2=o(1)$ and the fixed factor $(1+2M_0J_2)^{\gamma/\log k}$ is eventually at most $e^{2\gamma}$. Choosing $M_0$ larger extends the interval back to $t_0$. Some below-threshold index belongs to $I$, so $b_j(t_0)\le CM_0 c/J_2$ contradicts $b_j(t_0)\ge.8$. This proves (30).

To close the tests after $t_0$, set $Q_*=K_2 J_2^2\log k/k$. By $J_2^3\log k/k=o(1)$, $1/k\le Q_*\le k^{-c}$ for some fixed $c>0$. Integrate against background mass the continuous function of the maximum teacher square which is zero through $Q_*/2$, one from $Q_*$ onwards and linear between. Stop at integral $e^{-C_6 J_2}$ or equality in a moment error test. Choose $C_6$ so large in terms of (29) that division of this mass by any $b_j$ or $n$ still leaves at most $k^{-600}$. The constants of (29) are independent of $K_1,K_2$. The new moment envelope jumps upwards at $t_0$, so the previous strict moment bounds suffice there.

On a stopped interval, split off the mass with maximum square above $Q_*$. This split preserves all sign and complement symmetries. Estimate (5) with this extra mass gives (6) for the other labels. For test directions on the split part use (5) for the retained source and the uniform paired quotient bound times the split mass for the rest. All individual errors are bounded by a constant using also bounded $H'(y)/y$. Their effect on the weighted averages in (19) is negligible by (29). Therefore (27) and (6) give errors strictly below (22) for the moments and for each label with squares at most $Q_*$, once $K_1$ is sufficiently large relative to $K_2$. The $O(k^{-500})$ terms are negligible through $T$. In particular the error bound is
$$
 C Q_* /(1+(t-W)_+)+O(k^{-500})+O(k^{-600}).
$$
The second term of the branch for $t\ge t_0$ in (22) dominates this bound strictly for $K_1$ large relative to $K_2$, even at $T=k^{100}$.

It remains to justify the mass test, including its initial instant. For any fixed deterministic reference and stopped endpoint, remove from the original background labels probability at most
$$
 Ck e^{-c A_3 J_2}+Ck^{101} e^{-ck/\log k}
 \tag{31}
$$
so that the remaining labels satisfy both of the following properties.

* $\max_j(v_j^0)^2\le A_3 J_2/k$.
* From $t_0$ through the earlier of the endpoint and $W$, some set of indices with $b_j\ge c'/J_2$ carries at least $c'/\log k$ squared norm of $v^0$ at each time.

The first follows from the coordinate tail. For the second take a grid of unit steps and a possible shorter last step, including endpoints, with at most $2+k^{100}$ points, and choose a deterministic set of $\lceil\gamma k/\log k\rceil$ indices from (30) at each grid point. A fixed set fails the required mass bound with probability at most $Ce^{-ck/\log k}$ by the Gaussian squared norm estimates. Use $|(\log b_j)'|\le C$ between grid points. These are absolute probabilities under the original uniform law, so restrictions of that law can only reduce the mass of failures in probability. The grid argument concerns one deterministic continuum at a time.

Apply the first probability bound in (31) separately at $t_0$, before using any estimate on split mass. At $t_0$ the first cut alone and (28) with $I$ give maximum teacher square at most $C A_3 J_2/k<Q_*/2$. The mass of failures is below the stopping threshold by the polynomial density bound there for large $A_3$. This initializes the test. For a stopped endpoint use both cuts and integrate (28) until any square first reaches $Q_*/2$ on the given label. Up to $W$ the teacher norm squared relative to starting mass is at least $c/(J_2\log k)$, while each numerator is at most $C A_3 J_2/k$. After $W$, use the indices at $W$ in (26). The lower bound becomes $c\rho(t)/[(J_2+u_*(t))\log k]$ and each numerator is at most $C A_3 J_2\rho(t)/[k(1+u_*(t))]$. The ratio after $W$ is at most $C A_3 J_2^2\log k/k$ since $(J_2+u_*)/(1+u_*)\le J_2$. Thus $K_2$ sufficiently large relative to $A_3$ excludes the individual exit. Multiplication of (31) by the density bound (29) gives strictly less than $e^{-C_6J_2}$ for sufficiently large $A_3$, since $J_2\gtrsim\log k$ and $k/\log k\gg J_2$. The choices after fixing the time constants and $K_0$ are $C_6,A_3,K_2,K_1$ in this order. This excludes both stops and proves (27) and (29) to time $T$. For example, if the upper bound in (29) is $k^H e^{HJ_2}$ and $J_2\ge c_0\log k$, it is enough for the first term of (31) that $c A_3>C_6+H+(H+2)/c_0$. The density bound and the grid are used separately for each deterministic reference, before invoking (12).

## Transfer and choice of constants

Use the common endpoint $t_s+k^{100}/2$ measured from the uniform restart. The preceding deterministic bounds cover this interval for every admissible axis vector. Before the hit of $k^{-10}$ the background densities are polynomial, and (29) is $\exp(o(D))$ by (2). Thus (12) applies. At $t_s$ choose the actual group masses of (13) and put each grouped comparison row on its nearer signed axis with its actual mass. The reference contribution of the group is exact at all subsequent times by the common log speed. Use the original sampled background with the chosen reference, and omit only the remaining real rows. The sampled background mass is bounded by taking the Gaussian mean in (12). The real mass remains $O(k)$ throughout by (1) from the restart coupling. For the new reference the time of the hit of $k^{-10}$ is a deterministic function of the added vector. The actual choice is covered by the simultaneous event (12), including at that hit.

At this change $J_0\le e^{-.89\lambda D}$ by the background estimate and the product of the angle bound with the square root of the total grouped mass. Indeed the group contribution to the distance is at most $e^{-.8\lambda D}\sqrt{k e^{-\lambda D+C W_0}}$. The change does not modify any real row. All retained relative errors are at most $2e^{-.8\lambda D}$. Until the largest reference axis mass reaches $k^{-10}$ we have $h\ge-\beta-O(q)$ everywhere by (3), $h=-\beta+O(q)$ on the axes, and $|h|=O(q)$ on background directions. Stop at $J_0=k^{-10}$, any relative error $k^{-2}$ or $M=k^{-10}$. By the field error bound after (7) the omitted mass has log growth at most $4\beta+o(1)$, so
$$
 M\le\exp(-\kappa D+C W_0+o(D))\le e^{-\kappa D/2}.
$$
On connecting segments (9) gives $O(q)$ on the background and the pole estimate gives $2\beta+o(1)$ on the axes. Equation (7) implies
$$
 J_0\le e^{(2\beta+o(1))T_p}
 \left[e^{-.89\lambda D}+C\sqrt{T_p}(e^{-D/5}+e^{-\kappa D/2})\right]
 \le e^{-.3\lambda D}.
$$
Here $2\beta T_p=\lambda D/2+O(W_0)$. In the relative equation the added $2h$ cancels the leading axis exponent, so the integrated linear coefficient is at most $o(D)$ and the forcing is exponentially small. This excludes the remaining stop. More explicitly the bound for a relative error is
$$
 e^{o(D)}\left(2e^{-.8\lambda D}
 +C T_p(e^{-D/5}+e^{-\kappa D/2}+\sqrt k\,e^{-.3\lambda D})\right)
 \le e^{-.25\lambda D}.
$$
The estimates are uniform up to the first contact, since the nonnegative upper bounds on growth may be integrated for the entire proposed duration.

From this hit onwards use (8) globally. By (27) its integral is at most $C(W_0+\log k)$ since $W\le C W_0$. Stop at $J_0=k^{-300}$ or $M=k^{-300}$. The cubic and quartic in (7) cost $o(1)$ in the integrated coefficient, and the field error contributes $o(1)$ to integrated log growth of $M$ by the stop and (12). Integration first for $M$ and then for $J_0$ gives $M+J_0\le e^{-c\lambda D}$, strictly improving the stops. In detail, let $G_1$ bound the integrated upper rate for $\log M$ from the reference alone and $G_2$ bound the integral of (8) for the distance. Use zero omitted mass directly if necessary. With $G_1+G_2\le\lambda D/100$, the bounds up to a stop are
$$
 \sup M\le e^{G_1+o(1)-\kappa D/2},\qquad
 \sup J_0\le e^{G_2+o(1)}
 \left(e^{-.3\lambda D}+C k^{50}(e^{-D/5}+\sup M)\right).
$$
Indeed $k^{100}\sqrt k\, k^{-300}=o(1)$ controls both additional integrated rates. Since $\log k=o(D)$ the sum is at most $e^{-.25\lambda D}$ for large $k$.

First fix the uniform restart coefficient and a cutoff $\eta$ small enough for (11) and the positive capture margin from $h_c/D\ge\sqrt{6\beta}$. Then fix the exceptional mass exponent, $A_1$, and the constants in the selection and travel estimates. The savings from the cap and the contraction over $\eta D/(32\beta)$ are fixed independently of small $\lambda$. Fix $\kappa$ below half of the smaller mass saving and take $\lambda$ small enough for the angle estimate, $\lambda<\min(\eta/10,\kappa/4,1/100)$ and the estimates before (21). All constants multiplying $W_0$ in (13) and (16) to (21) can now be fixed independently of $P$. Choose the bounds in (21), then $C_*$ and $C_4$ using the lower growth rate and the log ratio estimate following (23). This fixes the upper bound for $W$ in multiples of $W_0$. These choices only need the eventual smallness of $F$ and its integral for any fixed choices. Fix $C_0,K_0$ for the interval through $t_0$. Use (23) to (27) to fix $C_3$, the constants of (29), and then $c_4,M_0,c$ for (30). Take $C_6,A_3,K_2,K_1$ in this order as above. The threshold for sufficiently large $k$ may depend on all these choices. Require the total $O(W_0)$ allowances in arrival log masses and times converted by $4\beta$, including the uncertainty of $T_p$, to be at most $\lambda D/1000$, decreasing this fraction further if necessary for the fixed cap time margin. Require the sum of the growth exponents bounded by $C(W_0+\log k)$ in the last transfer to be at most $\lambda D/100$. These are finitely many requirements $C_i W_0/D\le c_i$ with fixed positive constants, since $\log k\le W_0$. Taking $P^3>2\max_i C_i/c_i$ in addition to the uniform start and bounded $k$ requirements suffices by (2). This choice covers all larger widths directly.

At the common endpoint (27) gives reference output error at most
$$
 \sqrt{\pi/2}\left(\sum_j |1-a_j|+\sum_j b_j+kn\right)\le C k^{-99}.
$$
The additional output error is at most $C(\sqrt k J_0+M+N)=o(k^{-100})$. Since $L=\|G\|_2^2/\pi$, the real loss is at most $C^\prime k^{-198}$, which for $k^{88}>2^{584}C^\prime$ is less than $2^{-584}k^{-110}$. The teachers have lengths one and separation one and $m\ge k$. The finite parameter argument in "Local decay and convergence" of PROOF.md, with its threshold $\epsilon_0$ and rate (C), therefore gives convergence of the actual Euclidean rows to an exact fit. The elapsed time is $O_B(\log d+k^{100})$ up to the fixed clock conversion, as required.


## ReLU rows in opposite pairs

**Corollary.** Let $e_1,\ldots,e_k$ be orthonormal as in the theorem, $x_+=\max(x,0)$, $V=\sum_{j\le k}e_j$ and let $b_*\in\mathbb R^d$ be arbitrary. Consider the student $b^TX+\sum_{i=1}^{2m}|z_i|(z_i^TX)_+$, the teacher $b_*^TX+\sum_{j=1}^k(e_j^TX)_+$, and Euclidean gradient flow of half the mean squared error in $b$ and all the rows jointly. Start with $b(0)=b_*+V/2$, with independent rows $z_1,\ldots,z_m$ of law $N(0,S_0I_d/(2md))$, and with $z_{m+i}=-z_i$. Under the hypotheses of the theorem on $k,m,d,S_0$ its conclusions hold for this flow, with the loss sublevel divided by four and the time multiplied by four. Here $m\ge d^P$ is the number of independent draws, and the student has $2m$ rows.

Proof. We first check that the joint gradient is locally Lipschitz, including at zero rows. The derivative of $|u|(u^Tx)_+$ in $u$ is $J_u(x)=(u^Tx)_+u/|u|+|u|1_{u^Tx>0}x$ for almost every $x$, with $J_0=0$, since the function is at most $|u|^2|x|$. On bounded parameter sets the residual and its difference quotients are at most $C|x|$, so the gradient in a row is the mean of the residual times $J_u(X)$ by dominated convergence. For $|u|\ge|v|>0$ with angle $\theta$ between $u$ and $v$ we have $|v|\,|u/|u|-v/|v||\le|u-v|$ and hence
$$
 |J_u(x)-J_v(x)|\le|x|\,(3|u-v|+|v|\,1_{(u^Tx)(v^Tx)<0})
$$
almost surely. The signs disagree with probability $\theta/\pi$ independently of $|X|$, and $|v|\theta/\pi\le|v|\,|u/|u|-v/|v||/2\le|u-v|/2$. For $v=0$ use $|J_u(x)|\le2|u||x|$. Thus the gradient is locally Lipschitz and the flow is unique. It exists for all times, since the integrated squared speed is at most the initial loss.

For rows in opposite pairs, $x_+=(|x|+x)/2$ gives the residual
$$
 (b-b_*-V/2)^TX+\tfrac12 G_1,\qquad
 G_1=\sum_{i\le m}|y_i|\,|y_i^TX|-\sum_{j\le k}|e_j^TX|,\qquad y_i=\sqrt2\,z_i .
$$
At $b=b_*+V/2$ the residual is the even function $G_1/2$. The gradient in $b$ is the mean of the residual times $X$ and vanishes. Write $\sigma$ for the sign function. The gradient in a single row $z$, with its partner held fixed, is the mean of $\tfrac12G_1$ times
$$
 (z^TX)_+\,z/|z|+|z|\,1_{z^TX>0}X ,
$$
and only the even part $\tfrac12(|z^TX|\,z/|z|+|z|\sigma(z^TX)X)$ of the second factor contributes. This part is odd in $z$, so opposite rows have opposite velocities. The gradient field is therefore tangent to the affine space of paired rows with $b=b_*+V/2$, and by uniqueness the flow stays in it. A row that is nonzero initially stays nonzero, again by uniqueness. With $L$ the loss of the theorem for the rows $y_1,\ldots,y_m$, the gradient in $z_i$ is
$$
 \tfrac14\,\mathbb E\,G_1(|z_i^TX|\,z_i/|z_i|+|z_i|\sigma(z_i^TX)X)=\nabla_{y_i}L/(4\sqrt2).
$$
Hence $y_i'=-\nabla_{y_i}L/4$ in the original time, and the loss of the ReLU model is $L/4$. The rows $y_i$ start independently with law $N(0,S_0I_d/(md))$, so the theorem applies to them. $\square$
