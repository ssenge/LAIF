# Population gradient flow for all numbers of orthonormal teachers

## Theorem

For every fixed $B\ge1$ there are constants $P,C>0$ depending only on $B$ with the following property. For each integer $d\ge1$ take any integer $1\le k\le d$, any orthonormal system $e_1,\ldots,e_k$ in $\mathbb R^d$ and any $d^{-B}\le S_0\le Bd$. Set $m=\lceil d^P\rceil$. Initialize the rows independently with law $N(0,S_0 I_d/(md))$ and run ordinary Euclidean gradient flow in all the rows for
$$
 L=\tfrac12\mathbb E
 \left(\sum_{i=1}^m |z_i|\,|z_i^TX|-\sum_{j=1}^k|e_j^TX|\right)^2,
 \qquad X\sim N(0,I_d).
$$
With probability $1-o(1)$ as $d\to\infty$, the loss reaches $2^{-584}k^{-110}$ or less by time $d^{C}$, and the rows converge as time tends to infinity to a limit of loss zero. The error probability is uniform in $k,S_0$ and the orthonormal system.

## Relation to earlier results

Large numbers of teachers were learned before with modified training. For $k=d$ and teacher weights between $1/(\kappa d)$ and $\kappa/d$, truncated gradient descent in two stages, on polynomially many samples and at a width polynomial in $d$, reaches the population loss $O(d^{-1-Q})$ with a small constant $Q>0$ [2]. For $(\log d)^C\le k\le d$, spherical gradient steps on the correlation loss, in which the student rows do not interact, followed by ridge regression for the output weights reach every loss $\epsilon>0$ at a width equal to $k$ up to logarithmic factors [9]. The link functions there have positive Hermite coefficients of degrees $2$ and $L\ge3$ and none in between, whereas $|x|$ has a positive coefficient of degree $2$ and a negative one of degree $4$. Both results use finitely many samples. Under the correlation loss, about $k\log k$ separate unit rows, each following its own gradient flow, find all $k$ orthogonal directions, also for $|x|$ [13]. The theorem above concerns the population loss. It adds that a single run of the unmodified gradient flow of the square loss, with interacting rows, converges to an exact fit. The numbers refer to the reference list in [README.md](README.md).

## Overview

In the proof denote the theorem parameters $B,C$ by $B_0,C_{\rm time}$ to reserve $B$ for a sum of moments and $C$ for estimates. All logarithms are natural. Put $D=\log m$. For $k\log(2k)\le(\log d)^3$ we use the theorem of PROOF_POLY.md. Outside this range $h=\log k\to\infty$ and
$$
 \frac{kh^2}{D^3}>\frac{(\log d)^3}{D^3}\frac{h^2}{h+\log2}\longrightarrow\infty
$$
for every fixed $P$. We call $h\le(\log D)^{40}$ the intermediate range and $h>(\log D)^{40}$ the large range in the remaining proof. In both we may assume $k\ge D^3/h^2$. In the intermediate range $d$ exceeds every fixed power of $k$ and $D$ exceeds every fixed power of $h$. In the large range $k$ exceeds every fixed power of $D$, but the complement of the teacher span may even be empty.

Write mass for squared row length. Most directions stay spread over many coordinates while a few rows approach teacher lines. We transport a continuous distribution of the first group, called the background. We follow the other sampled rows, called the tail, in the real flow. When a tail row comes sufficiently close to a line we put its current mass on that line in the comparison, continuing to use its real mass. No change is made to the flow. A line learns when the sum of its assigned masses reaches $.1$. Before learning, its background second moment stays of order one. Afterwards that moment is at most a constant divided by one plus the time since learning.

To predict the order of learning we divide the coordinates of a direction by the square roots of the corresponding background moments and choose a common scale to remove the projection onto the sphere. The leading nonlinear velocity is cubic. The reciprocal square of a large coordinate therefore decreases at a rate determined mainly by the sum of the background moments in the teacher span. Integrating this rate gives a common clock. We time the first entry into a cap, where the squared projection on a line reaches $.9$. In the large range we remove a common early drift to get sufficient accuracy. In the intermediate range we start the comparison later, calculate the correction to the initial reciprocal and observe the clock one mass growth time earlier. The uncertainty in this delay is much smaller than the delay itself.

We prove small integrated timing errors for most rows by estimates uniform in the moment weights. An exceptional row can affect only one relevant column. Thus the waiting set differs from a prefix in the order of increasing Gaussian column maxima by a narrow band of ranks and a few arbitrary columns. Every sampled row has controlled square sums on these prefixes, even after deleting a small fraction of a prefix. We can afford the full maximum square on each arbitrary extra column. Summing over the ages of learned lines now controls weighted sums for every row, including those with inaccurate clocks.

We stop using the order while many lines are still waiting. In the large range an earlier, more accurate estimate bounds the remaining reciprocal even for an exceptional winner. In both ranges we keep the moments of a whole set of recently waiting lines to control the last arrivals. In the intermediate range the remaining mass growth interval is long enough for several coordinates of one row to become large. We bound its growth by comparing each such coordinate with many rows that started slightly further ahead in that column. Once all lines have learned, the comparison evolves autonomously until the loss is small enough for local convergence.

## Scales and order of choices

Use $J_*=\log k$ for the logarithm in both ranges. In particular $J_*=h$ in the intermediate range. We use $B$ for the sum of the background teacher moments. In inequalities $C$ and $\kappa$ denote positive constants that may respectively increase and decrease. Write $\lesssim$ for an upper bound up to a constant and $\asymp$ for bounds in both directions. All $o(1)$ estimates are for fixed constants. Polynomial bounds in $d$ or $k$ have exponents independent of sufficiently large fixed $P$. Put $M=d$ in the large range and $M=k$ in the intermediate range. The latter convention applies after the initial uniform transport. Use the following scales.

* In the large range let
$$
 N=\lceil D^3 J_*^{1.5}\rceil,\quad N_1=\lceil D^{12}\rceil,\quad
 T_+=D J_*^{.65},\qquad A=\alpha D .
$$
* In the intermediate range let
$$
 s_0=D/h^{30},\quad A=s_0/h^4,\quad \rho=h^{-40},\quad
 N=\lceil D^3/h^8\rceil,\quad W_0=k h/D^2+D.
$$
Then $W_0\le2kh^2/D^2$, $N/k=o(1)$ and $A/h\to\infty$.

The global constants can be fixed in the following order. The bounds used to make these choices are proved below.

1. Fix the constants for the uniform start in PROOF_POLY.md, the Gaussian concentration constants, a small prefix fraction $\varepsilon$ and a fixed $\gamma\in(0,1/10)$ for the intermediate subset estimate. Fix an integral tolerance $\iota>0$ with $\exp(50\theta\iota)<2$, where $\theta=(\pi-3)/(\pi-2)$.
2. Take $C_E,C_0$ large for the early count and the clock limit in the large range, and $C_*$ large for the initial comparison in the intermediate range. Take $c_3>0$ small using the waiting moment lower bound and the upper bounds for $B$ from the age sums in Lemmas 10 and 15. These bounds use only the fixed tolerance and absolute moment bounds.
3. Choose the intermediate clock limit coefficient $C_{15}$ by Lemma 15, then the duration bound $C_{17}$, candidate thresholds $C_{18},C_{13},C_{14}$ in that order and the backward comparison constant $M_b$ in Lemma 5. The candidate probability estimates hold for any such fixed thresholds.
4. Take the initial error coefficients $K,K_2,K_3$ sufficiently large. Choose $\eta>0$ small for the large range background cut and integral estimate. Increase the coefficients at switches, using $K'$ and finally $K_+$ for the continuation. Fix the decay barrier coefficient $C_{12}$ using the absolute moment bounds. The bounds determining these coefficients use the fixed integral tolerance.
5. Choose the lift cutoff exponent $L_{\rm cut}$ after the polynomial moment bounds. Fix the cap delay coefficient $C_4$ large enough to exceed the time needed at the pole growth rate, allowing the polynomial losses of Lemma 8, and fix $C_5$ for the waiting set inclusions. Choose $\alpha>0$ small compared with $\eta$ using the cap contraction and mass estimates. Fix all polynomial exponents in the comparison and interpolation estimates.
6. Take a single fixed $P$ large enough for the small range theorem, the uniform start, Gaussian events, sampling estimates and exponential error bounds. Finally take $C_{\rm time}$ large enough for the three time bounds.

## Equations and comparison tools

Use the time $2t_{\rm original}/\pi$, denoting differentiation in this time by a prime. In a teacher adapted orthonormal basis put $r=|z|^2$, $u=z/|z|$ for a nonzero row and $\psi_u=|u^TX|/\sqrt{2/\pi}$. The normalized output is the sum of $r\psi_u$, or its integral over the original probability labels for a continuum. We keep the original weights when restricting a continuum. Write $\mathcal H(u)$ for the inner product in Gaussian $L^2$ of the normalized residual with $\psi_u$, and $S$ for total student mass. By PROOF.md, "Normalization and equations", (1) to (4),
$$
 \langle\psi_u,\psi_w\rangle=1+J(u\cdot w),\quad
 J(x)=\sqrt{1-x^2}+x\arcsin x-1,\qquad
 u'=-\nabla_s\mathcal H,\quad (\log r)'=-4\mathcal H ,
$$
$$
 4S(k-(\pi/2)S)\le S'\le4S(k+\pi/2-1-S)
$$
for autonomous flow, where $\nabla_s$ is spherical gradient. That section gives existence, uniqueness, joint Lipschitz continuity of the kernel gradient and Lipschitz continuity of its spherical Hessian under parallel transport. Its supremum norm argument on compact label sets also works for continuous bounded forcing by finitely many line masses. Indeed these add a bounded Lipschitz angular field and can only reduce the upper mass growth bound for the transported part. We concatenate at finitely many jumps.

Set $H(x)=J(x)-x^2/2$, $G(x)=H'(x)/x$ with its continuous value at zero, $\beta=H(1)$, $b_*=\pi/2-1$, $\delta=2\beta=\pi-3$, $g=1+\delta$. The positive series gives
$$
 0\le H(x)\le\beta x^4,\qquad x^2/6\le G(x)\le b_* x^2,\qquad G(x)=x^2/6+O(x^4).
$$
Let the background mass measure $\mu_{\rm bg}$ on directions be invariant under all coordinate sign changes and permutations in the complement $o$ of dimension $p=d-k$. Use
$$
 b_j=\int w_j^2\,d\mu_{\rm bg}\quad(j\le k),\quad
 B=\sum_{j\le k}b_j,\quad c=\int w_i^2\,d\mu_{\rm bg}\quad(i>k),\quad kn=pc .
$$
For $p=0$ set $n=c=0$ and omit complement equations. With additional masses $a_j$ on teacher lines put $X_j=a_j+b_j$, $S=\sum_j X_j+kn$, $l=2(k-S)$. The poles of each line give identical outputs. Reflection symmetry diagonalizes the covariance and makes the lines stationary in angle. Thus by PROOF_POLY.md (3) and (4)
$$
 \mathcal H=-l/2+\tfrac12\sum_j(X_j-1)u_j^2+\tfrac c2|u_o|^2
             -\sum_j(1-a_j)H(u_j)+V,\qquad V(u)=\int H(u\cdot w)\,d\mu_{\rm bg}(w).
$$
Unqualified coordinate sums in the field are over teachers. We use the row and output estimates of PROOF.md (16) and PROOF_POLY.md (7) to (9). In particular a field discrepancy in value and spherical gradient is bounded by a constant times the output discrepancy, by the bounded feature derivative. For a fixed deterministic transport with independent sampled output contributions of norm at most $U_0$ before division by $m$, the expected norm of the centred mean is at most $U_0/\sqrt m$ by variance. Changing one input costs at most $2U_0/m$, so bounded differences gives failure at most $\exp(-\kappa m\epsilon^2/U_0^2)$ at tolerance $\epsilon\ge2U_0/\sqrt m$.

## Simultaneous Gaussian estimates

Write $q_{ij}$ for independent standard normals generating the initial rows, and suppress the row index on a single label $q$. Put $M_j=\max_i q_{ij}^2/2$, $\xi(q_j)=3D^2/q_j^2$ and $\xi_j=3D^2/(2M_j)$. Let $I_z$ be the first $z$ columns in increasing order of $M_j$ over teacher columns. In the next lemma use $s=q^2/2$ coordinatewise in both ranges. A winner in a column is the row attaining its maximum, unique almost surely. Put $\xi_{\max}=\max_j\xi_j$.

**Lemma 1 (Gaussian estimates).** With probability $1-o(1)$ the following statements hold simultaneously for the sample in either range, with the indicated choices of parameters.

1. All $q_{ij}^2$ are at most $4D$, teacher sums of squares equal $k(1+O(\sqrt{D/k}))$, and each row has at most one teacher $s>.9D$. Also any row with a teacher score $s>.95D$ has all other teacher $s<.1D$. These assertions follow from chi-square tails and union bounds ($\log d\le D/P$). Here and below the chi-square bounds follow by optimizing the exponential moment $(1-2t)^{-j/2}$ in dimension $j$. The latter pair bound uses the $\chi_2^2$ tail. All $M_j$ lie in $[D-4\log D,1.01D]$. The upper bound follows by a union bound, the lower by independence and $\Pr(s>x)\asymp e^{-x}/\sqrt x$ for $x\ge1$, obtained by integrating the density.
2. Put $H_*(x)=\#\{j:\xi_j\ge x\}$. In an interval of length $v\le c_*/J_*$ starting at $x$, the drop of $H_*$ is at most
$$
 C J_*(v+D^{-6})H_*(x)+C D^{1.1}. \tag{1}
$$
This holds also with closed endpoints for the drop. Indeed the survival probability is $\Pr(s\le 3D^2/(2x))^m$. On the relevant range where it is at least $k^{-2}$ its absolute log derivative is $O(J_*)$ by the density to tail ratio and $m\Pr(s>3D^2/(2x))\le2\log k$. Truncate at probability $k^{-2}$ (with high probability no observations beyond this), and use a mesh $D^{-6}$ over $[D,2D]$. On each mesh interval or union of consecutive intervals the count is at most twice its expectation plus $C D^{1.1}$ and each survival count bounds half its expectation minus $C D^{1.1}$ by binomial exponential moments. Include the truncation endpoint in the mesh. The rounded starting count exceeds the true starting count by at most the band count, so for small $c_*$ we can absorb this difference on the right. Rounding out gives (1), including endpoints outside this range by constancy.

In the large range all ranks through $3N_1$ have $\xi$ within $C\log D/J_*$ of $\xi_{\max}$. Indeed writing $\lambda=-m\log\Pr(s\le y)$, with high probability the first $3N_1$ maxima in ascending order have $\lambda$ between $\log k-16\log D$ and $\log k+3\log D$ since the expected counts beyond these two levels are $D^{16}$ and $D^{-3}$, respectively. Use binomial concentration for the former and Markov's inequality for the latter. Here $|d\log\lambda/dy|\asymp1$ and the transformation to $\xi$ has bounded derivative.
3. For each row and all prefix sizes $j_0\ge N/2$, the sum of $q_j^2$ over $I_{j_0}$ is $j_0+O(\sqrt{Dj_0}+D)$. On any subset of this prefix of size $z\ge1$ it is at most $C[z\log(ej_0/z)+D]$. The same centred full prefix bound holds for
$$
 \phi_x(q)=\frac{q^2}{1-q^2 x/(3D^2)}\,{\bf1}_{q^2\le .2D},
 \quad 0\le x\le 2D
$$
with centring by its normal expectation $\mu(x)=1+O(1/D)$. Indeed the denominator on the truncation is at least $1-.4/3$, so the correction is bounded by $Cq^4/D$ there and $|\mu'|\le C/D^2$. For the subset upper bound one also needs sets of size $z$ **outside** the prefix. For these use $C[z\log(ek/z)+D]$ over all columns. To prove the prefix assertions, order by maxima omitting the tested row. This is independent of it and changes each prefix in at most one exchange since a row can win only one column by item 1. Apply Gaussian exponential moments, also valid uniformly for $\phi_x\le 2q^2$, and the subset union bound $\binom{j_0}z\le(ej_0/z)^z$. Use a mesh $d^{-10}$ in $x$ and the polynomial derivative bound on the truncation. All failure exponents can exceed $3D$ before the row union.
4. For arbitrary $0\le w_j\le2$ with $W=\sum w_j\ge n_*/2$, and any $r_*$ distinct rows, the average over these rows of the absolute deviations
$$
 \left| W^{-1}\sum_j w_j(f(q_j)-\mathbb E f)\right|
 \quad\text{is at most}\quad C(\sqrt{D/n_*}+\sqrt{D/r_*}) . \tag{2}
$$
In the large range use $(n_*,r_*)=(N_1,\lceil D^{8}\rceil)$ or $(N,\lceil D^2 J_*^{1.35}\rceil)$, and $f=\phi_x,q^2,q^4{\bf1}_{q^2\le4D}/D$ or $q^2{\bf1}_{q^2>.2D}$. In the intermediate range use $(N,\lceil D^2/h^{12}\rceil)$ for $q^2$ only, with $h=J_*$. For a fixed column subset of size $z$ and row subset, sum the centred variables with arbitrary signs constant on each row. The log moment generating function is bounded by $C z r_*\lambda^2$ for small $|\lambda|$ since all functions are bounded by $4q^2$. Union over signs, subsets, sizes and the above mesh gives an absolute sum bound $C(\sqrt{zr_*D(z+r_*)}+D(z+r_*))$. Integrate the column sets $\{w_j>v\}$ for $0<v<2$, using Cauchy-Schwarz on $\int\sqrt{z(v)}\,dv\le\sqrt{2W}$ where $z(v)$ is the set size. Divide by $Wr_*$ and absorb $D/W+D/r_*$ in the square root bounds. This proves (2). In particular the rows can be chosen after integrating such errors against any common positive time measure. The bound is then multiplied by the measure's total mass.

The distinction between two kinds of ordering error will be important. We use the prefix subset estimate for a narrow band of ranks. Only the arbitrary extra columns outside the band need the full $4D$ bound on each square.

## Coordinate estimates

Here and subsequently the exact background log coordinate rates are
$$
 (\log|z_j|)'=l+1-X_j+R_j,\quad
 R_j=(1-a_j)G(u_j)-V_j/u_j+
 \sum_i(1-a_i)(2H(u_i)-u_iH'(u_i))-2V+u\cdot\nabla V, \tag{3}
$$
where $V_j=\partial_j V$. For complement coordinates replace $1-X_j$ by $-c$ and omit the first term of $R_j$. This is PROOF_POLY.md (4). Use multiplicative equations also at zeros by continuity or reflection. Denote the $z_j^2$-weighted mean of $R_j$ by $f_j$ and the corresponding mean for any one complement coordinate by $f_o$. If all background direction squares are $\le Q$, the sign pairing proof of PROOF_POLY.md (5) gives on arbitrary tests
$$
 |V_j/u_j|\le C Q b_j+C S e^{-c_1/Q} \tag{4}
$$
with $c$ replacing $b_j$ off the span. In fact there is also a bound with $Qb_j$ replaced by $\max_i\int w_i^2w_j^2\,d\mu_{\rm bg}$.

Conditional on absolute coordinates pair sign $i$, with $s=\sum_{h\ne i}u_hw_h$ signed and $t=|u_iw_i|$. The quotient is $|w_i|(H'(s+t)-H'(s-t))/(2|u_i|)$. If $|s|+t\le1/2$ it is bounded by $Cw_i^2(s^2+t^2)$, since $H''=(1-x^2)^{-1/2}-1$. Everywhere reflection of $u_i$ moves the direction by angle $2\arcsin|u_i|$, bounding the arcsine difference by that amount and the quotient by a constant. For small $Q$, $t\le\sqrt Q$ and $\mathbb E e^{\lambda s}\le e^{\lambda^2Q/2}$ by the product bound $\cosh x\le e^{x^2/2}$, so exceptions cost $CS e^{-c_1/Q}$. Integrating the second moment $\sum_{h\ne i}u_h^2w_h^2$ gives the mixed-fourth-moment bound, then $Q b_i$, or $Qc$. Convexity at zero gives $0\le V\le u\cdot\nabla V$. At a zero test coordinate, the paired derivative vanishes and the bounds are understood in the multiplicative equation.

In the intermediate range the background is rotation invariant off the span. There we need only a teacher square bound $Q\ge1/k$. For a fixed complement basis the mass with any complement square above $d^{-1/2}$ is at most $CSd e^{-\kappa \sqrt d}$ by the normalized Gaussian representation in $p\ge d/2$ dimensions. Discard this part for the sign estimate and add its mass times a constant by the uniform paired bound. The complement derivative is parallel to $u_o$. These estimates apply even for $Q$ tending to zero more slowly than a power of $k$.

## Starting the comparison in the large range

In the large range put $s_j=q_j^2/2$. Use continuum labels $q$ of Gaussian probability measure, initially $z=\sqrt{S_0/d}\,q$ (sample rows have an additional $1/\sqrt m$). First restrict to the coordinate and teacher norm bounds of Lemma 1, item 1 (only the single coordinate bound $4D$ on squares and the teacher norm tolerance $k^{-1/4}$ in relative square) and $s_j\le\eta D$ on all teachers, without renormalizing. This is the background. The sample outside it is called the tail. The removed probability and initial mass divided by $S_0$ are $\le e^{-.8\eta D}$ since the probability cost is at most $2e^{-\kappa\sqrt k}+Cd e^{-2D}+Ck e^{-\eta D}$. For mass, weight by $|q|^2/d$. Cauchy-Schwarz suffices on the norm exclusion and integrating the one dimensional Gaussian tail on each coordinate exclusion costs at most an extra $C(1+D)$. These bounds suffice for large $P$. The number of tail rows is at most $m e^{-.7\eta D}$ by Markov. Use only this deterministic background until time $t_b=k^{1/4}$. It has permutation symmetry in each block and independent sign symmetry. No rotation symmetry is needed.

**Lemma 2 (large range start).** On the event of Lemma 1, except for additional probability $o(1)$, the background at $t_b$ has $b_j=b=1+O(k^{-1/4})$, $n+c=O(k^{-1/4})$, $-.01<l\le CD/k$, and $b,c$ when present are at least $d^{-C}$. The deterministic test and background coordinates obey (5) below. Every actual row follows the corresponding deterministic test to relative error at most $e^{-.4\eta D}$ through $t_b$, and the background Frobenius error obeys the same bound.

**Proof.** With $a=0$, $b_j=b$, the exact equations are
$$
 b'=2b(l+1-b+f_j),\qquad c'=2c(l-c+f_o).
$$
On $[0,t_b]$ each squared coordinate of the continuum row is
$$
 z_j^2=b q_j^2(1+O(k^{-1/2})),\qquad z_h^2=c q_h^2(1+O(k^{-1/2}))\quad(h>k), \tag{5}
$$
also for test rows with the item 1 bounds evolved in this field. To see it stop at factor two in these comparisons, which start with exponentially small errors because the initial moments are $S_0/d$ times $1+O(e^{-\kappa\eta D})$ by the coordinate cut estimate. Then $c/b\le2$ by its log equation once $|f_j|+|f_o|\ll1$ or, during large $S$, by the integrated error bound below (start also with this ratio stop). Hence $Q\le CD/k$ by the teacher norm, $\max(b,c)\le2S/k$, and (3),(4) bound errors by $C(D/k)(1+S/k)$. By the autonomous mass inequalities the integral of $S$ is $O(k t_b+\log d)$, using $S'\le-2S^2$ above $4k$. Integrated errors are $o(k^{-1/2})$. When the complement is present the log ratio drift without errors is $2(b-c-1)$, negative above ratio one. This closes both tests by subtraction of the moment log equations. Below $k/4$ the log growth is at least $2k$, for duration at most $O(\log d/k)=o(1)$. Above $4k$ the reciprocal grows at speed at least two. Thus $S$ is between these bounds after one unit.

If $p=0$ simply use $b=S/k$ and omit ratio calculations. Write $w=S/k=b+n$. The exact equations give
$$
 (\log S)'=4(k-S)+2[kb(1-b)-pc^2]/S+O((D/k)(1+S/k)).
$$
The terms after $4(k-S)$ are $O(1+S/k)$. After one unit the upper derivative of $|S-k|$ is at most $-k|S-k|+Ck$, giving $|S-k|\le C$ after two. While $b\le1/2$ thereafter, $c/b$ decreases at a fixed exponential rate, so $b=w/(1+(p/k)c/b)$ reaches $1/2$ in $O(1+\log d)$ time and stays above $.49$ since the ratio decreases on a downcrossing interval and $w=1+O(1/k)$. Now
$$
 (\log(c/b))'=-2(n+c)+O(D/k).
$$
When $p>0$, since $n+c=(1+p/k)b(c/b)$ this gives $n+c\le C/(1+v)+CD/k$ at elapsed time $v$ from there, by integrating the reciprocal of $(1+p/k)c/b$ above a sufficiently large multiple of $D/k$. Moreover $\int_0^{t_b}|S-k|\le C\log d$. Indeed up to the last phase integrate $(|\log(S/k)|)'\le-4|S-k|+O(1+S/k)$ with integrated forcing $O(\log d)$, and in the last phase the forcing is $\le C(|S-k|/k+n+c+D/k)$ by (3). These phases also give $\int (|1-b|+c)=O(\log d)$, so the log equations give $b\ge d^{-C}$ and $c\ge d^{-C}$ when present. At $t_b$ we have $n+c=O(k^{-1/4})$, $b=1+O(k^{-1/4})$ and $-.01<l\le C D/k$. For the last assertion the exact scalar equation on the last unit of $[0,t_b]$, where $S=O(k)$, is
$$
 l'=-4[Sl+k b(1-b)-pc^2+O(SD/k)].
$$
Use $1-b=n+l/(2k)$ and $b>c$ on the last unit and integrate with damping $\ge k$.

The actual sample follows this comparison to individual relative precision $e^{-.4\eta D}$ up to $t_b$. The background sampling discrepancy is $\le e^{-D/4}$ uniformly by the bounded differences estimate above, using a time mesh $e^{-D}$, polynomial mass and speed bounds from (5), and zero contributions for excluded labels. The real initial tail mass is $\le d^C e^{-.7\eta D}$. On background segments of small relative error (stop at $d^{-10}$), the upper Hessian bound for $-|z|^2\mathcal H(\widehat z)$ and absolute potential bound are
$$
 C[|l|+|1-b|+c+(D/k)(1+S/k)] .
$$
Indeed use the exact quadratic in $z$, (4), and discard the nonpositive projected ambient Hessian of $-V$ as in PROOF_POLY.md (8) to (9). This bound has integral $O(\log d)$ by the preceding estimates. The potential bound holds on test rows as well and the **same upper Hessian bound** holds near them by (5). Compare all sampled labels with their deterministic paths. For the background use PROOF_POLY.md (7), with $\sqrt{k}$ replaced by $O(\sqrt{S_0+k})$ and omitted mass the actual tail. Stop all relative errors at $d^{-10}$ and the background Frobenius error at $d^{-10}$. The omitted mass is then $\le d^C e^{-.7\eta D}$ by (5). Integration first of the squared Frobenius inequality, then of the individual inequalities (for tail tests just subtract row equations with the same field error), gives $d^C e^{-.7\eta D}$, excluding both stops. These arguments use PROOF.md (16) for the row remainder, also used below.

For the total mass bound used here, the sample mean of each coordinate square is at most two except with probability $d e^{-\kappa m}$ by the Gaussian exponential moment. Apply (5) with the relative stops. The nonlinear coefficient in the squared distance estimate then integrates to $O(t_b(\sqrt{S_0+k}\,d^{-10}+d^{-20}))=o(1)$. For an omitted test the relative inequality follows by holding the reference field fixed on the segment and adding the field discrepancy times one plus the relative error, just as in the derivation of PROOF_POLY.md (7).

## Starting the comparison in the intermediate range

Use $q_T$ for the teacher block, $v^0=q_T/|q_T|$, $s_i=k(v_i^0)^2/2$ and $q_0=D/k$. In this range the scores $s_i$ are normalized, but the order $I_j$ and $\xi_j$ always use the original normals. Use $p_T=|u_T|$, $v=u_T/p_T$, and $U_0^{\rm rad}=|q|^2/d$. Transport the uniform continuum of total mass $S_0$ up to $t_b=\log(\sqrt d/(C_B\sqrt k))$ with the fixed constant of PROOF_POLY.md, "The uniform start". Independence of Gaussian direction and length gives the sample multiplier $U_0^{\rm rad}/m$ on continuum masses. At $t_b$ retain ordinary labels, those with initial projection length in $[1/2,2]\sqrt{k/d}$, subject also to
$$
 \max_i s_i<s_0,\qquad
 \sum_{i\in I}(v_i^0)^2\ge c_{\rm sub}/h^3\quad
 \text{whenever } |I|\ge\gamma k/h
$$
for a sufficiently small fixed $c_{\rm sub}>0$. Take closures on null boundaries. These retained labels form the background. The sample outside it is the tail. Run the restricted continuum for a further time
$$
 t_* = 3k/(2D)-C_* k h/D^2 ,
$$

**Lemma 3 (intermediate start).** With probability $1-o(1)$ all sampled labels are ordinary and satisfy the subset condition. At the end of the further interval the background has $b_i=b=1+O(q_0)$, $|l|+n=O(q_0)$, $n\ge k^{-C}$. Its sampled rows have relative and Frobenius errors at most $e^{-.6s_0}$, and all actual masses are $k^{\pm C}/m$. Write $w=u(t_*)$ in the clock started at $t_b$. Then $|w_o|^2=O(q_0)$ and
$$
 |w_i|\ge(1-o(1))|v_i^0|,\quad
 |w_i|\le C|v_i^0|\ (s_i\le.95D),\quad
 |w_i|\le(1+o(1))|v_i^0|\ (s_i<s_0)
$$
allowing additive $e^{-.5s_0}$, with no additive error on deterministic background labels. For $s_0-1\le s_i\le.97D$ we have
$$
 3/w_i^2=3k/(2s_i)-t_*+o(k/s_i). \tag{6}
$$
For $s_j>.95D$,
$$
 3/w_j^2\ge 3k/(2s_j)-t_*-C(h+k/D^2). \tag{7}
$$
For every fixed $C_{13}$ all pairs with $s_j\ge D-C_{13}h$ satisfy
$$
 \frac{D^2}k\frac3{w_j^2}=\xi(q_j)-\frac{D^2}k t_*+\frac98+o(h^{-10}).
                                                                         \tag{8}
$$
Their other teacher coordinates satisfy $\sqrt{k}|w_i|=|q_i|(1+o(h^{-10}))+O(e^{-.4s_0})$. The same conclusions of precision hold for column winners. The sample also satisfies the simultaneous bin and comparison row counts proved below.

**Proof.** The estimates through (10) of PROOF_POLY.md in "The uniform start", including the second moment bound at the end of that section, give relative errors at most $m^{-1/5}$, total continuum mass $k+O(1)$, and $\mathbb E r^2\le Ck^2$ at $t_b$. For ordinary labels with $\max s_i\le2D$ they give $p_T$ bounded away from zero and one, $v_i=(1+O(q_0))v_i^0$ and $r\asymp k$. To check the range of this application, the integrated curvature bound following PROOF.md (19) used there needs $d\ge2k$. The projection estimates use $d$ larger than fixed powers of $k$, $\log d=o(k)$ and the displayed bounds on $S_0$. The integrated log ratio error there is $O(q_0+kq_0^{10})$ plus terms with a free negative power of $d$ times polynomials in $k,\log d$. This is $O(q_0)$ since $D\le\sqrt k$. Thus the minimum defining $D$ there is $\log m$ and no estimate on the later learning interval of that theorem is needed.

### Counts and exclusions

A fixed relative chi-square deviation has probability $\le 2e^{-\kappa n}$ in dimension $n$ by the moment generating function $(1-2t)^{-n/2}$. Applied to $|q_T|^2$ and $|q|^2$ this gives the projection cut and $U_0^{\rm rad}\in[1/2,2]$ simultaneously by a union bound, since $k\gg D$. For $j=\lceil\gamma k/h\rceil$, the chance of $j/2$ or more teacher normals below $\kappa j/k$ in modulus is $\le (C \kappa )^{\lfloor j/2\rfloor}$ by the subset union bound. Otherwise each $j$-set carries $\gtrsim(j/k)^3$ of the normalized square when the full squared norm is at most $2k$. This gives the stated $c_{\rm sub}/h^3$ with failure $Ce^{-\kappa k/h}$, negligible over $m$ labels.

Integrating the remaining Gaussian squares, or normalizing independent gamma variables of shape $1/2$, gives for $1\le j\le k-2$ designated scores (only $j\le\lceil2D/s_0\rceil$ is used, which is at most $k-2$ for all sufficiently large $d$, uniformly in the intermediate range) the density
$$
 \frac{\Gamma(k/2)(2/k)^{j/2}}{\Gamma((k-j)/2)\pi^{j/2}}
 \prod y_i^{-1/2}(1-2\sum y_i/k)^{(k-j-2)/2}
$$
on the positive simplex $\sum y_i<k/2$. Gamma recursion and log convexity bound the prefactor by $C^j$. The last factor is bounded by $\exp(-\sum y_i+(j+2)/2)$ by $\log(1-x)\le-x$. For $j=1$, $1\le y\le2D+2$, expansion gives matching bounds $\kappa y^{-1/2}e^{-y},C y^{-1/2}e^{-y}$ since $D^2/k=o(1)$. A union gives $\max s_i\le D+C h$ with failure $O(e^{-(C-1)h})$. For the continuum, the omitted ordinary mass from the score cut through $2D$ is at most $Ck^2 e^{-s_0}$, the rest at most $Ck(ke^{-2D}+e^{-\kappa k/h})^{1/2}$ by the second moment. Their sum is below $e^{-.9s_0}$.

For $j\le\lceil2D/s_0\rceil$ the log number of choices of coordinates and integer bins through $2D$ is $O(h^{31})=o(\sqrt A)$. Integrating the density over bins above $s_0-1$ gives expected counts $\le\exp(D-\sum n_i+Cj)$. Markov with factor $\exp(\sqrt A)$ and union give at most $\exp(D-\sum n_i+O(j)+\sqrt A)$ rows for every such specification, where $n_i=\lfloor s_i\rfloor$. At $j=\lceil2D/s_0\rceil$ this bound is below one for any qualifying subset. For smaller $j$ add at most $j$ to pass from floors to scores. Hence $|{\mathcal J}|\le2D/s_0$, $\sum_{\mathcal J} s_i\le D+o(s_0)$ for ${\mathcal J}=\{i:s_i\ge s_0\}$, and by summing the one coordinate bounds the tail count $\le m e^{-.9s_0}$. For the fourth moment, the chance that $j$ Gaussian squares exceed $C(\log(ek/j)+D/j)$ is at most $\binom kj(2e^{-C(\log(ek/j)+D/j)/4})^j$. Sum over $j$ and rows with large $C$, divide by the squared norm $\ge k/2$ and square the order-statistic bounds. Their sum is $O((k+D^2)/k^2)=O(1/k)$ for $\sum(v_i^0)^4$.

Given one score, the remaining direction renormalized is uniform. The one-coordinate tail and a union make the remaining maximum $\le C h$ with probability at least $1/2$. The unit interval starting at $1.01n$ therefore has expected qualifying count $\gtrsim e^{D-1.01n}/\sqrt D$ for $s_0-1\le n\le.95D$. The minimum grows exponentially since $1-.95(1.01)=.0405$. Chebyshev at half the expectation, summed over $O(kD)$ choices, gives at least $\exp(D-1.01n-O(h))$ such rows in each column for every indicated integer $n$.

### Transport of the restricted background

Restart at $t_b$ with the deterministic exclusions just proved, retaining permutation symmetry. Set $x_i=v_i^2$, $y=1-p_T^2$. For the sign estimate take $Q=4s_0/k$, so $k e^{-c_1/Q}=o(k^{-500})$. While $\max x_i\le4s_0/k$, the log ratios of teacher coordinates have speeds $O(s_0/k+1/k)$ by the paired bound and $b_i=b\le2$. The total mass bound follows from the autonomous mass bounds. Over $100k/D$ the integrated speeds are $O(h^{-30}+1/D)$, so normalization strictly improves the stop from the initial $(2+o(1))s_0/k$. In particular $|v_i|\asymp |v_i^0|$. With $a=0$, $b=S/k-n$,
$$
 (\log S)'=4(k-S)+2(1-b)\mathbb E_{\mu_{\rm bg}/S}p_T^2+O(q_0).
$$
The boundaries $S=k\pm C$ point inwards. The log odds $\log(p_T/\sqrt y)$ have derivative $1-b+c+O(q_0)=n+O(q_0)$, so odds across support stay comparable and bounded below since $q_0t\le100$. Thus $y\asymp n$ and $y'\le-\kappa y^2+Cq_0 y$. Above $2Cq_0/\kappa $ integrate $1/y$, giving $y\lesssim(1+t)^{-1}+q_0$. Convolution of the $S-k$ equation with damping $\ge \kappa k$ gives the same bound on $|l|+|1-b|$. Odds also grow by at most $\exp(O(h))$, proving $n\ge k^{-C}$.

Density log rates integrate in absolute value to $O(h)$. More sharply their pairwise differences are $O(q_0+(n+1/k)\max y)$ with bounded integral, giving densities $\asymp k$ from total mass and the initial comparability of densities. Here the variation of the quadratic term is bounded by $C(|1-b|+c)\max y$, and $\int (q_0+(n+1/k)\max y)=O(1)$ by the preceding decay. The teacher fourth moment is then $\le C k\cdot 3/(k(k+2))$ for each coordinate. Cauchy-Schwarz bounds the mixed teacher fourth moments by $C/k$, and a complement pair costs at most $c=O(k/d)$ when paired with a teacher. The retained-variance version of the sign estimate gives $|V_i/u_i|\le C/k$ on arbitrary tests for teacher indices.

For this fixed transport the independent output summands before division by $m$ have norms and speeds $\le k^C$ after truncating $U_0^{\rm rad}$ at 2, using zero on exclusions. The bias is $\le k^C e^{-\kappa d}$ by Cauchy-Schwarz. Expected centred norm is $\le k^C/\sqrt m$ by variance. Changing one label changes the empirical norm by $\le k^C/m$, hence the bounded differences tail at $e^{-D/5}/4$ is at most $\exp(-e^{.6D}/k^C)$ after adjusting constants. A time mesh $e^{-D}$ and the speed bound suffice. Stop at omitted real mass $e^{-.8s_0}$, background distance $k^{-10}$ or relative error $k^{-2}$. PROOF_POLY.md (7) and (9) apply on the segments since their teacher squares are $O(q_0)$ and the linear coefficient integrates to $O(h)$. The extra coefficient $\sqrt k\, k^{-10}+k^{-20}$ integrates to $o(1)$ over $O(k/D)$. Thus squared distance is at most
$$
 k^C\{k m^{-2/5}+(k/D)(e^{-2D/5}+e^{-1.6s_0})\}.
$$
The individual relative inequality with forcing $C(e^{-D/5}+e^{-.8s_0}+\sqrt k\,J_{\rm start})$ with background distance $J_{\rm start}$ gives both errors $\le e^{-.6s_0}$ and in fact field error $\le e^{-.7s_0}$ using the stronger bound before weakening. These bounds are conditional only on the current stops.

For any actual row the angle $\varphi=\arcsin p_T$ satisfies
$\varphi'\ge(n-Cq_0)\sin\varphi\cos\varphi-e^{-.7s_0}$
below the comparison angle. Indeed the teacher mean of $G$ is nonnegative, the remaining log-odds errors are $O(q_0)$, and the spherical angle has unit gradient away from the endpoints. The unperturbed lower solution has odds comparable to the support odds. Perturbation costs $k^Ce^{-.7s_0}$ since $\int(n+Cq_0)=O(h)$. This proves $p_T\ge \kappa $ and $1-p_T^2\lesssim(1+t)^{-1}+q_0$ up to $t_*$.

The normalized teacher log rates are $G(p_T v_i)-V_i/u_i$ minus their $x$-weighted mean, with additive error in $v_i'$ bounded by $Ce^{-.7s_0}$. Thus the maximum square $x=\max_i x_i$, at least $1/k$, satisfies $x'\le f(x)=x^2/3+C x^3+C x/k$ while small. From $x(0)\le2(D+C h)(1+O(q_0))/k$ the scalar solution needs time at least
$$
 3k/(2D)-O(kh/D^2+h+k/D^2)
$$
to reach a fixed small square, by integrating $0\le 3/x^2-1/f(x)\le C(1/x+1/(kx^3))$. Choose $C_*$ larger than the fixed losses. The remaining travel time at $t_*$ is at most $3/x_{\rm sc}(t_*)$ and at least a constant times $kh/D^2$ for the scalar solution $x_{\rm sc}$, giving maximum $O(D^2/(kh))$. Integration using $dt\le3\,dx/x^2$ along that solution gives $\int x=O(h)$ and $\int x^2=O(D^2/(kh))$. The tail log mass change is $O(h)$ since $\sum H(u_i)\le\beta x$ and the other terms are bounded in integral by the diffuse estimates. The initial tail count therefore gives total mass $\le k^C e^{-.9s_0}$, closing the stop. Each actual mass at $t_*$ is $k^{\pm C}/m$.

For an individual modulus, add $e^{-.55s_0}$ to absorb the additive force. Its upper log rate is at most $(1+o(1))x_i/6+C/k$ with the enlarged square. Removing the linear term changes the cubic coefficient by $1+O(1/D)$. The inverse-square denominator relative to the initial value stays at least $1-(1+o(1))s_i/D-e^{-.5s_0}$, giving a bounded factor through $.95D$ (also $.97D$) and $1+o(1)$ below $s_0$. There is at most one larger coordinate by the score sum. Hence $\sum x_i^2\le C/k+C x_{\rm sc}^2$ with integral $o(1)$. The lower log rate is $\ge-C/k-C\sum x_i^2$ apart from the additive force. For deterministic retained labels, $\int\max x_i=O(s_0/D)=o(1)$ already bounds both sides of the integrated log rates with no additive term. At $t_*$ the projection loss is $O(q_0)$, giving the bounds for $w$ with the stated additive slack. For $s_i\ge s_0-1$, differentiating $3/x_i$ gives
$$
 -p_T^2+O(x_i)+O((1/k+\sum x_j^2)/x_i)+O(e^{-.5s_0}).
$$
The error from $-1$ integrates to $O(h+(k/s_i)(1/D+D^2/(kh)))=o(k/s_i)$. Initial normalization and final projection each cost $O(q_0 k/s_i)$. This proves (6). For $.95D<s_i$ integrate the individual upper scalar speed $f$ above from the initial square, absorbing the force since $x_i\gtrsim D/k$. The reciprocal-speed error is $\le C(h+k/D^2)$ even if the ending square is very small, by integrating from the initial square to the fixed threshold. Since division by $p_T^2$ increases the reciprocal this proves (7).

### Precision on possible first arrivals

The Gaussian score $q_i^2/2$ has tail comparable to $e^{-y}/\sqrt y$ for $y\ge1$ by integrating its density. All $m$ teacher norms squared are $k(1+O(\sqrt{D/k}))$ by the chi-square moment generating function and a sufficiently large constant. All column maxima lie between $D-4\log D$ and $D+C h$ with failure at most $k e^{-\kappa D^{7/2}}+Ck e^{-C h}$. Thus all candidates $s_j\ge D-C_{13}h$ lie in a Gaussian threshold set $q_j^2/2\ge D-C_{14}h$, since $D\sqrt{D/k}\le h$. Winners are included by choosing the fixed constants large enough. This set has expected size at most $e^{C h}$ and size at most $e^{(C+1)h}$ except with probability $e^{-h}$.

For each **fixed** pair the other coordinates are independent of its threshold test. Their maximum square exceeds $C'h$ with probability $\le 2k e^{-C'h/2}$, their sum differs from $k$ by more than $C\sqrt k h$ with probability $\le 2e^{-\kappa h^2}$. Truncate their fourth powers at $(C'h)^2$. The mean truncation error per term is $o(h^{-20})$ by the Gaussian tail. Hoeffding at error $k/h^{20}$ gives exponent $\gtrsim k/h^{44}$. Multiply each failure by the expected candidate count, choosing $C'$ large. This proves the claims simultaneously, without conditioning on a winner. In particular
$$
 |3D^2/(2s_j)-3D^2/q_j^2|=O(Dh/\sqrt k+D^2/k)=o(h^{-20}).
$$

For other coordinates the preceding upper comparison and the log rates give integrated absolute multiplicative error $O(h/D+D^2/(kh))$, since their initial squares are $O(h/k)$. This proves the stated $\sqrt k|w_i|$ estimate and $\sum_{i\ne j}x_i^2=(3+o(h^{-15}))/k$ uniformly during the diffuse interval after normalization, allowing the exponentially small additive error.

Expand the paired $H'$ to cubic order. Its derivative remainder is $O(x^4)$ for $|x|\le1/2$. Averaging the paired cubic gives
$$
 V_i/u_i=\tfrac12\sum_{a\ne i}u_a^2\int w_i^2w_a^2\,d\mu_{\rm bg}
       +\tfrac16 u_i^2\int w_i^4\,d\mu_{\rm bg}+O(D^2/k^2).
$$
In the small argument region the paired derivative remainder is bounded by $Cw_i^2(|s|^4+|u_iw_i|^4)$ by the mean value theorem, with $s$ the signed sum excluding $i$. The sign fourth moment of the remaining sum is at most $3Q^2$, $Q=CD/k$, and the exceptional sign and complement costs above are negligible. At this stage teacher off-diagonal coefficients are identical by permutation symmetry, as are the mixed complement coefficients. Subtracting the teacher weighted mean leaves
$O((x_j+\sum x_i^2)/k+D^2/k^2)$.
For $\mathcal P_j=3/x_j\le C k/D$, differentiate to obtain
$$
 \mathcal P_j'=-2\mathcal P_j\{G(p_T v_j)-\sum_i x_iG(p_T v_i)\}
          +2\mathcal P_j(V_j/u_j-\sum_i x_i V_i/u_i)+O(e^{-.5s_0}).
$$
The first direct term gives $-p_T^2+O(x_j)$, the leader's mean term costs $O(x_j)$, and the remaining mean gives $p_T^2 \mathcal P_j(1+o(h^{-14}))/k$. Thus in $\mathcal P_j'=-1+\mathcal P_j/k+\epsilon_j$ the scaled integral of the absolute errors is at most
$$
 C(D^2/k)\{h+(k/D)[(h+1)/k+D/k]\}+o(h^{-14})=o(h^{-10}).
$$
Here $\int(1-p_T^2)=O(h)$ and the $D/k$ inside the brackets comes from integrating $D^2/k^2$ over $O(k/D)$. Solving gives $e^{t_*/k}\mathcal P_j(0)-k(e^{t_*/k}-1)$ plus the integrated error. After scaling, the first correction is
$$
 (D^2/k^2)(\mathcal P_j(0)t_*-t_*^2/2)=9/8+O(h/D)
$$
and the rest is $O(1/D)$. The $O(q_0)$ initial relative error and terminal change from $x_j$ to $w_j^2$ each cost $O(D^2/k)$ after scaling. This proves (8) with the claimed precision.

## The comparison during learning

Reset time to zero at the end of Lemma 2 or 3. Use $Q_i^0=q_i^2$ in the large range and $Q_i^0=k(v_i^0)^2$ in the intermediate range. Make one further restriction on the continuum background, requiring for every prefix $I_j$, $j\ge N/2$, that the sum of $Q_i^0$ be between $.9j$ and $1.1j$, and on each subset of that prefix of size at most $\varepsilon j$ that the sum be at most $.1j$. For any fixed order the probability cost is at most $e^{-c_2N}$. Indeed apply the chi-square bound with a smaller fixed tolerance, also on the full teacher norm for the normalized version. For subsets of size $z$ use $\binom jz 2^{z/2} e^{-.08j/4}$ and sum for $\varepsilon\log(e/\varepsilon)$ small. Lemma 1 implies that every sampled label passes in the realized order. The cut preserves signs and complement symmetries and changes moments by at most $M^C e^{-c_2N}$. Keep the existing paths up to this time.

A cap on axis $j$ means $u_j^2\ge.9$. Assign each actual tail row once, at its first chord distance at most $e^{-A}$ from a signed teacher. Use its actual evolving mass on that exact line in the reference. The sum there is $a_j$. Transport the restricted background in this joint field. Write $\tau_j$ for the first cap by any tail row on axis $j$ and $\sigma_j$ for the first $a_j\ge.1$, taking missing times to be infinite. Set
$$
 U(t)=\{j:\sigma_j>t\},\quad h_t=|U(t)|,\quad
 t_L=\inf\{t:h_t\le N\},\qquad L_v=\sum_i b_i Q_i^0 .
$$
We call $U(t)$ the waiting set. In particular $h_t$ is a count, distinct from the logarithm $h$. Define intervals, a lower scale $W$ and an error envelope $F$ as follows.

**Large range.** Until $t_L$ use $W=B$, $B_*(t)=\inf_{0\le s\le t}B(s)$ and
$$
 F=K(1+\eta D)/B_*+K_2(D/k)e^{-.001t}.
$$
Impose the limits
$$
 t=3k/D,\qquad D^2\int_0^t B^{-1}ds=1.5D+C_0\log D. \tag{9}
$$
From $t_L$ to $t_f=t_L+T_+$ take $W=N/(1+T_+)$ and $F=K'D/W$ with a strict increase at the switch.

**Intermediate range.** Let $T=\max_j\tau_j$. Use the following three intervals.

1. Until $T$ or $t_L$, whichever comes first, take $W=B$ and impose
$$
 D^2\int_0^t ds/B(s)\le C_{15} h .
$$
2. If $t_L<T$, allow from $t_L$ up to $T$ a further $D/h^6$ units with $W=N/(1+D/h^6)$.
3. From $T$ take $W=D^2/h^6$ for $(D+s_0)/(4\beta)$ units, ending at $t_f$.

Use $F=K(q_0+s_0/\inf_{0\le v\le t}W(v))$ throughout these intervals. Given $S\le2k$ their total duration is at most $C_{17}W_0$ for a fixed $C_{17}$ depending on $C_{15}$.

**Stopping conditions.** All estimates are on prefixes ending at the first contact with a test or a time limit. Statements about future hits apply only if the indicated time is available. The first interval means the interval with $W=B$. There impose on every sampled and retained label
$$
 L_v\ge c_3 B . \tag{10}
$$
Take the compact support closure for infima. Write $M_u$ for the mass of unassigned tail rows, $I_{\rm inj}$ for the sum of masses at assignment, and $J_0$ for the Frobenius distance on sampled background and assigned rows. The comparison rows are the transported sample and the signed axes with the actual radii, respectively. Field errors compare actual and reference potentials and spherical gradients uniformly. Between assignments the equations are
$$
 \begin{split}
 a_j'&=2a_j(l+g(1-a_j)-b_j+\epsilon^a_j),\\
 b_j'&=2b_j(l+1-X_j+f_j),\quad c'=2c(l-c+f_o).
 \end{split} \tag{11}
$$
Here $\epsilon^a_j=-2V(e_j)+O(M^C e^{-A/2})$ under the distance and field tests. Indeed average the half log mass rates of assigned rows with mass weights and use the bounded kernel derivatives and the pole rate $-2\mathcal H(e_j)=l+g(1-a_j)-b_j-2V(e_j)$. On empty lines use the pole correction. At assignment the background moments are continuous and $a_j$ increases by the incoming mass. The sampled background stays outside the caps by its square bound and relative error test. At reset all sample teacher squares are $o(1)$ by (5) or the scalar estimate in Lemma 3.

The following list includes auxiliary stops, with the arguments that exclude them. A lift cutoff changes the estimate used on a row and does not stop the flow.

| Quantity tested | Bound or endpoint | Closing argument |
|---|---|---|
| Large range start | Coordinate ratios in (5) between $1/2$ and $2$, $c/b\le2$, relative and Frobenius errors $d^{-10}$ | Lemma 2 |
| Intermediate uniform start | Distance stopped at $1/(1+\sqrt{2S_0+4k})$ | Lemma 3 and PROOF_POLY.md, "The uniform start" |
| Intermediate restricted start | Background square $4s_0/k$ in the normalized projection, omitted mass $e^{-.8s_0}$, distance $k^{-10}$, relative errors $k^{-2}$, actual maximum below a fixed small square | Lemma 3 |
| $S$, first interval $B$, integral of $F$ | $2k$, lower bound $.75h_t$, $\iota$ | Lemma 4 |
| Background $R_i,f_i,f_o$ and line $\epsilon^a_j$ in absolute value | $F$ | Lemma 5 |
| Deterministic interpolation distance and individual relative errors | $M^{-110}$ each | Lemma 6 |
| $J_0$, background relative errors, field errors, assigned chord distances | $e^{-3A},e^{-A},e^{-2A},e^{-A/2}$ | Lemma 6 |
| Normalized small coordinates after cutoff | Fixed multiple of $M^{1-L_{\rm cut}}+e^{-A}$ | Lemma 7 |
| Early count of axes reaching $d^{-20}$ and matched coordinate log errors | $kD^{-50}$ and $1$ | Lemmas 8 and 9 |
| $M_u,I_{\rm inj}$ | $e^{-10A}$ each | Lemmas 8 and 16 |
| First interval (10) and time limits | (9) or the intermediate clock limit $C_{15}h$ | Lemmas 10 and 15 |
| Completion after crossing | $T_+$ or $D/h^6$ to finish caps in interval 2 | Lemmas 11, 13 and 15 |
| Autonomous continuation errors and transfer | $F_+$, then $e^{-A}$ for distance and omitted mass | Lemma 17 |

At a proposed assignment first estimate mass on the preceding history including the continuous actual masses at the endpoint. Next allow the whole jump, using its mass bound for the distance and moment estimates. Apply waiting set estimates to both limits. This order also applies to simultaneous events. At a switch the new interval starts only after the previous conclusions have been obtained. For initialization the sample mass outside the background is bounded by the tail count times the maximum sample mass at reset. The initial field error is then bounded by this mass, the initial distance and the sampling bound of Lemma 6 at time zero, where no forcing history is needed. The two starts and the prefix cut give (10) strictly, and the coordinate error estimates below apply at time zero. We give strict improvements to exclude first contact.

### Moment estimates

**Lemma 4 (moments).** Under the stopping conditions in either range the preliminary mass, first interval $B$ and integral tests improve strictly. The moment bounds (12) to (15) below hold, with $b_j\ge M^{-C}$ and, when present, $c\ge d^{-C}$ in the large range or $n\ge k^{-C}$ in the intermediate range. The lower bound on $a_j$ after learning is $.1$.

**Proof.** First,
$$
 -.051\le l\le C F,\quad .899\le X_j\le1+\delta\min(a_j,1-a_j)+C F,
 \quad a_j\le1+CF . \tag{12}
$$

Subtract each nondecreasing cumulative injection $I^{\rm inj}_i$ from $a_i$ and recompute $X,S,l$. This removes jumps, with changes $O(e^{-10A})$ in variables, $O(M^Ce^{-10A})$ in drift including the log background equations. The adjusted $a_i$ can be slightly negative, at worst $-e^{-10A}$. Write $E=2F$ and use adjusted variables in this paragraph. Errors in the rates cost at most $E$ with negligible additive terms, since $F\gtrsim1/k$ on this interval. Use lower faces $l\ge-.05$ and $X_i\ge.9$. Suppressing the coordinate index, at the proposed upper faces
$$
 l\le10E,\qquad Y=X-\delta a\le1+16E,\qquad Z=b+ga\le g+16E
$$
we have $a\le1+16E/g,\ X\le1+\delta\min(a,1-a)+16E\le1.08$. Until contact $n,c=O(k^{-1/4})$ in the large range and $O(q_0)$ in the intermediate range from their log upper rates. $F=o(1)$ by the preliminary stop, and its downward speed is $\le.001 F$ since the running inverse minimum is nondecreasing. At $X=.9,\ l\ge-.05$, the two rates before the factor two are at least $.05-o(1)$ since $a\le .9$. At $Z=g+16E$, $g(1-a)-b=-16E$ and $1-X\le-16E+\delta16E/g$. Both beat $11E$ and the barrier speed. At $Y=1+16E$,
$$
 Y'/2\le Y(l+1-X+E)+(1-\delta)\delta a(1-a)+o(E)\le-5EY+o(E)
$$
using $1-X=-16E-\delta a$. These inequalities tolerate the tiny negative part of adjusted $a$.

For $l$ the bracket in $-l'/4$ is
$$
 Sl+kn+l/2-\sum(X_i-1)^2+\delta A_*-knc+\mathrm{err},\quad
 A_*=\sum a_i(1-a_i),\quad |\mathrm{err}|\le SE+o(kE).
$$
This follows by summing (11) and using $\sum(1-X_i)=kn+l/2$. At $-.05$ it is negative by $\delta/4<.036$ and $n=o(1)$. Put $P_+=\sum(X_i-1)_+$. From positive and negative deviations bounded by .08 and .1, the square sum is $\le .18P_++ .1(kn+l/2)$. On $[0,1]$, $\min(a,1-a)\le2a(1-a)$, and above one the excess is $(a-1)(2a-1)$. Thus $P_+\le2\delta A_*+22kE$, $A_*\ge-15kE$, including the negligible negative part. At $l=10E$ the bracket is at least
$$
 9SE+.9(kn+l/2)-knc+.64\delta A_*-3.96kE-o(kE)>3kE .
$$
This dominates the moving barrier. Initial $X=1-n-l/(2k)$ up to the extra cut error and the start bounds give strict faces for large $K_2$ or, in the intermediate range, large $K$, including when $l<0$ since $X=b\le S/k+o(1/k)\le1+O(1/k)$ at reset. Restoring injections yields (12) and $b\ge .799$ on waiting axes. Thus $S<2k$ and $B\ge .79h_t$. Upward envelope jumps relax the faces. For the unadjusted variables the upper faces hold with the additional error $O(e^{-10A})$ and the two lower faces with the same loss, which accounts for the slack in (12).

Positive $a_j$ below .1 has log growth bounded below by a constant by (12) and $\delta(1-2a_j)-.051>0$. Hence no return, $\int^{\sigma_j} a_j\le C$ and $a_j(s)\le C\exp(-c_4(t-s))$ for $s<t\le\sigma_j$. Limits and integrals are truncated to available times throughout. Put
$$
 R(t)=\exp(2\theta\int_0^t l),\qquad B_g=(\prod b_j)^{1/k},\qquad \nu=1+1/(2k).
$$
By subtraction in (11),
$$
 (\log B_g)'=2(\nu l+n)+O(F),\qquad
 b_j(t)\asymp\frac{R(t)}{R(s)/b_j(s)+\int_s^t R}\quad(t\ge s\ge\sigma_j). \tag{13}
$$
For the latter integrate the reciprocal of $b_j/a_j^{1/g}$ whose log derivative before reciprocation is $2\theta(l-b_j)+O(F)$, with total absolute log jumps after the hit $O(e^{-10A})$. More explicitly, let $Y_j=b_j/a_j^{1/g}$ and $R_j^*=R\exp(\int O(F)+\text{log jumps of }Y_j)$ from the hit, using the actual error in the log equation. Then $R_j^*/Y_j$ is continuous and has derivative $2\theta R_j^* a_j^{1/g}$ between jumps. Use $.1\le a_j\le2$. Since $R(t)\le 2R(s)$ forward, $b_j(t)\le C/(1+t-\sigma_j)$ after learning and $b_j(t)\le C b_j(s)$ for all $s\le t$ using $b_j\asymp1$ before learning. The constants in this comparability are independent of $K,K_2,\eta$ under the integral test.

In the large range $B(t)\le CB_*(t)$ gives from (9)
$$
 \int F\le CK(1+\eta D)(1.5D+C_0\log D)/D^2+1000K_2D/k
          +O(K'D T_+(1+T_+)/N).
$$
The last term is $O(K'J_*^{-.20})$. Choose $\eta$ sufficiently small after fixing $K$. In the intermediate range the first interval contributes $O_K(h/D+s_0h/D^2)$ by the clock limit and forward comparability. On the other intervals the running minimum is at least a constant times $D^2/h^6$, giving $O_K(D^2/k+s_0h^6/D)=o(1)$. Thus the integral stop is excluded.

For a nonempty complement subtracting the geometric mean equation divided by $\nu$ from $(\log c)'$ gives $-2(c+n/\nu)+O(F)$. Thus $n+c\le C/(1+t)$ and $\int(n+c)=O(\log k)$. Indeed put $\gamma_o=(1+p/(k\nu))/(1+p/k)$ and $H_o=(B_g/B_g(0))^{1/\nu}$ times the exponential of the integrated error in this subtraction. Solving the reciprocal equation gives $n+c=H_o/((n(0)+c(0))^{-1}+2\gamma_o\int_0^t H_o)$. Use $H_o(t)\le C H_o(s)$ for $s\le t$ and $H_o\le C$. For an empty complement take $n+c=0$ directly. Now $b_j\ge c_5 R(t)/(1+t)$ by (13), also before the hit. Taking geometric means and using $B_g=R^{\nu/\theta}e^{O(\log k)}$ gives $R\ge k^{-C}$. As $\int l_+\le C\iota$, the definition of $R$ gives $\int |l|\le C\log k$. Consequently
$$
 \int (|l|+\max_j(1-X_j)_+)\le C\log k,\qquad
 \int_{\sigma_j}^t |1-a_j|\le C\log k . \tag{14}
$$
Indeed the deficit satisfies an upper inequality with damping at least one and forcing $C(|l|+F)$ by adding (11) and using $a_j(1-a_j)\ge-CF$, with favourable jumps. Integrate the common exponential convolution to bound the maximum. For the last estimate integrate the axis log equation with bounded endpoints and jumps, $\int_{\sigma_j}^t b_j=O(\log k)$ by (13), and $(a_j-1)_+\le CF$. Integrating the complement log equation gives the asserted lower bound on $c$ or $n$, and (13) gives that on $b_j$. No inverse of a line mass before learning is used. Also for $t\le\sigma_j$
$$
 |1-b_j(t)|\le C[\omega_0 e^{-t}+\int_0^t e^{-(t-s)}(|l|+F)(s)\,ds+a_j(t)] \tag{15}
$$
by $(b_j-1)'=-2b_j(b_j-1)+2b_j(l-a_j+f_j)$ with $2b_j>1$ and the backward exponential estimate on $a_j$. Its integral is $O(\log k)$.

Here $\omega_0=k^{-1/4}$ in the large range and $\omega_0=q_0$ in the intermediate range.

Also $n+c=O(\omega_0)$ throughout by its log upper bound. In the intermediate range $\int n=O(q_0 W_0)=o(1)$. When $p=0$ the complement estimates are vacuous.

### Background support

**Lemma 5 (support and errors).** Under the tests in the first interval, and on subsequent intervals given $B(t_L)\asymp N$, $L_v(t_L)\gtrsim N$ if a crossing started the next interval, one has $L_v\gtrsim W$ and strict improvement of the moment and coordinate error tests. In the intermediate range, when interval 2 occurs assume also (40) up to $t_L$. Throughout the intermediate learning intervals at least $\gamma k/h$ indices have $b_i\gtrsim1/W_0$. Background densities stay between $M^{-C}$ and $M^C$.

**Proof in the large range.** After the crossing, $R(t_L)/R(t)=O(1)$ over the allowed interval. Indeed $B(t_L)\le C N$ implies $b_j(t_L)\le D^{-4}$ except on $O(N D^4)$ axes. On those small coordinates learning has already occurred, and (13) gives $b_j(t_L)/b_j(t)\le C R(t_L)/R(t)$ since $T_+D^{-4}=o(1)$. On the others there is at most an extra factor $C(1+T_+)$ using (13) from the hit if necessary. Since $(1+T_+)^{O(N D^4/k)}=1+o(1)$, the geometric mean ratio is at most $C R(t_L)/R(t)$ but is comparable to $(R(t_L)/R(t))^{\nu/\theta}$ by (13), since $n\le Ck^{-1/4}$. It follows that every $b_j(t)$ is at least $c_6 b_j(t_L)/(1+T_+)$.

Thus $\sum b_j q_j^2\ge c_7 W$ throughout, using (10) in the first interval and the crossing hypothesis thereafter. Integration of (3),(11),(5) shows
$$
 z_j^2\asymp b_j q_j^2,\qquad z_h^2\asymp c q_h^2\quad(h>k) \tag{16}
$$
on the background. Hence $Q\le C(\eta D+1)/W$ for all squares since $c\le Ck^{-1/4}$. The density $r$ is between $c_7 W/C$ and $d^C$ by (16). Each mixed fourth moment in (4) is the original label integral of $z_i^2 z_j^2/r$, hence at most $C/W$ by the Gaussian fourth moments. Thus
$$
 |V_j/u_j|+|V|+|u\cdot\nabla V|+|f_j|+|f_o|\le C/W . \tag{17}
$$
For the averages in (3) the single-coordinate term follows from (16) after dividing by $b_j$. Indeed the averaging density is at most $Cq_j^2$ even off the span, where the normalizing moment is $c$. For the common teacher term bound $\sum u_i^4$ by $C\sum b_i^2 q_i^4/W^2$ before crossing and use Gaussian sixth moments with the weighting coordinate. After crossing use instead $\sum u_i^4\le C\sum b_i^2 q_i^4/(\sum b_i q_i^2)^2$ and $B\le C N$. To obtain $C/W$ also then, split at $\sum b_i q_i^2=B/2$. Above it the bound is $C/B$. Below it Cauchy-Schwarz and the weighted Gaussian lower tail $e^{-c_8 B}$ suffice using $\sum u_i^4\le1$ and $B\gtrsim W$ (from the moment comparison at crossing). The tail follows by applying $e^{\lambda B/2}\prod_i(1+2\lambda b_i)^{-1/2}\le e^{-c_8B}$ with small fixed $\lambda>0$ and $b_i\le2$. This integrates over the original Gaussian law for each weight vector. It requires no independence between sample weights and a sampled row.

All sign errors $CS e^{-c_1/Q}$ are negligible since $W/D\gg D$. Thus the individual errors are at most $C(\eta D+1)/W$, strictly closing the tests with $K$ large in terms of $c_3$, then $K'$ large. Constants can use the fixed integral test. The same estimates initialize these tests directly from (5). In particular
$$
 \int_{\rm before\ crossing} W^{-1}\le C/D,\qquad
 \int_{\rm after} D/W=o(1). \tag{18}
$$

**Proof in the intermediate range.** For a fixed endpoint $t$ set $r_s=R(s)/R(t)$, $u_s=\int_s^t r_v\,dv$. The reciprocal formula gives

$b_i(s)/b_i(t)\le C(r_s+b_i(s)u_s)\le C'(r_s+u_s)$
and by absorption $\le C' r_s$ if $u_s b_i(t)$ is at most a sufficiently small fixed $c_{16}$. If the hit intervenes, start there and use $r_{\sigma_i}\le2r_s$, $u_{\sigma_i}\le u_s$ and $b_i(s)\asymp b_i(\sigma_i)$. If no hit yet, $r_s\ge1/2$ suffices. On a backwards interval $r_s\le M_b$ we have $u_s\le C_{17}M_b W_0$. Suppose fewer than $\gamma k/h$ indices have $b_i(t)\ge c_{16}/(2C_{17}M_b W_0)$. Take geometric means, applying the improved bound on the others, to get
$$
 r_s^{\nu/\theta}\le C r_s(1+2C_{17}M_b W_0)^{\gamma/h}\le C' r_s .
$$
The last constant is independent of fixed $M_b$ eventually since $W_0\le k$. Here we used (13) and $\int n=o(1)$ to evaluate the geometric mean. Choose $M_b$ above the implied bound and extend to zero. A small index then has $b_i(0)\lesssim M_b b_i(t)=O(1/W_0)$, impossible. Thus $B\gtrsim k/(W_0 h)$, and the subset cut gives $L_v\gtrsim k/(W_0 h^3)\gtrsim D^2/h^5$. This suffices on interval 3.

For interval 2, (40) implies $t_L\ge D/h^5$, since otherwise $k\le2N+O(D^3/h^4)=O(k/h^2)$. At $t_L-D/h^5$ at most $O(k/h^2)$ axes were waiting. All others have $b_i(t_L)\le C h^5/D$ by (13). For $s=t_L\le t\le s+D/h^6$, forward comparability gives $\int_s^t R\le2(t-s)R(s)$. Formula (13) thus gives $b_i(s)/b_i(t)\le C R(s)/R(t)$ on these older axes since $(t-s)b_i(s)=O(1/h)$. The rest cost at most an extra factor $C(1+t-s)$, starting at an intervening hit if necessary. The geometric mean is comparable to $(R(s)/R(t))^{\nu/\theta}$, yet at most
$$
 C(R(s)/R(t))(1+D/h^6)^{O(1/h^2)}.
$$
Consequently $R(s)/R(t)=O(1)$ and $L_v(t)\gtrsim N/(1+D/h^6)$.

To verify the error tests, background coordinate comparison gives $z_i^2(t)=z_i^2(0)(b_i(t)/b_i(0))e^{O(\int F)}$, and likewise with $n$ on the complement, directly by (3),(11). At zero the absolute teacher coordinates of the direction are comparable to $|v_i^0|$ by the diffuse start, with no additive error for continuum labels. Relative to the starting density, the squared teacher norm is at least a constant times $L_v/k$, and each teacher numerator is at most $Cs_0/k$. Thus the teacher squares on the transported support are $\le C s_0/W$, and mass densities are $k^{\pm C}$. This strictly closes the errors by (4) and (3), since the individual teacher terms cost $C s_0/W$, the complement derivative quotient costs $C Q c$ plus the sign error, and $W/s_0\gg h$.

### Sampling and real row errors

**Lemma 6 (uniform comparison).** Except with probability $o(1)$ the background sampling error in output norm is at most $e^{-D/5}$ on every stopped history with the bounds of Lemmas 4 and 5, including continuations satisfying the deterministic bounds of Lemma 17. On the learning intervals, under the two mass budgets, the tests on $J_0$, field and individual distances improve strictly. In fact $J_0\le M^C e^{-6A}$.

**Proof.** On background segments at relative distance at most $M^{-10}$ the upper Hessian of the negative row potential is bounded by
$$
 G_0=C(|l|+\max(1-X_j)_++F),\qquad \int G_0\le C\log M .
$$
Indeed the quadratic part is exact, the complement quadratic has favourable sign, the higher teacher terms in the radial and tangential blocks cost $O(Q)$ by $H''(x)=O(x^2)$ at small $x$, $\sum u_i^4\le C Q$ and $\| (H'(u_i))_{i\le k}\|\le C Q$ on these segments (enlarge the support bound by a fixed factor), and (4) and Lemma 5 control the remaining blocks after dropping the negative projected ambient Hessian of $V$. Background masses are between $M^{-C}$ and $M^C$ by Lemma 5. For the continuation we use the global bound PROOF_POLY.md (8) including the complement term $c$.

Consider for each order a deterministic family of forced backgrounds with those bounds. Allow all forcing paths of line masses with polynomially bounded total variation, duration at most $2k^{100}$, and all endpoints. Require the density and curvature bounds just described with fixed constants, including the global bound on the continuation. These conditions involve only deterministic paths. Equation (11), the jump budget and the duration bound give polynomial variation for our paths. The density and kernel bounds give polynomial speeds of the transported labels. All these polynomials are in $M$. Use zero contributions on exclusions. In the intermediate range multiply by the independent $U_0^{\rm rad}$ truncated at two, causing bias at most $k^Ce^{-\kappa d}$ and no sample truncations on the event of Lemma 3. The bounded differences argument at a fixed path and endpoint at tolerance $e^{-D/5}/4$ gives a negative log failure probability of at least $e^{.6D}/M^C$.

For two such histories on the same order let $J_F$ be the $L^2$ distance of continuum rows on the common retained labels and $v=\int\sum|\Delta a_j|$ on the common time interval. We have
$$
 (J_F^2)'/2\le G_0 J_F^2+C(\sqrt k J_F^3+J_F^4)
                  +C\sqrt k J_F\sum|\Delta a_j|.
$$
Here $G_0$ includes the global upper Hessian bound on the continuation. Indeed apply the square calculation of PROOF_POLY.md (7) to the background alone. The remainder in PROOF.md (16) integrates by Hölder to $C(k^{1/4}J_F^{3/2}+J_F^2)$ and the external line output difference has norm at most $C\sum|\Delta a_j|$. Pair the latter separately with the linearized output of norm at most $C\sqrt k J_F$.

Stop at $J_F=M^{-110}$ or individual relative error $M^{-110}$ throughout this interpolation. After division by $J_F$ the extra linear coefficient is at most $C(\sqrt k\,M^{-110}+M^{-220})$, with integral $o(1)$ even over $2k^{100}$. Regularizing the norm at zero and integrating gives $J_F\le M^C v$. Individual absolute error has upper derivative at most $G_0$ times itself plus $M^C(J_F+\sum|\Delta a_j|)$ by the field derivative bound. The lower density bound converts it to relative error $\le M^C v$. For $v\le M^C e^{-.3D}$ both tests strictly improve.

Mesh the endpoint, times and forcing values at $\Delta=e^{-.3D}$ and choose one deterministic representative from each occupied cell. On common full cells the integrated distance to step values is at most $\Delta$ times total variation plus rounding error $O(k\,t\Delta)$. The last partial interval costs $M^C\Delta$ by bounded forcing and background speeds. Consequently the interpolation error of both empirical and mean outputs is $\le M^C\Delta=o(e^{-D/5})$. The log number of choices is at most $\log(k!)+M^C e^{.3D}$ including all orders, endpoints and grid values. This is $o(e^{.6D}/M^C)$ for sufficiently large fixed $P$. The union proves simultaneous sampling discrepancy $\le e^{-D/5}$. Restricting the deterministic family by the displayed pathwise bounds is legitimate since those bounds were proved up to each stopped endpoint, independently of this concentration conclusion.

For the actual sample use the comparison row $\sqrt r\,e$ on each assigned axis, with $e$ the chosen signed teacher and $r$ the real row mass. The missing mass $M_u$ contributes at most $CM_u$ to output, and the derivative estimate gives field error $\le C(\sqrt k J_0+M_u+e^{-D/5})$. For an assigned row differentiate $r|u-e|^2/2$. Per $r|u-e|^2$ the reference radial term is $l+1-X_j+\delta(1-a_j)+O(F+M e^{-A/2})$. The angular term is at most
$$
 X_j-1+\max_i(1-X_i)_+-b_*(1-a_j)+O(F+M e^{-A/2}).
$$
Indeed the quadratic tangent linearization subtracts the transverse quadratic coefficient from the pole coefficient, $H'(1)=b_*$, the ambient $-V$ Hessian is favourable and the remaining scalar is $O(F)$. PROOF.md (4) and the regularity argument following it bound the error of linearizing by $O(k|u-e|)$ after division. Their sum is bounded by $C(G_0+M e^{-A/2})$ since $b_*>\delta$, and the angular term alone has this bound by $X_j-1\le\delta(1-a_j)+CF$.

Let $P_{u^\perp}$ denote orthogonal projection onto the tangent space. The angular perturbation pairs the negative output error with $rD\psi_u[P_{u^\perp}(u-e)]$. Its difference from $r(\psi_u-\psi_e)$ has norm $O(r|u-e|^{3/2})$ by the wedge remainder PROOF.md (16) applied to a unit row, with the radial derivative removed and the $O(|u-e|^2)$ normal component. Summing costs $\le Ck^{1/4}J_0^{3/2}$ by Hölder. Let $D_1$ be the sum of these angular derivatives with weights $r$ and the background derivative applied to the row differences. The negative pairing is at most
$$
 -\|D_1\|^2+C\|D_1\|(k^{1/4}J_0^{3/2}+J_0^2+M_u+e^{-D/5})
$$
by the background remainder and the angular estimate together. Complete this square. The radial perturbation is bounded by the field error times $CJ_0^2$, absorbed by the same terms. Hence
$$
 (J_0^2)'\le C(G_0+M e^{-A/2})J_0^2+
 C(e^{-2D/5}+M_u^2+\sqrt k J_0^3+J_0^4).
$$
Assignments add at most $e^{-2A}$ times injected mass to squared distance. At the provisional $J_0=e^{-3A}$ and background relative $e^{-A}$ stops, nonlinear coefficients have negligible integral. Initial error $\le e^{-12A}$ by Lemma 2 or 3 and total jump addition $\le e^{-12A}$ yield $J_0\le M^C e^{-6A}$, field error $\le e^{-5A}$. For individual angles integrate the angular bound with that forcing from initial distance $e^{-A}$, obtaining $\le M^C e^{-A}<e^{-A/2}$. For individual background errors multiply rows by $\sqrt m$ before using the absolute comparison, with radii bounded above and below by powers of $M$ thanks to Lemma 5 and, in the intermediate range, $U_0^{\rm rad}\in[1/2,2]$. Division back gives relative error $\le M^C(e^{-12A}+e^{-5A})$. This proves all distance improvements assuming only the two mass budgets on the stopped interval.

### Angular coordinates

**Lemma 7 (lift).** On a stopped learning interval with the support bounds of Lemma 5, the following lift of every real tail direction satisfies (19), with $Z^2\gtrsim W$ until cutoff. After cutoff every teacher coordinate whose lift modulus was at most $M$ at cutoff has direction square at most $M^{-20}$.

**Proof.** Write $d_i=b_i$ on teachers and $d_i=c$ off the span in the large range. In the intermediate range use $d_i=c_i=b_i(t)/b_i(0)$ on teachers and $d_i=c_o=n(t)/n(0)$ on the complement, treating the latter as one vector block. All factors lie between $M^{-C}$ and $M^C$ by Lemma 4. Set
$$
 u_i=\sqrt{d_i}y_i/Z,\qquad Z^2=\sum_{\rm all} d_i|y_i|^2 .
$$
In the large range take $Z(0)$ equal to the deterministic unscaled test norm of (5), giving $y_i(0)=q_i(1+O(k^{-1/2}))+O(e^{-3A})$. In the intermediate range take $y(0)=\sqrt k\,w$. The reference angular velocity before tangent projection has diagonal rates $1-X_i+(1-a_i)G(u_i)-V_i/u_i$ with the first two terms replaced by $-c$ off the span. Choose $Z'/Z$ equal to $l$ plus the scalar removed in the projection. Subtract $d_i'/(2d_i)$ using (11). Thus
$$
 y_j'=[(1-a_j)G(u_j)-V_j/u_j-f_j]y_j+\zeta_j,\qquad
 |\zeta|\le M^C e^{-2A}|y|, \tag{19}
$$
with the first term omitted in the complement. The quotient there in the vector convention is the scalar multiplying $u_o$ in the derivative of $V$. The tangent field perturbation is multiplied by $Z/\sqrt{d_i}$, giving the asserted norm bound.

Until $|y|=M^{L_{\rm cut}}$, additive errors are at most $e^{-1.8A}$. Upper comparisons may add $e^{-A}$ to absolute coordinates and absorb the forcing as a negligible linear rate. By (12), (4) and Lemma 5 the diagonal rates are bounded below by $-CF$. Integration gives $|y_i|\ge \kappa |y_i(0)|-e^{-A}$, with factor $1-o(1)$ in the intermediate range. The weighted norm triangle inequality, Lemmas 2 and 3 and $L_v\gtrsim W$ give the lower bound on $Z^2$.

After cutoff normalize by $|y|$. The common subtraction can increase the log rate by at most $CF+M^C e^{-2A}$. For a normalized coordinate $\widehat y_i=y_i/|y|$ the modulus satisfies
$$
 (|\widehat y_i|)'\le (CF+M^Ce^{-2A})|\widehat y_i|+M^{C_1}|\widehat y_i|^3+M^C e^{-2A}
$$
since $u_i^2\le M^{C_1}|\widehat y_i|^2$ with a fixed $C_1$ from the moment bounds. A complement block needs only the linear and forcing terms. Start at most at $M^{1-L_{\rm cut}}$ and stop at a large fixed multiple of $M^{1-L_{\rm cut}}+e^{-A}$. The linear integral is bounded and the nonlinear coefficient integrates to at most $C M^{C_1+2}(M^{1-L_{\rm cut}}+e^{-A})^2=o(1)$ over the learning intervals. Taking $L_{\rm cut}>C_1+200$ excludes the stop and gives the claimed direction bound. When only one coordinate can exceed $M$ at cutoff it must already be in its cap, by summing the remaining squares.

## Learning in the large range

**Lemma 8 (large range tail).** Under the stopped bounds and the hypotheses of Lemma 5, with probability $1-o(1)$ only a coordinate with $s_j>.95D$ can reach a cap. Such a coordinate is unique on its row. A cap before learning implies learning within $C_4D$ if that duration is available. Both mass budgets improve strictly.

**Proof.** By (17) and (18) the lift lower bound before crossing improves to $|y_i|\ge(1-O(1/D))|q_i|-e^{-A}$. Indeed
$$
 \int (a_j-1)_+\le C\int(l_++|\epsilon^a_j|)+O(e^{-9A}).
$$
This follows by integrating the positive part inequality $(a_j-1)'\le-2g(a_j-1)+C(l_++|\epsilon^a_j|)$ on $a_j>1$ and adding the jumps. For the sharper factor we need $\int l_+=O(1/D)$ before crossing. Apply the barrier proof of Lemma 4 with envelope $K_3/B_*+K_2(D/k)e^{-.001t}$ before crossing, since only **averaged** errors and axis errors occur there, bounded by (17). This smaller envelope has the same downward speed bound, dominates the initial errors and is at least a constant times $1/k$. Its integral is $O(1/D)$. Thus the lower factor holds even on learned axes.

Put
$$
 E_0=3k/(2D)-C_E k\log D/D^2
$$
with a sufficiently large fixed $C_E$. Through $E_0+k/D^2$ the number learned is at most $kD^{-50}$. We give the bootstrap, including the estimates for tail rows. Stop at $kD^{-50}$ axes having reached $d^{-20}$. Each such event requires an earlier cap $u_j^2\ge .9$. Before this count, (15) and (12) give $b_i=1+O(k^{-1/4}+D^{-50}+D/k)$ on the remaining axes. Indeed the spread there is $O(d^{-20}+1/k)$ by subtracting the log equations with damping, using (17), and their mean follows from $S=k-l/2$. Here $W\asymp k$. Thus $Z^2\ge k(1-C/D)$ by the preceding lower comparison, the sample norm and the maximum square bound, since the removed initial squares total at most $4DkD^{-50}$. For $Y=|y_j|+e^{-A}$, use $G(x)=x^2/6+O(x^4)$ and $b_j\le1+O(F)$ (by (12)'s $X-\delta a$ barrier). Until $Y^2=D^4$,
$$
 Y'\le (C/k)Y+(1+C/D)Y^3/(6k).
$$
Consequently reaching that level requires $t\ge 3k/q_j^2-O(k/D^2)$ for $q_j^2\gtrsim D$ by integrating $(3/Y^2)'\ge-(2C/k)(3/Y^2)-(1+C/D)/k$ with factor $e^{2Ct/k}$. Smaller initial values can be compared from above at a fixed small multiple of $D$ in square. There can be no earlier cap with smaller $Y$, and hence any axis reaching $d^{-20}$ must have $M_j\ge D+\kappa C_E\log D$. The expected number is $O(kD^{-\kappa C_E})$, so for $\kappa C_E>51$ Markov strictly closes the count with probability $1-o(1)$. The same scalar comparison gives
$$
 |y_i|\le C(|q_i|+e^{-A})\quad(q_i^2\le1.9D)
                                                                         \tag{20}
$$
through $E_0$ up to the lift cutoff. For these initial squares the relative reciprocal remaining is at least $1-1.9/2-o(1)$, by the integrating factor. The possible large coordinate is unique. The complement coordinates have the same bound. At cutoff all these small coordinates are negligible by Lemma 7. Thus any cap requires the indicated level crossing before cutoff, including on the short extension to $E_0+k/D^2$, where the count test still gives $W\asymp k$. This verifies the count argument also for simultaneous events. Under this count estimate the integral in (9) at the end of the extension is $1.5D-C_E\log D+1+o(1)$, so neither the time limit nor the crossing can precede the extension on an otherwise admissible history.

After $E_0$ up to crossing,
$$
 \int dt/W=O(\log D/D^2). \tag{21}
$$
Indeed $B\le k+O(1)$ and subtraction of $D^2 E_0/(k+O(1))$ from the integral limit in (9) leaves $O(\log D)$. Thus (20) persists with a larger constant by the upper cubic coefficient $C/W$, (17),(18), also after crossing since $D\int_{\rm after}dt/W=o(1)$. All teacher coordinates except possibly the unique one with $s_j>.95D$ have square $\le CD/W$ up to cutoff and negligible square after it. In particular only that coordinate can cause assignment. For a row with such a coordinate $j$, the **other** teacher squares at initialization are $\le .2D$ in $q$ units by item 1.

Up to the earlier of $\sigma_j$ and the first cap of this row at its possible leader $j$ we have
$$
 \int u_j^2\,dt\le C\log d . \tag{22}
$$
For the possible leader use (19), $1-a_j\ge .9$, $G(x)\ge x^2/6$, and the polynomial upper and lower bounds before cutoff. More explicitly $(\log|y_j|)'\ge.9u_j^2/6-C/W-d^Ce^{-2A}$, since $|y_j|\gtrsim\sqrt D$. From cap entry until learning there is exponential angular contraction to $O(d^Ce^{-2A})$. Indeed the advantage in the diagonal log rates over each transverse coordinate is at least
$$
 .9G(\sqrt{.9})-.1(\pi/2-1)-.101-.1\delta-o(1)>.05
$$
by (12),(17), monotonicity of $G$ from its series, and $c\ge0$. For the numerical margin use $G(x)\ge x^2/6+3x^4/40+5x^6/112+35x^8/1152$ at $x=\sqrt{.9}$. In fact the ratio of transverse norm to leader modulus has upper derivative at most $-.05$ times itself plus $Ce^{-2A}$. This keeps the cap invariant until learning and gives bounded integral of the angular distance. Assignment follows in $C A$ time unless learning occurs first. Before the cap or learning the log mass change is $O(\log d)$ in absolute value. For the upper bound use (14),(22) and $\sum u_i^4\le u_j^4+CD/W$ in the potential. For the lower bound one must also account for $X_i>1$. Direct subtraction using (19) gives
$$
 (\log(\sqrt r/Z))'=\sum_i(1-a_i)[2H(u_i)-u_i H'(u_i)]+O(1/W+d^C e^{-2A})
$$
(the $f_i$ terms cancel against the moment derivatives). Use (22),(18) and polynomial bounds on $Z$. Here $r$ includes the sample factor $1/m$. For rows with no such large coordinate only the upper bound is needed. From cap entry until learning the log mass gain over length $v$ is at least $4H(1)v-O(\log d)$ by (14), (15), $\int^{\sigma_j}a_j\le C$, (17) and the integrable angular distance to the axis. The angular gradient is bounded by a constant by the quadratic coefficients, the series bounds and (17). The exact reference pole rate is $2(l+1-X_j+\delta(1-a_j)-2V(e_j))$. Therefore
$$
 \text{cap before learning at }s\quad\Longrightarrow\quad
 \sigma_j\le s+C_4D \tag{23}
$$
if that much time is available, since the starting mass is at least $d^{-C}/m$ by (5), and by then the assigned mass would exceed two for sufficiently large $C_4$. Conversely each hit requires a preceding cap. This argument also applies if another row learns the axis first.

Up to assignment or the endpoint each row has log mass gain at most $C\log d+C A$. Indeed once its unique possible large coordinate has learned, its contribution costs $O(\log d)$ by (14), and time in the cap before assignment and learning costs $O(A)$ by contraction. The diffuse terms cost $O(1)$ by (18). Thus the sum over the tail at the respective times is at most $d^C e^{-.7\eta D+CA}$ by Lemma 2 and the count. Choose $\alpha$ with $(C+12)\alpha<.3\eta$ and then take $P$ large. This sum is less than $e^{-10A}$ and includes both budgets. The argument uses left limits at prospective jumps, so covers simultaneous assignments. These estimates, like the comparison, are conditional only on the stops still in force.

### Accuracy of the common clock

**Lemma 9 (large range timing).** Under the stopped bounds through the first interval and the events of Lemmas 1, 2 and 8, the clock defined below satisfies (26) and the winner inequality following it, for each of the two choices in (2).

**Proof.** We need more precision than a first-order arrival-time approximation. We describe the common correction explicitly. Only rows with $s_j>.95D$ need be timed, and only up to the first cap on the axis by any row. Write
$$
 P_j=3D^2/y_j^2 .
$$
On this interval $P_j=O(D)$ and no lift cutoff has occurred. The early part of the proof needs the following symmetry observation.

**Early symmetry.** Let $\mathcal I$ denote the teacher indices which have not reached $d^{-20}$ through $E_0$ (use the current endpoint if earlier). Up to $E_0$, the $f_i$ on this set agree to $O(D^{-10}/k)$, and for some scalar $v(t)=O(1/k)$,
$$
 V_i(u)/u_i=v(t)+O\left(k^{-1}\left[D^{-10}+u_i^2+\sum_{h\notin \mathcal I}u_h^2\right]\right)
 \quad(i\in \mathcal I). \tag{24}
$$
The final sum includes the complement. We prove it to specify the precision needed from symmetry despite the order-dependent cut.

For any transposition of two such indices match each background label to its transposed label if both pass the extra prefix cut. Unmatched probability is $\le 2e^{-c_2N}$ and the initial paths before the cut agree exactly under the transposition. Denote by $e(t)$ the supremum of absolute log ratios of corresponding absolute **unnormalized** coordinates of matched rows, omitting coincident zeros. Work up to $e=1$ and use the integrated log equations, also on the closure by continuity. Then matched masses and absolute direction coordinates differ relatively by $O(e)$. On this early interval $Q\le CD/k$. The sign pairing proof of (4), expanded one term further, gives for every coordinate
$$
 V_i/u_i=\tfrac12\sum_{h\ne i} u_h^2 \int w_i^2w_h^2\,d\mu_{\rm bg}
       +\tfrac16 u_i^2\int w_i^4\,d\mu_{\rm bg}+O(D^2/k^2). \tag{25}
$$
Indeed the derivative remainder in the pairing is bounded by $Cw_i^2(|s|^4+|u_iw_i|^4)$ for signed remaining sum $s$ in the small-argument region, and $\mathbb E s^4\le3Q^2$. The exceptional sign cost is negligible. Thus the paired quotients on corresponding tests differ by $O(e/k+D^2/k^2)$, since each fourth moment is $O(1/k)$ and unmatched contributions are negligible. The same holds for $V$ by integrating along rays. In extending the paired quotient to a test $r u$ with $0<r<1$, the exceptional bound is still uniform. For $r\ge 1/2$ use $|\arcsin(r x)-\arcsin(r y)|\le |\arcsin x-\arcsin y|$ and the sphere reflection bound, and for $r<1/2$ use the bounded second derivative directly.

The remaining terms of (3) differ by $O((D/k)e+D^2/k^2)$ using the series at small coordinates, including the axis forcing differences $\le d^{-20}$. The normalized averaging weights on matched labels change relatively by $O(e)$ up to a negligible normalization error from the discarded part. Averaging with squared coordinate weights gives the same bound on differences of corresponding $f_i$, using (16), polynomial lower moments and $|R_i|\le CD/k$. For the two interchanged moments, subtract their log equations. The damping from $b_i-b_j$ is at least a constant times the log difference since both are near one. Hence the integral of $|b_i-b_j|$ up to $t$ is bounded by the negligible initial discrepancy plus $C\int_0^t ((D/k)e+D^2/k^2)$. Inserting this in (3) gives the same bound on $e(t)$. Gronwall over $O(k/D)$ gives $e=O(D/k)$, closing the test. This proves the assertion on $f_i$ and shows all off-diagonal fourth moments within $\mathcal I$ agree up to $O(D^2/k^2)$ by at most two transpositions. Taking $v$ to be half one such moment proves (24).

Let $x(0)=0$ and
$$
 x'=D^2/(B\mu(x)).
$$
Thus $x=D^2\int dt/B+O(1)$ through (9) by integrating $\mu(x)$, since $\mu=1+O(1/D)$ up to $2D$, and $x(E_0)=1.5D-C_E\log D+O(1)$ since $B=k(1+O(k^{-1/4}+D^{-50}))$ there. Consider a stopped endpoint before or at crossing, with $h_s\ge n_*$ up to its left limit, using either pair of parameters in (2). Except for at most $r_*$ rows, the following estimates apply simultaneously at all available times. For a row with $s_j>.95D$ time it until the **first cap by anyone on axis $j$**. Then $a_j=0$ up to the timing endpoint. At a first cap by this row,
$$
 |\xi(q_j)-x(t)|\le \Delta,\qquad
 \Delta=
 \begin{cases}
 D^{-1.94}&(n_*=N_1),\\
 J_*^{-1.08}&(n_*=N).
 \end{cases} \tag{26}
$$
At any timed point the column winner satisfies $\xi_j\ge x(t)-\Delta$. In fact, for that winner the scaled reciprocal $3D^2/\widetilde y_j^2$ defined below differs from $\xi_j-x(t)$ by at most $\Delta$. The estimates prior to $E_0$ hold for **all** timed rows.

Here are details. On the early part use $\widetilde y=y\exp(\int(v+f_i))$ with any one $i\in \mathcal I$ and the scalar from (24), freezing the multiplier at $E_0$. Write $\widetilde Z$ for the similarly rescaled norm and
$$
 x_{\rm row}(t)=\int_0^t D^2/\widetilde Z^2\,ds
$$
for the individual row clock. The common multiplier is $1+O(1/D)$ by (17) and (24). One can always take the set in (24) through the earlier of $E_0$ and the timing endpoint, so it includes $j$. The choice of representative scalar affects no estimates. On this early part $x_{\rm row}\le1.6D$ by the sharp lower bound for $Z^2$ used at $E_0$. For $i\ne j$ in $\mathcal I$, (20),(24) imply
$$
 \widetilde y_i^2=\phi_{x_{\rm row}}(q_i)+O(D^{-7}(1+q_i^2)). \tag{27}
$$
Indeed in (19) after rescaling, the cubic log rate is $\widetilde y_i^2 x_{\rm row}'/(6D^2)$ up to a relative $O(D^{-9})$ since $b_i=1+O(D^{-10})$, $a_i\le d^{-20}$ and $u_i^2=O(D/k)$. The remaining linear error has integral $O(D^{-10})$ by (24), since the excluded mass in direction squares is $O(D^{-49}+D k^{-1/4})$ by (20), and the complement estimate $c\sum q_h^2\le4Dkn$. With initial value $q_i$ the explicit cubic solution has square $\phi_{x_{\rm row}}(q_i)$ since $q_i^2\le.2D$ for every other teacher. Its denominator is bounded away from zero. Integration or scalar stability with integrated Lipschitz bound $O(Dt/k)$ proves (27), including small coordinates.

For the leader, differentiate $3D^2/\widetilde y_j^2$ instead. Its derivative is $-x_{\rm row}'$ with integrated error $O(D^{-7})$, since the extra relative $O(u_j^2)$ in $6G(u_j)/u_j^2$ and the diagonal term of (24) cost at most $C(D^2/k+D/k)\int u_j^2$ by (22).

By Lemma 1, item 3 at $j_0=k$, (27), the tiny excluded fraction, and $b_i=1+O(D^{-10})$ on $\mathcal I$, we have
$$
 \left|\widetilde Z^2(1-u_j^2)/B-\mu(x_{\rm row})\right|\le C D^{-6}.
$$
The omission of $j$ costs at most $CD/k$ in the Gaussian sum. Comparing the clock derivatives using $1/\widetilde Z^2=(1-u_j^2)/[\widetilde Z^2(1-u_j^2)]$ and $|\mu'|\le C/D^2$, Gronwall in the measure $D^2dt/B$ gives $|x_{\rm row}-x|\le C D^{-5}$ by (22). The initial scaled reciprocal differs from $\xi(q_j)$ by $O(D k^{-1/2})$ by (5). At a cap the remaining reciprocal is $O(D^2/k)$. This proves the early assertions. In particular at $E_0$ each still timed winner has remaining reciprocal $O(\log D)$ by item 1.

On the later part (21) and (10) imply $x_{\rm row}-x_{\rm row}(E_0)=O(\log D)$ and $x_{\rm row}\le 2D$. For $i\ne j$ in $\mathcal I$, the following weaker substitute follows from (27) and (19),
$$
 |\widetilde y_i^2-\phi_x(q_i)|
 \le C D^{-6}(1+q_i^2)+C(\log D/D^2)(q_i^2+q_i^4). \tag{28}
$$
Indeed each log rate in absolute value is $\le C(1+q_i^2)/B$ by (17),(20) up to negligible additive errors, and $|\partial_x\phi_x|\le Cq_i^4/D^2$. The total $b$ weight of indices outside $\mathcal I$ among teachers is $\le C D^{-40}B$. Through $E_0+k/D^2$ use the early count. Later each of them learned by $E_0+C\log d$ by the positive log growth below .1, so (13) bounds their total weight by $CkD^{-50}D^2/k$ once $t\ge E_0+k/D^2$. The complement costs $\le C D^2/B$ relatively since $n\le C/(1+t)$. Therefore, putting
$$
 E_{\rm row}(t)=\left|\widetilde Z^2(1-u_j^2)/B-\mu(x)\right|,
$$
we have on every timed late interval
$$
 E_{\rm row}\le \left|\sum b_i(\phi_x(q_i)-\mu(x))/B\right|
 + C D^2/B+C D^{-5}
 + C(\log D/D^2)\sum b_i(q_i^2+q_i^4)/B . \tag{29}
$$
All sums here are over teachers. The denominator $\widetilde Z^2(1-u_j^2)$ is bounded below by a constant times $B$ up to the cap by (10). Thus the additional clock discrepancy is at most
$$
 C\int_{E_0}^t E_{\rm row}\,D^2 ds/B+C D^2(\log d)/n_* \tag{30}
$$
by (22), since the leader fraction is at most $.9$. To bound the integral, take the right side of (29) even for rows no longer timed, integrate to the common stopped endpoint, and choose the $r_*$ largest integrals. By (2),(21) their mean is at most
$$
 C\log D\,\big[\sqrt{D/n_*}+\sqrt{D/r_*}+D^2/n_*+
                 (\log D/D^2)(1+D\sqrt{D/n_*}+D\sqrt{D/r_*})\big].
$$
This is $o(\Delta)$ in both cases. In the second case $\sqrt{D/r_*}\le D^{-1/2}J_*^{-.675}\le J_*^{-1.175}$, $D^3/N\le J_*^{-1.5}$ and $\log D\le J_*^{.025}$. In the first case the deterministic $(\log D)^2/D^2$ term is $o(D^{-1.94})$. Thus the same exceptional set works throughout the stopped history.

Finally, on this later interval the derivative of the scaled leader reciprocal is $-x_{\rm row}'$ up to integrated error
$$
 C D^2(\log d)/n_*+ C(\log D/D^2)\sup 3D^2/\widetilde y_j^2 . \tag{31}
$$
In fact the leading derivative is $-b_j x_{\rm row}'6G(u_j)/u_j^2$ since $a_j=0$. Use (15),(22) for $b_j-1$ and the higher cubic terms, and (17),(21) for the linear terms. The supremum is $O(\log D)$ for winners, by its initial value at $E_0$ and Gronwall. It is also $O(\log D)$ on any trajectory reaching the cap on this interval, by integration backwards from a value $\le C D^2/n_*$ and the individual clock increment bound. Both errors are $o(\Delta)$. This proves (26).

### From most clocks to every row

**Lemma 10 (large range waiting set).** With the hypotheses of Lemma 9, $B\asymp h_t$ and $L_v\le CB$ for every sample row through $t_L$. The lower test (10) improves strictly. The crossings of $N_1$ and $N$ occur before (9), with relative jumps $o(1)$, and (36) holds up to the first crossing.

**Proof.** At every stopped endpoint $t$ up to and including crossing use $n_*=N_1$ if the waiting count through the left limit is at least $N_1$, otherwise $n_*=N$. The set $U(t)$ is squeezed between
$$
 \{\xi_j>x(t)+C_5\Delta\}\ \subset\ U(t)\ \subset\
 \{\xi_j\ge x(t)-C_5\Delta\} \tag{32}
$$
up to at most $2r_*$ arbitrary columns in total. Indeed any learned axis had a first cap, and (26) applies to that row outside the exceptions, giving $\xi_j\le\xi(q_j)\le x(t)+\Delta$ by monotonicity of $x$. For an axis still waiting take time $t-C_4 D$ (increase $C_4$ slightly). By (23) it then had no first cap. Apply the winner estimate, using the **same** exceptional set and $x(t)-x(t-C_4D)\le C D^3/n_*=o(\Delta)$. When $t<C_4D$ the upper inclusion is automatic. Each exceptional row can serve at only one axis by item 1. This also handles a cap that has occurred without yet producing substantial mass.

We spell out the counting consequences. Write $\lambda_1=D^{-.94}$, $\lambda_2=J_*^{-.08}$ as upper bounds for $J_*\Delta$ in the two regimes. By (1),(32) the survival count at $x(t)$ is $(1+O(\lambda_i))h_t$ and the ambiguous rank band has length $O(\lambda_i h_t)$. In applying this at a jump use the left squeeze as well, since $x$ is continuous and the left count is at least $n_*$. Indeed the two endpoint survival counts in (32) differ by at most $C\lambda_i$ times the larger plus $CD^{1.1}$, and $r_*+D^{1.1}=o(\lambda_i n_*)$. This proves also that the count cannot jump below $(1-o(1))n_*$ from above it. Consequently $U(t)$ contains all but $o(h_t)$ of a prefix of size $(1-o(1))h_t$, and is contained in a prefix of size $(1+O(\lambda_i))h_t$ plus $2r_*$ columns. This statement remains true at either crossing.

For every sampled row,
$$
 \left|\sum_{j\in U(t)}(f(q_j)-\mathbb E f)\right|
 \le C h_t[\lambda_i\log D+\sqrt{D/h_t}+D r_*/h_t] \tag{33}
$$
for $f=q^2,\phi_x$. Use Lemma 1, item 3 on the prefix and on removed subsets within the larger prefix, and $4D$ per arbitrary extra column up to an absolute factor. The deletion bound follows from $z\log(eh_t/z)\le C\lambda_i h_t\log D$ for $z\le C\lambda_i h_t$. In particular the last term is $O(D^{-3})$ or $O(J_*^{-.15})$. Retained continuum labels have sum of squares at least $.7h_t$ on $U(t)$ by the extra cut. These estimates concern unweighted sets. We next control the contribution of the past.

For $s\le t$ before crossing (including its endpoint),
$$
 h_s\le 2h_t+C D^2 J_*(t-s). \tag{34}
$$
Indeed a fall from $h_s$ to half that count requires an $x$ increment of at least $c_{10}/J_*$ by (1),(32), including either side of the change of regimes. Until then $x'\le C D^2/h_s$ by $B\ge .79h_t$. This proves (34). For $u=D^2$ in the first regime and $u=D J_*^{.02}$ in the second, the number learned in the last $u$ time is
$$
 O((\lambda_i+D^2 J_* u/h_t)h_t).
$$
Use (32) at both ends, $x(t)-x((t-u)_+)\le C D^2 u/h_t$ and (1). In the second regime one may apply the weaker pair of (2) to the whole past, so the error count is the same at the two ends. With weights $q_j^2$ or $\phi_x(q_j)$ this bound becomes
$$
 O\big((\lambda_i+D^2 J_* u/h_t)h_t\log D + D r_*\big) \tag{35}
$$
by the rank band and subset argument of (33). For older learned indices, group ages in $[v,2v]$ dyadically from $u$. By (13), (33),(34) their total $b$ weight, also multiplied by any of these test functions, is bounded after summing by
$$
 C\sum_v (h_t+D^2 J_* v)/v\le C(h_t/u+D^2 J_*^2).
$$
Here each shell is contained in the waiting set just before its earliest possible hit, and there are $O(\log k)$ shells. On $U(t)$ the deviations of $b_j$ from one are bounded by (15). Its common term has integral $O(\log k)$, and the $a_j(t)$ term can be estimated from the past. If $a_j(t)>d^{-10}$, some first cap has already occurred. By (23) it was within the last $C_4D$ if still waiting. Such axes lie in the same band as in (35), up to exceptions, by (26) at the first cap and (32). This also bounds their count without weights.

In particular $D^2J_*^2/N\le J_*^{1/2}/D=o(1)$, $D^2J_*u/N\le J_*^{-.48}$ in the second regime, and $J_*^{-.08}\log D=o(1)$. The learned weight is therefore $o(h_t)$, so $.79h_t\le B\le3h_t$ and (10) holds with a fixed strictly larger constant than $c_3$ for all retained and sampled labels by the lower bound on $b_j$ in $U(t)$. All comparability constants used here can be fixed independently of $c_3$ for sufficiently large $d$ because the shell estimate uses only (12),(13) and $B\ge .79h_t$, and all rank errors are $o(h_t)$ even with constants depending on $c_3$. Thus there is no circular choice of $K,\eta$. In the first regime we obtain the stronger estimate for **every sampled** row
$$
 \left|\sum b_j(\phi_x(q_j)-\mu(x))/B\right|
 \le C D^{-.94}\log D+C H_0(t), \tag{36}
$$
where $H_0(t)=k^{-1/4} e^{-t}+\int_0^t e^{-(t-s)}(|l|+F)(s)\,ds$ is the common term in (15), $\int H_0\le C\log k$. Indeed the old contribution divided by $h_t$ is $O(D^{-2}+D^4/N_1)$ and the recent one is covered by (35). Also $\sum b_j q_j^2\le CB$ for every sample row in either regime by these same estimates.

The integral stop in (9) is now excluded. If reached before crossing, (32) would require survival of order at least $N$ although $x>\xi_{\max}+1$ by item 1 for sufficiently large $C_0$. The ordinary time stop is later by $B\le k+O(1)$. Hence the two crossings occur. These deductions hold on every stopped prefix. At an equality in (10) they give strict improvement by continuity, and the estimates on masses at a jump use only the preceding real trajectories. This closes the first interval estimates.

### The last axes in the large range

**Lemma 11 (completion in the large range).** Under the events and estimates of Lemmas 8 to 10 the comparison runs to $t_f$ and every $\sigma_j\le t_f$.

**Proof.** Let $t_1$ be the first $h_t\le N_1$. Then $|\xi_{\max}-x(t_1)|\le C\log D/J_*$ by (32), Lemma 1, item 2 and the small relative jump. Indeed the survival count there is between $N_1/2$ and $2N_1$, so $x(t_1)$ lies between two of the first $3N_1$ order statistics. For any still uncapped axis at $t_1$, apply (29) to (31) on its winner, now using (36) instead of (2). The fourth power term obeys $\sum b_j q_j^4\le 4D\sum b_j q_j^2\le C D B$. The common term integrates against $D^2dt/B$ to $O(D^2\log k/N_1)$. Thus every such winner has
$$
 3D^2/\widetilde y_j^2(t_1)\le C(D^{-.94}(\log D)^2+(\log D)/J_*)\le J_*^{-.90}.
$$
Through $t_L$ this upper bound increases by at most a factor two by (19),(17),(21) as long as the axis has no cap. At $t_L$ we have $B\asymp N$ and the lower bounds used for the post-crossing estimates above. Lemma 5 therefore applies after crossing. Lemmas 6 to 8 keep the field, distances, small coordinates and mass budgets within their bounds through the extra $T_+$ units with no new ordering requirement.

If still uncapped, the winner has $\widetilde Z^2\le C N$ until first cap. Indeed the remaining terms use (20), forward comparability and $\sum b_j(t_L)q_j^2\le C N$, together with $c\sum_{h>k}q_h^2\le C D^2$, and the designated fraction is at most .9. Since $a_j=0$, $b_j\ge .79$ and $G(u_j)\ge u_j^2/6$, (19) gives for $\mathcal P=3D^2/\widetilde y_j^2$
$$
 \mathcal P'\le -c_{11}D^2/N+C \mathcal P/W+e^{-A}.
$$
The linear coefficient has bounded integral. Thus the remaining time to a cap is at most $C N D^{-2}J_*^{-.90}=O(D J_*^{.60})$. By (23) every axis learns by $t_f=t_L+T_+$. The transverse estimate used the full set waiting at $t_L$, so it remains valid even when only one axis is left.

## Learning in the intermediate range

Use the hypotheses of Lemmas 4 to 7 on the three stopped intervals, with the events of Lemmas 1 and 3. In particular (2) for $q^2$ with $n_*=N$, $r_*=\lceil D^2/h^{12}\rceil$ gives error $O(h^6/\sqrt D+h^4/D)=o(h^{-20})$.

**Lemma 12 (intermediate tail directions).** Through $T$ only the unique possible coordinate with $s_i>.95D$ can reach a cap. Through $t_f$ no coordinate with $s_i<s_0$ can reach square $\rho$. The log mass change up to cap or learning is $O(h)$ for a row with a possible leader through $T$. The same bound holds through $t_f$ for a row with a designated coordinate of score at least $s_0$ and all others below $s_0$. From any cap before learning the log gain over length $v$ up to learning is $4\beta v+O(h)$.

**Proof.** From the limits on time and the definition of $W$,
$$
 D\int_{\text{intervals 1,2}}dt/W
 \le C(h/D + D(D/h^6)(1+D/h^6)/N)=o(1),\qquad
 s_0\int_0^{t_f}dt/W=o(1). \tag{37}
$$
In fact the last interval contributes $O(h^{-24})$ to the second integral. Until cutoff, $Y=|y_i|+e^{-A}$ satisfies
$$
 Y'\le(CF+e^{-.8A})Y+C Y^3/W
$$
by Lemma 7. Removing the linear integrating factor changes the cubic coefficient by a factor $1+o(1)$. The relative loss in the inverse square is bounded by $CY(0)^2\int dt/W$. By Lemma 3 this is $o(1)$ for $s_i\le.95D$ through $T$ and for $s_i<s_0$ through $t_f$. Thus $|y_i|\le(1+o(1))(\sqrt k|w_i|+e^{-A})$ there. Before cutoff the complement norm has only the linear term. In particular $c_o|y_o|^2=O(D)$ since $n(t)/n(0)\le C$ by the log upper rate. The corresponding teacher squares are at most $CD/W$ or $C s_0/W$, respectively, both $o(\rho)$ on the indicated intervals. After cutoff use Lemma 7. Uniqueness through $T$ follows from the score sum of Lemma 3.

For a possible leader $j$ before cap or learning, $|y_j|$ starts at least inverse polynomial and stays so. Its log rate is at least $.9u_j^2/6-CF-o(k^{-100})$. Integration to the polynomial upper cutoff gives $\int u_j^2=O(h)$. For the mass lower bound the positive excesses of $X_i$ cannot simply be dropped. Differentiating $Z$ with the diagonal rates above and using the tangent nature of the lift perturbation gives
$$
 (\log(\sqrt r/Z))'=\sum_i(1-a_i)(2H(u_i)-u_i H'(u_i))
                  -2V+u\cdot\nabla V+O(e^{-2A}).
$$
The last terms cost $O(F+e^{-2A})$. The absolute sum is bounded by $C(u_j^4+\max_{i\ne j}u_i^2)$ over teacher indices. The other squares have integrable maximum by (37). With polynomial $Z$ bounds this proves log mass change $O(h)$ in both directions. This argument also applies in interval 3 to the single-coordinate comparison rows used below.

At square at least .9 and before its hit, $j$'s advantage over each transverse log rate is at least
$$
 .9 G(\sqrt{.9})-.1b_*-.101-.1\delta-O(F)>.05 .
$$
Use the series lower bound in the proof of Lemma 8 with $X_j-1\le.1\delta+CF$, $1-X_i\le.101$ and $-c\le0$. Thus the ratio of transverse norm to leader modulus has derivative at most $-.05$ times itself plus $Ce^{-2A}$. The cap is invariant to learning, distance integrates to $O(1)$ on the available polynomial interval, and assignment occurs within $CA$ unless learning intervenes. The pole log mass rate is
$2(l+1-X_j+\delta(1-a_j)-2V(e_j))$.
Its difference from $4\beta$ has absolute integral $O(h)$ by (14),(15), the pre-hit $a_j$ integral and $\int F$. Replacing pole by the actual direction costs $O(1)$ by contraction and bounded angular gradient from the quadratic, higher teacher and paired bounds. Hence gain over length $v$ from cap to any pre-hit endpoint is $4\beta v+O(h)$, including time before assignment.

### The delay between angular and mass events

**Lemma 13 (delay).** Under the stopped bounds,
$$
 \sigma_j\le\tau_j+L_D+C h \tag{38}
$$
where $L_D=D/(4\beta)$ and the implication is used when the right side is available. If learning is observed on interval 1, then
$$
 \sigma_j\ \text{observed}\quad\Longrightarrow\quad
 \sigma_j\ge\tau_j+L_D-C h . \tag{39}
$$
Every individual cap entry before learning on interval 1 requires $s_j\ge D-C_{18}h$ for a fixed $C_{18}$. We call such pairs candidates, enlarging $C_{18}$ to include all column winners.

**Proof.** A hit needs a preceding cap by continuity and the assignment rule. If still unlearned $L_D+C h$ after the first cap, the row is already assigned since $A=o(D)$. Its mass is at least $k^{-C'} e^{-D}\exp(4\beta(L_D+C h)-C'h)>2$ for large fixed $C$, impossible. This is (38) whenever that endpoint is available. All axes therefore learn by $t_f$ once $T$ is reached since $s_0\gg h$.

In interval 1 consider a row entering its cap before or at learning. Necessarily $s_j>.95D$. Until cap the reciprocal $P_j=3D^2/y_j^2$ has
$$
 |P_j'|\le CD^2/B+CF P_j+o(k^{-100})
$$
from $G(u_j)\le b_*u_j^2$, $Z^2\gtrsim B$ and the lift lower bound. At cap $P_j\lesssim D^2/N$ since $c_j\le C$. Backwards integration gives $P_j(0)=O(h)$ by the clock stop. By (7),
$3D^2/(2s_j)\le 3D/2+O(h)+O(D^2 h/k+1)$,
so $s_j\ge D-C_{18}h$ without removing any exceptions. The Gaussian count above bounds the number of such pairs by $e^{Ch}$. At an observed hit each assigned mass is at most $k^C e^{-D+4\beta(\sigma_j-\tau_j)}$ by the pre-cap bound and the gain estimate. This includes rows entering at the hit itself. Summing and using $.1\le a_j(\sigma_j)$ yields (39). This argument would not justify (39) on interval 3 and it is not used there.

### The shifted clock

**Lemma 14 (intermediate timing).** At a stopped endpoint of interval 1 there are at most $r_*$ exceptional rows such that outside them each first cap on an axis satisfies $|\xi(q_j)-\mathcal X(t)|\le h^{-4}$ and each winner before its axis has a cap satisfies $\xi_j\ge \mathcal X(t)-h^{-4}$. Here $\mathcal X$ is the scalar clock below. Both statements hold throughout the past of this endpoint.

**Proof.** Use $\mathcal X(t)=D^2t_*/k-9/8+D^2\int_0^t ds/B$ extended constantly to negative times. For each candidate on axis $j$, stop timing at the **first** cap on that axis, so $a_j=0$ until then, $c_j\asymp1$, and its own square has not exceeded .9. By (8) and the lift lower rate $P_j=O(h)$ throughout. Other initial lift squares are $O(h)$ and their integrated multiplicative changes cost at most
$C(\int F+h\int dt/B)=O(h/D+h^2/D^2)=o(h^{-10})$
on this interval. With Lemma 3 for the other teacher coordinates, $b_i(0)=1+O(q_0)$ and $c_o|y_o|^2=O(D)$, this gives
$$
 |Z^2(1-u_j^2)/B-1|\le C|\sum b_i(q_i^2-1)/B|+o(h^{-9}).
$$
The deleted term is $O(D/N)$. In multiplying a relative error by the empirical weighted mean one can use $\text{mean}\le1+|\text{mean}-1|$ here before establishing (41). The transverse quantity divided by $B$ is bounded below by a positive constant from $Z^2\gtrsim B$ and $1-u_j^2\ge.1$.

At any stopped endpoint apply the integrated version of (2) to weights $b_i$, $B\ge.799N$ up to the crossing from the left, and measure $D^2dt/B$ of mass $O(h)$. The largest $r_*$ integrated absolute deviations average $o(h^{-19})$. Outside at most $r_*$ rows the transverse error integrates to $o(h^{-6})$, for every shorter history as well by positivity. Differentiating gives
$$
 P_j'=-\frac{D^2 c_j}{Z^2}\frac{6G(u_j)}{u_j^2}+O(FP_j)+o(k^{-100}) .
$$
On squares through .9 the quotient is $1+O(u_j^2)$. In replacing $1/Z^2$ by $1/B$ the relative error is bounded by $C$ times the transverse error plus $C u_j^2$, using the lower bound just proved. By Lemma 12 and its proof the $u_j^2$ contribution integrates to $O(D^2h/N)$. By (15) with $a_j=0$, $\int|c_j-1|\le C(h+q_0W_0)$. Thus the remaining integrated error is bounded by
$$
 C h\int F+C D^2(h+q_0W_0)/N=O(h^2/D+h^9/D)=o(h^{-6}).
$$
At cap $P_j\lesssim D^2/N=o(h^{-6})$. It follows that $P_j=\xi(q_j)-\mathcal X(t)+o(h^{-6})$ on the timed interval, by (8). At the first cap this yields the claimed absolute bound $h^{-4}$ for its row outside the exceptions. Before any cap on the axis it gives $\xi_j\ge \mathcal X(t)-h^{-4}$ for its winner outside the same exceptions. No uniform assertion for later caps on that axis is needed.

**Lemma 15 (intermediate waiting set and last caps).** Under the stopped bounds on interval 1,
$$
 h_s\le 2h_t+C D^2 h(t-s),\qquad s\le t. \tag{40}
$$
and
$$
 B\asymp h_t,\qquad L_v\gtrsim B\ \text{on all required labels},\qquad
 L_v\le C B\ \text{on the sample}. \tag{41}
$$
Test (10) improves strictly. The first clock limit and the interval 2 time limit cannot be reached with a missing cap.

**Proof.** For this range write $x(t)=\mathcal X((t-L_D)_+)$, $\Delta=h^{-4}$. If $\sigma_j\le t$, (39) gives $\tau_j\le t-L_D+C h$. The actual first cap has $\xi(q_j)\ge\xi_j$ and hence $\xi_j\le x(t)+C\Delta$ outside the exceptions. If still waiting there was no cap by $t-L_D-C h$ by (38), taking $C$ slightly larger. Apply the winner bound there to get $\xi_j\ge x(t)-C\Delta$. For negative test time use $\mathcal X(0)<\min_j\xi_j-1$ for large $C_*$. Indeed $M_j\le D+Ch$ for all $j$ on the event of Lemma 3, so $\min_j\xi_j\ge\tfrac32D-O(h)$, while $\mathcal X(0)=\tfrac32D-C_*h-\tfrac98$. Both time errors cost $O(D^2h/N)=o(\Delta)$, also if clipping at zero. Each exceptional row can represent only one candidate column. Thus
$$
 \{\xi_j>x(t)+C\Delta\}\subset U(t)\subset\{\xi_j\ge x(t)-C\Delta\}
$$
up to at most $2r_*$ arbitrary columns in total. Both inclusions hold at every earlier time because Lemma 14 uses one exceptional set on the whole past and the delay implications require only observed events. Almost everywhere $x'\le CD^2/h_t$ since the earlier waiting count is at least the current one.

Let $p_+,p_-$ be the larger and smaller prefix counts at these endpoints. Equation (1) gives $p_+-p_-\le C h^{-3}p_++C D^{1.1}$. On the left of the crossing $h_t\ge N$, and $r_*+D^{1.1}=o(N h^{-3})$. Using the two inclusions gives $p_\pm=(1+O(h^{-3}))h_t$. At a jump apply the same bounds on both sides at the same clock value, enlarging the band by $\Delta$ to cover endpoint conventions. Thus no jump from above $N$ can cross to below $(1-o(1))N$, and $h_{t_L}\sim N$ if crossing occurs in interval 1.

On the sample the removed subset of the larger prefix has size $O(h^{-3}h_t)$, hence squared sum $O(h^{-3}h_t\log h+D)$ by the subset bound. The arbitrary extras cost $\le8D r_*$ with $D r_*/N=O(h^{-4})$. Including the full-prefix fluctuation proves the required version of (33), with error $O(h^{-3}\log h+\sqrt{D/h_t}+D r_*/h_t)$ relative to $h_t$. The prefix cut gives lower bound $.9p_+-.1p_+\ge.7h_t$ for normalized teacher squares on the waiting set for all retained labels, also on the sample. This uses only the fraction removed, regardless of which labels generated the order.

A drop from $h_s$ to at most half needs clock increment at least $\kappa /h$ by (1) and the preceding band sizes. Until that first drop the shifted speed is $\le CD^2/h_s$. Thus either $h_s\le2h_t$ or $t-s\ge \kappa h_s/(D^2 h)$, proving (40).

For each age shell $[v,2v)$ with $v=1,2,4,\dots$ the learned weights are $\le C/v$ per axis. The axes were waiting at $t-2v$ (use time zero when negative). By (40) and the sample waiting bound their total weight, also weighted by the sample squares, is at most $C(h_t+D^2 h v)/v$. The sum over $O(h)$ shells is $O(h_t+D^2 h^2)$. For ages below one use the waiting set at $(t-1)_+$, with the same bound after adding current waiters. Since $D^2 h^2/N=O(h^{10}/D)$, $B\asymp h_t$ and the sample $L_v\le C B$. The waiting lower face $.799$ and the normalized cut give $L_v\gtrsim B$ for all required labels. This proves (41) and strictly improves the interval 1 test for a small fixed $c_3$. The upper comparability constant uses only fixed moment bounds, a factor two for the prefix estimate, and the vanishing shell error. It can be fixed independently of $c_3,C_{15},K$.

If some axis has no cap, its Gaussian winner is a candidate with other scores $O(h)$. Until .9 the transverse squared lift norm is $\le C B$ by (41), the $1+o(1)$ other-coordinate bound and complement $O(D)$. Hence $Z^2\le10 C B$. Using $c_j\gtrsim1$ and $G(u_j)\ge u_j^2/6$ in the reciprocal equation gives
$$
 P_j'\le-c_{20}D^2/B+CFP_j+o(k^{-100}) .
$$
This holds even on an exceptional row. By (8) the initial value is $\le C_{19}h$ with $C_{19}$ depending on $C_*$ and the maximum event only. Remove the linear term with $\int F=o(1)$. Choose $C_{15}> 2(C_{19}+1)/c_{20}$ to contradict positivity at the clock stop. The constants for $c_{20}$ use only the upper bound in (41), the transverse estimates at factor two and the waiting face. If $T$ comes first there is no interval 2.

If $t_L<T$, (40) and (41) now give all hypotheses for interval 2 of Lemma 5. For an uncapped winner $P_j(t_L)\le C h$ by the lower lift rate. The other coordinates remain bounded by fixed multiples of their starting bounds through interval 2 by (37), so forward comparability from the crossing gives transverse squared norm $\le C N$ even if all but this axis have since learned. Until .9 the preceding reciprocal inequality holds with $N$ in place of $B$. Therefore $O(Nh/D^2)=O(D/h^7)$ extra time suffices, strictly less than $D/h^6$. There is no sum of these times over missing axes.

### Mass on the unassigned rows and at assignment

**Lemma 16 (intermediate mass budgets).** With the preceding events, except for further probability $o(1)$, $M_u+I_{\rm inj}\le e^{-.05s_0}$ at every stopped endpoint. Consequently the comparison runs to $t_f$ and all axes learn by then.

**Proof.** Call a sampled row regular at an endpoint if $|L_v/B-1|\le C/h$ throughout its past since reset, for a sufficiently large fixed $C$.

For fixed $0\le b_i\le2$, $\log\mathbb E\exp(\lambda\sum b_i(q_i^2-1))\le C\lambda^2\sum b_i^2\le2C\lambda^2 B$ for $|\lambda|\le1/8$. Use $\lambda=\pm \kappa /h$ and the same bound on the normalizing chi-square. Failure at relative tolerance $C/h$ for $L_v$ costs $\le C e^{-\kappa B/h^2}$. Lemma 5 gives $B\gtrsim k/(W_0h)\gtrsim D^2/h^3$, hence $B/h^2\gg D$. For a fixed mesh vector above half this lower sum, independence of original rows bounds the probability of $k^3$ failures by $(m C e^{-\kappa B/h^2})^{k^3}$. The log mesh size at spacing $k^{-5}$ is $O(kh)$, negligible against $k^3 D^2/h^5$. Rounding changes $B,L_v$ by at most $k^{-4}$ each.

All $b_i$ are continuous with bounded speed by (11), including across assignments in the Lipschitz sense. Along any realized history of length at most $k^2$ take at most $2k^7$ grid times at the same spacing and enlarge the tolerance by a constant. This gives fewer than $k^{11}$ exceptional rows over that whole history, with **no** time-grid independence assumption. The exceptional set can be chosen at the current endpoint for its whole past.

Activate coordinate $i$ up to cutoff at the first time $u_i^2\ge\rho$ or $|y_i|\ge k$. The normalized estimate after cutoff excludes later large squares on unactivated coordinates. Through intervals 1 and 2, $s_i\le.95D$ gives $|y_i|\le C\sqrt D+o(1)$ and $u_i^2\le CD/W=o(\rho)$ since $W\gtrsim D^2/h^2$. For $s_i<s_0$ in interval 3 use $C s_0/W=O(1/(D h^{24}))=o(\rho)$. Thus only coordinates in ${\mathcal J}=\{i:s_i\ge s_0\}$ can activate and the ones with scores at most $.95D$ can do so only after $T$.

For a regular row with $s_0\le s_j\le.95D$ suppose activation at $t_j^{\rm act}<\sigma_j$. Put
$C_j(t)=\int_0^t(1-a_j(s))c_j(s)k\,ds/B(s)$
before the hit. For $\mathcal P=3k/y_j^2$ the exact leading derivative is
$$
 \mathcal P'=-(1-a_j)c_j(k/Z^2)\,6G(u_j)/u_j^2+O(F\mathcal P)+o(k^{-100}).
$$
Here $|y_j|$ stays inverse polynomial or larger. Until activation, regularity and the lower lift estimate give $Z^2\ge(1-o(1))B$, and the quotient is $\le1+C\rho$. At activation $\mathcal P\le Ck/(\rho W)+3/k=o(k/D)$, as $D/(\rho W)\le C h^{46}/D$. Integrating $\mathcal P'\ge-(1+o(1))C_j'-CF\mathcal P-o(k^{-100})$ with the linear factor removed yields
$$
 C_j(t_j^{\rm act})\ge3k/(2s_j)-t_*-o(k/s_j). \tag{42}
$$
by (6). The factor error is relative to $O(k/s_j)$, independent of how large the subsequent clock becomes.

For $n_j=\lfloor s_j\rfloor$ use rows with score in $[1.01n_j,1.01n_j+1]$ in this column, all others $\le C h$. Even after dropping every nonregular row there are at least $\exp(D-1.01n_j-O(h))$ by the exponential margin in Lemma 3. The other coordinates are below $s_0$, so up to .9 or learning their lift moduli are $(1+o(1))\sqrt k |v_i^0|$ up to exponentially small additive error, by the diffuse comparison and (37). The complement contributes $O(D)$. The transverse squared norm $Z_{-j}^2=Z^2-c_jy_j^2$ is thus at most $(1+o(1))B$, and bounded below by $(1-o(1))B$ since removing the one designated initial coordinate costs only $O(D)=o(B)$. It is forward comparable from above by the moment ratios, also over interval 3. Cutoff cannot precede .9 by the bound on the other lift components and the polynomial lower bound on $c_j$.

Before first $\rho$ and learning, $Z^2=Z_{-j}^2/(1-u_j^2)\le(1+o(1))B$. The reverse inequality $\mathcal P'\le-(1-o(1))C_j'+CF\mathcal P+o(k^{-100})$, with $\mathcal P\ge0$, yields
$$
 C_j(t)\le 3k/(2\cdot1.01n_j)-t_*+o(k/n_j)
$$
since $1.01n_j+1<.97D$. The difference of the two leading reciprocal terms divided by $k/s_j$ tends uniformly to $\tfrac32(1-1/1.01)>0$, because $s_j/n_j=1+O(1/s_0)$. Thus every such row reached $\rho$ by $t_j^{\rm act}$.

From its first $\rho$ at time $s$ through .9 or learning, $Z^2\le10Z_{-j}^2\le C Z_{-j}^2(s)$, $c_j\asymp1$ and $1-a_j\ge.9$. The same reciprocal inequality for $3/y_j^2$ has negative term at least $\kappa /Z_{-j}^2(s)$ in magnitude, and starts at most $C/(\rho Z_{-j}^2(s))$. Integrating gives time $\le C/\rho$ to .9 or learning, truncated at the available endpoint. The mass at cap is $\ge k^{-C}/m$ by the scaled norm identity in Lemma 12. The other terms use $s_0\int dt/W=o(1)$ all the way to this cap. Put $t'=\min(t,\sigma_j)$. If $t'-t_j^{\rm act}\le C/\rho+C A$, (43) follows because $A=o(s_0)$ and $n_j\ge s_0-1$.

Otherwise increase these fixed constants so all comparison rows are assigned before $t'$ and sum their masses, including growth from cap entry. This gives
$$
 2\ge \exp(D-1.01n_j-O(h))\, k^{-C}e^{-D}
          \exp(4\beta(t'-t_j^{\rm act}-C/\rho)-O(h)).
$$
Taking logs proves
$$
 4\beta(t'-t_j^{\rm act})\le1.01n_j+O(h+1/\rho). \tag{43}
$$
At a hit take a left limit. This derivation does not charge a separate delay $A$ to the lower mass estimate.

For each tail row use its own earlier endpoint of assignment and the current time. From the potential, dropping $V,c$ and positive quadratic excesses, its log gain is at most
$$
 O(h)+4\int\sum_i(1-a_i)_+H(u_i)
$$
by (14) and integrated field error. Until $T$, all nonleaders together cost $O(D\int dt/W)=o(1)$ before cutoff and $o(1)$ afterwards from their negligible maximum. For the sole possible leader use $\int u_j^2=O(h)$ before cap or learning, then at most $CA$ time from cap to assignment or learning, and $O(h)$ after learning by (14). This proves the pre-$T$ bound $O(h+A+1)=o(s_0)$ also for an endpoint before $T$.

In interval 3 the sum of fourth powers on squares below $\rho$ is at most $\rho$, giving $O(D\rho)=o(s_0)$. Each activated coordinate costs $O(h)$ after learning and at most $O(A)$ while in its cap before learning and assignment, by contraction from first entry. On $[\rho,.9)$ in square one has $H\le.81\beta$. For a regular row the remaining pre-hit cost per index with $s_0\le s_i\le.95D$ is at most $.81(1.01 n_i+O(h+1/\rho))$ by (43). An index starting above $.95D$ costs at most $.81(D+s_0)\le.87 n_i$ eventually. All other additive costs per index are $o(s_0)$, uniformly since $(h+h^{40}+A)/s_0\to0$. The row has ${\mathcal J}\ne\varnothing$ on our sample event, so the regular total gain is $\le.9\sum_{\mathcal J} n_i$. On an exceptional row bound the sum of fourth powers on squares below .9 by .9, paying at most
$$
 .9(D+s_0)+O((D/s_0)(h+A))+o(s_0)\le.92D .
$$
Here $(D/s_0)A=D/h^4=o(D)$.

Multiply by the initial $k^C e^{-D}$ upper mass and the simultaneous bin counts. A regular specification contributes at most $\exp(-.1\sum_{\mathcal J} n_i+o(s_0))$ and $\sum_{\mathcal J} n_i\ge s_0-1$. Summing over $\exp(o(A))$ specifications and adding $\le k^{C+11}e^{-.08D}$ from exceptions gives $\le e^{-.05s_0}<e^{-10A}$. The sum contains every injection exactly once at its actual injection mass and every still unassigned row at the current endpoint.

For a proposed jump, first use the pre-jump history including the continuous real masses at that time. In the charging argument a hit exactly at the endpoint can be treated as still waiting up to its left limit. The regular-row estimate uses continuous $b_i$. Thus the bound includes all rows about to be assigned and strictly allows the jump. The squared distance jump is then covered by the same budget, and the continuous adjusted barriers and post-jump error estimates apply. The waiting count is estimated on both sides only after allowing this jump. At a continuous first contact the estimates apply with equality in the provisional tests and give strict improvements. In particular closure of the mass tests before $T$ used no assertion that $T$ would be reached. The first two intervals therefore close without using any estimates beyond their endpoints.

Thus Lemmas 4 to 7 and 12 to 16 exclude first contact in each successive interval. Once $T$ is reached, (38) gives learning by $t_f$ since $s_0/h\to\infty$.

## Autonomous continuation and transfer

**Lemma 17 (entry into the local region).** In either range, suppose the preceding comparison reaches $t_f$ with every axis learned and the established support and distance bounds. On the uniform sampling event of Lemma 6, after another $k^{100}$ units the actual loss is at most $2^{-584}k^{-110}$.

**Proof.** Cease assignment and evolve the reference autonomously with its exact pole rates and transported background. Write $s=t-t_f$. Set
$$
 Q_+=
 \begin{cases}
 D(1+T_+)/N &\text{in the large range},\\
 s_0 h^6/D^2 &\text{in the intermediate range},
 \end{cases}
 \qquad F_+(s)=K_+ Q_+/(1+.001s).
$$
Use $F_+$ for the individual, averaged and pole errors. The last learning envelope is $O(Q_+)$ in both ranges, since $q_0/Q_+\le h^{26}/D$ in the intermediate range. The integral of $F_+$ is $O(K_+ Q_+\log k)=o(1)$ since $D Q_+=O(J_*^{-.85})$ in the large range and $hQ_+=o(1)$ in the intermediate range. The previous integral remained strictly below the fixed tolerance with a fixed margin.

Choose $K_+$ larger than the previous envelope coefficient by an adequate fixed factor. The proof of (12) first bounded variables after subtraction of injections. The original variables can exceed those bounds by $O(e^{-10A})$. Taking the indicated strict envelope increase absorbs this even if $X-\delta a$ or $b+ga$ was at its former upper bound. The lower faces have fixed slack. With $E=2F_+$, use the inequalities in Lemma 4 with lower faces $.899,-.051$. Positive deviations are $\le .08$, negative ones $\le .101$, so the square sum is $\le .181 P_++ .101(kn+l/2)$. The upper $l$ bracket divided by $kE$ is bounded below by
$$
 9S/k-.181\cdot22-(1-2\cdot .181)\delta\cdot15-o(1)>3.6
$$
using $.899kn-knc\ge0$. The two upper coordinate inequalities use the same $Y,Z$ substitutions since neither involves a lower face. The lower $l$ bracket divided by $k$ is at most $-.051+\delta/4+o(1)<0$. At $X=.899$, $a\le X$ so both drifts are at least $1-.899-.051-o(1)>0$. The barrier speed is dominated because $|F_+'|\le .001 F_+$. At $a=.1$ the same positive rate as in Lemma 4 applies. Thus all $a_i\ge .1$, and $n,c$ stay small by integration of their log upper bounds.

Use (13) from $t_f$ with no jumps, writing $\varrho=R(t_f+s)/R(t_f)$, $u_*=\int_0^s\varrho$. This gives $b_i\asymp\varrho/(1/b_i(t_f)+u_*)\le C/(1+s)$ by forward comparability. Since $(\log c)'=2(l-c+f_o)$, integrating the reciprocal gives
$$
 c\le C\varrho^{1/\theta}/(1+\int_0^s\varrho^{1/\theta})\le C\varrho/(1+u_*).
$$
For the last inequality, $\varrho(v)\ge\varrho(s)/2$ for $v\le s$, so $\int\varrho^{1/\theta}\ge(\varrho(s)/2)^{1/\theta-1}u_*$, and $\varrho(s)\le2$. For $n+c$ use the reciprocal formula in Lemma 4 over the full interval (the integral of the errors remains bounded), to obtain $C/(1+s)$ even for large $p/k$.

The upper estimates give $l_+,(a_i-1)_+\le CF_+$. For the other sides, let $H_1=C_{12}/(1+.001s)$. In the bracket for $l$ discard the negative square and $-knc$, and use $a_i(1-a_i)\le H_1$ at a first lower contact under the deficit test. This gives
$$
 l'\ge-4(S+1/2)l-4k(n+\delta H_1+2F_+).
$$
At $l=-H_1/2$ this exceeds $( -H_1/2)'\le .0005H_1$ for sufficiently large $C_{12}$, as $n/H_1\le C/C_{12}$, $F_+/H_1=o(1)$, $S\sim k$. At $1-a_i=H_1$, $a_i'\ge2a_i[(g-1/2)H_1-b_i-F_+]$ exceeds $-H_1'\le.001H_1$ using $a_i\ge .1$ and $b_i/H_1\le C/C_{12}$. These choices also initialize the tests. Thus
$$
 |l|+\max|1-a_j|+\max b_j+n+c\le C/(1+s). \tag{44}
$$
with constants independent of fixed large $K_+$ for all sufficiently large $d$.

In the large range integrating (3) minus the half moment log rate extends (16) with bounded constants under the $F_+$ stop. For $i\in U(t_L)$, $1/b_i(t_f)\le C(1+T_+)$ by Lemma 5, and their original square sum is $\gtrsim N$ for every retained label. Thus its teacher squared norm is $\gtrsim N\varrho/(1+T_++u_*)$, whereas any single squared coordinate is $\le CD\varrho/(1+u_*)$ by (13) and the complement estimate. The quotient is $O(Q_+)$.

Now (4) gives $C Q_+/(1+s)+Ck e^{-c_1/Q_+}$ since $b_i,c\le C/(1+s)$. In (3) each teacher coefficient $|1-a_i|\le C/(1+s)$ multiplies $O(u_i^2)$ individually or a sum bounded by $C\sum u_i^4\le C Q_+$. The same estimate applies to the averages and pole errors. Since $1/Q_+\gg D$, the exponential is negligible uniformly even at $k^{100}$. This strictly improves $F_+$ for large $K_+$, as all constants used a fixed integral bound. At the switch the square bound already follows from the same crossing estimate. Continuity closes the continuation tests. The potential is $O(1/(1+s))$ globally by (44) and the covariance bound on $V$, so log mass changes by $O(\log k)$ and label masses retain polynomial bounds.

In the intermediate range integrate the individual coordinate comparison from the original reset through this interval. At $t_f$ at least $\gamma k/h$ indices have $b_i\gtrsim1/W_0$. They carry $\gtrsim h^{-3}$ initial square on every retained label. The squared teacher norm relative to reset mass is therefore at least
$\kappa \varrho/[(W_0+u_*)h^3]$,
whereas each numerator is at most $C(s_0/k)\varrho /(1+u_*)$. The resulting support bound is
$C(s_0/k)W_0h^3\le C s_0 h^5/D^2\le C Q_+$.
The paired estimates give individual, averaged and line errors
$$
 \lesssim Q_+(\max|1-a_i|+\max b_i+c)+O(k^{-500}),
$$
strictly inside $F_+$ using (44) since $e^{-\kappa /Q_+}$ beats every fixed inverse polynomial. Polynomial mass bounds follow by integrating the potential bound PROOF_POLY.md (8), which together with the global upper Hessian integrates to $O(h)$ by (44). This verifies the continuation premises for Lemma 6.

For arbitrary segments the quadratic Hessian is controlled by (44). For $H(u_i)$ on a unit tangent $\xi$, $\xi_i^2\le1-u_i^2$ controls the singular $H''$ for $|u_i|>1/2$, of which there are at most four. The remaining diagonal sum is bounded by $C\sum\xi_i^2$. Values, radial and gradient terms use the bounded series quotients. Multiply by $\max|1-a_i|$. Discard the negative projected ambient Hessian of $V$ and bound its value and gradient by $C(\max b_i+c)$ via $|H'(x)|\le C|x|$ and covariance Cauchy-Schwarz. This proves a global upper Hessian $C/(1+s)$ including through zero by splitting segments, with integral $O(\log k)$. It is also the curvature input for deterministic path interpolation used earlier.

Split each line among its assigned rows in the proportions at $t_f$ and let all these reference radii follow that pole. Omit only the then unassigned real rows. Initially $J_0\le M^C e^{-6A}$, $M_u\le e^{-10A}$. Stop either at $e^{-A}$. The field discrepancy is at most $C(\sqrt k J_0+M_u+e^{-D/5})$ by Lemma 6 and the feature derivative estimate. Its integral is negligible over $k^{100}$, so the log mass equation gives $M_u\le M^C e^{-10A}$. PROOF_POLY.md (7) for the retained rows, now with no jumps, yields
$$
 J_0^2\le M^C\{J_0(t_f)^2+k^{100}(e^{-2D/5}+M^C e^{-20A})\},
$$
since $(\sqrt k e^{-A}+e^{-2A})k^{100}=o(1)$. This excludes both stops. At $s=k^{100}$ the normalized reference output error is bounded by
$C(\sum|1-a_i|+\sum b_i+kn)=O(k^{-99})$
by the triangle inequality and (44). Sampling and transfer add $o(k^{-100})$. Since $L$ is the squared normalized error divided by $\pi$, eventually $L\le2^{-584}k^{-110}$ uniformly as $k\to\infty$.

## Conclusion

The finite parameter argument in PROOF.md, "Local decay and convergence", applies with unit teacher lengths, separation one and $m\ge k$. Its threshold $\epsilon_0=2^{-584}k^{-110}$ therefore gives convergence of the actual rows to an exact fit. The time to the threshold, including the factor $\pi/2$ returning to original time, is $O_{B_0}(\log d+k^{100})$ in the two ranges proved here.

All estimates requiring an exponentially small quantity times a polynomial after reset use only finitely many inequalities $C\log M\le \kappa A$ with fixed $C,\kappa>0$, or weaker ones. In the large range they hold by increasing the fixed $P$ after $\alpha$ is fixed. In the intermediate range $A/\log k\to\infty$. The bounds before reset that involve $d$ and $m$ and the comparison of the sampling exponent with the logarithm of the net size likewise require only a fixed lower bound on $P$. The initial range theorem in PROOF_POLY.md allows every width above its polynomial bound. Choose $P$ meeting all these requirements and $C_{\rm time}$ exceeding both time exponents with room for fixed factors.

The estimates of failure probability tend to zero uniformly within each range. Indeed all growth comparisons used there hold along every sequence in that range, with constants uniform over the allowed $S_0$. Rotation invariance removes dependence on the orthonormal system. Any sequence violating uniformity would have a subsequence in one of the three ranges, contradicting its probability estimate. This proves the theorem.

## ReLU rows in opposite pairs

**Corollary.** Consider the ReLU student with $2m$ rows and a trained linear term in PROOF_POLY.md, "ReLU rows in opposite pairs", with the starting values given there and $m=\lceil d^P\rceil$ independent draws. For every $1\le k\le d$ and $d^{-B}\le S_0\le Bd$ the conclusions of the theorem hold for this flow, with the loss level divided by four and the time multiplied by four.

Proof. The argument there shows, for every $k,m,d$ and $S_0$, that the paired flow has $b(t)=b(0)$ and that the rows $y_i=\sqrt2\,z_i$, $i\le m$, follow the flow of the present theorem at a quarter of its speed, with a quarter of its loss. They start independently with law $N(0,S_0I_d/(md))$. The theorem applies to them. $\square$
