# A power range for simultaneous concentration in ReLU gradient flow

## Theorem

Let $N_0=10^{1000}$, $N_{i+1}=\exp(N_i)$ for $0\le i<25$, and $c_{30}=N_{25}^{-1}$.
Fix $B\ge1$ and a constant width exponent $P\ge10^6(B+2)$. Let the integers $d\to\infty$, $k\to\infty$ satisfy $1\le k\le d$. Take $m=\lceil d^P\rceil$ and $d^{-B}\le S_0\le Bd$. Set
$$
 D_m=\log m,\quad L=k/D_m^2,\quad W=(1+L)\log k,\quad
 \beta=\pi/2-3/2,\quad
 t_b=\log\frac{\sqrt d}{C_B\sqrt k},\qquad T_c=\frac{3k}{2D_m}+\frac{D_m}{4\beta},
$$
where $C_B$ is a sufficiently large fixed restart constant as in [II](PROOF_POLY.md), “The uniform start”, before (10). All logarithms are natural. For orthonormal $e_1,\ldots,e_k$ in $\mathbb R^d$, $b_*\in\mathbb R^d$ and $X\sim N(0,I_d)$, let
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
Use time $\tau_{\rm flow}=t_{\rm original}/(2\pi)$ and the Euclidean norm $|\cdot|$ on vectors. Write $r_i=|z_i|^2$, $u_i=z_i/|z_i|$ and
$$
 \mathcal M_j=\sum_{\min_{\pm}|u_i\pm e_j|\le 2k^{-1/10}}r_i .
$$

Fix the deterministic parameters and teachers before drawing the initial rows. Suppose $\log\log k\le L\le k^{c_{30}}$. With probability $1-o(1)$ over the initial rows there are a time $\tau_0$ and a set $I$ of teacher indices such that
$$
 |\tau_0-t_b-T_c|\le CW,\qquad
 |I|\ge k-o(k),\qquad \max_{j\in I}|\mathcal M_j(\tau_0)-1|=o(1),
 \qquad \sup_{s\ge\tau_0}\mathcal L(s)=o(k).
$$
The time and set may depend on the draw. Each mass counts both poles of one line. The time variable in the conclusion is $\tau_{\rm flow}$. For fixed $B,P$ the constant $C$ is independent of the draw and of the accuracy required. More precisely, along each admissible sequence one can take a deterministic $\eta_k\to0$ such that with probability at least $1-\eta_k$ the three quantities
$$
 1-|I|/k,\qquad \max_{j\in I}|\mathcal M_j(\tau_0)-1|,\qquad
 k^{-1}\sup_{s\ge\tau_0}\mathcal L(s)
$$
are simultaneously at most $\eta_k$ at a choice satisfying the time bound.

## Proof and scales

Write [I](PROOF.md), [II](PROOF_POLY.md), [R](PROOF_RELU.md),
[Ptl](PROOF_PARTIAL.md) and [Wave](PROOF_WAVE.md) for the references.
By R under “The joint equations and comparison” and the regularity argument after I (4), the solution exists globally and the radii stay positive almost surely. Put $Z=[z_i]$, $S=\sum r_i$, $C_z=ZZ^T$, $p_z=\sum r_i u_i$, $\ell=2(k-S)$, $\mu=\sqrt{2/\pi}$,
$$
 Q_{\rm lin}=-2(b_{\rm tr}-b_0),\qquad \mu^2\omega=p_z-Q_{\rm lin},\qquad Q_{\rm lin}'=4\omega .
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
Primes refer to normalized time, allowing translations of its origin. Write $\widehat v=v/|v|$ for $v\ne0$. Identify teacher coordinates with $\mathbb R^k$ in the given basis and use $e_j$ also for the corresponding coordinate vector. Adding a scalar to a square matrix means adding that multiple of the identity. Constants $C,c'>0$ in estimates may vary. The coefficient $c=b-\delta$ is fixed. Numerical tags retain the numbering of Wave, with gaps. Lettered tags are local. References without a source are to this proof.

For $L\le(\log k)^{.8}$ use Ptl since $(\log k)^{.8}=o(\log k/\log\log k)$. On its deterministic interval Ptl (15), (20), the bound on $|Re_j|$ at the end of “Closing the matrix and angle tests”, and Ptl (29) give $e_j^TC_z e_j=1+O(1/\log k)+O(k^{-.11})$ uniformly. A direction in the larger caps contributes at least $(1-2k^{-.2})^2$ times its mass to this diagonal entry. Together with the lower bound of Ptl this gives both cap bounds, since $1/\log k=O(1/\sqrt L)$ here. The upper loss estimate of Ptl applies for all subsequent times. Wave under “Width through restart” supplies the width condition used in that proof.

For the remaining range prove the operator estimates throughout
$(\log k)^{.8}\le L\le k^{10^{-6}}$. Use $q=D_m/k$, $\lambda=1/L$, $J=\log L$, $H=\lambda J$.
In particular
$$
 D_m\ge k^{.499999},\quad W\le k^{.000002},\quad
 W=O(L^{2.25}),\quad F=k^{-.04}=o(\lambda^{200}).
$$
Choose the restart constant $C_B$ in the proof of II (10) large enough for both the coordinate and log mass estimates below. A fixed change in $t_b$ is absorbed by the time allowance.
Choose the cuts of II (11), the small square $x_0$, the saving and the grouping parameter of Ptl before (9), then the strip width and the reset coefficient below. Set
$$
 C_*=10^5,\quad p_0=\kappa=10^{-8},\qquad K=N_{20},\quad K'=N_{22}.
$$
Fix $0<\varepsilon<.05$ for the mass threshold. Choose the deadline using this tolerance, then the covariance and odd thresholds in this order as in Wave. The late energy weights and vector bounds can depend on $\varepsilon$. All limits in $k$ use fixed choices. The notation $o_\varepsilon$ emphasizes this convention.

## Assignment of the rows

Use the construction of Ptl through the continuation to $t_i$. We use the estimates in Wave under “Width through restart” only through the coupling at $t_b$. The relation $D_m=k^{1/2-o(1)}$ in that section need not hold here. Its proof of the coupling uses only the dimension separation, $\log d\sim D_m/P$ and the width inequality. These hold since $d$ exceeds every fixed power of $k$ and $7+4240(B+2)<P/4$. In particular the joint and relative errors at restart sum to at most $m^{-1/5}$ with probability tending to one. Realize the initial rows as $\sqrt{S_0 \mathcal U_i/m}\,\theta_i$ with independent uniform directions and independent multipliers $\mathcal U_i\sim\chi_d^2/d$. In any sampled continuum use the same labels with evolving density multiplied by $\mathcal U_i/m$. Denote the length of the teacher projection of a direction by $p_T$, its normalized teacher part by $v$ and original values by a superscript $0$. The coordinate scores are $s_j=k(v_j^0)^2/2$ and the leading score is $s=\max_j s_j$. Ties have probability zero.

Restart at $t_b$. The background consists of labels satisfying
$$
 p_T^0/\sqrt{k/d}\in[1/2,2],\qquad s\le\eta_b D_m,\qquad
 \sum_{j\in I}(v_j^0)^2\ge c_5\quad (|I|\ge k/2),
$$
with small fixed $\eta_b,c_5$ of II (11). Evolve this restriction of the uniform continuum alone, retaining the original weights. Write $\bar\ell,\bar b,\bar c$ for its mean variable, common teacher second moment and per-coordinate complement moment. Use the fixed $\lambda_b$ of Ptl under “Tail comparison and capture”, chosen after $\eta_b$ and the saving there. In time from restart put
$$
 t_s=T_c-\lambda_b D_m/(4\beta),\qquad t_i=T_c-C_iW .
$$
For each nonbackground row use the first entry into the union of the caps $(u_i^Te_j)^2\ge.99$. Assign the row to group $j$ if it enters on axis $j$ by $t_s-\eta_b D_m/(32\beta)$, recording the sign $\sigma_i$. The remaining nonbackground rows are called omitted. They continue in the real flow. Groups and signs remain fixed. Let $a_j$ be the sum of group $j$ masses, $M=\sum_j a_j$, and $m_o$ the omitted mass.

Here $D_m\ge k^{.499999}$, $qD_m=1/L$, $k\log(2k)=o((\log d)^3)$, $W=o(D_m)$ and $k^{3/4}\gg D_m$. Both cutoffs in II equal $D_m$ eventually. Through $100k/D_m$ the estimates of Ptl (6) hold, with density comparable to $k$. Use the events in Ptl under “Original sample events” for bin masses, projections, multipliers and the sampled background, with $D=D_m$. In particular the original projections have relative error at most $k^{-1/8}$ and each unit tail bin starting at an integer $x$ has restart mass at most $k^C e^{-x}$. The projection, subset and multiplier exclusions cost $O(m(e^{-c'd}+e^{-c'k^{3/4}}))=o(1)$, and the coordinate tail gives the score cutoff $D_m+C\log k$ with failure $O(k^{1-C})$. The bin bound fails with probability $O((D_m+1)k^{-3})$ by the Markov argument there. The time mesh for the sampled output has log size $O(D_m+\log k)$, within the bounded differences bound in Ptl. Before $t_s$ the comparison exponent costs $O(\log k+qt_s)=O(\log k)$. In Ptl (8) rounding score bins costs $O(1+L)$ and extending to the maximum costs $O(W)$, since $s+6\beta k/s$ is decreasing on the tail with derivative $O(1+L)$ in modulus. The upper bound on the tail mass through $t_s$ is
$$
 e^{-\eta_bD_m+O(\log k)}+e^{-\lambda_bD_m+O(W)} .
$$
This improves the tail test $e^{-.95\lambda_b D_m}$. Under this test Ptl (5) improves the distance and relative tests $k^{-10},k^{-2}$ and gives field and angular errors at most $e^{-.9\lambda_b D_m}$. The saving outside the caps following Ptl (8) gives omitted mass at most $e^{-(\lambda_b+\kappa_b)D_m}$ at $t_s$ with $4\lambda_b<\kappa_b<\eta_b/1600$, as at the end of that subsection. In the continuation use the tests $k^{-40},k^{-20},k^{-18}$ on tail mass, distance and relative error in Ptl under “Initial data for the remaining interval”. From $t_s$ to $t_i$ the integrated comparison coefficients are $O(qD_m)$ and the log gain on groups at the end of the continuation is $4\beta(t_i-t_s)+O(1)$. At every stopped point the log speed of any tail row is at most $4\beta+O(q)$ by the field bound of Ptl before (10). Choose the fixed strip width below before taking $C_i$ large enough that $4\beta C_i>C+41$ for the following bound. The exponent for the total tail then has upper bound $(C-4\beta C_i)W+O(1)$ with $C$ independent of $C_i$.

Reset time to zero at $t_b+t_i$. On an event of probability $1-o(1)$ we have
$$
 M(0)\le k^{-40},\quad m_o(0)\le e^{-c_0D_m},\quad
 \max_{\rm groups}|u_i-\sigma_i e_j|\le k^{-15}
$$
for a fixed $c_0>0$. The background Frobenius and maximum relative errors from the sampled prescription, $|b_{\rm tr}-b_0|$ and $|\omega|$ are at most $k^{-14}$. These estimates use Ptl through the paragraph preceding its (10), with the scale checks above.

## The precision of the clock

Take a strip $|s-s_c|\le A_0\log k$, $s_c=D_m-\tfrac12\log D_m$, with a new large fixed $A_0$ covering the upper sample cutoff. Every strip row is grouped on its original leading axis with its original sign by Ptl (7) and the travel estimate preceding Ptl (9). Indeed the travel time to a fixed small square $x_0$ is $3k/(2s)+O(\log k+L)$ and $t_s-3k/(2s)=(1-\lambda_b)D_m/(4\beta)+O(W)$. We use the calculation of Wave (1) to show uniformly for these rows that the log mass at zero is
$$
 -2\delta t_*+6\beta k(1/s_c-1/s)+O(1).                         \tag{1}
$$
Take $A_0>100$ also. Here $t_*=C_iW+O(W)$ is deterministic, with the error constant independent of increasing $C_i$. We specify the centring up to a bounded deterministic translation of Wave's $t_*$. In time from restart put $z=v_j^2$ on the leading axis, $T_j$ its first time at $x_0$, $y_c$ the deterministic complementary square defined before Ptl (9), and $F_z(z)=2z(1-z)K_{\rm hi}'(\sqrt z)/\sqrt z$. The proof of Wave (1) applies with the following bounds.
Condition on the value of one coordinate score in the strip, before requiring it to be the leader. The conditional sphere estimate uses centred moments of order $2h$ of sums of squares and fourth powers, with failure $O_h(k^{-.8h})$ per row against expected strip count $O(k^{A_0+1})$. Choose $h>2(A_0+2)$. The other squares are $O(\log k/k)$ by the same union with a sufficiently large constant. Normalizing the other coordinates, the integrated spread of the multiplicative log rates apart from exponentially small additive errors is $O(q+\log k/D_m)=o(k^{-.09})$. Thus their fourth sum is $(1-z)^2(3+O(k^{-.09}))/k$. The sign pairing and cubic expansion in Wave (1) leave student quotient error $O((z+q)/k)$ after cancellation of the common term. Consequently
$$
 z'/F_z=p_T^2-3/(kz)+O\left((1-p_T^2)z+
 (1-p_T^2+z+k^{-.09}+q)/(kz)\right).
$$
The term $3/(kz)$ gives a common extra travel time $9k/(8s_c^2)$, since integrating $3z'/z^2$ against $1/(kz)$ gives
$\int_0^{T_j}1/(kz)=3/(2kz(0)^2)+o(1)=3k/(8s_c^2)+o(1)$.
Here $L\log k/D_m=o(1)$ and $Lk^{-.09}=o(1)$. The primitive of $1/F_z$ uses $3/z^2+33/(20z)+O(1)$ at zero.

**Clock normalization.** We can take absolute error 100 in (1) after a common recentring. Write $L_B=C_B$ in the notation preceding I (9). On strip rows the relative error of the leader square at
restart can then be made at most $q$. Indeed in the proof
of II (10) the teacher nonlinear log quotient integrates
to $O(q/L_B^2)+o(q)$ by I (12), and the student bound, with $\alpha$ the uniform mass average of the squared teacher length and $Q_t=Cqke^{2t}/d+d^{-1/2}$ in time from initialization,
$C Q_t S\alpha/k+CS Q_t^{10}$ there integrates to
$O(q/L_B^4)+o(q)$ by I (13), $kq^{10}=o(q)$ and $S\le4k$ after one, with constants
independent of increasing $L_B$. The first unit and free
negative powers of dimension are negligible. Normalization
at most doubles the log error before squaring. Likewise
the noncommon log mass at restart costs at most one by
I (9) to (12), integrating the bound I (10) on ordinary labels, and
the Gaussian radial multipliers are $1+o(1)$ uniformly
by the chi-square tail. All these statements are for fixed
choices as $k\to\infty$.

Thus $|3/z(0)-3k/(2s)|\le 3$ since $3kq/(2s(1-q))\to3/2$ uniformly. All other errors
in the travel primitive to $x_0$ are common up to $o(1)$.
Indeed in the proof of Wave (1) the integral of $y_c z$ is
$o(1)$. Split at half the leading travel time $3k/(2D_m)$,
using $z=O(q)$ on the first half by the scalar comparison preceding II (16) (its time to double the initial square is $(1/2+o(1))T_0$, and to triple it is $(2/3+o(1))T_0$, where $T_0=3k/(2D_m)$) and $y_c=O(q)$
on the second, where $\int z=O(\log k)$ by the lower speed. The integrated error for the complementary square obtained from the odds in the argument before Ptl (9)
is now $o(1)$ by its displayed estimate, since
$\int y_c=O(\log k)$ and $t/k=O(1/D_m)$, and the endpoints
differ by $O(W)$ at cost $O(qW)$. The other integrated
errors in Wave (1) are $O(\log k/D_m+L(k^{-.09}+q+1/D_m))$
or $O(L\log k/D_m)$, all vanishing, by the same integration
of $3z'/z^2$ against $1/(kz)$. The logarithmic term of
the primitive has variation $o(1)$.

For log gain use II (3). The quadratic field is common
to integrated $o(1)$ by the odds estimate and moving the
endpoint by $O(W)$, and the high student field is $O(1/k)$
by the fourth moments after II (11), sign expansion and
complement rotation. The high teacher sum except the leader
costs $O(1/k)$ before $x_0$. The integral of the leader
term to $x_0$ is common up to $o(1)$ by changing variables
to $z$. The integrand is bounded by $Cz^2/z'$ and converges
uniformly on compact subintervals away from zero to the
teacher kernel remainder at $\sqrt z$ divided by $F_z(z)$.
Here $p_T\to1$ there by II (15), and $z'\gtrsim z^2$.
From $x_0$ through a fixed distance into the cap the same
compact convergence applies up to any fixed square below one
by II's selected-row proof. In the cap the integral of the
difference of the teacher term from $\beta$ has a uniformly
vanishing tail as that square tends to one by II's transverse
contraction (the additive exponential error times the duration
vanishes). The other field errors there through $t_s$ cost
$O(q(D_m+W))=o(1)$ by II (11). The strip rows are exponentially close to their axes at $t_s$. From $t_s$ to $t_i$ the angular forcing error is $O(\sqrt{kD_m}\,k^{-40})$ plus an exponentially small term by Ptl before (10). Transverse contraction keeps the angles below $k^{-15}$. The integrated log gain is $4\beta(t_i-t_s)+o(1)$ since $D_m(q+k^{-15})=o(1)$. Thus the remaining
noncommon log gain costs at most $4\beta\cdot 3+1+o(1)$.
This establishes the stated allowance. The common shift can
be chosen deterministically using the continuum quantities
and the primitive at the reference score. It does not change
the $O(W)$ location in Wave.
Explicitly let $S_{\rm un}$ be the uniform continuum mass at restart and $w_b$ the relative weight $w$ defined after I (10) at that time. Put $T_0=3k/(2D_m)$ and define
$$
 \begin{aligned}
 T_{\rm ref}&=\int_{2s_c/k}^{x_0}\frac{dz}{F_z(z)}
         +\int_0^{T_0} y_c(t)\,dt+\frac{9k}{8s_c^2},\\
 -2\delta t_*&=\log\frac{S_{\rm un}}{m\,\mathbb E w_b}
 +\int_0^{T_0}\!\big(2\bar\ell+2(1-\bar b)(1-y_c)-2\bar c y_c\big)\,dt\\
 &\quad+4\beta(t_i-T_{\rm ref})
 +4\int_0^{x_0}\frac{K_{\rm hi}(\sqrt z)}{F_z(z)}\,dz
 +4\int_{x_0}^1\frac{K_{\rm hi}(\sqrt z)-\beta}{F_z(z)}\,dz .
 \end{aligned}
$$
The last two integrands are bounded at the respective endpoints by the fourth-order zero and the Lipschitz bound on $K_{\rm hi}$. In the travel term changing $s_c$ to $s$ adds $3k(1/s-1/s_c)/2+o(1)$ uniformly, giving (1). The difference from the centring of Wave is bounded by the bounded primitive remainder, common integrated higher term, bounded log density correction and $\int_0^{T_0} (|1-\bar b|+\bar c)y_c\,dt=O(1)$ by Ptl (6). Increase $C_i$ so that $t_*>100W$.
By the bin sum following Ptl (10), the mass of grouped rows below the strip at zero is at most $\exp(-2\delta t_*-c'A_0L\log k)$. Indeed the difference of $s+6\beta k/s$ between the lower edge and $s_c$ is at least $c'A_0L\log k$ with room for $O(\log k+L)$, and the other tail bound has exponential slack in $D_m$.
Henceforth time zero is again $t_b+t_i$.

## Counts of predicted arrivals

Among all original draws, call $s$ a leading score on its maximizing axis $j$. For each axis $j$ let $s_j^*$ be the largest leading score on that axis, and take the sign of the original coordinate attaining it as the winning sign. Call the axis close when a distinct leading score there lies within $C_*\lambda J$ of $s_j^*$, with the stated $C_*$. The density of one coordinate score is bounded by $Cy^{-1/2}e^{-y}$ and comparable to this on $[1,3D_m]$ by II. Given one coordinate score in the strip, the remaining coordinates after normalization are uniform on the sphere of dimension $k-2$. In particular the chance that another coordinate beats it is $o(1)$ uniformly there. By independence of draws the probability that any axis misses $[s_c-3\log\log k,s_c-3\log\log k+1]$ in leading scores is at most $k e^{-c'(\log k)^3}$. Simultaneously, in the bins $[s_c-n-1,s_c-n)$ meeting the strip, for all integers $n$ of either sign, each axis has at most $C(\log k)^2(1+e^n)$ hits by the binomial exponential bound of Ptl under “Original sample events”, since the mean per bin is at most $Ce^n$. Thus every maximum exists in the strip on our event.

Put
$$
 T(s)=t_*-\frac{6\beta}{2\delta}k(1/s_c-1/s),\qquad
 t_j=-\frac{\log a_j(0)}{2\delta}.
$$
Then $t_j=T(s_j^*)+O(J)$ on every axis. Indeed $|T'|\asymp L$ and counting the top two bins from the actual maximum costs at most $O(\log\log k)=O(J)$ in the mass logarithm. Deeper bins at distance at least $n-1$ have at most $C(\log k)^5 e^n$ terms and suppression $e^{-c'L(n-1)}$. The below-strip bound is negligible even at the all-axis lower cutoff. For rows of the given group outside the $C_*\lambda J$ neighbourhood their total mass divided by the group mass is at most $\lambda^{200}$ by the same sum, since $6\beta k/s^2>.4L$ on the strip for large $k$. Indeed for rows in the first two bins but outside this neighbourhood the individual suppression is at most $C\exp(-c' C_*J)$ with a fixed positive rate $c'$, and $(\log k)^5\le\exp(6.25J)$. Count every group member from below the strip in the error, whatever its original leader. In particular on an axis which is not close the winning row has fraction at least $1-\lambda^{200}$. With at most two rows in the neighbourhood the time error is $O(1)$ by (1).

Define $u(t)=\min(1,\exp(s_c-T^{-1}(t)))$, extending the inverse by its endpoint values outside the image of the strip, and $u_+(t)=\max(u(t),\lambda^{40})$. This scalar $u$ is nondecreasing and $|(\log u)'|\le C\lambda$ almost everywhere. In count and age estimates a generic constant may depend on the fixed tolerance unless stated to be absolute. Reserve $D_\varepsilon$ in the definition of the deadline for a fixed sufficiently large number and put $t_e=t_*+D_\varepsilon L$. Uniformly for $0\le t\le t_e+L$ the fraction of $t_j$ in any unit interval starting at $t$ is at most $Cu_+(t)\lambda$, and the fraction of all axes that are close and have $t_j$ there is at most $Cu_+(t)\lambda^2J$. The cumulative fraction with $t_j\le t$ is comparable to $u(t)$ for $u(t)\ge\lambda^{40}$ and at most $C\lambda^{40}$ earlier.

To prove the local assertions use a deterministic unit grid relative to $t_*$. Cover arbitrary unit intervals by two cells. Enlarge cells by fixed margins covering the bounded time error in the case of at most two nearby scores. With at most two rows in the neighbourhood a leading score must lie in a specified interval of width $O(\lambda)$ and on a close axis a distinct one in a surrounding interval of width $O(\lambda J)$. Otherwise at least three scores lie in a specified interval of width $O(\lambda J)$ by the coarse time error. The intervals are obtained by inverting $T$ on the enlarged cells, allowing $O(J)$ time error for the third test. The expected counts per axis of single hits, ordered pairs and triples are bounded by
$$
 Cu_+\lambda,\qquad Cu_+^2\lambda^2 J,\qquad Cu_+^3\lambda^3 J^3,
$$
respectively, by independence across labels and the density bound. Here the inverse is at least $s_c-O_\varepsilon(1)$ and changes by $O(\lambda J)$ under the time enlargements. Empty cells beyond the possible range can be dropped.

For each of these three tests count the axes where the indicated configuration exists. The indicators have nonpositive pairwise covariance. Condition on the number of draws leading on the first axis in its full specified interval. Given this number the marks inside it are independent of the remaining draws. The first event has increasing conditional probability in this count, the second decreasing, since a draw has just one leader. This proves the covariance assertion. Chebyshev gives additive error $k^{-.2}$ in fractions with failure $O(k^{-.6})$ per test, sufficient over $O(1+W)$ grid cells. This error is negligible compared with the displayed bounds. For the cumulative lower and upper tests shift the cell endpoints by $-CJ$ and $+CJ$ respectively. Each test uses a leading hit above the inverse threshold, with probability $1-(1-p_{\rm hit})^m$ where $mp_{\rm hit}\asymp\exp(s_c-T^{-1}(t))$ in the relevant range. Only thresholds with $u(t)\ge\lambda^{40}$ are needed, since monotonicity bounds all earlier counts by the one at equality. These thresholds are inside the strip with room for the shifts, which change log intensities by $O(\lambda J)$. The same variance bound gives the cumulative estimates. These tests are made on the original draws, before intersecting with any other events.

Choose $D_\varepsilon$ large enough that by $t_*+(D_\varepsilon-1)L$ the cumulative fraction exceeds $1-\varepsilon/3$ by the miss probability $(1-p_{\rm hit})^m\le\exp(-mp_{\rm hit})$ and concentration. Indeed the inverse there is $s_c-2(D_\varepsilon-1)/3+o(1)$ and the intensity grows without bound as the fixed choice of $D_\varepsilon$ increases. In sums of future weights decaying at any fixed positive exponential rate from $t\le t_e$, the fraction beyond $t_e+L$ contributes less than any fixed power of $\lambda$. Since $J\le 10^{-6}\log k$ and $|T'|\le 2L$, $t_0=T(s_c+20J)$ is positive with the previous choice of $C_i$, and $u(t_0)=\lambda^{20}$. Then $t_e-t_0=O(LJ)$ and $t_e=O(W)$.
The clock, strip and grid are deterministic. The events just constructed concern scores only. The estimates on the actual $t_j$ then follow pathwise on intersection with the comparison events.
The grid has $O(1+W)$ cells. Even $k^{-.2}$ is $o(\lambda^{123})$, so the three allowances above absorb this error down to the floor. All cells with inverse near the upper strip edge may be intersected with the strip. For cumulative estimates below the count range use the upper bound at $u=\lambda^{40}$. For local estimates there retain $u_+$ in the grid bounds. Include the grid points bracketing the floor and the deadline and use monotonicity between consecutive points.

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
The initial mass is below the success level. The initial estimates give strict inequalities for sufficiently large $K_0,K_1$, using $l\le\sqrt2 J_0$ and the sampling estimates below.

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
The errors fit since $\sqrt k J_0+k\alpha+\sqrt k=o(kF^2)$. In the mean equation the terms involving the background in the higher kernel cost at most $C\sqrt{k}\,k^{-.27}$ by Cauchy-Schwarz, using the second and sixth sums in either order. Thus the inward scalar derivatives in Ptl under “Closing the scalar tests” apply to all its common faces. They use just the displayed trace and mean equations, $(d-k)c_o=O(kq)$, $q=o(F^2)$ and the half log errors $o(F)$. In particular at the upper mean face the bracket exceeds $3kF$ and at the lower it is negative since $\delta/4<.036$.

As $|p_z|\le C(1+K_1)(1+W)/\sqrt k$, the covariance test following Ptl (19) gives at a largest eigenvalue $\Lambda=K_0$ a half derivative at most $(1-\Lambda)\Lambda+C\sqrt\Lambda+o(1)$ with absolute $C$. Choose $K_0$ large. Then $|\mathcal F|\le C(K_0)\sqrt k$ by the bounded even fields and velocity operator norms, so the odd equation excludes contact for sufficiently large $K_1$. Bounded log speeds exclude the omission face by $W=o(D_m)$.

The norm $\|Z^T(I-P_T)\|$ is $O(k^{-.26})$. Indeed for
fixed unit $v$ perpendicular to teachers, test
$|Z^Tv|^2+(v^T Q_{\rm lin})^2/4$.
In the half derivative the common odd term combines with
$Q_{\rm lin}'=4\omega$ to give
$-(v^T\omega)v^T(p_z-Q_{\rm lin})=-\mu^2(v^T\omega)^2$.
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
Ptl (28) gives $b_j\gtrsim R_0/(1+t)$.
Indeed for hit time $s$ put $P_j(t)=R_0(t)\exp(\int_s^t\zeta_j)$ with $\zeta_j=O(k^{-.1})$ the error in the log ratio above. Then
$$
 b_j(t)=\frac{a_j(t)^{1/g}P_j(t)}
 {a_j(s)^{1/g}P_j(s)/b_j(s)+(2\delta/g)\int_s^t a_j(w)^{1/g}P_j(w)\,dw}.
$$
The denominator is $O(1+t)$ since $R_0\le2$ and $Wk^{-.1}=o(1)$. Before the hit use $b_j\ge.8$ directly.
By the trace formula the geometric mean of the $b_j$ is
comparable to $R_0^{(g/\delta)(1+1/(2k))}$, since
$W(q+k^{.01}/\sqrt k)=o(1)$. Thus $R_0^{(1+g/(2k))/\delta}\gtrsim(1+t)^{-1}$, so $R_0\gtrsim(1+t)^{-\delta}$
and the provisional face is excluded.

A group hit means first reaching $.1$ and its time is $t_j+O(1)$ whenever reached. While unhit a group has $t_j\ge t-O(1)$ and $a_j\le C\exp(2\delta(t-t_j))$.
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

Since $p+|d_s|^2=M/k$, the following bounds ensure $p>0$ from $t_0$ onwards. On this interval put $n=f/\sqrt p$, $N=nn^T$, $Q=I-N$.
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
Here $\phi=\sum E_j b_j/\sum b_j$. We give the range checks for the uses of Wave (3) to (5) and (16). The stops imply $\sum b_j\ge\varepsilon k/2$ by trace. Since $E_j\ge-CH$ by (2) and the negative part of $Y_j$ is $O(F)$, the trace also gives $\sum |E_j|\le CkH$. Thus $|\phi|=O_\varepsilon(H)$. For (5) the centred diagonal numerator in the proof there has normalized second moment $O(1/k+q^2)$ by permutation of the teacher squares and the pointwise complement estimate. Testing the fourth tensor costs $O(k)$ on an exponentially small error and division by $|A_fy_i|^2$ costs $O(W^{10})$. The resulting root error, the $O(J_0/\sqrt k)$ comparison and the higher velocity bounds are $o(k^{-.07})$. The replacement by $\phi$ concerns only the background scalar quadratic term. For clarity, the common left operator acts on $Zs=p_z/\sqrt k$ and the common half log term $\ell$ also multiplies $Zs$. Both are negligible. After removing them the background scalar contribution is $-\phi\mathsf P Z_{\rm bg}s_{\rm bg}$ with $\mathsf P Z_{\rm bg}s_{\rm bg}=-(A+D)f-Vd_s+O(k^{-.4})$. The two group contributions before adding this multiple are
$$
 (\delta AY-D\mathcal C)f+(A+D)(\delta Y-E)f+
 V[(\delta-c)Y_L-E_L]d_s .
$$
Using $\mathcal C=bI-\delta Y$ gives the main terms of (5). The resulting approximation to $\mathsf P\mathcal F/\sqrt k$ has derivative $O_\varepsilon(1)$ by (3), the bounded log speeds and $|\phi'|=O_\varepsilon(1)$. In the fast equation for $\Omega$ the lag is therefore $O_\varepsilon(1/k)$ with negligible initial error by the reset estimates, and $3C_z$ costs $O(1/k)$. This proves (5) with the stated power. The proof uses no derivative of a remainder.

We also need the covariance constraint. With $W_g=A+D$,
$$
 I+E+R\succeq W_g(I+(p/h)N)W_g^T+
 (V+W_g f d_s^T/h)(V+W_g f d_s^T/h)^T-O(k^{-.3})I.             \tag{16}
$$
Indeed $Zs=p_z/\sqrt k$ and projecting the other labels
onto their radii adds at least the square of
$W_g f+Vd_s$ divided by $h-|d_s|^2+O(1/k)$ up to negligible
error. In fact $h-|d_s|^2=1-M/k\ge\varepsilon$ and $|Zs|=O((1+W)/k)$. Completing the square gives the right multiplier $I+d_s d_s^T/(h-|d_s|^2)\succeq I$ on the shifted $V$.

All these estimates hold through first basic contact without further operator assumptions. In particular the covariance test uses the odd stop at fixed $K_1$ only in a term vanishing as $k$ grows. One first fixes $K_0$, then $K_1$. The upper covariance bound can be taken absolute. In the operator arguments $\|V\|$ is also bounded directly by $I+E+R\succeq VV^T$.

## Refined counts and age bounds

Use $i$ and $j$ as axis indices in teacher space. Set $\mathrm{age}_i$ equal to elapsed time since the hit, zero before the hit, and $B_i=(1+\mathrm{age}_i)^{-1}$. On $[t_0,t_e]$ truncated at the endpoint put $m_i=\sqrt{a_i/(kp)}$. Then $|n_i|\le m_i$ and $\sum m_i^2=O(1)$. The early interval runs from $t_0$ to first $p=p_0$. The late interval starts there. On continuation from $t_0$ the cumulative estimates and persistence give $10^{-6}u\le p\le100u$ from $t_0$ to $t_*$ as quantified below. Thus the switch occurs at $-100\le(t-t_*)/L\le0$ on continuation that far. The earlier unsigned interval ends at $t_0$.

Weight each axis by the fraction outside its winning row. In every unit prediction cell from time zero through $t_e+L$ the sum of these weights divided by $k$ is $O_\varepsilon(u_+^2\lambda^2)$, with absolute constant up to $t_*$ and for the next $L$ units.
To see this take the gap in score in bins $[j\lambda,(j+1)\lambda]$
for $0\le j\le\lfloor C_*J\rfloor$, intersecting with the specified neighbourhood. When at most two scores are close, the top
prediction has error $O(1)$ and the mass ratio of the runner-up
is $\le C e^{-c j}$ by (1). The fraction outside these two scores costs
$O(\lambda^{100})$ by the bin sum for the chosen $C_*$.
Count ordered hits with top score in the specified $O(\lambda)$
interval and a second within $(j+1)\lambda$ using the two
nested intervals (success means at least one in the first
and at least two in the enlarged interval). This costs
$C_\varepsilon u_+^2(j+1)\lambda^2+k^{-.2}$ by the count proof in Wave,
including its conditional monotonicity argument. Three or more
close scores cost $C_\varepsilon u_+^3\lambda^3 J^3+k^{-.2}$.
The weighted sum gives the claim, also for the dispersion
fraction $1-(\sum_{i\in j}\sigma_i r_i/a_j)^2$ with the signs of Wave,
by within-group persistence. The grid covers the earlier part of the strip with the same upper constants. In the first $L$ units after $t_*$ the intensity increases by at most a fixed factor. For later cells up to $t_e+L$ use a tolerance-dependent factor.
For the estimates up to $t_e$, predictions beyond $t_e+L$ enter only with exponential prehit decay. In particular
$|d_s|^2=O_\varepsilon(\lambda)$ at late times (sum using
the factor $u$ on earlier intervals, as in (4)).
In detail the sign variance is at most four times the fraction outside the winner at any time. The log ratio errors within a group sum to $O(Wk^{-.1})=o(1)$, so an upper bound on this fraction persists with factor two. Enlarging the grid by the gap index costs $O((1+W)(1+J)k^{-.6})=o(1)$ in failure probability. The separated error $\lambda^{200}$ is smaller than the weighted allowance even at the floor. Thus also $|d_s|^2\le C p\lambda$ early by the summation for (4).

Set $\rho=\lambda+\sqrt u H$ early. Here and below $C$ in early estimates can be taken absolute for sufficiently large $k$.
In the early argument (2) holds with $H$ replaced by
$\lambda+u H$, hence also by $\rho$. In its proof sum the
inverse ages using the unit counts $C u(t)\lambda$ up to age
$L$, and bound older contributions by $\lambda$. When the endpoint precedes $t_*$ use only cells up to $t_*+L$ for prehit sums, since all later contributions are $O(e^{-c'L})$. The previous tail and $F$ fit in $\lambda$. This change works in the running
supremum argument since the majorant is nondecreasing. In
particular $|\phi|\le C\rho$ by the trace and the same sum.
Moreover
$$
 |p'|\le C p\rho,\qquad
 |n'_i|\le C m_i(B_i+\rho).
                                                               \tag{C}
$$
In fact after a hit $|a'_i|\le C(B_i^2+\rho)$. Differentiate
$gY_i-b_i$, using $|b_i'|\le C(B_i^2+\rho)$, and integrate
with damping $2ga_i\ge .2g$ and additive error $O(\rho)$
besides $-b_i'$. Before hits use $|a_i'|\le C a_i$.
Sum the squared inverse ages, and use the within-group speed
error for the signed fractions, to obtain (C). Thus (4) and
the following moment estimates hold. We use
$\sum m_i^2 B_i\le C H$ and $\sum m_i^2 B_i^2\le C\lambda$.
In particular $pH\le C\rho$.
To see the prehit part of (C), the group log speeds are bounded and
$f_i=\sqrt{a_i/k}\sum_{l\in i}\sigma_l r_l/a_i$. The derivative of the signed average is $O(k^{-.1})$ even when the average vanishes. The total prehit mass divided by $kp$ is $O(\lambda)$ by summing future cells with exponential decay. For $\phi$ use $|E_i|\le C(a_i+\rho)$ before hits and $\sum b_i\gtrsim k$ early. For a lower age bound use Ptl (28) on ages at most a small constant times $1/\rho$, as detailed below.

At late times put $\sigma=(t-t_*)/L$. There is an
absolute $C_0$ such that with $U=H e^{-\max(0,\sigma)/10}$
we have
$$
 |\ell|\le C_0 U,\quad
 E_i\ge .11a_iY_i-C_0 U,\quad
 |Y_i|\le C_0(B_i+U),\quad Y_i\ge c_1 B_i-C_0 U.                \tag{D}
$$
Here and in late estimates $\sigma$ stays in a fixed compact
interval depending on the tolerance. To verify the absolute
constant, the single-interval counts for $\sigma\ge0$ can use
$C\lambda e^{-\sigma/5}$ in fractions. Indeed for $\sigma$ in
a fixed compact the score offset is $-2\sigma/3+o(1)$.
A leading score attaining the maximum in the $O(\lambda)$ interval must be accompanied
by no higher leading hit above its top edge. This gives
$C\lambda e^{2\sigma/3}\exp(-c e^{2\sigma/3})$ by independence
of labels and the density and leading-tail estimates of Wave.
Triple exceptions cost $o_\varepsilon(\lambda)$.
This estimate only uses ordinary single cells after removing triple exceptions by the larger grid. For concentration take differences of cumulative hit counts
at the edges, with the same Chebyshev allowance. The argument
applies on the relative grid since the common shift cancels.
Thus $\sum a_i B_i/k\le C U$ using the last $L$ units,
older ages costing $O(\lambda)$ and future hits weighted
exponentially. In the proof of (2) take the running supremum
of $(-\ell)_+/U$ (extend $U=H$ earlier). The convolution for
$Y_i$ after hitting has kernel $2a_i(s)\exp(-\int_s^t 2ga_i)$
of mass at most $1/g$ and bounded first exponential moment
at a small absolute rate. The ratio $U(s)/U(t)\le e^{\lambda(t-s)/10}$ changes this bound by $O(\lambda)$.
The scalar mean convolution has the same property by its
order-$k$ damping. Hence the absorption coefficient is still
$\delta/g+o(1)$. The $E_i$ lower comparison uses order-one
damping and the same ratio. The reciprocal lower bound for
$b_i$ on ages up to $1/U(t)$ uses $U(s)\le 2U(t)$ on that
interval for large $k$ at fixed tolerance. This proves (D).
For clarity the running supremum argument for (D) applies from time zero with $U=H$ before $t_*$. On that earlier interval the count estimates up to $t_*+L$ and the prehit tail give $\sum a_iB_i/k\le CH$ with an absolute constant. In particular no constant depending on the deadline is needed for the initial value of this supremum.
The scalar $U$ here and in the operator estimates is distinct from the array in the reference tests. In the late interval $p$ has an absolute positive lower bound by (4) and the cumulative counts. All constants for normalized unit counts can depend on $\varepsilon$ there. In (D) the $O(\lambda)$ cost for older ages is absorbed with an absolute multiplier since $\lambda/U=o_\varepsilon(1)$. In both ranges we also have $|E_i|\le C(B_i+\rho)$ or $C(B_i+U)$ respectively by the scalar faces.

## A matrix evolution estimate

In this section and the comparison arguments write $C$ in matrix products for $\mathcal C=bI-\delta Y$. The coefficient of $Y_L$ in the dispersion equation and of $VY_LV^T$ in the covariance equation is always $c=b-\delta$ in magnitude. In generic lower bounds and decay estimates $c$ denotes a positive constant which can vary between occurrences.

$\lambda=1/L$, $J=\log L$, $H=\lambda J$. In the early part of
the wave set
$$
 \rho=\lambda+\sqrt u H,\qquad r=K\rho,
$$
where $u$ is the nondecreasing clock fraction defined above and $K$ is
as specified above. Write $m_i=\sqrt{a_i/(kp)}$
and use axis indices in this section. We use $p\asymp u$ and
$|\log u(t)-\log u(s)|\le C\lambda |t-s|$.
A localized vector means a vector bounded coordinatewise by
$$
 C m_i (B_i+\rho),\qquad
 B_i=1\text{ before the hit},\quad B_i=(1+\text{age}_i)^{-1}
 \text{ afterwards}.
$$
The clock counts give the bin bounds below. We have
$|Y_i|\le C(B_i+\rho)$, $Y_i\ge c_1 B_i-C\rho$,
$E_i\ge-C\rho$ with $c_1>0$. Constants here are independent of $K$.
For unhit axes the prehit exponential estimate is understood in all
uses of the counts. In particular at time $t$ the squared $m_i$ sum
in a dyadic bin of $1+\text{age}$ of scale $a$ is at most
$C\min(1,\lambda a)$, including all unhit axes in the first bin.
For hits earlier than the count range one can use the same bounds
by extending the grid down to $u=\lambda^{40}$ as above and
charging the earlier cumulative fraction $O(\lambda^{40})$ to
each bin ($p\gtrsim\lambda^{20}$). Also $m_i(s)\le C e^{C\lambda(t-s)}m_i(t)$ for $s\le t$ by persistence and
prehit growth.

Consider a pair of matrices $M_R=M_R^T,M_D$ with zero data, evolving
by the following operator plus forcing
$$
 \begin{aligned}
 M_R'&=-2M_R-2EM_R-2M_RE-M_D H_d-H_d M_D^T-rM_R,\\
 M_D'&=-E M_D-M_D C-M_R A-rM_D .
 \end{aligned}                                                    \tag{A}
$$
For a forcing which at each time is a bounded sum of outer products of two localized vectors, or
of one localized vector and an arbitrary vector of norm $O(r)$,
in either equation, with time-uniform envelope constants, the solution satisfies
$$
 \|M_R\|+\|M_D\|\le C(\lambda+\sqrt{\lambda r}+\rho).
                                                                    \tag{B}
$$
All norms here are operator norms. The constants are uniform for
large $K$. In the second type one may take any fixed constant
in the $O(r)$ bound, with linear dependence.

The forcing in the first equation is symmetric, allowing a product together with its transpose. Suppress the prefix $M$ in the entry calculation. The triple at $(i,j)$, in order $R_{ij},D_{ji},D_{ij}$,
has energy weights $1,b,b$. In the half energy derivative the first cross coefficient is $-2\sqrt{a_i} C_{ii}$ and the damping on $D_{ji}^2$ is $b(C_{ii}+E_j+r)$. The second pair has $i,j$ exchanged. Thus completion costs at most $1-Y_i+O(\rho)$ and $1-Y_j+O(\rho)$ on
the first component respectively, since $C_{ii}\le b+O(F)$ and
$C_{ii}\ge b-\delta$. Reserving a small fraction of order
$(Y_i)_++(Y_j)_+$ of each square still gives propagator bound
$$
 C\exp\left(-c_2\int_s^t (B_i+B_j+r)\right).
$$
This works on the diagonal too by duplicating the last component.
Factors $e^{C\lambda(t-s)}$ are absorbed by the $r$ term.
More explicitly, with $y=(Y_i)_++(Y_j)_+$ reserve the fraction $10^{-4}y$ of each of the two $D$ damping terms. The first cost on $R_{ij}^2$ is
$$
 \frac{a_i C_{ii}^2}{(1-10^{-4}y)b(C_{ii}+E_j+r)}
 \le (1-Y_i)(1+3\cdot10^{-4}y)+O(\rho).
$$
The second interchanges $i,j$. The initial damping on $R_{ij}^2$ is $2+2E_i+2E_j+r$, so at least $.99y+r-O(\rho)$ remains. Each $D$ term also has a uniform positive damping available before reservation. In using this estimate retain half of $r$ on all three entries from the start, using $r/2$ in place of $r$ in the denominator. The lower bound $Y_i\ge c_1 B_i-C\rho$ and $r=K\rho$ then give the claimed exponent. The same calculation works with $U$ and $K'$ in the late interval.

The propagator thus bounds each output entry by the time integral of the same exponential times the absolute values of the three forcing entries, up to a constant. For a final bin of scale $a$ the integral of
$B_i(s)\exp(-c_2\int_s^t B_i)$ is bounded, and $B_i(s)\le C/a$
on the last $a/4$ units (adjust constants in the first bin).

First take two $B$ factors. Fix the endpoint $t$ and put $a_i^*=1+\mathrm{age}_i(t)$. At lag $v\ge0$ within the interval the exact inverse age and its damping factor are
$$
 B_i(t-v)=1/\max(1,a_i^*-v),\qquad
 e^{-\gamma\int_{t-v}^t B_i}
 =\left(\frac{\max(1,a_i^*-v)}{a_i^*}\right)^\gamma
   e^{-\gamma(v-a_i^*+1)_+}.
$$
These include axes still unhit at $t$. Absorb the past comparisons of $m_i$ and $m_j$ in the $r$ damping and bound the output entry by $C m_i(t)m_j(t)$ times
$$
 \int_0^{t-t_0} B_i(t-v)B_j(t-v)
   \exp\left(-c_2\int_{t-v}^t (B_i+B_j)\right)\,dv .
$$
For a later start shorten the integral. Order the two final ages as $A_1\le A_2$ and set $d_0=1+A_2-A_1$. Up to $v=A_1-1$ the older inverse age is at most $1/d_0$ and the younger integrates against its damping at cost $1/c_2$. For the excess lag $w=v-A_1+1\ge0$, the younger damping includes $e^{-c_2 w}$. Up to $w=d_0/2$ the older inverse age is at most $2/d_0$ and thereafter the exponential tail costs $O(1/d_0)$. Thus the entire integral is $O(1/d_0)$.

Partition the final $a_i^*$ into dyadic intervals $[a,2a)$. For two scales $a\le d'$ with $d'>8a$ we have $d_0\gtrsim d'$. By the squared bin masses even the Frobenius norm of this block is at most $C\lambda\sqrt{a/d'}$. For $d'\le8a$ use instead
$$
 C d_0^{-1}(d_0/d')^{c_3},\qquad 0<c_3<\min(c_2/2,1/2).
$$
Indeed $A_1\ge d'/8$. On $\max(1,A_1-v)\le2d_0$ take the power $c_3$ from the younger damping, retaining the preceding integral bound with $c_2-c_3$. Where $A_1-v$ is of dyadic size $z>2d_0$, the length is at most $2z$, the product of inverse ages at most $C/z^2$, and the damping at most $C(z/d')^{c_3}$. Summing gives the displayed bound.

The squared $m_i(t)$ mass per unit age interval is $O(\lambda)$, including the unhit axes at zero. For fixed $i$, each unit interval of $d_0$ corresponds to at most two such age intervals for $j$. Schur's test with positive weights $m_i(t)$ now gives $C\lambda$ on comparable blocks. A second Schur test over dyadic blocks proves the two-factor bound.

For one $B$ and a vector of norm $O(r)$, use Frobenius norm.
By Cauchy-Schwarz in time separately for each localized coordinate
$i$, first taking the Euclidean norm over the other index under the integral, we obtain the following squared Frobenius bound. For a transposed contribution interchange the roles of row and column. The integral of the damped $B_i$ is bounded, so the squared cost is at most
$$
 C\sum_i m_i(t)^2\int^t B_i(s)e^{-c_4\int_s^t(B_i+r)} r(s)^2\,ds.
$$
Write $R_*=r(t)$. In the last $1/\lambda$ time units $r(s)\asymp R_*$
and earlier $r(s)\le R_*$. More generally
$\int_{t-z}^t r\ge e^{-2}R_*\min(z,1/\lambda)/2+K\lambda z/2$ for lags inside the interval. Use half the integral on the last $\min(z,1/\lambda)$ units and $\rho\ge\lambda$ on the other half.
For bins $a\le 1/R_*$ use the bounded integral, costing
$C\lambda R_*$ in total. For larger bins on the last $a/4$ units
use Minkowski's inequality in Frobenius norm. The bound is
$$
 C(\lambda a)^{1/2} a^{-1}
 \int_{t-a/4}^t r(s)e^{-c_4\int_s^t r}\,ds
 \le C\sqrt{\lambda/a}.
$$
Integrals are truncated at the start of the evolution. The sum over these scales is $O(\sqrt{\lambda R_*})$. Using the squared estimate on this portion would give $C\lambda R_*$ per bin before summation. On the earlier portion the squared cost per bin is at most
$$
 C\lambda a R_*^2
 \exp(-c R_*\min(a,1/\lambda)-c K\lambda a).
$$
For $a\le1/\lambda$ sum the dyadic sequence $a R_* e^{-c a R_*}$. For $a>1/\lambda$ bound $(R_*/\lambda)e^{-cR_*/\lambda}$ uniformly and sum $\lambda a e^{-cK\lambda a}$. This gives $C\lambda R_*$ altogether.
Finally a $\rho m_i$ factor
has norm $O(\rho)$, so it can play the arbitrary role. With no
$B$ factors and one $\rho m_i$ use the entrywise propagator and
Frobenius integration at cost $C\rho(t)$, since $\rho(s)\le\rho(t)$ and $\int^t r(s)e^{-c_4\int_s^t r}\,ds\le 1/c_4$.
This proves (B).
The propagator arguments apply to transposed inputs too, since the two orders couple only within the triple. In the first Schur test the row sum divided by its weight is bounded by
$C\lambda (d')^{-c_3}\sum_{l\le 4d'}(1+l)^{c_3-1}\le C'\lambda$,
and the column sum obeys the same bound. The second test acts on the Euclidean norms of the restrictions of the tested vector to each bin. It sums the geometric factor $2^{-|j-l|/2}$ outside a fixed band of bin indices. These estimates are independent of the number of bins.

## Comparison equations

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
The left side increases and the right side decreases, with the endpoint inequalities in opposite directions. The root is unique and smooth, and $\tau=p/(2+b)+O(p^2)$ at zero. Thus $\tau\asymp_\varepsilon\nu\asymp_\varepsilon p$ (with absolute constants for $p\le p_0$) and
$$
 \nu x=bh\tau,\qquad \nu(1+\nu)=bx\tau .
$$
Write $\mathcal A$ for the homogeneous operator in the following system, and denote the inhomogeneous vector by $F^{(7)}$. Here $\mathscr D$ means differentiation, with additional scalar damping specified separately.
$$
\begin{aligned}
 \mathscr D v&=-2(I+E+\nu I)v-H_d z-b(2x-1)q_s
       -2\nu E n+\tau(H_d-bI)n-\nu n',\\
 \mathscr D z&=-(\mathcal C+\nu I)z-A v-\nu(A-I)n-\tau\delta Y n+\tau n',\\
 \mathscr D q_s&=-(E+bh I)q_s-xv+
         \tau E n-pA(2\delta Y-E)n+\tau n'.
\end{aligned} \tag{7}
$$
For the residual matrices below put $A_x=A-\tau N$, $C_x=\mathcal C-bpN$, $H_x=H_d-2b\tau N$.
We use the form
$$
\begin{aligned}
 T'&=-(E+\nu N+G)T-GA_x-T C_x+L_T,\\
 G'/2&=-G-(E+\nu N)G-G(E+\nu N)-G^2
       -\mathrm{sym}(T H_x)-T\mathcal C T^T-cVY_LV^T+L_G .
\end{aligned} \tag{14}
$$
The operators in (7) and (14) are those of Wave. The errors $L_T,L_G$ will be estimated for the decompositions below. Before $t_0$ take $G=R,T=D,S_x=I$ in the contact calculation, omitting $N$ and using $a(w)=0$, $A_x=A$, $H_x=H_d$, $C_x=C$. Equation (3) then gives the requisite form with errors $o(r^2)$ including the dispersion square. The covariance constraint in this interval is the direct projection bound following (3).

## Early comparison

For the early comparison a coefficient denoted by $o(1)$ tends to
zero as $K\to\infty$ after taking a limit superior as $k\to\infty$. We use $o_k(1)$ for convergence at fixed $K$.
All the strict inequalities will therefore hold for one fixed
absolute $K$. Write $P_1=p+r$ and $d=\sqrt{\rho P_1}$ in
this comparison only. In particular $d/P_1\le 1/\sqrt K$.
Use the equilibrium $\nu,\tau,x$ of Wave. Introduce the decomposition
$$
 \begin{split}
 R&=(\nu+s_R)N+v n^T+n v^T+M_R+G,\\
 D&=(-\tau+s_D)N+q_s n^T+n z^T+M_D+T .
 \end{split}                                                     \tag{E}
$$
All auxiliary variables $s_R,s_D,v,q_s,z,M_R,M_D$ start at zero.
We give algebraic rules for their ODEs to avoid any projection
of an error onto an ill-conditioned moving basis. The vectors
need not be perpendicular to $n$.

Use (3) in full derivative form, retaining the factors of two in the $R$ equation and replacing $-\Omega f^T$ by
$$
 bpDN-p(A+D)J_d N,\qquad J_d=2\delta Y-E+\phi I.
$$
Keep the omitted dispersion and tracking terms in the residual. In particular the dispersion term in $D'$ is
$-V[(\delta-c)Y_L-E_L+\phi I]d_s f^T$.
Write the bare linear action as $\mathscr L$, the right side of (A) with $r=0$. The remaining products to expand in $R',D'$ are respectively
$$
 2\ell R-2R^2-2D\mathcal C D^T,\qquad
 \ell D-RD+bpDN-p(A+D)J_dN .
$$
Keep $-2cVY_LV^T$ separately in $R'$.
Expand by distributivity, subtracting derivatives of the explicit
base and of the $n$ factors on the left. The following rules
specify the split. Write $W_v$ for either vector matrix in (E)
only in these rules, and $Z_1$ for $G$ or $T$.

1. Keep the two residual equations (14) with their displayed
linear and quadratic terms in $G,T$, including the dispersion
square. Equivalently linearize against the base $\nu N,-\tau N$
using $Cn=bn$ in the middle factor of the quadratic $DCD^T$,
and omit $\ell$ and $J_d$ in this linearization. Keep all
products solely of residuals. Use (A) without its artificial
damping for the bare diagonal linear action on $M$.
2. On scalar and vector matrices the bare linear action and
linearization against the base use $An=n, En=0, Cn=bn, H_dn=bn$ whenever a diagonal acts on $n$, keeping the actual
diagonals on vector slots. Ignore $\ell,J_d$ in this step.
Send the scalar action to the scalar equations. For the vector
action send the terms with a free vector to its equation and
the contractions leaving $N$ to the scalars. Thus the principal
vector operator is the homogeneous operator in (7),
and the scalar one is
$$
 s_R'=-2(1+2\nu)s_R-2b(2x-1)s_D,\qquad
 s_D'=-(\nu+bh)s_D-xs_R .                                     \tag{F}
$$
The two constant coefficients, for $R'/2,D'$ respectively, are $-\nu(1+\nu)+bx\tau$ and $bh\tau-\nu x$, both zero. For example $-2R^2$ contributes $-2\nu v$ to the vector equation after the free $N$ terms have been removed. The term $-2DCD^T$ restores $2b\tau q_s$ to the coefficient $-b q_s$, and $-RD$ restores $\tau v$ to $-v$ in the equation for $q_s$. The remaining contractions from these linearized products have a base factor $O(p)$.
3. For the remaining terms made only from base, scalars and
vectors, include all deviations from the preceding substitutions,
the $\ell,J_d$ terms, the explicit derivatives and the remaining
quadratics. Expand $An=n+(A-I)n$ and likewise for the other
diagonals on free $n$ slots. A term with two free $n$ slots
goes to the scalars, with one to the vectors and with none
to (A). Use the symmetric pair of terms in $R'$ for the
single vector equation. For example $v(n')^T$ goes to (A),
$s_R n'n^T$ to the vectors, and $pD J_d N$ with $D=n z^T$
to the scalars, with the signs from the expansion.
4. Send all products of $M$ with the base to the vectors
(they have a free $n$), including $bp M_D N$. Leave $-p M_D J_d N$ in the residual. Send products
of $W_v$ with $M$ or $Z_1$ having a free first-list vector
to (A), using the two lists specified below.
All other terms go to the residual. In particular products
of the scalar corrections with $M,Z_1$ go to the residual.
5. Add damping $-r$ to each auxiliary equation, as in (A),
with the opposite compensation in the residual. Thus each auxiliary summand in (E) contributes $+r$ times itself to the corresponding full residual derivative. Divide by two for the second line of (14).

In these rules a free vector is the uncontracted column or
row of an outer product. Here $M$ in the rules denotes either auxiliary matrix, distinct from total assigned mass. The only nonlinear matrix
products before expansion are $R^2,DCD^T,RD$ and the linear
right products with $N,J_d N$. For example for a first-list $v$, the two products
of $v n^T+n v^T$ with $G$ give terms $v(Gn)^T$ and its
transpose for (A), and $n(Gv)^T$ and its transpose for the
residual. These rules define locally Lipschitz equations
in the auxiliary unknowns along the given flow.

Use the small-$p$ contacts of Wave
$$
 \|G\|\le r,\qquad \|T S_x\|\le d_r=r/(b-r)+.01r^2,\qquad
 S_x=I-.68pN.                                                   \tag{G}
$$
In addition we claim
$$
 |s_R|+|s_D|+|v|+|q_s|+|z|\le C d,\qquad
 \|M_R\|+\|M_D\|\le C\sqrt{\rho r}.                             \tag{H}
$$
Each vector is the sum of a localized vector and one of norm
$O(\sqrt{\rho r})$.

Here are detailed closure estimates for (H). Both homogeneous
operators with damping have propagator bounded by
$C\exp(-c\int P_1)$, with the extra $B_i$ in the exponent
for the vector triple. For the triple use the completion after
Wave (8) with $w_0=b$, $O(\rho)$ in place of $O(H)$, and
$1-(3/(2+b)-1)p+O(p^2+\rho)$ for the second cost. For
(F) use weights $1,2b$, with twice this second cost against
$2(1+2\nu)$. For the triple the first completion costs at most $1-Y_i+O(F)$. Reserving $10^{-4}(p+(Y_i)_+)$ of the two damped squares leaves a deficit at least $.1p+.9(Y_i)_+-O(\rho)$ on the first entry. The scalar pair uses the reservation $10^{-4}p$. Keep half of the artificial damping separately and use the other half to absorb the floors and the past comparison of $m_i$. No derivatives of weights are needed.

Split the vector forcing into two lists as follows. In these
bounds let $C_s,C_v,C_M,C_e$ be the provisional constants on
scalars in units $d$, total vectors in units $d$, matrices and
the second vector list's solution in units $\sqrt{\rho r}$,
respectively. Stop the norms in these four bounds as well as (G). The first list is bounded coordinatewise by
$$
 C P_1 m_i(B_i+\rho).
$$
It consists of the free diagonal deviations and $n'$ acting
on base or scalar coefficients, including the $p A J_d n$
term. The constant here is independent of the provisional
bounds for sufficiently large $K$, since $C_s d\le P_1$.
Its solution is bounded by
$C m_i(t)\min(P_1(t),B_i(t)+\rho(t))$. Indeed for the first
bound use $P_1(s)\le C P_1(t)$ and integrate against $B_i+\rho$ as in (A). For the second
use the last half age or last $1/\lambda$ units, whichever
is shorter, where $P_1$ stays comparable and $B_i+\rho$
is at most a constant times its endpoint value. The earlier
piece has the first bound times $C\exp(-cP_1(t) \min(\text{age}/2,1/\lambda))$, sufficient since
$\rho\ge\lambda$. In detail, for age at least one, $P_1(t)e^{-cP_1(t)l}\le C/l$ at $l=\min(\mathrm{age}/2,1/\lambda)$, and $1/l\le C(B_i(t)+\lambda)$. For shorter ages the first bound suffices, as it does for unhit axes.
The norm is $O(\sqrt{\rho P_1})$. Sum
$\min(P_1,1/a)^2 C\lambda a$ over dyadic bins, giving
$O(\lambda P_1)$, and use $\rho^2\le\rho P_1$.

More explicitly the first forcing in the order
$v,z,q_s$ is given below with $r_b=\nu+s_R$ and
$d_b=-\tau+s_D$.
$$
 \begin{split}
 &-2r_b E n-d_b(H_d-bI)n-r_b n',\\
 &-r_b(A-I)n-d_b(C-bI)n-d_b n',\\
 &-d_b E n-pA J_d n-d_b n'.
 \end{split}
$$
In this convention keep $A J_d n$ together, without splitting
off its $\phi n$ component. All three are read from the
full derivatives. The second list contains the remaining
single-vector forcing after the principal operator. Its norm is at most
$$
 C C_M p\sqrt{\rho r}
 + C(1+C_s+C_v)^2 \rho P_1 .                                    \tag{I}
$$
Indeed the $M$ products have the first bound. Terms with
two scalar or vector increments cost at most a constant times
$d^2$ with the indicated constants. Linear free-vector
terms from the base were included in the homogeneous operator.
A contracted diagonal error $n^T(C-bI)n$ costs $O(H)$
times a base coefficient $O(p)$, and similarly for $J_d$
with its prefactor $p$. Their product with a vector fits
(I) by $pH\le C\rho$. Terms with $\ell$ also fit.
This accounts for all terms with one free $n$, since a deviation
on the other free $n$ of a vector matrix leaves no
free $n$. Integrating (I) costs
$C C_M\sqrt{\rho r}+C(1+C_s+C_v)^2\rho$ by past comparability. Indeed $P_1(s)\le C P_1(t)$ for $s\le t$, and $\int^t P_1(s)\exp(-c\int_s^t P_1)\,ds\le 1/c$.
The forcing of (F) is bounded by
$$
 C p C_v d+C(1+C_s+C_v)^2\rho P_1 .
$$
Here linear contractions with the base cost $C p C_v d$,
including $p z^T J_d n$, the bare diagonal linear action
does not contract a vector, and derivatives of the base
cost $O(p\rho)$ by (C). The base product with $J_d$ costs
$O(p^2 H)$ and the same bound applies to the middle $C-bI$
in the base square. This proves the claimed scalar bound
with constant $C C_v+C(1+C_s+C_v)^2/\sqrt K$.

Finally the forcing of (A) consists of vector products with
$n'$ or free diagonal deviations on $n$, products of two
vectors and products of a vector with an arbitrary vector
of norm $O(r)$ from $M,G,T$. Bounded diagonal factors are
allowed. Use (B) on every term containing a localized factor.
The products without a localized factor, before applying rule 4, have norm at most
$C(C_e^2\rho r+C_e r\sqrt{\rho r})$.
The $C_e r\sqrt{\rho r}$ terms from second-list vectors times $M,Z_1$ belong to the residual by rule 4 and are small compared with $r^2$. The
two lists are separate ODE variables with the same homogeneous
operator, so this prescription is unambiguous. The remaining
$C C_e^2\rho r$ terms cost $C C_e^2\rho$ by the entrywise
propagator in Frobenius norm (they are outer products).
Consequently choose $C_M$ first above twice the absolute
constant from (B) with second-list norms and matrix norms
bounded by $r$, then $C_e$ above twice the first constant
times $C_M$ in the integrated (I), then $C_v$ for both
lists, then $C_s$, finally $K$ large. This strictly improves
all four tests. These estimates also show that (E) gives
$R\succeq-C r I$ by completing the square with $\nu N$
when $p\ge r$ and using $d\le\sqrt{2\rho r}$ otherwise.
In fact the constant may be taken to be 3. For $p\ge r$, $\nu\ge .1p$ and $|s_R|/p\le 2C_s/\sqrt K$. The loss from the cross terms is at most $|v|^2/(\nu+s_R)\le 40C_v^2\rho$. For $p<r$ use the norm bound $|s_R|+2|v|\le (C_s+2C_v)\sqrt{2/K}\,r$. In both cases $\|M_R\|\le C_M r/\sqrt K$ and $\|G\|\le r$.

## Dispersion on recent lines

We give the argument in a form also used after the switch.
The late contact scale will be $r=K' U$ with fixed $K'$ large,
so $r\asymp_\varepsilon H$ there. In either interval use
$$
 R=\gamma N+w n^T+n w^T+Z_2,\qquad
 \gamma\ge c' p-Cr,\quad |\gamma|\le C(p+r),\quad
 \|Z_2\|\le Cr .
$$
In the early interval $w=v$. In the late one the bounds
specified below give the same decomposition. We need
$w$ localized plus $O(r)$, $|w|\le C(p+r)$,
$R\succeq-CrI$ and
$$
 \Omega/\sqrt p=\xi_1 n+w_1,\qquad |\xi_1|\le C(p+r),
 \qquad w_1\text{ localized plus }O(r).
                                                               \tag{J}
$$
For the late version localized means $C_\varepsilon m_i (B_i+H)$ and constants may depend on the tolerance. For
the early version (J) follows from (5), (E), (H) and (4).
In particular the dispersion term divided by $\sqrt p$
is bounded by $C(\lambda\sqrt J+\rho\sqrt H)$ using just
(4) and bounded $V$. For this term use the sharper pair
sum from the proof before (D), **retaining the $u_+$ factor**
for each earlier cell. The bound for the close-pair count
there has factor $u^2$, the triple count $u^3$, with the
floor $\lambda^{40}$. Summing with squared inverse ages
and prehit decay therefore gives
$|(Y_L,E_L)d_s|\le C\sqrt p(\lambda+\rho\sqrt H)$
(where the norm denotes the sum of the two norms).
The floor tail is negligible. For example in $Dn$ the terms along $n$ have coefficients bounded by $C(p+r)$ since $d\le (p+r)/\sqrt K$. In $D J_d n$ the term along $n$ uses $|n^TJ_dn|\le CH$, and the $q_s$ term has the same scalar multiplier. The other free vector $A J_d n$ is localized. This gives (J) also when
$r\asymp K\lambda$. In early estimates below all constants
are independent of $K$ once sufficiently large.

Use $\kappa=10^{-8}$. For endpoint columns with
$cY_j>\kappa r$ the age is at most $C_\kappa/r$ by (D)
or its early version for sufficiently large scale constants.
Use dyadic bins as in Wave (12), including future axes at scale one.
Throughout the preceding $C_\kappa(a+J)$ time units the
restricted $d_s$ has norm at most
$$
 D_a=C\lambda\sqrt{Jpa}\quad\text{early},\qquad
 D_a=C_\varepsilon\lambda\sqrt a\quad\text{late}.
$$
These are the pair counts with prehit decay, using the
refinement before (D) for the late estimate. Use the endpoint $p$ in $D_a$. Throughout the interval $p$ is comparable to that value. Early this uses $r\ge K\lambda$ and the log slope of $u$. Late the interval may cross the switch, where $r$ jumps upwards. In the estimates requiring an upper bound on past $r$, use $r(s)\le 2r(t)$ there for large $k$, since $U=H$ at the switch and $\rho\le 2H$. In the late case
the recent interval is $o_\varepsilon(L)$, hence $p$ stays
bounded below. Truncate this interval at $t_0$. Initial and operator error terms cost
$O_\kappa(\lambda^7)$ in norm exactly as in the proof of Wave (12). In fact
prior to this interval the columns have $Y_j\ge .9$ and
exponentially small mass by choosing the time multiplier large,
and the left upper rate is $O(r)$ (uniformly $o(1)$ earlier).
More explicitly, when the chosen start is after $t_0$, every prediction there is ahead by at least $(C_\kappa-2)(a+J)-O(1)$. The right rate up to that start is at most $-.9c$, while $|\Omega|$ is bounded, so the exponential bound on the restricted $d_s$ integrates to $O(\lambda^8)$ for large enough multiplier, plus negligible operator errors. At $t_0$ use the unsigned estimate $O(W\lambda^{10})$. Through the chosen interval the homogeneous left and right propagators have product of norms at most $\exp(Cr(t)C_\kappa(a+J))$ with the endpoint value of $r$, up to fixed ratio constants. This bounds both initial and integrated operator errors. No Frobenius estimate is used for these errors.

For the forced part with zero initial data write $V_b=n X+U_b$
without imposing orthogonality. In the equation (3) for
this part assign to $X'$ the terms
$$
 -\gamma X-\gamma n^TU_b-w^T(nX+U_b)
 -c X Y_L-\sqrt p\,\xi_1\,d_{s,b}^T ,
$$
where $d_{s,b}$ is the bin restriction. Assign the remaining
terms, including $-n'X$, to $U_b'$. Since $w^T n$ is
$O(d)$ early and $o(1)$ late, the scalar rate is at most
$-c' p+Cr$ including the right rate. On any subinterval
of length $\theta/r(t)$ or less, with $\theta$ sufficiently
small and $t$ the bin endpoint, this gives
$$
 X_*\le C(|X_{\rm in}|+U_*+\sqrt{p(t)}D_a)
$$
by integration of $p+r$. Stars are suprema in Frobenius
norm on the subinterval. In the $U_b$ equation retain
$-E U_b-cU_bY_L$ as diagonal evolution. All other terms
are bounded in Frobenius norm by $Cr$ times
$D_*=X_*+U_*+\sqrt{p(t)}D_a$, or row by row by a
localized envelope times $C D_*$. Indeed these rows come
from $En,n',w,w_1$, and $Z_2,\ell$ give bounded-rate terms
of order $r$. In the late use we will have $n'$ localized.
The diagonal evolution has upper rate $Cr$ and after a hit has additional damping $c' B_i$ on row $i$, since $a_i\ge .1$ and $E_i\ge .11a_iY_i$ up to the refined floor. Here and below a late interval uses tolerance-dependent constants even on the portion just before the switch.
For an endpoint $s$ in the subinterval of elapsed length $l$,
a localized input integrates to at most
$$
 C D_* m_i(s)\{\min(1,(1+l)B_i(s))+r(t) l\}.
$$
Indeed before a hit use the prehit exponential on $m_i$. After it use the integral of the damped inverse age and
on the last half age use $B_i\le 2 B_i(s)$. Taking the
row square sum by dyadic bins costs
$C D_*(\sqrt{\lambda(1+l)}+r(t)l)$. Hence the bound for
$U_*$ is $C\|U_{\rm in}\|_F$ plus an arbitrarily small
multiple of $D_*$ by choosing $\theta$ small. Indeed $\lambda(1+l)\le\lambda+\theta/K$ early and $\lambda(1+l)\le\lambda+o_\varepsilon(1)\theta$ late. Absorb
using the $X_*$ inequality and iterate over a bounded
number of subintervals. Thus $X_*+U_*\le C_\kappa\sqrt p D_a$
on the full bin interval, with tolerance-dependent constants
late.

For a bin of scale $a$ in the recent range, $|Y_i|+|E_i|\le C_\kappa/a$. If $V_b$ now denotes the full restriction, $\|V_b\|\le C_\kappa\sqrt p D_a+O_\kappa(\lambda^7)$, with constants allowed to depend on tolerance late. Thus for either diagonal $D_L=Y_L,E_L$,
$$
 \left\|\sum_{\rm recent}V_b |D_{L,b}| V_b^T\right\|
 \le C_\kappa\sum_a(pD_a^2+\lambda^{14})/a .
$$
Summing $C_\kappa p D_a^2/a$ over $O(J)$ bins gives
$O_\kappa(p^2H^2)$ early and $O_{\varepsilon,\kappa} (\lambda^2 J)$ late. These are small compared with $r^2$
in the respective limits. On remaining columns $cY_j\le \kappa r$. Thus
$$
 -O(F)I\preceq cVY_LV^T\preceq
 \kappa r VV^T+o(r^2)I,\qquad
 |VY_Ld_s|+|VE_Ld_s|\le C_\kappa r\sqrt H .                    \tag{K}
$$
For the last bound take the recent list to include all unhit axes and all axes up to age $C_\kappa/r$,
using the same bin estimates on that entire list,
$|E_i|+|Y_i|\lesssim 1/a$ there, and $O_\kappa(r)$
elsewhere. On the recent list use
$|V D_L d_s|\le\|V|D_L|V^T\|^{1/2}\,\big|\,|D_L|^{1/2}d_s\big|$
with all factors restricted to that list, and on the older list use $\|V\|=O(1)$. Now apply (4). Constants can depend on tolerance
late. The $o$ early denotes the two-limit convention above.

## Precision at the early contacts

Write $a(w)=p|n^Tw|^2$ for a unit vector $w$ as in Wave.
In (14) the residual errors on a unit pair $u_1,w$ satisfy
$$
 |u_1^T L_T w|+|u_1^T L_G w|
 \le o(r)(r+a(u_1)+a(w)).                                      \tag{L}
$$
Products of $M$ with $M,G,T$, second-list products redirected
in rule 4, $\ell$ on $M,G,T$ and the compensation $rM$
cost $O(r^2/\sqrt K)$. Other compensation and products
of scalar increments or vector matrices with $M,G,T$ left in
the residual have a free $n$ and cost $Crd$ times that
projection. Use $d |n^Tw|\le \sqrt{\rho}(\sqrt{a(w)}+\sqrt r)$.
The $C-bI$ error on a base cross product and the $J_d$
product with $M,G,T$ have a free $n$ and cost
$C r p\sqrt\lambda$ times that projection by the second
age moment ($\rho=O(H)=o(\sqrt\lambda)$).
In the vector estimate of (K) retain the factor $\sqrt p$ on the right of the
vector bound early by Cauchy-Schwarz with (4). Indeed the weighted matrix square on recent columns costs $C_\kappa p^2H^2+O_\kappa(J\lambda^{14})=O_\kappa(r^2)$ including initial and operator errors. On old columns use $\|V\|=O(1)$ and $|d_s|\le C\sqrt{pH}$. The term $\phi Vd_s$ satisfies the same bound.
Thus the remaining odd term costs
$C_\kappa r p\sqrt H |n^Tw|$, sufficient by $pH\le C\rho$.
Tracking errors are negligible.

For use below, the norm inequalities for unit $w$, $z_w=w^TYw$, are
$$
 |A_x S_x w|^2\le 1-z_w-2.05 a(w)+e_w,\qquad
 |S_x^{-1}H_x w/b|^2\le |H_dw/b|^2-.1 a(w)+e_w .
$$
Here $|e_w|\le C(\sqrt{\lambda p}\sqrt{a(w)}+p\lambda)$ by the expansion following Wave (16), since each diagonal deviation on $n$ has norm $O(\sqrt\lambda)$. The numerical inequalities on the component along $n$ are checked below.

For the $TS_x$ equation the commutator with $C_x$ and
derivative of $S_x$ add at most
$$
 Crp\{\rho+\sqrt\lambda |n^Tw|+
          \sqrt{H\,w^T(Y+C\rho I)w}\}.
$$
Indeed $n',Yn$ have norm $O(\sqrt\lambda)$ and pairing
bound $C\sqrt{H\,w^T(Y+C\rho I)w}$ by (C) and the first
age moment. Indeed $B_i+\rho\le C(Y_i+C'\rho)$ for a large fixed $C'$ by the lower age bound, so weighted Cauchy-Schwarz uses $\sum m_i^2(B_i+\rho)=O(H)$. These additions have the precision of Wave (15) with floor $C\rho$,
since $p^2H\lesssim\rho$. In particular the new error has bound $o(r)(r+(z_w)_++a(w))$ by Young's inequality. Multiplying $e_w$ by $r$ gives the same precision.

At first $p=p_0$, compression on both sides by
$Q=I-N$ kills the vector and scalar terms in (E), leaving
norm at most $4r$ in both matrices. The cross blocks are
localized plus $O(H)$ after projecting, and the two scalar
deviations are $O(\sqrt\lambda)$. For the last assertion, in the forcing of (F) use the actual first-list norm
$O(\sqrt{\lambda P_1}+\rho)$ from the dyadic sum and
$O(\sqrt{\rho r})$ for the second list. The integrated
bound is $O(\sqrt{\lambda P_1}+\rho+\sqrt{\rho r})$.
Projection of the first list subtracts $O(H)n$.

## Late comparison

Take $r=K' U$ from first $p=p_0$ onwards. Take $K'$ a
large absolute constant after $K$, ensuring strict initial
slack and the small ratios $C_0 U/r$ needed below. This
switch is at $\sigma$ in an absolute compact interval,
and thereafter $p$ stays bounded below by an absolute
constant by the clock. In this part $o_\varepsilon$ refers
to $k\to\infty$ at fixed tolerance and fixed constants.
In particular $\lambda=o_\varepsilon(r)$ and $|r'|=o_\varepsilon(r^2)$
on each smooth piece. The matrix estimate (A) now holds
with the same damping conclusion by (D). For outer products
of vectors bounded by $C_\varepsilon m_i B_i$ with each
other or with $O_\varepsilon(H)$ vectors the bound is
$o_\varepsilon(H)$. The two-factor proof gives $O_\varepsilon(\lambda)$,
and the one-factor proof gives $O_\varepsilon(\sqrt{\lambda H})$
using $r\asymp_\varepsilon H$ throughout. Indeed $m_i(s)\le C_\varepsilon m_i(t)$ here, so one can majorize the forcing by a constant times $H$ and use a constant lower damping $c_\varepsilon H$ in the two bin sums.

To remove the common drift let $\bar a'=2\bar a(\ell+g(1-\bar a))$
from value 1 at time zero. We have
$$
 |1-\bar a|\le C U,\qquad
 |a_i-\bar a|+|E_i-(\bar a-1)|\le C B_i.                        \tag{M}
$$
The first estimate uses (D) with its earlier extension
and exponential damping. After a hit subtract the log
equations. The coefficient of $\log a_i-\log\bar a$ is
at most $-c<0$ by the logarithmic mean, and the forcing
is $O(b_i+k^{-.1})$. Integrate and use $b_i\lesssim B_i$
and $t_e=O(W)$. Before hits the assertion is boundedness.
Thus for each diagonal $D_0=E,A,Y,C,H_d$, $Q D_0 n$
is the projection of a vector bounded by $C m_i B_i$,
by subtracting its value at $\bar a,b_i=0$. Likewise $n'$
is the projection of such a vector, up to $O_\varepsilon(k^{-.1})$,
by subtracting the common half log speed in $f'/\sqrt p$. Explicitly,
$$
 n'=Q\operatorname{diag}\big(g(\bar a-a_i)-b_i\big)n+O_\varepsilon(k^{-.1}),
$$
since $f_i'=(\ell+gY_i-b_i)f_i+O(k^{-.1}\sqrt{a_i/k})$.
Call vectors bounded by $C_\varepsilon m_i B_i$ short
in this section. Their norms are $O_\varepsilon(\sqrt\lambda)$
and their inner products with $n$ are $O_\varepsilon(H)$.

Write the actual blocks as
$$
 \begin{split}
 R&=(\nu+s_R)N+v n^T+n v^T+Q M_R Q+G,\\
 D&=(-\tau+s_D)N+q_s n^T+n z^T+Q M_D Q+T ,
 \end{split}                                                     \tag{N}
$$
where $v=QRn,q_s=QDn,z=QD^Tn$ and $G,T$ are doubly
compressed. Start a fresh (A) at zero. Use the stops
$\|G\|\le r,\|T\|\le d_r$, $\|M_R\|+\|M_D\|\le r$
and the following auxiliary bounds, with sufficiently
large tolerance-dependent constants.
* The scalar errors and three cross vectors are $O_\varepsilon(\sqrt\lambda)$.
* The cross triple is $Q$ applied componentwise to a short
triple plus a remainder of norm $O_\varepsilon(H)$.

The latter stop is on the remainder after a specified
ODE solution below. The short bound for that solution follows
from its own diagonal propagator and the basic estimates,
independently of dispersion. These bounds imply the hypotheses of (J)
by (5), (M), (4), and $\nu\gtrsim_\varepsilon1$.
Completing the square gives $R\succeq-3rI$ for large $k$.
Thus (K) holds up to the stops. Moreover (16) gives
$|V^T n|=o_\varepsilon(1)$ by cancellation of the signed
constant and the norm bounds on deviations in (N), so
$\|VY_LV^T n\|=o_\varepsilon(H)$ by the recent/old split
in (K), using the operator bound on the recent sum and
$O_\varepsilon(H)$ on the old diagonal.

The scalar pair has principal operator (F) and forcing
$O_\varepsilon(H)$ under the stops. Here $s_R=n^TRn-\nu$ and $s_D=n^TDn+\tau$. The triple $w=(v,z,q_s)$
satisfies
$$
 Qw'=Q{\cal A}w+Q F_b+o_\varepsilon(H),                         \tag{O}
$$
where $\mathcal A$ is the homogeneous triple in (7) without
artificial damping. For $Q F_b$ take the three inhomogeneous
terms in (7) projected by $Q$. Choose their short representatives
by (M), including for products of diagonals. To check this,
multiply (3) by $n$ and $Q$ on the indicated sides.
The base products alone give exactly these projected terms,
with the moving $n$ contributing $-\nu n',\tau n',\tau n'$.
The $\phi$ deviation across the split costs
$O_\varepsilon(H\sqrt\lambda)$. Scalar testing of base
deviations uses $n^TD_0 n$ differing from the pole value
by $O_\varepsilon(H)$ and $|p'|=O_\varepsilon(H)$.
Linearizing the cross blocks gives $-2(I+E+\nu I)v -H_d z-b(2x-1)q_s$, $-(C+\nu I)z-Av$ and
$-(E+bhI)q_s-xv$, as in (7). Scalar linearization gives
(F). Any substitution of a diagonal pole value on the
$n$ side in the linearization costs $O_\varepsilon(\lambda)$
by (M) and the stops, including the $J_d$ term.
A doubly compressed unknown contributes to these blocks
only across a diagonal or a differentiated projector,
hence costs $O_\varepsilon(H\sqrt\lambda)$.
Quadratic deviations and moving-frame products involving
a deviation cost $O_\varepsilon(\lambda)$. The two dispersion
contributions are $o_\varepsilon(H)$ by (K) and the preceding
$n$ estimate. This proves the claimed equations. In particular, if $R_Q=QRQ$ and $D_Q=QDQ$, the product rules for the moving coordinates are
$$
 \begin{aligned}
 Qv'&=QR'n-(\nu+s_R)n'+R_Q n',\\
 Qz'&=Q(D')^Tn-(-\tau+s_D)n'+D_Q^T n',\\
 Qq_s'&=QD'n-(-\tau+s_D)n'+D_Q n'.
 \end{aligned}
$$
In (O) replace the $n'$ terms in the projected forcing by the projected representative above, absorbing its error. For any diagonal function of $a_i,b_i$ acting on $n$ subtract its value at $\bar a,0$ before projection. These choices specify $F_b$.

For (7) the half derivative of the weighted sum of squares in a coordinate, with entries $v_i,z_i,q_i$ and weights $1,b,w_0$, has cross terms
$-2\sqrt{a_i}C_{ii}v_i z_i-(b(2x-1)+w_0x)v_i q_i$. The two diagonal costs for completion are
$a_i C_{ii}^2/(b(C_{ii}+\nu))$ and
$(b(2x-1)+w_0 x)^2/(4w_0(E_i+bh))$.
In (F) the corresponding cost is twice the second with $E_i$ replaced by $\nu$.
The homogeneous systems have fixed positive damping depending
on tolerance. Use weights $1,b,w_0$ for the triple and $1,2w_0$
for the pair, with $w_0=\sqrt{b^2(2x-1)^2+\epsilon_1^2 h^2}/x$
as in Wave. The two completion costs are at most $1+o(1)$ and
$x(2x-1)_+/h+C_\varepsilon\epsilon_1+o(1)$.
For the scalar pair use twice the latter. The strict gap
follows from $h-x(2x-1)=(1-x)(x-bh^2/x)>0$ for $p>0$.
Choose $\epsilon_1$ small at fixed tolerance. Derivatives
of weights are $O_\varepsilon(H)$ and $Q$ drops out of
the energy pairing. These estimates improve the first
block stops since the leading forcing is of norm
$O_\varepsilon(\sqrt\lambda)$ with constant independent
of the stops, and the errors involving the stops are
$o_\varepsilon(\sqrt\lambda)$.

Solve $w_b'=\mathcal A w_b+F_b$ with the short part of
the starting data before projecting. The starting first-list
vectors split into short vectors and $O_\varepsilon(H)$
by clipping at $C m_i B_i$. The solution remains short
by exponential convolution coordinatewise, since $m_i$
has the past comparison used in (A) and the inverse age
is comparable on the last half age. Then
$$
 |w-Q w_b|\le C_\varepsilon H e^{-c_\varepsilon(t-t_{\rm sw})}
                 +o_\varepsilon(H),                             \tag{P}
$$
where $t_{\rm sw}$ is the late switch. Indeed the error
in (O) for $Qw_b$ is $o_\varepsilon(H)$. The removed
component has size $O_\varepsilon(H)$ and its return
requires $Q D_0 n$ or $n'$. Apply the projected damping
estimate. Choose the constant for the first block bound above twice the sum of the propagated initial and leading forced bounds, and the constant for the second above twice the homogeneous bound from the initial remainder. All terms depending on these stop constants in the improvements vanish after division by the respective scales. This improves the second block stop. The initial remainder depends only on the preceding interval. Its propagation in (P) may depend on the tolerance.
(K) need only have finite constants at fixed stops.

To define the forcing of (A), form the doubly compressed
derivatives of $R,D$ including the two product-rule terms
from the moving projectors. Subtract the compressed bare
linear action of (A) **without damping** on $QRQ,QDQ$,
and retain as residual the compressed products
$-2(QRQ)^2,-2(QDQ)C(QD^TQ),-(QRQ)(QDQ)$,
the $\ell$ terms, the dispersion square and the original
equation errors. The right terms ending in $N$ vanish.
Send the remaining terms to (A) before outer projection,
using the representatives below. Also send to (A) the
difference between the compressed bare linear action on
$Q M Q$ and that on $M$, and the terms from differentiating
the projectors on $M$ with the subtraction sign. Explicitly
the latter in the residual derivative of $Q(R-M_R)Q$
are $-Q Q'M_R Q-Q M_R Q'Q$, and likewise for $D$.
This prescription equates the compressed forcing to the
terms to be cancelled, with the added damping left as
$r Q M Q$ in the residual.

For example with $\mathscr L$ the undamped pair operator in (A), put $Z=(R,D)$ locally and write $\mathscr Q Z=QZQ$ componentwise. The correction to the forcing after compression, in addition to the terms from $Z$, is
$$
 \mathscr Q\mathscr L(\mathscr Q M-M)-\mathscr Q(\mathscr Q'M).
$$
Indeed $\mathscr Q(\mathscr Q(Z-M))'=\mathscr Q(Z'-M')+\mathscr Q(\mathscr Q'(Z-M))$. Each summand is lifted before compression using the representatives below. The entire list has the following form.
* Crossing a diagonal in the bare linear action produces
a cross vector times $Q D_0 n$ in either order. Differentiating
a projector gives the same with $n'$ since $Q Q'=-n'n^T$. For example, the projector terms from $D$ are $-n'z^T-q_s(n')^T$ and those from $M_D$ have the opposite signs, with $z,q_s$ replaced by $QM_D^Tn,QM_Dn$.
For the $M$ differences the cross vectors are those of $M$
with the indicated signs.
* The extra terms of $R^2,RD$ are $vv^T,v z^T$ respectively.
In $DCD^T$ they are $(n^TCn)q_s q_s^T$ and
$q_s n^T C Q (Q D^T Q)$ and its transpose.
All carry their original equation multipliers.

Use short representatives for the diagonal and derivative factors, and $w_b+(w-Qw_b)$ for the cross vectors of the flow. Their projections are the required factors. Leave the cross vectors of $M$ unchanged, of norm at most $r$ under the stop. In the bare linear action the signs of the cross terms of $M$ are reversed, since the argument of $\mathscr L$ in the correction is $\mathscr Q M-M$. For the mixed term in $DCD^T$, $(Q D Q) C n$
has norm $O_\varepsilon(H\sqrt\lambda)$, so leave that
whole term in the residual at cost
$O_\varepsilon(H\lambda)=o_\varepsilon(r^2)$.
The negligible speed error in $n'$ can likewise be left
there. This gives an explicit ODE with continuous coefficients
for $M$ and symmetric forcing for $M_R$. All terms containing
a short factor give $o_\varepsilon(H)$ by (A) in its late
form. The only other products are pairs of (P) errors,
bounded in Frobenius norm by $O_\varepsilon(H^2) e^{-c_\varepsilon(t-t_{\rm sw})}+o_\varepsilon(H^2)$.
Integration using (A) gives $o_\varepsilon(H)$.
Thus $\|M_R\|+\|M_D\|=o_\varepsilon(r)$, strictly improving
its stop. Products of this correction with compressed
unknowns and the damping compensation are $o_\varepsilon(r^2)$.
Consequently the compressed derivatives of $G,T$ are (14)
compressed with $\nu=\tau=p=0$ in its coefficients,
up to $o_\varepsilon(r^2)$ and the retained scalar rates
$\ell G,\ell T$ (half derivative for $G$). The latter cost
$O(C_0 r^2/K')$ with an absolute multiplier.

## Common contact calculation

In this calculation $o$ on a barrier error allows a coefficient tending to zero with $K$ early or $K'$ late, after $k\to\infty$ at fixed parameters. We quantify each surviving error below for the stated finite choices. In particular late $C_0U=o(r)$, early $C\rho=o(r)$, and the negative parts of the derivatives of $r$ and $d_r$ are $o_k(r^2)$ including one-sided derivatives. In the late calculation
take all test vectors in $n^\perp$, set $S_x=I$ and $a(w)=0$
in the contact inequalities only. Compression cannot increase
the diagonal norm estimates. Keep the actual $p,\nu,\tau$ in (16) and in (N), even when a test vector is subsequently truncated. Before $t_0$ omit the rank terms and use the direct covariance inequality as specified after (14).

At first contact freeze any maximizing singular pair or any eigenvector with the appropriate sign. The scalar tested value minus its barrier is zero there and nonpositive just before, so its left derivative must be nonnegative. This applies also at multiplicities and to contacts simultaneous with the end of an interval. At a switch use the incoming tests up to the switch and check strict initial bounds for the outgoing tests.

Write $z_w=w^T Yw$ and $z_a(u_1)=u_1^T A^2Y u_1$.
In particular for $Gw=\gamma r w$, $\gamma=\pm1$, (14) gives
$$
 \gamma w^TG'w/2=-r(1+2w^TEw+2\nu|n^Tw|^2)-\gamma r^2
 -\gamma w^T(T H_x+TCT^T+cVY_LV^T)w+\gamma w^TL_Gw ,
$$
using the prescribed substitutions. At a maximizing singular pair of $T S_x$ at $d_r$ the derivative tested on this fixed pair
is at most
$$
 (r-b+\delta z_w+b a(w)-.11 z_a(u_1)-c_* a(u_1))d_r
 +r(1-z_w/2-1.025 a(w))
 +o(r)(r+(z_a(u_1))_++(z_w)_++a(u_1)+a(w)).
$$
This follows from (L) and the two norm expansions, or
the compressed equations, with $c_*>0$ from $\nu\gtrsim p$
early. Indeed with $TS_x w=d_r u_1$ and $S_x T^T u_1=d_r w$, the left and right terms contribute
$$
 -d_r\{u_1^T(E+\nu N+G)u_1+w^TC_xw\}
$$
apart from the commutator and $S_x'$ already estimated. Use $\|G\|\le r$ on $-GA_xS_x w$, and take $c_*=.1$ since $\nu\ge .1p$ early. The negative parts of $z_w$ and $z_a(u_1)$ are $O(F)$. The coefficient of $rz_w$ is strictly negative
since $\delta/b<1/2$, and the constant is
$-.01(b-r)r^2$. Also $b d_r/r-1.025\to-.025$. Thus this face is excluded.

At $Gw=\pm rw$ let $l_s=S_x T^Tw$, $H_s=S_x^{-1}H_x/b$
(using $H_x=H_d$ late). The cost of the linear product
in the half derivative is bounded by
$bd_r|H_s w|\le bd_r(1-z_w/2-.05a(w))+o(r)(r+a(w))$.
We need the constraint (16). On a unit test vector the
base product $A_x(I+(p/h)N)A_x$ differs in form from
$I-Y+\nu N$ by at most
$C_\varepsilon p(\sqrt\lambda |n^Tw|+\lambda)$
by (M) or the early second moment, with absolute constant
early. Here $A_x=A-\tau N$ uses the actual base also late.
Early, scalar and vector corrections in either matrix
cost $O(d|n^Tw|+d^2)$ in the tested products, since
$|(A-I)n|\lesssim\sqrt\lambda$ and the rank terms have
one $n$ slot (the extra cost $O(d\sqrt\lambda)$ is
also $o(r)$). More explicitly on the right, a correction
$n z^T$ pairs with a factor $n^Tw$, and for $q_s n^T$
one uses $|n^TA_x w|\le C(|n^Tw|+\sqrt\lambda)$.
Thus their cost is $o(r+a(w))$ by (H). Late, on $w\perp n$
the same costs are $O_\varepsilon(\lambda)=o_\varepsilon(r)$.
The shift in the dispersion square of (16) has norm
$O(\sqrt{pH})$ early and $O_\varepsilon(\sqrt\lambda)$
late by the refined pair sum. Its square is $o(r)$.
The terms linear in $T$ are $O(r)$ with absolute constant
also late, because $|n^TA_x w|=O_\varepsilon(\sqrt\lambda)$
there, and $O_\varepsilon(r^2)$ terms are negligible.
This gives $|V^Tw|^2\le C((z_w)_++a(w)+r)$ with absolute
constant. Thus (K) with sufficiently small absolute $\kappa$
and $w^TEw\ge-o(r)$ imply that any non-inward contact
requires $z_w+a(w)=O(r)$. Indeed the other quadratic
costs are $O(r^2)$ and the two linear deficits just displayed
absorb the $\kappa$ terms.

Now $|(A-I)w|+|Yw|=O(\sqrt r)$ by $Y_i\in[-O(F),1]$, and $p|n^Tw|=O(\sqrt r)$ early. Thus $H_sw=w+o(1)$. At a non-inward contact the adverse term $-\gamma b l_s^TH_s w$ must be at least $r-O(r^2)$, whereas $|l_s|\le d_r=r/b+O(r^2)$. Expanding the squared distance to $-\gamma (r/b)w$ forces
$l_s=\mp(r/b)w+o(r)$, also $T^Tw=\mp(r/b)w+o(r)$.
Thus $w^TTCT^Tw=r^2/b+o(r^2)$. The positive half derivative
is at most $-r-r^2+bd_r-r^2/b+o(r^2)<-.9r^2$.
On the negative face keep the coordinates $Y_i\le.001$
in $w_0$ and write $z_0=w_0^TYw_0$, $z_1=z_w-z_0$.
Then $|w-w_0|=O(\sqrt r)$, and the (16) errors above
are $o(r)$ also on $w_0$, since $p|n^Tw_0|^2=O(r)$,
and late $|n^Tw_0|=O(\sqrt r)$. On either $\widetilde w=w,w_0$ we have $T^T\widetilde w=(r/b)\widetilde w+o(r)$ by saturation and $\|T\|\le3r$. Also $(I+(p/h)N)A_x\widetilde w=\widetilde w+O_\varepsilon(\sqrt r)$ and $\widetilde w^TG\widetilde w=-r+o(r)$. Thus the mixed term with $T$ is $2r/b+o(r)$ on both vectors. Late the cross vectors in (N) now cost $O_\varepsilon(\sqrt{\lambda r}+\lambda)=o_\varepsilon(r)$ since $|n^T\widetilde w|=O(\sqrt r)$. In both ranges the auxiliary matrices cost $o(r)$ by (H) or the late estimate after (P). The dispersion shift
changes a square of size $O(r)$ by $o(r)$. Use $E\preceq\delta Y+16FI$ and cancel $I-Y+\nu N$ against the base product in (16), dropping the nonnegative shifted square on $w_0$. Consequently
$$
 g z_0\ge(1+2/b)r+o(r),\qquad
 |V^Tw|^2\le g z_w-(1+2/b)r+o(r).
$$
We have $w^TEw\ge .10 z_0-o(r)$ and
$|H_s w|\le1-.994 z_0-.5 z_1+o(r)$ by the tangent
bound for the square root with diagonal polynomial
$(1-Y_i)(1-2\delta Y_i/b)^2$ as in Wave. For $0<Y\le .001$ the squared deficit divided by $Y$ is $1+4\delta/b-(4\delta/b+4\delta^2/b^2)Y+4\delta^2 Y^2/b^2>1.988$. For $Y>.001$ use the deficit $Y$, and negative $Y$ costs $O(F)$.
On the negative face we need a positive derivative of $w^TGw/2$. This derivative is at least
$$
 -(1+2/b+.01b)r^2+r(1.194z_0+.5z_1)
 -\kappa r(g z_w-(1+2/b)r)+o(r^2).
$$
This exceeds $.1r^2$ for $\kappa\le .01$ by the lower
bound on $z_0$. Indeed at $z_1=0$ the lower coefficient is at least $(1+2/b)(1.194/g-1)-.01b>.19$ and $.5-\kappa g>0$. This excludes both contacts and completes
the operator argument.

## Numerical bounds independent of the tolerance

The bounds below concern coefficients that persist in the limit superior as $k\to\infty$. The threshold in $k$ can depend on all fixed choices.

* Throughout the strip the absolute slope of $T$ is
between $L$ and $2L$, and the density times $m$ is between
$.1e^{s_c-s}$ and $2e^{s_c-s}$ throughout the strip for
large $k$ by the density limit in Wave under “Profile and displacement” (uniform by
$D_m^2/k=o(1)$). The density assertion follows directly by expanding $(k-3)\log(1-2s/k)/2=-s+O((s+s^2)/k)$ and using the normalizing integral tending to $\sqrt\pi$. The prehit time shift from $t_j$ to the
hit is below 100 by integrating the log ratio with $b_j$
as in Wave ($\int a_j\le1$, $.8\le b_j\le2$). With at most
two close scores the total time allowance from the top
prediction is below 1000 by the preceding normalization.
Use $C_*=10^5$ in score units $\lambda J$. The separated
mass estimate follows by the slope $6\beta L(1+o(1))$
and the bin sum including the $O((\log k)^5)$ multiplicity.
Thus up to $t_*+L$ the unit counts in fractions are at most $N_1u_+\lambda$ and the close counts at most $N_1u_+^2\lambda^2 J$, or $N_1u_+^2\lambda^2$ with the weights outside the winner. For example enlarge the time
window to width 4000, bound the two-hit mean by the product
of the enlarged interval means, and for the weighted estimate
sum with $\min(1,e^{300-.2j})$. The triples and Chebyshev
allowances are lower order. For (D) the same budget works
for the single count with the factor $e^{2\sigma/3}\exp(-.01e^{2\sigma/3})$ for $\sigma\ge0$. Indeed a unit score interval immediately above the enlarged top edge has leading intensity at least $.01e^{2\sigma/3}$ for large $k$ at fixed tolerance, by integrating the lower density bound and excluding other leaders. After specifying the label in the cell use the other $m-1$ draws for the miss. For $x=e^{2\sigma/3}\ge1$, $x^{1.3}e^{-.01x}<10^4$, giving the exponential decay used in (D).
On $u\le1$ before $t_*$ the cumulative fraction is between
$.001u$ and $10u$ for $u\ge\lambda^{40}$ by the hit
probability, with the $O(J)$ shifts changing $u$ by a factor
$1+o(1)$. Prehit tails summed with rate $.1$ and persistence
therefore give $10^{-6}u\le p\le100u$ from $t_0$ to $t_*$. In fact predictions before $t-100$ contribute at least $.1$ each and the normalized sum of all future masses beyond $t+100$ is $O(u\lambda)$. Subtract $|d_s|^2=O(uH)$ by (4) with the earlier count constants. The first
$p_0$ switch lies in $-100\le\sigma\le0$ on continuation, since at $\sigma=-100$ we have $u\le e^{-50}$, and before then $u$ is no larger. At $t_*$ the lower bound is $10^{-6}$. The same lower count with the time shift gives $p\ge 10^{-6}u$ later for sufficiently large $k$ at fixed tolerance, so after the switch $p\ge10^{-6}p_0/100$. These bounds
also justify using only pre-$t_*$ constants early.
* One may use $N_2$ for the scalar, age, bin and localized
input constants including $C_0$ and their required reciprocal
lower bounds. To detail the rounding, the upper reciprocal
estimate uses $2\delta/g>.2$ and $a^{1/g}\ge .1$ after
hitting, hence $b_i\le 10^3 B_i$ for large $k$. The log-speed
convolution for $Y_i$ has damping at least $.2$ and splitting
at half age costs at most $10^5$ on this bound. The age sums
over the hit ages up to $L$ cost at most $10^6 N_1 H$ before normalization by $p$, retaining $u$ early or the exponential in (D) late. Here one may take $10^{-4}N_1$ instead of $N_1$ in the unit counts since the window products, geometric sum and miss estimate above are together below $10^{100}$.
In particular one can take $N_1^4$ in the upper bound for $(-\ell)_+$ in units of $U$ or $\rho$. Indeed the term from $b_i$ and the transient in the $Y_i$ convolution is bounded by $10^8 B_i$ after the hit, the prehit estimate uses $Y_i\le1$, and the mean absorption costs at most 2. The $E_i$ comparison has damping at least one. For the reciprocal lower bound
use ages up to $1/(N_1^{10} U)$ in (D) or
$1/(N_1^{10}\rho)$ early so the integrating factor is
between $e^{-1}$ and $e$ over those ages. In the reciprocal formula the denominator divided by $P_i(t)$ is then at most $100(1+v)$, giving $b_i\ge10^{-3} B_i$. Thus one can take $c_1=10^{-5}$ using $b_i\le gY_i+16F$. Beyond these ages $B_i\le N_1^{10}U$ or $N_1^{10}\rho$, so increase the additive floor. These estimates fit $N_1^{30}$
including (C) by the same half-age split. Prehit comparisons
use $a_i(s)/a_i(t)\le 10e^{-.1(t-s)}$ until hitting
and at most 20 thereafter for the past bound without
exponential decay. Normalizing the age sums by $p$ and
using $|(\log u)'|\le 2\lambda$ costs less than $10^{10}$
in the early constants, in addition to the bin constants. For example $m_i(s)/m_i(t)\le 10^6 e^{\lambda(t-s)}$ by the bounds on $p$ and persistence. In the unit age sums an interval of hits uses at most 203 prediction cells. The unhit contribution uses $\sum_{j\ge0}e^{-.09j}<20$ after absorbing the clock slope, with a fixed factor for shifts of at most 100. All these factors fit in $N_2$.
* The small-$p$ scalar inequalities hold with the stated
$p_0$. For example $0\le1-x\le p$, and substitution in
$x^3-hx=bh^2(1-x)$ gives
$|\tau-p/(2+b)|\le 5p^2$ in this interval. In the second
completion with $w_0=b$ the cost at zero diagonal error is
$(3x-1)^2/(4h)\le 1-.15p$. The two norm inequalities use $(xs_x)^2\le 1-2.05p$ and $((2x-1)/s_x)^2\le 1-.1p$, where $s_x=1-.68p$. The same bound on $\tau$ gives errors at most $100p^2$ from the linearizations with slopes $-2(.68+1/(2+b))$ and $-2(2/(2+b)-.68)$ respectively. The gap below one in the first completion is at least $Y_i-O(F)$. Reserving
$10^{-4}(p+(Y_i)_+)$ of the squares (the sum of the two
positive $Y$'s in (A)) suffices, so all early propagators
can use prefactor 10 and exponent coefficient $N_2^{-10}$
for $K\ge N_3$. Here $c_2=N_2^{-10}$ in the entry bound can be used even after absorbing the past comparison of both $m$ factors. For (A) use the same reservations without $p$. The constants of (B) for unit envelope multipliers
are below $N_4$. Indeed take $c_3=c_4=N_2^{-12}$,
sum geometric ratios $2^{-c_3},2^{-1/2}$ at cost
$\le 10/c_3$ each, and bound exponential tails with
$x^j e^{-c_4 x}\le (j/c_4)^j$ for $j=1,2,3$.
For times within $1/\lambda$ the $r$ ratio costs at most
$e^2$, and the past $m_i$ exponential is absorbed with
half the $r$ damping. For detail put $D_*=N_2^{15}$ through the choice of constants for (H). Each bin mass constant, past comparison prefactor and reciprocal decay coefficient used above is at most $D_*$. The separated kernel uses at most $100D_*^2$ by the split at $d_0/2$. For the comparable kernel the extra geometric sum has ratio $2^{c_3-1}\le2^{-1/2}$ and the comparison of the two scales costs at most 8. The unit age Schur sum costs at most $100D_*^2$ including the unit mass constant. The sum over block indices costs at most 30. Including the two past prefactors and the propagator prefactor gives less than $D_*^{12}$.

For the single age factor the time Cauchy-Schwarz bound uses at most $100 D_*^5$ before bin masses. On the remote part of a large bin, start with $c_2/2$ in the squared time estimate before weakening the exponent. One can then retain exponent $c_4$ on both $R_*\min(a,1/\lambda)$ and $K\lambda a$ by the lower integral bound, since $c_2/c_4=N_2^2$. The dyadic sum of $x e^{-c_4x}$ costs at most $10D_*^2$ by splitting at one and bounding $x^2e^{-c_4x}$ above one. The other exponential factor costs at most $D_*$. The final part of the bin uses just one reciprocal damping coefficient and the geometric sum with ratio $2^{-1/2}$. These bounds and the no-age-factor integral fit $D_*^{12}$ as well.

For the first list, the forcing constant with $C_s d\le P_1$ is at most $D_*$ by (C) and the diagonal bounds. The past $P_1$ ratio and its reciprocal on the last $1/\lambda$ units are bounded by $10^{10}$ by the clock comparison. Each of the two parts of the convolution uses at most two inverse decay factors, followed by one dyadic sum on each side of $1/P_1$. This gives both first-list bounds with multiplier at most $D_*^{10}$. In (I) and the scalar forcing the bare expansions have fewer than $10^4$ summands with numerical coefficients below 100 and diagonal norms below 4. Indeed each quadratic product uses at most six summands per matrix before splitting the two vector lists, and at most eight after splitting. Each diagonal acting on $n$ gives at most two terms. Contracted errors use the first age moment or the second one as specified above. The integrated coefficients before provisional multipliers are below $D_*^{10}$. Two first-list factors, the matrix bound and the finite sum of products therefore cost less than $N_4$. This bound also covers the terms integrated just in Frobenius norm before their provisional multipliers.

Use $C_M=N_5,C_e=N_6,C_v=N_7,C_s=N_8$. In these units, before division by the respective test constants, the four bounds in order are at most
$$
 N_4(1+C_e^2/\sqrt K),\quad
 N_4(C_M+(1+C_s+C_v)^2/\sqrt K),\quad
 N_4+C_e,\quad N_4(C_v+(1+C_s+C_v)^2/\sqrt K).
$$
Here $C_e\sqrt{\rho r},C_M\sqrt{\rho r}\le r$, and the second list contributes at most $C_e d$ to the third bound. With $K=N_{20}$ each bound is less than half its test constant. This verifies the strict inequalities in (H).

* In the early dispersion proof (J) and the localized
and norm bounds entering the two integral inequalities
can use $N_9$, by the sums and bounds just given. For
the bin length use $10^{12}N_2^2(a+J)$, enough for the
prehit tail and right damping, so $r(t)$ times that length
is at most $N_3$ by the recent cutoff $a\le 10^{10}N_2/r(t)$ and $rJ=o(1)$. The $p,r$ ratios on this
interval cost at most $10^{10}$ for large $K$ by the
clock comparison. In the subinterval proof take
$\theta=N_{10}^{-1}$. Diagonal growth is at most
$\exp(N_9^{10}\theta)$, integration against the $p$
damping costs at most $N_9^{10}$, and the row square sum
uses geometric ratios $1/2$ on the two sides of $1+l$,
with prefactor at most $N_9^{20}$. Thus the absorption
is strict. In fact the coefficient to absorb after inserting the $X_*$ estimate is at most $N_9^{40}(\sqrt{\lambda+\theta/K}+\theta)$, below $1/4$ eventually. At most $1+N_3N_{10}$ iterations with factor $\le N_{10}$ suffice. Since $(2+N_3N_{10})\log(2N_{10})<N_{11}$, the iterated multiplier is below $N_{12}$. Squaring and summing the bin estimates puts all early coefficients of
(K) before scale gains below $N_{13}$. No late dispersion
constant enters the required scale choice, since its error
is $o_\varepsilon(r^2)$ at any fixed $K'$ satisfying
the recent cutoff and diagonal damping requirements.

* Finally the contact proof can use $10^{-30}$ instead of
a vanishing coefficient in (L), the additional Wave (15) terms,
(K)'s scalar error in units $r^2$, the diagonal floors
in units $r$, the two norm expansion errors in units
$r+a(w)$, and the (16) correction errors in units $r+a(w)$
(including the norm of the shift in units $\sqrt r$).
Indeed the preceding bounds there give at most
$N_{15}/\sqrt K+o_k(1)$ early by $pH\le 100\rho$,
$d=\sqrt{\rho(p+r)}$ and (H), using $2xy\le x^2+y^2$.
For example with $a=a(w)$ and $z=(z_w)_+$ the projection errors after removal of common factors use
$$
 \frac{d|n^Tw|}{r+a}\le\frac{2}{\sqrt K},\qquad
 \frac{p\sqrt H |n^Tw|}{r+a}\le\frac{5}{\sqrt K},\qquad
 \frac{p\sqrt{H(z+\rho)}}{r+z}\le\frac{10}{\sqrt K}.
$$
These follow from $pH\le100\rho$ and $2\sqrt{ar}\le a+r$. The same bounds cover $\lambda$ in place of $H$. Also $d^2/r=(p+r)/K$, $d\sqrt\lambda/r\le\sqrt{p+r}/K$, and $p^2H^2/r^2\le 10^4/K^2$. The prefactors use at most two auxiliary bounds per quadratic term, the bounds through $N_{13}$ for dispersion, and the same finite expansion as above, all covered by $N_{15}$. Late the surviving ratios are at most $100N_2/K'$
plus $o_\varepsilon(1)$. Indeed the surviving terms come only from the scalar floors and $\ell$ in (14). The short vector and dispersion estimates contribute vanishing ratios, using $\lambda/U=o_\varepsilon(1)$ and $H^2/U=o_\varepsilon(1)$. The switch has slack since
$K'/K>100$. To check the replacement, the singular face
has constant margin $>.005r^2$ and slope margins $>.02$
in the $r z_w,r a(w)$ terms and $>.1$ for the two left
weights. In the first eigenvalue test one may use
$|V^Tw|^2\le 100((z_w)_++a(w)+r)$ from the displayed
expansion ($\|T\|\le 3r$, the vector $(I+(p/h)N)A_xw$
has norm at most 2 eventually). Thus
$.04((z_w)_++a(w))\le 100 r$ at a non-inward contact.
Saturation still has $o_k(1)$ relative error since the
derivative errors are now $O(r^2)$ and $r\to0$.
In particular $|w-w_0|\le 2000\sqrt r$ and
$p|n^Tw_0|^2\le 10^7r$. In the two covariance tests
the resulting error is below $10^{-15}r+o_k(r)$,
using the square root of the preceding dispersion bound
against the shift. All nonvanishing errors in the two
final derivative bounds are then below $10^{-10}r^2$.
This verifies the strict margins for the stated constants.

## Integration up to the basic stopping time

In either comparison $\mathsf P C_z\mathsf P^T=I+E+R$ so the positive part of the deficit of its least eigenvalue from one
is at most $5r$, including the unsigned interval by its
same norm and scalar bounds.  Up to the
early switch $d\log u/dt$ is between $\lambda/2$ and
$2\lambda$ from $t_0$ onwards by the inverse slope.
Thus $\int\lambda\le40J$ there and
$\int H\sqrt u\le4J$. The late integral of $U$ is at
most $110J$ by the switch location, uniformly in the
tolerance. The initial interval costs $O(W\lambda^3)=o(1)$.
Consequently through every stopped endpoint
$$
 \int (1-\lambda_{\min}(\mathsf P C_z\mathsf P^T))_+\,dt
 \le 10^4 K' \log L+o(1)\le .001\log k
 \qquad(L\le k^{c_{30}}).
$$

For the order of stopping, first take the width,
restart and grouping choices, the strip and $C_i$ of Wave,
then the clock events and deadline for fixed tolerance.
Use the basic tests with covariance threshold before odd
threshold, including the provisional lower length.
The clock, scalar, complement and odd reduction estimates
use just these stops. Add the unsigned, early and late
tests on their respective intervals. The constants above
fix the early bounds, and the late damping weights and
block tolerances are chosen at fixed proof tolerance before
taking $k$ large. The first-list and short-vector estimates use only the auxiliary equations up to the current endpoint. The unsigned tests start strictly by
the initialization bounds, (G) by the unsigned tests and
$p(t_0)=O(\lambda^{20})$, and the late tests by (E) and
the switch estimates. The auxiliary equations continue
on bounded stopped intervals by local existence and their
bounds. At any first contact the preceding proofs first
use the stops for dispersion, improve the auxiliary bounds
and exclude the operator contacts. The integral estimate therefore
holds all the way to the first basic contact, success
or deadline, including ties. No distance improvement
was used to get it.
The first inequality in the integral estimate holds throughout the stated operator range $L\le k^{10^{-6}}$. For the rest of the proof take $L\le k^{c_{30}}$. The second inequality follows since $10^4K'c_{30}=10^4 N_{22}/N_{25}<.0005$. In particular this exponent is fixed before the choice of tolerance.

## The distance tests

We use the pairings of Wave under “Closing the distance and background tests”, with the following rates in place of Wave (17). Until the first basic contact, success or deadline put
$$
 a_-=\big(-\lambda_{\min}(C_z-P_T)\big)_+,\qquad
 e_-=\big(-\min_j E_j\big)_+ .
$$
The mixed block of $C_z$ costs $O(k^{-.26})$ by the complement estimate and the complement block is nonnegative. Hence
$\int a_-\le .001\log k+o(1)$. The bound for $R_0$ and $\ell_+\le10F$ give
$\int(-\ell)_+\le (g/2)\log(1+t_e)+O(1)$. At a negative minimum the equation for $E_j$ gives
$$
 e_-'\le -1.8 e_-+2.2(-\ell)_++CF .
$$
The upper derivative at zero obeys the same bound. Thus
$\int e_-\le 2\log(1+t_e)+O(1)<.00001\log k$ eventually. Use
$\Lambda=10F+a_-+e_-+C(F+\alpha+k^{-.1})$ for a large fixed $C$. Its integrated exponential is at most $k^{.002}$, also on subintervals.

Here $U$ again denotes the array. For the projection $\mathcal P$ of Ptl (22), extended by zero on omitted labels, we have
$$
 U'=(\ell I-E_f)U-\mathcal P(R_f(Y_f+U))-U B_2+H_f+O_z .
$$
Here $B_2$ is zero outside the groups and on group $j$ equals $cY_jI+b c_jc_j^T$ with $(c_j)_i=\sigma_i |z_i|$. It commutes with $Q_j$. The term $H_f$ contains the projected higher errors, the background higher velocities and $-\mathcal P(R_f N_f)$. The term $O_z$ is the projected odd velocity. In the global pairing the covariance terms are
$$
 -\|R_f\|_F^2/2-\langle R_f,UU^T\rangle/2
 +\langle R_f,R_N\rangle/2.
$$
The middle term combines with the diagonal rate to give
$\ell I-(E_f+C_z-P_T)/2\preceq(\ell+(e_-+a_-)/2)I$.
Absorb the last pairing against the first. The estimates on $H_f$ in Wave, derived there from Ptl (23), give Frobenius cost $C(\alpha J_0+k^{-.27})$ and local cost $C(\alpha l+\alpha^2+k^{-.27})$, using the sixth moment estimate above. For the local bound it is important to use the refinement in Wave. For a test on line $j$ the weighted sum of squared cross correlations is $O(l^2+\alpha^2)$, by the row bound on $e_j^TU$ for the axial part and covariance on the transverse increment. This works in both orders, so the cross coefficient matrix in the weighted Schur argument has norm $O(\alpha(l^2+\alpha^2))$. The right damping is bounded below by $-CFI$. The odd velocity costs $O(1)$ in Frobenius norm. Consequently
$$
 (J_0^2)'/2\le\Lambda J_0^2+C J_0+C\xi^2,\qquad
 J_0\le C(1+W)k^{.002}<k^{.01}
$$
by integrating for $(J_0^2+\xi^2)^{1/2}$ with the exponential sampling allowance $\xi$.

In the local pairing of Wave the row and the reference part of the right projection contribute
$-|R_fe_j|^2+\langle R_fe_j,R_N e_j\rangle+O(\xi l_j)$
from covariance. Keep the row rate $\ell-E_j$, and on the right combine the remaining $-R_f$ with the diagonal to obtain $\ell I-(C_z-P_T)$. Thus the linear contribution to $(l_j^2)'/2$ after combining the two pairings is at most $\Lambda l_j^2$ apart from the displayed covariance terms. For the angular equation after Ptl (24) use $a_-+E_j-bY_j+O(k^{-.1})\le a_-+O(F+k^{-.1})$. With $l_0=(l^2+k^{-.36})^{1/2}$, the common odd term in the local pairing divided by $l_0$ is bounded by $C(1+J_0)/(\sqrt k\,l_0)\le C k^{-.31}$ by the reversal and radius bounds in Wave. Also $\alpha^4/l_0\le k^{-.22}$ from absorption of $R_N$. We obtain
$$
 l_0'\le\Lambda l_0+Ck^{-.19},\qquad
 \alpha'\le\Lambda\alpha+C l_0+C k^{-.19}.
$$
The initial $l_0+\alpha$ is $O(k^{-.18})$. Successive integrations give $l_0+\alpha\le C(1+W)^2 k^{.004-.18}$, strictly inside both tests. The hemisphere condition follows by continuity.

For each stopped endpoint use the weighted $2p_m$ norms on initial background labels in the last argument of that section of Wave. The integrated norms of $|R_f A_fy_i|$ and of the square root of the sixth sum against students and teachers at $\widehat{A_fy_i}$ are respectively at most
$$
 C W k^{1/(2p_m)}\sqrt{p_m/k}\,k^{.01}\le C'W^2 k^{-.49},
 \qquad
 C W^{16} k^{1/(2p_m)}\sqrt k\,(p_m/k)^{3/2}\le C'W^{19} k^{-1}.
$$
These use Minkowski's inequality, $\|R_f\|_F\le C J_0+\xi$, $|A_fy_i|\gtrsim W^{-5}$ and $p_m=\lceil W^2\rceil$. Thus outside weight $\exp(-c'p_m\log k)$ the two integrals are at most $k^{-.44}, k^{-.6}$ by Markov's inequality. There is no union over trajectories. The discarded weight times the fourth power of the crude bound $Ce^{CW}$ is negligible. On the other rows up to $d_i=k^{-.41}$, the difference equation in Wave has left matrix $\ell I-(C_z-P_T)$ and extra rate $CW^{15}k^{-.82}$ from the cubic increment. Its integrated forcing is $O(k^{-.44}+k^{-.6}+W/\sqrt k)$. With initial error at most $k^{-14}$ the factor $k^{.002}$ still gives $d_i<k^{-.41}$. Hence $h_4\le C k^{1/4-.41}+o(k^{-1})<k^{-.14}$.
All basic contacts are therefore excluded.

## Success and loss

Continuation to $t_e$ without success gives age at least $L/2$ on more than $(1-\varepsilon/3)k$ axes, each with mass $1-O_\varepsilon(H)$ by (2). Their sum exceeds $(1-\varepsilon)k$, a contradiction. Success occurs after $t_0$ by the early mass bound.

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

All probability bounds used simultaneous events on the original labels. The times of first contact with a closed mass level on a bounded interval are measurable by continuity of the flow and taking suprema over a countable dense set with endpoints included. The same applies to the individual hit times and to the loss supremum by continuity. The group assignments use finitely many closed caps and a deterministic deadline. On failure one can extend the choices by a fixed time and set.

Take $\varepsilon_n=1/(n+21)$ for integers $n\ge1$. Choose strictly increasing unbounded deterministic thresholds in $k$ beyond which at this tolerance the failure probability is at most $1/n$, the maximum cap mass error is at most $1/n$, the exceptional fraction is at most $2\varepsilon_n$, and the loss fraction is at most $(C_{\rm loss}+1)\varepsilon_n$. The thresholds can also ensure $D_{\varepsilon_n}L\le W$. The resulting time $t_b+t_i+t$ differs from $t_b+T_c$ by at most a fixed multiple of $W$. Take the largest index $n$ whose threshold has been passed. We can use $\eta_k=\max(1/n,2\varepsilon_n,(C_{\rm loss}+1)\varepsilon_n)$ in this range. Combining this with the vanishing errors in the range covered by Ptl proves the theorem.
