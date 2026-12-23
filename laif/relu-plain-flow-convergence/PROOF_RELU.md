# Independent Gaussian ReLU rows with a trained linear term

**Theorem 1.** Let $B\ge1$. There are positive constants $P,C,A$ depending only on $B$ with the following property. Let $X$ be standard Gaussian in $\mathbb R^d$, let $e_1,\ldots,e_k$ be orthonormal, and let $b_*\in\mathbb R^d$. Use the student and teacher
$$
 f(X)=b^TX+\sum_{i=1}^m |z_i|(z_i^TX)_+,\qquad
 f_*(X)=b_*^TX+\sum_{j=1}^k(e_j^TX)_+ .
$$
Run Euclidean gradient flow in all the displayed student parameters for $\mathcal L=\mathbb E(f-f_*)^2/2$. Initialize
$$
 b=b_0=b_*+\tfrac12\sum_j e_j,\qquad
 z_i\ \text{independently with law}\ N(0,S_0 I_d/(md)).
$$
Suppose $d^{-B}\le S_0\le Bd$, $1\le k\le d$, $k\log(2k)\le(\log d)^3$, and
$$
 m\ge d^P,\qquad L_m=\log m\ge h_*+A k^{1/4}\sqrt{\log(2k)},\qquad
 h_*=\sqrt{6\beta k},\quad \beta=\pi/2-3/2 .
$$
Then with probability $1-o(1)$ as $d\to\infty$, uniformly over these data, the loss reaches $\epsilon_0=2^{-584}k^{-110}$ or less by original time $d^C$, and the parameters converge to an exact fit. In particular a single choice of $P$ suffices at width $\lceil d^P\rceil$ for $k\le(\log d)^2$. All logarithms are natural.

## Proof

Write I for [PROOF.md](PROOF.md) and II for [PROOF_POLY.md](PROOF_POLY.md). We state the inputs from those proofs where they occur. We use I (B) with the entry estimate following I (19), the kernel and regularity in I (1), (4), the comparison bounds I (16), (17), (18) and the integral estimate following I (19), and the even gradient estimate following I (23). The deterministic inputs from II are the even mass bound in (1), the field estimates (3), (5), (8), (9), the uniform and restricted evolutions (10), (11) with the density and derivative estimates there, and the continuation from (13), (14) through (19), (20), (21) to (23), (27), (29). We give the joint comparison, sampling and arrival arguments below.

For $k$ in any fixed bounded range take failure probability $d^{-1}$ in I (B), with independent Gaussian rows. The ReLU case of that comparison uses the full product residual and includes the linear coefficient in the parameter distance. In detail, at the deterministic first time the continuum even energy is at most $\epsilon_0/8$, its normalized residual has norm at most $\sqrt{\epsilon_0}/2$ by antipodal symmetry. Taking tolerance $\sqrt{\epsilon_0}/2$ in I (19) bounds the full finite residual by $\sqrt{\epsilon_0}$ with the stated probability. The resulting sufficient width in I (B) is
$d(2d)^{C_B}\exp(C_B k^{C_B})$, eventually covered by any $P>C_B+2$. The time estimate after I (19) gives entry by original time $O_B(\log(2d)+k^{C_B})$. The local argument at the end of this proof applies for every $k$. Hence we may work along sequences with $k\to\infty$. Indeed any sequence violating uniformity would have a subsequence with failure probability bounded away from zero and with $k$ either bounded or tending to infinity.

Set
$$
 D=\min(\sqrt k,L_m),\qquad q=D/k,\qquad
 W_0=(1+k/D^2)\log k,\qquad J_1=\log k+(k/D^2)\log\log k .
$$
Then $h_*\le D\le\sqrt k$, $W_0,J_1\asymp\log k$, $qD\le1$ and $\log k=o(D)$. The dimension exceeds every fixed power of $k$ eventually. Constants in the proof may depend on $B$ and fixed choices made below. Until the estimate for the largest individual mass we use only $L_m\ge h_*$ from the second width condition.

### The joint equations and comparison

Use time $\tau=\mu^2 t_{\rm original}/4$, where $\mu=\sqrt{2/\pi}$, and write primes for its derivatives. Put $r_i=|z_i|^2$, $u_i=z_i/|z_i|$, $\psi_u=|u^TX|/\mu$. The symbol $\int$ denotes summation for finite rows and integration against the original label probability for a continuum. In the continuum $r_i$ is the mass density, written explicitly in each integral. We write $\widehat z=z/|z|$ for $z\ne0$. Define
$$
 S=\int r_i,\quad p_z=\int r_i u_i,\quad C_z=\int r_i u_i u_i^T,\quad
 G=\int r_i\psi_{u_i}-\sum_j\psi_{e_j},\quad
 \omega=(p_z+2(b-b_0))/\mu^2 .
$$
The residual function is $(\mu G+\mu^2\omega^T X)/2$ and the two terms are orthogonal. Thus the product residual $\mathcal R=(G,\mu\omega)$ satisfies $\mathcal L=\|\mathcal R\|^2/(4\pi)$ and the objective in the new clock is $\|\mathcal R\|^2/2$. With $h(u)=\langle G,\psi_u\rangle$ and $\Phi(u)=h(u)+u\cdot\omega$, the row gradient in the new clock is $\sqrt{r_i}(2\Phi u_i+\nabla_s\Phi)$ evaluated at $u_i$, where $\nabla_s$ is spherical gradient. Thus
$$
 (\log r_i)'=-4\Phi(u_i),\qquad u_i'=-\nabla_s\Phi(u_i),\qquad b'=-2\omega .
$$
The odd part of $(r_i u_i)'$ is $-r_i(I_d+3u_i u_i^T)\omega$. Adding $2b'$ to $p_z'$ gives
$$
 \mu^2\omega'=-[(S+4)I_d+3C_z]\omega
             -\int r_i(4h(u_i)u_i+\nabla_s h(u_i)).
$$
The mean of $G$ gives $|S-k|\le\|\mathcal R\|$. Loss decreases, so finite rows and then $b$ stay bounded. The regularity in I (4) and the discussion following it give global existence and uniqueness, with positive radii remaining positive on finite intervals. For the even continuum use II (1),
$4S(k-\pi S/2)\le S'\le4S(k+\pi/2-1-S)$.
For the even bounds use $0\le J(y)\le(\pi/2-1)y^2$ from I (1), so the teacher correction is at most $\pi/2-1$ and the student correction at most $(\pi/2-1)S$. The joint equation is $S'=-4\int r_i h(u_i)-4p_z\cdot\omega$. We will bound the real mass by loss monotonicity.

We compare with an even reference residual $(h_{\rm res},0)$, writing $h(u)=\langle h_{\rm res},\psi_u\rangle$ henceforth for its field. Let $Y_i$ follow this prescribed field, so $Y_i'=-\nabla_{Y_i}(|Y_i|^2 h(\widehat Y_i))$, and let the comparison coefficient be $b_0$. Let $J_0$ be the Euclidean distance including the coefficient and all retained rows, $M$ the mass of omitted real rows, and $N$ the norm of the difference between the comparison residual and the prescribed residual in the product space. Denote by $\mathcal A_i$ a nonnegative upper bound on the largest eigenvalue of the Hessian of $-|z|^2h(\widehat z)$ on the nonzero part of the corresponding segment, and put $\mathcal A=\max_i\mathcal A_i$. All comparison estimates are pathwise, including for a reference chosen from the sample. If both retained masses are $O(k)$, then with $\Delta_i=|z_i-Y_i|/|Y_i|$,
$$
 \begin{aligned}
 (J_0^2)'/2&\le\mathcal A J_0^2+C(N^2+M^2+\sqrt k J_0^3+J_0^4),\\
 \Delta_i'&\le(\mathcal A_i+2h(\widehat Y_i))\Delta_i+
 C(1+\Delta_i)(N+M+\sqrt k J_0).
 \end{aligned}                                                    \tag{1}
$$
Indeed the prescribed gradient difference costs at most $\mathcal A J_0^2$ by segment integration, with zero Hessian on the linear block. If $D_1$ is the product student derivative at the retained real parameters applied to their difference from the comparison, the full residual minus the prescribed residual is $D_1$ plus the Taylor remainder, the comparison discrepancy and the omitted output. The remaining pairing is therefore at most
$$
 -\|D_1\|^2+\|D_1\|\{C(k^{1/4}J_0^{3/2}+J_0^2)+N+CM\}
$$
by I (16). The odd row derivative is $|z|(I_d+uu^T)/\mu$ and the coefficient has zero Taylor remainder. Completing the square gives the first inequality. The field error in value and spherical gradient on the whole sphere is at most $C(N+M+\sqrt k J_0)$ by I (16) and the bounded feature derivative. Division by $|Y_i|$ gives the second inequality, using upper derivatives at zero distance. The same calculation works with a common upper bound on the square roots of the masses plus one in place of $\sqrt k$.

### Uniform evolution and restriction

Start the deterministic even continuum with uniform directions and density $S_0$. Its odd moment vanishes by antipodal symmetry. Realize the actual initialization as
$$
 z_i(0)=\sqrt{S_0 U_i/m}\,\theta_i ,
$$
where the $\theta_i$ are independent uniform directions and the $U_i$ are independent $\chi_d^2/d$ variables, independent also of the directions. Use these same labels and multipliers whenever sampling a continuum. The first comparison takes direction $u(\tau,\theta_i)$ and mass $r(\tau,\theta_i)U_i/m$ from the uniform continuum, so $J_0(0)=0$. Run to
$$
 t_b=\log(\sqrt d/(C_B\sqrt k))
$$
for the sufficiently large fixed coefficient of II (10). The prescribed field and its upper curvature are bounded by $C A_0$ for $A_0=1+|S-k|+S/k$ of the continuum, as in I before (16). Here $d\ge2k$ and $\int_0^{t_b} A_0=O_B(\log d)$ by the estimate following I (19).

With probability $1-O(1/m)$ the initial real mass is at most $2S_0$ by the second moment of $U_i$. Loss monotonicity gives a bound $M_0=C\sqrt{S_0+k}$ on the real row norm. By I (18) and Markov's inequality,
$$
 N(t_b)^2+\int_0^{t_b}N^2\le d^{C(B)}m^{-9/10}
$$
except with probability $O(m^{-1/10})$. Up to $J_0=1/(1+M_0)$ the nonlinear terms in I (17) cost $O(J_0^2)$, so integration from zero gives $\sup J_0\le d^{C(B)}m^{-9/20}$. This excludes contact for large $P$. On this interval the comparison row norm is at most $M_0+1$ by the triangle inequality. The second inequality of (1) with $1+M_0$ up to a constant and Cauchy-Schwarz for $\int N$ give the same bound with a changed dimension exponent for $\sup_i\Delta_i$. Indeed the integrated forcing coefficient is at most $d^{C(B)}m^{-9/20}=o(1)$ and the other exponential factor is polynomial in $d$. Choose $H_B$ to bound the dimension exponents here and in $1+M_0$. Then $P>4(H_B+2)$ gives $J_0+\max_i\Delta_i\le m^{-1/5}$ at $t_b$. The sampled mass there differs from the continuum mass by at most $N(t_b)$ by the even mean.

Restart time at $t_b$. Write $p$ for the length of the teacher projection of a direction $u$, $v$ for its normalized projection and $u_j=u\cdot e_j$. Use $p_0,v^0$ for the original values and set $s_j=k(v_j^0)^2/2$, $s=\max s_j$. Call a label ordinary if $p_0\in[1/2,2]\sqrt{k/d}$. The deterministic estimates of II (10) and the paragraph on densities there give
$$
 S(t_b)=k+O(1),\qquad \mathbb E r(t_b)^2=O(k^2),\qquad
 c\le p\le1-c,\quad v_j=(1+O(q))v_j^0,\quad r\asymp k
$$
with the last three estimates for ordinary labels with $s\le A_1D$, for any fixed $A_1$. These estimates describe the continuum. At restart the real mass is $O(k)$ since the square roots of the real and sampled masses differ by at most $J_0$. Since $|b-b_0|\le m^{-1/5}$, the product residual is then $O(k)$, giving real mass $O(k)$ at all later times.

Retain as background the ordinary labels with $s\le\eta D$ for which every set of at least $k/2$ teacher indices carries at least $c_5$ of the squared norm of $v^0$. Use sufficiently small fixed $\eta,c_5>0$ as in II (11). Keep their original weights. Failures of the projection or subset condition and labels with $s>A_1D$ are exceptional. All other labels outside the background form the tail. Only the reference law is restricted. All real parameters continue along the original joint flow.

For the next deterministic evolution run the background alone. More generally, when line masses $a_j$ are added with equal weights at the two poles of each line, write $b_j$ for background second moments along the teachers, $kn$ for the total complementary second moment, $c_o=kn/(d-k)$, $X_j=a_j+b_j$ and $\ell=2(k-S)$. These scalar $b_j$ are separate from the linear parameter. Put
$$
 J(y)=\sqrt{1-y^2}+y\arcsin y-1,\qquad H(y)=J(y)-y^2/2,\qquad
 V(u)=\int_{\rm bg}r_w H(u\cdot w).
$$
The kernel in I is $1+J$. Its constant $J(1)$ is $1/2+\beta$ in our notation. Reflections and complement rotations give II (3),
$$
 h=-\ell/2+\tfrac12\sum_j(X_j-1)u_j^2+\tfrac12 c_o(1-p^2)
      -\sum_j(1-a_j)H(u_j)+V .
                                                               \tag{2}
$$
The power series gives $0\le H(y)\le\beta y^4$ and $y^2/6\le H'(y)/y\le(\pi/2-1)y^2$ with continuous quotients.

Without added line masses, through time $100k/D$, II (11) gives on the support
$$
 \max v_j^2\le4\eta q,\qquad p\ge c,\qquad
 1-p^2+|\ell|+|1-b_j|\le C((1+t)^{-1}+q),\qquad b_j=S/k-n .
                                                               \tag{3}
$$
Densities are comparable to $k$. By II (5) with $Q=O(q)$ and the improvement after II (11), for every test direction $V,u\cdot\nabla V$ and coordinate derivative quotients are $O(q)$, and $|\partial_j V/u_j|\le C/k$ on teacher coordinates. The improvement uses $\int_{\rm bg}r_w w_j^4\le C/k$ and sign averaging. All these estimates concern deterministic even fields.

### Sampling estimates

Choose a small fixed $\lambda>0$ and set
$$
 T_c=\frac{3k}{2h_*}+\frac{h_*}{4\beta},\qquad
 t_s=T_c-\frac{\lambda D}{4\beta}.
$$
Thus $4\beta T_c=2h_*$ and $t_s\asymp k/D$ lies below $100k/D$.

We need the sampled background error, including its odd output, to be at most $e^{-D/5}$ throughout $[0,t_s]$ and during subsequent deterministic continuations with admissible axis masses in $[0,1]^k$. For the latter assertion suppose the interval is common, of polynomial length in $k$, and the densities and total mass are polynomially bounded uniformly. We verify these hypotheses below. Excluded labels contribute zero. A background row contributes the feature $(\psi_u,u/\mu)$ times its sampled mass. Its expectation summed over the rows is the continuum output with zero odd part.

Truncate $U_i$ at two. The expected excess is $O(e^{-cd})$ by the chi-square exponential moment, so Markov's inequality controls the discarded empirical average uniformly, at tolerance $e^{-D/5}/8$ after multiplication by any fixed power of $k$, since $D=o(d)$. The deterministic truncation error satisfies the same bound. At fixed parameters and time the mean norm of the centred error is at most $k^C/\sqrt m$ by independence. Changing one sample changes this norm by at most $k^C/m$. The bounded differences inequality gives failure probability at most $2\exp(-m e^{-2D/5}/k^{C'})$ at tolerance $e^{-D/5}/4$ for large $k$. The vector field for directions, densities and axis masses has polynomial Lipschitz bound in the supremum norm by I (4), the density bound and summation over $k$ axes. Comparing any two admissible evolutions gives Lipschitz constant at most $\exp(k^C)$ for the truncated outputs and their means in initial axis masses and time. Use one admissible representative per occupied cube of side $\exp(-k^{C+2})$, increasing $C$ if needed. The logarithm of the number is polynomial in $k$, whereas $m e^{-2D/5}\ge e^{3D/5}$. A separate time mesh before the addition gives the same conclusion. This proves the claimed simultaneous estimate.

The projection and subset exclusions have probability $O(e^{-ck})$ by Gaussian squared norm tails and a union bound over subsets. For the latter, except with exponentially small probability fewer than $k/4$ of the teacher normals have modulus below a sufficiently small fixed constant and their total squared norm is at most $2k$. By polar integration the density of $s_j$ is proportional to $y^{-1/2}(1-2y/k)^{(k-3)/2}$ on $(0,k/2)$. The normalizing integral is bounded above and below by constants. The density is at most $Cy^{-1/2}e^{-y}$ and is comparable to this for $1\le y\le A_1D+2$ by $D^2\le k$. For the exceptional set $\mathcal E$ this gives
$$
 \mathbb P(\mathcal E)\le Ce^{-ck}+Ck e^{-A_1D},\qquad
 \mathbb E\sum_{i:\theta_i\in\mathcal E}r(t_b,\theta_i)U_i/m
 \le Ck\sqrt{\mathbb P(\mathcal E)}.
$$
Hence the sampled exceptional mass at restart is at most $e^{-A_2D}$ with high probability for any fixed $A_2$ by the second moment of $r(t_b)$, Cauchy-Schwarz and Markov's inequality, taking $A_1>2A_2+4$. We take $A_2$ large enough to absorb bounded log growth through $t_s=O(D)$ and leave at most $e^{-2D}$. The speed bound here follows from (2), (3) and field error at most one, independently of $A_1$.

With probability tending to one the following bounds hold for the sampled restart masses.

* Each unit integer bin $[y,y+1)$ meeting $[\eta D,A_1D]$ has tail mass at most $k^C e^{-y}$, and all tail labels have $s\le L_m+C\log k$. Indeed the expected bin mass is at most $Ck^2e^{-y}$, and the maximum follows by a union bound over $mk$ coordinates. Apply Markov's inequality with a factor $k^3$ for the bins.
* For every $j$ and both signs there are at least $c m D^{-1/2} e^{-h_*} k^{C_1}$ labels with that sign of $v_j^0$ and $s_j$ in the unit interval starting at $h_*-C_1\log k$, satisfying the projection and subset conditions, $1/2\le U_i\le2$, $\max_{l\ne j}(v_l^0)^2\le C\log k/k$ and $\sum_{l\ne j}(v_l^0)^4\le C/k$. Indeed conditional on $s_j$ the remaining normalized direction is uniform. The last two tests succeed jointly with probability at least $1/2$ by the coordinate tail and the fourth moment $3/((k-1)(k+1))$ on that sphere. The projection and radius are independent of $v^0$, and the absolute subset exclusion is negligible compared with the interval probability. The sign costs a factor two. Since $m\ge e^{h_*}$ and $D^{-1/2}\ge k^{-1/4}$, taking $C_1=7$ makes each mean count at least $k^5$ eventually. The variance is at most the mean, so the probability that any count falls below half its mean is at most $8k/k^5$. Call these labels selected. Each contributes at least $ck/m$ at restart and their total on each pole is at least $e^{-h_*-C\log k}$.

These sets are defined by the original labels and radii throughout. Each real mass at restart differs from its comparison mass by a factor $1+O(m^{-1/5})$. The direction error is $O(m^{-1/5})$ in Euclidean norm, hence also for the normalized teacher projection on ordinary tail labels by the lower bound on $p$. This is an additive estimate on coordinates.

### Arrival at the teacher lines

Use the sampled restricted background for the comparison up to $t_s$. Stop at the first contact of the total real mass outside the background with $e^{-.95\lambda D}$, the joint background distance with $k^{-10}$ or a background relative error with $k^{-2}$. The initial inequalities are strict for $\lambda\ll\eta$. The connecting segments have normalized teacher squares $O(q)$. The curvature and absolute field there are at most $C((1+t)^{-1}+q)$ by II (9) and (3), with integral $O(\log k)$. In (1) the nonlinear coefficient costs $O(k^{-2})$ per unit time up to contact. Integrating first the squared distance, then each relative inequality, bounds both errors by
$$
 k^C(m^{-1/5}+e^{-D/5}+e^{-.95\lambda D}).
$$
Here the omitted mass for (1) is the entire mass outside the background. This excludes the two distance tests and bounds the errors in value and angular velocity seen by every row by $e^{-.9\lambda D}$, for sufficiently small $\lambda$. The exceptional mass is therefore at most $e^{-2D}$.

We give the travel estimates both for real tail rows up to this stop and for rows driven passively from the sampled restart by the deterministic background through $t_s$. Call the latter proxy rows. They use $(\theta_i,U_i)$ and the deterministic continuum at restart, independently of the real trajectory after initialization. Write $E_d=e^{-.9\lambda D}$. For $\varphi=\arcsin p$, (2) gives
$$
 \varphi'\ge(n-Cq)\sin\varphi\cos\varphi-E_d .
$$
Indeed the unperturbed derivative of $\log(p/\sqrt{1-p^2})$ is $1-b_j+c_o$ plus the nonnegative weighted average of $H'(pv_j)/(pv_j)$ and an $O(q)$ error. Here the $b_j$ agree. The scalar solution without the additive error has odds comparable to the background odds by (3), since the background log odds derivative is $n+O(q)$ and $qt_s\le100$. The scalar Lipschitz coefficient has integral $O(\log k)$ since $n\le C((1+t)^{-1}+q)$. Starting the comparison angle at the row's restart angle, the positive part of its excess over $\varphi$ is at most $k^C t_s E_d$ by Gronwall's inequality. This uses the angle inequality only for $0<p<1$ and excludes contact with $p=0$. At $p=1$ the excess is zero. Consequently
$$
 p\ge c,\qquad 1-p^2\le C((1+t)^{-1}+q).
                                                               \tag{4}
$$
In the normalized projection the common scalar and quadratic terms cancel. With $F(y)=H'(y)/y$ the teacher velocities are
$$
 v_j'=v_j\left(F(pv_j)-\sum_l v_l^2 F(pv_l)+O(1/k)\right)+O(E_d)
                                                               \tag{5}
$$
by the improved quotient bound. Put $x=\max_j v_j^2$. Up to a small fixed $x_0$, the expansion $F(y)=y^2/6+O(y^4)$ gives almost everywhere
$$
 x'\le x^2/3+C x^3+C x/k ,
$$
since $x\ge1/k$. For a tail label $s\ge\eta D$, the initial maximum modulus is of order $\sqrt q$ by the restart bounds, so the additive coupling error is $o(q)$ relative to that maximum. Start the equality solution at $x(0)=(2s/k)(1+O(q))$ and denote its time to $x_0$ by $t_*$. By scalar comparison the row cannot reach $x_0$ earlier. Its reciprocal speed differs from $3/x^2$ by at most $C(1/x+1/(kx^3))$. Thus
$$
 t_*=\frac{3k}{2s}+O(\log k+k/D^2)=\frac{3k}{2s}+O(\log k).
                                                               \tag{6}
$$
The initial relative error costs $O(qk/s)=O(1)$. The integral of the scalar solution up to $t_*$ is $O(\log k)$ by its lower speed $x^2/3$.

Write $U=\sum_j H(u_j)$. By (2), (3), $\int_0^{t_s}|h+U|\le C\log k$ along any path. We have $U\le\beta x$ and $U\le\beta$. Consequently
$$
 \log(r(t)/r(0))\le4\beta(t-t_*)_++C\log k .
                                                               \tag{7}
$$
For each unit of time after $t_*$ with $\max_j u_j^2\le.99$ one can subtract $.04\beta$ since then $\sum_j u_j^4\le.99$.

For a selected label the designated square $z=v_j^2$ reaches $x_0$ by $3k/(2s)+O(\log k)$ if the interval lasts that long. In fact (5) keeps each other modulus below twice its starting value plus $e^{-.85\lambda D}$ until that hit and for any fixed additional duration within the interval. Up to such a contact the upper relative coefficient $C(v_l^2+1/k)$ has integral $O(t_s\log k/k)=o(1)$ and the integrated additive error is $O(t_s E_d)$. The other fourth powers thus sum to $O(1/k)$. By (4), (5),
$$
 z'\ge p^2z^2/3-Cz^3-Cz/k-C E_d\ge c z^2
$$
while $z(0)/2\le z\le x_0$, using $kz(0)\to\infty$ and small $x_0$. This excludes exit at the lower end. Integrating the upper bound for $(1/z)'$ gives $1/z(t)\le1/z(0)-t/3+O(\log k)$ because the integrals of $1-p^2$, $z$, $1/(kz)$ and $E_d/z^2$ are respectively $O(\log k),O(\log k),O(k/s^2),o(1)$. From $x_0$ to $.995$ the leading speed $2z(1-z)F(p\sqrt z)$ is bounded below by a positive constant and the error is $O(1/k)$. By (6) the time is already at least $c k/D$, so (4) gives raw square at least $.99$. The leading sign is preserved by the lower bound on $z$.

Any tail row entering this cap has passed $x_0$ and hence has $\ell,1-b_j=O(q)$ at entry and subsequently. In the background field the transverse coordinates have log speeds relative to the leader bounded above by a negative constant. The leader gains at least $.99/6$ in $F$, each other teacher gains at most $.01(\pi/2-1)$, and the complement has no such term. The remaining differences are $O(q)$. Thus the ratio $w$ of transverse norm to leader modulus satisfies $w'\le-cw+C E_d$, also in upper derivative form at zero. The cap persists and $\beta-U$ has bounded integral after entry since $|\nabla U|\le C$, the distance to the pole is at most $Cw$, and $t_s E_d=o(1)$. Before entry $U\ge0$. This gives for selected rows provided the stopped interval extends to $t_s$
$$
 \log(r(t_s)/r(0))\ge4\beta(t_s-3k/(2s))-C\log k .
                                                               \tag{8}
$$

To exclude the mass stop, sum (7) over the bins. Up to $t_*$ a row grows by at most a polynomial. For $t>t_*$ the mass at $t$ contributed by rows in a bin with this property is at most $k^C\exp(4\beta t-\inf_{\rm bin} f)$, where the infimum is over the tail range and
$$
 f(s)=s+6\beta k/s=2h_*+(s-h_*)^2/s .
$$
Rounding costs $O(1)$ since $s\ge\eta D$ and $k/D^2=O(1)$. Hence the total tail mass through $t_s$ is at most $k^C(e^{-\eta D}+e^{-\lambda D})$, strictly below the stop even with the exceptional mass added. All estimates now hold through $t_s$.

Assign each tail row entering a cap by $t_s-\eta D/(32\beta)$ to that signed pole. Use the same rule separately on proxy rows. Rows with $t_s-t_*<\eta D/(16\beta)$ have total mass at most $e^{-\eta D/2}$ by (7), since the extra growth exponent is at most $\eta D/4$ against the initial cost $\eta D$. Among the others any row missing the deadline spends at least $\eta D/(32\beta)$ after $t_*$ outside the caps and thus saves at least $\eta D/800$ in (7). For selected rows
$$
 t_s-3k/(2s)=(h_*-\lambda D)/(4\beta)+O(\log k),
$$
so they enter before the deadline for small $\eta,\lambda$. Combining (8) with their restart mass and using cap contraction gives, for the actual grouped masses $a_j^\pm$ and $a_j^s=a_j^++a_j^-$,
$$
 \begin{gathered}
 k^{-C}e^{-\lambda D}\le a_j^\pm\le a_j^s\le k^C e^{-\lambda D},
 \qquad M\le e^{-(\lambda+\kappa)D},\qquad
 \text{angle to the assigned pole}\le e^{-.8\lambda D},\\
 J_{\rm bg}+\max_{\rm bg}\Delta_i\le 2 e^{-.9\lambda D}.
 \end{gathered}                                                 \tag{9}
$$
Here $M$ now counts only ungrouped rows outside the background, and $J_{\rm bg}$ includes $b-b_0$. The tail bounds hold for proxies as well, with omission measured just on the proxy tail. Choose $\kappa$ below half the smaller fixed mass saving and $\lambda$ small enough for $\kappa>4\lambda$, the contraction estimate and the deterministic continuation below. All choices of $\eta,A_2,A_1$ and the travel constants can precede this choice.

### Independence and the largest row

We show that for any fixed $R>0$ one can choose $A$ so that with high probability
$$
 \max_j |d_j^s|/a_j^s\le k^{-R},\qquad d_j^s=a_j^+-a_j^- .
                                                               \tag{10}
$$
The groups defined by the joint flow may depend on all initial signs. We first control the error in using the proxy groups.

Fix $\nu>0$ sufficiently small compared with $\eta$. Discard tail labels whose second largest $(v_j^0)^2$ exceeds $\nu q$ for this comparison. For a fixed $j$, conditional on $s_j$ in a specified bin and without conditioning on maximality, the remaining normalized direction is uniform. The probability of a specified second square exceeding $\nu q$ is at most $C e^{-c\nu D}$ by the sphere tail. Thus the expected sampled mass of these labels in bin $y$ is at most $C k^3 e^{-y-c\nu D}$, using the restart density bound on the tail and summing over ordered pairs. Taking $0<c_\nu<c\nu$ and applying Markov's inequality gives simultaneous sampled bin mass bounds $k^C e^{-y-c_\nu D}$. By (6), (7) and the bin sum the discarded mass at $t_s$ is at most $e^{-(\lambda+c')D}$ for both evolutions, for some $c'>0$.

For each remaining proxy the leading square $z$ starts above $\eta q$. The other moduli stay at most twice their starting values up to the hit of $x_0$ and for a fixed additional duration within the interval. Indeed up to first contact the upper relative speed in (5) with zero additive error has integral at most $C(\nu q+1/k)t_s$, smaller than $\log 2$ for small $\nu$. Their fourth powers sum to at most $C\nu q$. Hence
$$
 z'\ge p^2 z^2/3-Cz^3-Cz(\nu q+1/k)\ge c z^2
$$
up to $x_0$ by first working above $z(0)/2$. The leader stays largest and $\int z=O(\log k)$ up to that hit or the endpoint. From $x_0$ to any fixed level below one takes bounded time if available, by the leading speed following (7) with error $O(\nu q+1/k)$. In view of (4), (6), a level sufficiently close to one places the proxy in an arbitrarily small fixed neighbourhood of the pole, where it stays by cap contraction.

For a unit tangent $\xi$ the upper bound for $\nabla_s^2(-h)[\xi,\xi]$ is
$$
 C((1+t)^{-1}+q+\max_j u_j^2).
$$
Indeed in (2) discard the negative projected ambient Hessian of $-V$ by convexity and use $u\cdot\nabla V=O(q)$. For $U$ use the spherical Hessian formula
$$
 \nabla_s^2 U[\xi,\xi]=\sum_j H''(u_j)\xi_j^2-\sum_j u_j H'(u_j)
$$
with pole values taken by continuity. Use $H''(y)=O(y^2)$ for $|y|\le1/2$ and $\xi_j^2\le1-u_j^2$ for the at most four larger coordinates. Near a pole the projected second derivative of its $H$ term is $O(\sqrt{1-u_j^2})$, and the spherical correction tends to $-H'(1)=-(\pi/2-1)$. The other teacher terms are small there. Thus after time $c k/D$ the Hessian of $-h$ has a strictly negative upper bound in a sufficiently small fixed pole neighbourhood.

For each remaining label stop the angular distance between the real row and its proxy at $k^{-2}$. The first variation of distance along the joining short geodesic bounds its upper derivative by the supremum of this Hessian on the arc times the distance, plus $C E_d$. This follows by integrating the tangential derivative of the field along the arc, and by the velocity bound at coincidence. The maximum square on the arc changes by $O(k^{-2})$ from the proxy value. The positive rate integral is $O(\log k)$ before $x_0$, bounded during the transition and zero once the proxy is in a smaller pole neighbourhood. Gronwall's inequality with the restart error $O(m^{-1/5})$ excludes contact and gives distance at most $e^{-c''D}$. The log mass ratio has the same bound with a smaller $c''>0$ by integration, since (2), (3) and the derivative quotients bound the spherical gradient uniformly.

When both rows are grouped their poles therefore agree. When only one is grouped the other contributes to the omitted mass and their masses are comparable. A common group contributes at most $C e^{-c''D}$ times its proxy mass to the absolute error from matched rows. The total error from unmatched rows is at most a constant times the two omitted masses. Thus the sum of absolute errors is at most
$$
 C k^{C+1}e^{-(\lambda+c'')D}+C e^{-(\lambda+\kappa)D}
      +C e^{-(\lambda+c')D},
$$
where the last term accounts for the discarded labels. We obtain
$$
 \sum_j |d_j^s-\widetilde d_j|\le e^{-(\lambda+c_1)D}
                                                               \tag{11}
$$
for some $c_1>0$, where $\widetilde d$ is the signed mass vector of the remaining grouped proxies.

The chi-square exponential moment at $1/4$ and a union bound give $\max_i U_i\le C(1+L_m/d)$ with high probability. By (6), (7) and $s\le L_m+C\log k$, the largest proxy tail mass is at most
$$
 k^C(1+L_m/d)
 \left[e^{-L_m}+e^{-\lambda D}
 \exp\left(2h_*-L_m-\frac{h_*^2}{L_m+C\log k}\right)\right].
                                                               \tag{12}
$$
The first term covers $t_s\le t_*$. For $t_s>t_*$ use the second term regardless of cap entry. Since $h_*\le L_m$, replacing $L_m+C\log k$ in the denominator by $L_m$ costs at most $C\log k$ in the exponent. The exponent is therefore at most
$$
 -\frac{(L_m-h_*)^2}{L_m}+C\log k .
$$
If $D=L_m<\sqrt k$, the saving before the logarithmic cost is at least $A^2\log(2k)$ because $(L_m-h_*)^2\ge A^2\sqrt k\log(2k)$ and $L_m<\sqrt k$. Here $1+L_m/d\le2$. If $D=\sqrt k$, it is at least $(1-\sqrt{6\beta})^2 L_m$. This linear saving absorbs any fixed power of $k$ and the multiplier $1+L_m/d$, even for arbitrarily large widths. Also $L_m-\lambda D\ge(1-\lambda)L_m$. Thus the bound in (12) is at most $k^{-R_1} e^{-\lambda D}$ for any fixed $R_1$ on choosing $A$ sufficiently large.

Condition on the individual unoriented initial lines and radii. Proxy membership, unsigned destination and mass are fixed, since the deterministic fields commute with antipodal reversal. The orientations are conditionally independent fair signs by the product Gaussian law. In particular the remaining signed proxy contributions are independent centred vectors on this conditioning, even when several rows are sent to the same line. The total and maximum proxy mass bounds can be tested on these conditioning data alone. On their event,
$$
 \mathbb E\big[|\widetilde d|^2\mid\text{lines and radii}\big]
   =\sum_{\rm retained\ grouped\ proxies} r_i(t_s)^2
   \le k^{C-R_1}e^{-2\lambda D}.
$$
If $k^{-C_2}e^{-\lambda D}$ is the lower bound in (9), take $R_1>C+2R+2C_2+4$. Conditional Markov's inequality at norm $\tfrac12 k^{-R-C_2}e^{-\lambda D}$ gives failure probability $o(1)$. Intersecting afterwards with (9), (11) proves (10). No sign independence is asserted for the actual groups.

### Growth of the sign imbalance

At $t_s$ adjoin the actual totals $a_j^s$ as line masses to the deterministic background. Evolve this reference by the even equations. We specify the deterministic continuation used from II. Allow all initial vectors with $|\log a_j^s+\lambda D|\le C_3\log k$ for the fixed constant required by (9). They meet the mass conditions of II (13), (14) with all indices in the set there. Indeed the largest log mass minus the smallest is at most $2C_3\log k$ and $W_0,J_1\asymp\log k$. The background is exactly the one of II (11), and $h_c$ of II equals $h_*$. The constants in the deterministic estimates are uniform over these vectors.

Measure time from the addition. Up to the first hit $T_p$ of $\max_j a_j=k^{-10}$ the estimates from II (19), (20) leading to (21) give
$$
 |\ell|+n+\max_j|1-X_j|=O(q),\qquad
 \max_{\rm bg,\,j}u_j^2=O(q),\qquad
 (\log a_j)'=4\beta+O(q),\qquad
 T_p=\lambda D/(4\beta)+O(\log k).
                                                               \tag{13}
$$
Indeed the axis rate is $2[\ell+(1+2\beta)(1-a_j)-b_j-2V(e_j)]$. The addition changes mass by $o(q)$, and the estimates preceding II (21) hold up to the earlier of the hit and $\lambda D/(2\beta)$ for sufficiently small $\lambda$. The integrated rate error is then $O(qD)=O(1)$. At the proposed upper time the leading increment would be $2\lambda D$, forcing the hit earlier. At the hit $k^{-C}\le a_j\le k^{-10}$, $b_j=1+O(q)$ and the log spread is $O(\log k)$. With $v=t-T_p$ the estimates II (23), (27), (29) give $a_j\le2$ and
$$
 |\ell|+\max_j |1-a_j|+\max_j b_j+n
 \le C/(1+(v-W)_+),\quad W=O(\log k),\qquad 0\le v\le k^{100}.
                                                               \tag{14}
$$
Here $W=t_0+J_2$ in II, with $t_0=O(W_0)$ by the growth argument after II (23). The background densities are polynomially bounded throughout. Before $T_p$ this follows from (2), (13), and subsequently from the bounds before and in II (29), since $J_2=O(J_1)=O(\log k)$ there. Thus the simultaneous sampling estimate applies through the common endpoint $t=k^{100}/2$ measured from addition, including the sample dependent choice of initial vector. These moment estimates are used solely on the even reference.

Use the sampled background of this reference. Place each grouped comparison row on its assigned signed pole at its actual mass at grouping, and keep $b=b_0$ in the comparison. All these rows follow the prescribed even field. For a comparison row on line $j$ its mass at time $t$ is its mass at grouping times $a_j(t)/a_j^s$, since the even field has identical values at opposite poles and zero angular velocity there. Each group reproduces its even line output exactly and its comparison pole fractions stay fixed. Its contribution to the product discrepancy, summed over lines, has norm
$$
 N_{\rm pole}(t)=\mu^{-1}\left(\sum_j(a_j(t)d_j^s/a_j^s)^2\right)^{1/2}
 \le C k^{1/2-R} a_{\max}(t),\qquad a_{\max}=\max_j a_j .
                                                               \tag{15}
$$
In particular (13) gives $N_{\rm pole}(t)=e^{4\beta t+O(qt)}N_{\rm pole}(0)$ up to $T_p$. Its amplification there is $e^{\lambda D+O(\log k)}$. When $a_j$ reaches a fixed positive level, the absolute signed comparison mass on that line has grown by a factor $1/a_j^s$ times that level. The fractional imbalance is unchanged. We use $N\le e^{-D/5}+N_{\rm pole}$ with its time dependence below.

The comparison mass is $O(k)$ since the reference mass is at most $2k$ and the even mean bounds the sampled background mass error by $e^{-D/5}$. The real mass bound already holds. Initially $J_0\le e^{-.89\lambda D}$, because the cost of moving the grouped rows is at most $e^{-.8\lambda D}\sqrt{\sum_j a_j^s}$ in addition to the background distance in (9). Every retained relative error is at most $2e^{-.8\lambda D}$.

Up to $T_p$ stop at $J_0=k^{-10}$, $M=k^{-10}$ or any $\Delta_i=k^{-2}$. By (2), (13) we have $h\ge-\beta-O(q)$ everywhere, $h=-\beta+O(q)$ on axes and $|h|=O(q)$ on the background. The field error in (1) is $o(1)$ up to contact for large fixed $R$. Hence
$$
 M(t)\le e^{-(\lambda+\kappa)D+(4\beta+o(1))T_p}\le e^{-\kappa D/2}.
$$
On background segments II (9) gives curvature $O(q)$. On pole segments it is at most $2\beta+C(q+k^{-2})$. To see this, the negative row Hessian has blocks $-2h$, $-\nabla_s h$ and $-2hI-\nabla_s^2 h$. At distance $O(k^{-2})$ from the axis, (2) and II (5) give radial block $2\beta+O(q+k^{-2})$ and off-diagonal norm $O(q+k^{-2})$. The tangential block is smaller than the radial scalar times the identity by a fixed positive multiple of the identity, since $\nabla_s^2(-h)\le[-(\pi/2-1)+O(q+k^{-2})]I$ there. This uses the projected derivative estimate before (11), with $a_j\le k^{-10}$ and the favourable sign of the projected Hessian of $-V$. This proves the claimed bound. In particular the positive part of $\mathcal A_i+2h(\widehat Y_i)$ in (1) can be bounded by $C(q+k^{-2})$ on all segments.

The squared distance has upper rate $4\beta+o(1)$ including the nonlinear terms. For $0\le s\le t\le T_p$,
$$
 a_{\max}(s)\le a_{\max}(t)e^{-(4\beta-Cq)(t-s)}
$$
by (13). Thus the convolution of $a_{\max}^2$ with the squared distance growth factor is at most
$$
 a_{\max}(t)^2\int_0^t e^{(-4\beta+o(1))(t-s)}\,ds\le C a_{\max}(t)^2.
$$
The remaining terms after taking square roots cost at most
$$
 e^{(2\beta+o(1))T_p}
 \left[e^{-.89\lambda D}+C\sqrt{T_p}(e^{-D/5}+e^{-\kappa D/2})\right]
 \le e^{-.3\lambda D}.
$$
We conclude that
$$
 J_0(t)\le e^{-.3\lambda D}+C k^{1/2-R}a_{\max}(t).
                                                               \tag{16}
$$
In the relative inequality the integrated upper coefficient is $O(1)$ since $qD\le1$. Using $1+\Delta_i\le2$ and $\int_0^t a_{\max}(s)\,ds\le C a_{\max}(t)$ gives relative errors at most $e^{-.25\lambda D}+C k^{1-R}a_{\max}(t)$. All three stops are excluded for large fixed $R$.

From $T_p$ to the common endpoint stop at $J_0=k^{-300}$ or $M=k^{-300}$, choosing $R$ large enough for strict initial bounds. By II (8) the global curvature and $|h|$ are bounded by
$$
 C(|\ell|+\max_j|1-a_j|+\max_j b_j+c_o)
$$
with integral $O(\log k)$ by (14). The integrated error in omitted log growth is $o(1)$ by (1), (15) and $k^{100}\sqrt k\,k^{-300}=o(1)$, for $R>400$. The integrated nonlinear coefficient in (1) is also $o(1)$. In particular, writing $G_1$ for an upper bound on the integral of the displayed bound, we have
$$
 \sup M\le e^{4G_1+o(1)-\kappa D/2},\qquad
 \sup J_0\le e^{G_1+o(1)}
 \left[J_0(T_p)+Ck^{50}(e^{-D/5}+k^{1/2-R}+\sup M)\right].
$$
The factor $k^{50}$ bounds the square root of the duration. Thus
$$
 \sup(M+J_0)\le k^{C_4}(e^{-cD}+k^{1/2-R})
$$
up to the stop, for a fixed $C_4$ independent of $R$. Zero omitted mass stays zero. Choose $R>C_4+401$, then $R_1$ and $A$ as above. This excludes both stops and gives error $o(k^{-300})$ throughout this last interval.

### Entry and convergence

At the common endpoint $v-W\ge k^{100}/3$ for large $k$. By (14) the prescribed residual has norm at most
$$
 \sqrt{\pi/2}\left(\sum_j|1-a_j|+\sum_j b_j+kn\right)\le C k^{-99}.
$$
The joint discrepancy is at most $C(\sqrt k J_0+M+N)=o(k^{-100})$. Thus $\mathcal L\le C k^{-198}\le\epsilon_0$ eventually. Original time is $O_B(\log d+k^{100})$ including the clock conversion, bounded by $d^C$.

For completeness let $L$ be the half squared loss of the same rows in the absolute value model and $\zeta=b-b_0+p_z/2$. In original time $\mathcal L=L/4+|\zeta|^2/2$. In this sublevel $\sqrt{2L}\le\sqrt{8\epsilon_0}\le2^{-152}k^{-13}$ and the even mean gives $S\le k+1$. The even bound following I (23) is $\|\nabla_Z L\|\ge2^{-78}k^{-7}L^{3/4}$. It holds in the actual orientations since reversing a row preserves the even gradient norm. The linear gradient is $\zeta$ and the odd row gradient is $\sqrt{r_i}(I_d+u_i u_i^T)\zeta/2$. Consequently
$$
 |\zeta|\le\|\nabla\mathcal L\|,\qquad
 \|\nabla_Z L\|/4\le(1+\sqrt S)\|\nabla\mathcal L\|.
$$
Since $\mathcal L^{3/4}\le L^{3/4}+|\zeta|$ here, $\|\nabla\mathcal L\|\ge c_k\mathcal L^{3/4}$ for some $c_k>0$. Loss dissipation forces loss to zero and differentiation of $\mathcal L^{1/4}$ bounds the remaining path length by $4\mathcal L^{1/4}/c_k$. A zero loss is stationary. This length includes motion of $b$, so all parameters converge and continuity gives a fit. In particular $b_\infty=b_0-\tfrac12\sum_i |z_i(\infty)| z_i(\infty)$.

The choices are compatible. Fix the restart coefficient, $\eta,c_5$, the exceptional mass exponent and $A_1$ first. The cap estimates allow $\kappa$ and then $\lambda$ to be fixed as above, also meeting the requirement preceding II (21). The exponents in (9) now fix the admissible range for the continuation. Since $W_0,J_1\asymp\log k$, the smallness requirements in II for $W_0/D$ hold eventually for any fixed constants. The deterministic continuation and $C_4$ are independent of $R,R_1,A$. Choose these three in that order. The bounded range and the uniform comparison impose fixed lower bounds on $P$ depending only on $B$.

For example, let $x=\log d$ and $k=\lfloor x^3/(3\log x)\rfloor$. Then $k\log(2k)\le x^3$ eventually, yet $h_*/x\to\infty$. The two width conditions both apply in this range.

Finally take one $P$ satisfying the preceding lower bounds on $P$ and $P>\sqrt{6\beta}$. For $k\le(\log d)^2$ the width bound on $L_m$ has right hand side at most
$$
 \sqrt{6\beta}\log d+A\sqrt{\log d}\sqrt{\log(2(\log d)^2)}
 =(\sqrt{6\beta}+o(1))\log d .
$$
The dimension condition also holds eventually. This proves the stated consequence with the same $P$.
