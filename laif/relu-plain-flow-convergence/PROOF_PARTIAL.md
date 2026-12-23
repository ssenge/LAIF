# Simultaneous concentration for independent ReLU rows

## Theorem

Fix $B\ge1$. There are constants $P_0,C_B,C,c,c_t,c_L>0$ depending only on $B$ with the following property. All logarithms are natural. Let $d$ tend to infinity through integers. Take any fixed $P\ge P_0$, $m=\lceil d^P\rceil$, $d^{-B}\le S_0\le Bd$, $1\le k\le d$, and put
$$
 D=\log m,\quad q=D/k,\quad L=k/D^2,\quad W=(1+L)\log k.
$$
Assume that $k$ is an integer, $k\to\infty$ and
$$
 \log\log k\le L\le c_L\log k/\log\log k.                         \tag{1}
$$
For orthonormal $e_1,\ldots,e_k$ in $\mathbb R^d$, arbitrary $b_*\in\mathbb R^d$ and $X\sim N(0,I_d)$, let
$$
 f=b^TX+\sum_{i=1}^m |z_i|(z_i^TX)_+,\qquad
 f_*=b_*^TX+\sum_{j=1}^k(e_j^TX)_+,\qquad
 \mathcal L=\tfrac12\mathbb E(f-f_*)^2.
$$
Run Euclidean gradient flow of $\mathcal L$ in $(Z,b)$, $Z=[z_i]$, from independent $z_i\sim N(0,S_0 I_d/(md))$ and $b=b_0=b_*+\frac12\sum_j e_j$. Use the Euclidean norm on all parameters together, with the Frobenius norm on the matrix block. Use time $\tau=t_{\rm original}/(2\pi)$. Write
$$
 \beta=\pi/2-3/2,\quad \delta=2\beta,\quad g=1+\delta=\pi-2,\quad
 t_b=\log\frac{\sqrt d}{C_B\sqrt k},\qquad T_c=\frac{3k}{2D}+\frac D{4\beta}.
$$

For each choice of the deterministic data there is a deterministic start $\tau_0$ with $|\tau_0-(t_b+T_c)|\le CW$. With probability $1-o(1)$ over the initial rows, all the following bounds hold on the same event. For every $\tau\in[\tau_0,\tau_0+c_t\log k]$ and every $1\le j\le k$,
$$
 \sum_{i:\ \min_{\sigma=\pm1}|u_i-\sigma e_j|\le k^{-1/10}}r_i
      \ge 1-C/\log k,\qquad r_i=|z_i|^2,\quad u_i=z_i/|z_i|.
$$
On this interval
$$
 \frac{ck}{(\log k)^{2g}}\le\mathcal L\le\frac{Ck}{(\log k)^2},
 \qquad \|\nabla\mathcal L\|\ge\frac{c\sqrt k}{(\log k)^{3g/2}} .
$$
The upper loss bound holds for every $\tau\ge\tau_0$. The failure probability tends to zero uniformly over the indicated data for fixed $P$. The same constants and conclusions apply uniformly even when $P\ge P_0$ varies with $d$, provided $k\log(2k)\le(\log d)^3$.

## Scales and equations

Write [I](PROOF.md), [II](PROOF_POLY.md) and [R](PROOF_RELU.md) for the background proofs. We use the comparison inequalities and initial coupling in R, and the deterministic even evolutions in II. The normalized even equations in II (1) coincide with the even part of the equations in our clock. We invoke no finite-width convergence theorem from these files.

Throughout, constants in estimates may change from line to line and may depend on $B$ and previously fixed choices. The symbols $c,C$ in the conclusion can be chosen by taking a minimum and a maximum at the end. For fixed $P$, (1) gives $k\log(2k)\le C_P(\log d)^2(\log k)^2=o((\log d)^3)$, since $\log k=O_P(\log\log d)$. Henceforth use just $k\log(2k)\le(\log d)^3$ and $m\ge d^{P_0}$ besides (1). Thus $d$ exceeds every fixed power of $k$, $\log d\le D$, and, uniformly for $c_L\le1$,
$$
 D=o(\sqrt k),\quad D\ge\sqrt{k/\log k},\quad qD=1/L,\quad
 W=O(\log^2 k)=o(D),\qquad qW^n=o(1)
$$
for every fixed $n$. In particular $D^2/k=1/L\to0$, so both $\min(\sqrt k,\log m)$ and $\min(\sqrt{6\beta k},\log m)$ in II equal $D$ eventually.

Let $\mu=\sqrt{2/\pi}$, $\psi_u=|u^TX|/\mu$, $P_T=\sum e_je_j^T$,
$$
 S=\sum r_i,\quad C_z=ZZ^T,\quad p_z=\sum r_i u_i,\quad
 G=\sum r_i\psi_{u_i}-\sum_j\psi_{e_j},\qquad
 \mu^2\omega=p_z+2(b-b_0),\qquad \ell=2(k-S).
$$
The inner product of two features at unit directions of correlation $t$ is $1+J(t)$, where
$$
 J(t)=\sqrt{1-t^2}+t\arcsin t-1,\qquad K(t)=J(t)-t^2/2,\qquad b_H=K'(1)=\pi/2-1 .
$$
The series of $K$ has nonnegative coefficients, starts with $t^4/24$, and $K(1)=\beta$. In particular $0\le K(t)\le\beta t^4$, $t^2/6\le K'(t)/t\le b_H t^2$, with continuous quotients. Put $h(u)=\langle G,\psi_u\rangle$, $\Phi(u)=h(u)+u\cdot\omega$. Write $u_{ij}=u_i\cdot e_j$ and $\omega_j=\omega\cdot e_j$. By R, under "The joint equations and comparison", and I (4) with the regularity argument following it, the solution exists globally, all radii stay positive at finite times almost surely, and
$$
 4\pi\mathcal L=\|G\|^2+\mu^2|\omega|^2,\quad
 (\log r_i)'=-4\Phi(u_i),\quad u_i'=-\nabla_s\Phi(u_i),\quad b'=-2\omega .
$$
Indeed $f-f_*=(\mu G+\mu^2\omega^T X)/2$ is the sum of orthogonal even and odd parts. The objective generating the flow in $\tau$ is $2\pi\mathcal L$. Primes denote derivatives in this clock and $\nabla_s$ the spherical gradient. Combining these equations gives
$$
 z_i'=(\ell I+P_T-C_z)z_i+T_i-|z_i|[\omega+(u_i\cdot\omega)u_i],       \tag{2}
$$
where $T_i$ is the contribution of the kernel $K$ to the velocity of $z_i$. Add the student contribution and subtract the teacher contribution. For a list of nonnegative masses $s_l$ and unit directions $\nu_l$, the contribution divided by $|z_i|$, at $u=u_i$, is
$$
 -\sum_l s_l K'(t_l)\nu_l+u\sum_l s_l[t_lK'(t_l)-2K(t_l)],
 \qquad t_l=u\cdot\nu_l .                                             \tag{3}
$$
Indeed $z_i'=|z_i|(-2\Phi u_i-\nabla_s\Phi)$, so for a quadratic field $u^THu/2$ with $H$ symmetric the two scalar terms cancel and the result is $-Hz_i$. Differentiating $p_z$ gives
$$
 \mu^2\omega'=-[(S+4)I+3C_z]\omega+\mathcal F,\qquad
 \mathcal F=\sum_i\bigl[|z_i|z'_{i,\mathrm{even}}-2r_i h(u_i)u_i\bigr], \tag{4}
$$
where $z'_{i,\mathrm{even}}$ omits the last term of (2). In fact $(r_i u_i)'=|z_i|z_i'-2r_i\Phi(u_i)u_i$, with odd part $-r_i(I+3u_i u_i^T)\omega$.

## From initialization to small groups

### Continuum and coupling

Realize the draws by $z_i(0)=\sqrt{S_0 U_i/m}\,\theta_i$ with independent uniform directions and independent $U_i\sim\chi_d^2/d$. Use the even continuum of II with uniform directions and initial density $S_0$ per probability label. Its odd output is zero by reversal. A sampled prescription uses the same labels throughout, multiplying the evolving density by $U_i/m$. A restriction keeps the original weights.

We detail the scope of the comparison. In R (1), let $J_d$ be the Euclidean discrepancy of retained parameters including $b-b_0$, $\Delta_i$ the row error divided by prescribed length, $M_d$ the omitted real mass and $N_d$ the discrepancy of the sampled prescription from its continuum in the product output $(G,\mu\omega)$. For masses $O(k)$ the estimates are
$$
 \begin{aligned}
 (J_d^2)'/2&\le A J_d^2+C(N_d^2+M_d^2+\sqrt k J_d^3+J_d^4),\\
 \Delta_i'&\le (A_i+2h_d(\widehat Y_i))\Delta_i+
 C(1+\Delta_i)(N_d+M_d+\sqrt k J_d).
 \end{aligned}                                                       \tag{5}
$$
Here $h_d$ is the prescribed even field, $Y_i$ is the corresponding sampled parameter, $\widehat z=z/|z|$ for $z\ne0$, and $\Delta_i=|z_i-Y_i|/|Y_i|$. Take $A=\max_i A_i$, where $A_i$ bounds zero and the largest Hessian eigenvalue of $-|z|^2h_d(\widehat z)$ on the nonzero part of the row segment. Split the segment at zero if necessary. We use upper right derivatives for norm inequalities, including at zero. The value and angular velocity errors everywhere are $O(N_d+M_d+\sqrt k J_d)$. These pathwise estimates use the zero prescribed odd field.

Choose $C_B$ as in II (10). In R, under "Uniform evolution and restriction", the comparison through $t_b$ is independent of the lower bound on $\log m$ in R's theorem. For clarity, write $S_{\rm un}$ for the uniform continuum mass. By the bounds before I (16) and after I (19) we can take $A_i$ such that $A+|h_d|\le C(1+|S_{\rm un}-k|+S_{\rm un}/k)$ with integral $O_B(\log d)$, since $d\ge2k$. By I (18) and Markov's inequality,
$$
 N_d(t_b)^2+\int_0^{t_b} N_d^2\le d^{C(B)}m^{-9/10}
$$
except with probability $O(m^{-1/10})$. With probability $1-O(1/m)$ the initial mass is at most $2S_0$. The initial product residual then has norm at most $C(S_0+k)$, since $b=b_0$. Loss decrease and $|S-k|\le\|G\|$ give $\|Z\|_F\le M_0=C\sqrt{S_0+k}$. Until $J_d=1/(1+M_0)$ the sampled array has norm at most $M_0+1$. Thus in (5) with no omissions we can replace $\sqrt k$ by $C(1+M_0)$, as in the proof of R (1) using I (16). Integrating the first inequality from zero absorbs the nonlinear terms at bounded rate. This gives $\sup J_d\le d^{C(B)}m^{-9/20}$. In the second inequality the integral of $N_d+(1+M_0)J_d$ is also at most $d^{C(B)}m^{-9/20}$ by Cauchy-Schwarz, with a possibly larger exponent. Provided this last bound is at most one, the factor $1+\Delta_i$ costs at most a constant extra factor in Gronwall's inequality. As in R, choose $H_B$ to dominate all these exponents, including that for the resulting $\sup_i\sup_t\Delta_i$, and large enough that $1+M_0\le d^{H_B}$ and $N_d(t_b)\le d^{H_B}m^{-9/20}$. Take $P_0>4(H_B+2)$. This ensures the proviso above, excludes contact and gives $J_d+\max\Delta_i\le m^{-1/5}$ at restart. By the sampled mean, II (10) and the mass estimate there, real mass at restart is $O(k)$. The product residual is then $O(k)$, so mass remains $O(k)$ by monotonicity.

Reset time at $t_b$. For a direction let $p=|P_Tu|$, $v=P_Tu/p$, $y=1-p^2$, and use $p_0,v^0$ for the original values before any flow. Write $s_j=k(v_j^0)^2/2$, $s=\max s_j$. Use the background of II (11), requiring
$$
 p_0/\sqrt{k/d}\in[1/2,2],\qquad s\le\eta D,\qquad
 \sum_{j\in I}(v_j^0)^2\ge c_5\quad (|I|\ge k/2)
$$
with small fixed $\eta,c_5$ as in II. We take $\eta<1$. Call the first condition ordinary projection. Evolve this restricted continuum alone. Write $\bar\ell=2(k-\bar S)$ for its mean variable, $\bar b$ for its common teacher second moment and $\bar c$ for its moment per complement coordinate. By II (10), at restart for ordinary projection and $s\le 3D$, $c\le p\le1-c$, $v_j=(1+O(q))v_j^0$ and the density is comparable to $k$. Here and below $u_j$ for a single test direction means $u\cdot e_j$. The real direction error here is additive $O(m^{-1/5})$. By II (11) and its proof, through $100k/D$ on the background,
$$
 p\ge c,\quad |v_j|\asymp |v_j^0|,\quad \max v_j^2\le4\eta q,\qquad
 y+|\bar\ell|+|1-\bar b|\le C((1+t)^{-1}+q).                          \tag{6}
$$
Densities remain comparable to $k$. With $U(u)=\sum K(u_j)$ and $V$ the background integral of $K(u\cdot w)$ against mass, the field is
$$
 h_d=-\bar\ell/2+(\bar b-1)p^2/2+\bar c y/2-U+V .
$$
II (5) with $Q=O(q)$ and the improvement after II (11) give $V=O(q)$ and derivative quotients $\partial_j V/u_j=O(1/k)$ on teachers, $O(q)$ on the complement, for every test.

### Original sample events

We work on the intersection of the coupling event and the sample events proved below, including those for (13) and (14). Each has failure probability $o(1)$ after the indicated unions. The samples are always the original draws. The density of $s_j$ from II is at most $Cy^{-1/2}e^{-y}$ at $y>0$, and comparable to this for $1\le y\le 3D$ since $D^2\le k$. Thus $s\le D+C\log k$ for every draw. All multipliers are in $[1/2,2]$, all labels pass the subset test, and all initial projection lengths have relative error at most $k^{-1/8}$ from $\sqrt{k/d}$. Indeed the respective failure probabilities per draw are $O(e^{-cd}),O(e^{-ck}),O(e^{-ck^{3/4}})$ by II and chi-square tails. Thus every nonbackground row is in the tail $\eta D<s\le D+C\log k$. In each integer unit bin starting at $x$ meeting this range the total restart mass of tail rows is at most $k^C e^{-x}$ on a common event. Indeed counting only ordinary labels in the bin gives expected prescribed mass at most $Ck^2 e^{-x}$ by II (10) and the coordinate tail. Apply Markov's inequality with factor $k^3$ over $O(D+1)$ bins and then use the relative coupling. The preceding exclusions use $m=e^D$ and $D=o(\sqrt k)$.

Fix $A_{\rm s}=10$ and consider the strip $D-A_{\rm s}\log k\le s\le D+C\log k$. Each strip label has a unique leader $j$ and
$$
 \max_{l\ne j}(v_l^0)^2\le C_{A_{\rm s}}\log k/k,\qquad \sum_{l\ne j}(v_l^0)^4\le C/k.
$$
Condition on one coordinate score in the strip. After removing that coordinate and normalizing, the remaining direction is uniform on the sphere in $\mathbb R^{k-1}$. The sphere tail proves the first bound with arbitrarily large polynomial precision. For the second, the centred sum of fourth powers of $k-1$ independent standard normals has moment of order $2h$ at most $C_h k^h$ by expansion, since each surviving index occurs at least twice. Thus a deviation above $k$ has probability $O_h(k^{-h})$. Outside this event and the Gaussian norm lower tail, division by the fourth power of the norm gives the required $C/k$ bound. Take $h>A_{\rm s}+5$. The expected number of candidate coordinate hits is $O(k^{A_{\rm s}+1})$, so these tests hold simultaneously.

Put $s_c=D-\tfrac12\log D$, $s_-=s_c-3\log\log k$, $s_+=s_c+160\log\log k$. A hit on coordinate $j$ in a set means a draw with $s_j$ in that set. Every coordinate has a hit in $[s_-,s_-+1]$ with probability tending to one. Indeed $m D^{-1/2}e^{-s_-}=(\log k)^3$ and the probability that any coordinate misses is at most $k\exp(-c(\log k)^3)$ by independence across draws. At most $k/W^{50}$ coordinates have a hit above $s_+$ with probability tending to one. The total expected number of hits is $O(k(\log k)^{-160})$, so Markov's inequality gives failure probability $O(W^{50}(\log k)^{-160})=o(1)$. We may exclude hits at the finitely many bin endpoints, a null event. In bins $[s_+-n-1,s_+-n)$, $n\ge0$ an integer, down to the strip edge, the count per coordinate is at most $C(\log k)^2e^n$ simultaneously. Indeed its mean is $O(e^n)$. For a bin count $N$ we have $\mathbb E e^N\le\exp((e-1)\mathbb E N)$ by independence of draws, so the failure bound $\exp(-c(\log k)^2 e^n)$ permits the union over coordinates and bins.

The sampled restricted background has $N_d\le e^{-D/5}$ through $100k/D$. Apply the argument for II (12) on this deterministic time interval with the product feature $(\psi_u,u/\mu)$, with zero odd expectation by reversal. After clipping $U_i$ at two, summands before division by $m$ have norm $O(k)$ by (6). The mean norm error is $O(k/\sqrt m)$ and bounded differences at tolerance $e^{-D/5}/4$ gives failure at most $2\exp(-c m e^{-2D/5}/k^2)$. Clipping bias is $O(ke^{-cd})$. A time mesh of spacing $e^{-D}$ suffices by polynomial speeds. This event is for the prescribed background alone.

### Tail comparison and capture

Choose $\lambda>0$ small as specified below. Set
$$
 t_s=T_c-\lambda D/(4\beta),\qquad t_i=T_c-C_iW .
$$
For fixed $C_i>0$ these satisfy $0<t_s<t_i<100k/D$ eventually. Through $t_s$ impose the three upper tests on tail mass, $J_d$ on the background including the linear coefficient, and $\max_{\rm bg}\Delta_i$,
$$
 e^{-.95\lambda D},\qquad k^{-10},\qquad k^{-2}.
$$
The tests start strictly for sufficiently small $\lambda$ compared with $\eta$, by the bin sum and by restricting the coupling at $t_b$ to the background without changing its initial weights. Up to first contact the normalized background segments have teacher squares $O(q)$. Using II (9) with $Q=Cq$ and (6), we may bound $A_i+2|h_d(\widehat Y_i)|$ in (5) by $C((1+t)^{-1}+q)$, with integral $O(\log k)$. The nonlinear terms in the first inequality cost at most $O(k^{-2})J_d^2$. Integrating (5) in order bounds both errors by $k^C(m^{-1/5}+e^{-D/5}+e^{-.95\lambda D})$. Thus neither distance test can be reached and all real rows have value and angular velocity errors at most $E_d=e^{-.9\lambda D}$ from the prescription.

We give the travel argument of II (15) to II (18) with this tolerance. The angle $\varphi=\arcsin p$ satisfies
$$
 \varphi'\ge (n-Cq)\sin\varphi\cos\varphi-E_d,\qquad
 n=(d-k)\bar c/k .
$$
Indeed the unperturbed log odds $\log(p/\sqrt y)$ have derivative $1-\bar b+\bar c$ plus a nonnegative weighted teacher term and $O(q)$, by II (4), and $1-\bar b=n+O(1/k)$. The scalar comparison starting at the actual restart angle with equality and without $E_d$ has odds comparable to the background by (6) and its log odds equation $n+O(q)$. Its angle Lipschitz coefficient has integral $O(\log k)$. Comparing only below that angle costs $k^C E_d$ and avoids the pole. Thus $p\ge c$, $y\le C((1+t)^{-1}+q)$ for every tail row. With $F_0(w)=K'(w)/w$ the normalized projection satisfies
$$
 v_j'=v_j\left(F_0(pv_j)-\sum_l v_l^2 F_0(pv_l)+O(1/k)\right)+O(E_d). \tag{7}
$$
This uses the improved teacher quotient, with the factor $1/p$ on additive errors bounded.

Until $x=\max v_j^2$ reaches a small fixed $x_0$, (7) gives $x'\le x^2/3+Cx^3+Cx/k$ almost everywhere. Here we discard the nonpositive average term, use $F_0(w)=w^2/6+O(w^4)$ and absorb the additive error using $x\ge1/k$. The solution of the scalar equation with equality from $x(0)=(2s/k)(1+O(q))$ takes time
$$
 t_*=\frac{3k}{2s}+O(\log k+L)
$$
to reach $x_0$, by comparing reciprocal speeds with $3/x^2$, at error $O(1/x+1/(kx^3))$. Here the additive restart error $O(m^{-1/5})$ is $o(q)$ relative to the maximum modulus $\asymp\sqrt q$, and the $O(q)$ relative error costs $O(qk/s)=O(1)$ in time. The scalar solution has integral $O(\log k)$ before $t_*$. Using $U\le\beta x$, $\int |h_d+U|=O(\log k)$ and the value tolerance gives
$$
 \log(r(t)/r(0))\le4\beta(t-t_*)_++C\log k .                         \tag{8}
$$
After $t_*$ subtract $.04\beta$ per unit time outside the caps $\max u_j^2\ge.99$, since then $\sum u_j^4\le.99$.

For $t\le t_*$ use the polynomial growth in (8). For $t>t_*$ the log growth is at most $4\beta t-6\beta k/s+O(\log k+L)$ even if $t<3k/(2s)$. Including the restart mass, sum by bins using $f(s)=s+6\beta k/s$, decreasing throughout the tail range for large $k$. Indeed $f'(s)=1-6\beta k/s^2$ is negative and has magnitude $O(1+L)$ there. Rounding costs $O(1+L)$ and extending to $D+C\log k$ costs $O(W)$, with $f(D)=4\beta T_c$. Hence the stopped tail mass is at most
$$
 e^{-\eta D+C\log k}+e^{-\lambda D+CW}
$$
through $t_s$, strictly improving the test. In particular the full comparison is available.

Capture means first reaching $u_j^2\ge.99$. This requires time at least $t_*\gtrsim 1/q$. Thereafter $|\bar\ell|+|1-\bar b|=O(q)$. In the cap the leader's $F_0$ is at least $.99/6$, the other teachers' at most $.01 b_H$, and the complement has none. By II (4) the ratio of transverse norm to leader modulus satisfies $w'\le-cw+CE_d$, also at zero in upper derivatives. Hence the cap persists and $\int(\beta-U)=O(1)$ after capture by contraction and Lipschitz continuity.

Assign each tail row captured by $t_s-\eta D/(32\beta)$ to that signed axis, keeping these groups fixed. Rows with $t_s-t_*<\eta D/(16\beta)$ have total mass at most $e^{-\eta D/2}$ by (8). The other rows missing the deadline spend at least $\eta D/(32\beta)$ after $t_*$ outside the caps, saving at least $\eta D/800$ in (8). Thus the remaining tail mass is at most $e^{-(\lambda+\kappa)D}$ and grouped angles are at most $e^{-.8\lambda D}$. In fact the two mass bounds are $e^{-\eta D/2}$ and $e^{-\lambda D+CW-\eta D/800}$, and the angles are at most $C(e^{-c\eta D/(32\beta)}+E_d)$, where $c$ is the contraction rate. Choose $0<\kappa<\eta/1600$, then take $\lambda>0$ small enough for the initial tests, $4\lambda<\kappa$, $.9\lambda<c\eta/(32\beta)$ and $.95\lambda<1/5$.

### A common travel correction

For a strip row with leader $j$ put $z=v_j^2$. The hitting time $T_j$ below refers to this particular row. Equation (7) keeps the other moduli below $2|v_l(0)|+e^{-.85\lambda D}$ through the first hit $T_j$ of $x_0$ by $z$ and a bounded additional time, within the comparison. Indeed up to contact their upper relative coefficient $C(v_l^2+1/k)$ has integral $O(\log k/D)=o(1)$, and $O(kE_d)$ fits the additive allowance. Thus their fourth powers sum to $O(1/k)$. From (7),
$$
 z'\ge p^2 z^2/3-Cz^3-Cz/k-CE_d\ge c z^2
$$
while $z(0)/2\le z\le x_0$, since $kz(0)\asymp D$. This excludes lower exit. In particular, before the hit,
$$
 1/z(t)\le 1/z(0)-t/3+C\int_0^t(y+z+1/(kz))\,dv ,
$$
where the exponentially small term after division by $z^2$ is absorbed by $1/(kz)$ and the integrand is evaluated at time $v$. This inequality gives $T_j=3k/(2s)+O(\log k+L)$ using the lower time $t_*$ and the integrals of $y,z,1/(kz)$ bounded respectively by $C\log k,C\log k,CL$ before the hit. In particular the upper bound forces the hit by that time if the interval extends that far. The leading speed $2z(1-z)F_0(p\sqrt z)$ is bounded below from $x_0$ to $.995$, with error $O(1/k)$. Since $y=O(q)$ by then and $t_s-3k/(2s)=(1-\lambda)D/(4\beta)+O(W)$, every strip row is grouped on its original leader, with its sign preserved.

We refine the error in $T_j$. At restart the log odds on the strip differ from a common deterministic value by $O(k^{-1/8}+q)$. More precisely, let $b_{\rm un},c_{\rm un}$ be the uniform continuum second moments per teacher and per complement coordinate. Take as common log odds
$$
 a_c(0)=\tfrac12\log(k/(d-k))+\int_0^{t_b}(1-b_{\rm un}+c_{\rm un})\,dt .
$$
This is the initial log odds for $p_0=\sqrt{k/d}$ advanced by the common quadratic rate difference in II (4). The initial error is $O(k^{-1/8})$. The integrated higher teacher quotients, including the target, are $O(q)$ by the proof of II (10). For the complement choose the first complement coordinate along the test projection. In the sign pairing of II (5), the paired derivative quotient is bounded by $Cw_l^2$ on $|s_{\rm pair}|+|u_l w_l|\le1/2$ for source coordinate $w_l$, and by $C$ everywhere by the spherical distance formula for $\arcsin$. The first contribution is at most $CS/(d-k)$ for continuum mass $S$. Outside a source set of mass $O(Sd e^{-c\sqrt d})$ the complement squares are at most $d^{-1/2}$. Here $s_{\rm pair}=\sum_{a\ne l} u_a w_a$ in a basis extending the teachers. Its conditional sum of squared coefficients is at most
$$
 Q_t=Cqke^{2t}/d+d^{-1/2}
$$
by the test coordinate estimate in the proof of II (10), which uses I (12) in time measured from initialization. Indeed the teacher part is at most the maximum squared teacher coordinate of the test times the total squared teacher projection of the source. The complement part uses the maximum squared complement coordinate of the source. The paired term $|u_l w_l|$ is small on the retained source set. By the exponential bound for independent signs the exceptional cost is $CS e^{-c/Q_t}\le CS Q_t^{10}$. Its integral is $O(q)$ using $\int_0^1 S\le C(B)(k+\log d)$, $S\le4k$ later and $kq^{10}=O(q)$. The other costs integrate to $o(q)$. The coupling at restart changes odds logarithms by $O(m^{-1/5})$ since both projections are bounded below.

After restart let $a_c$ be the common log odds starting at this deterministic value with $a_c'=1-\bar b+\bar c$, and $y_c=(1+e^{2a_c})^{-1}$. The odds $e^{a_c}$ are bounded below and at most polynomial in $k$, and $y_c\le C((1+t)^{-1}+q)$ by comparison with the background log odds in (6). Up to $T_j$ the true log odds differ from $a_c$ by at most
$$
 C(k^{-1/8}+q+t/k+z(t)).
$$
Indeed stop the absolute difference at a large fixed constant. The angular perturbation in log odds is then $k^{O(1)}E_d$. The teacher higher term is $O(z^2+1/k)$ by the fourth powers and the improved quotient. The complement quotient is $O(k/(d-k)+k e^{-c/q}+kd e^{-c\sqrt d})$ by the same pairing, now using the source teacher squares $O(q)$. For a fixed stopping level $H$, the integrated angular perturbation is $O_H(k^{C}E_d)=o(1)$ because both projection lengths are then bounded below by inverse powers of $k$. The other integrated errors are bounded by $C(k^{-1/8}+q+t/k+z(t))$ independently of $H$, since $z'\ge c z^2$. Choose $H$ larger than this bound plus one, then take $k$ large. This excludes the stop. Consequently, with $T_0=3k/(2D)$,
$$
 \int_0^{T_j}y\,dt=\int_0^{T_0} y_c\,dt+O(1).
$$
Indeed $|y-y_c|\le C y_c(k^{-1/8}+q+t/k+z)$ has bounded integral, using Cauchy-Schwarz for $y_c z$ since $\int y_c^2+\int z^2=O(1)$ up to the hit. Both endpoints are comparable to $1/q$, so the intervening length is $O(1/q)$ with $y_c=O(q)$ there.

Put $F_1(z)=2z(1-z)F_0(\sqrt z)$. The series and (7) give
$$
 z'/F_1(z)=p^2+O(yz+1/(kz)).
$$
The series after factoring out the leading square has bounded derivative in the squared argument on $[0,x_0]$. In fact $F_0(p\sqrt z)/F_0(\sqrt z)=p^2+O(yz)$, and the other coordinates and quotient errors in (7) cost $O(z/k)$ in $z'$. The integrated error is $O(1+L)$ since $\int yz=O(1)$ by Cauchy-Schwarz and $\int_0^{T_j}1/(kz)\,dt=O(1/(kq^2))=O(L)$. Since $1/F_1(z)=3/z^2+c_*/z+O(1)$ near zero with $c_*=33/20$ (use $F_0(w)=w^2/6+3w^4/40+O(w^6)$), and $z(0)=(2s/k)(1+O(q))$, we have $3/z(0)=3k/(2s)+O(1)$ and $\log(1/z(0))=\log(k/(2D))+O(1)$. The integral of $1/F_1$ from $z(0)$ to $x_0$ equals $3k/(2s)+c_*\log(k/(2D))+O(1)$. Thus
$$
 T_j=3k/(2s)+c_*\log(k/(2D))+\int_0^{T_0} y_c\,dt+O(1+L).
$$
Before the hit, $\int U=O(1)$ by $\int(z^2+1/k)=O(1)$. The integral of $h_d+U$ differs from that of $-\bar\ell/2+(\bar b-1)/2$ up to $T_0$ by $O(1)$, using (6), the bound on $y$, $V=O(q)$ and comparable endpoints. From the hit to $t_s$ the integral of $h_d+\beta$ is bounded by cap travel, contraction and $q(t_s-T_j)=O(qD)$. Restart masses are comparable to $k/m$. We conclude that
$$
 \log r(t_s)=C_s-6\beta k/s+O(1+L)                                    \tag{9}
$$
where one can take the common deterministic term
$$
 C_s=\log(k/m)+4\beta t_s
 -4\int_0^{T_0}\left(-\bar\ell/2+(\bar b-1)/2\right)\,dt
 -4\beta\left[c_*\log(k/(2D))+\int_0^{T_0} y_c\,dt\right].
$$

### Initial data for the remaining interval

Continue from $t_s$ to $t_i$, still comparing with the background alone. Stop at tail mass $k^{-40}$, $J_d=k^{-20}$ or $\max_{\rm bg}\Delta_i=k^{-18}$. All three tests start strictly by the estimates through $t_s$. The integrated linear coefficients in (5) are bounded since $t_i-t_s=O(D)$ and $qD\le1$. The joint and relative errors are respectively $O(\sqrt D\,k^{-40})$ and $O(D\sqrt{kD}\,k^{-40})$ plus exponentially small terms. Hence field and angular errors are $O(\sqrt{kD}\,k^{-40})$ plus exponentially small terms. Since $t_s\asymp k/D$, (6) gives $h_d\ge-\beta-Cq$ on this interval. Thus the tail at any stopped endpoint has mass at most
$$
 \exp(-\lambda D+CW+4\beta(t_i-t_s)+O(1)).
$$
The exponent is at most $(C-4\beta C_i)W+O(1)$ with $C$ independent of $C_i$, since the duration is at most $\lambda D/(4\beta)$. Choose $4\beta C_i>C+41$ to exclude the mass stop. The ungrouped tail has mass at most $e^{-c_o' D}$ for a fixed $c_o'>0$ by the saving $\kappa$. Contraction continues with the new additive tolerance, giving angles at most $k^{-15}$ and log gain $4\beta(t_i-t_s)+O(1)$ on every grouped row. Both background errors and $|b-b_0|+|\omega|$ are at most $k^{-14}$ by (5) and the product discrepancy.

Let $a_j$ be the real mass of group $j$ combining both signs, $M=\sum_j a_j$. At $t_i$ there is a deterministic number $\Gamma$ with $|\Gamma|\le CW$ such that
$$
 \begin{aligned}
 M&\le k^{-40},\qquad \log a_j\ge \Gamma-C L\log\log k\quad\text{for all }j,\\
 \log a_j&\le \Gamma+C L\log\log k
 \quad\text{except on at most }k/W^{50}\text{ indices}.
 \end{aligned}                                                       \tag{10}
$$
Take $\Gamma=C_s-6\beta k/s_c+4\beta(t_i-t_s)$, using the common terms above, so $C_s=\log(k/m)+4\beta t_s+O(\log k)$ and the asserted size follows. For the lower bound use one hit in $[s_-,s_-+1]$ for each coordinate. The hit coordinate is the original leader of that row by the strip bounds. The row is grouped there, and $-6\beta k/s$ is increasing in $s$. For the upper bound discard the indices with a hit above $s_+$. Sum (9) in the downward bins using the count bound and $6\beta k/s^2\ge cL$ on the strip. The series $\sum_{n\ge0}e^{n-cLn}$ is bounded. The log cost relative to the value at $s_+$ is $O(1+L+\log\log k)$, and moving between $s_-$ and $s_+$ costs $O(L\log\log k)$. Below the strip the entire mass at $t_s$ is bounded by
$$
 e^{4\beta t_s-f(D-A_{\rm s}\log k)+O(\log k+L)}+e^{-\eta D+O(\log k)}
$$
by (8) and the bin sum. This is negligible compared with one hit in $[s_-,s_-+1]$. Indeed the log mass of such a hit at $t_s$ is at least $4\beta t_s-f(s_-)-O(\log k+L)$ by (9) and $D-s_-=O(\log k)$. The exponent in the first term is smaller by $f(D-A_{\rm s}\log k)-f(s_-)$ up to $O(\log k+L)$. This difference is at least $cL\log k$ before the error and dominates the error since $L\to\infty$. The second exponent is smaller by at least $(\eta-\lambda)D-O(W)$, which tends to infinity. The common gain to $t_i$ preserves this comparison on the groups. No conditional independence of selected signs or trajectories is needed.

## Comparison after $t_i$

Set time zero at $t_b+t_i$. The first stage lasts until $M=k/W^{40}$ or $C_T W$, whichever comes first. Choose $C_T$ large compared with the constant in $-\min_j\log a_j(0)\le CW$ divided by $.1$. If the mass threshold is reached at $t_h$, the second stage starts then and lasts $\rho\log k$. We first prove the estimates up to these endpoints, then prove the hit occurs and locate the arrivals. Throughout write $F=W^{-6}$. In estimates let $\mathcal A$ denote a bounded constant in stage one and a factor $C W^C e^{C\rho\log k}$ in stage two. Its value may increase in finitely many estimates. The constants in these factors can be chosen independently of $0<\rho,c_L\le1$. We will take $\rho$ so small that each such factor including the products used is at most $k^{.003}$. We specify the order below.

### Reference and tests

Use $Z$ henceforth for the array restricted to background and groups, retaining $C_z,S$ for the full system. Denote the omitted mass by $m_o$. On the background let $Y^0$ be the sampled prescription at $t_i$, including multipliers. Scale it by a diagonal matrix $A$, scalar on the complement, so $Y_{\rm bg}=A Y^0$. The scalar $b_j$ below is separate from the trained vector $b$. Let $b_j,c_o$ be the teacher and per-coordinate complement second moments of the continuum background at $t_i$ after the same scaling. Define
$$
 X_j=b_j+a_j,\quad E_j=X_j-1,\quad E=\operatorname{diag}(E_1,\ldots,E_k,c_o I),\quad
 A'=(\ell I-E)A,\qquad A(0)=I.
$$
Here $\ell$ and $a_j$ are actual. Thus $b_j'=2b_j(\ell-E_j)$, $c_o'=2c_o(\ell-c_o)$, with positive solutions. Indeed on every bounded real trajectory the coefficients $\ell$ and $a_j$ are continuous and bounded, and the negative quadratic terms preclude blow-up. The diagonal entries of $A$ are the positive square roots of the ratios of the corresponding moments to their initial values. Append to $Y$ the columns $|z_i|v_i$ on groups, now using $v_i=\sigma_i e_j$ for the assigned signed axis. Put
$$
 D_z=Z-Y\ \text{on background},\qquad (D_z)_i=|z_i|x_i,\quad
 x_i=(I-v_iv_i^T)u_i\ \text{on groups},\qquad N=Z-Y-D_z .
$$
Write
$$
 J_0=\|D_z\|_F,\quad \alpha=\max_{\rm groups}|x_i|,\quad
 w_i=|Y_i^0|^2,\quad y_i=Y_i^0/\sqrt{w_i},\quad
 d_i=|Z_i-Y_i|/\sqrt{w_i},\quad h_4^4=\sum_{\rm bg} w_i d_i^4 ,
$$
where $w_i,y_i,d_i$ refer to the background. We use $Z_i$ and $z_i$ interchangeably for a real column. Norms on vectors are Euclidean, $\|\cdot\|_F$ is Frobenius norm and $\|\cdot\|_{\rm op}$ is operator norm. Differential upper estimates for norms and maxima use upper right derivatives. Use the following closed constraints in both stages, up to and including first contact.
$$
 \begin{gathered}
 -.05\le\ell\le10F,\qquad .9\le X_j\le1+\delta a_j+16F,\qquad
 b_j+g a_j\le g+16F,                                                \\
 \|C_z\|_{\rm op}\le K_0,\quad |\omega|\le K_1/\sqrt k,\quad
 m_o\le e^{-c_o'D/2},\qquad h_4\le k^{-.18},\qquad \alpha\le k^{-.12}.
 \end{gathered}                                                     \tag{11}
$$
In stage one add
$$
 |\ell|\le F,\qquad X_j\ge1-2F,\qquad J_0\le W^{-12},\qquad
 \max d_i\le W^{-5}.                                                 \tag{12}
$$
Replace (12) in stage two by $J_0\le k^{.01}$. We use only the stopped inequalities until their improvements are established. In particular $E_j\ge-2F$ is available in stage one. The hemisphere of each grouped direction is preserved under the angle test.

From (11), $a_j\le1+16F/g$ and $E_j\le\delta\min(a_j,1-a_j)+16F\le.08$. The teacher scales are at most two since $b_j(0)=1+O(q)$ and $b_j\le X_j\le1.08$. The complement scale is at most $\exp(10F(C_TW+\rho\log k))\le2$. Thus $(d-k)c_o=O(kq)$. In stage one at least half the teacher scales are bounded below since $M\le k/W^{40}$ and $X_j\ge.9$. The subset test and (6) imply $|Ay_i|\ge c$ on the entire background support. In stage two $|Ay_i|\ge1/\mathcal A$ by the bounded log speeds. In stage one $\max_{i,j}|\widehat Y_i\cdot e_j|^2\le Cq$ on background.

We establish the following sample estimates at the deterministic time $t_i$ after restart, uniformly over all subsequent admissible scalings. Uniformly for unit $n$ and $p=2,3$,
$$
 \sum_{\rm bg} w_i(n\cdot y_i)^{2p}\le Ck^{1-p}.                      \tag{13}
$$
In the continuum, average the signs first. Only even multiplicities remain and the teacher coordinates are bounded by $C|v_j^0|$ by (6). For example, the sign average of the teacher part to power $2p$ is bounded by $C_p(\sum_j (n\cdot e_j)^2(v_j^0)^2)^p$ by expansion. By convexity its integral against the original probability, even with restriction, is at most $C_p\max_j\mathbb E (v_j^0)^{2p}=O(k^{-p})$. The density is bounded by $Ck$. The complement uses rotation invariance in dimension $d-k$. For the sample apply the concentration argument below to the sums of $w_i y_i^{\otimes 2p}$ in the Hilbert tensor norm before testing against $n^{\otimes 2p}$, which has norm one. In (13) replacing $y_i$ by $\widehat Y_i$ costs at most $\mathcal A$ by the length bound.

Also $YY^T$ and $\|Y\|_F^2$ differ from $P_T+E$ and $\sum X_j+(d-k)c_o$ by at most $e^{-D/7}$ in Frobenius and absolute norms respectively. The groups are exact. Each background sum
$$
 \sum |Y_i|Y_i,\qquad \sum |Y_i|Y_i(\widehat Y_i^T E\widehat Y_i),
 \qquad \sum |Y_i|Y_i^0                                             \tag{14}
$$
has norm at most $e^{-D/7}$, with zero expectation for fixed scales and diagonal parameters by reversal. For these claims apply the same clipped bounded differences estimate as before at tolerance $e^{-D/6}$, with summands of norm $O(k)$ before division by $m$. The failure bound $2\exp(-c m e^{-D/3}/k^2)$ allows a mesh of width $e^{-D}$ in the $O(k)$ bounded diagonal parameters, since the logarithm of its size is $O(kD)$ and $m e^{-D/3}=e^{2D/3}$. The functions have polynomial Lipschitz constants, since even $|x|x(\widehat x^TE\widehat x)$ extends by zero with bounded derivative on bounded sets for bounded $E$. This proves simultaneity for sample-dependent scales. These estimates give strict initial inequalities in (11) and (12) for large $K_0,K_1$. Indeed the background relative errors are at most $k^{-14}$, so $h_4(0)\le Ck^{1/4}k^{-14}$ and the initial background Frobenius error is at most $C\sqrt k\, k^{-14}$. The groups contribute at most $\sqrt{M(0)}$ more to $J_0(0)$. The real covariance differs from the sampled reference by $o(1)$ in operator norm by these errors, the negligible omitted mass and the group angle bound. Also $X_j(0)=1+O(q+k^{-40})$ by (6). In particular the real initial $\ell$ differs from $\bar\ell(t_i)$ by $O(\sqrt k\,k^{-14}+k^{-40}+e^{-D/7})$.

Write $\epsilon=e^{-c'D}$ with $c'$ small enough to absorb polynomial multiples of sampling and omission errors. The longitudinal columns have lengths at most $|z_i||x_i|^2$, on distinct axes across groups. Indeed $N_i=|z_i|(\sqrt{1-|x_i|^2}-1)v_i$ there and $N_i=0$ on the background. Thus $\|N\|_{\rm op}\le C\alpha^2$, $\|N\|_F\le C\alpha J_0$. With $R=C_z-P_T-E$,
$$
 R=D_zY^T+YD_z^T+D_zD_z^T+R_N,\qquad
 \|R_N\|_{\rm op}\le C\alpha^2+\epsilon,\quad
 \|R_N\|_F\le C\alpha J_0+\epsilon,\quad
 \|R\|_F\le CJ_0+\epsilon .                                         \tag{15}
$$
Indeed $Z,Y,D_z$ have bounded operator norms by the tests and the preceding estimates. Taking the mass difference directly gives
$$
 \sum E_j=-\ell/2-(d-k)c_o+O(\sqrt k J_0+\epsilon).                    \tag{16}
$$
This avoids a factor $\sqrt d$ from a trace inequality. In stage one $b_j\le1+2F$ since at equality $\ell-E_j\le-F$, and $b_j\ge1-2F-a_j$. Thus $\|E\|_F\le C\sqrt k F$ since $\sum a_j^2\le2M$ and $(d-k)c_o^2$ is negligible. In stage two $\|E\|_F\le C\sqrt k$.

### Higher kernel and the fourth moment

For a source list with $\|\sum_l s_l\nu_l\nu_l^T\|_{\rm op}\le C$, the norm in (3), the absolute value of the $K$ field and the norm of its spherical gradient are at most $C(\sum_l s_l t_l^6)^{1/2}$. Indeed the matrix of columns $\sqrt{s_l}\nu_l$ has bounded operator norm, $|K'(t)|\le C|t|^3$, and $\sum_l s_l t_l^4\le(\sum_l s_l t_l^2\sum_l s_l t_l^6)^{1/2}$. The velocity as a function of $z$, including its factor $|z|$, is Lipschitz with bounded constant for fixed sources. Use the radial and spherical Hessian blocks in the proof of II (8), bounding both signs. At $|t_l|\le1/2$ use covariance for the ambient Hessian, and for larger correlations the mass is bounded and the tangent factors give $(1-t_l^2)J''(t_l)\le1$. The first derivative and scalar terms use covariance as well. This gives the segment estimate by continuity at poles and at zero.

For any such list of total mass $O(k)$,
$$
 \sum_{i\in{\rm bg}}\sum_l r_i s_l (u_i\cdot\nu_l)^6
 \le\mathcal A(k^{-1}+h_4^4),\qquad
 \sup_{|n|=1}\sum_{\rm bg}r_i(u_i\cdot n)^6
 \le\mathcal A(k^{-2}+h_4^4).                                      \tag{17}
$$
On $|Z_i-Y_i|\le|Y_i|/2$ split the sixth power into ideal and increment terms. The first uses (13), $r_i\le Cw_i$ on these rows and $\sum_l s_l=O(k)$ for the double sum. Summing the increment against sources costs $C|u_i-\widehat Y_i|^6$ by covariance, hence after multiplication by $r_i$ at most $\mathcal A w_i d_i^4$, using the length bounds. On the other rows $r_i\le Cw_i d_i^2\le\mathcal A w_i d_i^4$. This proves both estimates including a single source. The double sum controls squared Frobenius norms of raw higher velocities on the background and, by reversal of summation, from background sources on groups. Their norms and the corresponding single-test background field and velocity per radius are $O(k^{-.35})$ since $h_4^4\le k^{-.72}$ and $\mathcal A\le k^{.003}$.

For the fourth moment use the background equation
$$
 (Z_i-Y_i)'=(\ell I-E-R)(Z_i-Y_i)-RY_i+T_i+O_i,
$$
where $O_i$ is the odd term of (2). Measure forcing divided by $\sqrt{w_i}$ in fourth norm with weights $w_i$. The linear upper rate is $O(F+J_0+\epsilon)$ in stage one and bounded in stage two. The $RY_i$ term costs $Ck^{-1/4}\|R\|_F$ by (13) applied to $RA$, expanding in singular vectors and using Cauchy-Schwarz for mixed fourth moments. The odd term costs $C(k^{1/4}+h_4)|\omega|=O(k^{-1/4})$.

In stage one $|T_i|/\sqrt{w_i}\le C(W^{-5}+q)$ on the background. Indeed teacher and group squared correlations are $O(q+W^{-10}+\alpha^2)$, so extract four powers in the sixth moment estimate preceding (17) and use covariance on the other two. Omitted sources cost $O(\epsilon)$ per unit radius. Background sources use the single-test bound. Multiplying the squared maximum by the weighted second moment from (17) gives fourth norm at most $C(W^{-5}+q)^{1/2}(k^{-1/4}+h_4)$. In stage two first evaluate against the real sources at $Y_i$. The weighted second moment after division is at most $\mathcal A/k$ by (13), and the maximum is bounded. The raw Lipschitz estimate adds $Ch_4$ in fourth norm. The resulting upper differential inequalities are
$$
 h_4'\le
 \begin{cases}
 C(W^{-5/2}+F+W^{-12})h_4+Ck^{-1/4},&\text{stage one},\\
 Ch_4+\mathcal A k^{-.24},&\text{stage two}.
 \end{cases}
$$
Here $h_4$ is the fourth norm of the normalized differences. Differentiating that norm uses the upper quadratic form bound for the linear part and Hölder's inequality for the forcing, or the triangle inequality at zero. In stage two $k^{-1/4}J_0\le k^{-.24}$ by the test. Integration gives $O(Wk^{-1/4})$ and then $\mathcal A k^{-.24}$, strictly below the test.

### Group forces, covariance and odd damping

For a group row $i$ on line $j$, the half log mass speed satisfies
$$
 \tfrac12(\log r_i)'=\ell-E_j+\delta(1-a_j)
             +O(|Re_j|+\alpha+|\omega|+k^{-.34}).                    \tag{18}
$$
Indeed the half log speed is $-2\Phi$. Its quadratic part is $-u_i^T(E+R)u_i=-E_j+O(|Re_j|+\alpha)$ since $|u_i-v_i|\le2\alpha$. The background contribution from $K$ uses (17). On line $j$ the absolute correlations are $1-O(\alpha^2)$, giving $2\beta(1-a_j)+O(\alpha^2)$ from $K$. Other lines cost $O(\alpha^2)$ by extracting two powers from $K$ and using covariance. We will bound $|Re_j|$ before applying the scalar barriers.

Let $U_j=a_j^{-1}\sum_{i\in j}r_i\sigma_i u_i$. For the grouped higher velocity,
$$
 T_i=|z_i|\left[-(b_H-\delta)(1-a_j)u_i+
                  b_H\sigma_i(e_j-a_jU_j)\right]+T_i^{\rm err}.       \tag{19}
$$
The error matrix has operator norm $O(\alpha+k^{-.35})$. For interactions within a line, orient both arguments to the same pole. Oddness of $K'$ restores the factor $\sigma_i\sigma_l$ for the student ambient term and $\sigma_i$ for the teacher. The scalar term in (3) is even and has leading coefficient $(a_j-1)(b_H-\delta)$. The derivative $K'$ differs from $b_H$ by $O(\alpha)$ by the arcsine formula, and $tK'(t)-2K(t)$ differs from $b_H-\delta$ by $O(\alpha)$. In the ambient term the coefficient matrix with weights $\sqrt{r_i s_l}$ has error norm $O(\alpha)$ on each disjoint block by the bounded masses there. For other groups and targets $|t|\le C\alpha$ and $|K'(t)|\le C\alpha t^2$. The weighted Schur bound with weights given by square roots of masses uses, for $t_{il}$ the test-source inner products, $\sum_l s_l t_{il}^2,\sum_i r_i t_{il}^2=O(1)$ from covariance. Multiply by the source matrix of bounded operator norm. Scalar errors are diagonal multipliers of the test matrix, with cross coefficients $O(\alpha^2)$. The background term uses (17), and omissions cost $O(\epsilon)$. This proves (19).

At the covariance boundary take any unit eigenvector $n$ of $C_z$ with largest eigenvalue $\Lambda=K_0$. Then the quadratic and mean contribution to $n^TC_z'n/2$ is at most $(1+10F-\Lambda)\Lambda$. In (19) the first term costs at most $CF\Lambda$ from above, and the term with $-a_jU_j$ gives $-b_H\sum_j(a_j n\cdot U_j)^2$. The target term costs at most $C\sqrt\Lambda$ by Cauchy-Schwarz and $\sum_j a_j(n\cdot e_j)^2\le2$, with absolute $C$. All other higher terms cost $o(1)$ by (17), (19) and bounded omitted speeds per radius. The odd contribution is
$$
 -(n\cdot\omega)(n\cdot p_z)-\sum r_i(u_i\cdot\omega)(n\cdot u_i)^2=o(1)
$$
since $|b-b_0|+|p_z|\le C(1+K_1)W/\sqrt k$ by the definition of $\omega$ and $b'=-2\omega$. Thus the derivative is strictly negative for sufficiently large absolute $K_0$, for each fixed $K_1$. Indeed the positive terms that do not tend to zero are at most $\Lambda+C\sqrt\Lambda$. All errors tending to zero here are for fixed $K_0,K_1$ and the stated allowance on $\mathcal A$. At a first contact the function $n^TC_z n$ for the fixed maximizing vector at contact must have nonnegative left derivative, even for a multiple eigenvalue.

For this $K_0$ the even field is bounded, and the full higher velocity matrix has bounded operator norm by (19) and (17). In particular the repeated averages in (19) are the group matrix times the block matrices $c_j c_j^T$ with $(c_j)_i=\sigma_i |z_i|$ on group $j$. Formula (4) gives $|\mathcal F|\le C(K_0)\sqrt k$, multiplying bounded matrices by vectors of norm $O(\sqrt S)$. On the odd boundary, $\mu^2|\omega|'\le -(S+4)K_1/\sqrt k+C(K_0)\sqrt k$, since $C_z$ is positive semidefinite. As $S=k-\ell/2$, choose $K_1$ after $K_0$ to make this negative. Bounded log speeds and $W=o(D)$ exclude the omission test.

### Physical coordinates and label projections

Let $Q_j$ be the fixed orthogonal projector in label space which keeps all of group $j$, deletes other groups, and projects the background onto $(Y^0)^Te_j$. The latter vector has norm comparable to one by the sampled covariance bound at the start of stage one. In fact for $v=(Y^0)^Te_j$ the background part of $YQ_j$ is
$$
 A Y^0 v\,v^T/|v|^2
   = A e_j v^T+O_F(e^{-D/7}),
$$
since $Y^0v=b_j(0)e_j+O(e^{-D/7})$ and $|v|^2=b_j(0)+O(e^{-D/7})$. By diagonal scaling and initial covariance concentration,
$$
 Q_jY^T e_j=Y^Te_j,\qquad YQ_j=e_je_j^TY+O_F(\epsilon).
$$
Here $O_F$ denotes a Frobenius bound. Define
$$
 l_j^2=|D_z^Te_j|^2+\|D_z Q_j\|_F^2,\qquad l=\max_j l_j,\qquad
 B_1=D_zY^T+YD_z^T .
$$
Then $|B_1e_j|\le Cl_j$ and
$$
 |Re_j|\le C(l_j+\alpha^2+\epsilon)                                 \tag{20}
$$
by (15), including $|D_zD_z^Te_j|\le\|D_z\|_{\rm op}l_j$.

We need more than the global odd bound. A star denotes a running supremum from time zero of stage one, including when evaluated in stage two. We claim
$$
 \begin{aligned}
 \sqrt k|\omega|&\le C W^{-18} &&\text{in stage one},\\
 \sqrt k\max_{j\le k}|\omega_j|&\le C\left(k^{-.33}
    +\left[\sqrt{M/k}\,(l+\alpha)+l\|E\|_F/\sqrt k\right]^*\right)
                  &&\text{in both stages}.
 \end{aligned}                                                       \tag{21}
$$
To prove it, include $-3C_z\omega$ in the forcing in (4), at cost $O(k^{-1/2})$, and use scalar damping $S+4\ge ck$. It suffices to bound the forcing divided by $\sqrt k$ on preceding times, since the initial $\omega$ is negligible. From (2) and (4) the mean and ambient quadratic terms together are $(2\ell I-E-R)p_z$, of norm $O((1+K_1)W/\sqrt k)$. The remaining quadratic term is $-\sum r_i u_i(u_i^T(E+R)u_i)$. On background the $R$ part costs $O(J_0+\epsilon)$ globally since $\sum r_i(u_i^TRu_i)^2\le\operatorname{tr}(C_zR^2)$. In the $E$ part replace the scalar vector $|z_i|u_i^T E u_i$ by its ideal counterpart at cost $O(J_0)$ by Lipschitz continuity and bounded matrix norm. The ideal vector has norm at most $C\|E\|_F$ by ideal covariance. The product with $Y_{\rm bg}$ is negligible by (14). The product with the background difference costs $CJ_0\|E\|_F$ globally and $Cl_j\|E\|_F$ on row $j$. On groups bounded scalar coefficients give $C\sqrt M$ globally and $C(1+\sqrt M l_j)$ at $j$, separating the own group from the off-axis row of $D_z$.

The higher terms of (4) with background tests or sources cost $O(\sqrt k\, k^{-.35})$ by (17) and Cauchy-Schwarz, including field values. For the other group terms the cost is $C\sqrt M$ globally and $C(1+\sqrt M(l_j+\alpha))$ at $j$. Indeed scalar multiples of the group matrix use the preceding row estimate, the target term in (19) uses just group $j$ there, and the repeated averages multiply on the right within groups by bounded matrices. The own and cross errors have operator norm $O(\alpha)$. For the scalar damping estimate, a forcing bounded up to $t$ by $B(t)$ gives $|\omega(t)|\le|\omega(0)|+C B(t)/k$ and likewise coordinate by coordinate. Terms involving omitted rows are $O(\epsilon)$ here. This proves (21) using $J_0\le k^{.01}$ throughout, and in stage one $\sqrt{M/k}\le W^{-20}$, $J_0\|E\|_F/\sqrt k\le CW^{-18}$.

### Matrix error equation

Let $\mathcal P$ leave background columns unchanged and project group columns off their assigned axes. The difference equation is
$$
 D_z'=(\ell I-E)D_z-\mathcal P(RY)-\mathcal P(RD_z)-D_z B_2+H+O_z .     \tag{22}
$$
Here $B_2$ vanishes on background and on group $j$ is
$$
 (b_H-\delta)(1-a_j)I+b_H c_jc_j^T .
$$
It commutes with $Q_j$ for every $j$ and $B_2\succeq-CF I$. Indeed $\mathcal P$ kills the axis derivative, commutes with diagonal left multipliers, and projecting (19) gives the displayed right multiplier. In detail the projection of $a_jU_j$ off $e_j$ is $\sum_{l\in j}\sigma_l|z_l|(D_z)_l$, and $\mathcal P Y'= (\ell I-E)Y_{\rm bg}$ on the background and zero on groups. $O_z$ is the projected odd velocity, and $H$ comprises $-\mathcal P(RN)$, the background higher velocities and projected errors of (19).

For a matrix $V$ put $[V]_j=|V^Te_j|+\|VQ_j\|_F$. We use
$$
 \begin{aligned}
 \|H\|_F&\le C\alpha J_0+C k^{-.34},\\
 [H]_j&\le C\{\alpha l_j+\alpha^2+\alpha\min(1,J_0^2)+k^{-.34}\},\\
 \|O_z\|_F&\le C\sqrt k|\omega|,\qquad
 [O_z]_j\le C\{\sqrt k|\omega_j|+(1+J_0)|\omega|+\epsilon\}.
 \end{aligned}                                                       \tag{23}
$$
For $RN$ use (15), $\|N\|_{\rm op}\le C\alpha^2$, and the group restriction $\|NQ_j\|_F\le C\alpha^2$. Thus $\|RN\|_F\le C\alpha J_0$ and $[RN]_j\le C\alpha^2$. The projection $\mathcal P$ can only decrease each of these norms. It deletes entries on the teacher rows and commutes with right multiplication by $Q_j$. Background interactions use (17). Projected own coefficient errors multiply transverse group columns by within-group matrices of norm $O(\alpha)$, since the own teacher ambient term projects to zero. This gives both estimates for them.

For detail on cross terms, let the source matrix consist of groups and teachers with columns weighted by square roots of masses, and the test matrix of groups with the same weighting. Writing these matrices as $B_{\rm src}$ and $B_{\rm test}$, the sum of squares of the entries of $B_{\rm src}^T B_{\rm test}$ between different lines is $O(J_0^2)$. Replace both matrices by their axial versions by telescoping, using bounded operator norms, changes of Frobenius size $O(J_0)$ and zero ideal cross blocks. Thus the cross ambient coefficient matrix with entries $\sqrt{r_i s_l}K'(t_{il})$ has Frobenius norm $O(\alpha^2 J_0)$. For each test the sum $\sum_{l\ {\rm cross}}s_l t_{il}^2$ is $O(\alpha^2+J_0^2)$ by replacing the test by its axis and the sources by axial columns. The reverse bound holds for every source by the same expansion. Both sums are also bounded by covariance. Hence the coefficient operator norm is $O(\alpha\min(1,\alpha^2+J_0^2))$ by weighted Schur, giving the coordinate row bound after multiplication by the source matrix. Projection only deletes entries in each teacher row. For restriction to one group the ambient force per unit radius is $O(\alpha^2)$ by extracting four powers in the sixth moment. Scalar cross terms multiply transverse columns by $O(\alpha^2)$. These facts give the first two bounds of (23).

In $O_z$ the columns $|z_i|u_i(u_i\cdot\omega)$ cost $C|\omega|$ in Frobenius norm by covariance. The common vector times radii costs $\sqrt S|\omega_j|$ on a row and $C|\omega|$ on a group. For its background projection replace $|z_i|$ by $|Y_i|$ at cost $J_0|\omega|$, then use the last sum in (14) and the normalizing length of the label vector. This proves (23).

### Closing the matrix and angle tests

Pair (22) with $D_z$. The covariance term with $Y$ gives
$$
 -\langle D_z,\mathcal P(RY)\rangle
 =-\tfrac12\langle R,B_1\rangle
 =-\tfrac12\|B_1\|_F^2-\tfrac12\langle D_zD_z^T+R_N,B_1\rangle .
$$
Here $\|B_1\|_F\le C J_0$. The mixed pairing above costs at most $C(J_0^2+\alpha J_0+\epsilon)J_0$. The other covariance term costs at most $\|R\|_{\rm op}J_0^2$. In stage one $\|R\|_{\rm op}\le\|R\|_F\le CJ_0+\epsilon$. Thus (15), (21) and (23) give in stage one
$$
 J_0'\le C(F+J_0+\alpha+\epsilon)J_0+C(k^{-.34}+W^{-18}).
$$
In stage two use $\|D_z D_z^T\|_F\le \|D_z\|_{\rm op}J_0\le C J_0$ in the mixed pairing. The resulting upper bound for $J_0'$ is $C(J_0+1)$ by bounded operator norms and the odd test. Use upper derivatives at zero, directly from (22). The integrated first-stage rate is $o(1)$ and the bounds become $O(W^{-17})$ and then $\mathcal A$, strictly improving both tests. For $\max d_i$ in stage one the background equation gives upper rate $O(F+J_0+\epsilon)$ and forcing $O(J_0+|\omega|+q+W^{-10}+k^{-.34})$ by the teacher and group squared correlations in the fourth moment proof. Its integral is $o(W^{-5})$.

Next differentiate $l_j^2/2$. The row and right-projected tests of $-\mathcal P(RY)$ together give
$$
 -\langle Re_j,B_1e_j\rangle+O(\epsilon l_j)
 \le -|B_1e_j|^2+
 C(\|D_z\|_{\rm op}l_j+\alpha^2+\epsilon)l_j .
$$
Indeed $D_z$ is transverse and $Q_j$ keeps whole groups, so no tested entries are lost. The row pairing gives $-\langle Re_j,YD_z^Te_j\rangle$, and the second pairing is
$$
 -\langle D_z Q_j, RYQ_j\rangle
  =-\langle Re_j,D_zY^Te_j\rangle+O(\epsilon l_j)
$$
by $YQ_j=e_je_j^TY+O_F(\epsilon)$ and $Q_jY^T e_j=Y^Te_j$. Expand $R$ by (15) and use $|B_1e_j|\le Cl_j$. For $-\mathcal P(RD_z)$ the row norm costs $|Re_j|\|D_z\|_{\rm op}$ and the projected column norm $\|R\|_{\rm op}l_j$. The diagonal and right multipliers have upper rates $O(F)$ in stage one and bounded rates thereafter. By (20) to (23) the upper derivatives satisfy
$$
 l'\le
 \begin{cases}
 C W^{-6}l^*+C W^{-20}\alpha^*+C k^{-.22},&\text{stage one},\\
 C(l^*+\alpha^*+k^{-.22}),&\text{stage two}.
 \end{cases}                                                       \tag{24}
$$
In detail, in stage one $\|D_z\|_{\rm op}+\|R\|_{\rm op}=O(W^{-12})$, $J_0^2\le W^{-24}$ and $\|E\|_F/\sqrt k=O(F)$. Thus (21) contributes at most $C(k^{-.33}+W^{-6}l^*+W^{-20}\alpha^*)$ to (24) there. In stage two $\sqrt{M/k}+\|E\|_F/\sqrt k=O(1)$ and the operator norms of $D_z,R$ remain bounded. In both stages $\alpha^2\le k^{-.24}$ and $(1+J_0)|\omega|=O(k^{-.49})$. At $l_j=0$ the two tested norms of $\mathcal P(RY)$ are $O(|Re_j|+\epsilon)$ by the projector identity, so (20) gives the same estimate without division.

For $\alpha$ divide the group columns of (22) by $|z_i|$ and subtract the half log speed (18) times $x_i$. The diagonal and scalar part of $B_2$ give upper rate
$$
 E_j-\lambda_{\min}(E)-b_H(1-a_j)
       +O(|Re_j|+\alpha+|\omega|+k^{-.34}).
$$
In stage one this is at most $CF$, since $\lambda_{\min}(E)\ge-2F$, $E_j\le\delta(1-a_j)+16F$, $a_j\le1+16F/g$, $b_H>\delta$, and $\|R\|_{\rm op}=O(W^{-12})$. In stage two it is bounded. The group mean term costs $C\sqrt{a_j}\|D_z Q_j\|_F$. Per radius the projected own error is $O(\alpha^2)$ by the transverse factor, the cross error $O(\alpha^2)$ as in (23), and the background error $O(k^{-.34})$ by (17). The remaining quadratic terms cost $C(|Re_j|+\|R\|_{\rm op}\alpha)$ and the odd term costs $2|\omega|$. Thus
$$
 \alpha'\le C F\alpha+C l+Ck^{-.22}
$$
in stage one, and the same with $F$ replaced by one in stage two.

Apply (24) and this estimate to $l^*+W^{-3}\alpha^*$ in stage one. A running maximum grows only at a current maximizing time, where its upper derivative is bounded by the positive part of the corresponding upper derivative. Writing $U_*=l^*+W^{-3}\alpha^*$, we have $U_*'\le CW^{-3} U_*+Ck^{-.22}$, since $W^{-20}\alpha^*\le W^{-17} U_*$. Also $l(0)\le\sqrt2 J_0(0)$ and $\alpha(0)\le k^{-15}$. Consequently $l^*+\alpha^*\le C W^4 k^{-.22}$ there. In stage two use the unweighted sum including earlier maxima to obtain $\mathcal A k^{-.22}$. This excludes angle contact and yields $\max |Re_j|\le k^{-.11}$ in both stages. All estimates hold through a simultaneous first contact. The linear rates in stage two used only fixed stopped bounds, with inverse lengths confined to forcing estimates. Thus after $K_0,K_1$ are fixed one can bound all the finitely many factors $\mathcal A$ by $C_* W^{C_*}\exp(C_*\rho\log k)$ for a fixed $C_*$. Take $0<\rho<.001/(1+C_*)$ to justify the $k^{.003}$ allowance throughout.

### Closing the scalar tests

Averaging (18) over each group with its mass weights now gives
$$
 a_j'=2a_j[\ell-E_j+\delta(1-a_j)+\xi_j],\qquad \max|\xi_j|=o(F).
                                                                    \tag{25}
$$
For the mean use the full radial equation, which gives
$$
 \ell'=-4\left[S\ell+\sum_j X_j(1-X_j)+
                   \delta\sum_j a_j(1-a_j)+o(kF^2)\right].             \tag{26}
$$
Indeed $\ell'=-2S'=8\sum_i r_i\Phi(u_i)$. Thus the exact bracket after factoring out $-4$ is
$$
 S\ell-\operatorname{tr}(C_z(C_z-P_T))-2p_z\cdot\omega+
 2\sum_i r_i\left(\sum_j K(u_{ij})-\sum_l r_l K(u_i\cdot u_l)\right).
$$
The last sum includes all real rows. Its contribution from groups paired with their own teachers and their own lines is $\delta\sum_j a_j(1-a_j)+O(k\alpha^2)$. In the trace, replacing $C_z$ by $P_T+E$ costs $O(\sqrt k(J_0+\epsilon))$ by (15), and $(d-k)c_o^2$ is negligible. The odd term costs $O(S|\omega|)$ and higher terms involving background cost $O(\sqrt k)$ by (17) in either order. The other higher terms have error $O(k\alpha+\epsilon)$ by the own and cross estimates in (18). All these are $o(kF^2)$.

In stage one (16) and $\sum E_j^2=O(kF^2)$ give $\sum X_j(1-X_j)=-\sum E_j-\sum E_j^2=O(kF^2)$, and $\sum |a_j(1-a_j)|\le C M$. Since $M\le k/W^{40}=o(kF^2)$, (26) points strictly inward at $\ell=\pm F$. At $X_j=1-2F$ both half log speeds are positive by (25) and $a_j\le X_j$.

We next check the boundaries in (11). At $X_j=.9$ both speeds are positive. At $b_j+ga_j=g+16F$ the group drift before $\ell,\xi_j$ equals $-16F$ and the background drift is at most $-16F+\delta(16F/g)$, giving strict decrease. At $X_j-\delta a_j=1+16F$ half its derivative is
$$
 (X_j-\delta a_j)(\ell+1-X_j)+(1-\delta)\delta a_j(1-a_j)
                    +(1-\delta)a_j\xi_j<0
$$
by $1-X_j=-\delta a_j-16F$. At $\ell=-.05$ the bracket in (26) is negative by (16), $(d-k)c_o=O(kq)$ and $\delta/4<.036$. For the upper boundary of $\ell$ let $P_+=\sum(E_j)_+$, $A_*=\sum a_j(1-a_j)$. Then
$$
 \sum E_j^2\le .18P_++ .1((d-k)c_o+\ell/2)+o(kF^2),\quad
 P_+\le2\delta A_*+22kF,\quad A_*\ge-15kF .
$$
The first follows from $-.1\le E_j\le.08$ and (16). For the others use $E_j\le\delta\min(a_j,1-a_j)+16F$, $\min(a,1-a)\le2a(1-a)$ for $0\le a\le1$ and $a_j-1\le16F/g$ above one. There the excess of the minimum over $2a(1-a)$ is $(a-1)(2a-1)$ and the upper bound for $E_j$ is still positive. More explicitly, $2\delta a_j(1-a_j)+22F$ dominates $(E_j)_+$ also above one because $16+16\delta(1+32F/g)/g<22$. Moreover $a_j(a_j-1)\le(1+16F/g)16F/g<15F$ there. Thus at $\ell=10F$ the bracket is at least
$$
 10SF+.9((d-k)c_o+\ell/2)+.64\delta A_*-3.96kF-o(kF^2)>3kF .
$$
This excludes every scalar contact. Together with the preceding strict improvements this proves continuation to the first stage endpoint. If that is the mass hit, the common tests are still strict there and $J_0<W^{-12}<k^{.01}$. The same first contact argument then gives the full second stage, with the estimates from stage one retained in the running suprema.

## Arrival times and residuals

While $a_j\le.1$, (11) and (25) give half log speed at least $-.05+\delta(1-2a_j)-17F>.05$ for large $k$. Thus $a_j\ge.1$ persists once reached. If the mass threshold were never reached in stage one, (10) and the choice of $C_T$ would force every group to reach $.1$ by $C_TW$, contradicting $M<k/W^{40}$. Until each first hit of $.1$ or the end of stage two, whichever comes first, $b_j\in[.8,2]$ by (11) and $\int_0^t a_j\le10(a_j(t)-a_j(0))\le1$ by the positive log speed. Subtracting the log speeds of $a_j,b_j$ gives
$$
 \log\frac{a_j(t)}{a_j(0)}
 =2\delta t+\log\frac{b_j(t)}{b_j(0)}
       -2\delta\int_0^t a_j(v)\,dv+2\int_0^t\xi_j(v)\,dv .
$$
Consequently
$$
 \log a_j(t)=\log a_j(0)+2\delta t+O(1)                               \tag{27}
$$
until that same endpoint, using $FW=o(1)$.

At $t_h$ at least one nonexceptional index in (10) has $a_j\ge W^{-40}/2$, since the exceptional contribution is at most $2k/W^{50}$. Apply (27) to it at $t_h$ or its first $.1$, whichever is earlier. At that time the log mass is at least $-40\log W-\log 2$, so the upper bound in (10) gives $2\delta t_h+\Gamma\ge-C(\log W+L\log\log k)$. Also some line has $a_j(t_h)\le W^{-40}$ and has never reached $.1$. Applying (27) there and using (10) yields
$$
 |2\delta t_h+\Gamma|\le C(\log W+L\log\log k).
$$
The constant here can be chosen independently of $c_L,\rho\le1$, using just the stopped estimates, (10) and the bounded errors in (27). Every line still below $.1$ at $t_h$ therefore has log mass at least $-C(\log W+L\log\log k)$. Choose $c_L$ sufficiently small after $\rho$ so ten times the last error bound is less than $\rho\log k/4$ eventually, using $\log W=o(\log k)$. Require also $|t_h+\Gamma/(2\delta)|\le (\rho/16)\log k$ by the preceding estimate, decreasing $c_L$ if necessary. All lines have hit by $t_a=t_h+\rho\log k/4$.

Put $\theta=\delta/g$, $Y_j^*=b_j/a_j^{1/g}$. By (25)
$$
 (\log Y_j^*)'=2\theta(\ell-b_j)+\zeta_j,\qquad \zeta_j=-2\xi_j/g .
$$
Here $E_j=b_j+a_j-1$ and the terms in $1-a_j$ cancel since $\theta=\delta/g=1-1/g$. For any starting time $s$ within the two stages define $R_s(t)=\exp(2\theta\int_s^t\ell)$, $P_j(t)=R_s(t)\exp(\int_s^t\zeta_j)$. Then
$$
 (P_j/Y_j^*)'=2\theta a_j^{1/g}P_j,\qquad
 P_j(t)\le 2P_j(v)\quad(s\le v\le t) .                               \tag{28}
$$
Indeed $\log(P_j(t)/P_j(v))\le(20\theta F+o(F))(t-v)=o(1)$ uniformly to the end of stage two. Starting at the first $.1$ at time $s$ and using $.1\le a_j\le2$ thereafter gives $P_j(t)/Y_j^*(t)\ge c(1+t-s)P_j(t)$ by integration. Hence $b_j(t)\le C/(1+t-s)$.

For $t\ge t_a$ use $H_0=C_3/(1+.001(t-t_a))$ with $C_3$ sufficiently large. Impose $\ell\ge-H_0/2$, $1-a_j\le H_0$, initially strict. On the first face, (16) gives $\sum X_j(1-X_j)\le(d-k)c_o+\ell/2+O(\sqrt k J_0+\epsilon)$, and $\sum a_j(1-a_j)\le S H_0$. Hence (26) gives $\ell'\ge ckH_0$ since $\delta<1/2$ and $q+F=o(H_0)$. On the second face $b_j\le C/(1+t-t_a)\le H_0/4$ if $C_3\ge4C$, since each group reached $.1$ by $t_a$. Hence $a_j'\ge2a_j((g-1/2)H_0-b_j-o(F))>.001 H_0$ by $a_j\ge.1$. Both beat the barrier speeds since $|H_0'|\le.001H_0$. The other sides follow from (11), giving
$$
 |\ell|+\max_j(|1-a_j|+b_j)\le C/(1+t-t_a).                           \tag{29}
$$
On the last half of stage two the right side is $O(1/\log k)$. More precisely, $|t_h+\Gamma/(2\delta)|\le(\rho/16)\log k$, so in the clock starting at $t_b+t_i$ this half contains the deterministic interval
$$
 -\Gamma/(2\delta)+[5\rho\log k/8,\ 7\rho\log k/8]
$$
by the bound on $t_h$. Its length is $c_t\log k$ with $c_t=\rho/4$, and its start in the $\tau$ clock is $\tau_0=t_b+t_i-\Gamma/(2\delta)+5\rho\log k/8=t_b+T_c+O(W)$ by (10) and the choice of $t_i$. Each grouped direction has distance at most $2\alpha<k^{-1/10}$ to its assigned pole, so (29) proves the simultaneous mass assertion.


### Upper loss and later times

Write $1+J(t)=\sum_{n\ge0}\gamma_n t^n$. Since $\gamma_n\ge0$ and $\sum_n\gamma_n=\pi/2$, the feature $(\sqrt{\gamma_n}\,u^{\otimes n})_{n\ge0}$ in the Hilbert direct sum of the tensor spaces has the same Gram kernel as $\psi_u$. Hence the squared even residual is the sum of $(S-k)^2$, $\|C_z-P_T\|_F^2/2$ and the squared residual for $K$. On the deterministic interval the first term is bounded, and the quadratic norm is $O(\sqrt k/\log k+J_0)$ by (15), (29) and $(d-k)c_o^2=o(1)$.

For the grouped higher output subtract the teachers. Its squared norm is at most
$$
 \beta\sum_j(1-a_j)^2+Ck\alpha^2 .
$$
Indeed within each group use $K\le\beta$, and against the own teacher use $K(u_{ij})\ge\beta-C\alpha^2$ by evenness and bounded derivative. The remaining teacher pairings with students enter with nonpositive sign. Cross-group terms cost $C\alpha^2\sum_{i,l} r_i r_l(u_i\cdot u_l)^2\le Ck\alpha^2$ by covariance. The squared higher norm of the background is bounded by $\beta$ times its double sum of fourth powers with mass weights. By Cauchy-Schwarz this sum is at most the geometric mean of the analogous second and sixth sums, bounded by $Ck$ and $O(1)$ by covariance and (17). The omission costs $O(m_o)$ in norm. The triangle inequality, (29), $J_0\le k^{.01}$ and the odd test now give $\mathcal L\le Ck/(\log k)^2$. Since $d\mathcal L/dt_{\rm original}=-\|\nabla\mathcal L\|^2$, the same bound holds at every later time.

### Lower estimates on the interval

Let $B_g=(\prod b_j)^{1/k}$. By (16),
$$
 (\log B_g)'=2(1+1/(2k))\ell+O(q+J_0/\sqrt k+\epsilon).
$$
Indeed the left side is $2\ell-2\sum E_j/k$. The error has integral $O(W(q+k^{-.49}+\epsilon))=o(1)$, so $B_g(t_h)\asymp1$ by (12), and for $s=t_h$, $B_g(t)\asymp R_s(t)^{(1+1/(2k))/\theta}$. All but $O(k/W^{40})$ indices have $b_j(s)\ge1/2$ by (12) and the mass at $s$. For these indices $Y_j^*(s)\ge c$, so (28) and $P_j\le2$ give
$$
 b_j(t)\ge c R_s(t)/(1+t-s)
$$
on the claimed interval, where $a_j\ge.1$. In fact $P_j(t)\asymp R_s(t)$ since $\int_s^t|\zeta_j|=o(1)$, and
$$
 P_j(t)/Y_j^*(t)=1/Y_j^*(s)+2\theta\int_s^t a_j(v)^{1/g}P_j(v)\,dv
 \le C(1+t-s).
$$
On the remaining indices $|\log b_j(t)|=O(W)$ simply by bounded log speeds since time zero. Their cost in the average logarithm is $O(W^{-39})$. Taking geometric means therefore yields
$$
 R_s(t)^{(1+1/(2k))/\theta}\ge c R_s(t)/(1+t-s).
$$
After division by $R_s(t)>0$, the exponent on the left is $1/\delta+1/(2k\theta)$. Its reciprocal is at most $\delta$, so this gives $R_s(t)\ge c(1+t-s)^{-\delta}$ and $b_j(t)\ge c(\log k)^{-g}$ on the indicated majority.

For these indices (11) gives $1-a_j\ge(b_j-16F)/g\ge c(\log k)^{-g}$. In the fourth tensor coefficient on $e_j^{\otimes4}$ the own group contributes at most $a_j$, the other groups at most $C\alpha^2$ by covariance, and background at most $C k^{-.35}$ by (17) and Cauchy-Schwarz with its second moment. The omission is negligible. Thus on each of these indices the teacher coefficient exceeds the student coefficient by at least $c(\log k)^{-g}$. The vectors $e_j^{\otimes4}$ are orthonormal, so summing the squared deficits with kernel coefficient $1/24$ and using $4\pi\mathcal L\ge\|G\|^2$ proves $\mathcal L\ge ck/(\log k)^{2g}$.

Finally set $f_j=\ell-E_j$. The real background velocity differs from $(\ell I-E)Y_{\rm bg}$ by $O(1+J_0)$ in Frobenius norm by (15), (17), (2) and the odd test. The ideal squared norm is at least $\sum b_j f_j^2-O(\sqrt k\epsilon)$ by testing just the teacher rows in the sampled covariance. The group radial speeds per radius are $f_j+\delta(1-a_j)+O(k^{-.1})$ by (18), (20) and (24). The radial component of $z_i'$ is $|z_i|(\log r_i)'/2$. Apply $|v+w|^2\ge |v|^2/2-|w|^2$ separately to the background velocity and the grouped radial components, using $\sum a_j\le S=O(k)$. The squared parameter speed in $\tau$ is therefore at least
$$
 c\sum_j\bigl[b_j f_j^2+a_j(f_j+\delta(1-a_j))^2\bigr]
       -C(1+J_0^2+k^{.8}).
$$
Minimizing each bracket in $f_j$ gives $a_j b_j\delta^2(1-a_j)^2/X_j$. The majority bound gives a sum at least $ck/(\log k)^{3g}$, dominating the error. Since $\|(Z_{\rm full}',b')\|=2\pi\|\nabla\mathcal L\|$, where $Z_{\rm full}$ contains all real columns, taking square roots proves the gradient estimate.

## Order of constants

Fix $B$, the restart coefficient of II (10), the comparison exponent $H_B$ of R and $P_0>4(H_B+2)$, with $P_0\ge1$. Choose the background cuts of II (11), the fixed strip and count parameters above, $x_0$ and the travel and contraction constants. Choose the deadline saving $\kappa$ and then $\lambda$ as in the capture argument. Next fix $C_i$ for the tail test and $C_T$ for the mass hit. Choose $K_0$ by the covariance face, then $K_1$ by damping. Fix $C_*$ for the second-stage estimates, then $\rho$, then $c_L\le1$ for (27), and finally $C_3$ for (29). Up to the choice of $c_L$ all estimates use only the scale consequences valid for $c_L\le1$. With these fixed choices take $k$ sufficiently large. All events used are simultaneous on the original draws, and the remaining comparisons are pathwise. Their failure bounds tend to zero uniformly as $k\to\infty$ under the scale conditions used here. In particular $k\ge D^2\log\log k$ and $D\ge P_0\log d$ force uniform growth of $k$ for admissible integers $k\ge3$ as $d\to\infty$. This proves the theorem.

