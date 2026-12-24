# Learning many teacher neurons near the last date

## Theorem 1

Consider orthonormal teachers and the activations $|x|$ and ReLU. Fix $\kappa\ge1$ and $c_1,c_2>0$. Positive constants $B_*,P_0$ can be chosen in terms of these bounds alone. Fix $P\ge P_0$ and put $m=\lceil d^P\rceil$. Use deterministic data consisting of orthonormal $e_1,\ldots,e_k\in\mathbb R^d$, weights $\omega_i\in[\kappa^{-1},\kappa]$, $b_*\in\mathbb R^d$ and $c_1/d\le S_0\le c_2d$. Take $d,k\to\infty$ with $1\le k\le d$ and $k<x(\log x)^{110}$, where $x=\log d$ and all logarithms are natural.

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

Let $\mathcal D_n$ be the set of gradients of the empirical formula allowing separate slope choices at zero for every observation and row, in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. A whole zero row has derivative zero. We consider two empirical inclusions, $\dot\Theta\in-\mathcal D_n$ and the inclusion obtained by replacing $\mathcal D_n$ by the closed convex hull of limiting gradients of $L_n$ at differentiability points approaching $\Theta$. An empirical flow is a locally absolutely continuous path satisfying either inclusion almost everywhere. A full-batch gradient descent step of size $h$ subtracts $h g_n$ for any $g_n\in\mathcal D_n$.

Write $a_*=\min_i\omega_i$, $a_i=\omega_i/a_*$ and order the dates $t_i=x/(2a_i)$ increasingly, counting multiplicities. Thus $t_*=t_k=x/2$. Suppose the dates admit a partition into consecutive nonempty blocks $J_1,\ldots,J_r$, possibly just one. Let $T_j$ and $w_j$ be the first date and span of $J_j$, $K_j=\max(k,w_j)$ and $H_j=\log K_j$. Require
$$
 \begin{aligned}
 T_{j+1}-T_j-w_j&\ge\max(K_j,K_{j+1})^{B_*},&
 \sum_{i>j}|J_i|&\ge H_j^{110} &&(j<r),\\
 \sum_{i\in J_r}\frac1{H_r^{101}+t_*-t_i}&\ge H_r^{100}.
 \end{aligned}\tag{2}
$$

Under these conditions the following conclusions hold.

* With probability $1-o(1)$ both population flows $\dot\Theta=-\nabla L$ converge in parameters to functions agreeing with their teachers everywhere. Within physical time $O(x+k^{100})$ they reach $L\le2^{-584}k^{-110}$ for absolute values and one quarter of this bound for ReLU.
* For each fixed $A_{\rm acc}>0$ one can choose fixed positive $T,H_{\rm err},C_{\rm emp}$ depending only on $\kappa,c_1,c_2,P,A_{\rm acc}$. With probability $1-o(1)$ over initialization, every absolutely continuous path from the stated start of either model on $[0,d^T]$ satisfying almost everywhere
$$
 \dot\Theta=-\nabla L+\mathfrak e,\qquad
 |\mathfrak e_j|\le d^{-H_{\rm err}}|z_j|,\qquad
 |\mathfrak e_b|\le d^{-H_{\rm err}}\quad\text{when present} \tag{3}
$$
has $L\le d^{-A_{\rm acc}}$ throughout $[d^T-1,d^T]$. Errors may separate partners. The early entry bounds above apply to these paths as well. For the shared starts the exact flows satisfy $L_{\rm ReLU}(4s)=L_{\rm abs}(s)/4$.
* With joint probability $1-o(1)$, simultaneously for both models and every prefix $n\ge\lceil d^{C_{\rm emp}}\rceil$, all empirical flows have population loss $L\le d^{-A_{\rm acc}}$ at $d^T$, and every full-batch run with $h=d^{-C_{\rm emp}}$ has this accuracy at index $\lfloor d^{C_{\rm emp}+T}\rfloor$ starting at zero. Both inclusions admit global solutions and continuation at finite endpoints for every positive finite sample size. A prescribed slope flow is covered whenever it exists. These empirical assertions concern finite time.

Choose $B_*,P_0$ first, then $P$, then $A_{\rm acc}$, then the time, error and sample exponents. The early time constant depends only on the data bounds and $P$. For fixed choices the supremum of the failure probabilities over admissible deterministic problems tends to zero in the joint limit. The events may depend on the problem. Neither the number of blocks nor the number of distinct weights needs to be bounded.

## Corollary 2

Take one block, with arbitrary earlier dates, and write $H=\log\max(k,t_*-t_1)$. The conclusions hold if a terminal window $[t_*-W,t_*]$ contains at least $H^{100}(H^{101}+W)$ dates. In particular any one of the following suffices, with fixed positive constants $C,C'$.

1. At least $(\log\log d)^{202}$ dates lie within $C'\log\log d$ of the last date. This holds in particular if at least $(\log\log d)^{202}$ of the weights are at most $(1+C'(\log\log d)/(\log d))a_*$, since then $t_*-t_i=\frac x2(1-1/a_i)\le\frac{C'}2\log\log d$ for them.
2. The span is at most $k^C$ and at least $(\log k)^{202}$ dates lie within $C'\log k$ of the last date.
3. The span is at most $k^C$, $\log d\le k^{C'}$ and at least $(\log k)^{202}$ dates lie within a fixed multiple of $\log\log d$ of the last date.

**Proof.** Each date in the window contributes at least $1/(H^{101}+W)$. In the first case $H\le2\log x$ eventually. In the second $H\le\max(1,C)\log k$, and the third reduces to the second since $\log x\le C'\log k$. In each case the count exceeds the required bound eventually. The fixed constants affect only how far out in the limit this holds. $\square$

**Scope.** Theorem 1 gives a sufficient condition. It excludes bounded ranks, ranks at or above the stated upper bound and lists for which every partition fails (2). In particular a polynomial bound on the span alone does not permit replacing $\log k$ by $\log\log d$ in case 2. To see the distinction take $d=\lceil\exp(\exp(\sqrt k))\rceil$, $q=\lceil(\log k)^{202}\rceil$, and take lags $t_*-t_i$ equally spaced from zero to $\sqrt k$ on $q$ lines and equal to $k$ on the rest. Realize lag $u$ by $\omega=(1-2u/x)^{-1}\in[1,2]$. Even the sum over all dates is at most
$$
 (\log k)^{-101}+(q-1)(1+\log q)/\sqrt k+k/k=O(1).
$$
Every terminal block has $H_r\ge\log k$. This example concerns only the implication between the hypotheses.

## Overview

Follow a continuous distribution of rows. Most rows start with small projections on every teacher. A few have large projections and grow quickly near a teacher line. Their growth limits how long the line can wait before it carries appreciable mass. The other rows still contribute to the output. We track their second moments, including the part outside the teacher span.

A learned line keeps a share of this remaining mass. Close to a possible shortage its share has a lower bound inversely proportional to the time since learning. Summing these bounds explains the last test in (2). We also need the mass on the teachers to be spread over many lines. This can take extra time after the last line is learned.

In a long gap, dissipation gives enough accuracy for a fresh start. Comparing rows in the same field shows that the marks on future axes still have nearly their original distribution when weighted by row mass. Finally we sample the continuous solution, compare outputs at finite width and use descent at small loss.

## Proof of Theorem 1

### Units, field and notation

Put $\mu=\sqrt{2/\pi}$, $\ell=1$ for absolute values and $\ell=1/2$ for ReLU. Divide rows and linear displacement from $b_{\rm in}$ by $\sqrt{a_*}$. Use normalized time $t=a_*\ell^2\mu^2 s$ for physical time $s$. In the exact paired evolution the odd residual vanishes and each pair is the corresponding absolute row multiplied by $\pm1/\sqrt2$ in these units. Indeed splitting $v_+=(|v|+v)/2$ cancels the odd terms, the gradient in a fixed even residual is homogeneous of degree one and uniqueness preserves the pairing. Thus $L=a_*^2\ell^2\mu^2 E$ with $E$ half squared normalized even residual. We return to freely moving parameters at the end.

Complete the teacher frame and draw a standard Gaussian vector $q$ in it. Start the continuum with squared length $S_0/a_*$ in direction $q/|q|$. Denote squared length by $r$ or $r_z$, direction by $u$, the full measure weighted by $r$ by $M_f$ and its total by $S_f$. Integrals over label subsets always use original probability without renormalization. Put $\psi_u=|u^TX|/\mu$. The potential $\mathcal H(u)$ is the Gaussian inner product of $\psi_u$ with $\int\psi_v\,dM_f(v)-\sum_i a_i\psi_{e_i}$. We use Euclidean lengths, the Frobenius norm on arrays, and Gaussian $L^2$ on outputs. Unless specified otherwise, bounds $C,c>0$ may change and depend on the weight and start bounds and earlier choices. Empty nonnegative maxima and sums are zero.
Write $A_{\rm tot}=\sum_i a_i$, $R_t$ for this normalized residual, $B_i=\int u_i^2dM_f$, $u_o$ for the component off the teacher span and $R=\kappa^2$. The symbol $r$ in a row formula always means squared length. We write $z=\sqrt r\,u$ for a continuum row. The components $u_i$ refer to the teacher frame. For $v\in\mathbb R$ write $v_-=\max(-v,0)$.

For clarity we derive the field identities for the whole interval of weights.
$$
 \langle\psi_u,\psi_w\rangle=1+J_{\rm ker}(u\cdot w),\quad
 J_{\rm ker}(v)=\sqrt{1-v^2}+v\arcsin v-1,\qquad
 u'=-\nabla_s\mathcal H,\quad (\log r_z)'=-4\mathcal H. \tag{4}
$$
Here and below $J(v)=J_{\rm ker}(v)$. Put
$$
 \begin{gathered}
 J_4(v)=J_{\rm ker}(v)-v^2/2,\quad G(v)=J_4'(v)/v,\quad b_0=\pi/2-1,\quad
 \beta=\pi/2-3/2,\quad\delta=2\beta,\quad g=1+\delta,\quad\theta=\delta/g,\\
 0\le J_4(v)\le\beta v^4,\quad vJ_4'(v)\ge4J_4(v),\quad
 v^2/6\le G(v)\le b_0v^2,\qquad 6G(v)/v^2=1+O(v^2).
 \end{gathered}\tag{5}
$$
The kernel follows by integrating in the plane of the directions, at angle $\varphi$, using radial second moment two and angular integral $2(\sin\varphi+(\pi/2-\varphi)\cos\varphi)$ for the product of absolute cosines. Expanding $J'=\arcsin$ in its power series with positive coefficients gives (5) with continuous limits. Differentiating $r\mathcal H(u)$ gives the two velocities.
At $v=u\cdot w$ the spherical kernel Hessian is
$$
 (w-vu)(w-vu)^T/|w-vu|-v\arcsin(v)I_{\rm tan}. \tag{6}
$$
The first term extends by zero and is Lipschitz by bounded derivatives away from zero and splitting segments at zero. The second uses $\arcsin v=\pi/2-\varphi$. Thus values and spherical derivatives through order two are bounded and Lipschitz in the source direction uniformly in dimension. The same Lipschitz bound holds in the test direction using parallel transport. The row gradient multiplies angular factors by the length, so is locally Lipschitz through zero by $|\widehat z-\widehat y|\le2|z-y|/|y|$ for nonzero vectors.

Sources carry squared lengths, giving the same local argument in supremum norm for bounded label functions. The differential of the loss along the solution is minus the sum or integral of squared gradient lengths. The mean residual bounds the difference of total student mass and $A_{\rm tot}$, so descent bounds the mass. Equation (4) then gives continuation and persistence of nonzero lengths. In particular the continuum solution exists uniquely for all finite forward times.

Write $b=b_0$, $\alpha=\pi/2$, and $U_{\rm W}(v)=\arcsin(v)/v$ with value one at zero. In clock estimates $J$ without argument denotes an assignment threshold. The covariance of a measure here means its uncentred second moment matrix. A positive measure of covariance norm $N$ contributes at most $CN$ to the centred potential through spherical order two. Indeed the value and gradient use $J(v)\le bv^2$ and $|J'(v)|\le\alpha|v|$.

In (6) test on a unit tangent, using bounded $J''$ for $|v|\le1/2$ and mass at most $4N$ elsewhere. The same proof holds on a restriction with the covariance restricted to the test subspace. By uniqueness the full measure has coordinate reflections and rotations off the teacher span. Thus off span each covariance eigenvalue is the complementary trace divided by $d-k$ when $d>k$.

For a set $W$ of later teachers, replace their features by their means to define reduced energy $E^r$. Let $E_W=b\sum_{i\in W}a_i^2/2$ and $B_W=\int\sum_{i\in W}u_i^2dM_f$. Orthogonality of the centred teacher features gives
$$
 E^r=E-E_W+\sum_{i\in W}a_i\int J(u_i)dM_f . \tag{7}
$$
Thus $E^r$ can rise by at most $C B_W$ evaluated at the endpoint. The series $J(v)=\sum_{j\ge1}\eta_j v^{2j}$ has positive coefficients with $\eta_1=1/2,\eta_2=1/24$, $\sum\eta_j=b$, $\sum2j\eta_j=\alpha$. By expanding the double integral, squared norm equals squared mean plus the sum of $\eta_j$ times squared Frobenius errors of order $2j$ moment tensors. This holds also for conditional expectation on a set of axes, using projected vectors in the tensors. In fact independent copies of unobserved inputs in the two features give kernel $1+J(z\cdot v)$ on their projections. In spherical differentiation put unused source and test lengths on mutually orthogonal extra axes.

Let $y=|u_o|$ denote length off span. For a block of weights at most $a$, date $t_a=x/(2a)$, write $G$ for its Gaussian mark norm. On the complementary length cut $||q_o|/\sqrt d-1|\le d^{-1/4}$,
$$
 (\log|u_i/y|)'=a_i U_{\rm W}(u_i)-D_i^{\rm st}+D_o^{\rm st},
 \qquad B_i\le D_i^{\rm st}\le\alpha\sqrt{S_f B_i},\quad
 0\le D_o^{\rm st}\le\alpha S_f/\sqrt{d-k}, \tag{8}
$$
where $B_i=\int u_i^2dM_f$ and $D^{\rm st}$ denotes the divided ambient student derivative. The angular subtraction cancels. For a positive test component $t$ and source modulus $v$, write $z$ for the remaining dot product. Pairing signs gives
$$
 v[\arcsin(z+tv)-\arcsin(z-tv)]/(2t)\in[v^2,\alpha v].
$$
Indeed arcsine has derivative at least one and equals a constant minus spherical distance on dot products. The reflected tests are at distance $2\arcsin t\le 2\alpha t$. Integration and Cauchy-Schwarz give (8). Zero components follow the multiplicative equation and nonzero ones cannot reach zero in finite time by uniqueness. Apply this also in the complementary direction using rotations. From $1\le1+J\le\pi/2$,
$$
 4S_f(A_{\rm tot}-\alpha S_f)\le S_f'\le4S_f(A_{\rm tot}+bR-S_f). \tag{9}
$$
Hence $S_f\le Ck$ from time one and $\int_0^{Cx} S_f=O(kx+x)$. Since $U_{\rm W}(v)-1\le b v^2$, integrating (8) under the trial bound $4G e^{-a(t_a-t)}$ improves it whenever the right side is sufficiently small. Indeed the excess integral is $O(G^2e^{-2a(t_a-t)})+o(1)$ and the initial ratio norm is $(1+O(d^{-1/4}))G/\sqrt d$. Thus
$$
 |u_{\rm block}|/y\le 4G e^{-a(t_a-t)}\quad (G e^{-a(t_a-t)}\le c_{\rm small}). \tag{10}
$$
We use (10) for $0\le t\le2x$, also for one coordinate alone and for trajectories in the same prescribed field. On this interval the integrated complementary term in (8) is $O((kx+x)/\sqrt{d-k})=o(1)$.
The cut fails with probability $O(e^{-c\sqrt d})$ by the chi-square exponential moment. By (4) and (9) the integral of the supremum of squared lengths on its failure set through $2x$ is $O(e^{-c'\sqrt d})$. Here $\sqrt k=o(x)$ and every fixed power of $\max(k,x)$ is $d^{o(1)}$.

For the initial interval write $S=S_f$, $l=2(A_{\rm tot}-S)$ and $N_{\rm full}$ for the operator norm of the student covariance. Take $t_b=\eta x$, with $\eta>0$ fixed sufficiently small depending on $R$. The logistic comparison (9) gives $S\asymp k$ by $O((1+x)/k)=o(x)$, $\int_0^{t_b}S=O(kx+x)$ and $S\gtrsim\min(k,S_0)$. Up to $t_b$ test $N_{\rm full}\le S d^{-1/2}$. The student errors in angular log rates and nonconstant radial rates integrate to $O((kx+x)d^{-1/4})$ by (8) and the covariance bound. Teacher contributions are bounded by $C_R$ per unit.

Thus every directional coordinate grows by at most $C e^{C_R\eta x}$ relative to its start and each squared length relative to $S$ by at most the same bound, increasing $C_R$ by an absolute factor. Choose $3C_R\eta<1/8$ and $\eta<1/(8R)$. The uniform-sphere moments improve the test to $N_{\rm full}\le CS d^{-7/8}$. Integrating the signed log mass equation gives $\int_0^{t_b}|l|\le Cx$ (differentiate $|\log(S/A_{\rm tot})|$, with error $O_R(1+S d^{-1/2})$). The rate equation $S'=4S(A_{\rm tot}-S+O_R(1))$ after entry in the band gives $|l(t_b)|\le C$.
In particular $\int_0^{t_b}\|\mathcal H\|_{C^2}\le Cx$ and the angular Hessian integrates to $O(1)$ on the first unit. The $C^2$ norm sums the suprema of value, spherical gradient and operator norm of the spherical Hessian.

### Starting a block

For block $J_j$ suppress the subscript on $K,H,T$. Start at
$$
 s_j=T-F_0 H,\qquad v_i=\exp(a_i(s_j-t_i))\quad (i\text{ in this block}).       \tag{11}
$$
Here $F_0$ is a large fixed constant. We have $K\le\max(k,x)$, $H=O(\log x)$, $k\ge H^{110}$ (in the final block even $k\ge H^{201}$). These lower bounds on $k$ follow from the later count and the maximum summand $H^{-101}$ in (2). In particular $s_1$ is a positive fixed fraction of $x$ or larger. Set $U=40$. All local calculations fit in $K^U$ units. The part through the last hit will take at most $w_j+C\sqrt k+O(F_0H)$ from the start.

We first prove a local implication. Given the starting bounds below, every arriving line acquires assigned mass at least $.1$ within $CH+C\sqrt k$ of its date. After an additional interval we obtain reduced residual norm at most $K^{-10}$ in a nonfinal block and $o(1)$ in the final block. We then establish the starting bounds by induction. Use elapsed time from $s_j$ locally except when comparing with the absolute dates. Old lines are those of earlier blocks. Let $N$ be the total normalized weight in this and later blocks and $\tau$ that of later blocks. On the complementary length cut restrict the current and strictly later Gaussian vectors separately to balls of radius $K^{50}$, with a possible further restriction on earlier marks. Assume the following bounds.

* Old assignments have masses $a_i+O(K^{-A_0})$ within chord $K^{-A_0}$ of their signed axes. Principal rows have projection length on the old axes $\le K^{-A_0}$ and mass $N+O(K^{-A_0})$. The remaining class on the restricted labels, called the bad class, has mass $\le K^{-A_0}$ and arbitrary old projection. For these last two classes separately the initial mass law of the arriving marks on their ball is a constant times Gaussian law to relative $O(K^{-A_0})$. Every restricted label, including each old assignment, satisfies $u_i/|u_o|=v_i q_i(1+O(K^{-A_0}))$. These ratios are required on the coordinates in $J_j$, with $o$ denoting the true complement.
* Later ratios have norm smaller than every inverse power of $K$ on these labels throughout the calculation. The total starting mass of all other labels is $\le \exp(-cK^{100})$ plus $O(\exp(-c\sqrt d))$. They stay in the flow unassigned. This cost survives even the crude absolute log gain $O(kK^U)$ by (4),(9). All classes respect coordinate reflections and complement rotations. We need no permutation symmetry on the teachers.

### Moments, assignments and continuation tests

In the block argument $L$ denotes background mass in the represented coordinates. We call lines of $J_j$ arriving and those of subsequent blocks later. Start the background with the principal rows whose scores $\chi_i=q_i^2/2$ on all arriving lines are below $s=H^5$. Use $J=DH$ without argument as a threshold and a grid of spacing $\Delta=K^{-6}$ from zero. The remaining principal rows and the bad class are tails. Background rows deleted later also become tails. Only tails can be newly assigned. Membership changes only affect the estimates. Use actual masses everywhere, with $p_i$ the mass assigned permanently to each line, initially zero except on old lines. A pole represents that mass on the signed axis, and chord means Euclidean distance of unit directions.

Write $\nu$ for background mass measure, $b_i=\int u_i^2d\nu$ on arriving axes and zero on old and later axes. Put $A=A_{\rm tot}$ and
$$
 \begin{gathered}
 M=\int |u_o|^2d\nu,\qquad B=\sum b_i,\quad L=B+M,\\
 X_i=b_i+p_i,\quad d_i=X_i-a_i,\quad S=L+\sum_i p_i,\quad
 l=2(A-S),\quad Z_i=b_i+g(p_i-a_i),\quad \alpha_i=(a_i-p_i)b_i .
 \end{gathered} \tag{12}
$$
When computing the approximate field retain only arriving dot products for the background, using orthogonal extra coordinates for unused lengths. Keep all teachers and poles. Set $d_o=0$, $U_i=u_i^2$, $U_o=|u_o|^2$ and $V(u)=\int J_4(\sum_{\rm arriving}u_i w_i)d\nu(w)$ with ambient derivatives $V_i$. Then the represented field and corresponding rates are
$$
 \begin{aligned}
 \mathcal H_{\rm rep}(u)&=-l/2+\tfrac12\sum_{\rm all} d_j U_j-\sum_i(a_i-p_i)J_4(u_i)+V(u),\\
 \mathcal C(u)&=\sum_i(a_i-p_i)(2J_4(u_i)-u_iJ_4'(u_i))-2V+u\cdot\nabla V,\\
 B_j^{\rm ang}&=-d_j+(a_j-p_j)G(u_j)-V_j/u_j,\qquad
 R_j=B_j^{\rm ang}+d_j+\mathcal C(u),\\
 (\log |z_j|)'&=l-d_j+R_j,\qquad
 (\log |u_j|)'=B_j^{\rm ang}-\sum_{\rm all}U_h B_h^{\rm ang}.
 \end{aligned} \tag{13}
$$
Use index $o$ as a single coordinate with length $|u_o|$. Here $z_j$ is a coordinate of the test row. Omit the teacher term off span. Indeed its coordinate rate is $-2\mathcal H-\partial_j\mathcal H/u_j+u\cdot\nabla\mathcal H$, cancelling the quadratic mean. At zero use the continuous multiplicative equation.

Define errors from the actual motion between cuts by
$$
 b_i'=2b_i(l-d_i+f_i),\quad M'=2M(l+f_o),\quad
 p_i'=2p_i(l-Z_i+f_i^p). \tag{14}
$$
For motion in the represented field average $R_j$ with weights $w_j^2d\nu/b_j$, using $f_o$ off span. In the represented field at a pole $-2\mathcal H_{\rm rep}(e_i)=l-Z_i-2V(e_i)$, so $f_i^p=-2V(e_i)$. When actual rows are represented by a pole, average their actual half log mass rates with their mass fractions, using the exact pole rate until insertion. Include actual field differences in the errors whenever appropriate. A line waits until its first hit $\sigma_i$, the first $p_i\ge .1$, and is learned for ever afterwards. A missing hit has time infinity. Waiting estimates include the incoming limit at a hit. For jumps we use both sides. A deadline bounds the available waiting duration, also on a truncated interval.
Old lines start active and learned. Later lines stay inactive in the calculation. An arriving line becomes active permanently at first $b_i\ge .25$. Only active lines may receive assignments.

For projected background squares bounded by $Q_b$, reflection gives on any test
$$
 0\le V_i/u_i\le C\max_{j\text{ arriving}}\int w_i^2w_j^2\,d\nu+C\nu(1)e^{-c/Q_b}
 \le C Q_b b_i+C\nu(1)e^{-c/Q_b},\qquad u\cdot\nabla V\ge4V\ge0. \tag{15}
$$
Here $\nu(1)$ denotes total mass.
Condition on moduli and average independent signs. Pairing sign $i$ gives the difference of $J_4'$ at the remaining sum plus and minus $|u_iw_i|$, times $|w_i|/(2|u_i|)$. If both arguments lie in $[-1/2,1/2]$, use $J_4''(v)=O(v^2)$. Averaging gives at most $C w_i^2\sum_{j\text{ arriving}} u_j^2 w_j^2$. Otherwise the divided expression is bounded since reflection of $u$ moves it through angle $2\arcsin|u_i|$ and $\arcsin(u\cdot w)$ is a constant minus spherical distance. Write the two arguments in random order as $s+\epsilon t,s-\epsilon t$, where $s$ is the remaining signed sum, $t=|u_iw_i|$ and $\epsilon$ is an independent uniform sign. This leaves the exceptional event unchanged. Each argument has exponential moment at most $\exp(\lambda^2 Q_b/2)$ at parameter $\lambda$ by $\cosh x\le e^{x^2/2}$ and $\sum_{j\text{ arriving}} u_j^2 w_j^2\le Q_b$. A union bound gives the exceptional term. The quotient at zero uses the continuous limit by spherical differentiation. Convexity gives the lower sign in the divided estimate. Integrate (5) for the radial inequality.
This applies to projected vectors since their squared coordinates sum to at most one.

Before the first grid test, on arriving axes we have
$$
 M(0)=N(1+O(K^{-A_0/2})),\qquad
 b_i(0)=Nv_i^2(1+O(K^{-A_0/2})).                              \tag{16}
$$
The Gaussian second moment lost at the score cut is $O(k(1+H^5)e^{-H^5})$ by integration of the score density, and the ball restriction costs exponentially little. For large $F_0$ the missing complementary fraction on principal labels is $O(K^{-2A_0}+K^{100-2F_0})$ plus the later error. Integrate the squared coordinate ratios before making any approximation, so that the error remains relative even for tiny $v_i$.

At each grid including zero take all continuous contacts on the incoming side, including activations. Test the assignments specified below on incoming tails and make them together. Delete background rows failing either incoming test
$$
 .8L\le M+\sum b_i q_i^2\le1.2L,\qquad
 \sum b_i q_i^2\ge .8B\quad\text{if }B\ge H^{40}\max b_i. \tag{17}
$$
An injection causing a hit starts the learned interval with the outgoing pole mass. A deletion cannot activate a line. Test through all arriving hits and in the final block also during the possible additional wait defined below.

We impose the following tests up to first contact, including incoming limits. To continue the estimates past a grid time we will also bound every proposed change of membership.

* The sum of past incoming assignment masses plus present unassigned
  tail mass is at most $e^{-10J}$. Assigned chords to signed poles
  are at most $e^{-J/2}$. Total background deleted mass and cumulative
  absolute log loss per background moment **at grid cuts** are at most
  $e^{-20J}$ (start the counters after the initial score restriction).
* $L\ge H^{98}$. The absolute errors in (14) and in individual background
  half log-square coordinate rates relative to $l-d_i$ or $l$
  are $\le H^{-10}$ and have integral at most $H^{-10}$ **separately**
  for each coordinate, using the supremum over current background labels
  for that coordinate. For individual rates use the log of the coordinate modulus, or of complementary length for a projected complement. All tests on background coordinates refer only to represented components.
* On every arriving line up to hit,
$$
                  \int b_i/L\le H^{-25}.                         \tag{18}
$$

The charge excludes initial old assignments. Require also that retained old projections and initial old chords stay below $K^{-A_0/2}$. All estimates below hold on available prefixes, with polynomial losses independent of $D,A_0,F_0$.

In these formulas complementary terms can be evaluated on the lifted meridian using just teacher dot products. The value error is $O(k/\sqrt{d-k})$ and the gradient error $O(k(d-k)^{-1/4})$ by the following estimate. The omitted complementary dot product has mean absolute value at most $1/\sqrt{d-k}$ by uniform orientation. Use the Lipschitz bound on $J$, the square root modulus of arcsine and the zero average of the omitted direction when its dot product is dropped.

For divided teacher derivatives the same negligible conclusion follows, for example by interpolation. The spherical gradient difference is uniformly $O(k(d-k)^{-1/4})$ and has Lipschitz first derivative $O(k)$ by (6) using orthogonal extra directions. Taking geodesic differences at step $(d-k)^{-1/8}$ bounds its derivative by $O(k(d-k)^{-1/8})$. Divide by a small coordinate by integrating the spherical derivative difference from its zero on the corresponding equator.

For the radial term use that $v\arcsin v$ is Lipschitz in angle. The complementary divided ambient derivative is $O(k/\sqrt{d-k})$ by the sign pairing in (8). Thus in the projected bookkeeping we use zero complementary covariance in rates, retaining $M$ in total mass. Moving omitted small background components to orthogonal extra directions changes the spherical field and divided rates by $O(kK^{-A_0/2})$ by the same reflection argument and (6).

These changes, the small omitted background mass in $S$, the assigned chord errors, the unassigned tail mass and the mass of permanently excluded labels together cost at most $K^{-D/3}$ in rates if $A_0$ is sufficiently large. On old poles use the actual assigned average as in (14). In (15) for projected sources use the signs of the new components only, lifting the source and test with orthogonal extra coordinates. The proof by conditioning on signs is identical since $\sum u_i^2\le1$. For the retained individual rates of the complementary length use (13) with no own nonlinear term.
The radial derivative difference for assigned chords uses Lipschitz continuity of $v\arcsin v$ in angle. Evaluating a rate on its pole costs at most $Ck e^{-J/2}$. In particular $f_i^p=-2V(e_i)+O(K^{-D/4})$. Later centred teachers have negligible value and angular effect on the restricted labels, but are included in global field bounds.

### Mass bounds and the inactive count

Put
$$
 Q=l^2/2+\sum_i[d_i^2+(g-1)(p_i-a_i)^2],\qquad
 W_0=\sum_i[b_i(l-d_i)^2+p_i(l-Z_i)^2]+Ml^2. \tag{19}
$$
The partials of $Q$ in $b_i,p_i,M$ are $2(d_i-l),2(Z_i-l),-2l$.
In the estimate
$Q'\le-2W_0+2\sum v f_v^2$ sum over the pairs $(v,f_v)=(b_i,f_i), (p_i,f_i^p), (M,f_o)$, counting the last once.
By (16) we have $Q=O(k)$ and $|l|=O(1)$ initially. First stop at $Q\le C_{\rm en} k$ with twice an initial upper bound.
Then $S=A+O(\sqrt k)$, $\sum X_i^2\le Ck$ and
$$
 l'/4=-Sl+\sum (b_i d_i+p_i Z_i)-\sum v f_v . \tag{20}
$$
The forcing is $O(k)$ already by the pointwise tests, so damping and the total jumps give $|l|\le C$. Both rates are negative for large $X_i$, proving $X_i\le C$ even allowing the total injections. Now $\int\sum v f_v^2\le CkH^{-20}$ by the separate bounds, counting $M$ once with $M\le Ck$. A jump of mass variation $j$ costs $C\sqrt k\,j+Cj^2$ in $Q$. This improves the stop and gives $\int W_0\le Ck$.

For any fixed $h>0$, on $l\le-h$, $W_0/k$ has a uniform positive lower bound. Otherwise take a sequence tending to zero, extracting a limit of $l$ and a weak limit of the empirical laws of $(a_i,b_i,p_i)$ on their compact box. The complementary term forces $M/k\to0$, hence $\mathbb E(X_i-a_i)\to0$ in empirical mean by mass balance. The limiting nonnegative teacher integrand vanishes on the support. With only background present $X_i=a_i+l$, with only pole present $X_i=a_i+l/g$, and both positive would require $b_i=l<0$. Even at zero mass the deficit is at least one. Thus the mean deficit is at least $\min(1,h/g)$, a contradiction. Thus $|\{l<-h\}|\le C_h$.

Off bounded bad time use $l\ge-1/8$. Before activation the log speed of $b_i$ exceeds one on this set. Bounded rates elsewhere and the deletion budget give $b_i(u)\le Cb_i(v)e^{-(v-u)}$ for preactivation $u\le v$. Thus $\int_{\rm preactivation} b_i\le C$ and positive components activate within $O(1+|\log b_i(0)|)$ if time permits. Below $.25$ on active waiting excursions subtract at most another $.1$ in the half rate. Both component rates have a positive margin when $X_i\le .25$. Thus bounded bad time and log jumps give both active floors $X_i\ge c$ on active lines and $b_i\ge c$ while actively waiting. For $0<p_i\le .1$,
$(\log(p_i/b_i))'=2\delta(a_i-p_i)+2(f_i^p-f_i)\ge c$ and jumps help. Integrate backwards using the waiting floor at the terminal point and the upper bound earlier. On learned excursions below $.1$ the initial ratio is bounded below, giving the pole floor $p_i\ge c$ from $X_i$. In particular $\int_{\rm waiting}p_i\le C$ and $b_i\ge c$ on active waiting intervals. Initial old poles use $p_i=X_i$ directly.

For learned lines with positive background set $w_i=b_i p_i^{-1/g}$. Subtract (14) to get
$(\log w_i)'=2\theta(l-b_i)+2(f_i-f_i^p/g)$.
On any learned interval $[v,t]$ put $\mathfrak r(u)=(M(u)/M(v))^\theta$.
Then
$$
 b_i(t)\asymp{\mathfrak r(t)\over 1/b_i(v)+\int_v^t \mathfrak r},\qquad
 \int_v^t b_i\le C\log(1+C b_i(v)\int_v^t \mathfrak r).
 \tag{21}
$$

Indeed take $F_i(v)=1$ and
$d\log F_i=2(\theta l+f_i-f_i^p/g)\,dt+d_{\rm jump}\log w_i$.
Equation (14) gives $F_i\asymp \mathfrak r$ since the separate error integrals are small and pole log jumps cost at most injections divided by the floor. The ratio $F_i/w_i$ is continuous at jumps and satisfies
$$
 F_i(t)/w_i(t)=1/w_i(v)+2\theta\int_v^t F_i p_i^{1/g}. \tag{22}
$$
Use $p_i^{1/g}\asymp1$ and integrate the resulting upper bound to obtain (21).

For $n_{\rm in}$ the number of inactive lines we claim
$$
 n_{\rm in}(t)\le C_U H L(t). \tag{23}
$$

Work backwards while $M(u)\le K_{\rm rev} M(t)$ on $[v,t]$, $K_{\rm rev}$ a large fixed
constant. For a positive background on a line learned by $t$, start (21) at $v$ or the hit,
whichever is later, calling this point $v_i^\circ$.
Divide (22) by the terminal multiplier, comparing each earlier multiplier directly with that one. This gives
$b_i(v_i^\circ)/b_i(t)\le C K_{\rm rev}^\theta[1+(t-v)b_i(v_i^\circ)]$.
If
$C K_{\rm rev}^\theta(t-v)b_i(t)\le1/2$, the reciprocal formula, multiplied
out, gives $b_i(v_i^\circ)\le C K_{\rm rev}^\theta b_i(t)$ by absorption.
Otherwise the ratio is at most $C K_{\rm rev}^\theta(1+t)$ by the same
formula and the upper bound on $b_i(v_i^\circ)$. At intervening hits
$b_i(v)\le C b_i(v_i^\circ)$ by the hit floor. Active waiting lines at $t$
have ratio $\le C$. Consequently summing over active positive backgrounds at $t$,
$$
 \sum \log (b_i(v)/b_i(t))
 \le Ck+\theta k\log K_{\rm rev}+C_{\rm rev}(t-v)L(t)H .                            \tag{24}
$$
Indeed the second case has at most $C K_{\rm rev}^\theta(t-v)L(t)$
indices by summing $b_i(t)$, and each costs at most an additional
$\log(1+t)$. The constant in $Ck$ is independent of $K_{\rm rev}$. Here $\log(1+t)\le C_U H$. On initial old lines replace the log ratio by
$$
 \int_v^t2(d_i-l)=-2\theta\int_v^t l+g^{-1}\log(p_i(v)/p_i(t))+O(1)
 \le\theta\log(M(v)/M(t))+C
$$
by (14). Thus these lines use only their own share of the first two terms in (24). Zero inactive lines have the same negative integrated bound as positive inactive ones.

For inactive lines at $t$, $\int_v^t(d_i-l)\le-c(t-v)+C$ by the bad time estimate. For positive active backgrounds use
(14) and (24). In fact their integrals of $2(d_i-l)$ equal
$\log(b_i(v)/b_i(t))$ up to twice the integrated errors and
the log jumps. Summing and using
$2\sum(d_i-l)=-2M-(2k+1)l$, put $R_M=2\int_v^t(f_o)+\sum\Delta\log M$. Then
$$
 (k+1/2)\log(M(v)/M(t))
 =2\int_v^t M+\sum_i\int_v^t2(d_i-l)-(k+1/2)R_M . \tag{25}
$$
Consequently
$$
 (k+1/2)\log(M(v)/M(t))
 \le Ck+\theta k\log K_{\rm rev}+(C_{\rm rev} H L(t)-c n_{\rm in}(t))(t-v).                  \tag{26}
$$
Here $C_{\rm rev}$ may depend on $K_{\rm rev}$. We used $2\int M\le 2K_{\rm rev} M(t)(t-v)$, and errors in the log of $M$
cost $O(k)$. Choose $K_{\rm rev}$ so $(1-\theta)\log K_{\rm rev}>C+3$.

Failure of (23) makes the time term nonpositive. This precludes backward contact even at a reverse jump of log size $o(1)$. Then $M(0)\le K_{\rm rev} M(t)$, impossible since failure implies $L(t)\ll N$ and $n_{\rm in}\le N$.

For horizon $T_{\max}=K^{40}$ use the same identity and the old pole formula above. Below $k/(1+T_{\max})$ start at its last downward crossing $v$, which exists by (16). Then $M(v)\ge e^{-o(1)}k/(1+T_{\max})$ and $\int_v^t M\le k$. From hit in (21), using $M\le Ck$ throughout, every positive active background at $t$ satisfies
$b_i(t)\ge c(M(t)/(Ck))^\theta/(1+T_{\max})$, also true while waiting by the floor. Each active log ratio is thus at most $C+\log(1+T_{\max})+\theta\log(Ck/M(t))$. Use (25) with these bounds and the inactive estimate. Since $\log(1+T_{\max})=O(H)$ this gives $(1-\theta)\log(k/M(t))\le CH$. Hence $M\ge K^{-C}$.
In particular all positive active $b_i$ are polynomially bounded below, and
(21) gives $\int_{\rm learned} b_i\le CH$. For any set learned by
$v$, $\int_v^{T_{\max}}\max_{\rm set} b_i\le CH$ on available time, since
the same upper formula in (21) with initial value $C$ bounds all of
them at once.

### Integrated deviations and dates

For any subinterval $[v,t]$ let
$I_v$ be the set already active at $v$. We prove, with the
first three integrals over that interval,
$$
 \int |l|+\int\max_{i\in I_v}(d_i)_-
 +\int\max_i(p_i-a_i)_+\le CH,\qquad
 \int_{\rm learned}|a_i-p_i|\le CH.                             \tag{27}
$$

Adding (14) gives the signed equation
$$
 d_i'/2=X_i l-(b_i+gp_i)d_i+\delta p_i b_i+b_i f_i+p_i f_i^p . \tag{28}
$$
On active lines write
$h_i=1$ before hit, $g$ thereafter. Then
$$
 d_i'=2X_i(l-h_i d_i)+\mathfrak e_i,\qquad \sum_i\int |\mathfrak e_i|\le CkH.          \tag{29}
$$
Apart from the rate errors with their masses, $\mathfrak e_i/2$ equals $\delta p_i(a_i-p_i)$ before hit and $\delta b_i(d_i+p_i)$ afterwards, since $gX_i-(b_i+gp_i)=\delta b_i$. Its modulus after hit is at most $Cb_i$. This proves (29) by the preceding integral bounds. Inactive $b_i$ have total variation $O(k)$
in sum by their preactivation integrals. First,
$\int M|l|\le CkH$. Differentiate
$\sum_{\rm active}(d_i)_++l_+/2$.
When $l\le0$ the derivative is bounded above by the absolute errors.
When $l>0$ rewrite it as
$\sum_{\rm active}(d_i)_-+\sum_{\rm inactive}(a_i-b_i)-M$.
The negative parts have nonpositive main derivative, giving the
additional $-2Ml$ up to the errors of (14) for $M$ and inactive
variation. Activation adds no positive part and ordinary jumps cost
bounded total variation. More explicitly, writing $Y_+$ for the differentiated quantity,
$$
 Y_+'\le\sum_{\rm active}|\mathfrak e_i|+\sum_{\rm inactive}|b_i'|
             +2M|f_o|-2M l_+ . \tag{30}
$$
This holds almost everywhere, including level sets. Hence $\int M l_+\le CkH$. Integrating the signed $M$ equation gives $|\int Ml|\le Ck$, and so $\int M|l|+\operatorname{Var}M\le CkH$.

Until the number of active lines reaches $c_{\rm act} k$ for small fixed $c_{\rm act}$,
$M\ge ck$ by the mass bound, $S=A+O(1)$ and the inactive upper bound.
On the remaining interval we show
$$
 \int |l-\lambda_{\rm bal}|\le CH,\qquad
 \lambda_{\rm bal}={\sum_{\rm inactive}(a_i-b_i)-M\over
                       1/2+\sum_{\rm active}1/h_i}.               \tag{31}
$$
Here $|\lambda_{\rm bal}|\le C$ and its total variation is $O(H)$ by the
numerator variation $O(kH)$ and denominator variation $O(k)$, counting tied changes separately. Put $x_0=(l-\lambda_{\rm bal})/2$ and $x_i=d_i-\lambda_{\rm bal}/h_i$ on active leaves and zero elsewhere. The deviations sum to zero. On each open interval between changes,
$$
 x_i'=4X_i x_0-2X_i h_i x_i+\mathfrak e_i-(\lambda_{\rm bal}/h_i)',\qquad x_0'=-\sum_i x_i'. \tag{32}
$$
The homogeneous equations transport signed mass on a star, from the centre to leaf $i$ at rate $4X_i$ and back at rate $2X_i h_i$. The forcing has zero sum and total variation in sum norm $O(kH)$ by (29), counting $O(k\operatorname{Var}\lambda_{\rm bal}+k)$ for centring. Insert each new leaf with zero homogeneous mass, charging its initial deviation and the compensating central change together, and include all jumps.
The homogeneous transport is positive and preserves sums, by the
scalar integrating factor equations. On any unit interval its
transition matrix on existing starting states contracts zero-sum
vectors in sum norm by a fixed factor $<1$. Indeed from a unit
starting mass the centre mass $x_0$ satisfies
$x_0'\ge c(1-x_0)-Ckx_0$, hence $x_0\ge c'/k$ on the second half.
Each of the at least $c_{\rm act} k$ original leaves then receives and
retains $\ge c''/k$ at the endpoint. Subtract this common subprobability
from every column to obtain the contraction. It applies also with
new zero leaves added in the interval.
For the inhomogeneous evolution the norms at successive units satisfy $r_{j+1}\le(1-c)r_j+\nu_j$ where $\nu_j$ is the forcing variation on that unit. On partial units use norm at most one. Summing from initial norm $O(k)$ gives $\int\|x\|_1\le CkH$.
For the centre alone its absolute deviation has damping at least
$ck$, input at most $C$ times the leaf sum norm plus the charged
forcing, giving (31) upon integration.

Let $N_{\rm in}=\sum_{\rm inactive} a_i$, a decreasing step function.
On $M\ge N_{\rm in}$, $\lambda_{\rm bal}\le0$, and on $M<N_{\rm in}$, $(\lambda_{\rm bal})_-\le C\sum_{\rm inactive}b_i/k$. Before the first $c_{\rm act}k$ activations use the bound for $M|l|$ with $M\ge ck$.
Thus $\int_{M\ge N_{\rm in}} l_+\le CH$. On $M<N_{\rm in}$, the integral of $l_-$
is at most $CH$ by (31) and the inactive integrals, including the
early part handled with $M\ge ck$. On this latter set the signed
integral of $l$ is bounded above by $CH$ using (14) and
$\log\min(M,\max(N_{\rm in},K^{-C'}))$ with the floor below $\inf M$.
Indeed its variation from the moving threshold at jumps costs at
most the total log decrease of the floored threshold, $O(H)$,
and $M$ jumps have negligible log cost. Equality intervals have
zero derivative. This gives $\int l_+\le CH$, and the signed
log $M$ equation gives $\int |l|\le CH$.
Here off jumps the truncated log derivative equals $\mathbf1_{M<N_{\rm in}}(\log M)'$ almost everywhere, and both endpoints have modulus $O(H)$.

In absolute normalized time, before activation on an arriving line,
$$
 \log b_i(t)=\log N+2a_i(s_j-t_i)+2a_i(t-s_j)+O(H)
             =2a_i(t-t_i)+O(H). \tag{33}
$$
This follows from (14), (16), $p_i=0$, the preactivation integral and the bound on $\int|l|$. Thus activation lies within $CH$ of the date if time permits, and an inactive line has $t\le t_i+CH$.

### Individual rates

Assume for now the tested floor $L\ge H^{98}$. On principal survivors log subtraction using (14), (16) and the separate tests gives
$$
 \frac{r u_i^2}{r(0)}=(1+O(H^{-10}))\frac{b_i q_i^2}{N},\qquad
 \frac{r |u_o|^2}{r(0)}=(1+O(H^{-10}))\frac M N .
$$
Thus $r/r(0)\asymp L/N$ between cuts too, by bounded log speeds and (17). The initial law contributes $O(N)$ times Gaussian measure. For arriving indices $i,j$ the mixed moment $\int u_i^2u_j^2d\nu$ is bounded by $Cb_i b_j/L$ using $\mathbb E q_i^2q_j^2\le3$. Indeed $U_i\le CH^5 b_i/L$ by the score restriction. The largest arriving square on a surviving background row is $O(H^5/L)$ so the reflection remainder in (15) is $O(k e^{-cH^{93}})$. This gives the divided derivative $Cb_i\max b_j/L+O(K^{-D/4})$, and the common term is bounded by $CH^{10}\sum b_i^2/L^2+O(K^{-D/4})$. The coordinate term costs $CH^5 b_i/L$, or $Cb_i/L$ in average.

Split at the hit and use (18) and (21) to get $\int b_i/L\le H^{-25}+CH/H^{98}\le2H^{-25}$ for each arriving line. In a dyadic range $W\le L\le2W$ fix the learned set at **first entry**. Its contribution to $\int\sum b_i^2/L^2$ is at most $CH/W$ by (21). All other axes number $O(HW)$ by (23) and the waiting floor. Their contribution is $O(HW H^{-25}/W)$. Sum over $O(H)$ ranges to get $O(H^{-23})$, even with arbitrarily many returns. Common and own errors therefore cost $O(H^{-13})$ and $O(H^{-20})$ in integral, with pointwise bound $O(H^{-88})$. These bounds strictly improve the pointwise and integral rate tests.
In detail, (15) and $u\cdot\nabla V\ge4V$ give
$$
 0\le V_i/u_i\le C b_i b_{\rm peak}/L+K^{-D/4},\qquad
 |V|+|u\cdot\nabla V|\le C\sum_{\rm all} U_i b_i/L+K^{-D/4}.       \tag{34}
$$
Here $b_{\rm peak}=\max b_i$. On retained rows $\sum_{i\ {\rm arriving}}U_i^2\le CH^{10}\sum_i b_i^2/L^2$. The old and later teacher terms cost $O(K^{-D/4})$ by the projection bounds. This gives the bound on the common term in (13). In particular
$$
              \int\sum_i b_i^2/L^2=O(H^{-23}).            \tag{35}
$$

For the negative deviation estimate fix the set already active at an interval start. The maximum over that set of $b_i/L$ need not integrate to a small quantity by
separate bounds alone. While any of those lines still waits,
use the **last** one to hit (or a survivor), with $b_i\ge c$,
to bound $\int 1/L\le C H^{-25}$ up to that time. Thereafter
use (21) for the entire set.
For this fixed set the individual estimates and (35) therefore control the integral of the maximum error, including the own terms. In (28) discard the nonnegative source to bound the negative part by an exponential convolution with $C(|l|+\max_{\rm set}|f|)$ and deletions, since $2(b_i+gp_i)\ge c$. Take the maximum under this common majorant. For $(p_i-a_i)_+$ the damping on its positive set is at least $2g$ and $-b_i-2V(e_i)\le0$, leaving $Cl_+$, negligible errors and injections. The initial maxima cost $O(1)$. Finally integrate $|a_i-p_i|\le b_i+(d_i)_-+(p_i-a_i)_+$ from each hit. This proves (27). The restriction to $I_v$ matters since each new activation can bring an order-one negative deviation.

We also need forward bounds from a time $v$ with $L(v)\le W$. On every available suffix the same proof gives

$$
 \int_v^u l\le C+ C H W(u-v)/k.                                  \tag{36}
$$

Use the mass identity. On each already active line integrate $d_i=l-(\log b_i)'/2+f_i$ until hit and
$d_i=l/g+\theta b_i-(\log p_i)'/(2g)+f_i^p/g$
after hit. The endpoint log costs on the respective intervals are
bounded by the floors. Inactive-at-start lines cost at most
$C H W(u-v)$ in the mass balance.
With $I_v$ the initially active set and $D_I=1/2+\sum_{i\in I_v}1/h_i$, this gives on every later subinterval $[z,u]$ with the original set
$$
 \int_z^u D_I l\le Ck+CHW(u-z)-\int_z^u M, \tag{37}
$$
dropping $-\theta\int\sum_{i\in I_v,\ \sigma_i\le t} b_i$. If $HW$ is sufficiently small compared with $k$, $1/D_I$ is nondecreasing and $O(1/k)$. Multiply the full interval estimate by $1/D_I(v)$ and integrate the suffix estimates against $d(1/D_I)$. This gives (36), also on later subintervals.
Otherwise use bounded $l$. By (21), moments of lines already learned at $v$ then stay $\le C b_i(v)$ for duration $k/(HW)$.
Other lines number $\le CHW$ and $M$ grows by at most a constant factor.
In particular
$$
 L(u)\le C H W\quad(0\le u-v\le k/(H W)).
 \tag{38}
$$

In fact $L\le CHW$ at all later times. For $HW\ll k$ keep the negative integral in (37) on excursions above $M=C_{\rm high}HW$ with a sufficiently large constant. The same suffix argument gives $\int l\le C$ on each such excursion, bounding $M$ by $CHW$. After the first $k/(HW)$ units apply (21) over the last interval of that length to lines learned by $v$. All suffix integrals of $l$ are bounded above, so the denominator gives $b_i\le CHW/k$. Sum and use the count of other lines. For $HW$ comparable to or larger than $k$ use $S\le Ck$.

For retained old projections at restart, (13) on an old coordinate has angular coefficient bounded in modulus by $C|p_i-a_i|+O(K^{-D/4})$ since the projected background has no such coordinate. Its difference from the complementary coefficient has integral in absolute value $\le C_U H$ by the pole equation, the floor, and $\int |l|\le C_U H$ (use the exponentially damped equation for $p_i-a_i$). The ratio to complementary length thus grows by at most $K^{C_U}$. On an initial old assignment this argument bounds the ratios of all other old coordinates and the complement to the dominant one as well.

For each arriving component of an old assignment, the linear log growth relative to its pole is at most $\tfrac12\log(b_i(t)/b_i(0))+C_UH$ by the log equations above. Its own nonlinear cost is $O(K^{40-A_0})$ under the chord test. Indeed the incoming coefficient is $-d_i$ up to the nonlinear term and the divided background derivative, whose integral is small by (34). Subtract the old coefficient and use (14) and the integral of $|l|$. The initial bound $2v_i|q_i|K^{-A_0}$ times that growth factor is at most $K^{C_U+51-A_0}$ by (16). Even summing over $k$ indices improves the geometry tests.

### Lifting directions and bounding the wait

For every principal or bad row, even after deletion or assignment, set $h_0=|u_o(0)|$ and
$$
 Z(0)=\sqrt{M(0)},\quad
 u_i=\sqrt{b_i} y_i/Z,\quad |u_o|=\sqrt M y_o/Z,\quad
 Z^2=M y_o^2+\sum_{\rm arriving} b_i y_i^2+|Zu_{\rm old}|^2+|Zu_{\rm later}|^2. \tag{39}
$$
Keep $Z$ continuous at cuts, rescaling the $y$ variables by the square root of the incoming to outgoing moment ratio. Choose $Z'/Z=l+\sum U_j B_j^{\rm true}$ with the true negative divided ambient derivatives in (13), including omitted coordinates. Subtract the half log moment rates and use the radial cancellation in (13). This gives
$$
 (\log|y_i|)'=(a_i-p_i)G(u_i)+\epsilon_i,\qquad
 (\log y_o)'=\epsilon_o,\qquad
 (\log(|z|/Z))'=\mathcal C(u)+O(K^{-D/4}).                                \tag{40}
$$
Here $\epsilon_i=-V_i/u_i-f_i+O(K^{-D/4})$, with no own derivative on the complement. Each error has absolute integral $O(H^{-10})$ by (34), (35) and the separate tests, including log rescalings. At zero use the multiplicative solution. The initial values follow from (11) and (16). Together with the denominator bound proved next they give
$$
 |y_i(0)|=(1+O(K^{-A_0/3}))h_0|q_i|,\quad y_o=(1+O(H^{-10}))h_0,\qquad
 Z\ge K^{-C_U}. \tag{41}
$$
For the last inequality use $M$ if $h_0\ge1/2$. Otherwise $|Zu_{\rm old}|$ starts bounded below and changes by polynomial factors since the old angular coefficients and $l$ have absolute integrals $O(H)$. Later terms are negligible relative to $Z$. Enlarge $C_U$ here so that $Z^{-2}\le K^{C_U}$ before choosing $C_{\rm pre}$ and $C'$.

Before $b_i$ reaches $K^{-C_{\rm pre}}$, testing $|y_i|\le2|y_i(0)|$ in (40) costs $O(K^{40+C_U+100-C_{\rm pre}})$ in nonlinear log increase. Choose $C_{\rm pre}$ so this is $o(1)$. The remaining inactive interval has length $O(C_{\rm pre}H+1)$ by the excursion estimate, even on a prefix. Thus preactivation moduli are polynomially bounded independently of $F_0$. Learned changes are polynomial by (27), and losses at all times use the positive pole excess. Hence an arriving coordinate reaching $e^J$ in modulus is active and keeps $Z^2\ge K^{-C_U}e^{2J}$. The coordinate reaching the threshold stays active with $b_i\ge K^{-C_U}$ and loses at most a polynomial factor in modulus by (27). Let $v$ be the first time a modulus reaches or exceeds $e^J$. For a competitor $h$ with $|y_h(v)|<e^{J/2}$ test $|y_h(t)|\le2|y_h(v)|$ for $t\ge v$. Then $U_h(t)\le K^{C_U}e^{-J}$, making its nonlinear log increase negligible over $K^{40}$ units. Equation (40), including rescalings, improves the test for nonzero moduli. Zero moduli stay zero.

At each grid time assign an unassigned tail in the principal or bad class on
an active line $i$ if
$$
 |y_i|\ge e^J,\qquad |y_i|\ge e^J\max(1,\max_{j\ne i}|y_j|).
 \tag{42}
$$
Use only arriving indices in the maximum. Test all assignments on incoming values, then rescale the lift at the cut. Such an assignment stays within chord $e^{-.8J}$.
Indeed the dominant coordinate loses at most a polynomial factor,
and every initially smaller ratio stays below $e^{-.9J}$ by
a first-contact argument. While below this level its teacher
square is at most $K^C e^{-1.8J}$ by the active floor, so its
lifted modulus grows by at most $1+o(1)$ by (40). The complement
satisfies (41). This proves the chord improvement.
These inequalities remain valid for assignments on learned lines.

Extra old components cost at most $K^{C_U}e^{-J}$ in chord. Later ratios are negligible. Take $D$ more than a hundred times the polynomial loss exponents. The comparison uses only $K^{U+C_U}e^{-1.8J}=o(1)$.

**Deadline.** Fix a small $\xi>0$. Define
$$
 \mathcal T_i(v)=\int_{\text{active waiting up to }v}
                       (a_i-p_i)b_i/L . \tag{43}
$$
For each integer $H^5\le j\le k$ and any line still waiting
up to $t\ge v$, we have
$$
 \mathcal T_i(v)>(1+\xi)3/(2j)
 \quad\Longrightarrow\quad
 4\beta a_i(t-v)\le j+O_\xi(H^4).                                 \tag{44}
$$

Use incoming values at a hit. For the proof take principal rows in the bin $\chi_i\in[j,j+1]$ with other scores $\le10H$ and $Z_{\rm raw}=M+\sum_{h\ne i}b_hq_h^2=(1\pm\epsilon)L$ throughout the available prefix, for small fixed $\epsilon$. This bin lies inside the mark ball since its squared norm is $O(kH)$. For small signed $\tau$,
$$
 \log\mathbb E\exp\{\tau\sum_{h\ne i} b_h(q_h^2-1)\}
 \le C\tau^2\sum_{h\ne i} b_h^2\le C'\tau^2 L \tag{45}
$$
by expanding $-\tau b_h-\tfrac12\log(1-2\tau b_h)$. Thus the failure probability at half tolerance is $\le2e^{-c_\epsilon L}$, since the omitted mean is bounded. Use both sides of $O(K^{U+7})$ grid points and interpolate positive sums by $e^{O(\Delta)}$. Conditional on the bin the other score restrictions fail with probability at most $Ck e^{-10H}$.
The times and weights are deterministic. Integrating the score density $e^{-\chi_i}/\sqrt{\pi \chi_i}$ and using the relative mass law gives initial mass at least $e^{-j-O(H)}$, without any survival restriction. On these rows $h_0=1+O(K^{-A_0})$ and the extra old lift is $O(K^{C_U-A_0})$.

The transverse lift sum $Z_{-i}^2=Z^2-b_i y_i^2$ is
$(1\pm 2\epsilon)L$. In fact as long as it exceeds $L/2$, the
integrated nonlinear log changes on each transverse coordinate
are $O(H\int b_h/L)=o(1)$ by testing twice the initial modulus
and using (18), (21), (23). This closes the lower test.
For the designated coordinate put $U_i=u_i^2$. Directly from (40),
$$
 (3/y_i^2)'=-(a_i-p_i){b_i\over Z^2}{6G(u_i)\over U_i}
                          -2\epsilon_i(3/y_i^2).                 \tag{46}
$$
The formula follows by differentiating $3/y_i^2$ and using
$U_i=b_i y_i^2/Z^2$. The linear integrating factor including jumps differs from one
by $O(H^{-10})$. By (5), $6G/U_i\ge1$ and equals $1+O(U_i)$.
Start at activation if already at or above the small fixed square $\rho$. Otherwise up to the first subsequent crossing, $Z^2\le (1+2\epsilon)L/(1-\rho)$, so after removing the linear term the decrement is at least $(1-o(1))(1-\rho)/(1+2\epsilon)$ times the clock increment. Choose this coefficient above $1/(1+\xi)$. During inactivity the adjusted reciprocal can only decrease from its initial value at most $(1+o(1))3/(2j)$. Thus crossing is forced by $v$.

At that crossing let $W=L$. Then $y_i^2\ge c_\rho W$ and
subsequently $Z_{-i}^2\le C H^4 W$ for the next $C_\rho H^4$
units if $W\ge k/H^4$, by the global bound. If $W<k/H^4$
use instead $C H W$ for the next $C_\rho H^2$ units by (38).
Until $y_i^2$ exceeds a sufficiently large constant times the
respective upper bound, (46) has decrement at least a constant
divided by that upper bound by the active floor. Thus it exceeds
this level in $O_\rho(H^4)$ or $O_\rho(H)$ respectively, with
constants chosen to leave another $C J$ units in the same interval.
It then has $U_i\ge1/2$ and grows in modulus at a fixed positive
log speed up to the integrable error, so (42) holds at a grid
time in this extra duration. The small transverse moduli prevent earlier assignment to another line. These labels
were tails from the start.
The transverse estimates also apply when the designated coordinate dominates, since the total denominator only increases with its contribution.

At assignment each row in the bin has gained a factor at least $e^{-C(J+H)}$ in mass relative to its start.
At the preceding eligible grid point the assignment test must have failed, and transverse moduli are $O(\sqrt H)$. For a recent activation use the polynomial preactivation bound instead. Bounded speeds and log jumps therefore give $\log|y_i|\le C(J+H)$ up to assignment, so $\int U_i\le C(J+H)$ by (40) and $G(u_i)\ge U_i/6$. By (15), $u\cdot\nabla V-2V\ge2V\ge0$. Hence $\mathcal C(u)\ge-C\sum_i U_i^2$ by (5) and (13). The transverse fourth powers integrate to $O(H^2 H^{-23})$ by (35). Use continuity and (41) for the lower bound on $Z/Z(0)$ and integrate (40), including the negligible old and later fourth powers. After assignment the mass gains
$4\beta a_i$ per unit in logarithm up to integrated $O(1)$
on active waiting intervals. Subtract the $b_i$ log equation
from the rate of this individual assigned row. The difference
of log mass rates is
$2(d_i-Z_i)-4V(e_i)-2f_i+O(K^{-D/4})=4\beta(a_i-p_i)-4V(e_i)-2f_i+O(K^{-D/4})$ by chord accuracy.
Use the active waiting floor, $\int p_i\le C$ before hit,
(34) and (18).
The endpoint log change of $b_i$ is bounded, the jumps cost $o(1)$ and $\int V(e_i)\le C\int b_i/L+o(1)$. Thus the bin supplies at least $\exp(-j+4\beta a_i(t-v)-O_\xi(H^4+J+H))$ when the travel time is available. Comparing with $S_f\le Ck$ gives (44). If the time is unavailable
the delay alone suffices.

Taking $j=\lceil H^{30}\rceil$ gives (18) strictly. The inactive
part costs $O(H^{-98})$, the active part up to clock $3/j$
costs $O(1/j)$, and the rest costs $O(j/H^{98})$ by (44).
Taking $j=\lceil\sqrt k\rceil$ forces every active waiting line
to hit within $C\sqrt k$ after activation by $L\le Ck$.

A further consequence used for exceptional projections is the
following. At any time with $L\le W$, all lines **then active**
hit within $o(W)$ if $W\ge H^{98}$, in the sense that their
remaining waiting durations on the available interval have
this bound. For $W\ge k^{.6}$ use the global $\sqrt k$ bound.
Otherwise use (38) with $j=\lceil\sqrt{H W}\rceil$ and the
lower clock speed $c/(HW)$, then (44). The total duration
$O(\sqrt{HW}+H^4)$ fits inside $k/(HW)$ since $H^{3/2}W^{3/2}=o(k)$.

### Mass at first assignment or truncation

For a tail, charge its mass at assignment or at the end of the available prefix if still unassigned. Include proposed deletions at their incoming mass. For the following estimates the level $w$ depends on the entire deterministic prefix, including all proposed tests at its end.
Put
$\mathcal I=\{i:\chi_i\ge s\}$, $N_q=\sum_{\mathcal I}\lfloor \chi_i\rfloor$.
Choose small fixed $\epsilon>0$ and large $R_0$. Declare a bad
level $v$ at an integer $v\ge\lceil s/2\rceil$ if somewhere
$L\ge R_0 v$ and
$$
     |M+\sum b_i q_i^2-L|>\epsilon L . \tag{47}
$$
Let $w$ be the maximum of $\lceil s/2\rceil,N_q$ and one plus
the largest bad level (ignore a missing level).

By direct integration of $e^{-\chi_i}/\sqrt{\pi \chi_i}$ the exponential moment at $1-\zeta/4$ of the sum of counted integer scores is at most $(1+C_\zeta e^{-\zeta s/4})^k$. Here $\zeta>0$ is small and fixed. For a bad level $v$ use (45) at half tolerance and half threshold and interpolate by bounded log rates. The two-sided grid bound is $K^{O_U(1)}e^{-c_\epsilon R_0 v}$. Choose $R_0$ so $c_\epsilon R_0>3$. Using the union of $N_q\ge w$ and a bad level at $w-1$, these give starting mass at most $Ck e^{-(1-\zeta)w}$ above the artificial floor. At that floor a principal tail must have a high score, a failed full test or a failed teacher-only test. Full test failure has probability at most $2e^{-cH^{98}}$ per grid time by (45). The teacher test has failure probability $K^{O_U(1)}e^{-c H^{40}}$ after scaling weights by their maximum, also for the extra freeze family. For any proposed deletion the relative loss in a moment is bounded by $C\mathbb E[q_i^2{\bf1}_{\rm fail}]\le C\sqrt{3\Pr(\rm fail)}$, with an easier complement bound. Multiplying by the moment weights and summing over the grid improves the deletion budgets, including the log losses.
The same initial mass bound holds at the artificial floor for principal tails and for bad rows with a high score or a bad level. In estimating the cuts at freeze we include all the deterministic teacher tests specified below, only $O(H)$ in number.

It suffices to bound the log mass gain by $(1-\kappa_A)w$
for some fixed $\kappa_A>0$ before choosing $\zeta<\kappa_A/2$.

Put $W_q=R_0 H^2 w$. The factor $H^2$ allows an $O(H)$
integral of pole excess in the projection estimate below.
Call the interval before the first $L\le W_q$ regular and the
rest the final interval, allowing either to be empty.
Use both sides at jumps. On the regular part the raw weighted
sum is within $\epsilon L$, and every score is $\le 2w$ since $s\le2w$. For $i\in\mathcal I$ we have the sharper $\chi_i\le w+1$ by the definition of $N_q$.
Define the cutoff as the first $\max_i|y_i|\ge e^J$.
Before it, including its incoming endpoint, $Z\le K^C e^J$.
A row still retained cannot reach cutoff, since $U_i\le Cs b_i/L$ and (40) give log modulus increase $O(sH^{-25}+H^{-10})$. After cutoff the comparison following (41) bounds the direction square $U_i$ of each arriving coordinate with $|y_i|<e^{J/2}$ at cutoff by $K^{C_U}e^{-J}$. This includes every then inactive arriving coordinate by the preactivation bound. The old lift has $|Zu_{\rm old}|\le K^{C_U}$, so its contribution to the direction is also negligible.

**Before cutoff.** At every endpoint $v$ up to cutoff or earlier charge, we claim
$$
 \left(\log\frac{|z(v)|^2}{|z(0)|^2}\right)_+=o(w). \tag{48}
$$
Indeed $2\log(Z(v)/Z(0))\le C(J+H)=o(w)$, including a possible crossing jump. In (40) the positive part of $\mathcal C(u)$
is bounded by
$$
 C\max_i(p_i-a_i)_++C\sum_{\rm all} U_i b_i/L+O(K^{-D/4}) \tag{49}
$$
since $2J_4(v)-vJ_4'(v)\le0$. The first term integrates to
$O(H)$. On the regular part $Z^2/h_0^2\ge(1-2\epsilon)L$.
For this lower bound divide the lift by $h_0$, dropping a null set at zero and keeping the extra squares nonnegative.
Indeed on a lower excursion with $|y_i|\le |y_i(0)|$ the
relative loss in modulus is $O(H^{-10}+H(w+1)/L_{\min})$
where $L_{\min}$ is the running regular minimum. Use (40),
(27) for the pole excess, and $U_i\le C(w+1)/L_{\min}$ under
the test $Z^2/h_0^2\ge L/2$. This improves that test for sufficiently
large $R_0$ and gives the stated precision by the raw sum.
For $i\notin\mathcal I$, (40) and $\int b_i/L\le2H^{-25}$
then give $|y_i|\le2h_0|q_i|$ by the cubic estimate. Their part
of the second term integrates to $o(1)$ by (35).

For each counted waiting coordinate use $U_i\le CK^{C_U-2C'}$ until the undivided modulus first reaches $K^{-C'}$. Choose $2C'>40+C_U+2$. From first passage, or from the start if larger, integrate (40) with $(a_i-p_i)G\ge .9 U_i/6$ up to hit, cutoff or truncation. The endpoint log is at most $J+o(1)$, so $\int U_i\le C(J+C'H+1)$ on this interval. This uses no lower bound on $h_0$. Learned terms use $\int b_i/L\le2H^{-25}$. Since $|\mathcal I|\le w/(s-1)$ these costs are $o(w)$. On the final interval after $L\le W_q$, the learned maximum costs $CH/H^{98}$ and the other $O(HW_q)$ terms cost $O(HW_q H^{-25})=o(w)$. Hence the pre-cutoff log gain is $o(w)$. At the bad artificial floor with no counted score or bad level the whole interval is regular, all moduli stay small, $Z$ is polynomial independently of $D$, and the gain factor is at most $K^{C_U}$. Initial mass $K^{-A_0}$ pays this.

**After cutoff.** For the fixed set active at cutoff, (27)
and (13) bound the log gain on any subsequent interval by
$$
 CH+4\int\sum_{i\ {\rm active\ at\ cutoff}}
                        (a_i-p_i)_+ J_4(u_i).                    \tag{50}
$$
Here we integrated $-4\mathcal H$, discarding $-4V$ and favourable quadratic terms. The fixed set remains active at every later left endpoint.
All other squares are negligible.
On the final interval $w\gtrsim H^{96}$ by the tested floor. Start at the later of cutoff and the first small crossing $L\le W_q$, so $L\le W'=CHW_q$ by the bound after (38).
For $W'\ge k^{.6}$ use $O(\sqrt k)=o(w)$ since
$w\gtrsim k^{.6}/H^3$. Otherwise use
$O(\sqrt{H W'}+H^4)=o(w)$. In both orders, after $o(w)$
additional time all relevant lines have hit if time is available.
Pay bounded rates until then and subsequently use
$(a_i-p_i)_+\le b_i+(d_i)_-$, (21) for the learned maximum
and (27) in (50). Thus the final interval costs $o(w)$.

It remains to charge the regular part after cutoff. Only
$\mathcal I$ need be counted by the small-score bound at cutoff.
Learned intervals cost $O(H)$ per counted index by (27).
For an index still waiting at cutoff discard the contribution if $|y_i|<e^{J/2}$ there. Its direction square $U_i$ is at most $e^{-.8J}$ thereafter, negligible even summed over $k$ indices and $K^{40}$ time. For each remaining waiting index let $z_{\rm th}$ be the first time from the block start when $U_i\ge\rho_A$ or $|y_i|\ge e^{J/2}$, with $\rho_A$ a sufficiently small fixed constant. This time is at or before cutoff, hence on the regular part when the regular part after cutoff is nonempty.

Such a first threshold on the regular part while waiting,
at time $z_{\rm th}$, satisfies
$$
                 \mathcal T_i(z_{\rm th})\ge(1-\xi)3/(2\chi_i).                       \tag{51}
$$
Integrate (46) for $3h_0^2/y_i^2$ to this threshold. Up to it $6G/U_i\le1+C\rho_A$ and $Z^2/h_0^2\ge(1-2\epsilon)L$. The total adjusted decrement is at most
$$
 \frac{(1+o(1))(1+C\rho_A)}{1-2\epsilon}
 \left(\mathcal T_i(z_{\rm th})+\frac{C}{R_0H^2w}\right) . \tag{52}
$$
Use the preactivation integral for the second summand. The initial divided reciprocal is $(1+o(1))3/(2\chi_i)$ and the terminal value at most $C/(\rho_A R_0 H^2w)+3e^{-J}$ by the threshold, the divided lower bound and bounded $b_i$. Jumps are included in the factor. These errors fit
(51) for small $\rho_A,\epsilon$ and then large $R_0$ since
$\chi_i\le w+1$. In particular the line is already active.
Using $j=\lceil(1+4\xi)\chi_i\rceil$ in (44) (take $\xi$ small)
shows the waiting duration from threshold costs at most
$(1+4\xi)\chi_i+O_\xi(H^4)$ at rate $4\beta a_i$.
Indeed on the regular part $R_0H^2w<L\le Ck$, hence $\chi_i\ge s$, $w=o(k)$ and $(1-\xi)(1+4\xi)>1+\xi$ for $0<\xi<1/2$.

We justify a strict saving on this rate even when several
large coordinates compete. Fix small $\gamma_A>0$. While
$U_i\le1-\gamma_A$, (5) saves the factor $(1-\gamma_A)^2$.
From first $U_i\ge1-\gamma_A$ at or after cutoff until hit,
assignment or truncation, the integral of $U_i$ is $O(J+H)$.
Here it suffices to consider the still waiting line $i$,
active at cutoff, and other lines active at cutoff.
At first such cap all other moduli of lines active at cutoff and still waiting, divided
by $|y_i|$ are $\le C\sqrt{\gamma_A}$ by the active waiting
floors. While both wait these ratios remain $\le 2C\sqrt{\gamma_A}$.
Indeed $U_j/U_i\le C'(y_j/y_i)^2$, so under this test (40) gives
$$
 (\log|y_j/y_i|)'\le(4R b_0 C'C^2\gamma_A-.9/6)U_i+|\epsilon_i|+|\epsilon_j|. \tag{53}
$$
Choose $\gamma_A$ to make the coefficient strictly negative. The integrated errors and jumps are $o(1)$, closing the test even through exits and returns to the cap.
This also gives exponential decrease in $\int U_i$.
If a competitor hits, its further modulus increase is at
most polynomial by (27). Competitors already learned at
first cap have at most polynomial initial ratio by the active
moment lower bounds, then the same upper estimate. Inactive
at cutoff have negligible direction square and polynomial
modulus at cutoff, remaining within twice that bound up to
the small integrated errors by the cutoff argument.
At the first cap the comparison following (41) gives $Z^2\ge K^{-C}e^{2J}$ from the coordinate that reached cutoff. Since $U_i\ge1-\gamma_A$ and $b_i\le C$, (39) gives $|y_i|\ge K^{-C}e^J$. Consequently
all ratios, including $1/|y_i|$, are at most
$K^C e^{-c\int U_i}$ from first cap, using (40) also for
$i$ itself. As soon as the integral exceeds a sufficiently
large multiple of $J+H$, (42) holds at the next grid point
if still waiting, with slack for the intervening bounded speeds.
This proves the assertion, including a possible final partial
grid step. It implies the claimed cost bound also for $U_i^2$.

Thus the regular contribution in (50) is at most
$$
 (1-\gamma_A)^2(1+4\xi)\sum_{\mathcal I}\chi_i+
                     O_\xi((H^4+J)|\mathcal I|+H). \tag{54}
$$
Choose $\gamma_A$ first and $\xi$ so the coefficient is strictly
below one. The score sum is at most $w+|\mathcal I|$ and
$H^4=o(s)$. Combining all intervals leaves a fixed saving
$\kappa_A>0$. The charge integral is at most
$Ck\sum_{w\ge s/2} e^{-\kappa_A w/2}$ plus the negligible
exceptional term, apart from the bad floor.
The exceptional term includes the permanently excluded mass. Bad rows at the artificial floor without a counted score or bad level cost at most $K^{C_U-A_0}$. Thus the total charge is $o(e^{-10J})$ for $A_0$ sufficiently large. All bounds apply also to a proposed last deletion, using its incoming trajectory.

### The floor and the time to freeze membership

Return to absolute time.
For a nonfinal block (23) gives $L\gtrsim H^{109}$ throughout, since later lines are inactive. Freeze at the last arriving hit. For the last block reuse the symbol $W_0$ for the floor, putting $W_0=H^{98}$. The following consequence of (26) is useful. If $L(t)\le C_0 W_0$ for any fixed $C_0$, then
$$
 M(v)\le C M(t),\qquad L(v)\le C(1+t-v)L(t)
 \quad\big(0\le t-v\le 6k/H^{100}\big) .                         \tag{55}
$$
Only available times are used. Indeed in the backward contact argument the positive time term is $O_{C_0}((k/H^{100})H^{99})=o(k)$ by $k\ge H^{201}$. Choose $K_{\rm rev}$ as after (26). This excludes contact including reverse jumps. For an arriving line learned at $t$, divide (22) by the terminal multiplier, starting at $v$ or the hit, whichever is later. The bound just proved on $M$ gives
$$
 b_i(v)\le C(1+t-v)b_i(t),\qquad
 b_i(t)\ge c/(1+t-\sigma_i)\quad\text{if the hit }\sigma_i
 \text{ lies in this interval}.                               \tag{56}
$$
Use bounded $b_i$ and its hit floor if $v$ precedes the hit. Active waiting lines at $t$ have a floor, and inactive ones satisfy $b_i(v)\le C b_i(t)$ by the preactivation estimate. Summation gives (55).

Suppose $L(t)\le C_0W_0$ while some arriving line still waits, including the incoming last hit. No such line can have waited actively for $h=H^{101}$ units. Otherwise on $[t-h,t-h/2]$ its clock gains at least $c h/((1+h)L(t))\ge c_{C_0} H^{-98}$ by (55). Use (44) at $t-h/2$ with $j'=\lceil H^{99}\rceil$ to contradict the remaining $h/2$. Consequently (33), also for a still inactive line, implies
$$
                        t\le t_*+h+C_U H.                       \tag{57}
$$
Discard summands of (2) with lag greater than $2k/H^{100}$. Their sum is at most $H^{100}/2$, and $h\le k/H^{100}$. For each remaining line already learned, its age since hit is at most $t_*-t_i+h+2C_U H$ by (33), so (56) applies and its summand is $\le C b_i(t)$. The same bound holds on active waiting lines. Inactive lines contribute at most $C_U H L(t)/h$ by (23). Thus (2) would give $H^{100}/2\le C L(t)$, a contradiction. This proves $L/W_0\to\infty$ up to and including the last hit, also on the outgoing side by negligible cuts.

In the final block let $t_h$ be the last hit, counting all qualifying assignments at a grid time together. Starting at $t_h$, stop on the first side on which $B/\max b_i\ge H^{80}$, testing incoming limits as well as provisional ordinary outgoing values. If stopping at a grid time, include the freeze tests using the incoming moments in the same union of deletions, after testing assignments on incoming values. If stopping between grids, impose the freeze tests at that time. All tests are deterministic continuum tests. Both the incoming and final outgoing ratios at this stop are at least $(1-o(1))H^{80}$ by the relative jump bounds. Allow at most $k/H^{100}$ additional time.
If not stopped immediately, $B(t_h)\le CH^{80}$, so $M(t_h)/W_0\to\infty$. A first floor failure during this wait would give $M(t_h)\le C W_0$ by (55), impossible. Before stopping, $M\ge H^{98}-CH^{80}\ge1$. Write $D_t=k/H^{100}$, $m(t)=M(t)^\theta$ locally and use $u_i=t_*-t_i$ just in this paragraph. If no stop occurs, at $t=t_h+D_t$ put $I=\int_{t_h}^t M^\theta\ge D_t$. By (21) from $t_h$, $\max b_i(t)\le Cm(t)/I$. From each hit, (21) gives
$$
 b_i(t)\ge c m(t)/(I+C k^\theta(u_i+\sqrt k)).
$$
Indeed $t_h\le t_*+CH+C\sqrt k$, the hit floor controls the initial denominator, and $M\le Ck$. Divide the two estimates. Since $\theta<.13$ and $k\ge H^{201}$, $H^{100}k^{\theta-1}\le1$ and $H^{100}k^{\theta-1/2}\le H^{101}$. Thus the ratio for each line is at least $c/(h+u_i)$, now even for the old dates **within this block** omitted from the earlier short-interval argument. (2) forces a sum at least $cH^{100}>H^{80}$.

Freeze means that after the last assignments and deletions we keep membership fixed. In either kind of block, if freeze falls on the grid, use incoming moments for all tests and make a single union of deletions. At freeze $t_f$ apply the teacher test in (17) and also apply it with weights $b_i^0/(1+z b_i^0)$ for $z=0,1,2,4,\ldots,2^{\lceil C_U'H\rceil}$, where $b_i^0$ are the incoming moments. For each vector require the raw sum to be at least $.8$ times its weight sum if the sum is at least $H^{40}$ times the maximum. These are simultaneous deletions. The polynomial lower bound for $M$ and the horizon determine $C_U'$ as explained below.

At the start the moment and coordinate estimates,
score cost and Gaussian grid estimates initialize the construction.
Only initial old assignments start active. On each tested prefix, (19) to (35) and the floor argument
improve the mass floor and rate tests, (40) to (46) improve chords
and clocks, and the charge estimate improves the tail test.
All arguments used only available times, also when a clock
deadline is beyond the endpoint. At a grid time include all
proposed assignments at their incoming charge, and include
background labels failing proposed cuts at their incoming mass.
They obey the same trajectory estimates even while retained.
Apply assignments before cuts, testing (42) on the incoming
values. The new pole errors are bounded by the improved chords,
and the jumps in the moments and the lift are covered by the
improved budgets. The field and coordinate bounds follow on
the outgoing side from (34) to (35) with the new moments.
No newly cut diffuse row requires immediate assignment since
the background coordinate comparison and (40) keep its lift
small (use (17), (18) and the cubic bound throughout retention).
Between grids the estimates extend by continuity, or by the
uniform bounds on the closure of the retained label set for
suprema. Finiteness of the grid closes all tests up to freeze.
At any prefix the argument uses only deterministic times of the continuum. In particular at a grid the provisional outgoing test uses the ordinary deletions alone, so the extra tests cannot change the decision that called for them. The estimates on both sides preserve the floor. By (33) and (44) the last hit occurs by $T+w_j+CH+C\sqrt k$. Thus the stated wait and the extension below fit inside $K^{40}$ from $s_j$.

### From the last hit to a small reduced residual

The following estimate holds on any additional wait after the last hit and on the subsequent extension with membership fixed.
$$
 \int \left(|l|+\max_{\rm learned} b_i+
  \max_{\rm learned}|d_i|+\max_{\rm learned}|p_i-a_i|
                 + |M-\tau|/k\right)\le C_U H .                 \tag{58}
$$
On the wait this follows from (27), (21) for all learned lines, and (28). Indeed the maximum own error integrates to $O(H^6/H^{98})$ by (21), and the common error to $O(H^{-13})$ by (35). Use a common exponential majorant in (28) with forcing $C(|l|+\max b_i+\max|f|)$ and include the small jumps. Finally $M-\tau=-l/2-\sum_{\rm learned}d_i$.

Extend for $K^{24}$ units in a nonfinal block and $k^{20}$ in the last. Continue the old geometric tests and test assigned chords and unassigned tail mass at $e^{-J/3}$. On the extension alone test the common maximum of all rate errors at $H^{-5}$ both pointwise and in integral, without the $L$ floor or (18). The proofs of (19) to (32) through the bound for $\int|l|$ still apply on the combined interval. They use small separate error integrals, giving $O(kH^{-10})$ in the energy estimate, and no $L$ floor. In particular (23) still gives $L\gtrsim H^{109}$ in a nonfinal block. The common error test and the same damping argument give (58) on the extension.

Log subtraction as in the individual rate calculation still gives the coordinate comparisons with relative error $O(H^{-5})$. Set $\mathfrak r=(M/M(t_f))^\theta$, $z=\int_{t_f}^t\mathfrak r$. By (21) each arriving moment is comparable to
$$
 \mathfrak r(t)\,\frac{b_i^0}{1+zb_i^0}.
$$
The relative jump in each moment at freeze is negligible. The polynomial floor and upper bound on $M$ give $z\le K^{C_U}$, covered by the chosen grid. For the large ratio $B(t_f)/\max b_i^0\gtrsim H^{80}$, bound each numerator in the row square using the maximum initial moment and the sum below using the common denominator $1+z\max b_i^0$ and the teacher test. This gives $U_i\le CH^5/H^{80}$. Otherwise the block is nonfinal. Whenever $B\le H^{90}$ use $M\gtrsim H^{109}$ for the denominator. Whenever $B>H^{90}$ the current ratio is $\gtrsim H^{90}$ by bounded moments, so the matching dyadic weights also have ratio $\gtrsim H^{90}$ by comparability, including $z\in[0,1]$ since $b_i^0\le C$. Their lower test gives a raw teacher sum $\gtrsim B$ at the current weights. This works at every return to either range.

Thus each represented teacher square is $O(H^{-70})$. By (13), (15) and $\sum U_i^2\le\max U_i$ on these axes, all errors are bounded by
$$
 CH^{-65}(\max b_i+\max_{\rm learned}|a_i-p_i|)+O(K^{-D/5}).
$$
This strictly improves both tests by (58). The covariance bound and (6) give the following bound on the reduced field through order two, both on the wait and during the extension,
$$
 C(|l|+\max_{\rm learned}|p_i-a_i|+\max b_i+k e^{-J/3}+K^{-D/5}). \tag{59}
$$
Use the maximum pole discrepancy on orthogonal axes and the diagonal background covariance, including $M/(d-k)$ off span. Thus the integral is $O(H)$. By reflection each pole is stationary in angle, so chords grow by at most polynomial factors by (59). The value bound gives the same growth estimate for the unassigned tail mass. Thus the bounds at freeze of $e^{-J/2}$ for assigned chords and $e^{-10J}$ for unassigned tail mass improve the extension tests for large $D$. Restoring later centred teachers costs $O(|u_{\rm later}|^2)$ in value and $O(|u_{\rm later}|)$ in gradient on good rows. Permanently excluded rows satisfy the separate crude mass bound. The old geometry comparison continues using (58), proving the extension tests. Through the hits the full field is bounded through order two by the same covariance argument with all teacher coefficients bounded. This also applies on nonfinal extensions after restoring the centred later teachers.

In the last half of the extension of duration $D_e$ select a point where the (58) integrand is at most $CH/D_e$. Summing pole and mean errors and bounding the centred background norm by $\sqrt b$ times the covariance Frobenius norm ($J(v)\le bv^2$) gives reduced norm $O(kH/D_e)+O(K^{-D/6})$ including complement and chords. Thus $D_e=K^{24}$ gives $\le K^{-10}$, and $D_e=k^{20}$ gives $o(1)$ in the last block. Call the selected time $t^{\rm end}_j$. Only the interval up to this point is used in passing to the next start.

### A gradient estimate between blocks

Take a nonempty set $I$ of completed lines and a nonempty remaining set $W$ of weight $\tau\ge1$. Work with the full law, with all coordinate reflections. Denote the reduced residual norm by $e=\sqrt{2E^r}$ and the squared row gradient norms of reduced and actual energies by $D_r$ and $D_{\rm true}=-E'$. For a field $h$ the squared gradient norm is $\int(4h^2+|\nabla_s h|^2)dM_f$. Suppose $e\le2k^{-10}$ and $B_W\le1$.

Condition the reduced residual on the Gaussian coordinates in $I$, keeping the mean. Write $w\le e,c_0,g_p$ for the projected norm, mean and corresponding row gradient norm. With $z$ the projection of $u$ on $I$, put
$$
 Q=\int\sum_{i\in I}z_i^2(1-z_i^2)dM_f,\qquad
 U_c=\int\left(1-\sum_{i\in I}J(z_i)/b\right)dM_f.
$$
The diagonal second and fourth tensor errors have Euclidean norms at most $Cw$, so $Q\le C\sqrt k\,w$. Positive series and $\sum 2j\eta_j<\infty$ give $0\le bz_i^2-J(z_i)\le C z_i^2(1-z_i^2)$ by factoring the difference of powers. Thus $U_c=S_f-\sum_I B_i+O(Q)=\tau+O(\sqrt k\,w)$. Off $A=\{|z|^2\le1/2\}$, if $\max z_i^2\le1/2$ the defect sum is at least $1/4$. Otherwise the largest coordinate alone controls $1-\sum J(z_i)/b$ by the bounded derivative. Hence $M_f(A)\ge U_c-CQ\ge1/2$ and $\int_A |z|^2dM_f\le2Q$. Pair the centred residual with the projected feature of norm $\sqrt{J(|z|^2)}\le C|z|^2$. The full projected field has squared integral at most $g_p^2/4$, so averaging on $A$ gives $|c_0|\le Cg_p+Cw Q$.
We use the mean-retaining inequality of `PROOF_FINITE_WEIGHTS.md` (76) for a finite reflection invariant measure with weights in $[1,R]$, constant $\tau$, projected kernel $1+J(z\cdot v)$ and sufficiently small $w$. It gives
$$
 .2w^2\le C\sqrt{Q+w^2}\,g_p+|c_0|(|c_0|+|\tau-U_c|+C Q).
$$
Use $|c_0|\le w$ inside the parentheses and the averaged estimate outside. Absorbing $Ckw^3$ gives
$$
 w^2\le C\sqrt k\,g_p. \tag{60}
$$

Delete complement dot products first. By rotation their absolute expectation is at most $(d-k)^{-1/2}$ and after deletion the unused vector averages to zero. Value and gradient errors are bounded by $Ck(d-k)^{-1/4}$ through spherical order one. Deleting the waiting projections then costs $C\int|v_W|dM_f\le C\sqrt{k B_W}$ in value and in the removed gradient component. The change in arcsine in the other components costs $C\int |v_W|^{1/2}dM_f\le C k^{3/4}B_W^{1/4}$. Tangential projection does not increase these norms. For the row gradient norm multiply by $C\sqrt k$. The squared residual difference is nonnegative by conditional expectation and at most $Ck^2/\sqrt{d-k}+C(\int|v_W|dM_f)^2$ by the double integral.
Adding back the centred waiting teachers costs at most $C\sqrt{B_W}$ in gradient norm since their value and angular gradient are bounded by $C|u_W|^2$ and $C|u_W|$. Thus $\sqrt{D_r}\le\sqrt{D_{\rm true}}+C\sqrt{B_W}$ and (60) yields
$$
 e^2\le C\sqrt k\sqrt{D_{\rm true}}
             +C k^3(B_W^{1/4}+(d-k)^{-1/4}) .                 \tag{61}
$$

### Induction on the starts

All mark integrals below exclude failure of the complementary length cut. We resume the notation $j$ for the block index. Set $W_j=\bigcup_{i\ge j}J_i$, $G_j=|q_{W_j}|$, $\lambda=T_j-t$, $c_0=10^{-3}$ and $c_j=2c_0-c_0j/k$. At each start we prove
$$
 \int_{G_j\ge z}r(t)\,d\Pr\le e^{-c_j z^2}\qquad(z\ge k^2). \tag{62}
$$
This will hold for every $t$ in the second half of the approach up to $s_j$ as defined below, or from time one to $s_1$ for the first block. At $s_j$ we also establish all the local inputs. We can then run the block through $t^{\rm end}_j$ and proceed to the next start.

For $j>1$ let $L_i=T_j-T_i$ for $i<j$, and $L_*=L_{j-1}$. Call $T_j-L_*/2$ the midpoint. The second half runs from this point to $s_j$. On $[s_{j-1},T_j-L_*/2]$ the preceding (62) and (10) give
$$
 B_{W_j}(t)\le C k e^{-\lambda}+O(e^{-c\sqrt d}).                         \tag{63}
$$
Indeed cut $G_{j-1}$ at $e^{\lambda/2}$. Above the cut even log gain $Ck(t-s_{j-1})=O(k\lambda)$ is harmless. Below it use (10) with the largest remaining weight, whose date is $T_j$. This includes the preceding exit $t^{\rm end}_{j-1}$ and supplies the same estimate throughout that block without assuming any future accuracy. In particular on the two retained balls at $s_{j-1}$, the later ratios are exponentially small throughout its calculation by (10). We use separate ball cuts on the arriving and strictly later vectors, so their joint norm is at most twice $K_{j-1}^{50}$.
Here $t^{\rm end}_{j-1}-T_{j-1}\le K_{j-1}^{40}=o(L_*)$ by the break condition. In particular to start block $j<r$ we can use (10) directly on its two mark balls. Throughout the next $K_j^{40}$ units the distance to $T_{j+1}$ is at least $K_j^{B_*}/2$, so the later ratios meet the local hypothesis independently of the exit estimate.

For $j>1$, (7) gives $e(t)^2\le e(t^{\rm end}_{j-1})^2+CB_{W_j}(t)$ for the reduced norm with $W=W_j$. By (63) this keeps $e\le 2k^{-10}$ from the previous exit to the midpoint. On the second half test $B_{W_j}\le k^{-30}$, which gives the same norm bound.
The second and fourth moment defects give cap mass error $O(k^{-10})$ per learned line and integrated squared chord or residual learned projection $O(k^{-9})$. Indeed $|{\bf1}_{u_i^2>1/2}-u_i^2|\le2u_i^2(1-u_i^2)$. Cauchy-Schwarz and (6) give a vanishing assigned $C^2$ error. For unassigned covariance include also the waiting trace $B_{W_j}$ and $Ck/(d-k)$. This proves the restricted Hessian bound $1/8$ on the completed axes plus complement. The centred waiting sum vanishes on the restriction and has bounded full $C^2$ norm. For the first approach the restriction is constant.
These bounds apply on all preceding gaps with the corresponding sets of completed lines. For the first approach the comparison below uses no preceding exits or trace test.

Fix $z\ge k^2$. For the comparison through a time $t$ in the second half (or $1\le t\le s_1$ for $j=1$), restrict earlier block marks by
$$
                 |q_{\text{block }i}|\le 4z\exp(L_i/k^5),\qquad i<j .    \tag{64}
$$
The excluded mass at $t$ is at most $\sum_{i<j}\exp(-16c_0 z^2 e^{2L_i/k^5}+Ck(t-s_i))\le e^{-4c_0z^2}$ by the earlier (62), since $L_i\ge k^{B_*}$ and $t-s_i\le 2L_i$. This estimate is for the original rows. The restriction itself is independent of $q_{W_j}$.

### Comparison with future marks set to zero

Set $q_{W_j}=0$ at initialization, normalize the direction and keep the original squared length. Evolve this reference row $(\bar r,\bar u)$ in the same prescribed continuum field. Its waiting coordinates stay zero by reflection. On $G_j\le 2z$ use the comparison when $ze^{-\lambda}$ is sufficiently small and $z\le e^{x/8}$. Larger shells $z>e^{x/8}$ satisfy (62) directly by the Gaussian exponential moment and the global log cost $O(kx+x)$.

By (10) the forcing from the future ratios at time $u\ge1$ is at most $Ckz e^{-(T_j-u)}$ in the earlier projected velocity, log ratios and log mass. Indeed the velocity of the normalized projection is the tangential projection divided by the projection length, which is bounded below. For each log ratio use the Lipschitz bound below. On the first unit the ratio bound is $Cz e^{-x/2}$ by (10) with the actual largest future weight. The normalized earlier directions and earlier ratios initially agree. The angular Hessian integrates to $O(1)$ and $\int_0^1(k+S_f)=O(k+x)$. Integrating first the distance inequality and then the log differences, with coefficients $C(k+S_f)$, gives time-one errors $O(z(1+k+x)^3e^{-x/2})$.

Enclose $[s_i,t^{\rm end}_i]$, $i<j$, in strips extended to the left by
$$
                 C\big(\log(2z)+\log k+ L_i/k^5\big).
$$
Outside the strips the intervening axes (earlier than $j$ but not yet completed) have ratios to complement of joint norm $\le\sigma=k^{-12}$ on both trajectories by (10),(64), increasing $C$ if needed. Measure spherical distance on the normalized completed-plus-complement projection, adding $\sqrt\sigma$ times the maximum log-ratio difference on intervening axes. Inside the union of strips use full earlier projected distance and keep the weighted log differences on still needed axes. A switch costs at most a polynomial in $k$ by reconstruction where the small ratios hold. When a block is completed its log differences can be dropped. Null coordinate faces can be omitted almost surely.

More explicitly, reconstruction appends the intervening ratios times the projected complementary length and normalizes. The difference of the ratios is at most $2\sigma$ times their maximum log difference in Euclidean norm. The derivative of the restricted velocity differs from its zero-ratio derivative by $O(k\sigma)$ by (6). Each log-ratio rate is $Ck$-Lipschitz by integrating the normal derivative from its reflecting face, including along the fixed complement direction. Thus outside strips the upper differential coefficient is $\le1/8+Ck\sqrt\sigma\le1/4$, inside it is $Ck$, and the additive forcing is bounded as above. The log mass difference is obtained by integration with coefficient $Ck$ times reconstructed distance plus forcing, without feedback. Inside strips the earlier projection is normalized after removing only $W_j$, which has small ratios in the comparison.
Here the complement is included along its fixed direction. For the Lipschitz bound on a divided velocity integrate its normal derivative from zero on the reflecting face, using the Lipschitz Hessian (6), and divide directly away from the face. In particular with $d_I$ the projected distance and $l_J$ the maximum log difference, outside strips their upper derivatives, apart from the stated forcing, satisfy
$$
 d_I'\le(1/8+Ck\sigma)d_I+Ck\sigma l_J,\qquad
 l_J'\le Ck(d_I+\sigma l_J).
$$
Overlapping strips use one pair of switches at the ends of the connected component.

For any $u\ge1$ preceding the last exit $t^{\rm end}_{j-1}$, every strip intersecting $[u,t]$ has $L_i\le 2(T_j-u)$ since $t^{\rm end}_i-T_i\le K_i^U\le L_i^{U/B_*}$. Its length is at most
$$
 C\left(L_i^{U/B_*}+\log(2z)+\log k+L_i/k^5\right).
$$
With at most $k$ strips, the log amplification above $(t-u)/4$, including switches, is at most
$$
                 (T_j-u)/8+C'k^2\log(2z).                        \tag{65}
$$
Indeed $D_u=T_j-u\ge L_*/2$, and the cost is bounded by
$$
 Ck^2(D_u^{40/B_*}+\log k+D_u/k^5)+C'k^2\log(2z).
$$
The first term fits $D_u/8$ since $B_*>4U+100$. The factor $F_0H_i$ in the length of an earlier block fits inside $K_i^{40}$ eventually for each fixed $F_0$. After the last exit no strip is needed. For $z\le e^{k^2}$ absorb the second term by a further $D_u/8$ before the last exit. Convolving with the forcing gives an integrand at most $Ckz e^{-D_u/2}$ on this earlier part. On the last gap integrate at coefficient $1/4$ to get $O(kz e^{-\lambda})$. For the log mass, keep the dependence on the intermediate endpoint $v$. With $1\le u\le v\le t$, a distance forcing at $u$ is amplified by at most
$$
 C\exp((v-u)/4+D_u/4)
$$
once the second term of (65) is absorbed. The same bound holds after the last exit since no strip is then needed. The contributions of the forcing after time one to the terminal distance and to the integral of the distance in $v$ are therefore bounded by
$$
 Ckz\int_1^t \exp(-D_u+(t-u)/4+D_u/4)\,du
 \le Ckz e^{-3\lambda/4}.
$$
Indeed $t-u=D_u-\lambda$. Multiply the integral of the distance by $Ck$ and add $Ckz e^{-\lambda}$ for the direct log mass forcing. The time-one error, even with this integration, costs at most $Cz(1+k+x)^5 e^{-x/2+x/4}=O(e^{-c x})$ since $T_j\le x/2$ and $z\le e^{x/8}$. For $j=1$ the projected distance vanishes and only log mass needs integration. Hence on (64), for these $z$,
$$
 \operatorname{dist}(u_{W_j^c}^{\rm norm},\bar u)+|\log(r/\bar r)|
 \le k^{C_1} z e^{-\lambda/2}+e^{-c x}\qquad(G_j\le2z). \tag{66}
$$
Here the normalized projection includes the true complement.

To prove (62) use dyadic shells $z\le G_j\le2z$. Stop the comparison at the earlier of $t$ and $T_j-C_3\log(2z)$ for $z\le e^{k^2}$. The preceding convolution gives log mass error at most one for large fixed $C_3$ (the last-plateau prefactor is polynomial in $k$ times $z$ and $z\ge k^2$). For larger shells use $T_j-C_2 k^3\log(2z)$ instead. Until that endpoint $D_u\ge C_2 k^3\log(2z)$ absorbs the extra term in (65) and the same argument applies. At a valid comparison endpoint the reference integral over the past restrictions is $\le Ck$ by integrating over the independent event $G_j\le k^2$ of probability tending to one. After the comparison endpoint charge log gain $O(k)$ per unit by (4) and (9). Using $\Pr(G_j\ge z)\le2^{k/2}e^{-z^2/4}$, the shell mass at $t$ therefore costs
$$
 Ck\,2^{k/2}\exp(-z^2/4+C k^p\log(2z)),\qquad p=1\ \text{or}\ 4
$$
respectively. Both log costs are $o(z^2)$ in their own ranges. If the endpoint falls before time one for $j=1$, the same cost follows from $T_1\gtrsim x$ and the global bound. If it falls before the midpoint for $j>1$, necessarily $z>e^{k^2}$ and $kL_*=O(k^4\log(2z))=o(z^2/k)$. Use $G_{j-1}\ge G_j$ and the preceding $c_{j-1}$ tail directly. The resulting exponent is at least $c_j+c_0/(2k)$. The exclusion estimate above and dyadic summation fit this slack since $z^2/k\ge k^3$. This proves (62) at each required time, uniformly in the number of blocks. The smaller exponent $p=1$ is needed at $z=k^2$.
For shells above $e^{x/8}$ the direct estimate already given has exponent at least $1/8$ for large $d$. In all these estimates the restrictions on earlier marks are charged on actual rows.

Consequently on the second half up to $s_j$ (from time one for the first block)
$$
             B_{W_j}\le Ck^6 e^{-2\lambda}+O(e^{-c\sqrt d}) .           \tag{67}
$$
In fact the integral of $G_j^2$ against row mass on the length cut is at most $k^4S_f$ plus the integrated tail of (62), hence $O(k^5)$. Apply (10), or use one as the directional bound when its hypothesis fails. Since $\lambda\ge F_0H_j$, this strictly improves the absolute trace test on the second half. Thus (63) gives entry and (67) gives continuation, independently of any improved precision at the next start.

### Mass at the first start and accuracy after each gap

(9) gives $S_f\asymp k$ from $t_b$ to $s_1$ since $(1+x)/k=o(x)$. The error in $S_f'/(4S_f)=A_{\rm tot}-S_f+\varepsilon$ satisfies
$$
|\varepsilon|\le C B_{W_1}/S_f+C\|\operatorname{Cov}(M_f)\|_{\rm op}
\le C(k^6 K_1^{-2F_0}+k/(d-k)+e^{-c\sqrt d})
$$
on this interval by (67) and rotations. Compare with the two constant capacities $A_{\rm tot}\pm\sup|\varepsilon|$. For either capacity $A'$ the reciprocal solution is $1/A'+(1/S_f(t_b)-1/A')e^{-4A'(t-t_b)}$. Since $s_1-t_b\gtrsim x$, this gives $S_f(s_1)=A_{\rm tot}+O(k^6 K_1^{-2F_0}+d^{-c})$. Here $J(u_i)\le b u_i^2$ controls the teacher average after division by total mass. From $t_b$ to $s_1$ $|S_f-A_{\rm tot}|=O(1)$ by the same comparison and the bound at $t_b$, and the covariance estimate gives bounded field.

Fix a precision exponent $V>40(A_0+10)$. For $j>1$ the first half after exit has length $\gtrsim L_*$. True energy on this interval starts at most $Ck$ by (7), so some point has $D_{\rm true}\le Ck/L_*$. By (61) and (63), $e^2\le C k/\sqrt{L_*}+O(k^4 e^{-cL_*}+k^3(d-k)^{-1/4})=o(K_j^{-V})$ for $B_*>4V+100$. (7) transports this bound to $s_j$ paying only $CB_{W_j}(s_j)=o(K_j^{-V})$ by (67).
Thus each gap recovers the required accuracy using only the preceding exit bound $K_{j-1}^{-10}$.

At $s_j$ take $z=2K_j^{50}$ in (64) and use separate current and later mark balls. (62) and (64) give discarded mass $O(e^{-c K_j^{100}})$ on the length cut. (66) gives error $K_j^{C_4-F_0/2}+e^{-cx}$. The full direction differs from the earlier normalized projection by at most $C K_j^{50-F_0}$ by (10). Integrating (8) on each arriving coordinate gives nonlinear teacher error $O(K_j^{100-2F_0})$ and student cost bounded by
$$
 C\int_0^{s_j}\sqrt{S_f B_{W_j}}+C\int_0^{s_j} S_f/\sqrt{d-k}.
$$
On the first unit use the cut $|q_{W_1}|\le x^2$, whose complement has probability $O(e^{-c x^4})$ and log gain $O(k+x)$. This gives $B_{W_j}\le C S_f x^4e^{-cx}$ plus negligible discard, and $\int_0^1 S_f=O(k+x)$. On earlier first halves beginning at $s_i$ cut $G_i$ at $e^{(T_j-t)/2}$ as in (63), valid since $t-s_i\le C(T_j-t)$ on those intervals. This gives an integrand $O(k e^{-(T_j-t)/2})$ plus negligible terms. These intervals all have $T_j-t\ge L_*/2$. On previous second halves and the first approach use the weighted second moment for the larger future mark vector and (10) at the current distance. The resulting bound is $Ck^{7/2} e^{-(T_j-t)}$ plus negligible errors, also on the current second half. Integrate over disjoint subsets of the time axis to get $K_j^{C_5-F_0}+O(e^{-c x})$. Together with the length tolerance this proves the required relative ratios, including on old assignments.
Here $2K_j^{50}\le\min(e^{k^2},e^{x/8})$ by the count bounds. The mark comparison and the errors in the coordinate ratios are $o(K_j^{-2A_0})$ by the choice of $F_0$.

For $j>1$, assign on the reference direction to a signed old pole if within $K_j^{-A_0}/4$, to the principal class if the projection length on the old axes is $\le K_j^{-A_0}/4$, and otherwise to the bad class. At the first start take all good labels principal. The second and fourth moment argument used for the restricted Hessian gives true pole masses $a_i+O(K_j^{-V/2})$ on the caps $u_i^2>1/2$ and integrated squared distance to these poles or squared old projection off them $O(k K_j^{-V/2})$. The comparison and (10) transfer the classification with exceptional mass $O(k K_j^{2A_0-V/2})$ by the second moment bound. The mean test controls total mass, giving principal mass $N+O(K_j^{-A_0})$. At the first start use the mass estimate at $s_1$ instead. Hence all input tolerances hold for $V>40(A_0+10)$ and sufficiently large $F_0$. On each reference class the reference mass is independent of the two new Gaussian vectors under the product restrictions. The pointwise log mass comparison transfers its constant density relative to Gaussian measure to the claimed relative error even on tiny classes, with zero classes remaining null. This completes the induction. In particular (62) at a start, followed by (10) on retained marks, supplies the discards and later-coordinate bounds used in that block without invoking its own exit.

### Finite width and unrestricted training

The field through order two has integral $O(x)$ before $s_1$. Between $s_1$ and the last hit the true field through order two is uniformly bounded, including on nonfinal extensions after restoring the centred waiting sum by its covariance norm. The blocks and plateaus partition elapsed time with no extra charge per block. The last hit is by $t_*+O(H_r+\sqrt k)=O(x)$. The additional wait and final extension have integrated cost $O(H_r)$. Thus for the actual continuum endpoint $t_e=t^{\rm end}_r$
$$
 \|R_{t_e}\|=o(1),\qquad t_e=O(x+k^{20})\le d,\qquad
 \int_0^{t_e}4\|\mathcal H\|_{C^2}\le C_G x . \tag{68}
$$
In this estimate the upper bound $k/H_r^{100}$ for the additional wait may exceed $x$, so we used (58) and (59) on that interval.

Return to physical loss $L$. Use $Z_j=z_j/\sqrt{a_*}$, $\xi_b=(b-b_{\rm in})/\sqrt{a_*}$, $\theta=(Z,\xi_b)$ and the Hilbert sum of Gaussian output and linear coefficient. In this section $\mathcal A(\theta)$ denotes the output map. For absolute values omit the second component. Define

$$
 \mathcal A(\theta)=\left(\sum_j |Z_j|^2\psi_{\widehat Z_j},
 \frac{\sum_j |Z_j|Z_j+2\xi_b/\sqrt{a_*}}{\mu}\right),\qquad
 \mathcal A_*=\left(\sum_i a_i\psi_{e_i},0\right). \tag{69}
$$
Denote a differential by $\mathrm d$ and its adjoint by a superscript $*$.

By parity the physical loss is $\ell^2\mu^2a_*^2\|\mathcal A-\mathcal A_*\|^2/2$. By `PROOF_SMALL_SAMPLES.md` (6) the normalized equation is $\theta'=-\mathrm d\mathcal A(\theta)^*(\mathcal A(\theta)-\mathcal A_*)+\mathfrak e/(\ell^2\mu^2a_*^{3/2})$, and the derivative and Taylor bounds `PROOF_SMALL_SAMPLES.md` (5) hold. These are row identities independent of rank.
In particular the operator norm of the differential is at most $C(1+\|Z\|)$ and the remainder for displacement of norm $q$ from this point is at most $C(\|Z\|^{1/2}q^{3/2}+q^2)$. The row bounds hold at any rank. For the shared starts, uniqueness and the pairing assertion of `PROOF_SMALL_SAMPLES.md` Lemma 2 apply. At equal normalized times the ReLU rows are the absolute rows times $\pm1/\sqrt2$ and $\xi_b=0$. This proves the claimed identity in physical time.

Choose $C_8=C_G+2$, $C_9>2C_8+2$, $P_0>2C_G+C_9+12$ and, after $P$ and $A_{\rm acc}$, set $A'=\max(A_{\rm acc},112)$ and choose
$$
 T>101+3(1+A')/2,\qquad
 H_{\rm err}>\max((T+5)/2,2+3(1+A')/4,C_G+8).
$$

Put $S_z=\sum|z_j|^2$. Pairing the even residual with one controls $S_z\le C(k+\sqrt L)$, and for ReLU the odd residual controls $|b-b_{\rm in}|\le C(\sqrt L+S_z)$. The event $S_z(0)\le2S_0$ fails with probability at most $2/(md)$ by variance. On it $L(0)\le Cd^2$. Since $\dot L\le-\|\nabla L\|^2/2+\|\mathfrak e\|^2/2$, the possible rise before an increase by one is $O(d^{T+1-2H_{\rm err}})=o(1)$ for $2H_{\rm err}>T+5$. Hence
$$
 S_z+|b-b_{\rm in}|\le Cd \tag{70}
$$
on every available prefix through $d^T$. This estimate is conditional only on the stated initial mass event.

Prescribe the continuum residual $R_t$ with zero odd part and let $Y'=-\mathrm d\mathcal A(Y)^*R_t$ from the normalized start. Independent uniform continuum labels with multipliers $\sqrt{\xi_j/m}$, $\xi_j\sim\chi_d^2/d$ independent, give exactly this Gaussian start, using opposite pairs divided by $\sqrt2$ for ReLU. The multipliers persist by homogeneity and the pairs cancel in this prescribed field. Individual continuum squared lengths are at most $(S_0/a_*)e^{C_G x}\le d^{C_8}$ eventually with $C_8=C_G+2$ by (68) and (4). With $N=\|\mathcal A(Y)-\mathcal A_*-R_t\|$, independence and $\mathbb E\xi_j^2\le3$ give
$$
 \mathbb E[N(t_e)^2+\int_0^{t_e}N^2]\le C(1+t_e)d^{2C_8-P}.
$$
Thus the bracket is $\le d^{C_9-P}$ with probability $1-o(1)$ for fixed $C_9>2C_8+2$. Both constants precede $P$.

The comparison time satisfies $t_e\le d$ and its physical time is below $d^T$. We derive the distance bound directly for this reference and (70). Stopping $J_0=\|\theta-Y\|$ at $d^{-4}$, the prescribed part has Lipschitz bound $4\|\mathcal H\|_{C^2}$ by the radial and tangential Hessian blocks $2\mathcal H,\nabla_s\mathcal H,2\mathcal H I+\nabla_s^2\mathcal H$, splitting segments through zero. The other gradient pairing with $v=\mathrm d\mathcal A(\theta)(\theta-Y)$ is at most
$$
 -\|v\|^2+\|v\|(N+C(d^{1/4}J_0^{3/2}+J_0^2))
$$
by `PROOF_SMALL_SAMPLES.md` (5) on both components. Complete the square and bound the perturbation pairing by $C d^{-1}J_0^2+C d^{2-2H_{\rm err}}$. The nonlinear coefficient $C(\sqrt d J_0+J_0^2)$ integrates to $o(1)$ before stopping. Integration gives
$$
 \sup_{\rm stopped} J_0^2\le C d^{2C_G}(d^{C_9-P}+d^{3-2H_{\rm err}}). \tag{71}
$$
The choices above make this $<d^{-10}$. This excludes contact and gives endpoint output error $\le N(t_e)+C\sqrt d\,d^{-5}=o(1)$ simultaneously for all paths. The endpoint in physical time is $O(x+k^{20})$.

### Local descent and exact fit

By `PROOF_SMALL_SAMPLES.md` (33) for these two models at all ranks and widths one has fixed $c_*,c_g>0$ depending only on the weight bounds with $\|\nabla L\|\ge c_g k^{-3/4}L^{3/4}$ for $L\le c_*$. The preceding endpoint gives $L<c_*/2$. On $d^{-A'}/2\le L\le c_*$ the error norm is at most $Cd^{1/2-H_{\rm err}}\le\|\nabla L\|/2$. Hence
$$
 \dot L\le-c k^{-3/2}L^{3/2}. \tag{72}
$$
Integration precludes escape and gives the final-unit bound for all paths satisfying (3), since time in the band is $O(d^{3(1+A')/2})$ and no upward excursion from its lower boundary is possible. The common early target $2^{-586}k^{-110}$ exceeds $d^{-A'}/2$ eventually. Integrating the derivative of $L^{-1/2}$ to that target when necessary takes $O(k^{113/2})$ additional time. For exact flow while $L>0$,
$$
 (L^{-1/2})'\ge c_g^2 k^{-3/2}/2,\qquad
 -(L^{1/4})'\ge(c_g/4)k^{-3/4}\|\dot\Theta\|
$$
in physical time. At zero loss uniqueness gives stationarity. Loss tends to zero and remaining path length is finite for each problem. Continuity and Gaussian full support give equality everywhere at the parameter limit.

### All sample prefixes and full-batch steps

For every finite sample of positive size `PROOF_SMALL_SAMPLES.md` Lemma 10 gives existence and continuation for both inclusions. The limiting gradient hull is contained in $\mathcal D_n$ since each incident gradient uses permitted slopes and the formula is affine in the slopes. The all-prefix estimate of `PROOF_SMALL_SAMPLES.md` Lemma 11 uses only independent standard Gaussian inputs, with arbitrary directions and slopes. Take $K_s>H_{\rm err}+10$ and $n_0=\lceil d^{2K_s+16}\rceil$.

On the common observation event `PROOF_SMALL_SAMPLES.md` (40) holds to $d^{-K_s}$ for every prefix $n\ge n_0$. The bound covers products of one unit direction feature with a slope times a unit linear feature, including linear terms and the choices at zero. In particular signs can be chosen after observing the sample. In $S_z+|b-b_{\rm in}|\le d^4$ the residual has sum of absolute feature coefficients at most $S_z+2k\kappa+|b-b_{\rm in}|\le Cd^4$.

For activation $F$ and slope $\sigma$, the radial derivative uses $F(t)=t\sigma(t)$ including at zero. The angular term uses a unit linear feature times the slope. Thus for every empirical choice the row error is at most $Cd^{4-K_s}|z_j|$ and the coefficient error at most $Cd^{4-K_s}$. This gives (3) until first boundary contact and (70) excludes contact.

For steps use $C_{\rm emp}>\max(2K_s+16,24+H_{\rm err})$.

Write $g=\nabla L$ and $p=10$ in the following estimates.

For interpolation consider two physical configurations in the region at distance $J_d=\|\Theta-\widetilde\Theta\|$. Their residuals have modulus at most $Cd^4|X|$ and their difference at most $C(1+d^2)J_d|X|$. Indeed a row feature changes by at most $(|z|+|\tilde z|)|z-\tilde z||X|$ by the activation Lipschitz bound, and summing uses Cauchy-Schwarz. For these two fixed configurations and almost every $X$ under the Gaussian law, the difference of the row derivatives in `PROOF_SMALL_SAMPLES.md` (38) costs at most
$$
 C|X|\left(|z-\tilde z|+\min(|z|,|\tilde z|)
 {\bf1}_{\text{different signs}}\right). \tag{73}
$$
For the smooth factors use `PROOF_SMALL_SAMPLES.md` (8), paying the smaller radius for direction changes, and use bounded slopes for the last term. If a row is zero, omit the last term. For nonzero rows sign disagreement has probability angle divided by $\pi$, at most half the chord and independent of $|X|$. By `PROOF_SMALL_SAMPLES.md` (8) the smaller radius times the chord is at most the row distance. Multiply (73) by the first residual, and multiply the residual difference by the derivative at the second point. Using $\mathbb E|X|^2=d$ gives
$$
 |g_j-\tilde g_j|\le C(d^5 |z_j-\tilde z_j|+d^3|\tilde z_j|J_d),
 \qquad |g_b-\tilde g_b|\le Cd^3J_d . \tag{74}
$$
Also `PROOF_SMALL_SAMPLES.md` (38) bounds the row gradient by $Cd^5|z_j|$ and the coefficient gradient by $Cd^5$. By the preceding empirical estimate these bounds hold for empirical speeds too, with full norm $O(d^7)$ since $\sqrt{S_z}\le d^2$. Thus $d^p$ bounds all the speed coefficients, the full speed and both coefficients in (74) eventually.

Linearly interpolate the full-batch steps of length $h=d^{-C_{\rm emp}}$ through $d^T$, using the step ending at or just beyond it. Until first contact with the boundary, displacement from a step start is at most $d^p h$ in full norm and $d^p h$ times the starting radius on each row. Zero rows remain zero. For positive starting radii the ratio of current to starting radius lies between $1-d^p h$ and $1+d^p h$. In (74) take the tilded point to be the step start. The gradient change is bounded by $Cd^{2p}h$ times the starting radius per row and $Cd^{2p}h$ on the coefficient. Combining with the preceding empirical estimate at the step start and converting to current lengths bounds the relative row and absolute coefficient errors by
$$
 2\big(d^{-H_{\rm err}-2}+Cd^{2p-C_{\rm emp}}\big)\le d^{-H_{\rm err}} . \tag{75}
$$
Thus (3) holds almost everywhere through the proposed contact, even on a partial step. Again (70) excludes contact. No continuity of the empirical gradient along the interpolant is needed.

By the choice of $C_{\rm emp}$ the stated sample sizes are at least $n_0$, and
$$
 0\le d^T-d^{-C_{\rm emp}}\lfloor d^{C_{\rm emp}+T}\rfloor
 <d^{-C_{\rm emp}}<1 . \tag{76}
$$
The stated iterate is in the final unit of time. This gives population loss at most $d^{-A_{\rm acc}}$ simultaneously for the stated sample sizes and choices. The empirical choices need no pairing restriction. The observation event is common to all directions, and the initialization and comparison events concern just the fixed data. Their failure bounds tend to zero uniformly, since all deterministic estimates use only the displayed bounds and fixed choices. This proves Theorem 1. $\square$

## Constants in order of choice

| Order | Choices | Use |
| --- | --- | --- |
| 1 | $\kappa,c_1,c_2$, then $\eta$, $U=40$, mark power 50, extension powers 24 and 20, and the displayed grid and test powers | Initial field, horizon and exclusions |
| 2 | Energy and excursion constants, $K_{\rm rev}$ after (26), then the polynomial floors, damping and integrated bounds | Mass estimates on prefixes, with $K_{\rm rev}$ fixed before each use of the small endpoint argument |
| 3 | Exponents for the lower bound on $Z$, then $C_{\rm pre},C'$ making $40+C_U+100-C_{\rm pre}<0$ and $40+C_U-2C'<-2$, then the lift and geometry losses and $C_U'$ for the freeze grid | Uniform polynomial factors, including amplification during the extension |
| 4 | Small $\gamma_A$ in (53), then $\xi$ with $(1-\gamma_A)^2(1+4\xi)<1$, small $\rho,\rho_A,\epsilon$, large $R_0$, a fixed saving $\kappa_A$ and $0<\zeta<\kappa_A/2$ | Assignment and charge estimates |
| 5 | $D$ larger than a hundred times the preceding polynomial loss exponents, horizon and exit powers, then $A_0$ sufficiently large compared with these and $D$ | Chords, omissions, bad mass and relative precision |
| 6 | $V>40(A_0+10)$, $B_*>\max(4U+100,4V+100)$, then the comparison constants and $F_0>V+20$ large enough for $C_4-F_0/2,C_5-F_0,50-F_0<-2A_0-1$ | One set of choices for all starts |
| 7 | $C_G$, $C_8=C_G+2$, $C_9>2C_8+2$, $P_0>2C_G+C_9+12$, then fixed $P\ge P_0$ | Sampling and width |
| 8 | Fixed $A_{\rm acc}>0$, then $T,H_{\rm err}$ as above, $K_s>H_{\rm err}+10$, $C_{\rm emp}>\max(2K_s+16,24+H_{\rm err})$ | Accuracy, perturbations, samples and steps |
