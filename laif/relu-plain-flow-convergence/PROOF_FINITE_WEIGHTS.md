# Learning orthogonal lines with separated positive weights

A row starts with a small projection on each teacher. Larger weights amplify their projections faster. Rows with an unusually large initial projection set a deadline for the others by acquiring mass near the corresponding teacher line. We first prove this for a continuous distribution of rows. When few lines remain, we separate their angular motion from the adjustment of the total mass on the earlier lines. Two different estimates for this adjustment allow us to start again at the next weight. Finally we sample the continuous distribution and control errors in both parts of the output, including the linear part of ReLU.

## Theorem 1

Consider orthonormal teachers and the activations $|x|$ and ReLU. Fix $\kappa\ge1$, $\Delta>0$ and $c_1,c_2>0$. Allow any nonempty finite $\mathcal A\subset[\kappa^{-1},\kappa]$ with distinct elements at distance at least $\Delta$, varying with $d$. Call $\mathcal A$ the alphabet. We may take it to consist of the occupied weights. Write $q$ for their number. Summing consecutive gaps gives $q\le|\mathcal A|\le Q_{\max}=1+\lfloor(\kappa-\kappa^{-1})/\Delta\rfloor$. The alphabet bounds are the interval, separation and this upper bound on the number of values. There exist finite positive $C_*,P_0$ uniform over these alphabets. $C_*$ may depend on the four bounds, $P_0$ only on $\kappa,c_1,c_2$. The dimension required for a given tolerance may depend also on $\Delta$. For each fixed $P\ge P_0$ put $m=\lceil d^P\rceil$. Take deterministic orthonormal $e_1,\ldots,e_k\in\mathbb R^d$, $1\le k\le d$ integral, deterministic $\omega_i\in\mathcal A$, $c_1/d\le S_0\le c_2d$ and $b_*\in\mathbb R^d$, also deterministic. List only occupied weights in decreasing order, with positive multiplicities $n_1,\ldots,n_q$ summing to $k$. With natural logarithms put $x=\log d$, $H=\log k$. Assume
$$
 x\ge kH^{C_*}\quad\text{or}\quad
 \max_{\,\max(1,q-1)\le i\le q} n_i\ge H^{100}
 \quad\text{or}\quad k\ge x(\log x)^{110}. \tag{1}
$$
Thus the excluded patterns for growing rank have both last groups smaller than $H^{100}$, $k<x(\log x)^{110}$ and $x<kH^{C_*}$.

Take independent $y_j\sim N(0,S_0 I_d/(md))$, shared by the models. Write $v_+=\max(v,0)$. Use

$$
\begin{array}{c|c|c}
 f_\Theta(X)&f_*(X)&\text{initial rows}\\ \hline
 \sum_{j=1}^m |z_j|\,|z_j^TX| & \sum_{i=1}^k\omega_i|e_i^TX| & z_j=y_j\\
 b^TX+\sum_{j=1}^{2m}|z_j|(z_j^TX)_+ &
 b_*^TX+\sum_{i=1}^k\omega_i(e_i^TX)_+ & z_j=-z_{m+j}=y_j/\sqrt2\quad(j\le m).
\end{array} \tag{2}
$$
For ReLU start $b$ at $b_{\rm in}=b_*+\frac12\sum_i\omega_i e_i$. Train all parameters freely in the Euclidean metric. Write $L=\frac12\mathbb E(f_\Theta(X)-f_*(X))^2$ for $X\sim N(0,I_d)$. Independently of initialization draw an infinite sequence of independent copies of $X$ with noiseless teacher outputs. Let $L_n$ be half the mean squared error on the first $n$ observations, kept fixed during a run. A dot denotes differentiation in physical time $s$.

Let $\mathcal D_n$ be the set of gradients of the empirical formula allowing separate slope choices at zero for every observation and row, in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. A whole zero row has derivative zero. We consider two empirical inclusions, $\dot\Theta\in-\mathcal D_n$ and the inclusion obtained by replacing $\mathcal D_n$ by the closed convex hull of limiting gradients of $L_n$ at differentiability points approaching $\Theta$. An empirical flow is a locally absolutely continuous path satisfying either inclusion almost everywhere. A full batch step of size $h$ subtracts $h g_n$ for any $g_n\in\mathcal D_n$.

As $d\to\infty$ the following conclusions hold.

* With probability $1-o(1)$ both population flows $\dot\Theta=-\nabla L$ converge in parameters to functions agreeing with their teachers everywhere. Within physical time $O(x+k^{100})$ they reach $L\le2^{-584}k^{-110}$ for absolute values and one quarter of this bound for ReLU.
* For each fixed $A_{\rm acc}>0$ there exist positive fixed $T,H_{\rm err},C_{\rm emp}$ depending only on $\kappa,c_1,c_2,P,A_{\rm acc}$. With probability $1-o(1)$ over initialization, every absolutely continuous path from the stated start of either model on $[0,d^T]$ satisfying a.e.
$$
 \dot\Theta=-\nabla L+\mathfrak e,\qquad
 |\mathfrak e_j|\le d^{-H_{\rm err}}|z_j|,\qquad
 |\mathfrak e_b|\le d^{-H_{\rm err}}\quad\text{when present} \tag{3}
$$
has $L\le d^{-A_{\rm acc}}$ throughout $[d^T-1,d^T]$. Errors may separate partners. For $k<x(\log x)^{110}$ the early entry bounds above apply to these paths as well. The exact flows satisfy $L_{\rm ReLU}(4s)=L_{\rm abs}(s)/4$.
* With joint probability $1-o(1)$, simultaneously for both models and every prefix $n\ge\lceil d^{C_{\rm emp}}\rceil$, all empirical flows have **population** loss $L\le d^{-A_{\rm acc}}$ at $d^T$, and every full batch run with $h=d^{-C_{\rm emp}}$ has this accuracy at index $\lfloor d^{C_{\rm emp}+T}\rfloor$ starting at zero. Both inclusions admit global solutions and continuation at finite endpoints for every positive finite sample size. A prescribed slope flow is covered whenever it exists. These empirical assertions concern finite time.

For fixed $\kappa,c_1,c_2,\Delta,P,A_{\rm acc}$ the supremum of failure probabilities over the indicated deterministic data tends to zero. The constant in the early time bound may depend on $\kappa,c_1,c_2,\Delta,P$. Events may depend on the data. In particular $P_0$ is independent of rank and accuracy. The order of choice is $C_*,P_0$, then $P$, then $A_{\rm acc}$, then the time, error and sample exponents.

**Continuum conclusions.** Divide weights by $a_*=\min_i\omega_i$, giving $a_i=\omega_i/a_*$. Start the absolute model with uniform sphere labels of squared length $S_0/a_*$. Use the units below and call $x/(2a)$ the date of weight $a$. Reduced energy is half squared Gaussian residual norm with later features replaced by their means. For $k\to\infty$ we also obtain the following statements. The powers in these statements may depend on the alphabet and start bounds and on any prescribed exponents in the respective assertion.

1. For each prescribed $V>0$ there is $B(V)$ such that $x>k^{B(V)}$ gives reduced energy at most $k^{-V}$ at some time from each date to $2x^{3/4}$ after it.
2. Call a group large if its count is at least $H^{100}$. For any fixed sufficiently large $B$, when $k<x(\log x)^{110}$ and $x\le k^B$, the first group after the last large one, if present, gives reduced energy $o(1)$ within $H^{O(1)}$ of its date, even with further groups and without (1).
3. For the fixed $B$ chosen in the proof, when $kH^{C_*}\le x\le k^B$, each group after the last large one gives reduced norm at most $H^{-L_i}$ within $H^{O(1)}$ of its date, with the successive powers chosen backwards in the proof, ending at $L_s=200$. Prescribing stronger intermediate powers can require a larger $C_*$.

## Units and equations

Put $\mu=\sqrt{2/\pi}$, $\ell=1$ for absolute values and $\ell=1/2$ for ReLU. Divide rows and linear displacement from $b_{\rm in}$ by $\sqrt{a_*}$. Use normalized time $t=a_*\ell^2\mu^2 s$ for physical time $s$. In the exact paired evolution the odd residual vanishes and each pair is the corresponding absolute row multiplied by $\pm1/\sqrt2$ in these units. Indeed splitting $v_+=(|v|+v)/2$ cancels the odd terms, the gradient in a fixed even residual is homogeneous of degree one and uniqueness preserves the pairing. Thus $L=a_*^2\ell^2\mu^2 E$ with $E$ half squared normalized even residual. We return to freely moving parameters at the end.

Write $R=R_0=\kappa^2$ for the weight bound (we use a separate large constant in the tail estimates), $A_{\rm tot}=\sum_i a_i$. Write $t_i=x/(2a_i)$ for the date of axis $i$, also using date indices for groups when working by group. Distinct normalized values differ by at least $\Delta/\kappa$, and distinct dates by at least $\epsilon x$ with $\epsilon=\Delta/(2\kappa^3)$, since $|t_i-t_j|/x=a_*|\omega_i-\omega_j|/(2\omega_i\omega_j)$. Use the actual weights, sums and dates throughout. In particular $e^{a_i t_i}=\sqrt d$ exactly, and for $a_j\le a$ and $t\ge0$ we have $e^{a_jt}/\sqrt d\le e^{-a(t_a-t)}$, where $t_a=x/(2a)$. The grid $\Delta$ in (16) and the auxiliary $\kappa$ in the cap proof are local symbols. By a pattern for choosing powers we mean $q$ and the ordered flags for groups and remaining suffixes having count at least $H^{100}$. There are at most $\sum_{j=1}^{Q_{\max}}4^j$ such patterns. In each backward construction take powers for these flags using the displayed bounds, with maxima over these finite choices whenever a common bound is needed. Complete the frame orthonormally and take a standard Gaussian label $q$ in it, reusing $q$ for marks when the number of groups is clear.

Start in direction $q/|q|$. Denote squared length by $r$ or $r_z$, direction by $u$, the full measure weighted by $r$ by $M_f$ and its total by $S_f$. Integrals over label subsets always use original probability without renormalization. Put $\psi_u=|u^TX|/\mu$. The potential $\mathcal H(u)$ is the Gaussian inner product of $\psi_u$ with $\int\psi_v\,dM_f(v)-\sum_i a_i\psi_{e_i}$. We use Euclidean lengths, the Frobenius norm on arrays, and Gaussian $L^2$ on outputs. Unless specified otherwise, bounds $C,c>0$ may change and depend on the alphabet and start bounds and earlier choices. We indicate separately any dependence on bounds obtained along a subsequence. Empty nonnegative maxima and sums are zero.

**Lemma 1 (field).** With $\nabla_s$ the spherical gradient, the kernel and the motion in the current field are
$$
 \langle\psi_u,\psi_w\rangle=1+J_{\rm ker}(u\cdot w),\quad
 J_{\rm ker}(v)=\sqrt{1-v^2}+v\arcsin v-1,\qquad
 u'=-\nabla_s\mathcal H,\quad (\log r_z)'=-4\mathcal H. \tag{4}
$$
Put
$$
 \begin{gathered}
 J_4(v)=J_{\rm ker}(v)-v^2/2,\quad G(v)=J_4'(v)/v,\quad b_0=\pi/2-1,\quad
 \beta=\pi/2-3/2,\quad\delta=2\beta,\quad g=1+\delta,\quad\theta=\delta/g,\\
 0\le J_4(v)\le\beta v^4,\quad vJ_4'(v)\ge4J_4(v),\quad
 v^2/6\le G(v)\le b_0v^2,\qquad 6G(v)/v^2=1+O(v^2).
 \end{gathered}\tag{5}
$$
Use continuous limits at zero. The flows of finite arrays and bounded label functions on a probability space exist uniquely for all finite forward times.

**Proof.** In the plane of the two directions at angle $\varphi$, the radial second moment is two. Integrating $|\cos t\cos(t-\varphi)|$ over a period, splitting at the zeros, gives $2(\sin\varphi+(\pi/2-\varphi)\cos\varphi)$. Dividing the Gaussian expectation by $2/\pi$ gives (4). The derivative of $J_{\rm ker}$ is $\arcsin$. Summing the positive series of $\arcsin v-v$ and its integral at one gives (5), including the derivative inequality term by term. For absolute values the physical loss equals $a_*^2/\pi$ times the squared normalized residual norm. Thus in these units the flow differentiates half that norm squared. With the residual fixed the row derivative is the gradient of $r_z\mathcal H(u)$, giving (4).

At $v=u\cdot w$ the spherical kernel Hessian is
$$
 (w-vu)(w-vu)^T/|w-vu|-v\arcsin(v)I_{\rm tan}. \tag{6}
$$
The first term extends by zero and is Lipschitz by bounded derivatives away from zero and splitting segments there. The second uses $\arcsin v=\pi/2-\varphi$. Thus values and spherical derivatives through order two are bounded and Lipschitz in the source direction uniformly in dimension. The row gradient multiplies angular factors by the length, so is locally Lipschitz through zero by $|\widehat z-\widehat y|\le2|z-y|/|y|$ for nonzero vectors.

Sources carry squared lengths, giving the same local argument in supremum norm for bounded label functions. The differential of the loss along the solution is minus the sum or integral of squared gradient lengths. The mean residual bounds the difference of total student mass and $A_{\rm tot}$, so descent bounds the mass. Equation (4) then gives continuation and persistence of nonzero lengths. These arguments also give local evolution with prescribed bounded pole masses between changes of membership, and continuation under a mass bound. $\square$

Write $J(v)=J_{\rm ker}(v)$, $b=b_0$, $\alpha=\pi/2$, and $U_{\rm W}(v)=\arcsin(v)/v$ with value one at zero. In clock estimates $J$ without argument denotes an assignment threshold. The covariance of a measure here means its uncentred second moment matrix. A positive measure of covariance norm $N$ contributes at most $CN$ to the centred potential through spherical order two. Indeed the value and gradient use $J(v)\le bv^2$ and $|J'(v)|\le\alpha|v|$.

In (6) test on a unit tangent, using bounded $J''$ for $|v|\le1/2$ and mass at most $4N$ elsewhere. The same proof holds on a restriction with the covariance restricted to the test subspace. By uniqueness the full measure has coordinate reflections, permutations within each weight and rotations off the teacher span. Thus off span each covariance eigenvalue is the complementary trace divided by $d-k$ when $d>k$.

For a waiting set $W$ let $E_W=b\sum_{i\in W}a_i^2/2$ and $B_W=\int\sum_{i\in W}u_i^2dM_f$. Orthogonality of the centred teacher features gives
$$
 E^r=E-E_W+\sum_{i\in W}a_i\int J(u_i)dM_f . \tag{7}
$$
Thus $E^r$ can rise by at most $C B_W$ evaluated at the endpoint. The series $J(v)=\sum_{j\ge1}\eta_j v^{2j}$ has positive coefficients with $\eta_1=1/2,\eta_2=1/24$, $\sum\eta_j=b$, $\sum2j\eta_j=\alpha$. By expanding the double integral, squared norm equals squared mean plus the sum of $\eta_j$ times squared Frobenius errors of order $2j$ moment tensors. This holds also for conditional expectation on a set of axes, using projected vectors in the tensors. In fact independent copies of unobserved inputs in the two features give kernel $1+J(z\cdot v)$ on their projections. In spherical differentiation put unused source and test lengths on mutually orthogonal extra axes.

### Ranks and initial projections

Set $B_0>\max(2,c_2)$. Eventually $d^{-B_0}\le S_0\le B_0d$. With $c_-=\kappa^{-1},c_+=\kappa$ as bounds, for $x(\log x)^{110}\le k\le(\log m)^2$ apply Theorem 1 for the range in `PROOF_SMALL_SAMPLES.md` (1), and for $(\log m)^2\le k\le d$ apply Corollary 1 extending `PROOF_LOG2_SAMPLES.md` (1) through rank $d$. Take the larger width threshold and, for the later accuracy assertion, a common sufficiently large time power followed by sufficiently accurate error and step powers as specified below. These results have the same model, observations and starts. We handle bounded ranks separately at the deterministic endpoint. For the continuum analysis take
$$
 k\to\infty,\quad k<x(\log x)^{110},\quad \sqrt k=o(x),\quad H^j=o(x)
 \quad\text{for every fixed }j.
$$
We work on subsequences. All interval estimates include shorter available prefixes unless an endpoint requires a stated duration.

Let $y=|u_o|$ denote length off span. For a block of weights at most $a$, date $t_*=x/(2a)$, write $G$ for its Gaussian mark norm. On the cut $||q_o|/\sqrt d-1|\le d^{-1/4}$,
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
Hence $S_f\le Ck$ from time one and $\int_0^{Cx} S_f=O(kx+x)$. Since $U_{\rm W}(v)-1\le b v^2$, integrating (8) under the trial bound $4G e^{-a(t_*-t)}$ improves it whenever the right side is sufficiently small. Indeed the excess integral is $O(G^2e^{-2a(t_*-t)})+o(1)$ and the initial ratio norm is $(1+O(d^{-1/4}))G/\sqrt d$. Thus
$$
 |u_{\rm block}|/y\le 4G e^{-a(t_*-t)}\quad (G e^{-a(t_*-t)}\le c_0). \tag{10}
$$
This holds also for one coordinate alone, and for trajectories in the same prescribed field.

**Initial interval.** Use $S=S_f$, $l=2(A_{\rm tot}-S)$ and denote the largest coordinate moment by $N_{\rm full}$. Exclude for the estimates only
$$
 \big||q|^2/d-1\big|>d^{-1/4}\quad\text{or}\quad\max_j q_j^2>x^3 . \tag{11}
$$
The probability is at most $2e^{-c\sqrt d}+2d e^{-x^3/2}$ by the chi-square exponential moment and a union bound. The complementary length tolerance may be doubled on this set's complement with no change in (10).

Reset at $t_b=\eta x$, with $\eta>0$ fixed sufficiently small depending on $R$. The logistic comparison (9) gives $S\asymp k$ by $O((1+x)/k)=o(x)$, $\int_0^{t_b}S=O(kx+x)$ and $S\gtrsim\min(k,S_0)$. Up to $t_b$ test $N_{\rm full}\le S d^{-1/2}$. The student errors in angular log rates and nonconstant radial rates integrate to $O((kx+x)d^{-1/4})$ by (8) and the covariance bound. Teacher contributions are bounded by $C_R$ per unit.

Thus every directional coordinate grows by at most $C e^{C_R\eta x}$ relative to its start and each squared length relative to $S$ by at most the same bound, increasing $C_R$ by an absolute factor. Choose $3C_R\eta<1/8$ and $\eta<1/(8R)$. The uniform-sphere moments improve the test to $N_{\rm full}\le CS d^{-7/8}$. Integrating the signed log mass equation gives $\int_0^{t_b}|l|\le Cx$ (differentiate $|\log(S/A_{\rm tot})|$, with error $O_R(1+S d^{-1/2})$). The rate equation $S'=4S(A_{\rm tot}-S+O_R(1))$ after entry in the band gives $|l(t_b)|\le C$.

On nonexceptional labels outside (11) all coordinates are $\le Cx^{3/2} d^{-1/2+C_R\eta}$ in modulus before reset. Thus all the nonlinear teacher corrections and student terms other than the constant in (13) integrate to $O(d^{-1/9})$ there, by (5) and the preceding estimates. The linear multiplier for coordinate $i$ is $e^{a_i t_b}$ times the common off-span multiplier, by (13). Integrating squares and using $\mathbb E q_j^4=3$ identifies these multipliers and gives $z_j^2=B_j q_j^2(1+O(d^{-1/10}))$ at reset, the exceptional probability $e^{-c x^3}$ costing negligibly even with the length and direction bounds just given. Thus
$$
 M(0)\asymp k,\qquad b_i(0)=(1+o(1))M(0)e^{2a_i t_b}/d
$$
in reset time, also after the score cut at $s=H^5$ below (with extra error $O(k(1+s)e^{-s})$).

## Learning through a large group

In this section put $A=A_{\rm tot}$ and use $S,l$ for the represented mass and rate.

Write $u_o$ for the complementary block and $U_j=u_j^2$. In the moment and clock calculations only, use $\mu$ for the background direction measure weighted by squared lengths, invariant under separate coordinate reflections and permutations off the span, and masses $p_i$ at teacher lines, called poles. Symmetries are preserved by uniqueness whenever the restrictions respect them. Each axis is stationary in angle. Define
$$
 \begin{gathered}
 b_i=\int w_i^2\,d\mu\ (i\le k),\quad b_j=c_o=\int w_j^2\,d\mu\ (j>k),\quad
 M=(d-k)c_o,\quad n_o=M/k,\quad B=\sum_i b_i,\quad L=B+M,\\
 X_i=b_i+p_i,\quad d_i=X_i-a_i,\quad S=L+\sum_i p_i,\quad
 l=2(A-S),\quad Z_i=b_i+g(p_i-a_i),\quad \alpha_i=(a_i-p_i)b_i .
 \end{gathered} \tag{12}
$$
Use $d_j=c_o$ off span. Put $V(u)=\int J_4(u\cdot w)d\mu(w)$, $V_j=\partial_j V$ using the ambient kernel. Diagonal covariance and projection of the gradient in (4) give
$$
 \begin{aligned}
 \mathcal H(u)&=-l/2+\tfrac12\sum_{\rm all} d_j U_j-\sum_i(a_i-p_i)J_4(u_i)+V(u),\\
 \mathcal C(u)&=\sum_i(a_i-p_i)(2J_4(u_i)-u_iJ_4'(u_i))-2V+u\cdot\nabla V,\\
 B_j^{\rm ang}&=-d_j+(a_j-p_j)G(u_j)-V_j/u_j,\qquad
 R_j=B_j^{\rm ang}+d_j+\mathcal C(u),\\
 (\log |z_j|)'&=l-d_j+R_j,\qquad
 (\log |u_j|)'=B_j^{\rm ang}-\sum_{\rm all}U_h B_h^{\rm ang}.
 \end{aligned} \tag{13}
$$
Here $z_j$ is a coordinate of the test row. Omit the teacher term off span. Indeed its coordinate rate is $-2\mathcal H-\partial_j\mathcal H/u_j+u\cdot\nabla\mathcal H$, cancelling the quadratic mean. At zero use the continuous multiplicative equation.

For moving background rows and pole masses use errors $f_i,f_o,f_i^p$ defined by
$$
 b_i'=2b_i(l-d_i+f_i),\quad M'=2M(l-c_o+f_o),\quad
 p_i'=2p_i(l-Z_i+f_i^p). \tag{14}
$$
For motion in this field average $R_j$ with weights $w_j^2d\mu/b_j$, using $f_o$ off span. At a pole $-2\mathcal H(e_i)=l-Z_i-2V(e_i)$, so $f_i^p=-2V(e_i)$. When actual rows are represented by a pole, average their actual half log mass rates with their mass fractions, using the exact pole correction until insertion. Include actual field differences in the errors whenever appropriate. A line waits until its first hit $\sigma_i$, the first $p_i\ge .1$, and is learned for ever afterwards. A missing hit has time infinity. Waiting estimates include the incoming limit at a hit. For jumps we use both sides. A deadline bounds the available waiting duration, also on a truncated interval.

**Reflection estimate.** If all background direction squares are at most $Q_b$, on any unit test
$$
 0\le V_i/u_i\le C\max_{1\le j\le d}\int w_i^2w_j^2\,d\mu+CS e^{-c/Q_b}
 \le C Q_b b_i+CS e^{-c/Q_b},\qquad u\cdot\nabla V\ge4V\ge0. \tag{15}
$$

**Proof.** Condition on moduli and average independent signs. Pairing sign $i$ gives the difference of $J_4'$ at the remaining sum plus and minus $|u_iw_i|$, times $|w_i|/(2|u_i|)$. If both arguments lie in $[-1/2,1/2]$, use $J_4''(v)=O(v^2)$. Averaging gives at most $C w_i^2\sum_{j=1}^d u_j^2 w_j^2$. Otherwise the divided expression is bounded since reflection of $u$ moves it through angle $2\arcsin|u_i|$ and $\arcsin(u\cdot w)$ is a constant minus spherical distance. Write the two arguments in random order as $s+\epsilon t,s-\epsilon t$, where $s$ is the remaining signed sum, $t=|u_iw_i|$ and $\epsilon$ is an independent uniform sign. This leaves the exceptional event unchanged. Each argument has exponential moment at most $\exp(\lambda^2 Q_b/2)$ at parameter $\lambda$ by $\cosh x\le e^{x^2/2}$ and $\sum_{j=1}^d u_j^2 w_j^2\le Q_b$. A union bound gives the exceptional term. The quotient at zero uses the continuous limit by spherical differentiation. Convexity gives the lower sign in the divided estimate. Integrate (5) for the radial inequality. $\square$

This calculation also holds with a projected background. Keep the included coordinates unchanged, putting omitted lengths in orthogonal extra directions in the kernel. Average only the included signs in (15), where their squared lengths need only sum to at most one. For a projected complement keep its true squared length moment $M$ in the mass, and use $c_o=0$ in the rates and in the centred covariance. The true field always includes all teachers and the true mean. In (12) to (14) use $S=\sum p_i+M+\sum b_i$ with just represented moments, adding $2(S-S_f)$ to rate errors. Missing teacher moments are zero inactive components, with no logarithmic equation at zero. Keep omitted directional squares in all length normalizations.

**Ordinary transition lemma.** Allow any fixed horizon $k^U$, $U\ge3$, from reset. Choose

$$
 s=H^5,\qquad J=D H,\qquad \Delta=k^{-6}.
 \tag{16}
$$

Take $D$ sufficiently large after $U$. There are two starting configurations.

1. At a full start use the initial interval above with $x\le k^{U}$ and no poles. Follow the groups through a designated large group, including all earlier groups. If there are later groups, omit their moments and scores from reset, retaining their weights. Require their coordinates on the good set to be bounded by $C x^{3/2}k^{-F}$ through the interval used, $F$ chosen last. By (10) this holds through $FH/a$ before the first omitted date of weight $a$. The omitted mass is $O(k^2x^3k^{-2F})$ after reset and field and divided errors after subtracting later centred teachers are $O(k^2 x^{3/2}k^{-F})$ by (6) and reflection. In this truncated application the horizon used is $O(x)$.

2. **Restart.** There is a possibly empty set of old learned lines, a single arriving group of size $n$ and weight $a$, and possibly later lines of total weight $\tau$. Write $N=na+\tau$. Require $n+\#\{\text{later}\}\ge H^{100}$. The old lines have initial assigned masses $a_i+O(k^{-A_0})$ at chords $\le k^{-A_0}$ from their signed poles. The other labels have a Gaussian mark $q\in\mathbb R^n$ on the new coordinates. With $v=k^{-F}$ the new ratios (coordinate divided by complementary length) are
$$
                    v q_i(1+O(k^{-A_0})).
 \tag{17}
$$
There is a principal class of mass $N+O(k^{-A_0})$ with old projection length $\le k^{-A_0}$, and a bad class of mass $\le k^{-A_0}$ with arbitrary old projection. For each of these classes the initial mass law in $q$, on $|q|\le k^2$, is a constant times standard Gaussian law with pointwise relative error $O(k^{-A_0})$. The same ratio estimate holds on the old assigned labels. Later coordinates have negligible norm, smaller than every inverse power even through the horizon.

On every class including old assignments restrict each waiting block to mark norm at most $k^2$. Outside these classes keep all other labels in the flow without assignments. Those satisfying the later-coordinate bound have initial total mass $\le e^{-c k^4}$. Those without it have mass $\le e^{-c'x^2}$ throughout, with the same bound on the integral of the supremum of their individual masses. Until hit use a horizon $O_F(H+\sqrt k)$.

Here $A_0$ is sufficiently large after $D,U$, and $F$ sufficiently large after $A_0$. The old and new labels and all cuts have the coordinate reflection and within-group permutation symmetries. The complementary direction stays uniform conditional on the other data, by rotations. We use only rotation invariant cuts at restart.

At restart retain as background just the principal class subject to the score and length tests below, on new coordinates only, using $M$ for the entire complementary term in (19) below. Count the bad class among unassigned tails. Use zero background moments on old and later lines in the bookkeeping. In particular use $b_i=0$ on such lines, with no log equation on a zero component. In the lift estimates and the raw Gaussian sums count just the new group at a restart. Old poles are learned from the start, later lines inactive. Only new coordinates participate in the lift tests for assignment. In particular
$$
 M(0)=N(1+O(k^{-A_0/2})),\qquad
 b_i(0)=Nv^2(1+O(k^{-A_0/2}))
$$
by (17), Gaussian fourth moments and the score exclusion. We omit old and later components of retained sources in the background formulas, accounting for the error below. No pole or background replacement is made in the dynamics.

Then the actual field through spherical order two is bounded up to the designated hit. Activation to hit takes at most $C\sqrt k$. At a full start hits occur in date order by $O(x)$, and at restart the new group hits in $O_F(H+\sqrt k)$. With the later centred teachers subtracted, the field norm through order two integrates to $O_U(H)$ on the remaining extension, and

$$
                         E^r\le k^{-V_0}                       \tag{18}
$$

at some deterministic point in the last half of an extension of length $k^{V_0+4}$ for any fixed $V_0>0$ if this much time is available. Choose $U$ before $D$ to fit that duration. The waiting set here consists of the omitted lines. In particular with no such lines the conclusion applies to the actual energy.

**Proof.** We first specify the tests used up to the required hit. At a full start the scores and raw teacher sums below range over the included teachers. At restart apply the background tests just to principal labels on the arriving block, with complementary raw term $M$ instead of $c_o\sum_{j>k}q_j^2$. In either case permanently excluded labels cannot be assigned. Old assignments are already learned and active. Their mass is outside the budget for new assignments.

Use a grid of spacing $\Delta$. The background starts with the
nonexceptional labels with $s_i=q_i^2/2<s$ on all included teachers. At grid
times including zero delete background labels failing
$$
 .8L\le \sum_{i\le k} b_i q_i^2+c_o\sum_{j>k}q_j^2\le1.2L,
 \qquad L=M+\sum b_i,\quad M=(d-k)c_o\ \text{at full start}.
 \tag{19}
$$
Use incoming background moments. Also require the teacher sum alone to be at least
$.8 B$ when $B=\sum b_i\ge H^{40}\max b_i$. All cuts preserve signs
and complementary permutations. Other labels are called tails. Some
tails will be assigned to lines at grid times. Their actual total
masses are $p_i$ and for field calculations we put these masses at
the poles, accounting for the difference as an error. Assignment
is permanent. No row is actually changed. Use $S=L+\sum p_i$ in
the bookkeeping, omitting unassigned tails. Charge also the omitted squares as above. Take $X_i=b_i+p_i$, $d_i=X_i-a_i$,
$Z_i=b_i+g(p_i-a_i)$ as in (12). The actual field uses all the rows in their true directions. With its effect included in the errors, averaging their log rates as in (14) gives
$$
 (\log b_i)'/2=l-d_i+f_i,\quad
 (\log M)'/2=l-c_o+f_o,\quad
 (\log p_i)'/2=l-Z_i+f_i^p .                              \tag{20}
$$
Use logarithmic equations only for positive masses. A zero inactive component stays zero in this calculation.
A line with positive background becomes active at the first time $b_i\ge .25$ and remains designated
active. Assign only on active lines.
Activation and learning both persist. The rule (45) uses a common positive rescaling of the direction and division by the square roots of the moments, specified below. At a grid time count continuous contacts on the incoming side, including activation at that instant. Make all eligible incoming assignments together by (45) below, then delete using the incoming tests. A hit by injection starts its learned interval with the outgoing pole. A downward background jump cannot activate a line. The assignment rule is invariant under the same symmetries as the cuts, and ties for largest modulus never qualify. The chord to a signed axis is the Euclidean distance of the direction to that unit vector.

Here are the continuation tests. They are imposed up to first contact,
including incoming limits. Grid changes are justified below.
* The sum of past incoming assignment masses plus present unassigned
  tail mass is at most $e^{-10J}$. Assigned chords to signed poles
  are at most $e^{-J/2}$. Total background deleted mass and cumulative
  absolute log loss per background moment **at grid cuts** are at most
  $e^{-20J}$ (start the counters after the initial score restriction).
* $L\ge H^{98}$. The absolute errors in (20) and in individual background
  half log-square coordinate rates relative to $l-d_i$ or $l-c_o$
  are $\le H^{-10}$ and have integral at most $H^{-10}$ **separately**
  for each coordinate, using the supremum over current background labels
  for that coordinate. For individual rates use the log of the coordinate modulus, or of complementary length for a projected complement. All tests on background coordinates refer only to represented components.
* On every line up to hit,
$$
                  \int b_i/L\le H^{-25}.                         \tag{21}
$$

The $L$ floor and the waiting clock tests end at the required hit. At restart test also that retained old projections and chords of initial old assignments are $\le k^{-A_0/2}$. The grid assignment rule will use the lift defined below. All powers in polynomial growth estimates on the tested intervals are independent of $D,A_0,F$.

### Moment estimates

At restart complementary terms can be evaluated on the lifted meridian using just teacher dot products. The value error is $O(k/\sqrt{d-k})$ and the gradient error $O(k(d-k)^{-1/4})$ by the following estimate. The omitted complementary dot product has mean absolute value at most $1/\sqrt{d-k}$ by uniform orientation. Use the Lipschitz bound on $J$, the square root modulus of arcsine and the zero average of the omitted direction when its dot product is dropped.

For divided teacher derivatives the same negligible conclusion follows, for example by interpolation. The spherical gradient difference is uniformly $O(k(d-k)^{-1/4})$ and has Lipschitz first derivative $O(k)$ by (6) using orthogonal extra directions. Taking geodesic differences at step $(d-k)^{-1/8}$ bounds its derivative by $O(k(d-k)^{-1/8})$. Divide by a small coordinate by integrating the spherical derivative difference from its zero on the corresponding equator.

For the radial term use that $v\arcsin v$ is Lipschitz in angle. The complementary divided ambient derivative is $O(k/\sqrt{d-k})$ by the sign pairing in (8). Thus in the projected bookkeeping we use $c_o=0$ in rates, retaining $M$ in total mass. Moving omitted small background components to orthogonal extra directions changes the spherical field and divided rates by $O(k^{1-A_0/2})$ by the same reflection argument and (6).

These changes, the small omitted background mass in $S$, the assigned chord errors and the unassigned mass cost at most $k^{-D/3}$ in rates if $A_0$ is sufficiently large. On old poles use the actual assigned average as in (14). In (15) for projected sources use the signs of the new components only, lifting the source and test with orthogonal extra coordinates. The proof by conditioning on signs is identical since $\sum u_i^2\le1$. For the retained individual rates of the complementary length use (13) with no own nonlinear term.

Put
$$
 Q=l^2/2+\sum_i[d_i^2+(g-1)(p_i-a_i)^2]+M c_o,\qquad
 W_0=\sum_i[b_i(l-d_i)^2+p_i(l-Z_i)^2]+M(l-c_o)^2. \tag{22}
$$
The partials of $Q$ in $b_i,p_i,M$ are $2(d_i-l),2(Z_i-l),2(c_o-l)$.
In the estimate
$Q'\le-2W_0+2\sum v f_v^2$ sum over the pairs $(v,f_v)=(b_i,f_i), (p_i,f_i^p), (M,f_o)$, counting the last once.
Both starts have $Q=O(k)$ and $|l|=O(1)$ initially by their mass and moment laws. First stop at $Q\le C_{\rm en} k$ with twice an initial upper bound.
Then $S=A+O(\sqrt k)$, $\sum X_i^2\le Ck$ and
$$
 l'/4=-Sl+\sum (b_i d_i+p_i Z_i)+Mc_o-\sum v f_v . \tag{23}
$$
The forcing is $O(k)$ already by the pointwise tests, so damping and the total jumps give $|l|\le C$. Both rates are negative for large $X_i$, proving $X_i\le C$ even allowing the total injections. Now $\int\sum v f_v^2\le CkH^{-20}$ by the separate bounds, counting $M$ once with $M\le Ck$. A jump of mass variation $j$ costs $C\sqrt k\,j+Cj^2$ in $Q$. This improves the stop and gives $\int W_0\le Ck$.

On $l\le-h$, $W_0/k$ has a uniform positive lower bound. Otherwise take a sequence tending to zero, extracting a limit of $l$ and a weak limit of the empirical laws of $(a_i,b_i,p_i)$ on their compact box. The complementary term forces $M/k\to0$, hence $\mathbb E(X_i-a_i)\to0$ in empirical mean by mass balance. The limiting nonnegative teacher integrand vanishes on the support. With only background present $X_i=a_i+l$ there, with only pole present $X_i=a_i+l/g$, and both positive would require $b_i=l<0$. Even at zero mass the deficit is at least one. Thus the mean deficit is at least $\min(1,h/g)$, a contradiction. Thus $|\{l<-h\}|\le C_h$.

Off bounded bad time use $l\ge-1/8$. Before activation the log speed of $b_i$ exceeds one there. Bounded rates elsewhere and the deletion budget give $b_i(u)\le Cb_i(v)e^{-(v-u)}$ for preactivation $u\le v$. Thus $\int_{\rm preactivation} b_i\le C$ and positive components activate within $O(1+|\log b_i(0)|)$ if time permits. Below $.25$ on active waiting excursions subtract at most another $.1$ in the half rate. Both component rates have the same positive margin when $X_i\le .25$. Thus bounded bad time and log jumps give both active floors. For $0<p_i\le .1$,
$(\log(p_i/b_i))'=2\delta(a_i-p_i)+2(f_i^p-f_i)\ge c$ and jumps help. Integrate backwards using the waiting floor at the terminal point and the upper bound earlier. On learned excursions below $.1$ the initial ratio is bounded below, giving the pole floor from $X_i$. In particular $\int_{\rm waiting}p_i\le C$ and $b_i\ge c$ on active waiting intervals. Initial old poles use $p_i=X_i$ directly.

For learned lines with positive background set $w_i=b_i p_i^{-1/g}$. Subtract (20) to get
$(\log w_i)'=2\theta(l-b_i)+2(f_i-f_i^p/g)$.
On any learned interval $[v,t]$ put $\mathfrak r(u)=(M(u)/M(v))^\theta$.
Then
$$
 b_i(t)\asymp{\mathfrak r(t)\over 1/b_i(v)+\int_v^t \mathfrak r},\qquad
 \int_v^t b_i\le C\log(1+C b_i(v)\int_v^t \mathfrak r).
 \tag{24}
$$

Indeed take $F_i(v)=1$ and
$d\log F_i=2(\theta l+f_i-f_i^p/g)\,dt+d_{\rm jump}\log w_i$.
Equation (20) gives $F_i\asymp \mathfrak r$ since $\int c_o\le Ck(k^U)/(d-k)$, the separate error integrals are small and pole log jumps cost at most injections divided by the floor. The ratio $F_i/w_i$ is continuous at jumps and satisfies
$$
 F_i(t)/w_i(t)=1/w_i(v)+2\theta\int_v^t F_i p_i^{1/g}. \tag{25}
$$
Use $p_i^{1/g}\asymp1$ and integrate the resulting upper bound to obtain (24).

For $n_{\rm in}$ the number of inactive lines we claim
$$
 n_{\rm in}(t)\le C_U H L(t). \tag{26}
$$

Work backwards while $M(u)\le K_{\rm rev} M(t)$ on $[v,t]$, $K_{\rm rev}$ a large fixed
constant. For a positive background on a line learned by $t$, start (24) at $v$ or the hit,
whichever is later, calling this point $v_i$.
Divide (25) by the terminal multiplier, comparing each earlier multiplier directly with that one. This gives
$b_i(v_i)/b_i(t)\le C K_{\rm rev}^\theta[1+(t-v)b_i(v_i)]$.
If
$C K_{\rm rev}^\theta(t-v)b_i(t)\le1/2$, the reciprocal formula, multiplied
out, gives $b_i(v_i)\le C K_{\rm rev}^\theta b_i(t)$ by absorption.
Otherwise the ratio is at most $C K_{\rm rev}^\theta(1+t)$ by the same
formula and the upper bound on $b_i(v_i)$. At intervening hits
$b_i(v)\le C b_i(v_i)$ by the hit floor. Active waiting lines at $t$
have ratio $\le C$. Consequently summing over active positive backgrounds at $t$,
$$
 \sum \log (b_i(v)/b_i(t))
 \le Ck+\theta k\log K_{\rm rev}+C_{\rm rev}(t-v)L(t)H .                            \tag{27}
$$
Indeed the second case has at most $C K_{\rm rev}^\theta(t-v)L(t)$
indices by summing $b_i(t)$, and each costs at most an additional
$\log(1+t)$. The constant in $Ck$ is independent of $K_{\rm rev}$. Here $\log(1+t)\le C_U H$. On initial old lines replace the log ratio by
$$
 \int_v^t2(d_i-l)=-2\theta\int_v^t l+g^{-1}\log(p_i(v)/p_i(t))+O(1)
 \le\theta\log(M(v)/M(t))+C
$$
by (20). Thus these lines use only their own share of the first two terms in (27). Zero inactive lines have the same negative integrated bound as positive inactive ones.

For inactive lines at $t$, $\int_v^t(d_i-l)\le-c(t-v)+C$ by the bad time estimate. For positive active backgrounds use
(20) and (27). In fact their integrals of $2(d_i-l)$ equal
$\log(b_i(v)/b_i(t))$ up to twice the integrated errors and
the log jumps. Summing and using
$2\sum(d_i-l)=-2M-(2k+1)l$, put $R_M=2\int_v^t(f_o-c_o)+\sum\Delta\log M$. Then
$$
 (k+1/2)\log(M(v)/M(t))
 =2\int_v^t M+\sum_i\int_v^t2(d_i-l)-(k+1/2)R_M . \tag{28}
$$
Consequently
$$
 (k+1/2)\log(M(v)/M(t))
 \le Ck+\theta k\log K_{\rm rev}+(C_{\rm rev} H L(t)-c n_{\rm in}(t))(t-v).                  \tag{29}
$$
Here $C_{\rm rev}$ may depend on $K_{\rm rev}$. We used $2\int M\le 2K_{\rm rev} M(t)(t-v)$, and errors in the log of $M$
cost $O(k)$. Choose $K_{\rm rev}$ so $(1-\theta)\log K_{\rm rev}>C+3$.

Failure of (26) makes the time term nonpositive. This precludes backward contact even at a reverse jump of log size $o(1)$. Then $M(0)\le K_{\rm rev} M(t)$, impossible since failure implies $L(t)\ll k$ at full start or $L(t)\ll N$ at restart where $n_{\rm in}\le N$.

For horizon $T_{\max}=k^U$ use the same identity and the old pole formula above. Below $k/(1+T_{\max})$ start at its last downward crossing $v$. Then $M(v)\ge e^{-o(1)}k/(1+T_{\max})$ and $\int_v^t M\le k$. From hit in (24), using $M\le Ck$ throughout, every positive active background at $t$ satisfies
$b_i(t)\ge c(M(t)/(Ck))^\theta/(1+T_{\max})$, also true while waiting by the floor. Each active log ratio is thus at most $C+\log(1+T_{\max})+\theta\log(Ck/M(t))$. Use (28) with these bounds and the inactive estimate. Since $\log(1+T_{\max})=O(H)$ this gives $(1-\theta)\log(k/M(t))\le CH$. Hence $M\ge k^{-C}$.
In particular all positive active $b_i$ are polynomially bounded below, and
(24) gives $\int_{\rm learned} b_i\le CH$. For any set learned by
$v$, $\int_v^{T_{\max}}\max_{\rm set} b_i\le CH$ on available time, since
the same upper formula in (24) with initial value $C$ bounds all of
them at once.

For any subinterval $[v,t]$ let
$I_v$ be the set already active at $v$. We prove, with the
first three integrals over that interval,
$$
 \int |l|+\int\max_{i\in I_v}(d_i)_-
 +\int\max_i(p_i-a_i)_+\le CH,\qquad
 \int_{\rm learned}|a_i-p_i|\le CH.                             \tag{30}
$$

Adding (20) gives the signed equation
$$
 d_i'/2=X_i l-(b_i+gp_i)d_i+\delta p_i b_i+b_i f_i+p_i f_i^p . \tag{31}
$$
On active lines write
$h_i=1$ before hit, $g$ thereafter. Then
$$
 d_i'=2X_i(l-h_i d_i)+\mathfrak e_i,\qquad \sum_i\int |\mathfrak e_i|\le CkH.          \tag{32}
$$
Apart from the rate errors with their masses, $\mathfrak e_i/2$ equals $\delta p_i(a_i-p_i)$ before hit and $\delta b_i(d_i+p_i)$ afterwards, since $gX_i-(b_i+gp_i)=\delta b_i$. Its modulus after hit is at most $Cb_i$. This proves (32) by the preceding integral bounds. Inactive $b_i$ have total variation $O(k)$
in sum by their preactivation integrals. First,
$\int M|l|\le CkH$. Differentiate
$\sum_{\rm active}(d_i)_++l_+/2$.
When $l\le0$ the derivative is bounded above by the absolute errors.
When $l>0$ rewrite it as
$\sum_{\rm active}(d_i)_-+\sum_{\rm inactive}(a_i-b_i)-M$.
The negative parts have nonpositive main derivative, giving the
additional $-2Ml$ up to the errors of (20) for $M$ and inactive
variation. Activation adds no positive part and ordinary jumps cost
bounded total variation. More explicitly, writing $Y_+$ for the differentiated quantity,
$$
 Y_+'\le\sum_{\rm active}|\mathfrak e_i|+\sum_{\rm inactive}|b_i'|
             +2M(c_o+|f_o|)-2M l_+ . \tag{33}
$$
This holds almost everywhere, including level sets. Hence $\int M l_+\le CkH$. Integrating the signed $M$ equation gives $|\int Ml|\le Ck$, and so $\int M|l|+\operatorname{Var}M\le CkH$.

Until there are at least $c_{\rm act} k$ active lines for small fixed $c_{\rm act}$,
$M\ge ck$ by the mass bound, $S=A+O(1)$ and the inactive upper bound.
On the remaining interval we show
$$
 \int |l-\lambda_{\rm bal}|\le CH,\qquad
 \lambda_{\rm bal}={\sum_{\rm inactive}(a_i-b_i)-M\over
                       1/2+\sum_{\rm active}1/h_i}.               \tag{34}
$$
Here $|\lambda_{\rm bal}|\le C$ and its total variation is $O(H)$ by the
numerator variation $O(kH)$ and denominator variation $O(k)$, counting tied changes separately. Put $x_0=(l-\lambda_{\rm bal})/2$ and $x_i=d_i-\lambda_{\rm bal}/h_i$ on active leaves and zero elsewhere. The deviations sum to zero. On each open interval between changes,
$$
 x_i'=4X_i x_0-2X_i h_i x_i+\mathfrak e_i-(\lambda_{\rm bal}/h_i)',\qquad x_0'=-\sum_i x_i'. \tag{35}
$$
The homogeneous equations transport signed mass on a star, from the centre to leaf $i$ at rate $4X_i$ and back at rate $2X_i h_i$. The forcing has zero sum and total variation in sum norm $O(kH)$ by (32), counting $O(k\operatorname{Var}\lambda_{\rm bal}+k)$ for centring. Insert each new leaf with zero homogeneous mass, charging its initial deviation and the compensating central change together, and include all jumps.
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
forcing, giving (34) upon integration.

Let $N_{\rm in}=\sum_{\rm inactive} a_i$, a decreasing step function.
On $M\ge N_{\rm in}$, $\lambda_{\rm bal}\le0$, and on $M<N_{\rm in}$, $(\lambda_{\rm bal})_-\le C\sum_{\rm inactive}b_i/k$. Before the first $c_{\rm act}k$ activations use the bound for $M|l|$ with $M\ge ck$.
Thus $\int_{M\ge N_{\rm in}} l_+\le CH$. On $M<N_{\rm in}$, the integral of $l_-$
is at most $CH$ by (34) and the inactive integrals, including the
early part handled with $M\ge ck$. On this latter set the signed
integral of $l$ is bounded above by $CH$ using (20) and
$\log\min(M,\max(N_{\rm in},k^{-C'}))$ with the floor below $\inf M$.
Indeed its variation from the moving threshold at jumps costs at
most the total log decrease of the floored threshold, $O(H)$,
and $M$ jumps have negligible log cost. Equality intervals have
zero derivative there. This gives $\int l_+\le CH$, and the signed
log $M$ equation gives $\int |l|\le CH$.
Here off jumps the truncated log derivative equals $\mathbf1_{M<N_{\rm in}}(\log M)'$ almost everywhere, and both endpoints have modulus $O(H)$.

Until the designated hit at least $H^{100}$ lines are inactive or active waiting. At restart this includes later lines. At full start assume order until a possible first violation. Thus (26) and the waiting floor give $L\gtrsim H^{99}$, also on the incoming side at hit. On surviving full-start labels $z_j^2=(1+O(H^{-10}))b_j q_j^2$ on represented components by subtracting (20) from the log rates and including jumps. The initial score exclusion costs $O(k(1+s)e^{-s})$ in relative moments. Hence $r\asymp L$ by (19), with bounded log speeds between cuts. At restart the same subtraction and (17) give on principal survivors

$$
 r u_i^2/r(0)=(1+O(H^{-10})) b_i q_i^2/N,\quad
 r |u_o|^2/r(0)=(1+O(H^{-10})) M/N .
$$

Thus $r/r(0)\asymp L/N$, and the initial mass law contributes $N$ cancelling the extra denominator in mixed moments. In particular the following estimates apply in both cases.

Write $b_{\rm peak}=\max(\max b_i,c_o)$. With
$U_i=u_i^2$ the diffuse fourth-order field satisfies
$$
 0\le V_i/u_i\le C b_i b_{\rm peak}/L+k^{-D/4},\qquad
 |V|+|u\cdot\nabla V|\le C\sum_{\rm all} U_i b_i/L+k^{-D/4}.       \tag{36}
$$
Use (15) and the coordinate comparison, (19), with the bounded
Gaussian mixed fourth moments to bound $\int w_i^2w_j^2d\mu$
by $C b_i b_j/L$. Indeed the mixed moment is the integral of $z_i^2z_j^2/|z|^2$ over retained labels, and $\mathbb E q_i^2q_j^2\le3$. The maximum diffuse square is $O(s/L)$
(the complementary bound is $O(k(\log d)^3/(d L))$), so the
exponential remainder is negligible. Nonnegativity follows by
pairing signs. Replacing assigned directions with poles and
discarding unassigned mass costs $O(k e^{-J/2}+e^{-10J})$
in spherical $C^2$ by (6).
For the ambient derivative divided by a component the same order
holds. In fact the spherical derivative component vanishes on the
corresponding equator by reflection, so use its Lipschitz bound
for the difference field. The radial derivative difference is
$O(k e^{-J/2}+e^{-10J})$ by Lipschitz continuity of
$v\arcsin v$ in angle for the ambient extension of (4).
Evaluating a true assigned rate on its axis costs at most $Ck e^{-J/2}$ by the global gradient bound. In particular $f_i^p=-2V(e_i)+O(k^{-D/4})$.

On the background $U_i\le Cs b_i/L$ for teachers, so $\sum_i U_i^2\le Cs^2\sum_i b_i^2/L^2$. The common correction $\mathcal C(u)$ in (13), and hence its average in (20), has modulus at most
$$
 C s^2\,{\sum_{\rm all} b_i^2\over L^2}+O(k^{-D/4})               \tag{37}
$$
using (36), (19), and absorbing the exponentially small complementary
contributions in the remainder. For the own teacher term the
individual bound is $Cs b_i/L$ and the averaged bound $C b_i/L$.
By (21), (24), (26), each $\int b_i/L\le 2H^{-25}$.
Also
$$
              \int\sum_{\rm all} b_i^2/L^2=O(H^{-23}).            \tag{38}
$$
Indeed on $W\le L\le 2W$ start at the first such time (or a limiting
endpoint). There are at most $CHW$ unhit lines by (26) and the
active waiting floor. Their integrated contribution is at most
$CHW\cdot 2H^{-25} C/W$. For the previously learned use
$\sum b_i^2/L^2\le\max_{\rm old} b_i/W$ for their part and (24).
The complementary copies have total squared moments $M^2/(d-k)$. Summing over $O(H)$ dyadic ranges using $W\gtrsim H^{98}$ gives (38). Thus the common term costs $O(H^{-13})$ in integral, the own term $O(H^{-20})$ and the divided background derivative $O(H^{-25})$. Pointwise even $Cs^2/L=O(H^{-88})$.
These estimates strictly improve both rate tests (including the
complement) and their integrals.

For the negative deviation estimate on a fixed set already active
at an interval start, there is a further point. The maximum over
that set of $b_i/L$ need not integrate to a small quantity by
separate bounds alone. While any of those lines still waits,
use the **last** one to hit (or a survivor), with $b_i\ge c$,
to bound $\int 1/L\le C H^{-25}$ up to that time. Thereafter
use (24) for the entire set.
For this fixed set (37) and (38) therefore control the integral of the maximum error, including the own terms. In (31) discard the nonnegative source to bound the negative part by an exponential convolution with $C(|l|+\max_{\rm set}|f|)$ and deletions, since $2(b_i+gp_i)\ge c$. Take the maximum under this common majorant. For $(p_i-a_i)_+$ the damping on its positive set is at least $2g$ and $-b_i-2V(e_i)\le0$, leaving $Cl_+$, negligible errors and injections. The initial maxima cost $O(1)$. Finally integrate $|a_i-p_i|\le b_i+(d_i)_-+(p_i-a_i)_+$ from each hit. This proves (30). The restriction to $I_v$ matters since each new activation can bring an order-one negative deviation.

We also need forward bounds from a time $v$ with $L(v)\le W$. On every available suffix the same proof gives

$$
 \int_v^u l\le C+ C H W(u-v)/k.                                  \tag{39}
$$

Use the mass identity. On each already active line integrate $d_i=l-
(\log b_i)'/2+f_i$ until hit and
$d_i=l/g+\theta b_i-(\log p_i)'/(2g)+f_i^p/g$
after hit. The endpoint log costs on the respective intervals are
bounded by the floors. Inactive-at-start lines cost at most
$C H W(u-v)$ in the mass balance.
With $I_v$ the initially active set and $D_I=1/2+\sum_{i\in I_v}1/h_i$, this gives on every later subinterval $[z,u]$ with the original set
$$
 \int_z^u D_I l\le Ck+CHW(u-z)-\int_z^u M, \tag{40}
$$
dropping $-\theta\int\sum_{i\in I_v,\ \sigma_i\le t} b_i$. If $HW$ is sufficiently small compared with $k$, $1/D_I$ is nondecreasing and $O(1/k)$. Multiply the full interval estimate by $1/D_I(v)$ and integrate the suffix estimates against $d(1/D_I)$. This gives (39), also on later subintervals.
Otherwise use bounded $l$. By (24), old learned
moments then stay $\le C b_i(v)$ for duration $k/(HW)$.
Other lines number $\le CHW$ and $M$ grows by at most a constant factor.
In particular
$$
 L(u)\le C H W\quad(0\le u-v\le k/(H W)).
 \tag{41}
$$

For retained old projections at restart, (13) on an old coordinate has angular coefficient bounded in modulus by $C|p_i-a_i|+O(k^{-D/4})$ since the projected background has no such coordinate. Its difference from the complementary coefficient has integral in absolute value $\le C_U H$ by the pole equation, the floor, and $\int |l|\le C_U H$ (use the exponentially damped equation for $p_i-a_i$). The ratio to complementary length thus grows by at most $k^{C_U}$.

This improves the retained projection test. For a label initially assigned to an old line the same bound holds between any two old coordinates and the complement. To compare a new coordinate to the dominant old coordinate use its initial bound $2v |q_i| k^{-A_0}$ from (17). Its linear rate relative to the old coordinate, integrated from zero, is at most
$$
                \tfrac12\log (b_i(t)/b_i(0))+C_U H
$$
by (13), (14), (36) to (38) and the old bound. The additional own term costs at most $C\int u_i^2$ and is negligible under the chord test. The square root ratio is $\le C/v$, so summing over coordinates still improves the chord test. This also proves both improvements on the extension once the corresponding integral bounds there are used.

### Individual clocks

For every nonexceptional label, whether retained or not, lift its
direction using
$$
 Z^2=\sum_{i\le k} b_i y_i^2+M y_o^2,\quad
 u_i=\sqrt{b_i} y_i/Z,\quad |u_o|=\sqrt M y_o/Z . \tag{42}
$$
Here $u_o$ denotes the complementary block. Lift only represented background axes in the teacher sum and the individual $y_i$ equations. Whenever some teacher coordinates are omitted, sum only over represented background axes in (42) and add $|Zu_{\rm omitted}|^2$ to the right of the formula for $Z^2$. At full start use $Z(0)=|z(0)|$ in
reset coordinates. Then $|y_i(0)|=(1+o(H^{-20}))|q_i|$,
$y_o(0)=1+o(H^{-20})$. Use continuous $Z$ at cuts, rescaling
the moduli by the square root of the incoming to outgoing moment ratio. The complementary estimate uses $\sum_{j>k}q_j^2/(d-k)=1+O(d^{-1/4}+k(\log d)^3/d)$. Choose $Z'/Z=l+\sum_{\rm all}U_j(B_j^{\rm ang}+\delta_j^{\rm ang})$, where $\delta_j^{\rm ang}$ is the negative divided ambient derivative of the field difference on the included coordinates, of size $O(k^{-D/4})$ by the equator estimate following (36). On omitted coordinates in this sum use the true negative divided derivative for $B_j^{\rm ang}+\delta_j^{\rm ang}$, including all missing teachers. Their terms in the radial cancellation for (43) cost at most $Ck|u_{\rm later}|^2$ for the later teachers. Old coordinates at restart use the represented pole terms. Then
$$
 (\log|y_i|)'=(a_i-p_i)G(u_i)+\epsilon_i,\qquad
 (\log y_o)'=\epsilon_o,\qquad
 (\log(|z|/Z))'=\mathcal C(u)+O(k^{-D/4}).                                \tag{43}
$$

Subtract (20) from the lifted angular equation in (13), and subtract the chosen log rate of $Z$ from the radial rate.
The errors are $\epsilon_i=-V_i/u_i-f_i+O(k^{-D/4})$ and the analogous
average $\epsilon_o$ on the complement with weights $U_j/|u_o|^2$, so by (36) to (38) each has
absolute integral $O(H^{-10})$. All formulas for zero coordinates
use the multiplicative solution. Consequently at full start
$$
 |y_i(t)|\ge k^{-C}|y_i(v)|\ (t\ge v),\quad
 y_o=1+O(H^{-10}),\qquad Z^2\gtrsim M\ge k^{-C}.                    \tag{44}
$$

The lower factor follows by (30) and is $1+O(H^{-10})$ while waiting. The upper factor on learned intervals is polynomial by (30). At restart include additional terms

$$
 Z^2=M y_o^2+\sum_{\rm new} b_i y_i^2+|Y_{\rm old}|^2+
 |Y_{\rm later}|^2.
$$
Use $Z(0)=\sqrt{M(0)}$, $Y_j=Zu_j$ on the additional components and take $Z'/Z$ as above. Thus with $h_0=|u_o(0)|$,
$$
 y_o(0)=h_0,\qquad |y_i(0)|=(1+O(k^{-A_0/3}))h_0|q_i|.
$$
Now (43) holds for the new and complementary terms, and $|Y_{\rm old}|$ changes by factors between $k^{-C_U}$ and $k^{C_U}$ by the old coefficient bound. Later terms are negligible relative to $Z$ by hypothesis. Thus $Z\ge k^{-C_U}$, by $M$ and $y_o$ if $h_0\ge1/2$, otherwise by $Y_{\rm old}$. In the latter case the old norm is bounded below initially by (17). Also $Z\ge (1-o(1))\sqrt M h_0$ in every case. The factor $h_0$ in initial moduli only helps in the upper estimates for reaching a large lift.

For the preactivation bound use $Z\ge k^{-C_U}$, $|q_i|\le k^2$ at restart, or $|q_i|\le x^{3/2}\le k^{3U/2}$ at full start. Until $b_i=k^{-C_{\rm pre}}$, testing $|y_i|\le2|y_i(0)|$ in (43) gives a nonlinear log increase at most $C k^{U+C_U-C_{\rm pre}}\max q_i^2$ by the polynomial lower bound on $Z$. Choose $C_{\rm pre}$ to make this $o(1)$, then use bounded speeds and the preactivation estimate for the last $O_U(H)$ units. Thus preactivation moduli are at most $k^{C_U}$ independently of $F$.

At each grid time assign an unassigned nonexceptional tail on
an active line $i$ if
$$
 |y_i|\ge e^J,\qquad |y_i|\ge e^J\max(1,\max_{j\ne i}|y_j|).
 \tag{45}
$$
Use the teacher indices in the maximum. Test all assignments on incoming values, then rescale the lift at the cut. Such an assignment stays within chord $e^{-.8J}$.
Indeed the dominant coordinate loses at most a polynomial factor,
and every initially smaller ratio stays below $e^{-.9J}$ by
a first-contact argument. While below this level its teacher
square is at most $k^C e^{-1.8J}$ by the active floor, so its
lifted modulus grows by at most $1+o(1)$ by (43). The complement
satisfies (44). This proves the chord improvement.
These inequalities remain valid for assignments on learned lines.

At restart the assignment maximum ranges only over arriving lines. Extra old components cost at most $k^{C_U}e^{-J}$ in chord. Later ratios are negligible. Take $D$ more than a hundred times the polynomial loss exponents. The cubic comparison uses only $k^{U+C_U}e^{-1.8J}=o(1)$.

**Deadline.** Fix a small $\xi>0$. Define
$$
 \mathcal T_i(v)=\int_{\text{active waiting up to }v}
                       (a_i-p_i)b_i/L . \tag{46}
$$
For each integer $H^5\le j\le k$ and any line still waiting
up to $t\ge v$, we have
$$
 \mathcal T_i(v)>(1+\xi)3/(2j)
 \quad\Longrightarrow\quad
 4\beta a_i(t-v)\le j+O_\xi(H^4).                                 \tag{47}
$$

Use incoming values at a hit. Consider
labels with $s_i\in[j,j+1]$, all other scores $\le10H$,
nonexceptional, and transverse weighted sum
$M+\sum_{h\ne i} b_h q_h^2=(1\pm\epsilon)L$ throughout the prefix.
Their probability is $\ge e^{-j-O(H)}$ with $\epsilon$ arbitrarily
small fixed. Indeed the moments on this continuum path are deterministic.
For $0\le b_h\le C$ and small fixed signed $\tau$,
$$
 \log\mathbb E\exp\{\tau\sum_{h\ne i} b_h(q_h^2-1)\}
 \le C\tau^2\sum_{h\ne i} b_h^2\le C'\tau^2 L \tag{48}
$$
by expanding $-\tau b_h-\tfrac12\log(1-2\tau b_h)$. Thus the failure probability at half tolerance is $\le2e^{-c_\epsilon L}$, since the omitted mean is bounded. Use both sides of $O(k^{U+7})$ grid points and interpolate positive sums by $e^{O(\Delta)}$. Conditional on the bin the other score restrictions fail with probability at most $Ck e^{-10H}$. The designated square is at most $2(k+1)=o((\log d)^3)$ and the squared norm tolerance is $d^{3/4}$, so the exceptional set also has conditional probability $o(1)$.

At restart use principal labels only. The block bound $k^2$ is automatic on these bins with the other scores restricted, and the relative density and $N\ge1$ give the same lower bound in initial mass. The extra old term in the transverse lift is $O(k^{C_U-A_0})$ in modulus. Integrate the score density $e^{-s_i}/\sqrt{\pi s_i}$ to get the claimed probability.

The transverse lift sum $Z_{-i}^2=Z^2-b_i y_i^2$ is
$(1\pm 2\epsilon)L$. In fact as long as it exceeds $L/2$, the
integrated nonlinear log changes on each transverse coordinate
are $O(H\int b_h/L)=o(1)$ by testing twice the initial modulus
and using (21), (24), (26). This closes the lower test.
For the designated coordinate put $U_i=u_i^2$. Directly from (43),
$$
 (3/y_i^2)'=-(a_i-p_i){b_i\over Z^2}{6G(u_i)\over U_i}
                          -2\epsilon_i(3/y_i^2).                 \tag{49}
$$
The formula follows by differentiating $3/y_i^2$ and using
$U_i=b_i y_i^2/Z^2$. The linear integrating factor including jumps differs from one
by $O(H^{-10})$. By (5), $6G/U_i\ge1$ and equals $1+O(U_i)$.
Start at activation if already at or above the small fixed square $\rho$. Otherwise up to the first subsequent crossing, $Z^2\le (1+2\epsilon)L/(1-\rho)$, so after removing the linear term the decrement is at least $(1-o(1))(1-\rho)/(1+2\epsilon)$ times the clock increment. Choose this coefficient above $1/(1+\xi)$. During inactivity the adjusted reciprocal can only decrease from its initial value at most $(1+o(1))3/(2j)$. Thus crossing is forced by $v$.

At that crossing let $W=L$. Then $y_i^2\ge c_\rho W$ and
subsequently $Z_{-i}^2\le C H^4 W$ for the next $C_\rho H^4$
units if $W\ge k/H^4$, by the global bound. If $W<k/H^4$
use instead $C H W$ for the next $C_\rho H^2$ units by (41).
Until $y_i^2$ exceeds a sufficiently large constant times the
respective upper bound, (49) has decrement at least a constant
divided by that upper bound by the active floor. Thus it exceeds
this level in $O_\rho(H^4)$ or $O_\rho(H)$ respectively, with
constants chosen to leave another $C J$ units in the same interval.
It then has $U_i\ge1/2$ and grows in modulus at a fixed positive
log speed up to the integrable error, so (45) holds at a grid
time in this extra duration. There can be no earlier assignment
elsewhere since transverse moduli remain small. These labels
were tails from the start.

Their mass per label at assignment while waiting is at least
$e^{-C(J+H)}$.
At the preceding eligible grid point the assignment test must have failed, and transverse moduli are $O(\sqrt H)$. For a recent activation use the polynomial preactivation bound instead. Bounded speeds and log jumps therefore give $\log|y_i|\le C(J+H)$ up to assignment, so $\int U_i\le C(J+H)$ by (43) and $G(u_i)\ge U_i/6$. By (15), $u\cdot\nabla V-2V\ge2V\ge0$. Hence $\mathcal C(u)\ge-C\sum_i U_i^2$ by (5) and (13). The transverse fourth powers integrate to $O(H^2 H^{-23})$ by (38). Use $|z(0)|/Z(0)=1$ at full start or measure gain relative to initial mass with $Z(0)=\sqrt{M(0)}$ at restart, continuity of $Z$, (43) and (44) for the asserted mass lower bound. After assignment the squared mass gains
$4\beta a_i$ per unit in logarithm up to integrated $O(1)$
on active waiting intervals. Subtract the $b_i$ log equation
from the rate of this individual assigned row. The difference
of log squared rates is
$2(d_i-Z_i)-4V(e_i)-2f_i+O(k^{-D/4})
=4\beta(a_i-p_i)-4V(e_i)-2f_i+O(k^{-D/4})$ by chord accuracy.
Use the active waiting floor, $\int p_i\le C$ before hit,
(36) and (21).
The endpoint log change of $b_i$ is bounded, the jumps cost $o(1)$ and $\int V(e_i)\le C\int b_i/L+o(1)$. Thus the bin supplies at least $\exp(-j+4\beta a_i(t-v)-O_\xi(H^4+J+H))$ when the travel time is available. Comparing with $S\le Ck$ gives (47). If the time is unavailable
the delay alone suffices.

Taking $j=\lceil H^{30}\rceil$ gives (21) strictly. The inactive
part costs $O(H^{-98})$, the active part up to clock $3/j$
costs $O(1/j)$, and the rest costs $O(j/H^{98})$ by (47).
Taking $j=\lceil\sqrt k\rceil$ forces every active waiting line
to hit within $C\sqrt k$ after activation by $L\le Ck$.

A further consequence used for exceptional projections is the
following. At any time with $L\le W$, all lines **then active**
hit within $o(W)$ if $W\ge H^{98}$, in the sense that their
remaining waiting durations on the available interval have
this bound. For $W\ge k^{.6}$ use the global $\sqrt k$ bound.
Otherwise use (41) with $j=\lceil\sqrt{H W}\rceil$ and the
lower clock speed $c/(HW)$, then (47). The total duration
$O(\sqrt{HW}+H^4)$ fits inside $k/(HW)$ since $H^{3/2}W^{3/2}=o(k)$.

### Mass at first assignment or truncation

Charge each tail at its first assignment, or at the present time if still unassigned. The bound is for the integral of these charges taken at possibly different times. At full start excluded labels cost $e^{-c x^3}$ even with log cost $O(x)$ through the hits. At restart use the two exceptional populations separately. The $k^2$ mark discard costs $e^{-c k^4}$ even with $O_F(H+\sqrt k)$ log gain, and the other population has the assumed persistent bound. These estimates use bounded fields on prefixes by the covariance bound and moment tests. Use the deadline on a provisional interval of the indicated length with sufficiently large constants.

For other labels put
$\mathcal I=\{i:s_i\ge s\}$, $N_q=\sum_{\mathcal I}\lfloor s_i\rfloor$.
Choose small fixed $\epsilon>0$ and large $R_0$. Declare a bad
level $v$ at an integer $v\ge\lceil s/2\rceil$ if somewhere
$L\ge R_0 v$ and
$$
     |M+\sum b_i q_i^2-L|>\epsilon L . \tag{50}
$$
Let $w$ be the maximum of $\lceil s/2\rceil,N_q$ and one plus
the largest bad level (ignore a missing level). For any fixed
small $\zeta>0$, the original probability of full-start tail membership at each value $w$ is at most $e^{-(1-\zeta)w}$. At restart the bound is $Ck e^{-(1-\zeta)w}$ in initial mass for the principal and bad tails together, except for bad labels at the artificial floor for large $k$.
Indeed $\mathbb E e^{(1-\zeta/4)N_q}\le
(1+C_\zeta e^{-\zeta s/4})^k$ by direct integration. Bad-level
probabilities are $\le k^C e^{-c_\epsilon R_0 v}$ by the Gaussian
bound (48) with all teachers included, using a half tolerance and half threshold
on the time grid. Multiplicative changes between grid points
are $1+O(\Delta)$, with both sides of cuts included. Increase
$R_0$ accordingly. Above the artificial floor take the union of $N_q\ge w$ and a bad level at $w-1$. A tail from (19) without a high score fails
even at level $\lceil s\rceil$ since $L\ge H^{98}$ and
$\sum_{j>k}q_j^2/(d-k)=1+o(1)$ on nonexceptional labels.
For the teacher-only cut the extra probability is at most
$k^C e^{-c H^{40}}$ by the same generating function with weights
divided by their maximum, sufficient at the artificial floor.
This proves the stated estimate there for principal and full-start tails. At restart use the Gaussian upper density with an additional factor $Ck$ in mass. The same calculation
for each proposed cut bounds its mass by $Ck e^{-c H^{40}/2}$
and each relative moment loss by $C e^{-c H^{40}/2}$ using the
incoming coordinate comparison and Gaussian fourth moments.
Indeed the relative loss on coordinate $j$ is bounded by $C\mathbb E[q_j^2{\bf1}_{\rm fail}]\le C\sqrt{3\Pr(\rm fail)}$. Sum with the moment weights for the mass and use $-\log(1-x)\le2x$ for small losses. Summing over the grid improves the deletion tests without a factor $d$.

It suffices to bound the log squared-mass gain by $(1-\kappa_A)w$
for some fixed $\kappa_A>0$ before choosing $\zeta<\kappa_A/2$.

Put $W_q=R_0 H^2 w$. The factor $H^2$ allows an $O(H)$
integral of pole excess in the projection estimate below.
Call the interval before the first $L\le W_q$ regular and the
rest the final interval, allowing either to be empty.
Use both sides at jumps. On the regular part the raw weighted
sum is within $\epsilon L$, and every score is $\le 2w$ since $s\le2w$. For $i\in\mathcal I$ we have the sharper $s_i\le w+1$ by the definition of $N_q$.
Define the cutoff as the first $\max_i|y_i|\ge e^J$.
Before it, including its incoming endpoint, $Z\le k^C e^J$.
After it at least one coordinate active at cutoff has
$|y_i|\ge k^{-C}e^J$ by (44) and the preactivation bound.
Every coordinate polynomially bounded at cutoff stays negligible
in direction square ($\le e^{-J}$), by the same first-contact
argument as for (45), comparing with this coordinate. This applies
in particular to all inactive lines then, and to the complement.
More precisely the witness gives $Z^2\ge k^{-C}e^{2J}$. Under a twice-cutoff-modulus test a polynomially bounded competitor has square at most $k^Ce^{-2J}$. Its nonlinear log increase is negligible through the horizon, closing the test. Starting below $e^{J/2}$ gives instead square at most $k^Ce^{-J}\le e^{-.8J}$. While a row is retained, $U_i\le Cs b_i/L$, so (43) limits its log modulus increase to $O(sH^{-25}+H^{-10})$. Hence a retained row cannot reach cutoff.

At restart on the regular part divide the new and complementary moduli by $h_0$, dropping a null set at zero. Use $Z^2/h_0^2$ in lower estimates, dropping the positive extra terms. Thus the regular lower bound below is for this divided quantity. In the threshold calculation use $3h_0^2/y_i^2$, which only improves the terminal upper bound since $h_0\le1$. In upper estimates before cutoff use the undivided $Z$. In particular at restart the waiting contribution to (52) below is bounded directly by $C\int b_1/L\le CH^{-25}$ by equality of the arriving moments and $\sum U_i\le1$, even for tiny $h_0$. Old terms after cutoff cost $O_U(H)$ by the integrated old coefficient bound.

**Before cutoff.** At every endpoint $v$ up to cutoff or earlier charge, we claim
$$
 \left(\log\frac{|z(v)|^2}{|z(0)|^2}\right)_+=o(w). \tag{51}
$$
Indeed $2\log(Z(v)/Z(0))\le C(J+H)=o(w)$, including a possible crossing jump. In (43) the positive part of $\mathcal C(u)$
is bounded by
$$
 C\max_i(p_i-a_i)_++C\sum_{\rm all} U_i b_i/L+O(k^{-D/4}) \tag{52}
$$
since $2J_4(v)-vJ_4'(v)\le0$. The first term integrates to
$O(H)$. On the regular part $Z^2\ge(1-2\epsilon)L$.
Indeed on a lower excursion with $|y_i|\le |y_i(0)|$ the
relative loss in modulus is $O(H^{-10}+H(w+1)/L_{\min})$
where $L_{\min}$ is the running regular minimum. Use (43),
(30) for the pole excess, and $U_i\le C(w+1)/L_{\min}$ under
the test $Z^2\ge L/2$. This improves that test for sufficiently
large $R_0$ and gives the stated precision by the raw sum.
For $i\notin\mathcal I$, (43) and $\int b_i/L\le2H^{-25}$
then give $|y_i|\le2|q_i|$ by the cubic estimate. Their part
of the second term integrates to $o(1)$ by (38). The complement
is negligible. Each counted coordinate while waiting costs
$O(J+H)$ even without the factor $b_i/L$, since (43) bounds
$\int U_i$ until cutoff by the log increase plus errors.
Once learned use $\int b_i/L\le 2H^{-25}$. Since
$|\mathcal I|\le w/(s-1)$ these costs total $o(w)$.

If the final interval occurs, $w\ge c H^{96}$. The previously
learned lines cost at most $CH/H^{98}$ there by the maximum
version of (24). The others number $O(H W_q)$ by (26) and
the waiting floor, so even summing $\int b_i/L$ for each gives
$o(w)$. This proves the claim without any lower projection
bound on the final interval.

**After cutoff.** For the fixed set active at cutoff, (30)
and (13) bound the log gain on any subsequent interval by
$$
 CH+4\int\sum_{i\ {\rm active\ at\ cutoff}}
                        (a_i-p_i)_+ J_4(u_i).                    \tag{53}
$$
Here we integrated $-4\mathcal H$, discarding $-4V$ and favourable quadratic terms. The fixed set remains active at every later left endpoint.
All other squares are negligible. On the final interval after
cutoff use the short duration result following (47) starting
at the small crossing if cutoff preceded it. If cutoff comes
later, we include lines activated since that
crossing. In this case apply (41) and the global bound as follows.
In fact $L\le C H W_q$ **ever after** this crossing.
To see this put $W=W_q$, fix the set already active at
crossing and suppose $HW\le c k$ for sufficiently small fixed
$c$ (otherwise the bound follows from $S\le Ck$).
The proof of (39) gives the same upper bound on every later
subinterval with this fixed set. Where $M\ge C_{\rm high} HW$ throughout
a subinterval it gives $\int l\le C$ by keeping the negative
$-\int M$ in the weighted estimate, with $C_{\rm high}$ large, again
on suffixes. Thus $M\le C HW$ by upward excursions using (20).
For the old learned moments after the first $k/(HW)$ units,
apply (24) over the last $k/(HW)$ units. All suffix integrals
of $l$ are bounded above there, so $\mathfrak r(u)\gtrsim \mathfrak r(\text{end})$
and each such moment is $O(HW/k)$. The earlier part is (41)
and the remaining lines number $O(HW)$. This proves the assertion.

Hence in either order start at the later time with $W'=C H W_q$.
For $W'\ge k^{.6}$ use $O(\sqrt k)=o(w)$ since
$w\gtrsim k^{.6}/H^3$. Otherwise use
$O(\sqrt{H W'}+H^4)=o(w)$. In both orders, after $o(w)$
additional time all relevant lines have hit if time is available.
Pay bounded rates until then and subsequently use
$(a_i-p_i)_+\le b_i+(d_i)_-$, (24) for the learned maximum
and (30) in (53). Thus the final interval costs $o(w)$.

It remains to charge the regular part after cutoff. Only
$\mathcal I$ need be counted by the small-score bound at cutoff.
Learned intervals cost $O(H)$ per counted index by (30).
For a waiting index count from first $U_i\ge\rho_A$ or
$|y_i|\ge e^{J/2}$ (whichever first), with $\rho_A$ a sufficiently
small fixed constant. Below this modulus at cutoff its
future square is negligible by comparison with the cutoff
coordinate, using (44) and the cubic upper bound as before
(with bound $e^{-.8J}$ on the square). Only activations
up to and including cutoff are needed.

Such a first threshold on the regular part while waiting,
at time $z_{\rm th}$, satisfies
$$
                 \mathcal T_i(z_{\rm th})\ge(1-\xi)3/(2s_i).                       \tag{54}
$$
Integrate (49) with its factor to that contact, denoted by $z_{\rm th}$. Up to it $6G/U_i\le1+C\rho_A$ and $Z^2\ge(1-2\epsilon)L$. The total adjusted decrement is at most
$$
 \frac{(1+o(1))(1+C\rho_A)}{1-2\epsilon}
 \left(\mathcal T_i(z_{\rm th})+\frac{C}{R_0H^2w}\right) . \tag{55}
$$
Use the preactivation integral for the second summand. The initial reciprocal is $(1+o(1))3/(2s_i)$ and the terminal value at most $C/(\rho_A R_0 H^2w)+3e^{-J}$ by the threshold and bounded $b_i$. Jumps are included in the factor. These errors fit
(54) for small $\rho_A,\epsilon$ and then large $R_0$ since
$s_i\le w+1$. In particular the line is already active.
Using $j=\lceil(1+4\xi)s_i\rceil$ in (47) (take $\xi$ small)
shows the waiting duration from threshold costs at most
$(1+4\xi)s_i+O_\xi(H^4)$ at rate $4\beta a_i$.
Indeed on the regular part $R_0H^2w<L\le Ck$, hence $s_i\ge s$, $w=o(k)$ and $(1-\xi)(1+4\xi)>1+\xi$ for $0<\xi<1/2$.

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
Indeed $U_j/U_i\le C'(y_j/y_i)^2$, so under this test (43) gives
$$
 (\log|y_j/y_i|)'\le(4R b_0 C'C^2\gamma_A-.9/6)U_i+|\epsilon_i|+|\epsilon_j|. \tag{56}
$$
Choose $\gamma_A$ to make the coefficient strictly negative. The integrated errors and jumps are $o(1)$, closing the test even through exits and returns to the cap.
This also gives exponential decrease in $\int U_i$.
If a competitor hits, its further modulus increase is at
most polynomial by (30). Competitors already learned at
first cap have at most polynomial initial ratio by the active
moment lower bounds, then the same upper estimate. Inactive
at cutoff have negligible direction square and polynomial
modulus at cutoff, remaining within twice that bound up to
the small integrated errors by the cutoff argument.
At first cap $|y_i|\ge k^{-C}e^J$ by (44) applied to the
cutoff coordinate and $Z^2\ge k^{-C}e^{2J}$. Consequently
all ratios, including $1/|y_i|$, are at most
$k^C e^{-c\int U_i}$ from first cap, using (43) also for
$i$ itself. As soon as the integral exceeds a sufficiently
large multiple of $J+H$, (45) holds at the next grid point
if still waiting, with slack for the intervening bounded speeds.
This proves the assertion, including a possible final partial
grid step. It implies the claimed cost bound also for $U_i^2$.

Thus the regular contribution in (53) is at most
$$
 (1-\gamma_A)^2(1+4\xi)\sum_{\mathcal I}s_i+
                     O_\xi((H^4+J)|\mathcal I|+H). \tag{57}
$$
Choose $\gamma_A$ first and $\xi$ so the coefficient is strictly
below one. The score sum is at most $w+|\mathcal I|$ and
$H^4=o(s)$. Combining all intervals leaves a fixed saving
$\kappa_A>0$. The charge integral is at most
$Ck\sum_{w\ge s/2} e^{-\kappa_A w/2}$ plus the negligible
exceptional term, apart from the bad floor.

At restart bad labels at the artificial floor without a counted score or a bad level stay regular, never reach cutoff and gain at most $k^{C_U}$ by the small-score comparison and (52). Their charge is $\le k^{C_U-A_0}$. A bad level at the floor costs $k^{O_U(1)}e^{-c_\epsilon R_0\lceil s/2\rceil}$. Thus the total charge is $o(e^{-10J})$ for $A_0$ sufficiently large.

At reset the moment and coordinate estimates,
score cost and Gaussian grid estimates initialize the construction.
Only initial old assignments start active. On each tested prefix, (22) to (38)
improve the mass floor and rate tests, (43) to (49) improve chords
and clocks, and the charge estimate improves the tail test.
All arguments used only available times, also when a clock
deadline is beyond the endpoint. At a grid time include all
proposed assignments at their incoming charge, and include
background labels failing proposed cuts at their incoming mass.
They obey the same trajectory estimates even while retained.
Apply assignments before cuts, testing (45) on the incoming
values. The new pole errors are bounded by the improved chords,
and the jumps in the moments and the lift are covered by the
improved budgets. The field and coordinate bounds follow on
the outgoing side from (36) to (38) with the new moments.
No newly cut diffuse row requires immediate assignment since
the background coordinate comparison and (43) keep its lift
small (use (19), (21) and the cubic bound throughout retention).
Between grids the estimates extend by continuity, or by the
uniform bounds on the closure of the retained label set for
suprema. There are finitely many grid times. This closes all tests up to the required hit subject to the order condition.

On every tested prefix, at a full start up to activation of an included line $i$, the initial moment formula, (20), (30) and the cut bounds give
$$
                 \log b_i(t)=2a_i(t-t_i)+O_U(H)                \tag{58}
$$
in normalized time measured from initialization. Indeed $\int b_i=O(1)$ there and $p_i=0$. Thus activations are confined to $O_U(H)$ about their dates and forced by the right ends of these intervals if available. The $C\sqrt k$ waiting bound forces each hit before the next activation. To avoid any circularity, stop the order test at a later activation before an earlier hit. Prior to this event the last group has not hit, so the floor proof applies, also on the incoming side.

Equation (58) for both groups and the waiting bound contradict the event, since the date gaps exceed $2C\sqrt k+O_U(H)$. Simultaneity within groups follows from the symmetries of the actual field and every cut and assignment. This proves the claimed order and all hits by $O(x)$ from reset. At restart (17) and the preactivation estimate force activation in $O_F(H)$, so the provisional duration suffices.

### Extension after the required hit

Freeze membership after all incoming assignments and the union of incoming cuts, applied once. If hit occurs between grid points impose the extra teacher cut then too. Its time is deterministic so (48) still applies. Continue the old geometric tests and use chord and unassigned mass bounds $e^{-J/3}$. Test the common maximum of the background and moment rate errors at $H^{-5}$ both pointwise and in integral. The preceding argument through the proof of $\int |l|\le C_U H$ uses only small integrated errors and jumps, and the inactive count proof does not require the $L$ floor. Let $\tau$ be the omitted weight. Then

$$
 \int \left(|l|+\max_{\rm learned} b_i+
  \max_{\rm learned}|d_i|+\max_{\rm learned}|p_i-a_i|
                 + |M-\tau|/k\right)\le C_U H .                 \tag{59}
$$

Indeed (24) bounds the learned maximum in integral. In (31) use one exponential majorant for all learned lines, with damping bounded below and forcing $C(|l|+\max b_i+\max|f|)$. Use $M-\tau=-l/2-\sum_{\rm learned}d_i$.

At freeze $t_f$ if at least $H^{80}$ lines hit together then $B(t_f)/\max b_i(t_f)\gtrsim H^{80}$ by the waiting floor. The teacher cut and coordinate comparison give the lower bound on the teacher sum at freeze. In fact the coordinate comparison with Gaussian squares persists by
log subtraction. Set $\mathfrak r=(M/M(t_f))^\theta$, $u_{\rm int}=\int_{t_f}^t \mathfrak r$,
$b_{\max}=\max b_i(t_f)$. Formula (24) bounds each teacher
numerator on a survivor by $C s \mathfrak r b_{\max}/(1+b_{\max}u_{\rm int})$
and the sum below by $c \mathfrak r B(t_f)/(1+b_{\max}u_{\rm int})$.

Here numerators and sums are in the squared lift, so the common factor cancels. Otherwise we are at restart with at least order $H^{100}$ later lines. By (26) we have $L\gtrsim H^{99}$, while $\sum b_i=O(H^{80})$, so the complement supplies the denominator. Either way all retained teacher squares are $O(H^{-70})$. Full-start complementary squares are negligible by the polynomial floors. Thus (15) gives a common rate error at most
$$
 C H^{-65}(\max_{\rm learned} b_i+\max_{\rm learned}|a_i-p_i|)+k^{-D/5}
$$
including all omissions. By (59) this strictly improves both tests. By the covariance estimate the reduced potential through order two costs at most
$$
 C(|l|+\max_{\rm learned} |d_i|+\max_{\rm learned}|a_i-p_i|+\max b_i+c_o+k e^{-J/3}+k^{-D/5}). \tag{60}
$$
Its integral is $O_U(H)$. Pole stationarity therefore permits only polynomial amplification of chords, and the value bound gives the same for unassigned mass. Add back later teachers on good labels with negligible integrated gradient and value. The $k^2$ discards having this same later-coordinate bound pay just this polynomial after hit, and the remaining restart discards obey their persistent bound. With omitted lines at full start the initial exclusions survive bounded rates for $O(x)$ units. Without omitted lines use the integrated bound directly. The initial old tests improve by the earlier ratio argument with (59). Choosing $D$ large against $U$ and these fixed powers closes the continuation.

At some deterministic time in the last half of the stated extension the integrand in (59) is at most $C_U H k^{-V_0-4}$. The normalized residual against the mean-replaced target is bounded by $Ck$ times that integrand plus $O(k e^{-J/3}+k^2 k^{-A_0/2}+k(d-k)^{-1/4})$, omitting the $A_0$ term at full start. To see the complementary assertion, the squared norm of the centred background output is the double integral of $J_{\rm ker}$, at most $b_0$ times the squared Frobenius norm of the background covariance. Use the diagonal moments, including an upper bound $M/(d-k)$ off span and the small omitted projections at restart. This proves (18). $\square$

## Long gaps and the law at restart

Here $S=S_f$ outside the moment calculation. Let $x>k^B$ for sufficiently large fixed $B$. We prove the restart estimates inductively, also when the next group is small and the count condition for the ordinary transition is absent. Write $t_*$ for its date, $t_s=t_*-(F/a)H$. Suppose the preceding group attained reduced energy $\le k^{-V_{\rm prev}}$ within $2x^{3/4}$ after its date. Take
$$
 v=\min(V_{\rm prev},\lfloor F\rfloor)
$$
sufficiently large for the input precision $A_0$. At the first date no previous accuracy is required. Earlier intervals from starts to entries have duration at most $k^U$ for fixed $U$, and $k^{U+10}\le x^{1/4}$. Use independent Gaussian blocks for the teachers and the true Gaussian complement length and direction. Restrict each teacher block norm to $x$ and impose the length tolerance in (8). The discarded probability is $O(e^{-c x^2})$ by the exponential moment at $1/4$ and complementary concentration.

The integrated absolute log cost is $O(kx+x)=o(x^2)$ by (9) through any fixed multiple of $x$. Thus even the integral of the supremum of discarded masses is $O(e^{-c'x^2})$. Later ratios are exponentially small during earlier windows by (10). Write $W$ for all axes from this date onward, $G$ for their joint mark norm and $\lambda=t_*-t$.

We justify the comparison with these marks set to zero in the **same** field, normalizing the initial direction while keeping the original complementary Gaussian vector. Denote the reference mass by $\bar r$ and normalized old-plus-complement direction by $\bar u$. On the interval after the preceding attainment through $t_s$ we claim
$$
 \operatorname{dist}(u_{\rm old+o}^{\rm norm},\bar u)
       +|\log(r/\bar r)|
 \le k^{C_1}G e^{-a\lambda}+e^{-c x}
 \quad (G e^{-a\lambda}\le c_0).
 \tag{61}
$$
Here $C_1$ is fixed independently of the polynomial window lengths and precisions. For the first date use this from time one, with distance zero and an additional $O(k^{C_1}(1+x)^3/\sqrt d)$ term. A polynomial factor in (61) only affects how large $F$ has to be.

For details, write $B_W=\int\sum_{i\in W}u_i^2\,dM_f$. After the preceding attainment stop at $B_W=k^{-v}$, starting below by (10). Before the stop (7) and monotonicity give $E^r\le (1+C_R)k^{-v}$. The diagonal second and fourth moment errors on every teacher coordinate are $O(k^{-v/2})$ by the tensor expansion on the full sphere, with the waiting target mean included just in the degree-zero slot. Assign directions with a learned square $>1/2$ to its signed pole and the remainder to zero projection.

The difference between the assignment indicator and $u_i^2$ is at most $2u_i^2(1-u_i^2)$, and the sum of these moment defects integrates to $O(k^{1-v/2})$. Hence each pole mass differs by $O(k^{-v/2})$, and integrated squared distance to the assigned centres on the lift is $O(k^{1-v/2})$ (on unassigned directions use $\sum u_i^2\le2\sum u_i^2(1-u_i^2)$). By Cauchy-Schwarz and (6) the assigned pole error in spherical $C^2$ is $O(k^{2-v/4})$. The unassigned covariance norm is at most $O(k^{1-v/2}+k/(d-k))$ by rotations. The covariance estimate therefore gives
$$
 \left\|h+\sum_{i\in W}a_i J_{\rm ker}(u_i)\right\|_{C^2}
                   \le C k^{2-v/4}+Ck/(d-k),                    \tag{62}
$$
where $h$ denotes the normalized full potential. This also bounds the restricted Hessian on the learned sphere including the complement. The identical estimate holds on earlier completed plateaus with their own waiting sets and precisions.

For the comparison, take the normalized projection on all earlier axes plus complement and measure its spherical distance from the reference. Its velocity is obtained by projecting the angular velocity tangentially and dividing by the projection length. With waiting ratios small this gives distance derivative bounded above by the restricted Hessian norm times distance plus $C(k+S)|u_W/y|$, by evaluating first at zero waiting ratios and then using the velocity derivative bound.

Log mass difference costs $C(k+S)$ times distance plus the same forcing. On the first unit the angular Hessian integrates to $O(1)$ by the initial interval and the covariance estimate, since the constant part has zero angular derivatives. Log ratios of intervening coordinates have rate Lipschitz constant $C(k+S)$ even at a face. Indeed the velocity component vanishes on the face and division integrates its first derivative along the normal angular coordinate, using the Lipschitz Hessian and direct division away from the face.

The same applies to the complement along its fixed direction. The angular derivative of the true student field on that direction is obtained by reflection in that direction because the full law is rotation invariant. Starting at identical restricted directions, integration first for distance and then log differences gives $CG(1+k+x)^3/\sqrt d$ at time one.

For $t\ge1$ the Lipschitz constants cost $Ck$. Away from earlier dates, split earlier coordinates into learned axes with complement $\mathcal I$ and intervening axes $\mathcal J$ still small on both paths. Let $d_{\mathcal I}$ be normalized projection distance and $l_{\mathcal J}$ the maximum difference in log absolute ratios to complement. At ratio norms at most $\sigma=k^{-C_2}$ their Euclidean difference is at most $2\sigma l_{\mathcal J}$ by the scalar log inequality.

Reconstruction adjoins these ratios times the complementary length and normalizes, with uniformly bounded first two derivatives. The derivative in the restricted variables of the projected velocity changes from its zero-ratio value by $O(k\sigma)$, by the Lipschitz Hessian. Hence the upper derivative of $d_{\mathcal I}+\sqrt\sigma l_{\mathcal J}$ has coefficient at most the restricted Hessian bound plus $Ck\sqrt\sigma$, and forcing $CkG e^{-a\lambda}$ by (10).

Choose $C_2$ so the extra coefficient is at most $1/8$. The empty restriction is constant. Otherwise (62) gives Hessian at most $1/8$ on completed plateaus.

Enclose each earlier start through attainment in a strip with margins $C_3\log(2+x)$, large enough for (10) to give the intervening bounds outside. Inside use full earlier distance and keep needed weighted log differences at cost $Ck$. Projection and reconstruction at the bounded number of changes cost only fixed powers of $k$. The additional log amplification is
$$
 O(k(k^U+x^{3/4}+\log(2+x)))=o(x).
$$
Thus the convolution kernel up to the preceding attainment is bounded by $e^{(t-s)/4+o(x)}$. Separation and $a\ge1$ leave exponentially small error there even after subsequent propagation at rate $1/4$. On the final plateau use full earlier distance with coefficient at most $1/8$ and integrate $CkG e^{-a\lambda}$ directly, then integrate the log mass difference. This proves (61) with a polynomial prefactor independent of strip lengths. For the first date just integrate log mass difference.

On $G\le k^2$ the error in (61) is $o(1)$ by choice of $F$. This set has Gaussian probability tending to one independently of the reference labels, so $\int\bar r\le CS$ on the retained reference set. For larger $G$ use (61) until $G e^{-a\lambda}=k^{-C_1-3}$ if reached, then bounded log rates $O(k)$ for $O(\log k+\log(1+G))$ units. Thus the relative mass is at most $\exp[Ck(\log k+\log(1+G))]$ on this tail, also with a factor $G^2$. Gaussian integration (absorb the exponent in $G^2/8$ and use $\mathbb E e^{G^2/4}\le2^{k/2}$) gives mass $\le CS e^{-c k^4}$ there. More particularly from (10), or the trivial bound one when its hypothesis fails,
$$
                 B_W\le C k^{C_5} S e^{-2a\lambda}+e^{-c x^2}
                 \qquad(\text{on the tested plateau}) .                            \tag{63}
$$

At earlier distant times use $CS x^2e^{-2a\lambda}$ plus the original discard directly. Since $v\le F$, (63) strictly improves the stop. This argument uses only earlier attainments.

For the first date the same estimates require no energy stop. Integrating (4) gives $S^\prime/(4S)=A_{\rm tot}-S+S^{-1}\int(\sum a_iJ(u_i)-\int J(u\cdot v)dM_f(v))dM_f(u)$. Hence (63) and the covariance bound give a logistic carrying capacity between $A_{\rm tot}\pm Ck^{C_6}(k^{-2F}+d^{-1/2})$ from time one through $t_s$ (use the complementary omission estimate). For either bounding constant capacity $K$, the reciprocal solution is $1/K+(1/S(1)-1/K)e^{-4K(t-1)}$.

Its transient is negligible since $S(1)\gtrsim d^{-1}$ and $A_{\rm tot}\ge k$. In particular $S(t_s)=A_{\rm tot}+O(k^{C_6+1-2F})$. On this first interval the integrated field bound is $O(x)$ by the initial estimate and (63) after $t_b$, since $|l|\le C$ there by the same logistic bounds. On all subsequent plateaus (62) bounds the full field through order two by a constant using the covariance estimate on the waiting teacher sum.

Finally integrate (8) to $t_s$. The teacher nonlinear excess is $O(k^4 k^{-2F})$ on $G\le k^2$ by (10) and the kernel series, and the student error integrates to $O(k^{C_7-F}+e^{-c x})$ by (63), the earlier far bound, $\int_0^1 S\le C(k+x)$, and complementary omission. The initial length tolerance contributes $O(d^{-1/4})$. This proves the ratio formula (17) with factor $k^{-F}$, including on the old assignments.

At $t_s$ use the reference direction for assignment to old poles or zero, retaining a label in that class only within distance $k^{-A_0}/4$ of the centre. Otherwise put it in the bad class. The preceding squared distance and mass estimates, (61) and Markov's inequality show that all class errors are at most $k^{-A_0}$ if $v,F$ are sufficiently large, for instance with $v>40(A_0+C_1+C_7+10)$ and the other displayed power errors smaller than $k^{-5A_0-10}$.

Here $v$ denotes the trace exponent. For the first date all retained labels are principal. Use separate group cuts $|q|\le k^2$ on the new and each later group (increase the bound on $G$ by the fixed factor $\sqrt q$ with $q$ here the number of groups). The reference classes and masses are independent of these marks. The pointwise log mass comparison (61) gives the claimed relative error even on a class of tiny mass.

The omitted labels have the stated exponential cost and all but the original Gaussian discards have the later-coordinate bound. This proves the restart assertion. In an ordinary restart activation occurs in $O_F(H)$ by the preactivation estimate and (17), since $\log b_i(0)=-2F H+O(H)$. The polynomial extension fits before the next start.

## The first small group and the incoming law

We next obtain a small reduced norm at the first date after the last large group, even if the remaining diffuse mass has a small complementary fraction. Here $S=S_f$ outside the ordinary moment calculation. We use it also at long restarts with fewer than $H^{100}$ lines left. Let $n$ equal lines of weight $a$ arrive, $N=na+\tau$ including later weight $\tau$, with $1\le n\le N\le C H^{100}$. Take $t_s=t_*-FH/a$. Prescribe a large power $D_0$ and choose $F$ last. At long restart take $L=N$, $\lambda=1$ below. The preceding construction supplies assigned old masses and chords with errors at most $k^{-D_0}$, principal mass $N+O(k^{-D_0})$ with old length $\le k^{-D_0}$ and bad mass $\le k^{-D_0}$ by taking $A_0$ sufficiently large. Cut all waiting marks as above.

### Preparation when $x\le k^B$

Use the full start through the last large group. Omit all later moments, scores and assignment competitors from reset. Use $U>B+10$, then $D$ large against $U,D_0$, then $F$ large against all these. The extension to $t_s$ with $\tau$ in (59) replaced by $N$ gives

$$
 \int (|l|+\max_{\rm old}(b_i+|d_i|+|p_i-a_i|)+|M-N|/k)\le C_B H .      \tag{64}
$$

The same bound holds using the true rate, since all omitted errors can beat any prescribed polynomial here. Full rotations apply to the entire distribution. Cut classes have sign and complementary permutation symmetry, enough for each complementary covariance entry to be $\le S_f/(d-k)$.

At $t_s$ put $L=M+\sum_{\rm old}b_i$, $\lambda=\sqrt{M/L}$. We claim
$$
 c/H\le L\le H^{120},\quad \lambda\ge k^{-C_B},\qquad
 |l|+\max_{\rm old}(b_i+|p_i-a_i|)\le H^{120}/k .              \tag{65}
$$
The lower bounds follow from (26) with at least one inactive line and the polynomial $M$ floor. For the upper bounds take the last $k/H^{114}$ units, available since $k<x(\log x)^{110}$. By (64) at some point in their first half $M+\sum b_i+\sum|p_i-a_i|+k|l|\le C H^{115}$. On any subsequent subinterval (40) with all old lines learned gives $\int l\le C+CN\,(\text{length})/k$ by charging the actual number of inactive lines.

Thus $M\le C H^{115}$, and (24) from that point gives $\sum b_i\le C H^{115}$ and $\max b_i\le C H^{114}/k$ on the last quarter (compare every multiplier directly to the terminal one). For precision on $l$, use the star proof (35) with **pole** leaves $p_i-a_i$, centre $l/2$ and total $N-L$ up to the omission. Equivalently use actual total mass outside the poles $R_*$, so the sum is exactly $N-R_*$. Its derivative is $O(H^{115})$ by bounded rates.

Centre at $(N-R_*)/(1/2+\#\mathrm{old}/g)$ as in (34). The pole forcing in (14) has sum $O(H^{115})$ by $V(e_i)\le C b_i$ and the small chord and tail errors. Unit contraction in (35) gives sum norm $O(H^{115})$ after $C H$ units from even $O(k)$ initial norm, by summing the geometric series. The centre has damping $ck$ and forcing $O(H^{115})$ including the centring derivative. This gives $|l|\le C H^{115}/k$ after one more unit. The individual pole equations with damping at least a constant give (65) after another $C H$ units.

We record the detailed label information needed here. Keep the assigned classes of the extension, take retained labels as principal and all other labels as bad. Their masses are respectively $p_i,L+O(k^{-D_0}),O(k^{-D_0})$ with the chord accuracy $k^{-D_0}$. Write $y$ for true complement length. Except for mass $\le e^{-k^{c_2}}$ for some $c_2>0$, one has at $t_s$
$$
 \begin{array}{ll}
 y/\lambda=1+O(H^{-8}),\quad \max_{\rm old}|u_i|\le k^{-.4}
                                      &\text{on principal labels},\\
 y/\lambda\le1+O(H^{-8}) &\text{on all labels},\\
 u_j/y=k^{-F}q_j(1+O(k^{-D_0})) &\text{on all labels, new }j .
 \end{array}                                                       \tag{66}
$$
The last comparison follows from (8) and (10) and the above projection bounds on the whole preceding interval. Indeed $B_j\le CS x^3 k^{-2F}+e^{-c x^3}$ there (use probability times the integrated growth bound on the exceptions, allowing $d^C$ before absorption), $\int S=O(kx+x)$, and the nonlinear excess is $O(x^4 k^{-2F})$. Use (11) for the initial complementary length tolerance, which is $1+O(d^{-1/4}+kx^3/d)$ relative to $\sqrt d$.

For the other comparisons use (42), (43) throughout, including the extension, keeping a term $|Z u_{\rm later}|^2$ in $Z^2$ from reset. It is a negligible fraction. On retained labels the old and complementary moduli equal their initial values to relative $O(H^{-10}+H^{-5})$ by the integrated tests. In fact one can use $O(H^{-10})$ here since the extension improvement after (59) is $O(H^{-64})$ and the pre-hit costs are those after (38). The same complementary estimate holds on **every** nonexceptional label, and
$$
 \log(|y_i(t_s)|/|q_i|)\ge -C H^{-10}-w_i,\quad
 w_i=C\int (p_i-a_i)_+ u_i^2,\qquad \sum_{\rm old} w_i\le C_B H
$$
for its old lift moduli by (43), (30) and (64) above and the uniform divided errors. Here use (36) to (38) before the hit and (15) after it. The raw sum $\sum b_i q_i^2$ differs from $\sum b_i$ by at most $k^{-.2}$ except on probability $e^{-k^{c_2}}$, by (48) with (65) (take exponential parameter $k^{.3}$), and one may require $\max_{\rm old}q_i^2\le k^{.1}$. These exclusions are valid **in mass** as justified just below. Loss in the lower sum from the $w_i$ is at most $2\max b_i\, k^{.1}\sum w_i$. Thus $Z^2\ge(1-O(H^{-9}))L$ and on retained labels also the reverse bound. Use $y=\sqrt M y_o/Z$ and the retained score cut for (66).

The raw Gaussian exclusions cannot simply be converted by a $d^C$ bound on the mass. For retained labels the coordinate comparison gives $r\le Ck^{C_B}$ directly. For other labels the following stronger observation suffices. **Only the lower raw sum is needed** on them, and this lower sum can be enforced in mass by the tail estimate. In detail the lower-tail event has probability $\le e^{-k^{c_3}}$ by the preceding calculation (take $c_3<.09$ to include the maximum exclusion).

On unassigned tails at the hit, the proof of (57), with the levels above, gives gain at most $\exp((1-\kappa_A)w)$ and initial probability at level $w$ at most $\exp(-(1-\zeta)w)$ with $\zeta<\kappa_A/2$. For $w\le k^{c_3}/2$ use the raw probability directly and for larger $w$ sum the level estimate. Before reset the mass costs only a polynomial on the complement of (11) by the initial common multiplier comparison and the norm cut.

After hit the unassigned gain is polynomial by (64). Already assigned labels satisfy the upper bound on $y$ directly from their chord, choosing $D_0>C_B+10$. No raw exclusion on them is required. This proves (66) with decreased $c_2$.

Here and below discard a positive measure of total mass $O(e^{-k^c})$ for some $c>0$, reducing $c$ as necessary. For every measurable mark set $D'$ with standard Gaussian probability $\gamma_n(D')$ the retained measures satisfy
$$
 \begin{aligned}
 (1-CH^{-8})L\gamma_n(D')-O(e^{-k^c})&\le M_{\rm principal}(D')
 \le (1+CH^{-8})L\gamma_n(D'),\\
 M_{\rm bad}(D')&\le k^{-D_0}\gamma_n(D').
 \end{aligned} \tag{67}
$$
Apart from (11), the initial score and grid survival tests use only old and complementary Gaussian data because the moments are deterministic. Assignment decisions can depend on the arriving marks.

* On the principal set the initial mass at $t_s$ in the new mark $q$ is $L(1+O(H^{-8}))$ times standard Gaussian law, up to removal of an exponentially small measure. Indeed $r=Z^2(1+O(H^{-10}))$ there by (43), (37), (38) and the extension improvements, using $Z(0)=|z(0)|$ at full reset. The old and complementary exclusions for principal membership cost $o(H^{-10})$ in probability by (48), the score cut and the grid union bound. The (11) exclusion has exponentially small probability. One may impose its norm and maximum restrictions separately on old plus complement with half the tolerance and on new plus later with the remaining margin, discarding the difference at exponentially small cost.
* On bad labels the mass marginal is dominated by $k^{-D_0}$ times Gaussian law up to the same discards, increasing the original cut exponent. Indeed for any new mark set multiply the level probabilities in the preceding charge argument by its Gaussian probability. The witnessing events for the level and tail membership involve only old and complementary data, independently of this set. Assignment need not be independent since only an upper bound is used. At the artificial floor use the old score or raw cut failure as in the tail estimate. The pointwise gain bound holds wherever the label is still unassigned. This proves the assertion after the polynomial extension cost.

Here and subsequently “up to removal” can be implemented by keeping an ideal density on the missing part and subtracting a measure of the indicated total mass. For bins of probability $\exp(-H^{O(1)})$ such losses are negligible. No pointwise lower estimate conditioned on an exceptionally large new mark is intended.

The long restart satisfies the same bounds directly by the relative density and the block cuts. On its small window the original $x$ discard and the $k^2$ discards stay negligible even with bounded rates on any fixed power of $H$. Assignments in this section are made only on the good set.

### Reduction during the arriving window

For later use write $P_i$ for the masses in the fixed old classes, $\eta_i=P_i-a_i$, $l=2(A_{\rm tot}-S_f)$, $R_{\rm disc}$ for discarded mass and $R_\nu$ for remaining mass outside the old classes. With $e_i$ now denoting the error in the average half log rate, pole evaluation gives
$$
 \eta_i'=2P_i(l-2b\eta_i+e_i),\qquad (l/2)'=-\sum\eta_i'-R_\nu'-R_{\rm disc}'. \tag{68}
$$
The homogeneous matrix on $(\eta,l/2)$ has nonnegative off-diagonals and column sums zero. Thus for $P_i\asymp1$ on $k-O(H^{101})$ old lines, $Y=\sum|\eta_i|+|l|/2$ satisfies
$$
 Y'\le C\sum|e_i|+|R_\nu'|+|R_{\rm disc}'|,\qquad
 |l|'\le-ck|l|+C(Y+\sum|e_i|+|R_\nu'|+|R_{\rm disc}'|). \tag{69}
$$
Individual errors satisfy $|\eta_i|'\le-c|\eta_i|+C(|l|+|e_i|)$.

Write $\nu$ for all good mass outside the original assigned poles, $R_\nu$ for its mass, $z$ for the new block of a unit direction, $y_*=(1-|z|^2)^{1/2}$. Use the shifted clock
$$
 s=t-t_*+a^{-1}\log\lambda,\qquad K=L+n+2 .
$$
Thus the incoming projected ratios are of order $q_j e^{as}$. We prove that the centred problem
$$
 h_n(z)=\int J(z\cdot v)d\nu(v)-a\sum J(z_i)                       \tag{70}
$$
describes the angular log rates (including $y_*$) and potential of $\nu$ to inverse-power accuracy in $k$ during the intervals used below. The lifting direction of length $y_*$ in tests is orthogonal to the one in sources. The logarithm of mass has rate $-4h_n$ in this description. We retain all mass in the dynamics. In the following estimates later coordinates on good labels are exponentially small since all intervals here have length $H^{O(1)}$ about the date, by (10).

Exceptional mass with no such guarantee stays negligible by the bounded field estimate below. When using a projected log equation on a good label the later part of the $y_*$ average costs at most $C |u_{\rm later}|^2/y_*^2$, exponentially small since (10) bounds even its ratio to the true complement. For other labels discard their equations and charge their mass. All the scale exponents below are fixed, so $H^{O(1)}=k^{o(1)}$.

Here are the perturbation details, in particular for old projections which need not be small in total. Put $\rho$ equal to the largest chord in the old assigned classes, $\eta_i=p_i-a_i$ there, and
$$
 m_o=\max_{\rm old}\int u_i^2d\nu .
$$
At $t_s$ the mean-replaced energy with only later lines omitted is $bna^2/2+o(1)$ by (65), (66) or the long start. Indeed the squared norm of the centred contribution outside the poles is at most $b$ times the squared covariance Frobenius norm by (5), bounded by trace times operator norm, with old entries $\le k^{-.8}R_\nu+k^{-D_0}$ and negligible new and off-span entries. Thus throughout the window $B_i\le C$ on new lines by (7), the quadratic tensor and permutation symmetry. Test on a fixed polylogarithmic horizon
$$
 R_\nu\le H^{C_{\rm win}},\quad m_o\le k^{-.5},\quad
 \rho\le k^{-30},\quad |l|+\max|\eta_i|\le k^{-.2}.               \tag{71}
$$
Take the horizon $H^{1100}$, which covers $K^8+O_{F_1}(\log K+\sqrt K+H)$ by (74) below and also the second case below. Take $C_{\rm win}=1500$. If the discarded mass at $t_s$ is at most $e^{-k^c}$, test also $R_{\rm disc}\le e^{-k^c/2}$. The waiting trace for later axes on the product or initial cut is exponentially small in $x$ by (10), and the original exceptions have negligible mass by (9) on the product cut or the preceding full-start estimates through $t_s$ followed by (9) on this window. In the latter case the additional log cost is $O(kH^{1100})=o(x^3)$. Thus the bound on new moments used above holds on every prefix. On the simultaneous tests the old covariance entries are bounded by $\max P_i+Ck\rho^2+m_o+R_{\rm disc}$ and the complementary entries by $S_f/(d-k)$. The covariance estimate gives a fixed bound on the potential and spherical derivatives through order two. Hence $R_{\rm disc}\le\exp(-k^c+CH^{1100})$ and $|R_{\rm disc}'|\le C R_{\rm disc}$, strictly improving the extra test. The centred old pole discrepancies have field and divided ambient rates $O(\max|\eta_i|+k\rho)$ by reflection as in (36). For $\nu$ the divided old student term is at most $C\sqrt{R_\nu m_o}$ by the sign pairing in (8), so on good labels the absolute log speeds between old coordinates and true complement are $O(k^{-.19})$. This controls old components divided by $y_*$ as well, using the later ratio bound.

To justify (70), project sources by moving all non-new length to an extra direction orthogonal to tests. The potential difference is $O(\sqrt{R_\nu(m_o+S/(d-k)+B_W)})$ by covariance Cauchy-Schwarz and Lipschitz continuity, where $W$ now means later only. This holds uniformly on true tests. Both fields have Lipschitz spherical Hessian $O(R_\nu)$ for the student terms by (6) (lift the source into a larger space).

Great-circle first and second differences at step $k^{-.06}$ therefore give gradient and Hessian differences $O(k^{-.05})$. The divided spherical components obey this bound by reflection at the equator, integrating the derivative for $|u_j|\le1/2$ and using direct division elsewhere. Thus the log-rate and value errors in (70) are $\le k^{-.04}$, including on tests from old classes for new angular components. In norm the full residual with later teachers replaced differs from the centred conditional new residual by at most
$$
 C(|l|+\|\eta\|_2+k\rho)+O(k^{-.1}).                            \tag{72}
$$
Indeed, the conditional-expectation loss squared on $\nu$ is the difference of two kernel double integrals, at most $C R_\nu^{3/2}\sqrt{m_o+S/(d-k)+B_W}$ by the preceding value estimate. Old centred axes are orthogonal.

To improve the mass and pole tests, $|R_\nu'|\le Cn+O(k^{-.03})$ by (70), $|h_n|\le C|z|^2$ and the new moment bound. (68) and (69) apply with $\sum|e_i|\le C(R_\nu+k^2\rho+kR_{\rm disc})$, $\max |e_i|\le C(m_o+k\rho+R_{\rm disc})$, using $J(u_i)\le b u_i^2$ at each pole. Hence $Y=\sum|\eta_i|+|l|/2\le H^{O(1)}$ from (65) and the initial bounds. The second inequality of (69) gives $|l|\le k^{-1+o(1)}$, and the scalar damped pole estimate then gives $\max|\eta_i|\le k^{-.49}$. In particular $\|\eta\|_2^2\le Y\max|\eta_i|=o(1)$. The principal contribution to $m_o$ is at most $4 k^{-.8}R_\nu$ by the old ratio bound. We bound the remaining bad mass and chord estimates simultaneously in the two continuations below.

### Incoming part

For $s\le s_0<0$ with $e^{as_0}$ sufficiently small as specified below, put $G=|q|$. The nonnegative student derivative in (8), the incoming law (66) and the complement comparison give
$$
 |z|/y_*\le C G e^{as}\quad(G e^{as}\le c_0).
$$
Indeed the initial ratio is at most $(1+O(H^{-8}))G e^{as(t_s)}$, and the excess in its upper log rate over $a$ is at most $C|z|^2+O(k^{-.19})$ by the kernel series, giving the bound by first contact. The mass multiplier on $\nu$ is at most $C(1+G e^{as})^C$ by integrating $C|z|^2+O(k^{-.04})$ to that crossing and then the constant bound. Before crossing its log is $O(G^2 e^{2as}+k^{-.03})$. Consequently for $n e^{2as_0}\ll1$ the new trace on $\nu$ is at most $C K^2 e^{2as}+e^{-k^{c_2}/2}$ (decrease $c_2$ as needed), by integrating the polynomial bound against (67) and using Gaussian moments. On $G e^{as_0}\le c_0$ the lower log-ratio estimate follows from the paired derivative $\le C\int v_i^2d\nu$ when $|z|\le1/2$. Integrating yields on principal labels
$$
 z_i/y_*=q_i e^{as_0}\exp O(H^{-8}+(G^2+K^2)e^{2as_0}+k^{-.03}).       \tag{73}
$$
For a projected source $v$, sign pairing still gives the lower bound $v_i^2$ on the divided derivative by adjoining orthogonal extra coordinates. When $|z|\le1/2$ the paired upper bound is $Cv_i^2$ directly since $J''$ is bounded on this interval. On bad labels multiply the right side by $f=y(t_s)/(\lambda y_*(t_s))\le1+O(H^{-8})$. Indeed this is the initial factor for the ratio to $y_*$ and the integrated upper and lower log bounds are independent of its size.

A zero factor stays zero. Their mass is $O(k^{-D_0})$ by the marginal domination. Old assigned chords here grow in old and complementary ratios by $1+o(1)$, and for new coordinates by at most $2e^{a(t-t_s)}$ relative to an old axis by the kernel series, (8) and (71). Their initial new ratios to the axis are at most $C k^{-D_0-F}|q_i|$. Use $|q|\le k^2$ at long restart, $|q|\le C\sqrt k x^{3/2}$ at short restart, and $\lambda^{-1}\le k^{C_B}$.

Thus at the short start $\rho\le k^{-D_0+C_B+3B+10}$ and at the long start $\rho\le k^{-D_0+10}$, choosing $D_0$ sufficiently large in each case. These are strict improvements of (71). For the long start the exponentially discarded labels are outside the assigned classes.

### Two exits from the centred problem

We supply details because the background mass $L$ need not equal $na$, and the true complement can be a small fraction of the incoming background. Pass to subsequences. Fix $\epsilon=10^{-5}$. Use the first argument when $K\to\infty$ and either $L\ge1$ or $K\ge H^\epsilon$. Then
$$
 K^{-C_0}\le L\le K,\qquad K\le 2H^{121}                       \tag{74}
$$
for a fixed $C_0$ by (65). In the remaining argument $K\le H^\epsilon$ and $L$ is bounded above along the subsequence. This covers all sequences by further extraction.

### Diverging effective size

Use the lift and charge argument above with size parameter $K$ (round it up in integer cutoffs), $h=\log K$, $s_{\rm cut}=h^5$, assignment parameter $J_c=D_c h$, grid $K^{-6}$. The start in (73) is $s_0=-F_1 h/a$. Take $D_c$ large depending on $C_0$ and the extension exponent 8, then $F_1$ sufficiently large. Use marks $G\le K^2$. The loss outside is $O(e^{-c K^4})$ by the polynomial tilt, negligible through hit by bounded log rates. We now derive the clock estimates at this scale.

Use just the $n$ coordinates, complementary length $y_*$, complementary divided ambient derivative zero and common rate zero. Use background $M_c$ for the $y_*$ moment, $b_i=b_1=b_c$ for new moments and $L_c=M_c+nb_c$. The represented poles have common mass $p$. Errors of (70) are added to (13), (14). In (15) use signs on new coordinates only, since the extra directions are orthogonal. Initially $M_c=(1+O(h^{-20}))L$ and $b_c=(1+O(h^{-20}))LK^{-2F_1}$ on principal survivors by (73) and the Gaussian law.

The errors $H^{-8}$ are $o(h^{-j})$ for each fixed $j$. One need not test the length on a grid here. If $n\ge K/4$, cut once also at $|\sum q_i^2-n|>n h^{-12}$, of probability $\le 2\exp(-c n h^{-24})$ by (48). If $n<K/4$, $L=K-n-2\asymp K$, so $M_c\asymp K$ on the rate tests below since (14) gives $(\log M_c)'=2f_o$ in the centred problem, and one may use the grid length cut (19) with raw sum $M_c+b_c\sum q_i^2$. Equivalently cut once at $|\sum q_i^2-n|>K h^{-12}$ in this case, costing $\le 2\exp(-c K h^{-24})$ by the same generating function.

Use the latter convention. All such discards may be charged even at bounded log rates for $O(\sqrt K+F_1 h)$ units. Use the score cut and assign tails by (45), including the bad class among tails. Retain the incoming Gaussian normalization for each coordinate, with $y_o(0)=y_*(0)$ and $Z(0)=\sqrt{M_c(0)}$ in (42). Bad initial lifted moduli are at most $(1+o(h^{-20}))|q_i|$ and $y_o(0)=1+o(h^{-20})$.

We give the rate and moment bounds. Use the assignment and mass tests with $J_c$ in place of $J$, stopping new assignments at hit. Test the separate integrated and supremum errors in both the individual background and the moment equations at $h^{-10}$ up to hit and $\int b_c/L_c\le h^{-25}$, chord and unassigned mass as in the ordinary transition. On the extension use $h^{-5}$ and $e^{-J_c/3}$ as in the ordinary extension. Then $M_c\asymp L$ by direct integration. The upper moment and waiting and learned floors follow by the positive-rate excursions above with $l=0$ (for the waiting background use $a-p-b_c$).

Activation occurs in $O_{F_1}(h)$, $\int_{\rm preactivation} b_c\le C$, and $\int_{\rm waiting}p\le C$ by the ratio argument there. The preactivation contribution to $\int b_c/L_c$ is $O_{F_1}(h/K)$, using $1/n$ if $n\ge K/4$ and $M_c$ otherwise. From activation through hit $L_c\asymp K$. At all times $b_c/L_c\le C/K$. By equality of the moments
$$
 \int n b_c^2/L_c^2\le\int b_c/L_c .
$$
Thus the proof of (36) to (38) works with the mixed bound $C b_c^2/L_c$, complementary nonlinear derivatives absent, and no length jumps. In detail the retained squared coordinates are bounded by $C s_{\rm cut} b_c/L_c$ by the raw length comparison and subtraction of the moment log equations. The sum of the common errors integrates to $O(h^{10}h^{-25})$, the own term to $O(h^5 h^{-25})$ and the paired correction to $O(h^{-25})$, plus negligible chord, tail and (70) errors.

These also give the strict pointwise improvements by $b_c/L_c\le C/K$. For the subtraction one can test individual log errors at $h^{-10}$ as well as their averages. The raw comparison uses $r/r(0)\asymp L_c/L$ and $r u_i^2/r(0)\le C b_c q_i^2/L$ as above, so that the initial mass $L$ cancels. The negative deviation from activation and pole excess integrate to $O(h)$ by (31) with the nonnegative source discarded for the former and the pole equation for the latter, as in (30).

We detail the deadlines and charges here to deal with small $M_c$. Use a provisional horizon through $C_{F_1}h+C'\sqrt K$. The lift equations (43) have errors of absolute integral $O(h^{-10})$ by the preceding bounds. Before activation the moduli are polynomial in $K$ with exponent **independent of $F_1$**. Until $b_c=K^{-C_{\rm pre}}$ use $Z^2\gtrsim M_c\gtrsim K^{-C_0}$ and the cubic test above, choosing $C_{\rm pre}>C_0+12$.

From there to activation takes $O_{C_0}(h)$ by the positive rate. Thus (44), (45) and the cutoff persistence estimates hold, with only polynomial losses depending on $C_0$ and the horizon power. Assignment is tested only from activation. The bins $s_i^{\rm score}=q_i^2/2\in[j,j+1]$ for $h^5\le j\le 3K^{2/3}$ have principal mass $\ge e^{-j-O_{C_0}(h)}$ with the other scores $\le10h$ and the transverse sum within relative fixed tolerance of $L_c$.

Indeed apply the same chi-square bound to the other $n-1$ coordinates, since the omitted mean $b_c/L_c=O(1/K)$. Impose half the sum tolerance on the other coordinates. The designated contribution $O(K^{2/3})$ fits the remaining margin since the tolerance is $\gtrsim Kh^{-12}$. Thus these bins pass the whole-sum cut and are assignable by the score exclusion. Keep every failure of the mark or sum cut unassigned through hit and freeze.

The transverse $Z_{-i}^2$ comparison follows by $O(h\int b_c/L_c)=o(1)$ under the half-size test. At crossing in (49) the active $L_c\asymp K$ and the global upper bound $CK$ suffice for the travel estimate through assignment. The mass gain lower bound in the deadline proof uses only $Z\gtrsim K^{-C_0/2}$, $Z(0)\le C\sqrt K$, and the same integrated fourth-power bound. The pole versus background gain after assignment is $4\beta a$ up to bounded integrated error by (14) and $\int p\le C$.

Thus (47) holds with error $O_\xi(h^4)$. Taking $j=\lceil h^{30}\rceil$ improves the clock test as after (49) since $L_c\asymp K$ on the active interval. Taking $j=\lceil\sqrt K\rceil$ forces hit with the chosen large $C'$.

For the upper charge bound, in the case $n\ge K/4$ count as exceptional also the bad-class marks failing the same chi-square cut, and likewise in the other case. Their cost is negligible as above. For the other marks use $w=\max(\lceil h^5/2\rceil,\sum_{q_i^2/2\ge h^5}\lfloor q_i^2/2\rfloor)$ as above. For $w\ge K^{2/3}$ bounded rates alone cost $o(w)$ in log gain. Otherwise the lower raw comparison for **principal** initial moduli follows from the chi-square cut.

For bad moduli it requires care. They can all be smaller by a common factor $f=y(t_s)/(\lambda y_*(t_s))\le1+O(H^{-8})$. On $G\le K^2$ the integration proving (73) gives precisely this factor with the same relative error, by using $z_i/y_*$ throughout. Divide all new moduli by $f$ for the lower comparison and use $Z^2/f^2$, whose complementary contribution is at least $(1-o(1))M_c$. Zero factors give no new growth.

Up to hit the new lifted moduli divided by their initial values never fall below $1-o(1)$ by (43) since $a-p>0$. Thus $Z^2/f^2\ge(1-o(1))L_c$, with $f=1$ on principal labels in this comparison. Small scores stay within twice their initial upper bound by the cubic test and $\int b_c/L_c$. For a counted coordinate reaching the regular threshold **after activation**, (55) applies to $3f^2/y_i^2$ with preactivation decrement $O_{F_1}(h/K)$, negligible relative to $1/w$ for $w\le cK/h^2$.

Neither threshold can occur earlier, by the same decrement bound, $b_c/L_c\le C/K$ and $J_c=D_c h$. The terminal reciprocal is at most $C/K+Ce^{-J_c}$. Consequently (54) holds.

Before cutoff (51) follows from $Z\le K^C e^{J_c}$, $Z(0)\gtrsim K^{-C_0/2}$ and the positive common correction in (52) bounded in integral by $C\int b_c/L_c+o(1)$, since the moments are equal. After cutoff apply (53) and (56), (57) with only simultaneously waiting lines. In particular (56) compares actual moduli, so the factor $f$ cancels. The cutoff witness bounds the complementary square and small competitors as above.

The travel delay and the assignment delay cost $O_\xi(h^4+J_c)$ per counted index, $o(w)$ in sum. Choosing $\gamma_A$ then $\xi$ this gives gain $\le(1-\kappa_A)w$ in logarithm for some fixed $\kappa_A>0$. The Gaussian level bound following (50), with (67), now sums to $o(e^{-10J_c})$. Indeed the level probability costs $\exp(-(1-\zeta)w)$ up to polynomial factors with $\zeta<\kappa_A/2$. Bad labels at the artificial floor with no counted index stay below cutoff with polynomial gain by (51)'s proof, so their cost is $k^{-D_0}K^{O(1)}$. **For the old covariance test one needs a stronger estimate on bad labels** than $o(e^{-10J_c})$.

Their entire charge is $\le k^{-D_0}K^{O(1)}$ by keeping their marginal prefactor in every level, including the chi-square and $G>K^2$ discards. For $G>K^2$ the polynomial tilt at entry is absorbed by the Gaussian tail. This bounds bad mass also at every truncated endpoint before assignment. After assignment an old square is bounded by the squared chord, which alone is insufficient on the $k$ scale. We therefore follow the old row coordinates themselves.

Freeze after hit for $K^8$ units. By (24), (25) with the common multiplier comparable to one, $b_c\asymp(1+t)^{-1}$ in elapsed time from hit and $\int b_c=O(h)$. (31) and damping give $\int (|d_i|+|p-a|)=O(h)$ with identical moments. Retained squares stay $\le C h^5/K$ by the same raw comparison (when $n\ge K/4$ use the teacher sum alone). Thus the common rate improvements hold, the bound being $C h^5 K^{-1}\int(b_c+|p-a|)+o(h^{-10})$.

Equation (60) with zero mean term for (70) has integral $O(h)$, so chords and unassigned mass grow by only polynomial factors in $K$, closing the extension tests. At some time the integrand $b_c+|p-a|$ is $O(h/K^8)$. Summing pole errors, the $nb_c$ bound for the centred background norm by the kernel square estimate, and the chord and unassigned errors gives centred norm $o(1)$.

For bad labels already assigned use **mass times squared off-axis length**, or directly the old-coordinate squared row equation. By (13) with $l=0$ for (70), an off-block coordinate of the row has log rate $\mathcal C(u)$ up to $O(k^{-.04})$. Its positive part is bounded by the right side of (52) through hit by (15) and the represented field error, with integral $O(1)$ as above. On the extension the integral is $O(h)$ by the same formula or the divided bound from (60).

This estimate in fact applies to every bad label and is sufficient by itself for $m_o$. For a true old coordinate the extra divided rate is $O(k^{-.19})$ on (71), by the divided bounds above. Thus their contribution is $\le k^{-D_0}K^{O(1)}$ and (71) strictly improves. The initially assigned old chords use the upper new log speed relative to an old axis
$$
 a-b_c-p+(a-p)G(z_i)+O(k^{-.04}+K^{-D_c/5}),
$$
discarding the nonpositive divided higher student term by (15). The integral of $a-b_c-p$ is bounded above by $\frac12\log(C/b_c(s_0))+O(1)$ by (14). The own term is negligible under (71). Thus the extra factor is $K^{O(F_1+C_0)}=k^{o(1)}$. This completes the simultaneous continuation by the incoming grid argument. In particular the $K$-scale chord error is never multiplied by $k$ in the actual old pole equations. By (72) we have $E^r=o(1)$.

### Small effective size with bounded incoming mass

Let $r=H^\epsilon$, so $n\le r$, $L\le C$ and $L\gtrsim 1/H$. Use (73) first at $s_b=-1000\log r/a$. Continue (71) to $T=r^{400}$ in shifted time. All bad mass stays $\le k^{-D_0+o(1)}$ by the bounded field, and the old assigned chords grow by at most $\exp(O(T+\log r))=k^{o(1)}$ after $s_b$ by the fixed-axis property. This closes (71) on the proposed interval. Write $E_n$ for half squared centred conditional new residual on $\nu$, $D_p=-h_n(e_1)$, $F_p=a-\int v_1^2d\nu$, and $H_p=\alpha a-\int v_1\arcsin v_1d\nu$.

The last notation uses $v_1\arcsin(v_1)$. The inequalities $J(t)\le bt^2$ and $tJ^\prime(t)/J(t)\le\alpha/b$ give the following bounds. The latter follows since the logarithmic derivative is a weighted mean of degrees with derivative in $\log t$ equal to their variance for $0<t<1$.
$$
 F_p\le D_p/b\le H_p/\alpha.
$$
No bounded total mass uniform in $H$ is needed for this comparison. The following prefix estimate replaces a compactness argument. Suppose that $E_n\ge r^{-1}$ throughout $[s_c,T]$ with $s_c=-10\log r/a$. By expanding the squared norm one has the algebraic identity $2E_n=\int h_n d\nu+naD_p$. By (70), (71),
$$
 \int_{s_c}^s D_p
 =\frac{2}{na}\int_{s_c}^s E_n+
   \frac{R_\nu(s)-R_\nu(s_c)}{4na}+o(1)
 \ \ge\ c_3(s-s_c)/r^2-C.                                    \tag{75}
$$
Indeed $R_\nu(s_c)\le C$ by the incoming bound, applied also at $s_c$ since $n r^{-20}=o(1)$. Errors are uniform by $k^{-.04}H^{O(1)}=o(1)$. Both $\int H_p$ and $\int(H_p-F_p)$ have this lower bound with changed constants, since $H_p-F_p\ge(1-1/\alpha)H_p$.

There is principal mass at least $\exp(-r^{120})$ at $s_c$ within $y_*+\sum_{j>1}|z_j|\le r^{-20}$ of the positive first pole. To see it use $r^{50}\le q_1\le 2r^{50}$ and $|q_j|\le r^{-200}$ otherwise. The probability is at least $\exp(-r^{110})$ by direct normal density bounds and $n\le r$, and the marginal and multiplier bounds at $s_b$ apply. Through $s_c$, $\int_{s_b}^{s_c}\int |z|^2d\nu\,ds\le C r^2 r^{-20}+o(1)$ by the incoming estimate.

Thus the divided student cost for coordinate one in the log ratio to $y_*$ integrates to $o(1)$ by the sign pairing in (8), Cauchy-Schwarz and $R_\nu\le C$. Its teacher rate is at least $a$. By (73) its terminal ratio is at least $r^{40}/2$. For the other ratios use the upper bound $\alpha a+O(k^{-.04})$ up to $s_c$ only after time $-60\log r/a$. Before that use the small-ratio estimate since $G r^{-60}=O(r^{-10})$. Hence those ratios are at most $C r^{-260+50\alpha}$ at $s_c$. Bounded mass rates over $O(\log r)$ finish the claim.

On any such trajectory put $w=y_*+\sum_{j>1}|z_j|$. While $w\le r^{-10}$ the log upper speeds are
$$
 (\log y_*)'\le-H_p+C r w+O(k^{-.04}),\qquad
 (\log |z_j|)'\le F_p-H_p+C r w+O(k^{-.04})\quad(j>1).
$$
Indeed the common angular subtraction is $z\cdot\nabla(-h_n)$, differing from $H_p$ by at most $Crw$. For sources with $|v|\ge1/2$ use angle Lipschitz continuity of $v'\arcsin(v')$ in the dot product $v'$ on the lifted sphere and mass $\le4\int |v|^2d\nu=O(n)$. For the rest the derivative is bounded by $C|v|^2$. Teacher terms obey the same bound after summation. The transverse divided growth uses the sign pairing in (8) and $U_{\rm W}(z_j)\le1+b z_j^2$.

Integrating from $s_c$ using (75) gives $w(s)\le C r^{-20}\exp(-c_4(s-s_c)/r^2)$, strictly closing the test. The potential differs from $-D_p$ by $O(rw)$ by the same kernel bounds. Hence at $T$ this mass has grown by a factor at least $\exp(c_5 T/r^2-C)$ by (75), contradicting (71). Thus at some time $E_n<r^{-1}$ and (72) gives $E^r=o(1)$. This proof includes fixed $n$ and vanishing $L$.

The exits above take place at distance $H^{O(1)}$ from the date. If an endpoint is slightly earlier than the date, (7) propagates the estimate through the date. The potential and spherical derivatives through order two are bounded by a fixed constant throughout by (71) and the covariance bound, also after a small-energy exit by the quadratic tensor and the same bound. Thus the first small group has the stated reduced energy even with further groups.

## Local estimates for a constant target and for projected outputs

In this section $g$ denotes a gradient norm. We use both the full reduced residual and its conditional expectation. The distinction matters for the cost of moving directions with very small learned projection.

Use a finite measure of squared row lengths, with all coordinate reflections,
writing $dM$ for this measure, $S_f=\int dM$, $u$ for a direction.
On rows the metric is the ordinary squared Euclidean metric summed
or integrated in labels. For a field $h$ the gradient of its linear
output pairing has squared norm
$\int(4h^2+|\nabla_s h|^2)dM$ by (4). The target for now is a set
$I$ of $p\ge1$ axes with weights in $[1/2,2R_0]$ and a constant $T_0$
in the normalized units. Throughout these lemmas condition the student output on the Gaussian coordinates in $I$, retaining the mean. Thus the kernel is $1+J(z\cdot v)$ with $z,v$ the projections on $I$, and derivatives are taken on the lifted sphere using the orthogonal extra directions described above. Let the residual norm be $w$, mean $c_0$,
field $h$, gradient norm $g$, and set
$$
 B_i=\int u_i^2dM,\quad D_i=\int u_i^2(1-u_i^2)dM,\quad
 F(u)=1-\sum_I J(u_i)/b,\quad U=\int FdM,\quad
 Q=\sum_I D_i .
$$
Here $U$ is a scalar mass.
The tensor expansion above, valid also in full dimension, gives
$\|(B_i-a_i)_I\|_2+\|(D_i)_I\|_2\le Cw$.
Indeed diagonal restriction contracts Frobenius norm and subtracting the fourth from the second diagonal gives $D_i$. In particular $Q\le C\sqrt p\,w$.

We also use the **centred projected** version. Directions have
coordinates $z$ on the $p\ge1$ axes and an extra length
$y_*=\sqrt{1-|z|^2}$. The pair kernel is $J(z\cdot v)$ with just
these $p$ coordinates. There is no mean slot. Take $c_0=0$,
use the spherical gradient on the lift, and use $z_i$ for $u_i$.
No bound on the mass at $z=0$ is needed.

**Lemma 2.** For sufficiently small $w$ in either version,
$$
 .2 w^2\le C\sqrt{Q+w^2}\,g+
 |c_0|\,(|c_0|+|T_0-U|+C Q).
\tag{76}
$$
In the centred version omit the last term. In particular there
$g\ge c p^{-1/4}w^{3/2}$. In both versions
$$
 |h(e_i)|\le Cg+Cw^{1/3}D_i,\qquad
 a_i-B_i\le Cg+C|c_0|.
\tag{77}
$$

We also need the full reduced problem with learned weights in $[1,R]$, unused constant $\tau$, mean $c=S_f-A_{\rm tot}$, norm $e$ and field $h$. Let

$$
 D_r=\int(4h^2+|\nabla_s h|^2)\,dM_f,
$$
and take $e\le e_0$ sufficiently small. Then
$$
 .2e^2+\tau c\le C\sqrt k\sqrt{D_r},\qquad
 a_i-B_i\le c/b+C\sqrt{D_r}\quad(i\in I),\qquad
 B_i=\int u_i^2\,dM_f.                                      \tag{78}
$$

**Proof of Lemma 2 and the full estimates.** We first construct a direction approximating the centred residual. For a conditional problem fix the finite mass and spread the unused length uniformly over an auxiliary sphere of dimension $D_{\rm aux}$, independently for each source in a double integral. Full and projected centred potentials then differ by at most $\alpha S_f/\sqrt{D_{\rm aux}}$ by covariance. Gradients differ by $O(S_fD_{\rm aux}^{-1/4})$ by the square root modulus of arcsine and cancellation of the omitted direction after dropping the extra dot product. The norm squared costs one further mass factor. Thus we can work in full dimension and pass to the limit at fixed mass. For the full problem no such limit is needed.

### A cap approximation

Use temporarily unnormalized features $\phi(x)=|x^TX|$, $F(x)=\overline{\phi(x)}$, with the bar denoting centring. Write $a$ for a learned axis index and $\omega_a$ for its present normalized target weight in $[\kappa^{-1},\kappa]$ for fixed $\kappa\ge2R$. Write $i$ for a row of squared length $r_i$ and direction $u_i$. Sums include integration against label probability. Write $\widehat x=x/|x|$ for nonzero vectors.

Use $g$ just in this construction for the centred unnormalized residual and $\delta=\|g\|_2$. Thus $\delta\le\mu e$ in the full problem or $\delta\le\mu(w+o(1))$ in auxiliary dimension. Constants will be independent of total mass. One has $D\phi(x)v=\operatorname{sign}(x^TX)v^TX$ for $x\ne0$ by dominated convergence. Write $K(x,y)=\langle F(x),F(y)\rangle=\mu^2|x||y|J(\widehat x\cdot\widehat y)$.

For fixed unit $y$ the Hessian of $K(\cdot,y)$ is uniformly Lipschitz in operator norm on $1/2\le |x|\le2$. To see this, put $u=\widehat x$, $q=u\cdot y$, $v=y-qu$ and $P=I-uu^T$. Since $Du=P/|x|$ and $\nabla q=v/|x|$, differentiation gives
$$
 \mu^{-2}\nabla_x K=uJ(q)+v\arcsin q,\qquad
 \mu^{-2}\nabla_x^2 K=|x|^{-1}\left[(|v|-1)P+\frac{vv^T}{|v|}\right].
$$
Here $J-qJ'=|v|-1$. The last quotient extends by zero at $v=0$. Its derivative off zero in direction $z$ has operator norm at most $3|z|$, by the product rule. Integration on segments, splitting at zero if necessary, proves Lipschitz continuity. All other factors are bounded and Lipschitz on the annulus. The gradient extends continuously to the poles by the first formula and differentiability of $\phi$ away from zero.

Integrating the Hessian formula for the gradient on short segments across a pole gives the same derivative there by continuity. On a segment of the annulus lying on the polar line the gradient is constant and the displayed Hessian annihilates the radial direction. On unit pairs the gradient is jointly Lipschitz since $\arcsin q$ equals $\pi/2$ minus spherical distance, and spherical distance is at most $\pi/2$ times chord length.

Write
$$
 \mathcal E_j=\sum_i r_i u_i^{\otimes j}-\sum_a\omega_a e_a^{\otimes j}.
$$
The identity $\langle u^{\otimes j},v^{\otimes j}\rangle=(u\cdot v)^j$ and absolute convergence give
$$
 \delta^2=\mu^2\sum_{m\ge1}\eta_m\|\mathcal E_{2m}\|_F^2 .
$$
Thus $\|\mathcal E_2\|_F+\|\mathcal E_4\|_F\le C\delta$. With $u_{ia}=u_i\cdot e_a$ put
$$
 D_a=\sum_i r_i u_{ia}^2(1-u_{ia}^2)
 =\langle\mathcal E_2,e_a^{\otimes2}\rangle-\langle\mathcal E_4,e_a^{\otimes4}\rangle .
$$
The diagonal tensors are orthonormal at each order, so $\|D\|_2\le C\delta$.

Set $h_0=1/16$ and $I_a=\{i:u_{ia}^2\ge(1+h_0^2)^{-1}\}$. These caps about the lines are disjoint since $(1+h_0^2)^{-1}>1/2$. Denote their complement by $I_*$. Orient each row in $I_a$ towards $e_a$ and write
$$
 u_i=c_i(e_a+v_i),\quad v_i\perp e_a,\quad s_i=|v_i|\le h_0,\quad
 c_i=(1+s_i^2)^{-1/2},\qquad p_i=r_i c_i .
$$
Define
$$
 (P_a,Z_a,E_a)=\sum_{i\in I_a}p_i(1,v_i,s_i^2),\quad
 V=\sum_a\sum_{i\in I_a}p_i v_i v_i^T,\quad V_*=\sum_{i\in I_*}r_i u_i u_i^T .
$$
We claim that
$$
 \|P-\omega\|_2+\|Z\|_2+\|E\|_2+\|V\|_F+\|V_*\|_F\le C\delta .       \tag{79}
$$
Outside $I_a$, $1-u_{ia}^2\ge1/257$. Inside, $u_{ia}^2(1-u_{ia}^2)=s_i^2/(1+s_i^2)^2$. Hence
$$
 \sum_{i\notin I_a}r_i u_{ia}^2+\sum_{i\in I_a}r_i s_i^2\le257D_a .
$$
This bounds $E_a$ and, since $|c_i^j-c_i|\le Cs_i^2$ for $j=2,4$, bounds the difference between $P_a-\omega_a$ and $e_a^T\mathcal E_2 e_a$ by $CD_a$.

Reflection in each transverse coordinate gives $Z_a=0$, and also zero first moment on any smaller concentric cap.

Put $\beta_a=\sum_{i\in I_a}r_i c_i^2-\omega_a$ and $\xi_a=\sum_{i\in I_a}r_i c_i^2 v_i$. The same coefficient comparison gives $\|\beta\|_2+\|\xi\|_2\le C\delta$. Now
$$
 \mathcal E_2=\sum_a(\beta_a e_a e_a^T+e_a\xi_a^T+\xi_a e_a^T)
       +V_*+\sum_a\sum_{i\in I_a}r_i c_i^2 v_i v_i^T .
$$
The three sums in parentheses have Frobenius norms $\|\beta\|_2,\|\xi\|_2,\|\xi\|_2$ separately. The remaining matrix thus has Frobenius norm at most $C\delta$ and dominates both $V_*$ and $V/2$ in positive semidefinite order, since $c_i\ge1/2$. This proves (79), using
$$
 0\preceq B\preceq A\quad\Longrightarrow\quad
 \|B\|_F^2\le\operatorname{tr}(AB)\le\|A\|_F\|B\|_F
$$
by nonnegativity of $\operatorname{tr}(B^{1/2}(A-B)B^{1/2})$.

### A common scale

For $t=h_0 2^{-l}$, $l=0,1,\ldots$, let $m_a(t)$ be the sum of $p_i$ in $I_a$ with $t/2<s_i\le t$. We first prove
$$
 \sum_{a,t} t^3m_a(t)^2\le C\delta^2 .                                 \tag{80}
$$
Write $\rho$ for the standard normal density and set $\chi(y)=16(y-1)^2(2-y)^2$ on $[1,2]$, zero elsewhere. With $x=e_a^TX$ use the tests
$$
 \psi_{a,t}=t^{-2}\chi''(x/t)/\rho(x),\qquad
 \|\psi_{a,t}\|_2^2=t^{-3}\int_1^2\frac{\chi''(y)^2}{\rho(ty)}\,dy\le Ct^{-3}.
$$
The second derivative is taken almost everywhere. Each test has mean zero since $\chi'$ vanishes at both endpoints. The tests are orthogonal by disjoint interiors for one coordinate and by independence for distinct coordinates.

Condition on $Y=X-xe_a$. Each teacher summand is affine in $x$ on $[t,2t]$, and hence pairs to zero. Integration by parts twice, splitting at the corner of the absolute value and using the vanishing endpoint values of $\chi,\chi'$, gives, for $u_{ia}\ne0$,
$$
 \langle r_i\phi(u_i),\psi_{a,t}\rangle
 =2r_i|u_{ia}|\,\mathbb E\chi\left(-\frac{u_i^TY}{tu_{ia}}\right).
$$
For $u_{ia}=0$ the pairing is zero. All contributions are nonnegative. On the indicated shell the argument is normal with standard deviation $s_i/t\in(1/2,1]$. On $[5/4,7/4]$ its density is at least $\rho(7/2)$ and $\chi\ge9/16$. Thus $\langle g,\psi_{a,t}\rangle\ge c_1 m_a(t)$ for an absolute $c_1>0$. Summing the squared pairings with the normalized tests gives (80) by Bessel's inequality.

Let $0<\epsilon<1/4$. For a scale $h$ in the same sequence with $h\le\min(\epsilon,1/32)$ define
$$
 N_a=\{i\in I_a:s_i\le h\},\qquad
 (R_a,M_a,A_a)=\sum_{i\in N_a}p_i(1,v_i,s_i^2),\qquad B_a=P_a-R_a .
$$
For sufficiently small $\delta$ we can select one such $h$ for all axes with
$$
 \frac{\|A\|_2}{\sqrt h}+\sqrt h\,\|M\|_2+h^{3/2}\|B\|_2\le\epsilon\delta,
 \qquad \max_a|R_a-\omega_a|\le\epsilon/\kappa .                         \tag{81}
$$
Indeed, write $d_a(t)=t^{3/2}m_a(t)$. The shell bounds and $M_a=Z_a-\sum_{i\in I_a\setminus N_a}p_i v_i$ give
$$
\begin{aligned}
 A_a/\sqrt h&\le\sum_{t\le h}(t/h)^{1/2}d_a(t),\\
 \sqrt h\,|M_a|&\le\sqrt h\,|Z_a|+\sum_{t>h}(h/t)^{1/2}d_a(t),\\
 h^{3/2} B_a&=\sum_{t>h}(h/t)^{3/2}d_a(t).
\end{aligned}
$$
Among $R_a,M_a,A_a,B_a$, zero slopes contribute only to $R_a$. In the joint $\ell^2(a,h)$ norm, each shift of the scale sequence extended by zero has norm at most $\|d\|_2$. The weights of these shifts are geometric with ratios $2^{-1/2}$ or $2^{-3/2}$, and $\sum_h h\le2h_0$. By the triangle inequality, (79) and (80), the sum over $h$ of the squares of the left side of the first inequality in (81) is at most $C_1\delta^2$, with $C_1$ independent of $\epsilon$. Among the first $N>C_1/\epsilon^2$ eligible scales at least one therefore satisfies the first inequality.

Let $h_{\min}$ be the last of these $N$ scales. For the selected scale, (79) implies
$$
 \|R-\omega\|_2\le(C_2+\epsilon h_{\min}^{-3/2})\delta .
$$
For a threshold $\delta\le c_0$ it suffices to impose $(C_2+\epsilon h_{\min}^{-3/2})c_0\le\epsilon/\kappa$ and $0<c_0\le h_{\min}^2$. Then $\delta\le h$ and
$$
 (1-\epsilon)\omega_a\le R_a\le(1+\epsilon)\omega_a,\qquad
 1/R_a\le2\kappa,\qquad \omega_a/R_a\le(1-\epsilon)^{-1}.
$$
We shall fix $\epsilon$ after deriving estimates uniform in these scales.

### Two tests on a cap

For $v\perp e_a$, $0<s=|v|\le h$, set
$$
\begin{aligned}
 q_a(v)&=\phi(e_a+v)-\phi(e_a)-D\phi(e_a)v,\\
 \mathfrak w_a(v)&=q_a(v)-\tfrac12Dq_a(v)v,\\
 b_a(v)&=q_a(v)-(s/h)^2q_a(hv/s).
\end{aligned}
$$
Set all three to zero at $v=0$. Let $Q_a,W_a,T_a$ be the respective sums with weights $p_i$ at $v_i$ for $i\in N_a$, and put $U^2=\sum_a\|Q_a\|_2^2$. We claim
$$
 \|W_a\|_2\le 0.51\|Q_a\|_2,\qquad
 \|\bar T_a-Q_a\|_2\le C A_a/\sqrt h .                                  \tag{82}
$$
Condition on $Y=X-(e_a^TX)e_a$ and write $\ell=|v^TY|$, $x=|e_a^TX|$. When $e_a^TX$ has sign opposite to $v^TY$ and $0<x<\ell$, the sign change gives $q_a(v)=2(\ell-x)$ and $Dq_a(v)v=2\ell$, so $\mathfrak w_a(v)=\ell-2x$. Elsewhere both tests $q_a(v),\mathfrak w_a(v)$ vanish almost surely.

For two intervals on the same side of zero with $\ell\le\ell'$, the unweighted product integrals are
$$
\begin{aligned}
 I_w&=\int_0^\ell(\ell-2x)(\ell'-2x)\,dx=\ell^3/3,\\
 I_q&=4\int_0^\ell(\ell-x)(\ell'-x)\,dx=2\ell^2\ell'-2\ell^3/3 .
\end{aligned}
$$
Thus $I_w\le I_q/4$. Also $\int_0^\ell |(\ell-2x)(\ell'-2x)|\,dx\le\ell^2\ell'\le I_q$. Opposite sides give zero product.

For nonzero slopes project $Y$ onto their span, of dimension $n=1$ or $2$. At fixed direction $\sigma$ in this span write the projection as $R\sigma$ and set $x=Ry$. The two lengths scale with $R$ and their order and sides are fixed. The product and differential contribute $R^3$. Integration of the radial factor gives
$$
 \frac{\int_0^\infty R^{n+2}\exp(-(1+y^2)R^2/2)\,dR}
      {\int_0^\infty R^{n+2}\exp(-R^2/2)\,dR}
 =(1+y^2)^{-(n+3)/2}.
$$
Thus the product integrals for the lengths at radius one acquire this weight, up to a common positive factor. On the overlap $0\le y\le h$ the weight lies between $1-\eta$ and $1$, with $\eta=5h^2/2$, by convexity. The signed integral for $\mathfrak w$ is at most $I_w+\eta I_q$ by the absolute product bound, and the integral for $q$ is at least $(1-\eta)I_q$. Since $h\le1/32$,
$$
 \frac{1/4+\eta}{1-\eta}\le\frac{512+5}{2048-5}
 =\frac{517}{2043}<0.253060<0.2601=0.51^2 .
$$
Integrating over directions and summing over pairs with positive weights proves the first inequality in (82).

The bounded coordinate density gives $\|q_a(v)\|_2^2\le C\mathbb E\ell^3\le Cs^3$ and $\mathbb E q_a(v)\le Cs^2$. In particular $\|T_a-Q_a\|_2\le C\sum_{i\in N_a}p_i(s_i/h)^2h^{3/2}=CA_a/\sqrt h$. Since centring is a contraction and $\mathbb E Q_a\le CA_a$, this proves the second inequality in (82).

For $y\perp e_a$ we also have
$$
 \|Dq_a(v)y\|_2^2\le C\mathbb E[\ell(y^TY)^2]\le Cs|y|^2,\qquad
 |\langle\bar b_a(v),D\phi(e_a)y\rangle|\le Cs^2|y|.
$$
The derivative difference is bounded by $2|y^TY|$ on the sign change interval and vanishes elsewhere. Also $D\phi(e_a)y$ has mean zero. The area of the triangle for $q_a(v)$ is $\ell^2$, giving a pairing bounded by $C\mathbb E[\ell^2|y^TY|]\le Cs^2|y|$. The rescaled triangle satisfies the same bound. These expectation bounds follow from Cauchy-Schwarz and $\mathbb E(y^TY)^4=3|y|^4$.

### Pairings on different lines

Fix a centred test $\bar b_a(v)$ or $\overline{\mathfrak w_a(v)}$ with $v=sn$, $s>0$, $|n|=1$. Let $\Pi$ project onto $\operatorname{span}(e_a,n)$. Its pairing $f_a(y)$ with $\phi(y)$ is obtained by applying one of the following functionals to $f(t)=K(e_a+tn,y)$.
$$
\begin{aligned}
 \mathcal B_s f&=f(s)-f(0)-sf'(0)-(s/h)^2[f(h)-f(0)-hf'(0)],\\
 \mathcal W_s f&=f(s)-f(0)-s(f'(s)+f'(0))/2 .
\end{aligned}
$$
Here $\mathcal B_s$ corresponds to $b_a(v)$ and $\mathcal W_s$ to $\mathfrak w_a(v)$. Both annihilate polynomials of degree at most two. If $f''$ has Lipschitz constant $M$ on $[0,h]$, subtraction of the quadratic Taylor polynomial at zero leaves value and derivative bounded by $Mt^3/6$ and $Mt^2/2$ at $t$. Thus
$$
 |\mathcal B_s f|\le M(s^3+s^2h)/6,\qquad
 |\mathcal W_s f|\le M s^3(1/6+1/4).
$$
The kernel Hessian bound and homogeneity in $y$ give $|f_a(y)|\le Chs^2|y|$ even at collinearity.

Whenever $1/2\le |y|\le2$ and the correlations for $0\le t\le h$ stay a fixed absolute distance from $\pm1$, directional derivatives in $y$ satisfy
$$
\begin{aligned}
 |f_a(y)|&\le Chs^2|\Pi y|^2,\\
 |\partial_z f_a(y)|&\le Chs^2(|\Pi y|\,|\Pi z|+|\Pi y|^2|z|),\\
 |\partial_z^2 f_a(y)|&\le Chs^2(|\Pi z|^2+|\Pi y|^2|z|^2).
\end{aligned}                                                             \tag{83}
$$
Indeed $J(q)=q^2 j(q)$ with $j$ smooth on the compact correlation interval. Write $K(x,y)=\mu^2(x\cdot y)^2 j(q)/(|x||y|)$, $x=e_a+tn$. After three $t$ derivatives each surviving numerator factor from $(x\cdot y)^2$ is either $x\cdot y$ or $n\cdot y$, bounded by $2|\Pi y|$. Each $y$ derivative may replace one by a factor bounded by $2|\Pi z|$. Derivatives of the remaining smooth factor are bounded for unit increments by the chain rule for norms and inner products, uniformly in dimension. Apply the functional bounds with the supremum of the third $t$ derivative and use $2ab\le a^2+b^2$ for the mixed product in the last estimate.

For two centred tests at distinct axes $a,b$ with slopes $sn,tm$ the pairing is bounded in modulus by
$$
 Ch^2s^2t^2\big((n\cdot e_b)^2+(m\cdot e_a)^2+(n\cdot m)^2\big).
$$
Indeed the correlations are at most $2h+h^2$ in modulus. Apply the functional bounds successively to $K(e_a+\xi n,e_b+\eta m)$, using its derivative of order three in each variable. The two numerator factors are copies of
$$
 \xi(n\cdot e_b)+\eta(m\cdot e_a)+\xi\eta(n\cdot m).
$$
Each copy and all its derivatives on $[0,h]^2$ are bounded by the sum of the three absolute inner products. Squaring this bound gives the claim.

Write $\sum_{a,i\in N_a}$ for $\sum_a\sum_{i\in N_a}$. Define
$$
 V_N=\sum_{a,i\in N_a}p_i v_i v_i^T,\quad
 D_A=\sum_a A_a e_a e_a^T,\quad H_0=D_A+V_N=\sum_{a,i\in N_a}p_i s_i^2\Pi_i ,
$$
where $\Pi_i$ projects onto $\operatorname{span}(e_a,v_i)$ for $s_i>0$ and zero slopes are omitted from the projection sum. By (79), $V_N\preceq V$ and $A_a\le E_a$ give $\|H_0\|_F\le C\delta$. Summing the cross bound with weights $p_i p_j$ and extending the nonnegative sums to all pairs gives at most
$$
 Ch^2\big(2\operatorname{tr}(V_N D_A)+\operatorname{tr}(V_N^2)\big)
 \le Ch^2\delta^2 .
$$
For example the first trace sums $p_i(v_i\cdot e_b)^2 A_b$ over near rows $i$ and all $b$. The bound also holds with extra factors $\omega_a/R_a,\omega_b/R_b$ by (81). The diagonal blocks for $\bar T_a$ have joint norm at most $U+C\|A\|_2/\sqrt h$ by (82). For $\bar W_a$ use contraction under centring and (82). Taking square roots gives
$$
\begin{aligned}
 \left\|\sum_a\bar T_a\right\|_2&\le U+C(\epsilon+h)\delta,\\
 \left\|\sum_a\omega_a\bar W_a/R_a\right\|_2&\le 0.51 U/(1-\epsilon)+Ch\delta .
\end{aligned}                                                             \tag{84}
$$

We next prove
$$
 \left|\sum_a\left\langle\bar T_a,\,
 g-\sum_{i\in I_a}p_i\phi(e_a+v_i)+\omega_a\phi(e_a)\right\rangle\right|
 \le Ch\delta^2 .                                                         \tag{85}
$$
The rows in $I_*$ have angular separation at least $\arctan h_0-\arctan(h_0/2)>0$ from both signs of each test direction $\widehat{e_a+tn}$, $0\le t\le h$. By (83) their total contribution is at most $Ch\operatorname{tr}(H_0 V_*)\le Ch\delta^2$ in modulus.

For each near test $i\in N_a$ with $s_i>0$ use $f_a$ for its pairing, and consider a cap $b\ne a$. Expand $f_a(e_b+v_j)$ at $e_b$ through degree one. The correlations along the segments are bounded by $h+h_0+hh_0$. After summing on $I_b$ and subtracting the teacher, the constant and linear terms are
$$
 (P_b-\omega_b) f_a(e_b)+\partial_{Z_b} f_a(e_b).
$$
Put $d_b=e_b^TH_0 e_b$. The total constant term is bounded by $Ch\sum_b d_b|P_b-\omega_b|$. For each remainder, (83) and
$|\Pi_i(e_b+\xi v_j)|^2\le2|\Pi_i e_b|^2+2|\Pi_i v_j|^2$ for $0\le\xi\le1$ give the bound
$$
 Chs_i^2\left(|\Pi_i v_j|^2+|\Pi_i e_b|^2 s_j^2\right),
$$
since $s_j\le1$. Summation with weights $p_i p_j$ gives at most
$$
 Ch\left(\operatorname{tr}(H_0 V)+\sum_b d_b E_b\right).
$$
Both estimates are at most $Ch\delta^2$ by (79) and $\|d\|_2\le\|H_0\|_F$.

The linear term vanishes by reflection. This proves (85).

### Control of the triangles by the residual

On its own cap the near sum minus teacher equals
$$
 Q_a+(R_a-\omega_a)\phi(e_a)+D\phi(e_a)M_a .
$$
In the pairing with $\bar T_a$, the other rows in $I_a$ and the last two explicit terms contribute in total at most
$$
 C\sum_a\left[h A_a(B_a+|R_a-\omega_a|)+A_a|M_a|\right]
 \le C(h+\epsilon^2)\delta^2 .
$$
Indeed use $|f_a(y)|\le Chs_i^2|y|$ and the derivative pairing after (82). Then $|R_a-\omega_a|\le |P_a-\omega_a|+B_a$, and $h\|A\|_2\|P-\omega\|_2\le Ch\delta^2$ by (79). The remaining products pair $\|A\|_2/\sqrt h$ with $h^{3/2}\|B\|_2$ and $\sqrt h\|M\|_2$ in (81). Replacing $\bar T_a$ by $Q_a$ against $Q_a$ changes the sum by at most $C\epsilon\delta U$ by (82). Combining (84), (85) and Cauchy-Schwarz yields
$$
 U^2\le\left\|\sum_a\bar T_a\right\|_2\delta+C\epsilon\delta U+C(h+\epsilon^2)\delta^2
 \le (1+C\epsilon)\delta U+C\epsilon\delta^2 .
$$
If $U>\delta$ divide by $U$. In all cases $U\le(1+C\epsilon)\delta$.

Here all series of positive terms can be integrated by monotone convergence. Other pairings are absolutely integrable by bounded slopes and finite mass. We have used no constraint on the mean.

Set $x_i=e_a+v_i$, $\lambda_i=p_i/R_a$ on $N_a$ and put
$$
 H_a=\sum_{N_a}\lambda_i[\phi(x_i)-D\phi(x_i)v_i/2],
 \quad G_a=\sum_{N_a}\lambda_i\phi(x_i),\quad
 \gamma_a=(\mu-\mathbb E H_a)/\mathbb E G_a .
$$
By reflection $M_a=0$, so $\bar H_a-F(e_a)=\bar W_a/R_a$ directly. Since $\mathbb E G_a\ge\mu$, $\mathbb E D\phi(x_i)v_i=\mu s_i^2/|x_i|$ and $|x_i|-1\le s_i^2/2$, we have $|\gamma_a|\le C A_a/R_a$. Hence $\|\omega\gamma\|_2\le C\epsilon\delta$. The covariance of the near directions weighted by $\lambda_i$ has bounded operator norm by (79) and the lower bound on $R_a$. Using $J(q)\le bq^2$ and twice a product bounded by the sum of squares gives $\|\sum_a\omega_a\gamma_a\bar G_a\|_2\le C\|\omega\gamma\|_2$. Thus $H_{\rm app}=\sum\omega_a(H_a+\gamma_a G_a)$ has exactly the axes' mean and by (84) differs from the axis target by at most
$$
 [0.51(1+C\epsilon)/(1-\epsilon)+C\epsilon]\delta\le .7\delta .
$$
Choose $\epsilon$ first, then the common scale range and the small threshold on $\delta$. These choices use only $\kappa$.

For an oriented row put $w_i=|z_i|z_i$, so its output is $\phi(w_i)$ and the derivative of $z_i\mapsto w_i$ is $J_i=\sqrt{r_i}(I+u_i u_i^T)$. Use
$$
 d_i=\omega_a\lambda_i[(1+\gamma_a)x_i-v_i/2]\quad(i\in N_a),\qquad
 \Delta_i=J_i^{-1}(w_i-d_i)
$$
with $d_i=0$ elsewhere, zero variation at zero and reversed signs on reversing orientation. Since $w_i=p_i x_i$ on near rows and $D\phi(x_i)x_i=\phi(x_i)$, this realizes student minus $H_{\rm app}$. The near squared cost is at most
$$
 C\sum_{a,i\in N_a}r_i[(R_a-\omega_a)^2+\gamma_a^2+s_i^2]\le C(\delta^2+\sum_a A_a)
$$
by $\|J_i^{-1}\|\le r_i^{-1/2}$, $\lambda_i\le C r_i$ and (81) with $h$ bounded below. Elsewhere $\Delta_i=z_i/2$. For the full estimate the total cost is therefore at most $Ck$ by $S_f\le A_{\rm tot}+e$. Returning to normalized features and pairing with the actual residual gives at least $.3 e^2+\tau c$, proving the first full estimate. With no learned axes take the radial direction on every row.

### Moving the small projections

Return to the notation of Lemma 2. In auxiliary dimension the near cost is $C(w^2+Q)+o(1)$ since $\sum A_i\le C Q$. The projection onto a learned axis is unchanged by spreading. The finitely many possible scales allow passage along a subsequence.

Off the caps but with $|z|>\sigma$
($z$ the projection on $I$), use the original radial direction
giving the whole row. Its cost is at most $C_\sigma Q$, since outside
the caps every $1-z_i^2$ is bounded below by a fixed constant by
(81)'s $h_{\min}$. On $|z|\le\sigma$, for a small fixed $\sigma$,
use the angular direction changing $z$ at speed $z/2$ and the remaining
coordinates by $-|z|^2 u_{I^\perp}/(2(1-|z|^2))$. Its squared cost
is at most $C Q$. In the projected version this realizes exactly the
quadratic tensor there. At degree $2j\ge4$ the error is $1-j$
times the tensor of these rows. Its norm before multiplication is
at most $\sigma^{2j-2}(\sum_i(\int_{|z|\le\sigma}z_i^2dM)^2)^{1/2}
\le C\sigma^{2j-2}w$, by the double integral of $(z\cdot v)^{2j}$
and reflections. Thus the error costs $C\sigma^2 w$ by the kernel series.
Choose $\sigma$ so this norm is at most $.1w$. In the auxiliary problem the centred residual pairs with the realized direction before the angular change to at least $.3$ times its squared norm. The difference caused by the change converges to the projected pairing error just bounded. The squared row cost after the change is at most $C_\sigma(Q+w^2)+o(1)$ and the gradient norm tends to $g$ by the auxiliary estimate. Cauchy-Schwarz gives (76) for the centred problem.

In the mean-retaining version use the same angular direction. The omitted mean
pairing is $c_0$ times the mass of $|z|\le\sigma$, whereas the
original pairing contains $T_0 c_0$. Indeed pairing the residual
with student minus the axis approximation gives at least
$.3w^2+T_0 c_0$ before the angular change. The same proof in
the auxiliary construction pairs the actual mean error separately
and passes to the limit by the convergence above. This mass differs from $U$ by
$\le C_\sigma Q$, since $1-F\le |z|^2$ there, and elsewhere
$F\le C\sum z_i^2(1-z_i^2)$ when $|z|>\sigma$ (split at
$\max z_i^2=1/2$). This proves (76) for the mean-retaining
projection too.

For (77) and the remaining full estimate use the following argument with $w$ also denoting $e$ and $c_0$ denoting $c$ in the full case. The quadratic tensor gives bounded covariance and Cauchy-Schwarz gives $|h|\le Cw$. Along a great circle let $v$ be the source dot product. Since $v''=-v$, differentiating three times on $|v|\le1/2$ costs $C(v^2+v'^2)$. Elsewhere the Lipschitz Hessian formula (6) gives that bound a.e. since $v^2\ge1/4$.

Integration uses the two covariance quadratic forms, with the projected sources tested only along the test subspace. Second differences bound the spherical Hessian by $C(w/s^2+s)$ at step $s=w^{1/3}$ when $w>0$. At $w=0$ the field vanishes identically. The cap pair above square $1/2$ has mass $\ge B_i-2D_i$, and integrated squared angle $O(D_i)$. Pole stationarity and Cauchy-Schwarz give (77) with the local cap gradient $g_i$ in its first inequality. Indeed $bt^2-J(t)\ge(t^2-t^4)/24$, so the $w^{1/3}D_i$ term absorbs and $a_i-B_i\le c_0/b+Cg_i$.

Here $g_i$ uses only that cap pair in the gradient integral. Finally $\sqrt{Q+w^2}\le C p^{1/4}\sqrt w$ proves the centred rate. $\square$

For the full dissipation $D=-E'$ we will use

$$
 \sqrt{D_r}\le\sqrt D+C\sqrt{B_W}.                              \tag{86}
$$
Indeed the omitted centred potential and gradient are bounded pointwise by $C|u_W|^2,C|u_W|$ by (5). Also $E^r$ can increase from any previous value by at most $C B_W$ at the endpoint by (7). In particular all these errors are exponentially small at distances $\gtrsim x$ from the next date. For use over a long plateau, $\int\sqrt{B_W}=O(1)$ up to the next start by (63) with sufficiently large $F$ and (10) far away. This use only concerns **previously completed** transitions.

## Recovering polynomial accuracy on long gaps

Fix a requested energy exponent $V$. At date $i$ require attainment with
$$
 V_i=\max(V+2,V_{\rm input}(i+1)),\qquad
 v_{i+1}=\min(V_i,\lfloor F_{i+1}\rfloor) . \tag{87}
$$
Use zero for the missing final input and take both entries of each minimum large enough for the next restart. At an ordinary date with at least $H^{100}$ lines remaining including the present group use (18) with $V_0=V_i$. Its last-half choice lies after the date. Otherwise use the small transition above, with $\lambda=1$. Increase its entry time to the date if earlier, using (7) with exponentially small waiting trace. Work inductively, enclosing previous windows through their attainment times in the strips used for (61). Choose $U$ covering all start-to-entry lengths. In the next calculation $V$ denotes $V_i$, and $c=S_f-A_{\rm tot}$ denotes the signed mean error.

For a small group measure from this entry for $T_x=x^{3/4}$ units. All later traces are $O(e^{-c_6 x})$ there by (10), the product cut and the persistent exceptional bound. Thus $e\le e_0$ by (7) throughout. If $E^r>k^{-V}$ throughout, (78), (86) imply
$$
 \tau\int_{\rm entry}^{\rm entry+T_x} c
 \le C k\sqrt x-c_7 k^{-V}T_x .                               \tag{88}
$$
Indeed the integral of actual dissipation from $t_b=\eta x$ onwards is $O(k)$ since $S-A_{\rm tot}=O(1)$ there and the covariance bound on the initial interval gives centred loss $O(k)$ (student squared norm $\le b S N_{\rm full}$). Use Cauchy-Schwarz on the interval. This already rules out $\tau=0$.

For $\tau>0$ we give a lower bound on the same integral. On every interval from an earlier entry until its next start, the reduced norm stays below $e_0$ by monotonicity and the waiting-trace estimate above. In using (63) here it suffices to start that estimate after the high accuracy time. Before that time use (10) with date separation. The same smallness holds on the first plateau from $t_b$ to the first start.

At $t_b$ the nonconstant forcing in the logistic carrying capacity is exponentially small by (10) and the covariance bound, also throughout $[t_b/2,t_b]$ after the initial band entry. Damping $ck$ gives exponentially small $|S-A_{\rm tot}|$ there at $t_b$. The student centred norm squared is $\le b S N_{\rm full}$. Now apply (7) and (63). Thus by (78), (86), on the union of these plateaus and the current interval,
$$
 \int c_+ \le Ck\sqrt x,\qquad
 \int \max_{i\ {\rm learned}}(a_i-B_i)_+\le Ck\sqrt x .           \tag{89}
$$
Each of these intervals has unused weight at least one. Up to and including the present date there are at most $q$ such intervals, counting the initial plateau as well, since a further group remains. Include the current entry even if it is later than the date. The intervening start-to-entry intervals cost $O(k^{U+1})$ in these bounds by $S=O(k)$.

Use initial labels with **every teacher mark** in $[-e^{-Q},e^{-Q}]$, $Q=C_8 k^2\sqrt x$ with $C_8$ sufficiently large, and complementary length within the tolerance in (8). Their probability is at least $\exp(-2kQ)$ by the normal density and independence. At $t_b$ their squared length is $\gtrsim k$. Indeed the initial angular and log multiplier comparison on small teacher marks uses only the teacher projections and the covariance bound.

Equivalently integrate the log of length squared relative to $S$, whose student error is $O(Sd^{-1/2})$ and teacher error bounded by $C(|u_{\rm teach}|^2+N_{\rm full}/S)$ times a constant depending only on $R$ with a factor $k$ allowed in the last term. (10) makes the first term exponentially small. The integrals are $o(1)$ by the initial estimates. Complementary orientation is immaterial.

Each teacher ratio to true complement stays $\le e^{-Q/2}$ through the endpoint. Up to its date use (10) with its own mark. After the date use (8) in the form
$$
 (\log |u_i/y|)'\le a_i-B_i+C|u_i|^2+CS/\sqrt{d-k}.
$$
The positive linear part from its date on is bounded in integral by (89) plus $O(k^{U+1})$ (a coordinate whose date has passed but which is not yet counted as learned lies in a start-to-entry interval). The remaining integral is $o(1)$ under the asserted bound. This proves the bound by first contact. On these labels the full potential is $c+O(k^2e^{-Q}+k/(d-k))$ by diagonal covariance. Their total mass at the endpoint is therefore at least
$$
 c_9 k\exp\left(-2kQ-4\int_{t_b}^{\rm entry+T_x}c-o(1)\right).
$$
It is at most $Ck$. Apply (89) on the preceding portion to conclude
$$
 \int_{\rm entry}^{\rm entry+T_x}c\ge -C k^3\sqrt x .
$$
This contradicts (88) for $B>4(V+6)$ since $\tau\le Ck$. The small labels are used only in the continuum. Sampling them is unnecessary.

Work backwards. For each required ordinary output choose its own horizon exponent first and then its cut and input exponents, so its required input fixes a preceding output. For small groups the mark bound $k^2$ and $\lambda=1$ remove $C_B+3B$ from the incoming chord estimate. Thus choose all long input exponents before $B$. Retain the choices for each pattern until a common bound is needed. Take a common $U$ covering the durations from start to entry, counting the subsequent $x^{3/4}$ intervals separately. Choose $B>4\max(U+10,\max_i V_i+6)$ over the finitely many patterns. This proves the long continuum assertion. For exact fit fix this construction with $V=2$. From now on use this fixed $B$.

## Motion of the projection defect

**Lemma 3 (motion of the defect).** In the projected problem with mean, assume the hypotheses of Lemma 2 with $w\le w_{\rm loc}$ sufficiently small throughout. Then
under the flow of $h+\lambda F$ with angular and log mass rate
errors bounded by $\epsilon_1$ (angular error in norm), one has
$$
 Q_*'\le C(g+|c_0|+|\lambda|)Q_*+C\epsilon_1 S_f .
\tag{90}
$$
Here and in (90), $g$ refers to $h$ alone. The function $Q_*$ is obtained by integrating squared spherical distance to the
nearest signed pole or the set $z=0$, truncated at $\delta^2$ for
a small fixed angle $\delta$.
Indeed $Q_*\asymp Q$ by splitting into the caps, the region
$|z|\le\sin\delta$, and the rest. The estimate holds a.e. in time.

*Proof.* Write $J_i=J(z_i)$, $h_i=h(e_i)$, $A_i=\int J(v_i)dM/b$.
Then
$$
 h=c_0+\sum (h_i-c_0)J_i/b+W_*,\quad
 W_*=\int\left[\mathbb E_\pm J(\sum\pm z_i v_i)
                      -\sum J(z_i)J(v_i)/b\right]dM .
\tag{91}
$$
Here and below $\mathbb E_\pm$ averages independent signs.
The mixed terms in the power series are nonnegative. The pure
difference $J(st)-J(s)J(t)/b$ is $b$ times the covariance of
$s^{2j},t^{2j}$ with probabilities $\eta_j/b$ from the kernel series,
for $0\le s,t\le1$. Keeping the pair $1,2$ bounds it below by
$c s^2(1-s^2)t^2(1-t^2)$. In particular
$W_*\ge c\sum z_i^2(1-z_i^2)D_i$.

We record the derivative version. For $s$ sufficiently small the
derivative in $s$ of the pure difference is at least
$c s t^2(1-t^2)$, since $2j s^{2j-1}$ decreases with $j$ and
the pair $1,2$ suffices. For $s$ sufficiently close to one it is
at most $-c t^2(1-t^2)$. To prove the latter, divide the derivative
by $\arcsin s$. The result is the difference of the expectations
of $t^{2j}$ with probabilities proportional to $j\eta_j s^{2j}$
and to $\eta_j$. At $s=1$ all upper tails from index $l\ge2$
of the first distribution strictly dominate those of the second.
For $s<1$ the differences of the two probability masses have signs
$-,+,-$ in successive blocks for $s$ close to one (use unimodality
of $j s^{2j}$ and continuity at indices 1 and 2, or a fixed larger
index). Thus differences of upper tails start positive and can
change sign only once, to negative. Their sum weighted by
$t^{2(l-2)}$ need not stay positive as $t\uparrow1$ by this sign
argument alone. For a uniform bound, at $t=1$ this sum equals the
difference of the means of $j$, positive and tending to infinity
as $s\uparrow1$ by $J''(s)=(1-s^2)^{-1/2}$ and the kernel series.
Remove half the positive difference at $l=2$. The remaining sum
at $t=1$ is still positive, hence also for every $t<1$ by the one
sign change. Summation by parts gives the asserted bound.

The mixed part is increasing on moving away from $z=0$ at fixed
direction. It also has nonnegative derivative on moving away from
a pole through a sufficiently small angle $r$. Here are details
for the latter fact. Put $z_i=\cos r$ at the distinguished axis,
$z_{-i}=\sin r\,v'$ with $|v'|\le1$. Condition on the other
signs and put $a=|v_i|\cos r$, $d_1=|\sum_{j\ne i}\pm v'_j v_j|\sin r$.
The terms involving only the other axes have increasing mixed part.
The remaining mixed part is
$$
 [J(a+d_1)+J(a-d_1)]/2-J(a)-J(d_1).
$$
For $|v_i|\le .9$ its derivative is nonnegative for small $r$
by the series, since the terms are positive multiples of
$a^{2l}d_1^{2m}$, $l,m\ge1$. The adverse derivative is at most
$C\tan r\,a^2d_1^2$ by absolute convergence with $a+d_1\le .95$,
and the pair $l=m=1$ supplies $c\cot r\,a^2d_1^2$ in the positive
derivative. The same proof works up to any fixed $|v_i|<1$.
For $|v_i|$ sufficiently close to one let
$D=1-a$, $P=\arcsin(a+d_1)-\arcsin(a-d_1)$ and
$N=\arcsin(a+d_1)+\arcsin(a-d_1)-2\arcsin a$.
Then
$$
 0\le N/P\le(\sqrt2-1)d_1/D,\qquad
 2\arcsin(d_1)\le .05 P
$$
when $d_1>0$. Indeed in the ratio of upper to lower half integrals
of $(1-t^2)^{-1/2}$ about $a$, dropping the decreasing factor
$(1+t)^{-1/2}$ can only increase the ratio. For the remaining
factor the ratio of difference to sum is
$(2-\sqrt{1+v}-\sqrt{1-v})/(\sqrt{1+v}-\sqrt{1-v})$,
$v=d_1/D\in(0,1]$. Dividing by $v$ gives
$2/[(2+\sqrt{1+v}+\sqrt{1-v})(\sqrt{1+v}+\sqrt{1-v})]$
by rationalization, at most $\sqrt2-1$.
The second inequality follows by taking $D$ small. Since
$a\tan^2 r/D\le (1+\cos r)/\cos r$, the derivative
$[d_1\cot r(P-2\arcsin d_1)-a\tan r\,N]/2$ is nonnegative.
Zero and endpoint cases follow by continuity.

It follows from (77), (91) that outside all pole caps
$h\ge-C(g+|c_0|)$, absorbing $Cw^{1/3}D_j z_j^2$ by the pure
terms. In the $i$-cap the same bound holds with an extra
$-Cw^{1/3}D_i$. Moreover $h_i\le C(g+|c_0|)$ since in that cap
$h\ge h_i J_i/b-C(g+|c_0|)$ by absorption on the other axes,
and the cap has mass bounded below for small $w$ by the tensor
estimates. Average there. Hence the outward radial derivative in
the cap is at least $c r D_i-Cr(g+|c_0|)$ by the derivative bounds,
absorbing the negative contributions of the other axes with their
own pure terms. At $z=0$ use $z=\sin r\,v'$ with $|v'|=1$ to get
the same estimate without $c r D_i$. The field $\lambda F$ costs
$C|\lambda|$ in value and $C|\lambda|r$ in radial derivative
there and in the caps. Differentiate the truncated distance squared
times mass using (4). The adverse $Cw^{1/3}D_i r^2$ from the
mass rate is absorbed by the restoring derivative. The truncation
boundary permits either derivative a.e. This proves (90) for $Q_*$.
$\square$

The radial derivative estimates also apply with zero mean in the centred projected problem, by the identical expansion with $c_0=0$.

## A plateau with a mass discrepancy

**Proposition 4.** Let $p=k-O(H^{101})$, $1\le\tau\le H^{102}$.
Use the projected problem with mean, learned weights $1\le a_i\le R_0$, and
constant target $\tau$. Suppose the reflection symmetries of Lemma 2 hold, $S_f\le Ck$, and errors in the field
and angular velocity on the moving labels are exponentially small
in $x$, allowing also an exponentially small mass with bounded rates.
For every fixed $V$ there is $L$ such that if initially
$$
  e+Q\le H^{-L},\qquad c_*\le U\le H^{104}
\tag{92}
$$
where $e$ is the residual norm and $c_*>0$ is fixed, then by time
$kH^{10}$ there is a point with $e\le H^{-V}/\sqrt k$.
The constant $c_*$ can be any fixed positive number along a
subsequence, affecting the onset only. The bounds in the proof apply on prefixes. The endpoint requires the stated duration.

*Proof.* The following decomposition removes the slow scalar mode.
Put
$$
 \lambda=b(U-\tau)/(p+b),\qquad
 a_i'=a_i-\lambda/b,\qquad T_0=U .
$$
Use $w,h,c_0,g$ of Lemma 2 with these modified data. The true field is
$h+\lambda F$. The feature representing $F$ is the constant one
minus the sum of the centred pole features divided by $b$.
Its squared norm is $1+p/b$. Orthogonal projection gives
$$
 e^2=w^2+(1+p/b)\lambda^2,\quad
 \sum_{i\in I} h(e_i)=(p+b)c_0,\quad
 |c_0|\le Cg/\sqrt k+C w^{1/3}Q/k .
\tag{93}
$$
For the last bound sum the cap proof of (77) with the local $L^2$
field norm on each disjoint cap. Here $|\lambda|\le C H^{104}/k$ on the tests below, so $a_i^\prime\in[1/2,2R]$. The adjusted target has mean $\sum a_i+\tau+\lambda$ and $h(e_i)$ agrees with the original pole field. Indeed $U-\tau=(1+p/b)\lambda$ and $F(e_i)=0$. The gradient of $w^2/2$ is the
one given by $h$, since the removed component is orthogonal.
Write $v$ for this gradient and $v_F$ for the gradient of $U$.
We have
$$
 \|v_F\|^2=4U+O(Q),\qquad
 |\langle v,v_F\rangle|\le
 C(\sqrt Q\,g+w^2+U|c_0|).
\tag{94}
$$
Indeed $F(1-F)+|\nabla_s F|^2\le C\sum z_i^2(1-z_i^2)$
by Taylor at the poles and at zero and the bounded field derivatives
of the pole sum by (6) and the covariance bound.
Outside $|z|\le\sigma$, $\int F^2\le C_\sigma Q$ on that region.
Inside replace $F$ by 1 for the radial pairing at cost $C\sqrt Qg$.
The centred radial integral there is bounded by $C\sqrt Qg+Cw^2$
by the angular replacement in Lemma 2. Its mean term costs
$C U |c_0|$ since $F\ge1-\sigma^2$ there. This proves (94).

We give powers to clarify the bootstrap. Increase $V$ to at least
200. Test $Q_*\le H^{-M}$ with $M>10V+5000$,
$c_*/2\le U\le 2H^{104}$ (decrease $c_*$ to at most $1/2$),
and $w\le H^{-M}$, taking $L>3M$. All exponentially small errors
in derivatives of scalar functionals below are denoted by $\zeta$,
bounded by $e^{-c x}$ with a possibly decreased $c>0$.
This follows by Cauchy-Schwarz in rows and bounded fields, with
polynomial factors in $k$. Put $w_0=H^{-2V-500}/\sqrt k$.
When $w\ge w_0$, (76), (93), $Q\le C H^{-M}$ yield
$$
 w^2\le C H^{-M/2}g .
\tag{95}
$$
In fact the mean error in (76) is bounded by
$C(|c_0|+Q)(g/\sqrt k+Q/k)$ with $|c_0|\le w$.
The $1/k$ term is $o(w_0^2)$.
On the entire test interval, by (93), (94) and $|\lambda|\le C H^{104}/k$,
$$
 (w^2/2)' \le -g^2+C H^{104}k^{-1}
 (H^{-M/2}g+w^2+H^{104}(g/\sqrt k+H^{-M}/k))+\zeta .
$$
Thus for $w\ge w_0$ it is at most $-g^2/2$ by (95), since
$g\ge c H^{M/2}w_0^2$. Below $w_0$ this gives
$(w^2/2)'\le-g^2/2+C H^{210}(H^{-M}/k^2+w_0^2/k)+
C H^{420}/k^3+\zeta$. In particular $w$ cannot cross $w_0$
upwards. Above it the path integral of $g$ costs at most
$C H^{-M/2}\log(2/w_0)$ by (95) and the energy derivative, and
the time to reach it is at most $C H^{-M}w_0^{-2}$ if available.
Below it integrate the last bound over at most $kH^{10}$ and use
Cauchy-Schwarz. This gives on every prefix
$$
 \int g\le C H^{1-M/2}+O(H^{-2V-300}),\qquad
 \int |c_0|=o(1).
\tag{96}
$$
The second assertion follows from (93). More explicitly, on the part below $w_0$ the four polynomial contributions after taking square roots are $O(H^{-2V-495}+H^{115-M/2}+H^{-2V-385}+H^{220}/\sqrt k)$. The equation
$U'=-\lambda\|v_F\|^2-\langle v_F,v\rangle+O(\zeta)$ has integrated
absolute forcing off the first term $\le H^{-2V-150}$ by (94), (96)
and Cauchy-Schwarz in rows. The first term points to $\tau$,
giving strict improvement of the $U$ test. Indeed $\sup\|v_F\|\le CH^{52}$, so the integrated absolute perturbation is at most $CH^{52}\int g+O(kH^{10}e^{-cx})$. Divide by $U$ and
differentiate $|\log(U/\tau)|$ to get
$\int|\lambda|\le C_1\log H$ by $\|v_F\|^2/U\ge3$.
Here $C_1$ is absolute for sufficiently large $H$ even if $c_*$
is small. Indeed the initial absolute logarithm is at most $104\log H+|\log c_*|$ and dividing the integrated perturbation by $c_*/2$ still gives $o(1)$ for each fixed $c_*>0$. Hence (90) improves the defect test for $L>3M+C C_1+10$.
The $w$ test improves by the derivative bounds. This closes by
continuity. At time $kH^{10}$ the scalar equation with damping
$\ge c c_*/k$ gives $|U-\tau|\le H^{-2V-140}$, and $w\le w_0$.
Use (93). This proves Proposition 4. $\square$

We justify the projection in the application $kH^{C_*}\le x\le k^B$ when a further group remains.
Take $I$ all learned lines through the current date. On the first
$kH^{10}$ units after a transition we are a fixed fraction of $x$
before the next date, choosing $C_*>12$. (10) on the Gaussian
cut bounds later ratios by $e^{-c x}$. Off span the covariance norm is at most
$S_f/(d-k)$ by rotation. Thus omitting the outside dot product
costs $e^{-c'x}$ in values uniformly by Cauchy-Schwarz, and in
spherical gradients by first differences using bounded second derivatives. The lost squared norm is bounded by
the difference of the two student double integrals, also exponentially
small. Add back the later centred teachers on the good labels with
exponentially small value and gradient. The product cuts used below
have exponentially small bad mass even after evolution. On such
plateaus the bounded field and $S_f=O(k)$ follow independently
from (7), monotonicity, the quadratic tensor and the covariance
estimate above, because the entry reduced loss is small.
The lifted flow is evaluated on actual labels, without projecting
their dynamics.

## Repeated small transitions when $kH^{C_*}\le x\le k^B$

### From reduced accuracy to a start

Use $t_a=x/(2a)$.

The following preparation uses the full mean-replaced residual, with
no conditional projection in measuring its norm. Write $N=na+\tau$
for the remaining weight at a small date ($n$ lines of weight $a$,
$\tau$ later weight). All remaining groups are small, so
$1\le N\le H^{102}$. Fix an input exponent $D$ as large as required,
and take $t_s=t_a-F_0 H/a$ with $F_0$ large depending on $B$ and
the desired errors. Suppose at some earlier time on this plateau
the residual norm was $\le H^{-V}/\sqrt k$, with $V>10D+100$.
We need the following data at $t_s$.

* On the original labels separate old signed classes, a principal
class and a bad class. Old classes have total absolute pole mass
error, integrated squared chord to their respective poles, and
maximum chord all at most $H^{-D}$. The principal class has mass
$N+O(H^{-D})$ and old projection at most $H^{-D}$ in length.
The bad class has mass at most $H^{-D}$.
* For every class the mass law in the arriving Gaussian marks $q$
is a constant times standard normal law up to relative $O(k^{-10})$
on the cut. For every label on it, with $y$ true complementary
length,
$$
 u_j/y=k^{-F_0}q_j(1+O(k^{-10}))\quad(j\text{ arriving}).
\tag{97}
$$
In particular $y=1+O(H^{-2D})$ on the principal class and $y\le1$
everywhere. One can cut further to $|q|\le H^J$ for any fixed
$J>110$, discarding mass $\le e^{-cH^{2J}}$, including across
the old classes. This further discard is used only through the
polylogarithmic transition, choosing $2J$ larger than its duration
exponent. At the next plateau use all the labels again.

Use the independent product cut described for long gaps with each group norm at most $x$ and the complementary tolerance of (8). Since $k=o(x)$, (4) and (9) give discarded mass
$O(e^{-c x^2})$ up to any fixed multiple of $x$ (the integrated
log cost is $O(kx+x)$). This cut is for the comparison, independent
of the earlier membership cuts.

At every $0\le t\le t_s$ the waiting trace is at most $C S_f(t)x^2 e^{-2a(t_a-t)}+O(e^{-c x^2})$. From time one this is $\le C k x^2 k^{-2F_0}+O(e^{-c x^2})$. Apply (7) from the accuracy time to any subsequent endpoint through $t_s$. For (97) integrate (8) from zero using the first bound, $\int S_f\le C(kx+x)$, nonlinear excess $\le C x^3 k^{-2F_0}$ and student and complement cost $\le C(kx+x)x k^{-F_0}+O(e^{-c x})$. At earlier times replace $k^{-F_0}$ in the leading ratio by $e^{-a(t_a-t)}$.

Compare with all remaining marks zeroed in the same actual field,
using the comparison for (61). On the last plateau after the stated
accuracy, the restricted Hessian is $\le1/8$ by the local second
difference proof, with the centred waiting teachers removed
(their restriction is constant). After a small transition this
already holds from its small-loss exit through that plateau.
On earlier large-group intervals the following accounting suffices.
Put strips of width $C_B H+C\sqrt k$ on both sides of each earlier
date through the last large hit, large enough to contain activation
and hit by (58) and the waiting bound in the ordinary transition. Up to that hit
the full field has bounded spherical derivatives through order two
from reset by the ordinary transition. Before reset use the initial interval and the covariance
bound in Lemma 1, with empty learned set. Off the strips the
integral of the learned restricted Hessian from reset through that
hit is $O_B(H)+o(1)$. Indeed the pole discrepancy is bounded in Hessian by
$C\max_{\rm learned}|p_i-a_i|$, and the background by
$C\max_{\rm learned} b_i+C S_f/(d-k)$ on that restriction,
by the covariance bound in Lemma 1 applied to the restricted
second moments. The assigned chord and tail errors cost $o(1)$
in integral by the ordinary transition with sufficiently large assignment exponent.
For each learned group integrate from hit by (24), (30) as used in
the ordinary transition, summing over the bounded number of groups. Inactive teacher
terms vanish identically on the restriction. On the extension
from the last large hit the same conclusion is (64) and (60).
For the convolution to the first small start we require a pointwise
small Hessian on the last fixed fraction of the gap. This follows
by the extraction in the next paragraph and (7). Strips about
earlier small dates cost $H^{O(1)}$ in total by the bounded field
proved below. These estimates are used inductively only
after completed transitions.

For the first small start use the full-start preparation through (64) with $F=F_0$.
In the middle third of the date gap, at some point the integrand
of (64) is $\le C_B H/x$. The residual norm there is
$\le C_B\sqrt k H/x+O(k^{-10})$. Centred pole errors use
orthogonality, and the squared centred norm of the background
is bounded by $b$ times its squared covariance Frobenius norm
by the kernel series, with each learned entry $\le C_B H/x$, negligible
waiting entries and off-span entries $\le S_f/(d-k)$.
The chord and tail errors cost $O(k^{-10})$ by choice of powers.
This supplies the accuracy above if $C_*>V+3$ and explains the
use of a power of $H$ multiplying $k$ in (1).

For precision in the comparison use $\sigma=k^{-C_2}$ in the weighted comparison
as for (61). Choose $C_2$ so $Ck\sqrt\sigma<1/8$, and enlarge
the strip margins for (10) on both paths. Off strips the
coefficient for $d_{\mathcal I}+\sqrt\sigma l_{\mathcal J}$
in the weighted comparison is at most the restricted Hessian bound plus $1/8$.
Inside strips use the distance on all earlier coordinates and complement and keep the
still needed log differences **weighted by $\sqrt\sigma$**.
The distance has coefficient $O(1)$ there and the log derivatives
cost at most $Ck\sqrt\sigma$ times distance plus forcing, by the
quotient proof following the full distance comparison. Thus the extra integrated
coefficient through earlier dates is $o(x)$, with only polynomial
losses at changes of variables. Before reset the empty restriction
has zero Hessian and the constants for $t\ge1$ in the quotient
argument are $\le Ck$ by (9). Use the unit-interval proof of
(61) for the initial error. With $G$ the norm of the remaining
marks the forcing is $\le CkG e^{-a(t_a-t)}$. The convolution
in the weighted comparison therefore gives exponentially small error up to the
start of the final fixed fraction of the gap (integrate the kernel
$e^{(t-s)/4+o(x)}e^{-a(t_a-s)}$). On this last fraction the full distance comparison
has coefficient $\le1/8$. Integrating also the log mass difference
gives at $t_s$
$$
 d_{\rm old}+|\log(r/\bar r)|\le k^{C_3}Gk^{-F_0}+e^{-c x}
 \le k^{-30}
$$
by increasing $F_0$. Here $C_3$ depends on $B$ and the fixed
data. All distance estimates use the normalized old plus complement
projection as in the full distance comparison. This proves the required analogue of
(61).

For assignment use the reference direction just obtained. The
second and fourth tensor bounds give $\sum D_i\le C H^{-V}$ on
learned axes and $\sum|B_i-a_i|\le C H^{-V}$. As in the proof of (61),
the classes given by a square $>1/2$ have summed absolute mass
errors and total squared chord error $\le C H^{-V}$, and the
rest have integrated old square $\le C H^{-V}$. These estimates
transfer to the reference measure by the comparison, including
the omitted waiting norm by (97), with $O(k^{-9})$ loss (apply
the moment estimates before making the cut). Retain as assigned
only chords below $H^{-D}/2$, as principal only old lengths below
$H^{-D}/2$, and put the rest in the bad class. Markov's inequality
proves the stated errors. The class decisions and reference
masses are independent of all remaining marks on the product cut,
giving the relative law and the last Gaussian discard by its
exponential moment. All classes respect the symmetries.

More explicitly, transfer moments before making class decisions. The integrated error from normalizing and comparing projections is at most $O(k^{-9})$ even summing over axes. On the reference apply $|{\bf1}_{t>1/2}-t|\le2t(1-t)$, with squared chord at most $2(1-t)$ on the cap. The extra thresholds then discard $O(H^{2D-V}+k^{-9}H^{2D})$. The last mark cut costs $O(k\,2^{n/2}e^{-H^{2J}/4})$. All labels participate again after this transition.

### Small transition to logarithmic precision

**Proposition 5.** Under the preceding start, including the mean and later ratio estimates, for each fixed $L$ one can
choose $D$ so that within $H^{O_L(1)}$ of the date the reduced
norm and $Q$ for the enlarged learned set sum to at most $H^{-L}$.
Moreover $c_*\le U\le H^{104}$ there for some fixed $c_*>0$
on a further subsequence. The field through spherical order two
is bounded uniformly. Only the small norm is needed at the last
date.

### Reduction and old classes

**Proof.** Use $s=t-t_a$, $\nu$ all good labels outside the assigned old
classes (including the bad class), $R_\nu=\int d\nu$,
$z$ the arriving coordinates, $y_*=\sqrt{1-|z|^2}$.
Use the centred projected field $h_n$ of (70) on $\nu$, with
norm $w$ and gradient norm $g$ of Lemma 2, $p=n$. We give the
perturbation estimates since replacing old chords with maximum
error times $k$ would invalidate the estimate.

Take horizon $H^T$ from the start, $T$ sufficiently large after
$L$, and $J>T+110$ in the preceding preparation. Use the extra mark cut throughout
this window. Even at bounded log rates its discard costs
$\le e^{-cH^{2J}}$, decreasing $c$. Later projections on good
labels cost $e^{-cx}$ by (10), even as ratios to $y$.
Let $P_i$ be the old assigned masses, $\eta_i=P_i-a_i$,
$l=2(A_{\rm tot}-S_f)$, $\rho$ the largest assigned chord,
$Z_o$ the integral of the squared assigned chords, and
$r_o=\int |u_{\rm old}|^2d\nu$. Test
$$
 R_\nu\le H^{T+210},\quad
 \rho+Z_o+r_o\le H^{-A},\qquad
 |l|+\max|\eta_i|\le H^{-A/2}
\tag{98}
$$
where $A$ is large after $J,T$ and all fixed clock powers, and
$D$ large after $A$. At the start the tiny mean follows from
the reduced norm in the preceding preparation. The reduced energy including the arriving
teachers is $bna^2/2+o(1)$ by (7) and (97). Throughout the
window it is at most that plus $o(1)$ by monotonicity and later
trace. Therefore each new $B_j\le C$ by the quadratic tensor bound and permutation
symmetry. The other covariance entries are bounded by (98) and
the off-span symmetry. This gives bounded fields on the tests. Test the discard bound simultaneously, decreasing its exponential constant, so bounded rates strictly improve it.

The old pole star equations (68) and (69) hold with
$$
                 \sum|e_i|\le C(Z_o+r_o)+e^{-cH^{2J}} .
\tag{99}
$$
Indeed evaluation at a pole costs $\int J(u_i)d\nu\le b\int u_i^2d\nu$,
and replacing assigned sources at these tests costs in sum at
most $C Z_o$ by $b-J(u_i)\le C(1-u_i^2)$ on the own cap and
the quadratic bound elsewhere. Averaging the actual test within
an assigned cap costs its own mean squared chord times $C$, since
the pole is stationary in angle and the Hessian is bounded.
All $P_i$ are bounded below. For discarded mass include its
derivative in the centre equation. Hence (69) with this forcing
and $|R_\nu'|\le C R_\nu$ gives
$Y=\sum|\eta_i|+|l|/2\le H^{2T+220}$, then, apart from the initial transient detailed below,
$|l|\le k^{-1}H^{2T+230}$, and
$\max|\eta_i|\le C H^{-A}+O(k^{-1}H^{2T+230})$ by scalar damping.
For the initial transient add $5H^{-V}k^{-1/2}e^{-ck(t-t_s)}$
to the centre bound and $O(k^{-1/2})$ to the leaf bound.
In particular $\sum\eta_i^2\le Y\max|\eta_i|$.

The error in the field from replacing old sources by their poles
is $O(Z_o)$ in value by Taylor in the source with bounded
spherical Hessian of the individual kernel and cancellation of
the transverse first moment by reflections. The pole mass error
in centred value is $\le b\max|\eta_i|$. Projecting $\nu$ to
the new coordinates in the kernel costs at most
$C\sqrt{R_\nu(r_o+S_f/(d-k)+e^{-cx})}$ in value by covariance
and Cauchy-Schwarz. The difference of spherical Hessians of the
fields is Lipschitz with constant $O(1+R_\nu)$, independently of
$k$. For the old sources this follows from the local great circle
third derivative bound and bounded covariance (directional second
differences suffice). For projected sources use the orthogonal
lift. Thus second differences at step $H^{-A/10}$, and first
differences, give spherical errors through order two
$\le H^{-A/20}$ for large $A$ relative to $T$. By reflection
as after (36) the angular log errors, also for each old and
off-span coordinate, are $\le H^{-A/25}$. Here compare after
removing later centred teachers. On good labels their contribution
to old and new log rates is exponentially small, and in the
$y_*$ average it costs $C|u_{\rm later}|^2/y_*^2$ by the kernel bound.
Consequently the value, log mass, angular velocity and divided
angular equations of (70) hold to
$\varepsilon=H^{-A/30}$, including on tests from old classes.
In particular old and true complementary moduli divided by $y_*$
have absolute log speeds $\le C\varepsilon$.

The full reduced norm differs from $w$ by at most $H^{-A/40}$.
For the old directional error alone, the centred output difference
from collapsing the assigned classes has squared norm bounded
by $C Z_o$. Pair its field with each actual source minus its pole,
using bounded Hessian and pole stationarity for that difference
field. Use orthogonality for $\eta_i$, the centre estimate and
the student double-integral difference for $\nu$ as in (72).
These estimates also justify all projections without an assumption
on the conditional rotation of a cut class beyond off-span
permutations and reflections. Since $|h_n|\le C |z|^2$,
$|R_\nu'|\le C n+C\varepsilon R_\nu$, strictly improving the
mass test. The principal part of $r_o$ is at most
$4H^{-2D}R_\nu$ by the divided comparison.

### Entry to the local regime

Use the centred transition argument with $\lambda=1$ and incoming mass $L_b=N$ in place of its $L$. Put $K=L_b+n+2\le2H^{103}$. At $K\to\infty$ use (73) at $s_0=-F_1\log K/a$ and the diverging case through its $K^8$ extension. In (73) replace the $H^{-8}$ error by $O(H^{-D})$ and $k^{-.03}$ by $O(H^T\varepsilon)$.

Indeed $y/y_*=1+O(H^{-2D})$ initially on principal labels,
and is at most one on bad labels. In the log ratio to $y_*$
the pure teacher excess is $\le C|z|^2$ and the paired student
term is nonnegative by the sign pairing in (8). Thus up to $|q|e^{as}\le c_0$
one has $|z|/y_*\le C|q|e^{as}$ by first contact and thereafter
bounded log mass rates, giving the polynomial tilt
$C(1+|q|e^{as})^C$. Integrating it against the Gaussian law gives
$\int |z|^2d\nu\le C K^2 e^{2as}$ up to $s_0$, by the incoming argument.
For $|z|\le1/2$ the paired term costs $\le C\int v_i^2d\nu$
by the sign pairing in (8) on the projected ball. Integrate for the lower ratio,
keeping the common initial factor $y/y_*$ on bad labels. This
gives exactly the input of the centred clock, including the factor $f$ in the upper charge proof.

* (74) holds with $C_0=1$. The cut $|q|\le K^2$ in the centred clock
is inside our extra cut since $K^2\le 4H^{206}$. The relative mass errors of the preparation are smaller
than every required inverse power of $\log K$. The Gaussian level
and bin estimates are multiplied by $1+O(k^{-10})$ on each class,
with the bad prefactor at most $H^{-D}$. The exceptional mass
$e^{-cH^{2J}}$ is negligible even relative to bins $e^{-K-O(\log K)}$.
* Use exactly the centred clock with equal moments, cut $(\log K)^5$, grid
$K^{-6}$ and assignment exponent $D_c$ chosen there for horizon
8, then $F_1$. The new additive rate errors in (13), (14), (43)
are $\le C\varepsilon$ on this interval. In the centred clock the errors
$k^{-.04}$ are used as additive rates or integrated over at most
$O_{F_1}(\log K+\sqrt K)+K^8$ units, including in the lift,
the pole comparison and the continuation tests. They may here be
made $\le K^{-100(D_c+F_1+100)}$ by the choice of $A$.
The deleted tails at $K^2$ and at the chi-square cut are charged
as in the centred clock up to hit, then by the integrated extension bound,
not by constant rates through $K^8$. Thus the preactivation bound
$C_{F_1}\log K/K$ on $\int b_c/L_c$, (47) for the bins
$\lceil(\log K)^{30}\rceil,\lceil\sqrt K\rceil$, and the
(57) sum with gain $(1-\kappa_A)w_{\rm level}$ apply unchanged
by the proof in the centred clock. In particular the bad labels need not pass
a lower comparison without their factor $f$. Here $H^{-D}$ in
the artificial-floor charge can be made smaller than $K^{-20D_c}$
times any required fixed inverse power of $K$. No factor $k$
is used in these clock estimates.
* Two quantitative consequences at the time selected in the last
half of that extension are
$$
 w\le C K^{-6},\qquad
 \int y_*^2d\nu\ge L_b/2,\qquad R_\nu\le C K .
\tag{100}
$$
Indeed the integrated estimate in the diverging case gives $b_c+|p_{\rm pole}-a|\le
C\log K/K^8$ somewhere in that half by its integral bound,
and the norm costs $\le Cn(b_c+|p_{\rm pole}-a|)$ plus
$O(K e^{-D_c\log K/3})$ by the chord and unassigned tests.
The retained $M_c=(1+o(1))L_b$ follows by the integrated
complementary errors in (43) at scale $K$ and the initial Gaussian
normalization. This proves (100) with slack.

We give explicitly the old tests used concurrently here. The
bad contribution to $r_o$ through this exit is at most
$H^{-D}K^{C}$. Before $s_0$ use the integrated polynomial tilt,
and subsequently the squared off-block row estimate at the end
of the diverging case. In detail (13) and (52)
in the equal-moment representation bound the positive half log
rate of mass times $y_*^2$ by
$C(p_{\rm pole}-a)_++C b_c/L_c$ plus integrated-small errors
through hit, with bounded integral. After hit use (60) with
integral $O(\log K)$. This applies to every good test, including
assigned new tails, with the extra $C\varepsilon$ here.
For old assigned labels compare ratios to their own old axis.
Non-new transverse components other than later ones grow by
$\le2$ by the divided bounds. Later components are negligible
relative to $y$. For new components before $s_0$ the upper
rate is $a+C|z|^2+C\varepsilon$ by the sign pairing in (8). Their initial ratio
is at most $C k^{-F_0}|q_j|$ times the initial chord.
From $s_0$ use the last pole comparison in the centred clock, namely the
upper log rate
$$
 a-b_c-p_{\rm pole}+(a-p_{\rm pole})(U_{\rm W}(z_i)-1)
             +O(\varepsilon+K^{-D_c/5}),
$$
where $U_{\rm W}$ is the arcsine quotient. The first three linear terms
integrate to at most $\frac12\log(C/b_c(s_0))+O(1)$ by (14),
the own correction costs $O(H^T\rho^2)$ on the tests.
Hence the chord grows by a factor at most $H^{J+C}$ from its
own initial value. The assigned mass multiplier is bounded by
two, since $|h_n|\le C\rho^2$ there. This improves the maximum
and integrated chord tests, taking $D$ large. These are prefix
bounds, using the incoming-grid continuation of the ordinary transition.

When $K\le K_0$ on a subsequence, $L_b=na+\tau\in[1,K_0]$ bounds the remaining count. Pass to fixed remaining counts and converging occupied values, so $n$ is fixed and $L_b$ converges. Keep the actual $a,L_b$ in all estimates. Choose the fixed comparison parameter below using $K_0$ and $R$. Indeed $na\in[1,RK_0]$, the incoming mass at $s_c$ is bounded in terms of these bounds by the Gaussian tilt, and the error in the integrated mass identity is $O_r(H^{T+210}\varepsilon)=o(1)$ for fixed $r$. Thus the prefix slope, additive constant and bin bounds below are common on this subsequence. Use the bounded
case of the centred transition, (75) and the near-pole contradiction, with an
arbitrarily large **fixed** $r$ in place of $H^\epsilon$.
For precision, take $r\ge n$ large relative to the fixed upper
and lower bounds on $L_b$, with $\sqrt{2/r}$ below the thresholds of Lemmas 2 and 3, including (103).
The incoming comparison at $-1000\log r/a$ and $-10\log r/a$
has the same bounds with $\varepsilon H^T=o(1)$.
The identity (75) gives the prefix lower bound
$c(s-s_c)/r^2-C$ while the centred energy exceeds $1/r$.
The bin $r^{50}\le q_1\le2r^{50}$, $|q_j|\le r^{-200}$ otherwise
has the required mass $\ge e^{-r^{120}}$ at $s_c$ since
$L_b\ge1$. The transverse and potential estimates following
(75) then give gain $\ge\exp(c r^{398}-C)$ at $r^{400}$
if there is no exit, impossible since the mass grows at most
linearly by the improved mass estimate. Choose $r$ so that
$\sqrt{2/r}$ is below all these local thresholds. The exit and all
multiplier bounds after the incoming comparison now cost fixed
constants. Before it use the incoming tilt and the old chord
comparison above. In particular (98) improves through this
exit too. There is positive mass with $|z|$ as small as any
prescribed fixed constant at exit. Restrict $|q|$ to a sufficiently
small fixed ball, use the incoming comparison and the bounded
angular log and mass rates over the remaining fixed interval.
This assertion is uniform in the location of that exit.

### Improving the exit

Continue the projected comparison until $w\le w_1=H^{-L-300}$
(increase $L$ to at least 200). At a local entry already below
this value stop at once. In the rest of the argument write $w_b$
for the norm at local entry, and take $T>2L+2000$. The lifted
projected energy satisfies
$$
 (w^2/2)'\le-g^2+C\varepsilon\sqrt{R_\nu}\,g\le-g^2/2
 \qquad(w\ge w_1)
\tag{101}
$$
by Lemma 2, increasing $A$ sufficiently. This is just the
differential of the projected output along the actual labels
of $\nu$, whose membership is fixed regardless of internal clock
assignments. In particular the local threshold persists. Integrate
$g\ge c n^{-1/4}w^{3/2}$ in (101) to get
$$
 \text{duration}\le C\sqrt n/w_1,\qquad
 \int g\le C n^{1/4}\sqrt{w_b},\qquad
 \int w^{4/3}\le C\sqrt n\, w_b^{1/3}.
\tag{102}
$$
For the last two estimates integrate respectively
$C n^{1/4}w^{-1/2}(-w')$ and $C\sqrt n\,w^{-2/3}(-w')$.
Both integrals are bounded, tending to zero in the diverging
case by (100). Also the row path length on $\nu$ costs at most
$\int(g+C\varepsilon\sqrt{R_\nu})$ on the lifted sphere with
lengths included. Thus $\sqrt{R_\nu}$ and
$(\int y_*^2d\nu)^{1/2}$ change by at most this amount.
For $K\to\infty$ this preserves a fixed lower bound on
$\int y_*^2d\nu$ and $R_\nu\le C K$.

To continue the old tests, use (91) with $c_0=0$ on the new
block. By (77), $D_i\le Cw$ and $\sum J_i\le b$, so
$h_n\ge-C(g+w^{4/3})$ on **all** tests. The mass multiplier
is therefore bounded by a fixed constant by (102).

For bounded $K$ the bad mass at local entry is $O_K(H^{-D})$, which suffices. For diverging $K$ charge each bad label at its first new assignment or at hit if still unassigned. The preceding level estimates with the bad prefactor bound the sum of these charges by $H^{-D}K^C$. Freeze at hit. Unassigned bad mass gains at most $K^C$ through local entry. On a label assigned to $i$, propagate the squared row length transverse to $i$, namely $r(1-z_i^2)$ where $r$ is its squared length. From assignment through hit each other new row coordinate has upper log speed
$$
a-b_c-p_{\rm pole}+C(1-z_i^2)+\mathcal C(u)+O(\varepsilon+K^{-D_c/5})
$$
by (13), (15). For the complementary row length use just $\mathcal C(u)$ plus the error. The common positive part has bounded integral by (52), the chord stays small, and the linear term integrates to at most $\frac12\log[b_c(t)/b_c(t_{\rm ass})]+O(1)=O(1)$ as an upper bound by the active waiting floor and (14). Thus the transverse square costs at most a constant times the assignment charge. Through the extension mass and chord gain at most fixed powers of $K$ by (60).

At local entry these labels are in their new pole caps and their integrated squared angle is $\le H^{-D}K^C$. Thereafter use the centred pole derivative estimate of Lemma 3. In lifted coordinates the velocity difference on every transverse component is at most $C\varepsilon$ times its modulus, including $y_*$. Differentiating the norm of the transverse vector and taking arcsine gives $r_i'\le C(g+\varepsilon)r_i$ in the cap for the angle $r_i$ to the assigned pole.

By (102) this keeps the labels in the caps, with $r_i(t)\le C r_i({\rm entry})$. Use the bounded mass multiplier and $|u_{\rm old}|^2\le\sin^2 r_i$. The total bad contribution is $\le C H^{-D}K^C$ on every prefix.

Indeed the transverse upper bound follows by adding half the log mass rate to the angular log rate, dropping the nonpositive divided higher student term and using $G(z_j)\le b z_j^2\le b(1-z_i^2)$ for $j\ne i$. The same bound on each component gives the bound on their squared sum without a dimension factor. On an old assigned label the new upper log
rate relative to an old axis is at most
$C g+C|z|^2+C\varepsilon$ by (77), the kernel series, (8) and (98).
Thus all earlier chord bounds lose at most a constant.
This completes the bootstrap. The times in (100) to (102) and the
incoming duration fit strictly inside the tested horizon.

For bounded $K$ we still need the positive lower bound.
On the small fixed ball of labels described above let
$r_1=\arcsin|z|$. For $r_1$ sufficiently small the derivative
proof of Lemma 3 at zero gives
$$
 \partial_{r_1}h_n\ge -C g r_1,\qquad
 h_n\le C g+C r_1\partial_{r_1}h_n .
\tag{103}
$$
To prove the second estimate, each mixed term of $W_*$ grows
as a power of $\sin r_1$ of degree at least four, and the pure
difference at $s=|z_i|$ is $\le C s^2 v_i^2(1-v_i^2)$
by the kernel series, since $b t^2-J(t)\le C t^2(1-t^2)$ by the finite
endpoint derivative. The pure derivative lower bound in Lemma 3
therefore controls the pure value times a constant after
multiplication by $r_1$. The pole terms in (91) cost $Cg$ above
in value by the upper bound in Lemma 3, and their adverse radial
derivatives cost $C g r_1+C w^{1/3}\sum D_i z_i^2/r_1$ by (77).
Absorb the second term with half the pure derivative, decreasing
the local threshold once. This proves (103).
Since $r_1'=-\partial_{r_1}h_n+O(\varepsilon)$, the first
estimate and (102) keep the selected labels inside this small
region if their fixed starting ball is sufficiently small.
Integrating the second estimate gives
$\int h_n\le C\int g+C r_1(0)^2+C H^T\varepsilon$
with time zero at local entry. Their mass thus stays bounded
below by a positive constant, proving the desired assertion
also for bounded $K$.

Finally $U$ on the enlarged learned set is at least the integral
of $1-|z|^2-|u_{\rm old}|^2$ over $\nu$, and at most
$R_\nu+C Z_o$ plus negligible mass by the quadratic vanishing
of $F$ at each old pole. The old part of $Q$ is at most
$C Z_o+r_o$ plus negligible mass. For the new axes use
$C\sqrt n\,w_1$ on $\nu$ and $C Z_o$ on old classes.
Together with the norm comparison this proves (92) at the
requested power, including the upper bound on $U$.
This completes Proposition 5. $\square$

### Choice of intermediate powers and iteration

At least one group is large eventually since $q\le Q_{\max}$ and $Q_{\max}H^{100}=o(k)$. Include every date through the last such group in the full start. Suppose $s$ small groups remain. At each subsequent date use the preceding reference classification anew. The total remaining count is $O(H^{100})$ and weight at most $H^{102}$. Work backwards for each discrete pattern defined above.

At the last small group ask for $L\ge200$ in Proposition 5.
At a nonfinal small group take the required output $V$ of
Proposition 4 from the next start, increasing it by two for
propagation and projection. Take $M>10V+5000$ in Proposition 4 and then
$L$ as there. The lower bound $c_*$ along bounded subsequences
does not enter these exponents.

In Proposition 5 fix the clock powers $D_c,F_1$ as in the centred transition with
$C_0=1$, then $T>2L+2000$, $J>T+110$, then $A$ sufficiently
large for all the displayed power comparisons (for instance
$A>10^7(T+J+D_c+F_1+L+1000)$ suffices for the rate errors).
Take $D$ larger than $10A$ and large enough to absorb the fixed
powers of $K$ in the old estimates and clock charges using
$K\le2H^{103}$. The powers in those estimates depend only on
the clock choices and alphabet bounds, independently of $D$.
Take $V>10D+100$ for the preceding plateau in the preparation.

For the large groups take the horizon and cuts through (64), first horizon exponent $>B+10$, then assignment
powers, then $F_0$ large enough for all omissions, (97) and
the polynomial comparison in the preparation. Only the first small start
uses the large-group extension. The constant multiplying $H$
in the incoming duration can be arbitrary fixed. Take
$C_*$ larger than 12 and than the first-start $V+3$ in every
pattern. Date gaps are at least a fixed positive multiple of
$x$. Thus the first extraction, every transition and each
$kH^{10}$ plateau segment fit as used above.

Starting with the preparation at the first small group, apply Proposition 5,
then if necessary Proposition 4 and the preparation again. Between the end
of Proposition 4 and the next start use the full reduced loss
and (7), as in the preparation. The projection errors there are negligible
at the end of Proposition 4. No cut at $H^J$ is propagated
through a plateau. This proves the claimed continuum conclusion.
All applications on subsequences suffice by extracting from a
putative sequence of failures. In particular the constants for
the bounded-$K$ comparison affect the onset but the bound on
the field uses only the covariance, mean and the fixed weight interval.

Here take $D$ also above $A$ plus twice the chord multiplier power and $103$ times the charge and extension powers of $K$, with slack. The incoming duration $O(F_0H)$, diverging duration $O_{F_1}(\log K+\sqrt K)+K^8$, bounded comparison of fixed length and improvement $O(H^{50+L+300})$ all fit inside $H^T$. Projection and propagation use the two powers of slack between successive dates.

## Deterministic endpoint and width

When $x>k^B$ the long construction ends in reduced energy $\le k^{-2}$. Otherwise, if the last group is large take (18) with $V_0=2$ on the full start. If only one group follows the last large one use the first small exit. If more follow, (1) in the present rank range gives $x\ge kH^{C_*}$ and we use the iteration. The last reduced target is the full target. For growing rank, $x>k^B$ already implies the first alternative of (1) eventually since $H^{C_*}=o(k^{B-1})$.

The deterministic endpoint has normalized residual norm $o(1)$ and time $t_e=O(x+k^6)\le d$ eventually. All constructions through this endpoint take $O(x)$ including waits, except possibly the final full-start extension. With $G(t)=4\|\mathcal H(t)\|_{C^2}$ using the supremum of the sum of absolute value, gradient norm and Hessian norm,
$$
 \int_0^{t_e}G(t)\,dt\le C_G x. \tag{104}
$$
We can take $C_G$ depending only on $\kappa,c_1,c_2$. Up to reset use (9) to (11) and the signed log mass estimate. The centred student contribution integrates to $O(d^{-1/2}(kx+x))$, the teacher contribution to $O_R(x)$ and the mean discrepancy to $O_{\kappa,c_1,c_2}(x)$. At reset the logistic bounds give $|l|\le C_R$, since the nonconstant forcing in $S_f'/(4S_f)$ is bounded by $bR+bS_fd^{-1/2}$ and the initial transient has decayed. At a restart the mass errors give $|l|=o(1)$. In both cases the cuts cost $o(1)$ in mass. The initial bound for $Q$ in (22) is $C_R k$. Doubling it gives $S\asymp k$ and forcing $O_R(k)$ in (23), so $|l|\le C_R$. The rates of positive $b_i,p_i$ in (20) are negative for $X_i$ above a constant depending only on $R$. Thus $X_i\le C_R$ including the negligible jumps. The integrated error tests close this energy bound, also on the extension. The chord, omission and tail estimates therefore bound the true covariance and mean discrepancy in terms of $R$ alone.

In each small window the squared tensor error on the new block is $O_R(n)$ by (7) and the entry estimate. Equality of its diagonal moments gives a per-axis bound $C_R$. The old entries and mean discrepancy are bounded by the simultaneous tests, and off span use $S_f/(d-k)$. On the first long plateau use (63) and the mass estimate following it. On subsequent plateaus use the small reduced residual and its quadratic tensor, restoring the waiting teachers by covariance norm at most $R$. Thus after reset we can integrate a single bound depending only on $R$ over the elapsed time up to the last exit, apart from a possible final full-start extension. This time is at most $2x$ eventually. The dates are absolute times at most $x/2$, the long delays at most $2x^{3/4}$, and the shorter delays $O_U(H+\sqrt k)+H^{O(1)}=o(x)$. On the exceptional extension no teachers are missing and (59),(60) cost $O_U(H)=o(x)$ for every fixed choice. Charge it at most $x$ eventually.

For bounded rank pass to a subsequence of fixed rank and ordered multiplicities with converging occupied values, relabelling the axes in weight order. Apply Theorem 1(A) of `PROOF_FIXED_WEIGHTS.md` under (4) there to the actual normalized list, with weight bound $R$, gap $\Delta/\kappa$ and start bounds $c_1/\kappa,\kappa c_2$. Section 5 there uses actual dates before passage to limits. By (5),(6) there the residual at $t_0=(R+1)x$ is $o(1)$ uniformly at this fixed rank. We take $t_e=t_0$.

The first unit costs $O_R(k+x)$ by (9). For the first date $t_a$, (52) of `PROOF_FIXED_WEIGHTS.md` gives $B_{\mathcal W}\le C S_f e^{-2a(t_a-t)}+d^{-90}$ on $1\le t\le t_a-L_0$, where $\mathcal W$ contains all teachers. Here $C,L_0$ may depend on the fixed rank, gap and other bounds. Since $S_f=O_R(k)$ from time one and the complementary covariance norm is at most $S_f/(d-k)$, increasing $L_0$ gives covariance norm at most one on this interval. In (56) there the student correction then has magnitude at most $b$ and the teacher correction at most $bR$. Differentiating $|\log(S_f/A_{\rm tot})|$ gives
$$
 4\int_1^{t_a-L_0}|S_f-A_{\rm tot}|
 \le |\log(S_f(1)/A_{\rm tot})|+4b(1+R)t_a .
$$
By (9) the initial logarithm on the right is at most $x+O_{k,\kappa,c_1,c_2}(1)$.

On subsequent plateaus (6) there, tested on one and coordinate squares, gives $|S_f-A_{\rm tot}|\le1$ and covariance norm at most $1+R$ outside sufficiently wide fixed strips about the dates. Otherwise a sequence of violations at distances tending to infinity would contradict (6). The total plateau length is at most $(R+1)x$. On the strips (9) and the covariance estimate give cost $O_R(k)$ per unit. Their fixed total cost and the additive constants are eventually at most $x$ for each extracted rank and gap. This proves (104) with a common coefficient.

### Comparison in the full output space

Use $Z_j=z_j/\sqrt{a_*}$, $\xi_b=(b-b_{\rm in})/\sqrt{a_*}$, $\theta=(Z,\xi_b)$ and the Hilbert sum of Gaussian output and linear coefficient. In this section $\mathcal A(\theta)$ denotes the output map, distinct from the alphabet $\mathcal A$. For absolute values omit the second component. Define

$$
 \mathcal A(\theta)=\left(\sum_j |Z_j|^2\psi_{\widehat Z_j},
 \frac{\sum_j |Z_j|Z_j+2\xi_b/\sqrt{a_*}}{\mu}\right),\qquad
 \mathcal A_*=\left(\sum_i a_i\psi_{e_i},0\right). \tag{105}
$$
Denote a differential by $\mathrm d$ and its adjoint by a superscript $*$.

By parity the physical loss is $\ell^2\mu^2a_*^2\|\mathcal A-\mathcal A_*\|^2/2$. By `PROOF_SMALL_SAMPLES.md` (6) the normalized equation is $\theta'=-\mathrm d\mathcal A(\theta)^*(\mathcal A(\theta)-\mathcal A_*)+\mathfrak e/(\ell^2\mu^2a_*^{3/2})$, and the derivative and Taylor bounds `PROOF_SMALL_SAMPLES.md` (5) hold. These are row identities independent of rank.

Put $S_z=\sum|z_j|^2$. Pairing the even residual with one controls $S_z\le C(k+\sqrt L)$, and for ReLU the odd residual controls $|b-b_{\rm in}|\le C(\sqrt L+S_z)$. The event $S_z(0)\le2S_0$ fails with probability at most $2/(md)$ by variance. On it $L(0)\le Cd^2$. Since $\dot L\le-\|\nabla L\|^2/2+\|\mathfrak e\|^2/2$, the possible rise before an increase by one is $O(d^{T+1-2H_{\rm err}})=o(1)$ for $2H_{\rm err}>T+5$. Hence
$$
 S_z+|b-b_{\rm in}|\le Cd \tag{106}
$$
on every available prefix through $d^T$.

Prescribe the continuum residual $R_t$ with zero odd part and let $Y'=-\mathrm d\mathcal A(Y)^*R_t$ from the normalized start. Independent uniform continuum labels with multipliers $\sqrt{\xi_j/m}$, $\xi_j\sim\chi_d^2/d$ independent, give exactly this Gaussian start, using opposite pairs divided by $\sqrt2$ for ReLU. The multipliers persist by homogeneity and the pairs cancel in this prescribed field. Individual continuum squared lengths are at most $(S_0/a_*)e^{C_G x}\le d^{C_8}$ eventually with $C_8=C_G+2$ by (104). With $N=\|\mathcal A(Y)-\mathcal A_*-R_t\|$, independence and $\mathbb E\xi_j^2\le3$ give
$$
 \mathbb E[N(t_e)^2+\int_0^{t_e}N^2]\le C(1+t_e)d^{2C_8-P}.
$$
Thus the bracket is $\le d^{C_9-P}$ with probability $1-o(1)$ for fixed $C_9>2C_8+2$. Both constants precede $P$.

Use the distance inequality `PROOF_SMALL_SAMPLES.md` (13) with (106) and the reference just constructed. Stopping $J_0=\|\theta-Y\|$ at $d^{-4}$, the prescribed part has Lipschitz bound $G$ by the radial and tangential Hessian blocks $2\mathcal H,\nabla_s\mathcal H,2\mathcal H I+\nabla_s^2\mathcal H$, splitting segments through zero. The other gradient pairing with $v=\mathrm d\mathcal A(\theta)(\theta-Y)$ is at most
$$
 -\|v\|^2+\|v\|(N+C(d^{1/4}J_0^{3/2}+J_0^2))
$$
by `PROOF_SMALL_SAMPLES.md` (5) on both components. Complete the square and bound the perturbation pairing by $C d^{-1}J_0^2+C d^{2-2H_{\rm err}}$. The nonlinear coefficient $C(\sqrt d J_0+J_0^2)$ integrates to $o(1)$ before stopping. Integration gives
$$
 \sup_{\rm stopped} J_0^2\le C d^{2C_G}(d^{C_9-P}+d^{3-2H_{\rm err}}). \tag{107}
$$
Choose $P_0$ then $H_{\rm err}$ making this $<d^{-10}$. This excludes contact and gives endpoint output error $\le N(t_e)+C\sqrt d\,d^{-5}=o(1)$ simultaneously for all paths. The endpoint in physical time is $O(x+k^6)$.

### Local descent and exact fit

By `PROOF_SMALL_SAMPLES.md` (33) for these two models at all ranks and widths there are fixed $c_*,c_g>0$ depending only on the weight bounds with $\|\nabla L\|\ge c_g k^{-3/4}L^{3/4}$ for $L\le c_*$. The preceding endpoint gives $L<c_*/2$. Take $A'=\max(A_{\rm acc},112)$, $T>101+3(1+A')/2$ and $H_{\rm err}>2+3(1+A')/4$ in addition to the earlier bounds. On $d^{-A'}/2\le L\le c_*$ the error norm is at most $Cd^{1/2-H_{\rm err}}\le\|\nabla L\|/2$. Hence
$$
 \dot L\le-c k^{-3/2}L^{3/2}. \tag{108}
$$
Integration precludes escape and gives the final-unit bound, since time in the band is $O(d^{3(1+A')/2})$ and no upward excursion from its lower boundary is possible. The smaller early target $2^{-586}k^{-110}$ exceeds $d^{-A'}/2$ eventually. Integrating the derivative of $L^{-1/2}$ to that target when necessary takes $O(k^{113/2})$ additional time. For exact flow while $L>0$,
$$
 (L^{-1/2})'\ge c_g^2 k^{-3/2}/2,\qquad
 -(L^{1/4})'\ge(c_g/4)k^{-3/4}\|\dot\Theta\|
$$
in physical time. At zero loss uniqueness gives stationarity. Loss tends to zero and remaining path length is finite for each problem. Continuity and Gaussian full support give equality everywhere at the parameter limit.

### All sample prefixes and full batch steps

For every finite sample the hypotheses of Lemma 10 accompanying `PROOF_SMALL_SAMPLES.md` (39) hold. It gives existence, continuation and inclusion of the limiting gradient hull in $\mathcal D_n$. The all-prefix estimate of Lemma 11 at `PROOF_SMALL_SAMPLES.md` (40) uses only independent standard Gaussian inputs, with arbitrary directions and slopes. Take $K_s>H_{\rm err}+10$ and $n_0=\lceil d^{2K_s+16}\rceil$.

On its common event `PROOF_SMALL_SAMPLES.md` (40) holds to $d^{-K_s}$ for every prefix $n\ge n_0$. The bound covers products of one unit direction feature with a slope times a unit linear feature, including linear terms and the choices at zero. In particular signs can be chosen after observing the sample. In $S_z+|b-b_{\rm in}|\le d^4$ the residual has sum of absolute feature coefficients at most $S_z+2k\max\mathcal A+|b-b_{\rm in}|\le Cd^4$ with the maximum here over the alphabet.

A radial derivative uses $F(t)=t\sigma(t)$ including at zero and the angular term uses a unit linear feature times the slope. Thus for every empirical choice the row error is at most $Cd^{4-K_s}|z_j|$ and the coefficient error at most $Cd^{4-K_s}$. This gives (3) until first boundary contact and (106) excludes contact.

For steps use $C_{\rm emp}>\max(2K_s+16,24+H_{\rm err})$.

Write $g=\nabla L$ and $p=10$ in the following estimates.

For interpolation consider two physical configurations in the region at distance $J_d=\|\Theta-\widetilde\Theta\|$. Their residuals have modulus at most $Cd^4|X|$ and their difference at most $C(1+d^2)J_d|X|$. Indeed a row feature changes by at most $(|z|+|\tilde z|)|z-\tilde z||X|$ by the activation Lipschitz bound, and summing uses Cauchy-Schwarz. For these two fixed configurations and almost every $X$ under the Gaussian law, the difference of the row derivatives in `PROOF_SMALL_SAMPLES.md` (38) costs at most
$$
 C|X|\left(|z-\tilde z|+\min(|z|,|\tilde z|)
 {\bf1}_{\text{different signs}}\right). \tag{109}
$$
For the smooth factors use `PROOF_SMALL_SAMPLES.md` (8), paying the smaller radius for direction changes, and use bounded slopes for the last term. If a row is zero, omit the last term. For nonzero rows sign disagreement has probability angle divided by $\pi$, at most half the chord and independent of $|X|$. By `PROOF_SMALL_SAMPLES.md` (8) the smaller radius times the chord is at most the row distance. Multiply (109) by the first residual, and multiply the residual difference by the derivative at the second point. Using $\mathbb E|X|^2=d$ gives
$$
 |g_j-\tilde g_j|\le C(d^5 |z_j-\tilde z_j|+d^3|\tilde z_j|J_d),
 \qquad |g_b-\tilde g_b|\le Cd^3J_d . \tag{110}
$$
Also `PROOF_SMALL_SAMPLES.md` (38) bounds the row gradient by $Cd^5|z_j|$ and the coefficient gradient by $Cd^5$. By the preceding empirical estimate these bounds hold for empirical speeds too, with full norm $O(d^7)$ since $\sqrt{S_z}\le d^2$. Thus $d^p$ bounds all the speed coefficients, the full speed and both coefficients in (110) eventually.

Linearly interpolate the full batch steps of length $h=d^{-C_{\rm emp}}$ through $d^T$, using the step ending at or just beyond it. Until first contact with the boundary, displacement from a step start is at most $d^p h$ in full norm and $d^p h$ times the starting radius on each row. Zero rows remain zero. For positive starting radii the ratio of current to starting radius lies between $1-d^p h$ and $1+d^p h$. In (110) take the tilded point to be the step start. The gradient change is bounded by $Cd^{2p}h$ times the starting radius per row and $Cd^{2p}h$ on the coefficient. Combining with the preceding empirical estimate at the step start and converting to current lengths bounds the relative row and absolute coefficient errors by
$$
 2\big(d^{-H_{\rm err}-2}+Cd^{2p-C_{\rm emp}}\big)\le d^{-H_{\rm err}} . \tag{111}
$$
Thus (3) holds almost everywhere through the proposed contact, even on a partial step. Again (106) excludes contact. No continuity of the empirical gradient along the interpolant is needed.

By the choice of $C_{\rm emp}$ the stated sample sizes are at least $n_0$, and
$$
 0\le d^T-d^{-C_{\rm emp}}\lfloor d^{C_{\rm emp}+T}\rfloor
 <d^{-C_{\rm emp}}<1 . \tag{112}
$$

The final-unit estimate gives both conclusions.

### Uniformity

For fixed $P,A_{\rm acc}$ a failure of uniformity gives a sequence with failure bounded below. Extract one rank and dimension regime, fixed rank and counts when bounded, otherwise growing rank with a fixed discrete pattern. For fixed $q$ pass to converging ordered occupied values by compactness of the closed box with consecutive gaps at least $\Delta$. The gap preserves all strict orders and normalization is continuous since the minimum is bounded below. All estimates before limits use actual values. The finite pattern choices in the constants table therefore precede any extraction of incoming sizes. At each actual incoming law pass to a subsequence on which $K$ stays bounded or tends to infinity, and in the latter case separate the two size comparisons in (74).

There are finitely many stages. Bounded incoming constants affect onset or the positive lower mass, while the field bound uses only the mean and covariance estimates. Hence the width exponent is common. The estimates on the resulting subsequence contradict the failure bound. The same extraction applies to the asserted continuum bounds with the selected powers. The initialization and observation events are common to both models, and no union over deterministic data is needed. This proves Theorem 1. $\square$

## Constants in order of choice

| Order | Constants | Dependence and choice |
|---|---|---|
| 1 | $R,\kappa,B_0,\epsilon,\eta$ | Alphabet and start bounds give weight bounds, date separation and the initial interval. Take the cap threshold in Lemma 2, the local radius in Lemma 3 and the physical threshold `PROOF_SMALL_SAMPLES.md` (33) from the weight bounds. |
| 2 | Ordinary transition constants | For each required output fix the horizon $U$ first. Fix the reverse bound and polynomial floors, then $\gamma_A,\xi$, the comparison tolerances and tail level constant, then the probability slack below half the saving. Take $D$ above the polynomial losses, $A_0$ above these and $D$, then $F$ for omissions and input accuracy. |
| 3 | Long construction | Given $V$ use (87) backwards, with ordinary horizons above $V_i+4$. For small groups use $\epsilon=10^{-5}$ in the size split, $C_0>1/\epsilon$, $D_c$ for $C_0$ and horizon power 8, then $F_1$, then old input and ratio powers. Take a common duration power $U$ and $B>4\max(U+10,\max_i V_i+6)$. Fix $V=2$ for the width theorem. |
| 4 | First small group | For fixed $B$ take a fresh $U>B+10$. Choose $D_0>100+C_B+3B$ above all floor losses, then the full-start assignment exponent, then $F$. |
| 5 | Repeated small groups | For each pattern set $L_s=200$. At each date backwards choose $D_c,F_1$ with $C_0=1$, $T_i>2L_i+2000$, $J_i>T_i+110$, $A_i>10^7(T_i+J_i+D_c+F_1+L_i+1000)$, $D_i>10A_i$ also covering the multiplier losses, $V_i^{\rm in}>10D_i+100$. For the preceding plateau take $V=V_i^{\rm in}+2$, $M>10V+5000$, $L_{i-1}>3M+CC_1+10$ from Proposition 4. |
| 6 | $F_0,C_*$ | Choose full-start cuts for the fresh horizon then $F_0$ for all omission and comparison errors. Take $C_*>\max(12,3+\max V_1^{\rm in})$ over the finite patterns. |
| 7 | $C_G,C_8,C_9,P_0,P$ | Use (104) and the log mass and variance bounds. Take $P_0>2C_G+C_9+12$ and at least the thresholds in Theorem 1 for `PROOF_SMALL_SAMPLES.md` (1) and Corollary 1 extending `PROOF_LOG2_SAMPLES.md` (1). Fix any $P\ge P_0$. |
| 8 | $A_{\rm acc},A',T,H_{\rm err}$ | For requested accuracy take $A'=\max(A_{\rm acc},112)$, $T>101+3(1+A')/2$, $H_{\rm err}>\max((T+5)/2,2+3(1+A')/4,C_G+8)$. Increase in this order for `PROOF_SMALL_SAMPLES.md` (32), `PROOF_SMALL_SAMPLES.md` (34), `PROOF_LOG2_SAMPLES.md` (79) and `PROOF_WEIGHTS_SAMPLES.md` (71) including the entry requirements of Corollary 1 extending `PROOF_LOG2_SAMPLES.md` (1). |
| 9 | $K_s,C_{\rm emp}$ | Take $K_s>H_{\rm err}+10$, $C_{\rm emp}>\max(2K_s+16,24+H_{\rm err})$, increasing for `PROOF_SMALL_SAMPLES.md` (43), `PROOF_LOG2_SAMPLES.md` (82) and `PROOF_WEIGHTS_SAMPLES.md` (77). Finally take $d$ sufficiently large. |
