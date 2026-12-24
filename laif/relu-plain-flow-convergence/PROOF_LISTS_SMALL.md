# Population learning with nearly logarithmically many teacher lines

**Overview.** A row with an unusually large initial projection can approach a teacher long before a typical row. We measure progress separately on each line by following an inverse squared coordinate. A group of rows with a given initial projection puts a deadline on the time that line can still wait. This limits the mass that any one rare row can acquire before it points almost exactly along a teacher.

For smaller ranks we first follow the entire Gaussian distribution. A backward estimate keeps enough mass spread over the coordinates, even when some lines have scarcely started to grow. A mass balance then controls the integrated common growth rate. We sample this deterministic flow only at the comparison stage. Near the upper endpoint we compare with a distribution that also tracks the masses of the sampled rows approaching individual lines. There a short record of the clock predicts the lines still waiting, which lets us control projections even for exceptional samples.

## 1. Statement

**Theorem 1.** The setting is orthonormal teachers and the activations $|x|$ and ReLU, with opposite student pairs for ReLU.
Fix $B_0\ge1$ and $0<c_-\le c_+<\infty$. For every sufficiently large fixed $P$ depending only on these bounds, take
$$
 m=\lceil d^P\rceil,\quad D=\log m,\quad
 (\log d)(\log\log d)^{110}\le k\le D^2,\quad H=\log k . \tag{S1}
$$
All logarithms are natural. Fix orthonormal $e_1,\ldots,e_k$ in $\mathbb R^d$, weights $\omega_i\in[c_-,c_+]$ and $d^{-B_0}\le S_0\le B_0d$. For a standard Gaussian input $X$ train all student parameters $\Theta$ by $\dot\Theta=-\nabla_\Theta\mathcal L$ in Euclidean coordinates, with $\mathcal L=\tfrac12\mathbb E(F(X)-F_*(X))^2$. Draw independent $y_j^0\sim N(0,S_0 I_d/(md))$ for $1\le j\le m$. Write $v_\pm=\max(\pm v,0)$.

1. With
$$
 F(X)=\sum_{j=1}^m |z_j|\,|z_j^TX|,\quad
 F_*(X)=\sum_{i=1}^k\omega_i |e_i^TX|,\quad z_j(0)=y_j^0, \tag{S2}
$$
the loss reaches at most $2^{-584}k^{-110}$ by time $O(\log d+k^{100})$ with probability $1-o(1)$. On this event the parameters converge to an exact fit.
2. With any fixed $b_*\in\mathbb R^d$ take
$$
 \begin{aligned}
 F(X)&=b^TX+\sum_{j=1}^{2m}|z_j|(z_j^TX)_+,&
 F_*(X)&=b_*^TX+\sum_i\omega_i(e_i^TX)_+,\\
 z_j(0)&=-z_{m+j}(0)=y_j^0/\sqrt2\quad(j\le m),&
 b(0)&=b_*+\tfrac12\sum_i\omega_i e_i .
 \end{aligned} \tag{S3}
$$
The same conclusion holds with one quarter of the loss level and four times the time.

The supremum of the failure probabilities over deterministic choices tends to zero for each such fixed $P$. The event may depend on the data. There is no spacing or multiplicity condition. The result concerns the population flow with the specified starts.

## 2. Units and field

Set $a_*=\min_i\omega_i$, $a_i=\omega_i/a_*$, $R=c_+/c_-$, $A=\sum_i a_i$. Until we return to physical units in the proof of Theorem 1, divide absolute model rows by $\sqrt{a_*}$ and use time $2a_*t_{\rm orig}/\pi$. For a single normalized row $z$ write $r_z=|z|^2$, $u=z/|z|$, $\psi_u=|u^TX|/\sqrt{2/\pi}$ and $\Phi(z)=r_z\psi_u$ with value zero at zero. The normalized residual is the student sum or label integral of $\Phi$ minus $\sum a_i\psi_{e_i}$. Its Gaussian $L^2$ inner product with $\psi_u$ is the potential $\mathcal H(u)$. We use Euclidean lengths, the Frobenius norm for arrays and the Gaussian $L^2$ norm for outputs. Constants $C,c$ may change and depend on the data bounds and previous fixed choices. A polynomial bound means a fixed power of $k$ unless specified otherwise. Empty sums and maxima of nonnegative quantities are zero. Unqualified coordinate sums run over teachers.

**Lemma 2 (field).** With $\nabla_s$ the spherical gradient, the kernel and the motion in the current field are
$$
 \langle\psi_u,\psi_w\rangle=1+J_{\rm ker}(u\cdot w),\quad
 J_{\rm ker}(v)=\sqrt{1-v^2}+v\arcsin v-1,\qquad
 u'=-\nabla_s\mathcal H,\quad (\log r_z)'=-4\mathcal H. \tag{F4}
$$
Put
$$
 \begin{gathered}
 J_4(v)=J_{\rm ker}(v)-v^2/2,\quad G(v)=J_4'(v)/v,\quad b_0=\pi/2-1,\quad
 \beta=\pi/2-3/2,\quad\delta=2\beta,\quad g=1+\delta,\quad\theta=\delta/g,\\
 0\le J_4(v)\le\beta v^4,\quad vJ_4'(v)\ge4J_4(v),\quad
 v^2/6\le G(v)\le b_0v^2,\qquad 6G(v)/v^2=1+O(v^2).
 \end{gathered}\tag{F5}
$$
Use continuous limits at zero. The flows of finite arrays and bounded label functions on a probability space exist uniquely for all finite forward times.

**Proof.** In the plane of the two directions at angle $\varphi$, the radial second moment is two. Integrating $|\cos t\cos(t-\varphi)|$ over a period, splitting at the zeros, gives $2(\sin\varphi+(\pi/2-\varphi)\cos\varphi)$. Dividing the Gaussian expectation by $2/\pi$ gives (F4). The derivative of $J_{\rm ker}$ is $\arcsin$. Summing the positive series of $\arcsin v-v$ and its integral at one gives (F5), including the derivative inequality term by term. The physical loss equals $a_*^2/\pi$ times the squared normalized residual norm. Thus in these units the flow differentiates half that norm squared. With the residual fixed the row derivative is the gradient of $r_z\mathcal H(u)$, giving (F4).

At $v=u\cdot w$ the spherical kernel Hessian is
$$
 (w-vu)(w-vu)^T/|w-vu|-v\arcsin(v)I_{\rm tan}. \tag{F5a}
$$
The first term extends by zero and is Lipschitz by bounded derivatives away from zero and splitting segments there. The second uses $\arcsin v=\pi/2-\varphi$. Thus values and spherical derivatives through order two are bounded and Lipschitz in the source direction uniformly in dimension. The row gradient multiplies angular factors by the length, so is locally Lipschitz through zero by $|\widehat z-\widehat y|\le2|z-y|/|y|$ for nonzero vectors. Sources carry squared lengths, giving the same local argument in supremum norm for bounded label functions. The differential of the loss along the solution is minus the sum or integral of squared gradient lengths. The mean residual bounds the difference of total student mass and $A$, so descent bounds the mass. Equation (F4) then gives continuation and persistence of nonzero lengths. These arguments also give local evolution with prescribed bounded pole masses between changes of membership, and continuation under a mass bound. $\square$

Complete the frame to an orthonormal basis. Write $u_o$ for the complementary block and $U_j=u_j^2$. Use a background direction measure $\mu$ weighted by squared lengths, invariant under separate coordinate reflections and permutations off the span, and masses $p_i$ at teacher lines, called poles. Symmetries are preserved by uniqueness whenever the restrictions respect them. Each axis is stationary in angle. Define
$$
 \begin{gathered}
 b_i=\int w_i^2\,d\mu\ (i\le k),\quad b_j=c_o=\int w_j^2\,d\mu\ (j>k),\quad
 M=(d-k)c_o,\quad n_o=M/k,\quad B=\sum_i b_i,\quad L=B+M,\\
 X_i=b_i+p_i,\quad d_i=X_i-a_i,\quad S=L+\sum_i p_i,\quad
 l=2(A-S),\quad Z_i=b_i+g(p_i-a_i),\quad \alpha_i=(a_i-p_i)b_i .
 \end{gathered} \tag{F6}
$$
Use $d_j=c_o$ off span. Put $V(u)=\int J_4(u\cdot w)d\mu(w)$, $V_j=\partial_j V$ using the ambient kernel. Diagonal covariance and projection of the gradient in (F4) give
$$
 \begin{aligned}
 \mathcal H(u)&=-l/2+\tfrac12\sum_{\rm all} d_j U_j-\sum_i(a_i-p_i)J_4(u_i)+V(u),\\
 \mathcal C(u)&=\sum_i(a_i-p_i)(2J_4(u_i)-u_iJ_4'(u_i))-2V+u\cdot\nabla V,\\
 B_j^{\rm ang}&=-d_j+(a_j-p_j)G(u_j)-V_j/u_j,\qquad
 R_j=B_j^{\rm ang}+d_j+\mathcal C(u),\\
 (\log |z_j|)'&=l-d_j+R_j,\qquad
 (\log |u_j|)'=B_j^{\rm ang}-\sum_{\rm all}U_h B_h^{\rm ang}.
 \end{aligned} \tag{F7}
$$
Here $z_j$ is a coordinate of the test row. Omit the teacher term off span. Indeed its coordinate rate is $-2\mathcal H-\partial_j\mathcal H/u_j+u\cdot\nabla\mathcal H$, cancelling the quadratic mean. At zero use the continuous multiplicative equation.

For moving background rows and pole masses use errors $f_i,f_o,f_i^p$ defined by
$$
 b_i'=2b_i(l-d_i+f_i),\quad M'=2M(l-c_o+f_o),\quad
 p_i'=2p_i(l-Z_i+f_i^p). \tag{F8}
$$
For motion in this field average $R_j$ with weights $w_j^2d\mu/b_j$, using $f_o$ off span. At a pole $-2\mathcal H(e_i)=l-Z_i-2V(e_i)$, so $f_i^p=-2V(e_i)$. When actual rows are represented by a pole, average their actual half log mass rates with their mass fractions, using the exact pole correction until insertion. Include actual field differences in the errors whenever appropriate. A line waits until its first hit $\sigma_i$, the first $p_i\ge .1$, and is learned for ever afterwards. A missing hit has time infinity. Waiting estimates include the incoming limit at a hit. For jumps we use both sides. A deadline bounds the available waiting duration, also on a truncated interval.

**Lemma 3 (reflection).** If all background direction squares are at most $Q_b$, on any unit test
$$
 0\le V_i/u_i\le C\max_{1\le j\le d}\int w_i^2w_j^2\,d\mu+CS e^{-c/Q_b}
 \le C Q_b b_i+CS e^{-c/Q_b},\qquad u\cdot\nabla V\ge4V\ge0. \tag{F9}
$$

**Proof.** Condition on moduli and average independent signs. Pairing sign $i$ gives the difference of $J_4'$ at the remaining sum plus and minus $|u_iw_i|$, times $|w_i|/(2|u_i|)$. If both arguments lie in $[-1/2,1/2]$, use $J_4''(v)=O(v^2)$. Averaging gives at most $C w_i^2\sum_{j=1}^d u_j^2 w_j^2$. Otherwise the divided expression is bounded since reflection of $u$ moves it through angle $2\arcsin|u_i|$ and $\arcsin(u\cdot w)$ is a constant minus spherical distance. Write the two arguments in random order as $s+\epsilon t,s-\epsilon t$, where $s$ is the remaining signed sum, $t=|u_iw_i|$ and $\epsilon$ is an independent uniform sign. This leaves the exceptional event unchanged. Each argument has exponential moment at most $\exp(\lambda^2 Q_b/2)$ at parameter $\lambda$ by $\cosh x\le e^{x^2/2}$ and $\sum_{j=1}^d u_j^2 w_j^2\le Q_b$. A union bound gives the exceptional term. The quotient at zero uses the continuous limit by spherical differentiation. Convexity gives the lower sign in the divided estimate. Integrate (F5) for the radial inequality. $\square$

## 3. The full distribution and the initial interval

For Sections 3 to 8 assume the lower bound in (S1) and $k\le C_0(\log d)^2$ for any fixed $C_0$. Constants in the sampling exponent will be independent of $C_0$ and $P$. The onset of the estimates can depend on both. Use labels $q$ of independent standard normal coordinates in the completed frame. Start a continuum row in direction $q/|q|$ with common squared length $S_0/a_*$. Equivalently solve first for continuous labels on the unit sphere and pull back to Gaussian labels. The entire distribution follows its own field throughout. Every integral over a subset uses the original probability without renormalization.

**Lemma A1 (initial interval).** At time one $S\asymp k$, $|l|\le C$, and every full coordinate moment $B_j=\mathbb E z_j^2$ is comparable to $k/d$. On $[0,1]$ one has $\int |l|\le C(1+\log d)$. Outside an exceptional set of probability at most $\exp(-c(\log d)^3)$,
$$
 z_j(1)^2=B_j(1) q_j^2(1+O(d^{-1/9})). \tag{A0}
$$

**Proof.** Here all rows are in the background. The kernel lies between one and $\pi/2$ and the teacher sum is at most $A+b_0R$ by orthogonality. Hence
$$
 4S(A-\pi S/2)\le S'\le4S(A+b_0R-S). \tag{A0a}
$$
Above $4A$ use $S'\le-2S^2$, below $A/4$ use $(\log S)'\ge ck$. Entry into this invariant band takes $O((1+\log d)/k)$ and integrating above the band gives $\int_0^1 S\le C(k+\log d)$. Put $N_{\rm full}=\max_j B_j$.
Reflections diagonalize the covariance. The ambient nonlinear student
derivative divided by the corresponding component has modulus at most
$C\sqrt{S B_j}$ with $B_j$ the full second moment on that coordinate.
Indeed pair signs as in (F9) and use the spherical distance formula
for arcsine to bound the difference by $C|u_j|$, then integrate $|w_j|$.
The same proof works for the full arcsine. Student values above the
constant kernel and the scalar projection corrections are $O(N_{\rm full})$ by
the quadratic bound. Teacher analogues are $O_R(1)$.
Test $N_{\rm full}\le S d^{-1/2}$ through time one. Since
$\int_0^1 S\le C(k+\log d)$ by the logistic bounds (or integrate above
$4A$), the student errors in coordinate log rates have integral
$o(d^{-1/8})$. Thus all directions are within bounded multiplicative
factors coordinatewise of their starts, and all squared lengths are
comparable to $S$, improving the test to $N_{\rm full}\le CS/d$.
The logistic bounds put $S\asymp k$ by time $O((1+\log d)/k)=o(1)$,
and then $S'=4S(A-S+O(1))$ gives $|l(1)|\le C$.
In fact damping in the band acts at rate at least $ck$. Throughout the initial interval
$(|\log(S/A)|)'\le-2|l|+C(1+S/d)$ almost everywhere by the mass equation. The initial absolute log is $O(1+\log d)$, giving the asserted integral.

Call a label exceptional if
$$
 \big||q|^2/d-1\big|>d^{-1/4},\quad\text{or}\quad
 \max_j q_j^2>(\log d)^3 . \tag{A0b}
$$
Its probability is $\le \exp(-c(\log d)^3)$ by Gaussian tails and
the chi-square generating function. The bounds before absorption into the exponential are $2d e^{-(\log d)^3/2}$ and $2e^{-c\sqrt d}$. These labels stay in the continuum.
On the other labels all direction squares are $O((\log d)^3/d)$ throughout, so the teacher nonlinear corrections in (F7) are
$o(d^{-1/8})$ on the first unit, so at time one, writing $z$ for the
continuum row, $z_j^2=B_j q_j^2(1+O(d^{-1/9}))$.
Indeed the common linear multipliers are deterministic per coordinate,
and integrating squares identifies them, with the exceptional contribution
negligible by the preceding bounds. In particular $B_i\asymp k/d$
on teachers.
In identifying the multipliers use $d/|q|^2=1+O(d^{-1/4})$, $\mathbb E q_j^4=3$ and $|z|^2\le CS$ even on the exceptional set. The moment lower bounds follow from the two-sided direction and length comparisons with the uniform start. $\square$

Reset elapsed time to zero here. Put
$$
 T=C_T(\log d+\sqrt k),\qquad s=H^5,\qquad J=H^2,\qquad
 \Delta=k^{-6}. \tag{A0c}
$$
$C_T$ will be large and fixed. Thus $2T\le k/H^{105}$ eventually.
Indeed for $x_d=\log d$, $h_d=\log x_d$, eventually $H\le3h_d$ and
$k/(x_d+\sqrt k)\ge\tfrac12\min(h_d^{110},\sqrt{x_d h_d^{110}})\gtrsim H^{110}$.
In the next sections work up to $2T$, permitting truncation anywhere.
Use a grid of spacing $\Delta$. The background starts with the
nonexceptional labels with $s_i=q_i^2/2<s$ on all teachers. At grid
times including zero delete background labels failing
$$
 .8L\le \sum_{i\le k} b_i q_i^2+c_o\sum_{j>k}q_j^2\le1.2L,
 \qquad L=M+\sum b_i,\quad M=(d-k)c_o.
 \tag{1}
$$
Use incoming background moments. Also require the teacher sum alone to be at least
$.8 B$ when $B=\sum b_i\ge H^{40}\max b_i$. All cuts preserve signs
and complementary permutations. Other labels are called tails. Some
tails will be assigned to lines at grid times. Their actual total
masses are $p_i$ and for field calculations we put these masses at
the poles, accounting for the difference as an error. Assignment
is permanent. No row is actually changed. Use $S=L+\sum p_i$ in
the bookkeeping, omitting unassigned tails. This changes the true
$l$ by at most twice their mass. Take $X_i=b_i+p_i$, $d_i=X_i-a_i$,
$Z_i=b_i+g(p_i-a_i)$ as in (F6). The actual field uses all the rows in their true directions. With its effect included in the errors, averaging their log rates as in (F8) gives
$$
 (\log b_i)'/2=l-d_i+f_i,\quad
 (\log M)'/2=l-c_o+f_o,\quad
 (\log p_i)'/2=l-Z_i+f_i^p .                              \tag{2}
$$
Use the last equation only for positive mass.
A line becomes active at the first time $b_i\ge .25$ and remains designated
active. Assign only on active lines.
Activation and learning both persist. The rule (19) uses a common positive rescaling of the direction and division by the square roots of the moments, specified in Lemma A7. At a grid time count continuous contacts on the incoming side, including activation at that instant. Make all eligible incoming assignments together by (19) below, then delete using the incoming tests. A hit by injection starts its learned interval with the outgoing pole. A downward background jump cannot activate a line. The assignment rule is invariant under the same symmetries as the cuts, and ties for largest modulus never qualify. The chord to a signed axis is the Euclidean distance of the direction to that unit vector.

Here are the continuation tests. They are imposed up to first contact,
including incoming limits. Grid changes are justified below.
* The sum of past incoming assignment masses plus present unassigned
  tail mass is at most $e^{-10J}$. Assigned chords to signed poles
  are at most $e^{-J/2}$. Total background deleted mass and cumulative
  absolute log loss per background moment **at grid cuts** are at most
  $e^{-20J}$ (start the counters after the initial score restriction).
* $L\ge H^{98}$. The absolute errors in (2) and in individual background
  half log-square coordinate rates relative to $l-d_i$ or $l-c_o$
  are $\le H^{-10}$ and have integral at most $H^{-10}$ **separately**
  for each coordinate, using the supremum over current background labels
  for that coordinate. For the individual bound take the modulus of the
  error in the log of the coordinate modulus.
* On every line up to hit,
$$
                  \int b_i/L\le H^{-25}.                         \tag{3}
$$

After the score cut the second moments satisfy the estimates
above with additional relative error $O(e^{-s/2})$, by the Gaussian
tail integral. Below we repeatedly use the consequence
$z_j^2=(1+O(H^{-10}))b_j q_j^2$ on the surviving background, with
$b_j=c_o$ off span. Indeed the derivative of
$\log(z_j^2/b_j)$ is bounded in absolute value by twice the sum
of the individual and moment errors. Integrate and include the
log jump budget. At zero coordinates use continuous multiplicative
solutions by reflection. Between cuts the moments have bounded log
speeds as proved next, so (1) gives $|z|^2\asymp L$ throughout.
The score exclusion costs at most $Ck(1+s)e^{-s}$ per relative moment by integration of the normal density. In particular $M(0)\asymp k$. For a proposed deletion the length comparison is available from the preceding grid cell, or from Lemma A1 at time zero. We work up to simultaneous first contact with any of the tests.

## 4. Mass and common growth during learning

**Lemma A2 (bounds and floors).** On every tested prefix
$$
 S\asymp k,\quad |l|+\max X_i\le C,\quad
 |\{l<-h\}|\le C_h\quad(h>0).                                    \tag{4}
$$
Before activation $\int b_i\le C$ and activation occurs by $C\log d$ if that time is available. Active lines have $X_i\ge c$, with $b_i\ge c$ while waiting and at hit, and $p_i\ge c$ after hit. Before hit $p_i(u)\le C e^{-c(v-u)}$ for $u\le v$ through the incoming endpoint.

**Proof.** Put
$$
 Q=l^2/2+\sum_i[d_i^2+(g-1)(p_i-a_i)^2]+M c_o,\qquad
 W_0=\sum_i[b_i(l-d_i)^2+p_i(l-Z_i)^2]+M(l-c_o)^2. \tag{4a}
$$
The partials of $Q$ in $b_i,p_i,M$ are $2(d_i-l),2(Z_i-l),2(c_o-l)$.
In the estimate
$Q'\le-2W_0+2\sum v f_v^2$ sum over the pairs $(v,f_v)=(b_i,f_i),(p_i,f_i^p),(M,f_o)$, counting the last once.
First stop at $Q\le C_{\rm en} k$ with twice an initial upper bound.
Then $S=A+O(\sqrt k)$, $\sum X_i^2\le Ck$ and
$$
 l'/4=-Sl+\sum (b_i d_i+p_i Z_i)+Mc_o-\sum v f_v . \tag{4b}
$$
The forcing is $O(k)$ already by the pointwise tests, so damping and the total jumps give $|l|\le C$. Both rates are negative for large $X_i$, proving $X_i\le C$ even allowing the total injections. Now $\int\sum v f_v^2\le CkH^{-20}$ by the separate bounds, counting $M$ once with $M\le Ck$. A jump of mass variation $j$ costs $C\sqrt k\,j+Cj^2$ in $Q$. This improves the stop and gives $\int W_0\le Ck$.

On $l\le-h$, $W_0/k$ has a uniform positive lower bound. Otherwise take a sequence tending to zero, extracting a limit of $l$ and a weak limit of the empirical laws of $(a_i,b_i,p_i)$ on their compact box. The complementary term forces $M/k\to0$, hence $\mathbb E(X_i-a_i)\to0$ in empirical mean by mass balance. The limiting nonnegative teacher integrand vanishes on the support. With only background present $X_i=a_i+l$ there, with only pole present $X_i=a_i+l/g$, and both positive would require $b_i=l<0$. Even at zero mass the deficit is at least one. Thus the mean deficit is at least $\min(1,h/g)$, a contradiction. This proves (4).

Off bounded bad time use $l\ge-1/8$. Before activation the log speed of $b_i$ exceeds one there. Bounded rates elsewhere and the deletion budget give $b_i(u)\le Cb_i(v)e^{-(v-u)}$ for preactivation $u\le v$. This proves the integral and activation claims. Below $.25$ on active waiting excursions subtract at most another $.1$ in the half rate. Both component rates have the same positive margin when $X_i\le .25$. Thus bounded bad time and log jumps give both active floors. For $0<p_i\le .1$,
$(\log(p_i/b_i))'=2\delta(a_i-p_i)+2(f_i^p-f_i)\ge c$ and jumps help. Integrate backwards using the waiting floor at the terminal point and the upper bound earlier. On learned excursions below $.1$ the initial ratio is bounded below, giving the pole floor from $X_i$. $\square$

**Lemma A3 (learned moments).** For learned lines set $w_i=b_i p_i^{-1/g}$. Subtract (2) to get
$(\log w_i)'=2\theta(l-b_i)+2(f_i-f_i^p/g)$.
On any learned interval $[v,t]$ put $\mathfrak r(u)=(M(u)/M(v))^\theta$.
Then
$$
 b_i(t)\asymp{\mathfrak r(t)\over 1/b_i(v)+\int_v^t \mathfrak r},\qquad
 \int_v^t b_i\le C\log(1+C b_i(v)\int_v^t \mathfrak r).
 \tag{5}
$$

**Proof.** Take $F_i(v)=1$ and
$d\log F_i=2(\theta l+f_i-f_i^p/g)\,dt+d_{\rm jump}\log w_i$.
Equation (2) gives $F_i\asymp \mathfrak r$ since $\int c_o\le Ck(2T+k^{100})/(d-k)$, the separate error integrals are small and pole log jumps cost at most injections divided by the floor. The ratio $F_i/w_i$ is continuous at jumps and satisfies
$$
 F_i(t)/w_i(t)=1/w_i(v)+2\theta\int_v^t F_i p_i^{1/g}. \tag{5a}
$$
Use $p_i^{1/g}\asymp1$ and integrate the resulting upper bound to obtain (5). $\square$

**Lemma A4 (backward estimate).** Let $n_{\rm in}(t)$ count inactive lines. Then
$$
 L(t)\ge c k/((1+t)H),\qquad n_{\rm in}(t)\le C H L(t).                     \tag{6}
$$

**Proof.** Work backwards while $M(u)\le K_{\rm rev} M(t)$ on $[v,t]$, $K_{\rm rev}$ a large fixed
constant. For a line learned by $t$, start (5) at $v$ or the hit,
whichever is later, calling this point $v_i$.
Divide (5a) by the terminal multiplier, comparing each earlier multiplier directly with that one. This gives
$b_i(v_i)/b_i(t)\le C K_{\rm rev}^\theta[1+(t-v)b_i(v_i)]$.
If
$C K_{\rm rev}^\theta(t-v)b_i(t)\le1/2$, the reciprocal formula, multiplied
out, gives $b_i(v_i)\le C K_{\rm rev}^\theta b_i(t)$ by absorption.
Otherwise the ratio is at most $C K_{\rm rev}^\theta(1+t)$ by the same
formula and the upper bound on $b_i(v_i)$. At intervening hits
$b_i(v)\le C b_i(v_i)$ by the hit floor. Active waiting lines at $t$
have ratio $\le C$. Consequently summing over active lines at $t$,
$$
 \sum \log (b_i(v)/b_i(t))
 \le Ck+\theta k\log K_{\rm rev}+C_{\rm rev}(t-v)L(t)H .                            \tag{7}
$$
Indeed the second case has at most $C K_{\rm rev}^\theta(t-v)L(t)$
indices by summing $b_i(t)$, and each costs at most an additional
$\log(1+t)$. The constant in $Ck$ is independent of $K_{\rm rev}$. For inactive lines at
$t$, $\int_v^t(d_i-l)\le-c(t-v)+C$ by (4). For the others use
(2) and (7). In fact their integrals of $2(d_i-l)$ equal
$\log(b_i(v)/b_i(t))$ up to twice the integrated errors and
the log jumps. Summing and using
$2\sum(d_i-l)=-2M-(2k+1)l$, put $R_M=2\int_v^t(f_o-c_o)+\sum\Delta\log M$. Then
$$
 (k+1/2)\log(M(v)/M(t))
 =2\int_v^t M+\sum_i\int_v^t2(d_i-l)-(k+1/2)R_M . \tag{7a}
$$
Consequently
$$
 (k+1/2)\log(M(v)/M(t))
 \le Ck+\theta k\log K_{\rm rev}+(C_{\rm rev} H L(t)-c n_{\rm in}(t))(t-v).                  \tag{8}
$$
Here $C_{\rm rev}$ may depend on $K_{\rm rev}$. We used $2\int M\le 2K_{\rm rev} M(t)(t-v)$, and errors in the log of $M$
cost $O(k)$. Choose $K_{\rm rev}$ so $(1-\theta)\log K_{\rm rev}>C+3$. If the first bound of (6) fails with constant $\epsilon_0$, the extra positive term in (8) costs at most $C_{\rm rev}\epsilon_0 k$, less than $k$ for small enough $\epsilon_0$. If the second fails with large constant the time term is nonpositive. Neither permits first backward contact, even at a reverse jump since the log overshoot is $o(1)$. Thus $M(0)\le K_{\rm rev} M(t)$, impossible since either failure implies $L(t)=O(k/H)$ and $M(0)\asymp k$. This improves the mass floor to $L\gtrsim H^{104}$.

For either horizon $T_{\max}=2T$ or $2T+k^{100}$ the following consequence uses just Lemmas A2 and A3 and the small separate errors and jumps. Below $k/(1+T_{\max})$ start at its last downward crossing $v$. Then $M(v)\ge e^{-o(1)}k/(1+T_{\max})$ and $\int_v^t M\le k$. From hit in (5), using $M\le Ck$ throughout, every active line at $t$ satisfies
$b_i(t)\ge c(M(t)/(Ck))^\theta/(1+T_{\max})$, also true while waiting by the floor. Each active log ratio is thus at most $C+\log(1+T_{\max})+\theta\log(Ck/M(t))$. Use (7a) with these bounds and the inactive estimate. Since $\log(1+T_{\max})=O(H)$ this gives $(1-\theta)\log(k/M(t))\le CH$. Hence $M\ge k^{-C}$.
In particular all active $b_i$ are polynomially bounded below, and
(5) gives $\int_{\rm learned} b_i\le CH$. For any set learned by
$v$, $\int_v^{T_{\max}}\max_{\rm set} b_i\le CH$ on available time, since
the same upper formula in (5) with initial value $C$ bounds all of
them at once. $\square$

**Lemma A5 (integrated common rate and deviations).** For any subinterval $[v,t]$ let
$I_v$ be the set already active at $v$. We prove, with the
first three integrals over that interval,
$$
 \int |l|+\int\max_{i\in I_v}(d_i)_-
 +\int\max_i(p_i-a_i)_+\le CH,\qquad
 \int_{\rm learned}|a_i-p_i|\le CH.                             \tag{9}
$$

**Proof.** Adding (2) gives the signed equation
$$
 d_i'/2=X_i l-(b_i+gp_i)d_i+\delta p_i b_i+b_i f_i+p_i f_i^p . \tag{9a}
$$
On active lines write
$h_i=1$ before hit, $g$ thereafter. Then
$$
 d_i'=2X_i(l-h_i d_i)+\mathfrak e_i,\qquad \sum_i\int |\mathfrak e_i|\le CkH.          \tag{10}
$$
Apart from the rate errors with their masses, $\mathfrak e_i/2$ equals $\delta p_i(a_i-p_i)$ before hit and $\delta b_i(d_i+p_i)$ afterwards, since $gX_i-(b_i+gp_i)=\delta b_i$. Its modulus after hit is at most $Cb_i$. This proves (10) by Lemmas A2 and A4. Inactive $b_i$ have total variation $O(k)$
in sum by their preactivation integrals. First,
$\int M|l|\le CkH$. Differentiate
$\sum_{\rm active}(d_i)_++l_+/2$.
When $l\le0$ the derivative is bounded above by the absolute errors.
When $l>0$ rewrite it as
$\sum_{\rm active}(d_i)_-+\sum_{\rm inactive}(a_i-b_i)-M$.
The negative parts have nonpositive main derivative, giving the
additional $-2Ml$ up to the errors of (2) for $M$ and inactive
variation. Activation adds no positive part and ordinary jumps cost
bounded total variation. More explicitly, writing $Y_+$ for the differentiated quantity,
$$
 Y_+'\le\sum_{\rm active}|\mathfrak e_i|+\sum_{\rm inactive}|b_i'|
             +2M(c_o+|f_o|)-2M l_+ . \tag{10a}
$$
This holds almost everywhere, including level sets. Hence $\int M l_+\le CkH$. Integrating the signed $M$ equation gives $|\int Ml|\le Ck$, and so $\int M|l|+\operatorname{Var}M\le CkH$.

Until there are at least $c_1 k$ active lines for small fixed $c_1$,
$M\ge ck$ by (4), $S=A+O(1)$ and the inactive upper bound.
On the remaining interval we show
$$
 \int |l-\lambda_{\rm bal}|\le CH,\qquad
 \lambda_{\rm bal}={\sum_{\rm inactive}(a_i-b_i)-M\over
                       1/2+\sum_{\rm active}1/h_i}.               \tag{11}
$$
Here $|\lambda_{\rm bal}|\le C$ and its total variation is $O(H)$ by the
numerator variation $O(kH)$ and denominator variation $O(k)$, counting tied changes separately. Put $x_0=(l-\lambda_{\rm bal})/2$ and $x_i=d_i-\lambda_{\rm bal}/h_i$ on active leaves and zero elsewhere. The deviations sum to zero. On each open interval between changes,
$$
 x_i'=4X_i x_0-2X_i h_i x_i+\mathfrak e_i-(\lambda_{\rm bal}/h_i)',\qquad x_0'=-\sum_i x_i'. \tag{11a}
$$
The homogeneous equations transport signed mass on a star, from the centre to leaf $i$ at rate $4X_i$ and back at rate $2X_i h_i$. The forcing has zero sum and total variation in sum norm $O(kH)$ by (10), counting $O(k\operatorname{Var}\lambda_{\rm bal}+k)$ for centring. Insert each new leaf with zero homogeneous mass, charging its initial deviation and the compensating central change together, and include all jumps.
The homogeneous transport is positive and preserves sums, by the
scalar integrating factor equations. On any unit interval its
transition matrix on existing starting states contracts zero-sum
vectors in sum norm by a fixed factor $<1$. Indeed from a unit
starting mass the centre mass $x_0$ satisfies
$x_0'\ge c(1-x_0)-Ckx_0$, hence $x_0\ge c'/k$ on the second half.
Each of the at least $c_1 k$ original leaves then receives and
retains $\ge c''/k$ at the endpoint. Subtract this common subprobability
from every column to obtain the contraction. It applies also with
new zero leaves added in the interval.
For the inhomogeneous evolution the norms at successive units satisfy $r_{j+1}\le(1-c)r_j+\nu_j$ where $\nu_j$ is the forcing variation on that unit. On partial units use norm at most one. Summing from initial norm $O(k)$ gives $\int\|x\|_1\le CkH$.
For the centre alone its absolute deviation has damping at least
$ck$, input at most $C$ times the leaf sum norm plus the charged
forcing, giving (11) upon integration.

Let $N_{\rm in}=\sum_{\rm inactive} a_i$, a decreasing step function.
On $M\ge N_{\rm in}$, $\lambda_{\rm bal}\le0$, and on $M<N_{\rm in}$, $(\lambda_{\rm bal})_-\le C\sum_{\rm inactive}b_i/k$. Before the first $c_1k$ activations use the bound for $M|l|$ with $M\ge ck$.
Thus $\int_{M\ge N_{\rm in}} l_+\le CH$. On $M<N_{\rm in}$, the integral of $l_-$
is at most $CH$ by (11) and the inactive integrals, including the
early part handled with $M\ge ck$. On this latter set the signed
integral of $l$ is bounded above by $CH$ using (2) and
$\log\min(M,\max(N_{\rm in},k^{-C'}))$ with the floor below $\inf M$.
Indeed its variation from the moving threshold at jumps costs at
most the total log decrease of the floored threshold, $O(H)$,
and $M$ jumps have negligible log cost. Equality intervals have
zero derivative there. This gives $\int l_+\le CH$, and the signed
log $M$ equation gives $\int |l|\le CH$.
Here off jumps the truncated log derivative equals $\mathbf1_{M<N_{\rm in}}(\log M)'$ almost everywhere, and both endpoints have modulus $O(H)$.

To justify the error cost for negative deviations without summing
over coordinates, the following more precise bounds will be used.
Write $b_{\rm peak}=\max(\max b_i,c_o)$. With
$U_i=u_i^2$ the diffuse fourth-order field satisfies
$$
 0\le V_i/u_i\le C b_i b_{\rm peak}/L+k^{-200},\qquad
 |V|+|u\cdot\nabla V|\le C\sum_{\rm all} U_i b_i/L+k^{-200}.       \tag{12}
$$
Use (F9) and the coordinate comparison following (3) together with the length bound derived there from (1), with the bounded
Gaussian mixed fourth moments to bound $\int w_i^2w_j^2d\mu$
by $C b_i b_j/L$. Indeed the mixed moment is the integral of $z_i^2z_j^2/|z|^2$ over retained labels, and $\mathbb E q_i^2q_j^2\le3$. The maximum diffuse square is $O(s/L)$
(the complementary bound is $O(k(\log d)^3/(d L))$), so the
exponential remainder is negligible. Nonnegativity follows by
pairing signs. Replacing assigned directions with poles and
discarding unassigned mass costs $O(k e^{-J/2}+e^{-10J})$
in spherical $C^2$ by (F5a).
For the ambient derivative divided by a component the same order
holds. In fact the spherical derivative component vanishes on the
corresponding equator by reflection, so use its Lipschitz bound
for the difference field. The radial derivative difference is
$O(k e^{-J/2}+e^{-10J})$ by Lipschitz continuity of
$v\arcsin v$ in angle for the ambient extension of (F4).
Evaluating a true assigned rate on its axis costs at most $Ck e^{-J/2}$ by the global gradient bound. In particular $f_i^p=-2V(e_i)+O(k^{-200})$.

On the background $U_i\le Cs b_i/L$ for teachers, so $\sum_i U_i^2\le Cs^2\sum_i b_i^2/L^2$. The common correction $\mathcal C(u)$ in (F7), and hence its contribution to the averaged background errors in (2) as defined after (F8), has modulus at most
$$
 C s^2\,{\sum_{\rm all} b_i^2\over L^2}+O(k^{-200})               \tag{13}
$$
using (12) and the coordinate and length comparisons following (3), and absorbing the exponentially small complementary
contributions in the remainder. For the own teacher term the
individual bound is $Cs b_i/L$ and the averaged bound $C b_i/L$.
By (3),(5),(6), each $\int b_i/L\le 2H^{-25}$.
Also
$$
              \int\sum_{\rm all} b_i^2/L^2=O(H^{-23}).            \tag{14}
$$
Indeed on $W\le L\le 2W$ start at the first such time (or a limiting
endpoint). There are at most $CHW$ unhit lines by (6) and the
active waiting floor. Their integrated contribution is at most
$CHW\cdot 2H^{-25} C/W$. For the previously learned use
$\sum b_i^2/L^2\le\max_{\rm old} b_i/W$ for their part and (5).
The complementary copies have total squared moments $M^2/(d-k)$. Summing over $O(H)$ dyadic ranges using $W\gtrsim H^{98}$ gives (14). Thus the common term costs $O(H^{-13})$ in integral, the own term $O(H^{-20})$ and the divided background derivative $O(H^{-25})$. Pointwise even $Cs^2/L=O(H^{-88})$.
These estimates strictly improve both rate tests (including the
complement) and their integrals.

For the negative deviation estimate on a fixed set already active
at an interval start, there is a further point. The maximum over
that set of $b_i/L$ need not integrate to a small quantity by
separate bounds alone. While any of those lines still waits,
use the **last** one to hit (or a survivor), with $b_i\ge c$,
to bound $\int 1/L\le C H^{-25}$ up to that time. Thereafter
use (5) for the entire set.
For this fixed set (13) and (14) control the common term. The preceding last-hit argument and (5) control the maximum of the own terms. In (9a) discard the nonnegative source to bound the negative part by an exponential convolution with $C(|l|+\max_{\rm set}|f|)$ and deletions, since $2(b_i+gp_i)\ge c$. Take the maximum under this common majorant. For $(p_i-a_i)_+$ the damping on its positive set is at least $2g$ and $-b_i-2V(e_i)\le0$, leaving $Cl_+$, negligible errors and injections. The initial maxima cost $O(1)$. Finally integrate $|a_i-p_i|\le b_i+(d_i)_-+(p_i-a_i)_+$ from each hit. This proves (9). The restriction to $I_v$ matters since each new activation can bring an order-one negative deviation. $\square$

**Lemma A6 (forward bounds).** On an interval starting
at $v$ with $L(v)\le W$,
$$
 \int_v^u l\le C+ C H W(u-v)/k.                                  \tag{15}
$$

**Proof.** Use the mass identity. On each already active line integrate $d_i=l-
(\log b_i)'/2+f_i$ until hit and
$d_i=l/g+\theta b_i-(\log p_i)'/(2g)+f_i^p/g$
after hit. The endpoint log costs on the respective intervals are
bounded by the floors. Inactive-at-start lines cost at most
$C H W(u-v)$ in the mass balance.
With $D_I=1/2+\sum_{i\in I_v}1/h_i$, this gives on every later subinterval $[z,u]$ with the original set
$$
 \int_z^u D_I l\le Ck+CHW(u-z)-\int_z^u M, \tag{15a}
$$
dropping $-\theta\int\sum_{i\in I_v,\ \sigma_i\le t} b_i$. If $HW$ is sufficiently small compared with $k$, $1/D_I$ is nondecreasing and $O(1/k)$. Multiply the full interval estimate by $1/D_I(v)$ and integrate the suffix estimates against $d(1/D_I)$. This gives (15), also on later subintervals.
Otherwise use bounded $l$. By (5), old learned
moments then stay $\le C b_i(v)$ for duration $k/(HW)$.
Other lines number $\le CHW$ and $M$ grows by at most a constant factor.
In particular
$$
 L(u)\le C H W\quad(0\le u-v\le k/(H W)).
 \tag{16}
$$

$\square$

## 5. Individual clocks and deadlines

**Lemma A7 (lift and assignment).** For every nonexceptional label, whether retained or not, lift its
direction using
$$
 Z^2=\sum_{i\le k} b_i y_i^2+M y_o^2,\quad
 u_i=\sqrt{b_i} y_i/Z,\quad |u_o|=\sqrt M y_o/Z . \tag{16a}
$$
Here $u_o$ denotes the complementary block. Use $Z(0)=|z(0)|$ in
reset coordinates. Then $|y_i(0)|=(1+o(H^{-20}))|q_i|$,
$y_o(0)=1+o(H^{-20})$. Use continuous $Z$ at cuts, rescaling
the moduli by the square root of the incoming to outgoing moment ratio. The complementary estimate uses $\sum_{j>k}q_j^2/(d-k)=1+O(d^{-1/4}+k(\log d)^3/d)$. Choose $Z'/Z=l+\sum_{\rm all}U_j(B_j^{\rm ang}+\delta_j^{\rm ang})$, where $\delta_j^{\rm ang}$ is the negative divided ambient derivative of the omitted field difference (true minus represented), of size $O(k^{-200})$ by the equator estimate following (12). Then
$$
 (\log|y_i|)'=(a_i-p_i)G(u_i)+\epsilon_i,\qquad
 (\log y_o)'=\epsilon_o,\qquad
 (\log(|z|/Z))'=\mathcal C(u)+O(k^{-200}).                                \tag{17}
$$

**Proof.** Subtract (2) from the lifted angular equation in (F7), and subtract the chosen log rate of $Z$ from the radial rate.
The errors are $\epsilon_i=-V_i/u_i-f_i+O(k^{-200})$ and the analogous
average $\epsilon_o$ on the complement with weights $U_j/|u_o|^2$, so by (12) to (14) each has
absolute integral $O(H^{-10})$. All formulas for zero coordinates
use the multiplicative solution. Consequently
$$
 |y_i(t)|\ge k^{-C}|y_i(v)|\ (t\ge v),\quad
 y_o=1+O(H^{-10}),\qquad Z^2\gtrsim M\ge k^{-C}.                    \tag{18}
$$
Use (9) for the first bound. The loss factor is only $1+O(H^{-10})$
on waiting intervals. On each learned interval the upper factor
is also polynomial by (9). In particular $y_i$ stays polynomial
before activation. Indeed until $b_i\ge k^{-C_{\rm pre}}$ with $C_{\rm pre}$
sufficiently large, the cubic upper bound
$(\log|y_i|)'\le C b_i y_i^2/M+|\epsilon_i|$ keeps it below
twice its initial modulus by integration, since $T\le k$ and
$q_i^2$ is polynomial. From first crossing to activation takes
only $O(H)$ by (4). These facts do not require a projection test
for this label.

At each grid time assign an unassigned nonexceptional tail on
an active line $i$ if
$$
 |y_i|\ge e^J,\qquad |y_i|\ge e^J\max(1,\max_{j\ne i}|y_j|).
 \tag{19}
$$
Use the teacher indices in the maximum. Test all assignments on incoming values, then rescale the lift at the cut. Such an assignment stays within chord $e^{-.8J}$.
Indeed the dominant coordinate loses at most a polynomial factor,
and every initially smaller ratio stays below $e^{-.9J}$ by
a first-contact argument. While below this level its teacher
square is at most $k^C e^{-1.8J}$ by the active floor, so its
lifted modulus grows by at most $1+o(1)$ by (17). The complement
satisfies (18). This proves the chord improvement.
These inequalities remain valid for assignments on learned lines. $\square$

**Lemma A8 (deadline).** Fix a small $\xi>0$. Define
$$
 \mathcal T_i(v)=\int_{\text{active waiting up to }v}
                       (a_i-p_i)b_i/L . \tag{19a}
$$
For each integer $H^5\le j\le k$ and any line still waiting
up to $t\ge v$, we have
$$
 \mathcal T_i(v)>(1+\xi)3/(2j)
 \quad\Longrightarrow\quad
 4\beta a_i(t-v)\le j+O_\xi(H^4).                                 \tag{20}
$$

**Proof.** Use incoming values at a hit. Consider
labels with $s_i\in[j,j+1]$, all other scores $\le10H$,
nonexceptional, and transverse weighted sum
$M+\sum_{h\ne i} b_h q_h^2=(1\pm\epsilon)L$ throughout the prefix.
Their probability is $\ge e^{-j-O(H)}$ with $\epsilon$ arbitrarily
small fixed. Indeed the moments on this continuum path are deterministic.
For $0\le b_h\le C$ and small fixed signed $\tau$,
$$
 \log\mathbb E\exp\{\tau\sum_{h\ne i} b_h(q_h^2-1)\}
 \le C\tau^2\sum_{h\ne i} b_h^2\le C'\tau^2 L \tag{20a}
$$
by expanding $-\tau b_h-\tfrac12\log(1-2\tau b_h)$. Thus the failure probability at half tolerance is $\le2e^{-c_\epsilon L}$, since the omitted mean is bounded. Use both sides of $O(1+k^7)$ grid points and interpolate positive sums by $e^{O(\Delta)}$. Conditional on the bin the other score restrictions fail with probability at most $Ck e^{-10H}$. The designated square is at most $2(k+1)=o((\log d)^3)$ and the squared norm tolerance is $d^{3/4}$, so the exceptional set also has conditional probability $o(1)$. Integrate the score density $e^{-s_i}/\sqrt{\pi s_i}$ to get the claimed probability.

The transverse lift sum $Z_{-i}^2=Z^2-b_i y_i^2$ is
$(1\pm 2\epsilon)L$. In fact as long as it exceeds $L/2$, the
integrated nonlinear log changes on each transverse coordinate
are $O(H\int b_h/L)=o(1)$ by testing twice the initial modulus
and using (3),(5),(6). This closes the lower test.
For the designated coordinate put $U_i=u_i^2$. Directly from (17),
$$
 (3/y_i^2)'=-(a_i-p_i){b_i\over Z^2}{6G(u_i)\over U_i}
                          -2\epsilon_i(3/y_i^2).                 \tag{21}
$$
The formula follows by differentiating $3/y_i^2$ and using
$U_i=b_i y_i^2/Z^2$. The linear integrating factor including jumps differs from one
by $O(H^{-10})$. By (F5), $6G/U_i\ge1$ and equals $1+O(U_i)$.
Start at activation if already at or above the small fixed square $\rho$. Otherwise up to the first subsequent crossing, $Z^2\le (1+2\epsilon)L/(1-\rho)$, so after removing the linear term the decrement is at least $(1-o(1))(1-\rho)/(1+2\epsilon)$ times the clock increment. Choose this coefficient above $1/(1+\xi)$. During inactivity the adjusted reciprocal can only decrease from its initial value at most $(1+o(1))3/(2j)$. Thus crossing is forced by $v$.

At that crossing let $W=L$. Then $y_i^2\ge c_\rho W$ and
subsequently $Z_{-i}^2\le C H^4 W$ for the next $C_\rho H^4$
units if $W\ge k/H^4$, by the global bound. If $W<k/H^4$
use instead $C H W$ for the next $C_\rho H^2$ units by (16).
Until $y_i^2$ exceeds a sufficiently large constant times the
respective upper bound, (21) has decrement at least a constant
divided by that upper bound by the active floor. Thus it exceeds
this level in $O_\rho(H^4)$ or $O_\rho(H)$ respectively, with
constants chosen to leave another $C J$ units in the same interval.
It then has $U_i\ge1/2$ and grows in modulus at a fixed positive
log speed up to the integrable error, so (19) holds at a grid
time in this extra duration. There can be no earlier assignment
elsewhere since transverse moduli remain small. These labels
were tails from the start.

Their mass per label at assignment while waiting is at least
$e^{-C(J+H)}$.
At the preceding eligible grid point the assignment test must have failed, and transverse moduli are $O(\sqrt H)$. For a recent activation use the polynomial preactivation bound instead. Bounded speeds and log jumps therefore give $\log|y_i|\le C(J+H)$ up to assignment, so $\int U_i\le C(J+H)$ by (17) and $G(u_i)\ge U_i/6$. By (F9), $u\cdot\nabla V-2V\ge2V\ge0$. Hence $\mathcal C(u)\ge-C\sum_i U_i^2$ by (F5) and (F7). The transverse fourth powers integrate to $O(H^2 H^{-23})$ by (14). Use $|z(0)|/Z(0)=1$, continuity of $Z$, (17) and (18) for the asserted mass lower bound. After assignment the squared mass gains
$4\beta a_i$ per unit in logarithm up to integrated $O(1)$
on active waiting intervals. Subtract the $b_i$ log equation
from the rate of this individual assigned row. The difference
of log squared rates is
$2(d_i-Z_i)-4V(e_i)-2f_i+O(k^{-200})
=4\beta(a_i-p_i)-4V(e_i)-2f_i+O(k^{-200})$ by chord accuracy.
Use the active waiting floor, $\int p_i\le C$ before hit,
(12) and (3).
The endpoint log change of $b_i$ is bounded, the jumps cost $o(1)$ and $\int V(e_i)\le C\int b_i/L+o(1)$. Thus the bin supplies at least $\exp(-j+4\beta a_i(t-v)-O_\xi(H^4+J+H))$ when the travel time is available. Comparing with $S\le Ck$ gives (20). If the time is unavailable
the delay alone suffices.

Taking $j=\lceil H^{30}\rceil$ gives (3) strictly. The inactive
part costs $O(H^{-98})$, the active part up to clock $3/j$
costs $O(1/j)$, and the rest costs $O(j/H^{98})$ by (20).
Taking $j=\lceil\sqrt k\rceil$ forces every active waiting line
to hit within $C\sqrt k$ after activation by $L\le Ck$.
Thus all hit by $T$ for $C_T$ large independently of $P$.

A further consequence used for exceptional projections is the
following. At any time with $L\le W$, all lines **then active**
hit within $o(W)$ if $W\ge H^{98}$, in the sense that their
remaining waiting durations on the available interval have
this bound. For $W\ge k^{.6}$ use the global $\sqrt k$ bound.
Otherwise use (16) with $j=\lceil\sqrt{H W}\rceil$ and the
lower clock speed $c/(HW)$, then (20). The total duration
$O(\sqrt{HW}+H^4)$ fits inside $k/(HW)$ since
$H^{3/2} W^{3/2}=o(k)$. These statements hold also for
$W$ a fixed multiple of the indicated scale. $\square$

## 6. Mass of the tails

**Lemma A9 (mass at assignment or truncation).** The total mass ever entering assignments, plus unassigned mass at
the endpoint, is $o(e^{-10J})$. This holds with the incoming
values also for proposed grid events. Charge each label once, at
assignment or the endpoint, whichever comes first.

**Proof.** First the true potential is bounded on these prefixes by (F7),
(4),(12) and the discrepancy bound, so all squared masses are
$\le Ck e^{C T}$. The exceptional initial labels cost negligibly
even at their separate charge times, since $T=O_{C_0}(\log d)$ and the probability costs $\exp(-c(\log d)^3)$. For other labels put
$\mathcal I=\{i:s_i\ge s\}$, $N_q=\sum_{\mathcal I}\lfloor s_i\rfloor$.
Choose small fixed $\epsilon>0$ and large $R_0$. Declare a bad
level $v$ at an integer $v\ge\lceil s/2\rceil$ if somewhere
$L\ge R_0 v$ and
$$
     |M+\sum b_i q_i^2-L|>\epsilon L . \tag{20b}
$$
Let $w$ be the maximum of $\lceil s/2\rceil,N_q$ and one plus
the largest bad level (ignore a missing level). For any fixed
small $\zeta>0$, the original probability of tail membership at each value $w$ is at most $e^{-(1-\zeta)w}$ for large $k$.
Indeed $\mathbb E e^{(1-\zeta/4)N_q}\le
(1+C_\zeta e^{-\zeta s/4})^k$ by direct integration. Bad-level
probabilities are $\le k^C e^{-c_\epsilon R_0 v}$ by the Gaussian
bound (20a) with all teachers included, using a half tolerance and half threshold
on the time grid. Multiplicative changes between grid points
are $1+O(\Delta)$, with both sides of cuts included. Increase
$R_0$ accordingly. Above the artificial floor take the union of $N_q\ge w$ and a bad level at $w-1$. A tail from (1) without a high score fails
even at level $\lceil s\rceil$ since $L\ge H^{98}$ and
$\sum_{j>k}q_j^2/(d-k)=1+o(1)$ on nonexceptional labels.
For the teacher-only cut the extra probability is at most
$k^C e^{-c H^{40}}$ by the same generating function with weights
divided by their maximum, sufficient at the artificial floor.
This proves the stated estimate also there. The same calculation
for each proposed cut bounds its mass by $Ck e^{-c H^{40}/2}$
and each relative moment loss by $C e^{-c H^{40}/2}$ using the
incoming coordinate comparison and Gaussian fourth moments.
Indeed the relative loss on coordinate $j$ is bounded by $C\mathbb E[q_j^2{\bf1}_{\rm fail}]\le C\sqrt{3\Pr(\rm fail)}$. Sum with the moment weights for the mass and use $-\log(1-x)\le2x$ for small losses. Summing over the grid improves the deletion tests without a factor $d$.

It suffices to bound the log squared-mass gain by $(1-\kappa_A)w$
for some fixed $\kappa_A>0$ before choosing $\zeta<\kappa_A/2$.
For $w\ge C' T$ this follows by the global potential bound with
large $C'$. Thus assume $w<C'T=o(k)$.
Put $W_q=R_0 H^2 w$. The factor $H^2$ allows an $O(H)$
integral of pole excess in the projection estimate below.
Call the interval before the first $L\le W_q$ regular and the
rest the final interval, allowing either to be empty.
Use both sides at jumps. On the regular part the raw weighted
sum is within $\epsilon L$, and every score is $\le 2w$ since $s\le2w$. For $i\in\mathcal I$ we have the sharper $s_i\le w+1$ by the definition of $N_q$.
Define the cutoff as the first $\max_i|y_i|\ge e^J$.
Before it, including its incoming endpoint, $Z\le k^C e^J$.
After it at least one coordinate active at cutoff has
$|y_i|\ge k^{-C}e^J$ by (18) and the preactivation bound.
Every coordinate polynomially bounded at cutoff stays negligible
in direction square ($\le e^{-J}$), by the same first-contact
argument as for (19), comparing with this coordinate. This applies
in particular to all inactive lines then, and to the complement.
More precisely the witness gives $Z^2\ge k^{-C}e^{2J}$. Under a twice-cutoff-modulus test a polynomially bounded competitor has square at most $k^Ce^{-2J}$. Its nonlinear log increase is negligible through $2T$, closing the test. Starting below $e^{J/2}$ gives instead square at most $k^Ce^{-J}\le e^{-.8J}$. While a row is retained, $U_i\le Cs b_i/L$, so (17) limits its log modulus increase to $O(sH^{-25}+H^{-10})$. Hence a retained row cannot reach cutoff.

**Before cutoff.** At every endpoint $v$ up to cutoff or earlier charge, we claim
$$
 \left(\log\frac{|z(v)|^2}{|z(0)|^2}\right)_+=o(w). \tag{21a}
$$
Indeed $2\log(Z(v)/Z(0))\le C(J+H)=o(w)$, including a possible crossing jump. In (17) the positive part of $\mathcal C(u)$
is bounded by
$$
 C\max_i(p_i-a_i)_++C\sum_{\rm all} U_i b_i/L+O(k^{-200}) \tag{21b}
$$
since $2J_4(v)-vJ_4'(v)\le0$. The first term integrates to
$O(H)$. On the regular part $Z^2\ge(1-2\epsilon)L$.
Indeed on a lower excursion with $|y_i|\le |y_i(0)|$ the
relative loss in modulus is $O(H^{-10}+H(w+1)/L_{\min})$
where $L_{\min}$ is the running regular minimum. Use (17),
(9) for the pole excess, and $U_i\le C(w+1)/L_{\min}$ under
the test $Z^2\ge L/2$. This improves that test for sufficiently
large $R_0$ and gives the stated precision by the raw sum.
For $i\notin\mathcal I$, (17) and $\int b_i/L\le2H^{-25}$
then give $|y_i|\le2|q_i|$ by the cubic estimate. Their part
of the second term integrates to $o(1)$ by (14). The complement
is negligible. Each counted coordinate while waiting costs
$O(J+H)$ even without the factor $b_i/L$, since (17) bounds
$\int U_i$ until cutoff by the log increase plus errors.
Once learned use $\int b_i/L\le 2H^{-25}$. Since
$|\mathcal I|\le w/(s-1)$ these costs total $o(w)$.

If the final interval occurs, $w\ge c H^{96}$. The previously
learned lines cost at most $CH/H^{98}$ there by the maximum
version of (5). The others number $O(H W_q)$ by (6) and
the waiting floor, so even summing $\int b_i/L$ for each gives
$o(w)$. This proves the claim without any lower projection
bound on the final interval.

**After cutoff.** For the fixed set active at cutoff, (9)
and (F7) bound the log gain on any subsequent interval by
$$
 CH+4\int\sum_{i\ {\rm active\ at\ cutoff}}
                        (a_i-p_i)_+ J_4(u_i).                    \tag{22}
$$
Here we integrated $-4\mathcal H$, discarding $-4V$ and favourable quadratic terms. The fixed set remains active at every later left endpoint.
All other squares are negligible. On the final interval after
cutoff use the short duration result following (20) starting
at the small crossing if cutoff preceded it. If cutoff comes
later, we include lines activated since that
crossing. In this case apply (16) and the global bound as follows.
In fact $L\le C H W_q$ **ever after** this crossing.
To see this put $W=W_q$, fix the set already active at
crossing and suppose $HW\le c k$ for sufficiently small fixed
$c$ (otherwise the bound follows from $S\le Ck$).
The proof of (15) gives the same upper bound on every later
subinterval with this fixed set. Where $M\ge C_{\rm high} HW$ throughout
a subinterval it gives $\int l\le C$ by keeping the negative
$-\int M$ in the weighted estimate, with $C_{\rm high}$ large, again
on suffixes. Thus $M\le C HW$ by upward excursions using (2).
For the old learned moments after the first $k/(HW)$ units,
apply (5) over the last $k/(HW)$ units. All suffix integrals
of $l$ are bounded above there, so $\mathfrak r(u)\gtrsim \mathfrak r(\text{end})$
and each such moment is $O(HW/k)$. The earlier part is (16)
and the remaining lines number $O(HW)$. This proves the assertion.

Hence in either order start at the later time with $W'=C H W_q$.
For $W'\ge k^{.6}$ use $O(\sqrt k)=o(w)$ since
$w\gtrsim k^{.6}/H^3$. Otherwise use
$O(\sqrt{H W'}+H^4)=o(w)$. In both orders, after $o(w)$
additional time all relevant lines have hit if time is available.
Pay bounded rates until then and subsequently use
$(a_i-p_i)_+\le b_i+(d_i)_-$, (5) for the learned maximum
and (9) in (22). Thus the final interval costs $o(w)$.

It remains to charge the regular part after cutoff. Only
$\mathcal I$ need be counted by the small-score bound at cutoff.
Learned intervals cost $O(H)$ per counted index by (9).
For a waiting index count from first $U_i\ge\rho_A$ or
$|y_i|\ge e^{J/2}$ (whichever first), with $\rho_A$ a sufficiently
small fixed constant. Below this modulus at cutoff its
future square is negligible by comparison with the cutoff
coordinate, using (18) and the cubic upper bound as before
(with bound $e^{-.8J}$ on the square). Only activations
up to and including cutoff are needed.

Such a first threshold on the regular part while waiting,
at time $z_{\rm th}$, satisfies
$$
                 \mathcal T_i(z_{\rm th})\ge(1-\xi)3/(2s_i).                       \tag{23}
$$
Integrate (21) with its factor to that contact, denoted by $z_{\rm th}$. Up to it $6G/U_i\le1+C\rho_A$ and $Z^2\ge(1-2\epsilon)L$. The total adjusted decrement is at most
$$
 \frac{(1+o(1))(1+C\rho_A)}{1-2\epsilon}
 \left(\mathcal T_i(z_{\rm th})+\frac{C}{R_0H^2w}\right) . \tag{23a}
$$
Use the preactivation integral for the second summand. The initial reciprocal is $(1+o(1))3/(2s_i)$ and the terminal value at most $C/(\rho_A R_0 H^2w)+3e^{-J}$ by the threshold and bounded $b_i$. Jumps are included in the factor. These errors fit
(23) for small $\rho_A,\epsilon$ and then large $R_0$ since
$s_i\le w+1$. In particular the line is already active.
Using $j=\lceil(1+4\xi)s_i\rceil$ in (20) (take $\xi$ small)
shows the waiting duration from threshold costs at most
$(1+4\xi)s_i+O_\xi(H^4)$ at rate $4\beta a_i$.
Indeed $s_i\ge s$, $w=o(k)$ and $(1-\xi)(1+4\xi)>1+\xi$ for $0<\xi<1/2$.

We justify a strict saving on this rate even when several
large coordinates compete. Fix small $\gamma_A>0$. While
$U_i\le1-\gamma_A$, (F5) saves the factor $(1-\gamma_A)^2$.
From first $U_i\ge1-\gamma_A$ at or after cutoff until hit,
assignment or truncation, the integral of $U_i$ is $O(J+H)$.
Here it suffices to consider the still waiting line $i$,
active at cutoff, and other lines active at cutoff.
At first such cap all other moduli of lines active at cutoff and still waiting, divided
by $|y_i|$ are $\le C\sqrt{\gamma_A}$ by the active waiting
floors. While both wait these ratios remain $\le 2C\sqrt{\gamma_A}$.
Indeed $U_j/U_i\le C'(y_j/y_i)^2$, so under this test (17) gives
$$
 (\log|y_j/y_i|)'\le(4R b_0 C'C^2\gamma_A-.9/6)U_i+|\epsilon_i|+|\epsilon_j|. \tag{23b}
$$
Choose $\gamma_A$ to make the coefficient strictly negative. The integrated errors and jumps are $o(1)$, closing the test even through exits and returns to the cap.
This also gives exponential decrease in $\int U_i$.
If a competitor hits, its further modulus increase is at
most polynomial by (9). Competitors already learned at
first cap have at most polynomial initial ratio by the active
moment lower bounds, then the same upper estimate. Inactive
at cutoff have negligible direction square and polynomial
modulus at cutoff, remaining within twice that bound up to
the small integrated errors by the cutoff argument.
At first cap $|y_i|\ge k^{-C}e^J$ by (18) applied to the
cutoff coordinate and $Z^2\ge k^{-C}e^{2J}$. Consequently
all ratios, including $1/|y_i|$, are at most
$k^C e^{-c\int U_i}$ from first cap, using (17) also for
$i$ itself. As soon as the integral exceeds a sufficiently
large multiple of $J+H$, (19) holds at the next grid point
if still waiting, with slack for the intervening bounded speeds.
This proves the assertion, including a possible final partial
grid step. It implies the claimed cost bound also for $U_i^2$.

Thus the regular contribution in (22) is at most
$$
 (1-\gamma_A)^2(1+4\xi)\sum_{\mathcal I}s_i+
                     O_\xi((H^4+J)|\mathcal I|+H). \tag{23c}
$$
Choose $\gamma_A$ first and $\xi$ so the coefficient is strictly
below one. The score sum is at most $w+|\mathcal I|$ and
$H^4=o(s)$. Combining all intervals leaves a fixed saving
$\kappa_A>0$. The charge integral is at most
$Ck\sum_{w\ge s/2} e^{-\kappa_A w/2}$ plus the negligible
exceptional term, as required. $\square$

**Lemma A10 (continuation).** All tests hold through $2T$ and all lines hit by $T$.

**Proof.** At reset the moment and coordinate estimates,
score cost and Gaussian grid estimates initialize the construction.
There are no active lines. On each tested prefix, (4) to (14)
improve the mass floor and rate tests, (17) to (21) improve chords
and clocks, and the charge estimate improves the tail test.
All arguments used only available times, also when a clock
deadline is beyond the endpoint. At a grid time include all
proposed assignments at their incoming charge, and include
background labels failing proposed cuts at their incoming mass.
They obey the same trajectory estimates even while retained.
Apply assignments before cuts, testing (19) on the incoming
values. The new pole errors are bounded by the improved chords,
and the jumps in the moments and the lift are covered by the
improved budgets. The field and coordinate bounds follow on
the outgoing side from (12) to (14) with the new moments.
No newly cut diffuse row requires immediate assignment since
the background coordinate comparison and (17) keep its lift
small (use (1), (3) and the cubic bound throughout retention).
Between grids the estimates extend by continuity, or by the
uniform bounds on the closure of the retained label set for
suprema. There are finitely many grid times. This closes all
tests through $2T$ and proves all hits by $T$. $\square$

## 7. Evolution after all hits

**Lemma A11 (deterministic endpoint).** There is a deterministic time $t_e\le2T+k^{100}$ from reset with normalized residual norm $O(H k^{-99})$.

**Proof.** Choose a deterministic grid time $t_f\in[T,2T]$ at which
$\max b_i\le C H/T$. This exists by (5) for the set learned
by $T$ and bounded log speeds and jumps. There
$$
                     B/\max b_i\ge H^{70}.                       \tag{24}
$$
Average on the inner half and move to the next grid point, using downward jumps. If $B\ge L/2$, (6) gives ratio at least $ck/H^2$. Otherwise $M\ge1$ and (5) from hit gives $b_i\ge c k^{-\theta}/(1+2T)$, so the ratio is at least $ck^{1-\theta}/H$. The incoming to outgoing moment factors are uniformly $1+o(1)$.
Thus the teacher-only cut at this grid point gives
$\sum b_i q_i^2\ge .79 B$ on all survivors. Freeze membership
just after this grid point. Continue the true continuum for
$k^{100}$ more units.

Continue using (2) with the same field interpretation. Test unassigned mass and assigned chords
at $e^{-J/3}$ and the rate errors of (2) and the background at
supremum and integral $H^{-5}$ now taking the **common maximum**.
These tests concern the extension only. We detail why the earlier
moment estimates used on this longer horizon remain valid.
The $Q$ argument proving (4) works from reset through this
horizon since the additional error cost is $o(k)$ and there are
no further jumps. The excursion proofs give the same floors
on $X_i,p_i$, and (5) continues, since $k^{100} c_o=o(1)$
uniformly. The running-minimum proof below (8), using horizon
$2T+k^{100}$ in place of $2T$, gives $M\ge k^{-C}$ and
$b_i\ge k^{-C}$ (the $O(H)$ constant increases). In detail,
use the last crossing of $k/(1+2T+k^{100})$, and
$b_i(t)\ge c(M(t)/(Ck))^\theta/(1+2T+k^{100})$
from hit. The remaining estimates through (11) and the subsequent truncated-log argument in Lemma A5 require only
these polynomial bounds, the floors and the separate error
integrals. Thus $\int |l|\le CH$, and the learned maximum
bound from (5) gives $\int\max b_i\le CH$ on the extension.
For signed deviations use (10) with all $h_i=g$, common
forcing bounded by $C(\max b_i+\max|f|)$ and damping at
least $c$. Here and below $\max|f|$ includes the pole errors.
Thus $(|d_i|)'\le-c|d_i|+C(|l|+\max b_i+\max|f|)$. Use the same exponential majorant for every line, take the maximum and then integrate to obtain
$$
 \int_{t_f}^{t_f+k^{100}}
   (|l|+\max |d_i|+\max b_i+\max|a_i-p_i|+M/k)\le CH,              \tag{25}
$$
using $M=-l/2-\sum d_i$. The same integrand on the extension
is bounded pointwise by a constant.

The coordinate comparison with Gaussian squares persists by
log subtraction. Set $\mathfrak r=(M/M(t_f))^\theta$, $u_{\rm int}=\int_{t_f}^t \mathfrak r$,
$b_{\max}=\max b_i(t_f)$. Formula (5) bounds each teacher
numerator on a survivor by $C s \mathfrak r b_{\max}/(1+b_{\max}u_{\rm int})$
and the sum below by $c \mathfrak r B(t_f)/(1+b_{\max}u_{\rm int})$.
Complement numerators are negligible by the polynomial floors
and the initial cuts. Thus every background square is
$\le C H^{-65}$. (F9) now bounds each paired error by $C H^{-65} b_i+k^{-200}$ (also off span). The bounds in (F5) applied to (F7) bound the own and common higher teacher terms by $C H^{-65}\max|a_i-p_i|$.
The pole and omission discrepancies cost $O(k e^{-J/3})$.
By (25) this strictly improves both rate tests, including their
initial values.
In detail the integrated common bound is at most $CH^{-64}+Ck^{100}(k^{-200}+k e^{-J/3})=o(H^{-5})$.

The potential and its spherical derivatives through order two
are bounded globally by
$$
 C(|l|+\max |d_i|+\max|a_i-p_i|+\max b_i+c_o+k e^{-J/3}).          \tag{26}
$$
For an integrated student kernel above the constant, with
covariance norm $N_{\rm cov}$, values and first derivatives are $O(N_{\rm cov})$
by $|\arcsin v|\le(\pi/2)|v|$ for inner product $v$ and covariance Cauchy-Schwarz.
In (F5a) on a unit tangent, use twice
the squared tangent component of the source for $|v|\le1/2$,
and one otherwise for the quotient, the latter set having
mass $\le4N_{\rm cov}$. The same argument applies to the absolute
signed pole differences. This proves (26). The axes are
stationary in angle by reflection, so the assigned chords
grow by at most $k^C$ by (25) to (26) and the mean value bound
in spherical distance. Unassigned mass grows by at most
$k^C$ as well. This closes the tests, proving (25).

There is a deterministic time $t_e$ on the extension with
the integrand of (25) at most $C H/k^{100}$. The normalized
residual norm there is $O(H k^{-99})$ by summing absolute
pole discrepancies, $L$, unassigned mass and chord errors,
since the features have bounded norm and are Lipschitz. $\square$

## 8. Sampling the deterministic endpoint

**Lemma A12 (width).** There exists $C_6$ depending only on the data bounds such that for $D\ge C_6(\log d+\sqrt k)$ the normalized actual residual at the same time is $O(Hk^{-99})$ with probability $1-o(1)$.

**Proof.** Through the chosen endpoint the integral of a global bound
for the absolute potential, spherical gradient and Hessian
of the true continuum is at most
$$
                     C_3(\log d+\sqrt k).                        \tag{27}
$$
Before reset use Lemma A1 with $|S-A|+N_{\rm full}+R$ and the covariance
argument of (26), during learning use (4) and the same covariance argument for the Hessian, with (12) for the lower derivatives, and on the extension use (25) to (26).
$C_3$ is independent of the upper constant in $k=O((\log d)^2)$.
For a fixed field the Hessian of $r_z\mathcal H(\widehat z)$ in radial and tangent coordinates is
$$
 \begin{pmatrix}2\mathcal H&(\nabla_s\mathcal H)^T\\
 \nabla_s\mathcal H&2\mathcal H I+\nabla_s^2\mathcal H\end{pmatrix} . \tag{27a}
$$
Differentiate $|z|(2\mathcal H u+\nabla_s\mathcal H)$. Thus an absolute curvature bound $G_{\rm row}$ has the same integral estimate, splitting segments at zero where the row gradient is continuous.

Here are details on sampling to specify the exponent. Write
$U=\log d+\sqrt k$, and use time from initialization. Sample
independent continuum rows divided by $\sqrt m$ and multiplied
by independent $\sqrt{\chi_d^2/d}$, writing $Y$ for this array.
This coupling gives the exact Gaussian initialization of the
actual normalized array $Z_{\rm act}$, since the prescribed-field
motion is homogeneous. If $e$ is the normalized sampled output
error against the continuum, variance in Gaussian $L^2$ gives
$$
 {\mathbb E}(e(1+t_e)+\int_0^{1+t_e} e)
      \le e^{C U}/\sqrt m . \tag{27a.i}
$$
Indeed all unsampled squared lengths are bounded by $e^{CU}$
by (27) and (F4), the chi-square multiplier has second moment
at most three in mass, and the time factor is polynomial in $k$
and $\log d$. By Markov and the mean of the multipliers, with
probability tending to one the bracket is at most $e^{C_4 U}/\sqrt m$
and $\sup\|Y\|_F\le e^{C_4 U}$ with $C_4$ enlarged.
Indeed at time $t$ the expected squared norm error is at most $e^{CU}/m$ by independence and $\mathbb E(\chi_d^2/d)^2=1+2/d$. Integrate the square root and use Markov with extra factor $e^U$. For the array norm use $\sup\|Y\|_F^2\le e^{CU}$ times the average of the mass multipliers. This needs one time integral and the deterministic endpoint.

Write $\Phi_\Sigma$ for the sum of row outputs. Its derivative has norm at most $C\|Z_{\rm act}\|_F$, and its remainder at displacement of Frobenius length $x_{\rm err}$ is at most
$$
 C(\|Z_{\rm act}\|_F^{1/2} x_{\rm err}^{3/2}+x_{\rm err}^2). \tag{27b}
$$
Indeed the derivative of a single feature changes by $O(\sqrt{|z||h|}+|h|)$ over displacement $h$. For $|h|\ge|z|/2$ use the size bound. Otherwise the change of sign in the Gaussian derivative occupies planar wedges of probability angle divided by $\pi$, independent of planar radius and orthogonal coordinates. Thus the squared $L^2$ cost on these wedges for any unit linear form is $O(|h|/|z|)$. The other factors vary by $O(|h|)$ after multiplying by length. Integrate and sum by Hölder's inequality.

For $x_{\rm err}=\|Z_{\rm act}-Y\|_F$ stop at $e^{-(2C_4+2)U}$.
The differential of the normalized output has norm at most
$C(\|Y\|_F+1)$ there. Split the gradient difference into test
variation in the continuum field and the remaining residual
difference at the actual array. Put $\Delta Z=Z_{\rm act}-Y$, $n_{\rm diff}=\|D\Phi_\Sigma(Z_{\rm act})\Delta Z\|_2$. In $(x_{\rm err}^2)'/2$ the fixed field costs at most $G_{\rm row}x_{\rm err}^2$. The remaining term is minus the pairing of this differential with actual output minus continuum output. Linearize at the actual array and insert the sampled error. By (27b) the term is at most
$$
 -n_{\rm diff}^2+C n_{\rm diff}((1+\|Y\|_F)^{1/2} x_{\rm err}^{3/2}+x_{\rm err}^2+e). \tag{27c}
$$
Complete the square only on the nonlinear terms, keeping $n_{\rm diff}e\le C(1+\|Y\|_F)x_{\rm err}e$. Divide using $\sqrt{x_{\rm err}^2+\varepsilon^2}$ and let $\varepsilon\downarrow0$. This gives in the integrated sense
$$
 x_{\rm err}'\le C[G_{\rm row}+(1+\|Y\|_F)x_{\rm err}+x_{\rm err}^2]x_{\rm err}+C(1+\|Y\|_F)e . \tag{27d}
$$
On the stop the added coefficient integrates to at most $C(1+t_e)e^{-(C_4+2)U}=o(1)$. Since $x_{\rm err}(0)=0$, Gronwall's inequality gives $\sup x_{\rm err}\le e^{C_5U-D/2}$ by (27), with $C_5\ge C_4$ independent of $C_0$. Take $C_6>2(C_5+2C_4+6)$. Under the stated condition the stop improves and the endpoint output error is $o(k^{-100})$ by the derivative and sampling bounds. $\square$

Choose $0<\eta_{\rm low}<1$ with $C_6\sqrt{\eta_{\rm low}}\le1/2$. For $P\ge2C_6$ and $k\le\eta_{\rm low}D^2$ one has $D\ge C_6 U$. For each fixed $P$ we may use $C_0=(P+1)^2$. Increasing $P$ will leave $C_6$ and $\eta_{\rm low}$ unchanged.

## 9. Fixed-factor extension and moment estimates

**Proposition B1.** For any fixed $0<\eta_{\rm low}<1$, the normalized actual absolute residual is $O(k^{-99})$ by time $C_b\log d+k^2+k^{100}$ with probability $1-o(1)$ if
$$
 \eta_{\rm low}D^2\le k<D^{2.99}. \tag{B1}
$$
Here $P$ is sufficiently large depending only on the data bounds and $\eta_{\rm low}$.

We prove the proposition in Sections 9 to 17. This is the comparison of `PROOF_LISTS_LOG2.md` Lemmas 3 to 19, with the estimates below for the whole interval (B1). We give the argument in full. Throughout, $H\asymp\log D$, $D/k\le1/(\eta_{\rm low} D)$, $k/D\to\infty$ and $d$ dominates every fixed power of $k$. Constants in error bounds may depend on $\eta_{\rm low}$. Constants used to choose $P$ are independent of large $P$.

Here we use the same moments (F6) and rates (F8) for a new comparison starting from the original Gaussian initialization. We first bring all teacher moments close to their targets. Then we transport a restricted background and represent assigned sampled rows by pole masses. For this comparison all lines are active from the start of the waiting period. A passage of an individual row to a large square or modulus will be called an entry, separately from the hit of a line. As before, only the comparison changes at a cut or assignment.

**Lemma B3 (dissipation and the common rate).** In (F8) start with positive background moments, $p_i=0$ and $|l|+\max_i|d_i|+n_o+c_o=o(1)$. Through at most $2k^{100}$ time let the errors $f_i,f_i^p,f_o$ have modulus at most a time envelope $\mathcal F$, with $\sup \mathcal F=o(1)$ and $\int \mathcal F\le1$. Allow finitely many pole injections and background deletions of total mass variation $o(1)$, with cumulative absolute log loss $o(1)$ per background coordinate uniformly. Then
$$
\begin{split}
 & |l|+\max X_i\le C,\quad \min X_i\ge c,\quad n_o+c_o=o(1),\quad
 \int l_+\le C,\qquad |\{t:|l|>h\}|\le C_h\quad(h>0),\\
 & b_i\ge c\text{ while waiting},\quad p_i\ge c\text{ after hit},\quad
 p_i(s)\le C e^{-c(t-s)}\quad (s\le t\le\sigma_i,\text{ left at hit}).
\end{split} \tag{B10}
$$
The constants are independent of the horizon.

**Proof.** First test $n_o\le .01$. Put
$$
 Q=l^2/2+\sum(d_i^2+\delta(p_i-a_i)^2)+(d-k)c_o^2,\qquad
 W_0=\sum[b_i(l-d_i)^2+p_i(l-Z_i)^2]+kn_o(l-c_o)^2 . \tag{B11}
$$
The partial derivatives of $Q$ per coordinate mass are $2(d_i-l),2(Z_i-l),2(c_o-l)$ respectively, counting each complementary copy. Thus $Q'=-4W_0+O(4\sqrt{W_0 S}\mathcal F)$ with error constant one, and $Q'\le-2W_0+2S\mathcal F^2$. A jump of variation $j$ changes $\sqrt Q$ by at most $Cj$ by the triangle inequality, since the complementary vector changes by at most $j/\sqrt{d-k}$ in norm. Initially $Q\le C_R k$ and $|S-A|\le\sqrt{Q/2}$. Stopping at twice this initial upper bound on $Q$, the continuous error costs $O(k\sup \mathcal F\int \mathcal F)=o(k)$ and total upward jump costs are $o(\sqrt k)$. Hence the bound improves and $Q+\int W_0\le Ck$, $S\asymp k$. Now
$$
 l'/4=-Sl+\sum (b_i d_i+p_i Z_i)+kn_o c_o+O(S\mathcal F). \tag{B12}
$$
The forcing sum is $O(k)$ since $\sum(X_i^2+p_i^2+Z_i^2)+(d-k)c_o^2\lesssim k$. Damping and $|\Delta l|\le2j$ give $|l|\le C$. For $X_i>2R+2\sup|l|+2$ both component rates are negative. Allowing the total injection for overshoot gives $X_i\le C$.

For each fixed $h>0$ the time with $l<-h$ is bounded uniformly. Indeed on this set $W_0/k$ has a positive lower bound. Otherwise take a sequence with $k\to\infty$ and this ratio tending to zero, extract limits of $l,n_o$ and a weak limit of the empirical laws of $(a_i,b_i,p_i)$ on their compact box. Write $(a,b,p)$ for the limiting variables and $X_{\rm lim}=b+p$. Then $n_o\to0$ by the complementary term and $\int(X_{\rm lim}-a)=0$ since $k^{-1}\sum(X_i-a_i)=-n_o-l/(2k)$. The limiting expectation of the continuous nonnegative teacher integrand in $W_0$ is zero. On the limiting support positive $b$ requires $X_{\rm lim}=a+l$ and positive $p$ requires $b+gp=g a+l$. Both positive would give $p=a$, $b=l<0$. Thus $X_{\rm lim}\le a-\min(1,h/g)$, a contradiction. The infimum is therefore positive uniformly for large $k$. Dividing the bound on $\int W_0/k$ by it gives the time bound.

When $X_i\le1/2$ both half log rates are at least $l+1/2-\mathcal F$. Thus excursions below $1/2$ have bounded log loss by the preceding estimate at $h=1/4$ and the deletion log budget. Indeed outside this set the rates are positive, inside they are bounded below, and a downward jump costs at most its log loss on $b_i$, including a jump across the level. This gives $X_i\ge c$.

Now the same compactness proof at $l>h$ gives a contradiction since $c_o=o(1)$ under the test again forces $n_o\to0$ along a violating sequence, $X_{\rm lim}>0$ and all possibilities have $X_{\rm lim}\ge a+h/g$ (in the mixed case $p=a,b=l$). This proves the time estimate in (B10).

For $p_i\le .1$ the log ratio $p_i/b_i$ when positive grows at rate at least $2\delta(.9)-4\mathcal F$, and jumps help. If $X_i$ has a very small lower bound this alone need not bound the ratio at first hit. To see the required pre-hit bounds, use
$$
 b_i'/(2b_i)=l+a_i-b_i-p_i+f_i . \tag{B13}
$$
Below $.4$ before hit the same excursion proof gives $b_i\ge c$, also on the incoming side at hit. The terminal waiting ratio is at most $.1/\inf b_i$ on the waiting interval. Integration backwards gives (B10), also when the earlier mass is zero. After hit, on each excursion of $p_i$ below $.1$ its ratio to $b_i$ starts bounded below and increases, hence $p_i\ge c$ by $X_i\ge c$.

Write $I=\int l_+$, $D_i=b_i+gp_i$, $s_i^*=\delta p_i b_i/D_i$, $E_i=d_i-s_i^*$ and fix $D_*>0$ below the lower bound for $X_i$. Adding (F8) gives
$$
 d_i'/2=X_i l-D_i d_i+\delta p_i b_i+b_i f_i+p_i f_i^p
       =X_i l-D_i E_i+O(X_i\mathcal F). \tag{B14}
$$
For each small fixed $h$, $\int l_+^2\le hI+C_h$. For total variation including jumps we claim
$$
 \operatorname{Var}s_i^*\le C_h+C h I,                              \tag{B15}
$$
with $C$ independent of $h$. Before hit use the backward decay, $|b_i'|\le C b_i$, $|p_i'|\le C p_i$, and the partial derivatives $\delta g p_i^2/D_i^2,\delta b_i^2/D_i^2$. Thus the variation density is at most $Cp_i$, with bounded integral. Jumps cost $O(j)$. After hit subtract $1/g$ times the pole log equation from the background log equation to obtain
$$
 w_i=b_i p_i^{-1/g}\asymp b_i,\qquad (\log w_i)'=2\theta(l-b_i)+2(f_i-f_i^p/g) .       \tag{B16}
$$
Jumps decrease $w_i$. Integrating its equation gives
$$
 \int b_i^2+\int b_i l_-\le C+C\int b_i l_+, \tag{B17}
$$
since $w_i\asymp b_i$ and $\int w_i\mathcal F\le C$. Absorbing a small multiple of $\int b_i^2$ gives $\int b_i(b_i+|l|)\le C(1+\int l_+^2)$. By (B14)
$$
 ((d_i)_-)'\le-2D_i (d_i)_-+C(l_-+\mathcal F) \tag{B18}
$$
with positive jumps bounded by deletions. For any fixed $h_0>0$ a common upper bound is $Ch_0+e_{\rm maj}(t)$ where, for the cumulative deleted mass $J_-$,
$$
 e_{\rm maj}(t)=C e^{-2D_*t}+C\int_{[0,t]} e^{-2D_*(t-s)}
 \left[(\mathcal F+l_-{\bf1}_{l_->h_0})\,ds+dJ_-(s)\right],\qquad \int e_{\rm maj}\le C_{h_0}.
 \tag{B19}
$$
Choose $h_0$ with $2(1+C)h_0<D_*$. Splitting $l_+$ at this level too gives $b_i'/b_i\le D_*+e_{\rm aux}$, $e_{\rm aux}=2(e_{\rm maj}+\mathcal F+l_+{\bf1}_{l_+>h_0})$ with bounded integral. As $b_i(d_i)_-$ is bounded,
$$
 (b_i(d_i)_-)' \le -D_* b_i(d_i)_-+C e_{\rm aux}+Cb_i(l_-+\mathcal F). \tag{B20}
$$
Positive jumps cost $Cj$. Thus $\int b_i(d_i)_-\le C(1+\int l_+^2)$, and moving $2b_i(d_i)_+$ to the left in the signed $b_i$ equation gives the same bound on $\int b_i(d_i)_+$. Since $a_i-p_i=b_i-d_i$, $|p_i'|\le C(|l| +|d_i|+b_i+\mathcal F)$ and $|\partial_{p_i}s_i^*|\le Cb_i$, the variation density after hit is at most $Cb_i(|l| +|d_i|+b_i+\mathcal F)$. This proves (B15) by splitting $\int l_+^2$ at the independent level $h$.

For $L_E=\sum(E_i)_++l_+/2$ we have
$$
 L_E'\le-cL_E+Ck\mathcal F+\sum|(s_i^*)'|,\qquad
 (l_+)'\le-ck l_++C(L_E+kn_o c_o+k\mathcal F). \tag{B21}
$$
When $l\le0$ differentiate the positive parts using (B14). When $l>0$, mass balance gives $L_E=\sum(E_i)_--kn_o-\sum s_i^*$. Negative parts have damping $2D_*$ and favourable common term. The extra damping on $kn_o$ absorbs $2kn_oc_o$ since $c_o=o(1)$ under the test. The derivatives of $s_i^*$ cancel on negative parts and cost at most one absolute derivative elsewhere.

The scalar bound uses $b_i d_i+p_i Z_i=D_i E_i$ and $\sum D_i E_i\le C L_E$. These inequalities hold almost everywhere, including level sets at zero. At jumps the costs are $Cj$. Integrating in order gives
$$
 k^{-1}\int L_E\le C+C k^{-1}\sum_i {\rm Var}(s_i^*),\qquad
 I\le C+C k^{-1}\int L_E+C\int n_oc_o. \tag{B22}
$$
The last integral is $O(k^{101}/(d-k))=o(1)$. Hence $I\le C_h+C h I$. Choose $h$ last with $Ch<1/2$. Now $n_o(t)\le n_o(0)e^{2I+2}$ closes the test strictly. $\square$

## 10. Consequences for the clock

Put $\lambda(t)=\int_0^t ds/B(s)$, $\mathcal R(t)=\exp(2\theta\int_0^t l)$, $B_g=(\prod b_i)^{1/k}$ and $\nu=1+1/(2k)$.

**Lemma B4 (age and deviations).** Under Lemma B3, $b_i(t)\lesssim b_i(s)$ for $s\le t$ and $b_i(t)\lesssim(1+t-s)^{-1}$ for $\sigma_i\le s\le t$. We have
$$
 \begin{aligned}
 &b_i(t),\ n_o(t)/n_o(0),\ \mathcal R(t)\gtrsim (1+t)^{-C},
 \quad n_o+c_o\lesssim(1+t)^{-1},\quad kn_o=o(B),\\
 &\int (|l|+\max_i(d_i)_-)\lesssim 1+H,\quad
 \int\max_i(Z_i)_+\lesssim1,\quad \int_{\sigma_i}^{\rm end}|a_i-p_i|\lesssim 1+H .
 \end{aligned}\tag{B23}
$$
Integrals after a missing hit are zero. There is a common envelope $E_b$ with
$$
 |b_i-a_i|\le E_b(t)+C\exp(-c(v-t))\quad(t\le v\le\sigma_i),\qquad
 \int E_b\lesssim1+H,\quad 0\le E_b\le C.                         \tag{B24}
$$
Also $\int_{\rm waiting}(d_i)_+\le C$ per line and
$$
 \int|\alpha_i-a_i^2{\bf1}_{t<\sigma_i}|\lesssim1+H,\qquad
                       \alpha_i\ge c\text{ while waiting}.         \tag{B25}
$$

**Proof.** From a learned time $s$, multiply $\mathcal R$ by the exponential of the accumulated error and log jumps of $w$ in (B16), calling the result $\widetilde{\mathcal R}$. The factor is bounded above and below since injections after hit cost at most their mass divided by the pole floor in log units. Then $\widetilde{\mathcal R}/w$ is continuous with derivative $2\theta\widetilde{\mathcal R}p_i^{1/g}$. Thus
$$
 b_i(t)\asymp\frac{\mathcal R(t)}{\mathcal R(s)/b_i(s)+\int_s^t\mathcal R}
 \lesssim(1+t-s)^{-1}. \tag{B26}
$$
Indeed $\mathcal R(t)\lesssim\mathcal R(v)$ for any $v\le t$ by (B10). The same formula gives forward comparison, which extends across a hit by the waiting floor. Starting at hit gives $b_i(t)\gtrsim\mathcal R(t)/(1+t)$ since $\mathcal R$ is bounded above.

Averaging (F8) gives $(\log B_g)'=2(\nu l+n_o)+O(\mathcal F)$. Subtract $1/\nu$ times this equation from the log equation for $m_o=n_o+c_o$. The remaining drift is $-2\gamma_o m_o+O(\mathcal F)$, $\gamma_o=(c_o+n_o/\nu)/m_o\in[1/\nu,1]$ constant. With $H_o$ equal to $B_g^{1/\nu}$ times the exponential of the integrated error and jumps of $\log(m_o/B_g^{1/\nu})$, we have
$$
 m_o(t)=\frac{H_o(t)}{H_o(s)/m_o(s)+2\gamma_o\int_s^t H_o}. \tag{B27}
$$
Forward comparison gives $H_o(t)\lesssim H_o(v)$ for $v\le t$, so $m_o(t)\lesssim(1+t)^{-1}$ and $n_o\lesssim n_o(0) B_g^{1/\nu}$. Integrating the mean equation now gives
$$
 c\mathcal R/(1+t)\le B_g\le C\mathcal R^{\nu/\theta}(1+t)^C . \tag{B28}
$$
As $\nu/\theta-1$ is bounded away from zero, $\mathcal R\gtrsim(1+t)^{-C}$ and $\int_0^t |l|\lesssim 1+\log(1+t)$ by (B10). Log integration gives the relative complement lower bound. Since $B_g\ge k^{-C}$, $B_g^{1/\nu-1}\le k^{C/(2k+1)}$ and $B_g\le B/k$, we get $kn_o/B\lesssim n_o(0)$.

Convolve the negative deviation inequality with all of $l_-$ to bound the integral of $\max_i(d_i)_-$. On $Z_i>0$, $g d_i=Z_i+\delta b_i$ gives $Z_i'/2\le D_i(l_++\mathcal F-Z_i/g)$. A common exponential convolution with the injections multiplied by $g$ bounds the positive parts, giving their asserted integral. Since $g(p_i-a_i)=Z_i-b_i$, the excess has bounded integral. Integrate the pole log equation from hit, with bounded endpoints and bounded log jumps, and use $\int b_i\lesssim1+H$ there to control the signed deficit and hence its absolute integral.

While waiting, damp $b_i-a_i$ at rate $2b_i\ge c$ with forcing $2b_i(l-p_i+f_i)$. Convolution of $p_i$ is at most $C e^{-c(v-t)}$ by (B10). The remaining convolution with $|l|+\mathcal F$, maximum initial error and deleted mass gives (B24), using the common lower damping constant. It is uniformly bounded by the bounded inputs and total jump budget. For an upper bound use just $l_++\mathcal F$ and favourable deletions, then add $p_i$ to bound $(d_i)_+$. Expanding $\alpha_i-a_i^2=a_i(b_i-a_i)-p_i b_i$ before hit and using age after hit proves (B25). $\square$

**Lemma B5 (a backward estimate).** Under Lemma B3,
$$
 B(t)\le k^{1/4}\quad\Longrightarrow\quad B(t)\lambda(t)\gtrsim H^2 . \tag{B29}
$$

**Proof.** Summing the polynomial lower bound gives $t\ge k^{c'}$ for some $c'>0$. For $U_0=\min(t/2,k^{1/4})$ work backwards through $[t-U_0,t]$, stopping $r_v=\mathcal R(v)/\mathcal R(t)$ at a large fixed maximum $M$. Multiplying out (B26) yields
$$
 b_i(v)\le C b_i(t)(r_v+M(t-v)b_i(v)). \tag{B30}
$$
If the hit intervenes, start (B26) there and use (B10), including $\mathcal R(\sigma_i)\lesssim\mathcal R(v)$. If still waiting at $t$, use (B10) directly. Absorb the second term except for $O(MU_0 B(t))$ indices with $CMU_0 b_i(t)>1/2$. Each exceptional ratio is at most $CM(1+U_0)$. The geometric mean equation and $\int_v^t n_o=O(1)$ give
$$
 r_v^{\nu/\theta}\lesssim B_g(v)/B_g(t)
 \le C r_v[CM(1+U_0)]^{O(MU_0B(t)/k)} \tag{B31}
$$
since $r_v\gtrsim1$. The last factor has log $O_M(k^{-1/2}\log k)$, excluding contact for large fixed $M$. Thus $b_i(t-u)\lesssim b_i(t)$ up to $c/b_i(t)$ by absorption and is bounded thereafter. Integrating with weight $(1+u)^{-2}$ costs $O(b_i(t))$ per line. Cauchy-Schwarz gives $\log^2(1+U_0)\lesssim B(t)\lambda(t)$ as required. $\square$

We record a further consequence of the algebra for intervals without jumps. Suppose $S\asymp k$, $c_o=o(1)$, $c\le X_i\le C$, and let $L_d=\sum(d_i)_++l_+/2$, $m_b=k^{-1}\sum p_i b_i$. Then
$$
 (L_d/k)'\le-c L_d/k+C(\mathcal F+m_b),\qquad
 (|l|)'\le-ck|l|+Ck(L_d/k+n_o+m_b+\mathcal F). \tag{B32}
$$
Indeed on $l\le0$ sum (B14) on positive parts, paying the source $2\delta p_i b_i$. On $l>0$ use $L_d=\sum(d_i)_--kn_o$ and absorb the complement cost as for (B21). In the scalar equation use $\sum|d_i|\le2L_d+kn_o+|l|/2$, absorbing $O(|l|)$ into damping of order $k$. Convolution with $\lambda'e^{-\lambda' v}$, $\lambda'\ge c$, preserves a bound $C/(1+v)$ by splitting at $v/2$.

## 11. Initial interval

Generate $m$ independent labels $q$ of independent standard normal coordinates in the completed frame. The actual initial row in normalized units is $\sqrt{S_0/(a_*md)}q$. For continuum calculations use the original Gaussian probability on retained labels, without renormalizing. Transport the unscaled rows starting at $\sqrt{S_0/(a_*d)}q$, weighting the measure of directions by squared radius. Sampled comparison rows have the extra divisor $\sqrt m$. A test follows the continuum field even when excluded. Write $s_i=q_i^2/2$ for the teacher scores.

Require $q_j^2\le4D$ for all coordinates, the teacher square sum within $.1k$ of $k$, the complementary square sum within a factor two of $d-k$, and square sum at least $c_R k$ on every subset of at least $k/(400R)$ teachers. Use a sufficiently small $c_R>0$. For the initial background also require $s_i\le\eta_o D$ for all teachers with fixed $0<\eta_o<.05$. These cuts preserve the symmetries in Section 2. There are no poles during this interval.

**Lemma B6 (reset estimates).** Given any small fixed $\varepsilon_s>0$, there is $t_b=C_b\log d$ with $C_b$ independent of large $P$ such that the following hold for sufficiently large fixed $P$, with probability $1-o(1)$. Write $v_i=b_i$ on teachers and $v_i=c_o$ elsewhere in this interval. At $t_b$, $|l|+\max_i|d_i|=O(1/\log d)$ on teachers. For the unscaled test $z^*$ at $t_b$,
$$
 \begin{split}
 & (z_i^*)^2=b_i q_i^2(1+O(\varepsilon_s)),\qquad
 |z^*|^2\asymp k,\qquad n_o\asymp1/\log d,\\
 & \Lambda_i=D^2\int_0^{t_b}a_i v_i/S\,dt\le C D^3/(Pk)\le C D/(\eta_{\rm low}P)\le\varepsilon_s D,\\
 & 3D^2 b_i/(z_i^*)^2=3D^2/(2s_i)-\Lambda_i+
 O_{\eta_{\rm low},c}(1+ D^3 k^{-1}\sqrt{D/k})\qquad (s_i\ge cD).
 \end{split} \tag{B33}
$$
In the last line $c>0$ is any fixed constant and we use sample tests. The coordinate estimate includes complementary coordinates with $c_o$ in place of $b_i$.
The first line holds on the support and all sampled tests. The Frobenius error on sampled background rows and the individual relative errors on all sampled tests, comparing actual rows with $z^*/\sqrt m$, are at most $e^{-.4\eta_oD}$.

**Proof.** All samples pass the norm, subset and coordinate restrictions with high probability since $P>1$, $k/D\to\infty$ and $d/D\to\infty$. The maximum failure costs $O(md e^{-2D})$, and the norm tails are $O(e^{-ck}+e^{-c(d-k)})$ per row. A failing subset requires at least half the minimum size to have modulus below a small fixed number, with probability $e^{-c_R' k}$ by a binomial union. Gaussian integration gives removed probability and relative initial moment changes at most $e^{-.8\eta_o D}$, using the normal tail with a factor $O(1+D)$ for a squared coordinate and Cauchy-Schwarz for the norm and subset exclusions. The omitted sample fraction is at most $e^{-.7\eta_o D}$ with high probability by Markov's inequality. On all samples the $j$th largest teacher square is at most $C(\log(ek/j)+D/j)$, since the subset and sample union costs $\exp(D+j\log(ek/j))$ against $\exp(-C'(j\log(ek/j)+D))$ for arbitrarily large fixed $C'$ by increasing $C$. Thus
$$
 \sum_{i\le k} q_i^4\lesssim k+D^2\le(1+\eta_{\rm low}^{-1})k . \tag{B34}
$$

Extend $a_i$ by zeros, $d_i=v_i-a_i$ and $f_i=f_o$ off span. Test $\max v_i\le100RS/k$ and $1/2\le z_i^2/(v_i q_i^2)\le2$ on the support and sampled tests, using the multiplicative solution at zeros. If teachers carry half the mass, at least $k/(400R)$ have $v_i\ge S/(4k)$, since these carry at least $S/4$. Otherwise use the complement norm. Thus $r=|z|^2\asymp S$ and the largest direction square is $O(D/k)$. In (F9) the tail is $CS e^{-ck/D}\le(S/k)O_{N_0}(k^{-N_0})$ for each fixed $N_0$. Hence (F7) gives
$$
 |R_i|+|f_i|\le C(D/k)(1+S/k). \tag{B35}
$$
Here and in the two tests the constants before time integration are independent of $C_b,P$.

The student kernel integral lies between $S$ and $(\pi/2)S$, the teacher one between $A$ and $A+b_0R$ by (F4) and the series. Thus above $4A$, $S'\le-2S^2$, and below $A/4$, $(\log S)'\gtrsim k$. This proves entry and invariance in $[A/4,4A]$ within $O((1+\log d)/k)$ and $\int_0^t S\lesssim kt+\log d$. Subtracting the moment log rate from twice (F7) gives total absolute log ratio change at most
$$
 C\frac Dk(C_b\log d+\log d/k)\le C(C_b+1)/(\eta_{\rm low}P)+o(1). \tag{B36}
$$
Indeed $D\log d/k\le1/(\eta_{\rm low}P)$ by (B1). We impose a fixed small margin on (B36), including the requested tolerance.

Through entry and another $O(\log k/k)$ the same integration gives $o(1)$. The spread of log moments has upper derivative at most $2R+4\max|f_i|$ by damping of the extremal difference. It stays $o(1)$ through this short time, so $v_i\asymp S/d$. After entry $l'=-4Sl+4\sum_{\rm all}v_i(d_i-f_i)$ gives $|l|\le5R$ after the additional time. Thereafter $E_0=CD/k$ bounds $|f_i|$. At a maximum of $l-2E_0$ and all $d_i$, the former has negative drift if active, the latter have derivative at most $6v_iE_0$. Up to $6R$ this costs at most $42R t_b E_0$, at most $C C_b/(\eta_{\rm low}P)$ and made less than $R/2$ by $P$. The lower face $l=-6R$ points up. Thus $v_i\le7R$, $S=A+O(1)$ and the maximum test improves. These arguments apply simultaneously on every prefix.

At this stage put $\mathcal D=\sum_{\rm all}[v_i-a_i-a_i\log(v_i/a_i)]$, using $v_i$ at zero target, and $\mathcal Q=l^2/2+\sum_{\rm all}d_i^2$. Initially here $\mathcal D=O(k\log d)$ since $v_i\asymp k/d$. Direct differentiation gives
$$
 \mathcal D'=-2\mathcal Q+2\sum_{\rm all}d_i f_i\le-2\mathcal Q+Ck E_0,\qquad
 \mathcal Q'=4\sum_{\rm all} v_i(d_i-l)(l-d_i+f_i)\le S E_0^2. \tag{B37}
$$
Within $C'\log d$ one gets $\mathcal Q/k\le C/C'+CE_0$ somewhere, thereafter an increase at most $Ct_b E_0^2=O_{\eta_{\rm low}}(D^{-1})=o(1)$. The forcing average for $l$ is bounded by $(\max v_i\,\mathcal Q/S)^{1/2}+E_0$. Thus $|l|\le .1$ after one more unit for large $C'$. Each teacher below $.5$ then has log speed at least $.7$ and cannot cross back. Its log deficit is at most $C(1+C')\log d$ by the bounded rates since entry. These times determine a finite $C_b$ leaving half the interval. We choose it under the fixed margins just used and then impose them by $P$.

On the last half $B_g\asymp1$, so (B27) gives $n_o+c_o\lesssim(1+v)^{-1}$ in elapsed time $v$, since $t_bE_0=O(1)$. For the reverse bound start (B27) at mass entry with $n_o\asymp1$. Divide numerator and denominator by the final $H_o$. Its earlier values relative to the final one are bounded by bounded $B_g$ and its final lower bound. Choose the error factor one at entry, so the final $H_o$ is bounded below. Thus $n_o(t_b)\gtrsim(1+t_b)^{-1}$. Convolving (B32) with no poles first for $L_d/k$, then $|l|$, then (B14) for each teacher gives $O((1+v)^{-1}+E_0)$, as claimed. Also
$$
 \int_0^{t_b}(|l|+\max_{\rm all}|d_i|+(D/k)(1+S/k))\,dt\lesssim\log d . \tag{B38}
$$
Indeed during entry $(|\log(S/A)|)'\le-4|S-A|+O(1+S/k)$ by the mass equation and maximum test. Thereafter the rates are bounded.

For precision, $\int z_i^2z_j^2/r$ in label probability is $O(v_i v_j/S)$ by the ratio test. Thus (F9) costs $O(S/k^2)$ and the common teacher fourth sum on samples is $O_{\eta_{\rm low}}(1/k)$ by (B34). In a squared coordinate average the same bound follows by Gaussian sixth moments, and the own $G$ term costs $O(1/k)$. Consequently the log ratio error rate on samples is $O_{\eta_{\rm low}}((1+q_i^2)/k+S/k^2)$ on teachers, omitting $q_i^2$ off span. Integrating and using the coarse bound to exponentiate gives relative square errors $O_{\eta_{\rm low}}((1+q_i^2)D/k)$ and $O(D/k)$ respectively throughout.

For each fixed time the deterministic weights $v_i/S$ sum to one with maximum $100R/k$. The centred weighted square log moment is at most $C\tau^2/k$ for $|\tau|\le ck$ by the normal integral. Thus the weighted sum differs from one by $O(\sqrt{D/k})$ on all samples throughout. Indeed with a large fixed multiplier $C'$ on the deviation, use parameter of order $C'\sqrt{Dk}=o(k)$ in exponential Markov. The exponent $c(C')^2D$ pays $D+C\log d$ for the rows and a sufficiently fine $d^{-C}$ mesh. The normalized weights have speeds bounded by $d^C$ by (F8), (B35) and $S\le Cd$, and the square sums are $O(d)$. Summing the relative errors with weights $v_i q_i^2/S$ costs $O_{\eta_{\rm low}}(D/k)$ by (B34), so $r/S=1+O(\sqrt{D/k}+D/k)$.

For $s_i\ge cD$, $y=z_i/\sqrt{v_i}$ satisfies $y^2\asymp_c D$. Differentiation gives
$$
 (3D^2/y^2)'=-D^2 a_i v_i/r\,(1+O(D/k))+O_{\eta_{\rm low},c}(D(1+S/k)/k). \tag{B39}
$$
The additive error integrates to $O_{\eta_{\rm low},c}(D\log d/k)=O_{\eta_{\rm low},c}(1)$, the initial moment change costs exponentially little and replacing $r$ by $S$ and dropping the series error costs $O_{\eta_{\rm low},c}((D^3/k)\sqrt{D/k})$. This proves (B33), keeping the full deterministic shift $\Lambda_i$.

**Comparison with the actual start.** We give the distance calculation also used later. For two arrays write $J_{\rm row}$ for their Frobenius distance and suppose the sum of squared lengths in each is $O(U_{\rm mass})$. For the sum of row outputs the derivative norm is $O(\sqrt U_{\rm mass})$ and the remainder using the derivative at the first array is
$$
 O(U_{\rm mass}^{1/4}J_{\rm row}^{3/2}+J_{\rm row}^2). \tag{B40}
$$
This is the estimate (27b) in the proof of Lemma A12, which is independent of the rank. Indeed the sign change for directions at angle $\vartheta$ restricts the Gaussian to wedges of probability $\vartheta/\pi$, independent of planar radius and orthogonal coordinates. The derivative of $\Phi$ therefore varies by $O(\sqrt{|z||h|}+|h|)$ over displacement $h$, using the size bound for $|h|\ge |z|/2$. Integrate and use Hölder's inequality, equally for integrals over labels.

For a fixed comparison residual with potential $\mathcal H$, the row field is the gradient of $-|z|^2\mathcal H(\widehat z)$. The Hessian of $|z|^2\mathcal H(\widehat z)$ in radial and tangent coordinates is
$$
 \begin{pmatrix}2\mathcal H&(\nabla_s\mathcal H)^T\\
 \nabla_s\mathcal H&2\mathcal H I+\nabla_s^2\mathcal H\end{pmatrix} . \tag{B41}
$$
This follows by differentiating $|z|(2\mathcal H u+\nabla_s\mathcal H)$. On relative segments of size $d^{-10}$ about start tests the absolute potential and the upper curvature of the negative expression are bounded by $G_b$ equal to a constant times the integrand of (B38). Indeed the quadratic is exact, higher teacher terms have $J_4''(v)=O(v^2)$ at small coordinates and the projected ambient Hessian of $-V$ is nonpositive. Bound the other terms by (F9) including the projection correction. Thus segment integration bounds the contribution of the fixed field to the derivative of half the squared distance by $G_b J_{\rm row}^2$.

For a fixed deterministic restriction and time the sampled output is an average of independent Hilbert space variables bounded by $d^C$, zero on exclusions. Its expected norm error is at most $d^C/\sqrt m$ by variance. Changing one label costs $2d^C/m$, so bounded differences at tolerance $e^{-D/4}/2$ gives failure at most $\exp(-c e^{D/2}/d^C)$ for large $P$. Speeds bounded by $d^C$ for both outputs, by (F4), $S\le Cd$ and the length comparison, and a mesh $e^{-D}$ give error $\le e^{-D/4}$ throughout.

Stop background Frobenius error $J_b$ and individual errors relative to test lengths, including omitted tests, at $d^{-10}$. Total sample mass is $O(U_{\rm mass})$ with $U_{\rm mass}=S_0+k$ by the ratio and norm tests and mass bounds. Omitted actual mass is at most $d^C e^{-.7\eta_o D}$. Put $\varepsilon_b=d^C e^{-.7\eta_o D}+e^{-D/4}$. Let $Y_{\rm res}$ be the actual output minus the reference output and $T_b$ the output differential at the actual background rows applied to the actual minus comparison row vector. The contribution from changing fields in the half derivative of $J_b^2$ is $-\langle Y_{\rm res},T_b\rangle$ by the gradient equation. By (B40) this contributes at most $-N_b^2+CN_b(U_{\rm mass}^{1/4}J_b^{3/2}+J_b^2+\varepsilon_b)$, where $N_b=\|T_b\|_2$ since $Y_{\rm res}-T_b$ consists of the remainder, omission and sampling errors. Completing the square gives
$$
 (J_b^2)'\le C(G_b+\sqrt U_{\rm mass} J_b+J_b^2)J_b^2+C\varepsilon_b^2 . \tag{B42}
$$
For each relative distance $h$ the fixed field bound and the log speed of the comparison length give
$h'\le C G_b h+C(1+h)(\sqrt U_{\rm mass} J_b+\varepsilon_b)$
by the derivative size bound, including on omitted tests. The nonlinear coefficient in (B42) integrates to $o(1)$. Integrating first the square and then the individual bounds gives $d^C\varepsilon_b$ by (B38). All powers of $d$ here are independent of large $P$, so both stops improve and the asserted precision follows. $\square$

## 12. Comparison during learning

Reset time to zero at $t_b$. Write $\mathcal U(t)=\{i:\sigma_i>t\}$ for the waiting lines and $\mathcal H_{\rm act}$ for the actual potential. The comparison potential $\mathcal H$ uses the restricted continuum and exact poles. Before the last hit the reference pole masses are the actual masses assigned to the respective axes. The reference background follows (F4) in its own comparison field. For positive constants $c_0,\eta,\alpha$ put
$$
 S_1=\lfloor H^{3/2}\rfloor,\quad s_c=\eta S_1,\quad A_c=\alpha s_c,\quad H_*=c_0 S_1 H^2 . \tag{B43}
$$
Restrict the deterministic background and its sampled part further to scores $<s_c$ on teachers. Make grid cuts from zero at spacing $k^{-6}$ with $\widetilde b_i=k^{-6}\lfloor k^6 b_i\rfloor$ computed before each cut, retaining $\sum \widetilde b_i q_i^2\ge .8\sum\widetilde b_i$. All discarded samples, including the initial exclusions, are called tail rows. The actual rows always follow the unmodified flow. Assign a tail row once at first chord distance $\le e^{-A_c}$ from a signed teacher, adding its actual squared radius on that line to the reference and continuing to use its actual radius. The learning interval ends at the last hit. At simultaneous events take all assignments before the cut and omit the cut if learning ends. Write $U_j=u_j^2$ on any unit test. A cap on $i$ means $U_i=u_i^2\ge1-\gamma$, with fixed $\gamma>0$ sufficiently small below. Use first entries while waiting.

Write $n(t)=\inf_{[0,t]}B$. Let $M_u$ be unassigned tail mass. At each assignment count the incoming mass once towards cumulative assignment mass. For a nonempty pole $f_i^p$ is the mass-weighted correction to the half log squared-radius rate in (F8), determined by the actual flow. For an empty pole use $-2V(e_i)$.

Until the last hit test
$$
 t\le k^2,\qquad \lambda\le L_0/S_1,\qquad B\ge H_*,\qquad
 \mathcal F=K s_c/n(t),\qquad \int \mathcal F\le1/2 .                     \tag{B44}
$$
Here $L_0$ is sufficiently large depending on (B10), (B25). Bound by $\mathcal F$ the individual background $R_i$ of (F7) and all the errors in (F8). Both $M_u$ and cumulative assignment mass must be $\le e^{-10A_c}$. Test the joint Frobenius error $J_0$ of sampled background and assigned rows at $e^{-3A_c}$, individual background errors relative to comparison radii at $e^{-A_c}$, assigned chords at $e^{-A_c/2}$ and field discrepancy $\mathcal E$ in supremum norm of the differences of actual and reference potentials and their spherical gradients at $e^{-2A_c}$. Assigned comparison rows are the signed axes with actual radii. Allow grid deletion losses in mass and cumulative absolute log per coordinate up to $k^{-1000}e^{-20A_c}$. Apply the initial score restriction before initializing (F8) at reset. Start the grid loss counters with the first grid cut at time zero.

**Lemma B7 (background and distances).** On every prefix satisfying these tests, the lower bound on $B$, the error envelope and its integral, deletion bounds, distance bounds and field bound improve strictly, with probability $1-o(1)$ simultaneously. On retained labels and for the indicated field quantities one has
$$
 \begin{gathered}
 z_i^2\asymp b_i q_i^2,\quad r\gtrsim B,\quad r\lesssim k,\quad
 L_q:=\sum b_i q_i^2\ge .79 B \quad\text{on retained labels},\\
 |V_i/u_i|+|V|+|u\cdot\nabla V|+|f_i|+|f_o|+|f_i^p|\lesssim1/B,
 \end{gathered} \tag{B45}
$$
Here $z$ is unscaled, $r=|z|^2$, $b_j=c_o$ off span in coordinate estimates and the field estimates hold for arbitrary unit tests. Define $L_q$ by the same teacher sum on all samples.

**Proof.** The reset score restriction costs $O(k e^{-.8s_c})$ in mass, $O(e^{-.8s_c})$ in relative moments by Gaussian integration and the coarse bounds in (B33). Thus Lemma B3 starts with its required small errors. Under (B44), $\sup \mathcal F=O(K\eta/H^2)$ for fixed $c_0$. Lemmas B3 to B5 give $B\ge4H_*$ by (B29) for sufficiently small $c_0$ given $L_0$, automatically for $B>k^{1/4}$. Since $B\lesssim n$, $\int \mathcal F\le CK\eta L_0$.

Subtracting half the moment log equations from (F7) gives the coordinate comparison in (B45) by (B33) and the integral and log jump bounds.

At each grid time the probability under the unrestricted Gaussian of failing the cut for any fixed realized weights is bounded, for small fixed $a>0$, by
$$
 \exp(.8a\textstyle\sum\widetilde b_i)\prod(1+2a\widetilde b_i)^{-1/2}
 \le e^{-cH_*} \tag{B46}
$$
since $b_i\le C$ and $\sum\widetilde b_i\ge H_*/2$. This bounds the deletion integral over the original labels for every vector of weights. The incoming coordinate comparison and Cauchy-Schwarz bound each relative loss by $Ce^{-cH_*/2}$. Even multiplied by $Ck(1+k^8)$ this is $o(k^{-1000}e^{-20A_c})$. This argument applies first at zero directly with (B33). Between cuts the bounded moment speeds, rounding, teacher square sum $\le2k$ and negligible jumps change the lower test by $O(k^{-5})$. Hence $L_q\ge .79B$. The norm cuts give $cB\le r\le Ck$ and $Q_b\le C s_c/B$ since $Dc_o=o(1)$.

In (F9) the tail is $Ck e^{-cH^2}$ and mixed moments are $O(b_i b_j/B)$ by integrating $z_i^2 z_j^2/r$. In squared coordinate averages the teacher fourth sum costs $C\sum b_i^2/B^2\le C/B$ by sixth moments, and the own $G$ term costs $C b_i/B$. The pole correction is $-2V(e_i)+O(k^C e^{-A_c/2})$ by the chord and field bounds. These prove (B45) and the individual $Cs_c/B$ bound in (F7). Take $K$ large and then $\eta$ small.

**Curvature.** On relative segments of size $k^{-10}$ about diffuse comparisons the upper row curvature is bounded by
$$
 G_0=C(|l|+\max(d_i)_-+\max(Z_i)_++\mathcal F),\qquad \int G_0\lesssim1+H. \tag{B47}
$$
Indeed the quadratic costs only $C(|l|+\max(d_i)_-)$ in an upper bound. In (B41) the higher teacher terms cost $C Q_b$ and the remaining terms from $-V$ cost $C/B$ after dropping its nonpositive projected Hessian, as at the start. Integrability follows from (B23), (B44).

For assigned rows write $e$ for the signed axis. In the half derivative of $r|u-e|^2$ up to errors of $O(\mathcal F+k e^{-A_c/2})$, the radial and angular contributions per squared distance in the reference field are bounded above respectively by
$$
 l-Z_i,\qquad d_i+\max_j(d_j)_--b_0(a_i-p_i). \tag{B48}
$$
The first is $-2\mathcal H(e)$ up to these errors. For the second, the angular equation multiplies each coordinate by
$$
 B_j^{\rm ang}-\sum_{\rm all} U_h B_h^{\rm ang},\qquad
 B_j^{\rm ang}=-d_j+(a_j-p_j)G(u_j)-V_j/u_j, \tag{B49}
$$
where $d_j=c_o$ and the teacher term is absent off span. Differentiating $1-u\cdot e$ gives the transverse weighted advantage over the axis times $(u\cdot e)(1+u\cdot e)/2$ per squared chord. Use $G(u_i)=b_0+O(|u-e|)$ and (B45). The angular coefficient and the sum of both coefficients are bounded above by (B47) with the small chord error since
$d_i-b_0(a_i-p_i)=Z_i+(\delta-b_0)(a_i-p_i)$,
$\delta<b_0$ and $g(p_i-a_i)_+\le (Z_i)_+$.

**Uniform sampling.** Consider deterministic histories with the fixed start, a given list of rounded cuts and prescribed nonnegative pole paths. Use common deterministic bounds on the prefix for all such histories, including polynomial upper and lower lengths on every surviving label, polynomial pole variation and integrated upper curvature $O(1+H)$ on the indicated relative segments. Allow a final interval without cuts having the same bounds and global upper curvature of the same integral order. Fix common bounds large enough for Section 17 below, which establishes them for the autonomous reference independently of sampling. The variation during learning is polynomial since $|p_i'|\lesssim p_i$ and injections have bounded sum.

On the same list the distance $J_F$ in label $L^2$ between two backgrounds satisfies
$$
 (J_F^2)'/2\le G_0 J_F^2+C(\sqrt k J_F^3+J_F^4)
                 +C\sqrt k J_F\sum|\Delta p_i| . \tag{B50}
$$
Use the curvature of the first history, with its global bound on the final interval. Indeed the background difference gives the same negative square as in the derivation of (B42) from (B40), and the pole difference contributes the last term by the derivative bound. Common cuts decrease the square. Up to $k^{-110}$ aggregate and individual relative stops, $k^{100}(\sqrt k k^{-110}+k^{-220})=o(1)$. Divide by the norm, regularizing it by $\sqrt{J_F^2+\epsilon^2}$ and taking $\epsilon\downarrow0$. Integration bounds $J_F$ by $k^C\int\sum|\Delta p_i|$. Each absolute row distance satisfies the individual inequality with curvature coefficient and forcing $k^C(J_F+\sum|\Delta p_i|)$ by the derivative bound. Integrate and use polynomial lower lengths to get the same polynomial estimate for relative distances. Thus for exponentially close forcings in integrated norm the stops improve, and both continuum and individual outputs differ by at most a polynomial times that norm.

There are at most $1+k^8$ rounded vectors, each with log count $O(k\log k)$. Include the last cut index and endpoint side so that no unmatched deletion is crossed. Record pole values on time cells of length $h_F=e^{-.3D}$, rounding values and endpoints at this precision. On full cells total variation times spacing plus $O(kt h_F)$ bounds the integrated path difference for matching records. Partial cells and unmatched time at the endpoint cost $k^C h_F$ by bounded forces and polynomial speeds. Thus a deterministic representative from each occupied class suffices with interpolation error $k^C h_F$. The log count is at most $O(k^9\log k)+k^C e^{.3D}$. For a fixed representative the sampled background output, zero on exclusions, has expected norm error at most $k^C/\sqrt m$ and changing one label costs $k^C/m$. Bounded differences at $e^{-D/5}/4$ gives negative log failure at least $e^{.6D}/k^C$. This beats the log count and $k^C h_F=o(e^{-D/5})$. Hence the sampled background output differs from its integral by at most $e^{-D/5}$ also on paths selected by the sample.

**Actual distance.** The mean of the sampled output bounds sampled mass, giving total compared mass $O(k)$ and
$\mathcal E\lesssim\sqrt{k}J_0+M_u+e^{-D/5}$
by the derivative bound and bounded feature value and spherical derivative in $L^2$. Add to the diffuse output differential the assigned terms $rD\psi_u[(I-uu^T)(u-e)]$. These pair with minus the output discrepancy in the half derivative of the angular distance square. By (B40) the total remainder is $C(k^{1/4}J_0^{3/2}+J_0^2)$ since removing the radial part costs $O(r|u-e|^2)$ per assigned row. Complete the negative square as in the derivation of (B42), adding $C\mathcal E J_0^2$ for the radial discrepancy. Thus
$$
 (J_0^2)'\le C(G_0+k e^{-A_c/2})J_0^2+
 C(e^{-2D/5}+M_u^2+\sqrt k J_0^3+J_0^4). \tag{B51}
$$
Assignments add at most $e^{-2A_c}$ times injected mass to the square, at most $e^{-12A_c}$ in total, and cuts decrease it. Integration from Lemma B6 gives $J_0\le k^C e^{-6A_c}$ and $\mathcal E\le e^{-5A_c}$. For individual background rows integrate the absolute distance inequality in unscaled coordinates with forcing $k^C\mathcal E$ and use polynomial lower lengths. For assigned chords integrate the angular bound alone from $e^{-A_c}$ with forcing $C\mathcal E$. All distance tests improve since $A_c/H\to\infty$. $\square$

## 13. Directions and deadlines

All results through Section 16 concern prefixes with the comparison tests in force. We take the actual directions and masses on every sample, including retained and assigned rows.

**Lemma B8 (persistence in a cap).** For fixed sufficiently small $\gamma>0$, entry into the cap $U_i\ge1-\gamma$ on a waiting line implies assignment within $C(1+A_c)$ unless hit or truncation intervenes. From first entry to any waiting endpoint the log mass gain is $4\beta a_i$ times duration up to $O(1+H)$.

**Proof.** By (B49), while $U_i\ge1-\gamma_0$ and $i$ waits, the advantage over every transverse direction is at least
$$
 .9(1-\gamma_0)/6-R b_0\gamma_0-(d_i)_+-\max_j(d_j)_--C/B . \tag{B52}
$$
Take $\gamma_0$ so the first two terms give $>.12$. On any waiting interval of length $a$ the integral of the negative costs is $\le .04a+C$. This follows from (B19) with a sufficiently small fixed level, $\int_{\rm waiting}(d_i)_+\le C$ and (B45). For the transverse norm divided by axial modulus the common projection cancels. Its upper derivative is at most minus the advantage times the ratio plus $C\mathcal E$ inside the larger cap. Hence the ratio, starting at time $v$, is bounded up to exit by
$$
 C e^{-.08(t-v)}\sqrt{(1-U_i(v))/U_i(v)}+C e^{-2A_c}, \tag{B53}
$$
using variation of constants with angular forcing $O(\mathcal E)$. Choose $\gamma$ so entry to $1-\gamma$ keeps the row in $1-\gamma_0$ until hit. Its angular distance has bounded integral there and assignment occurs within $C(A_c+1)$ unless hit intervenes. Indeed a retained sampled row is diffuse by (B45) and the distance bound, and a row assigned elsewhere cannot enter by the chord bound. By (F7), (B10), (B24), (B45) the log mass gain from cap to any waiting endpoint or hit is $4\beta a_i$ times duration up to $O(1+H)$, including time after assignment. Indeed on the axis the rate is $2(l-d_i+\delta(a_i-p_i)-2V(e_i))$, and the change off axis is bounded by $C(1-U_i)+C/B+O(\mathcal E)$. The integrated error is bounded as asserted by (B10), (B23), (B24), (B44) and the ratio estimate. $\square$

**Lemma B9 (lifting the directions).** Write $Z(0)=|z^*|$, $\lambda_i=b_i$ on teachers and $\lambda_j=n_o(t)/n_o(0)$ on the complementary block. Define
$$
 Z'/Z=l+\sum_{\rm all} U_j B_j^{\rm ang},\qquad
 y_j=Z u_j/\sqrt{\lambda_j},\qquad Z^2=\sum_{\rm all}\lambda_j y_j^2 , \tag{B54}
$$
keeping $Z$ continuous at jumps. Let $Z_o^2$ be the complementary contribution and $Z_{-i}^2=Z^2-b_i y_i^2$ for a teacher. Up to the first $|y|\ge k^{L_{\rm cut}}$, for a sufficiently large fixed exponent, we have
$$
 y_i'=[(a_i-p_i)G(u_i)-V_i/u_i-f_i]y_i+\zeta_i,\qquad |\zeta|\le k^C\mathcal E|y|,       \tag{B55}
$$
with no teacher term and $f_o$ off span. Moreover
$$
 |y_i|\ge c|q_i|-e^{-A_c}\quad(i\le k),\qquad
 Z^2\gtrsim L_q,\qquad Z_o^2\le Ckn_o+e^{-A_c}=o(B). \tag{B56}
$$
After cutoff every teacher with $|y_i|\le k^{21}$ at cutoff has $U_i\le k^{-20}$ thereafter, and the same holds for the whole complementary block with its norm.

**Proof.** Substitution of (B49) cancels the projected mean. The tangent discrepancy is multiplied by $Z/\sqrt{\lambda_j}$, giving (B55) since the factors $\lambda_j$ and inverses cost powers of $k$ by (B23). At cuts multiply each $y_j$ by the square root of the incoming to outgoing moment ratio. The total log cost is negligible. By Lemma B6 the initial teacher moduli equal $|q_i|(1+O(\varepsilon_s))$ up to exponentially small additive error, and the initial complementary norm squared is $O(kn_o(0))$. By (B45) and the bound on $(p_i-a_i)_+$, the diagonal rates are bounded below by $-C(1/B+\max_i(Z_i)_+)$, of bounded integral, and above on the complement by $C/B$. Before cutoff the forcing is at most $k^{C+L_{\rm cut}}\mathcal E$. Integrating the modulus inequalities gives (B56), using the teacher norm cut and polynomial lower moments to absorb the additive errors in the sum.

After cutoff divide by $|y|$. For $h=|y_i|/|y|$ or the analogous block ratio, the corresponding direction square is $\le k^{C_1}h^2$, with $C_1$ independent of $L_{\rm cut}$. The normalized equation subtracts the mean diagonal rate and the normalized radial forcing. Thus
$$
 h'\le C(1/B+\max_i(Z_i)_+)h+k^{C_2}h^3+k^{C_2}\mathcal E \tag{B57}
$$
in upper derivative, with negligible cumulative multiplicative jumps. Take $L_{\rm cut}$ so large that $k^{C_2+2}(k^{21-L_{\rm cut}}+e^{-A_c})^2=o(1)$ and $k^{C_1}(k^{21-L_{\rm cut}}+e^{-A_c})^2=o(k^{-20})$. Testing at a large constant times $k^{21-L_{\rm cut}}+e^{-A_c}$ and integrating proves the assertion. This applies also at a jump across cutoff.

Here are more precise consequences before cutoff. On a teacher excursion $|y_i|\le2|q_i|$ apply (B55) from reset or the last equality. The negative teacher term integrates to at most $C\sup_{s\le t}q_i^2/L_q(s)$ by (B56) and $\int\max(p_i-a_i)_+\lesssim1$. Thus the relative lower loss against $|q_i|$ is at most the initial relative loss plus $C(\lambda+\sup_{s\le t}q_i^2/L_q(s))$, allowing a further absolute error $e^{-A_c}$. For an upper bound put $h=|y_i|+e^{-A_c}$. Then
$h'\le (C/B+k^{-110})h+Ch^3/L_q$.
After removal of the linear factor and log jumps integrate the inverse square. The resulting lower bound for $h(t)^{-2}$ is $e^{-O(\lambda)-o(k^{-100})}(h(0)^{-2}-C\int_0^t ds/L_q(s))$. This gives $|y_i|\le C(|q_i|+e^{-.9A_c})$ if $s_i\int dt/L_q$ is sufficiently small, and upper growth of order $\lambda+s_i\int dt/L_q$ relative to the initial modulus, with the same additive allowance. Indeed $L_q\ge k^{-C}$, so terms from the additive allowance are negligible to any fixed polynomial order. A transverse raw sum with polynomial lower bound can replace $L_q$ in these arguments.

For teacher moduli bounded below by a fixed positive constant, (B55) gives before cutoff
$$
 (3/y_i^2)'=-\alpha_i(6G(u_i)/U_i)/Z^2+O(1/B)(3/y_i^2)+O(k^{-100}),\quad
 (\log|y_i|)'\ge .9 U_i/6-C/B-O(k^{-100})\quad\text{while waiting}. \tag{B58}
$$
For the actual mass $r$, subtract the log derivative of $Z$ from $-2\mathcal H(u)$ to obtain
$$
 (\log(\sqrt r/Z))'=\mathcal C(u)+O(\mathcal E),\qquad
 |\mathcal C(u)|\lesssim\sum_{i\le k} U_i^2+1/B. \tag{B59}
$$
By dropping favourable terms in $-4\mathcal H$ and integrating $2l_++2\max(d_i)_-$ and the discrepancy, the log gain on any interval, also after cutoff, is at most
$$
 C(1+H)+4\int\sum_i(a_i-p_i)_+J_4(u_i).                              \tag{B60}
$$

$\square$

Fix small positive $\delta_0,\delta_1,\varepsilon$ with $\delta_1<.1$, $\varepsilon<.05$, and large $R_{\rm test}$. Write $\mathcal J_q=\{i:s_i\ge s_c\}$, $N_q=\sum_{\mathcal J_q}\lfloor s_i\rfloor$. A row is bad at integer level $\lceil s_c/2\rceil\le v\le\lfloor D/5\rfloor$ if $|L_q/B-1|>\varepsilon$ somewhere with $B\ge R_{\rm test}v$. Call rows bad at the highest level exceptional. For other tail rows put
$$
 w=\max(\lceil s_c/2\rceil,N_q,1+\text{largest bad level}), \tag{B61}
$$
using zero for a missing level. These rows are regular while $B\ge R_{\rm test}w$. Include among tail rows for counting purposes those failing a proposed cut at the incoming vector.

**Lemma B10 (counts).** With probability $1-o(1)$ simultaneously on all such prefixes, the scores indexed by $\mathcal J_q$ on each sample sum to at most $(1+\delta_0)D$. There are at most $k^{20}$ exceptional rows and at most $m e^{-(1-2\delta_0)w}$ nonexceptional tail rows of level $w$. For every teacher column $i$ and integer $s_c\le j\le(1-\delta_1)D$ at least $m\exp(-j-O(H))$ samples have $s_i\in[j,j+1]$, all other scores $\le10H$ and $|\sum_{h\ne i}b_h q_h^2-B|\le\varepsilon B$ throughout.

**Proof.** The score density is $e^{-s}/\sqrt{\pi s}$. For any small fixed $\delta_*>0$,
$\mathbb E e^{(1-\delta_*/3)N_q}\le(1+C_{\delta_*}e^{-\delta_*s_c/3})^k\le2$.
Markov's inequality and summation over integer $v\ge\lceil s_c/2\rceil$ bound counts with $N_q\ge v$ by $m e^{-(1-\delta_*)v}$ with high probability. Use $\delta_*$ sufficiently small compared with $\delta_0$ and restore at most $N_q/(s_c-1)$ floors to get the score sum bound.

Mesh weights in $[0,C]^k$ at spacing $k^{-6}$. For any vector of sum $\ge R_{\rm test}v/2$ the half-tolerance failure probability is $\le2e^{-c_\varepsilon R_{\rm test}v/2}$ by the weighted square exponential moment. With $j'=\lceil m e^{-6v}\rceil+k^3$ the binomial upper bound $(em\,{\rm Prob}({\rm fail})/j')^{j'}$ beats the $O(k\log k)$ log mesh count and level union for large $R_{\rm test}$. Now use a time mesh of spacing $k^{-6}$ on any path. Rounding and interpolation errors are negligible by bounded speeds, negligible jumps and $\sum q_i^2\le2k$ on teachers. Hence at most $C(1+k^8)j'$ rows are bad at level $v$. At $\lfloor D/5\rfloor$ this is below $k^{20}$. For $w$ up to this level use the estimate at $w-1$ and the score count, absorbing polynomial factors since $w\gg H$ and $w\le D/5$. Above it only the score count is needed. The artificial floor adds no uncontrolled rows. Every sampled initial exclusion has a large score on the norm event, and a deletion without one fails the rounded test at $B\ge H_*$, implying badness even at $\lceil s_c\rceil$. In particular every score on a nonexceptional tail row is at most $w+1$.

For each column and bin the candidate mean before the weighted test is $\gtrsim m e^{-j}/\sqrt D$ by independence and the transverse score cut. Binomial lower tails give this order simultaneously. For a fixed mesh vector of sum $\ge H_*/2$, omitting the designated coordinate changes the mean by $O(1)$. Joint probability of bin membership and transverse failure at half tolerance is $\lesssim e^{-j-cH_*}$. Use $\lceil m e^{-j-c'H_*}\rceil+k^3$ with $0<c'<c$ in the same binomial upper bound and mesh union. Even after the time mesh this is negligible relative to the candidate mean since $H_*\gg H$ and $D-j\ge\delta_1D$. $\square$

Write $\widehat{\mathcal T}_i(t)=\int_0^t\alpha_i\,d\lambda$, $x=D^2\lambda$ and fix small $\epsilon_1>0$. Choose a small fixed square $\rho_1>0$ and $\varepsilon,\varepsilon_s$ sufficiently small in terms of $\epsilon_1$.

**Lemma B11 (deadlines).** For any bin in Lemma B10 and a line waiting through $t\ge v$,
$$
 \widehat{\mathcal T}_i(v)>(1+\epsilon_1)3/(2j)\quad\Longrightarrow\quad
 4\beta a_i(t-v)\le j+C_R(H+1/\rho_1+A_c+1),                        \tag{B62}
$$

**Proof.** On the preceding bin rows the transverse contribution to $Z^2$ is within any prescribed small fraction of $B$ by Lemma B9 with the transverse raw sum alone, taking $\varepsilon,\varepsilon_s$ small and using $H\lambda=o(1)$ and $H/H_*=o(1)$. The initial direction square is $O(D/k)=o(1)$. Up to $U_i=\rho_1$, $Z^2\le Z_{-i}^2/(1-\rho_1)$, so (B33), (B58) and $6G/U_i\ge1$ force that square by $v$ for small $\rho_1$. Indeed the initial reciprocal is at most $(1+O(\varepsilon_s))3/(2j)$ up to negligible error, while the decrement with the linear integrating factor removed is at least $(1-O(\rho_1+\varepsilon+\varepsilon_s)-o(1))\widehat{\mathcal T}_i(v)$ since $\lambda=o(1)$.

Write $B_{\rm entry}$ for $B$ at the crossing. There $y_i^2=\rho_1 Z^2/b_i\gtrsim\rho_1 B_{\rm entry}$ by (B10) and the transverse bound. Before cap $Z^2\le Z_{-i}^2/\gamma\lesssim B_{\rm entry}$ by forward comparison. The remaining inverse square is $O(1/(\rho_1 B_{\rm entry}))$ and its leading decrement rate is $\gtrsim 1/B_{\rm entry}$, so (B25), (B58) force cap in $O_R(1/\rho_1)$ time. No cutoff or transverse assignment can intervene since before cap the transverse teacher squares are $O(H/B)$, the block is small, and the waiting floor bounds $y_i^2\le C Z^2$, excluding cutoff.

Up to cap $\int U_i\lesssim1+H$ by (B58) and the polynomial endpoint modulus, and the transverse fourth sum integrates to $O(H\lambda)$ by its maximum square. Equation (B59) gives cap mass $\ge k^{-C}/m$ since $r(0)/Z(0)^2\asymp1/m$ and $Z^2\gtrsim B$ at cap. If assignment time is available for all these rows, Lemma B8 gives $C\ge p_i(t)\ge\exp(-j+4\beta a_i(t-v)-O_R(H+1/\rho_1+1))$ by summing their masses. Otherwise charge travel and assignment time directly. This proves (B62).

On a line waiting at the tested endpoint or just incoming there, $\widehat{\mathcal T}_i\ge c\lambda$ by (B25). Thus use $j=S_1$ at $\lambda=L_0/(2S_1)$ for large $L_0$. This leaves $O(S_1)$ time at cost $O(S_1/H_*)=o(1/S_1)$, excluding both time limits in (B44) since $B\le Ck$ gives $\lambda(k^2)\gtrsim k$ if that time is reached.

From the first time $B\le R_{\rm test}w$ the remaining duration is $O_{R,R_{\rm test}}(\sqrt w)$ by taking $j=\lceil\sqrt w\rceil$, since then $w\gtrsim H_*\gg S_1^2$ and $B\lesssim R_{\rm test}w$ forward. Thus the required clock increment costs $O_{R,R_{\rm test}}(w/\sqrt w)$ time and (B62) bounds the rest.

Choose a small $\upsilon>0$ with $\upsilon<c\eta_{\rm low}$, where $B(0)\ge 2ck$ by (B33) and the score restriction. Thus the initial teacher mass exceeds $\upsilon D^2$. Truncate the tested history at the first time $B\le \upsilon D^2$ or its endpoint, whichever is earlier, calling this time $T_{\rm cr}$. Then
$$
 B\gtrsim \upsilon D^2,\qquad x\le C_{\upsilon}' D\quad\text{through }T_{\rm cr} .                \tag{B63}
$$
Indeed at $\lambda=C/D$ take $j=\lfloor .8D\rfloor$ in (B62) for sufficiently large $C$ to leave $O(D)$ time, at clock cost $O_{\upsilon}(1/D)$ before the small crossing. The crossing jump is negligible. At an actual small crossing use $j=\lceil\sqrt \upsilon D\rceil$ and forward comparison to leave at most $C_R\sqrt \upsilon D+O_R(H+1/\rho_1+A_c+1)$ time, with leading constant independent of $\upsilon$. Indeed the increment needed in $\widehat{\mathcal T}_i$ is $O(1/(\sqrt \upsilon D))$ at rate at least $c/(\upsilon D^2)$, followed by (B62). $\square$

## 14. Projections and passages

Set $\Delta_{\rm tr}=D^{.999}$ and $T_{\rm cr}'=\max(0,T_{\rm cr}-10\Delta_{\rm tr})$. The estimate needed on every sample is
$$
 L_q\gtrsim_{\upsilon} D^2,\qquad
 \int_0^v dt/L_q\le\lambda(v)+o_{\upsilon}(1/D)\qquad (v\le T_{\rm cr}').              \tag{B64}
$$
We first prove passage estimates on a large subset of samples, then use a translated waiting set to prove (B64). In Sections 14 and 15 constants in vanishing errors may depend on fixed $P$.

**Lemma B12 (Gaussian projections).** Let $a=\lceil D^{1.99}\rceil$. With probability $1-o(1)$, for any $a$ selected rows and any common nonnegative coefficients $b_i\le C$ of sum $B>0$,
$$
 \frac1a\sum_{\rm selected}|L_q/B-1|
 \lesssim \sqrt{D/B}+D/B+\sqrt{\log D/a}+\log D/a+D^{-28}.        \tag{B65}
$$
On each history through $T_{\rm cr}$, outside $O(a\log D)$ rows,
$$
 L_q\asymp B,\qquad
 \int_0^{x(t)} |L_q/B-1|\,dx
 \lesssim_{\upsilon} D\sqrt{D/n(t)}+D^{.006}\quad(0\le t\le T_{\rm cr}).             \tag{B66}
$$

**Proof.** Write $M_i=\max_{\rm rows}s_i$ and call the maximizing row the winner of column $i$. The score density and row independence give $M_i=D+O(\log D)$ simultaneously. Indeed the upper tail costs $O(km e^{-D-C\log D})$, and the lower failure per column is at most $\exp(-cD^{C-1/2})$ by using one bin. A winner index depends only on its column, so all winners have transverse scores $O(\log D)$ by a union over $k(k-1)$ tests. For any fixed $c>0$ used below, specify all scores $\ge cD$ by location and integer bin. On the score sum event there are $O_c(1)$ such scores per row, hence polynomially many specifications. For each possible pattern of that bounded size with bin indices at most $2D$, let $I_c$ be its set of specified columns. The unconditional mean count is $\le\exp(D-\sum_{i\in I_c}\lfloor s_i\rfloor+O_c(1))$. Markov's inequality and a union give counts at most
$$
 \exp(D-\textstyle\sum_{i\in I_c}\lfloor s_i\rfloor+O_c(D^{.1})). \tag{B67}
$$

Reveal only the locations and values of scores above $.95D$ and absence elsewhere, calling the revealed entries marks. All maxima are then known on the stated event, and the probability of two marks in one row is at most $Cmk^2e^{-1.9D}$ over the whole array. Conditional on the revelation alone, unmarked squares are independent truncated normal squares. Their means differ from one by an exponentially small amount and their centred log moments are at most $C\tau^2$ for $|\tau|\le c'$ by the bounded exponential second moment near zero. We impose the other events by intersection afterwards.

For a rectangle of $a$ rows and $z$ columns with arbitrary row signs the signed centred sum omitting marks is bounded simultaneously by
$$
 C(\sqrt{azT_0}+T_0),\qquad T_0=C'(aD+z\log D). \tag{B68}
$$
Indeed exponential Markov with parameter a small constant times $\min(1,\sqrt{T_0/(az)})$ pays for row choices and signs of log count $\le a(D+\log 2)$, column choices of log count $\le z\log(ek)$ and the sizes. Choose the signs of the weighted row errors and integrate the rectangle bounds over layers $\{i:b_i\ge u\}$, $0\le u\le C$. The integrals of their sizes and square roots are $B$ and at most $\sqrt{CB}$. Divide by $aB$ and restore at most one mark costing $O(D/B)$ per row. This gives (B65) with the mean shift absorbed by $D^{-28}$.

Since $B(t)\asymp n(t)$, split at successive halvings of $n$ through $T_{\rm cr}$, including the endpoint. There are $O(\log D)$ blocks by (B63). At both ends of each block discard the worst $a$ rows in (B65), whose average error tends to zero. On all remaining rows use forward comparison of each moment from the earlier end for an upper bound and towards the later end for a lower bound. At each block end also discard the worst $a$ prefix integrals in (B66). Apply (B65) to that same selection at every earlier time and integrate over $x\le C_{\upsilon}'D$. The column cost contributes $O_{\upsilon}(D^{.005}\sqrt{\log D})=O_{\upsilon}(D^{.006})$. The other terms fit $O_{\upsilon}(D\sqrt{D/n})$. Nonnegativity extends the bound to interior times since $n$ stays within a constant factor on each block. Include both sides at jumps. $\square$

Call the remaining rows good. Exclude from the waiting set comparison the winner columns of discarded rows and the actual assignment destinations of discarded rows on the prefix. This costs $O(a\log D)$ columns since a row can win at most one column and be assigned once. The exclusions may depend on the full sample.

Define
$$
 Q_i(x)=a_i^2 x+\Lambda_i,\qquad \xi_i=3D^2/(2M_i),\qquad
 E(n)=D\sqrt{D/n}+D^{.006}+D^2(1+H)/n . \tag{B69}
$$
Through $T_{\rm cr}$, for a good row call the first pre-hit occurrence of $U_i\ge D^{-.1}$ or $|y_i|\ge k$ an entry, using the modulus before cutoff, testing both at jumps. A coordinate still waiting at cutoff that has reached neither threshold by then stays negligible by Lemma B9.

**Lemma B13 (passages).** Entry requires $s_i\ge cD$ for a sufficiently small fixed $c=c(\upsilon)>0$. At entry time $z$,
$$
 Q_i(x(z))\ge 3D^2/(2s_i)-O_{\upsilon}(E(n(z))+D^{2.1}/n(z)+D^2/k^2).                    \tag{B70}
$$
On good winners and good bin rows with designated score $s_i\ge cD$ and transverse scores $O(\log^2D)$, until cap or hit,
$$
 3D^2/y_i^2=3D^2/(2s_i)-Q_i(x)+O_{\upsilon}(E(n)).                         \tag{B71}
$$

**Proof.** By (B63), (B66), $\int dt/L_q=O_{\upsilon}(1/D)$ on good rows. For $s_i<cD$ take $c$ small in the cubic bound of Lemma B9. Then $|y_i|\le C(|q_i|+e^{-.9A_c})$ and $U_i=O_{\upsilon}(1/D)$ before cutoff, excluding entry. We can decrease $c$ further. For $s_i\ge cD$ the modulus is bounded below by $c'\sqrt D$ before cutoff by (B56).

Up to entry the leading decrement of $3D^2/y_i^2$ from (B58) is $\alpha_i(6G(u_i)/U_i)(B/Z^2)\,dx$. Its integral has magnitude at most
$$
 a_i^2 x+O_{\upsilon}(E(n)). \tag{B72}
$$
Indeed the lower excursions, using the refined starting bound $O_{\eta_{\rm low}}((1+q_i^2)D/k)$ from the proof of (B33), give
$$
 Z^2\ge L_q-C(\upsilon)\left[\frac Dk\sum b_j(q_j^2+q_j^4)
          +\lambda L_q+\frac{1}{n(t)}\sum b_j q_j^4\right]-k^{-100} \tag{B73}
$$
at time $t$ before cutoff. For each teacher coordinate integrate (B55) from reset or last equality with $2|q_j|$, using $L_q\gtrsim n(t)$ throughout the past, $G\le b_0 U_j$ and $\int\max(p_j-a_j)_+\lesssim1$. Negative lower bounds are harmless, and the negligible additive error follows by variation of constants on lower excursions (or the lower linear inequality there).

For the fourth sum a sharper weighted bound than the global one is useful. On every sample, for any bounded nonnegative weights of sum $B\gtrsim_{\upsilon} D^2$,
$$
 \sum b_j q_j^4\lesssim B(1+\log^2(e+Ck/B))+D^2 \tag{B74}
$$
by the ordered square estimate in Lemma B6. Fill the largest $\lceil B/C\rceil$ positions at the maximum allowed weight $C$, allowing one extra, and sum the squared order bounds from Lemma B6, using $\sum_{j\le h}\log^2(ek/j)\lesssim h(1+\log^2(ek/h))$ by integral comparison. Since $D/k\le1/(\eta_{\rm low}D)$, $D^2/B=O_{\upsilon}(1)$ and $1/n=O_{\upsilon}(D^{-2})$, the relative lower loss is $O_{\upsilon}((1+\log^2 D)/D)$, with the $\lambda$ term included. This costs $O_{\upsilon}(1+\log^2D)$ in $dx$, absorbed by $D^{.006}$. Replace $B/L_q$ by one using (B66) and comparability.

The series correction costs $O_{\upsilon}(D^2(1+H)/n)$ since (B58) gives $\int U_i\lesssim1+H$ up to entry on $s_i\ge cD$ (the modulus is bounded below by $c'\sqrt D$ and above by a power of $k$). Replacing $\alpha_i$ costs the same by (B25). The linear term costs $O_{\upsilon}(1)$ by (B63) and the modulus lower bound. For $n\lesssim k$ the error in (B33) fits $E(n)$ since
$$
 \frac{(D^3/k)\sqrt{D/k}}{D\sqrt{D/n}}=\frac{D^2}k\sqrt{n/k}\le C/\eta_{\rm low},\qquad 1\le D^{.006} . \tag{B74a}
$$
Finally the terminal reciprocal is $O_{\upsilon}(D^{2.1}/n+D^2/k^2)$ by (B63), (B66) and $Z^2\gtrsim L_q$ or the modulus stop. Rescalings cost less than any fixed inverse power by the deletion estimate. This proves (B70).

For (B71), (B55), (B63), (B66) give transverse teacher squares $y_j^2=q_j^2(1+O_{\upsilon}((1+\log^2D)/D))+O(k^{-100})$ by upper and lower integration, using the refined start. The complementary contribution divided by $B$ is $O_P(1/D)$ by (B56) and Lemma B6 since $n_o\lesssim n_o(0) B_g^{1/\nu}$ and $B_g\le B/k$, $B_g\ge k^{-C}$. Removing the designated summand costs $O_{\upsilon}(D/B)$ in relative terms. Hence $Z_{-i}^2/B=L_q/B+O_{\upsilon,P}((1+\log^2D)/D)$, bounded above and below by constants. No transverse cap or cutoff can intervene before the designated cap, since $Z^2\le Z_{-i}^2/\gamma$ and $b_i\ge c'$ while waiting. The difference between $B/Z^2$ and $B/Z_{-i}^2$ costs $O_{\upsilon}(D^2(1+H)/n)$ since the difference is $U_i B/Z_{-i}^2$ and $\int U_i\lesssim1+H$ from (B58), also through cap. The other errors are as in (B70), proving (B71). These rows have mass at cap $\ge k^{-C(\upsilon)}/m$ by (B59) as in the proof of (B62), since the transverse maximum square integrates to $O_{\upsilon}(\log^2 D/D)$.

The crucial time error is
$$
 \sup_{c_{\upsilon} D^2\le n\le Ck} \frac n{D^2} E(n)
 \lesssim_{\upsilon} D^{.995}+D^{.996}+1+H=o(\Delta_{\rm tr}).                       \tag{B75}
$$
Indeed the first two terms after multiplication are $\sqrt{n/D}$ and $nD^{-1.994}$, and $n\lesssim k<D^{2.99}$. The extra terminal cost in (B70) gives $O_{\upsilon}(D^{.1}+n/k^2)=o(\Delta_{\rm tr})$ in time. After any entry on a good row the continuous threshold $Q_i=\xi_i$ has already passed or must pass within this time error if available through $T_{\rm cr}$ by (B70), $s_i\le M_i$, monotonicity and $x'\gtrsim D^2/n(z)$ forward. Conversely, at the continuous passage a still waiting uncapped good winner has remaining reciprocal $O_{\upsilon}(E(n))$ by (B71). Until cap $Z^2\lesssim_{\upsilon} n$ using the scale at passage, so (B58), (B25) with integrating factor force cap within $O_{\upsilon}(n E(n)/D^2)$ unless hit or truncation intervenes. This argument uses only the history up to the test endpoint. $\square$

## 15. Short records and translation

Record $x$ rounded down at spacing $D^{-3}$ on a time grid from zero of step $D^{.998}$ through $T_{\rm cr}$, writing $x_w$ for a record. Freeze the record at $T_{\rm cr}$. Give each line the following proposed dates using available records only.

* The time of the first recorded $Q_i(x_w)\ge\xi_i$, plus $D/(4\beta a_i)$ in time.
* At any record $w$ with $r_i(w)=3D^2/(2Q_i(x_w))\le D-3D^{.96}$, the date $w+r_i(w)/(4\beta a_i)$, taking zero denominator as infinite.

Let $\mathcal P(t)$ consist of lines whose earliest date exceeds $t$, taking a missing date as infinity.

**Lemma B14 (prediction).** Off the common column exclusions,
$$
                   \mathcal P(t+\Delta_{\rm tr})\subset \mathcal U(t)\subset \mathcal P(t-\Delta_{\rm tr})
                   \qquad(0\le t\le T_{\rm cr}).                              \tag{B76}
$$

**Proof.** If the first type of date is already past by $\Delta_{\rm tr}$ at time $t\le T_{\rm cr}$, the unrounded passage occurred by its record. The good winner has capped by the record plus $o(\Delta_{\rm tr})$ if still waiting by Lemma B13. Its mass at cap is at least $k^{-C}/m$. The assignment delay $O(A_c+1)$ and Lemma B8 would give $p_i(t)\ge\exp(4\beta a_i(\Delta_{\rm tr}-o(\Delta_{\rm tr}))-O(1+H))$ under continued waiting, a contradiction.

For the other dates take the bin $j=\lceil r_i(w)+D^{.96}\rceil$. By (B63), (B33) the relevant $r_i(w)\gtrsim_{\upsilon} D$. Choose $c$ smaller than this lower coefficient. For every integer bin from $\lceil cD\rceil$ through $D-D^{.96}$ there are at least $m\exp(-j-O(\log D))$ good rows per column with all transverse scores $O(\log^2 D)$. Indeed before discards this follows by independence in a row, normal tails and a binomial lower tail with exponential mean, then subtract polynomially many discards. Increasing the score by $D^{.96}$ lowers the reciprocal threshold by at least a constant times $D^{.96}$ since these scores are $O(D)$. By (B71), since $E(n)=O_{\upsilon}(D^{.51})$, the bin rows have capped by $w$ if still waiting. Sum their cap gains using Lemma B8 and the good-row count just proved, as in the proof of (B62). This forces hit by the proposed date plus $O_{\upsilon}(D^{.96}+H+A_c+1)$. Both arguments apply if the deadline with slack is available.

For the other inclusion consider a hit at $t$ on a nonexcluded column $i$, and its assigned contributors including incoming ones. Each is good and has an entry on $i$ by assignment, since otherwise it could not reach assignment square. Every competing score is $\le(1-c/2)D$ by the large score sum with $\delta_0<c/4$.

For each competing entry while its own line $j$ waits, apply (B70) to the contributor and (B71) to good rows on that line with bin $\lceil s_j+5D^{.96}\rceil$. This bin lies below $D-D^{.96}$ for large $d$. Its good rows have capped by that entry, since increasing the score decreases the threshold by $\gtrsim D^{.96}$. Thus the charge at rate $4\beta a_j$ from entry through that line's hit or the contributor endpoint, whichever is first, is at most $s_j+O_{\upsilon}(D^{.97})$ in log mass. Indeed once the assignment delay is available the count and Lemma B8 give $C\ge p_j\ge\exp(-\lceil s_j+5D^{.96}\rceil+4\beta a_j\,\text{duration}-O_{\upsilon}(1+H))$ at the waiting endpoint. A shorter duration is covered by $O(1+A_c)$. This uses no winner on the competing column, so also applies there after a column exclusion.

For scores below $cD$, the lifted moduli are bounded by constant multiples of $|q_i|$ up to negligible errors before cutoff by Lemma B9 and (B63), (B66). Their direction squares are negligible afterwards by the cutoff assertion of Lemma B9. Their total fourth-order cost in (B60) is $O_{\upsilon}(1)$ by $O_{\upsilon}(D/B)$ for the maximum square and (B63). Each of the bounded number of larger entries costs $O_{\upsilon}(1+H)$ while waiting before entry by (B58) and the cutoff bound, and after its hit by the absolute pole deficit integral in (B23). A waiting coordinate below both thresholds at cutoff remains negligible.

On the destination pay the full rate $4\beta a_i$ from entry $z$ through $t$, including after assignment. Group contributors by the score specifications in (B67). Multiplying the initial mass bound $Ck/m$ by the count cancels the competing charges up to $O_{\upsilon}(D^{.97})$ in the logarithm, since only $O_c(1)$ floors are restored. More explicitly each group contributes at most
$$
 \exp\{-\lfloor s_i\rfloor+\max_{\rm group}4\beta a_i(t-z)+O_{\upsilon}(D^{.97})\}. \tag{B77}
$$
The hit mass is at least $.1$, so by the polynomial group count some contributor satisfies $4\beta a_i(t-z)\ge s_i-O_{\upsilon}(D^{.97})$. In particular $t-z\gtrsim_{\upsilon} D$.

For $s_i\ge D-10D^{.96}$ the first recorded passage occurs by $z+o(\Delta_{\rm tr})$ by the passage estimate following (B75), since rounding down costs at most $O(D^{-3} k/D^2)$ ordinary time plus two grid steps. Since $D-s_i\le10D^{.96}$ and $4\beta a_i(t-z)\ge s_i-O_{\upsilon}(D^{.97})$, the first date is at most $t+o(\Delta_{\rm tr})$. Otherwise at the next record after $z$, (B70) gives $r_i(w)\le s_i+O_{\upsilon}(D^{.51})\le D-3D^{.96}$, so the second date works. All records used here exist by the lower bound on $t-z$. Nesting extends the assertion to every later test time. At an incoming endpoint use the same bounds with slack or take limits from below. This proves (B76). $\square$

**Lemma B15 (size of the prediction family).** Consider revelations with at least one mark per column, at most one per row and every marked score at most $2D$. Conditional only on such a revelation, all possible prediction sets at test times through $T_{\rm cr}+10\Delta_{\rm tr}$ belong to a family of log count $O_{\upsilon}(D^{.002}\log D+\log k)$. With probability $1-o(1)$ on every sample, for every such set $I$ and each of the two weight vectors $h=(1,\ldots,1)$ and $h=(a_1,\ldots,a_k)$,
$$
 \sum_{i\in I} h_i(q_i^2-1)=o(|I|+D^2),\qquad
 \sum_{i\in I\setminus E} h_i q_i^2\ge\sum_{i\in I}h_i-o(|I|+D^2) \tag{B78}
$$
for arbitrary $|E|\le C a\log D$.

**Proof.** The $\xi_i$ are fixed on the revelation event and the $\Lambda_i$ are deterministic. For a test time $\tau$ retain the records in $[\tau-L_{\rm rec}D,\tau]$ and one immediately preceding record if present, with fixed $L_{\rm rec}>1/(4\beta)+1$. Truncate at the last available index, also if $\tau>T_{\rm cr}$. Both qualifying conditions are monotone in recorded $x$, and both delays are between zero and $D/(4\beta)$. If an earlier record qualified, the extra preceding one qualifies and its date has already passed. If all records are old, keep the last one. Thus trimming preserves membership, including the first passage rule. Future records cannot change the set. Negative tests give the full set.

There are polynomially many choices for the boundary and truncation indices by $t\le k^2$. There are at most $C D^{.002}+2$ values to retain, each with at most $1+C_{\upsilon}'D^4$ possibilities. For each segment take all its nested sets as the test time varies, at most $k+1$ including both sides of ties. This proves the claimed log count without conditioning on the realized record.

For a fixed family given the marks, the exponential moments in Lemma B12 and a union over $m$ rows and all sets give centred error $O(\sqrt{Dj}+D)$ at size $j$, using parameter of order $\min(1,\sqrt{D/j})$ for $j>0$. A further subset union with fixed small exponential parameter bounds the square sum on any $z$ of these entries by $O(z\log(ej/z)+D)$ for $1\le z\le j$. Restoring marks costs $O(D)$. For $z\le Ca\log D$ this bound is $O(D^{1.99}\log^2 D+D)=o(D^2)$, and $\sqrt{Dj}+D=o(j+D^2)$ uniformly. This proves (B78) even for deletions chosen afterwards. $\square$

**Lemma B16 (translation).** Estimate (B64) holds on all samples simultaneously.

**Proof.** If $T_{\rm cr}<10\Delta_{\rm tr}$, $T_{\rm cr}'=0$. Use $b_i(0)\gtrsim1$ and the teacher norm cut to get $L_q(0)\gtrsim k\ge\eta_{\rm low}D^2$. Both integrals vanish. Otherwise all the following times are available. For $t\le T_{\rm cr}'$ put $w=t+8\Delta_{\rm tr}$. By (B76), off the exceptions
$$
              \mathcal U(t+5\Delta_{\rm tr})\subset \mathcal P(t+3\Delta_{\rm tr})\subset \mathcal U(t+\Delta_{\rm tr}). \tag{B79}
$$
All lines hit by $t+5\Delta_{\rm tr}$ have age at least $3\Delta_{\rm tr}$ at $w$ and contribute at most $Ck/\Delta_{\rm tr}\le CD^{1.991}=o(D^2)$ to $B(w)$ by the age bound. Excluded columns cost $O(a\log D)=o(D^2)$ in $B$. Other lines have $b_i(w)\le a_i+E_+(w)$ with $\int E_+\lesssim1$, $0\le E_+\le C$. Indeed $b_i-a_i$ on its positive part has damping at least two and forcing $C(l_++\mathcal F)$, with favourable deletions. The lines in the prediction off exceptions have $b_i(t)\ge c'$ and $b_i(t)\ge a_i-E_b(t)-C e^{-c'\Delta_{\rm tr}}$ by (B10) and (B24), respectively. Thus with $\mathcal P_*=\mathcal P(t+3\Delta_{\rm tr})$,
$$
 B(w)\le (1+E_+(w))\sum_{\mathcal P_*}a_i+o(D^2),\quad
 \sum_{\mathcal P_*}a_i\le (1+C E_b(t)+C e^{-c'\Delta_{\rm tr}}) L_q(t)+o(|\mathcal P_*|+D^2). \tag{B80}
$$
The second bound uses $a_i/b_i(t)\le1+C(E_b(t)+e^{-c'\Delta_{\rm tr}})$ on the contributing set and the lower estimate (B78) after removing the excluded columns. As $|\mathcal P_*|\le\sum_{\mathcal P_*}a_i$, absorb the relative loss and then the additive error by $B(w)\gtrsim_{\upsilon} D^2$. This gives the floor in (B64) and
$$
 1/L_q(t)\le [1+o_{\upsilon}(1)+C(E_b(t)+E_+(w))]/B(w). \tag{B81}
$$
The extra integrated cost is $o_{\upsilon}(1/D)+O_{\upsilon}((1+H)/D^2)$ by (B63), bounding the product of envelopes by a constant times their sum. Finally
$$
 \int_0^v\frac{dt}{B(t+8\Delta_{\rm tr})}-\int_0^v\frac{dt}{B(t)}
 \le\int_v^{v+8\Delta_{\rm tr}}\frac{ds}{B(s)}
 \le C_{\upsilon}'\Delta_{\rm tr}/D^2=o_{\upsilon}(1/D). \tag{B82}
$$
This proves (B64). $\square$

## 16. Mass budgets and the last lines

**Lemma B17 (assignment and omission).** The sum of cumulative incoming mass at assignments and current unassigned tail mass is $o(e^{-10A_c})$. The same bound includes all sampled survivors failing a proposed grid cut, evaluated on the incoming history.

**Proof.** Charge each tail row once from reset to its assignment or the tested endpoint, using the incoming mass. Classify using the entire available history, including for previously retained rows. Stop every duration used in the charge at the earlier of the assignment and the tested endpoint. On nonexceptional rows of level $w$ first work up to the first time $B\le R_{\rm test}w$. Thereafter the log gain is at most $O_{R,R_{\rm test}}(\sqrt w)=o(w)$ by the duration estimate after (B62) and bounded potential from (F7), (B10), (B45).

If the crossing occurs at a cut, use the incoming vector up to that cut and charge the remaining time from there. On the first part $L_q\ge(1-\varepsilon)B$, all scores are $\le w+1$, and the lower excursion estimate gives
$$
 Z^2\ge(1-O_R(\varepsilon+\varepsilon_s+1/R_{\rm test})-o(1))B \tag{B83}
$$
before cutoff. Count the indices in $\mathcal J_q$. Coordinates with scores below $s_c$ remain bounded multiples up to the additive allowance by Lemma B9, $s_c\lambda\le L_0\eta$, and after cutoff are negligible. Together they cost $O_R(1)$ in (B60) by the maximum square bound $C s_c/B$ before cutoff.

On exceptional rows work through $T_{\rm cr}'$. By (B64), (B25), at every waiting endpoint $v\le T_{\rm cr}'$,
$$
 \int_0^v\alpha_i(1/L_q-1/B)\,dt
 \le a_i^2 o_{\upsilon}(1/D)+O_{\upsilon}((1+H)/D^2)=o_{\upsilon}(1/D). \tag{B84}
$$
Here subtract $a_i^2$ before bounding the absolute errors. Count scores $\ge\omega D$ for sufficiently small fixed $\omega=\omega(\upsilon)>0$. All others stay bounded multiples plus the additive allowance and together cost $O_{\upsilon}(1)$ by Lemma B9, (B63), (B64). Before cutoff $Z^2\ge (1-O(\varepsilon_s)-o_{\upsilon}(1))L_q$ by the lower excursions. Indeed $D\int_0^{T_{\rm cr}'}dt/L_q=O_{\upsilon}(1)$ and $\max_i q_i^2/L_q=O_{\upsilon}(1/D)$. This applies also to the discarded rows of Lemma B12.

For the mass bound on either class, take the first time a counted coordinate satisfies $U_i\ge\rho_1$ or $|y_i|\ge k$ before cutoff while waiting. Call this its entry for the mass bound and use both sides at a jump. Waiting coordinates below both thresholds at cutoff have negligible square thereafter by Lemma B9. At such entry $z$,
$$
                         \widehat{\mathcal T}_i(z)\ge (1-\epsilon_1)3/(2s_i).          \tag{B85}
$$
Indeed in (B58) use $6G/U_i\le1+C\rho_1$ before entry, linear integral $o(1)$, starting reciprocal $(1+O(\varepsilon_s))3/(2s_i)$ by (B33), and terminal reciprocal at most $C/(\rho_1 B)+3/k^2$ on the regular part or $C(\upsilon)/(\rho_1D^2)+3/k^2$ on the exceptional part. Relative to $1/s_i$ these cost $O(1/(\rho_1 R_{\rm test}))+o(1)$ or $o_{\upsilon}(1)$ respectively. To bound the decrement in (B58), remove the linear term by its integrating factor $1+O(\lambda)$, using $\alpha_i>0$ up to entry.

The lower norm estimates and the signed bound above for exceptional rows control the leading integral by $(1+O_R(\rho_1+\varepsilon_s+\varepsilon+1/R_{\rm test})+o_{\upsilon}(1))\widehat{\mathcal T}_i(z)+o_{\upsilon}(1/D)$, with the last error needed only on exceptional rows apart from negligible forcing and jumps. Take $\rho_1,\varepsilon_s,\varepsilon$ sufficiently small and then $R_{\rm test}$ sufficiently large for the losses to fit $\epsilon_1$. This proves (B85).

Every counted entry costs $O_R(1+H)$ while waiting before entry by (B58), the polynomial modulus stop and the cutoff estimate, and after hit by the learned integral of $|a_i-p_i|$. From first waiting cap to assignment or hit it costs $O_R(1+A_c)$ by cap contraction. Fix $\mu_1>0$ with $R\mu_1<.01$. A counted score $s_i\le(1-\mu_1)D$ permits $j=\lceil(1+4\epsilon_1)s_i\rceil$ in (B62) if $\epsilon_1,\delta_1$ are small enough. By (B85) the strict threshold holds at entry since $(1+\epsilon_1)/(1+4\epsilon_1)<1-\epsilon_1$. Up to first cap, $J_4(u_i)\le\beta(1-\gamma)^2$, so the additional cost from entry to cap, hit or endpoint is bounded by
$$
 (1-\gamma)^2(1+4\epsilon_1)s_i+C_R(1+H+1/\rho_1+A_c).             \tag{B86}
$$
This charge can be summed even over overlapping intervals.

At most one higher score is possible. If present on $i$, pay the entire fourth-order gain once at rate $4\beta R$ on the union of the other counted entries' waiting intervals after entry. By (B62) this costs at most $R(1+4\epsilon_1)(\mu_1+\delta_0)D$ plus the same type of per-entry errors. Here $\sum U_j^2\le1$ and the remaining counted scores sum to at most $(\mu_1+\delta_0)D$.

On the complement up to the first cap or hit of $i$, when $|u_i|\ge k^{-10}$ the angular equation gives
$$
 (\log|u_i|)'\ge .9\gamma U_i/6-C_R\left((d_i)_++\max(d_j)_-
      +\sum_{j\ne i}(a_j-p_j)_+ U_j^2+1/B+k^{10}\mathcal E\right). \tag{B87}
$$
Indeed subtract the direction-square mean in (B49). The own term is at least $.9(1-U_i)U_i/6$ before cap, the other nonlinear teacher terms cost at most $b_0\sum_{j\ne i}(a_j-p_j)_+U_j^2$, and the tangent discrepancy divided by the modulus costs $C k^{10}\mathcal E$. Use (B45) for the background. Integrate the log clipped below at $-10H$, costing $O(H)$ on each of at most $1+\#\text{counted}$ intervals, with the ignored fourth powers costing at most $k^{-40}k^2$. The transverse terms outside the union have only the small-score, pre-entry and learned costs already bounded. The waiting integral of $(d_i)_+$ is bounded, and $\int\max(d_j)_-\lesssim1+H$. Thus the remaining cost is $O_R((1+\#\text{counted})(H+1)+1+A_c)$ plus the fixed small-entry bound, paying the high cap separately. In particular the union cost has no inverse factor of $\gamma$.

Choose $\epsilon_1,\delta_1$ sufficiently small relative to $\gamma,\mu_1$ that the bin fits with strict margin and $\chi=(1-\gamma)^2(1+4\epsilon_1)<1$. With no high score the leading gain in (B86) is at most $\chi$ times the sum of counted scores. With a high score the leading union cost is $R(1+4\epsilon_1)(\mu_1+\delta_0)D$, while $w\ge(1-\mu_1)D-1$ on that nonexceptional class. Each counted score is at least $s_c$ eventually, $H=o(s_c)$, $A_c=\alpha s_c$ and
$$
 \sum_{\mathcal J_q}s_i\le N_q+|\mathcal J_q|,\qquad
 |\mathcal J_q|\le N_q/(s_c-1). \tag{B88}
$$
Thus the per-entry costs divided by the score are at most $o(1)+C_R\alpha$. On nonexceptional rows $N_q\le w$ and $w\ge s_c/2$ absorbs fixed errors even with an empty counted set. On exceptional rows use the total score bound $(1+\delta_0)D$ for large scores. This leaves a fixed saving $\kappa_R>0$, reserved first with $\alpha,\delta_0$ and lower order losses set to zero and then reduced to allow sufficiently small positive $\alpha,\delta_0$.

The gain is at most $(1-\kappa_R)w$ on nonexceptional rows and $(1-\kappa_R)D$ through $T_{\rm cr}'$ on exceptional rows. The last strip through $T_{\rm cr}$ costs $O_R(\Delta_{\rm tr})=o(D)$, also if $T_{\rm cr}'=0$. After a small crossing it costs at most $C_R\sqrt \upsilon D+o(D)$ by Lemma B11 and the bounded global potential. Choose $\upsilon$ below both $c\eta_{\rm low}$ from the choice preceding (B63) and the bound giving $C_R\sqrt \upsilon<\kappa_R/2$, then choose $\omega,c(\upsilon),\delta_0$ as required above. The leading savings are independent of $\upsilon$.

With reset masses at most $Ck/m$ the sum of all charges is bounded by
$$
 Ck\sum_{w\ge s_c/2} e^{-(\kappa_R-2\delta_0)w}+Ck^{21}e^{-\kappa_R D/2}
                    =o(e^{-10A_c}) \tag{B89}
$$
for $2\delta_0<\kappa_R/2$ and $10\alpha<\kappa_R/5$. $\square$

**Lemma B18 (closure).** With probability $1-o(1)$ the last hit occurs at a time $t_f\le k^2$ and all comparison bounds hold to that time.

**Proof.** Intersect the simultaneous events above. At reset the initial tail has negligible mass by Lemma B10, the initial grid test and the reset mass bound. There are no caps since the sample squares in direction are $O(D/k)$. The restriction gives the initial moment bounds and diffuse support directly. Sampling and initial distances give the field bound. As in Lemma B7, (F9) then gives the rate bounds with strict slack.

On every continuous prefix allow equality at first contact. Lemmas B3 to B7 improve the moment, support, field and distance estimates under the mass budgets. Lemmas B8 to B11 give the lifts and deadlines. Lemmas B12 to B15 give good-row projections, passages, predictions and concentration. Lemma B16 then proves (B64) for all rows on the shortened interval. Lemma B17 now improves both budgets, paying the last strip for this endpoint. All the probability bounds cover the choices on such prefixes without a union over stopping times.

At an assignment event include all candidate injections in the single charge sum on the left along with past injections and remaining tails. A hit caused by the jump need not yet be counted. On a simultaneous grid event include sampled survivors failing the proposed test on the incoming vector in that same sum. They qualify by their score or by a bad level at the incoming vector, and their actual trajectories satisfy the estimates from reset even while retained. Thus the budget is available before changing membership.

Add the injections first, decreasing $l$ by twice their total mass and increasing $J_0^2$ by at most $e^{-2A_c}$ times that mass. These leave $b_i$ unchanged. Apply the grid cut if still learning, taking its continuum loss from the incoming bound in Lemma B7. Newly removed rows are diffuse, so none can require immediate assignment. The distance square decreases on deletion. The field and rate bounds follow again from the improved distances, mass and support, and the moment estimates allow the jumps just bounded. At the last hit freeze membership after any simultaneous assignments and before any further cut.

There are at most $m$ assignments, $k$ first hits and $1+k^8$ grid cuts. Thus no test can end learning prematurely, and the two time exclusions of Lemma B11 force the last hit. In particular those deadlines apply to a single remaining line regardless of whether its winner was discarded. $\square$

## 17. Autonomous evolution and exact convergence

**Lemma B19 (final comparison).** At time $t_f+k^{100}$ from reset the normalized actual residual norm is $O(k^{-99})$.

**Proof.** Freeze all memberships and evolve the reference autonomously. Split each comparison pole among its assigned rows in the current proportions with the assigned signs. There is no distance jump. The exact poles remain on their axes by reflection symmetry and have $f_i^p=-2V(e_i)$. Put $B_f=B(t_f)$, $v=t-t_f$, $Q_+=s_c/B_f$, $\varrho(v)=\mathcal R(t)/\mathcal R(t_f)$ and $u_+(v)=\int_0^v\varrho(s)\,ds$. Test individual background and moment rate errors at
$$
 \mathcal F_+(v)=K_+ Q_+/(1+.001v),\qquad 0\le v\le k^{100}. \tag{B90}
$$
This has integral $O(K_+ Q_+ H)=o(1)$ since $B_f\gtrsim S_1 H^2$. The full horizon fits $2k^{100}$ and the total error integral is at most one. Lemmas B3 and B4 continue from reset. The individual coordinate comparison of (B45) continues by log integration. Formula (B26) gives
$$
 b_i(t)\asymp\frac{\varrho(v)}{1/b_i(t_f)+u_+(v)} . \tag{B91}
$$
Thus the teacher squared norm on survivors is $\gtrsim B_f\varrho/(1+u_+)$ by the retained sum at $t_f$ and $b_i(t_f)\le C$. Each teacher numerator is $\lesssim s_c\varrho/(1+u_+)$, and each complement numerator is $O(Dk/d)$ since $c_o\lesssim k/d$. This is negligible since $\varrho\ge k^{-C}$ and $d$ dominates every fixed power of $k$. The maximum direction square is $O(Q_+)$.

By age and (B23), $\max b_i+n_o+c_o+m_b\lesssim(1+v)^{-1}$ even for $m_b$ initially of order one. Apply (B32) first to $L_d/k$, then to $|l|$, and finally apply (B14) to each $d_i$ with $p_i b_i=O((1+v)^{-1})$. All initial values used are bounded. Also $\mathcal F_+\le(1+v)^{-1}$ eventually for each fixed $K_+$. The convolution bound after (B32) gives
$$
 |l|+\max |d_i|+\max |a_i-p_i|+\max b_i+n_o+c_o\lesssim(1+v)^{-1}. \tag{B92}
$$
By (F9) the paired terms are $O(Q_+/(1+v))$ since $k e^{-c/Q_+}$ is smaller than every fixed inverse power of $k$. Higher teacher errors on support in (F7) have the same size by (B92). All constants are independent of fixed $K_+$ for sufficiently large $d$. This improves (B90) for large $K_+$, including at the initial time where (B45), the individual bound in its proof and the bounded moments already give these estimates.

The absolute potential and the upper row curvature of $-|z|^2\mathcal H(\widehat z)$ are $O((1+v)^{-1})$ globally. Indeed for a unit tangent $\xi$, $\xi_i^2\le1-u_i^2$ controls the singular second derivative on the at most four coordinates with $|u_i|>1/2$. On the rest sum bounded multiples of $\xi_i^2$. Values and gradients of the teacher terms are bounded using $|J_4'(x)|\le C|x|$ and (B92). For $-V$ drop the nonpositive projected Hessian and bound values and gradients by $C(\max b_i+c_o)$ by covariance Cauchy-Schwarz with the same derivative estimate. Use (B41), splitting segments at zero where the row gradient is continuous. The integral of the bound is $O(1+H)$, preserving polynomial upper and lower surviving lengths.

The pole paths have polynomial variation by (F8), (B92). These deterministic bounds supply the final portion of the sampling family in Lemma B7.

Stop Frobenius distance $J_0$ on all compared rows and omitted real mass $M_u$ at $e^{-A_c}$ each. The field discrepancy is $O(k^C e^{-A_c})$ by sampling and the derivative bound, with negligible integral through $k^{100}$. Thus $M_u\le k^C e^{-10A_c}$ by (F4) and the global potential bound. All compared rows now follow their respective fields. Apply the square calculation (B42) with global curvature, no jumps and the sampling and omitted errors just established. Since $k^{100}(\sqrt k e^{-A_c}+e^{-2A_c})=o(1)$,
$$
 J_0^2\le k^C[J_0(t_f)^2+k^{100}(e^{-2D/5}+k^C e^{-20A_c})]. \tag{B93}
$$
Both stops improve. The reference residual norm at $v=k^{100}$ is at most $C(\sum|a_i-p_i|+B+kn_o)=O(k^{-99})$ by (B92). Sampling, distance and omitted mass add $o(k^{-100})$. $\square$

Together with Lemmas B6 and B18 this proves Proposition B1. The bounds for the sample counts and the vanishing errors hold for each fixed $P$ under (B1).

## 18. Exact convergence

**Proof of Theorem 1.** For $k\le\eta_{\rm low}D^2$ use Lemmas A11 and A12. Otherwise apply Proposition B1. The elapsed normalized time is at most $1+2T+k^{100}$ in the first case and $C_b\log d+k^2+k^{100}$ in the second. Returning to original units multiplies time by $\pi/(2a_*)$ and gives loss $a_*^2/\pi$ times the squared normalized residual norm. Thus by physical time $O(\log d+k^{100})$ the loss is $O(H^2k^{-198})$.
This is eventually below both $2^{-584}k^{-110}$ and the fixed local loss threshold for the chosen weight bounds. For $\kappa=\max(1,c_+,1/c_-)$ apply `PROOF_THRESHOLD_WEIGHTS.md` (1) to the original absolute residual $g_{\rm res}$. This estimate is for arbitrary finite width, orthonormal teachers and weights in $[\kappa^{-1},\kappa]$. At small positive residual norm it supplies a parameter direction with output differential within $.8\|g_{\rm res}\|_2$ of the residual and squared length $\le C\sqrt k\|g_{\rm res}\|_2$. Pairing with the residual gives
$$
 \|\nabla \mathcal L\|\ge c' k^{-1/4}\mathcal L^{3/4}. \tag{S4}
$$
While loss is positive, $(\mathcal L^{-1/2})'\ge(c')^2 k^{-1/2}/2$ and $-(\mathcal L^{1/4})'\ge c' k^{-1/4}\|\dot\Theta\|/4$ in original time for parameter array $\Theta$. Zero loss is stationary. Thus the loss tends to zero and the remaining length is finite, giving parameter convergence and exact fit everywhere by continuity and Gaussian full support.

Return now to the linear parameter $b$ of (S3). The odd residual is linear with vector $b-b_*+(\sum_j |z_j|z_j-\sum_i\omega_i e_i)/2$. It vanishes on the paired subspace with $b$ fixed at its initial value. The even residual is half the absolute residual for $y_j=\sqrt2 z_j$, $j\le m$. Parity kills the linear gradient. Differentiating one row with its partner fixed gives $\nabla_{y_j} \mathcal L_{\rm abs}/(4\sqrt2)$ by homogeneity of the row derivative, and the partner gradient is opposite. The derivative of $z\mapsto |z|z$ is locally Lipschitz, including at zero, by the length and direction inequality in Section 2. Thus uniqueness preserves this paired solution. We have $\dot y_j=-\nabla_{y_j}\mathcal L_{\rm abs}/4$ and $\mathcal L_{\rm ReLU}=\mathcal L_{\rm abs}/4$, proving the second assertion. $\square$

The bounds on the list enter through $R$, the scaling bounds on $a_*$ and compactness of the empirical laws on a common box. The start uses $|\log(S_0/a_*)|=O(1+\log d)$ and $S_0/a_*\le Cd$. Orthogonal changes of the completed frame preserve the label law. The probability estimates therefore hold uniformly for deterministic choices in Theorem 1.

## 19. Order of choice

All choices of fixed constants are independent of $k$. The exponents in the tests are fixed. In the table $C,c$ refer to the bounds in the indicated arguments.

| Order | Constants | Choice |
|---|---|---|
| 1 | $B_0,c_-,c_+,R$ | Fix the data bounds. |
| 2 | $C_{\rm en},K_{\rm rev},c_1$ in Section 4 | Choose the energy bound, then $(1-\theta)\log K_{\rm rev}>C+3$ in (8), then the small active fraction for (11). Use the resulting floors and contraction bounds. |
| 3 | $s,J,\Delta,\gamma_A,\xi$ in Sections 3 to 6 | Use $H^5,H^2,k^{-6}$. Take $\gamma_A$ small in (23b), then $0<\xi<1/2$ with $(1-\gamma_A)^2(1+4\xi)<1$. |
| 4 | $\rho,\rho_A,\epsilon,R_0,C_T$ | Choose small squares and tolerance for (20) and (23), then large $R_0$. Take $C_T$ large for activation and (20). The preceding estimates need only $2T\le k/H^{105}$. |
| 5 | $\kappa_A,\zeta$ in Lemma A9 | Reserve a smaller saving than the leading margin. Take $0<\zeta<\kappa_A/2$ and enlarge $R_0$ if needed for the bad-level estimate in Lemma A9 obtained by applying (20a) to (20b). |
| 6 | $C_3,C_4,C_5,C_6,\eta_{\rm low}$ | Use (27) through (27d), $C_6>2(C_5+2C_4+6)$, then $C_6\sqrt{\eta_{\rm low}}\le1/2$. |
| 7 | $D_*,h_0,h$ | For Proposition B1 fix the box and excursion bounds of Lemma B3. Require $2(1+C)h_0<D_*$ just after (B19), then $Ch<1/2$ after (B22). Fix the bounds of Lemmas B4 and B5. |
| 8 | $\gamma_0,\gamma,L_0,c_0$ in Proposition B1 | Use the $.12$ and $.04$ margins in Lemma B8 and fit the smaller cap inside the larger one after propagation. Take $L_0$ large by (B25), (B62) with $\epsilon_1<.1$, then $c_0$ small by (B29). |
| 9 | $K,\eta,L_{\rm cut}$ in Proposition B1 | Dominate the individual bound in Lemma B7. Take $CK\eta L_0<1/2$ and $\eta L_0$ small for Lemma B9 on regular rows. Take $L_{\rm cut}$ large as specified just after (B57). |
| 10 | $\eta_o,C',C_b$ | Choose the initial restrictions. Under the coarse ratio and maximum bounds use (B37) and teacher growth to leave half the initial interval. |
| 11 | $\mu_1,\epsilon_1,\delta_1,\kappa_R$ | Take $R\mu_1<.01$, fit the bin chosen just before (B86) into the range of Lemma B10 and ensure $\chi<1$. Reserve a strictly smaller saving than both leading margins in Lemma B17. |
| 12 | $\rho_1,\varepsilon,\varepsilon_s,R_{\rm test}$ in Proposition B1 | Take the first three small for (B62), (B85), then the last large for (B85) and Lemma B10. |
| 13 | $\alpha,\upsilon,\omega,c(\upsilon),\delta_0$ | Take $\alpha$ small for per-entry costs and $10\alpha<\kappa_R/5$. Take $\upsilon<c\eta_{\rm low}$ with $C_R\sqrt\upsilon<\kappa_R/2$, then $\omega,c(\upsilon)$ small for cubic bounds and bins. Choose $\delta_0<c(\upsilon)/4$ small for counts and savings with $2\delta_0<\kappa_R/2$. |
| 14 | $K_+$ | Choose a large constant for (B90) using (B92). |
| 15 | $P$ | Choose any sufficiently large fixed $P\ge2C_6$ imposing (B36), $42Rt_bE_0<R/2$, $C/(\eta_{\rm low}P)\le\varepsilon_s$ in (B33) and the sampling and distance bounds through (B42). Take $d$ sufficiently large for this fixed $P$. |
