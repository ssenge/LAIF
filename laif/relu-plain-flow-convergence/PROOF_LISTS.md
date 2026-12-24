# Population learning for every bounded list of orthogonal teachers

## 1. Statement and outline

Fix $B_0\ge1$, $0<c_-\le c_+<\infty$ and a ratio bound $R\ge1$. Fix an orthonormal frame $(e_i)_{i=1}^k$ in $\mathbb R^d$, weights $\omega_i\in[c_-,c_+]$ and a scale $d^{-B_0}\le S_0\le B_0d$. Put
$$
 a_*=\min_i\omega_i,\qquad a_i=\omega_i/a_*\le R,\qquad
 m=\lceil d^P\rceil,\quad D=\log m,\quad H=\log k,\qquad D^{2.99}\le k\le d. \tag{1}
$$
One can always take $R=c_+/c_-$. All logarithms are natural. For a standard Gaussian input $X$ use the loss $L=\tfrac12\mathbb E(F(X)-F_*(X))^2$ and the negative Euclidean gradient flow in all student parameters. Draw independent $y_j^0\sim N(0,S_0 I_d/(md))$, $1\le j\le m$.

**Theorem 1.** For every sufficiently large fixed $P$ depending only on the fixed bounds, the following conclusions hold with probability $1-o(1)$ as $d\to\infty$.

1. For
$$
 F(X)=\sum_{j=1}^m |z_j|\,|z_j^TX|,\quad
 F_*(X)=\sum_{i=1}^k\omega_i |e_i^TX|,\quad z_j(0)=y_j^0, \tag{2}
$$
the loss reaches $2^{-584}k^{-110}$ or less by time $O(\log d+k^{100})$. The parameters converge to an exact fit.
2. Write $v_\pm=\max(\pm v,0)$. For any $b_*\in\mathbb R^d$ take
$$
 \begin{aligned}
 F(X)&=b^TX+\sum_{j=1}^{2m}|z_j|(z_j^TX)_+,&
 F_*(X)&=b_*^TX+\sum_i\omega_i(e_i^TX)_+,\\
 z_j(0)&=-z_{m+j}(0)=y_j^0/\sqrt2\quad(j\le m),&
 b(0)&=b_*+\tfrac12\sum_i\omega_i e_i .
 \end{aligned} \tag{3}
$$
The same conclusion holds with one quarter of the loss level and four times the time.

The failure bound is uniform over deterministic data fixed before sampling. The event may depend on the frame and list. There is no restriction on spacing or multiplicities. Smaller ranks for unequal weights, growing ratios and general ReLU starts are outside the statement. This text concerns the population loss.

**Outline.** A symmetric Gaussian population represents rows still spread over many directions. Very close to a line we represent a row by its mass on that line. We time the first entries by inverse squares. At a prescribed count of lines still waiting we change the restrictions on the Gaussian population. A lower bound on its total mass allows this change even if the remaining lines have widely separated dates. Many rows on each line give upper bounds on waiting times. For the few rows whose weighted square sums may be small we need more. We estimate the dates when lines receive substantial mass, including growth from scores below the maximum. Integrating over the ages of learned lines then gives a one-sided reciprocal estimate on every row. This bounds the mass spent on assignments until the last hit. An autonomous comparison finishes the proof.

Constants in $O,\lesssim,\asymp$ are uniform in the list and may depend on fixed bounds and earlier choices. Counts given by powers are rounded upwards unless specified otherwise. Estimates with time limits are on the elapsed history, including both limits at a jump. A deadline means that continued waiting through that date is impossible if the date is available.

## 2. Field, moments and the total background

Use time $2a_*t_{\rm orig}/\pi$ and divide rows by $\sqrt{a_*}$. In these units write $r_z=|z|^2$, $u=\widehat z=z/|z|$, $\psi_u=|u^TX|/\sqrt{2/\pi}$. Use the Gaussian $L^2$ norm for outputs and the Frobenius norm for row arrays. The normalized residual is the student sum of $r_z\psi_u$ minus $\sum a_i\psi_{e_i}$. Its inner product with $\psi_u$ is the potential $\mathcal H(u)$. By PROOF.md (1) to (4),
$$
 \langle\psi_u,\psi_w\rangle=1+J(u\cdot w),\quad
 J(v)=\sqrt{1-v^2}+v\arcsin v-1,\qquad
 u'=-\nabla_s\mathcal H,\quad (\log r_z)'=-4\mathcal H. \tag{4}
$$
Here $\nabla_s$ is the spherical gradient. Write
$$
 J_4(v)=J(v)-v^2/2,\quad G(v)=J_4'(v)/v,\quad b_0=\pi/2-1,\quad
 \beta=J_4(1),\quad\delta=2\beta,\quad g=1+\delta,\quad\theta=\delta/g . \tag{4a}
$$
Quotients use continuous values at zero. By PROOF_WEIGHTS.md (10),
$0\le J_4(v)\le\beta v^4$ and $v^2/6\le G(v)\le b_0v^2$, with $G(v)=v^2/6+O(v^4)$.

Complete the frame to an orthonormal basis. The reference student consists of a background mass measure $\mu$ on directions, invariant under separate coordinate reflections and permutations off the span, and masses $p_i$ on the teacher lines, called poles. Transport the background by (4) in the reference field. Use the same symbol $\mathcal H$ for that field when discussing the reference. Put
$$
 \begin{gathered}
 b_i=\int w_i^2\,d\mu\quad(i\le k),\qquad c_o=\int w_j^2\,d\mu\quad(j>k),\quad
 kn_o=(d-k)c_o,\quad B=\sum_i b_i,\\
 X_i=b_i+p_i,\quad d_i=X_i-a_i,\quad S=\sum_i X_i+kn_o,\quad
 l=2(\sum_i a_i-S),\quad Z_i=b_i+gp_i-ga_i,\quad \alpha_i=(a_i-p_i)b_i .
 \end{gathered} \tag{5}
$$
Unqualified sums run over teachers. Omit the complement $o$ and set $n_o=c_o=0$ at full rank. Write $V(u)=\int J_4(u\cdot w)d\mu(w)$, $V_i=\partial_i V$. Thus
$$
 \begin{aligned}
 \mathcal H(u)&=-l/2+\tfrac12\sum_i d_i u_i^2+c_o|u_o|^2/2-\sum_i(a_i-p_i)J_4(u_i)+V(u),\\
 C(u)&=\sum_i(a_i-p_i)(2J_4(u_i)-u_iJ_4'(u_i))-2V+u\cdot\nabla V,\\
 R_i(u)&=(a_i-p_i)G(u_i)-V_i/u_i+C(u),\qquad
 (\log|z_i|)'=l-d_i+R_i(u).
 \end{aligned} \tag{6}
$$
Here $z_i$ denotes a coordinate of a single row. Off the span omit the teacher term and use $c_o$ for $d_i$. Use the multiplicative equation at zeros. These are PROOF_WEIGHTS.md (11) to (13), which use only symmetry. Denote the $z_i^2$ weighted averages of $R_i$ by $f_i$ or $f_o$. Write $f_i^p$ for the pole rate error in
$$
 b_i'=2b_i(l-d_i+f_i),\quad c_o'=2c_o(l-c_o+f_o),\quad
 p_i'=2p_i(l-Z_i+f_i^p). \tag{7}
$$
For an exact pole $f_i^p=-2V(e_i)$. A hit is the first time $\sigma_i$ with $p_i\ge.1$, with value infinity if missing. Let $U(t)=\{i:\sigma_i>t\}$ and $h_t=|U(t)|$. A line waits until hit and is learned thereafter.

**Lemma 2 (moment estimates with deletions).** Start at time zero with positive background moments, no poles and
$\omega_0=|l(0)|+\max_i|d_i(0)|+n_o(0)+c_o(0)=o(1)$.
Allow positive pole injections of total mass $o(1)$ and background deletions of total mass $o(1)$ with cumulative absolute log losses $o(1)$ uniformly per moment. Through $2k^{100}$ assume the errors in (7) are bounded by $F=o(1)$ with $\int F\le1$, and provisionally $|l|,n_o+c_o\le\epsilon$ for a sufficiently small fixed $\epsilon$. Then $\int l_+\lesssim1$, $n_o+c_o=o(1)$, hits persist and
$$
 d_i\ge-.01,\quad d_i-\delta p_i\le.01,\quad X_i<1.18a_i,\quad
 b_i\le a_i+.01,\qquad b_i\ge.89\quad\text{while waiting}. \tag{8}
$$
Waiting poles grow at log rate at least $.1$ when positive and have waiting integral at most one. If $m_b=k^{-1}\sum p_i b_i=o(1)$ uniformly, then $\sup|l|=o(1)$. Put
$\mathcal R(t)=\exp(2\theta\int_0^t l)$, $B_g=(\prod b_i)^{1/k}$, $\nu=1+1/(2k)$. For $v\le t$,
$$
 \begin{gathered}
 \mathcal R(t)\lesssim\mathcal R(v),\quad b_i(t)\lesssim b_i(v),\quad n_o+c_o\lesssim(1+t)^{-1},\\
 b_i(t)\asymp\frac{\mathcal R(t)}
 {\mathcal R(v)/b_i(v)+\int_v^t\mathcal R}\lesssim(1+t-v)^{-1}\quad(v\ge\sigma_i),\\
 (\log B_g)'=2(\nu l+n_o)+O(F),\qquad
 \int\max_i(Z_i)_+\lesssim1,\\
 \int(|l|+\max_i(d_i)_-)+\int_{\sigma_j}^t|a_j-p_j|+
 \int|\alpha_j-a_j^2{\bf1}_{v<\sigma_j}|\,dv\lesssim1+H .
 \end{gathered} \tag{9}
$$
The log identity is between jumps. Empty integrals vanish. Teacher moments and complement moments relative to their initial values are $\ge k^{-C}$. Before hit, with $dJ_-$ the deleted mass measure in time,
$$
 |b_i(t)-a_i|\lesssim \omega_0 e^{-t}+
 \int_{[0,t]} e^{-(t-v)}((|l|+F)\,dv+dJ_-)+p_i(t). \tag{10}
$$

**Proof.** PROOF_WEIGHTS.md Lemmas 4 and 5 are deterministic consequences of (7), with the extra smallness of $m_b$ used only in (20) there. We give the changes for deletions. A deletion of size $j$ decreases $b_i,kn_o$ by nonnegative amounts totalling $j$, raises $l$ by $2j$ and decreases or preserves every $Z_i$. In the face argument of PROOF_WEIGHTS.md (17), (17a) the lower drift already points up at $-.009$, so cumulative losses fit. The upper face is helped. The derivatives of $\delta p_i b_i/(b_i+gp_i)$ are bounded on these faces. Thus variation in (18) there, the negative deviations and the sums of positive parts in (19), (20) there incur at most $Cj$ per deletion. After hit $w_i=b_i p_i^{-1/g}$ has only downward jumps and
$$
 (\log w_i)'=2\theta(l-b_i)+2(f_i-f_i^p/g). \tag{11}
$$
The integrated upper bound on $\int b_i(b_i+l_-)$ is unchanged. Hence the same two integrations in (19) there give $\int l_+\le C(1+\epsilon\int l_+)$, and (20) there still gives the stated relaxation. In the reciprocal of (11) include the log jumps in the integrating factor. Their absolute sum is bounded by the relative loss plus $10/g$ times total injections. The same applies to the geometric mean and complement calculation of PROOF_WEIGHTS.md (24), with the corresponding log jumps. The upper convolution for $(Z_i)_+$ has no new positive cost. The damped waiting equation gives exactly the extra convolution in (10). This proves all assertions. $\square$

**Lemma 3 (backward bounds).** Put $\lambda(t)=\int_0^t dv/B(v)$ and $x=D^2\lambda$. Under Lemma 2,
$$
 B(t)\le k^{1/4}\quad\Longrightarrow\quad B(t)\lambda(t)\gtrsim H^2 . \tag{12}
$$
On any interval of length $a$ the last line of (9), restricted to that interval, costs $O(1+\log(1+a))$, and $\mathcal R(v)/\mathcal R(t)\lesssim(1+a)^{.4}$ there for $v\le t$.

**Proof.** From (8), (9), $b_i(t)\gtrsim\mathcal R(t)/(1+t)$. Taking geometric means and integrating the log identity with $\int_0^t n_o\lesssim\log(2+t)$ gives $\mathcal R(t)\gtrsim(1+t)^{-C}$ since $\nu/\theta>1$. Thus in (12), $t\ge k^{c'}$ for some $c'>0$.

On a backward interval ending at $t$ let $M_b$ bound $r_v=\mathcal R(v)/\mathcal R(t)$. Then
$$
 b_i(v)\le C b_i(t)\{r_v+M_b(t-v)b_i(v)\}. \tag{13}
$$
Use (9) from $v$ or from the intervening hit, where $b_i(\sigma_i)\asymp b_i(v)$ and $r_{\sigma_i}\lesssim r_v$. For a waiter use (8). Take $U_*=\min(t/2,k^{1/4})$ and stop backwards within $U_*$ at a large fixed $M_b$. Absorb the last term except on $O(M_b U_* B(t))$ indices. These cost an extra factor $C(1+M_b U_*)$ each. Since $\int_v^t n_o=O(1)$ here, geometric averaging gives
$$
 r_v^{\nu/\theta}\le C r_v[C(1+M_b U_*)]^{O(M_b U_*B(t)/k)} . \tag{13a}
$$
The power factor tends to one, excluding contact. Now $b_i(t-u)\lesssim b_i(t)$ for $u\le c/b_i(t)$ within this interval and is bounded thereafter. Integrate with weight $(1+u)^{-2}$ to obtain a sum $\lesssim B(t)$. Cauchy Schwarz against $1/B$ gives $B(t)\lambda(t)\gtrsim\log^2(1+U_*)$, proving (12).

For general $a$ take the actual maximum $M_b$. The complement reciprocal in PROOF_WEIGHTS.md (24) started at $v$ gives $\exp(2\int_v^t n_o)\lesssim(1+a)^\nu$. Indeed $n_o\le\nu(c_o+n_o/\nu)$ and the log of the denominator ratio integrates twice the latter sum, with bounded forward geometric factor. Thus (13) and geometric averaging at the maximum give $M_b^{\nu/\theta-1}\lesssim(1+a)^{1+\nu}$. The exponent $(1+\nu)/(\nu/\theta-1)$ is below $.4$. This bounds $\int|l|$ by the positive integral and the log ratio. Convolve the negative deviation inequality from (7), (8), starting with a bounded transient. Use (10) before hit and the signed pole log equation after hit, with $(p_i-a_i)_+\le (Z_i)_+/g$ and the age bound in (9). This gives all the local assertions. $\square$

## 3. Start and first crossing

Use independent standard normal label vectors $q$ in the completed frame. The continuum starts at $\sqrt{S_0/(a_*d)}\,q$ and sampled rows have the extra divisor $\sqrt m$. Restrictions keep the original Gaussian measure on the remaining labels. The measure $\mu$ weights this restriction by the squared row radius. A test follows the continuum field even if excluded. Write
$$
 s_i=q_i^2/2,\quad \xi(q_i)=3D^2/q_i^2,\quad M_i=\max_{\rm rows}s_i,\quad
 \xi_i=3D^2/(2M_i),\quad L_q=\sum_i b_i q_i^2 . \tag{13b}
$$
A column means a teacher coordinate over the rows. Its winner attains $M_i$. A leader is an entry with $s_i>.95D$. Use the following two ranges and parameters. In formulae with two alternatives the large range comes first. Here $\eta_o,\alpha_o>0$ are small fixed constants and $C_b$ is a fixed settling constant.

| Range | $h$ | Initial time $t_b$ | $M$ | Count $N_s$ | Score cut $s_{\rm old}$ | Assignment exponent $A_{\rm old}$ |
|---|---|---|---|---|---|---|
| Large, $H>(\log D)^{40}$ | $H$ | $k^{1/4}$ | $d$ | $D^{50}$ | $\eta_o D$ | $\alpha_o D$ |
| Intermediate, $H\le(\log D)^{40}$ | $D^{.005}$ | $C_b\log d$ | $k$ | $D^{2.96}$ | $D/h^{30}$ | $D/h^{34}$ |

We use PROOF_WEIGHTS.md Lemmas 3, 6 and 7. Their proofs use the scalar equation, Gaussian label bounds and settling with no poles, respectively, for the bounds in (1). In particular none requires a count of low weights. All sample squares are $\le4D$, the teacher sums are $k(1+O(\sqrt{D/k}))$, $D-4\log D\le M_i\le1.01D$ and a leader excludes any other score above $.1D$ on its row. In intermediate rank $M_i=D+O(h)$. Here and below scores refer to teacher coordinates. The continuum uses the norm, subset and $\eta_o D$ teacher score cuts of PROOF_WEIGHTS.md Lemma 7. In particular complement square sums are $O(d-k+D)$. The start gives PROOF_WEIGHTS.md (26) to (29), including actual relative and sampled background Frobenius errors $\le e^{-.4\eta_o D}$. Reset time to zero at $t_b$. Write $z^*$ for the unscaled deterministic test there. Its squared norm is comparable to $k$ on samples.

For $Q$ standard normal conditioned on $Q^2\le.2D$, define $f(q,0)=q/(\mathbb E Q^2)^{1/2}$ and on $|z|\le1.8/D$ use
$$
 \partial_z f=f(f^2-m_4)/6,\quad m_4(z)=\mathbb E f(Q,z)^4,\quad
 H_0(z)=\exp(-\int_0^z m_4/3),\quad R_0(z)=\int_0^z H_0 . \tag{13c}
$$
Extend $R_0$ to the right by its tangent. In sample sums set scalar squares to zero outside their label domain. The second moment is one, $|f|\asymp|q|$, $|\partial_z f^2|\lesssim Dq^2$ and $m_4=3+O(1/D)$ by PROOF_WEIGHTS.md Lemma 3. Let $\Lambda_i=0$ in large rank and $\Lambda_i=D^2\int_0^{t_b}a_i b_i/S$ on the deterministic start in intermediate rank, so $0\le\Lambda_i=O(h^2)$ there. Put
$$
 t_i(x)=D^2 R_0(a_i^2 x/D^2)+\Lambda_i,\quad
 \chi_i=t_i^{-1}(\xi_i),\qquad L_i=D/(4\beta a_i). \tag{14}
$$
The inverses exist on the sample event. On any fixed multiple of $D$, $t_i=a_i^2x+\Lambda_i+O(1)$ and $t_i'=a_i^2(1+O(1/D))$ by PROOF_WEIGHTS.md (7) and the tangent extension.

Order large columns by decreasing $\chi_i$. In intermediate rank use the sets
$$
 \{i:\xi_i\ge t_i(x((t-L_i)_+))+\zeta'\},\qquad |\zeta'|\le1 . \tag{15}
$$
Use the finite family of PROOF_WEIGHTS.md (33), rounding $1/a_i$ at $h^{-25}$ with a separate argument in $[0,2D]$ per bin and common shift at spacing $h^{-12}$, including outward rounding. At reset apply the intermediate score and additional subset cuts of PROOF_WEIGHTS.md Lemma 7 and the order cuts of PROOF_WEIGHTS.md Lemma 8(c), with minimum set size $N_s/3$. They require square sums between $.9j$ and $1.1j$ on the indicated sets of size $j$ and at most $.1j$ on their subsets of size $\le\varepsilon_0 j$ for small fixed $\varepsilon_0$. The norm and subset cuts pass all samples. Relative moment changes from the extra cuts are $O(e^{-.85s_{\rm old}})$ in intermediate rank plus $M^C e^{-cN_s}$ in both ranges by Gaussian integration and PROOF_WEIGHTS.md (29). Thus $\omega_0=O(1/t_b)$.

Retained samples constitute the sampled background. Other samples are tail rows. The chord distance of two unit vectors is the Euclidean length of their difference. A cap on $i$ initially means $u_i^2\ge.9$. Assign a tail row once, at first chord distance $\le e^{-A_{\rm old}}$ from a signed teacher. Use its actual evolving mass on that line in the reference until learning ends. Let $s$ be the first time $h_t\le N_s$. Use the value at this crossing before the changes in Section 4 for old endpoint estimates. Include any hits at the changes in the new history at the same clock, with the old cap times retained. From reset onwards $F(t)$ denotes an upper bound on the rate errors.

**Lemma 4 (first crossing).** With probability $1-o(1)$ the comparison reaches $s$ with
$$
 s\gtrsim k/D,\quad s\le4Rk/D,\quad x(s)\asymp D,\quad h_s\sim N_s,\quad
 B\asymp h_t,\quad h_v\le2h_t+CD^2h(t-v)\quad(0\le v\le t\le s). \tag{16}
$$
On this history $L_q\gtrsim B$ on retained labels, $L_q\asymp B$ on all samples and
$$
 \int_0^{x(s)} (|L_q/B-1|+|B/L_q-1|)\,dx=o(D)
 \quad\text{on every sample}. \tag{17}
$$
For weights $1,a_i,a_i^2$ the centred sample square sums on $U(t)$ divided by $h_t$ are $O(D^{-3})$ in large rank and $O(D^{-.02})$ in intermediate rank. Unassigned tail mass and cumulative injected mass are each at most $e^{-10A_{\rm old}}$. Moreover $\sup(|l|+m_b)$ is $O(D^{-3})$ in large rank and $O(D^{-.024})$ in intermediate rank.

**Proof.** We specify the first interval argument and its stopping tests. In PROOF_WEIGHTS.md (36) to (39) stop at $N_s$, use only $W=B$, the first clock limit in (37) there and the time limit $4Rk/D$. Use the first large or the intermediate envelope in (38) there, with integral at most a fixed fraction of one. Impose (8) via Lemma 2 under its provisional tests, $S\le2Rk$, and the envelope on $R_i$ on retained labels and on the errors in (7). Test $B\ge.75h_t$, $L_q\ge c_3 B$ on samples and retained labels, $\int(B/L_q-1)_+dx\le.002D/R^2$ on samples and $a_i^2x\le1.52D$ through hit. Here $c_3>0$ is small and the envelope is $K_o(1+\eta_o D)/\inf_{[0,t]}B+K_2(D/k)e^{-.001t}$ in large rank, with $K_o s_{\rm old}$ replacing the first numerator in intermediate rank. Use the mass limits in the statement. In the first interval the pole error is $-2V(e_i)+O(M^C e^{-A_{\rm old}/2})$ by (6) and the chord and field bounds below. For $A=A_{\rm old}$ test the Frobenius discrepancy $J_0$ on sampled background and assigned rows at $e^{-3A}$, individual background relative errors at $e^{-A}$, assigned chords at $e^{-A/2}$ and field discrepancy in value and spherical gradient at $e^{-2A}$. The comparison rows are the transported rows divided by $\sqrt m$ and the signed axes with actual radii. Individual relative error means the row difference divided in norm by the comparison radius. There is no external force.

Here are the order facts needed from PROOF_WEIGHTS.md Lemma 8. For either order the count in a closed band of movement $v\lesssim1/h$ is bounded by
$$
 Ch(v+\epsilon_m)j+CD^{1.1}, \tag{18}
$$
where $j$ is the larger count and $\epsilon_m=D^{-12}$ or $h^{-12}$ respectively. Indeed the survival at threshold $y>0$ is $F_s(3D^2/(2y))^m$, with $F_s$ the distribution function of a score, of density $e^{-z}/\sqrt{\pi z}$. Above survival $k^{-2}$ the absolute log derivative is $O(h)$ since $m(1-F_s)\le2H$ and the density to tail ratio is bounded at scores comparable to $D$. Above $2D$ the exponential decay absorbs the differentiated argument. Smaller survivals at the lower threshold contribute at most $1/k$ in expectation. Independent column exponential moments compare counts to their means within factors two and additive $CD^{1.1}$ on the meshes of log size $O(\log D+h^{27})$ in intermediate rank and $O(\log D)$ in large rank. Round outwards, absorbing the small relative band from rounding. This proves (18) without a bound on the width of the extreme order statistics. Parts (b),(c) of that lemma use deletion of the tested row and Gaussian subset bounds only. Reinsertion changes at most one membership or one prefix exchange. In particular on sets of size $j$ their centred errors are $O(\sqrt{Dj}+D)$, and sums on any $z$ entries cost $O(z\log(\exp(1)j/z)+D)$, with $j=k$ for arbitrary additions.

In the following three items the lemma and equation numbers refer to PROOF_WEIGHTS.md, except that the forward comparison is (9) above.

* Lemma 10 gives the support and rate improvements by the lower tests, the forward comparison and the integrated envelope. In particular $z_i^2\asymp b_i q_i^2$ on the continuum, with $c_o$ off span, and the averaged errors and paired field terms are $O(1/B)$. Lemma 11 through (44b) uses only these facts and the clock and sample tests. Only leaders can cap, no cap occurs before $c k/D$, and a waiting cap requires $a_i^2x>1.44D$. Hence $kn_o\lesssim D$ subsequently.
* For Lemma 12 use just entries during this interval. At entry on line $i$ every weight above $1.1a_i$ has hit with age $\gtrsim N_s/D$ by $1.44(1.1)^2>1.52$ and the clock speed. This fact persists for the contracting cap. Thus (45) there gives contraction at rate $.05$ up to the field error. Equations (46) to (48) there give the two strict mass improvements and upper delay from cap to hit $C_4D$ in large rank or $L_i+O(h)$ in intermediate rank. These estimates include contraction time. In the first range the omitted fraction is $\le e^{-.7\eta_oD}$ and the gain factor at most $d^C e^{CA_{\rm old}}$. In the second the bounds are $e^{-.9s_{\rm old}}$ and $k^C e^{C(h+A_{\rm old})}$. Only the sole possible leader incurs the cap cost.
* For Lemmas 13 and 14 use only the following scales. Here $\Delta$ is the reciprocal tolerance, $r_*$ the row exception count, $\lambda_*$ a fractional band and $u_{\rm age}$ a recent age.

| Range | Lower count | $\Delta$ | $r_*$ | $\lambda_*$ | $u_{\rm age}$ |
|---|---|---|---|---|---|
| Large | $N_s$ | $D^{-5}$ | $D^{24}$ | $D^{-4}$ | $D^5$ |
| Intermediate | $N_s$ | $h^{-6}$ | $D^{2.8}$ | $h^{-5}$ | $h^{10}$ |

Their inputs are the tests above, the independent continuum integrals and PROOF_WEIGHTS.md Lemma 9, a Gaussian rectangle bound independent of the order. The larger lower count in the large case improves every denominator. In intermediate rank the precise estimate is for scores $\ge D-D^{.3}$ and the ordinary error is $O(D^{.2})$. Positivity of the reciprocal on one of the more than $2r_*$ near winners in each column from PROOF_WEIGHTS.md Lemma 6 gives, while a first cap is missing,
$$
 a_i^2 x\le1.5D+O(\log D)\quad\text{or}\quad 1.5D+O(h), \tag{19}
$$
since $\Lambda_i\ge0$. Add $O(D^3/N_s)$ through hit. This improves the local clock before using the counts.

We detail the enclosure argument of PROOF_WEIGHTS.md Lemmas 15 and 16 on these scales. Remove at most $r_*$ leader columns. The winner and first arriving leader bound the first cap clock from opposite sides by (53) there with terminal reciprocal $O(D^2/N_s)$. In intermediate rank coarse timing and movement $O(h^8)$ through hit first qualify every arrival for precise timing, then give score $\ge D-Ch^9$. At most $\exp(O(h^9))$ rows per column meet this bound by the density and Markov's inequality since $H=o(h^9)$. Summing their own gains from cap by (46),(47) there gives, at any observed waiting time or hit $v$ with first cap $\tau_i$,
$$
 p_i(v)\le\exp(-D+4\beta a_i(v-\tau_i)+O(h^9)) . \tag{20}
$$
Include incoming masses. Thus even $p_i(v)\ge D^{-2}$ requires $v\ge\tau_i+L_i-O(h^9)$. Together with the upper delay this encloses $U(t)$ between (15) with shifts $\pm C\Delta$ off the exceptions, since $D^2h^9/N_s=o(\Delta)$. In large rank the delay movement is $o(\Delta)$ and the enclosing sets are $\chi_i\ge x\pm C\Delta$. Both limits of any hit satisfy the enclosure.

By (18) the band costs $O(\lambda_* h_t+r_*+D^{1.1})$ including simultaneous jumps. This proves the crossing count whenever reached. A halving requires movement $\gtrsim1/h$ at speed $O(D^2/h_v)$ before the halving from $v$, also on delayed arguments. This gives (16)'s count inequality. PROOF_WEIGHTS.md (60),(61) now apply directly. In detail the fractional square error on waiters is
$O(\lambda_*\log(1/\lambda_*)+\sqrt{D/h_t}+(D+J_*)/h_t)$
with $J_*=Dr_*$ or $hr_*$ respectively. Recent hits have count $O(\lambda_*h_t+D^2hu_{\rm age}+r_*+D^{1.1})$. Use the subset bound on the earlier outer set and the same arbitrary additions. Older shells of age $[v,2v)$ have weight $O(1/v)$ on a former waiting set of square sum $O(h_t+D^2hv)$. Their total including square multipliers is $O(h_t/u_{\rm age}+D^2h^2)$. Thus learned mass is $o(h_t)$, and the retained cuts leave at least $.7h_t$ in raw waiting squares. This improves the support tests by (8). Replacing $b_i$ by $a_i$ on waiters costs $O(D^2(1+H)/N_s)$ in integrated relative error in $dx$ for the common terms of (10). On a dyadic count block of scale $j$ there are $O(j)$ distinct waiters with bounded individual pole integrals, giving $O(D^3/j)$ with square multipliers. Summing proves (17).

The unweighted learned fractions are $O(\lambda_*+D^2hu_{\rm age}/N_s+1/u_{\rm age}+D^2h^2/N_s)$. Waiting poles in large rank lie in the cap band off exceptions if positive. In intermediate rank those at least $D^{-2}$ lie in the delayed band by (20). This gives the asserted rates for $m_b$, hence for $|l|$ by PROOF_WEIGHTS.md (20) with actual averaged errors $O(1/B)$, (26) there and $n_o\lesssim n_o(0)$.

In large rank (19) and the delay, or the enclosure and $\max\xi_i\le1.5D+O(\log D)$, exclude the clock limit $1.5D+C_0\log D$ above the crossing count. In intermediate rank use (19) while any cap is missing. Once all first caps have occurred, at most $O(D)$ further time above that count is possible, with movement $O(h^8)$. This excludes $1.5D+C_0h^{10}$. The ordinary limit is later by $B\le2Rk$. The initial interval without caps gives the lower bound on $x(s)$. The distance and sampling estimates of PROOF_WEIGHTS.md Lemma 21 use the curvature and list bounds only, as detailed in Lemma 5 below. At reset the norm cuts and settling initialize all tests. At each assignment first bound incoming masses on the left, then apply (7) with the injections and the distance jumps. The enclosure at the unchanged clock applies on both sides. All continuous tests improve strictly, so the first crossing is reached. $\square$

We will also use a large rank consequence on **every** leader through its cap or hit up to $s$. In PROOF_WEIGHTS.md (53a) replace scalar arguments on waiters by $a_i^2x/D^2$ using (9) and $|\partial_z f^2|\lesssim Dq^2$. Replace the weights by $a_i,a_i^2$ as for (17). Recent and deleted fractions with square multipliers cost $O(D^{-4}\log D)$, older ones $O(D^{-5}+D^2H^2/N_s)$. Apply the prefix square estimates to the scalar squares with arguments clamped at $1.8/D$, inactive on waiters. Thus the integrated centred error there is $O(D^{-3}\log D)$, also for raw squares. For raw squares the argument uses no leader and holds on every sample up to $s$. For scalar squares the argument replacement costs at most $O(D^2(1+H)/N_s)$ in the integral by (9), the derivative bound and the waiting square bound. The omitted leader costs $O(D^2/N_s)$. PROOF_WEIGHTS.md (54),(56) give reciprocal error $O(D^{-2})$ and transverse error $O(D^{-3})$ for each such row. This deduction uses only the first scale.

## 4. Change of comparison

Choose small $\zeta,\eta,\alpha>0$ and put
$$
 S_1=\lfloor\min(H^{3/2},\zeta D)\rfloor,\quad s_c=\eta S_1,\quad A_c=\alpha s_c,\quad
 H_*=c_0 S_1 H^2 . \tag{21}
$$
Take $2S_1<s_{\rm old}$, $100S_1<A_{\rm old}$ and $c_0$ sufficiently small. Keep the same clock, moments and assignments at $s$. Change the assignment exponent to $A_c$. Assign any old tail rows now within the new distance on their incoming masses. A new cap requires $u_i^2\ge1-\gamma$, where $0<\gamma<.01$ and $Rb_0\gamma<.02$. Keep the entry times of earlier caps. For the new caps (6), (8) and the paired derivative bound give a diagonal advantage over every transverse coordinate of at least
$$
 .9G(\sqrt{.9})-.02-.02-.1\delta-o(1)>.05 \tag{21a}
$$
while waiting, using the first four terms of the lower series in the proof of PROOF_WEIGHTS.md Lemma 12, (45). Thus the ratio of transverse norm to axial modulus has upper derivative at most $-.05$ times itself plus $Ce^{-2A_c}$. Earlier contracting caps on waiters retain the earlier advantage until they enter the smaller region in bounded time, by the age argument at their entry. In particular angular distance has bounded integral to hit and assignment takes $O_R(A_c+1)$ more time unless hit intervenes.

Restrict the background to scores $<s_c$. At elapsed times $jk^{-6}$ from $s$, starting at zero, round each pre-cut $b_i$ down to a multiple $\widetilde b_i$ of $k^{-6}$ and retain only labels satisfying
$$
 \sum_i \widetilde b_i q_i^2\ge.8\sum_i \widetilde b_i . \tag{22}
$$
Apply the same restrictions to sampled background rows. A removed row joins the tail and follows its original dynamics. Stop cutting and assigning at the last hit $t_f$.

**Lemma 5 (comparison estimates).** During learning test $t\le k^2$, $\lambda\le100/S_1$, $B\ge H_*$ after $s$, the moment tests of Lemma 2, $S\le2Rk$ and the mass and distance tests of Lemma 4 with $A=A_c$ from $s$. Use $n(t)=\inf_{s\le v\le t}B(v)$ including jump limits. On the new part bound the individual background rates $R_i$ and the errors of (7) by
$$
 F(t)=K s_c/n(t)+F(s-)\exp(-.001(t-s)) \tag{23}
$$
with a common integral allowance one for the entire proof. Subject to the two mass budgets the moment, support, rate and distance estimates improve strictly, and
$$
 B\ge4H_*,\quad L_q\ge.79B\ \text{on retained labels},\qquad
 |V_i/u_i|+|V|+|u\cdot\nabla V|+|f_i|+|f_o|+|f_i^p|\lesssim 1/B . \tag{24}
$$
The field bounds hold on arbitrary unit tests. The estimates on $\sup|l|$ of Lemma 4 persist.

**Proof.** By (12) the first assertion of (24) follows from the clock limit, automatically if $B>k^{1/4}$. Also $H_*/S_1^2\to\infty$ and $\lambda(s)<1/S_1$. By forward comparison $B\lesssim n$ after the switch. Thus (23) costs $O(100K\eta)+o(1)$ in integral. In (7) use actual assigned masses, so (6) and the distance tests give pole error $-2V(e_i)+O(k^C e^{-A_c/2})$, also using the first term alone on empty poles. By (9), $m_b\lesssim B(s)/k$, at most $O(D^{-.03})$ in intermediate rank and smaller than any inverse power of $D$ in large rank. For the relaxation estimate in both ranges keep the weighted error
$$
 E_f=\sum_i(b_i|f_i|+p_i|f_i^p|)+kn_o|f_o|.
$$
In PROOF_WEIGHTS.md (20) replace $F$ by $E_f/k$ up to a constant. Indeed the errors in $d_i'/2$ are $b_i f_i+p_i f_i^p$, the error in $l'/4$ is minus their sum minus $kn_o f_o$, and taking either set of parts in the first inequality costs at most $C E_f$ before division by $k$, including the derivative of $kn_o$. By (24) the background teacher sum is $O(1)$. Also $V(e_i)\le\beta b_i$ and $kn_o\lesssim D$ by (9),(16). Hence
$$
 E_f/k\lesssim (1+B(s)+D)/k+k^C e^{-A_c/2}.
$$
The two convolutions from reset with the old bounds through $s$ and negligible jumps therefore preserve the asserted rates for $|l|$.

We justify the deletions and (24) together. Subtracting the half moment log rates from (6) under the integral test gives
$$
 z_i^2\asymp b_i q_i^2,\qquad z_j^2\asymp c_o q_j^2\quad(j>k) \tag{25}
$$
on the surviving continuum, allowing cumulative log jumps. The score restriction costs $O(e^{-.8s_c})$ relatively in each moment and $O(k e^{-.8s_c})$ in mass by Gaussian integration since $s_c/H$ can be made sufficiently large. Start separate counters for (22). On the pre-cut comparison the sum of rounded weights is at least $H_*/2$. For each fixed vector the probability of failing (22) is at most $e^{.8a\sum \widetilde b_i}\prod_i(1+2a\widetilde b_i)^{-1/2}\le e^{-c_R H_*}$ for sufficiently small fixed $a>0$, since $\max \widetilde b_i\le2R$. The deletion integral is bounded by the integral over the original Gaussian labels for each realized vector. By (25) and fourth moments the relative loss in each coordinate is $\le C e^{-c_R H_*/2}$. Over $1+k^8$ cuts the total mass and each cumulative log loss are $\le k^{-1000}e^{-20A_c}$. This proves the bounds inductively using pre-cut values first, then (12) with the jumps. Between cuts the speeds of $b_i$ are bounded, the teacher square sum is $\le2k$, and the losses and rounding cost $o(1)$ in the lower test. This gives $.79B$.

By PROOF_WEIGHTS.md (24) with the log losses, $n_o\lesssim n_o(0) B_g^{1/\nu}$, so $kn_o/B=o(1)$ since $k^{-C}\le B_g\le B/k$ and $n_o(0)=o(1)$. Also $Dc_o=O(1)$ by settling and (9). The retained squared radii lie between $cB$ and $Ck$ by (25) and the norm cuts. The maximum direction square $Q_b$ is $O(s_c/B)$, with $1/Q_b\gtrsim H^2$. The sign tail $Ck e^{-c/Q_b}$ of PROOF_WEIGHTS.md (13) is negligible against any fixed power of $k$. The mixed moments there are bounded by integrating $z_i^2 z_j^2/r_z$, at cost $C b_i b_j/B$ with the complement convention. In a squared coordinate average the fourth sum of teacher coordinates costs $C\sum b_i^2/B^2$ by sixth moments. This proves (24), and the individual errors are $O(s_c/B)$, closing (23) by large $K$ then small $\eta$. In particular the actual averaged and pole errors integrate to $O(\lambda)$ up to negligible terms.

Here and below background sampling is uniform in the whole deterministic family of reference histories. We give details of the extension of PROOF_WEIGHTS.md Lemma 21. For diffuse rows on relative segments of size $k^{-10}$ the absolute upper bound needed on the positive curvature of $-|z|^2\mathcal H(\widehat z)$ is
$$
 G_0=C(|l|+\max_i(d_i)_-+\max_i(Z_i)_++F),\qquad \int G_0\lesssim1+H . \tag{26}
$$
The quadratic is exact, higher teacher terms use $J_4''(v)=O(v^2)$ near zero and the square bound. Drop the favourable projected ambient Hessian of $-V$ and use (24) for the other terms as in PROOF_POLY.md (8). Use $M^{-10}$ on the first part with the old envelope. Here and in (27), $A$ denotes the active assignment exponent. For sampling allow also a final interval with polynomial density bounds and a global upper curvature of integral $O(1+H)$.

Fix an old list of restrictions and a rounded grid list. Their joint log count is at most $\log(k!)$ or $k\exp(O(h^{27}))$ for the old choice, plus $O(k^9\log k)$ for the grids. Take deterministic nonnegative pole histories of polynomial total variation as provided by (7) and the budgets. On a common list and common interval the continuum row distance $J_F$ in label $L^2$ satisfies PROOF_WEIGHTS.md (69a),
$$
 (J_F^2)'/2\le G_0 J_F^2+C(\sqrt k J_F^3+J_F^4)+C\sqrt k J_F\sum|\Delta p_i|. \tag{26a}
$$
Common cuts decrease the square. Up to $M^{-110}$ in this distance and individual relative errors the nonlinear coefficient integrates to $o(1)$ through $2k^{100}$. Division with regularization at zero and the individual row inequality with forcing $M^C(J_F+\sum|\Delta p_i|)$ bound both errors by a polynomial times initial discrepancy plus a polynomial times integrated forcing difference, using the polynomial lower radii. Mesh switch time, endpoint, time cells and forcing values at $e^{-.3D}$. Match the old interval first, paying polynomial speed on any unmatched fragment, then align by elapsed time from the switch. Record which cuts have occurred, including both limits. On full cells total variation times spacing plus rounding bounds the integrated difference, and on partial cells bounded speed and forces suffice. This gives interpolation error $M^C e^{-.3D}$ for both outputs. For joint interpolation $M=d$ is allowed in large rank. The log count besides lists is $\le M^C e^{.3D}$. For a fixed representative, bounded differences as in PROOF_WEIGHTS.md Lemma 7, with zero contributions on exclusions, gives negative log failure $\gtrsim e^{.6D}/M^C$ at tolerance $e^{-D/5}/4$. The union proves sampling error $\le e^{-D/5}$ also on histories selected by the sample.

For the actual distance use powers of $k$ after $s$. If $M_u$ is unassigned tail mass, the field discrepancy $\mathcal E$ in value and spherical gradient is $\lesssim\sqrt k J_0+M_u+e^{-D/5}$ by bounded feature derivatives and the mass bounds, using the mean of the sampled output. For assigned rows the radial and angular upper terms per squared distance in the half derivative are, up to $O(F+k e^{-A/2})$,
$$
 l-d_i+\delta(a_i-p_i),\qquad d_i+\max_j(d_j)_--b_0(a_i-p_i). \tag{26b}
$$
These are PROOF_WEIGHTS.md (70). Their sum and the angular term alone are bounded above by (26) with the small chord error since $d_i-b_0(a_i-p_i)=Z_i+(\delta-b_0)(a_i-p_i)$. Combine the diffuse output derivatives with the assigned angular derivatives. The discrepancy pairing gives their negative squared norm plus that norm times $O(k^{1/4}J_0^{3/2}+J_0^2+M_u+e^{-D/5})$ by PROOF.md (16) and PROOF_WEIGHTS.md (70a). The radial discrepancy costs $O(\mathcal E J_0^2)$. Completing the square gives
$$
 (J_0^2)'\le C(G_0+k e^{-A/2})J_0^2+
 C(e^{-2D/5}+M_u^2+\sqrt k J_0^3+J_0^4). \tag{27}
$$
Assignments add at most $e^{-2A}$ times injected mass and deletions decrease the square. Old errors fit by scale separation. Integrating gives $J_0\le k^C e^{-6A}$, $\mathcal E\le e^{-5A}$. The angular bound with this forcing from chord $e^{-A}$ and the individual absolute inequality on unscaled background rows with polynomial lower radius strictly improve the two individual tests. The same calculation before $s$ uses $M$ in the polynomial bounds and the start errors. $\square$

## 5. Real directions and deadlines

For every sample, including one later deleted, use factors $\lambda_i=b_i$ on teachers. Off the span use $c_o$ if $d\le2k$, otherwise the block factor $n_o(t)/n_o(0)$. These and their inverses cost only powers of $k$. Indeed for $d>2k$ start PROOF_WEIGHTS.md (24) at mass entry in Lemma 7 there. Then $n_o\asymp1$ at entry since moments are comparable to $k/d$. The geometric mean stays bounded above and ends comparable to one at reset. Dividing numerator and denominator by the final geometric factor gives $n_o(0)\gtrsim1/(1+t_b)$, since the integrated averaged error from entry is bounded by the start estimates. Otherwise use the polynomial lower bound of (26) there and (9).

**Lemma 6 (lift).** Use the actual direction $u$ and the deterministic reset norm to define
$$
 Z(0)=|z^*|,\qquad y_i(0)=Z(0)u_i(0)/\sqrt{\lambda_i(0)},\qquad
 u_i=\sqrt{\lambda_i}y_i/Z,\quad Z^2=\sum_{\rm all}\lambda_i y_i^2 . \tag{28}
$$
The complement uses the actual projection also in the block convention. Up to the cutoff described below,
$$
 y_i'=[(a_i-p_i)G(u_i)-V_i/u_i-f_i]y_i+\zeta_i,\qquad
 |\zeta|\le k^C\mathcal E |y|,\quad
 Z^2\gtrsim L_q,\quad Z_o^2\lesssim c_o(d-k+D)+e^{-A_c}, \tag{29}
$$
where $Z_o^2$ is the complement contribution and the teacher term is omitted off span. At a cut multiply by $\sqrt{\lambda_i^-/\lambda_i^+}$, leaving $Z$ unchanged.

**Proof.** Set $B_i^{\rm ang}=-d_i+(a_i-p_i)G(u_i)-V_i/u_i$ with the complement convention. Take $Z'/Z=l+\sum_{\rm all}u_i^2 B_i^{\rm ang}$. Undoing tangent projection and subtracting the half moment log rate gives (29). The forcing is the tangent discrepancy multiplied by $Z/\sqrt{\lambda_i}$. The initial additive error on each teacher is $O(|z^*|e^{-.4\eta_oD}/\sqrt{b_i(0)})$ and on the block $O(|z^*|e^{-.4\eta_oD})$ in norm. Thus PROOF_WEIGHTS.md (28),(29) still apply with negligible cut and direction errors.

Stop unnormalized estimates at $|y|=k^{L_{\rm cut}}$ with a large fixed exponent, allowing a jump across this level. The forcing before cutoff is $\le e^{-1.8A_c}$. The diagonal rates are bounded below by $-C(1/B+\max(Z_i)_+)$ with bounded integral by (9). Thus $|y_i|\gtrsim|q_i|$ up to additive $e^{-A_c}$, giving the norm bound by the teacher norm cut and polynomial lower moments. The upper complement rates and initial complement cut give (29), in particular $Z_o^2=o(B)$ and $Z_o^2=O(D)$ after $s$. The teacher lift before cutoff agrees with the old convention because $Z$ has the same equation.

For any teacher coordinate on excursions $|y_i|\le2|q_i|$, the adverse pole term has integral $O(\sup q_i^2/L_q)$ by (9). Consequently the lower factor can be taken as $1-O(\sup q_i^2/L_q+\lambda+\varepsilon_b)$ up to additive $e^{-A_c}$, where $\varepsilon_b=k^{-1/2}$ or $D^2/k$ respectively from settling. Use this only where the loss is small, integrating from reset or the last equality. The same argument applies to transverse coordinates using a transverse lower sum alone. For upper comparisons add $e^{-A_c}$ to the modulus, absorb forcing into a negligible linear rate and use $G(u_i)\le b_0u_i^2$. In particular if $s_i\int dt/L_q$ is sufficiently small, the modulus stays within a fixed multiple of $|q_i|+e^{-.9A_c}$ by integration of the inverse square.

After cutoff $\widehat y_i=|y_i|/|y|$ satisfies
$$
 \widehat y_i'\le C(1/B+\max(Z_j)_++k^C\mathcal E)\widehat y_i+
 k^{C_1}\widehat y_i^3+k^C\mathcal E \tag{29a}
$$
by the lower diagonal bound and $u_i^2\le k^{C_1}\widehat y_i^2$, independently of $L_{\rm cut}$. The complement block needs no cubic. Choose $L_{\rm cut}$ large enough that any modulus $\le k^{21}$ at cutoff stays at direction square $\le k^{-20}$ thereafter. Indeed stop the normalized modulus at a large multiple of $k^{21-L_{\rm cut}}+e^{-A_c}$, where the cubic coefficient times its square has negligible integral. The log jumps cost $o(1)$. Increase the exponent also for the polynomial complement bound. Thus if only a waiting leader can be large it must have capped by cutoff. $\square$

For later use put $U_i=u_i^2$. On entries with lift modulus bounded below by a positive constant, (29) yields
$$
 (3/y_i^2)'=-\alpha_i(6G(u_i)/U_i)/Z^2+O(1/B)(3/y_i^2)+O(k^{-100}),\qquad
 (\log|y_i|)'\ge .9 U_i/6-C/B-O(k^{-100})\quad\text{while waiting}. \tag{30}
$$
Negligible inverse powers here and below can be increased by choosing $P$. The mass identities from (4),(6),(28) are
$$
 \begin{aligned}
 (\log(\sqrt{r_z}/Z))'&=C(u)+O(\mathcal E),\\
 \log(r_z(t)/r_z(0))&\le C(1+H)+4\int_0^t\sum_i(a_i-p_i)_+J_4(u_i).
 \end{aligned} \tag{31}
$$
The first uses the actual mass and holds before cutoff. The second uses (9) and holds throughout learning. From any waiting cap the log gain through a waiting endpoint or hit is $4\beta a_i$ times duration up to $O(1+H)$, by (10), waiting pole growth, (6) and contraction, **including** the time before assignment. On an interval of polynomial length in $D$ the integrated common and single-line errors here cost $O(1+\log D)$ by Lemma 3.

**Lemma 7 (counts and comparison rows).** Fix small $\delta_0,\delta_1>0$, a small tolerance $\varepsilon$ and a large constant $R_{\rm test}$. Put $\mathcal J_q=\{i:s_i\ge s_c\}$, $N_q=\sum_{\mathcal J_q}\lfloor s_i\rfloor$. For integer levels $s_c/3\le v\le(1+2\delta_0)D$ call a row bad at $v$ if somewhere from reset $B\ge R_{\rm test} v$ and $|L_q/B-1|>\varepsilon$. Set aside the rows bad at $\lfloor D/5\rfloor$ as exceptional. On each other row put
$$
 w=\max(\lceil s_c/2\rceil,N_q,1+\text{largest bad level}), \tag{31a}
$$
using zero if none. With probability $1-o(1)$, simultaneously on the histories in use,
$$
 \begin{gathered}
 \sum_{\mathcal J_q}s_i\le(1+\delta_0)D,\quad
 \#\{N_q\ge v\}\le m e^{-(1-\delta_0)v},\quad
 \#\{\text{exceptional rows}\}\le k^{20},\\
 \#\{\text{nonexceptional tail rows of level }w\}\le m e^{-(1-2\delta_0)w}.
 \end{gathered} \tag{32}
$$
For each column $i$ and integer $s_c\le j\le(1-\delta_1)D$ there are $\ge m\exp(-j-O(H))$ rows with $s_i\in[j,j+1]$, all other scores $\le10H$ and $|\sum_{\ell\ne i} b_\ell q_\ell^2/B-1|\le\varepsilon$ throughout.

**Proof.** For $\delta_*=\delta_0$ or $\delta_0/2$ the exponential moment of $N_q$ at $1-\delta_*/3$ is at most $(1+C_{\delta_*} e^{-\delta_*s_c/3})^k\le2$. Apply Markov's inequality to counts, summing geometric errors, and union over rows at the upper limit. Restore floors using $|\mathcal J_q|\le N_q/(s_c-1)$.

Mesh weights in $[0,2R]$ at $k^{-6}$. At a fixed vector with $B\ge R_{\rm test} v/2$ the half-tolerance failure probability is $\le2e^{-c_{\varepsilon,R}R_{\rm test} v/2}$ by the weighted square exponential moment. The probability of $j'$ or more failures is bounded by $(2em e^{-c_{\varepsilon,R}R_{\rm test} v/2}/j')^{j'}$. With $j'=\lceil m e^{-6v}\rceil+k^3$ this beats the log mesh cost $O_R(k\log k)$ and the level union. A time net of $O(k^8)$ points suffices on any path by bounded speeds, tiny jumps and the norm cut. At $\lfloor D/5\rfloor$ this leaves at most $k^{20}$ rows. Below $D/5+2$ the additive polynomial and net factor fit (32) since $s_c/H$ is sufficiently large. Above it only the score count is needed by nesting. A tail row with no large score must have failed (22) at $B\ge H_*$, giving a bad level above the artificial floor or an exception.

The bin mean with the other score restrictions is $\gtrsim m e^{-j}/\sqrt D$ by independence. On a fixed mesh vector of sum $\ge H_*/2$, bin membership and transverse half-tolerance failure have joint probability $\lesssim e^{-j-cH_*}$ by omitting $i$, whose missing mean is bounded. Use the same binomial argument with $\lceil m e^{-j-c'H_*}\rceil+k^3$, $0<c'<c$, and the path net. Together with binomial lower tails the unions fit since $H_*\gg H$ and $D-j\ge\delta_1D$ for large $P$. This argument works even for $B\ll j$. $\square$

**Lemma 8 (deadlines).** Write $C_i(t)=\int_0^t\alpha_i\,d\lambda$ even beyond hit. For any fixed sufficiently small $\epsilon_1>0$, with the tolerances chosen below, if $i$ waits through $t\ge v$ and $j$ is a bin of Lemma 7, then
$$
 C_i(v)>(1+\epsilon_1)3/(2j)\quad\Longrightarrow\quad
 4\beta a_i(t-v)\le j+C_R(H+1/\rho_1+A_c+A_{\rm old}{\bf1}_{j+1\ge s_{\rm old}}), \tag{33}
$$
where $\rho_1$ is a small fixed square threshold.

**Proof.** On the comparison rows the transverse sum supplies a coarse norm lower bound. On transverse lower excursions the adverse pole cost is $O(H/H_*)$ and the upper cubic cost is $O(H\lambda)$ by Lemma 6. Thus $Z_{-i}^2=Z^2-b_i y_i^2$ is arbitrarily close to $B$ relatively by small $\varepsilon$ and sufficiently small $H/S_1$. Until first $U_i=\rho_1$, $Z^2\le Z_{-i}^2/(1-\rho_1)$. Integrate (30) with $6G/U_i\ge1$ and linear integral $o(1)$, including negligible log jumps. A missing crossing implies $C_i(v)\le(1+\epsilon_1)3/(2j)$. A row still in the background cannot reach this square. No transverse assignment or cutoff can intervene.

Write $B_{\rm entry}$ for $B$ at the square crossing. From the crossing $b_i y_i^2\gtrsim\rho_1 B_{\rm entry}$ until cap by (8),(29), and forward comparison gives $Z^2\le Z_{-i}^2/\gamma\lesssim B_{\rm entry}$ before cap. Hence the negative term in (30) forces cap in $O_R(1/\rho_1)$ time by the integrating factor. The transverse fourth sum integrates to $O_R(H\lambda+1/\rho_1)$ and $\int U_i\lesssim H+1$ by the second inequality of (30) and the polynomial norm at cap. Equation (31) gives mass $\ge m^{-1}\exp(-C_R(H+1/\rho_1))$ there. Sum the masses after contraction using the full gain from cap. If time suffices for assignment, $2R\ge p_i(t)\ge\exp(-j-O_R(H+1/\rho_1)+4\beta a_i(t-v))$. Otherwise pay the travel and assignment duration directly. Only a bin touching the old cut can require the old assignment time because all transverse entries are smaller. This proves (33), including caps straddling $s$. $\square$

While waiting $C_i'\ge.7/B$. At $\lambda=4/S_1$ take $j=S_1$ in (33). This leaves $O_R(S_1)$ ordinary time, costing $O_R(S_1/H_*)=o(1/S_1)$ in $\lambda$. Thus the clock limit cannot occur with missing hits, nor can $k^2$ since $B\le2Rk$. From a first $B\le R_{\rm test} w$ there remain $O_{R,R_{\rm test}}(\sqrt w)$ time units. Indeed $w\gtrsim H_*\gg S_1^2$ there, so $j=\lceil\sqrt w\rceil$ is available below the old cut. Forward comparison gives the threshold in $O(w/j)$ time and (33) gives the rest.

Fix a small $b>0$. On a tested history ending at or after $s$ let $T$ be its endpoint truncated at the first $B\le bD^2$ from $s$, including the crossing. At $\lambda=4/D$ use $j=\lfloor .8D\rfloor$ to leave $O_R(D)$ time. By (9) and the tiny jumps,
$$
 B\gtrsim bD^2,\qquad x\le C(b)D,\qquad T-s\lesssim_b B(s)/D\le D^{52}
 \quad\text{through }T . \tag{34}
$$
From an actual small crossing use $j=\lceil\sqrt b D\rceil$ and $B\lesssim bD^2$ forward. The remaining duration is at most
$$
 C_R\sqrt b D+C_R(H+1/\rho_1+A_c+A_{\rm old}), \tag{35}
$$
with leading constant independent of $b$. All these duration estimates apply up to the available endpoint.

## 6. Revealing large scores and estimating old moments

Use the scales
$$
 n_0=D^{2.72},\quad n_1=D^{3.008},\quad r=D^{1.998},\quad
 \Delta_t=D^{.9995},\quad E=D^{1.002},\quad L_a=D^{1.3}. \tag{36}
$$
In large rank let $u_*$ denote the first time from $s$ with $B\le n_1$, truncated at $T$. In intermediate rank put $u_*=s$. In this and subsequent sections, bounds through a lower scale include its first crossing, with negligible jump errors. In large rank let $I$ be the first $\lceil D^{51}\rceil$ columns of the decreasing $\chi_i$ order. In intermediate rank take all columns. Call a row fine if it has a score $\ge D-D^{.56}$ in $I$.

**Lemma 9 (conditional estimates).** In large rank $I$ contains all waiters at $s$ and all hits within $D^{10}$ before $s$. Throughout $I$, $M_i=D+O(\log D)$ in large rank. In both ranges $\log |I|\le D^{o(1)}$. On fine rows all other scores in $I$ are $O(D^{.56})$. For fixed small $c>0$ the specifications of entries $\ge cD$ in $I$ by location and integer bin $j_i$ satisfy
$$
 \#\{\text{rows in a specification}\}\le\exp(D-\sum j_i+O_c(D^{.1})),\qquad
 \sum_{\rm specified}s_i\le D+O_c(D^{.1}). \tag{37}
$$

For the estimates below reveal every position with score $>.95D$ and its value, including absence marks elsewhere. Prescribe from this revelation alone a family of tests, counting the set, the bounded weights, the functions and their arguments jointly. For log family size $O(D^{.135}+\log D+H)$ we have on every sample, for each such test on a set of size $j$,
$$
 \left|\sum_i w_i'(\phi_i-\mathbb E\phi_i)\right|\lesssim\sqrt{Dj}+D,\qquad
 \sum_{\text{any }z\text{ entries}}q_i^2\lesssim z\log(\exp(1)j/z)+D . \tag{38}
$$
The subset is taken inside the set. Tests $\phi_i$ are $q_i^2$, $q_i^4{\bf1}_{q_i^2\le4D}/D$ and truncated scalar squares with prescribed arguments. Expectations refer to the unconditioned normal with the displayed test fixed. For fine rows on families of log size $O(D^{.135}+\log D+\log|I|)$ replace $D$ under the square root by $D^{.56}$.

More generally for $a$ selected rows, coefficients $w_i'$ common to them with $|w_i'|\le A_0'$, $\sum|w_i'|\le m'B$, the mean of the absolute centred sums divided by $B$ is bounded by
$$
 C\left(\sqrt{A_0'm'J_r/B}+A_0'J_r/B+
 m'\sqrt{K_r/a}+m'K_r/a+D/B+D^{-28}\right). \tag{39}
$$
Use bounded $A_0',m'$, $J_r=CD$ or $CD^{.56}$ on fine rows, $K_r=C(\log D+\log |I|)$ on $I$ and $C(\log D+H)$ outside. Scalar arguments can be arbitrary in the scalar domain per column, common across rows. Use the two column costs on the respective domains separately. A single term per row can be omitted. All assertions hold simultaneously with probability $1-o(1)$ for the families used below.

**Proof.** The large clock moves by $O(D^{-38})$ in the preceding $D^{10}$ time units by (16). The all-row estimate following Lemma 4, the winner comparison and the upper delay put the stated columns in $\{\chi_i\ge x(s)-O(D^{-2})\}$. By (18) and the old enclosure this has $O(D^{50})$ members. On the first $2D^{51}$ deterministic lightest columns all maxima are $\le D+(C/2)\log D$ with high probability by the density. A heavier column with maximum above $D+C\log D$ has all these statistics ahead of it by monotonicity of (14). This proves the assertions on $I$.

With high probability the revelation determines the maxima and $I$ and no row has two marks. Conditional on the revelation alone, the remaining entries are independent normals restricted to score $\le.95D$. Impose all other events by intersection afterwards. The mean shifts for the tests are exponentially small even summed over $k$ for large $P$. The number of fine rows is $\le\exp(CD^{.56})$ by a binomial upper tail per column, valid simultaneously on all columns, and multiplication by $|I|$. A union gives the other score bound on $I$. By (32) each specification has bounded size for $s_c<cD$. The number of choices has logarithm $O_c(\log D+\log|I|)$. Simultaneously over all columns the marked count in bin $j$ is at most $\exp((D-j)_++O(\log D))$ by a binomial upper tail with polynomial slack. On $I$ the excess over $D$ is $O(\log D+h)$ with $h$ used only in intermediate rank. Use this trial count for one marked entry, $m$ trials otherwise, splitting a straddling bin by mark status. Multiply by $\prod C e^{-j_i}$ for the unrevealed entries and apply conditional Markov with slack $\exp(CD^{.1})$. This proves (37), including the sum bound by integrality.

Omitting marks, the centred log moment generating function of each test is $\le C\lambda'^2$ for small $|\lambda'|$ by domination by $C(1+q_i^2)$. Exponential moments, the row counts and the subset union prove (38), restoring a mark for $O(D)$. For (39) take a rectangle of $a$ rows and $z$ columns and arbitrary row signs. The signed sum has log moment $\le Caz\lambda'^2$. Mesh scalar arguments at $D^{-30}$. The log cost of choices, signs and meshes is bounded by $T_0=aJ_r+zK_r$. Exponential Markov and summation over sizes give a simultaneous bound $C(\sqrt{azT_0}+T_0)$. Integrate positive and negative coefficient layers separately. Their integrated sizes are at most $m'B$ in sum and integrated square roots at most $C\sqrt{A_0'm'B}$. Divide by $aB$ and restore or omit a position for $O(D/B)$. The mesh error follows from the scalar derivative. In particular the column selection cost $m'\sqrt{K_r/a}$ depends on the total absolute weight. A small maximum alone gives no reduction in that term. $\square$

**Lemma 10 (age kernel).** For $0\le v<t$ define
$$
 K_t(v)=\frac{\mathcal R(t)}{2\theta\int_v^t\mathcal R}. \tag{39a}
$$
At diverging age $a=t-\sigma_i$ through $T$,
$$
 b_i(t)=(1+o(1))K_t(\sigma_i). \tag{40}
$$
The relative error is $O_b(D^{-.024})$ for $a\ge L_a$, and $O_b(D^{-1})$ in large rank for $a\ge D^{10}$. In large rank also
$$
 \mathcal R(v)/\mathcal R(t)=1+o(1)\qquad(s\le v\le t\le T). \tag{41}
$$

**Proof.** The pole equation for $a_i-p_i$ after hit has damping $2gp_i\ge.2g$ and forcing bounded by $C(|l|+b_i+|f_i^p|)$ apart from the small jumps. Thus the absolute error is $O((1+a)^{-1}+\sup|l|+1/\inf B)$ with negligible injection costs. From (11), up to a relative $O_b(1/D)$ by (24),(34) and cumulative log jumps, $b_i(t)$ equals
$$
 \frac{p_i(t)^{1/g}\mathcal R(t)}
 {\mathcal R(\sigma_i)/w_i(\sigma_i)+2\theta\int_{\sigma_i}^t\mathcal R(v)p_i(v)^{1/g}\,dv}. \tag{41a}
$$
Here $w_i=b_i p_i^{-1/g}$ as in (11). The integral without pole factors is $\gtrsim a\mathcal R(t)$. Replacing pole factors in the denominator by $a_i^{1/g}$ and dropping the initial term costs relatively $O(a^{-.6}\log(2+a))$ by Lemma 3 and the initial face. The factors cancel to the stated precision by Lemmas 4 and 5.

In large rank only $O(D^{125})$ moments at $s$ exceed $D^{-75}$. The others have diverging age by (8) and bounded log speed with negligible losses. On them $p_i=a_i+o(1)$ and $\int_s^T b_i\lesssim D^{-75}D^{52}$. Their log ratios thus equal $\log(\mathcal R(v)/\mathcal R(t))+o(1)$ by (11). The exceptions each cost $O(\log D)$ by (13) and Lemma 3. Since $\int_s^T n_o=o(1)$ by (16),(34), geometric averaging in (9) yields $(\nu/\theta-1)\log(\mathcal R(v)/\mathcal R(t))=o(1)$. $\square$

For later layer integrals note that for $v_*\le t-L_a$ and $\ell=1,2$,
$$
 k K_t(0)^\ell+\int_0^{v_*}h_v\,d(K_t(v)^\ell)\lesssim B(t). \tag{42}
$$
The coefficient on line $i$ is $K_t(\min(\sigma_i,v_*))^\ell$. For early hits use (40). For later hits the clipped denominator includes the integral from hit and dominates the initial term in (11) up to constants, using the unit before hit if available after $v_*$, otherwise the unit following hit. For waiters use (8) and $K_t(v_*)\lesssim1/(t-v_*)$.

**Lemma 11 (centred sums outside the order).** For $s\le t\le T$ consider centred sums with weights $b_i^\ell$, $\ell=1,2$, in (38), including scalar squares at $C_i(t)$ or frozen at $s$. On $I$ use (39). On its complement in large rank the corresponding worst average divided by $B$ is bounded by
$$
 O_b\left(D^{-3}+D^{-1}(\sqrt{D/a}+D/a)+
 \sqrt{D^{-12}J_r/B}+D^{-11}J_r/B+D/B+D^{-28}\right). \tag{43}
$$

**Proof.** All these outside columns hit by $v_0=s-D^{10}$. Use the layers in (42) restricted to the complement of $I$, clipped at $v_0$. For scalar squares prescribe the revealed parameter $z_{\chi,i}=\min(1.8/D,a_i^2\chi_i/D^2)$. On each old layer compare $U(v)\setminus I$ with its enclosing prefix minus $I$. By (38) and the old band and subset estimates the error relative to $h_v\gtrsim D^{50}$ is $O(D^{-4}\log D+D^{-25}+\sqrt{D/h_v})$ on every row. Use the full enclosing prefix for deletions and $4D$ per arbitrary addition. The baseline uses (38) directly. By (42) these kernel sums have normalized centred errors $O(D^{-3})$, also for raw squares. By the large all-row refinement, the delay, (9) and the local learned integral,
$$
 |C_i(t)-z_{\chi,i}|\lesssim D^{-4}+D^{-10}\log D/n(t). \tag{43a}
$$
Indeed the old cap and hit clocks differ by $O(D^3/N_s)$, and after $s$ the moment is $O(D^{-10})$ by (9). Clamping is inactive on these old hit clocks. The derivative $CD q_i^2$ and the raw sum give cost $O(D^{-3})$, also for the frozen value. Finally the actual age expansion error in (40) is a signed coefficient remainder of maximum $O_b(D^{-11})$ and absolute sum $O_b(B/D)$. Apply (39) with $K_r=C(H+\log D)$ to this remainder, giving (43). $\square$

The estimates for worst averages apply after integration by bounding the average on a selected set by the integral of the pointwise worst average. One can extend nonnegative error tests to the whole available interval. Discarding the largest $a$ integrated errors thus suffices, even for rows stopped at different times. At both ends of each successive halving of $n$, including the final endpoint, use (39),(43) on raw squares with $a=r$. Outside $O(r\log D)$ rows $L_q\asymp B$ on $[s,T]$, by (9) forward from the earlier endpoint for the upper bound and towards the later endpoint for the lower bound. On this set, after discarding $O(r)$ more rows,
$$
 \int_{x(s)}^{x(T)} |L_q/B-1|\,dx=O_b(D^{.51}). \tag{44}
$$
Indeed the row term is $O_b(D^{.5})$ and the inside column term $D^{.001+o(1)}$. Through $s$ the raw integral is $O(D^{-2})$ in large rank by Lemma 4's refinement, and $O(D^{.03})$ outside $O(r)$ rows in intermediate rank by (39) with $D\sqrt{D/N_s}=D^{.02}$.

## 7. Precision of cap times

We first work through $n\ge n_0$. On a waiter by (9),(10) and Lemma 3,
$$
 |D^2 C_i-a_i^2x|\lesssim D^2((1+H)/B(s)+(1+\log D)/n) \quad(t\ge s). \tag{45}
$$
For earlier times use the first term. By (33) at a bin just below $D$ by a small fixed fraction, the clock can move only $O(D^3/n_0)$ after the comparison threshold while still waiting. Consequently $a_i^2x\le(1.5+\varepsilon')D$ for any required fixed small $\varepsilon'$ by choosing the bin and tolerances appropriately. Before $s$ use (19) plus delay. The absolute learned remainder in $D^2 C_i$ satisfies the same error bound by (9) and Lemma 3. Thus $|C_i|\le1.7/D$.

On the comparable rows satisfying (44), all scores $\le.95D$ have
$$
 |y_i|\le C(|q_i|+e^{-.9A_c}) \tag{46}
$$
before cutoff on this part. In fact the excursion lower loss is $O(D/n+1/D+\varepsilon_b)$ by (29). Stop at a large multiple in (46), so $U_i=O(D/B)$. Integrating (30), or the upper modulus equation with a tiny additive allowance at zero, gives fractional inverse loss bounded by
$$
 (1+o(1))\frac{(|q_i|+e^{-.9A_c})^2}{3D^2}
 \int_0^x(\alpha_i)_+ B/L_q\,dx . \tag{46a}
$$
By (17),(44),(45) and comparability the integral is at most $1.53D$ even on learned axes, and $1.53(1.9)/3<.97$. This proves (46). A waiting leader before cap has $Z^2\lesssim B/\gamma$ by its transverse bounds. Hence $\int_s^t U_i\lesssim\log D$ until cap or hit by (30), since $B\le D^{O(1)}$ there. Equations (30),(31) and contraction give upper delay $C_4D$ increasing $C_4$ if needed.

When rows are discarded, exclude their actual assignment destinations for implications from hits, and their leader columns and winner columns for first cap timing. Each costs at most one column per row. Use the first **nondiscarded** pre-hit cap $\tau_i$, including earlier ones, with infinity if absent. Off these column exceptions a hit requires such a cap and the winner is available. The final discarded rows and columns number $O(r\log^C D)=o(D^2)$. Temporary larger discards in the next two lemmas apply only to the estimates specified there.

**Lemma 12 (preliminary timing).** Let $\overline C=\int C(w)d\mu/\int d\mu$, $Y=y\exp\int_0^t\overline C$, $Z_Y=Z\exp\int_0^t\overline C$, $P_j=3D^2/Y_j^2$. For leaders on lines waiting at $s$, through own cap or hit and $n\ge n_0$,
$$
 H_0(a_j^2x/D^2)P_j=\xi(q_j)-t_j(x)+\text{error}. \tag{47}
$$
Ordinary error is $O(D^{.16})$ outside $O(r\log^C D)$ rows. Fine error is $O(D^{-.07})$ outside $O(D^{2.65})$ rows. Include the old history in intermediate rank even for lines already hit. In large rank use the all-row refinement through $s$. At the first nondiscarded cap $t_i(x(\tau_i))=\xi_i+O(D^{-.07})$ off the preliminary column exceptions, with the upper inequality also on uncapped lines.

**Proof.** Write $B_2=\sum b_i^2$. Through $s$ use PROOF_WEIGHTS.md Lemma 13. After $s$ the needed coefficients are
$$
 B(f_i-\overline C)=\alpha_i m_4(C_i)/6-b_i B_2/(2B)+O(D^{-.09}),\qquad
 |\overline C|\lesssim1/B. \tag{48}
$$
We prove the extension. Fix the continuum history. For $f_i^{\rm sc}=f(q_i,C_i)$ require each sum
$$
 \sum b_i(f_i^{\rm sc})^2,\quad \sum b_i^2(f_i^{\rm sc})^2,\quad
 \sum(a_i-p_i)b_i^2(f_i^{\rm sc})^4,\quad\sum b_i(f_i^{\rm sc})^4 \tag{48a}
$$
to differ from its independent Gaussian expectation by at most $BD^{-.12}$. Variance sums are $O(B)$ by eighth moments and summands are bounded by $CD^2$. Bernstein's inequality gives exponent $\gtrsim D^{2.72-.12-2}=D^{.60}$. Polynomially many time points in $D$ suffice by (34), $\sum|b_i'|+\sum b_i|p_i'|\lesssim B$, bounded scalar speeds and negligible total jumps. Keep the old good-label test of PROOF_WEIGHTS.md (51) through $s$. No union over sample rows or columns is needed here. Bad retained labels cost a vanishing exponential times powers of $D$ in the normalized integrals by (25) and $r_z\gtrsim B$. Removed labels cost negligibly in the approximating independent integrals by the score and grid probabilities and Gaussian moments.

On good retained labels stop the maximum absolute log ratio of $|z_i|/\sqrt{b_i}$ to $|f_i^{\rm sc}|$ at $.1$, omitting common zeros, and call it $E_1$. Put $\varepsilon_D=D^{-.09}$. The first sum gives $r_z/B=1+O(E_1+\varepsilon_D)$ including the complement $O(D^2/B)$. Hence $B\int w_i^2w_j^2d\mu=b_i b_j(1+O(E_1+\varepsilon_D))$ for distinct teachers by independent scalar integration, replacing one by $m_4(C_i)$ on the diagonal. Pair signs in $V_i$ as in PROOF_WEIGHTS.md (13),(52). The cubic derivative term has coefficients $1/2,1/6$ off and on the diagonal. Its remainder after multiplication by $B$ costs $O(D^2/B)+O(Bk e^{-cB/D})$ by the signed fourth moment and $J_4''(v)-v^2/2=O(v^4)$ near zero. Complement mixed terms cost $O(c_o)$. For $L_b=\sum b_i u_i^2$ this gives
$$
 BV_i/u_i=b_i L_b/2+O(E_1+\varepsilon_D+U_i). \tag{48b}
$$
On good labels $L_b=B_2/B+O(E_1+\varepsilon_D)$ by the second sum. Radial integration gives $BV=L_b^2/8+O(E_1+\varepsilon_D)$ and $Bu\cdot\nabla V=L_b^2/2+O(E_1+\varepsilon_D)$. Since $2J_4(v)-vJ_4'(v)=-v^4/12+O(v^6)$, the last two sums make $BC(u)$ common up to the same error, also in squared coordinate averages. Averaging the teacher term gives $\alpha_i m_4/6$ to that accuracy. This proves (48) provisionally with $E_1$ added. Subtract the half moment and scalar log equations. The log ratio rate is bounded by $C(1+q_i^2)(E_1+\varepsilon_D)/B$. The old errors $O(D^{-10})$ or $O(h^{-20})$ and cut log losses fit $\varepsilon_D$. Since $D\lambda=O_b(1)$, Gronwall's inequality proves (48).

For a leader $j$ let
$$
 \begin{aligned}
 E_q&=B^{-1}+\sum_{\ell=1,2}\left|B^{-1}\sum_{i\ne j} b_i^\ell((f_i^{\rm sc})^2-1)\right|,
 \quad O_q=Z_{Y,o}^2/B,\\
 L_r&=\max_{i\ne j}\frac{|Y_i-f_i^{\rm sc}|}{1+|q_i|},\quad V_r=1+\max_{i\ne j}q_i^2
 \end{aligned} \tag{48c}
$$
on transverse teachers, with $Z_{Y,o}^2$ the complementary squared contribution. Comparing the two weighted sums using (46) bounds $|Z_Y^2(1-U_j)/B-1|$ by $C(E_q+L_r+O_q)$ and $|L_b-B_2/B|$ by the same plus $CU_j$. For $E_q>1$ use the direct upper transverse sum $O((1+E_q)B)$. In $d\lambda$ units the cubic coefficient on $Y_i^3/6$ is $\alpha_i B/Z_Y^2+O(D/B)$ and the linear coefficient is
$-\alpha_i m_4/6+b_i(B_2/B-L_b)/2+O(\varepsilon_D+U_i)$.
Subtract the scalar equation in signed coordinates. The coefficient on $L_r$ is $O(V_r)$ with bounded integral and $V_rD/B=o(\varepsilon_D)$. Thus
$$
 L_r(t)\lesssim_b L_r(s)+\int_s^t[\varepsilon_D+V_r(E_q+O_q+U_j)]\,d\lambda+k^{-80}. \tag{49}
$$
For $P_j=O(D)$ the leading differential is
$-D^2(B/Z_Y^2)(6G(u_j)/U_j)dC_j+P_j m_4(C_j)dC_j/3$.
The product $(B/Z_Y^2)(6G(u_j)/U_j)$ differs from one by $O(E_q+L_r+O_q+U_j)$. Multiplication by $H_0(C_j)$ cancels the linear $m_4$ term. The principal integral is then $-D^2 R_0(C_j)$ from reset. Use (45) in primitive and multiplier, and PROOF_WEIGHTS.md (28),(29) for the initial value $\xi(q_j)-\Lambda_j$ up to the start error. By (49), (30) and $Z_o^2\lesssim D$, the new error is bounded by
$$
 C(b)\left(DL_r(s)+\varepsilon_D+D^2(1+\log D)/n+\int_{x(s)}^x E_q\,dx\right) \tag{50}
$$
in addition to the earlier reciprocal error. At cap $P_j\lesssim D^2/B$. Before $s$ use PROOF_WEIGHTS.md (50),(54),(56) with the same sums and the old tolerances. In intermediate rank $DL_r(0)$ costs $O(D^{2.56}/k)$ on fine rows and $O(D^3/k)$ otherwise by the refined start estimate following (31a) there. The residual $o(h^{-15})$ fits. The earlier integrated estimate bounds $DL_r(s)$ too by (54) there. In large rank use the all-row bounds following Lemma 4.

Apply (39),(43) to the integrated errors. Ordinary row cost $D\sqrt{D/n_0}=D^{.14}$ fits. On $D^{2.65}$ fine rows the row and inside column costs are $D^{-.08}$ and $D^{-.325+o(1)}$. The outside remainder costs at most $O_b(D^{-.825})$ from its column term. These prove (47) with the indicated discards. At first cap the winner bounds $t_i$ above by $\xi_i+O(D^{-.07})$. The arriving leader by coarse timing has score $\ge D-O(D^{.16}+\log D)$ in large or $\ge D-O(D^{.16}+h)$ in intermediate rank. Fine timing now gives the opposite inequality. $\square$

**Lemma 13 (refined timing).** In (47) the fine error is $O_b(D^{-.016})$ outside $O(r\log^C D)$ rows. The first cap enclosure has this precision off the corresponding columns. In large rank for $x-x(s)\le C_*\log D$ and $n\ge n_1$ it also has error $O(D^{-1.002})$ off $O(D^{3.004})$ columns, for any fixed $C_*$. The latter exceptions are local to this estimate.

**Proof.** First consider the short large clock. Freeze $Y/y$ and the left multiplier of (47) at $s$. By (29),(46) the change in each transverse square of $Y$ is at most $C(1+q_i^4)\log D/D^2$ plus negligible forcing. The initial transverse error costs $O(D^{-3})$ times the normalized sum of $1+q_i^2$. Apply (39),(43) to the frozen scalar squares, raw squares and $q_i^4/D$ with the truncation in Lemma 9, whose mean is $O(1/D)$. For $D^{3.004}$ fine rows the two square root exponents on $I$ are $-1.224,-1.502+o(1)$ before logarithms. Replacement of $\alpha_j$, the complement, $\int U_j\,dx$ and the terminal value cost together $O(D^{-1.008}\log^C D)$ by the local bounds used in (45),(50). In fact with the frozen scaling the leading derivative in $dx$ is $-H_0(a_j^2x(s)/D^2)\alpha_j(B/Z_Y^2)6G(u_j)/U_j$ by (30), with $Z_Y$ using the frozen factor. The product $(B/Z_Y^2)6G(u_j)/U_j$ differs from one by at most a constant times the transverse relative error plus $U_j$. At an arrival giving the first cap, preliminary timing gives initial $P_j=O(\log D)$, and (29) preserves that bound. For an uncapped winner only thresholds within $O(\log D)$ or earlier need testing, and the large all-row estimate at $s$ excludes a substantially earlier one. Thus the linear cost is $O(\log^2 D/D^2)$. Keep the frozen multiplier in the leading term since
$$
 t_j'(x)=a_j^2 H_0(a_j^2 x(s)/D^2)+O(\log D/D^2) \tag{50a}
$$
in the tested range. The winner and arriving leader therefore give the asserted short enclosure. The same calculation through $n\ge D^{3.2}$ on $D^{2.65}$ rows has exponents $-1.32,-1.325+o(1)$ and terminal and integral exponent $-1.2$ up to logs. It gives preliminary short precision $D^{-1.07}$. In these arguments one can remove the additional leader columns of the rows failing the estimate, retaining the first cap defined using the smaller basic discard set. If that first arrival were removed its leader column would already be excluded.

We next approximate the actual coefficients on $I$ through $n\ge n_0$. Write $P_x=\{i:\xi_i\ge t_i(x)\}$. Beyond the short clock in large rank this set and its fixed enlargements lie among the first $2D^{51}$ deterministic lightest columns for sufficiently large $C_*$. Indeed every heavier weight must have $t_i(x(s))\ge1.5D-O_R(\log D)$, since otherwise all those light columns would be ahead of the crossing threshold by their maxima, contradicting the enclosure at $s$. Now use (14) and the upper bound on $\xi_i$. Apply (18) on this fixed list with $O(\log D)$ in place of $H$, by using its own size in the survival cutoff. Intersect with $I$ as needed. In intermediate rank refine the argument and shift spacing in (15) and in the unshifted test to $D^{-.10}$, keeping the delay bins. Enlarge outward shifts by the full delay rounding error $O(h^{-17})=O(D^{-.085})$ as well as a mesh step. The log cost remains $O(h^{27})$. The proof of (18) applies with these rounding errors.

Off preliminary exceptions, the uncapped set differs from $P_x$ only in a band of width $O(D^{-.07})$ after the short clock or in intermediate rank after $s$. The uncapped set here means the lines without a nondiscarded pre-hit cap. Its good part is contained in $U(t)$. For columns hit before $s$ use the earlier squeeze. The band fraction is $O(D^{-.07}(\log D+D^{.005}))$ and the additive cost $O(D^{2.65}+D^{1.1})$. Absorb the fractional error against the larger count. Thus the difference is $O(D^{-.06}B)$ and the prefix has size $O(B)$. On the short large clock through $n\ge D^{3.2}$ the preliminary short precision gives the same fractional estimate with additive $O(D^{2.65}+D^{1.1})$ since $HD^{-1.07}\le D^{-.07}$. For intermediate times before $s$ use (15) for **waiters**, with (20) outside the preliminary exceptions. Indeed all pre-hit arrivals are within $O(h^8)$ in clock from the first cap, qualify by the coarse bound and then have scores $\ge D-Ch^9$. The delay displacement $O(D^2 h^9/N_s)=O(D^{-.915})$ fits. This gives the same $O(D^{-.06}B)$ difference for the delayed sets.

We construct for $\ell=1,2$ a positive approximation to $b_i^\ell$ on $I$. All its layers have locations fixed by the revelation and the finite families just described, with arbitrary nonnegative mixing weights. First represent waiting weights by $a_i^\ell$ on the unshifted prefix after $s$, using zero during the short large clock, and on an outward rounded delayed set before $s$ in intermediate rank. Use the refined mesh of the preceding paragraph for this set. In large rank the prefixes intersected with $I$ have at most $|I|+1$ locations, including on the old layers below. The short clock costs $O(\log D)$ in integrated relative absolute weight. Elsewhere the prefix error just proved applies. To replace uncapped lines by waiters on a dyadic block of running minimum $n'$ pay $O(D^3/n')$ in $dx$ on the first $C_4D$ ordinary time using bounded relative mass. Thereafter at most $O(n')$ distinct waiters can contribute, each capped for at most $C_4D$ time, also for pending hits. Divide by $B$ and multiply by speed $O(D^2/n')$. This gives the same bound. The common terms and individual pole terms in (10) cost $O(D^2(1+\log D)/n_0)$ after $s$ by nesting on these blocks, and $O(D^2(1+H)/N_s)$ before $s$ in intermediate rank. These are estimates of absolute coefficient sums divided by $B$. Before $s$ in intermediate rank the entire learned part already costs $O(D^{-.024})$ relatively by Lemma 4's shell bounds.

For $t\ge s$ add the clipped layers of (42) through $v_*=t-L_a>0$, restricted to $I$, with the following choices.

1. For $v\le s$ use the old outer sets in place of $U(v)$. The absolute count error is $O(D^{-.024}h_v)$ by Lemma 4, including the $D^{24}$ or $D^{2.8}$ arbitrary misses relative to the **full** old count. Hence the integrated layer error is $O(D^{-.024}B(t))$ by (42).
2. On new large layers while $n(v)\ge D^{3.2}$ replace hits by caps and use the preliminary prefixes, including the stronger short estimate. For a good line waiting at $s$ the clipped hit argument changes by at most $C_4D$, using $\max(s,\tau_i)$, also if hit is pending. Since $d\log K_t(v)/dv\lesssim1/(t-v)$ by (41), relative cost is $O(D/L_a)$. The prefix count error is $O(D^{-.06})$ times the uncapped count plus $O(D^{2.65}+D^{1.1})$. Integrating costs $O(D^{-.06}B(t)+(D^{2.65}+D^{1.1})/L_a)$ by (42), including exceptional lines. Omit later layers and all new intermediate layers. By nesting at most $O(D^{3.2})$ lines remain there, so omission costs $O(D^{3.2}/L_a)$.
3. For age at least $L_a$ use (40). For smaller ages count actual recent learned mass and the entire artificial clipped contribution on $U(t-L_a)$ as errors. Each has bounded relative mass by (42) or definition. Discard the first $2L_a$ ordinary time of each dyadic block in this estimate, at cost $O(D^2 L_a/n')$ in $dx$. Subsequently only $O(n')$ distinct recent hits can contribute for at most $L_a$ each, giving the same integrated bound as for capped waiters with $L_a$ in place of $C_4D$. The artificial part then costs $O(1/L_a)$ relatively. After summation and division by $D$ this gives $O(D L_a/n_0+1/L_a)=O(D^{-.42})$.

The resulting approximant has bounded entries, total weight $O(B)$ and bounded total mixing measure by (42), the count estimates and $K_t(v_*)\lesssim1/L_a$. For the signed remainder of relative absolute sum $m'$ we have
$$
 m'=O(1),\qquad D^{-1}\int m'\,dx=O_b(D^{-.024}). \tag{51}
$$
This includes the earlier intermediate portion. On fine rows we can use raw centred squares on $I$ here. Indeed truncate $f(q_i,C_i)^2-q_i^2$ at $q_i^2\le C D^{.56}$ and multiply by $D^{.44}$. By the scalar equation the result is dominated by $C(1+q_i^2)$, with polynomial derivative allowing the same mesh (or spacing $D^{-32}$). The discarded mean is exponentially small in $D^{.56}$, all transverse entries in $I$ pass this truncation and the leader is omitted. For the weighted sums this replacement changes only the centred test, keeping the coefficients $b_i^\ell$ unchanged. Apply the proof of (39) to the scaled difference with actual weights. Undoing the scaling gains $D^{-.44}$ even on the $D^{.001+o(1)}$ integrated column term. Omission costs $O(D/B)$ on the original scale.

On each approximating layer of size $j$ apply the fine version of (38) to raw squares, with weights $1$ or $a_i^\ell$, including intersections with $I$. Cauchy Schwarz over the bounded mixing measure gives normalized error $O(\sqrt{D^{.56}/B}+D/B)$. On the signed remainder itself use (39) with $J_r=CD^{.56}$, $a=r$ and the full factor $m'$ on the column term. The row cost integrates to $O(D^{-.08})$ and the critical column cost is
$$
 D^{.001+o(1)}D^{-.024}=o(D^{-.016}). \tag{52}
$$
Outside $I$ use (43). Rank the integrated errors afresh on all eligible fine rows. The preliminary exclusions have only been used to approximate coefficients. Equation (50) proves the final precision and the winner and arriving leader give the corresponding enclosure. $\square$

## 8. Predicting hits from the remaining scores

Use a grid of ordinary time spacing $g_D=D^{.999}$ starting at $u_*$. In intermediate rank also use a grid from $u_*-C_2D$ to $u_*$ for a sufficiently large fixed $C_2$, including the left endpoint. This lies after reset by (16). Use only points on the available history through $T$. At each grid point $w$ record $x_w$ by rounding $x(w)$ down at spacing $D^{-3}$. For $i\in I$ the first proposed date is the first recorded passage $t_i(x_w)\ge\xi_i$ plus $L_i$, with earlier passages clipped to the start and missing passages infinite. At points $w\ge u_*$ add the dates
$$
 w+\frac{r_i(w)}{4\beta a_i},\qquad r_i(w)=\frac{3D^2}{2a_i^2x_w},
 \qquad r_i(w)\le D-3D^{.96}. \tag{53}
$$
Keep $i$ in $P(t)$ strictly before its earliest date. Thus $P(t)$ is the set of lines in $I$ whose earliest date exceeds $t$, also when $t$ is beyond the grid.

**Lemma 14 (prediction).** For $u_*\le t\le T$ in intermediate rank and $u_*+C_2D\le t\le T$ in large rank, off a common $O(r\log^C D)$ columns,
$$
 P(t+\Delta_t)\subset U(t)\subset P(t-\Delta_t). \tag{54}
$$
On every sample the centred square sums on $P(t)$ with weights $1,a_i$ have error $o(|P(t)|+D^2)$, and deleting $O(r\log^C D)$ entries costs at most this much in a lower bound.

**Proof.** We first give the two directions of the passage estimate, then the mass comparison. Discard rows failing comparability or (44) and the timing exceptions of Lemmas 12 and 13 at their final sizes, including the relevant leader, winner and actual destination columns as specified above. Only the final exclusions enter (54).

**Activation.** On a line waiting at $s$ call the first pre-hit occurrence of $U_i\ge\rho=D^{-.1}$ or $|y_i|\ge k$ before $s$, $|y_i|\ge D^{60}$ from $s$, an activation, using the modulus test only before cutoff. A jump across the modulus uses the new value. The square test applies on both parts. At the change of modulus threshold also test the current value. An unactivated entry at cutoff remains negligible by Lemma 6. On the good rows, $D\int_0^T dt/L_q=O_b(1)$ by comparability and (34). Thus scores below a sufficiently small fixed $cD$ stay within bounded multiples plus the additive error by (29), and cannot activate. At a pre-hit activation $z$ of an entry with $s_i\ge cD$,
$$
 a_i^2 x(z)\ge 3D^2/(2s_i)-O_b(D^{.91}). \tag{55}
$$
Indeed use (30) multiplied by $D^2$. The terminal inverse is $O_b(D^{.1}+D^2/k^2+D^2/D^{120})$. The series factor $1+O(\rho)$ costs $O_b(D^{.9})$. The lower excursion loss and initial error cost $O_b(1+D^3/k)$, and the linear integral is $O_b(1/D)$. The raw errors of (44) and the old bounds following it convert to inverse errors by comparability. Replacing $\alpha_i$ costs $O(D^2(1+H)/B(s)+O_b(\log D))$ by (45). These prove (55).

**Continuous passage.** Compare first to the continuous threshold $t_i(x)=\xi_i$. If $t_i(x(z))\ge\xi_i$, including equality, the passage has already occurred. No further score qualification is needed. Suppose instead $t_i(x(z))<\xi_i$. Then (55) excludes scores $\le.95D$ by a gap of order $D$. Through $n\ge n_0$ the ordinary (47) at activation, with terminal cost $O(D^{2.1}/n)$ or smaller at the modulus stop, gives
$$
 s_i\ge D-O(D^{.16}+\log D+h_{\rm int}),\qquad
 h_{\rm int}=h\ \text{in intermediate rank and }0\ \text{otherwise}. \tag{55a}
$$
At lower scales refine the series cost in (55). Until activation $\int_s^z U_i\lesssim_b\log D$ by (30) and the modulus stop. Before $s$ use the sole leader bound $O(\log M)$ and the old minimum $B$. Thus the series correction costs $O_b(D^2\log D/n+D^2\log M/B(s))$ since $B/Z^2$ is bounded. The terminal cost, (44) and the other errors now give $s_i\ge D-O_b(D^{.51}+\log D+h_{\rm int})$. Both estimates qualify the row as fine. These score implications concern only activations strictly before the continuous threshold.

Below $n_0$ the fine error needed in (47), while $a_i^2x\le1.53D$ and up to cap or hit, is
$$
 C(b)\left(1+\log^2D+D\sqrt{J_r/n}+D J_r/n+D^{.001+o(1)}+
 D^2\log D/n\right),\qquad J_r=CD^{.56}. \tag{56}
$$
To prove it retain (49),(50) through the last upper scale. On $I$ transverse scores are $O(D^{.56})$. Outside $I$ they are $\le.1D$ and already learned at $s$. They satisfy (46) through $s$ and stay bounded multiples thereafter by the cubic comparison since $\int_s^T b_j|a_j-p_j|\lesssim_b\log D$ and $L_q\gtrsim_b D^2$. On $I$ use (29) and (34) for the small transverse scores. Extend the transverse scalar comparison on $I$ to $|z|\le C'(b)/D$ covering all primitives, with the normal restricted to $q^2\le c'D$ and $c'C'(b)$ small. As in PROOF_WEIGHTS.md Lemma 3 the cubic inverse loses at most $c'C'(b)/3+o(1)$, the fourth moment stays bounded and the second moment stays one. On common labels through $1.7/D$ the normalization and omitted fourth moments differ exponentially little. Subtract the two equations for the ratios to $q$ and apply Gronwall with coefficient $O_b(D)$ on length $O(1/D)$, using bounded Gaussian fourth moments for the difference of the means. Thus the change on transverse labels is negligible. Outside $I$ primitives move by $O_b(\log D/D^2)$ after $s$ and the original scalar suffices.

In (49) replace $\varepsilon_D$ by $C(b)$ since $Bf_i,BV_i/u_i,B\overline C$ are bounded and the transverse series error costs $O(D^2/n)=O_b(1)$. This source and the leader linear term each cost $O_b(1)$ in the final reciprocal. Before cap the polynomial transverse upper bound still gives $\int_s^t U_i\lesssim_b\log D$. Use (39) also on the extended scalar family by the same domination and mesh, and (43) outside. Ranking the worst $r$ rows on each dyadic prefix proves (56). The threshold itself is within the stated local clock range by (14) and the maxima on $I$.

From activation before continuous passage, the positive shortfall in $t_i$ is bounded by the appropriate fine error plus terminal inverse, since $\xi(q_i)\ge\xi_i$. Convert to forward time using $x'\gtrsim D^2/n$ by (9) with $n$ at activation. Conversely at continuous passage the uncapped waiting winner's remaining reciprocal is bounded by the error there. Here $Y_j/y_j=1+O_b(1/D)$, so the same upper bound up to a constant holds for $3D^2/y_j^2$. After that point $Z_{-i}^2\lesssim_b n$ by the transverse bounds and forward comparison. Until cap $Z^2\le Z_{-i}^2/\gamma$, so (30) with an integrating factor forces cap within $C(b)n/D^2$ times that reciprocal error in scaled units. This uses the scale at passage even if travel crosses a scale boundary. At a clipped left endpoint use the same upper estimate there if the threshold is already past and the winner uncapped. In the intermediate pre-$s$ window use the current $B$ in place of $n$ in this conversion. It is $\lesssim D^{3.005}$ by (16). For an activation earlier than the window with a shortfall still present at the left endpoint, carry the shortfall forward by monotonicity and use the scale at that endpoint. In the large window from $u_*$ with positive remaining time use $B\lesssim n_1$. On the upper scales the cost is $O(D^{-.016+3.008-2})=O(D^{.992})$. On lower scales the powers from (56) after conversion are at most $.72$ up to logs, $.64$, $-.44$, $.721+o(1)$ and logarithmic, respectively. The activation terminal term costs $O_b(D^{.1})$.

**Rounding.** Only now pass to the grid. After a continuous crossing the rounded clock needs at most $O(D^{-3+3.008-2})$ extra ordinary time to cover rounding down, then at most two spacings for the next record, allowing the change of grid at $s$ in intermediate rank. A passage before the window is clipped on the left. If the threshold was already reached at activation, this same rounding bound applies directly from activation in the window. All these times are $o(\Delta_t)$. The winner estimate is taken at continuous passage even when the first grid point beyond it has a large overshoot. Bounds on a required later record assert its existence only if the corresponding time is available.

**Rows for lower scores.** For the required integer bins $j\asymp_b D$, $j\le D-D^{.96}$ there are at least $m\exp(-j-O(\log D))$ rows per tested column with score in $[j,j+1]$, transverse scores $O(\log^2D+\log|I|)$ on $I$, and $\le.1D$ outside. For a bin above $.95D$ require the lower count first by a binomial tail on all columns, then condition on the revelation. The other entries are unmarked and the conditional probability of a transverse score failure is $o(1)$ by the union bound $C|I|e^{-C'(\log^2D+\log|I|)}+Ck e^{-.1D}$. Below $.95D$ use the $m(1-o(1))$ wholly unmarked rows, available by Markov's inequality, with independent truncated entries. Use a half interval on one side at a straddle. Conditional binomial estimates across rows suffice since the smallest mean is $\ge\exp(D^{.96}-O(\log D))$. The same estimates hold in intermediate rank with $I$ the full list.

Require also that the raw transverse sum after $s$ differ from $B$ by at most $D^{-.12}B$. On a polynomial mesh in $D$ in this interval, (39),(43) with $D^{10}$ rows give worst average $o(D^{-.12})$ including omission of one entry. Interpolate by $\sum|b_i'|\lesssim B$, the square bound and negligible jumps. At each mesh point, $D^{10}$ failures at half tolerance would contradict the average bound. This removes only polynomially many rows along the realized path. Include the comparability exclusions of (44), so that the transverse sum, after subtracting one $O(D)$ entry, is also bounded below by a fixed multiple of $B$ through $s$ and afterwards. Require the old integrated raw estimate of (44) and the fourth sum estimate below, also losing only polynomially many. The counts still hold.

On a still waiting designated line, transverse lifts satisfy bounded multiples as above, including the learned bound outside $I$. By integration of (29) their squared moduli differ from $q_\ell^2$ by $O_b((1+q_\ell^4)/D+\varepsilon_b q_\ell^2)$ with negligible additive error. For the fourth sum use PROOF_WEIGHTS.md (35) with $D^{10}$ rows through $s$, and (39),(43) thereafter on $q_\ell^4/D$ truncated as in Lemma 9. Omit the designated term for $O(D/B)$. The integrated cost including the mean is $O_b(D^{.51})$ off polynomially many rows. Thus
$\int (Z_{-i}^2/B-1)_+dx=O_b(D^{.89})$
by the raw tolerance, PROOF_WEIGHTS.md (50) for the old complement and (29) afterwards. Before $U_i=\rho$, use $Z^2\le Z_{-i}^2/(1-\rho)$, $1/(1+v)\ge1-v_+$ for $v>-1$ and $6G/U_i\ge1$ in (30). Replacing $\alpha_i$ by (45) and using the initial errors as in (55) gives the reverse inequality
$$
 a_i^2x\le3D^2/(2j)+O_b(D^{.91}) \tag{57}
$$
until that square or hit. Travel from $\rho$ to cap costs $O_b(D^{.1})$ by the argument of Lemma 8 with the forward transverse bound. No transverse assignment or cutoff intervenes.

On every waiter at $s$, (19) and the old delay give $t_i(x(s))\le1.5D+O(\log D+h_{\rm int}^8+h_{\rm int})$. Thus these bins cannot have capped earlier by the old large all-row or intermediate ordinary estimate, removing polynomially many rows, even if the winner was discarded. Nonleaders were excluded by the old separation estimate. A row formerly in the background is followed from reset.

For these rows and fine winners capping from $s$, the squared norm $Z^2$ at cap is between $c(b)D^2$ and a power of $D$ by the transverse bounds. Hence (30) gives $\int U_i=O_b(\log D)$ from reset. The transverse fourth sum has bounded integral by its maximum square $O_b(D/B)$ and (34). At reset $r_z/Z^2=(1+o(1))/m$, so (31) gives cap mass at least $D^{-C(b)}/m$. The log gain from cap through hit is $4\beta a_i$ times duration up to $O_b(\log D)$ by Lemma 3, including contraction. Choose $C_R A_c$ below the minimum relevant growth time, a fixed positive multiple of $D$ by (34). Assignment time then needs no addition to the growth time.

At a qualifying $w$ in (53) take $j=\lceil r_i(w)+D^{.96}\rceil$. The reciprocal threshold decreases by $\gtrsim_b D^{.96}$, exceeding the error of (57), so these rows have reached $\rho$ by $w$ if still waiting. Summing their assigned masses forces hit by
$$
 w+r_i(w)/(4\beta a_i)+O_b(D^{.96}+D^{.1}+\log D). \tag{58}
$$
Using the single winner gives the first date as an upper deadline up to $o(\Delta_t)$ by the passage estimate. Earlier intermediate caps give an upper delay of $L_i+O(h+H+1)$ even across $s$ by (31) and contraction, since both assignment allowances fit strictly inside that growth time. Old large caps force hit within $C_4D$ and are covered before the large test window. This proves the right inclusion of (54).

**Lower dates.** In large rank any line of $I$ hit or capped by $u_*$ off the final exclusions has $t_i(x(u_*))\ge\xi_i-O(D^{-.016})$ by the cap enclosure. Hence its recorded first date is past by $u_*+C_2D/2$ if available. A pre-$u_*$ activation on a waiting destination without a cap there has a sole leader by (46). The winner bound up to first cap and movement $O(D^3/n_1)$ until hit give $t_i(x)\le\xi_i+O(1+D^3/n_1)$ while waiting through $u_*$. Thus ordinary timing at activation makes this leader fine even if its continuous passage is past. The terminal inverse and fine estimate give the same passage bound at $u_*$. From square activation the transverse argument of Lemma 8 gives travel in $O_b(D^{.1})$ unless hit occurs first. The modulus $k$ before $s$ or $D^{60}$ later already forces cap by transverse support on a waiter. This puts hit before the test window for large enough $C_2$. If the line has already hit by $s$ only the cap enclosure through $s$ is needed. For a hit after $u_*$ but before the test window we also apply the calculation below at the hit itself.

In intermediate rank a cap before the grid starts forces hit by $s$. Its threshold shortfall at the left endpoint is bounded by the fine cap error by monotonicity, so its clipped date is past by $s$. Within the preceding $C_2D$ window use the continuous estimates and forward speed, also when the passage falls after the cap. For contributions capped by $s$, the proof of (20) with the final exceptions gives at an observed hit $t$ an upper bound on their total assigned mass
$$
 \exp(-D+4\beta a_i(t-\tau_i)+O(h^9+H)). \tag{59}
$$
Indeed the $O(h^8)$ clock movement through the earlier arrivals and coarse then fine timing give the same score count, and (31) continues their cap gain across $s$. This covers hits through $s$ as well. If a destination was activated before $s$ but capped later, (19) with delay and coarse timing at activation give score at least $D-O(h^9+D^{.16}+h)$. Its gain to $s$ before cap is $O(H)$ by (30),(31). Use $z=s$ for the subsequent charge. The original passage has occurred or has at most the fine shortfall at that activation.

Consider contributions assigned to $i$ through its observed hit at $t$ that remain to be counted. On each row the destination has an activation with $s_i\ge cD$. Every other score is $\le(1-c/2)D$ by (32), taking $\delta_0<c/4$. The inverse comparison proving (46), using (17),(19) and the old delay, gives fractional loss at most $(1-c/2)(1+o(1))$ on those other entries through $s$, even on learned axes by (9). Thus there is no earlier competing cap or activation. Learned entries at $s$ remain bounded multiples by Lemma 3 and the cubic comparison on $[s,T]$. These statements also exclude a prior cap on another axis of a row contributing to $i$. At $s$ only a waiting leader can have a large lift, and before cap its norm is bounded by the transverse norm times a cap constant. Thus $Z^2(s)\le D^{O(1)}$ in large rank by (16) and $L_q(s)\lesssim B(s)$. In (31), $2J_4(v)-vJ_4'(v)\le0$ by the series, $\int\max(p_i-a_i)_+\lesssim1$ and the field errors integrate to $o(1)$. Consequently $r_z(s)\le D^C/m$ in large rank. In intermediate rank $e^{O(H)}/m$ suffices. This estimate includes previously diffuse rows.

On $[s,T]$ entries below $cD$ and the bounded learned lifts together cost $O_b(1)$ in the integral of the positive fourth order terms by the maximum square bound, (34) and the normalized cutoff estimate. Each of the bounded number of other large entries costs $O_b(\log D)$ before activation while waiting, by (30) with the $D^{60}\le k^{21}$ modulus stop. This stop exceeds the pre-cap bounds at $s$. After hit the cost per such entry is $O_b(\log D)$ by Lemma 3. The common positive terms in (31) on this part have the same bound.

In large rank no other entry can activate while waiting before $u_*$, since (45) and (33) give $a_j^2x\le(1.5+c/10)D$ there and $1.5/(1-c/2)>1.5+c/10$ in (55). For each competing activation at $z_j$ after prediction starts take the bin $\lceil s_j+5D^{.96}\rceil$ on that line. Its fixed gap below $D$ ensures availability. By (55),(57) the bin rows have reached $\rho$ by $z_j$ if still waiting. The mass argument of (58) bounds the full charge at rate $4\beta a_j$ from activation until hit or the current charge endpoint by
$$
 s_j+O_b(D^{.97}). \tag{60}
$$
Only activations while the competing line is still waiting require this charge. It uses no winner estimate on that line, even if its winner was discarded.

On the destination pay $4\beta a_i$ from $z$ through the hit, including pole growth after assignment. All competing waiting activations occur in $I$. Group the rows by (37), specifying all scores $\ge cD$ there. In the log sum the $-D$ from the initial mass cancels $D$ in the count. The other charges (60) cancel against their negative bin counts up to bounded floor errors and $O_b(D^{.97})$ per entry. The number of entries is bounded and the log number of specifications is $o(\Delta_t)$. Bound each group by its largest contribution times its count. Since the hit total including incoming masses is at least $.1$, either (59) accounts for at least $.05$ or some contributor satisfies
$$
 4\beta a_i(t-z)\ge s_i-o(\Delta_t). \tag{61}
$$
In the first case use the first cap and its passage bound. In the second, for $s_i\ge D-10D^{.96}$ the first recorded passage is by $z+o(\Delta_t)$ when needed, by the continuous comparison and rounding. Otherwise the next grid point $w$ exists by (61), since $t-z\gtrsim_b D$. By (55), $x(z)\asymp_b D$ and $r_i(w)\le s_i+O_b(D^{.91})\le D-3D^{.96}$. Thus (53) gives a date by $t+o(\Delta_t)$. This also explains why a history ending inside a grid cell causes no missing record in the lower bound. We have proved the left inclusion in (54).

**Number of possible predictions.** For any test time retain only the last $C_3D$ units of grid history preceding it, with $C_3$ sufficiently large. When dropping older points keep a first point still more than the maximum delay plus $D$ back. A prior first passage is detected there by monotonicity. Earlier qualification for (53) implies qualification there too, with date already past. Record origins, eligibility for added dates and truncation. If the grid ends before the window, retain its last point and flags. No future point is used. There are $O(D^{.001})$ points in a record of rounded clocks with $O_b(D^4)$ choices per value. Given the revelation and each fixed record, the exact dates relative to its first point are determined. Use all $\le |I|+1$ nested threshold sets including both limits. With two grid origins do this separately and intersect. Thus the log cost is $O_b(D^{.001}\log D+\log |I|)=o(D)$. This counts literal sets at exact test times without rounding dates. Apply (38). The error $O(\sqrt{D|P|}+D)$ and the deletion cost $O(z\log(\exp(1)|P|/z)+D)$ for $z\le\min(|P|,Cr\log^C D)$ are $o(|P|+D^2)$. This finishes the proof. $\square$

## 9. A signed reciprocal bound on every sample

**Lemma 15.** Through $T'=\max(s,T-10\Delta_t)$, on every sample,
$$
 L_q(t)\gtrsim_b D^2,\qquad
 \int_0^v\frac{dt}{L_q(t)}\le\lambda(v)+o_b(1/D)\qquad(0\le v\le T'). \tag{62}
$$

**Proof.** Through $s$ use (16),(17). We prove the rest separately in the two ranges. Only a signed bound on prefixes is asserted.

**Intermediate rank.** Put $v_0=s-D^{.97}>0$. Call lines hit by $v_0$ old. By (16) there are $O(D^{2.96}+D^{2+.005+.97})=O(D^{2.975})$ other lines. For $t\ge s$ use (40) on the old lines. Integrate the increasing kernel with baseline at zero on $U(v)\setminus U(v_0)$ for $v\le v_0$. By Lemma 4, for $A=U(v)$ and $C=U(v_0)$ the sample sum on $A\setminus C$ is at least
$(1-O(D^{-.02}))|A\setminus C|-O(D^{-.02})|C|$.
The subtraction costs $O(D^{2.975-.02-.97})=O(D^{1.985})$ since $K_t(v_0)\lesssim D^{-.97}$. Hence the old part of $L_q(t)$ is at least $(1-o(1))B_{\rm old}(t)-o(D^2)$, where subscripts restrict the sums. At $w=t+8\Delta_t\le T$ the denominators in (40) increase, giving
$B_{\rm old}(w)\le(1+o(1))\exp(2\theta\int_t^w l_+)B_{\rm old}(t)$.

Other lines hit by $t+5\Delta_t$ contribute $O(D^{2.975}/\Delta_t)=o(D^2)$ at $w$. On every line $b_i(w)\le a_i+o(1)$ by the damped upper drift of $b_i-a_i$ in (7) with nonpositive pole term and $\sup |l|=o(1)$. Those waiting through $t+\Delta_t$ have $b_i(t)=a_i+o(1)$ by (10) and backward pole growth. Off the common exceptions
$$
 U(t+5\Delta_t)\subset P(t+3\Delta_t)\subset U(t+\Delta_t). \tag{62a}
$$
Apply Lemma 14 with weights $a_i$, removing exceptional entries, including any old entries in the prediction. The discarded target count is $o(D^2)$ and the fractional loss on $P$ is absorbed by its positive weighted sum. Thus
$$
 B(w)\le(1+o_b(1))\exp(2\theta\int_t^w l_+) L_q(t)+o(D^2). \tag{63}
$$
The exponential is bounded, so (34) gives the floor. After absorbing the additive error, the excess exponential in the reciprocal integral costs $O_b(\Delta_t D^{-2}\int l_+)=o_b(1/D)$ by Fubini. The relative error integrates against $1/B(w)$ with total $O_b(1/D)$ and the shift costs $O_b(\Delta_t/D^2)$. This proves (62).

**Large rank, sets before $u_*$.** Use only the final row exclusions to define the first nondiscarded cap. Let $A(v)$ consist of good columns with no such cap by $v$. On good columns for $s\le v\le u_*$,
$$
 A(v)\subset U(v),\qquad U(v+C_4D)\subset A(v) \tag{63a}
$$
whenever the later time is available. Indeed a hit requires a cap and the elapsed upper delay applies. For the sample lower bound on $A(v)$ remove additionally the short-clock exceptions of Lemma 13 only where that estimate is used. Write $G_v$ for the resulting set. During the short clock the band fraction is $O(HD^{-1.002})=O(D^{-.002})$ by (18). Later use the deterministic light list and fraction $O((\log D)D^{-.016})$, including earlier caps by their final precision. In both cases an outer prefix of size $j$ loses at most $o(j)+O(F_D)$ entries and misses at most $O(F_D)$ possible target entries, where
$F_D=C(D^{3.004}+r\log^C D+D^{1.1})$.
The target can be any subset of $A(v)$ enlarged by those exceptions. In particular $j=O(B(v))$ by absorption as $B(v)\gtrsim n_1$.

For weights $w_i'=1,a_i$ or $a_i-\delta'$ with $0\le\delta'=o(1)$, (38) on the enclosing prefix gives
$$
 \sum_{G_v} w_i' q_i^2\ge(1-o(1))\sum_{\rm target} w_i'-O(D^{.001} F_D). \tag{64}
$$
Indeed the fractional deletions cost $o(j)$ and the additive deletions cost $O(\sqrt{F_D j}+D)$ by $z\log(\exp(1)j/z)\lesssim\sqrt{zj}$. Use $O(D^{-.001}j+D^{.001}F_D)$ and the same absorption for $\sqrt{Dj}$. The good count is at least $(1-o(1))j-O(F_D)$, so the relative loss can be taken on the good sum and then transferred to the target. For terminal weights one may use $(1-\delta')a_i$. The additive error is $O(D^{3.005})=o(n_1)$. In particular the loss is $o(B(v))$ for the unweighted count comparison with the full good set.

**Large rank, translated layers.** Take either $s\le t$, $w=t+8E\le u_*$ and $a=E$, or $t\ge u_*+20E$, $w=t+8\Delta_t\le T$ and $a=\Delta_t$. We prove
$$
 L_q(t)\ge(1-o_b(1))B(w). \tag{65}
$$
Put $v_*=w-3a$. By (40) and the upper drift bound on $b_i-a_i$, $B(w)$ is at most $1+o(1)$ times
$$
 kK_w(0)+\int_0^{v_*} h_v\,dK_w(v)+
 \sum_{i\in U(v_*)}(a_i-K_w(v_*)). \tag{66}
$$
Indeed the first two terms give $K_w(\min(\sigma_i,v_*))$ on each line. These two alone are $O(B(w))$ by (40) for earlier hits and (8),(9),(41) for those waiting at $v_*$, whose moments at $w$ are $\gtrsim1/a$. We need no such upper estimate on the terminal sum.

Make the following substitutions for counts, using sample squares on the indicated sets, and the same terminal weights for the last sum.

* Through $s$ use the actual $U(v)$, including the baseline, with the old relative estimates.
* Above $s$ throughout the first case, and through $u_*+C_2D+4\Delta_t$ in the second, take $G_{v-C_5D}$ if $v-C_5D\ge s$, otherwise $U(s)$, where $C_5>C_2+C_4+10$. The shifted argument is at most $u_*$. The target is covered up to the exceptions by the upper delay. For the clipped choice use the relative lower estimate on the larger set.
* On later layers take $P(v-\Delta_t)$ less the final exceptions. This contains the target off exceptions and is contained in $U(v-2\Delta_t)$ by (54). The loss is relative $o(1)$ plus additive $o(D^2)$ by Lemma 14. This applies at the second case's terminal point since $t+5\Delta_t>u_*+C_2D+4\Delta_t$ eventually.

The substituted expression is at most $(1+o(1))L_q(t)$ pointwise after summing. To see this compare the whole coefficient on each line. A terminal member waits past $t+a$ since $5E-C_5D>E$ in the first case and $5\Delta_t-2\Delta_t>\Delta_t$ in the second. Its earlier layers sum to at most $K_w(v_*)$, and $b_i(t)=a_i+o(1)$ by (10). Otherwise take the supremum of its used times, including zero. Its coefficient is bounded by the kernel there even without nesting. Waiters and bounded ages at $t$ dominate $K_w(v_*)=O(1/a)$. For diverging age use (40). For hits through $s$ the unshifted kernel only decreases up to relative $1+o(1)$ on extending $t$ to $w$ by (41). For hits after $s$ the kernel is $(1+o(1))/(2\theta\,\mathrm{age})$ by (41). The possible shift $C_5D$ is absorbed by $8E$ in the first case. In the second case these layers end by $u_*+O(D)$ and the relative cost is $O(D/E)=o(1)$. The later shift $2\Delta_t$ is absorbed by $8\Delta_t$. The same bounds hold at the clipped argument.

To bound the integrated loss on shifted cap layers, (41) gives $dK_w(v)\lesssim dv/(w-v)^2$ above $s$. Up to their last argument $v_{\rm end}$ we have $w-v_{\rm end}\gg D$ and
$$
 \int_{s+C_5D}^{v_{\rm end}}\frac{B(v-C_5D)}{(w-v)^2}\,dv\lesssim B(w). \tag{67}
$$
Indeed $z=w-v+C_5D\asymp w-v$. By (13),(41) absorb to bound each earlier moment by $C b_i(w)$ for $z\le c/b_i(w)$ and by a constant thereafter. Integration of $z^{-2}$ proves (67). Thus $o(B(v-C_5D))$ deficits integrate to $o(B(w))$. Old deficits are relative, and later additive errors integrate to $o(D^2)$. At the first terminal layer use (64) relative to the target with additive $o(n_1)$, which fits $B(w)\gtrsim n_1$ even if the earlier total is much larger. At the second terminal layer the additive error is $o(D^2)$. Bringing the relative factors to the other side gives (65).

**Large rank, the interval about $u_*$.** For $s\le t\le u_*$ stop the integral layers at $t$, omit the terminal sum and use kernel endpoint $t+8E$ with $\mathcal R$ extended constantly after $t$. Their total is comparable to
$$
 \sum_i\frac{b_i(t)}{1+E b_i(t)}\asymp\sum_i\min(b_i(t),1/E). \tag{67a}
$$
For growing ages this follows by adding $8E\mathcal R(t)$ to the kernel denominator integral, and for bounded ages and waiters by (8),(9). Repeat the cap substitutions and pointwise bound. In (67) with denominator $(t-v+8E)^2$, each integral is $\lesssim b_i(t)$ by absorption as before and $\lesssim1/E$ by the bounded face directly. Thus the loss is relatively $o(1)$ even on this smaller total. This gives $L_q(t)\gtrsim B(t)/E$. For $u_*\le t\le u_*+20E$ through $T$ if $u_*<T$, stop layers at $u_*$ with endpoint $u_*+40E$, using (41) through the available time then constant extension. The total is comparable to $\sum_i\min(b_i(u_*),1/E)$ and the pointwise argument still applies since at least $20E$ remains for the shifts. Here $B(u_*)\asymp n_1$.

Thus on the last $8E$ before $u_*$ and the next $20E$ the floor is $\gtrsim n_1/E=D^{2.006}$, with total reciprocal cost $O(E^2/n_1)=o(1/D)$. Elsewhere through $T'$ use (65). The translated intervals before and after $u_*$ are disjoint, and the extra right extension for any prefix costs $O_b(E/n_1+\Delta_t/D^2)=o_b(1/D)$. The relative loss integrates to $o_b(1/D)$ by (34). This proves (62). $\square$

## 10. Mass charges and the last lines

**Lemma 16 (mass budgets).** On each elapsed learning history the unassigned tail mass and the sum of masses at assignment are strictly below $e^{-10A_c}$ from $s$.

**Proof.** Classify on the whole history by Lemma 7. Charge each row from reset to its assignment or the endpoint, using its mass then. Earlier assignments already covered by Lemma 4, including those newly possible at $s$, may be paid from that bound. The classification includes rows initially retained. A charge ending before the end of a tested interval uses only its own elapsed portion.

For a nonexceptional row work first up to the first $B\le R_{\rm test} w$. The row is regular, $|L_q/B-1|\le\varepsilon$, up to this point. The remaining time costs $O_{R,R_{\rm test}}(\sqrt w)=o(w)$ in log mass by Lemma 8's duration consequence and the global rate bound from (6),(8),(24). Before that crossing $Z^2\ge(1-O_R(\varepsilon+1/R_{\rm test})-o(1))B$ by Lemma 6, since all scores are $\le w+1$ on the tail rows being charged. Indeed a tail row with $N_q=0$ failed (22) at $B\ge H_*$, hence is bad at $\lceil s_c\rceil$ since $H_*/s_c\to\infty$. Otherwise $N_q$ controls the maximum up to one. Entries below $s_c$ stay bounded multiples plus the additive allowance by $s_c\lambda\le100\eta$. Their combined fourth order cost in (31) is $O_R(1)$ by the maximum square bound and cutoff. Count the entries in $\mathcal J_q$.

For an exceptional row work through $T'$ of Lemma 15. For every $v\le T'$ while $i$ waits, (62) implies
$$
 \int_0^v \alpha_i(1/L_q-1/B)\,dt
 \le a_i^2 o_b(1/D)+O_R((1+H)/B(s))+O_b((1+\log D)/D^2)=o_b(1/D). \tag{68}
$$
Indeed subtract $a_i^2$ in both integrals and use (9),(16) through $s$ and (10), Lemma 3 and the floor afterwards. Only the constant term uses the signed prefix inequality. By (34),(62), $D\int_0^{T'}dt/L_q\lesssim_b1$. Count entries with scores $\ge\omega D$ for sufficiently small fixed $\omega>0$, taking $s_c<\omega D$. Smaller entries remain bounded multiples up to additive error and together cost $O_b(1)$ by the same cubic and fourth power estimates. The excursion loss on the whole row is $o_b(1)$ by the floor.

For both classes use a fixed activation square $\rho_1$ as in Lemma 8 and modulus $k$ up to cutoff, starting from reset. Write $\mathcal J$ for the counted entries in the case at hand. At each pre-hit activation $z$ of a counted entry we have
$$
 C_i(z)\ge(1-\epsilon_1)3/(2s_i). \tag{69}
$$
Indeed before activation $6G/U_i\le1+C\rho_1$ in (30), with linear integral $o(1)$. The terminal $3/y_i^2$ is at most $C_R/(\rho_1 B)+3/k^2$ in the regular case and $C(b)/(\rho_1D^2)+3/k^2$ in the exceptional case. Use the post-cut value at a modulus jump. In the first case $B\ge R_{\rm test} w$, so small $\varepsilon,\rho_1$ followed by large $R_{\rm test}$ suffice on integrating (30) with the regular lower norm. In the second use $Z^2\ge(1-o_b(1))L_q$ and (68) from reset. This proves (69). The normalized estimate after cutoff protects every still unactivated entry.

Each counted entry costs $O_R(H)$ in (31) before activation while waiting by (30), and $O_R(H)$ after hit by (9). In cap before assignment or hit it costs $O_R(A_c+1+A_{\rm old}{\bf1}_{s_i\ge s_{\rm old}})$ by contraction, since an old cap requires a leader. For $s_i\le(1-\mu_1)D$, with $\mu_1>0$ small, take $j=\lceil(1+4\epsilon_1)s_i\rceil$ in (33), choosing $(1+4\epsilon_1)(1-\mu_1)<1-\delta_1$. The strict inequality $(1+\epsilon_1)/(1+4\epsilon_1)<1-\epsilon_1$ gives the deadline at activation. The charge below cap from activation to hit or endpoint is bounded by
$$
 (1-\gamma)^2(1+4\epsilon_1)s_i+
 C_R(H+1/\rho_1+1+A_c+A_{\rm old}{\bf1}_{j+1\ge s_{\rm old}}). \tag{70}
$$
Indeed $J_4(u_i)\le\beta U_i^2$ and $U_i\le1-\gamma$ below either cap. The factor $4\beta a_i$ cancels on each axis separately. This permits overlap of the time intervals. A bin touching the old cut has $s_i\gtrsim s_{\rm old}$. All per-entry error terms can be made smaller than any prescribed fixed fraction of that score.

There is at most one higher score by (32). If present on $i$, all remaining counted scores sum to at most $(\mu_1+2\delta_0)D$. Take the union of the other counted entries' intervals from pre-hit activation until hit or charge. On this union pay the entire fourth order gain once at rate $4\beta R$, costing at most $R$ times the sum of their deadline bounds in (33) in log mass units since $a_j\ge1$. On complementary intervals through the high axis's cap or hit, for $|u_i|\ge k^{-10}$ the angular equation gives
$$
 (\log|u_i|)'\ge .9\gamma U_i/6-C_R\left((d_i)_++\max_j(d_j)_-
 +\sum_{j\ne i}(a_j-p_j)_+ u_j^4+1/B+k^{10}\mathcal E\right). \tag{71}
$$
Subtract the direction-square weighted average from $B_i^{\rm ang}$ in Lemma 6, use $1-U_i\ge\gamma$ and drop the favourable complement quadratic. Integrate with $\log\max(|u_i|,k^{-10})$. Below the clip the fourth power is negligible through $k^2$. Each interval costs $O(H)$ in endpoints and the pre-hit integral of $(d_i)_+$ is $O(1+H)$ by (10). Outside the union the transverse terms have only the small-entry, preactivation and learned costs already bounded. Pay the high cap separately. Thus outside the union the charge is $O_R((1+|\mathcal J|)H+1)$ plus cap allowances and the fixed small-entry bound. In particular division by $\gamma$ in (71) leaves the duration charge on the union unchanged.

Take $R\mu_1<.01$ and $\epsilon_1$ sufficiently small compared with $\mu_1,\gamma$. Without a higher score use (70), with $|\mathcal J|\le N_q/(s_c-1)$ and $\sum_{\mathcal J}s_i\le N_q+|\mathcal J|$. With a higher score $w\ge(1-\mu_1)D-1$ on a regular row and the union estimate leaves a fixed margin. Consequently for some fixed $\kappa_R>0$ the total log gain is at most $(1-\kappa_R)w$ on regular rows, and at most $(1-\kappa_R)(1+2\delta_0)D$ on exceptional rows through $T'$. This also covers an empty counted set by the floor on $w$. The strip from $T'$ to $T$ costs $O_R(\Delta_t)=o(D)$ even if $T-s<10\Delta_t$. After a small crossing use (35) times the global log rate. Choose $b$ small for its leading term and the other allowances small separately, leaving gain $\le(1-\kappa'_R)D$ for some $\kappa'_R>0$ on exceptional rows. This step covers all remaining lines regardless of their number or the separation of their weights.

Reset mass is $\le C_R k/m$ per row. By (32) the two contributions to either budget are bounded by
$$
 C_R k\sum_{w\ge s_c/2} e^{-(\kappa_R-2\delta_0)w},
 \qquad C_R k^{21}e^{-\kappa'_R D}. \tag{72}
$$
Both are $o(e^{-10A_c})$ by the choices below. $\square$

**Closure of learning.** The Gaussian events and the sampling event hold simultaneously. From Lemma 4 the switch uses strict old estimates first. The score cut and initial grid use the old diffuse support, and immediate assignments use old unassigned mass. On each succeeding continuous interval allow equality at a first contact. The moment bounds, (12), then the support and lift estimates hold under the provisional tests. The two budgets are used provisionally for distances. The deadlines and (34) now apply, followed by the age and conditional estimates, preliminary and final timing, prediction, (62) and Lemma 16. The strip is paid afresh at each endpoint. All bounds on later events have been used solely to exclude continued waiting over available durations.

At simultaneous assignments charge all continuous incoming masses on the left first, treating a possible hit as waiting up to that limit. Add the entire increment to the poles, its negative double to $l$ and at most $e^{-2A_c}$ times the increment to $J_0^2$. Apply any grid cut afterwards with its pre-cut weights. Newly removed samples were diffuse and their charges include the deviation at that instant. There is no assignment cascade from deletion. Apply the jump inequalities of Lemmas 2 and 5, including the field and rate estimates on the new sets. With a longer history the classification may change, but each injection is counted once at its actual assigned mass. All continuous tests improve and the finitely many jumps have strict slack. The clock closure following Lemma 8 therefore forces the actual last hit.

## 11. Autonomous evolution and exact convergence

**Lemma 17 (end phase).** At elapsed time $k^{100}$ after $t_f$ the normalized actual residual norm is $O_R(k^{-99})$.

**Proof.** Stop cuts and assignments. Evolve the reference autonomously with exact pole rates, splitting each pole among its assigned rows in their current proportions. Put
$$
 B_f=B(t_f),\quad Q_+=s_c/B_f,\quad v=t-t_f,\quad
 \varrho(v)=\mathcal R(t_f+v)/\mathcal R(t_f),\quad u_+(v)=\int_0^v\varrho . \tag{72a}
$$
By (21),(24), $Q_+H=O_R(1/H)$ and the retained sum at $t_f$ is $\gtrsim B_f$. Test (7) and the individual rates with $F_+=K_+ Q_+/(1+.001v)$, of vanishing integral, starting with the actual support bound. Under these tests (25) continues. By (9),
$$
 b_i(t)\asymp\frac{\varrho}{1/b_i(t_f)+u_+},\qquad
 c_o(t)\lesssim\frac{\varrho^{1/\theta}}{1/c_o(t_f)+\int_0^v\varrho^{1/\theta}}
 \lesssim\frac{\varrho}{1/c_o(t_f)+u_+}. \tag{73}
$$
The complement inequality follows by its scalar reciprocal and $\varrho(w)\gtrsim\varrho(v)$ for $w\le v$. Thus the span norm squared on each retained label is $\gtrsim B_f\varrho/(1+u_+)$ and any teacher numerator is $\lesssim s_c\varrho/(1+u_+)$. If $d>k^{200}$ then $Dc_o(t_f)(1+u_+)\lesssim D k^{101}/d=o(1)$. Otherwise $D\le201PH$ eventually, so $S_1=\lfloor\zeta D\rfloor$ for fixed $P$ and $D=O_{\eta,\zeta}(s_c)$. Hence all direction squares are $\lesssim Q_+$ and the sign tail beats every fixed inverse power of $k$.

Forward comparison preserves $m_b=o(1)$. All poles have hit, so (9),(73) give $\max b_i+n_o+c_o+m_b\lesssim(1+v)^{-1}$. Convolving PROOF_WEIGHTS.md (20) successively and then (17) there on each axis gives
$$
 |l|+\max |d_i|+\max |a_i-p_i|+\max b_i+n_o+c_o\lesssim(1+v)^{-1}. \tag{74}
$$
The kernels $\lambda'e^{-\lambda' v}$ for $\lambda'\ge1$ preserve this bound by splitting at $v/2$, and $F_+\le1/(1+v)$ eventually for any fixed $K_+$. Now PROOF_WEIGHTS.md (13) and (6) give errors $O_R(Q_+/(1+v))$ with constants also allowing the fixed support choices, plus negligible sign tails. This closes the envelope for large $K_+$.

The global absolute potential and upper row Hessian of the negative potential are $O_R(1/(1+v))$. For the higher teacher terms a unit tangent $\xi$ has $\xi_i^2\le1-u_i^2$ on the at most four coordinates with $|u_i|>1/2$, controlling the singular second derivative. On the others sum $C\xi_i^2$. For $-V$ drop the nonpositive projected ambient Hessian and bound values and gradients by $C(\max b_i+c_o)$ by covariance Cauchy Schwarz and $|J_4'(x)|\lesssim |x|$. This is the tangent estimate of PROOF_POLY.md (8) with (74). Split segments through zero there. These bounds integrate to $O_R(H)$, preserving polynomial radii and supplying the global curvature used in Lemma 5.

Stop Frobenius distance and omitted real mass at $e^{-A_c}$ each. The field discrepancy under these tests has negligible integral through $k^{100}$, so omitted mass stays $\le k^C e^{-10A_c}$ by (4). Every compared row now evolves in its respective field. The square calculation of (27) with global curvature, no jumps and the omitted mass just bounded gives
$$
 J_0^2\le k^C[J_0(t_f)^2+k^{100}(e^{-2D/5}+k^C e^{-20A_c})]. \tag{75}
$$
Indeed $k^{100}(\sqrt k e^{-A_c}+e^{-2A_c})=o(1)$ controls the nonlinear terms. Both stops improve. At elapsed time $k^{100}$ the reference norm is at most $C(\sum |a_i-p_i|+B+kn_o)=O_R(k^{-99})$ by (74). Sampling and distance add $o(k^{-100})$. $\square$

**Proof of Theorem 1.** Returning to original units multiplies time by $\pi/(2a_*)$ and gives loss $a_*^2/\pi$ times the squared normalized residual norm. The initial interval, at most $k^2$ learning time and Lemma 17 give $L=O(k^{-198})$ by $O(\log d+k^{100})$. This is eventually below both $2^{-584}k^{-110}$ and the fixed local threshold. For $\kappa=\max(1,c_+,1/c_-)$ apply PROOF_THRESHOLD_WEIGHTS.md (1) to the original residual $g_{\rm res}$. It supplies a direction with output differential within $.8\|g_{\rm res}\|_2$ of the residual and squared length $\le C\sqrt k\|g_{\rm res}\|_2$. Pairing gives
$$
 \|\nabla L\|\ge c' k^{-1/4}L^{3/4}. \tag{76}
$$
The field is locally Lipschitz by (4) and the kernel regularity of PROOF.md (4). The residual mean bounds total squared row norm by descent, giving global existence. While loss is positive in the threshold region, $(L^{-1/2})'\ge(c')^2 k^{-1/2}/2$ in original time and $-(L^{1/4})'\ge c' k^{-1/4}\|\dot\Theta\|/4$, where $\Theta$ is the parameter array. Zero loss is stationary. Remaining length is at most $4 k^{1/4}L^{1/4}/c'$ at entry, giving parameter convergence and exact fit by continuity and Gaussian full support.

For (3) the odd residual is linear with vector $b-b_*+(\sum_j |z_j|z_j-\sum_i\omega_i e_i)/2$. It vanishes on the paired subspace with $b$ fixed at its initial value. The even residual is half the absolute residual for $y_j=\sqrt2 z_j$, $j\le m$. Parity kills the linear gradient. Differentiating one row with its partner fixed gives $\nabla_{y_j} L_{\rm abs}/(4\sqrt2)$ by homogeneity of the row derivative, and the partner gradient is opposite. Uniqueness, using also the locally Lipschitz derivative of $z\mapsto |z|z$, preserves pairing. Thus $\dot y_j=-\nabla_{y_j}L_{\rm abs}/4$ and $L_{\rm ReLU}=L_{\rm abs}/4$. $\square$

## 12. Exponents and order of constants

The table gives the scales and the inequalities for which their exponents are chosen. Powers are of $D$ unless the base is shown. Numerical factors in rates and tolerances are fixed constants.

| Scale or exponent | Inequality and use |
|---|---|
| $d^{-B_0},d^P$, $2.99$ | (1) and the settling bounds give $D^3/k\le D^{.01}$ and $D^{2.96}/k\le D^{-.03}$. |
| $(\log D)^{40}$, $.005$, $k^{1/4}$, $k^{-1/2}$ | In the intermediate range $H=o(h)$, $h^2=D^{.01}$. In the large range $D^C=o(k^{1/4})$ for each fixed $C$, and $D k^{1/4}/k=o(k^{-1/2})$ in the start. |
| $h^{30},h^{34},h^{-30}$ | $s_{\rm old}=D^{.85}$, $A_{\rm old}=D^{.83}=o(s_{\rm old})$ in intermediate rank, $H=o(A_{\rm old})$. The initial inverse error in PROOF_WEIGHTS.md (28) is $o(D^{-.15})$. |
| $k^{1/4}$, $.4$, $.6$ | In (12),(13), $U_* B(t)/k\le k^{-1/2}$ and $(1+\nu)/(\nu/\theta-1)<.4$. In (40) the denominator error is $O(a^{-.6}\log(2+a))$. |
| $50,24,-5,-4,5$ | First large scale in Lemma 4. $HD^{-5}\le D^{-4}$, $Dr_*/N_s=O(D^{-25})$, $D^2 H D^5/N_s\le D^{-42}$. The all-row integral $O(D^{-3}\log D)$ gives timing error $O(D^{-2})$ and transverse error $O(D^{-3})$. |
| $2.96,2.8,h^{-6},h^{-5},h^{10}$ | First intermediate scale. $hr_*/N_s=O(D^{-.155})$, $h^{-5}\log h=O(D^{-.02})$, $D^2 h^{11}/N_s=D^{-.905}$. Unweighted transition fraction $O(D^{-.025})$ and $D^{-2}$ waiting pole cutoff give the $D^{-.024}$ relaxation bound. |
| $.3,.2,h^8,h^9$ | In the old intermediate enclosure $D^{.2}+h^8=o(D^{.3})$, $D^3/N_s=O(h^8)$ and $D^2 h^9/N_s=O(D^{-.915})$ in (20). |
| $D^{-12},h^{-12},h^{-25},h^{27},1.1$ | In (15),(18) the delay error is $O(h^{-17})$ and $\log$ family size $O(h^{27})=O(D^{.135})=o(D^{1.1})$. The refined mesh $D^{-.10}$ uses the full $D^{-.085}$ delay allowance. |
| $H^{3/2},H^2$ | (21) gives $H_*/S_1^2\gtrsim H^{1/2}$ and $H_*/s_c\gtrsim H^2$ in (24). |
| $k^2,k^{-6},k^8,k^9,k^3,k^{20},k^{21}$ | At most $1+k^8$ cuts, rounding error $O(k^{-5})$ and log list cost $O(k^9\log k)$. In (32) $k^3$ beats log mesh $O(k\log k)$ and $m e^{-6\lfloor D/5\rfloor}=o(1)$, giving the second prefactor of (72). |
| $k^{-1000}e^{-20A_c}$, $M^{-10},M^{-110}$ | Grid losses fit by $H_*\gg H+A_c$. In (26),(27) $k^{100}\sqrt k M^{-110}=o(1)$. |
| $e^{-.4\eta_oD},e^{-.7\eta_oD},e^{-.8s_c},e^{-.9s_{\rm old}}$ | Start, old mass fractions and new cut costs in Lemmas 4 to 6. Polynomial factors fit by $H\ll s_c$ with sufficiently small fixed ratio and by the old assignment choices. |
| $e^{-.3D},e^{-D/5},e^{.6D}$ | Sampling uses $m e^{-2D/5}=e^{.6D}$ and $M^C e^{.3D}=o(e^{.6D}/M^C)$ for large $P$. |
| $e^{-10A},e^{-3A},e^{-2A},e^{-A},e^{-A/2}$ | The jump cost in (27) is $\le e^{-12A}$, hence $J_0\le M^C e^{-6A}$ and $\mathcal E\le e^{-5A}$. The old direction precision and $e^{-1.8A_c}$ forcing allow additive $e^{-.9A_c}$ in (46). |
| $k^{L_{\rm cut}},k^{21},k^{-20},k^{-10},k^{-80},k^{-100}$ | $D^{60}\le k^{21}$ and $k^{C_1+2+42-2L_{\rm cut}}=o(k^{-40})$ in Lemma 6. The clip in (71) costs at most $k^2 k^{-40}$. Integrated forcing in (30),(49) fits by the choice of $P$. |
| $2,52,10,51$ | (34) gives $B\gtrsim bD^2$ and $T-s\le D^{52}$. In Lemma 9 $D^{10+2-50}=D^{-38}$ and $D^{50}=o(D^{51})$. |
| $75,125,-10,-11,-12$ | In (41) at most $O(D^{50+75})$ exceptional moments and $D^{52-75}=o(1)$. Off $I$ ages $\ge D^{10}$ give maximum $O(D^{-10})$, signed error height $O(D^{-11})$ and height times relative sum $O(D^{-12})$ in (43). |
| $.1,.56,-30,-32,-28$ | (37) uses $\log(\#\text{specifications})=o(D^{.1})$. In (39) the fine log row cost is $O(D^{.56})$ and parameter meshes have error $O(D^{-28})$ even with the rescaling in Lemma 13. |
| $1.998,.001,.02,.03,.5,.51$ | $r\log^C D=o(D^2)$, $D/\sqrt r=D^{.001}$. Raw costs $D\sqrt{D/N_s}\le D^{.02}$ and $D\sqrt{D/(bD^2)}=O_b(D^{.5})$ fit (44) and its old bound. |
| $2.72,-.12,-.09$ | In (48) the Bernstein exponent is $2.72-.12-2=.60$ and $D^2/n_0=D^{-.72}=o(D^{-.09})$. Old coefficient tolerances $D^{-10},h^{-20}$ fit. |
| $.14,.16,-.08,-.07,2.65$ | (50) has row powers $1+(1-2.72)/2=.14$ and $1+(.56-2.72)/2=-.08$, preliminary column power $1-2.65/2=-.325$. The old $h^{-15}=D^{-.075}$ fits the preliminary fine error. |
| $3.008,3.004,-1.002$ | Short clock powers $(.56-3.008)/2=-1.224$, $-3.004/2=-1.502$, $2-3.008=-1.008$. Thus $HD^{-1.002}\le D^{-.002}$ and $D^{3.004}=o(n_1)$. |
| $3.2,-1.07,-.06$ | Stronger preliminary short powers $-1.32,-1.325,-1.2$ beat $-1.07$. Elsewhere $D^{.005-.07}=o(D^{-.06})$ and $D^{2.65}/n_0=D^{-.07}$. |
| $1.3,1.9,-.42,-.024,.44,-.016$ | In (51) $D^{3.2}/L_a=D^{1.9}$, $D L_a/n_0=D^{-.42}$, $D/L_a=D^{-.3}$. The scalar difference gains $D^{-.44}$ and $.001-.024=-.023<-.016$ in (52). |
| $-.1,60,.9,.91,.96,.97$ | (55),(57) have terminal cost $O_b(D^{.1}+D^{2-120})$ on the new part and series cost $O_b(D^{.9})$. The bin slack dominates $D^{.91}$ and the charge error $D^{.97}$ fits (61). |
| $10,-.12,.88,.89$ | At $D^{10}$ rows the worst raw average is $o(D^{-.12})$. In (57) $D^{1-.12}=o(D^{.89})$ and the integrated fourth moment cost is $O_b(D^{.51})$. |
| $.992,-.991,.999,.9995$ | $3.008-2-.016=.992$, $3.008-2-3=-.992$ for clock rounding, also $O(D^{-.991})$. In (56) the converted powers are at most $.721+o(1)$. $D^{.992}+g_D=o(\Delta_t)$ and the grid log cost is $O_b(D^{.001}\log D+\log(\# I))$. |
| $.97,2.975,1.985,1.9755$ | In (63) $2+.005+.97=2.975$, $2.975-.02-.97=1.985$ and $2.975-.9995=1.9755$, both losses below $2$. |
| $1.002,3.005,2.006,-1.004$ | In (64) $3.004+.001<3.008$. In (65) to (67) $D/E=o(1)$, $n_1/E=D^{2.006}$, $E^2/n_1=D^{-1.004}$ and $\Delta_t/D^2=D^{-1.0005}$. |
| $k^{200},k^{101},k^{100},k^{-99},k^{-198},k^{-110}$ | In (73) $D k^{101}/d=o(1)$ for $d>k^{200}$. At $v=k^{100}$ the residual is $O(k^{-99})$, so $O(k^{-198})<2^{-584}k^{-110}$ eventually. |

All constants are fixed before the dimension tends to infinity. The following order allows all strict inequalities simultaneously.

| Order | Constants | Choice |
|---|---|---|
| 1 | $B_0,c_-,c_+,R$, integral allowance and $\epsilon$ | Use allowance one in Lemma 2, take $\epsilon\le.005$ small for absorption and fix the forward, local and curvature bounds. Reserve separate fractions of the integral for the two learning intervals and continuation. |
| 2 | $\gamma,\mu_1,\kappa_R,\kappa'_R$ | Take $0<\gamma<.01$, $Rb_0\gamma<.02$ and $R\mu_1<.01$. Reserve a saving much smaller than $1-(1-\gamma)^2$ and the high score margin, leaving room for the strip and (35). Reserve per-score errors small also after multiplication by $R$. |
| 3 | $b,C(b),c,\omega,c'$ | Choose $b$ small for the leading term of (35) times the global log rate. The $.8D$ bin with fixed preliminary tolerance gives (34) independently of finer choices. Use this bound plus one for $D\int dt/L_q$ in (62). Choose $c,\omega$ small for the cubic estimates and $c'$ for the extended scalar law. Fix the positive lower bin fraction in (53),(57) using (34) and $c$. |
| 4 | $\delta_0,\delta_1,\epsilon_1,\varepsilon,\rho_1,R_{\rm test}$ | Take $\delta_0$ much smaller than both savings and both score fractions. Take $\delta_1,\epsilon_1$ small for (45) with $\varepsilon'\le c/10$, (69),(70) and $(1+4\epsilon_1)(1-\mu_1)<1-\delta_1$. Then take small transverse and regular tolerance $\varepsilon$, small $\rho_1$, and large $R_{\rm test}$ for (32),(69). |
| 5 | Old cuts, $C_b,C_0,c_3,K_o,K_2,\eta_o,C_4,\alpha_o$ | Choose the Gaussian norm and subset constants of PROOF_WEIGHTS.md Lemmas 7 and 8, including $\varepsilon_0$, and $C_b$ by (30) there. Take $C_0$ large for (19), $c_3<.89(.7)/(2R)$, large envelope constants then $\eta_o<.05$ small for the old integral. Fix $C_4$ with delay slack and $\alpha_o$ small for the old budgets, $12\alpha_o<.4\eta_o$, the per-score errors and (35). |
| 6 | $\zeta,c_0,K,\eta$ | Take $\zeta$ small for the separations following (21), the clock at $s$ and all required bins including $\sqrt b D$. Fix $c_0$ by (12), then the grid and support constants and large $K$ by (24). Choose $\eta$ small for (23), $100\eta$ in the cubic bound and $s_c<\min(c,\omega)D$. |
| 7 | $C_*,C_2,C_3,C_5,K_+,L_{\rm cut},\alpha$ | Use the light list for $C_*$, the upper delays for $C_2,C_3$ and $C_5>C_2+C_4+10$. Choose $K_+$ for (74), then all polynomial bounds and the cutoff exponent. Take $\alpha$ small for (27),(35),(70),(72) and $C_R A_c$ below the minimum growth time in (58). |
| 8 | $P$ | Take a sufficiently large fixed exponent for the Gaussian unions, interpolation, initial errors and all polynomial losses. Use $H/D\le1/P$ and $H/S_1\lesssim H^{-1/2}+1/(\zeta P)$, in particular $21H+10A_c<\kappa'_R D/2$ and $(\kappa_R-2\delta_0)s_c/2>2H+10A_c$. Only fixed small upper bounds on these ratios are required. |
