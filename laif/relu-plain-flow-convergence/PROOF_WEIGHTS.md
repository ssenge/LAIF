# Learning orthogonal teachers with bounded positive weights

## Statement

Fix $B_0\ge1$, $0<c_-\le c_+<\infty$ and $1\le R<\infty$. In dimension $d$ fix an orthonormal frame $(e_j)_{j\le k}$, weights $\omega_j\in[c_-,c_+]$ and $S_0\in[d^{-B_0},B_0d]$. Write
$$
 a_*=\min_j\omega_j,\qquad a_j=\omega_j/a_*\le R,\qquad
 m=\lceil d^P\rceil,\quad D=\log m,\quad D^{2.99}\le k\le d.                  \tag{1}
$$
All logarithms are natural. Write $v_\pm=\max(\pm v,0)$ and use $|\cdot|$ for absolute value or Euclidean length. We use two ranges and the following lower tail conditions. Round counts upwards.

* In the large range $\log k>(\log D)^{40}$ put $h=\log k$, $N_1=\lceil D^{50}\rceil$, $N=\lceil D^3h^{1.1}\rceil$. At least $\exp(h^{.62})$ indices must have $a_i-1\le1/D$. One may replace $1/D$ by $C_{\rm band}/D$ for a fixed $C_{\rm band}>0$, included among the fixed bounds. Alternatively use the deterministic test (3) below.
* In the intermediate range $\log k\le(\log D)^{40}$ put $h=D^{1/200}$ and $N=\lceil D^3/h^8\rceil$. At least $2N$ indices must have $a_i-1\le h^2/D$.

Here is the scalar function for the alternative test. For a standard normal $Q$ conditioned on $Q^2\le .2D$, define $f(q,z)$ on that support, for $|z|\le1.8/D$, by
$$
 f(q,0)=q/(\mathbb E Q^2)^{1/2},\qquad
 \partial_z f=f(f^2-m_4)/6,\qquad m_4(z)=\mathbb E f(Q,z)^4.
 \quad H_0(z)=\exp\left(-\int_0^z m_4/3\right),\quad
 R_0(z)=\int_0^z H_0(v)\,dv .                                             \tag{2}
$$
Continue $R_0$ to the right by its tangent. With $F_s$ the distribution function of half the square of an unconditioned standard normal, set
$$
 t_i(x)=D^2 R_0(a_i^2 x/D^2),\qquad
 \mathcal N(x)=\sum_{i=1}^k F_s(3D^2/(2t_i(x)))^m,\quad x>0.
 \qquad
 \mathcal N^{-1}(D^{-2})-\mathcal N^{-1}(4N_1)\le h^{-.58}.                 \tag{3}
$$
Only the large range uses (3).

For $X\sim N(0,I_d)$ consider the absolute value model
$$
 F_\Theta(X)=\sum_{i=1}^m |z_i|\,|z_i^TX|,\quad
 F_*(X)=\sum_{j=1}^k\omega_j |e_j^TX|,\quad
 L=\tfrac12\mathbb E(F_\Theta-F_*)^2,\quad
 z_i(0)=y_i^0\sim N(0,S_0 I_d/(md))                                      \tag{4}
$$
with independent starts. Use Euclidean gradients on all parameters. Use the Frobenius norm on row arrays. For independent copies $X_1,X_2,\ldots$ independent of the start, $L_n$ replaces expectation by the average over the first $n$. Let $\mathcal D_n$ consist of derivatives of this formula allowing independent slopes in $[-1,1]$ at zero for each observation and row, with zero differential for a whole zero row. An empirical flow is an absolutely continuous solution of $\dot\Theta\in-\mathcal D_n$ almost everywhere. Include also the smaller inclusion using the closed convex hull of limiting gradients at differentiability points. A full batch step of size $\eta_{\rm step}$ subtracts $\eta_{\rm step}g$ with any $g\in\mathcal D_n$.

**Theorem 1.** For all sufficiently large fixed $P$ depending on the fixed bounds, under (1) and the indicated tail condition the following conclusions hold as $d\to\infty$.

1. With probability $1-o(1)$ population gradient flow has $L\le2^{-584}k^{-110}$ by time $O(\log d+k^{100})$ and the parameter vector converges to an exact fit.
2. For population ReLU use
$$
 b^TX+\sum_{i\le2m}|z_i|(z_i^TX)_+,\qquad
 b_*^TX+\sum_{j\le k}\omega_j(e_j^TX)_+ ,
 \quad z_i(0)=-z_{m+i}(0)=y_i^0/\sqrt2,\quad
 b(0)=b_*+\tfrac12\sum_j\omega_j e_j .                                    \tag{5}
$$
Here $i\le m$ in the initialization, $b_*$ is arbitrary and all parameters are trained freely. The same conclusion holds with one quarter of the loss level and four times the time.
3. For absolute values and any fixed $q_{\rm acc}>0$ there are fixed $T_{\rm hor},H_{\rm err},C_{\rm emp}>0$. On a single initialization event of probability $1-o(1)$ every absolutely continuous trajectory on $[0,d^{T_{\rm hor}}]$ from (4) satisfying
$$
 \dot z_i=-\nabla_i L+\mathfrak e_i,\qquad
 |\mathfrak e_i|\le d^{-H_{\rm err}}|z_i|\quad\text{a.e.}                   \tag{6}
$$
has $L\le d^{-q_{\rm acc}}$ throughout the last unit. Jointly over inputs and initialization, with probability $1-o(1)$ simultaneously for **every** $n\ge\lceil d^{C_{\rm emp}}\rceil$, all empirical flows have this population accuracy at $d^{T_{\rm hor}}$ and all full batch runs of step $d^{-C_{\rm emp}}$ at index $\lfloor d^{C_{\rm emp}+T_{\rm hor}}\rfloor$. All these runs start from the same draw in (4). Both inclusions admit global solutions. A prescribed slope rule in continuous time is covered whenever a solution exists.

Failure bounds are uniform over admissible deterministic data. The event may depend on the list and frame, which are fixed before sampling. The width assertion concerns fixed polynomial exponents only. Tests are evaluated at the chosen width. The empirical assertion concerns finite time. The theorem leaves out lists failing the stated tests, smaller unequal ranks, growing ratios and empirical flow of unrestricted ReLU rows.

**Corollary 2.** A fixed positive fraction at the minimum suffices, in particular for any two-valued list with such a fraction at its smaller value. Indeed $\exp(h^{.62})=o(k)$ in the large range, and in the intermediate range $D=h^{200}$, $k\ge h^{598}$ and $N\sim h^{592}$.

For an equally spaced list including both endpoints of $[1,1+w]$, $w>0$, the number within $v$ of one is $\min(k,1+\lfloor(k-1)v/w\rfloor)$. Thus every bounded length passes eventually in the large range. In the intermediate range $w\le10^{-4}$ and $k\ge D^4/h^{10}$ suffice. At $w=1$ and $k=\lceil D^4/h^{10}\rceil$ the count is only $(1+o(1))N$. A constant list is covered by Corollary 2.

## Proof outline and scalar preliminaries

A restricted Gaussian population supplies a diffuse background. Each exceptional sample row is followed individually until very close to a teacher line. Its mass then enters the comparison on that line. The key common quantity is the total mass deficit. Its positive part has bounded integral even over long intervals. This controls the remaining background after each line gains substantial mass. We time the growth of large coordinates by inverse squares and count the lines in transition. This count makes the common deficit small at every time. Near the end we use the remaining background to force the last entries, bound the mass spent on assignments and let the comparison evolve autonomously. All comparisons are on the elapsed history, so they also apply under (6).

In the proof $C$ and $c$ denote positive upper and lower constants which may change between occurrences. These and the constants in $\lesssim,\asymp$ may depend on the fixed data and previously chosen constants. All asymptotic estimates are uniform on the histories under discussion. Put $M=d$ in the large range and $M=k$ in the intermediate range. Eventually $\log k\le h\le D$ and, in the intermediate range, $d$ exceeds any fixed power of $k$. We keep $\log k$ in estimates that will be exponentiated.

**Lemma 3 (scalar normalization).** Equation (2) has a unique continuous solution with $\mathbb E f^2=1$, $|f|\asymp |q|$, $|\partial_z f^2|\lesssim D^2$ and $m_4=3+O(D^{-1})$. On its original domain
$$
 3H_0(z)/f(q,z)^2=3\mathbb E Q^2/q^2-R_0(z)\quad(q\ne0),\qquad
 R_0(z)=z-z^2/2+O(D^{-3}).                                                \tag{7}
$$
For $0\le x\le2D$, even with the extension, $t_i'=a_i^2(1+O(D^{-1}))$ and $t_i=a_i^2 x+O(1)$.

**Proof.** The equation is locally Lipschitz on continuous functions of the compact label. Differentiating the second moment gives $m_4(1-\mathbb E f^2)/3$. Until $|f|=2|q|$ on a nonzero label the fourth moment is bounded. Forward comparison with $f'=f^3/6$ in modulus loses at most $.2(1.8)/3+o(1)$ of the initial inverse square. Backwards the linear growth rate in modulus is bounded by $m_4/6$. These estimates give continuation, both comparisons with $|q|$ and the derivative bound, with zero preserved. Gaussian sixth moments bound $m_4'$ and the discarded tails at zero are exponentially small. Differentiating the first identity proves it, and integration gives the second and the derivative assertions. In particular the inverses in (3) exist for large $d$. $\square$

## Field and moment estimates

Divide rows by $\sqrt{a_*}$ and use time $2a_*t_{\rm orig}/\pi$, writing primes for this time derivative. Use $S_0/a_*$ for the initial scale. Write $\widehat z=z/|z|$ for a nonzero row. For a row $z$ let $r=|z|^2$, $u=z/|z|$, $\psi_u=|u^TX|/\sqrt{2/\pi}$. An output in these units is the sum or integral of $r\psi_u$. The residual is the student output minus $\sum a_j\psi_{e_j}$. The original loss is $a_*^2/\pi$ times the squared norm of the normalized residual in Gaussian $L^2$. The potential $\mathcal H(u)$ is the inner product of that residual with $\psi_u$. By PROOF.md (1) to (4),
$$
 \langle\psi_u,\psi_w\rangle=1+J(u\cdot w),\quad
 J(x)=\sqrt{1-x^2}+x\arcsin x-1,\qquad
 u'=-\nabla_s\mathcal H,\qquad (\log r)'=-4\mathcal H,                     \tag{8}
$$
where $\nabla_s$ denotes spherical gradient. For total student mass $S$ and $A_0=\sum a_i$, autonomous evolution satisfies
$$
 4S(A_0-\pi S/2)\le S'\le4S(A_0+b_0\max a_i-S),\qquad b_0=\pi/2-1          \tag{9}
$$
by $0\le J(x)\le b_0 x^2$ and orthogonality. The kernel gradient is jointly Lipschitz and the spherical Hessian Lipschitz under parallel transport by PROOF.md (4) and its proof. On compact label sets the equations for lengths and directions are locally Lipschitz in the supremum norm. The upper mass bound and bounded log rates give continuation, also with bounded nonnegative prescribed line masses added to the student field, since they decrease mass growth. We concatenate at finitely many jumps.

Write $H=J-x^2/2$, $G(x)=H'(x)/x$ by continuity, $\beta=H(1)$, $\delta=2\beta=\pi-3$, $g=1+\delta$, $\theta=\delta/g$. The positive series gives
$$
 0\le H(x)\le\beta x^4,\qquad x^2/6\le G(x)\le b_0 x^2,\qquad G(x)=x^2/6+O(x^4). \tag{10}
$$
Use a background measure $\mu$ of mass on directions, invariant under separate coordinate reflections and under permutations in the orthogonal complement $o$ of the teacher span. Complete the frame to an orthonormal basis. Set
$$
 b_j=\int w_j^2\,d\mu\ (j\le k),\quad c_o=\int w_i^2\,d\mu\ (i>k),\quad
 kn=(d-k)c_o,\quad B=\sum_{j\le k}b_j . \tag{10a}
$$
For $k=d$ set $n=c_o=0$ and omit all complement terms and tests. Put additional masses $p_j$ on the teacher lines, called poles. Write $X_j=b_j+p_j$, $d_j=X_j-a_j$, $S=\sum X_j+kn$, $l=2(A_0-S)$. Sums without an indicated range in the field are over teachers. By diagonal covariance,
$$
 \mathcal H=-l/2+\tfrac12\sum d_i u_i^2+\tfrac{c_o}2|u_o|^2-\sum(a_i-p_i)H(u_i)+V(u),
 \quad V(u)=\int H(u\cdot w)\,d\mu(w).                                    \tag{11}
$$
Symmetry keeps lines stationary in angle. For $V_i=\partial_i V$ projection gives
$$
 (\log|z_i|)'=l-d_i+R_i,\quad R_i=(a_i-p_i)G(u_i)-V_i/u_i+C(u),
 \quad C(u)=\sum_j(a_j-p_j)(2H(u_j)-u_jH'(u_j))-2V+u\cdot\nabla V .         \tag{12}
$$
Off the span use $c_o$ for $d_i$ and omit the $G$ term. Use the multiplicative equation at zeros. At a zero test coordinate the paired derivative vanishes by reflection. Its quotient is understood by continuity of the spherical Hessian. Let $f_i$ be the $z_i^2$ weighted average of $R_i$ on background labels, with $f_o$ for a complement coordinate. The notation $f_i$ always means this rate, whereas $f(q,z)$ denotes (2).

If every background direction square is $\le Q_b$, PROOF_ALL.md (4) gives on every unit test
$$
 |V_i/u_i|\le C\max_j\int w_i^2w_j^2\,d\mu+CS e^{-c_1/Q_b}
 \le C Q_b\int w_i^2\,d\mu+CS e^{-c_1/Q_b}.                             \tag{13}
$$
Indeed pairing sign $i$ gives the quotient of the difference of $H'$ at the remaining signed sum plus and minus $|u_iw_i|$, times $|w_i|/(2|u_i|)$. On arguments of modulus at most $1/2$ use $H''(x)=O(x^2)$ and average the signed second moment. Else the quotient is bounded by reflection through angle $2\arcsin|u_i|$ and the signed sum has exponential moment at most $\exp(\lambda^2 Q_b/2)$. Also $0\le V\le u\cdot\nabla V$.

**Lemma 4 (positive integral and fast relaxation).** Start a time interval of length at most $2k^{100}$ with positive background moments, no poles and
$\omega_0=|l(0)|+\max|d_i(0)|+n(0)+c_o(0)=o(1)$. Suppose
$$
 b_i'=2b_i(l-d_i+f_i),\quad c_o'=2c_o(l-c_o+f_o),\quad
 p_i'=2p_i(l-d_i+\delta(a_i-p_i)+f_i^p).                                  \tag{14}
$$
Allow finitely many positive injections into the poles of total mass $I_{\rm inj}=o(1)$, leaving $b_i,c_o$ continuous. All errors in (14) have modulus at most $F=o(1)$ with $\int F\le1$. Assume provisionally
$$
 |l|\le\epsilon,\qquad n+c_o\le\epsilon .                                    \tag{15}
$$
There is a fixed $\epsilon\in(0,.005]$ for which $\int l_+\lesssim1$ and $n+c_o=o(1)$. A hit is the first time $\sigma_i$ when $p_i\ge.1$, with missing time infinite. A line waits before its hit and is called learned from its hit onwards. Then
$$
 d_i\ge-.01,\quad d_i-\delta p_i\le.01,\quad b_i\le a_i+.01,\quad
 X_i<1.18a_i,\quad b_i\ge.89\ \text{before hit}.                          \tag{16}
$$
There is no return below $.1$. If also $\sup_t k^{-1}\sum p_i b_i=o(1)$ then $|l|=o(1)$ throughout.

**Proof.** With $D_i=b_i+gp_i$ and $s_i^*=\delta p_i b_i/D_i$, addition gives
$$
 d_i'/2=X_i l-D_i(d_i-s_i^*)+O(X_iF),\qquad
 l'/4=-Sl+\sum D_i(d_i-s_i^*)+kn c_o+O(SF).                                  \tag{17}
$$
The first error has constant one. A jump $J_i$ adds $J_i$ to $d_i$ and the combined jump in $l$ is $-2\sum J_i$. At $d_i=-.01$ the drift is positive. For $Y=d_i-\delta p_i$,
$$
 Y'/2\le(a_i+Y)(l+F-Y)+\delta p_i[(1-\delta)(a_i-p_i)-(a_i+Y)] . \tag{17a}
$$
This points down for $Y\ge.009$ and jumps add at most $I_{\rm inj}$ in total. This proves (16) using $b_i+(1-\delta)p_i\le a_i+.01$. The pole half log speed for $0<p_i\le.1$ is at least $\delta(a_i-2p_i)-.015-F>.05$. This proves persistence and, before hit, $p_i(s)\le .1e^{-.1(v-s)}$ up to any waiting endpoint $v$, taking the left limit at a hit. In particular its waiting integral is at most one.

Put $I=\int l_+$. For total variation including atoms we first prove
$$
 \operatorname{Var}(s_i^*)\le C(1+\epsilon I).                             \tag{18}
$$
All constants here are uniform for $\epsilon\le.005$. Suppress the index. The partial derivatives in $b,p$ are $\delta g p^2/D_i^2,\delta b^2/D_i^2$. Both are bounded, the first also by $Cp$ and the second by $Cb$ since $D_i\ge.99$. Between jumps $|b'|\le Cb$ and $|p'|\le Cp$. Thus before hit variation costs $C\int p$ and atoms cost $CI_{\rm inj}$ including a jump over $.1$. After hit $w=b p^{-1/g}\asymp b$ has downward jumps and
$$
 w'=2w[\theta(l-b)+f_i-f_i^p/g]. \tag{18a}
$$
Integration gives $\int b(b+l_-)\le C(1+\int b l_+)$. Use $b l_+\le\lambda b^2+l_+^2/(4\lambda)$ with sufficiently small fixed $\lambda$ and $\int l_+^2\le\epsilon I$. Thus both $\int b(b+l_-)$ and $\int b l_+$ are $O(1+\epsilon I)$. By (17),
$(d_-)'\le-2D_i d_-+2X_i(l_-+F)$ with downward jumps. The product $bd_-$ has damping at least one since $2D_i\ge1.98$ and $b'/b\le2(.005+.01+F)$. Integration bounds $\int bd_-$ by $C(1+\epsilon I)$, and the signed equation for $b$ gives the same for $\int bd_+$. Since $a-p=b-d$, we have $|p'|\le C(|l|+|d|+b+F)$ and $|b'|\le2b(|l|+|d|+F)$. Thus the derivative cost after hit is at most $Cb(|l|+|d|+b+F)$. This proves (18).

Put $E_i=d_i-s_i^*$. Set $L_E=\sum(E_i)_++l_+/2$. Between jumps
$$
 L_E'\le-L_E+CkF+\sum |(s_i^*)'|,\qquad
 (l_+)'\le-2k l_++C(L_E+kn c_o+kF).                                        \tag{19}
$$
For $l\le0$ differentiate the positive parts using (17). For $l>0$ use $\sum d_i=-kn-l/2$ to write $L_E=\sum(E_i)_--kn-\sum s_i^*$. Negative parts have damping at least $1.98$ and favourable common term. The extra $kn$ in their sum absorbs $-(kn)'\le2kn(c_o+F)$. Where $E_i<0$ the two derivatives of $s_i^*$ cancel, elsewhere pay one absolute derivative. Derivatives on zero sets vanish almost everywhere. The second inequality follows from $S\ge.99k$ and bounded $D_i$. Atoms cost $CI_{\rm inj}$ in the first inequality and have no positive cost in the second. Also $\int n c_o\le n(0)/2+\epsilon I+\epsilon\int F$ by (14). Integrate (19) in order using (18). This gives $\int L_E/k\le C(1+\epsilon I)$ and then $I\le C(1+\epsilon I)$. Choose $\epsilon$ so the last coefficient $C\epsilon\le1/2$. Integrating the complement log equation now gives $n+c_o\lesssim n(0)+c_o(0)$.

Finally write $L_d=\sum(d_i)_++l_+/2$ and $m_b=k^{-1}\sum p_i b_i$. The same two sign cases applied directly to $d_i$ give
$$
 (L_d/k)'\le-L_d/k+C(F+m_b),\qquad
 (|l|)'\le-k|l|+Ck(L_d/k+n+m_b+F).                                      \tag{20}
$$
The source $2\delta p_i b_i$ costs only in the positive parts. For the second bound use $\sum|d_i|\le2L_d+kn+|l|/2$ in (17) and absorb $O(|l|)$ for large $k$. Total jump costs are $CI_{\rm inj}/k$ and $2I_{\rm inj}$. Convolving at rates one and $k$ proves the assertion. $\square$


**Lemma 5 (forward and age bounds).** Under the hypotheses of Lemma 4, without the extra hypothesis on $m_b$, put
$\mathcal R(t)=\exp(2\theta\int_0^t l)$, $B_g=(\prod b_i)^{1/k}$, $\nu=1+1/(2k)$. For $s\le t$,
$$
 \mathcal R(t)\lesssim\mathcal R(s),\quad b_i(t)\lesssim b_i(s),\quad
 n(t)+c_o(t)\lesssim(1+t)^{-1},\qquad
 b_i(t)\asymp\frac{\mathcal R(t)}{\mathcal R(s)/b_i(s)+\int_s^t\mathcal R}
 \lesssim\frac1{1+t-s}\quad(s\ge\sigma_i).                                 \tag{21}
$$
With $Z_i=b_i+gp_i-ga_i$ and $\alpha_i=(a_i-p_i)b_i$,
$$
 \int\max_i(Z_i)_+\lesssim1,\quad
 \int(|l|+\max_i(d_i)_-)+\int_{\sigma_j}^t|a_j-p_j|\lesssim1+\log k,\quad
 \int|\alpha_j-a_j^2{\bf1}_{v<\sigma_j}|\,dv\lesssim1+\log k .             \tag{22}
$$
All integrals end at the current time, with empty intervals contributing zero. Before hit,
$$
 |b_i(t)-a_i|\lesssim \omega_0 e^{-t}+
 \int_0^t e^{-(t-v)}(|l|+F)(v)\,dv+p_i(t).                                 \tag{23}
$$

**Proof.** The first comparison follows from the positive integral bound obtained with (19). After hit multiply $\mathcal R$ by the exponential of the accumulated error in $\log w$ and of its log jumps, starting at $s$. This factor is bounded above and below since $\sum\Delta\log p_i\le10 I_{\rm inj}$. For the resulting $\mathcal R^*$, $\mathcal R^*/w$ is continuous with derivative $2\theta\mathcal R^* p_i^{1/g}$. Integration gives (21) for $b_i$, since the integral in the denominator dominates a constant times $(t-s)\mathcal R(t)$. Before hit use (16), also at the hit for continuous $b_i$. In particular $b_i(t)\gtrsim\mathcal R(t)/(1+t)$.

Averaging the log equations gives $(\log B_g)'=2(\nu l+n)+O(F)$. Subtract $1/\nu$ times this from the complement log equation. For $m_o=n+c_o$,
$$
 m_o(t)=\frac{H_o(t)}{1/m_o(0)+2\gamma_o\int_0^t H_o},\quad
 H_o=(B_g/B_g(0))^{1/\nu}\exp\left(\int_0^t O(F)\right),\quad
 \gamma_o=(c_o+n/\nu)/(c_o+n)\in[1/\nu,1].                                    \tag{24}
$$
The ratio $\gamma_o$ is constant. The forward upper bound for $B_g$ proves (21) for $m_o$. Hence $B_g=\mathcal R^{\nu/\theta}\exp(O(1+\log k))$ over this horizon. Taking geometric means in the lower bound for $b_i$ gives $\mathcal R\ge k^{-C}$ since $\nu/\theta>1$. Thus $\int |l|\lesssim1+\log k$ and $b_i$, and the complement moments relative to their initial values, are bounded below by $k^{-C}$.

Since $d_i=(Z_i+\delta b_i)/g$ and the pole half rate is $l-Z_i+f_i^p$, on $Z_i>0$ we have $Z_i'/2\le D_i(l_++F-Z_i/g)$. Convolution with a common exponential, allowing $g$ times the sum of all jump measures, bounds the integral of the maximum positive part by a constant. Also $g(p_i-a_i)=Z_i-b_i$. The negative deviation inequality in Lemma 4 similarly bounds $\int\max(d_i)_-$. Integrating the signed pole log equation after hit now bounds the absolute integral of $a_i-p_i$, using bounded endpoints and log jumps, the excess bound and the age integral of $b_i$. Before hit the equation for $b_i-a_i$ has damping $2b_i>1$ and forcing $2b_i(l-p_i+f_i)$. Use the backwards exponential bound for $p_i$ to get (23). Integrate $a_i(b_i-a_i)-p_i b_i$ in absolute value before hit and use (21) after hit. This proves (22). $\square$

## Gaussian labels and the initial interval

In row equations $z_i$ denotes coordinate $i$ of the row $z$ under discussion. For arrays indexed by rows, as in (4) and (6), $z_i$ denotes the whole row. Use independent standard normal label vectors $q$ in the completed frame, one per row, retaining their radii. Sample rows are continuum rows divided by $\sqrt m$. A restriction of the continuum keeps the original Gaussian measure on the remaining labels. The mass measure weights it by $r$. A test row follows the same deterministic field even if excluded. Write
$$
 s_i=q_i^2/2,\qquad \xi(q_i)=3D^2/q_i^2,\quad M_i=\max_{\rm rows}s_i,\quad
 \xi_i=3D^2/(2M_i). \tag{24a}
$$
Scores, maxima, bins and leaders refer to teacher coordinates only. A column means one teacher coordinate across rows. Its winner attains $M_i$. In the intermediate range set $s_0=D/h^{30}$, $A=D/h^{34}$, $\rho=h^{-40}$. In the large range set $A=\alpha D$ for a small fixed $\alpha>0$.

**Lemma 6 (label events).** With probability $1-o(1)$ all coordinate squares are at most $4D$, teacher square sums are $k(1+O(\sqrt{D/k}))$, and all $M_i\in[D-4\log D,1.01D]$. A score above $.95D$ excludes another above $.1D$ in the same row. Every column has more than $2\lceil D^{24}\rceil$ rows above $D-100\log D$ in the large range. In the intermediate range $M_i=D+O(h)$, there are more than $2\lceil D^{2.8}\rceil$ rows per column above $D-10h$ with all other teacher scores $\le Ch$, and a score at least $D-D^{.3}$ forces all others to be $O(D^{.3}+h)$.

In the intermediate range put $\mathcal J=\{i:s_i\ge s_0\}$, $n_i=\lfloor s_i\rfloor$. Simultaneously
$$
 |\mathcal J|\le2D/s_0,\quad \sum_{\mathcal J}s_i\le D+o(s_0),\qquad
 \#\{\text{rows in specified bins}\}\le
 \exp(D-\sum_{\mathcal J} n_i+C|\mathcal J|+\sqrt A).                       \tag{25}
$$
The fraction with $\mathcal J\ne\varnothing$ is at most $e^{-.9s_0}$. For each column and integer $s_0-1\le n'\le.95D$ there are at least $\exp(D-1.01n'-O(h))$ rows in its score interval $[1.01n',1.01n'+1]$ with every other teacher score $\le Ch$.

**Proof.** Use the density $e^{-s}/\sqrt{\pi s}$, the chi-square exponential moment $(1-2t)^{-j/2}$ in dimension $j$ and the exact two score tail $e^{-s}$ for their sum. The unions over $m$ rows and at most $d^2$ pairs give the upper and pair bounds for large $P$. The probability of missing $D-4\log D$ in one column is $\le\exp(-cD^{3.5})$. The near maximum counts have means $\gtrsim D^{99.5}$ and $\gtrsim e^{10h}/\sqrt D$ respectively, with the other score condition costing at most half by independence. Binomial lower tails prove the claims, likewise for the comparison intervals since $1-.95(1.01)>0$. The log number of bin specifications through $\lceil2D/s_0\rceil$ entries and scores at most $2D$ is $O(h^{31})=o(\sqrt A)$. Integrate the product density, then use Markov's inequality at factor $e^{\sqrt A}$. At the largest size the upper bound is below one. Adding one per bin gives (25), and a one coordinate union and Markov's inequality give the fraction. We also use $\sum_{i\le k}q_i^4\lesssim k+D^2$ on all samples. The $j$th largest square is at most $C(\log(ek/j)+D/j)$ by a union of $\binom kj$ Gaussian tail products over $j$ and rows. Square and sum these bounds. $\square$

**Lemma 7 (start and settling).** Start the continuum at $\sqrt{S_0/(a_*d)}\,q$. Take $t_b=k^{1/4}$ in the large range and $t_b=C_b\log d$ in the intermediate range. The deterministic restriction below, evolved without poles to $t_b$, gives
$$
 |l|+\max_{i\le k}|b_i-a_i|+n+c_o=O(1/t_b),\quad
 c_o\ge d^{-C}\ \text{if present},\qquad n\gtrsim(1+t_b)^{-1}
 \ \text{in the intermediate range}.                                     \tag{26}
$$
All actual rows follow their tests to relative error at most $e^{-.4\eta D}$ and the Frobenius error on sampled background rows is at most this much, also under (6) for sufficiently large $H_{\rm err}$. For intermediate timing define, using this deterministic start only,
$$
 \Lambda_i=D^2\int_0^{t_b}a_i b_i/S\,dt=O(h^2),\qquad
 t_i(x)=D^2 R_0(a_i^2x/D^2)+\Lambda_i .                                   \tag{27}
$$
Use $\Lambda_i=0$ in the large range. For a test coordinate $z_i^*$ at the end of the intermediate start, on sample rows with $s_i>.95D$,
$$
 3D^2 b_i/(z_i^*)^2=\xi(q_i)-\Lambda_i+o(h^{-30}).                         \tag{28}
$$

**Proof.** Require the square bound $4D$, teacher squared norm within relative $k^{-1/4}$ in the large range or $.1$ in the intermediate range, and complement squared norm $\le C(d-k+D)$, also within a factor two of $d-k$ if $d-k\ge k/(400R)$. Require every subset of at least $k/(400R)$ teachers to have square sum $\ge c_R k$. For any size $j$ the probability of at least half that many moduli below $c j/k$ is at most $(C c)^{\lfloor j/2\rfloor}$ by the subset union. This proves the last cut, and for later use gives square sum $\gtrsim k/h^3$ on every subset of size at least $\lceil\gamma k/h\rceil$ in the intermediate range, for fixed $0<\gamma<.1$. The norm cuts follow by chi-square tails. All sample tests pass these cuts with high probability. Impose also $s_i\le\eta D$ on background teachers only, $0<\eta<.05$. Take closures for support estimates. Removed probability and relative initial mass are $\le e^{-.8\eta D}$ by the Gaussian tails, integrating each excluded square at cost $O(1+D)$ and using Cauchy-Schwarz on the norm and subset exclusions. Here $P$ is large compared with $1/\eta$. Markov's inequality gives omitted sample fraction $\le e^{-.7\eta D}$.

For the duration of Lemma 7 extend $a$ by zeros and write $v_i=b_i$ or $c_o$, $d_i=v_i-a_i$ on all coordinates. Stop at $\max v_i=100RS/k$ or when a ratio $z_i^2/(v_i q_i^2)$ with $q_i\ne0$ leaves $[1/2,2]$. We prove
$$
 z_i^2=v_i q_i^2(1+O(\varepsilon_b)),\qquad
 \varepsilon_b=k^{-1/2}\ \text{or}\ D^2/k                                 \tag{29}
$$
on the background and sample tests, using the multiplicative equation at zeros. Initially all moments have exponentially small relative changes by Gaussian integration. If teachers carry at least half the mass, coordinates with $v_i\ge S/(4k)$ carry at least $S/4$ and number at least $k/(400R)$. Otherwise $d-k\ge k/(200R)$ and the complement cut applies. Thus $r\gtrsim S$, $Q_b\lesssim D/k$ and (12),(13) give $|R_i|+|f_i|\lesssim(D/k)(1+S/k)$ since $k/D\gg D$. By (9), $\int S\lesssim kt_b+\log d$ using $S'\le-2S^2$ above $4A_0$. Subtracting $(\log v_i)'/2=l-d_i+f_i$ proves (29).

Mass enters $[A_0/4,4A_0]$ in $O((1+\log d)/k)$ by log growth below and reciprocal growth above, and stays there. Through this time and another $O(\log k/k)$ the maximum log ratio of moments is $o(1)$ since its upper derivative is at most $2R+4\max|f_i|$ by favourable damping. Hence $\max v_i\le(1+o(1))S/d$. The equation $l'=-4\sum v_i(l-d_i+f_i)$ tracks a weighted mean in $[-R-o(1),4R+o(1)]$ after mass entry, giving $|l|\le5R$ after the additional time. Now $E_0=C D/k$ bounds $|f_i|$. At a coordinate attaining $\max(l-2E_0,\max d_i)$ the derivative is at most $6v_i E_0$, and at the $l$ face it is negative. Up to value $6R$ this gives bounded coefficient and $t_b E_0=o(1)$, so that value is excluded. The lower $l$ face at $-6R$ points up. Thus $\max v_i\le7R$, $S=A_0+O(1)$ and the maximum test improves strictly.

From here put $\mathcal E=\sum[v_i-a_i-a_i\log(v_i/a_i)]$, using $v_i$ at zero target, and $\mathcal Q=l^2/2+\sum d_i^2$. The moments start this stage comparable to $k/d$, so $\mathcal E=O(k\log d)$. Directly,
$$
 \mathcal E'=-l^2-2\sum d_i^2+2\sum d_i f_i\le-2\mathcal Q+Ck E_0,\qquad
 \mathcal Q'=4\sum v_i(d_i-l)(l-d_i+f_i)\le S E_0^2.                       \tag{30}
$$
Some time within $C'\log d$ thus has $\mathcal Q/k\lesssim1/C'+E_0$, with later increase $O(t_b E_0^2)=o(1)$. Since $|\sum v_i d_i|/S\le(\max v_i\,\mathcal Q/S)^{1/2}$, a large $C'$ and one more unit give persistent $|l|\le.1$. All teachers below $.5$ now have log speed at least $.7$ and reach $.5$ within $O(\log d)$ since bounded log speeds left them at least $d^{-C}$. Choose $C_b$ to leave half the interval after this stage.

At elapsed time $v$ from there $B_g\asymp1$, so (24) yields $n+c_o\lesssim(1+v)^{-1}$. In the intermediate range, starting (24) at mass entry gives the lower bound at $t_b$ since $n\asymp1$ there, $B_g$ stays bounded above and its final value is bounded below. Once $c_o\le.1$, (20) applies with no poles, $F=E_0$ and teachers only. Its proof needs $2b_i\ge1$, $2(c_o+E_0)<1$, bounded moments and $S=A_0+O(1)$. Convolution first for $L_d/k$, then for $|l|$, then in each teacher equation gives $O((1+v)^{-1}+E_0)$ for all three including $\max_{i\le k}|d_i|$. This proves (26) except for the lower bound on $c_o$. On the transient integrate
$(|\log(S/A_0)|)'\le-4|S-A_0|+O(1+S/k)$ using (9) and the maximum test. With the bounded rates in the next $O(\log d)$ and the final decay this gives
$$
 \int_0^{t_b}(|l|+c_o+\max_{i\le k}|d_i|+(D/k)(1+S/k))\,dt\lesssim\log d .     \tag{31}
$$
The complement log equation proves the remaining bound.

In the intermediate range the deterministic weights $v_i/S\le100R/k$ sum to one. The chi-square exponential moment on a sufficiently fine inverse polynomial time mesh and (29) give $r/S=1+O(\sqrt{D/k}+D^2/k)$ on all sample tests. Indeed the centred weighted log moment is $\le C\lambda^2/k$ for $|\lambda|\le c k$, and the speeds of the weights are polynomial by (9),(14). Mixed moments in (13) are $O(S/k^2)$ by (29) and $r\gtrsim S$. The common teacher term in (12) costs $O(1/k)$ by Lemma 6, also in squared coordinate averages by Gaussian sixth moments. In particular the averaged $G$ term is $O(1/k)$. For $y=z_i/\sqrt{b_i}$ on a large score, subtraction gives
$$
 (3D^2/y^2)'=-D^2 a_i b_i/r\,(1+O(D/k))+O(D(1+S/k)/k). \tag{31a}
$$
Since $D^2 t_b/k\lesssim h^2$, the integrated error in (28) is $O(h^2(\sqrt{D/k}+D^2/k)+D^2/k)=o(h^{-30})$. Ordinary log integration gives relative error $O((1+q_i^2)D/k)$ in (29) on intermediate samples, adding $k^{-1}\sum_{j\le k}q_j^4$ inside the parentheses for continuum labels.

For the comparison to actual rows, a deterministic sampled output with contributions bounded by $U_0$ before division by $m$ has expected centred norm at most $U_0/\sqrt m$ by variance. Changing one input costs $2U_0/m$, so bounded differences gives failure $\le\exp(-c m\varepsilon^2/U_0^2)$ at $\varepsilon\ge2U_0/\sqrt m$. Use zero on exclusions, polynomial bounds from (29) and a time mesh $e^{-D}$ to get error $\le e^{-D/4}$ throughout. Stop background Frobenius error $J_b$ and individual relative errors at $d^{-10}$. Total sample mass is $O(S_0+k)$ by (29) and sample coordinate square averages $\le2$ by chi-square tails. Omitted real mass is $\le d^C e^{-.7\eta D}$. On relative segments about all tests the absolute potential and upper Hessian of $-|z|^2\mathcal H(\widehat z)$ are bounded by $G_b$ equal to a constant times the integrand in (31). Indeed the quadratic is exact, $H''(x)=O(x^2)$ on small coordinates and (13) controls $V$ and its gradient after dropping the nonpositive projected ambient Hessian of $-V$.

For clarity, PROOF.md (16) and PROOF_POLY.md (7) give, with $U=S_0+k$ and $\varepsilon=d^C e^{-.7\eta D}+e^{-D/4}$,
$$
 (J_b^2)'\le C(G_b+\sqrt U J_b+J_b^2)J_b^2+C\varepsilon^2+
 C d^{-H_{\rm err}}\sqrt U J_b .                                         \tag{32}
$$
The linearized output pairs negatively with itself, and the remainder is $\lesssim U^{1/4}J_b^{3/2}+J_b^2$ by Hölder. Complete the square with the omitted and sampling errors. The last term uses (6) with constant rescaling. Its Young coefficient on $J_b^2$ can be $(1+t_b)^{-1}$. For each relative error $\Delta$ subtract the two row equations in the fixed comparison field and bound the remaining field difference by output norm using the bounded feature derivative. This gives
$\Delta'\le C G_b\Delta+C(1+\Delta)(\sqrt U J_b+\varepsilon+d^{-H_{\rm err}})$, also for omitted tests. The nonlinear coefficient in (32) integrates to $o(1)$. Integrating in order gives $d^C(e^{-.7\eta D}+e^{-D/4}+d^{-H_{\rm err}})$, proving the claimed precision for large $P$ and then large $H_{\rm err}$. The powers of $d$ here are independent of large fixed $P$ by (31) and the choice $C_b\log d$. $\square$


## Orders and simultaneous Gaussian bounds

In the large range, order the columns by decreasing $\chi_i=t_i^{-1}(\xi_i)$. In the intermediate range put $L_i=D/(4\beta a_i)$. For any nondecreasing clock $x$ starting at zero with values in $[0,2D]$ and speed at most $2D^2/N$, consider
$$
 \{i:\xi_i\ge t_i(x((t-L_i)_+))+\zeta\},\qquad |\zeta|\le1.                \tag{33}
$$
Bin $1/a_i$ at spacing $h^{-25}$, rounding the delay by this rule. Allow a separate argument in $[0,2D]$ for each bin and a common shift, meshed at $h^{-12}$. Include two extra shift mesh points at each end for outward rounding. Use this finite family for cuts. Its log size is $O(h^{27})$. Rounding errors are $O(h^{8-25}+h^{-12})=o(h^{-6})$, so outward rounding of the shift encloses the original sets. In the large range use prefixes, equivalently thresholds $\chi_i\ge x$.

**Lemma 8 (bands, deletions and cuts).** With probability $1-o(1)$ the following hold simultaneously.

(a) For a movement of the threshold by $v\le c/h$ the number of columns in the intervening closed band is at most
$$
 C h(v+\epsilon_m)\,j+C D^{1.1},                                         \tag{34}
$$
where $j$ is the larger survival count, $\epsilon_m=D^{-12}$ in the large range and $h^{-12}$ in the intermediate range. In (33) one may move all arguments by at most $v$ and enlarge the common shifts by $Cv$, staying inside the mesh range. In the large range the largest $3N_1$ statistics lie within $h^{-.58}$ of each other.

(b) For each sample row and every large prefix or intermediate mesh set of size $j\ge N/3$, sums of $q_i^2-1$ with weights $1,a_i,a_i^2$ are $O(\sqrt{Dj}+D)$. The same holds in the large range for $f(q_i,\min(a_i^2x/D^2,1.8/D))^2-1$ with $0\le x\le2D$, setting scalar squares to zero outside their label domain. Square sums on any $z$ of the $j$ columns are $\le C(z\log(ej/z)+D)$, and on arbitrary $z$ columns use $k$ for $j$.

(c) For each realized list of these sets cut the continuum at reset to labels having square sum in $[.9j,1.1j]$ on each such set and sum at most $.1j$ on each subset of size $\le\varepsilon_0 j$, for small fixed $\varepsilon_0$. All samples pass. For each fixed list this costs probability $\le e^{-cN}$.

**Proof.** The survival at threshold $y>0$ for $\xi_i$ is $F_s(3D^2/(2y))^m$, extended by one for $y\le0$. Where it is at least $k^{-2}$ we have $m(1-F_s)\le2\log k$ and absolute log derivative $O(h)$ by the density to tail ratio at score arguments comparable to $D$. At arguments above $2D$ exponential decay absorbs the additional squared argument divided by $D^2$ from differentiation. Smaller arguments than $D/2$ cannot qualify. The $t_i'$ are bounded. For the unrounded intermediate delays the argument error $O(h^{-17})$ is smaller than the shift mesh spacing. The part below survival $k^{-2}$ costs at most $1/k$ in expected band count. Thus the expected count in the band satisfies (34) with the expected larger count. For the large range it suffices to mesh $[0,2D]$ since all $\chi_i$ lie there on Lemma 6's event. For fixed mesh choices independent indicator exponential moments bound band counts by twice their means plus $CD^{1.1}$ and survival counts below by half their means minus $CD^{1.1}$. Failure $\le C e^{-cD^{1.1}}$ suffices for all pairs of mesh choices, using spacing $D^{-12}$ in the large range. Enlarge bands outwards and absorb the small multiple of the band count arising on rounding the starting count. This proves (34).

The levels $x_-,x_+$ of $\mathcal N$ in (3) at $4N_1,D^{-2}$ lie between $cD/R^2$ and $1.7D$ by Gaussian tails at these endpoints. Throughout, the score arguments are comparable to $D$. For each survival the log derivative of its negative logarithm is bounded above and below by positive constants by the density to tail ratio and (7). Under the large band hypothesis its thresholds at $x_-$ are at most the minimum weight threshold at $x_-+C$ by (7). Hence the minimum weight survival there is at most $4N_1 e^{-h^{.62}}$. Moving back by $C$ keeps its negative logarithm $\gtrsim h^{.62}$, and all other negative logarithms are at least this large by monotonicity of $R_0$. Thus $x_+-x_-\lesssim\log D/h^{.62}=o(h^{-.58})$. With either hypothesis the count at $x_-$ exceeds $3N_1$ with high probability by concentration, and at $x_+$ it vanishes by Markov's inequality.

Delete the tested row before forming the sets. Reinsertion changes at most one membership or one prefix exchange since winners have scores above $.95D$. Conditional on the deleted order or sets, use independent Gaussian exponential moments, also valid for the truncated squares bounded by $Cq_i^2$. The scalar means differ from one exponentially little. For (b) use spacing $d^{-10}$ in $x$. The derivative bound in Lemma 3 makes the total interpolation error $o(1)$ even for $j=k$. For subsets union over $\binom jz\le(ej/z)^z$. The log family cost in addition to the row union is $O(\log d+h^{27})$ in the intermediate range and $O(\log d)$ in the large range. Taking failure exponents above $3D$ suffices. Reinsertion costs $O(D)$. This proves (b) and the sample cuts. On independent continuum labels use the chi-square bound and for the subsets sum $\binom jz 2^{z/2}e^{-.1j/4}$ for $z\le\varepsilon_0 j$. This proves (c). The log number of possible joint lists is at most $\log(k!)$ in the large range or $k\exp(O(h^{27}))$ in the intermediate range. $\square$

**Lemma 9 (averages over selected rows).** Let $0\le b_i\le2R$, $B=\sum b_i\ge n_*/2$. Take $r_*$ distinct rows. For $w_i=b_i$ or $b_i^2$ and functions $\phi_i$ equal to $q^2$, $q^4{\bf1}_{q^2\le4D}/D$ or the truncated $f(q,z_i)^2$ with arbitrary $|z_i|\le1.8/D$, the mean over these rows of
$$
 B^{-1}\left|\sum_i w_i(\phi_i(q_i)-\mathbb E\phi_i)\right|
 \ \text{is at most}\ C\left(\sqrt{J_*/n_*}+\sqrt{J_*/r_*}+D^{-28}\right).    \tag{35}
$$
Here $J_*=D$ and $n_*,r_*\gg D$. In the intermediate range, if each row has a designated entry of score $\ge D-D^{.3}$ and it is omitted from the centred sum, one may take $J_*=C(D^{.3}+h)$. The assertions hold simultaneously with probability $1-o(1)$.

**Proof.** Mesh column parameters at $D^{-30}$, costing $O(z\log D)$ in log size for $z$ chosen columns. The error follows from (2). For $z$ columns and $r_*$ rows use row signs and sum the centred variables. The log moment generating function is at most $Czr_*\lambda^2$ for small $|\lambda|$ by domination by $C(1+q^2)$. In the designated case omit these entries before taking moments. The probability of their required scores cancels the $m^{r_*}$ choices up to $\exp(Cr_*D^{.3})$, and designation costs $k^{r_*}$. Thus union over subsets, sizes, signs and meshes gives bound $C(\sqrt{zr_*J_*(z+r_*)}+J_*(z+r_*))$ by exponential Markov. Integrate over sets $\{i:w_i>v\}$ using $\int z(v)dv\le C B$ and $\int\sqrt{z(v)}dv\le C\sqrt B$. Divide by $Br_*$ to obtain (35). The same bound times the length holds on integration against any common positive measure of that length, even for the worst subset selected afterwards. $\square$

## The comparison after reset

Reset time to zero at $t_b$. In the intermediate range impose $s_i<s_0$ on all retained teachers and the $\lceil\gamma k/h\rceil$ subset cut of Lemma 7. Apply Lemma 8(c) in both ranges. By (29), Gaussian tails and Cauchy-Schwarz for the subset cuts, relative moment changes are $O(e^{-.85s_0})$ in the intermediate range plus $M^C e^{-cN}$ from the order cuts in either range. For the score cut integrate the squared coordinate directly. Even the change of $l$ is negligible. Each sample test has $r\asymp k$ before sample scaling by (26),(29) and the norm cuts. Retained samples form the sampled background, all others the tail. The continuum remains sign symmetric with complement permutation symmetry.

A cap on axis $j$ means $u_j^2\ge.9$. Assign a real tail row once, when its direction first has chord distance $\le e^{-A}$ from a signed teacher. Until the end of learning use its actual evolving mass on that exact line in the reference field. Transport the restricted continuum in this field. Let $\tau_j$ be the first cap on $j$ by any tail row, $\sigma_j$ the pole hit of Lemma 4, missing times infinite. Define
$$
 U(t)=\{j:\sigma_j>t\},\quad h_t=|U(t)|,\quad t_L=\inf\{t:h_t\le N\},
 \quad L_q=\sum b_i q_i^2,\quad x(t)=D^2\int_0^t ds/B(s).                   \tag{36}
$$
Here $L_q$ is the raw square sum weighted by the background teacher moments and $h_t$ is a count. Interval 1 lasts to $t_L$ in both ranges. Use $W=B$ and the limits
$$
 t\le4Rk/D,\quad x\le1.5D+C_0
 \begin{cases}\log D&\text{large},\\ h^{10}&\text{intermediate}.\end{cases} \tag{37}
$$
In the large range write $t_1=\inf\{t:h_t\le N_1\}$ and after $t_1$ impose also $x\le x(t_1)+4h^{-.58}$. After $t_L$ allow $T_+=D h^{.54}$ more time, $W=N/(1+T_+)$, ending at $t_f=t_L+T_+$.

In the intermediate range let $T=\max_j\tau_j$. If $t_L<T$, interval 2 lasts from $t_L$ until $T$ with limit $D/h^{5.5}$ and $W=N/(1+D/h^{5.5})$. Interval 3 begins at $T'=\max(T,t_L)$ and lasts $(D+s_0)/(4\beta)$ with $W=D^2/h^{10}$, ending at $t_f$. In particular precise timing continues to $t_L$ even when $T$ comes first.

Write $W_*=\inf_{0\le s\le t} W(s)$. The error envelope is
$$
 F=\begin{cases}
 K(1+\eta D)/W_*+K_2(D/k)e^{-.001t}&\text{large interval 1},\\
 K'D/W&\text{large extension},\\
 K s_0/W_*+K_2(D/k)e^{-.001t}&\text{intermediate}.
 \end{cases}                                                            \tag{38}
$$
Use the following simultaneous provisional bounds on every elapsed interval.

* Use (15), $S\le2Rk$, $\int F\le\iota\le1$, and $|R_i|,|f_i|,|f_o|,|f_i^p|\le F$ on the background and in (14). The pole error equals $-2V(e_i)+O(M^C e^{-A/2})$ by (11), averaging actual half log rates on that pole under the distance tests below. On empty poles use $-2V(e_i)$. In interval 1 require $B\ge.75h_t$ and
$$
 L_q\ge c_3B\ \text{on samples and retained labels},\qquad
 \int_0^x(B/L_q-1)_+\,dx\le .002D/R^2\ \text{on samples},\qquad
 a_j^2 x\le1.52D\ \text{through hit on }j .                               \tag{39}
$$
* Let $M_u$ be unassigned tail mass and $I_{\rm inj}$ cumulative mass at assignment. Require each $\le e^{-10A}$. Let $J_0$ be Frobenius distance from the reference on sampled background and assigned rows, using scaled transported rows and signed axes with actual radii respectively. Require $J_0\le e^{-3A}$, individual background relative errors $\le e^{-A}$, assigned chords $\le e^{-A/2}$ and uniform field errors in value and spherical gradient $\le e^{-2A}$. Allow in addition the force in (6), bounded in normalized units by $e^{-30A}|z_i|$ after choosing $H_{\rm err}$. Its angular and half log mass contributions are at most $e^{-30A}$ each.

Use suprema on compact support closures. In bounds containing $M^C$ the exponents are fixed independently of sufficiently large $P$. The tests on $R_i,f_i,f_o$ are pointwise. For the pole rate test use the absolute error computed without (6) plus $e^{-30A}$, including on an empty pole. This continuous upper bound between assignments dominates the actual error almost everywhere. Bounds forcing an event after a duration apply only if the duration is available. The arguments below prove strict improvements jointly. A crossing is evaluated first from the left. We give the jump order and initialization in detail at the end.

**Lemma 10 (support and rates).** Under the provisional bounds, whenever $B\gtrsim W$ and $L_q\gtrsim W$ on retained labels, the background has density $M^{-C}\le r\le M^C$ and
$$
 z_i^2\asymp b_i q_i^2,\quad z_j^2\asymp c_o q_j^2\ (j>k),\qquad
 |V_i/u_i|+|V|+|u\cdot\nabla V|+|f_i|+|f_o|\lesssim1/W .                   \tag{40}
$$
Here the first two comparisons concern retained labels. In the last bound $u$ may be any unit direction. The individual and averaged rate tests improve with large envelope constants. In interval 1 the integral cost is $O(K(\eta+1/D)+K_2 D/k)$ in the large range and $O(Ks_0/D+K_2D/k)$ in the intermediate range.

**Proof.** Subtract the half moment log rates in (12), using (29) and the integral allowance. This gives the square comparisons without additive error. Hence $r\gtrsim W$ and the upper bound follows from the norm cuts and $c_o(d-k)=kn$. All direction squares are $\lesssim (1+\eta D)/W$ in the large range since $c_o\lesssim k^{-1/4}$, and $\lesssim s_0/W$ in the intermediate range since $c_o\lesssim k/d$. The sign tails beat every needed inverse power of $M$ since in the large range $W/D^2\gtrsim h^{.56}$ and in the intermediate range $W/s_0\gg h$. The mixed moments in (13) are integrals of $z_i^2z_j^2/r$, hence $\lesssim v_i v_j/W$ by Gaussian fourth moments, writing $v_i=b_i$ or $c_o$. This proves the field bounds. For (12) the averaging density is at most $Cq_i^2$. The individual $G$ term costs $O(1/W)$ in average. For the common teacher term split at $\sum b_i q_i^2=B/2$. Above, integrate $C\sum b_i^2 q_i^4/B^2$ using sixth moments. Below, use $\sum u_i^4\le1$ and Cauchy-Schwarz with probability $\le e^{-c'B}$ by $e^{\lambda B/2}\prod(1+2\lambda b_i)^{-1/2}$ for small fixed $\lambda>0$. This integrates over the original Gaussian law for each fixed weight vector. For individual errors use the maximum square bound. This proves strict improvement including the pole errors. Finally $B\lesssim W_*$ in interval 1 by (21), and $\int dt/B=x/D^2$. $\square$


## Real directions, caps and gains

**Lemma 11 (lift and separation).** Suppose the support bounds of Lemma 10 hold on the elapsed history. On each tail row use factors $\lambda_i=b_i$ on teachers and $\lambda_i=c_o$ in the large complement. In the intermediate range use $\lambda_o=n(t)/n(0)$ on the whole complement block. For the actual unit direction $u$ and the unscaled deterministic reset test $z^*$ define
$$
 Z(0)=|z^*|,\qquad y_i(0)=|z^*|u_i(0)/\sqrt{\lambda_i(0)},\qquad
 u_i=\sqrt{\lambda_i}y_i/Z,\quad Z^2=\sum_{\rm all}\lambda_i |y_i|^2 .          \tag{41}
$$
Call a teacher coordinate with $s_j>.95D$ a leader. It is unique on its row if present. Through interval 1, the large extension and interval 2, only a leader can cap. For teacher coordinates before the cutoff defined below,
$$
 |y_i|\le C(|q_i|+e^{-.9A})\quad(s_i\le.95D).                              \tag{42}
$$
For $s_i<s_0$ this continues through intermediate interval 3. There is no cap before $c' k/D$ for small fixed $c'>0$. A cap before hit in interval 1 requires $a_j^2x>1.44D$.

**Proof.** By (26),(21) the factors are between $M^{-C}$ and $M^C$. Lemma 7 adds to the deterministic initial lifts an error bounded by $|z^*|O(e^{-.4\eta D})/\sqrt{\lambda_i(0)}$, at most $e^{-3A}$ for our choices. In the intermediate range the complement error is in vector norm, at most $C\sqrt k e^{-.4\eta D}$. Thus (28),(29) still apply to teachers with these additive allowances and the negligible cut changes.

Let $B_i^{\rm ang}=-d_i+(a_i-p_i)G(u_i)-V_i/u_i$ with the complement convention of (12). Choose $Z'/Z=l+\sum_{\rm all}u_i^2 B_i^{\rm ang}$. Subtracting $\lambda_i'/(2\lambda_i)$ after undoing tangent projection gives
$$
 y_i'=[(a_i-p_i)G(u_i)-V_i/u_i-f_i]y_i+\zeta_i,\qquad
 |\zeta|\le M^C e^{-2A}|y| .                                               \tag{43}
$$
On the complement omit $G$, use $f_o$ and keep the diagonal operator even in the block. The forcing is the tangent discrepancy multiplied componentwise by $Z/\sqrt{\lambda_i}$. Cut off the unnormalized estimates when $|y|=M^{L_{\rm cut}}$ for a sufficiently large fixed exponent. Before cutoff the forcing is $\le e^{-1.8A}$. The diagonal rates are bounded below by $-C(F+\max(Z_i)_+)$ by (22),(40) and $g(p_i-a_i)=Z_i-b_i$. This has bounded integral. Thus $|y_i|\gtrsim|q_i|$ up to additive $e^{-A}$ on teachers and $Z^2\gtrsim L_q$ by the weighted triangle inequality. The complement squared contribution is $O(Dkn)$ in the large range by (29) and the upper linear rates, and $O(kn)$ in the intermediate range by $|z_o^*|^2\lesssim kn(0)$ and the block estimate.

Up to cutoff, on interval 1 and throughout intermediate learning we have more precisely for teacher coordinates and the full norm
$$
 |y_i|\ge(1-o(1))|q_i|-e^{-A},\qquad Z^2\ge(1-o(1))L_q .                   \tag{44}
$$
On each excursion $|y_i|\le2|q_i|$, $u_i^2\lesssim D/W=o(1)$, so the possible negative teacher cost is $o(1)\int\max(Z_i)_+$. The other linear costs integrate to $O(1/D)$ in interval 1 by (40), and to $o(1)$ later in the intermediate range by the durations and (38). Indeed on interval 2 $D\int dt/W=O(h^{-3})$, and on interval 3 $s_0\int dt/W=O(h^{-20})$. Integrate from reset or the last equality, allowing the additive forcing. This gives (44) also for tiny coordinates.

After cutoff normalize by $|y|$. For $\widehat y_i=|y_i|/|y|$ the term $-(\log|y|)'$ is bounded above by $C(F+\max_j(Z_j)_+)+M^C e^{-2A}$ by taking the square weighted mean of the diagonal rates in (43). Thus
$$
 \widehat y_i'\le [C(F+\max(Z_j)_+)+M^C e^{-2A}]\widehat y_i+M^{C_1}\widehat y_i^3+M^C e^{-2A}. \tag{44a}
$$
Here $u_i^2\le M^{C_1}\widehat y_i^2$ independently of $L_{\rm cut}$. The complement block needs no cubic. For a coordinate of modulus $\le M$ at cutoff, stop at a large multiple of $M^{1-L_{\rm cut}}+e^{-A}$. With $L_{\rm cut}>C_1+200$ increased also for the initial polynomial bounds, the cubic coefficient times the square of this stop has negligible integral. This improves the stop and keeps $u_i^2\le M^{-20}$. The same reasoning handles the complement using its polynomial bound at cutoff in place of $M$. If only one teacher could exceed $M$ it must already have capped by cutoff.

For (42) provisionally bound the modulus by a large fixed multiple of its right hand scale. Then $u_i^2=O(D/W)$. Add $e^{-A}$ to the modulus to absorb forcing, remove the upper linear rate of integral $O(1/D)$, and integrate the inverse square using (10),(44). The fractional loss is at most
$$
 (1+o(1))\frac{(|q_i|+e^{-.9A})^2}{3D^2}
 \int_0^x (\alpha_i)_+ B/L_q\,dx . \tag{44b}
$$
By (22),(39) the integral is at most
$1.52D+.002D+C D^2(1+\log k)/N$.
Indeed the main term stops at hit and the absolute remainder in ordinary time is divided by $L_q\gtrsim N$. The last term is $o(D)$. Since $1.522(1.9)/3<.97$, a sufficiently large multiple improves strictly. Up to local clock $a_i^2x=1.44D$ before hit the same argument works even for $q_i^2\le2.02D$ since $1.442(2.02)/3<.98$. This excludes earlier cap or cutoff for that possible leader. Before any cap $B\gtrsim k$, so the same comparison with $4D$ and just $L_q\gtrsim B$ excludes every cap for a sufficiently small multiple of $k/D$. In particular $kn\lesssim D$ subsequently by (21).

On the large extension $D\int dt/W=O(h^{-.02})$, and interval 2 has the bound above. The upper cubic coefficient $C/W$ in (43) therefore continues (42) with a fixed factor. For scores below $s_0$ use $s_0\int dt/W=o(1)$ over the entire intermediate history, obtaining factor $1+o(1)$ up to additive $e^{-.9A}$. All statements past a switch use the support bound there once established. $\square$

**Lemma 12 (cap contraction and delays).** In interval 1, and subsequently provided $x(t_L)\ge1.44D$, a pre-hit cap contracts until hit, even on a line lighter than other waiting lines. A first cap forces hit within $C_4D$ in the large range and $L_j+O(h)$ in the intermediate range, if available. Both mass budgets improve throughout large learning and through $T'$ in the intermediate range.

**Proof.** At entry on $j$ in interval 1 any $i$ with $a_i>1.1a_j$ has hit and has age $\gtrsim N/D$, by Lemma 11, (39), $1.44(1.1)^2>1.52$ and $x'\lesssim D^2/N$. For later entries use the same gap at $t_L$ with $a_j\ge1$. Thus by (21),(16) such $i$ have $a_i-p_i=b_i-d_i\le.01+o(1)$ from entry onwards. Every transverse coefficient satisfies $(a_i-p_i)_+\le1.1a_j$. The diagonal advantage in (43) before subtraction of the moment rates, namely $B_j^{\rm ang}-B_i^{\rm ang}$, on $u_j^2\ge.9$ before hit is at least
$$
 a_j[.9G(\sqrt{.9})-.11 b_0]-.02-.1\delta-o(1)>.05 .                     \tag{45}
$$
Use $d_j\le.01+\delta p_j$, $d_i\ge-.01$, $c_o\ge0$, (40) and the lower series $G(x)\ge x^2/6+3x^4/40+5x^6/112+35x^8/1152$. Hence the ratio of transverse norm to leader modulus has upper derivative at most $-.05$ times itself plus $Ce^{-2A}$. This preserves the cap, bounds the integral of angular distance and gives assignment within $CA$ unless hit occurs first. This calculation allows arbitrary transverse configurations in interval 3.

For a sole possible leader up to its own cap or hit, (43) gives $(\log|y_j|)'\ge.9u_j^2/6-C/W-M^C e^{-2A}$, since its modulus stays bounded below and cutoff cannot precede cap. Thus $\int u_j^2\lesssim\log M$. This also holds for a designated score $\ge s_0$ with all others below $s_0$ through interval 3. Subtraction gives the exact comparison
$$
 (\log(\sqrt r/Z))'=\sum_i(a_i-p_i)(2H(u_i)-u_iH'(u_i))-2V+u\cdot\nabla V
 +O(e^{-2A}).                                                            \tag{46}
$$
Transverse fourth powers sum to at most their maximum square, of bounded integral by (42) and $D\int dt/W=O(1)$ through the first two intervals and large learning, or by the $s_0$ bound for designated rows. Since $Z$ is polynomially bounded above and below, the absolute log mass change to cap is $O(\log M)$. From cap until hit the log gain over duration $v$ is
$$
 4\beta a_j v+O(\log M).                                                   \tag{47}
$$
Indeed the line rate is $2(l-d_j+\delta(a_j-p_j)-2V(e_j))$. Apply (22),(23), the waiting pole integral and the bounded field gradient from (11),(40) with the integrable angular distance. This includes the time before assignment. Starting at mass $\ge M^{-C}/m$ at cap, the row would exceed $2R$ after the stated delay and would already have been assigned. First caps in the intermediate range all occur by $T'$, so this proof uses only sole leaders up to first cap there. In the large range choose $\alpha$ small and $P$ large to fit assignment and polynomial factors into $C_4D$. Every hit requires an earlier cap.

For an upper gain before assignment drop favourable terms in (11). By (22) the cost is at most
$$
 C\log M+4\int\sum_i(a_i-p_i)_+H(u_i).                                    \tag{48}
$$
A sole leader costs $O(\log M)$ to cap or hit, $O(A)$ in cap before assignment or hit and $O(\log M)$ after hit by (22). Other coordinates together cost $O(1)$ including after cutoff. Sum at each row's own assignment or current endpoint. In the large range this gives $d^C e^{-.7\eta D+CA}<e^{-10A}$ for $(C+12)\alpha<.3\eta$ and large $P$. In the intermediate range through $T'$ it gives $k^C e^{-.9s_0+O(h+A)}<e^{-10A}$ by (25). These bounds include every incoming mass on the left history. $\square$

## Timing the first interval

Use the following parameters, rounding counts upwards. The second row applies after the refinement at $t_1$. The last two columns will control the width of count bands and the age separating recent from older hits.

| Range | $n_*$ | $\Delta$ | $r_*$ | $\lambda$ | $u_*$ |
|---|---:|---:|---:|---:|---:|
| Large to $t_1$ | $N_1$ | $D^{-5}$ | $D^{24}$ | $D^{-4}$ | $D^5$ |
| Large to $t_L$ after $t_1$ | $N$ | $h^{-1.04}$ | $D^2h^{1.02}$ | $h^{-.04}$ | $Dh^{.02}$ |
| Intermediate | $N$ | $h^{-6}$ | $D^{2.8}$ | $h^{-5}$ | $h^{10}$ |

**Lemma 13 (continuum timing coefficients).** In the large range up to $t_1$, and in the intermediate range throughout interval 1, put
$$
 \upsilon_i(t)=\int_0^t \alpha_i\,ds/B,\qquad B_2=\sum b_i^2,\qquad
 \overline C=\frac{\int C(w)\,d\mu(w)}{\int d\mu(w)} . \tag{48a}
$$
With $e=D^{-10}$ in the large range up to $t_1$ and $e=h^{-20}$ in the intermediate range,
$$
 |\upsilon_i|\le1.7/D,\qquad |\overline C|\lesssim1/B,\qquad
 B(f_i-\overline C)=\alpha_i m_4(\upsilon_i)/6-b_i B_2/(2B)+O(e).                 \tag{49}
$$

**Proof.** By (22),(39), $|\upsilon_i|\le1.52/D+C(1+\log k)/n_*$ even on learned lines. Before $c' k/D$, $B\asymp k$, and later $kn\lesssim D$. Thus $kn/B=O(D^{-40})$ in the large range up to $t_1$, even allowing an extra factor $D$ in the label bound. In the intermediate range $kn/B=O(1/\log d+D/N)=o(e)$ and
$$
 \int (kn/B)\,dx\lesssim D^2\log k/k+D^2/N=o(h^{-15})                       \tag{50}
$$
by (21) on the first piece and the clock length on the second.

Fix the continuum history to the available endpoint. Write $f_i^{\rm sc}=f(q_i,\upsilon_i)$, setting it to zero outside the label domain. Use tolerance $D^{-16}$ in the large range up to $t_1$ and $h^{-40}$ in the intermediate range. Call a label good if each of the following sums divided by $B$ stays within this tolerance of its expectation under the independent Gaussian law throughout the history.
$$
 \sum b_i(f_i^{\rm sc})^2,\quad \sum b_i^2(f_i^{\rm sc})^2,\quad
 \sum(a_i-p_i)b_i^2(f_i^{\rm sc})^4,\quad\sum b_i(f_i^{\rm sc})^4 .          \tag{51}
$$
In the intermediate range also exclude teacher squares above $h^2$, costing $O(k e^{-h^2/2})$, and use this extra truncation for concentration only. Variance sums are $O(B)$ by Gaussian eighth moments. For summands bounded in modulus by $U$ the exponential series at $|\lambda|\le c/U$ gives failure $\le2\exp[-cB\min(\varepsilon^2,\varepsilon/U)]$ at relative tolerance $\varepsilon$. Here $U=CD^2$ or $Ch^4$, giving exponents at least of order $D^{18}$ or $h^{512}$. Extra truncation changes expectations negligibly. A mesh of inverse polynomial spacing in time and total parameter variation suffices by (14),(2), recording both sides of jumps larger than the spacing. The number of points is polynomial in $M$. Thus bad probability beats the required inverse powers of $M$. In independent integrals the missing labels from background cuts cost exponentially little in the cut scales by Gaussian moments and Cauchy-Schwarz, with at most powers of $D$ needed after normalizing the weights. This calculation is deterministic for each history.

Write $r_i=z_i/\sqrt{b_i}$ on the continuum. Stop the maximum $E_1$ of $|\log|r_i/f_i^{\rm sc}||$ on good retained labels at $.1$, omitting coincident zeros. Initially it is $O(k^{-1/2})$ or $O((1+h^2)D/k)$ by Lemma 7 and the fourth sum of (51) at reset, where $b_i\asymp1$. The first sum and the complement estimate give $r/B=1+O(E_1+e)$. For distinct teacher coordinates,
$$
 B\int w_i^2 w_j^2\,d\mu=b_i b_j\int_{\rm retained} r_i^2r_j^2(B/r)\,d\Pr
 =b_i b_j(1+O(E_1+e)). \tag{51a}
$$
Use independence only in the approximating scalar integral. On the diagonal replace one by $m_4(\upsilon_i)$. Bad retained labels cost negligibly by (40) and $r\gtrsim B$.

For an arbitrary unit test write $L_b=\sum b_i u_i^2$. Expanding the paired derivative in (13) with $H'(x)=x^3/6+O(x^5)$ gives coefficients $1/2$ on $u_j^2\int w_i^2w_j^2$ for $j\ne i$ and $1/6$ on $u_i^2\int w_i^4$. The remainder before multiplication by $B$ is $O(b_i(D/B)^2)$ plus the sign tail, since the derivative of the remainder is $O(x^4)$ near zero and the signed fourth moment is at most $3Q_b^2$. Complement mixed terms after multiplication cost $O(c_o)$ by (40) and its mixed moment proof. Hence
$$
 BV_i/u_i=b_i L_b/2+O(E_1+e+u_i^2).                                      \tag{52}
$$
On good labels $L_b=B_2/B+O(E_1+e)$ by the second sum. Ray integration of the cubic term gives $BV=L_b^2/8+O(E_1+e)$ and $Bu\cdot\nabla V=L_b^2/2+O(E_1+e)$. The complement derivative uses (13) with the mixed bound. The common teacher term times $B$ is $-B\sum(a_i-p_i)u_i^4/12+O(D^2/B)$ by (10). The last two sums replace it by a common scalar to $O(E_1+e)$, controlling also the absolute fourth sum. Thus $BC(u)=B\overline C+O(E_1+e)$ there and in each squared coordinate average, since bad labels have negligible weighted contribution by (40). Averaging $B(a_i-p_i)G(u_i)$ yields $\alpha_i m_4(\upsilon_i)/6+O(E_1+e)$ by the diagonal moment. This proves (49) provisionally with $O(E_1+e)$.

Subtract the half moment log rate in (12) and then the scalar log rate (2). The $b_i B_2/(2B)$ terms cancel in the scaled equation. The absolute log difference derivative is at most $C(1+q_i^2)(E_1+e)/B$ using $D^2/B=o(e)$. Since $D\int dt/B\le2$, Gronwall's inequality gives $E_1=O(e)$ and proves (49). $\square$


**Lemma 14 (real reciprocal).** In the two regimes of Lemma 13 let $Y=y\exp(\int_0^t\overline C)$ and $Z_Y=Z\exp(\int_0^t\overline C)$. Outside at most $r_*$ rows on the entire available history, for a leader $j$ through its own first cap or the hit, whichever is earlier,
$$
 H_0(a_j^2x/D^2)P_j=\xi(q_j)-t_j(x)+o(\Delta),\qquad P_j=3D^2/Y_j^2 .     \tag{53}
$$
In the intermediate range require $s_j\ge D-D^{.3}$ for this precision. For all intermediate leaders outside the exceptions the error is $O(D^{.2})$. At a cap in this timing interval $P_j\lesssim D^2/B$.

**Proof.** Put $U=u_j^2$, $d\lambda=dt/B=dx/D^2$, $V_r=1+\max_{i\ne j}q_i^2$ over teachers. Write $O_r$ for the complement contribution to $Z_Y^2/B$ and put
$$
 E_r=B^{-1}+\sum_{\ell=1,2}\left|B^{-1}\sum_{i\ne j} b_i^\ell
 (f(q_i,\upsilon_i)^2-1)\right|,\qquad
 L_r=\max_{i\ne j}\frac{|Y_i-f(q_i,\upsilon_i)|}{1+|q_i|}. \tag{53a}
$$
The first term includes the missing mean on deleting the leader. All transverse teacher scores are below $.1D$. By (29),(41), $L_r(0)\lesssim k^{-1/2}$ in the large range and $\lesssim V_r D/k$ in the intermediate range up to exponentially small errors. We claim
$$
 \begin{aligned}
 |Z_Y^2(1-U)/B-1|&\lesssim E_r+L_r+O_r,\\
 |L_b-B_2/B|&\lesssim E_r+L_r+O_r+U,\\
 L_r(t)&\lesssim L_r(0)+\int_0^t[e+V_r(E_r+O_r+U)]\,d\lambda+M^{-90}.
 \end{aligned}                                                          \tag{54}
$$
For $E_r\le1$, $\sum_{i\ne j}b_i q_i^2\lesssim B$ by scalar comparability. Compare squares using (42) with both weights and use $Z_Y^2\gtrsim B$, $1-U\ge.1$. For larger $E_r$ the transverse sum is $O((1+E_r)B)$, which suffices directly. For the last estimate, the positive rescaling cancels $-\overline C$ in (43). In $d\lambda$ units the cubic coefficient on $Y_i^3/6$ is $\alpha_i B/Z_Y^2+O(D/B)$ by (10), and the linear coefficient by (49),(52) is
$-\alpha_i m_4(\upsilon_i)/6+b_i(B_2/B-L_b)/2+O(e+u_i^2)$.
Subtract (2) along $\upsilon_i$. The extra coefficient of $L_r$ is $\le CV_r$, with bounded integral, and $V_rD/B=o(e)$. Gronwall gives (54), comparing signed coordinates without division by small moduli.

For $P_j=O(D)$ the leading derivative is $-D^2(B/Z_Y^2)(6G(u_j)/U)\,d\upsilon_j+P_j m_4(\upsilon_j)d\upsilon_j/3$. By (54) and (44) the product of the two factors following $-D^2$ differs from one by $O(E_r+L_r+O_r+U)$. Thus
$$
 dP_j=-D^2d\upsilon_j+P_j m_4(\upsilon_j)d\upsilon_j/3+
 O(D^2(E_r+L_r+O_r+U)+De)\,d\lambda+O(M^{-90})dt .                         \tag{55}
$$
The additive term follows from (43) and $|Y_j|\gtrsim\sqrt D$. Multiply by $H_0(\upsilon_j)$ and integrate. Before hit, (22) gives $|\upsilon_j-a_j^2x/D^2|\lesssim(1+\log k)/n_*$ in both the primitive and multiplier. Also $\int U\,dx\lesssim D^2\log M/n_*$ by Lemma 12. The initial reciprocal in the large range differs from $\xi(q_j)$ by $O(Dk^{-1/2})$, and (28) applies in the intermediate range. Integrating (54) once more using $V_r\lesssim D$ bounds the error in (53) by a constant times
$$
 DL_r(0)+e+D^2(1+\log M)/n_*+\int(E_r+O_r)\,dx                            \tag{56}
$$
plus $O(D^{-9})$ in the large range up to $t_1$ or $o(h^{-15})$ in the intermediate range. At cap $b_jY_j^2=.9 Z_Y^2\gtrsim B$.

For $O_r$ use (50) and the estimate for the large range preceding it. Apply (35) to the two centred sums, with the omission costing at most $CD/B$ and the truncation bias exponentially small. The integrated mean over the worst $r_*$ rows costs $O(D(\sqrt{J_*/n_*}+\sqrt{J_*/r_*}))$ plus mesh and omission costs. This is $o(D^{-9})$ in the large range up to $t_1$. In the intermediate range use $\lfloor r_*/3\rfloor$ rows for each test, discarding a whole eligible set if smaller. For ordinary leaders this gives $O(D^{.1}+h^4)$ with $DL_r(0)=O(h^2)$. For fine leaders use the designated version, giving $O(D^{-.35}h^4+D^{-.25})=o(h^{-20})$ and $DL_r(0)=o(h^{-15})$ by Lemma 6. The positive errors can be integrated over the whole history for ranking rows even if an individual timing interval ends earlier. Discarding the largest integrated errors proves the simultaneous assertion. $\square$

**Lemma 15 (order on an elapsed interval).** The local clock test in (39) improves strictly. In the large range up to $t_1$, outside at most $r_*$ columns the waiting set lies between the sets $\chi_i\ge x\pm C\Delta$, with the higher threshold giving the inner set. In the intermediate range the analogous enclosure uses (33) with shifts $\pm C\Delta$. In particular the enclosure holds on both sides of any observed hit. In the large range after $t_1$ the same large enclosure holds with its own parameters once the timing estimate of Lemma 17 below is available.

**Proof.** While a cap is missing choose on that line a near maximum row of Lemma 6 outside the timing exceptions at the current endpoint. It is a tail row. Nonnegativity in (53) and $\Lambda_j\ge0$ give
$$
 a_j^2x\le1.5D+O(\log D)\quad\text{or}\quad1.5D+O(h)                       \tag{57}
$$
respectively, also at first entry by continuity. Until hit add at most $C D^3/n_*$ by Lemma 12 and $B\ge.75h_t$. Hence $a_j^2x<1.51D$ throughout these waiting intervals. In the large range after $t_1$ the further allowed increase is at most $4R^2h^{-.58}$. This argument for the local test needs no count enclosure.

Remove the possible leader columns of exceptional rows, at most one per row. In the large range at first cap the arriving row in (53) gives $\xi_j\le t_j(x(\tau_j))+O(\Delta)$ since $D^2/B=o(\Delta)$. The winner through that time gives the reverse inequality. For an uncapped line use the winner at the endpoint. For a waiter already capped look back at most $C_4D$ to first entry, since otherwise the hit was forced. The clock cost $O(D^3/n_*)=o(\Delta)$ proves the enclosure by the derivative bounds. This reasoning also applies with late precision if all earlier first caps have that precision off the new exceptions.

In the intermediate range the winner gives $t_j(x(\tau_j))\le\xi_j+O(\Delta)$. Any pre-hit arrival is within $O(D)$ after first cap, hence within $O(h^8)$ in clock. Coarse (53) on that arriving row gives $\xi(q_j)\le\xi_j+O(D^{.2}+h^8)$, thus $s_j\ge D-D^{.3}$ by $M_j=D+O(h)$ and the bounded conversion derivative near $D$. Fine (53) now gives two sided first cap timing and $s_j\ge D-C h^9$ for every such arrival. Fix the constant $C$ in this score threshold. The expected count per column is at most $\exp(C h^9)$. By Markov's inequality the probability of exceeding $\exp((C+1)h^9)$ in any column is at most $k e^{-h^9}=o(1)$. At **any observed** time $v$ through hit with $p_j(v)\ge1/h$, summing the assigned masses using (46),(47) from their own caps gives
$$
 1/h\le p_j(v)\le\exp(-D+4\beta a_j(v-\tau_j)+O(h^9)),
 \qquad v\ge\tau_j+L_j-O(h^9).                                           \tag{58}
$$
This includes injections at a hit. For observed hits by $t$ we get $\tau_j\le t-L_j+O(h^9)$. For a waiter the line was uncapped at $t-L_j-C h$ if positive, by the upper delay with slack. Apply the winner estimate there. Clipping at zero is harmless since $t_j(0)=O(h^2)\ll\xi_j$. Both shifts cost $O(D^2 h^9/N)=o(\Delta)$. This proves (33) with the stated shifts, without any inference from future hits. $\square$

**Lemma 16 (counts, background and simultaneous transitions).** On each scale with the enclosure of Lemma 15,
$$
 h_s\le2h_t+C D^2 h(t-s)\quad(0\le s\le t),\quad
 B\asymp h_t,\quad L_q\lesssim B\ \text{on samples},\qquad
 \sup_t m_b=o(1).                                                        \tag{59}
$$
The first two tests of (39) improve strictly and the count at crossing is $(1+o(1))n_*$. In the large range after $t_1$ use its weaker enclosure also for the earlier history.

**Proof.** On each row of the parameter table $h\Delta\le\lambda$ and $r_*+D^{1.1}=o(\lambda n_*)$. The two enclosing counts differ by $O(\lambda)$ times the larger plus $O(D^{1.1})$ by (34). Both limits at a jump satisfy this enclosure with the arbitrary exceptional columns. Starting with the left count at least $n_*$ proves relative jump $o(1)$ and the crossing assertion. The outer mesh set or prefix has size $(1+O(\lambda))h_t$ and loses $O(\lambda h_t)$ entries to form the waiting set, with at most $r_*$ arbitrary additions. Thus by Lemma 8 the square sum on waiters is at least $.7h_t$ for all retained and sample labels. On samples the relative error for centred waiting sums in Lemma 8(b), divided by $h_t$, is at most
$$
 C\left(\lambda\log(1/\lambda)+\sqrt{D/h_t}+(D+E_{\rm extra})/h_t\right),
 \quad E_{\rm extra}=Dr_*\ \text{in the large range},\quad hr_*\ \text{in the intermediate range}. \tag{60}
$$
Use the subset bound for deletions and the arbitrary column bound for additions.

Before the first halving after $s$ every shifted argument advances at speed $\lesssim D^2/h_s$ because the delays refer to earlier times. A halving requires movement $\gtrsim1/h$ by (34) and the enclosures, proving the first bound of (59). The number hit within age $u_*$ is $O(\lambda h_t+D^2hu_*)$ by applying the two endpoint enclosures and (34) with movement $\lesssim D^2u_*/h_t$. If this exceeds the small band range use the first bound of (59). For the square weighted count put $\epsilon_u=\lambda+D^2hu_*/h_t$. The earlier outer set has size $O(h_t)$ by the first bound of (59). Lemma 8(b) on this set and the arbitrary additions give a bound $C(\epsilon_u\log(e/\epsilon_u)h_t+D+E_{\rm extra})$ when $\epsilon_u=o(1)$, as holds on each scale. For older ages $[v,2v)$ use the waiting set at the earliest end from the left, its sample square sum $O(h_t+D^2hv)$ and weight $O(1/v)$ by (21). Summing dyadically over $O(\log k)$ shells gives
$$
 \sum_{\rm older}b_i(1+q_i^2)\lesssim h_t/u_*+D^2h^2 .                    \tag{61}
$$
The same unweighted bound follows without the sample. In the large range after $t_1$, $Dr_*/N,D^2hu_*/N,D^2h^2/N$ are $O(h^{-.08}),O(h^{-.08}),O(h^{-.1})$ and $\log D\le h^{.025}$. In the intermediate range $hr_*/N=O(h^{-31})$, $D^2hu_*/N=O(h^{-181})$. In the large range up to $t_1$, $Dr_*/N_1=O(D^{-25})$ and $D^2hu_*/N_1=O(D^{-42})$. Hence all learned weight is $o(h_t)$ including sample multipliers. Now (16) gives $B\ge.89h_t$, $B\le(1.01R+o(1))h_t$, $L_q\ge.89(.7)h_t$ on the required labels and $L_q\lesssim B$ on samples.

On waiters replace $b_i$ by $a_i$ using (23). The common terms have ordinary integral $O(1+\log k)$, hence relative cost $O(D^2(1+\log k)/n_*)$ in $dx$ using the waiting square bound. For $H'\le h_t<2H'$ there are at most $2H'$ distinct waiters by nesting, each with bounded pole integral. Since $q_i^2\le4D$ and $x'\lesssim D^2/H'$, the integral of $\sum_U p_i(1+q_i^2)/h_t$ in $dx$ costs $O(D^3/H')$. Sum geometrically to get $O(D^3/n_*)$. These bounds, (60) and the learned estimates give $\int|L_q/B-1|dx=o(D)$ on each sample, improving (39) by its lower bound.

For $m_b$ the learned contribution is $o(1)$ already. In the large range every positive waiting pole has had a first cap in the past $C_4D$. Outside exceptions its $\chi_i$ is within $O(\Delta)$ of the current clock by first cap timing and the delay cost. Thus (34) bounds their number by $o(k)$ including exceptions. In the intermediate range poles below $1/h$ cost $O(1/h)$ in the average. Every remaining waiting pole off the exceptions satisfies $|(t-L_i)_+-\tau_i|\le C h^9$ by (58) and the upper delay. Consequently
$$
 |\xi_i-t_i(x((t-L_i)_+))|\le C(\Delta+D^2 h^9/N)=O(\Delta). \tag{61a}
$$
The same mesh band bounds their number by $O(h\Delta k+D^{1.1}+r_*)=o(k)$. This counts growing poles even if the history ends before their hit. After $t_L$ the $O(N)=o(k)$ remaining lines have bounded products, and the sum of $b_i$ on previously learned lines stays $o(k)$ by forward comparison. This holds also during autonomous continuation under (15). Lemma 4 therefore improves (15) throughout. $\square$


## Crossing and the last lines

**Lemma 17 (large crossing).** In the large range the late enclosure used in Lemma 16 holds. The clock reaches $t_L$ before its limits with $x(t_L)>1.44D$ and the winner of every line still without a cap then has $3D^2/y_j^2\lesssim h^{-.58}$.

**Proof.** The early enclosure excludes the first clock limit with $h_t\ge N_1$ by $t_i(x)\ge x-O(1)$ and $\max\xi_j\le1.5D+O(\log D)$, taking $C_0$ large. The ordinary limit is later by $B\le2Rk$ and $x<2D$. At $t_1$, $h_{t_1}\sim N_1$, so by the enclosure and Lemma 8(a)
$$
 \chi_{\max}-2h^{-.58}\le x(t_1)\le\chi_{\max}+C D^{-5},\qquad
 \chi_{\max}=\max_i\chi_i\ge1.5D/1.01-O(1)                               \tag{62}
$$
using even one minimum column. Indeed below that interval at least $3N_1-r_*$ lines would still wait. Thus $x(t_1)>1.44D$.

We need the early calculation on every timed row, including those previously discarded. In $E_r$ replace the scalar parameters on waiters by $a_i^2x/D^2$, costing $O(D^2(1+\log k)/N_1)$ by (22) and the square derivative. Replace $b_i,b_i^2$ by $a_i,a_i^2$ there using the integrated common and pole estimates of Lemma 16, valid with $1+q_i^2$ multipliers. The recent and deleted fraction with square multipliers costs $O(D^{-4}\log D)$, the older fraction $O(D^{-5}+D^2h^2/N_1)$. Apply (60) to the clamped deterministic squares, which are unclamped on waiters by (39). This gives $\int E_r\,dx=O(D^{-3}\log D)$ on every timed row. Equations (54),(56) give $O(D^{-2})$ timing error and $L_r(t_1)=O(D^{-3})$ for each still timed row.

Freeze $Y/y$ at $t_1$ and time only rows up to first cap of their axis. Keep the actual $\upsilon_i(t_1)$ in the transverse squares. Over the additional clock length $4h^{-.58}$, (40),(42),(43) change each transverse $Y_i^2$ by at most $C h^{-.58}(1+q_i^4)/D^2+O(e^{-.8A})$ since $|Y_i|\lesssim |q_i|+e^{-.9A}$. Thus the error in $Z_Y^2(1-U)/B$ from one is bounded by the centred weighted deviation for $f(q_i,\upsilon_i(t_1))^2$ and a constant times
$$
 D^{-3}\sum b_i(1+q_i^2)/B+
 h^{-.58}\sum b_i(1+q_i^4)/(D^2B)+D^2/B . \tag{62a}
$$
The last term covers the omitted leader and complement. Apply (35) also to $q^4/D$ on the sample event. For $E_*=\sqrt{D/N}+\sqrt{D/r_*}$ the integrated average over the worst late $r_*$ rows is
$$
 O\big(h^{-.58}(E_*+D^{-2}+D^2/N+D^{-1}E_*)\big)=o(h^{-1.04}).              \tag{63}
$$
Here $D\ge h$ and $D^2/N\lesssim1/(D h^{1.1})$.

Propagate $H_0(a_j^2x(t_1)/D^2)P_j$ with this multiplier fixed. Its initial value is $\xi(q_j)-t_j(x(t_1))+O(D^{-2})$. From (43) the leading derivative in $dx$ is $-\alpha_j(B/Z_Y^2)6G(u_j)/U$ times the frozen multiplier. Replacing the product by $-a_j^2$ costs the transverse error above, the integral of $U$ and the replacement of $\alpha_j$ by (22), together $O(D^2(1+\log d)/N)$ beyond (63), and $O(h^{-.58}/D)$ from the multiplier. The linear rate costs $O(h^{-.58}/D)$ by (40) and $P_j=O(D)$, and replacing $a_j^2$ by $t_j'$ costs the same. Each additional error is $o(h^{-1.04})$. Hence (53) with frozen left multiplier holds off the late exceptions, together with the earlier all row estimate. This proves the late enclosure of Lemma 15, including across $t_1$, since $D^3/N=o(h^{-1.04})$. Lemma 16 applies. By (62) the extra limit leaves at most $r_*$ waiters, and the original limit is excluded as before. Thus $t_L$ is reached. At $t_1$ the winner of every line then without a cap has reciprocal $O(h^{-.58})$ by (62) and the all row estimate. Until first cap $p_j=0$, so (43),(40) allow only a bounded increase factor. This proves the assertion. $\square$

**Lemma 18 (intermediate crossing).** Choose $C_9$ sufficiently large. The clock reaches $x_9=1.5D-C_9h^2$ at a time $t_9$ before either $T$ or $t_L$. At $t_9$ all weights $a_i>1.01$ have hit. Interval 1 reaches $t_L$ within its limits. If $T>t_L$, each missing cap then has a row with reciprocal $3D^2/y_j^2=O(h^2)$ and all other scores $\le Ch$.

**Proof.** On the bottom band, (27) gives $t_j(x)\le1.5D-C h$ through $x_9$ for any required fixed $C$ by increasing $C_9$. This lies below every $\xi_j$ by more than the fine timing error. By first cap timing in Lemma 15 at least $2N-r_*>1.5N$ such lines are uncapped up to and including $x_9$. Neither endpoint can precede this clock. By (39), $1.5(1.01)^2>1.52$ implies every line heavier than $1.01$ has hit by then, with age $\gtrsim N/D$. Also $t_9\gtrsim k/D$ by the early no cap estimate and $B\asymp k$ there.

While a cap is missing, (57) gives $x\le1.5D+C h$. If $T$ occurs first, Lemma 12 forces all hits by $T+\max L_i+C h$ if available. Until crossing this additional time advances $x$ by $O(D^3/N)=O(h^8)$ at most, strictly inside (37). The ordinary limit is later. Lemma 16 gives $h_{t_L}\sim N$. For any still missing cap choose a near maximum row of Lemma 6 outside the timing exceptions at $t_L$. By (53), $P_j\lesssim1.5D+C h-x(t_L)=O(h^2)$ and the rescaling is bounded. $\square$

**Lemma 19 (support after crossing and completion).** The bounds $B,L_q\gtrsim W$ hold after crossing on the required labels. Any first caps still missing at crossing occur strictly within the large extension or within the time allowed for interval 2 respectively, and all hits occur by $t_f$.

**Proof.** First take the large extension or intermediate interval 2, starting at $s=t_L$, of allowed length $V_0=T_+$ or $D/h^{5.5}$. In the large range, $B(s)\lesssim N$ implies $b_i(s)\le D^{-4}$ except on $O(ND^4)$ axes. In the intermediate range, by (59) at $s-D/h^5$ at most $O(N+D^3/h^4)=O(k/h^2)$ were waiting. This time is positive by Lemma 18. All other moments at $s$ are $O(h^5/D)$ by (21). On the nonexceptional lines in either case the hit has occurred and $V_0 b_i(s)=o(1)$. By (21), $\int_s^t\mathcal R\lesssim(t-s)\mathcal R(s)$, hence $b_i(s)/b_i(t)\lesssim\mathcal R(s)/\mathcal R(t)$ there. On the exceptions allow the extra factor $1+V_0$, starting at an intervening hit if necessary using (16),(21). The exceptional fraction times $\log(1+V_0)$ tends to zero. Since $\int_s^t n=o(1)$ by (21) and (26) in the large range or $kn\lesssim D$ in the intermediate range, the log identity preceding (24) gives
$$
 (\mathcal R(s)/\mathcal R(t))^{\nu/\theta}\asymp B_g(s)/B_g(t)
 \lesssim\mathcal R(s)/\mathcal R(t). \tag{63a}
$$
Thus the ratio is bounded and every $b_i(t)\gtrsim b_i(s)/(1+V_0)$. This proves support by the crossing estimates. The large extension costs $\int F=O(K'D T_+(1+T_+)/N)=O(K'h^{-.02})$, and interval 2 costs $O(K h^{-3})+o(1)$.

For an uncapped line take the winner in the large range or the row of Lemma 18 in the intermediate range. The transverse squared lift norm stays $\lesssim N$ by (42), the sample upper bound at crossing, forward comparison and the complement estimate. Until cap $Z^2$ is at most ten times this and $a_j b_j\ge.89$. Thus (43) and (10) give
$$
 (3D^2/y_j^2)'\le-c'D^2/N+(C/W)(3D^2/y_j^2)+o(M^{-90}). \tag{63b}
$$
Remove the linear term using its bounded integral. In the large range the initial value is at most $h^{-.575}$ eventually, so $O(Dh^{.525})$ time suffices. Together with $C_4D$ for hits this fits inside $T_+$. In the intermediate range $O(Nh^2/D^2)=O(D/h^6)$ suffices, strictly inside interval 2. These times apply simultaneously.

It remains to justify support in interval 3. Put $H_9=h_{t_9}$ and
$$
 W_0=H_9 h^2/D^2+D\le2kh^2/D^2,\qquad H_9/W_0\gtrsim D^2/h^8.              \tag{64}
$$
From $t_9$ to $\min(T,t_L)$ the time is $O(H_9 h^2/D^2)$ by (57),(59). If $T<t_L$ add $O(D)$ by Lemma 12. Otherwise include interval 2. Thus through interval 3 the elapsed time since $t_9$ is at most $C_{17}W_0$ and $\int_{t_9}^t n\lesssim DW_0/k=o(1)$. Interval 3 costs $O(Ks_0 h^{10}/D)+o(1)=o(1)$ in (38).

For a current endpoint $t$ in interval 3 work backwards only to $t_9$. Write $r_s=\mathcal R(s)/\mathcal R(t)$, $u_s=\int_s^t r_v\,dv$. Then
$$
 b_i(s)/b_i(t)\le C(r_s+b_i(s)u_s),\qquad
 b_i(s)/b_i(t)\le 2C r_s\quad\text{if }u_s b_i(t)\le c_{16}               \tag{65}
$$
for $c_{16}=1/(2C)$. The first inequality is (21) after hit. Across hit use $r_{\sigma_i}\lesssim r_s$, $u_{\sigma_i}\le u_s$ and comparability of pre-hit moments. Without a hit use $r_s\gtrsim1$. The second follows by absorption.

Call moments at $t$ above $c_{16}/(2C_{17}M_bW_0)$ large, for fixed $M_b$. If fewer than $\gamma k/h$ are large, on a backwards interval with $r_s\le M_b$ use $u_s\le C_{17}M_bW_0$ and take geometric means in (65). By (24)'s log identity,
$$
 r_s^{\nu/\theta}\le C r_s(1+C M_b W_0)^{\gamma/h}\le C' r_s . \tag{65a}
$$
The last constant is independent of fixed $M_b$ eventually since $W_0\le k$ and $\log k\le h$. Choose $M_b$ above the implied bound and extend back to $t_9$. Every waiter there must now have a large moment, since otherwise $b_i(t_9)\lesssim M_b b_i(t)=O(1/W_0)$ contradicts (16). Their square sum is $\ge.7H_9$. In the alternative of at least $\gamma k/h$ large moments use the subset cut for square sum $\gtrsim k/h^3$. Thus in both cases, writing $J$ for the raw square sum on the large moments,
$$
 B,\ L_q,\ J/W_0\gtrsim D^2/h^8,                                          \tag{66}
$$
by (64). Indeed the number of large moments is at least $H_9$ or at least $\gamma k/h$ in the respective cases. In the latter case $k/(h^3W_0)\gtrsim D^2/h^5$. This argument used only the error tests after $T'$ and so supplies the support needed in Lemmas 10 to 12. By the upper delay every hit is forced by $t_f$ since $s_0/h\to\infty$. $\square$

**Lemma 20 (mass in interval 3).** In the intermediate range, with probability $1-o(1)$, $M_u+I_{\rm inj}\le e^{-.05s_0}$ on every available history.

**Proof.** A sample row is regular if $|L_q/B-1|\le C/h$ throughout that history. For fixed $b_i\in[0,2R]$, the log moment generating function of $\sum b_i(q_i^2-1)$ is at most $C\lambda^2 B$ for small $|\lambda|$. At $\lambda=\pm c'/h$ this gives failure $\le2e^{-c'' B/h^2}$ with a suitable positive constant. Throughout, $B\gtrsim D^2/h^8$ by the waiting bound, Lemma 19 and (66), so $B/h^2\gg D$. Mesh all weights at $k^{-5}$ with log size $O(k\log k)$. For any mesh point above half the lower sum, $k^3$ failures cost at most $(2m e^{-c B/h^2})^{k^3}$ by independence. Rounding costs $O(k^{-4})$ in both sums by Lemma 6. The $b_i$ are continuous with bounded speed, so a time mesh of the same spacing on a history of length at most $k^2$ costs at most $2k^7$ points. Enlarging the tolerance gives fewer than $k^{11}$ exceptional rows on the entire history.

Activate a coordinate before or at cutoff at its first $u_i^2\ge\rho$ or $|y_i|\ge k$. Unactivated coordinates at cutoff stay below $\rho$ afterwards by Lemma 11. By (42) only $\mathcal J$ can activate, and scores $\le.95D$ can do so only in interval 3 since $D/W=o(\rho)$ earlier and $s_0/W=o(\rho)$ throughout.

For a regular row with $s_0\le s_j\le.95D$ activating at $t_j^{\rm act}<\sigma_j$, put
$$
 C_j(t)=\int_0^t\alpha_j k\,ds/B,\qquad \mathcal P=3k/y_j^2 . \tag{66a}
$$
Until activation (43) gives
$$
 \mathcal P'=-\alpha_j(k/Z^2)6G(u_j)/u_j^2+O(F\mathcal P)+o(k^{-100}). \tag{66b}
$$
The designated lift modulus is bounded below by (44). Regularity gives $Z^2\ge(1-o(1))B$, the quotient is $\le1+C\rho$ and $\alpha_j>0$. At activation $\mathcal P\le Ck/(\rho W)+3/k=o(k/D)$. Removing the linear error by an integrating factor with $\int F=o(1)$ and using (29),(41) gives
$$
 C_j(t_j^{\rm act})\ge3k/(2s_j)-o(k/s_j).                                \tag{67}
$$
For comparison use the regular rows of Lemma 6 with score in $[1.01n_j,1.01n_j+1]$ in this column and all others $\le Ch$. Even after deletion there are $\ge\exp(D-1.01n_j-O(h))$. Their other lifts stay within factor $1+o(1)$ of initial moduli up to additive $e^{-.9A}$ by (43), $h\int dt/W=o(1)$ and the lower estimate. Complement cost is $o(B)$ by (50) and $kn\lesssim D$ later. Deleting the designated square costs $O(D)=o(B)$. Thus $Z_{-j}^2=Z^2-b_jy_j^2=(1+o(1))B$ until cap or hit and cutoff cannot precede cap there. Before first $\rho$ in square, $Z^2\le(1+o(1))B$. The bound $6G(u_j)/u_j^2\ge1$ gives $\mathcal P'\le-(1-o(1))C_j'+CF\mathcal P+o(k^{-100})$. Multiply by $\exp(-C\int F)$ and use $\mathcal P\ge0$ to obtain
$$
 C_j(t)\le3k/(2\cdot1.01n_j)+o(k/n_j). \tag{67a}
$$
The fixed gap from (67), since $s_j/n_j=1+o(1)$, forces these comparison rows to reach $\rho$ by $t_j^{\rm act}$.

From first $\rho$ at $s$ to cap or hit, $Z^2\le10Z_{-j}^2\lesssim Z_{-j}^2(s)$ by forward comparison. The reciprocal $3/y_j^2$ starts at most $C/(\rho Z_{-j}^2(s))$ and has negative term of magnitude $\gtrsim1/Z_{-j}^2(s)$ by (16) and $a_j-p_j\ge.9$. Integration gives travel time $O(1/\rho)$. At cap mass is at least $k^{-C}/m$ by (46). Put $t'=\min(t,\sigma_j)$. If $t'-t_j^{\rm act}\le C/\rho+CA$ the following bound is immediate since $1/\rho+A=o(s_0)$. Otherwise all comparison rows are assigned before $t'$ for sufficiently large constants, and (47) gives
$$
 2R\ge e^{D-1.01n_j-O(h)} k^{-C}e^{-D}
 e^{4\beta a_j(t'-t_j^{\rm act}-C/\rho)-O(h)},\qquad
 4\beta a_j(t'-t_j^{\rm act})\le1.01n_j+O(h+1/\rho).                       \tag{68}
$$
Use the left limit at a hit. Growth starts at cap, so no assignment duration is lost.

Apply (48) at each row's own endpoint. Through $T'$ the gain is $O(h+A+1)$ by Lemma 12. In interval 3 squares below $\rho$ cost together $O(D\rho)=o(s_0)$. Each activated coordinate costs $O(h)$ after hit by (22) and $O(A)$ in cap before hit and assignment by (45). For remaining pre-hit terms $H\le.81\beta$ below cap. Regular middle scores cost at most $.81(1.01 n_i+O(h+1/\rho))$ by (68), cancelling the weight. All waiting weights here are $\le1.01$ by Lemma 18. Above $.95D$ the cost is at most $.81(1.01)(D+s_0)<.87 n_i$ eventually. Thus regular gain is at most $.9\sum_{\mathcal J}n_i$, since every tail row has a qualifying entry. On exceptional rows the sum of fourth powers below cap is at most $.9$, giving $.9(1.01)(D+s_0)+O((D/s_0)(h+A))+o(D)<.92D$.

Multiply by the initial $k^C e^{-D}$ upper mass and (25). Each regular specification costs $\exp(-.1\sum n_i+o(s_0))$ with $\sum n_i\ge s_0-1$. Sum over $\exp(O(h^{31}))$ specifications and add $k^{C+11}e^{-.08D}$ for exceptions. This gives the claimed budget, strictly below $e^{-10A}$, including all simultaneous arrivals. $\square$


## Uniform sampling and distance estimates

**Lemma 21 (comparison on all elapsed histories).** With probability $1-o(1)$ the sampled background output differs from the continuum output by at most $e^{-D/5}$ on every history satisfying the deterministic bounds above. This includes the continuation below with the stated polynomial density and integrated curvature bounds. During learning the distance and field tests improve strictly whenever the mass budgets hold, and $J_0\le M^C e^{-6A}$.

**Proof.** On segments at relative distance at most $M^{-10}$ from retained background rows, an upper Hessian bound for $-|z|^2\mathcal H(\widehat z)$ is
$$
 G_0=C(|l|+\max_i(d_i)_-+\max_i(Z_i)_++F),\qquad \int G_0\lesssim\log M .    \tag{69}
$$
Indeed the quadratic part is exact and the complement quadratic favourable. For higher teacher terms in the radial and tangential blocks use $H''(x)=O(x^2)$ near zero and $\sum u_i^4, |(H'(u_i))_i|\lesssim Q_b$ with the square bounds of Lemma 10 enlarged by a constant. For $V$ drop the nonpositive projected ambient Hessian of $-V$ and use (40) for values and gradients, as in PROOF_POLY.md (8) to (9). The integral follows from (22). The additional positive $Z_i$ term will be used on assigned rows.

For each cut list consider deterministic forcing histories of nonnegative line masses starting at zero up to $2k^{100}$ with polynomially bounded total variation, density between $M^{-C}$ and $M^C$, transported mass $O(k)$ and the preceding curvature integral, allowing the global bound of Lemma 22 at the end. Include every endpoint. Our paths have this variation by (14) and the injection budget. Speeds are polynomial in $M$ by the kernel bounds. For a fixed history and endpoint use the bounded differences argument of Lemma 7, with zero contributions on exclusions and the actual Gaussian labels. At tolerance $e^{-D/5}/4$ the negative log failure bound is at least $e^{.6D}/M^C$.

For two such histories on the same list, let $J_F$ be their continuum row distance in label $L^2$, and $v=\int\sum|\Delta p_i|$ on the common time interval. The square calculation of (32) gives
$$
 (J_F^2)'/2\le G_0 J_F^2+C(\sqrt k J_F^3+J_F^4)+C\sqrt k J_F\sum|\Delta p_i| . \tag{69a}
$$
Here the background output remainder is $\le C(k^{1/4}J_F^{3/2}+J_F^2)$ by PROOF.md (16), and the external line output pairs separately with the linearized output of norm $\le C\sqrt k J_F$. Stop at $J_F=M^{-110}$ or individual relative error $M^{-110}$. After division by the norm, regularizing at zero, the nonlinear coefficient has negligible integral even through $2k^{100}$. Thus $J_F\le M^C v$. Individual absolute error has upper derivative at most $G_0$ times itself plus $M^C(J_F+\sum|\Delta p_i|)$ by the field derivative bound. The lower density bound gives relative error $\le M^C v$.

Mesh endpoints, times and forcing values at $\Delta_F=e^{-.3D}$ and choose a deterministic representative from each occupied cell. On full time cells the integrated difference from the step approximation costs at most spacing times total variation plus $O(kt\Delta_F)$ from rounding. A partial cell costs $M^C\Delta_F$ by bounded forces and speeds. Thus $v\le M^C\Delta_F$ improves the interpolation stops and both mean and empirical outputs change by $M^C\Delta_F=o(e^{-D/5})$. The log number of choices is at most $M^C e^{.3D}$ plus the log list count in Lemma 8, which together are $o(e^{.6D}/M^C)$ for large fixed $P$. This union applies to histories selected by the sample or by arbitrary perturbations.

For actual rows the field discrepancy is at most $C(\sqrt k J_0+M_u+e^{-D/5})$ by the row derivative bound. Here the sampled background mass is $O(k)$ by taking the Gaussian mean of the sampled output estimate, and the assigned mass is $\sum p_i=O(k)$. Hence the distance and omitted mass tests also give actual mass $O(k)$. On an assigned row with chosen signed teacher $e_j^\pm$ write $e=e_j^\pm$ and differentiate $r|u-e|^2/2$. Per $r|u-e|^2$ the reference radial term and an upper bound on the angular term are respectively
$$
 l-d_j+\delta(a_j-p_j),\qquad d_j+\max_i(d_i)_--b_0(a_j-p_j),              \tag{70}
$$
up to $O(F+M e^{-A/2})$. The quadratic tangent term subtracts the transverse coefficient from the pole coefficient. The transverse higher teacher derivatives vanish at zero and $H'(1)=b_0$. Drop the favourable ambient Hessian of $-V$ and bound its scalar part by (40). The Lipschitz Hessian in PROOF.md (4) gives error $O(k|u-e|)$ after division. Both the sum and the angular term alone are bounded above by $C(G_0+M e^{-A/2})$, because $d_j-b_0(a_j-p_j)=Z_j+(\delta-b_0)(a_j-p_j)$ and $(p_j-a_j)_+\le(Z_j)_+/g$.

Let $D_1$ be the sum of the background output differential at actual rows applied to their differences and the assigned angular derivatives $rD\psi_u[P_{u^\perp}(u-e)]$, with orthogonal tangent projection. The latter differ from $r(\psi_u-\psi_e)$ by $O(r|u-e|^{3/2})$ in norm by PROOF.md (16), removing the radial part of order $r|u-e|^2$. Thus the pairing with negative output discrepancy is bounded above by
$$
 -\|D_1\|^2+C\|D_1\|(k^{1/4}J_0^{3/2}+J_0^2+M_u+e^{-D/5}). \tag{70a}
$$
Use Hölder and the background remainder as in (32). The radial discrepancy costs at most the field error times $CJ_0^2$. The additional force (6), normalized as in PROOF_SAMPLES.md (45), costs on assigned rows $Ce^{-30A}r(|u-e|^2+|u-e|)$ and in total $Ce^{-30A}(\sqrt k J_0+J_0^2)$. Complete the output square and apply Young's inequality to this last source with coefficient $(2k^{100})^{-1}$. We obtain
$$
 (J_0^2)'\le C(G_0+M e^{-A/2}+k^{-100})J_0^2+
 C(e^{-2D/5}+M_u^2+\sqrt k J_0^3+J_0^4+M^C e^{-60A}).                       \tag{71}
$$
Each assignment adds at most $e^{-2A}$ times its mass to $J_0^2$. Initial error is $\le e^{-12A}$ by Lemma 7 for $12\alpha<.4\eta$ and large $d$. Total jump cost is $\le e^{-12A}$. The nonlinear coefficients integrate to $o(1)$ at the provisional stops. Hence $J_0\le M^C e^{-6A}$ and field error $\le e^{-5A}$. Integrate the angular bound alone from chord $e^{-A}$ with this forcing to obtain chord $\le M^C e^{-A}<e^{-A/2}$. For individual background errors first multiply rows by $\sqrt m$ and use the absolute comparison as for $J_F$. Polynomial bounds on the whole reference radius give relative error $\le M^C(e^{-12A}+e^{-5A})$. This also keeps sampled background directions outside caps. No componentwise lower bound on real coordinates is required. $\square$

## Autonomous evolution and entry

**Lemma 22 (final decay).** At $t_f$ cease assignment and evolve the reference autonomously with exact pole rates. After another $k^{100}$ time units the actual normalized residual norm is $O(k^{-99})$, also under (6).

**Proof.** Use elapsed time $s=t-t_f$ and
$$
 Q_+=\begin{cases}D(1+T_+)/N&\text{large},\\ s_0 h^{10}/D^2&\text{intermediate},\end{cases}
 \qquad F_+(s)=K_+ Q_+/(1+.001s). \tag{71a}
$$
Impose the rate tests with $F_+$, (15) and the total integral allowance, now with no injections. At the switch the previous envelope is $O(Q_+)$, and $Q_+\log k=o(1)$ so the additional integral is negligible. The last part of Lemma 16 still proves small $m_b$ and improves (15). With $\varrho(s)=\mathcal R(t_f+s)/\mathcal R(t_f)$ and $u_+(s)=\int_0^s\varrho$, (21) gives
$$
 b_i\asymp\frac{\varrho}{1/b_i(t_f)+u_+},\qquad
 c_o\lesssim\frac{\varrho^{1/\theta}}{1+\int_0^s\varrho^{1/\theta}}
 \lesssim\frac{\varrho}{1+u_+}. \tag{71b}
$$
The first bound for $c_o$ follows by integrating (14). For the second, $\int_0^s\varrho^{1/\theta}\gtrsim\varrho(s)^{1/\theta-1}u_+(s)$ since $\varrho(v)\gtrsim\varrho(s)$ for $v\le s$, and $\varrho(s)\lesssim1$. Consequently $\max b_i+n+c_o\lesssim(1+s)^{-1}$ by (21),(24). All poles have hit, so $m_b\lesssim(1+s)^{-1}$. Convolve (20) successively and then (17) on each line to get
$$
 |l|+\max|d_i|+\max|a_i-p_i|+\max b_i+n+c_o\lesssim(1+s)^{-1}.                \tag{72}
$$
Indeed $F_+\le C/(1+s)$ independently of fixed $K_+$ eventually, and convolution with $\lambda e^{-\lambda s}$ for $\lambda\ge1$ preserves this bound by splitting at $s/2$.

The coordinate comparisons (40) continue by subtraction under the rate tests. In the large range each index waiting at $t_L$ has $1/b_i(t_f)\lesssim1+T_+$ by Lemma 19. Their raw square sum is $\gtrsim N$. Hence the squared norm is at least a constant times $N\varrho/(1+T_++u_+)$ and any single square at most $CD\varrho/(1+u_+)$. In the intermediate range take the set in (66) at $t_f$. It gives norm squared $\gtrsim J\varrho/(W_0+u_+)$ and each teacher numerator is $\lesssim s_0\varrho/(1+u_+)$. For the complement also $c_o\lesssim(k/d)\varrho$ by the log upper rate since $\varrho$ is bounded, so its ratio to $\varrho/(1+u_+)$ is $O(k^{101}/d)$, negligible even with $4D$ for a raw square. Thus all direction squares are $\lesssim Q_+$. By (13),(72) the paired costs are $O(Q_+/(1+s))+Ck e^{-c'/Q_+}$. In (12) the teacher coefficients are $O(1/(1+s))$ multiplying individual squares or the fourth sum. These estimates also control the averages and $-2V(e_i)$. Since $1/Q_+\gg D$, this strictly improves $F_+$ for large $K_+$.

Globally the absolute potential and the upper row Hessian of the negative potential are $O(1/(1+s))$. For the higher teacher Hessian use a unit tangent $\xi$ and $\xi_i^2\le1-u_i^2$ at the at most four coordinates with $|u_i|>1/2$ to control $H''$. On the rest sum $C\xi_i^2$. Values and gradients use (10) and the maximum coefficient in (72). Drop the nonpositive projected ambient Hessian of $-V$ and use covariance Cauchy-Schwarz and $|H'(x)|\le C|x|$ for its value and gradient, costing $C(\max b_i+c_o)$. Split segments through zero there. These bounds integrate to $O(\log k)$, preserving polynomial masses and supplying the curvature for Lemma 21.

Split each reference pole among its assigned rows in the proportions at $t_f$ and evolve their radii on the line. Stop Frobenius distance and omitted real mass at $e^{-A}$ each. The field discrepancy bound in Lemma 21 has negligible integral over $k^{100}$ under these stops, hence omitted mass stays $\le M^C e^{-10A}$ by (8) and the potential integral. Now every retained comparison row follows the reference field. Apply (32) with the global curvature, the forcing estimate of (71) and no jumps to get
$$
 J_0^2\le M^C\left[J_0(t_f)^2+k^{100}(e^{-2D/5}+M^C e^{-20A})\right]. \tag{72a}
$$
The nonlinear coefficients integrate to $o(1)$ since $k^{100}(\sqrt k e^{-A}+e^{-2A})=o(1)$. Both stops improve. At $s=k^{100}$ the normalized reference residual is bounded by $C(\sum|a_i-p_i|+B+kn)=O(k^{-99})$ by (72). Sampling and distance add $o(k^{-100})$. $\square$

### Closure on the elapsed history

The Gaussian events and the deterministic path sampling event are simultaneous. At reset (26) and the cuts initialize (15),(16), (39) and the moment tests. Indeed $b_i=a_i+o(1)$ and the teacher square sums are bounded below by a fixed fraction of $k$. The tail count times maximum reset mass divided by $m$ bounds omitted mass. Lemma 7 and sampling at time zero initialize the distance and field bounds. Lemma 10 at zero uses (29) directly. In the intermediate range $s_0<\eta D$ eventually, so every sample exclusion is counted by (25). In the large range use the fraction from Lemma 7. The order and subset cuts remove no further samples.

On a continuous interval up to a first contact, use (15) provisionally for Lemmas 4 and 5. The lower support test gives Lemma 10, and (39) gives Lemmas 11 and 12. Lemmas 13 to 15 improve the local limits before using the waiting enclosure. Lemma 16 then improves support, integrated error and (15). Apply the early large estimates first and the frozen calculation only from $t_1$. Lemmas 17 and 18 exclude the clock limits if reached. After crossing first use the last part of Lemma 16 and (21) under the provisional rate tests. Up to the last missing cap use (63a) for support, also throughout the large extension. In interval 3 use (64) to (66) on the current history. These support arguments require no improvement of the current rate tests. At each switch use the entering support bound to initialize the new envelope by Lemma 10. Now Lemmas 12 and 20 supply both budgets, and Lemma 21 improves all distance tests. Each time bound on a missing event is used only up to the available endpoint. Continuous contact is therefore impossible.

At a proposed assignment first charge all incoming real masses at their continuous left values by the budget proof, treating a hit at that instant as still waiting from the left. Add the entire increment to the poles, its negative double to $l$ and at most $e^{-2A}$ times the increment to the squared distance. The background moments and lift factors are continuous. Equations (16) to (23) include these jumps. The provisional small faces have strict slack on the left and the total jump is exponentially small. The bound on the effective pole error uses the continuous field and chord bounds with a fixed allowance $e^{-30A}$ for the measurable force. There is no first contact test on the force itself. The field and pole rate bounds on the right follow from the same estimates with the new reference and assigned angles. Apply the observed count estimates on both sides at the same clock, including (58) for new hits. Thus no simultaneous jump can skip the crossing estimates. There are finitely many assignments. Each switch uses the preceding conclusions first, with $W_*$ keeping any earlier smaller scale in the intermediate range. The last switch has no new assignments. Lemma 22 closes its tests by the same continuous argument. This proves entry for all the indicated perturbations on one event.


## Original variables, population pairs and sample training

**Lemma 23 (entry and stability).** Conclusions 1 and 2 and the perturbation assertion of Theorem 1 hold.

**Proof.** Return to original units. The start, clock and completion times and Lemma 22 give entry by $O(\log d+k^{100})$ with $L=O(k^{-198})$ by (8) and the loss scaling. Since $k\to\infty$ this is below $2^{-584}k^{-110}$ and below half any fixed positive basin level. Take $\kappa\ge\max(1,c_+,1/c_-)$. For $g=F_\Theta-F_*$ and $0<\|g\|_2$ sufficiently small, [PROOF_THRESHOLD_WEIGHTS.md](../relu-local-rate/PROOF_THRESHOLD_WEIGHTS.md) (1) gives a parameter direction $\Delta$ with $\|g-DF_\Theta[\Delta]\|_2\le.8\|g\|_2$ and $\|\Delta\|^2\le C\sqrt k\|g\|_2$. Pair with $g$ to obtain fixed $c_{\rm basin},c'>0$ such that
$$
 \|\nabla L\|\ge c' k^{-1/4}L^{3/4}\qquad (L\le c_{\rm basin}).              \tag{73}
$$
For ordinary flow the field is locally Lipschitz by the kernel regularity in (8) or the estimate in Lemma 24 below. The residual mean gives $|S_{\rm orig}-\sum\omega_i|\le C\sqrt L$ for $S_{\rm orig}=\sum|z_i|^2$, hence bounded parameters and global existence by descent. On entering (73), $(L^{-1/2})'\ge(c')^2 k^{-1/2}/2$ while positive, and $-(L^{1/4})'\ge c' k^{-1/4}\|\dot\Theta\|/4$. Thus loss tends to zero and remaining length is at most $4 k^{1/4}L^{1/4}/c'$ at entry. Zero loss is stationary. Parameters converge and the limiting functions agree everywhere by continuity and Gaussian full support.

For (5), the odd residual is the linear form with vector $b-b_*+(\sum_i|z_i|z_i-\sum_j\omega_j e_j)/2$. It vanishes on the indicated paired subspace with fixed initial $b$. The even residual is half the absolute residual for rows $y_i=\sqrt2 z_i$, $i\le m$. Parity kills the linear gradient. Differentiating a single row holding its partner fixed gives $\nabla_{y_i}L_{\rm abs}/(4\sqrt2)$ because the derivative of the absolute row feature is homogeneous of degree one and the even part contributes a factor $1/2$ in both derivative and residual. The partner gradient is opposite. Local uniqueness follows from the absolute field and the locally Lipschitz derivative of $z\mapsto |z|z$. Thus pairing persists, $\dot y_i=-\nabla_{y_i}L_{\rm abs}/4$ and $L_{\rm ReLU}=L_{\rm abs}/4$. This proves the claimed population statement.

For (6) take $T_{\rm hor}>\max(101,3(1+q_{\rm acc})/2+1)$ and choose $H_{\rm err}$ large enough for Lemma 7, (43),(71) and $2H_{\rm err}>T_{\rm hor}+5$. The fixed change of units modifies relative error by a fixed factor only. On the initialization event $S_{\rm orig}(0)\le2B_0d$ by concentration and $L(0)=O(d^2)$. Along (6)
$$
 \dot L\le-\|\nabla L\|^2/2+d^{-2H_{\rm err}}S_{\rm orig}/2 .                 \tag{74}
$$
Stopping at $L(0)+1$ gives $S_{\rm orig}=O(d)$ by the mean bound, excluding contact since the integrated increase is $O(d^{T_{\rm hor}+1-2H_{\rm err}})$. Positive initial row lengths remain positive by the bounded relative velocity on this ball. This argument also applies on any prefix. The preceding entry proof therefore applies. On $d^{-q_{\rm acc}}/2\le L\le c_{\rm basin}$ even the weaker factor $k^{-3/4}$ in (73) beats twice the force for $H_{\rm err}>2+3(1+q_{\rm acc})/4$. Thus descent across this strip takes at most $O(d^{3(1+q_{\rm acc})/2})$ by (74), and strict decrease there precludes upward excursions. This gives the entire last unit. $\square$

**Lemma 24 (empirical transfer).** The empirical assertion of Theorem 1 holds with a single input event for all the indicated prefixes.

**Proof.** The independent slope inclusion has locally bounded compact convex values and is upper semicontinuous by closed slope graphs, affinity in slopes and the vanishing derivative of a zero row. The smaller inclusion has these properties because gradients on the finitely many open cells of the observation hyperplanes extend continuously to their closures. At a differentiability point on a face all incident limits agree by directional derivatives into the cells. Zero observations contribute zero. For either inclusion take Euler polygons on a ball with common local speed bound. A subsequence converges uniformly on a common short interval. Near each limit point all velocities belong to the convex enlargement of its velocity set by any prescribed positive closed ball, by upper semicontinuity. Passing to short difference quotients and then differentiating gives a solution. Preactivations have derivative zero almost everywhere on their zero sets, so the path derivative of $L_n$ pairs with every allowed gradient there as well. Hence $\dot L_n=-\|\dot\Theta\|^2$ almost everywhere, and length up to time $t$ is at most $\sqrt{t L_n(0)}$. The bound on the integral of squared speed gives a limit at every finite terminal time and global continuation.

For a fixed $K_s>H_{\rm err}+10$ we prove on one event accuracy $d^{-K_s}$ for all empirical averages of
$$
 |a\cdot X|(w\cdot X)\,s(v\cdot X)                                       \tag{75}
$$
with unit $a,v,w$ and $s$ the sign, allowing arbitrary slopes at zero, or the constant one. Use $n_0=\lceil d^{2K_s+16}\rceil$. Truncate at $|X|\le d$. For $U=|X|^2{\bf1}_{|X|>d}$ the first two moments are at most $e^{-c d^2}$ by the chi-square exponential moment. On prefixes up to $2^{j+1}n_0$ apply the maximal second moment inequality to centred tail sums at threshold $2^j n_0 d^{-K_s-4}$. It follows by stopping at first absolute crossing and using independence of the remaining centred increments in the terminal square. Summed over $j\ge0$ the failure is at most $4d^{2K_s+8}\mathbb E U^2/n_0$.

Mesh each sphere to $\varepsilon=d^{-2K_s-12}$ with at most $(1+2/\varepsilon)^d$ points by packing. On the truncated ball replacement costs $C\varepsilon d^2+2d^2{\bf1}_{|v_{\rm net}\cdot X|\le d\varepsilon}$. The band has probability $O(d\varepsilon)$ and includes arbitrary zero slopes. Fix a slope for net tests. The bounded variable exponential inequality for products bounded by $d^2$ and band indicators at tolerance $d^{-K_s-4}$ gives total failure
$$
 C(1+2/\varepsilon)^{3d}\sum_{n\ge n_0}\exp(-c n d^{-2K_s-12})=o(1). \tag{75a}
$$
The band, mesh and tail errors are $o(d^{-K_s})$. For a row $z=|z|u$ its derivative along unit $w$ is $|z|[(u\cdot w)|u\cdot X|+(w\cdot X)s(u\cdot X)]$. The first product is included by taking $w=v=u$ in (75). Expand the residual with absolute coefficient sum $\le S_{\rm orig}+c_+k$. Thus on $S_{\rm orig}\le d^4$ the gradient error per row is $\le2|z_i|(S_{\rm orig}+c_+k)d^{-K_s}\le d^{-H_{\rm err}-2}|z_i|$. This is uniform in configurations, observations at zero and choices of slopes.

On this ball write $g=\nabla L$ and $J=\|\Theta-\widetilde\Theta\|$. There is a fixed $p$ such that
$$
 |g_i|\le d^p |z_i|,\qquad
 |g_i-\widetilde g_i|\le d^p(|z_i-\widetilde z_i|+|\widetilde z_i|J).       \tag{76}
$$
Indeed residuals are bounded by $(S_{\rm orig}+c_+ k)|X|$ and their differences by $C d^2 J|X|$ by Cauchy-Schwarz. Derivative differences cost $C|X|$ times row distance plus $C|X|$ times the smaller length on sign disagreement, since smaller length times chord is at most row distance. For nonzero rows disagreement has probability angle divided by $\pi$, independent of radius, and angle is at most $\pi/2$ times chord. Integrating with $\mathbb E|X|^2=d$ proves (76) including zero rows by continuity. Increase $p$ for whole array and relative speed bounds including the empirical errors.

For flows, (74) excludes exit from $S_{\rm orig}\le d^4$ by (6). For descent take $C_{\rm emp}>\max(2K_s+16,2p+H_{\rm err}+4)$ and interpolate each step linearly. Up to exit the displacements from the grid point are at most $d^{p-C_{\rm emp}}$ for the array and that times the starting length per row. Lengths stay within a factor two of their grid values. By (76) this adds $O(d^{2p-C_{\rm emp}})$ relative error, giving (6) along each segment. Again exit is excluded. Interpolate through the first grid point at or beyond the horizon. The time $d^{-C_{\rm emp}}\lfloor d^{C_{\rm emp}+T_{\rm hor}}\rfloor$ misses the horizon by less than $d^{-C_{\rm emp}}\le1$. Apply Lemma 23 and intersect the initialization and input events. This proves all prefix and all run quantifiers. $\square$

## Order of constants

All choices below are fixed before taking $d$ large. In particular the width does not depend on the requested accuracy.

| Order | Constants | Choice and dependence |
|---|---|---|
| 1 | Fixed data, $\iota,\epsilon$ | Take $0<\iota\le1$. Derive (18),(19) with $\epsilon\le.005$ and integral allowance one. Decrease $\epsilon$ for absorption, then fix (21) to (23). |
| 2 | Gaussian constants, $\gamma,\varepsilon_0,C_b$ | Choose the norm and subset constants, $0<\gamma<.1$ and the deletion fraction. Choose $C_b$ by (30). The start is uniform for each later fixed $\eta$ once $P$ absorbs its tail costs. |
| 3 | $C_0,C_9,c_3$ | Use the raw maximum bounds in (37), then (27) with $t_b\le C_bD$ and the bottom band for $C_9$. Take $c_3$ strictly below $.89(.7)/(2R)$ using the leading upper bound in Lemma 16. |
| 4 | $C_{17},c_{16},M_b$ | Use (57), the leading delay $D/(4\beta)$ with $o(D)$ slack in the intermediate range and (64). The upper bound for $B/h_t$ needs only (16) and vanishing shell fractions. Choose $c_{16}$ by (65) and then $M_b$. |
| 5 | $K,K_2,\eta,K',K_+$ | Choose $K,K_2$ large by (40) using the fixed integral allowance, then $\eta<.05$ small for cost below $\iota/2$ in interval 1 eventually. Choose $K'$ and $K_+$ for strict rate slack at the switches. Later integrals are $o(1)$. |
| 6 | $L_{\rm cut},C_4,\alpha$ and comparison constants | Fix the polynomial bounds, then the cutoff exponent, cap contraction, delay, enclosure and comparison constants. Take $C_4$ with slack in (47) for large $P$. Take $\alpha$ small for the large mass budget and $12\alpha<.4\eta$. The leading bound (57) uses only near maximum scores and vanishing timing error. |
| 7 | $P$ | Fix the polynomial interpolation and precision exponents first. Increase $P$ so all Gaussian unions hold, all required $d^C e^{-cA}$ in the large range beat the specified inverse powers, and the mesh union in Lemma 21 holds. In the intermediate range $A=h^{166}$ dominates $\log M$ and the interpolation powers use $M=k$. |
| 8 | $T_{\rm hor},H_{\rm err},K_s,p,C_{\rm emp}$ | Use Lemma 23 after fixing $q_{\rm acc}$, then the sampling precision, polynomial speeds and step bound of Lemma 24. |

This completes the proof of Theorem 1.

