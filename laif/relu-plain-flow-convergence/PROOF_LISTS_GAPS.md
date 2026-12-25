# Learning a list of teacher neurons whose blocks are separated by a power of k

Each teacher neuron has a predicted learning date $\log d/(2a)$, where $a$ is its normalized weight. We consider $k\to\infty$ neurons whose dates split into blocks, with gaps between blocks of at least a fixed power of the maximum of $k$, $\log\log\log d$ and the spans of the two neighbouring blocks. If every block has many neurons after it, or is dense at its end, or is short and satisfies a mild size condition, then training at polynomial width learns the teacher. In particular all $k$ dates may be distinct and sparse.

## Theorem 1

Consider orthonormal teachers and the activations $|x|$ and ReLU. Fix $\kappa\ge1$ and $c_1,c_2>0$. A constant $P_0>0$ can be chosen in terms of these three numbers alone. Fix $P\ge P_0$ and put $m=\lceil d^P\rceil$. Then fix $0\le W<\infty$. There are positive integers $N_0$ and $B$, depending only on $\kappa,c_1,c_2,W$, for which the following holds. Use deterministic data consisting of orthonormal $e_1,\ldots,e_k\in\mathbb R^d$, weights $\omega_i\in[\kappa^{-1},\kappa]$, $b_*\in\mathbb R^d$ and $c_1/d\le S_0\le c_2d$. Take $k\to\infty$ with $k<x(\log x)^{110}$, where $x=\log d$ and all logarithms are natural. Thus $d\to\infty$ as well.

Take independent $y_j\sim N(0,S_0I_d/(md))$, shared by the models. Write $v_+=\max(v,0)$. Use
$$
\begin{array}{c|c|c}
 f_\Theta(X)&f_*(X)&\text{initial rows}\\ \hline
 \sum_{j=1}^m |z_j|\,|z_j^TX| & \sum_{i=1}^k\omega_i|e_i^TX| & z_j=y_j\\
 b^TX+\sum_{j=1}^{2m}|z_j|(z_j^TX)_+ &
 b_*^TX+\sum_{i=1}^k\omega_i(e_i^TX)_+ & z_j=-z_{m+j}=y_j/\sqrt2\quad(j\le m).
\end{array} \tag{1}
$$
For ReLU start $b$ at $b_{\rm in}=b_*+\frac12\sum_i\omega_ie_i$. Train all parameters freely in the Euclidean metric. Write $L=\frac12\mathbb E(f_\Theta(X)-f_*(X))^2$ for $X\sim N(0,I_d)$. Independently of initialization draw an infinite sequence of independent copies of $X$ with noiseless teacher outputs. Let $L_n$ be half the mean squared error on the first $n$ observations, kept fixed during a run. A dot denotes differentiation in physical time $s$.

Let $\mathcal G_n$ be the set of gradients of the empirical formula allowing separate slope choices at zero for every observation and row, in $[-1,1]$ for absolute values and $[0,1]$ for ReLU. A whole zero row has derivative zero. We consider two empirical inclusions, $\dot\Theta\in-\mathcal G_n$ and the inclusion obtained by replacing $\mathcal G_n$ by the closed convex hull of limiting gradients of $L_n$ at differentiability points approaching $\Theta$. An empirical flow is a locally absolutely continuous path satisfying either inclusion almost everywhere. A full-batch gradient descent step of size $h$ subtracts $hg_n$ for any $g_n\in\mathcal G_n$.

Write $a_*=\min_i\omega_i$, $a_i=\omega_i/a_*\in[1,\kappa^2]$ and order the dates $t_i=x/(2a_i)$ increasingly, counting multiplicities. Suppose that the dates admit a partition into consecutive nonempty blocks $J_1,\ldots,J_r$ with the following properties. Let $T_j$ be the first date of $J_j$ and $w_j$ the last date of $J_j$ minus $T_j$. Put
$$
 r_j=\sum_{i\ge j}|J_i|,\quad r_{r+1}=0,\qquad K_j=\max(k,w_j),\quad H_j=\log K_j,\quad
 \widehat K_j=\max(K_j,\log\log\log d). \tag{2}
$$
The gaps satisfy
$$
 T_{j+1}-T_j-w_j\ge\max(\widehat K_j,\widehat K_{j+1})^B\qquad(1\le j<r), \tag{3}
$$
and every block satisfies at least one of the following conditions.

* (a) Many lines follow: $r_{j+1}\ge H_j^{110}$.
* (b) The block is dense at its end:
$$
 \sum_{i\in J_j}\frac1{H_j^{101}+T_j+w_j-t_i}\ge H_j^{100}. \tag{4}
$$
* (c) The block is short: $w_j\le W$, and in addition $r_j>N_0$, or $|J_j|\le6$, or all weights in $J_j$ are equal.

With probability $1-o(1)$ both population gradient flows $\dot\Theta=-\nabla L$ converge in parameters to functions agreeing with their teachers everywhere. For every fixed $A_{\rm acc}>0$ there are fixed $T_s,C_{\rm emp}>0$, depending only on $\kappa,c_1,c_2,P,A_{\rm acc}$, such that with joint probability $1-o(1)$, simultaneously for both models and every sample prefix of size $n\ge\lceil d^{C_{\rm emp}}\rceil$, all empirical flows at physical time $d^{T_s}$ and all full-batch runs with step $d^{-C_{\rm emp}}$ at index $\lfloor d^{C_{\rm emp}+T_s}\rfloor$ have population loss at most $d^{-A_{\rm acc}}$. Both inclusions admit global solutions.

For fixed $\kappa,c_1,c_2,P,W,A_{\rm acc}$ the supremum of the failure probabilities over all admissible deterministic problems with $k$ lines tends to zero as $k\to\infty$. The events may depend on the problem. No constant depends on $k$, on the number of blocks or on their sizes. The numbers $N_0$ and $B$ are finite, but the proof gives no explicit values for them.

## Corollaries, an example and the size of the class

**Corollary 2 (nearly equal dates in separated groups).** Fix $W$ and take $N_0,B$ from Theorem 1. The conclusions hold for groups of dates of any sizes, each of spread at most $W$, with gaps of at least $\max(k,\log\log\log d)^B$ from the last date of a group to the first date of the next, provided that every group which begins with at most $N_0$ lines left (its own lines included) has at most six members or equal weights. In particular all $k$ dates may be distinct with consecutive distances at least $\max(k,\log\log\log d)^B$.

**Proof.** For $k\ge W$ every group has $K_j=k$, so (3) is the stated gap. Condition (c) holds for each group. $\square$

**Corollary 3 (arbitrary first part).** Fix $W\ge0$ and $C\ge1$, and put $q=\lceil(C\log k)^{110}\rceil$. The first $k-q$ dates may be arbitrary within an interval of length $k^C$. The conclusions hold if the last $q$ dates begin at least $\max(k^C,\log\log\log d)^B$ after the last of these and satisfy the condition of Corollary 2 among themselves, with $k$ there still denoting the number of all lines.

**Proof.** Take the first part as the block $J_1$. Then $K_1\le k^C$, $H_1\le C\log k$ and $r_2=q\ge H_1^{110}$, which is (a). The first gap satisfies (3), since $\max(\widehat K_1,\widehat K_2)\le\max(k^C,\log\log\log d)$ for large $k$. The other blocks satisfy (c). $\square$

**Which $k$ occur.** Put $\Lambda=\max(k,\log\log\log d)$ and
$$
 R_\kappa(x)=(1-\kappa^{-2})\,x/2 .
$$
All dates lie in $[x/(2\kappa^2),x/2]$, an interval of length $R_\kappa(x)$, and every point of this interval is the date of an admissible weight. The spans and gaps of a list therefore add up to at most $R_\kappa(x)$. For all sufficiently large $k$ the following holds.

1. For every $k<x(\log x)^{110}$ the class is nonempty. For equal weights one block satisfies (b), because $k/H^{101}\ge H^{100}$ with $H=\log k$.
2. Lists with at least two blocks exist if and only if $\Lambda^B\le R_\kappa(x)$. Necessity is (3). For sufficiency take $k-1$ equal dates, which satisfy (b), and one date at distance $\Lambda^B$ after them, which satisfies (c). In particular $\kappa>1$ is needed.
3. Lists in which every block is a single line exist if and only if $(k-1)\Lambda^B\le R_\kappa(x)$. This allows $k$ up to order $x^{1/(B+1)}$, with a constant depending on $\kappa$ and $B$.
4. If $\Lambda^B>R_\kappa(x)$, then only one block is possible. Here $r_1=k$, so by Section 2 below a block satisfying (c) also satisfies (b), and (a) is impossible. The theorem then gives nothing beyond the one block case of Theorem XIII.

**Example.** Fix $\kappa>1$, put $k=\lfloor\log\log d\rfloor$ and take
$$
 t_{k-i}=\frac x2-i\,k^B\qquad(0\le i<k). \tag{5}
$$
Here $\log\log\log d\le k$ and $k^{B+1}\le R_\kappa(x)$ for large $k$, so singletons satisfy (3) and (c). Since $a=x/(2t)$, neighbouring weights differ by $(2+o(1))k^B/\log d\to0$. This list does not satisfy the hypotheses of the other theorems of this directory.

* For Theorem XIII, in any partition the last block has $H_r\ge\log k$ and sum at most $H_r^{-101}+\sum_{i=1}^{k-1}1/(ik^B)<1<H_r^{100}$.
* For Theorem XV the sum in `PROOF_LISTS_LATE.md` (2) is below one for every admissible date $T$ and $Z\ge\log k$, and the count of dates there implies that sum condition.
* Theorems I to VIII concern equal weights. Theorem XII needs a fixed lower bound on the distance of unequal weights, Theorem IX needs $k\ge x(\log x)^{110}$, and Theorems X, XI, XIV and XVI to XIX concern fixed $k$.

**Relation to Theorems XIII and XV.** Theorem XIII is Theorem 1 of `PROOF_LISTS_DENSE.md`. Its hypotheses are (a) for $J_1,\ldots,J_{r-1}$ and (b) for $J_r$, with gaps at least $\max(K_j,K_{j+1})^{B_*}$ for a constant $B_*$ of its own. For one block Theorem 1 with (b) has the same hypotheses and the same conclusions on exact flows, samples and descent. Theorem XIII also states an early entry time and a bound for perturbed flows. For several blocks Theorem 1 allows (b) and (c) at every position. Its gap condition has its own power $B$ and contains the term $\log\log\log d$, which matters only if $k$ and the neighbouring spans are smaller than that number. Hence neither gap condition is claimed to imply the other. Theorem XV is Theorem 1 of `PROOF_LISTS_LATE.md`. It treats a dense group followed by at most $Z$ late lines, where the first late gap may be as short as $k/Z$ and the later gaps as short as $Z^B$ with $Z\ge\log k$. Such short gaps are in general not covered here. Conversely Theorem XV needs the dense group, which (5) does not have. The new part of Theorem 1 is the treatment of short blocks after which few lines remain, without a dense group before them.

## Proof of Theorem 1

We refer to numbered formulas by a letter: D = [PROOF_LISTS_DENSE](PROOF_LISTS_DENSE.md), L = [PROOF_LISTS_LATE](PROOF_LISTS_LATE.md), F = [PROOF_FINITE_WEIGHTS](PROOF_FINITE_WEIGHTS.md), G = [PROOF_CLOSE_GROUPS](PROOF_CLOSE_GROUPS.md), S = [PROOF_SMALL_SAMPLES](PROOF_SMALL_SAMPLES.md). Constants $C,c>0$ may change and depend on $\kappa,c_1,c_2$ and on earlier choices named in the text. They never depend on $k,d$, the list or the position of a block.

### 1. Conventions and general facts

Use the units of D: rows are divided by $\sqrt{a_*}$ and $t$ is normalized time. The continuum solution starts at squared length $S_0/a_*$ in the direction of a standard Gaussian mark $q\in\mathbb R^d$ in the completed teacher frame. Write $r_z$ for squared length, $u$ for direction, $M_f$ for the row law weighted by $r_z$, $S_f$ for its mass, $y$ for the length of $u$ off the teacher span and $B_i=\int u_i^2\,dM_f$. With $J(v)=\sqrt{1-v^2}+v\arcsin v-1$,
$$
 u'=-\nabla_s\mathcal H,\qquad(\log r_z)'=-4\mathcal H,\qquad
 \mathcal H(u)=c+\int J(u\cdot v)\,dM_f(v)-\sum_ia_iJ(u_i),\qquad c=S_f-A_{\rm tot}, \tag{6}
$$
where $A_{\rm tot}=\sum_ia_i$. Put $\alpha=\pi/2$, $b=J(1)=\pi/2-1$, $\beta=b-\tfrac12$, $g_0=2b=1+2\beta$, $\theta=1-1/g_0$, $J_4(v)=J(v)-v^2/2$, $G(v)=J_4'(v)/v$. By D(5),
$$
 0\le J_4\le\beta v^4,\quad vJ_4'\ge4J_4,\quad v^2/6\le G\le bv^2,\quad 6G/v^2=1+O(v^2). \tag{7}
$$
The series $J(v)=\sum_{n\ge1}\eta_nv^{2n}$ has positive coefficients, $\eta_1=\frac12$, $\sum\eta_n=b$, and $\eta_n=O(n^{-5/2})$. The law $M_f$ is invariant under reflections of teacher coordinates, rotations off the span and permutations of teachers of equal weight, by uniqueness.

For a set $W'$ of waiting lines let the reduced residual be the residual with the features of $W'$ replaced by their means. Denote its norm by $e$, put $E^r=e^2/2$, let $E$ be the energy, $E_{W'}=b\sum_{W'}a_i^2/2$, $B_{W'}=\int\sum_{W'}u_i^2\,dM_f$, and let $\mathcal D=-E'$ and $\mathcal D_r$ be the squared row gradient norms of the true and the reduced energy. A completed line is a line outside $W'$. We write $I$ for the set of completed lines and $\tau$ for the weight of $W'$, so $\tau=0$ or $\tau\ge1$. The mean of the reduced residual is $c$. We use the following facts.

* **(E)** By D(7), $0\le E^r-(E-E_{W'})\le CB_{W'}$, and $\Phi=E-E_{W'}$ is nonincreasing with $\Phi'=-\mathcal D$. The tensor expansion after D(7) reads
$$
 e^2=c^2+\sum_{n\ge1}\eta_n\Big\|\int u^{\otimes2n}dM_f-\sum_{i\in I}a_ie_i^{\otimes2n}\Big\|^2 . \tag{8}
$$
* **(M)** By D(9), $S_f\le Ck$ from time one on, for every list.
* **(R)** By D(8), on the length cut $||q_o|/\sqrt d-1|\le d^{-1/4}$ with $U_{\rm W}(v)=\arcsin(v)/v\in[1,\min(\alpha,1+bv^2)]$,
$$
 (\log|u_i/y|)'=a_iU_{\rm W}(u_i)-D_i^{\rm st}+D_o^{\rm st},\qquad B_i\le D_i^{\rm st}\le\alpha\sqrt{S_fB_i},\qquad 0\le D_o^{\rm st}\le\alpha S_f/\sqrt{d-k}. \tag{9}
$$
On $[0,2x]$ the last term has integral $o(1)$, because $k<x(\log x)^{110}$.
* **(P)** By D(10), applied to one coordinate or to a set of coordinates with mark norm $\Gamma$ and largest weight $a$, date $t_a$,
$$
 |u|/y\le4\Gamma e^{-a(t_a-t)}\quad\text{while }\Gamma e^{-a(t_a-t)}\le c_{\rm small},\quad 0\le t\le2x. \tag{10}
$$
* **(C)** By D(6) and the paragraphs between D(6) and D(7), a positive measure whose second moment matrix has operator norm $\le N'$ contributes at most $CN'$ to the centred field through spherical order two. The spherical Hessian of the field of a source is Lipschitz in the test and in the source direction, with constant proportional to the mass.

D(4) to D(10) and D(15) are stated for every list with $k<x(\log x)^{110}$ and use neither blocks nor D(2). Hence they hold here.

We also need two local facts for a reflection invariant law and learned weights in $[1,\kappa^2]$. They are F(78) and F(86) and have no hypothesis on the list.

* **(F1)** There is $e_0=e_0(\kappa)\in(0,1)$ such that $e\le e_0$ implies
$$
 .2e^2+\tau c\le C\sqrt k\sqrt{\mathcal D_r},\qquad a_i-B_i\le c/b+C\sqrt{\mathcal D_r}\quad(i\in I). \tag{11}
$$
F(78) asks for the full reduced problem with learned weights in a fixed interval, a constant target and small norm. The threshold $e_0$ comes from choices depending on $\kappa$ alone (F(79) to F(85)). It does not depend on $k$.
* **(F2)** $|\sqrt{\mathcal D_r}-\sqrt{\mathcal D}|\le C\sqrt{B_{W'}}$, since the omitted field and its gradient are at most $C|u_{W'}|^2$ and $C|u_{W'}|$. Moreover $\sqrt{\mathcal D_r}\le C\sqrt k\,e$, by pairing the reduced residual with the bounded features and their bounded derivatives and using (M).

**Exits, plateaus and constants.** Put $U=40$ and $U_1=61$. Block $j$ starts at $s_j=T_j-F_0H_j$. An exit of block $j$ is a time $t_j^{\rm end}$ with
$$
 s_j\le t^{\rm end}_j\le T_j+\widehat K_j^{U_1},\qquad e(t_j^{\rm end})\le k^{-10}\ \ (j<r),\qquad e(t_j^{\rm end})=o(1)\ \ (j=r), \tag{12}
$$
where $J_1,\ldots,J_j$ count as completed. The interval $[t_j^{\rm end},s_{j+1}]$ is called a plateau. We write $W_j=\bigcup_{i\ge j}J_i$, $H=\log k$, and use exponents chosen in this order: first those inside D and the exponents of Section 3, then $A_0$, then $V>40(A_0+10)$, then $B>4U_1+4V+200$, then $F_0>V+100$. The local horizon $K_j^U$ of D stays as it is. The number $U_1$ enters only in Section 6.

**Inputs at a start.** These are the inputs of D, "Starting a block". Let $K=K_j$, let $O$ be the set of completed lines at $s_j$, let $N$ be the weight of $W_j$ and $v_i=\exp(a_i(s_j-t_i))$ for $i\in J_j$. Restrict the marks of $J_j$ and of $W_{j+1}$ separately to balls of radius $K^{50}$, and use the length cut.

* (I1) The rows assigned to an old axis $i\in O$ have mass $a_i+O(K^{-A_0})$ and lie within chord $K^{-A_0}$ of $\pm e_i$.
* (I2) Principal rows have projection length at most $K^{-A_0}$ on the span of $O$ and mass $N+O(K^{-A_0})$. Bad rows have arbitrary old projection and mass at most $K^{-A_0}$.
* (I3) For the principal and for the bad class separately, the mass law of the mark $q_{J_j}$ on its ball is a constant times the Gaussian law, to relative error $O(K^{-A_0})$.
* (I4) On all these rows $u_i/y=v_iq_i(1+O(K^{-A_0}))$ for $i\in J_j$. The ratios $|u_{W_{j+1}}|/y$ stay below every fixed inverse power of $K$ during the block.
* (I5) All other rows have total mass at most $e^{-cK^{100}}+O(e^{-c\sqrt d})$ at $s_j$.

At the first start all these rows are principal and $O$ is empty. Section 6 proves the inputs by induction.

### 2. Blocks with many followers or a dense end

**Lemma 1.** Let $J_j$ satisfy (a) or (b) and suppose that (I1) to (I5) hold at $s_j$. Then the block has an exit with $t_j^{\rm end}\le s_j+K_j^{40}$, and the estimates D(12) to D(59) hold on $[s_j,t_j^{\rm end}]$.

**Proof.** Write $K,H_\circ$ for $K_j,H_j$ and $e_j=T_j+w_j$ for the last date of the block. The calculation D(12) to D(54) uses the inputs, $k\ge H_\circ^{110}$ and a tested mass floor $L\ge H_\circ^{98}$, where $L=M+\sum b_i$ is the background mass in the represented coordinates, $M$ its part off the axes and $b_i$ its second moments on the arriving axes. The later lines enter it as inactive lines without background moment. In (a) we have $k\ge r_{j+1}\ge H_\circ^{110}$. In (b) every summand of (4) is at most $H_\circ^{-101}$, so $k\ge|J_j|\ge H_\circ^{201}$. Only the floor and the time after the last hit depend on the kind of block.

*Case (a).* This is the nonfinal block of D. The hypothesis there is $\sum_{i>j}|J_i|\ge H_j^{110}$, which is (a). All later lines are inactive, so D(23) gives $L\gtrsim H_\circ^{109}$, and D(58), D(59) and the extension by $K^{24}$ units give reduced norm at most $K^{-10}\le k^{-10}$.

*Case (b) with $r_{j+1}=0$.* This is the final block of D, with (4) as D(2). The exit has $e=o(1)$.

*Case (b) with $r_{j+1}>0$.* D proves the floor only for the final block, so we write out the argument. The bounds D(23) and D(26) count all inactive lines $n_{\rm in}$, the later ones included, with the term $-c\,n_{\rm in}$ on the favourable side. Put $W_0=H_\circ^{98}$.

(i) Suppose $L(t)\le C_0W_0$ at some time up to the last hit or during the additional wait in (iv). For $0\le t-v\le6k/H_\circ^{100}$ the positive time term in D(26) is at most $CH_\circ\cdot H_\circ^{98}\cdot k/H_\circ^{100}=o(k)$. The backward contact argument of D after (26) then gives $M(v)\le CM(t)$. Dividing D(22) by its terminal multiplier gives, for a line of $J_j$ learned at $t$ with hit time $\sigma_i$,
$$
 b_i(v)\le C(1+t-v)b_i(t),\qquad b_i(t)\ge c/(1+t-\sigma_i)\ \text{ if }\sigma_i\text{ lies in this interval}. \tag{13}
$$
Actively waiting lines have $b_i\ge c$, and inactive lines of $J_j$ satisfy $b_i(v)\le Cb_i(t)$. Hence $L(v)\le C(1+t-v)L(t)$.

(ii) Suppose moreover that a line of $J_j$ still waits at $t$. It cannot have waited actively for $h=H_\circ^{101}$ units. Otherwise its clock D(43) gains at least $ch/((1+h)L(t))\ge cH_\circ^{-98}$ on $[t-h,t-h/2]$ by (i), and D(44) with $\lceil H_\circ^{99}\rceil$ contradicts the remaining $h/2$ units. By D(33) this gives $t\le e_j+h+CH_\circ$.

(iii) Omit from (4) the summands with $e_j-t_i>2k/H_\circ^{100}$. They sum to at most $H_\circ^{100}/2$. Since $h\le k/H_\circ^{100}$, every remaining learned line has age at most $e_j-t_i+h+CH_\circ$, which lies in the range of (i). Its summand is at most $Cb_i(t)$ by (13). The same holds for actively waiting lines. Inactive lines of $J_j$ number at most $CH_\circ L(t)$ and contribute at most $CH_\circ L(t)/h\le CL(t)$. The later lines are not in the sum. So $H_\circ^{100}/2\le CL(t)$, which contradicts $L(t)\le C_0H_\circ^{98}$. Thus $L/W_0\to\infty$ through the last hit $t_h$.

(iv) After $t_h$ stop when $\mathsf B/\max b_i\ge H_\circ^{80}$, where $\mathsf B=\sum_{J_j}b_i$. If this does not hold at once, then $\mathsf B(t_h)\le CH_\circ^{80}$ and $M(t_h)/W_0\to\infty$. A first failure of $L\ge W_0$ within $k/H_\circ^{100}$ units would give $M(t_h)\le CW_0$ by (i), which is excluded, so $M\ge1$ before stopping. If no stop occurs by $t=t_h+k/H_\circ^{100}$, put $I_M=\int_{t_h}^tM^\theta\ge k/H_\circ^{100}$. By D(21), $M\le Ck$ and $t_h\le e_j+CH_\circ+C\sqrt k$,
$$
 \max b_i(t)\le\frac{CM(t)^\theta}{I_M},\qquad b_i(t)\ge\frac{cM(t)^\theta}{I_M+Ck^\theta(e_j-t_i+\sqrt k)} .
$$
Since $\theta<.13$ and $k\ge H_\circ^{201}$, we have $H_\circ^{100}k^{\theta-1}\le1$ and $H_\circ^{100}k^{\theta-1/2}\le H_\circ^{101}$. Each quotient $b_i(t)/\max b_i(t)$ is therefore at least $c/(H_\circ^{101}+e_j-t_i)$, and (4) gives $\mathsf B/\max b_i\ge cH_\circ^{100}>H_\circ^{80}$.

(v) Freeze the membership at this stop with the deterministic teacher tests of D. For an extension parameter $z\ge0$, D(21) gives $b_i\asymp\mathfrak r\,b_i^0/(1+zb_i^0)$ with freeze moments $b_i^0$. On retained rows the scores are below $H_\circ^5$. Bounding the numerator of a square by $\max b_i^0/(1+z\max b_i^0)$ and the denominator from below by $c\sum_ib_i^0q_i^2/(1+z\max b_i^0)\ge c\,\mathsf B(t_f)/(1+z\max b_i^0)$ gives $u_i^2\le CH_\circ^{-75}$ on each arriving axis. This uses only the ratio in (iv) and no mass floor. Therefore the error bound before D(59) holds on the extension, and D(58) holds with $M-\tau$, where now $\tau$ is the weight of the later lines, because $M-\tau=-l/2-\sum_{\rm learned}d_i$ with $l=-2c$ up to omitted mass and $d_i=b_i+p_i-a_i$. In the last half of an extension by $K^{24}$ units some point has integrand at most $CH_\circ K^{-24}$ in D(58). Summing over at most $k$ lines gives reduced norm at most $CkH_\circ K^{-24}+K^{-D/6}\le K^{-10}$, where $D$ is the large constant in the assignment threshold $J=DH$ introduced before D(12).

In all cases the elapsed time is at most $F_0H_\circ+w_j+CH_\circ+C\sqrt k+k/H_\circ^{100}+K^{24}\le K^{40}$, or in the final block with $k^{20}$ in place of $K^{24}$. $\square$

**Reduction to short blocks.** Let $J_j$ satisfy (c) and $r_j\ge H^{203}$. For large $k$ we have $K_j=k$ and $H_j=H$. If $|J_j|\ge2H^{201}$, then the sum in (4) is at least $2H^{201}/(H^{101}+W)\ge H^{100}$ and (b) holds. Otherwise $r_{j+1}\ge H^{203}-2H^{201}\ge H^{110}$ and (a) holds. So it remains to treat

> **short blocks**: blocks with (c) and $r_j<H^{203}$.

Since $r_1=k$, a short block is never the first one. When it starts, at least $k-H^{203}\ge k/2$ lines are completed and one gap has passed, so $x\ge2\Lambda^B$. A last block satisfies (b) or is short, since (a) is impossible for it.

### 3. Entry of a short block

**Lemma 2.** Let $\varepsilon_1\in(0,1)$. There is $N_0=N_0(\varepsilon_1,\kappa,W)$ with the following property. Let $J=J_j$ be a short block for this $N_0$ and suppose that (I1) to (I5) hold at $s_j$ with $K=k$ and that the reduced energy with waiting set $W_j$ is at most one there. Then for all sufficiently large $k$ there is a time $t^0\le T_j+H^{C'}$ at which the reduced norm with waiting set $W_{j+1}$ is at most $\varepsilon_1$. Here $C'$ depends only on $\kappa$.

The proof occupies this section. Write $T=T_j$, $n=|J|$, $a$ for the weight of date $T$, $N$ for the weight of $W_j$, $\Delta_i=t_i-T\in[0,W]$, $s=t-T$ and
$$
 \mathsf K=N+n+2,\qquad h=\log\mathsf K .
$$
All weights are at least one, so $n\le r_j\le N\le\kappa^2H^{203}$ and $N\ge\mathsf K/5$. For $i\in J$ we have $|a_i-a|\le2\kappa^4W/x\le k^{-B+1}$. Let $\nu$ be the law, weighted by squared length, of the principal and bad rows and $R_\nu$ its mass, let $p_i$ be the mass assigned to $i\in O$, $\eta_i=p_i-a_i$, $l=-2c$, $\rho$ the largest chord of an old assigned row to its pole, $m_o=\max_{i\in O}\int u_i^2d\nu$ and $R_{\rm disc}$ the mass of the rows in (I5). The projection of $u$ on $J$ is $z$, and $r_N=\sqrt{1-|z|^2}$. The projected centred field is
$$
 h_N(z)=\int J(z\cdot v_J)\,d\nu(v)-a\sum_{i\in J}J(z_i). \tag{14}
$$

#### 3.1 The outer errors

We work up to the first contact with one of the tests
$$
 R_\nu\le H^{C_a},\quad |l|+\max_O|\eta_i|\le k^{-3/4},\quad m_o\le k^{-10},\quad\rho\le k^{-10},\quad R_{\rm disc}\le e^{-k},\quad \int u_i^2d\nu\le C_b\ (i\in J), \tag{15}
$$
on a time interval of length at most $H^{C_a}$. Here $C_b$ depends on $\kappa$, and in the cases 2 and 3 below also on $N_0$.

*Fields.* The second moment matrix of $M_f$ is diagonal. Its entries are at most $p_i+Ck\rho^2+m_o+R_{\rm disc}$ on $O$, $C_b+Ck\rho^2+R_{\rm disc}$ on $J$, negligible on the later lines by (I4) and (I5), and $S_f/(d-k)$ off the span. By (C) the field through order two is at most $C(1+C_b)$. Consequently $R_{\rm disc}\le(e^{-ck^{100}}+e^{-c\sqrt d})e^{CH^{C_a}}$, which improves its test.

*Reduction to $h_N$.* On principal and bad rows the true angular rates of the coordinates $z_i$ and of $r_N$, the divided rates $(\log|z_i/r_N|)'$ and the field $\mathcal H$ agree with those of (14) up to an error $k^{-1/2}$. The contributions are as follows.

1. The mean is $|l|/2$. After collapsing the old rows on their poles, at cost $Ck\rho$ through order two by (C), the old lines contribute $\sum_O\eta_iJ(u_i)$, at most $C\max|\eta_i|$ through order two, since the axes are orthogonal.
2. Omitting the components of $\nu$ outside $J$ changes the value by at most
$$
 \delta_0=C\sqrt{R_\nu\big(m_o+S_f/(d-k)+B_{W_{j+1}}\big)}\le k^{-4},
$$
because $J$ is Lipschitz and $\int|u_{\rm rest}\cdot v_{\rm rest}|d\nu(v)\le\sqrt{R_\nu\lambda}$ with $\lambda$ the largest omitted second moment. The spherical Hessian of the omitted part is Lipschitz with constant $CR_\nu$. Second differences at step $\delta_0^{1/3}$ bound its first two derivatives by $CR_\nu\delta_0^{1/3}\le k^{-1}$.
3. The later centred teachers cost $C|u_{W_{j+1}}|$, which is negligible by (I4). Replacing $a_i$ by $a$ on $J$ costs $C\max|a_i-a|\le k^{-B+2}$.
4. For the divided rates integrate the derivative from the equator $z_i=0$, where the $i$th component vanishes by reflection, for $|z_i|\le1/2$, and divide directly otherwise. For $r_N$ average the logarithmic rates of the outer coordinates with weights $u_h^2/r_N^2$. By (9) these rates, apart from the common angular subtraction, are at most $C(\max|\eta_i|+k\rho+\sqrt{R_\nu m_o}+R_{\rm disc})$ for $h\in O$ and $CS_f/\sqrt{d-k}$ off the span. The later coordinates enter with a negligible weight.

*Pole equations.* By reflection each pole is stationary in angle. Evaluating the field at $e_i$, $i\in O$, gives
$$
 p_i'=2p_i(l-g_0\eta_i+\epsilon^{\rm p}_i),\qquad |\epsilon_i^{\rm p}|\le C\Big(\int u_i^2d\nu+k\rho+R_{\rm disc}\Big)+\text{negligible}, \tag{16}
$$
since $J(v)\le bv^2$. Mass balance is $l/2+\sum_O\eta_i=N-R_\nu-R_{\rm disc}$, and its left side starts at $O(k^{1-A_0})$ by (I1) and (I2). Put $X_0=l/2$. Then
$$
 \eta_i'=4p_iX_0-2g_0p_i\eta_i+2p_i\epsilon_i^{\rm p},\qquad X_0'=-\sum_O\eta_i'-R_\nu'-R_{\rm disc}' . \tag{17}
$$
The homogeneous part transports signed mass between the centre and the leaves with nonnegative rates and preserves the sum. Therefore $Y=|X_0|+\sum_O|\eta_i|$ satisfies $Y'\le C\sum_O|\epsilon_i^{\rm p}|+|R_\nu'|+|R'_{\rm disc}|\le H^{C}$, using $\sum_O\int u_i^2d\nu\le R_\nu$ and the bounded field. Integration over the interval gives $Y\le H^C$. The centre alone has damping $4\sum_Op_i\ge ck$, because $|O|\ge k/2$ and $p_i\ge1/2$, and input at most $C(Y+H^C)$. So $|l|\le H^C/k$. Each leaf has damping at least $c$ and input $C(|l|+|\epsilon_i^{\rm p}|)$. Altogether
$$
 |l|+\max_O|\eta_i|\le H^{C}/k,\qquad \Big(\sum_O\eta_i^2\Big)^{1/2}\le H^{C}k^{-1/2}. \tag{18}
$$
This improves the second test in (15).

*Old projections and chords.* On every row the ratios of the coordinates in $O$ to $r_N$, respectively to the dominant coordinate of an old assigned row, change by a factor $1+o(1)$ over the interval, by item 4 and (15). The new coordinates and the mass need the information of the three cases below. Let $\mathcal C(z)=-2h_N+z\cdot\nabla h_N$ be the logarithmic rate of $\sqrt{r_z}\,r_N$. By item 4 it is also the logarithmic rate of $\sqrt{r_z}|u_h|$, $h\in O$, up to $k^{-1/2}$. We shall show

* (O1) for every mark in the ball the integral of $\mathcal C(z)_+$ along a row is at most $C\log(2+|q_J|)+C\log\mathsf K+C$ in case 1, and at most $C\log(2+|q_J|)+C$ in cases 2 and 3,
* (O2) $|u_i|\le H^{C}k^{50-A_0}$, $i\in J$, on old assigned rows.

By (O1), (I2), (I3) and Gaussian integration $m_o\le H^C(k^{-2A_0}+k^{-A_0})$, and by (O2) $\rho\le H^Ck^{50-A_0}+2k^{-A_0}$. For $A_0\ge100$ these improve (15).

#### 3.2 The approach

Let $\Gamma=|q_J|$. For $s\le s_0$ with $\mathsf K^2e^{2as_0}\le1$ we claim, on principal and bad rows with $\Gamma e^{as}\le c_{\rm small}$,
$$
 z_i/r_N=f\,q_i\,e^{a(s-\Delta_i)}\exp O\big((\Gamma^2+\mathsf K^2)e^{2as}+k^{-1/3}\big),\qquad
 \begin{cases}f=1+O(k^{-A_0})&\text{principal},\\0\le f\le1&\text{bad},\end{cases} \tag{19}
$$
where $f=y(s_j)/r_N(s_j)$, together with
$$
 \frac{r_z(t)}{r_z(s_j)}\le C(1+\Gamma e^{as})^{C}\ \text{ for all }\Gamma,\qquad
 \log\frac{r_z(t)}{r_z(s_j)}=O\big((\Gamma^2+\mathsf K^2)e^{2as}+k^{-1/3}\big)\ \text{ if }\Gamma e^{as}\le c_{\rm small}, \tag{20}
$$
and $\int|z|^2d\nu\le C\mathsf K^2e^{2as}$.

The initial value is (I4), with $v_i=e^{a_i(s_j-t_i)}=e^{a(s_j-T-\Delta_i)}(1+O(k^{-1}))$. By (9), (14) and the nonnegative divided student term, $(\log|z_i/r_N|)'\le a+abz_i^2+k^{-1/2}$. As long as $|z|/r_N\le2\Gamma e^{as}$ the excess integrates to $O(\Gamma^2e^{2as})+o(1)$, which gives the upper bound by first contact. The logarithmic mass rate is $-4h_N+O(k^{-1/2})\le4a\sum J(z_i)+k^{-1/2}\le C|z|^2+k^{-1/2}$. After $\Gamma e^{as}$ has passed $c_{\rm small}$ at most $a^{-1}\log_+(\Gamma e^{as}/c_{\rm small})$ units remain, with rate at most $C$. This is the first bound of (20). Its constants depend on the teacher term only. By (I3), $|z|^2\le\min(1,4\Gamma^2e^{2as})$ up to a constant factor, and Gaussian moments,
$$
 \int|z|^2d\nu\le CN\,\mathbb E\big[\Gamma^2e^{2as}(1+\Gamma e^{as})^C\big]\le CNn\,e^{2as}\le C\mathsf K^2e^{2as},
$$
because $\Gamma^2$ is a $\chi_n^2$ variable and $ne^{2as}\le1$. For $|z|\le1/2$, pairing the signs of $v_i$ bounds the divided student term by $C\int v_i^2d\nu\le C\mathsf K^2e^{2as}$, and the student part of $4h_N$ by the same quantity. Integration gives the lower bounds in (19) and (20). The errors $k^{-1/2}$ integrate to $O(Hk^{-1/2})$.

On an old assigned row the ratio $|u_i/u_h|$, $i\in J$, to its dominant coordinate $h\in O$ starts at most at $2v_i|q_i|K^{-A_0}$ and has logarithmic rate at most $a+abu_i^2+k^{-1/2}$, so it stays at most $4k^{50-A_0}e^{a(s-\Delta_i)}$ during the approach.

#### 3.3 The three cases

Fix $K_0=K_0(\varepsilon_1,\kappa,W)$ as required in case 1 and put $N_0=\lceil K_0\rceil$. By (c) one of the following holds: (1) $r_j>N_0$, hence $\mathsf K>K_0$. (2) $r_j\le N_0$ and $n\le6$. (3) $r_j\le N_0$ and all weights in $J$ are equal. In each case we find a time at which the projected centred residual
$$
 \mathcal R_N=\int\big(\psi_{z}-1\big)d\nu-a\sum_{i\in J}(\psi_{e_i}-1),\qquad
 \|\mathcal R_N\|^2=\iint J\,d\nu d\nu-2a\sum_{i\in J}\int J(z_i)d\nu+na^2b, \tag{21}
$$
in which $\psi_z$ denotes the feature conditioned on the coordinates in $J$, has norm at most $\varepsilon_1/4$.

*From (21) to Lemma 2.* The reduced residual with waiting set $W_{j+1}$ consists of the mean $-l/2$, the old pole errors of norm at most $\sqrt b(\sum\eta_i^2)^{1/2}$, chord and discard errors of norm at most $Ck\rho+CR_{\rm disc}$, and the centred contribution of $\nu$ minus that of the teachers in $J$. Conditioning the last part on $J$ lowers its squared norm by
$$
 \iint\big[J(u\cdot v)-J(z\cdot v_J)\big]d\nu d\nu\le CR_\nu^{3/2}\big(m_o+S_f/(d-k)+B_{W_{j+1}}\big)^{1/2},
$$
and replacing $a$ by $a_i$ costs $Cn\max|a_i-a|$. By (15) and (18) all these are $o(1)$. So the reduced norm is at most $\varepsilon_1/4+o(1)$.

*Second moments in cases 2 and 3.* The reduced energy with waiting set $W_{j+1}$ exceeds the one with waiting set $W_j$ by at most $b\kappa^4n/2$, by D(7). It is therefore at most $1+b\kappa^4n/2$ at $s_j$ and, by (E), at most $2+b\kappa^4n/2$ afterwards. The term $n=1$ of (8) gives $\sum_J(B_i-a_i)^2\le C\kappa^4N_0$. Hence the last test in (15) holds with $C_b=C_b(\kappa,N_0)$, the fields are bounded by a constant $C(\kappa,N_0)$, and over a time interval of length $\Theta$ after the approach all masses, including $R_\nu$, change by at most a factor $e^{C\Theta}$. In these cases (O1) and (O2) are immediate from Section 3.2 and bounded rates, if the remaining time is at most a constant depending on $\kappa,W,N_0,\varepsilon_1$.

#### 3.4 Case 1: large incoming mass

The calculation is a clock argument on the $n$ new axes with size parameter $\mathsf K$. It has the form of the section "Entry when $L$ is large" of `PROOF_LISTS_LATE.md`. There the incoming law comes from a dense prefix, and the errors in it are powers of $\log k$. Here the law comes from (I1) to (I5), and all outer errors are at most $k^{-1/3}$. Since $\mathsf K\le H^{204}$ for large $k$, they are smaller than any fixed power of $\mathsf K^{-1}$. We give the calculation in the present setting. In this subsection $C,c$ depend on $\kappa$ only, unless indicated, and $\mathsf K$ is larger than a constant depending on $\kappa,W,\varepsilon_1$ and the parameters chosen below.

**Set-up.** Put $s_0=-12h/a$. This is after $s_j$, since $h\le204\log H+C$. Background rows are the principal rows with $q_i^2/2<h^5$ for all $i\in J$. All other rows of $\nu$ are tails. Rows with $\Gamma\le\mathsf K^2$ satisfy (19), (20) at $s_0$ with error $O(\mathsf K^{-19})$, and all background rows are of this kind. Let
$$
 M=\int_{\rm bg}r_N^2d\nu,\quad b_i=\int_{\rm bg}z_i^2d\nu,\quad L=M+\sum_Jb_i,\quad V(z)=\int_{\rm bg}J_4(z\cdot v_J)d\nu(v). \tag{22}
$$
The membership of the background is fixed throughout. The score restriction loses at most $Cn h^5e^{-h^5}$ of any normalized Gaussian second moment, so
$$
 M(s_0)=(1+O(h^{-20}))N,\qquad b_i(s_0)=(1+O(h^{-20}))N\mathsf K^{-24}e^{-2a\Delta_i}. \tag{23}
$$
A line $i$ is active from the first time with $b_i\ge1/4$. On a time grid of spacing $\mathsf K^{-6}$ a tail with $\Gamma\le\mathsf K^2$ is assigned to an active axis $i$ by the rule (28) below. Let $p_i$ be the mass assigned to $i\in J$, represented at the poles $\pm e_i$. The line hits when $p_i\ge.1$ first holds, waits before that and is learned afterwards. Let $d_i=b_i+p_i-a$ for $i\in J$, and $J_c=D_ch$ with a constant $D_c$ fixed later. The represented field is
$$
 h_N=\tfrac12\sum_Jd_iz_i^2-\sum_J(a-p_i)J_4(z_i)+V, \tag{24}
$$
up to a representation error. The logarithmic rates of $\sqrt{r_z}\,r_N$ and of $\sqrt{r_z}|z_i|$ are $\mathcal C$ and $\mathcal C-d_i+(a-p_i)G(z_i)-\partial_iV/z_i$ with
$$
 \mathcal C(z)=\sum_J(a-p_i)\big(2J_4(z_i)-z_iJ_4'(z_i)\big)-2V+z\cdot\nabla V, \tag{25}
$$
because the quadratic terms cancel. Averaging over the background and evaluating at the poles gives
$$
 M'=2Mf_o,\qquad b_i'=2b_i(-d_i+f_i),\qquad p_i'=2p_i\big(g_0(a-p_i)-b_i+f_i^{\rm p}\big) \tag{26}
$$
between assignments, with $f_o$ the average of $\mathcal C$, $f_i$ the average of the remaining terms, $f_i^{\rm p}=-2V(e_i)$, and representation errors added to each.

*Tests.* Up to the last hit, and up to $C_1\sqrt{\mathsf K}$ units after activation for each line, we test: past assigned incoming mass plus unassigned tail mass is at most $e^{-10J_c}$, assigned chords are at most $e^{-J_c/2}$, and the errors $f_o,f_i,f_i^{\rm p}$ and the corresponding errors of each background row (the logarithmic rates of $\sqrt{r_z}\,r_N$ and $\sqrt{r_z}|z_i|$ minus $0$, respectively $-d_i$) are at most $h^{-10}$ in absolute value and in absolute integral. The constant $C_1$ is chosen below and depends only on $\kappa$. The representation errors are at most $C(k^{-1/2}+\mathsf Ke^{-J_c/2}+e^{-10J_c})$ by Section 3.1 and (C).

**Moments.** By (26) $M=(1+O(h^{-10}))N$, so $M\asymp\mathsf K$. If $b_i+p_i>g_0a+1$, then both half rates in (26) are negative, since the one of $p_i$ equals $-d_i+2\beta(a-p_i)+f_i^{\rm p}$. The assigned masses are small, so $b_i+p_i\le g_0\kappa^2+2$. This bounds $L\asymp\mathsf K$ and, with the tail and chord tests, improves the last test of (15) with $C_b=C_b(\kappa)$. Before activation $p_i=0$ and $b_i$ grows at logarithmic rate at least one. Thus $\int_{\rm preactivation}b_i\le C$ and the line activates by $s\le\Delta_i+C$. After activation $b_i+p_i\ge.2$, since both rates are positive below $.25$, and $b_i\ge.1$ while the line waits. For $0<p_i\le.1$
$$
 (\log(p_i/b_i))'=4\beta(a-p_i)+2(f_i^{\rm p}-f_i)\ge c, \tag{27}
$$
and assignments raise the ratio. Hence $\int_{\rm waiting}p_i\le C$, and $p_i\ge c$ after the hit. For learned lines put $\omega=b_ip_i^{-1/g_0}$. By (26) $(\log\omega)'=-2\theta b_i+2(f_i-f_i^{\rm p}/g_0)$, so $(1/\omega)'\asymp1$ up to integrated factors $1+o(1)$ and
$$
 b_i(t)\asymp\big[b_i(v)^{-1}+t-v\big]^{-1},\qquad\int_{\rm learned}\big(b_i+|a-p_i|\big)\le Ch . \tag{27a}
$$
The second bound follows by damping of $a-p_i$ with rate at least $c$ and input $C(b_i+|f_i^{\rm p}|)$. Since $-b_i-2V(e_i)\le0$ in (26), the common maximum of the positive excess satisfies $\int\max_J(p_i-a)_+\le h^{-10}$, the input being only the assigned masses and representation errors.

**Rates.** Subtract the logarithmic equations of the moments from those of a background row. With the tests this gives $r_zr_N^2\asymp r_z(s_0)$ and $r_zz_i^2\asymp r_z(s_0)q_i^2b_i/N$. Therefore on background rows and for $i,h'\in J$
$$
 z_i^2\le Ch^5b_i/\mathsf K,\qquad\int_{\rm bg}z_i^2z_{h'}^2d\nu\le Cb_ib_{h'}/\mathsf K,\qquad V(e_i)\le\beta\int_{\rm bg}z_i^4d\nu\le Cb_i^2/\mathsf K .
$$
For any test $z$ pair the sign of $v_i$ in $\partial_iV/z_i$. If both arguments of $J_4'$ are in $[-\frac12,\frac12]$, then $J_4''(v)=O(v^2)$ gives at most $Cv_i^2\sum_Jz_{h'}^2v_{h'}^2$ after averaging the signs. The other sign choices have probability at most $Ce^{-c/Q_b}$, $Q_b=Ch^5/\mathsf K$, since $\sum_Jz_{h'}^2v_{h'}^2\le Q_b$, and the quotient is bounded. This is D(15), whose only hypotheses are reflection invariance and the bound $Q_b$ on the background squares. It gives, with $z\cdot\nabla V\ge4V\ge0$ from (7),
$$
 0\le\partial_iV/z_i\le Cb_i\max_Jb/\mathsf K+C\mathsf Ke^{-c\mathsf K/h^5},\qquad 0\le z\cdot\nabla V\le C/\mathsf K\ \text{ for every }z . \tag{27b}
$$
On background rows $|\mathcal C|\le C\sum_Jz_i^4+C/\mathsf K\le Ch^{10}/\mathsf K$, using $\sum_Jb_i^2\le C\mathsf K$, and $(a-p_i)G(z_i)\le Ch^5/\mathsf K$. All tested rate errors are thus $O(h^{10}/\mathsf K)$ plus representation errors. Their integrals over $W+Ch+C_1\sqrt{\mathsf K}$ units are below $h^{-10}/2$ for large $\mathsf K$. This improves the rate tests.

**Lift.** For each row of $\nu$ let $\mathcal Z$ solve $(\log\mathcal Z)'=-z\cdot\nabla h_N$ with $\mathcal Z(s_0)=\sqrt{M(s_0)}$, and define $y_i,y_o$ by $z_i=\sqrt{b_i}y_i/\mathcal Z$, $r_N=\sqrt My_o/\mathcal Z$. Then
$$
\begin{gathered}
 \mathcal Z^2=My_o^2+\sum_Jb_iy_i^2,\qquad(\log|y_i|)'=(a-p_i)G(z_i)+\epsilon_i,\quad(\log y_o)'=\epsilon_o,\quad(\log(\sqrt{r_z}/\mathcal Z))'=\mathcal C,\\
 y_o(s_0)=1+O(h^{-20}),\qquad y_i(s_0)=fq_i(1+O(h^{-20}))\quad(\Gamma\le\mathsf K^2),
\end{gathered} \tag{27c}
$$
with $\epsilon_i=-\partial_iV/z_i-f_i$ and $\epsilon_o=-f_o$ up to representation errors, all of absolute integral $O(h^{-10})$ by (27b). Assignments do not change $M$ and $b_i$, so the lift is continuous. In particular $\mathcal Z^2\ge c\mathsf K$ on every such row, and each $|y_i|$ loses at most a factor $1-o(1)$, because the loss comes only from $(p_i-a)_+$ and $\epsilon_i$.

While $|y_i|\le2|y_i(s_0)|\le4\mathsf K^2$, we have $z_i^2\le C\mathsf K^3b_i$. Until $b_i$ reaches $\mathsf K^{-15}$ this changes $\log|y_i|$ by $o(1)$. The remaining preactivation time is at most $Ch$ and $G$ is bounded. So $|y_i|\le\mathsf K^C$ before activation. By (27a) learned coordinates gain at most a factor $\mathsf K^C$. These exponents do not depend on $D_c$. If $\max_J|y_i|\ge e^{J_c}$ first holds at a time called the cutoff, the coordinate reaching it is active, keeps its modulus up to a factor $1-o(1)$ and has $b_i\ge\mathsf K^{-C}$ afterwards. Hence $\mathcal Z\ge\mathsf K^{-C}e^{J_c}$ after the cutoff. A coordinate with $|y_h|<e^{J_c/2}$ at the cutoff stays within twice this value, since then $z_h^2\le\mathsf K^Ce^{-J_c}$. The assignment rule at grid times is
$$
 |y_i|\ge e^{J_c}\max\big(1,\max_{h'\ne i}|y_{h'}|\big),\qquad i\text{ active}. \tag{28}
$$
For an assigned row the quotients $|z_{h'}/z_i|=\sqrt{b_{h'}/b_i}\,|y_{h'}/y_i|$ and $r_N/|z_i|$ start at most at $\mathsf K^Ce^{-J_c}$. As long as they are at most $e^{-.9J_c}$, the transverse squares $z_{h'}^2$ are at most $\mathsf K^Ce^{-1.8J_c}$, $|y_{h'}|$ grows by $1+o(1)$ and $|y_i|$ loses at most $1-o(1)$. So the chord stays below $e^{-.8J_c}$, which improves the chord test. Here and below $D_c$ exceeds a large multiple of the polynomial loss exponents.

**The waiting time.** For $i\in J$ let $\mathcal T_i(v)=\int(a-p_i)b_i/L$ over the times up to $v$ at which $i$ is active and waiting. We claim that for every fixed $\zeta\in(0,\frac12)$, every integer $h^5\le j'\le\mathsf K/h^{14}$ and a line waiting through $t\ge v$,
$$
 \mathcal T_i(v)>\frac{3(1+\zeta)}{2j'}\quad\Longrightarrow\quad4\beta a(t-v)\le j'+C_\zeta D_ch . \tag{29}
$$
Take the principal rows with $q_i^2/2\in[j',j'+1]$, $q_{h'}^2/2\le10h$ for $h'\ne i$ and
$$
 \Big|M+\sum_{h'\ne i}b_{h'}q_{h'}^2-L\Big|\le\varepsilon L\quad\text{at all times of the available interval}, \tag{30}
$$
with a small $\varepsilon=\varepsilon(\zeta)$. The moments are deterministic. By D(45), whose hypothesis is only $\sum b_{h'}^2\le C\mathsf K$ and $L\ge c\mathsf K$, the bound (30) fails at one time with probability at most $2e^{-c_\varepsilon\mathsf K}$. There are $\mathsf K^C$ grid times, and bounded rates interpolate. The conditional failure probability of the restrictions on $h'\ne i$ is therefore $o(1)$. By (I3), (20) and the density of $q_i^2/2$ these rows have mass at least $e^{-j'-Ch}$ at $s_0$.

As long as $\mathcal Z^2\ge L/2$, a transverse square satisfies $z_{h'}^2\le Chb_{h'}/\mathsf K$ under the test $|y_{h'}|\le2|q_{h'}|$. Its integral is at most $Ch(h+\sqrt{\mathsf K})/\mathsf K$, so $y_{h'}^2=q_{h'}^2(1+o(1))$ and $\mathcal Z^2-b_iy_i^2=(1+O(2\varepsilon))L$. For $z_i\ne0$, (27c) and $1/y_i^2=b_i/(z_i^2\mathcal Z^2)$ give
$$
 \Big(\frac3{y_i^2}\Big)'=-(a-p_i)\frac{b_i}{\mathcal Z^2}\,\frac{6G(z_i)}{z_i^2}-2\epsilon_i\frac3{y_i^2}. \tag{31}
$$
The initial value is $(1+o(1))3/(2j')$ up to the relative error $1/j'$. Before activation the decrement is at most $C/\mathsf K$. At a time with $z_i^2\ge\rho_0$, where $\rho_0=\rho_0(\zeta)$ is small, the reciprocal is $3b_i/(z_i^2\mathcal Z^2)\le C/(\rho_0\mathsf K)$, which is much smaller than $1/j'$. So this does not happen before activation. During active waiting with $z_i^2<\rho_0$ we have $\mathcal Z^2\le(1+2\varepsilon)L/(1-\rho_0)$ and $6G/z_i^2\ge1$. The decrement is then at least $(1-o(1))(1-\rho_0)(1+2\varepsilon)^{-1}$ times the increment of $\mathcal T_i$. For small $\rho_0,\varepsilon$ the hypothesis of (29) forces $z_i^2\ge\rho_0$ by time $v$. From then on $y_i^2\ge c\rho_0\mathsf K$. By (31) the reciprocal decreases at rate at least $c/\mathsf K$ until $b_iy_i^2$ dominates $\mathcal Z^2$, which takes $C_\zeta$ units, and after that $\log|y_i|$ grows at rate at least $c$. Since $|y_{h'}|\le C\sqrt h$, the rule (28) assigns the row to $i$ within $C_\zeta(J_c+h)$ units, unless the line has hit.

Up to the assignment $\log|y_i|\le C(J_c+h)$, and $(a-p_i)G(z_i)\ge.9z_i^2/6$ gives $\int z_i^2\le C(J_c+h)$. By (25), (7) and $z\cdot\nabla V-2V\ge0$ we have $\mathcal C\ge-C\sum_Jz_{h'}^4$. The transverse part integrates to at most $Ch^2\sum_{h'}\int b_{h'}^2/\mathsf K^2\le Ch^2/\sqrt{\mathsf K}$. With $\mathcal Z^2\ge c\mathsf K$ the logarithmic mass loss up to the assignment is at most $C(J_c+h)$. After the assignment subtract $(\log b_i)'$ from the logarithmic mass rate $-4h_N(e_i)=-2d_i+4\beta(a-p_i)-4V(e_i)$. The difference is $4\beta(a-p_i)-4V(e_i)-2f_i$ up to representation errors. On the waiting interval $b_i\in[.1,C]$, $\int p_i\le C$ and $\int V(e_i)\le C$. If $i$ waits through $t$, the mass assigned to $i$ is below $.1$ and at least $\exp(-j'-C_\zeta(J_c+h)+4\beta a(t-v))$. This proves (29).

For $j'=\lceil\sqrt{\mathsf K}\rceil$ the clock increases at rate at least $c/\mathsf K$ during active waiting. So it passes $3(1+\zeta)/(2j')$ within $C\sqrt{\mathsf K}$ units, and (29) forces the hit within another $C\sqrt{\mathsf K}$ units. This fixes $C_1$ and shows that all hits occur within $W+Ch+C_1\sqrt{\mathsf K}$ units of $T$.

**The charge.** We bound the mass of each tail at its first assignment or at the end of the available interval.

*Exceptional rows.* Rows with $\Gamma>\mathsf K^2$ have mass at most $e^{-c\mathsf K^4}$ at $s_0$ by (20) and $\Pr(\Gamma\ge\gamma)\le2^{n/2}e^{-\gamma^2/4}$. Rows for which $|M+\sum_Jb_iq_i^2-L|>\varepsilon L$ at some grid time have mass at most $\mathsf K^Ce^{-c_\varepsilon\mathsf K}$. Bounded rates over $C\sqrt{\mathsf K}$ units leave both negligible.

*Levels.* For the other rows let $\mathcal I=\{i\in J:q_i^2/2\ge h^5\}$ and $w=\sum_{\mathcal I}\lfloor q_i^2/2\rfloor$. For fixed $\zeta'\in(0,1)$ the exponential moment of $w$ at $1-\zeta'$ is at most $(1+C_{\zeta'}e^{-\zeta'h^5})^n\le2$. So the mass at level $w$ is at most $C\mathsf Ke^{-(1-\zeta')w}$ at $s_0$. If $w\ge\mathsf K/h^{15}$, bounded rates give a logarithmic gain $C\sqrt{\mathsf K}=o(w)$. If $\mathcal I=\varnothing$, the row is bad. All its moduli stay below $2\sqrt2h^{5/2}$ by the cubic term in (27c), it has polynomial gain, and the total mass of these rows is at most $k^{-A_0}\mathsf K^C$. This is below $e^{-20J_c}$ for large $k$, since $\mathsf K\le H^{204}$.

*Gain before the cutoff.* Let $\mathcal I\ne\varnothing$ and $w<\mathsf K/h^{15}$. On bad rows all moduli carry the common factor $f\le1$. Since $y_o\ge1-o(1)$ and $|y_i|\ge(1-o(1))f|q_i|$,
$$
 \mathcal Z^2\ge(1-o(1))f^2\Big(M+\sum_Jb_iq_i^2\Big)\ge(1-2\varepsilon)f^2L . \tag{32}
$$
For $i\notin\mathcal I$ this gives $z_i^2\le Ch^5b_i/\mathsf K$ under the test $|y_i|\le2f|q_i|$, whose integral is $o(1)$, so the test holds throughout. The positive part of $\mathcal C$ is at most $C\max_J(p_i-a)_++C/\mathsf K$ by (25), (7) and (27b), with bounded integral. Hence the logarithmic mass gain up to the cutoff is at most $2\log(\mathcal Z/\mathcal Z(s_0))+C\le C(J_c+h)$.

*Gain after the cutoff.* Let $I_c$ be the lines active at the cutoff. The squares of all lines outside $I_c$, and of those with $|y_i|<e^{J_c/2}$ at the cutoff, stay negligible. By (24) the logarithmic mass rate is at most $2\max_{I_c}(d_i)_-+4\sum_{I_c}(a-p_i)_+J_4(z_i)$ plus negligible terms. From (26) and $a-p_i=b_i-d_i$,
$$
 \tfrac12d_i'=-(b_i+g_0p_i)d_i+2\beta p_ib_i+b_if_i+p_if_i^{\rm p}, \tag{33}
$$
so $\max_{I_c}(d_i)_-$ is damped at rate at least $c$ and has integral at most $C$. In the sum only $i\in\mathcal I$ with $|y_i|\ge e^{J_c/2}$ at the cutoff matter, by the preceding paragraph. The time after the hit costs $C\int(a-p_i)_+\le Ch$ for each of them.

Let $i$ be one of them that waits at the cutoff, and let $\sigma$ be the first time with $z_i^2\ge\rho_A$ or $|y_i|\ge e^{J_c/2}$. Then $\sigma$ is not after the cutoff. The quantity $3f^2/y_i^2$ satisfies (31), starts at $(1+o(1))3/q_i^2$ and is at $\sigma$ at most $C/(\rho_A\mathsf K)+3e^{-J_c}$ by (32). Its decrement is at most $C/\mathsf K$ before activation and at most $(1+o(1))(1+C\rho_A)(1-2\varepsilon)^{-1}$ times the increment of $\mathcal T_i$ afterwards. With $\chi_i=q_i^2/2\le w+1\le2\mathsf K/h^{15}$ and small $\rho_A,\varepsilon$ this gives
$$
 \mathcal T_i(\sigma)\ge(1-\zeta)\frac3{2\chi_i}. \tag{34}
$$
In particular $i$ is active at $\sigma$. Since $(1-\zeta)(1+4\zeta)>1+\zeta$ for $0<\zeta<\frac12$, (29) with $j'=\lceil(1+4\zeta)\chi_i\rceil$ shows that $4\beta a$ times the waiting time after $\sigma$ is at most $(1+4\zeta)\chi_i+C_\zeta D_ch$.

The rate of the gain from $i$ is at most $4aJ_4(z_i)\le4\beta az_i^4$. Fix a small $\gamma=\gamma(\kappa)>0$. While $z_i^2\le1-\gamma$ this is at most $(1-\gamma)^24\beta a$. We show that after the first time $t_\gamma$ past the cutoff with $z_i^2\ge1-\gamma$, the integral of $z_i^2$ until hit or assignment is at most $C(J_c+h)$. At $t_\gamma$ every other active waiting line $h'$ has $(y_{h'}/y_i)^2=z_{h'}^2b_i/(z_i^2b_{h'})\le C\gamma$. While both wait and this quotient is at most $4C\gamma$,
$$
 \big(\log|y_{h'}/y_i|\big)'\le(C\gamma-.15)z_i^2+|\epsilon_i|+|\epsilon_{h'}| . \tag{35}
$$
For small $\gamma$ the quotient decreases like $e^{-c\int z_i^2}$ up to a factor $1+o(1)$, also if $z_i^2$ falls below $1-\gamma$ later. If $h'$ hits, it gains at most a factor $\mathsf K^C$ by (27a). Lines learned before $t_\gamma$ have quotient at most $\mathsf K^C$ at $t_\gamma$, since $b_{h'}\ge\mathsf K^{-C}$, and gain at most $\mathsf K^C$. Lines outside $I_c$ have polynomially bounded moduli. Finally $|y_i|\ge c\mathcal Z\ge\mathsf K^{-C}e^{J_c}$ at $t_\gamma$, and $\log|y_i|$ grows by at least $.15\int z_i^2-o(1)$. So (28) holds at a grid time once $\int z_i^2$ exceeds a large multiple of $J_c+h$.

Altogether the logarithmic gain of a row at level $w$ is at most
$$
 (1-\gamma)^2(1+4\zeta)\sum_{\mathcal I}\chi_i+C_\zeta(J_c+h)(|\mathcal I|+1). \tag{36}
$$
Choose $\gamma$, then $\zeta$ with $(1-\gamma)^2(1+4\zeta)<1$, and then $\varepsilon,\rho_0,\rho_A$. Since $\sum_{\mathcal I}\chi_i\le w+|\mathcal I|$ and $|\mathcal I|\le2w/h^5$, the bound (36) is at most $(1-\kappa_A)w$ for large $\mathsf K$ with a fixed $\kappa_A>0$. Take $\zeta'<\kappa_A/2$. The sum of $C\mathsf Ke^{-\kappa_Aw/2}$ over $w\ge h^5-1$ is $e^{-ch^5}=o(e^{-10J_c})$. This improves the charge test. The bound includes rows about to be assigned, with their incoming mass. By continuity between grid times and the improved bounds at each grid time all tests hold through the last hit.

**Extension.** Stop assignments at the last hit and continue for $\mathsf K^8$ units. Test the rate errors at $h^{-5}$ in absolute value and in integral with one common maximum, and chords and unassigned tail mass at $e^{-J_c/3}$. By (27a) and damping, $\max_Jb_i\le C/(1+t-t_h)$ and $\int\max_J(b_i+|a-p_i|)\le Ch$, where $t_h$ is the last hit. The background squares satisfy $z_i^2\le Ch^5\max b/\mathsf K$. The rate errors are at most $Ch^{5}(\max_Jb_i+\max_J|a-p_i|)/\mathsf K$ plus terms that stay negligible over $\mathsf K^8$ units for large $D_c$ and large $k$. This improves the rate test. By (C) the field (24) through order two is at most $C(\max_Jb_i+\max_J|a-p_i|)$ plus negligible terms, with integral at most $Ch$. Each pole is stationary, so chords and tail masses grow by at most a factor $\mathsf K^C$ from $e^{-J_c/2}$ and $e^{-10J_c}$. This improves their tests for large $D_c$. At some time in the last half $\max_J(b_i+|a-p_i|)\le Ch\mathsf K^{-8}$. The norm of $\mathcal R_N$ is then at most
$$
 C\sum_J(b_i+|a-p_i|)+C\mathsf Ke^{-J_c/3}\le\mathsf K^{-5}\le\varepsilon_1/4 .
$$
For the first term use $J(v)\le bv^2$, so that the squared norm of the centred background is at most $b\sum_Jb_i^2$. The time is at most $T+W+Ch+C_1\sqrt{\mathsf K}+\mathsf K^8\le T+H^{C'}$ with $C'$ depending only on $\kappa$, and $R_\nu\le C\mathsf K$ improves the first test in (15).

*(O1) and (O2).* By (25), (7) and (27b), $\mathcal C(z)_+\le C\max_J(p_i-a)_++C/\mathsf K$ for every $z$. From $s_0$ to $t_h$ its integral is bounded, and on the extension it is at most $Ch$. Before $s_0$ use (20) and the bound $C|z|^2$ for the rate. This is (O1). On an old assigned row the ratio of $u_i$, $i\in J$, to the dominant coordinate has logarithmic rate at most $a-b_i-p_i+(a-p_i)_+G(u_i)$ plus errors, since $\partial_iV/z_i\ge0$. By (26) the integral of $a-b_i-p_i$ from $s_0$ to $t$ is $\frac12\log(b_i(t)/b_i(s_0))+o(1)\le12h+a\Delta_i+C$. At $s_0$ the ratio is at most $4k^{50-A_0}e^{a(s_0-\Delta_i)}=4k^{50-A_0}\mathsf K^{-12}e^{-a\Delta_i}$ by Section 3.2, so it stays at most $Ck^{50-A_0}$ up to $t_h$. On the extension the rate is at most $C\max_J(b_i+|a-p_i|)$ plus errors, which costs a factor $\mathsf K^C$. This is (O2). Case 1 is complete.

#### 3.5 Case 2: at most $N_0$ lines left and at most six new lines

Here $N\in[1,\kappa^2N_0]$. The input is Lemma 2 of `PROOF_LISTS_LATE.md`. It concerns a limiting flow of $n$ new axes, $1\le n\le6$, with common weight one, no old lines, the centred kernel $J$, incoming mass $\rho_{\rm in}$ in a fixed compact subset of $(0,\infty)$, offsets in $[0,\kappa^2W]$, and labelled paths with incoming law
$$
 e^{-t}z_i(t,q)/r_N(t,q)\to e^{-\Delta_i}q_i,\qquad\text{mass density }\rho_{\rm in}\exp\Big(-4\int_{-\infty}^th_N\Big)\text{ against the Gaussian law}, \tag{37}
$$
required only on $(-\infty,\Theta_0]$. For every $\varepsilon_2>0$ it gives a finite $\Theta_0$, uniform in these data, such that the centred energy is below $\varepsilon_2$ at some time in $[0,\Theta_0]$. That statement does not refer to a prefix or to the number of earlier lines.

Take $\varepsilon_2$ so small that centred energy below $2\varepsilon_2$ in units of weight one gives $\|\mathcal R_N\|\le\varepsilon_1/4$ for all $a\le\kappa^2$. Suppose that for a sequence of short blocks with $k\to\infty$ no such time exists with $as\in[0,\Theta_0]$. Pass to a subsequence with constant $n$ and convergent $a$, $N/a$ and $a\Delta_i$. Use the time $as$ and divide masses and fields by $a$. On every compact time interval the fields are bounded through order two with Lipschitz second derivatives, by Section 3.3. Hence the labelled paths and the logarithmic mass multipliers are equicontinuous on bounded sets of marks. By (I3) and (19), (20) at a negative time $s=-\Theta$ the ratios and masses on bounded marks are those of (37) up to a factor $\exp O((\Gamma^2+\mathsf K^2)e^{-2a\Theta})(1+o(1))$. The bad class has mass $O(k^{-A_0})$ there and stays negligible. By the first bound of (20) and bounded rates the masses are uniformly integrable against the Gaussian law. Take limits on compact sets and then a diagonal sequence as $\Theta\to\infty$. The kernel and its first derivatives converge uniformly, so the limit solves the characteristic equations of (14), has $r_N>0$ on almost every path and satisfies (37) with $\rho_{\rm in}=\lim N/a\in[\kappa^{-2},\kappa^2N_0]$. For a given field each mark has only one path with this incoming condition: in ratio coordinates the difference of two solutions, divided by $e^t$, satisfies a linear inequality with coefficient $O_q(e^{2t})$ on the negative tail. So the limit is one of the labelled laws of the cited lemma. Its centred energy is below $\varepsilon_2$ at some time in $[0,\Theta_0]$. The kernel is bounded and the masses are uniformly integrable, so the energies converge, which contradicts the choice of the sequence.

The entry time is thus at most $T+\Theta_0$, with $\Theta_0=\Theta_0(\kappa,W,N_0,\varepsilon_1)$. After a fixed negative time the rates are bounded, and (O1), (O2) and the tests (15) follow from Section 3.2.

#### 3.6 Case 3: at most $N_0$ lines left and equal weights

Here $N$ and $n$ are at most $\kappa^2N_0$, all $\Delta_i=0$ and all $a_i=a$ on $J$. The argument is that of F, "Small effective size with bounded incoming mass". There the start is given by F(66) and F(67), with marks cut at $k^2$ and a scale that grows with $\log k$. We write it for the inputs (I1) to (I5), whose ball has radius $k^{50}$, and with a fixed scale. Constants $C,c$ in this subsection depend on $\kappa,N_0,\varepsilon_1$. They do not depend on the large parameter $Q_1$, which is fixed last, before $k\to\infty$.

The restrictions defining the principal and bad classes use only old and complementary data of a reference row with zero marks on $W_j$, and balls in $q_J$. So $\nu$ is invariant under permutations of $J$, and $\int v_i^2d\nu$ does not depend on $i\in J$. Fix $i=1\in J$ and put
$$
 D_p=-h_N(e_1)=ab-\int J(v_1)d\nu,\quad F_p=a-\int v_1^2d\nu,\quad H_p=\alpha a-\int v_1\arcsin v_1\,d\nu,\quad \mathcal E=\tfrac12\|\mathcal R_N\|^2 .
$$
Since $J(v)\le bv^2$, we have $D_p\ge bF_p$. The quotient $v\arcsin v/J(v)$ is a weighted mean of the degrees in the power series and increases to its value $\alpha/b$ at one. So $H_p\ge(\alpha/b)D_p$. Therefore
$$
 F_p\le D_p/b\le H_p/\alpha,\qquad H_p-F_p\ge(1-1/\alpha)H_p\ge(1-1/\alpha)(\alpha/b)D_p . \tag{38}
$$
From (21), $2\mathcal E=\int h_Nd\nu+naD_p$, and $R_\nu'=-4\int h_Nd\nu+O(k^{-1/2}R_\nu)$. Hence for $s_c\le s$ in a fixed interval
$$
 \int_{s_c}^sD_p=\frac2{na}\int_{s_c}^s\mathcal E+\frac{R_\nu(s)-R_\nu(s_c)}{4na}+o(1). \tag{39}
$$
Suppose that $\|\mathcal R_N\|>\varepsilon_1/4$ on $[s_c,\Theta_1]$, where $s_c=-10a^{-1}\log Q_1$ and $\Theta_1=Q_1^{103}$. By (20) and $n\le Q_1$ we have $R_\nu(s_c)\le C$. So (39) gives $\int_{s_c}^sD_p\ge c(s-s_c)-C$, and by (38) $\int_{s_c}^sH_p$ and $\int_{s_c}^s(H_p-F_p)$ have lower bounds of the same form.

*Rows near the pole at $s_c$.* Consider the principal rows with $q_1\in[Q_1^{50},2Q_1^{50}]$ and $|q_i|\le Q_1^{-200}$ for the other $i\in J$. They lie in the ball for large $k$. The Gaussian probability is at least $\exp(-Q_1^{101})$ for large $Q_1$. At $s_b=-100a^{-1}\log Q_1$ the bounds (19), (20) apply with errors $O(Q_1^{-90})+o(1)$. So $z_1/r_N\ge\frac12Q_1^{-50}$ and $|z_i|/r_N\le Q_1^{-299}$ there. Between $s_b$ and $s_c$ the logarithmic rate of $z_1/r_N$ is at least $a-\alpha\sqrt{R_\nu\int v_1^2d\nu}-k^{-1/2}$ by the pairing in (9), and the root is at most $CQ_1^2e^{as}$, with integral $O(Q_1^{-8})$. The rate of $|z_i/r_N|$ is at most $\alpha a+k^{-1/2}$. At $s_c$ therefore $z_1/r_N\ge cQ_1^{40}$ and $|z_i|/r_N\le Q_1^{-299+90\alpha+1}\le Q_1^{-150}$. Consequently
$$
 w:=r_N+\sum_{i\ne1}|z_i|\le Q_1^{-30}\quad\text{at }s_c,\qquad\text{on rows of total mass at least }\exp(-Q_1^{102}), \tag{40}
$$
the rates of mass being bounded by $C$ over $90a^{-1}\log Q_1$ units.

*They stay and gain mass.* The function $v'\arcsin v'$ is Lipschitz in the angle of a dot product $v'$. For $v'=z\cdot v_J$ and a row at distance at most $Cw$ from $e_1$ the sources with $|v_J|\ge1/2$ have mass at most $4\int|v_J|^2d\nu\le C$, and for the others the difference is at most $C|v_J|^2w$. The teacher terms obey the same bound. Since $e_1\cdot\nabla h_N(e_1)=-H_p$, it follows that $|z\cdot\nabla h_N+H_p|\le Cw$ and similarly $|h_N(z)+D_p|\le Cw$. While $w\le Q_1^{-10}$,
$$
\begin{aligned}
 (\log r_N)'&\le-H_p+Cw+O(k^{-1/2}),\\
 (\log|z_i|)'&\le F_p-H_p+Cw+O(k^{-1/2})\quad(i\in J,\ i\ne1),
\end{aligned} \tag{41}
$$
where the second line uses $aU_{\rm W}(z_i)\le a+abz_i^2$, the lower bound $\int v_i^2d\nu$ for the divided student term and the symmetry of $\nu$. The lower bounds on the integrals of $H_p$ and $H_p-F_p$ give $w(s)\le CQ_1^{-30}e^{-c(s-s_c)}$ as long as $\int w\le1$. This is consistent and closes the test $w\le Q_1^{-10}$ for large $Q_1$. The logarithmic mass rate on these rows is $-4h_N=4D_p+O(w)+O(k^{-1/2})$. At $\Theta_1$ their mass is at least $\exp(-Q_1^{102}+cQ_1^{103}-C)$. But it is at most $2\int v_1^2d\nu\le C$. This is a contradiction for a suitable fixed $Q_1$. Hence $\|\mathcal R_N\|\le\varepsilon_1/4$ at some time in $[s_c,\Theta_1]$. The interval after $s_b$ has bounded length and bounded rates, so (O1), (O2) and (15) follow from Section 3.2.

This completes the proof of Lemma 2. In cases 2 and 3 the entry time is $T+O(1)$, with a constant depending on $\kappa,W,N_0,\varepsilon_1$. The exponent $A_0\ge100$ was needed only for the outer tests. The factor $k^{aF_0}$ by which the new coordinates grow during the approach cancels against $v_i$, so $A_0$ is chosen before $F_0$. $\square$

From now on $\varepsilon_1=e_0(\kappa)/2$ with $e_0$ from (F1). Then $N_0$ depends only on $\kappa$ and $W$.

### 4. The cost of a plateau does not depend on its length

Consider the plateau $[t',s_{j+1}]$ with $t'=t_j^{\rm end}$, $I=J_1\cup\dots\cup J_j$, $W'=W_{j+1}$ and $\tau\ge1$. Put $\lambda=T_{j+1}-t$. In this section we use the following trace bounds, which are proved in Section 6 before anything after $s_{j+1}$ is considered. With the midpoint $T_{j+1}-(T_{j+1}-T_j)/2$,
$$
 B_{W'}\le Cke^{-\lambda}+Ce^{-c\sqrt d}\ \text{(up to the midpoint)},\qquad
 B_{W'}\le Ck^6e^{-2\lambda}+Ce^{-c\sqrt d}\ \text{(from the midpoint to }s_{j+1}). \tag{42}
$$
Put $\chi=C_\chi k^3\big(B_{W'}^{1/4}+(d-k)^{-1/4}\big)$ with a large constant $C_\chi$.

**Lemma 3.** If $e\le2k^{-10}$, $\tau\ge1$ and $B_{W'}\le1$, then for large $k$
$$
 |c|\le C(\sqrt{\mathcal D}+e^2+\chi),\qquad\sqrt{\mathcal D}\ge c_0k^{-1/4}e^{3/2}-C\chi,\qquad
 a_i-B_i\le C(\sqrt{\mathcal D}+e^2+\chi)\quad(i\in I). \tag{43}
$$

**Proof.** Condition the reduced residual on the Gaussian coordinates in $I$, retaining the mean. Let $w\le e$ be its norm and $g$ the corresponding row gradient norm, and let $z$ be the projection of $u$ on $I$. The comparison before D(61) holds for every law with the reflections and rotations above and $B_{W'}\le1$. Deleting the complement costs $Ck(d-k)^{-1/4}$ in value and gradient, deleting the waiting projections costs $C\sqrt{kB_{W'}}+Ck^{3/4}B_{W'}^{1/4}$, and restoring the centred waiting teachers costs $C\sqrt{B_{W'}}$ in gradient norm. The row gradient norm carries another factor $C\sqrt k$. So
$$
 e^2\le w^2+\chi^2,\qquad g\le\sqrt{\mathcal D}+\chi .
$$
Put $D_i=\int z_i^2(1-z_i^2)dM_f$ and $Q=\sum_ID_i$. By (8) for $n=1,2$, restricted to diagonal entries, $(\sum D_i^2)^{1/2}\le Cw$ and $Q\le C\sqrt kw$. The calculation before D(60) gives $U_c=\int(1-\sum_IJ(z_i)/b)dM_f=\tau+O(\sqrt kw)$ and shows that $A'=\{|z|^2\le1/2\}$ has mass at least $U_c-CQ\ge1/2$. This is the place where $\tau\ge1$ is used. By reflection,
$$
 \Big\|\int_{A'}(\psi_z-1)dM_f\Big\|^2\le b\iint_{A'\times A'}(z\cdot v)^2=b\sum_I\Big(\int_{A'}z_i^2\Big)^2\le4b\sum_ID_i^2\le Cw^2 .
$$
Integrate the full projected field over $A'$. The mean contributes $cM_f(A')$, the centred residual at most $Cw^2$, and the integral of the field is at most $M_f(A')^{1/2}g/2$. Hence $|c|\le C(g+w^2)$, as in L(50). Now use F(76), which holds for a reflection invariant finite measure, learned weights in a fixed interval, a constant target, here $\tau$, and small $w$ (depending on $\kappa$ only):
$$
 .2w^2\le C\sqrt{Q+w^2}\,g+|c|\big(|c|+|\tau-U_c|+CQ\big)\le Ck^{1/4}\sqrt w\,g+C(g+w^2)\sqrt kw .
$$
Here $\sqrt kw\le2k^{-9.5}$. The term $C\sqrt kw^3$ is absorbed, and $\sqrt kwg\le k^{1/4}\sqrt wg$. So $g\ge ck^{-1/4}w^{3/2}$. Since $e^{3/2}\le2(w^{3/2}+\chi^{3/2})$ and the second bound of (43) is trivial for $\chi\ge1$, the first two bounds follow. For the third use (11), (F2) and $\sqrt{B_{W'}}\le\chi$. $\square$

**Lemma 4.** On the plateau $e\le2k^{-10}$, and for large $k$
$$
 \int(\sqrt{\mathcal D}+e^2+\chi)\,dt\le1,\qquad\int e\,dt\le C\sqrt k\,(1+\log x),\qquad
 \int c_+\,dt+\int\max_{i\in I}(a_i-B_i)_+\,dt\le C . \tag{44}
$$

**Proof.** By (E), $e(t)^2\le e(t')^2+CB_{W'}(t)$, and (42) keeps $e\le2k^{-10}$. Up to the midpoint $\lambda\ge\Lambda^B/2$, afterwards $\lambda\ge F_0H_{j+1}\ge F_0\log k$. So (42) and $F_0\ge100$ give
$$
 \int\chi^{2/3}dt\le Ck^2\int\big(B_{W'}^{1/6}+(d-k)^{-1/6}\big)dt\le k^{-10}, \tag{45}
$$
and $\chi\le1$. Let $\mathcal A$ be the set of times with $e^{3/2}\ge C_2k^{1/4}\chi$, with a large constant $C_2$. Off $\mathcal A$ we have $e\le Ck^{1/6}\chi^{2/3}$ and $\sqrt{\mathcal D}\le C\sqrt ke+\chi$ by (F2). So $\sqrt{\mathcal D}+e+e^2+\chi\le Ck\chi^{2/3}$, whose integral is $o(1)$ by (45).

On $\mathcal A$ the second bound of (43) gives $\sqrt{\mathcal D}\ge ck^{-1/4}e^{3/2}$. Moreover $CB_{W'}\le\chi^4\le e^6$, so $\Phi=E-E_{W'}$ satisfies $e^2/4\le\Phi\le e^2/2$. Since $\Phi$ is nonincreasing with derivative $-\mathcal D$,
$$
\begin{aligned}
 \int_{\mathcal A}\sqrt{\mathcal D}\,dt&\le Ck^{1/4}\int_{\mathcal A}e^{-3/2}\mathcal D\,dt\le Ck^{1/4}\int_0^{\Phi(t')}\phi^{-3/4}d\phi\le Ck^{1/4}\Phi(t')^{1/4}\le Ck^{-4},\\
 \int_{\mathcal A}e^2\,dt&\le C\sqrt k\int_{\mathcal A}e^{-1}\mathcal D\,dt\le C\sqrt k\int_0^{\Phi(t')}\phi^{-1/2}d\phi\le C\sqrt k\,\Phi(t')^{1/2}\le Ck^{-9}.
\end{aligned}
$$
On $\mathcal A$ also $\Phi'\le-ck^{-1/2}\Phi^{3/2}$, that is $(\Phi^{-1/2})'\ge ck^{-1/2}$. If $\sigma(t)$ is the measure of $\mathcal A\cap[t',t]$, then $e(t)\le C\sqrt k/\sigma(t)$ on $\mathcal A$, and $\int_{\mathcal A}e\,dt\le\int_0^{2x}\min(1,C\sqrt k/\sigma)d\sigma\le C\sqrt k(1+\log x)$. This proves the first two bounds. The third follows from (43). $\square$

**Lemma 5.** On the plateau consider a row on the length cut with $|u_i|/y\le\varepsilon$ for all $k$ teacher axes, $\sqrt k\varepsilon\le1/4$. Then for $i\in I$
$$
 (\log|u_i/y|)'\le a_i-B_i+Ck\varepsilon^2e+\delta,\qquad
 (\log r_z)'=-4c+O(k\varepsilon^2e)+O\Big(\sum_{i\in W'}u_i^2\Big)+\delta', \tag{46}
$$
where $\delta$ and $|\delta'|$ have integral $o(1)$ over the plateau, and even over $[1,2x]$.

**Proof.** Let $v\in\mathbb R^k$ be the vector of teacher coordinates of $u$, $|v|\le\sqrt k\varepsilon$. Dropping the off-span part of the dot products costs $Ck(d-k)^{-1/8}$ in divided rates and $Ck(d-k)^{-1/2}$ in value, by the paragraph after D(18). These terms and the last term of (9) form $\delta,\delta'$. Let $\mathcal E_{2n}$ be the restriction to teacher coordinates of the tensor of order $2n$ in (8), so $\sum\eta_n\|\mathcal E_{2n}\|^2\le e^2$. The remaining reduced field is $c+\sum_n\eta_n\langle\mathcal E_{2n},v^{\otimes2n}\rangle$. The true field subtracts $\sum_{W'}a_iJ(v_i)$, whose derivative in a direction $i\in I$ vanishes. The angular subtraction cancels in $(\log|u_i/y|)'$, so this rate is
$$
 -\frac1{v_i}\sum_{n\ge1}2n\eta_n\mathcal E_{2n}(e_i,v,\ldots,v)
$$
up to $\delta$. By reflections $\mathcal E_2$ is diagonal and the term $n=1$ is $a_i-B_i$. Let $n\ge2$. An entry of $\mathcal E_{2n}$ vanishes unless every index occurs an even number of times. Write $v=v_ie_i+v^\perp$. Then $\mathcal E_{2n}(e_i,v^\perp,\ldots,v^\perp)=0$, and replacing $v^\perp$ by $v$ one slot after the other gives
$$
 |\mathcal E_{2n}(e_i,v,\ldots,v)|\le(2n-1)|v_i||v|^{2n-2}\|\mathcal E_{2n}\| .
$$
By Cauchy-Schwarz and $|v|\le1/4$ the sum over $n\ge2$ of $2n(2n-1)\eta_n|v|^{2n-2}\|\mathcal E_{2n}\|$ is at most $C|v|^2e\le Ck\varepsilon^2e$. This is the first bound. For the second, $|\sum_n\eta_n\langle\mathcal E_{2n},v^{\otimes2n}\rangle|\le C|v|^2e$, and the subtracted waiting terms are $O(\sum_{W'}u_i^2)$. $\square$

The term $O(\sum_{W'}u_i^2)$ carries no factor $e$, but by (10) its integral over all times before the dates of the waiting lines is $O(\sum_iq_i^2)$ as long as the marks are small. The factor $e$ in the other terms matters because a plateau may have length of order $x$. The bound (9) alone would give $Cu_i^2$ there.

### 5. Relaxation after a short block

**Lemma 6.** Let $J_j$ be a short block, suppose that the inputs held at all starts up to $s_j$ and that all earlier blocks have exits, and let $t^0$ be the entry time of Lemma 2. Put $\mathsf T=\Lambda^{60}$. For large $k$ there is $t'\in[t^0,t^0+\mathsf T]$ with $E^r(t')\le k^{-21}$.

**Proof.** Let $\mathcal I_0=[t^0,t^0+\mathsf T]$. By (3) and $B>4U_1$ this interval lies before the midpoint of the next gap, and (42) shows that $B_{W'}$, $\int B_{W'}$ and $\int\sqrt{B_{W'}}$ are negligible on it. For $j=r$ there is no waiting line. By (E) and $\varepsilon_1=e_0/2$ we have $e\le e_0$ on $\mathcal I_0$ and $\int_{\mathcal I_0}\mathcal D\le1$. With (F2),
$$
 \int_{\mathcal I_0}\sqrt{\mathcal D_r}\,dt\le2\sqrt{\mathsf T}. \tag{47}
$$

*No line is left.* If $\tau=0$, then (11) gives $\int_{\mathcal I_0}e^2\le C\sqrt{k\mathsf T}$. Some time has $e^2\le C(k/\mathsf T)^{1/2}\le Ck^{-29}$.

*Lines are left.* Let $\tau\ge1$ and suppose $E^r>k^{-21}$ on $\mathcal I_0$. Since $1\le\tau\le\kappa^2k$, (11) and (47) give
$$
 -\int_{\mathcal I_0}c\,dt\ge c_3k^{-22}\mathsf T-C\sqrt{k\mathsf T}. \tag{48}
$$
We bound the left side from above by following rows with tiny marks from the first start on. For a large number $\mathsf Q$ let $\mathcal P$ be the set of rows on the length cut with **all** teacher marks in $[-e^{-\mathsf Q},e^{-\mathsf Q}]$. Its probability is at least $e^{-2k\mathsf Q}$.

*Mass at the first start.* At $s_1$ all lines are waiting. The comparison D(66) for the first start, for joint mark norm at most $4K_1^{50}$, compares $r_z$ with the squared length of a reference row whose teacher marks are zero. The logarithmic error is $o(1)$, the reference length is independent of the teacher marks, and its mean is comparable to $S_f(s_1)=A_{\rm tot}+o(1)$. This is the first start of D for an arbitrary first block and uses no condition on the gaps. Thus $\mathcal P$ has mass at least $cke^{-2k\mathsf Q}$ at $s_1$.

*Ratios.* We claim that on $\mathcal P$
$$
 |u_i|/y\le\varepsilon:=e^{-\mathsf Q/2}\qquad\text{for all }i\text{ from }s_1\text{ to the end of }\mathcal I_0. \tag{49}
$$
Up to the first failure we add up the growth of $\log|u_i/y|$. Let $i\in J_{j'}$.

1. *Before $s_{j'}$.* By (10) with the mark of this coordinate alone, $|u_i|/y\le4e^{-\mathsf Q}e^{-a_i(t_i-t)}$.
2. *Own block of kind (a) or (b)*, on any initial part $[s_{j'},t]$. By (9) the rate is at most $a_i-B_i+Cu_i^2+D_o^{\rm st}$. The background rows and the rows assigned to $i$ are disjoint parts of $M_f$, so $B_i\ge b_i+p_i-O(K_{j'}^{-D/4})$. By D(14), $a_i-b_i-p_i=-d_i=\frac12(\log b_i)'-l-f_i$. By D(16) $b_i(s_{j'})\ge cNe^{-2a_i(t_i-s_{j'})}$, by D(20) $b_i\le C$, and by D(27), D(58) and the error and jump tests $\int|l|+\int|f_i|\le CH_{j'}$. The integral of the linear part is therefore at most
$$
 a_i(t_i-s_{j'})+CH_{j'} . \tag{50}
$$
The first term cancels the factor $e^{-a_i(t_i-s_{j'})}$ from item 1.
3. *A completed line during a later block of kind (a) or (b).* The rate is at most $|a_i-p_i|+Cu_i^2+O(K^{-D/4})+D_o^{\rm st}$, and $\int|a_i-p_i|\le CH_{j''}$ for that block $J_{j''}$ by D(27) and D(58), which include the lines completed before the block.
4. *A short block up to its entry time.* All rates are at most $\kappa^2+1$, so the cost is at most $H^{C'+1}$.
5. *Relaxation intervals*, the present one included. By (11) and $\tau\ge1$, $c_+\le C\sqrt k\sqrt{\mathcal D_r}$ and $(a_i-B_i)_+\le C\sqrt k\sqrt{\mathcal D_r}$. By (47) the cost is at most $C\sqrt{k\mathsf T}$ for each.
6. *Plateaus.* By Lemmas 4 and 5 the cost is at most $C+Ck^{3/2}\varepsilon^2(1+\log x)$.

The terms $Cu_i^2$ in items 2 to 5 cost at most $C\varepsilon^2$ times the length of the intervals. Such a length is at most $K_{j'}^{41}+H^{C'}+\mathsf T$, and $K_{j'}=e^{H_{j'}}$ with $H_{j'}\le k^{1/110}$ by (a), respectively $H_{j'}\le k^{1/201}$ by (b). There are at most $k$ blocks. If
$$
 \mathsf Q\ge k^2+\log\log x+\log\mathsf T, \tag{51}
$$
all terms with $\varepsilon^2$ are $o(1)$ in sum. The total growth beyond item 1 is therefore at most
$$
 \Gamma_0\le C\big(k^2+k^{3/2}\sqrt{\mathsf T}\big). \tag{52}
$$
We take $\mathsf Q=C_3(k^2+k^{3/2}\sqrt{\mathsf T}+\Lambda)$ with $C_3$ large. Since $\log\log x=\log\log\log d\le\Lambda$, (51) holds, and $4e^{-\mathsf Q+\Gamma_0}<e^{-\mathsf Q/2}$. This excludes a first failure and proves (49).

*Mass.* On plateaus the logarithmic mass rate on $\mathcal P$ is given by (46). By item 6 and item 1 its errors integrate to $o(1)$, because $\int\sum_{W'}u_i^2\le Cke^{-2\mathsf Q}$. At other times
$$
 |\mathcal H(u)-c|\le b\int(u\cdot v)^2dM_f(v)+C\sum_iu_i^2\le Ck^2\varepsilon^2+Ck/(d-k),
$$
which again integrates to $o(1)$. The integral of $c_+$ from $s_1$ to $t^0$ is bounded by the same list: on blocks of kind (a) or (b) $c=-l/2$ up to negligible terms, with $\int|l|\le CH_{j'}$. On short blocks $|c|=|l|/2\le k^{-3/4}$ by (15). On relaxation intervals and plateaus use item 5 and (44). So $\int_{s_1}^{t^0}c_+\le\Gamma_0$ after increasing $C$ in (52). The mass of $\mathcal P$ is at most $S_f\le Ck$. Comparing with its mass at $s_1$,
$$
 -4\int_{\mathcal I_0}c\,dt\le2k\mathsf Q+4\int_{s_1}^{t^0}c_+\,dt+C\le C\big(k^3+k^{5/2}\sqrt{\mathsf T}+k\Lambda\big)\le C\Lambda^{32.5}. \tag{53}
$$
By (48) and $\Lambda\ge k$ the left side is at least $4c_3\Lambda^{38}-C\Lambda^{30.5}$. This is a contradiction for large $k$. $\square$

At $t'$ we have $e\le\sqrt2k^{-10.5}\le k^{-10}$, and $t'\le T_j+H^{C'}+\Lambda^{60}\le T_j+\widehat K_j^{U_1}$. So $t'$ is an exit of the short block in the sense of (12). The length of the earlier gaps entered only through $\log\log x$ in (51). This is the origin of the term $\log\log\log d$ in (3).

### 6. Induction on the starts

We show that (I1) to (I5) hold at every start, that the trace bounds (42) hold on every gap, and that every block has an exit. The argument is D, "Induction on the starts" to "Mass at the first start and accuracy after each gap". Those sections assume D(2). We list what they use and verify it from (3).

For $j\ge1$ let $G_j=|q_{W_j}|$, $c_\circ=10^{-3}$, $c_j=2c_\circ-c_\circ j/k$. The statement carried along is D(62):
$$
 \int_{G_j\ge z}r_z(t)\,d\Pr\le e^{-c_jz^2}\qquad(z\ge k^2), \tag{54}
$$
for $t$ from the midpoint before $J_j$ to $s_j$, or from time one to $s_1$ if $j=1$. For $i<j$ put $L_i=T_j-T_i$ and $L_*=L_{j-1}$.

**First start.** The first block satisfies (a) or (b), so $H_1\le k^{1/110}$, $K_1\le\max(k,x)$ and $H_1=O(\log x)$. The argument of D for the first start uses only these facts, D(8) to D(11) and the Gaussian tail of $G_1$. It has no strips and no gap condition.

**Facts from (3) for $j>1$.**

1. $L_i\ge\max(\widehat K_i,\widehat K_{i+1})^B$ for $i<j$, and $L_*\ge\max(\widehat K_{j-1},\widehat K_j)^B$. In particular $L_i\ge k^B$.
2. $t_i^{\rm end}-T_i\le\widehat K_i^{U_1}\le L_i^{U_1/B}$ by (12), for every kind of block. This replaces $K_i^U\le L_i^{U/B_*}$ in D. Since $B>4U_1$, it is at most $L_i^{1/4}$.
3. At each exit $e\le k^{-10}$, and $S_f\le Ck$ at all times after one by (M). Inside a block D uses nothing else about it in this part.

**The first half of the gap.** For $t$ between $s_{j-1}$ and the midpoint $\lambda=T_j-t\ge L_*/2$. Cut $G_{j-1}$ at $e^{\lambda/2}\ge k^2$. Above the cut (54) at $s_{j-1}$ gives mass at most $\exp(-c_{j-1}e^\lambda+Ck(t-s_{j-1}))$, with $t-s_{j-1}\le2\lambda$, which is negligible. Below the cut (10) with the largest weight in $W_j$ gives $|u_{W_j}|^2\le16e^{-\lambda}$. Hence $B_{W_j}\le Cke^{-\lambda}+Ce^{-c\sqrt d}$, the first part of (42). It holds during the block $J_{j-1}$ as well, and it gives the later ratios required in (I4) for that block: the marks of $W_j$ are at most $K_{j-1}^{50}$ and the distance to $T_j$ is at least $\widehat K_{j-1}^B/2$ through the exit.

**The second half.** By (E) and the first half the reduced norm with waiting set $W_j$ stays at most $2k^{-10}$ from the exit on, as long as $B_{W_j}\le k^{-30}$. By the second and fourth moments in (8), as in D after (63), the field restricted to the completed axes and the complement then has spherical Hessian at most $1/8$ on this and on all earlier plateaus. This uses only $e\le2k^{-10}$.

Compare each row with the row whose marks on $W_j$ are zero, in the same field. For $z\ge k^2$ restrict the marks of $J_i$, $i<j$, by $|q_{J_i}|\le4ze^{L_i/k^5}$. The mass excluded is at most $\sum_{i<j}\exp(-16c_\circ z^2e^{2L_i/k^5}+Ck(t-s_i))\le e^{-4c_\circ z^2}$ by (54) at earlier starts, because $t-s_i\le2L_i$ and $e^{L_i/k^5}\ge kL_i$ by fact 1. Enclose $[s_i,t_i^{\rm end}]$, $i<j$, in strips extended to the left by $C(\log(2z)+\log k+L_i/k^5)$. Outside the strips the axes that are not yet completed have ratios of norm at most $k^{-12}$ to the complement on both rows, by (10), and the distance of the two rows on completed axes and complement has logarithmic rate at most $1/4$ after adding weighted logarithmic differences, as in D before (65). Inside the strips the rate is at most $Ck$ by (C) and (M), whatever happens in the block.

Let $\mathsf d_u=T_j-u$ for $1\le u\le t_{j-1}^{\rm end}$. A strip that meets $[u,t]$ has $L_i\le2\mathsf d_u$ by fact 2. There are at most $k$ strips. The logarithmic amplification above $(t-u)/4$ is therefore at most
$$
 Ck^2\big(\mathsf d_u^{U_1/B}+\log(2z)+\log k+\mathsf d_u/k^5\big)\le\mathsf d_u/8+C''k^2\log(2z). \tag{55}
$$
Indeed $\mathsf d_u\ge L_*/2\ge k^B/2$, so $k^2\mathsf d_u^{1/4}\le\mathsf d_u^{1/2}$. This is D(65) with $U_1$ and $B$. The left extension $F_0H_i$ of a block is at most $\widehat K_i$ for large $k$ and is included. From here on D uses only (55): for $z\le e^{k^2}$ the last term is at most $\mathsf d_u/8$, and convolution with the forcing $Ckze^{-\mathsf d_u}$ gives
$$
 \operatorname{dist}(u^{\rm norm}_{W_j^c},\bar u)+|\log(r_z/\bar r)|\le k^{C_4}ze^{-\lambda/2}+e^{-cx}\qquad(G_j\le2z), \tag{56}
$$
which is D(66), with $\bar u,\bar r$ the reference row and $u^{\rm norm}_{W_j^c}$ the normalized projection on the earlier axes and the complement. The shell argument after D(66) then gives (54) for $j$ with the constant $c_j=c_{j-1}-c_\circ/k$. The total loss over all blocks is at most $c_\circ$. Finally (10) and the tail (54) give $B_{W_j}\le Ck^6e^{-2\lambda}+Ce^{-c\sqrt d}$, the second part of (42). Since $\lambda\ge F_0H_j$, this improves the test $B_{W_j}\le k^{-30}$.

**Accuracy at $s_j$.** Between the exit $t_{j-1}^{\rm end}$ and the midpoint lie at least $L_*/4$ units by fact 2. There $\int\mathcal D\le Ck$, so some time has $\mathcal D\le Ck/L_*$. By D(61), whose hypotheses are $e\le2k^{-10}$, $B_{W_j}\le1$ and $\tau\ge1$,
$$
 e^2\le Ck/\sqrt{L_*}+Ck^3\big(B_{W_j}^{1/4}+(d-k)^{-1/4}\big)\le K_j^{-V-1}, \tag{57}
$$
because $L_*\ge\max(k,K_j)^B$ with $B>4V+200$. (E) and (42) transport this to $s_j$ with an additional error $CB_{W_j}(s_j)\le K_j^{-V-1}$ for $F_0>V+100$. The accuracy at $s_j$ depends only on the exit bound $k^{-10}$ and not on the errors of earlier starts.

The inputs follow as in D. Take $z=2K_j^{50}$ in (54) and (56). The condition needed is $2K_j^{50}\le\min(e^{k^2},e^{x/8})$. It holds for blocks of kind (a) or (b), since $H_j\le k^{1/110}$ and $K_j\le\max(k,x)$, and for short blocks, where $K_j=k$. The restriction to the balls discards mass $O(e^{-cK_j^{100}})$ on the length cut, which is (I5). The comparison error in (56) is at most $K_j^{C_4+50-F_0/2}+e^{-cx}$. Assign rows by the direction of the reference row to an old pole, to the principal class or to the bad class, with threshold $K_j^{-A_0}/4$. The second and fourth moments in (8) and Markov's inequality give (I1) and (I2) for $V>40(A_0+10)$. The reference row and its class do not depend on $q_{W_j}$, so the pointwise bound on $\log(r_z/\bar r)$ gives (I3), even for a class of tiny mass. Integration of (9) gives (I4), with nonlinear teacher error $K_j^{100-2F_0}$ and student error at most
$$
 C\int_0^{s_j}\sqrt{S_fB_{W_j}}\,dt+C\int_0^{s_j}\frac{S_f}{\sqrt{d-k}}\,dt\le K_j^{C_5-F_0}+Ce^{-cx}.
$$
Here one uses (42), on earlier gaps the same bounds for the larger waiting sets with the distance to $T_j$ in (10), and on the first unit of time the cut $|q_{W_1}|\le x^2$, exactly as in D. The exponents $C_4,C_5$ do not depend on $B,V,A_0,F_0$ or $j$. Also the reduced energy at $s_j$ is at most one, as Lemma 2 requires.

**The block.** With these inputs a block of kind (a) or (b) has an exit by Lemma 1. A short block has the entry time of Lemma 2 and then an exit by Lemma 6. Lemma 6 uses Lemmas 4 and 5 only on plateaus before $s_j$, on which (42) is already known, so the argument is not circular. This completes the induction. No constant changes from block to block. The only quantities summed over the past are the growth $\Gamma_0$ and $\int c_+$ in Lemma 6, with at most $k$ terms, and these are paid by the choice of $\mathsf Q$.

### 7. The continuum endpoint

At the last exit $t_e=t_r^{\rm end}$ no line waits. Let $R_t$ be the full normalized residual. Then
$$
 \|R_{t_e}\|=o(1),\qquad t_e\le C(x+k^{20})\le d,\qquad\int_0^{t_e}4\|\mathcal H\|_{C^2}dt\le C_Gx, \tag{58}
$$
with $C_G$ depending only on $\kappa,c_1,c_2$. The first two bounds are Lemma 1 for a last block with (b), and Lemma 6 together with $\Lambda^B\le x/2$ for a short last block. For the third bound split the time.

* Before $s_1$ and on blocks of kind (a) or (b) through the last hit it is the bound of D before (68): $O(x)$ in total before $s_1$, and a bounded field afterwards, also on nonfinal extensions after restoring the waiting teachers. For a last block with (b) the wait and extension cost $O(H_r)$ by D(58) and D(59).
* On plateaus and relaxation intervals $e\le e_0\le1$. By (8) the second moment matrix has norm at most $\kappa^2+2$ and $|c|\le1$. So (C) bounds the field through order two by a constant depending on $\kappa$.
* On a short block up to its entry time use the crude bound $\|\mathcal H\|_{C^2}\le Ck$ from (M). The total over all short blocks is at most $k\cdot Ck\cdot H^{C'+1}\le k^3$. If there is a short block, then $x\ge2k^B$, so this is $o(x)$. The dependence of the lengths on $W$ and $N_0$ affects only how large $k$ must be.

The intervals of the first two kinds have total length at most $t_e$, and apart from the last wait and extension at most $Cx$. The bound $\|R_{t_e}\|=o(1)$ is uniform: a sequence of lists with $k\to\infty$ for which it fails would satisfy all estimates above with the same constants.

### 8. Finite width, finite samples and descent

This part is that of D from (69) to (76). It uses of the list only (58), (M), the local gradient inequality S(33), which holds for all ranks $k\le d$ and all widths, and the sample estimates S, Lemmas 10 and 11, which do not depend on the teacher weights beyond their bounds. We give the implication. Choose
$$
\begin{gathered}
 C_8=C_G+2,\quad C_9>2C_8+2,\quad P_0>2C_G+C_9+12,\\
 A'=\max(A_{\rm acc},112),\quad T_s>101+3(1+A')/2,\quad H_{\rm err}>\max\big((T_s+5)/2,\,2+3(1+A')/4,\,C_G+8\big).
\end{gathered} \tag{59}
$$
Since $C_G$ depends only on $\kappa,c_1,c_2$, so does $P_0$. It is fixed before $W$, $N_0$ and $B$.

**Comparison at width $m$.** Let $\Theta$ be any absolutely continuous path from the stated start with $\dot\Theta=-\nabla L+\mathfrak e$, $|\mathfrak e_j|\le d^{-H_{\rm err}}|z_j|$ on rows and $|\mathfrak e_b|\le d^{-H_{\rm err}}$ on the linear coefficient if present. With probability $1-o(1)$ the initial squared length is at most $2S_0$, and then D(70) gives $\sum|z_j|^2+|b-b_{\rm in}|\le Cd$ up to time $d^{T_s}$. In the prescribed field of the continuum take independent uniform directions and multiply the continuum rows by $\sqrt{\xi_j/m}$ with independent $\xi_j\sim\chi_d^2/d$, in opposite pairs divided by $\sqrt2$ for ReLU. These rows have the stated Gaussian starts, and the factors persist by homogeneity. By (58) each continuum squared length is at most $d^{C_8}$. The expected squared sampling error at $t_e$ plus its time integral is at most $C(1+t_e)d^{2C_8-P}$, so with probability $1-o(1)$ the sum is at most $d^{C_9-P}$. Let $J_0$ be the normalized parameter distance between $\Theta$ and the sampled path, stopped at $d^{-4}$. The prescribed field has Lipschitz constant $4\|\mathcal H\|_{C^2}$. Pairing the remaining gradient with the displacement and completing the square, with the derivative bounds S(5), gives as in D(71)
$$
 \sup J_0^2\le Cd^{2C_G}\big(d^{C_9-P}+d^{3-2H_{\rm err}}\big)<d^{-10}. \tag{60}
$$
Hence the stop is not reached and the output error at $t_e$ is $o(1)$. The normalized time $t_e$ corresponds to a physical time below $d^{T_s}$. For exact flow in the ReLU model the pairs persist and $L_{\rm ReLU}(4s)=L_{\rm abs}(s)/4$.

**Descent.** By S(33) there are $c_*,c_g>0$ depending only on $\kappa$ with $\|\nabla L\|\ge c_gk^{-3/4}L^{3/4}$ for $L\le c_*$. By (58) and (60) the loss is below $c_*/2$ at the time of $t_e$. For exact flow while $L>0$
$$
 (L^{-1/2})'\ge\tfrac12c_g^2k^{-3/2},\qquad-(L^{1/4})'\ge\tfrac14c_gk^{-3/4}\|\dot\Theta\| ,
$$
so the loss tends to zero and the remaining path has finite length. At zero loss the path is stationary by uniqueness. The parameters converge, and by continuity and the full support of the Gaussian law the limit agrees with the teacher everywhere. For a path with errors as above the error norm is at most $Cd^{1/2-H_{\rm err}}\le\frac12\|\nabla L\|$ on $d^{-A'}/2\le L\le c_*$. Then $\dot L\le-ck^{-3/2}L^{3/2}$ there. The time in this range is $O(d^{3(1+A')/2})$, and the loss is at most $d^{-A_{\rm acc}}$ throughout $[d^{T_s}-1,d^{T_s}]$.

**Samples and steps.** Take $K_s>H_{\rm err}+10$ and $C_{\rm emp}>\max(2K_s+16,24+H_{\rm err})$. By S, Lemma 11, with probability $1-o(1)$ the empirical means in S(40) are within $d^{-K_s}$ of their expectations for all prefixes $n\ge\lceil d^{2K_s+16}\rceil$, uniformly in directions and permitted slopes. In the region $\sum|z_j|^2+|b-b_{\rm in}|\le d^4$ the residual has sum of absolute feature coefficients $O(d^4)$. Every empirical gradient therefore differs from $\nabla L$ by at most $Cd^{4-K_s}|z_j|$ on rows and $Cd^{4-K_s}$ on the coefficient. So every empirical flow is a path with errors as above until it leaves the region, which D(70) excludes. For steps of size $d^{-C_{\rm emp}}$ interpolate linearly. By D(74) the gradient changes over a step by at most $Cd^{20-C_{\rm emp}}$ in the same relative units, and D(75) gives the required error bound. By D(76) the index $\lfloor d^{C_{\rm emp}+T_s}\rfloor$ lies in the final unit of time. Existence and continuation of both inclusions is S, Lemma 10. The sample event does not depend on the initialization or the list, and the comparison event depends only on the initialization and the fixed problem. All failure bounds are uniform over the admissible problems. This proves Theorem 1. $\square$

## Constants in order of choice

| Order | Choice | Depends on |
| --- | --- | --- |
| 1 | constants of D(4) to D(59), $e_0$, $\varepsilon_1=e_0/2$, $C_G$, $P_0$ | $\kappa,c_1,c_2$ |
| 2 | $P\ge P_0$, then $W$ | free |
| 3 | $\gamma,\zeta,\varepsilon,\rho_0,\rho_A,\zeta'$, then $D_c$, $C'$ (Section 3.4) | $\kappa$ |
| 4 | $K_0$ and $N_0$, then $\Theta_0$ and $Q_1$ (Sections 3.5, 3.6), $C_b$ and then $C_a$ in (15), larger than the exponents of mass and duration in Section 3 | $\kappa,W$ |
| 5 | $A_0$, at least $100$ and as large as D requires, then $V>40(A_0+10)$ | $\kappa,c_1,c_2$ |
| 6 | $B>4U_1+4V+200$ with $U_1=61$, then $F_0>V+100$ and as large as D requires | as before |
| 7 | the size of $k$ from which all estimates hold | all of the above |
| 8 | $A_{\rm acc}$, then $T_s,H_{\rm err},K_s,C_{\rm emp}$ | $P,A_{\rm acc}$ and the data bounds |

In (3) and in all estimates of Section 6 the power $B$ is applied to the larger of $\widehat K_j$ and $\widehat K_{j+1}$.

## Scope

* The theorem is a sufficient condition for $k\to\infty$ with $k<(\log d)(\log\log d)^{110}$. It says nothing about fixed $k$ or about a specific size of $k$ or $d$ from which it holds.
* $N_0$ and $B$ depend on $\kappa,c_1,c_2,W$ and are not explicit. $P_0$ depends only on $\kappa,c_1,c_2$ and is not explicit either.
* Lists with at least two blocks need $\max(k,\log\log\log d)^B\le(1-\kappa^{-2})(\log d)/2$, and lists of separated single lines need $(k-1)\max(k,\log\log\log d)^B\le(1-\kappa^{-2})(\log d)/2$. If the first bound fails, only one block is possible and the theorem reduces to the one block case of Theorem XIII.
* Not covered are lists in which, two consecutive dates have a distance between $W$ and the bound in (3), with fewer than $(\log K)^{110}$ lines after them, where $K$ is the maximum of $k$ and the span of the block containing them, unless (b) or the hypotheses of Theorem XV hold.
* Not covered are groups of seven or more lines with unequal weights that begin with at most $N_0$ lines left, and blocks of span above $W$ there that satisfy neither (a) nor (b).
* The ReLU student starts in opposite pairs and with the linear coefficient at $b_{\rm in}$. The teachers are orthonormal, and the ratio of the weights is bounded by $\kappa^2$.
* The assertion on samples and gradient descent concerns noiseless data, a finite time and accuracy $d^{-A_{\rm acc}}$. The powers of $d$ in the sample size, the step size and the time are not explicit.
