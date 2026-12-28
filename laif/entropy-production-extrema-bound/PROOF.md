# Path-extrema bound on mean entropy production under the martingale constraint

Labels: PROVED (argument below), NUMERICAL, OPEN.
References: [1] arXiv 2605.17074 (version 2 unless marked). [2] doi:10.5281/zenodo.25467083, unrefereed preprint. [3] arXiv 1403.0220.
Credits: the exact condition for joint laws of maximum, minimum and terminal value (Theorem 1) is [2, Theorem 5.1]; the lattice version is [3, Theorem 2.2]. Theorem 2 is a compactness corollary.

## 0. The question of [1] and notation

- Class (Sec. II A): (H1) M_t > 0 on [0,T], M_0 = 1; (H2) E M_T = 1; (H3) L = inf M, H = sup M are recorded, and ln M_T, ln L, ln H, H are integrable.
- Bound (Eq. 7): U_ext = E[-ln H] + sup{ E[r ln(H/L)] : 0<=r<=1, E[r(H-L)] = E H - 1 }. Optimiser (Sec. IV B): r = 1 if rho > lam, r = 0 if rho < lam, where rho = ln(H/L)/(H-L).
- Attainment. Abstract: "Martingality imposes further constraints, and attainment of the same optimum under them remains open in general."
  Sec. VII: "Neither example establishes attainment for an arbitrary prescribed extrema law ... General martingale-constrained realizability remains open, as does realizability under specified Markov or diffusion dynamics". Same remark at the end of Secs. II B and IV B.
- Version 1 of [1] asserts the negative answer without proof: U_ext "is not, in general, a dynamically attainable martingale optimum", and also calls attainability "a separate martingale-realizability problem". Version 2 calls it open.
- Read literally, "an arbitrary prescribed law" has a trivial no: L=1/2, H=1 a.s. is allowed by (H1)-(H3) and is the law of no martingale. All results below concern laws of (L,H) that do come from a martingale.
- Class of martingales (Sec. II B): positive martingales, in particular exp(-Sigma) for stationary Markov jump processes and diffusions. Jumps are allowed.

Below pi is the law of (L,H), and r(L,H) in [0,1] is the conditional probability of M_T = L; on L = H put r = 0.
"r-law" = the law of (L,H,M) with M = L with probability r(L,H), else M = H.
mu = (H-L) pi, mu_- = r mu, mu_+ = (1-r) mu, G(h) = P(H>=h), F(l) = P(L<=l). E[X; A] = E[X 1_A].

rho(l,h) = int_0^1 ds/((1-s)l+sh). So rho strictly decreases in l and in h, and d_l d_h rho = int 2s(1-s)/(..)^3 ds > 0.   (0.1)
By (0.1), for l2<l1, h1<h2: rho(l1,h2) + rho(l2,h1) - rho(l1,h1) - rho(l2,h2) > 0.   (0.2)

**Optimality (0.3).** Let K = EH-1 > 0 (K=0 means M=1). There is a finite lam >= 0 with mu(rho>lam) <= K <= mu(rho>=lam). For feasible r, E[r ln(H/L)] = lam K + E[r(rho-lam)(H-L)] <= lam K + E[(rho-lam)^+ (H-L)],
with equality iff r=1 where rho>lam and r=0 where rho<lam (mu-a.e.). So every optimal r has this form with this same lam. If E L < 1 then K < mu(all), and as mu(rho>=t) -> mu(all) for t -> 0+, lam can be taken > 0.
A process attains U_ext iff M_T is in {L,H} a.s. and its r has this form.

## 1. Lemma 1 (the curvature gap can always be removed). PROVED

*For every positive martingale on [0,T] satisfying (H3) there is a martingale on [0,T] with the same (L,H) and M_T in {L,H}, and E f(M_T) does not decrease for any convex f with f(L), f(H) integrable. Continuity is kept.*

Proof. Run the given martingale on [0,T/2]. If L<M<H at its end, run an independent Brownian motion from M until it hits L or H, time-changed into (T/2,T]. The range stays [L,H]. The added piece is bounded given the past, so its conditional mean is M. Jensen gives the inequality. QED

## 2. Theorem 1 (which laws occur, continuous case; the condition is due to [2]). PROVED

For 0<a<1<b and a law of (L,H,M) with 0<L<=1<=H<oo, L<=M<=H, E M = 1, put

    P_a(a,b) = ( b-1 - E[(b-M); L>a, H<b] )/(b-a),
    P_b(a,b) = ( 1-a - E[(M-a); L>a, H<b] )/(b-a).

*(i) If the law comes from a continuous martingale on [0,T] with M_0=1, then P_a, P_b >= 0, P_a is nondecreasing in b, and P_b is nonincreasing in a.   (C)*
*(ii) If M is in {L,H} a.s., (C) is also sufficient.*

For an r-law replace M by H - r(H-L): condition (C) is linear in r.

**Proof of (i).** Stop at the exit from (a,b) or at T. The stopped martingale is bounded. {no exit} = {L>a, H<b}. If A, B are the probabilities of leaving first at a, at b, then
A+B = 1-P(L>a,H<b) and aA+bB = 1-E[M;L>a,H<b]. The solution is A=P_a, B=P_b. P(hit a before b and before the end) grows with b; the other claim is symmetric.

**Proof of (ii).** Grid 1=l_0>l_1>... -> 0, 1=h_0<h_1<... -> oo. Cell Q(i,j) = {l_{i+1}<L<=l_i, h_j<=H<h_{j+1}}. For i,j>=1 write A(i,j)=P_a(l_i,h_j), B(i,j)=P_b(l_i,h_j); A(i,0)=0, B(0,j)=0. Define
U(i,j)=A(i,j+1)-A(i,j) for i>=1 and V(i,j)=B(i+1,j)-B(i,j) for j>=1. All are >=0 by (C). U is meant as the mass arriving at l_i with maximum in [h_j,h_{j+1}), V as the mass arriving at h_j with minimum in (l_{i+1},l_i].
Put U(0,j)=0, V(i,0)=0, except that Q(0,0) receives mass 1 at the point 1.

*Conservation.* From A+B = 1-P(box) and l_i A + h_j B = 1-E[M;box], taking the mixed second difference over i and j:

    U(i,j)+V(i,j) = P(Q) + U(i+1,j)+V(i,j+1),
    l_i U(i,j)+h_j V(i,j) = E[M;Q] + l_{i+1}U(i+1,j) + h_{j+1}V(i,j+1).

For i=0 or j=0 the same follows directly from the two box equations (for Q(0,0) the left sides are 1 and 1).

*Transition in a cell.* Incoming measure: in = U(i,j) at l_i plus V(i,j) at h_j. Outgoing measure: out = U(i+1,j) at l_{i+1}, plus V(i,j+1) at h_{j+1}, plus the law of M on Q.
As M is in {L,H}, on Q we have M in (l_{i+1},l_i] or M in [h_j,h_{j+1}): **out puts no mass inside the open interval (l_i,h_j)**. Mass and mean agree.
Let phi be convex and k the line through its graph at l_i and h_j. Then phi>=k outside (l_i,h_j) and phi=k at both points, so int phi d(out) >= int k d(out) = int k d(in) = int phi d(in).
(If in sits in one point, use Jensen.) By the classical theorem on convex order there is a martingale kernel from in to out. Realise it by Brownian motion from l_i or h_j with a Skorokhod embedding that stays in the convex hull [l_{i+1},h_{j+1}].
A path reaching l_{i+1} goes to cell Q(i+1,j), one reaching h_{j+1} by a V-atom goes to Q(i,j+1), all others stop. The masses fit: the arrivals in Q(i+1,j) at l_{i+1} are U(i+1,j), those in Q(i,j+1) are V(i,j+1).

*Range.* By induction a path entering Q(i,j) has visited l_i and h_j and stayed in [l_i,h_j]; so if it stops in Q(i,j), its running extrema lie in [l_{i+1},l_i] and [h_j,h_{j+1}].
The mass alive after n cells is 1 - sum_{i+j<n} P(Q(i,j)) -> 0. So we get a Brownian stopping time tau_n (with extra randomisation) such that (cell, B_{tau_n}) has the same law as (cell of (L,H), M).

*Limit.* Let the mesh go to 0 locally uniformly. The laws of (inf B, sup B, B)_{tau_n} converge weakly to the given law. The tau_n are tight: tau_n > t implies that sup B up to tau_n is >= b or that B stays in (0,b) up to t; the first is small for b large uniformly in n, the second for t large.
Randomised stopping times with tight laws are relatively compact, and (path,t) -> (inf,sup,value up to t) is continuous on C x [0,oo). So a subsequence gives a randomised stopping time tau with (inf B, sup B, B_tau) of the given law.
B stopped at tau is a nonnegative local martingale, and E B_tau = E M = 1 = B_0, so it is a uniformly integrable martingale. M_t = B_{tau ^ t/(T-t)}, M_T = B_tau is a continuous martingale on [0,T]. QED

**Relation to [2, Theorem 5.1]** (one date, laws of the full triple, M possibly strictly inside). Shift the start to 0. P_a and P_b are the quantities d_-, d_+ there, up to the undisturbed start, and (C) says that all transfers e_-, e_+ in (5.6) there are >= 0.
The condition (5.4) there implies (C) by Lemma 5.3 there. Conversely, if M is in {L,H}, the convex-order step above gives (5.4) from (C) through (5.7). So for M in {L,H} Theorem 1 is that theorem in a simpler form; the short proof is kept to make the text self-contained.
For M strictly inside (L,H), (C) alone is not claimed to be sufficient, and [2] has the exact condition.

## 3. Theorem 2 (sharp bound and attainment for continuous martingales; corollary of Theorem 1). PROVED

*Let pi be the law of (L,H) of some continuous martingale satisfying (H3), and f convex with f(L), f(H) integrable. Then*

    max E f(M_T) = max { E[ r f(L) + (1-r) f(H) ] : 0<=r<=1, E[H-r(H-L)] = 1, (C) for M=H-r(H-L) },

*the left maximum being over all continuous martingales on [0,T], M_0=1, with (L,H) ~ pi. Both maxima are attained.*
*For f=-ln: U_ext(pi) is attained by a continuous martingale iff some threshold weight r\* of (0.3) satisfies (C). If mu(rho=lam)=0, r\* = 1{rho(L,H)>lam} is unique and (C) is a direct test of pi.*

Proof. "<=" is Lemma 1 plus Theorem 1(i), ">=" is Theorem 1(ii). The set of admissible r is nonempty, convex and closed in the weak* topology of L^oo(pi): the constraints are linear in r with coefficients integrable under pi. The objective is weak* continuous, the unit ball compact. The last part is (0.3). QED

**Corollary 1 (first-passage identities).** For continuous martingales, for h>1>l:

    E[(M-h); H>=h] = 0,  E[(M-l); L<=l] = 0;                                              (I)
    equivalently E[(H-M); H in A] = int_A G ds for Borel A in (1,oo), and E[(M-L); L in A] = int_A F ds for A in (0,1).   (I')

So: on an atom h>1 of H, M=h; on an atom l<1 of L, M=l. Hence if pi-almost every (L,H) with L<H has L at an atom l<1 or H at an atom h>1, the law of M_T is the same for all continuous martingales with this pi, and
E f(M_T) = E[f(L); L at an atom] + E[f(H); H at an atom] for every f.
Proof. Optional stopping at the first passage gives (I). E[H;H>=h] = hG(h)+int_h^oo G gives (I'). An atom has Lebesgue measure 0 and H-M>=0. (Both cannot be atoms with L<H, since M would have two values.) QED

(I) follows from (C) too, so it is weaker or equal. That (I) is not sufficient already follows from [2, Proposition 7.1]: two laws there have the same bivariate marginals and only one is realisable. Theorem 4 adds a case with M in {L,H} and a strict gap in the optimal value.

## 4. Theorem 3 (an explicit law for which no martingale attains U_ext, jumps included). PROVED

**Lemma 2.** *For every positive cadlag martingale with M_0=1, h>1>l: E[(M_T-h);H>=h] >= 0 and E[(M_T-l);L<=l] <= 0. So if l=ess inf L<1 is an atom of L, then M_T=l on {L=l}; if h=ess sup H>1 is an atom of H, then M_T=h on {H=h}.*
Proof. Let t_n = inf{t: M_t<l+1/n}. Then E[M_T; t_n<=T] = E[M_{t_n}; t_n<=T] <= (l+1/n)P(t_n<=T). The events decrease to {L<=l}; let n -> oo. Same for h. In the atom case M_T-l>=0 has mean <=0 on {L=l}. QED

**Example (two operating modes).** With probability 1/2 each, a Brownian motion from 1 is stopped at its exit from (1/2,3/2) (mode 1) or from (1/4,5) (mode 2); time change t/(T-t) puts it on [0,T]. Let pi be the law of (L,H). Exit from (a,b) from 1: exit at a has probability (b-1)/(b-a), and P(H>=h, not b) + P(b) = (1-a)/(h-a) for 1<h<b. So pi is

    L=1/2, 1<H<3/2: density (1/4)/(h-1/2)^2;      H=3/2, 1/2<L<1: density (1/4)/(3/2-l)^2;
    L=1/4, 1<H<5:  density (3/8)/(h-1/4)^2;       H=5, 1/4<L<1:  density 2/(5-l)^2.

**Theorem 3.** *For this pi the maximum of E[-ln M_T] over all positive martingales with (L,H) ~ pi, continuous or not, is*

    S = (1/4) ln(4/3) + (8/19) ln 4 - (3/38) ln 5 = 0.52856...,

*every continuous one has exactly this mean, and U_ext(pi) >= S + (3/8) ln(19/15) ( 2 ln(3/2) - (4/15) ln 16 ) > S + 0.006. So U_ext is not attained by any martingale.*

Proof. By Lemma 2, M=1/4 on {L=1/4} and M=5 on {H=5}. These parts contribute 1/2 to E M (mode 2 has mean 1), so on the mode-1 classes E[M; mode 1] = 1/2. There M in [L,H], and by the argument of (0.3) restricted to these classes the best choice is a threshold rule.
The rule "M=L if L=1/2, M=H if H=3/2" has the right mean and is a threshold rule, as rho(1/2,h) >= rho(1/2,3/2) >= rho(l,3/2). So the mean is at most that of the stopped motion, which is S. For continuous martingales Corollary 1 fixes M on all four classes.
Now change this weight r statically. On E={L=1/4, 4<H<5} (M=L): mu(E) = (3/8) int_4^5 dh/(h-1/4) = (3/8)ln(19/15) = 0.0886.., and rho <= rho(1/4,4) = (4/15)ln 16 = 0.7393... On E'={H=3/2, 1/2<L<1} (M=H): mu(E') = (1/4)ln 2 = 0.1732.. > mu(E), and rho >= rho(1,3/2) = 2 ln(3/2) = 0.8109...
Moving budget mu(E) from E to E' keeps E M=1 and raises the mean by at least mu(E)(2 ln(3/2)-(4/15)ln 16) > 0.006. QED
(NUMERICAL: U_ext = 0.56009, gap 0.03153, lam = 0.8273.)

**Positive case.** For the exit from one interval (a,b) U_ext is attained: rho(a,h)>=rho(a,b)>=rho(l,b), so M is of threshold form. PROVED.

**The two-stage tree of [1] does not show non-attainment.** It has pi: (1/4,1),(1/2,1) with 1/3 each, (1,2) with 2/9, (1,3) with 1/9, and mean 0.3458 < U_ext = 0.4363. PROVED: another martingale with the same pi attains U_ext.
First step: 1/4, 1/2, 2, 3 with probabilities 1/3, 1/3, 1/4, 1/12 (mean 1/12+1/6+1/2+1/4=1). Second step only from 2: to 1, 2, 3 with probabilities 1/9, 7/9, 1/9 (mean 2).
Then (1,2) has probability 1/4*8/9=2/9 and (1,3) has 1/12+1/36=1/9; M=1 on 1/8 of the class (1,2). This is the optimiser of [1], r*=(1,1,1/8,0). No continuous martingale has this pi (H=1, L<1 is impossible by (I) and E M=1, see also Theorem 1).

## 5. Theorem 5 (extrema laws of steady-state processes, fixed T). PROVED

*Scope.* The law pi of (L,H) comes from a steady-state process. The competitors are arbitrary martingales with this pi; they need not be steady-state processes. For the physical process itself non-attainment is immediate, as M_T lies strictly inside (L,H) with positive probability. "Realizability under specified Markov or diffusion dynamics", a second question of [1], is not treated.

**(a) Driven diffusion, continuous competitors.** *Overdamped particle on a ring, dX = F(X)dt + sqrt(2D) dW, F smooth and periodic, D>0, in its steady state p with current J != 0; Sigma_t the total entropy production, M=exp(-Sigma), any T>0. Then no continuous martingale with (L,H) ~ pi attains U_ext(pi), and the best one stays strictly below U_ext.*
*This contains the uniformly driven particle, Sigma_t = s t + sqrt(2s) W_t with s>0.*

Proof. With v = J/p = F - D(ln p)', Ito's formula for Sigma = ln p(X_0)/p(X_t) + int (F/D) o dX gives dSigma = w dt + sqrt(2w) dW up to the sign of W, w = v(X)^2/D. (Drift: vF/D + v', and v' = -v(ln p)', sum v^2/D.)
As p is continuous and positive and J != 0, 0<w_1<=w<=w_2. With the clock c(t)=int_0^t w ds in [w_1 t, w_2 t], Sigma_t = Y_{c(t)}, Y_s = s + sqrt2 W~_s. So M is a continuous martingale and, with Z standard normal,

    (1) P(H >= x) >= P(Y_{w_1 T} <= -ln x) = P(Z >= (ln x + w_1T)/sqrt(2w_1T)) >= exp(-C (ln x)^2) for large x;
    (2) P(L <= e^{-x}) <= P(max_{s<=w_2T} Y >= x) <= 2 exp(-(x-w_2T)^2/(4w_2T)) for x>w_2T;
    (3) E H^2 < oo (Doob), and ln L, ln H have all moments.

Suppose a continuous martingale N with this pi attains U_ext. Since E L<1, (0.3) gives lam>0 with rho(L,H)>=lam on {N_T=L<H}. There, as L<=1, ln(1/L) >= lam(H-1) - ln H, which is >= lam H/2 for H>=h, h large. By (I'),

    P(H>=h+1) <= int_h^oo G ds = E[(H-N_T); H>=h] <= E[H; L<=e^{-lam h/2}] <= (E H^2)^{1/2} P(L<=e^{-lam h/2})^{1/2}.

The left side is >= exp(-C(ln(h+1))^2) by (1), the right side is <= C' exp(-c h^2) by (2). Contradiction for large h. Strictness: Theorem 2 (the maximum is attained). QED

Meaning: large excursions of negative entropy production must relax through intermediate levels. U_ext wants every path with a large H to end at H, unless L is exponentially small in H; a continuous martingale that has just reached h goes beyond h+dh or returns, and the returning part must end below its maximum.

**(b) The three-state cycle of [1], all competitors.** *Rates k+>k->0, q=k+/k-, M=q^{-J} with J = clockwise minus counterclockwise jumps, stationary, any T>0. No positive cadlag martingale with (L,H) ~ pi, with jumps of any size, attains U_ext(pi). Moreover the supremum of E[-ln N_T] over all these martingales N is strictly below U_ext.*
*The same holds for a uniform cycle with any number of states, since only the law of J enters.*

Proof. Write N_T for the end value and s = k+ + k-. E L<1 and E H>1, so (0.3) gives a fixed lam>0 such that every optimal r is 0 where rho(L,H)<lam. Suppose N attains U_ext. Then N_T=H wherever L<H and rho(L,H)<lam.
*Choice of levels.* For large m put j = ceil(log_q m)+c, with c fixed and large. As q^j >= m q^c and (m+j) ln q <= 3m ln q, we get rho(q^{-m},q^j) = (m+j)ln q/(q^j-q^{-m}) < lam. So N_T=q^j on A={L=q^{-m}, H=q^j}.
*Lower bound for P(A).* If there are exactly m+2j jumps, first j counterclockwise and then m+j clockwise, then min J=-j and max J=m. Hence P(A) >= e^{-sT} T^{m+2j} k-^j k+^{m+j}/(m+2j)!.
*Upper bound.* P(L<=q^{-m}) <= P(at least m clockwise jumps) <= (k+ T)^m/m!.
*Contradiction.* Let l=q^{-m}. By Lemma 2, 0 >= E[(N_T-l);L<=l] >= (q^j-l)P(A) - l P(L<=l), because N_T>0. As q^j-l >= q-1, this gives after division by (k+ T)^m

    q^m (q-1) e^{-sT} (k+ k- T^2)^j <= (m+2j)!/m! <= (m+2j)^{2j}.

With j = log_q m + O(1) the left side is exp(m ln q - O(ln m)) and the right side exp(O((ln m)^2)). This fails for large m.
*Strict gap.* Fix such a m. For any competitor N let r be the weight with E[N_T|L,H]=H-r(H-L). By convexity E[-ln N_T] <= E[-ln H + r ln(H/L)], and r satisfies the budget condition and the linear inequality of Lemma 2 at l=q^{-m}. The set of such r is weak* compact and the right side is weak* continuous, so its maximum is attained by some r_0. If it were U_ext, then r_0=0 where rho<lam, and the contradiction above applies to r_0 (it used only this and Lemma 2 at l). QED

Meaning: a path with entropy production above m ln q at some time that has also seen a small negative excursion of size about ln m should, in the optimum, end at its most negative entropy production. A martingale that has come down to l=q^{-m} can afford this only with probability of order l, and such paths are far more frequent.
NUMERICAL: for k+=3, k-=1 and T = 0.25, 0.5, 1, 2 the inequality of Lemma 2 at l=3^{-m} first fails for the optimiser at m = 23, 10, 11, 12 (not monotone: for T = 0.5 and 2 the next levels hold, and m = 17 to 32, the last tested, fail again).
Levels below that, or a walk cut off after few jumps, do not show it. The lower bounds for the strict gap that this single inequality gives are tiny, between about 1e-40 (T = 0.25) and 1e-11 (T = 1). The true gap may be larger.

**What stays open in (a).** For the driven diffusion with jumping competitors the argument of (b) does not decide: a negative excursion of size ln x before Sigma reaches x costs a factor exp(-c x ln x) for Gaussian paths, much less than the e^{-x} that Lemma 2 allows. OPEN.

## 6. Theorem 4 (the identities (I) give a strictly larger value). PROVED

*There is a law pi of (L,H) of a bounded continuous martingale such that the maximum of E[-ln M] over r-laws with E M=1 and (I) is strictly larger than the maximum over continuous martingales.*

**Construction.** 0<e<1/16. Z1=(3/4-e,3/4), Z2=(1/2-e,1/2), W1=(3/2,3/2+e), W2=(2,2+e), a=3/4-e. Cells Cij={L in Zi, H in Wj}. Brownian motion B from 1 with running extrema L_t,H_t; four independent standard exponential clocks. Stop at the first of:
- R0: B hits 1/4 or 3.   R1: B hits 2 while L_t >= 3/4.
- R2: in C11, clock 1 run at speed -dL_t rings (then B=L).
- R3: in C12, clock 2 run at speed dH_t rings (then B=H), or B returns to L_t (then B=L).
- R4: in C21, clock 3 run at speed dH_t rings (B=H).   R5: in C22, clock 4 run at speed -dL_t rings (B=L).

Let r_0 be its weight and pi its law of (L,H). pi lives on the lines {L=1/4}, {H=3}, {H=2} and the four cells; L=1/4, H=3, H=2 are atoms.

**Step 1: structure of r under (I).** By Corollary 1 r is fixed on the three lines. By (I'), mu_- has a given marginal in h and mu_+ a given marginal in l. So for r with (I), D = mu_-^r - mu_-^{r_0} lives on the cells and has zero marginals on each Z_i and W_j. Its cell masses are therefore D(C12)=D(C21)=x, D(C11)=D(C22)=-x. Conversely each r with such a D satisfies (I).

**Step 2: (C) forces x<=0.** Under r_0 no path hits a while H_t in [2,2+e): when B first hits 2, either L_t>=3/4 and it is stopped by R1, or L_t in Z1 and by R3 it cannot fall below L_t before H_t leaves W2, or L_t<=a and a was hit before. So P_a^{r_0}(a,2)=P_a^{r_0}(a,2+e).
By the formula for P_a, P_a^r(a,b)-P_a^{r_0}(a,b) = -D(L>a,H<b)/(b-a). For b=2 this is x/(2-a), for b=2+e it is 0. Monotonicity in b gives x/(2-a) <= 0.

**Step 3: sizes.** c, s, C denote positive constants not depending on e.
Upper: mu(Cij) <= C e^2. A cell can only be entered by B hitting the upper end of Zi with H_t in Wj, or the lower end of Wj with L_t in Zi; for Brownian motion each has probability <= C e. After entry, a clock that runs a length <= e rings with probability <= e; the return to L_t in C12 before H_t passes 2+e has probability <= e/(5/4).
Lower: the densities of mu_- on C11, C22 and of mu_+ on C12, C21 are >= s. In all cases the clocks survive with probability >= e^{-1} and ring at rate 1.
- C11: hit 3/4 with H=h in W1, density (1/4)/(h-3/4)^2, nothing stops before; then reach l before h, probability (h-3/4)/(h-l)>=1/2; ring.
- C12: hit 2 with L=l in Z1, Brownian density 1/(2-l)^2, only clock 1 can interfere; then reach h before l, probability (2-l)/(h-l)>=1/2; ring.
- C21: hit 3/2 with L=l in Z2, density (1/2)/(3/2-l)^2, nothing stops before; then reach h before l, probability >=1/2; ring.
- C22: hit 5/8 before 3/2 (positive probability, no stop on the way), then hit 1/2 with H=h in W2, density (1/8)/(h-1/2)^2, no stop since L in [1/2,5/8] is outside Z1, Z2 and below 3/4; then reach l before h, probability >=1/2; ring.

**Step 4: comparison.** Let J(r)=E[-ln M] = E[-ln H] + int rho dmu_-, rho_ij the value of rho at the corner (3/4 or 1/2, 3/2 or 2), and Delta = rho_12+rho_21-rho_11-rho_22 > 0 by (0.2). On Cij |rho-rho_ij| <= C e.
- r from a continuous martingale: |D|<=mu on the cells, so J(r)-J(r_0) <= x Delta + C e * C e^2 <= C e^3 by Step 2.
- Let D = s * Lebesgue on C12 and C21, -s * Lebesgue on C11 and C22. By Step 3 this is an r with 0<=r<=1; the marginals vanish, so (I) holds, and x=s e^2. Here J(r)-J(r_0) >= s e^2 (Delta - C e).
For small e the second value exceeds the first bound. By Theorem 2 the maximum over continuous martingales is attained by an r-law and so is <= J(r_0)+C e^3. QED

## 7. Proposition (marginal laws only). PROVED as an upper bound

*Under (H1)-(H3), for f convex and any affine k: E f(M_T) <= k(1) + E (f-k)^+(L) + E (f-k)^+(H).*
Proof. (f-k)(M) <= max((f-k)(L),(f-k)(H)) <= sum of the positive parts. QED
The right side needs only the two marginal laws. For the exit from (a,b) with k the chord of f over [a,b], (f-k)^+ vanishes on [a,b], and the bound equals k(1)=E f(M_T): sharp there. The sharp value for general marginals of continuous martingales is OPEN.

## 8. Open
1. Attainment of U_ext by martingales with jumps for the extrema law of a driven diffusion; an exact condition on (L,H,M) with jumps.
2. A closed formula for the value in Theorem 2 beyond the rigid case of Corollary 1.
3. The sharp bound from the two marginal laws.
4. The size of the gap in Theorem 5.
