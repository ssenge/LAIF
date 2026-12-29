# When do correlations between qubit thermometers help?

Numbers in square brackets refer to the list at the end.
Labels: PROVED (written proof here), PROVED, COMPUTER-ASSISTED (the proof uses interval arithmetic, that is computation with guaranteed error bounds), NUMERICAL (floating point), OPEN.

## 0. Setting
N qubits relax independently to a bath whose temperature is to be measured. State 0 = ground, 1 = excited, rate gamma = 1, n > 0 the mean number of bath quanta (it fixes the temperature), and
lambda = 2n+1, s = n/lambda, v = s(1-s) = n(n+1)/lambda^2, eta = e^{-lambda t}, tau = lambda t.
One qubit: P(1) -> s(1-eta) + eta P(1), coherence (off-diagonal element) -> sqrt(eta) x coherence. This is map (5) of [1]. Phi_t is the N-fold product map.
' = d/dn at fixed t (more precisely at fixed gamma t): s' = 1/lambda^2, eta' = -2 t eta.
F = quantum Fisher information (QFI) of Phi_t(rho) with respect to n: the inverse square of the best achievable error per repetition. Formula: F = sum_{x,y} 2|<x|rho'|y>|^2/(lambda_x+lambda_y) in the eigenbasis of the output rho.
F_i = the same for the reduced state rho_i of qubit i, F_prod = sum F_i = QFI of the product of the reduced states, and
- **R(t) = F/F_prod**, the ratio at a fixed time (if F_prod = 0 < F, R counts as +infinity),
- **gain =** `F*/F*_prod`, where `*` is the supremum over all times t > 0. This is the comparison at the best time of each state.

Changing the parameter to T or beta multiplies F and F_prod by the same square, which does not contain t. So R and the gain do not depend on the parametrisation.
J := s'^2/v = 4/(lambda^2(lambda^2-1)) is the equilibrium value per qubit; F -> NJ as t -> infinity for every state.

**The statement studied.** [1] reports numerical evidence, for families of states listed there, that with the same one-qubit reduced states
- (Q) "the inclusion of quantum correlations ... always yields an enhanced QFI" (abstract),
- (K) "the presence of correlations ... is always associated with an enhancement of the QFI" (introduction).

(K) covers classical correlations too, (Q) is about quantum ones. We test (Q) with entangled states. [1] plots both QFI curves over time and gains at the best times, so we treat both. [1] also notes that correlations give no advantage at equilibrium and that entanglement can be detrimental for a closely related channel-estimation problem (citing [2]).

Standard facts used: (M) F does not increase under a parameter-independent channel; (C) F is jointly convex; (A) F is additive on products; F is continuous where the output has full rank (true for n, t > 0).
(B) F(Phi_t(rho)) <= N a0(t) for every rho, with a0(t) = J + 4t^2 eta/(1-eta) <= J + 4t/lambda.
Reason: for Kraus operators K_j, F <= 4 ||sum K_j'^dagger K_j'||. The four Kraus operators of [1] have real entries, each K_j^dagger K_j is diagonal, and sum_j K_j'^dagger K_j = (1/2)(sum_j K_j^dagger K_j)' = 0. So in the N-fold product the cross terms vanish and N one-qubit terms remain. 4 sum_j K_j'^dagger K_j' is diagonal; its entries are the classical Fisher informations of the three outcomes (1-s, s eta, s(1-eta)) for input 0 and (s, (1-s)eta, (1-s)(1-eta)) for input 1. They equal s'^2/(s(1-s)) + r eta'^2/(eta(1-eta)) with r = s or 1-s, r <= 1. Finally eta/(1-eta) = 1/(e^tau-1) <= 1/tau.
The method and the linear growth in N are known: [1, Appendix C]; [3] recalls that full-rank channels, such as this one for n, t > 0, allow only linear growth. Only the explicit constant is worked out here.

## 1. The rule: when correlations help and when they hurt
### 1a. Late times
Assume all reduced states are energy-diagonal; otherwise the N-qubit state is arbitrary. For a pair i < j let
c_ij = covariance of the excitation numbers, xi_ij = <01|rho_ij|10>, zeta_ij = <00|rho_ij|11> (the pair coherences), and C = sum_{i != j} c_ij.

**Theorem 1. PROVED.** For fixed n > 0 and fixed state, as t -> infinity,
F - F_prod = eta^2 [ A (t + g/2)^2 - (J/v) C ] + O((1+t^2) eta^3),
A = 4 sum_{i<j} [ 2|xi_ij|^2/v + 4|zeta_ij|^2/(1-2v) ] >= 0, g = s'(1-2s)/v = 1/(n(n+1)lambda) > 0.
So pair coherences always help; positive covariances hurt and negative ones help:
- some xi_ij or zeta_ij is nonzero: R > 1 for all late t;
- all vanish and C > 0: **R < 1 for all late t**, R = 1 - eta^2 C/(N v) + O((1+t^2)eta^3);
- all vanish and C < 0: R > 1 for all late t. (C = 0 is decided by higher orders.)

"Late" depends on n, N and the state and is not uniform: the remainder grows as n -> 0, and with small pair coherences and C > 0, R can be below 1 until A(t+g/2)^2 exceeds (J/v)C.

*Proof.* Let P = output of the product state, rho = P + O. Expand O in connected parts on sets of at least 2 qubits. A part with k coherent sites and l population sites has size eta^{k/2+l}, k+l >= 2, tensored with P on the other sites. F(rho,rho') = sum_{x,y} 2|<x|rho'|y>|^2/(lambda_x+lambda_y) is quadratic in rho' and analytic in rho near the full-rank thermal state, and O' = O(1+t) x O. Expand in O.
*First order* at the diagonal pair (P,P'): 2Tr(O' L) - Tr(O L^2), L = sum_i l_i(x_i) the diagonal logarithmic derivative of P. Only the diagonal part O_d counts. O_d has zero one-qubit marginals for all n, so Tr(O' L) = 0. In Tr(O_d L^2) only two-qubit parts survive: Tr(O_d L^2) = eta^2 sum_{i != j} c_ij Delta_i Delta_j, Delta_i = l_i(1)-l_i(0) = s'/v + O(t eta). This gives -(s'/v)^2 eta^2 C = -(J/v) eta^2 C, error O(t eta^3).
*Second order.* At a diagonal base point, matrix entries with different flip patterns are orthogonal. Two-site coherences (k=2, l=0) have size eta and are the leading ones. The second-order term is sum over x,y of 2|O' - {O,L}/2|^2/(lambda_x+lambda_y), with {O,L} = OL+LO. The derivative of P on the other sites cancels against the part of L there. On the pair, both kinds of entries become -eta(2t + l(0)+l(1)) times xi or zeta, with l(1) = s'/s and l(0) = -s'/(1-s) up to O(t eta), so l(0)+l(1) = g. In the thermal state the entries of xi (two of them) have weight 2/(2v) each and those of zeta 2/(s^2+(1-s)^2) = 2/(1-2v) each. This gives eta^2 A (t+g/2)^2. All other parts have size at most eta^{3/2} and give O((1+t^2)eta^3).
*Third and higher order*: O((1+t^2)eta^3), since rho' enters twice only and O = O(eta). QED

**Corollary 2 (two qubits, complete). PROVED.** Let N = 2, reduced states diagonal, rho not the product. R < 1 for all late t if and only if xi = zeta = 0 and c_12 > 0. In all other cases R > 1 for all late t.
*Proof.* Only xi = zeta = 0 = c_12 is left. Then O consists of terms (one coherence) x (one population) of size eta^{3/2}; the first order vanishes (O_d = 0), the second order is A_3 t^2 eta^3 (1+O(1/t)) with A_3 > 0, the third is O(t^2 eta^{9/2}). QED

**Corollary 3 (GHZ type states). PROVED.** GHZ = (|0..0>+|1..1>)/sqrt(2). Let N >= 3. For every n > 0 the states GHZ, its mixture with the identity [1, eq. (22)] with weight 0 < q <= 1, and the thermal mixture [1, eq. (19)]
q |psi><psi| + (1-q) diag(p0,p1)^{tensor N}, psi = sqrt(p0)|0..0> + sqrt(p1)|1..1>, 0 < q <= 1, p1 = 1/(1+e^mu), 0 <= mu < infinity,
have R < 1 for all late t.
*Proof.* Tracing out one qubit removes the coherence |0..0><1..1|, so xi = zeta = 0; c_ij = q p0 p1 > 0. QED
For GHZ: R = 1 - (N-1) eta^2/(4v) + ... . The effect can be tiny: at beta = 0.5 the largest drop for GHZ is 3e-7 for N = 3 and 0.0017 for N = 5 (NUMERICAL).

### 1b. Early times
**Theorem 4 (early times). PROVED.** For every entangled pure state psi of N qubits there is t0 > 0, depending on psi and n, with R > 1 for 0 < t < t0. If all reduced states are mixed, R >= c/t with c > 0.
*Proof.* Split off pure one-qubit factors; they contribute equally to F and F_prod. The rest is nonempty and has only full-rank reduced states, for which the outputs are differentiable at t = 0 with derivative in n of size O(t); so F_prod = O(t^2) for the rest. Let Q = 1-|psi><psi|. The probability of Q at time t is t M(n) + O(t^2), M = sum_i [(n+1)||Q sigma_i^- psi||^2 + n||Q sigma_i^+ psi||^2], with n-derivative t M' + O(t^2), M' = sum_i [||Q sigma_i^- psi||^2 + ||Q sigma_i^+ psi||^2]. If M' = 0, psi is an eigenvector of every sigma_i^-, sigma_i^+; these are nilpotent, so sigma_i^- psi = sigma_i^+ psi = 0 and psi = 0, a contradiction. So M, M' > 0. By (M) applied to the measurement {Q,1-Q}, F >= (tM')^2/(tM)(1+O(t)) = t M'^2/M + O(t^2). QED

### 1c. Best time, maximally mixed reduced states
**Theorem 5. PROVED.** If all reduced states are maximally mixed, the gain is at least 1, for every state and every n > 0.
*Proof.* Here F_i = m'^2/(m(1-m)) (squared derivative of the mean energy over the energy variance, a form given also out of equilibrium in [5, eq. (15)]) with m = s(1-eta)+eta/2 and m' = (1-(1+tau)eta)/lambda^2. So 0 <= m' <= 1/lambda^2 = s', and m(1-m) >= v because m lies between s and 1/2. Hence F_i <= J at all times and F*_prod = NJ. Since F -> NJ for every state, F* >= NJ. QED
This covers GHZ and its mixture with the identity: at the best time correlations never hurt there, in agreement with the gains reported in [1].

## 2. Examples with few qubits
In all of them the reduced states are diagonal with excited population p1. In these examples the losses are at most two percent; for N = 3, 4 separable states reach 4 to 6 percent, at times when F is far below its peak (section 3).

| | state | n, eta | R | F/peak | F/equilibrium | gain (best times) |
|---|---|---|---|---|---|---|
| E | thermal mixture, N = 5, q = 3/4, p1 = 1/25 (entangled) | 3/2, 1/4 | 0.98831 | 0.97 | 3.16 | 0.9964 |
| B | N = 2: 49/50 on 00, 1/50 on 11, coherence 7/500 (entangled; concurrence 0.028, an entanglement measure, 0 for separable states, 1 for a Bell state) | 1, 1/2 | 0.98730 | 0.87 | 2.00 | 0.9933 |
| F | N = 5, pure: sqrt(p0) 00000 + sqrt(p1) 11111, p1 = 1/50 (entangled) | 3/2, e^-1.4 | 0.9903 | 0.96 | 3.41 | 0.9942 |
| G | thermal mixture, N = 5, q = 1/4, p1 = 1/20 (entangled) | 3/2, e^-1.4 | 0.9903 | 0.98 | 3.04 | 0.9872 |
| A | B without coherence (separable) | 1, 1/2 | 0.98638 | 0.87 | 2.00 | 0.9927 |
| C | GHZ, N = 3 (pure) | 1/10, 1/16 | 0.99583 | 0.46 | 0.46 | 1 |
| D | GHZ, N = 5 (pure) | 1/10, 1/16 | 0.98073 | 0.45 | 0.45 | 1 |

F/peak = QFI at that time divided by its maximum over time; F/equilibrium = divided by NJ. The columns for peak, equilibrium and gain, and R for F and G, are NUMERICAL.
B, E, F, G concern statement (Q); A concerns only (K). B, E, F, G lie near the peak of the QFI, where one would measure. In C and D the QFI is still below its equilibrium value, so these are violations in principle only.
n = 3/2 means beta = ln(5/3) = 0.51 in units of the level spacing; E has mu = ln 24 = 3.18.

**Fixed time: R < 1 for A to E. PROVED.** With eta a power of 1/2 all probabilities are rational, and F - F_prod is a quadratic polynomial in L = ln 2 with rational coefficients. Its sign follows from 0.6931471805 < L < 0.6931471806 (sim/check.py, part 1, exact arithmetic).

**A by hand.** s = 1/3, lambda = 3, t = L/3. A qubit ends excited with probability a = 1/6 (from 0) or b = 2/3 (from 1);
a' = 1/18 + L/9, b' = 1/18 - 2L/9.
P11 = (49/50)a^2 + (1/50)b^2 = 65/1800, P10 = P01 = 253/1800, P00 = 1229/1800.
Marginal m = 53/300, m' = 1/18 + 47L/450 = 0.127951.
P11' = (49/25)aa' + (1/25)bb' = 0.040681, P10' = m' - P11' = 0.087270, P00' = -0.215221.
F = P11'^2/P11 + 2P10'^2/P10 + P00'^2/P00 = 0.04583 + 0.10837 + 0.06784 = 0.22204.
F_prod = 2m'^2/(m(1-m)) = 0.22511. The exact difference is -0.003065...
**B** has the same diagonal; only the 2x2 block {00,11} changes. In B the entries 01,01 and 10,10 of the input are zero and the coherence is not, so the partial transpose has a negative eigenvalue: entangled.

E, F, G are entangled: transpose two of the five qubits. The coherence q sqrt(p0 p1) then links two strings of weights 2 and 3, whose probabilities are (1-q) p0^3 p1^2 and (1-q) p0^2 p1^3; the partial transpose is not positive since (1-q)(p0 p1)^2 < q.

**Theorem 6 (gain below 1). PROVED, COMPUTER-ASSISTED.** Compared at the best time of each state:
gain(F) <= 249/250, gain(G) <= 99/100, gain(E) <= 499/500, gain(B) <= 199/200.
So also at the best time an entangled state, even a pure one, can be worse than the product of its reduced states.
*Proof.* `F*_prod` is at least the value at one time: tau0 = 27/25, 23/20, 9/8, 6/5 for F, G, E, B. Let Theta be the stated fraction of it. We show F(t) < Theta for all t > 0.
(1) Small t: F <= N(J + 4 tau/lambda^2) by (B), which is below Theta up to an explicit tau1.
(2) tau >= 8: eta, tau eta, tau eta^N, tau^2 eta^N are decreasing for tau >= 2, so they lie in explicit intervals [0,h]; the formula for F evaluated on these intervals is below Theta.
(3) tau1 <= tau <= 8: this range is cut into 400 to 1100 cells; on each one the formula for F in interval arithmetic with outward rounding gives an upper bound below Theta.
The formula: the output is diagonal except for the coherence between 0..0 and 1..1, so F = sum_{0<k<N} binom(N,k) P_k'^2/P_k + F_block. For the real 2x2 block M with entries a, c, c, b,
F_block = [Tr M'^2 + Tr((adj M) M')^2/det M]/Tr M, adj M = the adjugate of M. (In the eigenbasis of M this is sum_{x,y} 2|M'_xy|^2/(lambda_x+lambda_y).) The program is sim/certify.py. QED

## 3. How large can the loss be? Order 1/N
**Theorem 7. PROVED.** (i) R >= 1/N for every state of N qubits. (ii) For every n > 0 and t > 0 there is a separable, energy-diagonal N-qubit state, all reduced states equal to 1/2, with
R <= C/N, C = 10 e^{2 tau} + 5 (2n+1)^2 tau^2 / (1-(1+tau)e^{-tau})^2.
(iii) For N >= 2 there are also entangled states with R <= C'(n,t)/N.
So the infimum of R over N-qubit states is of order 1/N at every fixed temperature and time.

*Proof.* (i) By (M), F >= max F_i >= F_prod/N.
(ii) Let rho_N = integral_0^1 f(B) diag(1-B,B)^{tensor N} dB with f = 30B^2(1-B)^2 (mean 1/2). After the channel, given B, the qubits are independent with excitation probability q = a + eta B, a = s(1-eta). The N-qubit output is thus produced from the single number q by a map that does not depend on n (toss N coins of bias q). By (M), F <= Fisher information of the density of q. With velocity u(B) = a' + eta' B and S = f'/f,
K = (1/eta^2) integral [(f u)']^2/f dB = (1/eta^2) E[(a' S + eta'(1+BS))^2].
E S^2 = 40, E S(1+BS) = 20, E(1+BS)^2 = 15 (exact integrals), hence
K = [40 m'^2 + 5 eta'^2]/eta^2, m = a + eta/2, m' = a' + eta'/2 = (1-(1+tau)eta)/lambda^2 > 0.
(m' > 0 because e^tau > 1+tau.) K does not depend on N. Each reduced state gives F_i = m'^2/(m(1-m)) >= 4m'^2. So R <= K/(4Nm'^2), which is C/N after inserting eta' = -2 tau eta/lambda.
(iii) sigma = (1-1/N) rho_N + (1/N)|GHZ><GHZ| has the same reduced states. By (C) and (B), F <= K + a0, a0 = J + 4t^2 eta/(1-eta), so R <= (K+a0)/(4Nm'^2).
Entangled: transpose floor(N/2) =: k qubits. The GHZ coherence 1/(2N) then links two strings of weights k and N-k. The matrix is not positive if 1/(2N) > (1-1/N) sqrt(p_k p_{N-k}), p_k = probability of one string of weight k under rho_N; by the symmetry B -> 1-B, p_k = p_{N-k}. For N >= 4, p_k < 1/binom(N,k) <= 2/(N(N-1)) <= 1/(2(N-1)). For N = 2, 3: p_1 = 3/14, 3/28, and p_1 < 1/2, 1/4. QED

More generally put B = b + w y, y = 2U-1, U with density f, 0 <= b-w < b+w <= 1. The same computation (E(1+(U-1/2)S)^2 = 5, cross term 0 by symmetry) gives
**K_{b,w} = [10 m_b'^2/w^2 + 5 eta'^2]/eta^2**, m_b = a + eta b. (*)

Size (NUMERICAL): at n = 1/2, best time, the state of (ii) has R = 0.98, 0.76, 0.21, 0.028 for N = 10, 100, 1000, 10^4. For small N the violation is mild: smallest R found among symmetric diagonal states 0.981, 0.962, 0.943 for N = 2, 3, 4 (search over 1e-3 <= n <= 100; all at the edge n = 1e-3, so the true minima may be lower; for N = 3, 4 F is there about 1e-4 of its equilibrium value).

**Theorem 8 (best time, many qubits). PROVED.** Fix n and 0 < w <= b < 1/2, b+w <= 1, and let rho_N be the mixture above (separable, all reduced states diag(1-b,b)).
(i) As N -> infinity, gain -> J / sup_t [m_b'^2/(m_b(1-m_b))], and for s > b this is at most e^2/(4(lambda^2-1)(s-b)^2), which tends to 0 for hot baths (n -> infinity).
(ii) The same holds for sigma_N = (1-1/N) rho_N + (1/N)|h><h|, h = sqrt(1-b)|0..0> + sqrt(b)|1..1>, which has the same reduced states and is entangled for all large N.
*Proof.* Since F -> NJ as t -> infinity, F* >= NJ. Given eps, choose T such that a qubit started in 0 or in 1 has information <= J+eps for all t >= T (both tend to J). The input is a mixture of product strings, so by (C) and (A) F <= N(J+eps) for t >= T. For t <= T, F <= sup_{t<=T} K_{b,w} < infinity, independent of N. Hence F*/N -> J. The product has F* = N sup_t m_b'^2/(m_b(1-m_b)). At tau = 1, m_b' = (1-eta)/lambda^2 + (2 eta/lambda)(s-b) >= 2(s-b)/(e lambda), and 1/(m_b(1-m_b)) >= 4; insert J. This proves (i).
(ii) By (C) and (B), F(sigma_N) <= F(rho_N) + a0(t), and a0 is bounded over all t > 0 since t^2 eta/(1-eta) = t^2/(e^{lambda t}-1) is bounded. So F*(sigma_N)/N has the same limit. Entanglement: transpose k = floor(N/2) qubits. The coherence sqrt(b(1-b))/N links two strings whose probabilities under rho_N are at most 1/binom(N,k) each; for large N, 1/binom(N,k) < sqrt(b(1-b))/N, so the partial transpose is not positive. QED
Example b = w = 1/8, n = 5: limit 0.082; rho_N has gain 0.62 for N = 1000 and 0.38 for N = 5000 (NUMERICAL).

**Theorem 9 (pure states). PROVED.** For every n > 0 there is eta*(n) in (0,1) such that for every t with e^{-lambda t} < eta*(n) there are c(n,t) and N0 with the following property. For every N >= N0 there is a pure N-qubit state with R <= c/N. By Theorem 7(i) this is the best possible order. Such a state is entangled, since pure product states have R = 1.
*Proof.* Take b = 1/2 and a small w in (\*); p(x) = E_B[prob of x], and
psi = sum_x sqrt(p(x)) e^{i phi_x}|x>, phases independent and uniform.
Output rho = D + O. D is the diagonal part and equals the output of the classical mixture, because Phi_t(|a><b|) has zero diagonal for a != b. O = sum_{a != b} sqrt(p_a p_b) e^{i(phi_a-phi_b)} Phi_t(|a><b|), and all matrix entries of Phi_t(|a><b|) are >= 0.
*Step 1, uniform bounds.* mu = diag(1-m,m), m = s(1-eta)+eta/2, kappa = 1/min(m,1-m). Then p(a) <= 2^{-N}(1+2w)^N and D >= (1-kappa eta w)^N mu^{tensor N}.
*Step 2, fourth moment.* X = D^{-1/2} O D^{-1/2}. In E Tr X^4 the average over the phases of prod_{i=1}^4 e^{i(phi_{a_i}-phi_{b_i})} is 1 if {a_i} = {b_i} as multisets and 0 otherwise. If it is 1, then b_i = a_{pi(i)} for a permutation pi of 4 elements, without fixed points since a_i != b_i. All terms are >= 0, so
E Tr X^4 <= [(1+2w)/(1-kappa eta w)]^{4N} sum_{pi derangement} W_pi^N,
W_pi = 2^{-4} sum_{a in {0,1}^4} Tr prod_i G(a_i,a_{pi(i)}), G(a,b) = mu^{-1/2} Phi(|a><b|) mu^{-1/2} (one-qubit objects).
For eta -> 0, G(a,b) -> delta_ab 1, so W_pi -> 2^{-3} 2^{cycles(pi)} <= 1/2 (a derangement of 4 elements has at most 2 cycles). W_pi is continuous in eta, so W_pi < 1 for eta < eta*(n).
*Step 3, derivative.* Each nonzero entry of Phi(|a><b|) has a bounded logarithmic n-derivative, at most kappa' per qubit. For x != y, the terms of O_xy with different pairs (a,b) have uncorrelated phases. So
E Tr(O' D^{-1} O') <= (kappa' N)^2 (1+2w)^{2N}(1-kappa eta w)^{-N} W_2^N, W_2 = (1/4) sum_{a,b} Tr[Phi(|a><b|) mu^{-1} Phi(|b><a|)] -> 1/2 as eta -> 0.
Decrease eta* so that also W_2 < 1. For given eta < eta*, choose w > 0 so small that both bounds decay exponentially in N.
*Step 4.* By Markov's inequality, for large N there are phases with ||X|| <= 1/2 and Tr(O' D^{-1} O') <= 1. Then rho >= D/2 and, since 2/(x+y) <= (1/x+1/y)/2,
F <= Tr rho' rho^{-1} rho' <= 2 Tr rho' D^{-1} rho' = 2 F_cl(D) + 2 Tr O' D^{-1} O' <= 2K_{1/2,w} + 2.
(The mixed terms vanish because O' has zero diagonal.)
*Step 5.* The reduced states of psi have populations 1/2. Removing the coherences commutes with the channel, so by (M) F_i >= m'^2/(m(1-m)) >= 4m'^2 > 0. Hence R <= (2K_{1/2,w}+2)/(4Nm'^2). QED

NUMERICAL values of the threshold: eta* = 0.037, 0.13, 0.149, 0.162 for n = 0.05, 0.5, 1, 1000, i.e. lambda t > 3.3, 2.0, 1.9, 1.8. Whether pure states with R of order 1/N exist at every t > 0 is OPEN (t0 of Theorem 4 may shrink with N).

## 4. The families of states in [1], one by one
"R < 1" refers to a fixed time.

| family | N | result |
|---|---|---|
| GHZ, mixture with identity | >= 3 | R < 1 at late t for every n; gain >= 1 always. PROVED |
| thermal mixture | >= 3 | R < 1 at late t for every n, PROVED; gain < 1 for E, F, G, PROVED (computer-assisted). The sign of gain - 1 depends on the parameters: q = 0.75, mu = 3, beta = 0.5, N = 5 gives 1.0022 (NUMERICAL) |
| superposition of GHZ and all qubits in (0+1)/sqrt(2) | >= 3 | R < 1 near the GHZ point (continuity), PROVED |
| GHZ (Bell state) | 2 | R > 1 early and late, PROVED; no R < 1 found at any t, NUMERICAL |
| mixture with identity | 2 | R > 1 late, PROVED; around tau = 1 a small weight (separable) gives R down to 0.997, NUMERICAL |
| thermal mixture | 2 | R > 1 late, PROVED; at short t R down to 0.986 (n = 100, tau = 0.01, small q, separable, edge of the scanned range), NUMERICAL |
| superposition as above | 2 | R down to 0.997 near the product state, NUMERICAL |
| squeezed spin states | 2, 3, 4 | R down to 0.9985; e.g. N = 2, chi = 1/3, n = 3/2, tau = 3.2: 0.99904, NUMERICAL |

At beta = 0.5 the smallest R found is 0.9990 for squeezed states with N = 2 and 0.988 for the thermal mixture with N = 5, q = 0.75 (NUMERICAL).
A pure entangled two-qubit state whose reduced states have coherence can also lose: amplitudes proportional to (29, 50, -50, -100), n = 0.01, t = 1.3: R = 0.99505, concurrence 0.05 (NUMERICAL).
For GHZ with N -> infinity at the time of smallest R, R decreases to about 0.5205 (NUMERICAL; N up to 10^6 at n = 0.1).

## 5. Remarks
- **Energy shifts.** A Hamiltonian term that does not depend on temperature commutes with the map and changes nothing. A temperature-dependent shift of the level spacing (Lamb shift; left out in [1] and here) would add to the derivative of coherences. Diagonal states and the signs in Theorem 1 and Corollaries 2, 3 are unaffected (A can only grow). The bound (B) and everything that uses it (Theorem 6 and the entangled parts of Theorems 7 and 8), the constants in Theorem 9 and the numbers for B to G would have to be redone.
- **Comparison with other reduced states.** Some gains in [1] compare states with different reduced states; they are a different question. The same holds for [4]: two qubits under pure dephasing (loss of coherence without energy exchange), where with separate baths a product state with coherence gives the best value found over all times, compared with Bell states and random pure states.
- **Faster growth with N.** [3] finds F growing like N^2 for GHZ type states under certain random unitary channels. This does not touch the bounds here, since the relaxation map has full rank for n, t > 0.
- **Restricted measurements.** [6] shows that independent light modes can be worth more together than apart when only Gaussian measurements are allowed. F here allows all measurements, so (A) holds and any difference between F and F_prod comes from correlations in the state.

## 6. OPEN
- Exact infimum of R for given N; the constant lim N inf R (between 1 and C).
- Late-time criterion with coherent reduced states (needed for squeezed states).
- Bell-type two-qubit pure states: R >= 1 for all t?
- Pure states with R of order 1/N at every t > 0.
- For which parameters of the thermal mixture is the gain below 1?

## References
- [1] Nonequilibrium thermometry via an ensemble of initially correlated qubits. Phys. Rev. A (2026), doi 10.1103/bb24-kfrz. arXiv 2507.03471 (version 2 read).
- [2] Estimation of a generalized amplitude-damping channel. Phys. Rev. A 70, 012317 (2004) (cited from [1], not read).
- [3] Heisenberg-scaling precision of parameter estimation with uncorrelated non-unitary encoding. arXiv 2612.31149.
- [4] Two-qubit quantum probes for the temperature of an Ohmic environment. arXiv 1912.02442.
- [5] Versatile probe state preparation via generalized measurements for quantum sensing and thermometry. arXiv 2605.11942.
- [6] Gaussian Fisher Information Is Superadditive. arXiv 2610.02625.
