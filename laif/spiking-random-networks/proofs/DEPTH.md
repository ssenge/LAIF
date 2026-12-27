# Depth and width: proofs

Model and references as in the [README](../README.md).

## Conventions
beta=1, theta>0, u_0=0, s_t = +1 iff u_t > theta (ties have probability 0, since all thresholds below are > 0 and the drives are centred Gaussian).
Layer l has width n_l >= 1, weights into it i.i.d. N(0,1/n_{l-1}). Unrolling the recursion: with a = (a_1..a_T) the input of a neuron,
A_k = a_1+..+a_k, N_k = number of spikes up to time k (N_0=0): **s_k=+1 iff w.A_k > theta(1+N_{k-1})**. (*)
Networks x and y share the weights. nu_t = d_H(x_t,y_t)/n_0, nu = max_t nu_t. "Static": x_t=x, y_t=y.
delta_l = fraction of neurons of layer l whose spike trains differ at some t<=T (delta_0 is the same for the inputs).
Classifier f = argmax_i of the spike count; ties are broken by a rule depending on the set of maximizers, the same for x and y.
tau, sigma denote standard deviations. phi, Phi: standard normal. a_L := 2^{-L}.

## Results

**Theorem 1 (all widths, all inputs, all nu).** Let K = 1.3 T(T+1)/theta. For all widths n_0,...,n_L >= 1, all theta>0, T, L >= 1 and all (also time-varying) inputs,
  P[f(x) != f(y)] <= E[number of output neurons with differing trains] <= n_L K^{2-2^{1-L}} nu^{2^{-L}} <= n_L max(1,K)^2 nu^{2^{-L}}.
No condition on n or nu, no additive term, no log, and no growth of the constant with L.
For T=1: P <= n_L exp(-theta^2(1-2^{-L})) nu^{2^{-L}}, for every theta >= 0.

**Theorem 2 (static inputs, uniform in theta, all widths).** For every T and L there is C_L(T), free of theta, nu and all widths, with
  P[f(x) != f(y)] <= n_L C_L(T) nu^{2^{-L}} for all static x, y, all theta>0 and all widths n_0..n_L >= 1.
 Moreover, with K_1 = max(8,T(T+1)), eta_{L-1}=1/64, eta_{l-1} = (eta_l/(4T(T+1)))^2, L >= 2, n_* = min(n_1..n_{L-1}):
 (i) for 0 < theta <= eta_1: P[f(x)!=f(y)] <= n_L K_1^2 nu^{2^{-L}} + (L-1) exp(-eta_1 n_*/6).
 For L=1: P <= n_1 (T(T+1)/2) sqrt(nu) for all theta and n_0.

**Theorem 3 (lower bound, first-time-step spikes; explicit).** Let kappa = (sqrt2/pi) e^{-theta^2}. Any T, any inputs with first-step distance nu_1=nu>0. If
 n_l >= (16 ln(2L)/kappa^2) nu^{-2^{-l}} for 1<=l<=L-1, then for each neuron i of layer L
  P[s^{(L)}_{1,i}(x) != s^{(L)}_{1,i}(y)] >= (kappa^2/4) nu^{2^{-L}}.
 With equal widths n the hypothesis holds for ALL nu in [1/n,1] once n >= (16 ln(2L)/kappa^2)^2.
 For T=1, n_L=2, ties to class 1 (or to class 2): also P[f(x)!=f(y)] >= (kappa^2/8) nu^{2^{-L}}.

**Theorem 4 (lower bound, classifier, every T).** For all T, L, n_L>=2, theta>0 there are c, nu_0 > 0 and m_0, depending only on (T,L,theta,n_L), such that for n_0=..=n_{L-1}=n>=m_0, 1/n<=nu<=nu_0 and all static x,y at distance nu n: P[f(x)!=f(y)] >= c nu^{2^{-L}}.
 The same holds for the spike count of one output neuron.

**So the best exponent at depth L is exactly 2^{-L}:** for static inputs, equal widths n>=m_0, fixed T, theta, L and 1/n<=nu<=nu_0, P = Theta(nu^{2^{-L}}).

**Proposition 5 (widths matter for the lower bound).** Always P[f(x)!=f(y)] <= n_1 K sqrt(nu). Hence with the hidden widths fixed and n_0 -> infinity, nu -> 0, the exponent is at least 1/2 at every depth; 2^{-L} is seen only when the hidden widths grow (Theorem 3 gives sufficient growth).

**Proposition 6 (1/theta is real for time-varying inputs).** T=2, x_2=-x_1, y_1=x_1, y_2 = x_2 with nu n coordinates flipped: P[s_2(x)!=s_2(y)] >= 1-Phi(theta/sqrt(nu)). At theta=sqrt(nu) this is >= 0.158. So any bound g(theta) sqrt(nu) valid for all nu needs g(theta) >= 0.158/theta at theta = sqrt(nu), and the order 1/theta of Theorem 1 (L=1) cannot be improved for small theta.

## Proofs

### Lemma 1 (separation)
(X,Y) centred jointly Gaussian, Z=Y-X, tau=sd(Z), V_s=X+sZ, sigma_s=sd(V_s), c>0, sep_c = {exactly one of X,Y is > c}. Then
 (i) P(sep_c) <= tau/(2c); (ii) if sigma_s >= sigma_min>0 for all s in [0,1], P(sep_c) <= tau/(2 sigma_min); (iii) for theta>0, sum_{m>=1} P(sep_{theta m}) <= 1.3 tau/theta.
*Proof.* First let (X,Z) have a density p. Substituting x = c-sz,
 P(sep_c) = int |z| int_0^1 p(c-sz,z) ds dz = int_0^1 E[|Z| | V_s=c] p_{V_s}(c) ds.
Given V_s=c, Z has mean c Cov(Z,V_s)/sigma_s^2, of modulus <= c tau/sigma_s, and sd <= tau. With r=c/sigma_s the integrand is at most
 (tau/sigma_s) g(r), g(r) = (r+sqrt(2/pi)) e^{-r^2/2}/sqrt(2pi).
(i) tau g(r)/sigma_s = (tau/c) r g(r), and r g(r) <= (2/e + sqrt(2/pi) e^{-1/2})/sqrt(2pi) < 0.487.
(ii) g'(r)=0 iff r^2+sqrt(2/pi) r=1, r=0.677, g<=0.469.
(iii) g is unimodal, so with h=theta/sigma_s, sum_{m>=1} h g(hm) <= int_0^inf g + max_m h g(hm) <= 2/sqrt(2pi) + max_r r g(r) < 0.798+0.487 < 1.3 (h g(hm) <= hm g(hm)). Multiply by tau/theta, integrate over s.
Degenerate case: add eps(G,G') independent; X, Y have no atom at c>0, so the probabilities converge as eps->0 (for (iii) first for finite partial sums; for (ii) sigma_s only increases up to o(1), and tau changes by o(1)). QED

### Lemma 2 (one neuron)
Inputs a,b of width n, fraction delta of coordinates differing at some time. tau_k = |A_k-B_k|/sqrt n <= 2k sqrt(delta).
 (i) P[trains differ] <= K sqrt(delta), and <= K sqrt(nu) if only d_H(a_t,b_t) <= nu n for each t.
 (ii) If T=1, p(delta) := P[differ] = (1/pi) int_0^{2 arcsin sqrt(delta)} exp(-theta^2/(1+cos f)) df, and kappa sqrt(delta) <= p(delta) <= e^{-theta^2/2} sqrt(delta).
*Proof.* (i) At the first time k with different spikes N_{k-1}=m-1 is common, 1<=m<=k, so by (*) theta m separates w.A_k and w.B_k. Union over k and m and Lemma 1(iii): P <= sum_k 1.3 * 2k sqrt(delta)/theta = K sqrt(delta). If d_H(a_t,b_t)<=nu n, then |A_k-B_k| <= sum_{t<=k} 2 sqrt(nu n), the same tau_k bound with nu.
(ii) X,Y are standard with correlation rho=1-2delta = cos(2 arcsin sqrt delta). By d/dr P_r[X>c,Y>c] = exp(-c^2/(1+r))/(2pi sqrt(1-r^2)) (Plackett), P[X>c,Y<=c] = int_rho^1 of this; double it and put r=cos f. Upper: 1+cos f <= 2 and arcsin u <= (pi/2)u. Lower: p is increasing; for delta<=1/2, 1+cos f>=1, so p >= (2/pi) arcsin(sqrt delta) e^{-theta^2} >= (2/pi) e^{-theta^2} sqrt delta. In general p(delta) >= p(min(delta,1/2)) and min(delta,1/2) >= delta/2. QED

### Theorem 1
Given layer l-1, each neuron of layer l differs with probability <= K sqrt(delta_{l-1}) (its weights are independent of earlier layers). So e_l := E delta_l <= K E sqrt(delta_{l-1}) <= K sqrt(e_{l-1}) (Jensen), and e_1 <= K sqrt(nu). By induction e_l <= K^{2-2^{1-l}} nu^{2^{-l}}: exponent of K: 1+(2-2^{1-(l-1)})/2 = 2-2^{1-l}. If f differs, some output neuron differs; the expected number is n_L e_L. For T=1 use e^{-theta^2/2} for K. QED

### Theorem 2
*L=1.* w.A_k = kI, w.B_k = kI', (I,I') standard: theta m separates kI and kI' iff theta m/k separates I and I', probability <= sqrt(nu) by Lemma 2(ii). There are T(T+1)/2 pairs (k,m).
Now L>=2. T=1 is Theorem 1; let T>=2. Call a train frozen if constant in time, q_l = unfrozen fraction of layer l for x.
*Step 1 (freezing).* Given layer l-1, P[neuron of layer l unfrozen] <= T(T+1) sqrt(q_{l-1}) + 0.4 theta (q_0=0).
Compare its input a with the constant input a_1. On the constant input I=w.a_1 is N(0,1); I>theta gives all +1 (kI>theta k), I<=0 gives all -1; so it is unfrozen with probability <= P[0<I<=theta] <= 0.4 theta. The trains on a and on a_1 differ with probability at most sum_{k, m<=k} P[theta m separates kI and w.A_k]; tau_k <= 2k sqrt q; for q<=1/16 all sigma_s >= k-2k sqrt q >= k/2 and Lemma 1(ii) gives <= 2 sqrt q each, total T(T+1) sqrt q. For q>1/16, 1 < 4 sqrt q <= T(T+1) sqrt q.
*Step 2.* Let theta<=eta_1, G_l={q_l<=eta_l}. On G_{l-1} (always, if l=1) a neuron of layer l is unfrozen with probability <= eta_l/4 + 0.4 eta_1 <= eta_l/2 for l>=2 (eta_1<=eta_l/64), and <= 0.4eta_1 <= eta_1/2 for l=1. Chernoff (P[Bin >= 2mu] <= e^{-mu/3}, monotone in p, mu = eta_l n_l/2) gives failure <= exp(-eta_l n_l/6). Sum over l<=L-1: <= (L-1) exp(-eta_1 n_*/6).
*Step 3.* On G_{l-1}, q_{l-1}<=1/64: P[neuron of layer l differs] <= K_1 sqrt(delta_{l-1}). Indeed sd(w.A_k) >= k-2k/8 = 3k/4; if delta<=1/64, sigma_s >= 3k/4-2k/8 = k/2, so each of the T(T+1)/2 pairs costs <= 2 sqrt(delta); if delta>1/64, 1 <= 8 sqrt(delta). Let e'_l = E[delta_l 1(G_1..G_{l-1})]. Then e'_l <= K_1 E[sqrt(delta_{l-1}) 1(G_1..G_{l-1})] <= K_1 sqrt(e'_{l-1}), e'_1 <= K_1 sqrt(nu). As K_1>=1, e'_L <= K_1^2 nu^{2^{-L}}. On the complement bound the probability by 1; with Step 2 this is (i).
*Step 4 (all widths).* Induction on L; L=1 is done. The first l layers form a network of depth l, so E delta_l <= C_l nu^{2^{-l}} for l<L (apply the bounds to one neuron of layer l). For theta>eta_1 use Theorem 1 with K<=1.3T(T+1)/eta_1. Let theta<=eta_1 and nu>0.
(a) If some hidden layer l has n_l <= nu^{-2^{-L}}: when all trains of layer l agree, all later layers agree, so P[some output differs] <= n_l E delta_l <= C_l nu^{2^{-l}-2^{-L}} <= C_l nu^{2^{-L}}, since 2^{-l} >= 2*2^{-L}.
(b) Otherwise n_* > nu^{-2^{-L}}, and in (i) (L-1)exp(-eta_1 n_*/6) <= 6(L-1)/(e eta_1 n_*) <= (3L/eta_1) nu^{2^{-L}}.
So C_L = max(C_1,..,C_{L-1}, K_1^2+3L/eta_1, max(1,1.3T(T+1)/eta_1)^2) works. QED

### Theorem 3
First-step spikes depend only on first-step spikes of the previous layer, so they form a T=1 network; let delta_l be its fractions, p_l=p(delta_{l-1}). Claim: outside an event of probability <=1/2, p_l >= (kappa^2/2) nu^{2^{-l}} for l<=L. l=1: p_1>=kappa sqrt nu, kappa<=1. If it holds for l<L, then n_l p_l >= 8 ln(2L), and P[delta_l < p_l/2 | layer l-1] <= exp(-n_l p_l/8) <= 1/(2L); otherwise p_{l+1} >= kappa sqrt(p_l/2) >= kappa sqrt(kappa^2/4) nu^{2^{-l-1}}. Total failure <= (L-1)/(2L) < 1/2. So E p_L >= (kappa^2/4) nu^{2^{-L}}. Equal widths: nu^{-2^{-l}} <= nu^{-1/2} <= sqrt n.
Classifier, T=1, two outputs, ties to class 1: f=2 iff the output is (-,+). Given layer L-1 the two neurons are i.i.d.; let d=P[differ] (split equally, by exchangeability of X,Y), a=P[both -1], b=P[both +1], a+b=1-d. P[f(x)!=f(y)] = 2(P[f(x)=2]-P[f(x)=f(y)=2]) = 2((a+d/2)(b+d/2)-ab) = d(1-d)+d^2/2 = d(1-d/2) >= d/2. QED

### Theorem 4
Fix k<=T and one neuron with inputs a,b; vectors a_j:=A_j/sqrt n, b_j:=B_j/sqrt n (from here on), g standard Gaussian, X_j=<g,a_j>, Y_j=<g,b_j>. The neuron is silent up to time k on a iff X_j<=theta for all j<=k. |a_j|,|b_j|<=j<=T, |a_1|=1. Let J=J(k) be the smallest maximizer of |a_j| over j<=k, sigma=|a_J| in [1,T], d_j = fraction of coordinates with A_j!=B_j.

**Lemma 3.** Suppose <a_j,a_J> <= sigma^2-m for all j<=k, j!=J, with 0<m<=1, and sqrt(delta) <= m/(48T^4). Then P[silent up to k on exactly one of a,b] >= c_3 sqrt(d_J), c_3=c_3(T,theta,m)>0.
*Proof.* Let d_J>0, D=b_J-a_J, tau=|D|. Entries of A_J-B_J are even, so 2 sqrt(d_J) <= tau <= 2T sqrt(delta) <= 1/2. Write D = z_1 a_J/sigma + tau' e, e unit and orthogonal to a_J (tau'>=0; add a dummy coordinate if n=1), and g = G a_J/sigma + xi e + g'', independent parts. Put eta=theta m/(4T^2) and let S: |xi| in [eta/(4T), eta/(2T)] and xi has the sign of z_1 (positive if z_1=0); and |<g'',a_j>|, |<g'',b_j>| <= eta/2 for all j<=k. By Sidak's inequality P(S) >= [Phi(eta/2T)-Phi(eta/4T)] (P[|N|<=eta/(2T)])^{2T} =: c_S>0. On S the parts of X_j, Y_j orthogonal to a_J are <= T|xi|+eta/2 <= eta.
X_J = sigma G and Y_J = (sigma+z_1)G + tau' xi, with 1/2 <= sigma+z_1 = <b_J,a_J>/sigma <= T. So theta separates X_J, Y_J iff G lies between theta/sigma and (theta-tau' xi)/(sigma+z_1), an interval I of length
 len = (theta|z_1|+sigma tau'|xi|)/(sigma(sigma+z_1)) >= (eta/(4T)) (|z_1|+tau')/T^2 >= eta tau/(4T^3),
 len <= 2(theta+eta)tau <= 4 theta tau <= 8 theta T sqrt(delta) <= theta/(6T^3).
For G in I (then 0 <= G <= theta/sigma+len) and j!=J: X_j <= max(0,(theta/sigma+len)(sigma^2-m)/sigma)+eta <= theta - theta m/T^2 + T len + eta, and Y_j is at most this plus G|b_j-a_j| <= 2theta*2T sqrt(delta). Now eta = theta m/(4T^2) and T len+4 theta T sqrt(delta) <= 12 theta T^2 sqrt(delta) <= theta m/(4T^2). So X_j,Y_j <= theta for j!=J, and exactly one of the two trains is silent up to k. (If the max is 0 the bound eta+4 theta T sqrt(delta) <= theta/2 holds as well.) The density of G on I is >= phi(2theta), G independent of S: probability >= c_S phi(2theta) eta tau/(4T^3), and tau>=2 sqrt(d_J). QED

**Lemma 4 (margin).** If a fraction >= w of the coordinates of a is +1 at all times, then <a_j,a_J> <= sigma^2-w/2 for j!=J, and a neuron fed with a fires at all times with probability >= Q(w) := (1/2)(1-Phi((theta+s)/sqrt w)), s=sqrt(2 ln 4T).
*Proof.* <a_j,a_J> = (|a_j|^2+|a_J|^2-|a_j-a_J|^2)/2 <= sigma^2-w/2, as |a_j-a_J|^2 >= w(j-J)^2 >= w. Split g along the normalized indicator of those coordinates: X_j = G sqrt(w') j + R_j, w'>=w the exact fraction, R independent of G, sd(R_j)<=j. With probability >= 1-2T e^{-s^2/2} = 1/2, |R_j|<=sj for all j; if also G>(theta+s)/sqrt(w), X_j>theta j for all j, hence a spike at every time by (*). QED

*Proof of Theorem 4.* Let d_k^{(l)} be the fraction of neurons of layer l with N_k(x)!=N_k(y); this is d_k for layer l+1, since A_k = 2N_k-k. Claim: for l<=L-1, outside an event of probability <=1/2, simultaneously for all l: (1) fraction of all-+1 neurons for x >= w_l>0, (2) d_k^{(l)} >= c_l nu^{2^{-l}} for all k<=T, (3) delta_l <= eps, where w_l, c_l depend only on (T,theta,l) and eps is the smallest value of (m/(48T^4))^2 needed below (m=min(1,w_1/2,..,w_{L-1}/2)).
Layer 0 (static): a_j=j x/sqrt n, J(k)=k, <a_j,a_k>=jk<=k^2-1, margin 1, d_k=delta_0=nu>=c_0 nu with c_0=1, and nu<=nu_0<=eps.
Step l-1 -> l: P[all +1] >= Q(w_{l-1}) (l=1: P[I>theta]), so (1) with w_l half of this, failure exp(-c n). By Lemma 4 and Lemma 3, for each k, P[N_k differs] >= c_3 sqrt(d_{J(k)}^{(l-1)}) >= c_3 sqrt(c_{l-1}) nu^{2^{-l}}, so (2) with c_l half of this, failure <= T exp(-c n nu^{1/2}) <= T exp(-c sqrt n), using nu>=1/n. (3): Markov and Theorem 1, failure <= max(1,K)^2 nu_0^{2^{-l}}/eps. Choose nu_0 small, then m_0 large, so that the failures sum to <=1/2.
Output layer: on the good event let r be the class chosen when all counts are 0, i!=r another output. If all outputs except i are silent for x and y, and i is silent for exactly one of them, f differs (class r against class i). Given layer L-1 outputs are independent; each is silent for both with probability >= (P[|N|<=theta/T])^{2T} (Sidak), and i is silent for exactly one with probability >= c_3 sqrt(c_{L-1}) nu^{2^{-L}} (Lemma 3 with k=T). The product times 1/2 is the bound. The count statement is the factor for i alone. QED

### Propositions
*5.* If layer 1 has identical trains the outputs agree; union bound over n_1 neurons with Lemma 2(i). *6.* A_2=0, so s_2(x)=-1. w.B_2 = 2 w.(x_1 restricted to the flips) = 2 sqrt(nu) g with g standard, and N_1 is common, <=1: s_2(y)=+1 whenever 2 sqrt(nu) g > 2theta. QED

