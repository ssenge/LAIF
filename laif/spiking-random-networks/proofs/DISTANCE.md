# Distance to the nearest input with another label: proofs

Model and references as in the [README](../README.md). Write h_L(n) = n^{1/(1+2^{L-1})} (log n)^{-2^{L-1}/(1+2^{L-1})}.

## Conventions

- u_0=0, s_0=-1 (no reset before the first step), beta=1, sign(0)=+1, theta>0.
- Layer l has width n_l, n_0=n; weights into layer l are independent N(0,1/n_{l-1}). In [1], n_l=n for 1<=l<L.
- Static inputs: x_t=x for all t. The perturbed input y is static too.
- f = argmax over the n_L>=2 output neurons of the spike count N_T; ties go to the smallest index.
  Theorems 2 and 3 hold for any fixed tie rule. Theorem 1 holds for any fixed rule that depends on the two counts only: if p is in R_2 with both counts equal to k,
  the shift by (-kappa,+kappa) gives counts c_1<=k<=c_2, hence c_1<c_2 or the same tie, so the regions are still monotone in this direction and thick.
- D = D(x,W) = min{d_H(x,y): f(y)!=f(x)}, and D=infinity if f is constant. Dbar := min(D,n+1).
- The law of D is the same for every fixed x (w_{ji}x_i has the law of w_{ji}). So all results hold for each fixed x and for x uniform.
- No result below is conditioned on an event. A constant f counts as D=infinity; Theorem 3 shows this has vanishing probability. Spikes are
  +-1, so a silent layer still sends the vector -1 of full norm, and activity does not die out with depth.
- log is natural. H_T = 1+1/2+...+1/T. For a neuron, G_t = w.(z_1+...+z_t) is its cumulated input, N_t its spike count.
  "Train" means (s_1..s_T).

## Theorems

**Theorem 1 (L=1, two outputs, sharp).** Let I=(I_1,I_2) ~ N(0,Id_2) be the currents W x, c(u) = 0 for u<0 and
c(u) = min(T, floor(Tu/theta)) for u>=0. Let R_2={u: c(u_2)>c(u_1)}, R_1 its complement, and Delta(I) the Euclidean distance
from I to the region that does not contain it. Then

    D sqrt(log n / n) - Delta(I)/2 -> 0 in probability,

uniformly over all T>=1 and theta with theta/T <= B, for each fixed B. For fixed T, theta also E[Dbar] sqrt(log n/n) -> E[Delta(I)]/2.
Size of Delta, for all T, theta:
 (i) Delta <= |I_1|+|I_2|+theta/T;
 (ii) P(Delta <= eps) <= 4 eps/sqrt(2 pi) for all eps>0;
 (iii) if theta/T >= 1: P(Delta <= theta/(2T)) <= 2 P(N(0,1) >= theta/(2T)).
So for theta/T<=B the typical distance is (1+theta/T) sqrt(n/log n) up to constants, and for theta<=T the order does not depend on T and theta.
A bound on theta/T is needed: for T=1 and theta=3 sqrt(n) the label is constant with high probability and D=infinity.

**Theorem 1' (single neuron).** For the label "N_T changes", the same limit holds with Delta = dist(I_1, {theta m/T: 1<=m<=T}); for T=1,
D sqrt(log n/n) - |I_1-theta|/2 -> 0. For theta/T <= I_1 <= theta, Delta <= theta/(2T), so T matters for the count of one neuron.

**Theorem 2 (lower bound, any depth, explicit).** Let L>=1, n_L>=2, 1<=h<=n, H := h log(en/h), K := max(1, 0.74 T(T+1)H_T/theta),
q_0 := h/n, q_l := 2K sqrt(q_{l-1}), i.e. q_l = (2K)^{2-2^{1-l}} (h/n)^{2^{-l}}. If n_l >= 6 sqrt(nh) log(en/h) for 1<=l<L, then

    P(D <= h) <= 2 n_L T H_T lambda/theta + L e^{-H},   lambda = 2T sqrt( 2 q_{L-1} (2H + log(2 n_L T)) ).

For fixed L,T,theta,n_L and hidden widths n: P(D <= eps h_L(n)) <= C eps^{1/2+2^{-L}} + o(1) for each eps in (0,1].

**Theorem 3 (upper bound, L>=2).** Fix L>=2, T, theta>0, n_L>=2. There are c,C>0 depending only on these such that for all
integers h with C<=h<=cn and hidden widths n_l >= C sqrt(nh) log(en/h) (1<=l<L), with
Lambda := c (h/n)^{2^{-L}} sqrt(h log(n/h)):

    if Lambda >= C:  P(D > h) <= C e^{-c Lambda^2} + C e^{-c h log(n/h)}.

**Corollary 4.** Fixed L>=1, T, theta, n_L=2, hidden widths n (any number n_L>=2 of classes if L>=2). Then for every eta>0 there are 0<a<b with
P(a h_L(n) <= D <= b h_L(n)) >= 1-eta for all large n, and a h_L(n) <= E[Dbar] <= b h_L(n) for some constants a,b and all large n.

## Why this exponent
A pair at distance h has output increments of size (h/n)^{2^{-L}}, because each spiking layer takes a square root. The h-ball has e^{h log n} points whose increments are, up to constants, as spread as independent ones. So the largest increment is
(h/n)^{2^{-L}} sqrt(h log n), and h_L makes it of order 1. For smooth activations increments stay of size sqrt(h/n) at every depth, so the same count gives sqrt(n/log n) (heuristic, not proved here).


## Proofs

### Lemma 1 (counts)
s_t=1 iff G_t >= theta(N_{t-1}+1). For a static input with current I: N_t=0 if I<0, else N_t=min(t, floor(tI/theta)).

*Proof.* Summing the recursion, u_t = G_t - theta N_{t-1}; s_t=1 iff u_t>=theta. Static: G_t=tI. If I<0 no spike occurs. If I>=theta,
induction gives a spike at each step. If 0<=I<theta, floor(tI/theta) grows by at most 1 per step, and if N_{t-1}=floor((t-1)I/theta), then
s_t=1 iff tI/theta >= N_{t-1}+1, so N_t=floor(tI/theta). QED

Consequence: if 1[G_t>=theta m] = 1[G'_t>=theta m] for all 1<=m<=t<=T, two neurons have the same train (induction on t).

### Lemma 2 (crossing)
Let (G,G') be centred jointly Gaussian (any rank), a>0, tau^2=E(G-G')^2. Then P(exactly one of G,G' is >= a) <= c_0 tau/a,
c_0=(2/pi)(3/e)^{3/2} < 0.74.

*Proof.* Write G=<A,xi>, G'=<B,xi> with A,B in R^2 and xi standard Gaussian in R^2 (possible: the span of G,G' has dimension <=2). Then
|A-B|=tau. Write xi=rho e with e uniform on the circle and P(rho>=r)=e^{-r^2/2}, independent. Given e, with g=<A,e>, g'=<B,e>,
P(G>=a|e)=F(g), where F(g)=exp(-a^2/(2g^2)) for g>0 and 0 for g<=0. Both events have the form {rho>=const}, so they are nested, and
the conditional probability is |F(g)-F(g')|. F is C^1 on R and F'(g)=a^2 g^{-3} e^{-a^2/2g^2} = (1/a) v^3 e^{-v^2/2} with v=a/g, at most
(1/a)(3/e)^{3/2} (maximum at v^2=3). So the conditional probability is at most (3/e)^{3/2}|g-g'|/a, and E|<A-B,e>|=(2/pi)tau. QED

No lower bound on the variances and no logarithm: this is what keeps the exponents exact through the layers.

### Lemma 3 (one layer)
For z=(z_1..z_T) in ({-1,1}^m)^T put A_t=z_1+...+z_t. For two sequences z,z' let delta be the fraction of coordinates j at which
(z_{t,j})_t != (z'_{t,j})_t. A neuron with weights N(0,1/m) has different trains on z,z' with probability at most K sqrt(delta).

*Proof.* |A_t-A'_t|^2 <= (2t)^2 delta m, so tau_t=sd(G_t-G'_t)<=2t sqrt(delta). By the consequence of Lemma 1 and Lemma 2 the probability is at
most sum_{t<=T} sum_{m<=t} 0.74*2t sqrt(delta)/(theta m) <= (1.48/theta) sqrt(delta) H_T T(T+1)/2 <= K sqrt(delta). QED

### Proof of Theorem 2
B := {y: d_H(x,y)<=h}, |B| <= (en/h)^h = e^H. Let delta_l(y) be the fraction of neurons of layer l whose trains on x and y differ;
delta_0(y)<=q_0 (static input: one coordinate differs at all times or at none).

*Hidden layers.* Claim: with probability >=1-(L-1)e^{-H}, delta_l(y)<=q_l for all y in B, l<L. Suppose it holds for l-1 and condition on layers <l.
The neurons of layer l are independent, and each has differing trains with probability <= p' := K sqrt(q_{l-1}) = q_l/2. If q_l>=1 nothing is to show.
Otherwise Chernoff (P(Bin(N,p)>=2Np')<=e^{-Np'/3} for p<=p') gives P(delta_l(y)>q_l)<=e^{-n_l q_l/6}. As K>=1 and q_{l-1}>=h/n (induction),
q_l>=2 sqrt(h/n), so n_l q_l/6 >= 2 sqrt(nh) log(en/h) sqrt(h/n) = 2H. A union over B leaves e^{-H}.

*Output.* Condition on hidden layers in this event. For output neuron i, G_t^i(y)-G_t^i(x) is centred Gaussian with sd <= 2T sqrt(q_{L-1}).
The probability that |G_t^i(y)-G_t^i(x)|>=lambda for some y in B, i, t is at most
e^H n_L T * 2 exp(-lambda^2/(8T^2 q_{L-1})) = e^{-H}. Off this event, f(y)!=f(x) for some y in B needs a differing output train, hence
|G_t^i(x)-theta m|<=lambda for some i and m<=t. For a centred Gaussian G of any variance (also 0) and b>0, P(|G-b|<=lambda)<=2 lambda/b:
trivial if lambda>=b/2; otherwise the density on [b/2,3b/2] is at most sup_s exp(-b^2/(8s^2))/(s sqrt(2 pi)) = 2/(b sqrt(2 pi e)) < 0.49/b, and variance 0
gives probability 0. Summing over i,t,m: 2 n_L T H_T lambda/theta. Total error: (L-1)e^{-H}+e^{-H}.

*Order.* Fixed parameters, widths n, h=eps h_L(n)>=1 (if <1, P(D<=h)=0). The width condition holds for large n if L>=2, since h_L<=n^{1/3}.
H<=2h log n for n>=3, q_{L-1}<=C(h/n)^{2^{1-L}}, and log(2n_L T)<=C H, so
lambda<=C (h/n)^{2^{-L}} sqrt(h log n) = C h^{1/2+2^{-L}} n^{-2^{-L}} sqrt(log n) = C eps^{1/2+2^{-L}}, by the definition of h_L:
1/(1/2+2^{-L})=2^L/(1+2^{L-1}) turns n^{2^{-L}} into n^{1/(1+2^{L-1})} and (log n)^{-1/2} into (log n)^{-2^{L-1}/(1+2^{L-1})}. e^{-H}<=1/(en)->0. QED

### Lemma 4 (vector form of Sudakov's bound)
Let 0<s<=2S, d>=1, P a set of M points, (V(y))_{y in P} jointly Gaussian and centred in R^d with Cov(V(y)-V(y'))>=s^2 Id (y!=y') and Cov(V(y))<=S^2 Id
(Loewner order). There are rho_0,c,C>0 depending only on d and S/s such that for M>=C and every fixed u with |u|<=rho:=rho_0 s sqrt(log M), with probability
>=1-C M^{-c} some y in P has |V(y)-u|<=rho/(2 sqrt d).

*Proof.* Classical inputs. Sudakov: m>=2 centred Gaussians with pairwise L2 distances >=s have E max>=c_1 s sqrt(log m), absolute c_1 in (0,1].
Borell-TIS: P(max<E max-lambda)<=exp(-lambda^2/2S^2) if the variances are <=S^2.
Fix k (below), kappa=1/(4k), m=ceil(M^kappa)>=2, a=c_1 s sqrt(log m)/2, R=3S sqrt(d log m); a<=R as s<=2S. V has the law of k^{-1/2} sum_{i<=k}V^{(i)} with independent
copies V^{(i)} of V. We choose P=P_0 > P_1 > ... > P_k (nested), unit vectors lambda_i (depending on copies <i) and vectors v_i.

Stage i: condition on the earlier copies. Split P_{i-1} into floor(|P_{i-1}|/m) disjoint groups of size m (rest unused). A group is good if some y in it has
<lambda_i,V^{(i)}(y)>>=a and all its y have |V^{(i)}(y)|<=R. The scalars <lambda_i,V^{(i)}(y)> have pairwise distances >=s and variance <=S^2, so
P(bad) <= m^{-c_2}+2d m^{-3.5}=:beta, c_2=c_1^2 s^2/(8S^2) (a coordinate exceeds 3S sqrt(log m) with probability <=2m^{-4.5}). By Markov, at least half
the groups are good with probability >=1-2beta. Then >=|P_{i-1}|/(4m) points y have <lambda_i,V^{(i)}(y)>>=a and |V^{(i)}(y)|<=R. Cover the R-ball by
N_0 sets of diameter <=eta, where eta=R^2/(ak); N_0 depends only on d,S/s,k as R/a does. One set holds >=|P_{i-1}|/(4mN_0) of
these points; call them P_i and let v_i be the value at one of them: <lambda_i,v_i>>=a, |v_i|<=R, |V^{(i)}(y)-v_i|<=eta on P_i.
All stages can run: |P_i|>=M/(4mN_0)^k>=M^{1/2}>=m for M>=C, as m^k<=2^k M^{1/4}.

Steering: U_i=k^{-1/2}(v_1+...+v_i), lambda_i=(u-U_{i-1})/|u-U_{i-1}| (any unit vector if this is 0/0), e_i=|u-U_i|, E:=R^2/(a sqrt k). Then
e_i^2<=e_{i-1}^2-2e_{i-1}a/sqrt k+R^2/k. If e_{i-1}>=E, then R^2/k<=e_{i-1}a/sqrt k, so e_i^2<=e_{i-1}^2-e_{i-1}a/sqrt k and e_i<=e_{i-1}-a/(2 sqrt k). If e_{i-1}<E, then
e_i<=E+R/sqrt k<=2E as a<=R. So if |u|<=a sqrt k/2, then e_k<=2E: if e_{i-1}>=E at all stages, e_k<=0; otherwise e is below E at some stage, <=2E after it, and from
then on either decreases or stays <=2E.
For y in P_k: |V(y)-u|<=e_k+k*eta/sqrt k<=3E.

Constants: k log m>=(log M)/4, so a sqrt k/2=c_1 s sqrt(k log m)/4>=rho:=(c_1/8)s sqrt(log M). For M>=C, log m<=(log M)/(2k), so
E=18 d S^2 sqrt(log m)/(c_1 s sqrt k)<=13 d S^2 sqrt(log M)/(c_1 s k). With k=ceil(700 d^{3/2}S^2/(c_1 s)^2), 3E<=rho/(2 sqrt d). The total failure is
<=2k beta<=C M^{-c}. QED

### Lemma 5 (packing)
For 1<=h<=n/8 there is a set P of points at distance exactly h from x, with pairwise distances in [h,2h] and log|P|>=(h/2)log(n/(4h)).

*Proof.* Flip h-sets S. For fixed S and uniform S', P(|S cap S'|>=j)<=binom(h,j)(h/n)^j<=2^h(h/n)^j; with j=ceil(h/2) this is <=(4h/n)^{h/2} (as h/n<1 and j>=h/2). A greedy choice gives
>=(n/4h)^{h/2} sets with pairwise |S cap S'|<h/2 (so <=h/2), and the distance is 2(h-|S cap S'|) in [h,2h]. QED

### Lemma 6 (hidden layers separate points at the same rate)
Fix L,T,theta. For layer l and input y let A_j(y) in Z^T be the vector of cumulated spikes z_{1,j}+...+z_{t,j}, t<=T, of neuron j, and
Gamma^l(y,y')=(1/n_l)sum_j (A_j(y')-A_j(y))(A_j(y')-A_j(y))^T, Sigma^l(y)=(1/n_l)sum_j A_j(y)A_j(y)^T. Put r_l:=(h/n)^{2^{-l-1}}, so r_l^2=r_{l-1}. There are
c,C,a_l,b_l,sigma_l>0 (depending on L,T,theta) such that for C<=h<=cn and n_l>=C sqrt(nh)log(en/h), with probability >=1-C e^{-h log(en/h)}, for all 1<=l<L and all y!=y' in Q:=P u {x}:

    a_l r_l^2 Id <= Gamma^l(y,y') <= b_l r_l^2 Id,   Sigma^l(y) >= sigma_l Id.

*Proof.* Constants c_i>0 depend on L,T,theta only. |A_j|^2<=T^3. |Q|^2<=4e^{2H}, H=h log(en/h).

*Upper bound.* By Lemma 3 and Chernoff as in Theorem 2, now for all pairs of Q (start delta_0<=2h/n; union over <=4e^{2H} pairs), delta_l(y,y')<=C r_l^2, failure <=C e^{-H} if the
width constant is large. Each |A_j(y')-A_j(y)|^2<=4T^3, so tr Gamma^l<=4T^3 delta_l.

*Layer 1, Sigma and lower bound.* Neuron j has currents I=w.y, I'=w.y' ~N(0,1). S=(I+I')/2 and D=(I'-I)/2 are independent (equal variances) with Var D=nu:=d_H(y,y')/n in [h/n,2h/n], Var S=1-nu.
For r=1..T put e_r=(1[r divides t])_{t<=T}. These are linearly independent (triangular). *Claim:* if I<theta/r<=I' and both lie within theta/T^2 (open interval) of theta/r, then
A(y')-A(y)=2e_r. Indeed floor(tI/theta) jumps only at theta m/t; a fraction m/t!=1/r with t<=T, r<=T differs from 1/r by >=1/T^2; and theta/r is a jump, by 1, exactly for t divisible by r.
The cap min(t,.) changes nothing for values <=1 of I/theta; for r=1 and I'/theta in [1,1+1/T^2), N_t=t while N_t(y)=t-1, difference 1.
The event {D in [sqrt nu,2 sqrt nu], |S-theta/r|<sqrt nu} implies I<theta/r<=I' within 3 sqrt nu, so for 3 sqrt nu<theta/T^2 the pattern 2e_r has probability >=c_1 sqrt nu.
By Chernoff at least half the expected number of neurons shows it, up to failure e^{-c_2 n_1 sqrt(h/n)}<=e^{-3H}; union over pairs and r. So
Gamma^1>=2c_1 sqrt(h/n) sum_r e_r e_r^T>=a_1 r_1^2 Id.
Sigma^1: for each r, currents just below and just above theta/r (within theta/(2T^2)) have probability >=c_3 each and constant vectors A, differing by 2e_r. For a unit vector v,
E<v,A>^2>=c_3(alpha^2+(alpha+2<v,e_r>)^2)>=2c_3<v,e_r>^2, and max_r<v,e_r>^2>=c_4. By Hoeffding for the T^2 bounded entries (deviation c_3c_4/T, failure e^{-c_5 n_1}, and
n_1>=C sqrt(nh) log(en/h) >= C H since h<=n), Sigma^1(y)>=sigma_1 Id on Q.

*Layer l>=2.* Condition on layers <l in the event for l-1. Write Gamma=Gamma^{l-1}(y,y'), r=r_{l-1}; a,b,sigma are the constants of layer l-1. A neuron of layer l has G=(G_t)_t~N(0,Sigma^{l-1}(y)) on y
and G' on y'. Put D=G'-G~N(0,Gamma), S=(G+G')/2. Then
 Cov(S,D)=(Sigma^{l-1}(y')-Sigma^{l-1}(y)+X-X^T)/2 with X=(1/n_{l-1})sum_j A_j(y)A_j(y')^T. Only neurons j with A_j(y)!=A_j(y') contribute; for them the entries of A_j(y')A_j(y')^T-A_j(y)A_j(y)^T
 are at most 2T^2 and those of A_j(y)A_j(y')^T-A_j(y')A_j(y)^T at most 2T^2 in modulus, so the entries of Cov(S,D) are at most 2T^2 delta_{l-1}; delta_{l-1}<=tr Gamma/4<=C r^2, because each differing j has a nonzero even entry;
 Cov S=(Sigma^{l-1}(y)+Sigma^{l-1}(y'))/2-Gamma/4>=(sigma-b r^2/4)Id.
Given D, S is Gaussian with mean Cov(S,D)Gamma^{-1}D, of norm <=C|D| since Gamma>=a r^2 Id, and covariance Cov S-Cov(S,D)Gamma^{-1}Cov(D,S)>=(sigma-C r^2)Id. For r<=r*(L,T,theta)
(true for h<=cn) it is between (sigma/2)Id and T^3 Id. So on |D|<=C r the conditional density of S is >=c_6 on the box of radius 2 theta around 0.
Fix t_0<=T and g* with g*_t=0 (t<t_0), theta (t=t_0), 3theta/2 (t>t_0). *Claim:* if G and G' are within theta/4 of g* in max norm and G_{t_0}<theta<=G'_{t_0}, then A(y')-A(y)=2e, e the t_0-th unit
vector. Indeed no spike before t_0; at t_0 only y' spikes; at t_0+1 (if <=T) G>=5theta/4>=theta gives y a spike while G'<=7theta/4<2theta gives y' none; later both counts are 1 and potentials stay
<2theta. So the counts differ (by 1) only at t_0.
The event {D_{t_0}/r in [1,2], |D_t|/r<=1 for t!=t_0} has probability >=c_7, since D/r has covariance between a Id and b Id. Given it, {|S_{t_0}-theta|<=r/4, |S_t-g*_t|<=theta/8 for t!=t_0} has
probability >=c_8 r. For r<=theta/16 both together imply the claim's hypotheses. So pattern 2e has probability >=c_9 r for each t_0. Chernoff and the union
over pairs (n_l r>=n_l sqrt(h/n)>=C H) give Gamma^l>=2c_9 r Id=a_l r_l^2 Id.
Sigma^l: near g*, G_{t_0} in [theta-theta/4,theta-theta/8] or in [theta+theta/8,theta+theta/4] each has probability >=c_10, with vectors A differing by 2e; as before
E<v,A>^2>=2c_10 max_t v_t^2>=2c_10/T, and Hoeffding finishes. QED

### Proof of Theorem 3
Take P from Lemma 5 and the event of Lemma 6, and condition on the hidden layers (l=L-1>=1). For output neuron i let V^i(y)=G^i(y)-G^i(x) in R^T. The V^i are independent over i,
Cov(V^i(y)-V^i(y'))=Gamma^{L-1}(y',y), Cov V^i(y)=Gamma^{L-1}(x,y). So V=(V^i)_i in R^d, d=n_L T, satisfies Lemma 4 with s^2=a_{L-1}r_{L-1}^2, S^2=b_{L-1}r_{L-1}^2 (S/s fixed, s<=2S) and
r_{L-1}=(h/n)^{2^{-L}}. As log|P|>=(h/2)log(n/4h), rho>=2 sqrt(d) Lambda for a suitable c in the definition of Lambda (shrinking rho is allowed, by decreasing c_1 in the proof of Lemma 4; take equality).
Let i_1:=f(x) and i_2!=i_1 (determined by x and the output weights). Apply Lemma 4 for each of the n_L possible i_2 to the target u with coordinates +rho/sqrt d for all times of neuron i_2 and -rho/sqrt d for all other
coordinates. With probability >=1-C|P|^{-c} there are y's with V^{i_2}_t(y)>=rho/(2 sqrt d)=Lambda and V^i_t(y)<=-Lambda for i!=i_2, all t. By the bound on the variance, |G_t^i(x)|<=Lambda/2 for all i,t outside
probability 2 n_L T exp(-Lambda^2/(8T^2)). If Lambda>=2theta, then on y neuron i_2 has G_1>=Lambda/2>=theta and spikes at least once, and every other neuron has G_t<=-Lambda/2<theta for all t and is silent. So f(y)=i_2!=f(x)
for any tie rule, and d_H(x,y)=h. QED

### Proof of Theorem 1
Let g_i in R^2 be sqrt n x_i times column i of W; the g_i are i.i.d. N(0,Id). I=n^{-1/2}sum g_i, and flipping S moves the currents to I-(2/sqrt n)sum_S g_i. By Lemma 1 the label is determined by the currents through R_1,R_2.
Put ell=sqrt(n/log n).

*(A) No faster than Delta/2.* Fix eps in (0,1/4), A<infinity. For |S|=h, h^{-1/2}sum_S g_i is standard Gaussian in R^2, so its norm exceeds v with probability e^{-v^2/2}. With v^2=2(1+eps)^2 h log(en/h) and
binom(n,h)<=(en/h)^h, the probability that some S, 1<=|S|=h<=A ell, has |sum_S g_i|>(1+eps)h sqrt(2 log(en/h)) is at most sum_h exp(-2eps h log(en/h))<=n^{-2eps}(1+o(1)) (h log(en/h) is increasing in h and >=h for h<=n) -> 0.
Off this event, a shift by S has length <=2(1+eps)(h/sqrt n)sqrt(2 log(en/h)). For eps ell<=h<=A ell, 2 log(en/h)=(1+o(1))log n and this is <=2(1+2eps)h/ell for large n. For h<eps ell it is <=2(1+eps)eps sqrt(2 log(en)/log n)<=4eps.
D=|S| needs a shift >=Delta, so D/ell>=min(A, Delta/(2(1+2eps))) if Delta>4eps; if Delta<=4eps, D/ell>=0>=Delta/2-2eps.

*(B) No slower.* Fix a unit vector v and eps in (0,1/4). J_v={i: <g_i,v>>=(1-eps)sqrt(log n)}. |J_v| is binomial with mean >=c n^{1-(1-eps)^2/2}/sqrt(log n)>=c n^{1/2+eps/2}/sqrt(log n), so |J_v|>=A ell with probability ->1.
Let S be the first h indices of J_v. Given J_v, the <g_i,v>, i in S, are i.i.d. Gaussians conditioned to be >=(1-eps)sqrt(log n), with mean (1-eps)sqrt(log n)+O(1/sqrt(log n)) and variance <=1, and the perpendicular components are i.i.d. N(0,1). So for
h=ceil(b ell), b>0 fixed, (2/sqrt n)sum_S g_i -> 2(1-eps)b v in probability. This holds jointly for a finite set of pairs (v,b).

*Combination.* Both regions are thick. R_2={u_2>=psi(u_1)} with psi nondecreasing, psi(u)=theta(c(u)+1)/T if c(u)<T (c(u) as in the theorem) and +infinity if c(u)=T. So p in R_2 implies p+(-kappa,kappa)+[-kappa,kappa]^2 in R_2, and p in R_1
implies p+(kappa,-kappa)+[-kappa,kappa]^2 in R_1. So for each kappa>0 there is z with |z-I|<=Delta+3kappa whose kappa-ball lies in the opposite region (p in that region within Delta+kappa, then the shift of length sqrt2 kappa).
Fix A'. If |I|<=A' and theta/T<=B, then |z-I|<=2A'+B+3kappa by (i). By (B) with a finite net of (v,b) (depending on kappa,eps,A',B only), with probability ->1 some S with |S|<=ell |z-I|/(2(1-eps))+kappa ell moves I to within kappa of z.
So D/ell<=(Delta+3kappa)/(2(1-eps))+kappa. Let n->infinity, then kappa,eps->0 and A,A'->infinity. The good events do not depend on T,theta, so the convergence is uniform.

*Mean.* Fix T,theta. For 4 theta/T+1<=K<=log n and h=ceil(K ell), consider indices with g_i in a quadrant (-g_{i1}, g_{i2} both >=sqrt(log n)/4): each has probability >=c n^{-1/16}/log n, so by Chernoff there are >=n^{0.9}>=h of them outside
probability e^{-n^{0.8}} for large n; the same holds for the other quadrants. Flipping h of them shifts I by >=K/2 in both coordinates with chosen signs. If |I_1|,|I_2|<=K/4 one reaches currents with one coordinate <=-K/4<0 and the other >=K/4>=theta/T: counts 0 and >=1, in either order.
So P(D>h)<=4e^{-K^2/32}+4e^{-n^{0.8}}. At K=log n this is o(1/n^2), so Dbar/ell is uniformly integrable (Dbar<=n+1), and convergence in probability gives convergence of the means (E Delta<infinity by (i)).

*Size of Delta.* (i) R_2 contains {u_1<theta/T, theta/T<=u_2} and R_1 contains its mirror image {u_1>=theta/T, u_2<theta/T}. From R_1 move u_1 down to theta/T if it is larger (cost <=|I_1|), and u_2 up to theta/T if it is smaller (cost <=|I_2|+theta/T);
the closure suffices for a distance. From R_2 by symmetry.
(ii) Delta<=eps implies, for each eps'>eps, psi(I_1-eps')-eps'<=I_2<=psi(I_1+eps')+eps' (monotone psi). With F=Phi(psi(.)), nondecreasing with values in [0,1], and phi<=1/sqrt(2pi), the
probability is at most 2eps'/sqrt(2pi)+(1/sqrt(2pi)) int(F(u+eps')-F(u-eps'))du<=4eps'/sqrt(2pi), since the integral is 2eps' times the total variation of F, at most 2eps'. Let eps'->eps.
(iii) If I_1,I_2<theta/(2T), both counts are 0 and I is in R_1; R_2 needs u_2>=theta/T, so Delta>theta/(2T). QED

*Theorem 1'.* The same proof in R^1; the regions are intervals between thresholds, and those of positive length are thick. (B) uses the two directions +-1. QED

*(T, theta growing)* (iii) and (i) give the order theta/T of Delta for large theta/T. The limit statement for D is proved for bounded theta/T only.

### Proof of Corollary 4
L=1, n_L=2: Theorem 1 with (i),(ii). L>=2: put h=ceil(K h_L(n)), 1<=K<=log^2 n. Then log(n/h)>=c log n and Lambda>=c K^{1/2+2^{-L}} by the computation at the end of Theorem 2; widths n meet the width condition for large n as sqrt(nh)log n<=n^{2/3+o(1)}. So for K>=K_0
P(D>K h_L)<=C e^{-cK}+C e^{-c h_L}. This and Theorem 2 give tightness on both sides. Mean: E Dbar<=C h_L+h_L sum_{K>=K_0}^{log^2 n}(C e^{-cK}+C e^{-c h_L})+(n+1)(C e^{-c log^2 n}+C e^{-c h_L})=O(h_L).
Lower: E Dbar>=eps h_L P(D>eps h_L)>=eps h_L/2 for small fixed eps and large n. QED

