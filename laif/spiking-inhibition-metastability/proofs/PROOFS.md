# Metastability of the binary spiking model with inhibitory neurons

## 0. Model

N neurons, N_E excitatory and N_I = N - N_E inhibitory, N_E/N → p ∈ (0,1), q = 1-p. Fixed real a, b > 0 and leak rate γ > 0. Weights w_{i→j} = a if i is excitatory, -b if i is inhibitory, for all j ≠ i. Activation φ(u) = 1_{u>0}, total leakage at rate γ. This is the total-leakage model of the survey 2607.05652 (Section 3.3, generator (7)) with the activation and complete interaction of its Section 4.1, and with some weights negative. The survey writes (7) on R_+^I because its Section 4 models are excitatory; here the same generator acts on R^I, with no floor at 0. The scale of the weights does not matter for this φ, so a/N, -b/N gives the same process.

In detail: neuron i has a spike clock (rate 1) and a leak clock (rate γ), all independent. At a leak ring U_i := 0. At a spike ring with U_i > 0: U_i := 0 and U_j := U_j + w_i for j ≠ i. A spike ring with U_i ≤ 0 does nothing. A neuron is *active* if U_i > 0. *Dead* = no active neuron; this is absorbing for the spiking activity. τ = first time the system is dead.

**Common signal.** Let S(t) be the sum of w_i over all spikes up to t (plus a constant), and let H_i be the value of S just after the last reset of i (a leak ring, or a spike of i). Then

 (0.1) U_i(t) = S(t) - H_i(t), and i is active iff H_i(t) < S(t).

The initial potentials are encoded by H_i(0) = S(0) - U_i(0). So the system is one signal S and N reference levels. Dead means S ≤ min H.

Notation: v0 = ap - bq, r = 1/(1+γ), ℓ = (4/γ) log N. C, c > 0 are constants that depend only on (p, a, b, γ) and may change from line to line; "N large" is N ≥ N_0(p,a,b,γ, N_E/N → p).

For v0 > 0 let κ = v0/(16a) and θ = κ v0/(32(1+γ)), and

 D = { U : #{i : U_i < θN} ≤ κN }, 𝒢 = { U : #{i : U_i ≤ 0} ≤ 2κN } ⊃ D.

States in 𝒢 are not dead, as 2κ ≤ 1/8.

## 1. Results

**Theorem 1 (P.1 with inhibition).** Let ap > bq, and γ > 0 arbitrary. There are c, C > 0 with, for N large,

 sup_{x ∈ D} sup_{t ≥ 0} | P_x(τ > t E_x τ) - e^{-t} | ≤ C e^{-cN}, E_x τ ≥ e^{cN} for x ∈ D, sup_{x,y ∈ D} | E_x τ / E_y τ - 1 | ≤ C e^{-cN}.

From every initial state the process has hit D or is dead by time N^4, except with probability e^{-N}.

**Theorem 2 (sharp threshold, start with every neuron active).** Let U_i(0) = u > 0 for all i, u fixed. Let W be the random walk with steps +a (probability p) and -b (probability q), and ρ(u) = P(W_n ≤ -u for some n).
(a) If ap ≤ bq, then τ → 0 in probability; more precisely Nτ converges in law to the a.s. finite first time at which a compound Poisson process with jumps +a at rate p and -b at rate q is ≤ -u.
(b) If ap > bq, then 0 < ρ(u) ≤ e^{-λu} for some λ > 0, and with T_N = E_x τ, x ∈ D: P_u(τ > t T_N) → (1-ρ(u)) e^{-t} for every t > 0, and E_u τ / T_N → 1-ρ(u). If u = u_N → ∞, then τ/E_u τ → Exp(1).

So, for starts with equal fixed potentials, the critical inhibitory fraction is q* = a/(a+b), for every γ. For b = a: ρ(u) = (q/p)^{⌈u/a⌉}. With 20% inhibitory neurons and such a start, extinction takes exponentially long with probability bounded away from 0 if b < 4a, and τ → 0 in probability if b ≥ 4a.

**Theorem 3 (growth rate).** Let ap > bq. For x ∈ D

 0 < c ≤ liminf (1/N) log E_x τ ≤ limsup (1/N) log E_x τ ≤ J,

 J = min { p K(e) + q K(f) : 0 ≤ e, f ≤ 1, a p e ≤ b q f } = max_{s ≥ 0} [ -p log(1-r+r e^{-as}) - q log(1-r+r e^{bs}) ],

K(x) = x log(x/r) + (1-x) log((1-x)/(1-r)). Moreover J < p log((1+γ)/γ), and J ~ v0²/(2γ(a²p + b²q)) as v0 → 0 with a, b, γ fixed.

For the purely excitatory model (q = 0) the exponent is exactly log((1+γ)/γ) (Section 7). So a positive inhibitory fraction makes the lifetime exponentially shorter, and the exponent vanishes at the threshold.

## 2. Comparison with a compound Poisson process

Let Z be a compound Poisson process with jumps +a at rate N_E - 4κN and -b at rate N_I. Since a·4κ = v0/4, its drift is at least (5/8)v0 N for N large, and N_E - 4κN ≥ pN/2.

**Domination.** Let σ be the first time at which more than 4κN excitatory neurons are inactive (or prevented from spiking, see Section 5). Up to and including time σ, S can be coupled with Z such that S(t)-S(s) ≥ Z(t)-Z(s) for all s ≤ t ≤ σ: the up jumps of S have intensity ≥ N_E - 4κN and its down jumps intensity ≤ N_I, so by thinning every up jump of Z is one of S and every down jump of S is one of Z. The jump at σ itself is included, as intensities are determined by the state before the jump.

**Lemma 1.** For N large:
(i) For fixed T, η > 0: P(Z(t)-Z(s) ≥ (v0/2)N(t-s) - ηN for all 0 ≤ s ≤ t ≤ T) ≥ 1 - e^{-c(T,η)N}.
(ii) There is λ > 0, independent of N, with P(inf_{t≥0} Z(t) < -x) ≤ e^{-λx} for x ≥ 0; and P(Z(t) ≥ 0 for all t) ≥ c.
(iii) There is C_1 such that for L_N = O(log N), with probability ≥ 1 - 1/N, Z(t)-Z(s) > 0 for all 0 ≤ s < t ≤ L_N with t-s ≥ C_1 log N/N.

*Proof.* (i) Doob's exponential inequality gives sup_{t≤T}|Z(t)-EZ(t)| ≤ ηN/2 with the stated probability. (ii) Let ψ(λ) = N^{-1} log E e^{-λZ(1)} = (N_E/N-4κ)(e^{-λa}-1) + (N_I/N)(e^{λb}-1). Its slope at 0 is ≤ -(5/8)v0 and its second derivative is bounded uniformly in N, so ψ(λ) ≤ -c for a fixed small λ > 0. Then e^{-λZ} is a supermartingale, and the maximal inequality gives the first claim. For the second: with probability ≥ c the first m jumps are up, and then the infimum stays ≥ 0 with probability ≥ 1-e^{-λma} > 0 for m fixed. (iii) For grid points s < t in N^{-1}Z, P(Z(t)-Z(s) ≤ k log N) ≤ exp(λk log N - cN(t-s)). Within a grid cell the number of jumps is ≤ k' log N for all cells with probability ≥ 1-N^{-2} for suitable k'. Take k = 2(a+b)k' + 1 and C_1 large, and sum over the O(N² log² N) pairs. ∎

## 3. D is left only after exponential time

**Lemma 2.** Let h = 2/γ. For x ∈ D, P_x(U(t) ∈ 𝒢 for all t ≤ h, and U(h) ∈ D) ≥ 1 - e^{-cN}.

*Proof.* Put w = 4θ/v0, so (1+γ)w = κ/8. Consider the events: (A1) Lemma 1(i) with T = h, η = θ; (A2) in each interval of length w in [0,h] at most κN/2 neurons have a ring (cover it by two cells of a grid of width w: expected number ≤ 2(1+γ)wN = κN/4); (A3) at most κN/2 of the at most κN neurons with U_i(0) < θN have no leak ring in [0,h] (expected number ≤ e^{-2}κN). All fail with probability ≤ e^{-cN}.
Let t* be the first time ≤ h outside 𝒢. Up to t* included, the domination holds. Let t ≤ t*. A neuron not reset in [0,t] with U_i(0) ≥ θN has U_i(t) ≥ θN + (v0/2)Nt - θN > 0 for t > 0. A neuron last reset at time ρ has U_i(t) = S(t)-S(ρ) ≥ (v0/2)N(t-ρ) - θN, which is ≤ 0 only if t-ρ ≤ 2θ/v0 ≤ w. So the number of inactive neurons is ≤ κN + κN/2 < 2κN, which contradicts the choice of t*. So t* does not exist.
At time h: neurons with U_i(0) ≥ θN and no reset have U_i(h) ≥ (v0/2)Nh ≥ θN. Neurons with U_i(0) < θN and no reset number ≤ κN/2 by (A3). A neuron last reset at ρ with U_i(h) < θN has h-ρ < 4θ/v0 = w; these number ≤ κN/2 by (A2). Total ≤ κN. ∎

Iterating, for x ∈ D:

 (3.1) P_x(U leaves 𝒢 before time kh) ≤ k e^{-cN}, so P_x(τ ≤ e^{cN/2}) ≤ C e^{-cN/2}.

This gives E_x τ ≥ e^{c'N}, the lower bound in Theorems 1 and 3.

**Lemma 3.** Let z be a state in which all neurons but at most one are active. Then P_z(U hits D within time δ) ≥ c_0 > 0, where δ = κ/(4(1+γ)) and c_0 does not depend on N or z.
*Proof.* With probability ≥ c - e^{-c'N}: Z ≥ 0 throughout, Z(δ) ≥ v0δN/4, and at most κN/2 neurons ring in [0,δ]. While the domination holds, S(t) ≥ S(0), so every initially active neuron without reset stays active. So at most κN/2 + 1 neurons are inactive, and the domination holds up to δ. At time δ all but κN/2+1 ≤ κN neurons have U_i ≥ v0δN/4 = κv0N/(16(1+γ)) ≥ θN. ∎

## 4. Fast recurrence from every state

This step replaces monotonicity. Let M(t) = max_i H_i, m(t) = min_i H_i. Call a time a *record* if all neurons but at most one are active.

**Lemma 4 (shrinking interval).** Before the first time that is a record or dead, M is non-increasing, m is non-decreasing and m < S ≤ M.
*Proof.* Not dead means S > m. If S > M, all neurons are active, a record. If an excitatory neuron i raises S from S ≤ M to S' > M, then all H_j ≤ M < S' for j ≠ i, a record. If an inhibitory spike lowers S to S' ≤ m, every H_j ≥ S', dead. In all other cases a reset puts the new level H_i at the current S, which lies in (m, M]. So the interval [m, M] can only shrink. ∎

**Lemma 5.** There is c_1 > 0 such that for N large, from every non-dead state z, P_z(U hits D or dies within t_0) ≥ c_1/N, t_0 = O(N log² N). So

 (4.1) sup_z P_z(U neither hits D nor dies within s_2) ≤ e^{-N}, s_2 = N^4.

*Proof.* Divide time into periods of length ℓ. A given period contains a leak ring of every neuron with probability ≥ 1 - N·N^{-4} = 1-N^{-3}. Suppose there is no record and no death so far. After the first period all H_i are values of S in that period, so M-m ≤ (a+b)·(number of spikes) ≤ 4(a+b)Nℓ, with probability ≥ 1-2N^{-3}. Take a later period with a leak ring of every neuron, and let M_0 be the value of M at its start. If S ≤ M_0-a throughout, all H_i ≤ M_0-a at its end, so M has dropped by at least a. Otherwise S > M_0-a ≥ M-a at some time in it; call this a visit. As M ≥ S > m and m does not decrease, there are at most k = 4(a+b)Nℓ/a + 1 periods without a visit. So with probability ≥ 1 - (k+2)·2N^{-3} ≥ 1/2, a record, death or a visit happens within (k+2)ℓ = O(N log² N).
At a visit (a stopping time) there are two cases. (1) Some excitatory neuron is active. With probability 1/((1+γ)N) the next ring of all clocks is its spike ring. Then S rises above M: a record. (2) No excitatory neuron is active. Then S can only decrease, so no neuron becomes active any more, and every active neuron becomes inactive at its next ring. So the system is dead after time ℓ with probability ≥ 1/2.
At a record Lemma 3 gives D with probability ≥ c_0. This proves the first claim, and iterating N^4/t_0 times over the current state gives (1-c_1/N)^{N^4/t_0 - 1} ≤ e^{-N}. ∎

## 5. Loss of memory

**Lemma 6.** For all x, y ∈ D there is a coupling (X, Y) with P(X_t = Y_t for all t ≥ s_1) ≥ 1 - Ce^{-cN}, where s_1 = e^{C log² N}. (Equality of all potentials.)

*Proof.* Use the same clocks for both copies. Let ℓ_0 be the least multiple of h that is ≥ ℓ, and I^X_t, I^Y_t the sets of inactive neurons. One attempt lasts 2ℓ_0. Let E be the event that no spike clock of a neuron i rings at a time t ∈ [ℓ_0, 2ℓ_0] with i ∈ I^X_t ∪ I^Y_t. Let Q be the law under which these spike rings are removed (their intensity is set to 0) and everything else is unchanged. For every event A,

 (5.1) P(A ∩ E) = E_Q[ exp(-Λ) 1_A ], Λ = ∫_{ℓ_0}^{2ℓ_0} |I^X_t ∪ I^Y_t| dt.

Under Q, as long as both copies are in 𝒢, at most 4κN excitatory neurons are inactive or prevented from spiking, so the domination by Z holds for both signals S^X, S^Y. The proof of Lemma 2 then applies to both copies under Q, with t* the first time at which one of the two copies is outside 𝒢 (it uses only the domination, bounds on the number of rings from above, and leak rings, which Q does not change). So for N large, with Q-probability ≥ 1/2: (i) both copies stay in 𝒢 up to 2ℓ_0; (ii) every neuron has a leak ring in [0, ℓ_0] and one in [ℓ_0, 2ℓ_0]; (iii) S^X and S^Y increase strictly over every time lag ≥ w_N = C_1 log N/N (Lemma 1(iii)); (iv) every time interval of length w_N contains at most C_2 log N rings. On this event A, a neuron inactive in X at time t ∈ [ℓ_0, 2ℓ_0] was last reset at some ρ ≤ t with S^X(t) ≤ S^X(ρ), so t-ρ < w_N. So |I^X_t| ≤ C_2 log N, the same for Y, and Λ ≤ 2C_2 ℓ_0 log N ≤ C_3 log² N. By (5.1), P(A ∩ E) ≥ ½ e^{-C_3 log² N}.
On A ∩ E, in [ℓ_0, 2ℓ_0] every spike is a spike in both copies, so S^X and S^Y have the same increments and all resets are common. Every neuron is reset in this interval. By (0.1), U_i = S(2ℓ_0) - S(ρ_i) with the same ρ_i in both copies, so X = Y at time 2ℓ_0, and after that forever.
By (3.1) both copies are in D at time 2ℓ_0 except with probability C log N e^{-cN}, so attempts can be repeated. After n = ⌈2N e^{C_3 log² N}⌉ attempts the failure probability is at most e^{-N} + Cn log N e^{-cN} ≤ Ce^{-c'N}. ∎

As also P(τ ≤ s_1) ≤ Ce^{-cN} from x and from y by (3.1),

 (5.2) sup_{t ≥ 0} |P_x(τ > t) - P_y(τ > t)| ≤ Ce^{-cN} for x, y ∈ D.

(3.1), (4.1) and (5.2) are conditions C.1, C.2, C.3 of the survey with W_N = D, A_N = {dead}, s_2 = N^4 and errors e^{-cN}. Theorem 5.3 of 2004.13353 then gives Theorem 1. The next section is a direct proof, so that theorem is not a premise.

## 6. Proof of Theorem 1

Let ε = Ce^{-cN} be a common bound for the errors in (3.1) at times ≤ 2s_2, in (4.1) and in (5.2). Fix x ∈ D and g(t) = P_x(τ > t). τ is a ring time of a Poisson process, so g is continuous. By Section 7 the probability of dying within a fixed time is bounded below uniformly in the state (for fixed N), so g(t) → 0 and E_x τ < ∞.

*Step 1:* P_x(t < τ ≤ t+s_2) ≤ 2ε for all t ≥ 0. For t < s_2 this is (3.1). For t ≥ s_2 look at the state at time t-s_2. If it is not dead, then up to an error ε the process dies or hits D by time t. In the second case it dies in the following 2s_2 with probability ≤ ε.

*Step 2:* |g(t+s) - g(t)g(s)| ≤ Cε for all s, t ≥ 0. For s < s_2 both g(t)-g(t+s) and 1-g(s) are ≤ 2ε. Let s ≥ s_2, and let σ ≥ t be the first time from t on in D or dead. On {τ > t}, σ ≤ t+s_2 up to an error ε. Upper bound: g(t+s) ≤ ε + g(t) sup_{y∈D} P_y(τ > s-s_2) ≤ ε + g(t)(g(s-s_2)+ε) ≤ g(t)g(s) + 4ε, with Step 1. Lower bound: P_x(τ > t, U(σ) ∈ D, σ ≤ t+s_2) ≥ g(t) - ε - P_x(t < τ ≤ t+s_2) ≥ g(t) - 3ε, and from σ on it is enough to survive for time s, so g(t+s) ≥ (g(t)-3ε)(g(s)-ε).

*Step 3.* Let g(β) = e^{-1}. By Step 2, |g((j+u)β) - e^{-j}g(uβ)| ≤ Cε for integer j ≥ 0 and u ∈ [0,1] (geometric series). For m = ⌈ε^{-1/2}⌉ and R = g(β/m), Step 2 gives |g(kβ/m) - R^k| ≤ Cmε for k ≤ m, so R^m = e^{-1} + O(mε) and R^k = e^{-k/m} + O(mε). As g is monotone, |g(uβ) - e^{-u}| ≤ C(1/m + mε) ≤ C√ε on [0,1], so sup_t |g(tβ) - e^{-t}| ≤ C√ε.

*Step 4.* β ≥ s_2, as g(s_2) ≥ 1-ε. From every state z, P_z(τ > β+s_2) ≤ ε + sup_{y∈D}P_y(τ > β) ≤ e^{-1}+2ε ≤ 1/2, so g(2jβ) ≤ 2^{-j}. So |E_x τ/β - 1| = |∫(g(tβ)-e^{-t})dt| ≤ C√ε log(1/ε). Replacing β by E_x τ changes e^{-t} by the same order. By (5.2) the β of two states in D differ by a factor 1+O(√ε), so the means do too. ∎

## 7. Proof of Theorem 3, upper bound

**Simple bound.** From any state let ℰ be the event that the first ring of each active excitatory neuron is a leak ring, and that all neurons ring before time ℓ. Marks and times of the first rings are independent, so P(ℰ) ≥ (1-r)^{N_E}(1-N^{-3}). On ℰ, S never increases (by induction over the rings: an excitatory neuron inactive once stays inactive while S does not increase), so every neuron is inactive after its first ring. So P_z(τ ≤ ℓ) ≥ ½(γ/(1+γ))^{N_E} for every z, and E_z τ ≤ 2ℓ((1+γ)/γ)^{N_E}.
For q = 0 this is sharp. Start with all potentials ≥ 0 and at least one neuron active; then the next ring of an active neuron is a spike with probability r, so there is at least one spike with probability ≥ r. For a start in D, such a state is reached when every neuron has been reset, except with probability ≤ Ce^{-cN} by (3.1). After each spike the other N-1 neurons are active, and death before the next spike means that the first ring of each of them is a leak ring, with probability (γ/(1+γ))^{N-1}. So the number of spikes has mean ≥ r((1+γ)/γ)^{N-1}. Rings come at rate (1+γ)N independently of their marks, so by Wald's identity E τ ≥ r((1+γ)/γ)^{N-1}/((1+γ)N), and for a start in D the same holds up to a factor 1-Ce^{-cN}. So the excitatory exponent is log((1+γ)/γ).

**The bound J.** Let (e_0, f_0) be the minimizer. The constraint is active, as ap r > bq r, and 0 < e_0 < r < f_0 < 1: in the dual form s_0 > 0 is the unique maximizer, e_0 = r e^{-as_0}/(1-r+re^{-as_0}), f_0 = r e^{bs_0}/(1-r+re^{bs_0}). Fix a small g > 0. Parameters are chosen in the order g, T, η, N.

*Typical start.* From x ∈ D, by the argument of Lemma 2 with a fixed number of steps, at a fixed time T_1(g) the set B = {i : U_i < 2gN} has |B| ≤ κ_1N, κ_1 = C_4 g, with probability ≥ 1/2: a neuron last reset at ρ is in B only if t-ρ ≤ Cg, and at most gN neurons are without reset. Start the clock again at this state, with S = 0.

*Tilted law Q'.* Up to the first ring of a neuron its total ring rate stays 1+γ, with these changes up to time T. The first ring of i ∉ B is a spike ring with probability e (excitatory) or f = f_0 (inhibitory) instead of r. The first ring of i ∈ B is a leak ring. After its first ring the intensity of its spike clock is set to 0 while it is active, and its leak clock is unchanged. This contributes the factor exp(-∫_0^T A_t dt) to dP/dQ' on the paths of Q', where A_t is the number of active neurons that have rung. Here e is defined by aN_E'e - bN_I'f = -gN, where N_E', N_I' count the neurons outside B. So |e-e_0| ≤ Cg for N large.

*Behaviour under Q'.* Let F(t) = 1-e^{-(1+γ)t} and S*(t) = sum of the jumps of the first rings up to t of neurons outside B, counted as if active. By the uniform law of large numbers for empirical distribution functions, sup_{t≤T}|S*(t) + gF(t)N| ≤ ηN with probability → 1. If η < g, then S = S* up to T: as long as this holds, a neuron outside B before its first ring has U_i ≥ 2gN - gN - ηN > 0, so it is active when it rings, and there are no other spikes. A neuron that has already rung and is active at t was last reset at ρ with S(t) > S(ρ), so g(F(t)-F(ρ)) < 2η and t-ρ ≤ 2ηe^{(1+γ)T}/((1+γ)g). The number of neurons with a ring in such a window is ≤ ω N for all t ≤ T with probability → 1, where ω = ω(η; g, T) → 0 as η → 0. So A_t ≤ ωN on this event.

*Likelihood ratio.* On this event, using the law of large numbers for the marks (on average -K(e) or -K(f) for each neuron that has rung, and at most all neurons ring),

 log dP/dQ' ≥ -N[ pK(e) + qK(f) + η + κ_1 log((1+γ)/γ) + Tω ] - o(N).

*End.* At time T the active neurons are the ones without a ring, at most 2e^{-(1+γ)T}N, and at most ωN others. The simple bound, applied to active neurons only, kills the system within time ℓ with probability ≥ ½(γ/(1+γ))^{(2e^{-(1+γ)T}+ω)N}.
Together, from every x ∈ D the probability of death within time T_1+T+ℓ is at least exp(-N[J + Cg + Ce^{-(1+γ)T} + CTω + Cη + o(1)]). By (4.1) the process has hit D or is dead by time N^4 from any state, except with probability e^{-N}, so E_x τ ≤ C N^4 times the reciprocal. Let N → ∞, then η → 0, T → ∞, g → 0. ∎

**Properties of J.** The dual form is Lagrange duality for a convex problem with a linear constraint: min_x K(x) + σx = -log(1-r+re^{-σ}). The point e = 0, f = r is admissible with value p log(1/(1-r)) = p log((1+γ)/γ); K'(0+) = -∞, and a small increase of e is admissible, so the minimum is strictly smaller. For v0 → 0 expand the dual form: r v0 s - r(1-r)(a²p+b²q)s²/2 + O(s³), with maximum v0² r/(2(1-r)(a²p+b²q)) and r/(1-r) = 1/γ.

## 8. Proof of Theorem 2

Take S(0) = 0, U_i(0) = u, so H_i(0) = -u. Fix K. The first K rings are at K different neurons with probability → 1. As long as S > -u, each of these neurons is active before its ring, so its ring changes S by +a, -b or 0 with probabilities rp, rq, 1-r up to O(K/N). So S follows a lazy version of W. At the first time with S ≤ -u, every neuron is inactive: without reset, U_i = u+S ≤ 0; with an earlier reset, H_i > -u ≥ S; the neuron that has just spiked has U_i = 0. So the system is dead at this time.
(a) If ap ≤ bq, W has mean step ≤ 0 and is not constant, so it goes below -u a.s. The probability that this takes more than K rings tends to 0 as K → ∞, uniformly for N large. Rings occur at rate (1+γ)N, which gives the limit law of Nτ.
(b) If ap > bq: for y > 0, on {no crossing in the first K rings, u+S ≥ y} at least N-K neurons have U_i ≥ y. The argument of Lemma 3 with inf Z > -y instead of Z ≥ 0 shows that D is hit within time δ with probability ≥ 1-e^{-λy}-e^{-cN}. As W_K → ∞ on the event of no crossing, let N → ∞, then K → ∞, then y → ∞: the probability of dying before D tends to ρ(u), and these deaths happen at times → 0, while with probability → 1-ρ(u) the set D is hit within time δ+o(1). Theorem 1 gives the limit law of τ/T_N. For the mean, by (4.1) the time to reach D or death has mean ≤ 2N^4 = o(T_N). ρ(u) > 0, as W can start with ⌈u/b⌉ down steps; ρ(u) ≤ e^{-λu} by the supermartingale e^{-λW}. For u_N → ∞ use Lemma 3 with inf Z > -u_N directly. ∎

For a = 1, b a positive integer and v0 > 0, ρ(1) = bq/p: the walk is skip-free upwards, so it has exactly one last visit to each level, and by the ergodic theorem P(W_n > 0 for all n ≥ 1) = v0 = p(1-ρ(1)). (For v0 = 0, ρ(1) = 1 = bq/p by recurrence.)

## 9. Numerical checks (sim/check.py, sections main, rate, is)

- Exponential law, a = b = 1, 20% inhibitory, γ = 2, start U_i = N: coefficient of variation 0.70, 0.80, 0.89, 0.98, 0.98 and Kolmogorov distance to Exp(1) 0.219, 0.147, 0.073, 0.031, 0.030 for N = 10, 20, 30, 40, 50. E τ grows from 2.1 to 141.
- Threshold, a = b = 1, γ = 0.5, u = 1, N = 400: P(τ < 20) = 0.240 (p = 0.8, ρ = 0.25), 0.651 (p = 0.6, ρ = 0.667), 1.000 (p = 0.5), 1.000 (p = 0.4). For b = 2, p = 0.8: 0.482 (ρ = 0.5). For b = 2, p = 0.7 (threshold 2/3), N = 4000: P(τ < 2) = 0.877 (ρ = 0.857); at N = 400 it is 0.98 by time 20, as J ≈ 0.005 is small there.
- Lemma 4: 900 runs from random states with potentials spread over 6N levels, p = 0.8, 0.5, 0.3: no violation, all runs ended in a record or in death, at times ≤ 14.3.
- Lemma 6: two copies with the same clocks from very different states agree in all potentials after a median time of 2.4 to 3.1, at most 6.4, for N = 50 to 400. The mean number of inactive neurons is about 4.5 for all N.
- J: primal and dual form agree to 1e-6. Slopes of log E τ for N ≤ 150 lie mostly above J: at p = 0.7, γ = 2 they rise to 0.058 at N = 140, against J = 0.0416. These N are not asymptotic. For large N let P be the probability of death within 6N rings of active neurons, averaged over a typical starting state sampled under the true law. It is estimated from below by importance sampling: the spike probability at every ring of an active neuron is tilted (e for excitatory, f for inhibitory neurons, near the minimizer of J). By Jensen's inequality -(1/N) log P is at most the mean of -(1/N) log(likelihood ratio) over the runs that end in death, plus -(1/N) log of the tilted probability of death within 6N rings. All runs used here ended in death, so the second term is neglected. This tilt acts at every ring and is simpler than the one in Section 7. The sample means are 0.0638, 0.0571, 0.0491, 0.0450 for N = 10^3, 10^4, 10^5, 10^6 (J = 0.0416), and 0.1426, 0.1224, 0.1132, 0.1055 at p = 0.8 (J = 0.0990); averages over 40, 10, 4 and 1 runs, best of five tilts. They decrease towards J, which is consistent with limsup ≤ J.

## 10. Premises

Only textbook facts: Doob's maximal inequality for (super)martingales; Chernoff bounds for binomial and Poisson variables; thinning of point processes and the change of measure for point processes with bounded intensities, (5.1); the uniform law of large numbers for empirical distribution functions; recurrence of a mean-zero random walk; Wald's identity; the ergodic theorem (only for the remark at the end of Section 8); Lagrange duality for a convex problem in two variables. Theorem 5.3 of 2004.13353 is not used.

## 11. Scope

- φ(u) = 1_{u>0}, total leakage, complete interaction, weights that depend only on the type of the sender. The proof uses (0.1), which needs the same input for all neurons.
- Potentials may be negative without a floor. The variant with U_i replaced by max(U_i, 0) after inhibition does not satisfy (0.1) and is not covered.
- Not covered: the saturated linear φ with exponential leak and mean-field weights (2004.13353 with inhibition), lattices, sparse graphs, weights that depend on the receiver.
- For ap ≤ bq, fast extinction is proved for starts with equal fixed potentials, not for every initial state.
- The exact exponent is not determined: the lower bound c is not explicit, and J is an upper bound only. Better bounds are in `RATE.md`.
- Initial states outside D: the law of τ/T_N is a mixture of an atom at 0 and Exp(1), with weight the probability of reaching D.
