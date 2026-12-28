# The growth rate of the lifetime: better bounds

Notation as in `PROOFS.md`: p + q = 1, v0 = ap - bq > 0, r = 1/(1+γ), S the common signal, H_i the level at the last reset, i active iff H_i < S, U_i = S - H_i. Further

 α(s) = 1 - e^{-as}, β(s) = e^{bs} - 1, Λ(s) = p α(s) - q β(s), ψ(s) = -p log(1 - rα(s)) - q log(1 + rβ(s)),

so J = max_s ψ(s) = ψ(s_0). Λ is strictly concave with Λ(0) = 0, Λ'(0) = v0. Let s* = log(ap/(bq))/(a+b) be its maximizer, I_0 = Λ(s*) > 0, and s** > s* its positive zero. V_- ≤ V_+ are the liminf and limsup of (1/N) log E_x τ, x ∈ D. By Theorem 1 of `PROOFS.md` they do not depend on x ∈ D.

## 1. Results

**Theorem A (two-phase upper bound).** For T ≥ 0 let φ = e^{-(1+γ)T} and

 J_T = max_{s,s'} [ -p log( e^{-α(s)T} - rφ α(s') ) - q log( e^{β(s)T} + rφ β(s') ) ]  (maximum over (s,s') ∈ R²; both arguments are always positive, see 3.1).

Then V_+ ≤ J_2 := inf_{T≥0} J_T ≤ J_0 = J.

**Theorem B (J is not the exponent).**
(a) Let γ_c = v0 / (qb e^{as**} - pa e^{-bs**}) > 0. If γ < γ_c then J_2 < J, so V_+ < J. For a = b, γ_c = 1 for every p > 1/2.
(b) As γ → 0, J ≥ (v0/a) log(1/γ) - log 2 → ∞, while sup_{0<γ≤1} J_2 < ∞. So J/V_+ → ∞.

**Theorem C (explicit lower bound, every γ).**
 V_- ≥ L := sup { x log[ (p - rqβ(s)) / (p - rα(s)(p-x)) ] : s > 0, 0 < x < p, α(s)(p-x) > qβ(s) } > 0.

**Theorem D (J is asymptotically sharp for strong leakage).** There are C, γ_0 depending on p, a, b only with, for γ ≥ γ_0,
 r I_0 (1 - C r^{1/2} log^{5/2}(1/r)) ≤ V_- ≤ V_+ ≤ J ≤ r I_0 (1 + C r).
So γV_- and γV_+ tend to I_0 = max_s [p(1-e^{-as}) - q(e^{bs}-1)] as γ → ∞, and J/V_- → 1. For a = b, I_0 = 1 - 2 sqrt(pq).

The exact limit is not determined for any fixed γ. For γ < γ_c it is not J. The condition is sufficient, not necessary: for p = 0.9, a = 3, b = 1 and γ = 1.02 γ_c, J_T with T = 0.7 is 3.0166 < J = 3.0247. Where J_2 = J it is open whether the limit is J. J_2 is not claimed to be sharp.

## 2. Heuristics and the variational problem

*Why J can be beaten.* The strategy behind J keeps S marginally decreasing, so that a neuron is inactive after its first ring. Let S instead increase marginally for a time T. Then all neurons stay active, and all neurons that ring in this time have levels in a window of width o(N). Afterwards S decreases marginally. This switches off all of them at once at cost o(N), and only the neurons without a ring in [0,T] still have to ring. The drawback is that neurons which have already rung must also be held in balance. With s_0 as the multiplier (price) of S this contributes Λ(s_0) per neuron and unit of time to the cost. If Λ(s_0) < 0 the recently reset active neurons are a help, not a burden: at a high price the tilted spikes of the inhibitory ones outweigh those of the excitatory ones, so together they push S down. The condition Λ(s_0) < 0 is γ < γ_c, and it decides whether a small T > 0 pays.

*Frame.* For a given path σ of S/N the neurons are independent, driven by σ. Formally the exponent is

 inf_σ sup_{s(·)} [ -∫ s dσ - p log E^σ exp(-a∫ s dn) - q log E^σ exp(b∫ s dn) ],

n the spike count process of one neuron under σ, on the event that its final level is ≥ σ(end), with σ starting from a state with all neurons active and with σ(end) ≤ σ(start). The infimum must be taken over relaxed paths: J and J_T all have σ = 0 on the scale N and differ only in the sign of the increments on a finer scale. This formula is not proved here. J is the pattern "decreasing", J_T the pattern "increasing for time T, then decreasing".

*Falling by a macroscopic amount δ.* A fall of S from a typical profile silences a fraction (1+γ)δ/v0 of the neurons at cost about s_0δ and gains about J(1+γ)δ/v0. As ψ is strictly concave with ψ(0) = 0 and ψ'(0) = rv0, J < rv0s_0, so this does not pay at first order.

*Small v0.* To leading order in v0 the bracket is quadratic and J_T/J → γ( 1/G(T) - 1 ), G(T) = 1/(1+T) - r e^{-(1+γ)T}. Here G'(0) = 0 and G''(0) = 1-γ, and for γ ≥ 1 G is decreasing, as (1+T)² ≤ e^{2T}. So within this pattern the transition is continuous and sits at γ = 1. (Expansion, not used below.)

## 3. Proof of Theorem A

**3.1 One neuron.** Let P be the law of the clocks of one neuron (spikes rate 1, leaks rate γ) on [0,∞). Let n_A be the number of spike rings in A = [0,T], and n_B = 1 if there is no ring in A and the first ring is a spike ring, else 0. The neuron has no ring in A with probability φ. So for w ∈ {a,-b}

 Z_w(s,s') = E_P e^{-w(s n_A + s' n_B)} = e^{-(1-e^{-ws})T} - φ + φ(1 - r + r e^{-ws'}) .

This gives G_T(s,s') = -p log Z_a - q log Z_{-b}, the bracket in J_T. (Z_a is an expectation, so the first argument is positive for all (s,s').) G_T is strictly concave for T > 0, as (n_A, n_B) has a nondegenerate covariance under every tilt. It is coercive: along every ray one of Z_a, Z_{-b} grows exponentially, and both are ≥ P(n_A = n_B = 0) > 0. So the maximum is attained at one point (ŝ,ŝ') with zero gradient. Let Q_w^{s,s'} be the tilted laws. With mean flows

 F_A = ap E_{Q_a} n_A - bq E_{Q_{-b}} n_A, F_B the same with n_B,

∇G_T = (F_A,F_B), and pH(Q_a|P) + qH(Q_{-b}|P) = G_T - sF_A - s'F_B. At (ŝ,ŝ') the flows vanish and the entropy is J_T. For T = 0 there is no s, and J_0 = J.

*Weak duality.* For any two laws R_a, R_{-b} on clock paths with F_A = F_B = 0 the entropy inequality gives pH(R_a|P) + qH(R_{-b}|P) ≥ G_T(s,s') for all s,s', so

 (3.1) J_T ≤ pH(R_a|P) + qH(R_{-b}|P).

*The flow is even in time.* Under Q_w^{s,s'} the mean number of spike rings in dt ⊂ A is e^{-ws}e^{-(1-e^{-ws})T}dt / Z_w, which does not depend on t. (The neuron has a ring in A then, so n_B = 0.) In B = (T,∞) first rings have rate 1+γ, for both types. So the mean of a p n - b q n up to time t is F_A t/T in A and F_A + F_B(1 - e^{-(1+γ)(t-T)}) in B.

**3.2 The law Q'.** Let T > 0. Fix small g > 0 and T' > 0; T is fixed, T' = g^{-1/4}, and the order of choice is g, η, N. C depends on p,a,b,γ,T only.

*Start.* As in Section 7 of `PROOFS.md`, from every x ∈ D at a fixed time T_1(g) the set B_0 = {i : U_i < 3√g N} has |B_0| ≤ C√g N with probability ≥ 1/2. Restart the clock there with S = 0.

*Parameters.* ∇G_T is a local diffeomorphism at (ŝ,ŝ') (nondegenerate Hessian). So there are (s,s') → (ŝ,ŝ') as g → 0 such that, with p,q replaced by the fractions p_N', q_N' (relative to N) of excitatory and inhibitory neurons outside B_0, F_A = g and F_B = -√g. The entropy is then ≤ J_T + ε(g) with ε(g) → 0, for N large.

*Q'.* The clocks of neurons outside B_0 have the independent laws Q_w^{s,s'}, with one change: after time T, the spike clock of a neuron which has had a ring is set to 0 while it is active. The spike clocks of B_0 are set to 0 on [0,T+T']; their leak clocks are unchanged. Under Q_w^{s,s'} the clocks of a neuron have the law P after time T once it has had a ring. So the changes contribute exactly the factor exp(-(T+T')|B_0| - ∫_T^{T+T'} A_t dt) to dP/dQ', where A_t is the number of active neurons outside B_0 that have had a ring.

**3.3 Behaviour under Q'.** All statements hold with Q'-probability → 1 as N → ∞. Let S°(t) be the signal obtained by counting for the neurons outside B_0 each spike ring in A and each first ring in B that is a spike ring. By the uniform law of large numbers sup_{t≤T+T'} |S°(t) - E S°(t)| ≤ ηN.

*Phase A.* Let ζ(t)N = sup_{u≤t}|S(u) - S°(u)|, t ≤ T. Consider times with ζ ≤ g. Neurons without a ring (outside B_0) are active, as S ≥ -(η+g)N > -3√g N. A neuron whose last effective reset (a leak ring, or a spike ring while active) was at ρ is inactive at t only if S(t) ≤ S(ρ), so (g/T)(t-ρ) ≤ 2η + 2ζ(t). By the uniform law of large numbers for ring counts in windows, the number of inactive neurons outside B_0 is ≤ C[(η+ζ(t))/g + η]N. S and S° differ only by spike rings of inactive neurons, and the intensities under Q_w^{s,s'} are bounded on [0,T]. So, up to a martingale term ≤ ηN,

 ζ(t) ≤ η + C∫_0^t [(η+ζ(u))/g + η] du, hence ζ(T) ≤ η' := C_g η (Gronwall).

For η small, η' < g, which closes the argument up to T. So S(T) = gN ± 2η'N, and all levels produced in A are ≥ -2η'N.

*Phase B.* The only spikes are first rings of neurons outside B_0 without a ring in A. S(t) = gN - √g F(t-T)N ± 4η'N with F(u) = 1 - e^{-(1+γ)u}, as long as these neurons are active, and they are, as S ≥ -2√g N. Neurons last reset in A are inactive once √g F(t-T) > g + 8η', so after time T + C√g. A neuron last reset at ρ > T is active at t only if S(t) > S(ρ), so √g(F(t-T) - F(ρ-T)) ≤ 8η'; the number of these is ≤ ωN for all t ≤ T+T', with ω = ω(η;g,T') → 0 as η → 0. So ∫ A_t dt ≤ (C√g + T'ω)N.

*Likelihood ratio.* The log density of a neuron up to T+T' is bounded by C(1+n_A), with mean at most its entropy. By the law of large numbers

 log dP/dQ' ≥ -N[ J_T + ε(g) + η + C(T+T')√g + C√g + T'ω ].

*End.* At time T+T' the active neurons are at most Ce^{-(1+γ)T'}N without a ring, ωN with a ring, and those in B_0. By the simple bound of Section 7 of `PROOFS.md`, applied to the active neurons, the system dies within time ℓ = (4/γ) log N with probability ≥ ½ (γ/(1+γ))^{(Ce^{-(1+γ)T'} + ω + C√g)N}.

So from every x ∈ D the system dies within T_1+T+T'+ℓ with probability ≥ exp(-N[J_T + o]), where o → 0 if N → ∞, then η → 0, then g → 0 (so T' → ∞ and T'√g → 0). By (4.1) of `PROOFS.md` the process returns to D or is dead within N^4 from every state, except with probability e^{-N}. So E_x τ ≤ C N^4 e^{N(J_T + o)}. Hence V_+ ≤ J_T for T > 0, and for T = 0 this is Theorem 3. ∎

## 4. Proof of Theorem B

**(a) The threshold.** ψ'(s) = 0 reads pa/(γe^{as}+1) = qb/(γe^{-bs}+1), that is

 (4.1) v0 = γ( qb e^{as} - pa e^{-bs} ).

The bracket is strictly increasing in s and vanishes at s*. So s_0(γ) is strictly decreasing from ∞ (γ → 0) to s* (γ → ∞), and s_0 > s** iff γ < γ_c. As Λ > 0 exactly on (0,s**), Λ(s_0) < 0 iff γ < γ_c. For a = b the zero of Λ is e^{as**} = p/q, the bracket is then a(p - q) = v0, and γ_c = 1.

**A comparison law.** For κ ≥ 0 let m(κ) = max_s [ψ(s) + κΛ(s)], attained at s_κ. m(0) = J and by the envelope theorem m'(0) = Λ(s_0) < 0. For t ≤ T let φ_t = e^{-(1+γ)t}, κ_t = r(1-φ_t)/φ_t, s = s_{κ_t}. Let R_w be the law with these intensities. In A, a neuron without a ring has total ring rate 1+γ, and its ring is a spike ring with probability e_w(s) = re^{-ws}/(1-r+re^{-ws}); a neuron with a ring has spike rate e^{-ws} and leak rate γ. In B, a first ring is a spike ring with probability e_w(s_0), all else as under P. The flow in A at time t is

 (1+γ)φ_t (ap e_a - bq e_{-b}) + (1-φ_t)(ap e^{-as} - bq e^{bs}) = (1+γ)φ_t [ψ'(s) + κ_tΛ'(s)] = 0,

and in B it is proportional to ψ'(s_0) = 0. For the entropy use K(e_w(s)) = -ws e_w(s) - log(1-r+re^{-ws}) for the marks and λ log λ - λ + 1 with λ = e^{-ws} for the rates. The entropy rate in A at time t is

 (1+γ)φ_t[ψ(s) - sψ'(s)] + (1-φ_t)[Λ(s) - sΛ'(s)] = (1+γ)φ_t m(κ_t).

With (3.1) and (1+γ)φ_t dt = -dφ_t,

 (4.2) J_T ≤ φ_T J + ∫_{φ_T}^1 m( r(1-φ)/φ ) dφ.

For T small, m < J on the range of integration except at φ = 1, so J_T < J. With Theorem A, V_+ ≤ J_2 < J. ∎(a)

**(b)** *J → ∞.* In the primal form of J, e ≤ bqf/(ap) ≤ bq/(ap). As K(x) ≥ (1-x) log(1/(1-r)) - log 2 and K ≥ 0, J ≥ p(1 - bq/(ap)) log((1+γ)/γ) - log 2 ≥ (v0/a) log(1/γ) - log 2.

*J_2 is bounded.* Let 0 < γ ≤ 1 and R = ap/(bq) > 1. Fix T, independent of γ, with Re^{-T} ≤ 1/2, and φ = e^{-(1+γ)T}. R_a: the law P in A. R_{-b}: with probability ζ no ring in A, and with probability 1-ζ spike rate μ = R/(1-ζ) and leak rate γ in A. In B every first ring is a spike ring, at rate 1+γ, for both types. The flow in A is ap - bq(1-ζ)μ = 0. The flow in B vanishes if

 ζ + (1-ζ)e^{-(μ+γ)T} = Rφ.

At ζ = 0 the left side is e^{-(R+γ)T} < e^{-(1+γ)T} < Rφ, and at ζ = 1/2 it is > 1/2 ≥ Rφ. So there is a solution ζ ∈ (0,1/2), and μ ≤ 2R. By convexity of the entropy in the law, the total cost is at most q[T(1+γ) + T(μ log μ - μ + 1)] + log(1+γ), as a spike mark costs log(1/r) = log(1+γ). This is bounded for γ ≤ 1. By (3.1), J_2 ≤ J_T is bounded. ∎

## 5. Proof of Theorem C

By Theorem 1 of `PROOFS.md` it is enough to take a start x_N ∈ D with U_i(0) = e^{N²} for all i, S(0) = 0. Let the steps j = 1,2,... be the rings of all clocks. The ringing neuron is uniform on the N neurons and independently the ring is a spike ring with probability r. S_j, and all sets below, are taken after step j. For n ≤ e^{C'N}, C' any constant and N large, no neuron is inactive in the first n steps without a reset. Write p for N_E/N; L is continuous in p. Fix admissible s, x and let

 θ = log[ (p - rqβ)/(p - rα(p-x)) ] > 0.

(p - rqβ > 0, as qβ < α(p-x) < p.) Let y_j be the number of inactive excitatory neurons and u the first step with y_u ≥ xN. Death by step n implies u ≤ n. Let R = min{k : S_k ≥ S_u} ≤ u. For k < R, S_k < S_u. A neuron inactive at u has H ≥ S_u, and it was reset, so its last reset was at a step ≥ R. So at least xN-1 different excitatory neurons ring in (R,u], and S_u ≤ S_R.

Fix k. For j ≥ k let n_j be the number of different excitatory neurons that ring in (k,j], and M_j = exp(-s(S_j - S_k) + θn_j). For j < u, y = y_j < xN. The next step multiplies M_j by a factor whose conditional mean minus 1, times N, is the sum of

- e^θ(1-rα) - 1 for each active excitatory neuron without a ring since k, and e^θ - 1 for each inactive one;
- -rα for each active excitatory neuron with a ring since k, and 0 for each inactive one;
- rβ for each active inhibitory neuron.

As θ > 0, this is at most (pN - y)(e^θ(1-rα) - 1) + y(e^θ - 1) + rβqN = N[pe^θ - p + rqβ] - rαe^θ(pN - y) ≤ N[ e^θ(p - rα(p-x)) - (p - rqβ) ] = 0. So M is a supermartingale up to u with M_k = 1. On {R = k, u ≤ n}, M_u ≥ e^{θ(xN-1)}, hence P(R = k, u ≤ n) ≤ e^{-θ(xN-1)}, and

 P(death by step n) ≤ (n+1) e^{-θ(xN-1)}.

With n = ⌊e^{(xθ-ε)N}⌋ and rings at total rate (1+γ)N, E τ ≥ e^{(xθ-2ε)N} for N large. Positivity: Λ(s) > 0 for small s, and then small x is admissible. ∎

## 6. Proof of Theorem D

C, c depend on p, a, b only and may change; r ≤ 1/2 is small. Write p for N_E/N; I_0, s*, α, β are continuous in p, and the constants are uniform for p in a neighbourhood of the limit. s = s*, α = α(s*), β = β(s*).

**6.1 Upper part.** s_0 ≤ s** for γ ≥ γ_c, so α(s_0), β(s_0) are bounded. -log(1-rα) ≤ rα + r²α² for r ≤ 1/2, and -log(1+rβ) ≤ -rβ + r²β²/2. So J ≤ rΛ(s_0) + Cr² ≤ rI_0 + Cr². (Also J ≥ ψ(s*) ≥ rI_0, as -log(1-x) ≥ x and -log(1+x) ≥ -x.)

**6.2 Composition lemma.** Start and steps as in Section 5, n ≤ e^{rI_0N}. Let δ = C_1 r^{1/2} log^{3/2}(1/r). If C_1 is large, then except on an event of probability ≤ Ce^{-rI_0N}, for all j ≤ n the numbers A_E, A_I, A of active excitatory, inhibitory and all neurons satisfy

 A_E ≥ pA - δN, A_I ≤ qA + δN.

*Proof.* Let h = 2 log(1/r), K = ⌈hN⌉ and W = (j-K,j] ∩ [1,j]. Let 𝒮 ⊂ W be the set of spike-ring steps and λ_i the last step in W at which neuron i has a leak ring. S changes only at steps in 𝒮. If i has a leak ring but no spike ring in W, its level is S_{λ_i}, so i is inactive iff λ_i ∈ 𝒥 := {k ∈ W : S_k ≥ S_j}. The other neurons number at most |𝒮| plus the number without a leak ring in W. (If j < K, those with no ring at all are active.)

|𝒮| ≤ C_2 rhN ≤ δN/16 except with probability e^{-3rI_0N}, for a suitable C_2 that does not depend on C_1 (Chernoff). For j ≥ K the mean number without a leak ring is ≤ Ne^{-h(1-r)} ≤ rN, and changing one step changes the number by at most 2, so by the bounded difference inequality it is ≤ rN + δN/16 except with probability 2e^{-cδ²N/h}.

𝒥 is constant between consecutive elements of 𝒮. So, given |𝒮| ≤ C_2rhN, it lies in a deterministic family of at most exp(C r h log(1/r) N) subsets of W. For a fixed subset J' let F = Σ_i (1{i excitatory} - p) 1{λ_i ∈ J'}. The steps are independent and exchangeable in the neurons, so EF = 0. Changing one step changes F by at most 2. So P(|F| ≥ δN/4) ≤ 2e^{-cδ²N/h}. A union over J' and over j ≤ n costs exp([C r h log(1/r) + rI_0]N). As δ²/h = (C_1²/2) r log²(1/r) and r h log(1/r) = 2 r log²(1/r), the sum is ≤ Ce^{-rI_0N} for C_1 large. So the number of inactive excitatory neurons is p times the number of inactive ones up to δN, and the same holds for the active ones. ∎

**6.3 The stopping step and the reference level.** Let δ_1 = 2(α+β)δ/I_0, u the first step with A_u ≤ δ_1N, and R = min{k : S_k ≥ S_u}. Death by step n implies u ≤ n. Define the reference level m:

- if R ≥ 1, m = max_{k<R} S_k. Then m < S_u ≤ S_R ≤ m + a;
- if R = 0, m is the integer with m < S_u ≤ m+1. Before u the lemma gives negative drift: -αA_E + βA_I ≤ -I_0A + (α+β)δN ≤ -I_0A/2. So e^{-sS_j} is a supermartingale up to u (outside the exceptional event) and P(S_u < -K_0N) ≤ e^{-sK_0N} ≤ e^{-rI_0N} for K_0 = I_0/s*. So only K_0N + 2 values of m matter.

In both cases every level produced before step R is ≤ m or the neuron still has its initial level, which is below m. Call a step j+1 > R *good* if S_j > m, else *bad*. This is known before the ring.

Let W_j be the set of neurons that were reset to a level > m at a step in [R,j]. At a good step the neurons outside W_j have levels ≤ m < S_j, so they are active: A_j ≥ N - |W_j|. At u the inactive neurons have levels ≥ S_u > m, so |W_u| ≥ (1-δ_1)N.

A neuron can enter W at a good step, or at a bad step by an excitatory spike that brings S above m. Between two of the latter there is a spike at a good step. So after k good steps |W| ≤ D(k) + σ(k) + 2, D(k) the number of different neurons ringing at the first k good steps and σ(k) the number of spike rings among them. As "good" is known before each ring, the rings at good steps are again independent and uniform. Let H = log(1/(δ_1+5δ)). For k ≤ HN, D(k) ≤ (1 - e^{-k/N} + δ)N and σ(k) ≤ (2rH+δ)N, except with probability Ce^{-cδ²N/H} ≤ Ce^{-2rI_0N}, and 2rH ≤ δ. The union over the at most n values of R (and K_0N+2 values of m) costs a factor Ce^{rI_0N}N. (If there are fewer than HN good steps, continue the sequence with independent uniform rings.) So outside a set of probability ≤ CNe^{-rI_0N}, after k ≤ HN good steps, at every step j with S_j > m,

 (6.1) A ≥ N - |W| ≥ (e^{-k/N} - 4δ)N,

and there are at least HN good steps in (R,u], as |W_u| ≥ (1-δ_1)N.

**6.4 The supermartingale.** Fix R = k and m, let f(S) = min(1, e^{-s(S-m)}) and

 V_j = f(S_j) exp( Σ_{good steps i ≤ j} (r/N) [I_0A_{i-1} - (α+β)δN] ), k ≤ j ≤ u.

At a good step f(S_{i-1}) = e^{-s(S_{i-1}-m)} and f(S_i) ≤ e^{-s(S_i-m)}, so the conditional mean of f(S_i)/f(S_{i-1}) is ≤ 1 + (r/N)(-αA_E + βA_I) ≤ exp(-(r/N)[I_0A_{i-1} - (α+β)δN]) by 6.2. At a bad step f(S_{i-1}) = 1 ≥ f(S_i). So V, stopped at the first failure of the inequalities in 6.2, is a supermartingale with V_k ≤ 1. A dip of S below m thus gives no gain and no loss.

At u: f(S_u) ≥ e^{-s max(a,1)}. Before u every term of the sum is ≥ 0, as A ≥ δ_1N. By (6.1) the first HN good steps give at least

 rN[ I_0(1 - e^{-H}) - 4I_0δH - (α+β)δH ] - C ≥ rI_0N[1 - C δ log(1/δ)].

So P(R = k, reference m, u ≤ n, no exceptional event) ≤ C exp(-rI_0N[1 - Cδ log(1/δ)]). Summing over k ≤ n and m,

 P(death by step n) ≤ CN(n+1) exp(-rI_0N[1 - Cδ log(1/δ)]) + CNe^{-rI_0N}.

With n = exp(rI_0N[1 - Cδ log(1/δ)] - √N) this tends to 0, so V_- ≥ rI_0[1 - Cδ log(1/δ)], and δ log(1/δ) ≤ C r^{1/2} log^{5/2}(1/r). The order of limits is N → ∞ at fixed γ, then γ → ∞. ∎

## 7. Numerical results

`rate_bounds.py` (J1 is the best value of the right side of (4.2), rounded to nearest; T the minimizer for J_2; J and J_2 are rounded up, L is rounded down):

| p, a, b | γ_c | γ | J | J1 | J_2 | T | r I_0 | L |
|---|---|---|---|---|---|---|---|---|
| 0.8, 1, 1 | 1 | 0.01 | 2.3232 | 1.2214 | 0.7740 | 2.30 | 0.1980 | 0.0362 |
| | | 0.1 | 1.0264 | 0.8130 | 0.6437 | 1.76 | 0.1818 | 0.0322 |
| | | 0.3 | 0.5291 | 0.4971 | 0.4558 | 1.01 | 0.1538 | 0.0259 |
| | | 0.7 | 0.2669 | 0.2662 | 0.2647 | 0.26 | 0.1176 | 0.0187 |
| | | 1.3 | 0.1504 | 0.1504 | 0.1504 | 0 | 0.0870 | 0.0132 |
| | | 3 | 0.0664 | 0.0664 | 0.0664 | 0 | 0.0500 | 0.0072 |
| 0.8, 1, 2 | 1.3489 | 0.1 | 0.4617 | 0.2317 | 0.1532 | 1.94 | 0.0432 | 0.0039 |
| 0.6, 2, 1 | 0.5870 | 0.1 | 0.6257 | 0.5469 | 0.4524 | 1.81 | 0.1224 | 0.0196 |

r I_0 is only the leading term of the lower bound in Theorem D as γ → ∞; it is not proved to be a lower bound at any fixed γ. The constants C and γ_0 in Theorem D are not computed; the theorem is an asymptotic statement and gives no bound at the values of γ in this table. For the three parameter sets of the table the computed minimizer is T = 0 at all tested γ > γ_c. This is not general, see Section 1.

Importance sampling of the exact model (`rate_is.py`, p = 0.8, a = b = 1, all neurons active at the start). Shown is the mean of -(1/N) log(dP/dQ) over runs that die. The J tilt uses one fixed offset; the J_2 tilt uses the best of a small grid of offsets for N ≤ 10^5, and at N = 10^6 the best offsets from N = 10^5. J and J_2 are rounded to nearest in this table:

| γ | J | J_2 | tilt | N = 10^3 | 10^4 | 10^5 | 10^6 |
|---|---|---|---|---|---|---|---|
| 0.3 | 0.5291 | 0.4557 | J | 0.665 | 0.599 | 0.563 | 0.547 |
| | | | J_2 | 0.664 | 0.616 | 0.503 | 0.483 |
| 0.2 | 0.6955 | 0.5370 | J | 0.869 | 0.788 | 0.742 | 0.718 |
| | | | J_2 | 1.058 | 1.011 | 0.726 | 0.596 |
| 0.1 | 1.0263 | 0.6437 | J | 1.292 | 1.166 | 1.092 | not run |
| | | | J_2 | 1.865 | 1.766 | 1.763 | not run |

For γ = 0.3 and γ = 0.2 the two-phase tilt goes below J at N = 10^5 and N = 10^6 respectively. For γ = 0.1 it does not up to N = 10^5; the finite-size cost of the switch between the phases is large there. Runs: 10 for N ≤ 10^4, one for N ≥ 10^5.

`rate_check.py`: the weighted sampler agrees with a direct simulation at N = 10 (z-scores 0.6, -1.7, 0.7); the one-step inequality of Section 5 in 20000 random cases; zero net flow and entropy = J_T for three tilted laws (errors < 1e-8); J_2 = 0.774, 0.7911, 0.7913 at γ = 10^-2, 10^-4, 10^-6 against J = 2.32, 5.08, 7.84; γJ/I_0 = 1.000 at γ = 100.

## 8. Premises and scope

*Premises.* `PROOFS.md`: Theorem 1 (independence of x ∈ D), (4.1), the typical start and the simple bound of its Section 7. Textbook facts: entropy inequality, Gronwall, uniform law of large numbers, optional stopping, bounded difference inequality, change of measure for point processes.

*Scope.* The exact limit at fixed γ is not determined, and J_2 is not claimed to be sharp. The variational formula of Section 2 is a heuristic. L is of order v0³ as v0 → 0, whereas J is of order v0².
