# Proofs

## 0. Model and statement

N neurons with potentials u_1, ..., u_N ≥ 0, α in (0, 1), w > 0, φ(x) = min(x, 1), γ = w/(1−α). In one step neuron j spikes with probability φ(u_j)/N; then u_j becomes 0 and every other u_i becomes αu_i + w. With the remaining probability S(u) = 1 − (1/N) Σ φ(u_j) the step is *silent* and every u_i becomes αu_i. τ is the time of the last spike.

Assume γ > 1 and let m ≥ 1 be the least integer with α^m γ < 1. Assume α^{m−1}γ ≠ 1, so α^{m−1}γ > 1 (for m = 1 this is γ > 1). Fix K ≥ γ. Initial states are in [0, K]^N; this set is invariant, since αK + w ≤ K. C denotes constants that depend on α, w, K only.

**The constant.** Consider a doubly infinite past of spikes followed by a finite word y in {0, 1}^k that begins with 0 (1 = spike, 0 = silent). Put

- B(y) = γ − w Σ_{r: y_r = 0} α^{k−r}, the potential of a neuron that never spiked. It obeys B → αB + w at a spike and B → αB at a silent step, and B(∅) = γ.
- Λ(y) = Σ_s (1 − p_s)^+, the sum over all spike times s of the past and of y, where p_s = Σ_{r > s} wα^{k−r} 1{spike at r} is the potential at the end of y of the neuron that spiked at time s and not later.

For B(y) > 1 the sum has finitely many non-zero terms, because p_s → B(y) as s → −∞. Λ* = Λ(∅) = Σ_{i≥0} (1 − γ(1−α^i))^+ ≥ 1.

Let 𝒜 be the set of words with exactly m zeros, ending with 0, beginning with 0, with B(y) < 1. For y in 𝒜 let y^{(1)} = ∅, ..., y^{(m)} be the prefixes in front of its m zeros. Let X be the Markov chain on [0, ∞) that moves from x to αx + w with probability φ(x) and to αx otherwise, and h(x) = P_x(X makes finitely many up-moves). Define

    c = Σ_{y in 𝒜} Λ(y^{(1)}) ··· Λ(y^{(m)}) h(B(y)).

**Facts.** (a) With j silent steps B(y) ≥ γ − w(1 + α + ... + α^{j−1}) = α^jγ. So with at most m − 1 silent steps B ≥ α^{m−1}γ =: 1 + 2δ with δ > 0. (b) 𝒜 is finite and contains 0^m: if the first zero of y lies D steps before its end, then B(y) ≥ α^{m−1}γ − wα^D, which is above 1 for D large. (c) h(x) = 0 for x ≥ 1, since φ = 1 there and αx + w ≥ α + w > 1. For x < 1, h(x) ≥ Π_{k≥0}(1 − α^k x) > 0. So 0 < c < ∞.

**Theorem.** Let U_0 in [1, K]^N. As N → ∞, uniformly in U_0, N^{−m} τ converges in law to an exponential variable with parameter c, and E τ = (1 + o(1)) N^m / c. For U_0 in [0, K]^N, uniformly in U_0 and for every t > 0,

    P(τ > t N^m) = (1 − e_N(U_0)) e^{−ct} + o(1),

where e_N(u) is the probability that the process started in u never has L consecutive spikes, L = ⌈κ log N⌉, κ = 1/log(1/α).

## 1. Profile

Call a time n *good* if the steps n − L + 1, ..., n were all spikes. Then a neuron with last spike i < L steps ago has potential γ(1 − α^i), and every other one is within 2Kα^L ≤ 2K/N of γ. In each step at most one neuron spikes, so at most one neuron has a given age i.

Let n0 be a good time and let y be the word of the later steps; let B_n = B(y) be computed with this word, with B = γ until the first silent step. By induction, a neuron without a spike in the last a steps satisfies |u_j − B_n| ≤ 2Kα^a + 2K/N, and a neuron with a last spike a steps ago has u_j = p_s with |p_s − B_n| ≤ Kα^a. Taking a of order log N:

(1.1) |S − (1 − φ(B_n))| ≤ C log N / N at all times after n0. In particular S ≤ C log N/N if B_n ≥ 1.

If B_n ≥ 1 + δ and N is large, then only neurons with a spike among the last i0 steps, i0 = i0(δ), can have potential below 1. Let D_n be the event that no neuron spiked twice during the i0 steps before step n. Then

(1.2) S ≤ Λ/N, with equality on D_n, where Λ = Λ(y).

(At the start of a good period L > i0 covers the past.) After a spike the last neuron to spike has potential 0, and it keeps potential 0 during silent steps that follow, so S ≥ 1/N always once a spike has occurred. A given neuron is chosen in a given step with probability at most 1/N, whatever the past. So

(1.3) P(D_n fails | history up to n − i0) ≤ i0²/N.

(1.4) From every state in [0, K]^N the time σ of the first spike satisfies P(j < σ < ∞) ≤ Kα^j/(1−α), because after j silent steps all potentials are at most Kα^j. So E[σ^p; σ < ∞] ≤ C_p for every p.

## 2. Return

**Lemma 1.** There is ρ > 0 with: from every u in [0, K]^N, with probability at least ρ, the process has a good time within 2L steps or never spikes again. So the first time Q at which one of the two holds has E Q ≤ CL.

*Proof of the first claim.* If S(u) ≥ 1/2, consider the event that all steps are silent. The average of φ(α^k u_j) is at most 1/2 for every k and at most α^kK, so the event has probability at least Π_k (1 − min(1/2, α^kK)) > 0. If S(u) < 1/2, the next step is a spike with probability at least 1/2. After a spike all neurons but one have potential at least w, so each further spike has probability at least min(w, 1)(1 − 1/N). After k0 consecutive spikes, with γ(1 − α^{k0}) > 1, all neurons but k0 have potential at least γ(1 − α^{k0}), and this stays so for all neurons but those that spiked in the last k0 steps. So each further step is silent with probability at most k0/N, and L further spikes follow with probability 1 − O(L/N).

*Proof of E Q ≤ CL.* Let R > 0 and M = sup_u E_u(Q ∧ R). Whether a spike will follow is not known at a fixed time, so restart as follows. If S(u) ≥ 1/2, restart at the first spike σ: with probability at least ρ there is none and Q = 0, and otherwise Q ≤ σ + Q', where Q' is the same time for the process after σ. With (1.4) and the strong Markov property, E_u(Q ∧ R) ≤ C + (1−ρ)M. If S(u) < 1/2, then with probability at least ρ there is a good time within 2L steps, and otherwise restart at time 2L: E_u(Q ∧ R) ≤ 2L + (1−ρ)M. So M ≤ (2L + C)/ρ for every R. ∎

If U_0 in [1, K]^N, then a neuron that has not spiked stays at potential at least 1 as long as all steps are spikes, because α + w > 1. A neuron that has spiked has potential at least 1 after k0 further spikes. So time L is good with probability 1 − O(L/N).

## 3. One cycle

A *cycle* starts at a good time. Let W be the number of the first silent step and let the *excursion* be the time from then until the next good time, or forever if there is none. In the second case the cycle is *fatal*.

**Waiting time.** During the wait S = Λ_n/N with 1 ≤ Λ_n ≤ Λ*, and Λ_n = Λ* on D_n. By (1.3) the expected number of n ≤ tN for which D_n fails is at most i0²t + i0. Let P' be the law of the process in which every step is forced to be a spike, neuron j being chosen with probability proportional to φ(u_j). Then P(W > tN) = E'[Π_{n ≤ tN} (1 − S_n)]. Under P' a given neuron is chosen with probability at most 1/(N − Λ*), so (1.3) holds with 2i0²/N, and Σ_{n ≤ tN} S_n → Λ*t in probability under P'. As S_n ≤ Λ*/N, the product converges to e^{−Λ*t} in probability and is bounded by 1, so P(W > tN) → e^{−Λ*t}. So W/N converges in law to an exponential variable with parameter Λ*, uniformly in the good state. As S ≥ 1/N, W is dominated by a geometric variable of mean N, so all moments of W/N converge as well.

The state at the first silent step satisfies D_n except with probability O(1/N): for n > i0, P(W > n − 1, D_n fails, step n silent) ≤ (Λ*/N)(i0²/N) P(W > n − 1 − i0), whose sum is O(1/N) as E W ≤ N; the first i0 steps contribute at most i0Λ*/N.

**Lemma 2.** Let p be the conditional probability of a fatal cycle given the history up to the first silent step. Then p = N^{−(m−1)} (c/Λ* + o(1)) uniformly on the event that D holds there, and p ≤ CN^{−(m−1)} always. As D fails there with probability O(1/N), the probability q of a fatal cycle satisfies q = N^{−(m−1)} (c/Λ* + o(1)), uniformly in the good state at the start.

*Proof.* Follow B_n after the first silent step until it falls below 1 (*crossing*) or a good time is reached. As long as B_n ≥ 1, a silent step has probability at most C log N/N by (1.1). Without a good time, k silent steps take at most (k + 1)(L + 1) steps. By Fact (a) crossing needs at least m silent steps, the first one included.

*Exactly m silent steps.* The word is then in 𝒜, a finite set. Before the last zero B ≥ 1 + 2δ, so (1.2) applies. If D holds at the first silent step, it holds during the whole word, up to an event of conditional probability O(1/N) that depends only on which neurons are chosen. So the word y has conditional probability N^{−(m−1)} Λ(y^{(2)}) ··· Λ(y^{(m)}) (1 + O(1/N)). If D fails at the first silent step, which has probability O(1/N), the bound S ≤ Λ/N still gives O(N^{−(m−1)}) for each word. So, together with the next case, the conditional probability of a fatal cycle given the state at the first silent step is at most CN^{−(m−1)} for every such state.

*At least m + 1 silent steps before or at crossing.* All of them occur at B ≥ 1. Choosing the times of the m silent steps after the first gives a probability of at most (CL · log N/N)^m = o(N^{−(m−1)}).

*After crossing at y in 𝒜.* Couple B_n with the chain X started in b = B(y) < 1 by using the same uniform variable for the decision between spike and silent step. By (1.1) the two differ in one step with probability at most C log N/N. Let ε > 0 and let θ be the first time with X ≤ ε or X ≥ 1. From x in (ε, 1), k0 up-moves in a row have probability at least ε^{k0} and lead to X ≥ γ(1 − α^{k0}) > 1, so θ has a geometric tail that depends only on ε. So up to a probability o(1) the coupling holds up to θ. If X_θ ≤ ε, the mean potential of the network is at most ε + C log N/N, and the probability of any later spike is at most this number divided by 1 − α. If X_θ ≥ 1, then B stays at least 1 during spikes, and by (1.1) L spikes in a row follow with probability 1 − O(L log N/N), so a good time is reached. The same two estimates for X itself give |P(X_θ ≤ ε) − h(b)| ≤ ε/(1−α). So the conditional probability that no good time follows tends to h(b) (N → ∞, then ε → 0).

Without crossing the cycle is fatal only if B_n ≥ 1 for ever and no good time occurs, which has probability 0, since each stretch of L steps with B ≥ 1 is free of silent steps with probability at least 1/2. Summing over 𝒜 and using Λ(y^{(1)}) = Λ* gives the claim. ∎

**Length of an excursion.** By Lemma 1 the expected time from the first silent step to the next good time, or to the last spike in a fatal cycle, is at most CL.

## 4. Proof of the theorem

Let G be the set of states reached by L consecutive spikes; all estimates of Section 3 are uniform over G and over these spikes. Let λ > 0, s = λN^{−m} and f(u) = E_u e^{−sτ} for u in G, with τ counted from the start of the cycle. Let W and V be the waiting time and the length of the excursion (up to the last spike in a fatal cycle, with V = −1 if no spike follows the first silent step; this changes sV by O(s) only). By the strong Markov property at the next good time,

    f(u) = E_u[e^{−s(W+V)}; fatal] + E_u[e^{−s(W+V)} f(U_{W+V}); not fatal].

As s E V ≤ CλLN^{−m} = o(N^{−(m−1)}), V changes the second term by o(N^{−(m−1)}). In the first term V changes the value by at most E[min(1, sV); fatal] ≤ s E V = o(N^{−(m−1)}). By Section 3, with g = E_u e^{−sW}, the first term is gq + o(N^{−(m−1)}) and the factor in front of f in the second term is g(1 − q) + o(N^{−(m−1)}); for m ≥ 2 this uses |E[e^{−sW}; fatal] − q| ≤ E[sW; fatal] ≤ s · CN^{−(m−1)} E W = o(N^{−(m−1)}), by the bound for every state at the first silent step in the proof of Lemma 2 and E W ≤ N.

*Case m ≥ 2.* g = 1 − sE W + O(s²E W²) = 1 − (λ/Λ*) N^{−(m−1)} (1 + o(1)). With η = N^{−(m−1)}/Λ*, sup f ≤ ηc + o(η) + (1 − η(λ + c) + o(η)) sup f, so sup f ≤ c/(c + λ) + o(1). In the same way inf f ≥ c/(c + λ) − o(1).

*Case m = 1.* g → Λ*/(Λ* + λ) and q → c/Λ*, and W and the outcome are asymptotically independent by Lemma 2. So sup f and inf f both tend to the solution of f = c/(Λ* + λ) + f (Λ* − c)/(Λ* + λ), which is c/(c + λ).

So from every good state N^{−m}τ converges in law to an exponential variable with parameter c, uniformly. For U_0 in [1, K]^N time L is good with probability 1 − o(1), and L = o(N^m). For U_0 in [0, K]^N, the time Q of Lemma 1 satisfies Q/N^m → 0 in probability; with probability e_N(U_0) no good time occurs and τ ≤ Q, and otherwise the strong Markov property applies at the first good time.

*Mean.* By the last statement there is t1 with P_u(τ > t1N^m) ≤ 1/2 for all u in [0, K]^N and N large. Let T = ⌈t1N^m⌉, let p ≥ 1 and R > 0, write ‖·‖ for the norm in L^p and M for the supremum over u in [0, K]^N of ‖τ ∧ R‖ under P_u. The event τ > T is the event that the first spike time σ after T is finite. On it τ = σ + τ', where τ' is the last spike time of the process after σ. By (1.4) at time T, the norm of (σ − T)1{σ < ∞} is at most C_p^{1/p}, and by the strong Markov property at σ the norm of (τ' ∧ R)1{σ < ∞} is at most 2^{−1/p}M. So M ≤ T + C_p^{1/p} + 2^{−1/p}M, hence M ≤ C_p' N^m for every R. So all moments of N^{−m}τ are bounded, uniformly in u and N, and N^{−m}τ is uniformly integrable. With the convergence in law, E τ = (1 + o(1))N^m/c for U_0 in [1, K]^N, and all moments of N^{−m}τ converge as well. ∎
