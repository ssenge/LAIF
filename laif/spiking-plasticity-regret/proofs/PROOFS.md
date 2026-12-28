# Proofs

Numbers in square brackets refer to the reference list of the [README](../README.md).

## 0. Setting

There are d ≥ 2 inputs. In step t = 1, …, T the inputs have rates λ_t ∈ [0, 1]^d. The neuron has weights w > 0, and p = w/|w|_1 is the vector of normalized weights. In step t input j causes an output spike with probability λ_t(j) p_t(j), and there is no output spike with probability 1 − r_t, where r_t = ⟨λ_t, p_t⟩. The regret against input i is Σ_t (λ_t(i) − r_t), and R_T is its maximum over i.

An environment is a rule that chooses λ_t before the draw of step t. It is *oblivious* if it is a fixed sequence, and *adaptive* if λ_t may depend on the past draws. Sequences and environments below may depend on the parameters of the learning rule and on T. The regret of an adaptive environment is measured along the realized sequence.

**The family F(μ, α, β).** If input B causes the output spike, p⁺ is proportional to p + α p_B^μ e_B + β1. In a step without output spike p⁺ is proportional to p + β1. Here α > 0 is the learning rate, μ ∈ ℝ the dependence on the weight, and β ≥ 0 a *relaxation* toward equal weights, which acts in every step. All rules of the family use only one piece of information: which synapse caused the output spike. *Equal start* means p = (1/d, …, 1/d) at the beginning.

μ = 1, β = 0 is the multiplicative rule w_B ← w_B(1 + α). μ = 0, β = 0 is the additive rule; it equals p⁺ = (1 − θ)p + θe_B with θ = α/(1 + α), the linear reward-inaction scheme of the theory of learning automata.

**The rule of [1]** is w_j ← w_j(1 + α(1{j = B} + Z_j)) at output spikes, with independent centred bounded noise Z_j; here |Z_j| ≤ 1. In [1] the rates are fixed and positive, and time is counted in output spikes: each step has a spike, caused by j with probability λ(j)p(j)/⟨λ, p⟩. We call this the *spike clock*, and the setting above the *time clock*. The regret uses the same formula with r_t = ⟨λ_t, p_t⟩ in both. For a rule that changes only at output spikes the first is the second with the silent steps left out.

## 1. The multiplicative rule

**Theorem 1.** Consider the rule of [1] with noise uniform on [−1, 1], any step sizes α_t ∈ (0, 1/2] fixed in advance, any initial weights and any d ≥ 2. In both clocks and for every T ≥ 1 there is an oblivious sequence with rates in {1/2, 1} and at most one switch such that E R_T ≥ T/80.

*Proof.* Let x = 1 − p_1. Sequence A has rates (1, 1/2, …, 1/2) in all steps, so E R_T ≥ (1/2) Σ E x_t. Suppose this is less than T/80. Then the average of E x over the first ⌈T/4⌉ steps is less than 1/10, so E x ≤ 1/10 after some number t_0 ≤ T/4 of steps. Sequence B equals A for t_0 steps and then has rates (1/2, 1, 1/2, …, 1/2).

Let ρ = x/(1 − x), a = α_t, h_1 = E 1/(1 + a + aZ) = ln(1 + 2a)/(2a) and h_0 = E 1/(1 + aZ) = artanh(a)/a. At a spike caused by input 1, E ρ⁺/ρ = h_1. At one caused by j ≥ 2 it is (1 + a p_j/x) h_0 ≤ (1 + a)h_0. In the second phase of B the rate of input 1 is 1/2 and the others are at most 1. So E ρ⁺ ≤ ρ in every step with (1/2)(1 − x)(1 − h_1) ≥ x((1 + a)h_0 − 1). On (0, 1/2] the function 1 − h_1 is concave and (1 + a)h_0 − 1 is convex, and both vanish at 0. So the ratio of the first to the second is at least its value at a = 1/2, which is larger than 0.473. The condition therefore holds if x ≤ x* := 0.191.

So ρ, stopped when x exceeds x*, is a nonnegative supermartingale in the second phase, and the probability that x ever exceeds x* is at most E min(1, ρ_0/ρ*) ≤ E x_0/x* < 0.53, where x_0 is the value of x at the switch. Otherwise the reward in each step of the second phase is at most 1/2 + x*/2. Compared with input 2, the first phase contributes at least −1/2 per step. So E R_T ≥ (1/2)[(3/4)(0.47)(0.809) − 1/4] T > T/80. ∎

**Theorem 2 (how long the neuron stays with the old input).** Input 1 is best before the switch and input 2 after it.
(a) Let the rule be that of Theorem 1, and let the rates after the switch be l > 0 for input 1 and anything in [0, 1] for the others. Let x_0 = 1 − p_1 at the switch and x_l = 0.473 l/(1 + 0.473 l). With probability at least 1 − x_0/x_l, 1 − p_1 stays at most x_l for ever.
(b) Let d = 2, no noise, constant α, time clock, rates (1, 0) up to the s-th output spike and (0, 1) afterwards, equal start. The expected number of steps after the switch until w_2 ≥ w_1 is s + (1 + α)((1 + α)^s − 1)/α.

*Proof.* (a) is the supermartingale argument of Theorem 1 with l in place of 1/2. (b) At the switch w_1/w_2 = (1 + α)^s. Exactly s spikes of input 2 are needed. The waiting time for spike k + 1 is geometric with success probability 1/(1 + (1 + α)^{s−k}), so its mean is 1 + (1 + α)^{s−k}. Sum over k = 0, …, s − 1. ∎

## 2. The additive rule with relaxation

**Theorem 3.** Let μ = 0, α ∈ (0, 1), β = α²/(2(1 − α)), equal start. For every adaptive environment and every i

E Σ_t (λ_t(i) − r_t) ≤ (ln d)/α + dαT/(2(1 − α)).

With α = min(1/2, √(2 ln d/(dT))) this is at most 1.5 √(2dT ln d) for every T ≥ 1.

*Proof.* Fix i and write p = p_i, λ = λ_t(i), S = r_t, u = p + β. Since ln(1 + α + dβ) ≤ α + dβ and ln(1 + dβ) ≤ dβ,

E ln(p⁺/p) ≥ λp ln(1 + α/u) + ln(u/p) − αS − dβ.

Use ln(1 + α/u) ≥ α/u − α²/(2u²), p/u = 1 − β/u, p ≤ u, and ln(u/p) = −ln(1 − β/u) ≥ β/u. This gives

E ln(p⁺/p) ≥ αλ − αS − dβ + (1/u)[β(1 − α) − α²/2],

and the bracket is 0. Sum over t; the left side telescopes to at most ln d. Divide by α. If √(2 ln d/(dT)) > 1/2, then T < 8 ln d/d, and T itself is at most 1.5√(2dT ln d). In the other case α ≤ 1/2 gives the bound. ∎

*With noise.* If in addition every weight is multiplied at output spikes by 1 + αZ_j, with Z_j independent of B and of each other, mean 0, |Z_j| ≤ 1, variance σ², and α ≤ 1/2, the bound grows by at most ασ²T. By Jensen's inequality the denominator does not get worse. In the numerator u becomes u' = p(1 + αZ) + β; v ↦ ln(1 + α/v) is convex, and E ln(u'/u) ≥ −α²σ² by ln(1 + v) ≥ v − v² for |v| ≤ 1/2. ∎

**Theorem 4 (high probability, and changing comparators).** Let μ = 0, α < 1/2, β = α²/(1 − 2α), equal start, no noise. For every adaptive environment and δ ∈ (0, 1), with probability at least 1 − δ, for all i at once,

Σ_t (λ_t(i) − r_t) ≤ [ln d + ln(d/δ)]/α + dαT/(1 − 2α).

For every sequence i_1, …, i_T with S switches, fixed in advance, with probability at least 1 − δ,

Σ_t (λ_t(i_t) − r_t) ≤ [ln d + S ln((1 + α + dβ)/β) + ln(1/δ)]/α + dαT/(1 − 2α).

With α of order √((S + 1) ln(dT)/(dT)) the second bound is of order √((S + 1) dT ln(dT)) for fixed δ.

*Proof.* With the notation above and D = 1 + dβ,

E[p/p⁺] = (p/u)(D + αS) − λαp²(D + α)/(u(u + α)) ≤ D + αS − β/u − λαp²(1 + α)/(u(u + α)).

Moreover β/u + λαp²(1 + α)/(u(u + α)) ≥ λα. It suffices to take λ = 1. After multiplication by u(u + α) the difference of the two sides is p[β(1 − 2α) − α²] + β²(1 − α) + αβ(1 − α) + α²p² ≥ 0. So E[p/p⁺] ≤ exp(dβ + α(S − λ)), and Π_t (p/p⁺) exp(α(λ_t(i) − r_t) − dβ) is a nonnegative supermartingale that starts at 1. Markov's inequality, a union bound over i and ln p_i ≤ 0 give the first bound. For the second take i = i_t. The logarithms telescope between switches, and after a step every p_i is at least β/(1 + α + dβ). ∎

**Lower bound for all rules with this information.** The neuron learns at most what a bandit algorithm learns that draws an input from p_t and sees a reward 0 or 1. So for T ≥ d the known lower bound of order √(dT) for bandits [3] applies, and Theorem 3 is optimal up to the factor √(ln d).

**Theorem 5 (no relaxation).** Let μ = 0, β = 0, equal start, constant α.
(a) For every adaptive environment and every i, E Σ_t (λ_t(i) − r_t) ≤ (ln d)/α + (d/2)((1 + α)^T − 1). With α = (ln T)/(2T) this is at most 2T ln d/ln T + (d/2)√T for T ≥ 2.
(b) For every α > 0 and T ≥ 2 there is an oblivious sequence with at most one switch and E R_T ≥ T/(384 log_2 T).

*Proof.* (a) As in Theorem 3 with β = 0, E ln(p⁺/p) ≥ αλ − αS − α²/(2p), and p_i ≥ (1 + α)^{−t}/d after t steps. Sum.
(b) Split the inputs into two groups, the second of size ⌊d/2⌋, with equal rates inside a group. For μ = 0 and β = 0 the total weight P of the second group follows the rule for two inputs, and it starts in [1/3, 1/2]. Sequence A has rates (1, 0) for the groups. Since P⁺ ≥ P/(1 + α), E R_T ≥ (1/3) Σ_{t<T} (1 + α)^{−t}, which is at least 1/(6α) if α ≥ 1/T and at least T/(3e) otherwise. This settles α ≤ 64 log_2(T)/T. It also settles T ≤ 64 log_2 T, since the first step alone costs at least 1/3.

Let T > 64 log_2 T, so T > 580, and α > 64 log_2(T)/T. Sequence B has rates (1, 0) for s = ⌊T/8⌋ steps and then (1/2, 1). In the first phase only group 1 causes spikes, with probability at least 1/2 per step. So there are at least s/4 spikes except with probability e^{−s/8}. For α ≤ 1 then P ≤ z := 2^{−αs/4}/2 ≤ 0.6 T^{−2}. For α > 1 there are at least 18 spikes and P ≤ z := 2^{−19}. In the second phase, as long as group 2 has not caused a spike, P ≤ z(1 + α)^{−k} after k spikes, and the next spike comes from group 2 with probability at most 2P. So group 2 ever causes a spike with probability at most 2z(1 + α)/α, which is below 0.01. Otherwise P ≤ z throughout, and E R_T ≥ −T/8 + 0.98 · (7/8)T · (1/2)(1 − z) > 0.3 T. ∎

**Theorem 6 (the size of the relaxation).** Let μ = 0 and equal start. For every ε ∈ [0, 1) there are c, C, α_0 > 0, depending only on ε, such that for all d ≥ 2, α ≤ α_0, 0 ≤ β ≤ εα²/2 and T ≥ C ln(1/α)/α some adaptive environment has E Σ_t (λ_t(1) − r_t) ≥ cT.

*Proof.* Let s = (1 − ε)/2, K = 43/(1 − ε), and let δ ≤ (1 − ε)/8 be fixed later. Write p = p_1, n = p/α, V = n^s, D = 1 + α + dβ. Inputs 2, …, d always get the same rate, so p is a Markov chain. The environment alternates two phases. *Waiting:* rates (1 − δ, 1, …, 1) if p ≤ 1/2 and (0, 1, …, 1) if p > 1/2, until n ≤ K. *Gaining:* rates (1, 0, …, 0) until input 1 causes a spike, for at most ⌊1/α⌋ steps.

*Waiting, n ≥ K, p ≤ 1/2.* Use (1 + z)^s ≤ 1 + sz − s(1 − s)z²/2 + sz³/3 with z = (α + β)/p, (1 + β/p)^s ≤ 1 + sβ/p, D^{−s} ≤ 1 − sα + sα² and (1 + dβ)^{−s} ≤ 1. Then

E V⁺/V − 1 ≤ −sδα(1 − p) + (sα²/(2p))[ε − (1 − δ)(1 − s) + 16/(3n)] + 2sα².

The bracket is at most −(1 − ε)/2 + δ + 16/(3K) ≤ −(1 − ε)/4. For α ≤ δ/8 this gives

E V⁺ − V ≤ −V[sδα/4 + s(1 − ε)α²/(8p)] = −α[(sδ/4)n^s + (s(1 − ε)/8)n^{s−1}] ≤ −αc_1δ^{1−s}, c_1 = s(1 − ε)/8,

by the second term for n ≤ 1/δ and the first for n ≥ 1/δ.

*Waiting, p > 1/2.* Here p can only decrease, so p ≤ 1/2 + 2α always. Another input causes a spike with probability at least 1/4, and then p is multiplied by at most 1 − α/2. So E V⁺ − V ≤ −(sα/8)(2α)^{−s}.

*Cost of a waiting phase that starts at n ≤ K + 2.* Against input 1 the regret per step is at least −δ for p ≤ 1/2 and at least −1 for p > 1/2. By optional stopping the expected cost is at most (K + 2)^s δ^s/(c_1α) + 8(K + 2)^s(2α)^s/(sα).

*Gaining.* Here p ≤ (K + 1)α, so the regret per step is at least 1/2 for small α, and the expected length is at least 1/(4(K + 1)α). The expected gain is at least 1/(8(K + 1)α). At the end n ≤ K + 2.

Choose δ, depending on ε, so that the first cost term is at most a quarter of the gain, and then α_0 so that the second is as well. Each cycle then has expected net gain at least g/α and expected length at most C'/α. In the first waiting phase the expected change of ln V is at most −sδα/8 per step for small α, and n ≥ K/(1 + α) when it ends, so its expected length is of order ln(1/α)/α. The number of cycles begun up to time T is a stopping time, and Wald's identity gives E Σ_t (λ_t(1) − r_t) ≥ (g/C')(T − C''ln(1/α)/α) − C''ln(1/α)/α − 1/α − 1. ∎

So the constant 1/2 in β ≈ α²/2 cannot be made smaller for adaptive environments and small α. For oblivious sequences this is not shown.

## 3. Only μ = 0 works

**Theorem 7.** For every μ ≠ 0 and d ≥ 2 there is a constant c = c(μ, d) > 0 such that for all α ∈ (0, 1], β ≥ 0 and T ≥ 1, with equal start, some oblivious sequence has E R_T ≥ cT for the rule F(μ, α, β).

Here α and β may depend on T, and the constants from the proof are extremely small. Put b = β/α, and A = (1, 1/2, …, 1/2), Q = (0, 1, …, 1), O = (0, …, 0). All regrets in cyclic sequences are against input 1. Per step they are (1 − p_1)/2 ≥ 0 under A, at least −1 under Q, and 0 under O.

### 3.1 μ > 0

Constants: m = min(μ, 1), θ = 1 + m/2, v = (3/4)^μ(d − 1)^{−μ}, y_1 = (v/23)^{2/m}, x_1 = y_1/2 < 1/4, κ = 3v/32, h = (3/8)^{1+μ}(d − 1)^{−μ}/2. Choose b_0 > 0 with b_0 ≤ min(1/6, y_1/2), b_0 ln(1/b_0) ≤ h/2, 32(b_0/κ)^{m/2} ≤ x_1^θ/8 and 2b_0/h ≤ x_1^θ/8. Then c = min(b_0/3, x_1^θ/64, 0.056).

**Lemma A.** Let α ∈ (0, 1], let one input, with weight x, have rate 1 and all others rate 1/2, and let β ≤ αy_1/2. While x ≤ x_1, E (x⁺)^θ − x^θ ≤ G := 2β(b/κ)^{m/2}. So the probability that x exceeds x_1 within n steps is at most (E x_0^θ + nG)/x_1^θ.

*Proof.* Let y = x + β ≤ y_1. A spike caused by x gives x⁺ ≤ y + αy^m, since x^μ ≤ x^m. No spike gives x⁺ ≤ y. A spike caused by j gives x⁺ ≤ y/(1 + αp_j^μ). By the mean value theorem and y ≤ y^m, (y + αy^m)^θ − y^θ ≤ θαy^m(2y^m)^{θ−1} ≤ 2.13 αy^{mθ}. Since 1 − (1 + z)^{−θ} ≥ z/2 for z ∈ [0, 1], the spikes of the others reduce the mean of y^θ by a factor whose distance from 1 is at least

Σ_j (p_j/2)(αp_j^μ/2) ≥ (α/4)(1 − x)^{1+μ}(d − 1)^{−μ} ≥ (3/16)αv,

by the power mean inequality. So E (x⁺)^θ ≤ y^θ[1 + 2.13 αy^{1+mθ−θ} − (3/16)αv]. Here 1 + mθ − θ ≥ m/2 and 2.13 y_1^{m/2} ≤ (3/32)v, so E (x⁺)^θ ≤ y^θ(1 − κα). By convexity y^θ − x^θ ≤ θβy^{θ−1}, so the drift is at most y^{θ−1}(θβ − καy). This is positive only for y < θb/κ, and then at most θβ(θb/κ)^{θ−1} ≤ 2β(b/κ)^{m/2}. Stop at the exit and use Markov's inequality. ∎

**Lemma B (reset).** Under the rates Q, with α ∈ (0, 1] and 0 < b ≤ b_0, from every state, E p_1 ≤ 2b/h after n = ⌊2/β⌋ steps.

*Proof.* S = 1 − p_1 satisfies S⁺ ≥ (S + (d − 1)β)/(1 + dβ), so after t steps S ≥ (1/2)(1 − (1 + 2β)^{−t}), which is at least 3/8 for t ≥ t_1 = ⌈1/β⌉, as β ≤ 1/6. From then on E p_1⁺ ≤ (p_1 + β)(1 − (α/2) Σ_{j≥2} p_j^{1+μ}) ≤ (p_1 + β)(1 − αh). After t_2 = ⌈ln(1/b)/(αh)⌉ ≤ 1/(2β) + 1 more steps E p_1 ≤ e^{−αht_2} + b/h ≤ 2b/h, and this bound is kept. Finally t_1 + t_2 ≤ 1.5/β + 2 ≤ ⌊2/β⌋. ∎

*Proof of Theorem 7 for μ > 0.*
(I) *b ≥ b_0.* Use A in all steps. Always p_j ≥ b/(1 + db), so 1 − p_1 ≥ b/(1 + 2b) and E R_T ≥ Tb_0/3.
(II) *b < b_0, βT < 16* (this includes β = 0). If A gives E R_T < cT, then E p_2 ≤ E(1 − p_1) ≤ 8c ≤ x_1^θ/8 after some t_0 ≤ T/4 steps. Switch then to rate 1 for input 2 and 1/2 for all others. By Lemma A with TG ≤ 32(b/κ)^{m/2} ≤ x_1^θ/8, p_2 exceeds x_1 with probability at most 1/4. So E R_T ≥ (1/2)[(3/4)³ − 1/4]T > 0.08 T.
(III) *b < b_0, βT ≥ 16.* Repeat: ⌊2/β⌋ steps Q, then W = ⌊14/β⌋ steps A; use A in the remainder. The first part costs at most 2/β. By Lemmas B and A, p_1 ≤ x_1 ≤ 1/4 during all of the second part with probability at least 3/4, which gains at least (3/4)(3/8)W. The net gain per cycle is at least 1.8/β, and there are at least βT/32 cycles. So E R_T ≥ 0.056 T. ∎

### 3.2 μ < 0

Let M = |μ|, ζ = min(1/(8d), (11d)^{−1/M}, 4^{1−M}/(11d)), η = ζ/4 and k = η^{M+1}.

**Lemma C.** Let α ≤ k, β ≥ 0, let all rates lie in [1/2, 1] (they may change with time), and let all p_j(0) ≥ ζ. Then some p_j falls below η within n steps with probability at most dn 2^{−k/α}.

*Proof.* Let τ be the first time that some p_i < η. Before τ, αp_i^{−M−1} ≤ 1 for all i. Fix j and let p = p_j ∈ [η, ζ), y = (1 − p)/p, K = k/α. The relaxation does not raise y⁺ here: it moves the ratio toward d − 1, and the ratio before relaxation is at least d − 1, because after a spike caused by j it is at least (1 − ζ)/(2ζ), and otherwise at least y. A spike caused by i ≠ j multiplies y by at most 1 + αp_i^{−M}/(1 − p), one caused by j by at most (1 + αp^{−M−1})^{−1}. So

E (y⁺/y)^K − 1 ≤ Σ_{i≠j} p_i[exp(kp_i^{−M}/(1 − p)) − 1] − (p/2)[1 − (1 + αp^{−M−1})^{−K}].

In the sum the exponent is at most (8/7)η ≤ 1, so the sum is at most (16/7)kd max(1, η^{1−M}). With ln(1 + z) ≥ 0.69z on [0, 1] and 1 − e^{−z} ≥ z(1 − z/2), the second term is at most −0.22 kζ^{−M}. By the choice of ζ the total is at most 0. So y^K is a supermartingale while p_j ∈ [η, ζ), before τ.

When p_j enters this zone from above, y is at most 2y(ζ), where y(ζ) = (1 − ζ)/ζ, and p_j < η needs y ≥ 4y(ζ). So each entry leads below η with probability at most 2^{−K}, and there are at most n entries for each j. ∎

*Proof of Theorem 7 for μ < 0.* Choose α_0 ≤ k so small that 1 + 2^{k/(2α)}/(dα) ≤ L := ⌊2^{k/α}/(2d)⌋ for α ≤ α_0, then b_0 ≤ 0.01 small and T_0 large, depending only on μ and d, as required below. For T ≤ T_0 the first step under A costs at least 1/4 ≥ T/(4T_0). Let T > T_0.

For β > 0 let n_0 = ⌈ln 2/ln(1 + dβ)⌉ ≤ 1 + 1/(dβ). During n_0 steps O there are no spikes, and afterwards all p_j ≥ 1/(2d) ≥ ζ, from every state.

(i) *b ≥ b_0.* Repeat: m steps A, then n_0 steps O, with g = (ln 2)(4d)^{−M} and m = max(1, ⌊g/α⌋). While all p_j ≥ 1/(4d), one step gives p_j⁺ ≥ min(p_j/(1 + α(4d)^M), 1/d). So at the times of the A-steps all p_j ≥ 1/(4d), and the regret per A-step is at least 1/16. Since n_0 + m ≤ C_0m with C_0 = 2 + 2/(db_0g), and A comes first in each cycle, E R_T ≥ T/(16C_0).

(ii) *b < b_0, α ≤ α_0, b ≥ 2^{−k/(2α)}.* Repeat: L steps A, then n_0 ≤ L steps O. By Lemma C, 1 − p_1 ≥ η with probability at least 1/2 at each A-step. At least T/2 steps are A-steps, so E R_T ≥ ηT/8.

(iii) *b < b_0, and α > α_0 or b < 2^{−k/(2α)}.* If b > 0, then 1/α ≤ C_1 ln(1/b) with C_1 = C_1(μ, d). Let n_1 = ⌈4β^{−1/2}⌉, n_2 = ⌈(4/α²) ln(1/b)⌉ and W = ⌊α/(104b)⌋, with W = ∞ for b = 0. Choose b_0 so that n_1 + n_2 ≤ W/16 and b/α ≤ 0.007. This is possible, because n_1 + n_2 is at most of order (ln(1/b)/b)^{1/2} + ln³(1/b), and W at least of order 1/(b ln(1/b)).

*Case T ≥ n_1 + n_2 + W.* Repeat: n_1 + n_2 steps Q, then W steps A; use A in the remainder. Under Q, from every state, S = 1 − p_1 is at least (1/2)(1 − (1 + 2β)^{−t}) ≥ βt/2 after t ≤ n_1 steps. An output spike has probability S, so there is none in n_1 steps with probability at most exp(−βn_1(n_1 − 1)/4) < 1/20. At a spike S⁺ ≥ α/2, and S⁺ ≥ min(S, 1/2) always, so S ≥ α/2 for the rest of the part. There E p_1⁺ ≤ (p_1 + β)(1 − α²/4), since every p_j^{−M} ≥ 1. After n_2 steps E p_1 ≤ 5b/α, and P(p_1 > 1/2) ≤ 10b/α. Under A from p_1 ≤ 1/2: as long as input 1 has caused no spike, p_1 ≤ 1/2, and another input causes one with probability at least 1/4. So z_t = E[p_1; input 1 has caused no spike] satisfies z⁺ ≤ (z + β)(1 − α/8), hence z ≤ 13b/α, and input 1 causes a spike within W steps with probability at most 13/104 = 1/8. With probability at least 3/4 none of these three events happens, and each A-step has regret at least 1/4. The net gain per cycle is at least 3W/16 − W/16 = W/8, a cycle has at most (17/16)W steps, and there are at least T/(2 · (17/16)W) cycles. So E R_T ≥ T/17.

*Case T < n_1 + n_2 + W.* Then bT ≤ α/97, also for b = 0. If α ≤ α_0 and T ≤ L, A and Lemma C give E R_T ≥ ηT/4. Otherwise 1/α ≤ max(1/α_0, log_2(4dT)/k). Use Q for s = ⌊T/8⌋ steps, then A. In the first phase S ≥ 1/2, so E p_1 ≤ e^{−αs/4}/2 + 4b at its end. In the second phase input 1 ever causes a spike with probability at most (8/α)E p_1(s) + 8bT ≤ 4e^{−αs/4}/α + 32/(97T) + 8/97 < 1/4, if T_0 is so large that αs ≥ 4 ln(64/α). So E R_T ≥ (3/4)(1/4)(7/8)T − T/8 > T/27. ∎
