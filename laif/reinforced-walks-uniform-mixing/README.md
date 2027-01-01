# Step-reinforced random walks mix at a rate proportional to 1 − α on every finite group

## Problem
Take a finite group G and a law μ on G. The walk S_n = X_1X_2…X_n starts with X_1 drawn from μ. At each later time, with probability α the step X_n repeats a uniformly chosen earlier step, and with probability 1 − α it is a fresh sample of μ. The basic assumption is that the ordinary walk with step law μ is irreducible and aperiodic. Let U be the uniform law on G.

Proposition 1.3 of [1] shows ‖P(S_n = ·) − U‖_TV <= Cρ^((1−α)n) with C = C(G, μ) and ρ = ρ(G, μ, α) in (0, 1). This is bound (2) there. The text then says:

> We believe that the constant ρ in (2) can be chosen to be independent of α ∈ [0, 1).

So the question is whether, for fixed G and μ, one rate works for all strengths of the memory. It was also posted on 1 January 2027 as Physics Commons issue 17992 [3], which is still in review there.

## Previous best
All from [1]. Γ is the support of μ, d_∞(n) = max_g | |G|·P(S_n = g) − 1 |, t_mix(ε) and t_∞(ε) are the mixing times in total variation and in d_∞, and the superscript shows the value of α.

- **Proposition 1.3**: the bound above under the basic assumption, with ρ depending on α. Its proof gives a rate that is uniform for α <= α_0 < 1, so the open part is α → 1.
- **Theorem 1.6**: d_∞(n) <= Cρ^((1−α)n) with C and ρ independent of α, if in addition ΓΓ⁻¹ generates G. This holds if Γ is symmetric, or a union of conjugacy classes, or contains the identity. Remark 4.1 gives in this case an explicit bound that is uniform in α. The condition can fail: Remark 1.3 there gives S_3 with Γ = {(12), (132)}.
- **Proposition 1.7**: if μ is a class function, t_mix^(α)(ε) <= (1/(1−α))·max{8·t_mix^(0)(ε/2), 18·log(4/ε)} + 1. For sequences of such walks with t_mix^(0)(ε/2) → ∞ for every ε in (0, 1), the limsup of t_mix^(α)(ε)/t_mix^(0)(ε/2) is at most (1+α)/(1−α).
- **Proposition 1.8**: if μ is symmetric, t_mix^(α)(ε) <= (C/(1−α))·log(|G|/ε)/γ_*, with γ_* the absolute spectral gap and C an absolute constant.
- **Proposition 1.9**: if μ(e) >= μ_0 for some μ_0 in (0, ½], t_∞^(α)(ε) <= (C(μ_0)/(1−α))·∫ du/(uΦ²(u)) over 4/|G| <= u <= 8/ε, with Φ the isoperimetric profile.

## Result
The answer is **yes**, for every finite group under the basic assumption alone.

1. **One rate for all α, with an explicit constant** (Theorem 2). For all α in [0, 1) and n >= 1,

   d_∞(n) <= 2|G|·exp(−c(1−α)n), c = μ_* / (2048·m_0²(1+m_0)(2+m_0(m_0−1))·D²).

   Here μ_* is the smallest positive value of μ, m_0 <= log_2|G| is a number for which the elements u⁻¹v, with u and v products of m_0 elements of Γ, generate G, and D <= |G| − 1 is the diameter of G for these generators. So c depends only on G and μ.
2. **Comparison with the walk without reinforcement** (Theorem 3). Let T be the transition operator of the ordinary walk on functions with mean zero, and τ the first m with ‖T^m‖ <= ½. Then τ <= t_mix^(0)(¼), and with an absolute constant C (3·10⁴ is enough)

   t_∞^(α)(ε) <= C·τ(1+ατ)²/(1−α)·log(2|G|/ε) + 1.

   μ need not be symmetric or a class function, and it need not charge the identity. For α < ½, Theorem 4 gives a bound in total variation with one factor 1+ατ in place of two, plus a term that depends on the size of Γ.
3. **More general memory and unitary representations** (Theorem 1'). The same method bounds the norm of E[π(X_1)…π(X_n)] for any unitary representation π of a countable group. The copied time may have any law with weights at most A/(n−1) at time n, for a fixed A. The copy probability may vary in time up to α, and copies may be transformed by maps that are independent of the other random choices, for example inverted as in elephant walks. For class functions, symmetric μ and μ with an atom at the identity, bounds with transformed copies and conditional on any past are already in [5], Proposition 6.2.

## Idea of the proof
- **Keep old copies random.** Look at a last stretch of the walk. Given everything before it, a step that copies from before the stretch is an independent draw from the past steps. Only copies from inside the stretch create dependence, and these are few if the stretch is short enough. So many blocks of m consecutive independent steps remain, with no loss as α approaches 1.
- **Compare each block with the ordinary walk.** In such a block every step has a law ν >= (1−α)μ. Lemma 1 shows that if m ordinary steps contract the mean-zero functions, then m steps with such laws also contract, with a gain proportional to 1 − α.
- **Some m always works.** A single step may not contract at all. A short group argument (Lemma 4) shows that irreducibility and aperiodicity give contraction after at most log_2|G| steps.

## Scope and limits
- **The constants are not optimised.** In the example on S_3 the rate seen in the numerical test is between 0.34 and 0.69, far better than c.
- **Where the results of [1] are better.** For class functions, Proposition 1.7 has one factor t_mix^(0) and no log|G|. For symmetric μ, Proposition 1.8 is the case m = 1 of our bound with a better constant (the proof in [1] gives C = 20); this case is their method and not new. Whenever ΓΓ⁻¹ generates G, Remark 4.1 of [1] has much better constants than our case m = 1; Theorem 3 can still be stronger there, if P_μ is not normal, ‖T‖ is very close to 1 and τ is small. For the question on ρ, what is new is the range α → 1 for the other supports. If μ(e) >= μ_0 > 0, Proposition 1.9 of [1] and Proposition 6.2 of [5] contain Theorem 3 up to constants once α is bounded away from 0 (see PROOF.md, Section 1). For α = 0 Theorem 3 is standard.
- **Open:** whether τ(1+ατ)² can be replaced by τ for general μ.
- The factor 1/(1−α) cannot be avoided in general; this is Remark 1.4 of [1].
- On some graphs Theorem 3 is far from the truth. On cycles of odd length L, with steps ±1 and fixed α > ½, [1] gives a mixing time of order at most L^(1/α), much smaller than our bound.
- For compact groups the method gives convergence only in L² of the starting point, for functions averaged over the walk, and only if ‖T^m‖ < 1 for some m.
- How far the sources were read: [1] Sections 1.1 to 4.4, not the proofs for cycles and hypercubes in Sections 4.5 and 4.6; [2] the remarks on finite groups, the rest by keyword; [3] with its one comment; [4] and related work on time-inhomogeneous chains only as cited in [1]; [5] Section 6. Zenodo was covered only through OpenAlex.
- To our knowledge, Theorem 2 is new for α → 1 when ΓΓ⁻¹ does not generate G, and Theorem 3 is new for α > 0 when ΓΓ⁻¹ does not generate G, and otherwise only where 1/(1−‖T‖) is large compared with τ(1+ατ)² and the isoperimetric bounds do not apply or are weaker. If P_μ is normal (this includes symmetric μ and class functions), Remark 4.1 of [1] already gives the better factor τ in place of τ(1+ατ)². Lemma 1 is elementary, and something like it may exist under another name; we present it as a tool. The program is support only and no part of a proof. Not peer reviewed.

## Files
- PROOF.md: complete proofs, comparison with [1], open points, credit.
- sim/check.py: exact tests of the block structure and the group argument on small cases, and floating-point tests of the other lemmas and of the decay on S_3 (numpy; about seven seconds).

## References

- [1] Mixing times of step-reinforced random walks. arXiv 2604.07207v3 (2026).
- [2] Transition probabilities of step-reinforced random walks. arXiv 2604.07227 (2026).
- [3] GitHub, repository OpenRSI-Foundation/physics-commons, issue 17992, 1 January 2027.
- [4] Convergence of some time inhomogeneous Markov chains via spectral techniques. Stochastic Process. Appl. 117(8), 961–979 (2007).
- [5] Cover times and ranges of elephant random walks. arXiv 2609.17264 (2026).
