# Agnostic learning from mixture-of-superpositions examples

29 Nov 2026

## Result

Mixture-of-superpositions (MOS) quantum examples were introduced in [1, Definition 8]. For a distribution D over
{0,1}^n x {0,1}, a labelling f is drawn by sampling each label f(x) independently from the conditional label distribution
of D, and the example is the mixed state rho_D = E_f |psi_f><psi_f| with |psi_f> = sum_x sqrt(D_X(x)) |x, f(x)>.

| Task | Previous best bound | This folder |
|---|---|---|
| Distribution-independent agnostic learning of a class of VC dimension d from MOS examples | Omega(d/(eps^2 log d) + log(1/delta)/eps^2) [1, Theorem 17]; matching upper bound O((d + log(1/delta))/eps^2) by measuring in the computational basis | Omega(d/eps^2), so Theta((d + log(1/delta))/eps^2) |

Whether the log d factor can be removed is asked after [1, Theorem 17] and as Open Problem 4 in [2]. It can: MOS examples
give no sample advantage over classical examples in this setting, up to constant factors.

**Theorem.** There is a constant d_0 such that for every concept class of VC dimension d >= d_0, every eps in (0, 1/4) and
every delta in (0, 1/8), an (eps, delta)-agnostic learner from MOS examples needs Omega(d/eps^2) copies.

Together with the confidence term Omega(log(1/delta)/eps^2) of [1, Theorem 17] and the classical upper bound, the MOS agnostic
sample complexity is Theta((d + log(1/delta))/eps^2).

## Proof

Take the hard family of [3, Theorem 3.7]: a set {s_1, ..., s_d} shattered by the class, D_X uniform on it, and for
a in {0,1}^d the label of s_i equal to a_i with probability (1 + eta)/2, where eta = 4 eps.

**Lemma 1 (MOS example as a noisy pure example).** In the label basis |+>, |->,
rho_a = q |phi_a><phi_a| + (1 - q) tau with q = (1 + eta^2)/2, tau = (I_d/d) (x) |-><-| and
|phi_a> = sqrt(1 - alpha) |u>|+> + sqrt(alpha) |chi_a>|->, where |u> = d^{-1/2} sum_i |i>,
|chi_a> = d^{-1/2} sum_i (-1)^{a_i} |i> and alpha = eta^2/(1 + eta^2).

*Proof.* Write |f(i)> = (|+> + (-1)^{f(i)} |->)/sqrt 2, so |psi_f> = (|u>|+> + |chi_f>|->)/sqrt 2. The labels are
independent with E(-1)^{f(i)} = eta (-1)^{a_i}, hence E|chi_f> = eta |chi_a> and E|chi_f><chi_f| = (1 - eta^2) I/d + eta^2 |chi_a><chi_a|
(the diagonal is 1/d, the off-diagonal entries are eta^2 (-1)^{a_i + a_j}/d). Collecting terms gives the claim.

The map Lambda(sigma) = q sigma + (1 - q) tr(sigma) tau is a channel that does not depend on a, and rho_a = Lambda(phi_a).
So t MOS examples are rho_a^{(x)t} = Lambda^{(x)t}(phi_a^{(x)t}). By data processing, the mutual information between a
(uniform) and the examples is at most the mutual information I_t(alpha) for t copies of the pure ensemble {phi_a}.

The ensemble {phi_a} has exactly the form of the agnostic superposition examples in [3, proof of Theorem 3.7]
(there with alpha = (1 - sqrt(1 - 16 eps^2))/2); the spectrum of the averaged state and the entropy bound there depend on
alpha only. For t = nu d/(2 alpha) with a small constant nu and d >= d_0, that bound gives I_t(alpha) < (1 - h(3/8)) d,
while any (eps, delta)-agnostic learner for the family forces mutual information at least (1 - h(3/8)) d
[3, Eq. (3.5)]; the latter step uses only the distributions D_a, not the type of example. Hence
t >= nu d/(2 alpha) = nu d (1 + 16 eps^2)/(32 eps^2) = Omega(d/eps^2).

## Checks

- `sim/decomposition.py`: Lemma 1 checked exactly for d = 2..5, three values of eta and every a (asserts).

## Status and scope

- Claim: written proof; Lemma 1 is checked numerically on small cases. The entropy bound of [3, Theorem 3.7] is used as
  stated there.
- Not formalized: Lemma 1, the data-processing step and the entropy bound.

## References

[1] Classical Verification of Quantum Learning, arXiv:2306.04843 (ITCS 2024).
[2] The Quantum Learning Menagerie, arXiv:2602.01054.
[3] Optimal lower bounds for Quantum Learning via Information Theory, arXiv:2301.02227.

## Use of AI

The results, proofs and scripts were developed with Claude Opus 5.5 (Anthropic).
