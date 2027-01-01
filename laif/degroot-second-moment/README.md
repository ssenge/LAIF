# The second moment of the weights in the asynchronous DeGroot dynamics

1 January 2027. Status: written proofs, with numerical checks.

## Question

In the asynchronous DeGroot dynamics every vertex of a network holds an opinion and has a Poisson clock of rate 1. When the clock of a vertex rings, its opinion is replaced by a weighted average of the opinions of its neighbours, with fixed weights P. The opinion of a vertex o at time t is a weighted average of the initial opinions, with random weights m_t(v). The sum of their squares measures how much single vertices still dominate.

Assume, as in [1], that the k-step transition probabilities of P are at most C₀/√k, for all k ≤ |V|² if V is finite and for all k if V is infinite. This covers random walks on connected graphs of bounded degree and lazy walks on finite Eulerian digraphs of bounded degree. In [1, Proposition 3.5] it is shown that the expected sum of squares is at most t^(-α) for large t, with some universal α > 0. For reversible chains with a bounded ratio of the stationary weights the order t^(-1/2) is proved there. It is conjectured that α can be taken arbitrarily close to 1/2 for all chains, and [1, Remark 4.13] expects that a bound on martingales with a polynomial dependence on the size of the steps is sufficient for this.

## Results

1. **The conjecture of [1] holds in the following form, with the exponent 1/2 up to logarithms.** For every chain as above, reversible or not, on a finite or infinite vertex set V,

   E Σ_v m_t(v)² ≤ t^(-1/2)·(log t)^7 for t₀(C₀) ≤ t ≤ |V|².

   The same bound holds for the probability that two walks which use the same clocks, and otherwise move independently, are at the same vertex at time t, for any two starting points. The power -1/2 cannot be improved, as the walk on the integers shows [1].

2. **Martingales with large steps.** Let S be a martingale with steps of size at most r, where r ≥ 1, and with conditional variances in [c, 1], where 0 < c ≤ 1. For 0 < δ ≤ 1/2, a = (c/2)(1 - 3δ/2) and n ≥ 2,

   sup_x P(S_n = x) ≤ 3·(132·r²·log n/(δ²n))^a.

   If 1 - c ≤ A/log n and n ≥ 8, the bound is 73·e^(A/2)·r·(log n)^(3/2)·n^(-1/2). So the dependence on r is polynomial, as asked for in [1]. In [1] the bound is used with some positive exponent, taken from [3]. For steps of bounded size, the exact exponent is described in [2, Corollary 1.1]; it is at least c/2 and tends to 1/2 as c → 1, and the constant depends on r in a way that is not specified. If the conditional variances are fixed in advance, a bound of order r^20/√n follows from [5].

3. **Large weights are unlikely.** In the same generality, for 0 < ε ≤ 1 and t₀(C₀, ε) ≤ t ≤ |V|²,

   P(m_t(v) ≥ ε for some v) ≤ exp(-c·t^(1/4)·(log t)^(-7/2)),

   where c > 0 depends on C₀ and ε. In [1, Theorem 3.3] this is shown for infinite V with exp(-t^β) for some universal β > 0. For reversible chains with a bounded ratio of the stationary weights the exponent 1/2 is reached in [4].

## Idea

*Result 2.* Let s be the remaining time plus a constant s₀. The function s^(-a)·exp(-y²/(2(1+δ)s)) of the distance y to the target can only decrease on average along the martingale, as long as y is small compared with s/r. The enlarged variance 1+δ absorbs the error from large steps. Paths that leave this region and still hit the target are rare by Freedman's inequality.

*Result 1.* As in [1], the difference of the numbers of steps of two walks is a martingale that stands still while the walks are at the same vertex. Some small exponent α is enough to start. Then in a window of (log t)^C steps the walks are together only for a small fraction of the time, with an error probability smaller than any fixed power of t. So the variance is close to its maximum, and result 2 gives the exponent 1/2.

*Result 3.* A high moment of m_t(v) is the probability that d walks with the same clocks are all at v. With d of order t^(1/4), up to logarithms, most of the walks are mostly apart by result 1. Their clocks can then be replaced by independent ones at a small cost.

## Scope

- The value of t₀ is not computed, and it is very large.
- The power of the logarithm is not optimized. Whether it is needed for chains that are not reversible is open.
- For such chains, the best exponent in result 3 lies between 1/4 and 1/2 if all chains under the assumption are considered; the upper end is from [4].
- For fixed c < 1 the exponent c/2 in result 2 is not optimal when the steps are bounded: the exact exponent is larger [2].
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks (`python sim/check.py`)

## References

1. D. Elboim, Y. Peres, R. Peretz. The asynchronous DeGroot dynamics. Random Structures and Algorithms, 2024. arXiv:2209.05764
2. S. N. Armstrong, O. Zeitouni. Local asymptotics for controlled martingales. Annals of Applied Probability 26, 2016. arXiv:1402.2402
3. O. Gurel-Gurevich, Y. Peres, O. Zeitouni. Localization for controlled random walks and martingales. Electronic Communications in Probability 19, 2014. arXiv:1309.4512
4. [How long can one opinion dominate in the asynchronous DeGroot dynamics?](../degroot-weight-tail/)
5. J. R. Lee, Y. Peres, C. K. Smart. A Gaussian upper bound for martingale small-ball probabilities. Annals of Probability 44, 2016. arXiv:1405.5980
