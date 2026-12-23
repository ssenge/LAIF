# Exactly one uninvadable equilibrium in large random Lotka-Volterra communities

23 Dec 2026

## Result

A community of $S$ species follows $\dot x_i=x_i\big(1-x_i+K(Gx)_i\big)$, where $G$ has independent $N(0,1/S)$ entries and $K$ is the interaction strength. An equilibrium $x\ge0$ is *uninvadable* if $1-x_i+K(Gx)_i\le0$ for every absent species, which means $x=(1+KGx)_+$.

The theorems describe the limit $S\to\infty$. Communities of realistic size can behave differently: for $K=1.2$ and $1.35$, 26 to 37 % of the simulated communities with 4 to 12 species have no uninvadable equilibrium or several (table of `sim/count.py` below), and for $K=1.35$ the iteration found none in 40 % of the samples with 400 species.

Known before: for $K<1/\sqrt2$ there is, almost surely for all large $S$, exactly one uninvadable equilibrium, and the dynamics converge to it from every positive start [3, 13], because the symmetric part of $I-KG$ is then positive definite. In that range the truncated Gaussian law of the abundances is proved, also for elliptic matrices and unequal growth rates [5]; related models are treated in [4, 6, 7]. For fixed $K>1/\sqrt2$ the equilibrium, the law of the abundances and the proportion of vanishing species are listed as open questions in the preprint of the review [3, Table 1], and convergence of the proportion of survivors is called open in [4] for symmetric matrices. The value $\sqrt2$ and the law come from calculations in statistical physics [1, 2], and the number of equilibria beyond the transition was computed there with the replicated Kac-Rice method [11, 12]. For correlated interactions uniqueness was known for $K<1/\sqrt{2(1+\gamma)}$ [3, 13], and the law in that range [5]; between this value and $\sqrt2/(1+\gamma)$ the existence of a stable equilibrium is noted as not granted in [5, Remark 3.5]. The results here are proofs of existence and uniqueness up to $\sqrt2/(1+\gamma)$, and of the law and local stability for $\gamma=0$ up to $\sqrt2$.

| Result | Statement | Status |
|---|---|---|
| Existence and uniqueness | For each fixed $K<\sqrt2$ there is exactly one uninvadable equilibrium, with probability at least $1-C_KS^{5/2}e^{-c_KS}$ ([proof](uniqueness.md)) | Claim; simulations |
| Correlated interactions | The same for Gaussian $G$ with $\mathrm{Cov}(G_{ij},G_{ji})=\gamma/S$, diagonal variance $(1+\gamma)/S$ and all other pairs independent: for each fixed $\gamma\in(-1,1)$ and $K<\sqrt2/(1+\gamma)$ there is exactly one uninvadable equilibrium, with probability at least $1-Ce^{-cS}$ ([proof](uniqueness-correlated.md)) | Claim; simulations |
| Law and local stability | With probability tending to 1, its abundances have the truncated Gaussian law known from the cavity calculation [1, 2], the fraction of surviving species tends to $\varphi^*$ with $K^2\varphi^*<1$, and all eigenvalues of the linearization have negative real part ([proof](local-stability.md)) | Claim; simulations |
| Unequal growth rates | The same for growth rates $r_i\ge0$ that do not depend on $G$, with an empirical law that converges weakly and with second moments to $\nu\ne\delta_0$, for every $K<\sqrt2$. Uniqueness holds at once for up to $e^{cS}$ rate vectors fixed in advance, for some $c>0$, with empirical laws in one compact set of laws without $\delta_0$ ([uniqueness](uniqueness-rates.md), [law and stability](local-stability.md)) | Claim |

If culling lowers growth rates but keeps them nonnegative and is fixed in advance, the last row applies to it: many plans can be compared, and each has exactly one uninvadable outcome.

Not covered: convergence of the dynamics to the equilibrium from every start when $K\ge1/\sqrt{2(1+\gamma)}$, the law, local stability and unequal growth rates for correlated interactions beyond that value, $|\gamma|=1$, culling that reacts to the abundances, and $K\ge\sqrt2/(1+\gamma)$.

## Idea of the uniqueness proof

The map $x\mapsto x-(1+KGx)_+$ has degree 1 unless $x=(sKGx)_+$ has a nonzero solution for some $s\in[0,1]$. Averaging over sign changes of the species bounds the probability of that by $2^{1-S}\sum_k\binom Sk\,\mathbb E\,\#\{\text{real eigenvalues}\ge1/K\text{ of a }k\times k\text{ block}\}$, which is exponentially small exactly because half of the species make a block of spectral radius $K/\sqrt2<1$. So the numbers of solutions with positive and negative determinant differ by 1. An exact formula for the expected number of solutions with negative determinant has a nonpositive exponent that vanishes at one point only, the cavity solution, and there a Gaussian comparison inequality makes a negative determinant exponentially unlikely. For correlated interactions the expected determinant is controlled in a different way: the exact density of two parameters of $(I-KG)^{-1}\mathbf 1$ has total mass 1, which bounds the determinant in it at the right exponential rate.

## Simulations

- `sim/equilibrium.py`: the solution of $x=(1+KGx)_+$ near the iteration for $S\le400$, from $\mathbf 1$ and from 6 random starts per sample. For $K=0.8$, $1.0$ and $1.2$ the fraction of survivors agrees with $\varphi^*$, the rightmost eigenvalue of $-I+KG$ on the survivors is negative in all samples, and the random starts gave no second solution for $K\in\{0.8,1,1.2,1.35\}$.
- `sim/large.py`: samples in which the iteration found an uninvadable equilibrium, out of all samples. The iteration can miss an equilibrium, so these are lower bounds on the share of samples that have one:

| $S$ | 100 | 400 | 800 | 1600 | 3200 |
|---|---|---|---|---|---|
| $K=1.2$ | | 30/30 | 16/16 | 8/8 | |
| $K=1.35$ | 32/60 | 24/40 | 18/24 | 10/12 | 5/5 |
| $K=1.5>\sqrt2$ | | 0/20 | 0/12 | 0/6 | |

For $K=1.35$ the shares are 53 %, 60 %, 75 %, 83 % and 100 % for $S=100,400,800,1600,3200$, the last from 5 samples only. Close to $\sqrt2$ the limit needs large $S$. In one sample with $K=1.35$, $S=800$ the rightmost eigenvalue of $-I+KG$ on the survivors was $0.002$.
- `sim/smin.py`: the smallest singular value of $I-KD_tG$ along the iteration, up to $t=64$, against a diagonal matrix that does not depend on $G$.
- `sim/count.py`: all uninvadable equilibria of small communities, by enumeration of the possible sets of survivors. Share of samples with exactly one:

| $S$ (samples) | $K=0.6$ | $K=1$ | $K=1.2$ | $K=1.35$ | $K=1.6>\sqrt2$ |
|---|---|---|---|---|---|
| 4 (4000) | 0.992 | 0.833 | 0.723 | 0.653 | 0.546 |
| 8 (1500) | 0.999 | 0.884 | 0.744 | 0.633 | 0.468 |
| 12 (60) | 1.000 | 0.933 | 0.683 | 0.683 | 0.400 |

For $K\ge1.2$ these sizes are too small to show the limit.
- `sim/uniqueness_check.py`: the integral formula (7) of the uniqueness proof against enumeration for $S=2$, and its exponent on a grid for six values of $K$ up to 1.4.
- `sim/correlated_check.py`: the exponent of the proof for correlated interactions on a grid for $\gamma=\pm0.2,\pm0.6,\pm0.95$, and its density formula against samples.

## Scope

Gaussian interactions with mean 0, independent except for the correlation $\gamma$ within a pair in the second row of the table (the self-interaction includes the Gaussian term $KG_{ii}$), equal self-regulation, and growth rates that do not depend on the interactions. The theorems are about $S\to\infty$ for fixed $K$, with no uniformity as $K\to\sqrt2$. The constants of the proofs are extremely small and give no useful size of $S$. In small communities several uninvadable equilibria or none are common for $K\ge1.2$, see the table of `sim/count.py`. Local stability means that all eigenvalues have negative real part; no bound on their distance from 0 that is free of $S$ and no size of the basin of attraction is given. Not formalized: all statements.

## References

1. G. Bunin, Ecological communities with Lotka-Volterra dynamics, Physical Review E 95 (2017) 042414. [doi:10.1103/physreve.95.042414](https://doi.org/10.1103/physreve.95.042414)
2. T. Galla, Dynamically evolved community size and stability of random Lotka-Volterra ecosystems, Europhysics Letters 123 (2018) 48004. [doi:10.1209/0295-5075/123/48004](https://doi.org/10.1209/0295-5075/123/48004)
3. I. Akjouj, M. Barbier, M. Clenet, W. Hachem, M. Maïda, F. Massol, J. Najim, V. C. Tran, Complex systems in ecology: a guided tour with large Lotka-Volterra models and random matrices, Proceedings of the Royal Society A (2024). [doi:10.1098/rspa.2023.0284](https://doi.org/10.1098/rspa.2023.0284), preprint [arXiv:2212.06136](https://arxiv.org/abs/2212.06136)
4. I. Akjouj, W. Hachem, M. Maïda, J. Najim, Equilibria of large random Lotka-Volterra systems with vanishing species: a mathematical approach, Journal of Mathematical Biology 89 (2024) 61. [doi:10.1007/s00285-024-02155-z](https://doi.org/10.1007/s00285-024-02155-z)
5. M.-Y. Gueddari, W. Hachem, J. Najim, Elliptic approximate message passing and an application to theoretical ecology, Random Matrices: Theory and Applications (2025). [doi:10.1142/s2010326325500182](https://doi.org/10.1142/s2010326325500182)
6. M. Clenet, M.-Y. Gueddari, Approximate message passing for block-structured ecological systems, [arXiv:2603.01774](https://arxiv.org/abs/2603.01774) (2026).
7. W. Hachem, Approximate message passing for sparse matrices with application to the equilibria of large ecological Lotka-Volterra systems, Stochastic Processes and their Applications (2023). [doi:10.1016/j.spa.2023.104276](https://doi.org/10.1016/j.spa.2023.104276)
8. K. R. Davidson, S. J. Szarek, Local operator theory, random matrices and Banach spaces, Handbook of the Geometry of Banach Spaces (2001). [doi:10.1016/s1874-5849(01)80010-3](https://doi.org/10.1016/s1874-5849(01)80010-3)
9. Z. D. Bai, Y. Q. Yin, Limiting behavior of the norm of products of random matrices and two problems of Geman-Hwang, Probability Theory and Related Fields (1986). [doi:10.1007/bf00324852](https://doi.org/10.1007/bf00324852)
10. S. Geman, A limit theorem for the norm of random matrices, The Annals of Probability (1980). [doi:10.1214/aop/1176994775](https://doi.org/10.1214/aop/1176994775)
11. V. Ros, F. de Roy, G. Biroli, G. Bunin, A. M. Turner, Generalized Lotka-Volterra equations with random, nonreciprocal interactions: the typical number of equilibria, Physical Review Letters (2023). [doi:10.1103/physrevlett.130.257401](https://doi.org/10.1103/physrevlett.130.257401)
12. V. Ros, F. de Roy, G. Biroli, G. Bunin, Quenched complexity of equilibria for asymmetric generalized Lotka-Volterra equations, Journal of Physics A: Mathematical and Theoretical (2023). [doi:10.1088/1751-8121/ace00f](https://doi.org/10.1088/1751-8121/ace00f)
13. M. Clenet, H. Ferchichi, J. Najim, Equilibrium in a large Lotka-Volterra system with pairwise correlated interactions, Stochastic Processes and their Applications (2022). [doi:10.1016/j.spa.2022.08.004](https://doi.org/10.1016/j.spa.2022.08.004)
