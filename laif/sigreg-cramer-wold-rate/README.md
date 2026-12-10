# SIGReg and the multivariate embedding law: the rate of the Cramér–Wold step

2026-12-10

SIGReg [1] pushes the law P of the embeddings towards the standard normal law G in R^d by testing one-dimensional
projections ⟨θ, z⟩ along random unit directions θ with a weighted characteristic-function statistic

    D_w(θ) = ∫ |φ_{⟨θ,z⟩}(t) − e^{−t²/2}|² w(t) dt,   w(t) = e^{−t²/2}.

The Cramér–Wold theorem says that P = G when every projection is normal. Rates for the embedding law built on it need a
quantitative version of this step; in [3] it is used to give a polynomial rate in the number of slices M and the batch
size N for the entropy gap |h(P) − h(G)|, and the authors flag this step as the one that is only classical in its
qualitative form (Remark 3 of [3]). Quantitative Cramér–Wold bounds for transport and Zolotarev distances, in terms of
the same distances between projections, are given in [4, 5]; here the statistic is a weighted characteristic-function
distance averaged over directions, and the rates are for the L² distance between densities. The size of the statistic
for anisotropic Gaussian laws at finite batch size is computed in [6]. This folder works out what the step can give.

- Averaged over uniformly random directions, the statistic is exactly a kernel discrepancy between P and G [2], so for
  freshly drawn directions no Cramér–Wold argument is needed for the mean, and the dependence between the directions
  of one draw (for instance an orthonormal frame) does not change it.
- For any fixed finite set of directions there are laws with exactly normal projections on all of them, at positive
  total-variation distance from G (a classical fact; an explicit family below).
- With the weight e^{−t²/2}, the averaged statistic S controls the squared L² distance between the densities only at
  the logarithmic rate (log 1/S)^{−β} over a Sobolev ball of order β, and this rate is attained. A weight with
  polynomial tails (1 + t²)^{−α} gives the polynomial rate S^{2β/(2α+2β+d−1)}.
- There are laws P_R with normal-looking slices whose averaged statistic decays like e^{−cR²} while the entropy gap
  stays above a fixed positive constant.
- For the entropy gap itself, over laws with a bounded density and Gaussian-type tails: the gap is at most a power of
  the L² distance, so it decays like a power of log(1/S_w) with the weight e^{−t²/2} and like a power of S_w with the
  weight (1 + t²)^{−α}. The logarithmic rate is attained by laws that are invariant under rotations, whose
  projections all have the same law, so the regularity of the projected densities over the sphere does not help.
  For rotation-invariant laws without a smoothness budget, the expected batch statistic at batch size N matches its
  value under G up to O(N^{−2}) while the entropy gap stays above a fixed constant.
- This hints at a possible gap in Proposition 4 of [3], which states the rate O(M^{−2α/(d−1)}) + O(N^{−1/2}) with α
  the regularity of the projected densities on the sphere. Propositions 6 and 8 below suggest that its constants need
  to depend on the smoothness of the density, and that with such a budget the attainable rate in N is logarithmic for
  the weight used by SIGReg.

## Results

Notation: p and g are the densities of P and G, f = p − g, f̂ its Fourier transform, and for directions drawn
uniformly from the sphere the averaged statistic is

    S_w(P) = E_θ D_w(θ) = ∫_{R^d} |f̂(ξ)|² W(ξ) dξ,   W(ξ) = w(|ξ|) / (|S^{d−1}| |ξ|^{d−1})

(polar coordinates; the kernel form of [2]). The smoothness budget is ‖f‖²_{H^β} = (2π)^{−d} ∫ (1 + |ξ|²)^β |f̂|² ≤ K².

**Proposition 1 (fixed directions).** Let d ≥ 2, θ_1, …, θ_M unit vectors and v_i ⊥ θ_i. For ψ the density of
N(0, s²I) with s < 1, the function f = ∂_{v_1} ⋯ ∂_{v_M} ψ integrates to zero along every hyperplane orthogonal to each
θ_i, so P = G + εf (ε > 0 small enough that P ≥ 0) has exactly normal projections on θ_1, …, θ_M and P ≠ G.
For d = 2, M = 5 equally spaced directions and s = 0.6: total-variation distance 0.14, the projections on the five
directions agree with N(0, 1) to grid accuracy and the projections on other directions differ by 0.02 to 0.09.

**Theorem 2 (splitting bound).** For every radius R > 0,

    ‖f‖²_2 ≤ (2π)^{−d} |S^{d−1}| R^{d−1} S_w(P) / min_{t ≤ R} w(t) + K² (1 + R²)^{−β}.

For w(t) = e^{−t²/2}, 0 < S_w < 1 and R = √(log(1/S_w)) this gives

    ‖f‖²_2 ≤ C_d (log 1/S_w)^{(d−1)/2} √S_w + K² (1 + log 1/S_w)^{−β},

so ‖f‖²_2 = O(K² (log 1/S_w)^{−β}). For w(t) = (1 + t²)^{−α} with α > 1/2, optimizing R gives
‖f‖²_2 = O(K^{2(2α+d−1)/(2α+2β+d−1)} S_w^{2β/(2α+2β+d−1)}).

**Theorem 3 (the logarithmic rate is attained).** Let f_R = ε ψ(x) sin(R⟨u, x⟩) with |u| = 1, ψ the density of
N(0, s²I), 0 < s < 1 and ε ≤ s^d, so that G + f_R is a probability density. Then

    S_w(f_R) ≤ ε² e^{−cR²} (1 + (π/(s² + 1/2))^{d/2}),   c = s²/(2s² + 1),

while ‖f_R‖²_2 ≥ (ε²/2) ‖ψ‖²_2 (1 − e^{−s²R²}) and ‖f_R‖_{H^β} ≤ C ε (1 + R²)^{β/2}. Choosing ε ∝ K R^{−β} and
R² = log(1/η)/c gives laws in the Sobolev ball with S_w ≤ C'η and ‖f_R‖_2 ≥ c' K (log 1/η)^{−β/2}, matching
Theorem 2 up to constants. The polynomial weight is matched in the same way, with S_w(f_R) of order ε² R^{−(2α+d−1)}.

**Proposition 4 (entropy).** For f_R as in Theorem 3 with ε fixed, S_w(G + f_R) → 0 like e^{−cR²}, while the entropy
gap h(G) − h(G + f_R) tends to the positive limit ∫ (E_φ Φ(g + εψ sin φ) − Φ(g)) dx, Φ(x) = x log x, by averaging the
fast oscillation over its phase φ and strict convexity of Φ. For d = 2, s = 0.6 and ε = 0.9 s²: entropy gap 0.0382,
0.0475, 0.0477, 0.0477, 0.0477 at R = 2, 4, 6, 8, 10 (limit 0.0477), while e^{−cR²} falls from 0.43 to 8.1 × 10^{−10}.

**Remark (kernels with heavy tails in space).** The inverse multiquadric kernel considered in [2] decays polynomially
in space, but its spectral density decays exponentially, so Theorems 2 and 3 apply with e^{−R} in place of e^{−R²/2}
and the rate stays logarithmic. A polynomial rate needs a kernel of finite smoothness: the weight 1/(1 + t²) gives the
slice kernel π e^{−|u|}.

**Theorem 5 (entropy gap from the L² distance).** Let p ≤ B and E_P e^{a|x|²} ≤ m with 0 < a < 1/2, η = ‖f‖_2 and
γ = 4a/(1 + 2a) < 1. Then

    h(P) − h(G) = −KL(P ‖ G) + (E_P|x|² − d)/2,

and there are C, η₀ depending on d, a, m, B with |h(P) − h(G)| ≤ C η^γ log(1/η) for η ≤ η₀.
Proof. The identity is −∫ p log p = −∫ p log(p/g) − ∫ p log g. On the ball of radius ρ, u log u ≤ (u − 1) + (u − 1)²
with u = p/g bounds the KL part by ∫_{|x|>ρ} g + (2π)^{d/2} e^{ρ²/2} η²; outside it, p log(p/g) ≤ p (log B +
(d/2) log 2π + |x|²/2), and the tail moment gives O((1 + ρ²) e^{−aρ²}). The moment term is at most ρ² |B_ρ|^{1/2} η
plus a tail of the same order. The choice ρ² = 4 log(1/η)/(1 + 2a) balances e^{ρ²/2} η² = e^{−aρ²} = η^γ.
With Theorem 2: for w(t) = e^{−t²/2}, |h(P) − h(G)| = O((log 1/S_w)^{−βγ/2} log log(1/S_w)); for w(t) = (1 + t²)^{−α},
|h(P) − h(G)| = O(S_w^{βγ/(2α+2β+d−1)} log(1/S_w)).

**Proposition 6 (the logarithmic rate for rotation-invariant laws).** Let j_d(r) = Γ(d/2) (2/r)^{(d−2)/2} J_{(d−2)/2}(r),
so that j_d(R|x|) is the Fourier transform of the uniform probability measure on the sphere of radius R, and let

    f_R = ε ψ(x) (j_d(R|x|) − a_R − b_R |x|²),   ψ(x) = e^{−|x|²/(2s²)}, s < 1,

with a_R, b_R → 0 fixing mass 1 and E|x|² = d. Then P_R = G + f_R is invariant under rotations, so its projections on
all directions have the same law and every set of directions, fixed or random, independent or not, gives the same
statistic. Since |j_d| ≤ 1 and ψ(x) e^{|x|²/2} ≤ 1, |f_R| ≤ g/2 once ε (1 + |a_R| + |b_R| 2s²/(e(1 − s²))) ≤ (2π)^{−d/2}/2 (d ≥ 2); f̂_R is concentrated within distance of order
1/s of the sphere of radius R, so S_w(P_R) ≤ C ε² e^{−c'R²} for w(t) = e^{−t²/2}, and h(G) − h(P_R) = KL(P_R ‖ G) ≥
(1/3) ∫ f_R²/g ≥ c ε² R^{−(d−1)}. Hence |h(P_R) − h(G)| ≥ c (log 1/S_w)^{−(d−1)/2}; with a smoothness budget K at order
β > (d−1)/2, ε ∝ K R^{(d−1)/2−β} gives |h(P_R) − h(G)| ≥ c K² (log 1/S_w)^{−β}. For d = 2 and s = 0.6, at R = 7, 9, 11,
13: S_w = 6.3 × 10^{−8}, 5.9 × 10^{−11}, 9.1 × 10^{−15}, 1.3 × 10^{−18} and entropy gap 2.61, 2.06, 1.69, 1.44 × 10^{−3},
so the product of the gap with (log 1/S_w)^{1/2} stays between 0.0092 and 0.0106.

**Proposition 7 (finite M and N).** Let Ŝ be the mean of the batch statistic D̂_N over M directions drawn uniformly and
N samples. Since E[D̂_N(θ) | θ] = D_w(θ) + (1/N) ∫ w (1 − |φ_θ|²) ≥ D_w(θ), the statistic is bounded by 4 ∫ w, and one
sample moves it by at most (8/N + 4/N²) ∫ w, Hoeffding's inequality over the directions and the bounded-difference
inequality over the samples give, with probability at least 1 − δ,

    S_w ≤ Ŝ + C_w (√(log(2/δ)/M) + √(log(2/δ)/N)).

So a training statistic at its null level certifies ‖f‖²_2 at the rate (log min(M, N))^{−β} and the entropy gap at
the rate (log min(M, N))^{−βγ/2}, up to log log factors, with the weight e^{−t²/2}, against polynomial rates in
min(M, N) with the weight (1 + t²)^{−α}.

**Proposition 8 (the expected statistic).** E_P D̂_N(θ) − E_G D̂_N(θ) = D_w(θ) + (1/N) ∫ w (e^{−t²} − |φ_θ|²), and
|φ_θ|² − e^{−t²} = 2 e^{−t²/2} Re(φ_θ − e^{−t²/2}) + |φ_θ − e^{−t²/2}|², so

    |E_P Ŝ − E_G Ŝ| ≤ S_w + (2/N) (∫ w e^{−t²})^{1/2} S_w^{1/2} + S_w/N.

For the rotation-invariant laws f_R = ε ψ(x)(cos(R|x|) − a_R − b_R |x|²), S_w → 0 by the Riemann–Lebesgue lemma while
the entropy gap stays bounded below (d = 2, s = 0.6, ε = 0.07: gap 0.0084 to 0.0106 for R = 4 to 12, S_w from
1.6 × 10^{−5} to 1.9 × 10^{−7}). Choosing R with S_w ≤ N^{−2} gives, for every N, a law with identical projections in all
directions whose expected batch statistic equals that of G up to O(N^{−2}) and whose entropy gap is at least 0.008.

## Scope

Theorems 2 and 3 concern the averaged statistic over uniformly random directions, at the population level; the
Monte Carlo error of M directions adds to it (Proposition 7). Theorem 5 assumes a bounded density with Gaussian-type
tails, and its exponent γ < 1 makes the upper rates of the entropy gap weaker than the lower ones by the factor γ/2;
the dichotomy between the two weights, logarithmic against polynomial, holds at both ends. The rates are stated for the L² distance of densities; total variation
follows from L² on a ball together with a tail moment. Proposition 1 and the general principle behind Theorems 2 and 3
are classical (finitely many projections do not determine a law; severely against mildly ill-posed recovery). What
is specific here is the statement for the SIGReg statistic and its weight.

## Lean

`lean/SigregRate/Split.lean` (Lean 4, Mathlib), standard axioms only (`lean/axioms.txt`):

- `split_bound`: on any measure space, if `∫ F W ≤ S`, `∫ F A ≤ K²`, `W ≥ m > 0` on a set `B` and `A ≥ a > 0` off `B`,
  with `F, W, A ≥ 0`, then `∫ F ≤ S/m + K²/a`. This is the core of Theorem 2.
- `gauss_rate`: the Gaussian-weight form of Theorem 2 on a normed space, with `A = (1 + ‖ξ‖²)^β`, the bound
  `W ≥ e^{−R²/2}/(c R^k)` on the ball of radius `R = √(log(1/S))`, and conclusion
  `∫ F ≤ c R^k √S + K²/(1 + log(1/S))^β`.
- `split_bound_content`: the bound of `split_bound` is attained (two atoms, one paid by each budget).
- `gauss_rate_content`: the hypotheses of `gauss_rate` hold with a nonzero `F`.

Not formalized: the polar-coordinate identity for S_w (cited from [2]), the polynomial rate, Theorem 3,
Theorem 5, Propositions 1, 4, 6, 7 and 8.

## Simulations

`sim/` (NumPy, SciPy, SymPy; each script asserts its claims):

- `fixed_dirs.py`: Proposition 1 for d = 2, M = 5, exact derivatives.
- `sphere_avg.py`: the averaged statistic against its closed form in d = 3 (Monte Carlo within 1.7 %), and the spread
  over i.i.d. directions against orthonormal frames (0.0019 and 0.0018 at M = 48).
- `rates.py`: the splitting bound for 5 radii and 5 frequencies in d = 2; −log S_w ≈ 0.218 R² for the Gaussian weight
  (Theorem 3: c = 0.209) and S_w ∝ R^{−3.2} for α = 1 (Theorem 3: R^{−3}).
- `entropy_gap.py`: Proposition 4.
- `radial_shell.py`: Proposition 6 for d = 2: rotation-invariant laws, mass and second moment exact, |f| ≤ g/2,
  S_w and the entropy gap at R = 3 to 15; the fitted exponent of the gap in log(1/S_w) is −0.65 (−1/2 predicted).
- `radial.py`: Proposition 8 for d = 2: S_w → 0 while the entropy gap converges to 0.0106.

## References

1. R. Balestriero, Y. LeCun. LeJEPA: provable and scalable self-supervised learning without the heuristics.
   arXiv:2511.08544, 2025.
2. E. Zimmermann, H. Wiltzer, J. Szeto, D. Alvarez-Melis, L. Mackey. KerJEPA: kernel discrepancies for Euclidean
   self-supervised learning. arXiv:2512.19605, 2025.
3. F. Arnez, A. Gomez-Villa. The SIGReg objective as variational free energy: a theoretical active-inference account
   of JEPA world models. arXiv:2607.13612, 2026.
4. S. G. Bobkov, F. Götze. Quantified Cramér-Wold continuity theorem for the Kantorovich transport distance.
   arXiv:2412.10276, 2024.
5. S. G. Bobkov, F. Götze. A quantitative Cramér-Wold theorem for Zolotarev distances. Electronic Journal of
   Probability, 2026, arXiv:2506.17745.
6. R. Das, P. Chaudhari. LeJEPA features are not isotropic, and should not be. arXiv:2611.31216, 2026.
