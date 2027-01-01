# The loss barrier between two-layer ReLU networks after permutation decays like (M/m)²

Written 22 Dec 2026.

## Setting

The teacher-student model is that of [1]. The input x is uniform on the unit sphere of R^d, the teacher is f*(x) = Σ_{j≤M} σ(x_j) with σ = ReLU and 2 ≤ M ≤ d, and the student with m ≥ M hidden units is f_W(x) = Σ_{i≤m} σ(w_i·x), with loss L(W) = ½ E (f_W − f*)². The global minima are the matrices W in which every row is r e_j with a type j ≤ M and a mass r > 0, or zero, and in which the masses of each type sum to 1 ([1], Lemma 2). For two global minima W, W' and a permutation π of the hidden units, let

B_π = sup_{0≤λ≤1} L(λW + (1−λ)πW'), B = min_π B_π,

the barrier for π and the barrier modulo permutation. The natural scale is the loss of the zero network, L₀ = ½ E f*², which lies between M²/(4πd) and M²/(4d).

Under the distribution of [1] (Assumption 3) the numbers of neurons per type are 1 plus a multinomial vector with m − M trials and equal probabilities, and the masses of each type are uniform on the simplex. As in Appendices A.1 and B.1 of [1], the two minima are independent, and the masses of different types are independent given the counts. Theorem 6 of [1] gives the upper bound O(m^(−1/2)) for the barrier after the permutation of its Algorithm 1, with the additional approximation that the matched share of the mass is the same for all types and both minima.

## Results

For a permutation π let S_π = Σ min(r_p, s_p), summed over the pairs p matched by π whose two neurons have different types, where r_p and s_p are their masses (a zero neuron has mass 0). Let S = min_π S_π.

**Theorem 1 (any two global minima, any permutation).** 0.0043 S_π²/d ≤ B_π ≤ 0.41 S_π²/d. Hence 0.0043 S²/d ≤ B ≤ 0.41 S²/d. Since S is the value of a linear assignment problem, the barrier modulo permutation is computable up to a constant factor in polynomial time, and so is a permutation that attains it up to this factor.

**Theorem 2 (rate).** Under this distribution there are absolute constants 0 < c < C with c (M/m)² ≤ E B / L₀ ≤ C (M/m)² for all m ≥ 2M; the upper bound holds for all m ≥ M. For a fixed teacher the expected barrier is therefore of order m^(−2), and no permutation does better.

**Theorem 3 (width alone is not enough).** For all m ≥ 2M there are two global minima with B ≥ c' L₀ for an absolute constant c' > 0. So the decay in Theorem 2 is a property of typical minima and not of all of them.

## Proofs

**Path formula.** Both networks equal f*, so f* = λ f_W + (1−λ) f_{πW'}. Hence f* − f_{λW+(1−λ)πW'} = Σ_p h_p, where a pair of neurons r e_j and s e_l contributes

h_p = σ(λr x_j) + σ((1−λ)s x_l) − σ(λr x_j + (1−λ)s x_l).

If j = l, or if one of the neurons is zero, then h_p = 0. If j ≠ l, then σ(a) + σ(b) − σ(a+b) = min(|a|, |b|) for ab < 0 and 0 otherwise, so h_p = min(λr|x_j|, (1−λ)s|x_l|) on x_j x_l < 0 and 0 elsewhere. All h_p are nonnegative.

**Theorem 1.** In this proof p runs over the matched pairs of different types only, since h_p = 0 for the others. Put μ_p = min(λr_p, (1−λ)s_p) and Σ_λ = Σ_p μ_p. Write (x_j, x_l) = ρ(cos θ, sin θ), with θ uniform and independent of ρ, E ρ² = 2/d and E ρ⁴ = 8/(d(d+2)). By Hölder's inequality E ρ ≥ (E ρ²)^(3/2) (E ρ⁴)^(−1/2) ≥ d^(−1/2). Since min(a|cos θ|, b|sin θ|) is at least min(a,b) min(|cos θ|, |sin θ|) and at most min(a,b) max(|cos θ|, |sin θ|),

- E h_p ≥ μ_p d^(−1/2) (2−√2)/π, and
- E h_p² ≤ μ_p² (1/2 + 1/π)/d.

By Jensen's inequality L = ½ E(Σ h_p)² ≥ ½ (Σ E h_p)² ≥ 0.0173 Σ_λ²/d, and by the triangle inequality in L² also L ≤ ½ (1/2 + 1/π) Σ_λ²/d ≤ 0.41 Σ_λ²/d. Finally Σ_λ ≤ S_π for every λ, and Σ_λ = S_π/2 for λ = 1/2.

**Two bounds on S.** Let k_j and k'_j be the numbers of neurons of type j and assume that there are no zero neurons.

- (Upper) Match as many neurons of equal type as possible, and leave the smallest k_j − k'_j neurons of W unmatched for every type with k_j > k'_j. Then S ≤ Σ_j U_j, where U_j is the sum of the (k_j − k'_j)⁺ smallest masses of type j in W.
- (Lower) Every permutation has at least n = ½ Σ_j |k_j − k'_j| pairs of different types. The smaller neurons of these pairs are distinct, so for every t > 0 at most N_t of them have mass below t, where N_t is the number of all neurons of both networks with mass below t. Hence S ≥ t (n − N_t).

**Theorem 2.** Let κ = m/M, N = m − M and p = 1/M, so that Np = κ − 1. Then X = k_j − k'_j is a sum of N independent symmetric variables with values in {−1, 0, 1} and variance 2p(1−p). With v = E X² = 2Np(1−p) we have E X⁴ ≤ v + 3v² ≤ 14κ².

*Upper bound.* Fix the counts k = k_j and u = (k_j − k'_j)⁺; note that u < k. If u = 0, then U_j = 0. Let u ≥ 1. A uniform point of the simplex is (E_i/ΣE)_i for independent standard exponential variables E_i, and it is independent of ΣE. So E U_j² = E V²/(k(k+1)), where V is the sum of the u smallest E_i. If u ≤ k/2, then V ≤ u E_(u), and E_(u) is a sum of u independent exponential variables with means at most 2/k, so E V² ≤ 8u⁴/k² and E U_j² ≤ 8u⁴/k⁴. If u > k/2, then U_j ≤ 1 < 16u⁴/k⁴. So E U_j² ≤ 16 E (u/k)⁴. On k ≥ κ/2 we use (u/k)⁴ ≤ 16X⁴/κ⁴, with expectation at most 224/κ². On k < κ/2 we use u/k ≤ 1 and P(k < κ/2) ≤ 16 E(k−κ)⁴/κ⁴ ≤ 64/κ². Together E U_j² ≤ 4608/κ², so E S² ≤ M Σ_j E U_j² ≤ 4608 M²/κ², and Theorem 1 gives the claim.

*Lower bound.* Let κ ≥ 2. As p ≤ 1/2, v ≥ κ − 1 ≥ 1 and E X⁴ ≤ 4v², so by Hölder's inequality E|X| ≥ v^(3/2)/(2v) = √v/2 ≥ √(κ/8), and E n = (M/2) E|X| ≥ M√κ/6. A mass of a type with k neurons is below t < 1 with probability 1 − (1−t)^(k−1) ≤ kt, so E N_t ≤ 2Mt E k² ≤ 3Mtκ². For t = κ^(−3/2)/36 this is at most M√κ/12, and E S ≥ t M√κ/12 = M/(432κ). With E S² ≥ (E S)² and Theorem 1 the claim follows.

**Theorem 3.** Let h = ⌊M/2⌋ and e = ⌊(m−M)/h⌋ ≥ 2. In W the types 1, ..., h have e + 1 neurons of mass 1/(e+1) each and all other types have one neuron of mass 1. In W' the types h+1, ..., 2h have e + 1 neurons of mass 1/(e+1) and all other types have one. The remaining z = m − M − eh < h rows are zero in both networks. A permutation has at most M pairs of equal type, since every type has one neuron in at least one of the networks, and at most 2z pairs with a zero neuron. So at least m − M − 2z = eh − z > (e−1)h pairs have different types and positive masses, each with min(r_p, s_p) ≥ 1/(e+1). Hence S ≥ h(e−1)/(e+1) ≥ h/3 ≥ M/9, and B ≥ 0.0043 M²/(81 d) ≥ 0.0002 L₀ by Theorem 1.

## Lean

All three theorems are proved in Lean (`lean/`, library `PermBarrier`) with the standard axioms only (`lean/axioms.txt`) and without unproved hypotheses: the statements carry only the conditions on M, d and m. The constants differ from those above and are stated here.

- `PermBarrier/Defs.lean`: the uniform distribution on the sphere, the networks, the loss, the barrier as a supremum over the segment, and the assignment cost. A `Student` is a weight matrix of the form described in the Setting section, given by the type and the mass of each neuron. A zero neuron has mass 0.
- `loss_student`, `loss_nonneg`: every `Student` has loss 0 and no weight matrix has a smaller loss, so these are global minima.
- `barrier_bounds`: Theorem 1 with the constants 1/1000 and 1, for any two students and every permutation.
- `exists_large_barrier`: Theorem 3 with c' = 1/100000. `loss_zero_pos` shows that the loss of the zero network is positive, so the bound has content.
- `expected_barrier_rate` (`PermBarrier/Rate.lean`): Theorem 2 with unspecified absolute constants, for m = M + N: the lower bound for N ≥ M, the upper bound for all N ≥ 0. The distribution is given explicitly: M neurons cover all types, the types of the other N are independent and uniform, and the masses of each type are independent standard exponential variables divided by their sum. `integrable_minBarrier` shows that the expectation is that of an integrable function.
- `cost_lower`, `exists_perm_cost_le`: the two bounds on S. `ExpLemmas.lean` and `Counts.lean` contain the moment bounds for the masses and for the numbers of neurons per type.

Not formalized: that every global minimum has the form of a `Student` ([1], Lemma 2), the sharper constants of Theorems 1 and 3, and the statement that the assignment problem is solvable in polynomial time.

## Script

`sim/barrier_rate.py` (numpy and scipy, fixed seed, asserts, closed form of the loss): Theorem 1 for 450 sampled pairs of minima with M ∈ {4, 8, 16} and m/M between 2 and 32, for the best permutation of the assignment problem and for a random one; the two bounds on S; the averages of S m/M² and of the relative barrier times (m/M)²; and the family of Theorem 3. The supremum over λ is taken on a grid of 11 points that contains λ = 1/2.

## Scope and limits

- The input distribution, the orthonormal teacher directions and the output weights fixed to 1 are those of [1]. The distribution of the minima in Theorem 2 is Assumption 3 of [1], with the independence stated above; it is not derived from a training algorithm.
- The constants of Theorem 2 are explicit in the proof and far from sharp.
- That there are no other global minima is Lemma 2 of [1], taken there from earlier work. The proofs use only that the matrices above are global minima.
- The Lean library uses Lean v4.36.0-rc1 and the Mathlib revision d875a8de5222f62cf1c2fafc7984588adadc990a (`lean/lake-manifest.json`).

## References

1. K. Zhan, P. Li, L. Wu. Analyzing the Role of Permutation Invariance in Linear Mode Connectivity. AISTATS 2025, arXiv:2503.06001.
