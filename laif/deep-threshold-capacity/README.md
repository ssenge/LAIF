# The number of functions of a deep threshold network: when is the capacity formula exact to leading order?

29 December 2026. Status: written proofs, with a numerical check of the construction. The failure of the formula in result 2 is also proved in Lean for one family of sizes.

## Question

A layered network of linear threshold gates has n_1 inputs, layers of n_2, ..., n_L units, and full connections between neighbouring layers. Its capacity C(n_1, ..., n_L) is the binary logarithm of the number of different functions {0,1}^{n_1} → {0,1}^{n_L} that it computes when all weights and thresholds vary. In [1] it is shown that, if n_j > 18 log₂(L n_k) for all j < k ≤ L, the capacity is, up to a constant factor, the cubic polynomial

Φ = Σ_{k=1}^{L-1} min(n_1, ..., n_k) n_k n_{k+1}.

The upper bound holds with constant 1. Section 14.2 of [1] asks: "Is this formula asymptotically tight?", that is, whether C(n_1, ..., n_L) = (1+o(1)) Φ as some or all of the layer sizes grow. In [1] this is shown for one hidden layer and one output unit, if log n_2 = o(n_1).

## Results

**1. The formula is exact to leading order when no hidden layer is exponentially wide.** Along any sequence of networks with

- max over 1 ≤ j < k ≤ L-1 of log₂(n_k)/n_j → 0, and
- max over 1 ≤ j ≤ L-1 of (1 + log₂ L)/n_j → 0,

C(n_1, ..., n_L) = (1+o(1)) Φ. The depth L may grow, and there is no condition on the number n_L of outputs. Examples:

- equal widths: C(n, ..., n) = (1+o(1)) (L-1) n³ for n → ∞ and log L = o(n);
- fixed depth and layer sizes that grow and are polynomially related, in any order, with bottlenecks allowed.

**2. For very wide layers it can fail by a constant factor.** For 0 < c < 1, n_2 = ⌊2^{cn}⌋ and p outputs with p/n → ∞ as n → ∞,

C(n, n_2, p) = (1-c+o(1)) n n_2 p, while Φ = (1+o(1)) n n_2 p.

For c < 1/18 and p = n², all size conditions of the formula in [1] hold for large n. So in the full range of these conditions, the constant factor cannot be replaced by 1+o(1).

**3. A necessary condition.** If n_k ≤ 2^{min(n_1, ..., n_k)} for k ≤ L-1 and min(n_1, ..., n_{L-1}) → ∞, then C = (1+o(1)) Φ is possible only if Σ_k n_k n_{k+1} log₂ n_k = o(Φ).

## Idea

*Result 1.* It has to be shown that the threshold functions of nearly all units can be chosen independently and still give different network functions. A few input bits select a layer and one unit in it. Each unit that can be selected has weights that are the sum of a large fixed part and a small free part. The fixed part normally decides the output. Then the first layers carry a fixed, rich set of states forward, whatever the free parts are. In the selected layer, the fixed part of the selected unit is tied on many of these states, so there its output shows the free part, and a separate channel carries this one bit to the output. The reserved bits and units are a vanishing share of every non-output layer. The number of threshold functions on the states is then bounded below by the slicing theorem of [1] and by the asymptotic count of threshold functions on the cube [2].

*Result 2.* The second layer takes at most 2^n different states in dimension n_2 = 2^{cn}. On 2^n points in this dimension there are at most about 2^{n_2 (n - log₂ n_2)} threshold functions, which gives the factor 1-c for each output.

## Lean

`lean/ThresholdCapacity` (Lean 4 with Mathlib, only the standard axioms) contains the part of result 2 that shows the failure of the formula, for the sizes n = 40k, n_2 = 2^k, p = n²:

- `capacity_gap`: for every k ≥ 10 these sizes satisfy the size conditions stated there (those of [1] for these layers), and C(n, 2^k, n²) ≤ (1 - 1/60) Φ;
- `not_tendsto_one`: hence C/Φ does not tend to 1 along this family;
- `ncard_netFunctions_le`: the bound on the number of network functions for all n, n_2, p, from the VC dimension of half-spaces (`vcDim_traces_le`) and the Sauer-Shelah lemma of Mathlib;
- `one_lt_ncard_netFunctions`: for p ≥ 1 the class contains more than one function, so the capacity is positive.

Not formalized: result 1, result 3, and in result 2 the lower bound, the exact constant 1-c and general c and p.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): Theorems 1 to 3 with an error bound for Theorem 1
- `lean/`: the Lean project with `axioms.txt`
- `sim/check.py`: builds the network of result 1 for a small size with explicit weights and checks the read-out for every free unit

## Scope

The statements are asymptotic. The error in result 1 is at most a constant times the two maxima above, plus the error in the count of threshold functions on the cube [2]. If log₂ n_k for a hidden layer k is not small compared with some earlier n_j, or log₂ L with some non-output n_j, the exact constant is open in general. The smallest open case is one hidden layer of 2^{cn} units, 0 < c < 1, with one output, where the constant lies between (1-c)² and 1. The proofs use the upper bound, the counting lemma and the slicing theorem of [1], and the theorem of [2]. The script checks the construction, not the asymptotics.

## Importance

To our knowledge, this answers the question of [1] for all sizes in which hidden layers are not exponentially wide compared with earlier layers and log L is small compared with every non-output layer, and shows that a condition of this kind is needed.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## References

1. P. Baldi, R. Vershynin. The capacity of feedforward neural networks. Neural Networks 116, 2019. arXiv:1901.00434
2. Yu. A. Zuev. Asymptotics of the logarithm of the number of threshold functions of the algebra of logic. Soviet Mathematics Doklady 39, 1989
