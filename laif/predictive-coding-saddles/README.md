# Saddles of the predictive coding energy in deep linear networks

28 December 2026

Predictive coding trains a network in two steps: the hidden activities relax until an energy is minimal, then the weights follow the gradient of this equilibrated energy F. For deep linear networks it was shown in [1] that the origin and all other critical points with W_L = 0 and W_{L−1}⋯W_1 = 0 are strict saddles of F, that is, the Hessian has a negative eigenvalue there. The squared error has a flatter saddle at the origin if there are two or more hidden layers. (A saddle is non-strict if its Hessian is positive semidefinite, so that a descent direction is visible only in higher derivatives.) Based on this and on experiments it was conjectured in [1] that all saddles of F are strict. For three square layers and standard basis inputs a proof was given in [2], which asks about larger depth, narrower layers and general data.

This page answers these questions. It gives all critical points of F for any depth, any widths and any data, and the exact condition on the data and the widths under which the conjecture holds. It holds for almost all data sets. For some special data sets F has non-strict saddles and local minima that are not global.

Status: Proof.paper. The proofs are in `proofs/PROOFS.md`.

## Setting

Weights W_1, …, W_L with L ≥ 2, inputs X (n_0 × N), targets Y (n_L × N), hidden activities Z_1, …, Z_{L−1}, Z_0 = X, Z_L = Y:

F(W) = min over Z of ½ Σ_l |Z_l − W_l Z_{l−1}|².

k = n_{L−1} is the width of the last hidden layer, T is the row space of X, and σ_1 ≥ σ_2 ≥ … are the singular values of Y. There are no biases, no regularization and unit precisions, as in the theorems of [1].

## Results

**1. Critical points (Theorem 1).** W is critical if and only if R Zᵀ = 0 and W_Lᵀ R = 0, where Z = W_{L−1}⋯W_1 X and R = Y − W_L Z. All hidden errors vanish at a critical point, and F(W) = ½|R|². The network output then is the projection of Y onto the row space of Z. If Z has rank k, this row space is spanned by right singular vectors of Y.

**2. The infimum does not depend on the inputs (Lemma 2).** inf F = ½ Σ_{i>k} σ_i², for every X. So F can be far below the least squared error of a linear map from X to Y. It is approached with small activities in the last hidden layer and large output weights.

**3. The conjecture holds for almost all data (Theorem 7).** With standard basis inputs, X = I, it holds for every Y. In general every critical point is a global minimum or a strict saddle, for all depths and widths,

- if Y = CX for some matrix C, for example if X has rank N or if the targets come from a linear map without noise;
- for all (X, Y) outside a set of measure zero.

If there are more samples than input dimensions, then for almost all data every critical point is a strict saddle. In this case F has no local minimum at all, and the infimum is not attained.

**4. The exact condition (Theorem 8).** Let S ⊂ T be a k-dimensional space spanned by right singular vectors of Y, with smallest singular value s ≥ 0 on S. S is a trap if |Yd| > s for some unit vector d orthogonal to S, but |Yd| ≤ s for all such d in T, with equality only for right singular vectors. If all hidden layers have width at least k and there is a trap, F has non-strict saddles and local minima that are not global. Otherwise every critical point is a global minimum or a strict saddle.

**5. The sign of the Hessian (Theorems 4 and 5).** If Z has rank below k and R ≠ 0, the point is a strict saddle. If Z has rank k, the Hessian is positive semidefinite if and only if an explicit matrix of size k(N − k) is.

**Examples.** One input, one hidden unit, one output, two samples: X = (1, 0), Y = (0, 1). Then F = ½ (1 + W_1² W_2²)/(1 + W_2²) and inf F = 0. The points W_1 = m, W_2 = 0 with m ≥ 0 are critical with F = ½. For m < 1 the point is a strict saddle, for m = 1 a non-strict saddle and for m > 1 a local minimum. With two outputs, Y = diag(1, 2) and W_2 = (1/m, 0)ᵀ the same happens at m² = 3, where the network output is not zero. A third example in `proofs/PROOFS.md` has XXᵀ = I, as many input as output dimensions and YXᵀ of full rank.

## What is new

| Statement | Before | Here |
|---|---|---|
| strict saddles of F | critical points with W_L = 0 and W_{L−1}⋯W_1 = 0, any depth [1]; all critical points that do not fit the targets, for three square layers and standard basis inputs [2] | all critical points that are not global minima, any depth and widths, under the exact condition on the data and the widths |
| data without this property | none known to us | non-strict saddles and local minima that are not global |
| infimum of F | none known to us | ½ Σ_{i>k} σ_i² for all inputs |

- To our knowledge results 1 to 5 are new, except for the special cases in the table. The identities R Zᵀ = 0 and W_Lᵀ R = 0 at critical points were shown in [2] for the case treated there. The description of the critical points in result 1, the case rank Z < k of result 5, and the cases m = 1 and m > 1 of the smallest example are also proved in Lean, see below. The other proofs are written proofs.
- The special data sets have measure zero, so for almost all data there is no trap. Result 4 shows that a condition on the data is needed.
- The results are about critical points of F for linear networks. They say nothing about the time to escape a saddle, about nonlinear networks, or about training with activities that have not reached equilibrium.

## Lean

`lean/PredictiveCoding/Main.lean` works with the energy as a function of weights and activities, for any depth and any widths. `Critical` says that its derivative vanishes in every direction of the hidden activities and of the weights, with inputs and targets fixed. Since the energy is strictly convex in the hidden activities, these are the critical points of F.

- `hidden_err_eq_zero`: all hidden errors vanish at a critical point.
- `critical_iff`: the description in result 1 of all critical points by feedforward hidden activities, R Zᵀ = 0 and W_Lᵀ R = 0.
- `strict_of_left_kernel`: if R ≠ 0 and Z does not have full row rank, the energy falls at least like t²/2 along a line. The equilibrated energy is at most this energy, with equality at the critical point, so the point is a strict saddle of F.
- `strict_of_card`: this holds at every critical point with R ≠ 0 if the last hidden layer has as many units as there are samples. The inputs, the targets, the depth and the other widths are arbitrary.
- `critical_zero`: critical points with R = Y exist for all data.
- `energy_eq_energy₁`, `equilibrated_eq`: for the first example, the formula for F as the minimum over the hidden activities.
- `nonstrict_saddle`: at W_1 = 1, W_2 = 0 the first and second derivatives of F along all lines are 0, and the point is not a local minimum.
- `local_min_not_global`: the points W_1 = m > 1, W_2 = 0 are local minima that are not global.

`lean/axioms.txt` lists the axioms: `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: the step from the energy to F in general (unique minimizer, smoothness, equal critical points, and the negative Hessian eigenvalue from the t²/2 bound), F(W) = ½|R|² and the last two sentences of result 1, inf F = 0 and the strict saddles m < 1 in the first example, the infimum (result 2), the theorem for almost all data and for Y = CX (result 3), the exact condition (result 4), the sign criterion for Z of rank k (result 5), and the other examples.

## Checks

`python sim/check.py` (about 10 seconds):

- the closed form of F against a direct minimization over the activities;
- the sign criterion of result 5 against numerical Hessians at 120 critical points with 2 to 4 layers;
- 60 critical points with Y = CX that are not global minima: all are strict saddles;
- the examples, a deeper example, and data with ties.

## References

[1] F. Innocenti, E. M. Achour, R. Singh, C. L. Buckley. Only strict saddles in the energy landscape of predictive coding networks? NeurIPS 2024. arXiv:2408.11979

[2] Y. Shmalo. Strict saddles of the equilibrated energy of three-layer linear predictive coding networks. Zenodo, version 2, 2026. doi:10.5281/zenodo.25626079
