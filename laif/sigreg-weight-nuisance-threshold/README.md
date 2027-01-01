# How large may the SIGReg weight be before the best encoder keeps nuisance?

Written 27 Dec 2026.

LeJEPA [1] trains an encoder with two terms: views of one image should have equal embeddings, and the embeddings of a batch should look like a standard normal sample (SIGReg). The second term can reward an encoder for keeping information that differs between the views, such as crop position or colour jitter. Known examples show this at fixed weights [2], and [3, Proposition 6] gives a critical weight along a given family of encoders. This page gives weights that are safe against all encoders, in the units of public code.

Assume that no image occurs twice in a batch, that the nuisance is redrawn independently for every view, and that the scene can be read off from every view. "Ignores the nuisance" below means: every encoder that keeps nuisance has a larger loss than some encoder that ignores it, so no optimal encoder keeps it.

It matters which embeddings enter one normality test.

- **One test per view**, averaged over the views, as in the published algorithm [1, Algorithm 2]: the optimal encoder ignores the nuisance for *every* weight (Theorem 1).
- **One test on all views together**, as in the method `lejepa` of the package stable-pretraining 0.1.8: the optimal encoder ignores the nuisance if

      λ ≤ 1/((V − 1)·C),   C = Σ_j w_j t_j² = 2.4318 for the nodes in that package,

  for V views of which at most half are global (Theorem 2). This does not depend on the batch size, the number of images or the embedding dimension. Without local views the bound is 1/(V·C). For rich data and embedding dimension at least 2 these bounds cannot be improved (Theorem 3).

| views (global + local) | 2 + 0 | 2 + 2 | 2 + 6 | 2 + 8 |
|---|---|---|---|---|
| safe weight, one test on all views, loss = invariance + λ·SIGReg | 0.205 | 0.137 | **0.0587** | 0.0456 |
| the same with the weights (1 − λ) and λ | 0.170 | 0.120 | 0.0554 | 0.0436 |
| safe weight, one test per view | every λ | every λ | every λ | every λ |

(rounded down; in the second form λ < 1)

The default weight 0.02 of the package is safe in all these cases. With 2 + 6 views, 0.05 is safe as well and 0.1 is not: for 256 images per batch and 29,000 images, and if the nuisance is rich enough to generate a normal vector, an encoder that keeps nuisance has a lower expected loss than every encoder that ignores it, in every dimension (Theorem 4).

**Setting.** A scene S and nuisances U_1, ..., U_V, independent of each other and of S and identically distributed, redrawn for each view and each batch, with values in standard Borel spaces such as ℝᵏ. View v shows (S, U_v) and its type, global for v ≤ G and local for the other L = V − G views, G ≥ 1, V ≥ 2. The scene can be read off from every view. The encoder is any measurable map to ℝᵈ, h_v is the embedding of view v. A batch has N scenes with V views each. It is drawn either without repetition from n equally likely scenes, as in one shuffled epoch, or independently from a law of S without atoms. The loss is the expectation of

    inv + λ·R,   inv = mean over scenes, views and coordinates of (h_v − c)²,   c = mean of the global views of the scene.

The normality test of m points z_1, ..., z_m is m Σ_j w_j |m⁻¹ Σ_k e^{i t_j θ·z_k} − g_j|² with g_j = e^{−t_j²/2}, averaged over uniform unit vectors θ. In stable-pretraining 0.1.8, called "the code" below, t_j = 3j/16, j = 0, ..., 16, and w_j = (3/16)c_j g_j with c_j = 1 at both ends and 2 otherwise. Algorithm 1 of [1] uses 17 equidistant nodes in [−5, 5] instead, which gives C = 2.5066 and, for one test on all views, the safe weight 0.0569 for 2 + 6 views. R is this test on all M = NV embeddings ("together") or the mean of the V tests on N embeddings each ("per view"). An encoder is *invariant* if all views of a scene have the same embedding, almost surely.

## Results

**Theorem 1 (one test per view).** For every λ > 0 and every encoder with finite loss that is not invariant there is an invariant encoder with a strictly smaller loss. The same holds if the test is replaced by any other function of the N embeddings of one view, the same function for all views, whose expectation is finite for the given encoder and each view.

**Theorem 2 (one test on all views).** The same holds if

    λC ≤ 1/(V − 1) for V ≥ 2G,   λC ≤ 1/G for L = 0.

In general λC ≤ min{(G − 2 + V/G)/(G(V − 1)), 1/(V − 1)} is enough. The first term is the smaller one exactly if V < 2G.

**Theorem 3 (sharpness).** Let S and U_v have no atoms, d ≥ 2 and N ≥ 2. If λC is larger than the bound of Theorem 2, that is larger than min{(G − 2 + V/G)/(G(V − 1)), 1/(V − 1)}, some encoder that is not invariant has a smaller loss than the infimum over all invariant encoders.

**Theorem 4 (finite data).** Let S be uniform on n ≥ N scenes, drawn without repetition, N ≥ 2, let U_v be rich enough to generate a normal vector, L ≥ 1, W = Σ_{j≥1} w_j and W₂ = Σ_{j≥1} w_j g_j². If

    max over 0 ≤ a ≤ 1 of (L/V){ λ Σ_j w_j [ (L − 1)(1 − e^{−t_j²(2a − a²)}) + 2G(1 − e^{−t_j² a}) ] − 2a } > λ[ (M − V)W/(n − 1) + V²W₂/(M − V) ],

some encoder that is not invariant has a smaller loss than every invariant one. For G = 2, V = 8 this holds for λ ≥ 0.081 if N = 256 and n = 29,000, for λ ≥ 0.068 if N = 256 and n = 1.28 million, and for λ ≥ 0.062 if N = 4096 and n = 10⁸.

**Remarks.**
- Only pairs of views of the same scene inside one test reward nuisance. An invariant encoder can copy everything else that a noisy one gains, by using one fixed draw of the nuisance per scene.
- The documentation of the package describes the test as averaged over views, and the code reshapes all views into one sample. Testing each view separately, as in [1], removes the threshold.
- The factor batch size in the test does not move the threshold of Theorem 2. This does not contradict [3], where the critical weight falls with the batch size: there, with one test per view, encoders are compared along one given family, at fixed per-sample gain, here with all invariant ones.
- In [2, Theorem 1], with one test per view, every optimal encoder separates views of one scene at the weight 0.02. This does not contradict Theorem 1 here: in [2] scenes are repeated within a batch, and a positive pair can show two different scenes.
- In [2, Theorem 2] every optimal encoder keeps nuisance at the weight 0.02, with 2 + 6 views and one test on all views. This is no contradiction: there two scenes have probability 1/4 each, so scenes occur many times in a batch, and the embeddings are whitened exactly. Theorem 2 excludes repeated scenes and does not whiten. Repeated scenes alone are enough to break the bound: if all 256 images of a batch show the same scene, every invariant encoder has a loss of at least λM Σ_j w_j(1 − g_j)² = 16.47 at the weight 0.02 with 2 + 6 views, while, for a nuisance rich enough to generate a normal vector, an encoder that sends every view to an independent standard normal vector has the loss 5/4 + λ Σ_j w_j(1 − g_j²) = 1.27.
- An optimal encoder that ignores the nuisance need not be unique up to rotation, and need not keep all information on the scene. For equally likely scenes, or a law of S without atoms, its loss depends only on the law of its embedding, so scenes can be exchanged freely. For a law without atoms the same law is also reached by a function of a part of S.

## Proofs

**Notation.** For a fixed scene let m_g, v_g be the conditional mean and total variance E|h_v − m_g|² of a global view, m_l, v_l those of a local view, and D = |m_g − m_l|². Averages over S are understood. An encoder is invariant if and only if v_g = v_l = D = 0 (the terms with l only for L > 0). Expanding the squares,

    (1) Vd·E inv = (G − 2 + V/G)v_g + L(v_l + D).

Indeed the global views contribute (G − 1)v_g and each local view v_l + D + v_g/G. The coefficient of v_g is positive for V ≥ 2.

**Theorem 1.** Let R_g and R_l be the expected penalties of a global and of a local view, and let R_τ be the smaller one of those that occur. For n scenes draw x_i from the law of h_v given S = i for a view of type τ, independently for the scenes i. In a batch without repeated scenes the embeddings of one view are independent with these laws. So the invariant encoder that maps every view of scene i to x_i has, in the mean over the draws, the penalty R_τ ≤ R. Some draw is at most the mean. Its invariance term is 0, and that of h is positive by (1). If S has no atoms, take a measurable function of S with the law of h_v instead of the draws. ∎

**Theorem 2.** Write ξ = t_jθ. With M = NV points the test is, for each j and θ,

    (2) 1 + (1/M)Σ_{pairs of different views of one scene} cos ξ·(h − h′) + (1/M)Σ_{pairs from different scenes} cos ξ·(h − h′) − 2g_j Re Σ e^{iξ·h} + M g_j².

For each scene draw x_i from the mixture (G·law(h_g | i) + L·law(h_l | i))/V, independently, and map all views of scene i to x_i. In the mean over the draws the last two sums keep their expectation: for one scene, Σ_v E e^{iξ·h_v} is V times the characteristic function of the mixture, and for two different scenes the expectations factorize. (For S without atoms use one function of S with the law of the mixture over all scenes.) The first sum becomes maximal, so R grows by

    (1/V) Σ_j w_j E_θ Σ_{v≠v′} E[1 − cos ξ·(h_v − h_v′)] ≤ (C/(2Vd)) Σ_{v≠v′} E|h_v − h_v′|² = (C/(Vd))[ G(V − 1)v_g + L(V − 1)v_l + GL·D ].

Here 1 − cos x ≤ x²/2, with equality only at x = 0, and E_θ(θ·y)² = |y|²/d were used, and E|h_v − h_v′|² is 2v_g, 2v_l or v_g + v_l + D. The inequality is strict unless h is invariant. With (1), the loss changes by less than

    (1/(Vd)) { v_g[λC·G(V − 1) − (G − 2 + V/G)] + L·v_l[λC(V − 1) − 1] + L·D[λC·G − 1] },

which is at most 0 under the general condition. The coefficient of D is at most 0 as well, since V − 1 ≥ G for L > 0. For V ≥ 2G the first bound is at least 1/(V − 1), as G − 2 + V/G ≥ G. For L = 0 it is (G − 1)/(G(G − 1)) = 1/G. ∎

**Theorem 3.** For an invariant encoder with law μ of the embedding and characteristic function φ, (2) gives R = Λ(μ) + (V − 1)Σ_j w_j with

    Λ(μ) = Σ_j w_j E_θ[1 + (M − V)|φ|² − 2M g_j Re φ + M g_j²].

Every μ occurs. Λ is convex and invariant under rotations, so there are rotation-invariant laws μ_k with Λ(μ_k) → inf Λ.

*They keep mass at finite positive radii.* The laws of the radius have a limit ν on [0, ∞] along a subsequence. For d ≥ 2 the characteristic function of the uniform law on the sphere of radius r at t_jθ, j ≥ 1, is continuous in r with limit 0 at ∞, so Λ extends continuously to the laws of the radius on [0, ∞] (the term j = 0 is constant). Laws on [0, ∞) are dense there, so the infimum does not change and ν attains it. Suppose ν has mass only at 0 and ∞. Then φ equals a constant α at all nodes j ≥ 1, and α minimizes a quadratic function on [0, 1], so α = min{1, M Σ_{j≥1} w_j g_j/((M − V)W)} > 0. Replace the mass at 0 by a normal law with covariance sI. The derivative of Λ in s at 0 is α[M Σ_j w_j t_j² g_j − (M − V)αC]. It is negative: Σ w_j t_j² g_j/C = 0.364 is the mean of the decreasing sequence g_j with weights w_j t_j² and hence smaller than its mean Σ_{j≥1} w_j g_j/W with weights w_j, which settles α < 1, and for α = 1 it is enough that 1 − 1/N ≥ 1/2 > 0.364. This contradicts minimality. So there are 0 < r₀ < R₀ and κ > 0 with μ_k(r₀ ≤ |x| ≤ R₀) ≥ κ for infinitely many k.

*The better encoder.* Let X = X(S) have the law μ_k. All global views get h = X. Local view v gets h = O_vX if r₀ ≤ |X| ≤ R₀ and h = X otherwise, where O_v is a rotation by ±ε, with random sign, in a uniformly random plane, computed from U_v. Every view has the law μ_k, also given the other scenes, so the last two sums in (2) are unchanged. Given X in the shell, E O_vX = (1 − (2/d)(1 − cos ε))X, hence v_l = (2/d)ε²|X|²(1 + O(ε²)) and D = O(ε⁴)|X|², and v_g = 0. As |h_v − h_v′| ≤ 2εR₀ and 1 − cos x ≥ x²/2 − x⁴/24, the estimate for R in the proof of Theorem 2 is an equality up to a factor 1 + O(ε²), with a constant that depends on R₀ and d only. So the loss minus the infimum over the invariant encoders is

    λ(Λ(μ_k) − inf Λ) + (L v_l/(Vd))[1 − λC(V − 1) + O(ε²)],   v_l averaged over S.

Choose ε so small that the bracket is negative. The averaged v_l is at least κ(2/d)ε²r₀²(1 + O(ε²)), independent of k. Let k → ∞. This settles λC > 1/(V − 1) for L ≥ 1.

If λC > (G − 2 + V/G)/(G(V − 1)), rotate the global views instead: h = O_vX for v ≤ G and h = X for the local views. Again every view has the law μ_k, now v_l = 0, v_g = (2/d)ε²|X|²(1 + O(ε²)) and D = O(ε⁴)|X|², and the last term of the difference becomes (v_g/(Vd))[G − 2 + V/G − λC·G(V − 1) + O(ε²)]. The rest is the same. For L = 0 this is the only case needed. ∎

**Theorem 4.** *Invariant encoders.* Let φ be the characteristic function of the uniform law on the n embeddings. Two different scenes of a batch give E cos ξ·(h − h′) = (n|φ|² − 1)/(n − 1) ≥ |φ|² − 1/(n − 1). Minimizing (M − V)x² − 2M g_j x over real x, R ≥ Σ_{j≥1} w_j[V − (M − V)/(n − 1) − M²g_j²/(M − V) + M g_j²]. *Noisy encoder.* Let y_i be independent standard normal vectors, one per scene, h = y_i for global views and h = (1 − a)y_i + √(2a − a²)Z_v for local ones, with Z_v standard normal. Then E inv = 2La/V in the mean over the y_i. In this mean the pairs from different scenes give g_j², the linear terms g_j, two global views of one scene 1, two local ones e^{−t_j²(2a − a²)}, a global and a local one e^{−t_j²a}. Subtracting, the terms with g_j² add up to V²W₂/(M − V), and the condition says that the mean loss is below the lower bound. Some choice of the y_i is at most the mean. The numbers follow by evaluating the condition. The left side minus the right side is convex in λ and 0 at λ = 0, so once it is positive it stays positive. ∎

## Scope

The statements concern expected losses and optimal encoders over all measurable maps. They say nothing about a restricted network or about what training finds. The assumptions are strict: the nuisance is redrawn independently for every view, and the scene can be read off from every view. Small local crops do not show the whole scene, and what they do not show is not covered. A nuisance shared by all views of an image counts as part of the scene: nothing here says that the encoder ignores it. If scenes are drawn independently with repetition, two draws of one scene in a batch reward nuisance as well, in both forms of the test. For V ≥ 2G the proof of Theorem 2, with the same mixture (and, for one test per view, convexity of |φ|² in the average over the views), then gives the smaller safe weights λC ≤ 1/(V − 1 + (N − 1)pV) for one test on all views and λC ≤ 1/((N − 1)p) for one test per view, where p is the largest probability of a scene. Batch normalization in the encoder, which makes an embedding depend on the batch, is not covered. Below the threshold an encoder may still lose information on the scene.

**Earlier work.** Replacing the nuisance by one independent draw per scene and averaging is used in [5, Lemma 2] for a finite model with one test per view, and [5, Proposition 1] shows for scenes that can carry every law that no penalty on the law of a single view rewards nuisance. Theorem 1 extends this to finite data without repetition. Theorems 2 to 4, for several views in one test, are new to our knowledge. Under exact whitening, [4, Proposition 3] shows that encoders trained on two views of related scenes ignore the nuisance if there is a spectral gap.

## Lean

Theorems 1 to 4 are proved in Lean 4 with Mathlib (folder `lean/`), with the value of C and the numbers in Theorem 4. The evaluation of the bound at the weights 0.02 and 0.05, the remarks, the smaller weights for repeated scenes under "Scope", the table and the simulation are not in Lean; the table and the simulation come from the script.

| Statement | Finite data | Law of S without atoms |
|---|---|---|
| Theorem 1, any function of the N embeddings of one view | `one_test_per_view_finite_data_finite_loss` | `one_test_per_view_finite_loss` |
| Theorem 1, normality test | `one_test_per_view_sigreg` | `one_test_per_view_sigreg_finite_loss` |
| Theorem 2, general condition | `one_test_all_views_finite_data_finite_loss` | `one_test_all_views_finite_loss` |
| Theorem 2, V ≥ 2G | `one_test_all_views_half_sphere` | `one_test_all_views_half_finite_loss` |
| Theorem 2, L = 0 | `one_test_all_views_global_sphere` | `one_test_all_views_global_finite_loss` |
| Theorem 2, which term is the smaller one | `first_lt_second_iff` | `first_lt_second_iff` |
| Theorem 3, nodes of the code | | `sharpness_code` |
| Theorem 3, general nodes | | `sharpness` |
| Theorem 4 | `noisy_beats_invariant_sphere` | |
| Theorem 4, the three numerical cases | `code_numbers` | |
| C = 2.4318, error below 0.00005 | `code_curv_value` | |

How the Lean statements read:
- A finite loss is stated as integrability of the invariance term; the normality test is bounded. The finite-data theorems without `finite_loss` in the name assume finite second moments, which is the same for the maps that occur in the loss (`admissible_of_integrable_inv`).
- The encoder is one map per view type, and a scene without atoms takes values in a standard Borel space, in Theorem 3 the nuisance as well.
- Theorems 1, 2 and 4 hold for any finite list of nodes, Theorems 2 and 4 with weights w_j ≥ 0. Theorem 3 for general nodes needs w_j ≥ 0, 2 Σ_j w_j t_j² g_j < C and two nodes of positive weight with different t_j² > 0. The nodes of the code satisfy this.
- Theorem 3 gives one encoder and a δ > 0 such that its loss plus δ is at most the loss of every invariant encoder. The Lean proof replaces the compactness argument above by a direct estimate and rotates in a fixed plane.
- In Theorem 4 the maximum over a is written as "for some a in [0, 1]", and "rich enough" means that some measurable function maps the nuisance to a standard normal vector. The invariant encoders compared there have finite second moments. This excludes none of them up to null sets: with a local view, an invariant encoder is almost surely constant for each scene.

For every theorem in the table with assumptions (except `first_lt_second_iff`, which only needs G ≥ 1 and V ≥ 2) there is an example that satisfies them, given directly or through a special case. For Theorems 1 and 2 without atoms (`instance_per_view_finite_loss`, `instance_all_views_finite_loss`, `instance_global_finite_loss`) the encoder has a finite loss but no first moment. `instance_sharpness` uses the nodes of the code with 256 images per batch, 2 + 6 views, d = 2 and λ = 0.1, `instance_code_numbers` the first numerical case of Theorem 4 at λ = 0.081. The other examples (`instance_*`) use a single node. `lean/axioms.txt` lists the axioms of the named theorems: only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce

`python sim/check.py` computes C and the table, evaluates the condition of Theorem 4, checks the frozen-draw comparison of Theorem 2 by exact enumeration on random small encoders with two types of views, finds the first weight at which the noisy encoder of Theorem 4 gains, and compares the expected loss with a simulation of the loss as in the code. It needs numpy and takes a few seconds.

`cd lean && lake exe cache get && lake build` checks the Lean files.

## References

1. LeJEPA: provable and scalable self-supervised learning without the heuristics. arXiv:2511.08544.
2. Good views are not enough: global counterexamples for Gaussian-regularized JEPAs. arXiv:2611.12137.
3. Shared Gaussianization: what Gaussian regularizers certify about contrastive learning, and what they miss. arXiv:2610.10299.
4. Proving and improving the Platonic representation hypothesis with JEPAs. arXiv:2610.39302.
5. Why JEPA and LeJEPA can fail at every global optimum. arXiv:2612.26987.
