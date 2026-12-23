# Which tokens SIGReg compares: two shortcuts of latent prediction without a teacher

2026-12-23

SIGReg, the regularizer of LeJEPA [1], pushes a set of embeddings towards the standard normal law. When the embeddings are tokens of a sequence or an image, one has to choose which tokens form the set: the tokens of one sample, the tokens at one position across the batch, or both. In [2], for next-token prediction on time series, the set of tokens of one sample is recommended. In [3] a regularizer across the batch on the time-averaged embedding of each sequence is reported to let every sequence become constant along time, and it is combined with the one within a sequence. For video, tokens that depend mainly on the position were reported in [5]. World models with SIGReg along time are compared with other choices in [6]. This page treats targets that can carry the position of a token, as in masked prediction with position embeddings [4]. It shows that the regularizer within a sample then has minimizers that ignore the input, gives explicit weights above which each simple shortcut is excluded, and reports which shortcut a small model takes.

**Setting.** Tokens u_{b,p} ∈ ℝ^K for samples b and positions p = 1, …, T. For n vectors put

    S(x₁, …, x_n) = n E_a ∫ e^{−t²/2} |(1/n) Σⱼ e^{i t aᵀxⱼ} − e^{−t²/2}|² dt,   a uniform on the unit sphere.

- R_w (within) is the mean over samples of S over the T tokens of the sample.
- R_b (batch) is the mean over positions of S over groups of n independent samples at that position.
- R_wb = (R_w + R_b)/2.

The loss is P + λR, λ > 0, where P ≥ 0 is the squared prediction error averaged over the K coordinates; the targets are the tokens themselves, without a stop-gradient or a teacher. A *position map* is u_{b,p} = m_p, the same for every input. *Constant tokens* are u_{b,p} = v_b, the same for every position. Constants:

- c₀ = √(2π)(1 − √2 + 1/√3) ≈ 0.4089,
- c₁ = √(2π)(1 − 1/√3) ≈ 1.0594, the mean of S for n independent N(0, I) vectors, for every n.

## Results

**Theorem 1 (within a sample).** Suppose the target encoder can realize every position map and the predictor can output m_p from the position p. Then for every λ > 0 the minimum of P + λR_w is λ min S over T vectors. It is attained by a position map, and every encoder and predictor have loss at least this minimum plus their prediction error.

So a representation that ignores the input is a global minimizer at every weight. If the target token is a function of its own patch alone, as with the convolutional patch embedding and rotary positions of [2], non-constant position maps are not available and the theorem does not apply.

**Theorem 2 (across the batch).** Suppose the predictor can output 0 and the encoder class contains an encoder whose tokens at each position are N(0, I) over inputs. If λ(c₀n − c₁) > 1, no position map minimizes the expected loss P + λR_b. Constant tokens v_b that the predictor can read from the context have P = 0 and, for v_b ∼ N(0, I), expected loss λc₁, so this regularizer does not exclude them.

**Theorem 3 (both).** Suppose in addition that the class contains an encoder with tokens N(0, I) and independent over positions. If λ(c₀ min(n, T)/2 − c₁) > 1, then neither a position map nor an encoder with constant tokens minimizes the expected loss P + λR_wb. This does not force the tokens to carry content: let U, V be independent, uniform on [0, 1]^K, computed from the input and readable by the predictor from every context. Then the tokens u_p = Φ⁻¹(U + pV mod 1) are N(0, I) and pairwise independent over p, P = 0, and the expected loss is λc₁, whatever else the input contains.

**Observation (one small set-up, simulation).** Masked latent prediction on CIFAR-10: ViT with patch 4 (T = 64), width 192, 6 layers, fixed sin-cos position embeddings, half of the tokens masked, targets from the same encoder on the full image through a projector to K = 64, λ = 0.1, 4000 steps (about 20 epochs), three seeds. R_w and R_b each use 256 groups of 64 tokens per step. At λ = 0.1 and n = T = 64 the conditions of Theorems 2 and 3 on λ hold. Share of the variance of the projected tokens explained by position alone and by the image alone on test images, and two frozen probes of the encoder (range over the seeds):

| regularizer | position | image | linear probe, 10 classes | patch probe R² |
|---|---|---|---|---|
| within a sample | 1.00 | 0.00 | 45.7 to 46.6 % | 0.92 to 0.93 |
| across the batch | 0.00 | 1.00 | 39.3 to 40.1 % | 0.94 to 0.95 |
| both | 0.00 | 0.00 | 42.5 to 43.6 % | 0.82 to 0.84 |
| untrained encoder | 0.09 | 0.53 to 0.55 | 41.4 to 42.6 % | 0.99 |

Each single regularizer led to its own shortcut in every seed, already at step 250 (prediction error 0.015 within, 0.08 to 0.11 across the batch, 0.30 to 0.39 for both at that step). The two probes order the regularizers differently, and no trained encoder beats the untrained one of the same seed by more than 5.2 points on the linear probe, or at all on the patch probe, so this set-up cannot say which regularizer gives better representations. The linear probe acts on the mean of the 64 encoder tokens, with each coordinate standardized. For the within-sample regularizer position also explains 99.8 % of the variance of the encoder tokens, and its linear probe is the best of the three: a high position share does not imply a poor linear probe. The patch probe predicts the pixels of a patch from its own token, after removing the mean over the image and over the position.

| Main result | Status |
|---|---|
| Theorem 1 | Proof.paper |
| Theorem 2 | Proof.paper |
| Theorem 3 | Proof.paper |
| Observation | Empirical.simulated (this set-up only) |

Scope: the theorems are about global minimizers of the stated losses, not about what training finds, and do not cover stop-gradients or a teacher. λc₁ is not the minimum of the batch loss. The observation is for one architecture, one weight and short training.

## Proofs

**Expansion.** With k(d) = √(2π) E_a e^{−(aᵀd)²/2} and G(x) = √π E_a e^{−(aᵀx)²/4},

    S = (1/n) Σ_{j,l} k(xⱼ − x_l) − 2 Σⱼ G(xⱼ) + n√(2π/3).

**The minimum of S exists.** S is continuous and k, G vanish at infinity. Take a minimizing sequence and pass to a subsequence in which m of the n vectors converge and the others escape. Vectors that escape together at bounded distance only add positive terms k, so the limit of S is at least the value L with the escaped vectors pairwise infinitely far apart, and L is itself a limit of values of S. Suppose m < n. Put one escaped vector at a finite point x with |x| = r large. This changes L by (2/n) Σ_{l ≤ m} k(x − x_l) − 2G(x). For K ≥ 2 the density of a₁ at 0 is some ρ > 0 (for K = 2 it is 1/π), and both k(x − x_l) and G(x) equal 2πρ/r + o(1/r), so the change is −2(1 − m/n) 2πρ/r + o(1/r) < 0 for large r. For K = 1, k decays like e^{−r²/2} up to factors e^{O(r)} and G like e^{−r²/4}, so the change is negative again. This gives values of S below the infimum, a contradiction. So m = n and the infimum is attained.

**Theorem 1.** R_w is a mean of values S ≥ min S, so P + λR_w ≥ P + λ min S. The position map of a minimizer (m₁, …, m_T) with the predictor p ↦ m_p has P = 0 and equality. ∎

**Theorem 2.** For n equal vectors m the empirical characteristic function has modulus 1, and |e^{iθ} − g| ≥ 1 − g for g ∈ [0, 1], so S ≥ n ∫ e^{−t²/2}(1 − e^{−t²/2})² dt = c₀n. A position map thus has loss at least λc₀n. For independent N(0, I) vectors E|φ_n(t) − e^{−t²/2}|² = (1 − e^{−t²})/n, so E S = c₁, and with the predictor 0 the error P is 1; the loss is 1 + λc₁ < λc₀n. For constant tokens P = 0 and R_b is S of n independent copies of v_b, with mean c₁ if v_b ∼ N(0, I). ∎

**Theorem 3.** A position map has R_b ≥ c₀n and constant tokens have R_w ≥ c₀T, both as in Theorem 2, and S ≥ 0, so the loss is at least λc₀ min(n, T)/2. The encoder with independent tokens has expected loss at most 1 + λc₁. For the example, U + pV mod 1 is uniform for each p, and for p ≠ q the pair is uniform on [0, 1]^{2K} because (q − p)V mod 1 is uniform and independent of U + pV mod 1. The mean of S uses only pairs of vectors, so pairwise independence gives E R_w = E R_b = c₁. The predictor computes every token from U and V, so P = 0. For instance, two neighbouring tokens determine U and V almost surely. ∎

## Files

`sim/cifar.py` (all runs; `--check` runs its self-checks) and `sim/runs.jsonl` (all measurements).

## References

1. R. Balestriero, Y. LeCun. LeJEPA: provable and scalable self-supervised learning without the heuristics. arXiv:2511.08544, 2025.
2. A. Chemeris, M. Jin, R. Balestriero. LeNEPA: no-augmentation next-latent prediction for time-series representation learning. arXiv:2607.00958, 2026.
3. R. A. Patil. Disentangling collapse, positional structure, and representation richness in SIGReg-regularised time-series representations. Zenodo, doi:10.5281/zenodo.20749451, 2026.
4. M. Assran, Q. Duval, I. Misra, P. Bojanowski, P. Vincent, M. Rabbat, Y. LeCun, N. Ballas. Self-supervised learning from images with a joint-embedding predictive architecture. CVPR 2023, arXiv:2301.08243.
5. facebookresearch/eb_jepa, issue 21. GitHub, https://github.com/facebookresearch/eb_jepa/issues/21.
6. M. Karmann, S. Li, C. Internò, B. Andreis, D. A. Klindt, R. Balestriero. MotionJEPA: preventing temporal feature collapse by capturing visual changes in latent space. arXiv:2609.23881, 2026.
