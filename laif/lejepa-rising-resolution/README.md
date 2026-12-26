# LeJEPA at half and at rising image resolution on CIFAR-10 and STL-10

2026-12-26

Training first on small images and then on larger ones is a known way to save time. It is used in supervised training [2] and, for several self-supervised methods, with a joint schedule of learning rate and resolution and a choice of hard augmentations, which together keep the accuracy with 2.3 to 2.7 times less computation [3]. For contrastive learning and BYOL on small data sets, a small fixed resolution before fine-tuning was reported to be faster and more accurate, also after 800 epochs, and a rising schedule in stages to beat full resolution in less time [4]. For frozen features on ImageNet the same paper reports a loss: 68.4 % at 112 px against 71.1 % at 224 px after 800 epochs each, in 57 % of the time. For DINOv2 on ImageNet-100, 150 epochs at 112 px and then 50 at 224 px reach 78.4 % in 13.9 hours, against 78.6 % in 24 hours at 224 px throughout, and the same schedule saves time for SimCLR [5]. So the same accuracy in clearly less time through smaller images is known. In that study the final phase at full resolution is needed: 200 epochs at 112 px only reach 69.7 %, against 73.9 % at 224 px only. This page measures the idea for LeJEPA [1], which has no teacher and no stop-gradient, against the plain recipe at equal training time, and gives for linear encoders the exact condition under which small images lose nothing: the regularizer acts on the embedding only, so the image size enters through the invariance costs of the features and not through the weight.

**Set-up.** CIFAR-10, ResNet-18 with a 3 × 3 first convolution and no max-pooling, the minimal recipe of [1] (4 views, projector to 16 dimensions, SIGReg weight 0.02, AdamW, batch 256, no blur). The 16 px views are the 2 × 2 averages of the augmented 32 px views. A short timing before the runs gave 1.48 minutes per epoch at 16 px and 3.47 at 32 px on a laptop GPU (Apple M4 Pro), so 14 epochs at 16 px and 6 at 32 px were planned to cost as much as 12 epochs at 32 px, with half of the time at each resolution. In the runs the 16 px phase took 47 % of the time. The schedule was fixed from the timing alone and not tuned; a shorter run with one seed (2 + 1 epochs against 2 at 32 px) gave 62.4 against 57.0. A fourth variant stays at 16 px for 28 epochs, again the same planned time; its features are read at 32 px like those of the others. Each variant has one warm-up epoch and then a cosine from 2·10⁻³ to 10⁻³ over its own length: 2340 steps for 12 epochs, 3900 for 20 and 5460 for 28.

## Results

Linear probe on frozen features at 32 px, test accuracy in %, seeds 0, 1, 2, and the mean of a nearest-neighbour classifier (kNN, k = 20, cosine similarity, temperature 0.07):

| Training | Seed 0 | Seed 1 | Seed 2 | Mean | kNN, mean | Minutes, mean |
|---|---|---|---|---|---|---|
| 28 epochs at 16 px | 80.87 | 81.05 | 80.84 | 80.92 | 75.66 | 36.5 |
| rising: 14 epochs at 16 px, then 6 at 32 px | 79.97 | 79.04 | 79.27 | 79.43 | 74.95 | 38.9 |
| 12 epochs at 32 px | 76.85 | 76.75 | 76.69 | 76.76 | 71.99 | 41.2 |
| 20 epochs at 32 px | 79.40 | 79.91 | 80.43 | 79.91 | 75.45 | 67.4 |

**Observation 1 (equal time).** Rising resolution is better than 12 epochs at 32 px by 2.66 points on average, in every seed (3.12, 2.29, 2.58; one-sided Welch test p = 0.005), in slightly less time. The untrained network reaches 43.2 (one seed).

**Observation 2 (equal number of epochs).** Against 20 epochs at 32 px the mean is 0.49 points lower, in about 60 % of the time by the timing above (the minutes of the 20-epoch runs were measured on another day and vary from 62 to 75). The margin set before the runs was 0.5 points and is met by 0.03 points, so this is not evidence of equal accuracy: the 95 % Welch interval of the difference is −1.62 to +0.65 (paired by seed: −2.79 to +1.81).

**Observation 3 (16 px throughout).** Training at 16 px only is better than the rising schedule by 1.49 points on average, in every seed (0.90, 2.01, 1.57; one-sided Welch test p = 0.014), and better than 12 epochs at 32 px by 4.16 points (every run at least 3.99 points above every run with 12 epochs, p < 0.001), again in slightly less time. So the last epochs at 32 px do not help in this set-up, unlike in [5]. Against 20 epochs at 32 px the mean is 1.01 points higher (1.47, 1.14, 0.41), in about 60 % of the time; this comparison was not planned, and its 95 % Welch interval, −0.20 to +2.21, contains 0.

**Observation 4 (the resolution at which features are read).** The same networks trained at 16 px reach only 73.73, 73.77 and 73.43 when the probe is trained and tested on 16 px images, 7.3 points less than at 32 px. A gain from testing at a higher resolution than in training is known for supervised classifiers [6]: random resized crops enlarge the objects in training.

## Longer training on CIFAR-10

The set-up of the first table with about three times the epochs, seeds 3 and 4. The epochs and the conditions for a gain were fixed before these runs; the length of 48 epochs was chosen later, for half of the time, from test accuracies measured before (28 and 84 epochs at 16 px, and 36 epochs at 32 px with seed 3). All features are read at 32 px.

| Training | Seed 3 | Seed 4 | Mean | kNN, mean | Minutes, seeds 3 and 4 | Mean |
|---|---|---|---|---|---|---|
| 84 epochs at 16 px | 85.98 | 85.78 | 85.88 | 83.11 | 116.4, 114.2 | 115.3 |
| 48 epochs at 16 px | 83.61 | 83.92 | 83.77 | 80.03 | 66.2, 65.2 | 65.7 |
| 36 epochs at 32 px | 82.75 | 82.96 | 82.85 | 80.00 | 131.3, 136.1 | 133.7 |

**Observation 8 (the gain lasts).** 84 epochs at 16 px are better than 36 epochs at 32 px by 3.03 points on average (3.23 and 2.82), in 14 % less time. The gain at the short length of Observation 3 was 4.16 points, with other seeds.

**Observation 9 (half of the time).** 48 epochs at 16 px reach the accuracy of 36 epochs at 32 px in 49 % of its training time: 0.91 points more on average with the linear probe (0.86 and 0.96), and the same with kNN (0.03 points more on average; 0.16 less and 0.22 more).

The run with 36 epochs and seed 4 was paused once for 12.7 minutes because of other programs on the laptop; the pause is not counted in its 136.1 minutes. With the shorter time of seed 3 alone, the ratio in Observation 9 is 50 %.

## Half resolution on STL-10, at three weights

STL-10 reduced to 64 px: 25000 unlabelled images for training, a linear probe on 5000 labelled images and a test on 8000. ResNet-18 with a 3 × 3 first convolution and max-pooling, otherwise the recipe above. 28 epochs at 32 px and 12 epochs at 64 px were planned to take the same time; in the runs they took 21.5 and 24.6 minutes. Both are read at 64 px. The untrained network reaches 42.1 (one seed). The weights, the epochs and the comparison at the weight 0.02 were fixed before the runs. Linear probe, test accuracy in %, seeds 0, 1, 2 and mean, and mean kNN:

| Weight of SIGReg | 28 epochs at 32 px | Mean | kNN | 12 epochs at 64 px | Mean | kNN |
|---|---|---|---|---|---|---|
| 0.005 | 66.30, 67.62, 67.55 | 67.16 | 57.17 | 63.15, 63.84, 64.34 | 63.77 | 53.48 |
| 0.02 | 70.10, 69.39, 69.05 | 69.51 | 62.43 | 64.54, 66.35, 65.31 | 65.40 | 58.35 |
| 0.08 | 65.65, 65.89, 64.88 | 65.47 | 58.32 | 61.79, 60.95, 58.95 | 60.56 | 53.75 |

**Observation 6 (half resolution on STL-10).** At the weight 0.02 of the recipe, half resolution is better by 4.11 points on average, in every seed (5.56, 3.04, 3.74; one-sided Welch test p = 0.003; 95 % interval 2.25 to 5.97), in 13 % less time. At the other two weights the difference has the same sign: 3.38 points at 0.005 and 4.91 at 0.08, and at each weight every run at half resolution is above every run at full resolution. As on CIFAR-10, the features have to be read at the higher resolution: at 32 px the same networks reach 64.1 at the weight 0.02.

**Observation 7 (one weight for both sizes).** Of the three weights, 0.02 is the best at both resolutions, and the weight matters at both: between the best and the worst mean lie 4.0 points at 32 px and 4.8 at 64 px. So in this set-up the weight need not be tuned again for the smaller images. The grid is coarse (factor 4), so the best weights can still differ by less than that.

### Half of the time on STL-10

The lengths of Observation 9, 48 epochs at half resolution against 36 at full resolution, were taken over unchanged, and the condition for a success was fixed before the runs: half resolution at least as good on average, no seed more than 1 point worse, at most 55 % of the time. Weight 0.02, seeds 3, 4 and 5, read at 64 px:

| Training | Seed 3 | Seed 4 | Seed 5 | Mean | kNN, mean | Minutes, mean |
|---|---|---|---|---|---|---|
| 48 epochs at 32 px | 71.35 | 72.43 | 72.10 | 71.96 | 66.20 | 38.1 |
| 36 epochs at 64 px | 71.44 | 71.61 | 71.54 | 71.53 | 66.00 | 79.7 |

**Observation 10 (half of the time on STL-10).** Half resolution needs 48 % of the training time and meets the condition: the mean is 0.43 points higher (−0.09, 0.81, 0.56), and with kNN 0.20 points higher. The 95 % interval of the mean difference, paired by seed, is −0.72 to 1.58, so this shows about equal accuracy and not a gain. The features differ in another way: their effective rank (exponential of the entropy of the covariance spectrum) at 64 px is only 2.1 to 2.7 after training at 32 px, against 15.9 to 19.3 after training at 64 px. The linear probe standardizes the features; other uses may react to this.

One run of each kind was paused during training because of other programs on the laptop (13 and 60 minutes, not counted).

## When small images lose nothing: linear encoders

Setting of [`lejepa-linear-dynamics`](../lejepa-linear-dynamics/): two jointly normal views x, x' ∈ ℝ^d with zero mean, equal covariance Σ ≻ 0 and symmetric cross-covariance, Δ = E(x − x')(x − x')ᵀ, a linear encoder W ∈ ℝ^{K×d}, K ≤ d, and the population loss

    L(W) = tr(WΔWᵀ) + μ S_h(WΣWᵀ),   S_h(M) = E_a h(aᵀMa),   a uniform on the unit sphere,

with μ ≥ 0 and h continuous and bounded on [0, ∞), as for SIGReg, also for its expected value at a finite batch size. The *costs* γ₁ ≤ … ≤ γ_d are the eigenvalues of Σ^{−1/2}ΔΣ^{−1/2}; the cost of a feature is 2(1 − ρ) for its correlation ρ between the views. We assume γ₁ > 0. Smaller images are Sx, Sx' with a matrix S ∈ ℝ^{m×d} of rank m ≥ K, for instance the averages over 2 × 2 pixels. Let L_S be the same loss for these views, γ'₁ ≤ … ≤ γ'_m their costs, and F_g(n) = Σ_{i≤K} gᵢnᵢ + μS_h(diag n) for n ∈ [0, ∞)^K.

**Theorem 1.** Minimizers of L, L_S and F_γ exist.

1. L_S(V) = L(VS), and γ'ᵢ ≥ γᵢ for i ≤ m.
2. For every minimizer n of F_γ, 0 ≤ min L_S − min L ≤ Σ_{i≤K} (γ'ᵢ − γᵢ) nᵢ.
3. If γ'ᵢ = γᵢ for i ≤ K, then for every weight μ the minima agree, and the embedding covariances at the minimizers of L and of L_S have the same spectra.
4. Let r be the smallest number of nonzero entries of a minimizer of F_γ. Then min L_S > min L if and only if γ'ᵢ > γᵢ for some i ≤ r.

**Relation to earlier results.** The inequality in item 1 is eigenvalue interlacing; for canonical correlations under linear maps of the views it is stated in [7]. There it is also shown that for VICReg with linear encoders the optimal loss depends on the views only through the K largest canonical correlations and does not increase when one of them grows. The reduction (R) is the counterpart for the regularizer S_h. Items 2 to 4 add the bound on the gap, the agreement of the spectra at every weight, and the exact condition for a gap.

So the image size matters at the optimum only through the costs of the r features that are learned. If the small images keep them, the optimum and its dependence on the weight are unchanged and only the training step is cheaper. If not, small images lose at the optimum, and more steps cannot make up for it.

*Proof.* Put U = WΣ^{1/2} and Γ = Σ^{−1/2}ΔΣ^{−1/2}, so L = tr(ΓUᵀU) + μS_h(UUᵀ). S_h depends only on the spectrum n₁ ≥ … ≥ n_K of UUᵀ, since a is rotation invariant. With orthonormal eigenvectors uⱼ of UᵀU, tr(ΓUᵀU) = Σⱼ nⱼuⱼᵀΓuⱼ ≥ Σⱼ γⱼnⱼ, by Σ_{j≤k} uⱼᵀΓuⱼ ≥ Σ_{j≤k} γⱼ for all k and summation by parts. Equality holds for eigenvectors of Γ, and every n occurs because K ≤ d. For given entries F_γ is smallest in decreasing order. Hence (R): min L = min F_γ, and the spectra at the minimizers of L are the decreasing minimizers of F_γ. As γ₁ > 0 and h is continuous and bounded, L and F_γ are continuous and tend to infinity, so minimizers exist. By the first part, the same holds for L_S and F_γ', since K ≤ m.

(1) VSx has covariance VSΣSᵀVᵀ, and likewise for the difference. For the costs, γ'ᵢ is the minimum over i-dimensional subspaces E ⊆ ℝ^m of the maximum of uᵀΔu/uᵀΣu over nonzero u ∈ SᵀE, and SᵀE has dimension i.
(2) The lower bound is (1). For the upper bound, min L_S = min F_γ' ≤ F_γ'(n) = min L + Σ(γ'ᵢ − γᵢ)nᵢ.
(3) Then F_γ' = F_γ; use (R).
(4) If γ'ᵢ = γᵢ for i ≤ r, take a minimizer of F_γ with r nonzero entries, in decreasing order; (2) gives equality. Conversely let the minima agree and let n' be a decreasing minimizer of F_γ'. Then F_γ(n') ≤ F_γ'(n') = min L, so n' minimizes F_γ and Σ(γ'ᵢ − γᵢ)n'ᵢ = 0. It has at least r nonzero entries, the first ones, so γ'ᵢ = γᵢ for i ≤ r. ∎

**Observation 5 (the costs on CIFAR-10).** For linear features of the pixels under the views of the recipe, `sim/costs.py` fits the directions with the smallest costs on 40000 images and evaluates their costs on views of 10000 others. The sum of the K = 16 smallest costs is 25.64 at 16 px and 25.62 at 32 px at the ridge 0.1 (relative to the mean variance), the best of the four values tried at both sizes. With less ridge the 32 px directions are overfitted and the estimate at 32 px is the higher one: the ratio of the sums is 0.99, 0.95 and 0.92 at 10⁻², 10⁻³ and 10⁻⁴. So for linear features 32 px gives no measurable advantage over 16 px here. The same holds almost unchanged for much smaller images (`sim/costs_sizes.py`): at the ridge 0.1 the sum is 25.73 at 8 px and 26.05 at 4 px, only 0.4 % and 1.7 % above 32 px. The costs of linear pixel features therefore hardly react to the image size at all, and they do not explain the result at 16 px for the network or show which size is small enough. These costs lie between 1.14 and 1.82, where 2 means unrelated views: linear features of pixels are poor, and the theorem and this observation do not cover the ResNet of the table.

| Main result | Status |
|---|---|
| Theorem 1 | Proof.Lean.main |
| Observations 1 to 4 | Empirical.simulated (this set-up only) |
| Observation 5 | Empirical.simulated |
| Observations 6 and 7 | Empirical.simulated (this set-up only) |
| Observations 8 and 9 | Empirical.simulated (this set-up only, two seeds) |
| Observation 10 | Empirical.simulated (this set-up only) |

**Scope.** The theorem is about minimizers of the population loss for linear encoders and normal views, not about the speed of training. Experiments: two data sets with small images, ResNet-18, three seeds, and two for the longer training on CIFAR-10 (at most 84 epochs). The variants with epochs at half resolution see more data in the same time (28 and 20 epochs against 12, 84 and 48 against 36), so the gain can come from the larger number of cheap steps; at an equal number of epochs only Observation 2 applies. For still longer training or larger data sets the order may change, as the ImageNet values of [4] suggest. The resolution schedules of [2] to [5] were not compared.

## Lean

[`lean/`](lean/) is a Lean 4 project with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound), as listed by [`lean/LejepaDyn/Axioms.lean`](lean/LejepaDyn/Axioms.lean) with its output in [`lean/axioms.txt`](lean/axioms.txt). It uses Lean v4.36.0-rc1 and Mathlib at revision d875a8de5222f62cf1c2fafc7984588adadc990a. Build with `lake exe cache get` and then `lake build` in `lean/`. The new modules are `SmallImages`, `Spectra` and `Resolution`; the other modules of `LejepaDyn` are those of [`lejepa-linear-dynamics`](../lejepa-linear-dynamics/), and `SigregDim` is from [`sigreg-dimension-stiffness`](../sigreg-dimension-stiffness/). `CauchyInterlacing` and `SpectralForm` come from complexitylib (Apache-2.0, see [`PORTING.md`](lean/LejepaDyn/PORTING.md)).

- Existence and the reduction (R): `loss_eq_objective`, `spectra_eq`, with `cost_ge` for the bound on the invariance term.
- Item 1: `loss_downsample` (L_S(V) = L(VS)) and `cost_le_cost` (γ'ᵢ ≥ γᵢ for i ≤ m).
- Items 2 and 4: `smaller_images`, from `gap_bounds` and `gap_pos_iff`.
- Item 3: `gap_zero_all_weights` for the minima and `spectra_agree` for the spectra.
- `smaller_images_nonvacuous`: an example with d = 2 and m = K = 1 in which all hypotheses hold, once with the smallest cost kept and once with a rise from 1 to 2.

*Conventions.* The theorem starts from the covariances: Σ = R² and SΣSᵀ = R'² with symmetric invertible R and R', which exist as Σ is positive definite and S has rank m. The costs are the ordered eigenvalues of R⁻¹ΔR⁻¹; that those of the smaller images are again positive is `small_posDef`. The law of a is any rotation-invariant probability law on the unit sphere, and `rotInv_uniLaw` constructs one. The function h is continuous on ℝ and bounded on [0, ∞); a function given on [0, ∞) only is extended by h(0), which changes neither loss.

## Files

`sim/costs.py` and `sim/costs_sizes.py` (Observation 5), `sim/res_cifar.py` (the 20-epoch runs used an earlier version without the resolution option, otherwise with the same training and evaluation code) and `sim/runs.jsonl` (the twelve runs of the first table, the untrained network, the two short runs and the six longer runs). For STL-10: `sim/stl10_64.py` (data), `sim/res_stl.py` and `sim/runs_stl.jsonl` (the 18 runs and the six longer ones).

## References

1. R. Balestriero, Y. LeCun. LeJEPA: provable and scalable self-supervised learning without the heuristics. arXiv:2511.08544, 2025.
2. M. Tan, Q. V. Le. EfficientNetV2: smaller models and faster training. ICML 2021, arXiv:2104.00298.
3. M. T. Koçyiğit, T. M. Hospedales, H. Bilen. Accelerating self-supervised learning via efficient training strategies. WACV 2023, 5643-5653. doi:10.1109/WACV56688.2023.00561
4. Y.-H. Cao, J. Wu. Rethinking self-supervised learning: small is beautiful. arXiv:2103.13559, 2021.
5. J. Zhang, J. Wang, Z. Sun, J. Zou, R. Balestriero. FastDINOv2: frequency based curriculum learning improves robustness and training speed. NeurIPS 2025. doi:10.52202/085713-1147
6. H. Touvron, A. Vedaldi, M. Douze, H. Jégou. Fixing the train-test resolution discrepancy. NeurIPS 2019, arXiv:1906.06423.
7. J. Chapman, L. Wells, A. Lawry Aguila. Unconstrained stochastic CCA: unifying multiview and self-supervised learning. ICLR 2024, arXiv:2310.01012.
