# LeJEPA at half and at rising image resolution on CIFAR-10

2026-12-23

Training first on small images and then on larger ones is a known way to save time. It is used in supervised training [2] and, for several self-supervised methods, with a joint schedule of learning rate and resolution [3]. For contrastive learning, a small fixed resolution was reported to be faster and often more accurate [4], and for DINOv2 a curriculum with low frequencies first shortens the training [5]. This page measures the idea for LeJEPA [1], which has no teacher and no stop-gradient, against the plain recipe at equal training time.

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

**Observation 3 (16 px throughout).** Training at 16 px only is better than the rising schedule by 1.49 points on average, in every seed (0.90, 2.01, 1.57; one-sided Welch test p = 0.014), and better than 12 epochs at 32 px by 4.16 points (every run at least 3.99 points above every run with 12 epochs, p < 0.001), again in slightly less time. So the last epochs at 32 px do not help in this set-up. Against 20 epochs at 32 px the mean is 1.01 points higher (1.47, 1.14, 0.41), in about 60 % of the time; this comparison was not planned, and its 95 % Welch interval, −0.20 to +2.21, contains 0.

**Observation 4 (the resolution at which features are read).** The same networks trained at 16 px reach only 73.73, 73.77 and 73.43 when the probe is trained and tested on 16 px images, 7.3 points less than at 32 px. A gain from testing at a higher resolution than in training is known for supervised classifiers [6]: random resized crops enlarge the objects in training.

| Main result | Status |
|---|---|
| Observations 1 to 4 | Empirical.simulated (this set-up only) |

**Scope.** One data set, one network, short training and three seeds. The variants with 16 px epochs see more data in the same time (28 and 20 epochs against 12), so the gain can come from the larger number of cheap steps; at an equal number of epochs only Observation 2 applies. For longer training the order may change. The resolution schedules of [2] to [5] were not compared.

## Files

`sim/res_cifar.py` (the 20-epoch runs used an earlier version without the resolution option, otherwise with the same training and evaluation code) and `sim/runs.jsonl` (the twelve runs of the table, the untrained network and the two short runs).

## References

1. R. Balestriero, Y. LeCun. LeJEPA: provable and scalable self-supervised learning without the heuristics. arXiv:2511.08544, 2025.
2. M. Tan, Q. V. Le. EfficientNetV2: smaller models and faster training. ICML 2021, arXiv:2104.00298.
3. M. T. Koçyiğit, T. M. Hospedales, H. Bilen. Accelerating self-supervised learning via efficient training strategies. WACV 2023, 5643-5653. doi:10.1109/WACV56688.2023.00561
4. Y.-H. Cao, J. Wu. Rethinking self-supervised learning: small is beautiful. arXiv:2103.13559, 2021.
5. J. Zhang, J. Wang, Z. Sun, J. Zou, R. Balestriero. FastDINOv2: frequency based curriculum learning improves robustness and training speed. NeurIPS 2025. doi:10.52202/085713-1147
6. H. Touvron, A. Vedaldi, M. Douze, H. Jégou. Fixing the train-test resolution discrepancy. NeurIPS 2019, arXiv:1906.06423.
