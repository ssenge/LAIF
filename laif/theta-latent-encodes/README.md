# What the Theta latent encodes

Written 11 Dec 2026.

## Scope

Theta [1] encodes the weights of a network, cut into tokens of 256 weights, into 128 numbers per token, and decodes latents back into weights. This folder reports measurements of what that latent represents, for the released checkpoints Theta-200M, Theta-1B and Theta-3B (the 3B checkpoint converted to bfloat16). Each test uses one task and one small architecture:

- **CNN zoo:** a CIFAR-10 network with three 3×3 convolutions (32, 64, 128 channels), a hidden layer of 256 units and 10 outputs, 620,362 weights, trained for 8 epochs. Six seeds. Seed 0 has test accuracy 0.748.
- **BERT-tiny:** the 2-layer, hidden size 128 BERT (4.4M weights), whose tensor names and shapes occur in the checkpoint's store, with a 6-way classification head. The fine-tunes use 8,000 training examples and 2 epochs; test sets are the 872 SST-2 validation examples and 1,500 AG News test examples.
- **ResNet-18:** the torchvision ResNet-18 with ImageNet weights (11.7M weights), whose tensor names and shapes are in the store.
- **C10-16:** the 14,666-weight CIFAR-10 network with three convolutions of 16, 32 and 32 channels, global average pooling and a linear layer, used for latent optimization.

For the CNN networks, the layer-name vector (LAPE) of each tensor is the vector stored in the checkpoint for a tensor of the same kind (convolution or linear, weight or bias) and exactly the same shape. For BERT-tiny the exact keys are in the store, except the new classification head, which takes the vector of the 2-class head of the same width. Seeds are fixed in every script. The statements below are numerical measurements: no Lean, and no claim beyond the stated models, sizes and tasks.

## 1. Hidden-unit permutations

Relative latent distance ‖z − z′‖ / ‖z‖ over all tokens, CNN zoo, seed 0. A hidden-unit-permuted copy computes the same function (logits agree to 1e-3).

| Pair | 200M | 1B | 3B |
|---|---|---|---|
| original and hidden-unit-permuted copy | 1.373 | 1.384 | 1.391 |
| two different permuted copies | 1.358 | 1.381 | 1.375 |
| original and independently trained network | 1.400 | 1.385 | 1.391 |
| original and the same network after one more epoch | 0.120 | 0.103 | 0.167 |

So the latent distance of a hidden-unit-permuted copy equals that of an independent network, and is about ten times that of a fine-tuned copy.

BERT-tiny, Theta-200M. The hidden units of the feed-forward block are permuted in both layers (logits agree to 1e-4). The permutation changes 4.4% of the tokens. On those tokens the relative latent distance is 1.382. For a copy fine-tuned on SST-2 (97% of the tokens change) the relative distance on the changed tokens is 0.014.

Accuracy after encoding and decoding, Theta-200M, six CNN seeds (drop against the original network, in accuracy points; relative weight error):

| Order of the hidden units | Accuracy drop | Relative error |
|---|---|---|
| as trained | 9.1 ± 2.2 | 0.424 |
| random permutation 1 | 9.0 ± 3.2 | 0.430 |
| random permutation 2 | 8.1 ± 2.9 | 0.423 |
| matched to the seed-0 network by weight matching [2] (5 seeds) | 9.7 ± 2.3 | 0.436 |
| sorted by the norm of the incoming weights | 15.1 ± 7.5 | 0.492 |

Sorting by incoming norm is a canonical form: permuted copies then have identical latents (distance 0 for all six seeds).

## 2. Merging

**CNN, one base and two class-split fine-tunes.** The base is seed 0. Two fine-tunes train on disjoint random halves of the classes (3 splits, 3 epochs each). Mean test accuracy over both halves of the classes; the original base has 0.748. "Latent" decodes the combined latents. "Latent with decoder residual" takes the base weights plus dec(z_merged) − dec(z_base).

| | weight space | latent, 200M | latent, 1B | latent, 3B |
|---|---|---|---|---|
| decoded base alone | | 0.682 | 0.655 | 0.701 |
| averaging, λ = 0.5 | 0.772 | 0.703 | 0.643 | 0.687 |
| averaging with decoder residual, λ = 0.5 | | 0.766 | 0.748 | 0.733 |
| task arithmetic, λ = 1 | 0.715 | 0.507 | 0.604 | 0.661 |
| task arithmetic with decoder residual, λ = 1 | | 0.614 | 0.708 | 0.672 |

**BERT-tiny, SST-2 and AG News, Theta-200M.** One 6-way head, with SST-2 read from logits 0 and 1 and AG News from logits 2 to 5. Test accuracy (SST-2, AG News), one run:

| | weight space | latent | latent with decoder residual |
|---|---|---|---|
| averaging, λ = 0.5 | (0.718, 0.721) | (0.508, 0.479) | (0.705, 0.560) |
| task arithmetic, λ = 1 | (0.758, 0.796) | (0.578, 0.782) | (0.749, 0.811) |

The decoded base has (0.508, 0.256) against (0.487, 0.281) for the original.

**Independently trained pairs.** Accuracy along the straight line between two CNNs of the zoo (pairs of seeds 0-1, 2-3, 4-5; endpoints 0.756 and 0.762 on average). Midpoint accuracy:

| Path | 200M | 1B | 3B |
|---|---|---|---|
| weights | 0.187 | 0.187 | 0.187 |
| weights after matching [2] | 0.686 | 0.686 | 0.686 |
| latents | 0.116 | 0.101 | 0.103 |
| latents after matching | 0.506 | 0.266 | 0.165 |

## 3. Latent optimization

[1] trains a network by running Adam on the 128-dimensional latent tokens, with the weights w = w0 + dec(z) − dec(z0), z0 = enc(w0), after rescaling every token to norm √128, and reports 2.8× fewer steps than Adam on the weights for a small CIFAR-10 network. The measurements below use C10-16 with the same update rule, Theta-200M, 126 latent tokens, batch size 128, and the number of steps to reach 62% test accuracy, because this network reaches 64 to 66% after 10,000 steps with Adam. Median over seeds 2000 to 2004 for Adam with the default β₂ and over seeds 2000 to 2002 for every other row; all times on one Apple GPU.

| Method (learning rate) | Median steps | ms per step | Median time to target |
|---|---|---|---|
| Adam on weights (0.003) | 6,600 (one of five seeds not reached in 8,000) | 10.0 | 65 s |
| Adam on weights (0.006) | 4,775 | 10.2 | 46 s |
| Adam on weights (0.01) | 4,775 | 10.3 | 47 s |
| Adam, β₂ = 0.95 (0.01) | 5,000 | 8.9 | 45 s |
| SGD with momentum 0.9 (0.1) | 4,100 | 9.3 | 38 s |
| Adam in a block-wise random orthogonal basis, blocks of 16 (0.006) | 2,975 | 8.6 | 25 s |
| Adam in a block-wise random orthogonal basis, blocks of 256 (0.01) | 2,825 | 9.2 | 26 s |
| Adam in a block-wise random orthogonal basis, blocks of 1024 (0.01) | 3,650 | 9.9 | 35 s |
| Theta-200M latent, Adam (0.03) | 2,350 | 39.7 | 91 s |
| Theta-200M latent, Adam (0.01) | 3,775 | 37.9 | 151 s |
| global random linear decoder, 16,128 to 14,666, gain 0.07 (0.1) | 4,100 | 18.9 | 75 s |
| token-local random linear decoder with Theta's per-token gains (0.3) | 3,150 | 11.3 | 34 s |

A latent step costs 3.9 times an Adam step, so the time to reach 62% is 91 s against 46 s for Adam and 38 s for SGD with momentum. In steps, Theta reaches the target 2.0 times sooner than Adam at its best of the tried rates and 1.7 times sooner than SGD with momentum.

In the rotated-basis rows, Adam runs on u with w = w0 + Qu, where Q is block diagonal with random orthogonal blocks that stay inside each weight tensor; the rows use seeds 2000 to 2002 and the best of four learning rates. The same method with blocks of 256 on two further tasks, median steps over three seeds: for the 0.62M CIFAR-10 CNN of the zoo (70% test accuracy) Adam needs 775 steps (learning rate 0.002, the largest of three), SGD with momentum 975 and the rotated basis 725 (11.1, 11.1 and 18.2 ms per step); for a 3072-256-10 MLP on flattened CIFAR-10 (50%) Adam needs 775 (learning rate 0.0003, the smallest of three), SGD with momentum 850 and the rotated basis 900 (1.2, 1.0 and 9.7 ms per step).

The random decoders replace Theta's decoder by a linear map with Gaussian entries. The gain 0.07 is the ratio of the norm of the weight change to the norm of the latent change for random latent changes, measured for Theta's decoder at z0. The token-local map sends each latent token only to the 256 weights of its own token, with the Frobenius norm of that token's Jacobian block taken from Theta.

**Pullback at z0 (C10-16, seed 2000).** The Jacobian J of the weights with respect to the latents is 14,666 × 16,128. Its squared Frobenius norm is 69.0 (estimated from 24 random directions), its largest singular value is 3.68 and its 96th largest is 0.057 (randomized range finder with 96 directions), so the stable rank ‖J‖²_F / σ₁² is 5.1. The per-layer root mean square gains lie between 0.035 and 0.087. The top five singular directions put 91 to 96% of their energy on the weights of the third convolution (63% of all weights), and within the third convolution 88% of the energy of the top direction (73 to 79% for the next three) sits in one output channel. The gain of a latent token (Frobenius norm of its Jacobian block) ranges from 0.13 to 3.2 with median 0.56 over seeds 2000 to 2002, and 72 to 82% of it acts on the weights of the token itself. A gradient step on the latents equals a gradient step on the weights preconditioned by J Jᵀ, to first order.

## 4. Reconstruction and local behaviour of decode∘encode

Theta-200M. Relative reconstruction error ‖D(E(w)) − w‖ / ‖w‖ over the weights and biases (batch-norm statistics and the new classification head excluded). Perturbed copies add Gaussian noise with standard deviation s times the standard deviation of each tensor (three noise seeds each).

| Network | checkpoint | s = 0.001 | s = 0.01 | s = 0.03 | s = 0.1 | re-initialised |
|---|---|---|---|---|---|---|
| ResNet-18, ImageNet weights | 0.406 | 0.406 | 0.406 | 0.406 | 0.408 | 0.576 |
| BERT-tiny, pretrained | 0.328 | 0.328 | 0.328 | 0.328 | 0.328 | 0.345 |

So the reconstruction error of a checkpoint equals that of its perturbed copies up to s = 0.1.

For a base network w and a nearby network w′ = w + δ, the table gives the gain ‖D(E(w′)) − D(E(w))‖ / ‖δ‖ and the cosine between D(E(w′)) − D(E(w)) and δ.

| w′ − w | relative size of δ | gain | cosine |
|---|---|---|---|
| ResNet-18, Gaussian | 0.00087 | 10.3 | 0.05 |
| ResNet-18, Gaussian | 0.0087 | 4.3 | 0.13 |
| ResNet-18, Gaussian | 0.087 | 1.7 | 0.33 |
| BERT-tiny, Gaussian | 0.00097 | 3.0 | 0.33 |
| BERT-tiny, Gaussian | 0.0097 | 2.1 | 0.46 |
| BERT-tiny, Gaussian | 0.097 | 1.2 | 0.82 |
| BERT-tiny, one epoch of SST-2 fine-tuning (8,000 examples, learning rate 5e-5) | 0.012 | 1.9 | 0.47 |
| CNN zoo seed 0, one more epoch (learning rate 1e-4) | 0.031 | 3.4 | 0.25 |
| CNN zoo seed 0, Gaussian | 0.010 | 9.5 | 0.05 |
| CNN zoo seed 0, Gaussian | 0.10 | 2.9 | 0.19 |

So the decoded difference of two nearby networks is 1.2 to 10 times as large as their difference, and its cosine with the difference is between 0.05 and 0.82.

## Lean

`lean/ThetaLatent/Canon.lean` and `lean/ThetaLatent/Pullback.lean`, library `ThetaLatent`, only the standard axioms (`lean/axioms.txt`). The library builds against the current Mathlib master of its manifest (`lean/lake-manifest.json`).

- `sort_comp_perm`, `canonRows_perm`: sorting the rows of a layer by a key is invariant under permutations of the rows when the keys are pairwise different. `canonRows_not_invariant` shows that this assumption is needed (two rows with equal keys).
- `MLP2.canon_act`: for a network with two hidden layers, sorting the first layer, reordering the columns of the second layer the same way, sorting the second layer and reordering the output columns gives a form that does not change when the hidden units of both layers are permuted, under the condition that the keys are pairwise different at both layers. An example shows that the conditions can hold. This is the canonical form of section 1.
- `hasGradientAt_comp`: the gradient of a loss composed with a decoder is the adjoint of the Jacobian applied to the loss gradient. `weight_step`, `loss_change_latent_step`, `precond_nonneg`, `loss_change_neg`: a latent gradient step moves the decoded point to first order by the gradient preconditioned by J Jᵀ, which is positive semidefinite, and changes the loss by -η ‖Jᵀg‖², which is negative when the latent gradient is non-zero. This is the statement used in section 3.

The measurements of the sections above are numerical and are not part of the Lean library.

## Limits

- One task and one small architecture per test; seeds as listed; the optimization comparison uses a 62% target and learning-rate grids of 3 to 4 values.
- 1B and 3B appear in sections 1 and 2 only; sections 3 and 4 use Theta-200M.
- Layer-name vectors are taken from the checkpoint's store as described under Scope.
- The BERT-tiny merge rows are single runs, with about one accuracy point of sampling error.

## Reproduction

`sim/` holds the scripts, `results/` the JSON files of every table. Set `WS_ROOT` to a work directory containing `dl/theta-200M`, `dl/theta-1B`, `dl/theta-3Bbf` (checkpoints from [1], the last one converted to bfloat16), `dl/bert-tiny` (the 2-layer, hidden size 128 BERT), `data/cifar10-hf`, `data/glue` and `data/ag_news` (the Hugging Face copies of CIFAR-10, SST-2 and AG News). Run `exp1b.py` first (it trains the CNN zoo and uses Theta-200M), then `run_scale.sh 200M`, `run_scale.sh 1B` and `run_scale.sh 3Bbf` (the permutation, merging and interpolation tests of each size), `exp4.py`, `run_lopt.sh` and `run_rot.sh` for section 3, and `exp6.py` and `exp7.py` for section 4 (they need `dl/resnet18-tv`, the torchvision ResNet-18 weights in safetensors form). Every script ends with a JSON file, and asserts check that the permutations preserve the function, that sorting gives permutation-invariant weights and that matching reduces the distance between the two networks.

## References

1. Weight Space Labs. Theta: a foundation model of neural networks. Release of 8 December 2026, weightspacelabs.ai/theta.
2. S. K. Ainsworth, J. Hayase, S. Srinivasa. Git Re-Basin: Merging Models modulo Permutation Symmetries. ICLR 2023, arXiv:2209.04836.
