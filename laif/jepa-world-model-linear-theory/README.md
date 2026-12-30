# What a JEPA world model keeps: an exactly solvable linear world

Written 24 Nov 2026.

A JEPA world model such as LeWM [1] trains an encoder and a predictor with two terms: the error of predicting the next latent from the current latent and the action, and a regularizer (SIGReg [2]) that pushes the latents towards the standard normal law. Planning then searches for actions whose predicted latent is close to the latent of a goal. Several recent studies report that such models can lose what planning needs: latents that follow static content of the scene [3], latents that barely respond to the action [4], and lost controllable modes [5]; the remedies add an inverse-dynamics term that reads the action from consecutive latents [4, 5, 6, 7, 8].

This folder solves the objective exactly in a linear world with normal noise, for a latent dimension K below the state dimension. The solution says which directions of the state the prediction objective keeps (Theorem 1), shows that actuator noise makes every near-minimizer blind to the action (Theorem 2), shows that an inverse-dynamics term can be met by a latent whose response to the action is arbitrarily small (Theorem 3), and gives a term, the covariance between future latents and past actions, whose optimum is the top eigenspace of a controllability matrix and which has no such loophole (Theorem 4). This term, like every term with zero derivative at zero action covariance, has zero gradient at an action-blind latent, so gradient descent can stay at such a latent although the minimizer is elsewhere; the unsquared norm of the covariances has no such stationary points (Theorem 5). Two further results concern an inverse-dynamics term over H steps: a nonzero value of it still certifies how many reachable directions the latent keeps (Theorem 6), and without process noise it does not prefer unstable modes over stable ones (Theorem 7). A small pixel test shows the same three effects with a convolutional encoder, and shows that the inverse-dynamics term together with T_H gives latents that carry the agent. With the code and the TwoRoom task of [1] and a static distractor added to the frames, the two terms together raise the planning success from 31 % to 73 % (mean of three training seeds), while on the task without the distractor they lower it from 100 % to 70 %.

## Setting

**World.** The state s_t ∈ ℝ^d follows s_{t+1} = A s_t + B a_t + w_t with actions a_t ∼ N(0, I_m), noise w_t ∼ N(0, Q), all independent of each other and of s_t, and s_t stationary with covariance Σ ≻ 0, so Σ = AΣAᵀ + BBᵀ + Q. Static content is included: a coordinate with s_{t+1} = s_t that varies between episodes is a mode with eigenvalue 1, no action and no noise. The observation is x_t = C s_t with C injective, so a linear encoder z = Wx is z = Es with an arbitrary K × d matrix E = WC, and C plays no further role.

**Objective.** The latents are normal, so the regularizer vanishes exactly when EΣEᵀ = I_K. The prediction loss of an encoder is L(E) = min E|z_{t+1} − f(z_t, a_t)|² over all predictors f.

**Whitened coordinates.** Let Ã = Σ^{−1/2}AΣ^{1/2}, B̃ = Σ^{−1/2}B and Q̃ = Σ^{−1/2}QΣ^{−1/2}. Then ÃÃᵀ + B̃B̃ᵀ + Q̃ = I, and the encoders with EΣEᵀ = I are exactly E = UᵀΣ^{−1/2} with UᵀU = I_K. Write M = UᵀÃU and G = UᵀB̃. The matrix G is the action response of the latent: z_{t+1} = M z_t + G a_t + η_t.

## Results

**Theorem 1 (what the prediction loss measures).** For E = UᵀΣ^{−1/2},

    L(E) = tr(UᵀQ̃U) + ‖(I − UUᵀ)ÃᵀU‖²_F = K − ‖UᵀÃU‖²_F − ‖UᵀB̃‖²_F,

attained by the linear predictor f(z, a) = Mz + Ga. The first term is the share of the latent variance that is fresh noise, the second is what leaks in from the discarded directions. Consequences:

- L(E) is at least the sum of the K smallest eigenvalues of Q̃, with equality when the span of the corresponding eigenvectors is invariant under Ãᵀ.
- For decoupled modes (A, Q and Σ diagonal) the minimizers keep the K modes with the smallest noise share qᵢ = Qᵢᵢ/Σᵢᵢ. Neither the gain of a mode in the observation nor its response to the action enters: the variance that an action explains and the variance that the past explains count the same.
- L(E) = 0 exactly when EQ = 0 and EA = PE for some P, that is, when the latent is a noise-free autonomous function of the state.

**Theorem 2 (action-blind minimizers).** Assume the actuators are noisy, Q ⪰ σ²BBᵀ with σ > 0. Then every encoder with EΣEᵀ = I satisfies

    ‖G‖²_F ≤ L(E)/σ².

So the action response of an encoder is bounded by its prediction loss. If in addition K noise-free autonomous directions exist (a K-dimensional subspace 𝒱 with Aᵀ𝒱 ⊆ 𝒱 and Q𝒱 = 0, for example K static modes), the minimum of L is 0, and every minimizer has G = 0 and z_{t+1} = Pz_t with P orthogonal: the predicted latent after any sequence of actions is P^H z_t, and the cost of a planner does not depend on the actions.

**Theorem 3 (inverse dynamics asks for decodability, not for response).** Let L_inv(E) = min E|a_t − h(z_t, z_{t+1})|² over all readouts h.
(a) If I − MMᵀ is invertible, L_inv(E) = m − tr(Gᵀ(I − MMᵀ)^{−1}G).
(b) Let u be a static direction (unit, Ãᵀu = u) and v a unit vector orthogonal to u. The one-dimensional latent along u_ε = (u + εv)/√(1 + ε²) has prediction loss O(ε²) and action response ‖G‖² = ε²|B̃ᵀv|²/(1 + ε²), yet the readout explains the share

    |B̃ᵀv|² / ((1 + M_ε)(1 − vᵀÃv)) → |B̃ᵀv|² / (2(1 − vᵀÃv))   (ε → 0)

of the action variance, for every ε > 0. A readout of the difference z_{t+1} − z_t does the same.
(c) Let K = 1. For static modes and decoupled scalar modes with (αᵢ, bᵢ², qᵢ), αᵢ² + bᵢ² + qᵢ = 1 and 0 ≤ αᵢ < 1, where bᵢ² is the share of the variance of mode i due to its action, the infimum of L + λL_inv keeps mode i at full scale only when

    λ > λᵢ = 2(1 + αᵢ) qᵢ/bᵢ²,

and below λᵢ it is approached by latents whose action response tends to 0. For negative αᵢ this can fail: with the modes (−3/5, 11/25, 1/5) and
(−24/25, 71/2500, 1/20) and λ = 1/2, the latent with squared weights 25/169 and 144/169 on them has cost 0.337 (without the common constant λ(m − 1)), below 0.356, the least cost of a single
mode at full scale or on a static latent. For K > 1 the thresholds compare the two costs of one mode, and that no mixture is better is checked only numerically.

**Theorem 4 (the action-covariance term).** For a horizon H ≥ 1 let

    T_H(E) = Σ_{h=1}^{H} ‖Cov(z_{t+h}, a_t)‖²_F.

(a) T_H(E) = tr(UᵀW̃_H U) with W̃_H = Σ_{h=0}^{H−1} Ã^h B̃B̃ᵀ(Ã^h)ᵀ = Σ^{−1/2}W_HΣ^{−1/2}, where W_H is the H-step controllability matrix, and 0 ⪯ W̃_H ⪯ I. For a unit vector u, uᵀW̃_H u is the share of the variance of the direction u that the last H actions caused.
(b) Over all encoders with EΣEᵀ = I, T_H is maximal exactly on the span of eigenvectors for the K largest eigenvalues of W̃_H, with value their sum.
(c) The latent displacements that action sequences of total energy 1 reach in H steps form the ellipsoid with matrix UᵀW̃_H U. So the maximizers of T_H are the latents in which goals are cheapest to reach.
(d) T_H is quadratic in the scale of an action-dependent component: the latent of Theorem 3(b) has T_H = ε² vᵀW̃_H v/(1 + ε²). In the world of Theorem 3(c) the minimizers of L − μT_H keep mode i exactly when μ > qᵢ/wᵢ with wᵢ = bᵢ²(1 − αᵢ^{2H})/(1 − αᵢ²), which is at most qᵢ/bᵢ², a factor 2(1 + αᵢ) or more below λᵢ.

**Theorem 5 (action-blind latents are stationary).** Call a latent action-blind when Cov(z_{t+h}, a_t) = 0 for h = 1, …, H; by Theorem 4(a) this means W̃_H U = 0.
(a) Let φ be a function of the covariances C_h = Cov(z_{t+h}, a_t), h = 1, …, H, that is differentiable at 0 with zero derivative there, such as T_H. For any encoder that depends differentiably on its parameters, φ has zero gradient at every action-blind encoder. So every action-blind stationary point of L, in particular every minimizer in Theorem 2, is a stationary point of L − μφ for every μ.
(b) In the world of Theorem 3(c), let one column of a static latent turn towards mode i by the angle ε. Then

    L − μT_H = ε²(qᵢ + (1 − αᵢ)² − μwᵢ) + O(ε⁴),

and the second variation under any small perturbation is the sum of such terms over the columns and modes. If μ < (qⱼ + (1 − αⱼ)²)/wⱼ for every mode j, the static latents are local minima of L − μT_H. If in addition μ > qᵢ/wᵢ for some i, they are not global minima (Theorem 4(d)).
(c) Let N_H(E) = Σ_{h=1}^{H} ‖Cov(z_{t+h}, a_t)‖_F, the sum of unsquared norms. If W̃_H ≠ 0, then for every μ > 0 no action-blind encoder is a local minimizer of L − μN_H. With one scalar mode, along the rotation of (b) the objective is f(s) = (qᵢ + (1 − αᵢ)²)s − (1 − αᵢ)²s² − μSᵢ√s, where s = sin²ε and Sᵢ = bᵢ Σ_{h<H} |αᵢ|^h, so its minimizer s* is positive for every μ > 0.

**Inverse dynamics over H steps.** Theorems 6 and 7 and Proposition 8 use the same dynamics s_{t+1} = A s_t + B a_t + w_t and a linear latent z = Es, but need neither stationarity nor EΣEᵀ = I, so A may have unstable modes. The actions a_0, …, a_{H−1} ∼ N(0, I_m) are independent of each other and of (s_0, w). Let R_H = [A^{H−1}B, …, AB, B], so that R_H R_Hᵀ = W_H, whose range is the space reachable in H steps, let a be the vector of the mH action coordinates in this order, and let

    e_H(E) = min E|a − h(z_0, z_H)|² over all readouts h,

the endpoint inverse-dynamics loss of [5] (there divided by H, with affine readouts). Its value for a constant readout is mH.

**Theorem 6 (what a nonzero inverse-dynamics loss certifies).** For every law of (s_0, w) and every matrix E,

    e_H(E) ≥ mH − rank(E R_H).

So a readout with expected loss ℓ proves rank(E R_H) ≥ mH − ℓ. If ℓ < mH − rank(R_H) + 1, then E is injective on the space reachable in H steps.

At loss 0 the second statement is the injectivity result of [5, Theorem 1], which holds for more general action laws, and [5] notes that loss 0 cannot be reached when mH is larger than the latent dimension; that a loss below that of a constant readout rules out a fully collapsed latent, the case rank(E R_H) ≥ 1, is noted in [6]. The condition is sufficient, not necessary: with process noise the loss can stay above the threshold even for E = I. Linearity of the encoder is needed: a nonlinear scalar latent can encode several action coordinates.

**Theorem 7 (without process noise the term does not choose between modes).** Let w = 0, let s_0 be normal with nonsingular covariance, let rank(R_H) = d, let E have rank K ≤ d, and let p(E) = min E|z_1 − g(z_0, a_0)|² over all predictors g. For every λ > 0,

    p(E) + λ e_H(E) ≥ λ(mH − K),

with equality exactly when the row space of E is invariant under Aᵀ. So all K-dimensional invariant subspaces give the same value, whatever the growth rates of their modes. If the stable modes contain such a subspace, some minimizers over the encoders of rank K give weight zero to every unstable mode.

When such a subspace exists, the constraint Cov(z_0) = I changes neither the minimum nor the optimal row spaces. For the prediction loss with a regularizer, minimizers that miss unstable modes are given in [5, Lemma 2] and, for multi-step prediction and by the same choice of an invariant subspace, in [16, Theorem 5.7]; Theorem 7 adds the action term. It is consistent with [5]: Theorem 1 there concerns loss 0, while here the loss is at least mH − K, which is positive for K < mH, and Theorem 2 there concerns the leading eigenspace of W_H, not the minimizers of the loss.

*A numerical observation.* The matrices and the laws of s_0 and of the actions (30 % passive episodes) of the two-mode example in [5, Appendix A.5, Example 1] have one unstable mode (1.25), one stable mode (0.85), one input and no process noise. With K = 1 and affine readouts, the encoder that keeps only the unstable mode and the encoder that keeps only the stable mode have the same population value for H = 2, 3, 4, 5: prediction loss 0 and action loss H − 1 in units of the action variance. The four mixtures of the two modes that were computed have a larger value. This is a statement on the population objective, not on training.

**Proposition 8 (process noise: the growth rate cancels in the action term).** Let the modes be decoupled scalars with s_{t+1,i} = αᵢ s_{t,i} + bᵢ a_{t,i} + w_{t,i}, each with its own input, and let w be normal white noise with variance q > 0 for each mode. The latent z = sᵢ has

    e_H = mH − bᵢ²/(bᵢ² + q)

for every H ≥ 1 and every law of s_0 independent of (a, w). So among single modes with the same noise variance the action term prefers those with larger |bᵢ|, whatever their growth rate. The prediction term can still depend on the growth rate: for a latent of unit variance it is q/Var(sᵢ).

Taken together: the prediction objective ranks directions by how little fresh noise they carry and treats static content as ideal; with noisy actuators it removes the action from the latent; reading the action back restores it only as an arbitrarily small component; a term that measures how much of the latent variance the actions cause selects the controllable directions with a finite, explicit weight; in its squared form it gives no gradient at a latent that is already blind to the action, while the unsquared form does.

## Pixel test

A small world from pixels tests Theorems 1, 3 and 5 beyond the linear setting (script `sim/pixel_toy.py`, CPU).

- **World.** Images of 32 × 32 pixels. The agent is a bump of width 0.05 at a position p ∈ [0, 1]² that moves by p′ = clip(p + 0.08(a + 0.5e)) with a, e ∼ N(0, I₂), so the actuators are noisy. The background is a sum of 6 fixed cosine patterns of total amplitude 0.5, with coefficients drawn once per episode from the uniform law with unit variance, so it is static content within an episode.
- **Model.** A convolutional encoder (three stride-2 layers and two linear layers) to K = 4 latents and an MLP predictor of z_{t+1} from (z_t, a_t). The loss is the squared prediction error plus SIGReg with weight 0.1 (64 slices, 17 knots on [0, 3], the statistic scaled by the batch size as in the code of [1]). Training runs 3000 steps of Adam (learning rate 10⁻³) on batches of 64 episodes of 6 steps.
- **Variants.** LeWM (prediction and SIGReg); inverse dynamics (plus the squared error of an MLP that reads a_t from (z_t, z_{t+1}), weight 1); inverse dynamics and T_H (plus −μT_H with μ = 10 and H = 3, computed on batch-whitened latents so that Cov(z) = I as in Theorem 4); and, as a reference, a supervised linear readout of p from z with weight 10, which shows what a latent that carries the agent gives.
- **Measures.** R² of a linear probe of the agent position and of the background coefficients from z (2000 frames, half for fitting). The action response, the variance over 64 random actions of the predicted next latent, summed over coordinates. Goal reaching by random-shooting control: 256 candidate sequences of 5 actions, replanned at each of 25 steps, with the squared latent distance to the image of the goal (same background) as cost. The mean start distance is 0.53, and an episode succeeds when the final distance is below 0.1 (100 episodes).

Three seeds, mean ± standard deviation:

| Variant | Position R² | Background R² | Action response | Success | Final distance |
|---|---|---|---|---|---|
| LeWM | 0.00 ± 0.00 | 0.60 ± 0.08 | 0.001 ± 0.000 | 1.3 ± 1.5 % | 0.60 ± 0.06 |
| Inverse dynamics | 0.01 ± 0.01 | 0.58 ± 0.11 | 0.002 ± 0.001 | 5.0 ± 1.0 % | 0.48 ± 0.05 |
| Inverse dynamics and T_H | 0.57 ± 0.42 | 0.41 ± 0.18 | 0.096 ± 0.075 | 17.0 ± 3.6 % | 0.30 ± 0.10 |
| Position readout (reference) | 0.98 ± 0.01 | 0.31 ± 0.01 | 0.114 ± 0.014 | 22.7 ± 6.7 % | 0.18 ± 0.01 |

LeWM keeps the background and ignores the agent, as Theorems 1 and 2 predict for static content and noisy actuators. Inverse dynamics raises the action response only to 0.002, against 0.11 for a latent that carries the agent: the small-component solution of Theorem 3. With T_H added, the agent position becomes linearly readable in two of the three seeds (R² 0.78 and 0.84, and 0.08 in the third) and goal reaching rises from 5 % to 17 %. With the term T_H alone (μ = 1 and μ = 10, seed 0) the latent stays action-blind (action response 0.001), in line with Theorem 5(a): the inverse-dynamics term supplies a small action component, and T_H, whose gradient grows with that component, enlarges it.

## Test with the code of [1]

The two terms were added to the training code released with [1] (commit 8edfeb3, imported unchanged by the wrapper in [`lewm/`](lewm/)) and tested on its TwoRoom task, with a static distractor added to the frames.

- **Task and evaluation.** TwoRoom with the dataset of [1] (10000 episodes, 920809 frames) and the planning evaluation of [1]: the cross-entropy method with 300 samples and 30 iterations, horizon 5, receding horizon 5, a budget of 50 steps, and 50 episodes that start from dataset states with the goal 25 steps ahead (evaluation seed 42, so the episodes are the same for every variant).
- **Distractor.** Every frame of an episode gets the same smooth colour pattern, added after the normalization of the images: 6 fixed cosine patterns, with coefficients per colour channel drawn once per episode from the uniform law with unit variance (18 static factors), scaled to amplitude 1 in normalized pixel units, which gives a standard deviation of about 0.8 per pixel (`lewm/distract.py`). Training and evaluation episodes draw their patterns from the same law with disjoint seeds, and the goal image of an episode carries the pattern of that episode.
- **Scale.** Images of 64 × 64 pixels (patch size 8), batch 64, 4000 training steps, training seeds 3072 (the default of [1]), 1 and 2, on one laptop GPU. In the code of [1] the seed sets the data split and the order of the samples; the initial weights are drawn without a seed, so they differ between all runs. All other settings are those of [1]: a ViT-tiny encoder, latent dimension 192, history 3, SIGReg with weight 0.09 and 1024 slices, AdamW with learning rate 5·10⁻⁵ and the warmup and cosine schedule.
- **Variants.** LeWM; inverse dynamics (an MLP reads the action block a_t from (z_t, z_{t+1}), squared error, weight 1); inverse dynamics and T, with weight μ = 0.1. Here T = Σ_{h=1}^{3} tr(C_hᵀ(Σ_z + λI)⁻¹C_h), with C_h = Cov(z_{t+h}, a_t) and Σ_z = Cov(z) estimated on the batch, and λ the mean latent variance, held fixed in the gradient. This ridge form departs from the exact whitening of Theorem 4: with 192 latent coordinates and a few hundred frames per batch, exact whitening fits chance correlations. At Cov(z) = I the ridge form equals T_H/2. The weight μ = 0.1 was set before any evaluation, from the size of T against the prediction loss, and was not tuned.

Planning success on the 50 evaluation episodes, per training seed, and over the three seeds the mean ± standard deviation and the 95 % score interval for a binomial proportion on the pooled 150 episodes (rounded outwards):

| Variant | Seed 3072 | Seed 1 | Seed 2 | Mean ± sd | Pooled interval | TwoRoom without distractor |
|---|---|---|---|---|---|---|
| LeWM | 34 % | 26 % | 34 % | 31.3 ± 4.6 % | 24 to 40 % | 100 % (seed 3072) |
| Inverse dynamics | 40 % | | | | | |
| Inverse dynamics and T | 74 % | 70 % | 74 % | 72.7 ± 2.3 % | 65 to 80 % | 70 % (seed 3072) |

The clean task is solved by LeWM at this scale, and the distractor lowers its success to about 31 %. Its prediction loss at the end of training is about 0.004 with the distractor against 0.024 without it, in line with Theorem 1: the static pattern is the easiest content to predict. Inverse dynamics alone gives 40 % (seed 3072), and its readout explains only about 2 % of the action variance (squared error 0.98 for normalized actions), the small-component solution of Theorem 3. Inverse dynamics and T give about 73 %, and the lowest seed of this variant (70 %) lies above the highest seed of LeWM (34 %). Without the distractor the same variant reaches 70 % against 100 % for LeWM, and its prediction loss is about 0.33 against 0.024: at μ = 0.1 the term pulls the latent towards the action response at a cost to prediction, which helps only when static content would otherwise fill the latent. Planning under static-background distractors on the four tasks of [1] is studied in [12], with a static crop of a wood texture per rollout. There an inverse-dynamics model reaches 100 % on TwoRoom at 25 steps and a regularizer on embeddings of difference images 99.6 %, against 28.8 % for LeWM, with another distractor, image size and training budget. The variants here are compared with each other under one small budget; the inverse-dynamics variant at 64 × 64 pixels and 4000 steps stays well below the level of [12]. The three seeds share the same evaluation episodes, so the pooled interval treats the 150 runs as independent and is narrower than an interval over new episodes would be.

A second set of runs varies the weight of T, with the settings fixed before any of them was evaluated: training seed 3072, with and without the distractor, the same 50 evaluation episodes.

| Weight of T | With distractor | Without distractor |
|---|---|---|
| none (LeWM) | 34 % | 100 % |
| μ = 0.1 | 74 % | 70 % |
| μ = 0.1, falling linearly to 0 over training | 84 % | 98 % |
| μ = 0.03 | 86 % | 98 % |
| μ = 0.01 | 66 % | 98 % |

With the weight 0.03, or 0.1 falling to 0, the variant keeps the gain under the distractor and nearly matches LeWM on the clean task: 86 % and 84 % with the distractor, 98 % without it, against 34 % and 100 % for LeWM. At μ = 0.01 the gain under the distractor is smaller (66 %). These runs use one training seed. The runs with μ = 0.03 and μ = 0.01 were trained and evaluated on the CPU, the others on the laptop GPU.

### Share of the encoder output that varies between frames

[14] measures the share f_H = tr Cov(H)/E‖H‖² of the encoder output H (the class token before the projector) that varies between inputs, and labels a training seed as collapsed when f_H is below 0.05 at the end of training. The label describes the representation. We measured f_H on 1024 frames of the TwoRoom data without the distractor for 16 models trained on them: 12 LeWM models with 200 to 4000 steps and SIGReg weight 0.02, 0.09 or 0.4, and the 4 variants with T above.

| Model (4000 steps) | f_H | Effective rank of H | Planning success, two sets of 50 episodes |
|---|---|---|---|
| LeWM | 0.19 % | 10.9 | 100 %, 98 % |
| LeWM, SIGReg weight 0.02 | 0.06 % | 5.5 | 100 %, 100 % |
| LeWM, SIGReg weight 0.4 | 0.21 % | 26.5 | 94 %, 92 % |
| μ = 0.1, falling to 0 | 0.43 % | 33.4 | 98 %, 98 % |
| μ = 0.03 | 0.48 % | 37.0 | 98 %, 100 % |
| μ = 0.01 | 0.19 % | 18.9 | 98 %, 100 % |
| μ = 0.1 | 0.93 % | 52.8 | 70 %, 62 % |
| all 16 models, range | 0.01 to 0.93 % | 2.1 to 52.8 | 26 to 100 % |

All 16 models lie below 5 %, and five of them reach at least 98 % on both sets of episodes. The rank correlation of f_H with the mean success is 0.12 over the 16 models, which differ in length of training, weight and extra terms; over the 7 models with 4000 steps it is −0.74 (p = 0.06). So in this setting a small f_H goes together with good planning in several models. The planner uses the projected latent, of which about 96 % or more varies between frames in every model.

This is one task with 64 × 64 pixels, at most 4000 steps at batch size 64 and one training seed per model, and the comparison was made after the models had been trained for other purposes. [14] trains on four tasks together at 224 × 224 pixels and for more steps, so these numbers do not test its rule there. Other measures of a latent world model are compared with planning success in [15], which proposes a score that covers the encoder, the predictor and the planner.

## Proofs

**Theorem 1.** Let s̃ = Σ^{−1/2}s, which has covariance I, and split s̃_t = Uz_t + s̃⊥ with s̃⊥ = (I − UUᵀ)s̃_t, uncorrelated with z_t. Then z_{t+1} = Uᵀ(Ãs̃_t + B̃a_t + w̃_t) = Mz_t + Ga_t + η_t with η_t = UᵀÃs̃⊥ + Uᵀw̃_t. All variables are jointly normal and η_t is uncorrelated with (z_t, a_t), so Mz + Ga is the conditional mean and L(E) = E|η_t|² = tr(UᵀÃ(I − UUᵀ)ÃᵀU) + tr(UᵀQ̃U). The second form follows from Uᵀ(ÃÃᵀ + B̃B̃ᵀ + Q̃)U = I_K. The bound is the extremal property of the trace for the K smallest eigenvalues. For decoupled modes Ã and Q̃ are diagonal and the coordinate subspace of the K smallest qᵢ attains the bound. L(E) = 0 means UᵀQ̃U = 0, that is EQEᵀ = 0 and hence EQ = 0, and (I − UUᵀ)ÃᵀU = 0, which says that the row space Σ^{−1/2} span(U) of E is invariant under Aᵀ.

**Theorem 2.** From BBᵀ ⪯ Q/σ², ‖G‖²_F = tr(UᵀB̃B̃ᵀU) ≤ tr(UᵀQ̃U)/σ² ≤ L(E)/σ². A basis of 𝒱, normalized so that EΣEᵀ = I, gives L(E) = 0 by the last item of Theorem 1. For a minimizer G = 0 and η = 0, so z_{t+1} = Mz_t, and I = Cov(z_{t+1}) = MMᵀ.

**Theorem 3.** (a) Since a_t is uncorrelated with z_t, the best readout uses r = z_{t+1} − Mz_t = Ga_t + η_t, with Cov(r) = I − MMᵀ from Cov(z_{t+1}) = I, and explains tr(Gᵀ Cov(r)^{−1} G). (b) From uᵀ(ÃÃᵀ + B̃B̃ᵀ + Q̃)u = 1 and |Ãᵀu| = 1, B̃ᵀu = 0 and Q̃u = 0. Since ÃÃᵀ ⪯ I, |Ãu − u|² = |Ãu|² − 2uᵀÃu + 1 ≤ 0, so Ãu = u. Hence uᵀÃv = vᵀÃu = 0, M_ε = (1 + ε²vᵀÃv)/(1 + ε²) and 1 − M_ε = ε²(1 − vᵀÃv)/(1 + ε²), G_ε = εB̃ᵀv/√(1 + ε²), and the explained share is |G_ε|²/(1 − M_ε²). The loss is 1 − M_ε² − |G_ε|² = O(ε²). For the difference, z_{t+1} − z_t = (M_ε − 1)z_t + G_εa_t + η_t has the same ratio of the action part to the rest up to the term (M_ε − 1)z_t of variance O(ε⁴). (c) For a scalar mode v = eᵢ, vᵀÃv = αᵢ, |B̃ᵀv|² = bᵢ² and 2(1 − αᵢ) = bᵢ² + qᵢ + (1 − αᵢ)². Carrying mode i on a static latent costs λ(1 − bᵢ²/(bᵢ² + qᵢ + (1 − αᵢ)²)) in the limit; keeping it at full scale costs qᵢ + λ(1 − bᵢ²/(bᵢ² + qᵢ)). With bᵢ² + qᵢ = (1 − αᵢ)(1 + αᵢ) the difference of the two shares is bᵢ²/(2(1 + αᵢ)).

**Theorem 4.** (a) s̃_{t+h} = Ã^{h−1}B̃a_t plus terms uncorrelated with a_t, so Cov(z_{t+h}, a_t) = UᵀÃ^{h−1}B̃. Iterating I = ÃÃᵀ + B̃B̃ᵀ + Q̃ gives I = Ã^H(Ã^H)ᵀ + Σ_{h<H} Ã^h(B̃B̃ᵀ + Q̃)(Ã^h)ᵀ ⪰ W̃_H. (b) is the extremal property of the trace. (c) The displacement is Σ_h UᵀÃ^{H−1−h}B̃a_h, a linear image of the unit ball whose matrix is UᵀW̃_H U. (d) u_εᵀW̃_H u_ε = ε²vᵀW̃_H v/(1 + ε²) since W̃_H u = 0 for a static u; for scalar modes the objective is a sum over the kept modes of qᵢ − μwᵢ, and wᵢ ≥ bᵢ².

**Theorem 5.** (a) The gradient of φ(C(θ)) is Dφ(C(θ)) applied to the derivative of C(θ), and Dφ(0) = 0. (b) With the column u = cos ε v + sin ε eᵢ, the matching diagonal entry of M is cos²ε + αᵢ sin²ε and the matching row of G is sin ε bᵢ, so with s = sin²ε, L = 2(1 − αᵢ)s − (1 − αᵢ)²s² − bᵢ²s and T_H = wᵢs, and 2(1 − αᵢ) − bᵢ² = qᵢ + (1 − αᵢ)². Under a general small perturbation X of the columns the off-diagonal entries of M and G change at order |X|², so they enter L at order |X|⁴. (c) For v ≠ 0 in the range of W̃_H, W̃_H U = 0 gives v ⟂ span(U). Turning one column of U towards v/|v| by ε makes C_h = sin ε · eₖ(v/|v|)ᵀÃ^{h−1}B̃, and these rows do not all vanish since vᵀW̃_H v > 0. So the objective is L(U) + εℓ − μ|ε|n + O(ε²) with n > 0, and one sign of ε lowers it. The formula for f follows from the computation in (b), with Σ_h ‖C_h‖_F = √s Sᵢ.

**Theorem 6.** With ω = Σ_k A^{H−1−k}w_k, s_H = A^H s_0 + R_H a + ω, so (z_0, z_H) is a function of (s_0, ω, E R_H a), and e_H(E) ≥ E|a − E[a | s_0, ω, E R_H a]|². Since a is independent of (s_0, ω), this equals E|a − E[a | E R_H a]|², and for a ∼ N(0, I) it is the trace of the projection onto ker(E R_H), which is mH − rank(E R_H). If ℓ < mH − rank(R_H) + 1, then rank(E R_H) > rank(R_H) − 1, so the two ranks are equal and ker E meets the range of R_H only in 0.

**Theorem 7.** rank(R_H) = d gives rank(E R_H) = K, so e_H(E) ≥ mH − K by Theorem 6, and p(E) ≥ 0. This is the bound, and equality forces p(E) = 0, so that EAs_0 is a function of Es_0. For a normal s_0 with nonsingular covariance this holds exactly when ker E ⊆ ker EA, that is, EA = PE for some P. Conversely, if EA = PE, then p(E) = 0 and EA^H = P^H E, so z_H − P^H z_0 = E R_H a and e_H(E) = mH − K. Replacing E by GE with G invertible keeps the row space, so an optimal E can be scaled to Cov(z_0) = I.

**Proposition 8.** The inputs of the other modes are independent of z. For the own input, y = z_H − α^H z_0 = Σ_k α^{H−1−k}(b a_k + w_k) is independent of z_0, and all variables in it are normal, so the explained variance is Σ_k Cov(a_k, y)²/Var(y) = b²S/((b² + q)S) with S = Σ_{k<H} α^{2k}.

## Scope and status

| Result | Scope | Status | Posted |
|---|---|---|---|
| Theorem 1 | Linear world with normal noise, white normal actions independent of the state, injective linear observation, linear encoder with EΣEᵀ = I, any predictor of z_{t+1} from (z_t, a_t) | In whitened coordinates, Lean: the identity for linear predictors (`loss_eq`, `predErr_min`), the lower bound with its equality case (`loss_ge_smallest`, with `trace_extremal`), the minimizers for decoupled modes (`decoupled_minimizers`) and the condition for zero loss (`loss_zero_iff`); the rest: Claim; checked numerically | 2026-11-24 |
| Theorem 2 | As Theorem 1, with Q ⪰ σ²BBᵀ | In whitened coordinates, Lean: the bound (`response_le`, with `whiten_noise`), and G = 0 and MMᵀ = I at zero loss (`response_zero_of_loss_zero`, `minimizer_orthogonal`); the rest: Claim; checked numerically | 2026-11-24 |
| Theorem 3 | As Theorem 1; (b) for K = 1 and a static direction; (c) for K = 1, static and decoupled scalar modes with 0 ≤ αᵢ < 1 | In whitened coordinates, Lean: (a) for linear readouts (`inv_loss`), the action response and the explained share with its limit in (b) (`static_dir`, `share_formula`), (c) (`thm3c`, `thm3c_static_limit`, `lambda_threshold`) and its failure for negative α (`thm3c_mixture_beats`); the rest: Claim; checked numerically | 2026-11-24 |
| Theorem 4 | As Theorem 1; (d) for the world of Theorem 3(c) | In whitened coordinates, Lean: the trace identity and 0 ⪯ W̃_H ⪯ I (`cov_action`, `W_le_one`), the maximum in (b) and its maximizers under a gap (`T_max`, `T_max_iff`), (c) (`reach_ellipsoid`), (d) (`T_static`, `mu_threshold`, `thm4d`); the rest: Claim; checked numerically | 2026-11-24 |
| Theorem 5 | (a) any differentiable encoder, population or batch covariances; (b) the world of Theorem 3(c); (c) as Theorem 1, the formula for one scalar mode | Lean: (a) (`zero_grad_blind_matrix`), one column turned towards one mode and the local minima in (b) (`rotation_objective`, `thm5b_local_min`), (c) (`thm5c`, and `unsquared_not_min` for the scalar objective f); the rest: Claim; checked numerically | 2026-11-24 |
| Theorem 6 | Linear world, any A, any law of (s_0, w) independent of the actions, white normal actions, linear encoder of any size, any readout; expected loss, not a finite-sample estimate | Proved above, not in Lean; checked numerically | 2026-12-30 |
| Theorem 7 | As Theorem 6, with w = 0, s_0 normal with nonsingular covariance, rank(R_H) = d and encoders of rank K ≤ d; the observation on the example of [5] is numerical only | Proved above, not in Lean; checked numerically | 2026-12-30 |
| Proposition 8 | Decoupled scalar modes, each with its own input, normal white noise of constant variance | Proved above, not in Lean; checked numerically | 2026-12-30 |
| Pixel test | The world above, K = 4, 3 seeds, 3000 steps; not the architecture or the tasks of [1] | Numerical only | 2026-11-25 |
| Test with the code of [1] | TwoRoom of [1] with the static distractor above, 64 × 64 pixels, 4000 steps, three training seeds, 50 evaluation episodes; the weight of T for one seed | Numerical only | 2026-11-30 |
| Share of the encoder output | TwoRoom of [1] without the distractor, 64 × 64 pixels, 16 models with one training seed each, 100 evaluation episodes per model | Numerical only | 2026-12-23 |

Not covered: nonlinear worlds and encoders, actions chosen by a policy that depends on the state, predictors that see a window of past latents, finite samples and the dynamics of training, and experiments beyond the tests above, in particular other tasks of [1], other distractors and full image size. With a policy that depends on the state, the covariance in T_H is to be taken after removing from a_t its regression on z_t.

Relation to other work, to our knowledge: linear results with the controllability matrix for an inverse-dynamics term are in [5], conditions under which the full state and transition are identified at full latent dimension in [9, 10], and a split of the latent into controllable and uncontrollable parts in [11]. The formulas of Theorems 1 to 4 for K below the state dimension, the bound of Theorem 2, the small-component solution of Theorem 3, the term T_H and the stationarity of Theorem 5 are, to our knowledge, not in these works. For Theorems 6 and 7: [5] shows injectivity on the reachable space at loss 0, [17] recovers the hidden subspace from an inverse model at loss 0 and bounds the effect of noise, [5] and [16] show that prediction losses can miss unstable modes, and [16] studies multi-step reconstruction losses. The rank bound for a nonzero loss, the tie of Theorem 7 and the formula of Proposition 8 are, to our knowledge, not in these works.

## Lean

The folder [`lean/`](lean/) holds the library `LewmLinear` (Lean 4.36.0-rc1, Mathlib revision `d875a8de5222f62cf1c2fafc7984588adadc990a`). It uses only the standard axioms; [`lean/axioms.txt`](lean/axioms.txt) lists the output of `#print axioms` for every named theorem.

- `LewmLinear/Basic.lean`: Theorems 1 and 2 in whitened coordinates, where the world is At, Bt, Qt with At Atᵀ + Bt Btᵀ + Qt = I and a latent with unit covariance is z = Uᵀs with UᵀU = I. The error of a linear predictor P z + R a is ‖P − M‖² + ‖R − G‖² + K − ‖M‖² − ‖G‖² with M = Uᵀ At U and G = Uᵀ Bt (`predErr_eq`, `predErr_min`). The loss K − ‖M‖² − ‖G‖² is the noise share tr(Uᵀ Qt U) plus the leakage tr(Uᵀ At (I − UUᵀ) Atᵀ U) (`loss_eq`, Theorem 1), the leakage is nonnegative (`leak_nonneg`), and under Qt ⪰ σ² Bt Btᵀ the action response satisfies σ² ‖G‖² ≤ loss (`response_le`, Theorem 2), so a latent with zero loss has G = 0 (`response_zero_of_loss_zero`). The noise condition passes to whitened coordinates (`whiten_noise`).
- Content of the hypotheses: a scalar world and a two-dimensional world with positive leakage meet the hypotheses of `response_le` with the bound 1/4 ≤ 1/2 and 1/4 ≤ 3/4 (`response_le_nonvacuous`, `response_le_nonvacuous_leak`), the bound fails without actuator noise (`response_le_fails_without_noise`), and a world with a nonzero action matrix has a latent of zero loss (`response_zero_nonvacuous`).
- `LewmLinear/ZeroLoss.lean`: the consequences of Theorem 1. Assuming the extremal property of the trace [13, Corollary 4.3.39] (`TraceExtremal`), the loss is at least the sum of the K smallest eigenvalues of Qt, with equality when span(U) is invariant under Atᵀ and the columns of U are eigenvectors for these eigenvalues (`loss_ge_smallest`). For diagonal At and Qt the latent made of K distinct modes has the sum of their noise shares as its loss, whatever the action matrix is (`decoupled_min`, `decoupled_min_indep`). The loss is zero exactly when Uᵀ Qt U = 0, equivalently Qt U = 0, and (I − UUᵀ) Atᵀ U = 0 (`loss_zero_iff`). A latent with zero loss and G = 0 has MMᵀ = I (`minimizer_orthogonal`).
- `LewmLinear/InverseDyn.lean`: Theorem 3. The least error of a linear readout of a_t from (z_t, z_{t+1}) is m − tr(Gᵀ(I − MMᵀ)⁻¹G) when I − MMᵀ is invertible (`inv_loss`). A static unit direction u has Btᵀu = 0, Qt u = 0 and At u = u (`static_dir`), and along u_ε the formulas for M_ε, ‖G‖² and the explained share hold, with the limit of the share as ε → 0 (`share_formula`). For one scalar mode the cost at full scale is below the limiting cost on a static latent exactly when λ > 2(1 + α)q/b² (`lambda_threshold`).
- `LewmLinear/Control.lean`: Theorem 4, with T_H defined as Σ_{h<H} ‖Uᵀ At^h Bt‖²_F. It equals tr(UᵀW̃_H U) (`cov_action`), and 0 ⪯ W̃_H ⪯ I (`W_le_one`). Assuming `TraceExtremal`, its maximum over UᵀU = I is the sum of the K largest eigenvalues of W̃_H (`T_max`). The displacements reachable with energy at most 1 are the image of the unit ball under a matrix L with LLᵀ = UᵀW̃_H U (`reach_ellipsoid`). W̃_H u = 0 for a static u, with the formula of (d) along u_ε (`T_static`), and for one scalar mode with |α| < 1 the closed form of w, w ≥ b² and the sign of q − μw (`mu_threshold`).
- `LewmLinear/Stationary.lean`: Theorem 5. If φ has zero derivative at 0 and the covariances vanish at θ₀ and are differentiable there, φ of the covariances has zero derivative at θ₀ (`zero_grad_blind`, `zero_grad_blind_matrix`). With the entries of M and G for one column turned towards one mode, L − μT_H is the quadratic of (b) in s = sin²ε, and s = 0 is a strict local minimum on s ≥ 0 for μ < (q + (1 − α)²)/w (`rotation_objective`). The function f(s) = cs − rs² − μS√s with c, r ≥ 0 and μ, S > 0 is negative for small s > 0, and each of its minimizers on [0, 1] is positive (`unsquared_not_min`).
- Each of these theorems has an instance that meets its hypotheses, in the lemmas ending in `_nonvacuous`; `TraceExtremal` is proved for d = K = 1 (`traceExtremal_fin_one`).
- `LewmLinear/MinimizerSets.lean`: the minimizers over all latents, in whitened coordinates. The extremal property of the trace holds (`trace_extremal`), so the earlier theorems that take `TraceExtremal` as a hypothesis hold without it, and under a gap only the frames that span the extreme eigenvectors attain it (`trace_eq_smallest_iff`, `trace_eq_largest_iff`). For decoupled modes the minimum of L is the sum of the K smallest noise shares, attained under a gap only by the latents on those modes (`decoupled_minimizers`); the same holds for L − μT_H with qᵢ − μwᵢ (`thm4d`, `mode_beats_static`), and under a gap T_H is maximal only on the top eigenspace (`T_max_iff`). Theorem 3 (c): for K = 1, 0 ≤ αᵢ ≤ 1 and a static mode the infimum of L + λL_inv is the least cost of a single mode, at full scale or on a static latent (`thm3c`), the second approached by latents whose action response tends to 0 (`thm3c_static_limit`); for any α two modes suffice (`thm3c_two_modes`), and `thm3c_mixture_beats` is the example with negative α. Theorem 5: for μ below all local thresholds every latent on static modes is a local minimizer of L − μT_H among all latents (`thm5b_local_min`), and for W̃_H ≠ 0 and μ > 0 no action-blind latent is a local minimizer of L − μN_H (`thm5c`).

Not formalized: Theorems 6 and 7 and Proposition 8; that the best predictor of z_{t+1} and the best readout of a_t are linear (the conditional mean of normal variables), the change to whitened coordinates, and the formula Cov(z_{t+h}, a_t) = UᵀÃ^{h−1}B̃; in Theorem 2 the statement on the planner; in Theorem 3 the order ε² of the prediction loss and the readout of the difference in (b), and the numerical statement for K > 1 in (c); in Theorem 5 the formula for the second variation under a general perturbation in (b) and the derivation of f in (c).

## Simulations

Scripts in [`sim/`](sim/), run with NumPy, SciPy and PyTorch, with asserts, on one core; the folder [`lewm/`](lewm/) runs with the code of [1] and stable-worldmodel 0.1.1 on a laptop GPU.

- `population.py`: Theorem 1 on a random world with d = 8, K = 3: the loss of an explicit regression on 400000 simulated steps against both closed forms (within 2 %), and gradient descent on an unconstrained encoder and predictor with a whitening penalty against the maximum of ‖UᵀÃU‖² + ‖UᵀB̃‖² over orthonormal U (0.111 against 0.114).
- `action_blind.py`: Theorem 3(a) against a regression (within 2 %). Three static modes and two scalar modes with actuator noise σ = 0.5: at λ = 0 the minimizer has loss and action response 0 (Theorem 2); for λ on both sides of the thresholds λᵢ = 0.75 and 0.95, the infimum and the action response against Theorem 3(c) (to 3·10⁻⁴).
- `action_covariance.py`: Theorem 4(a) on simulated data (within 3 %), (b) against a numerical maximization (to 10⁻⁵), and (d) on the same world as above with H = 4: thresholds μᵢ = 0.083 and 0.188, value and action response on both sides (to 10⁻⁴).
- `saddle.py`: Theorem 5 on the same world: the gradient on the manifold of orthonormal frames at the static latent is 0 for μ = 0.1, 1 and 10; the second variation along each mode matches qᵢ + (1 − αᵢ)² − μwᵢ (local thresholds 0.105 and 0.502); at μ = 0.094, between the global and the local threshold of mode 0, 300 random small perturbations of the static latent raise the objective, while keeping mode 0 lowers it below 0. For the unsquared term with one scalar mode the minimum over frames matches min f and the action response b²s* for μ = 0.002, 0.01, 0.05 and 0.5 (s* = 0.0008, 0.020, 1, 1).
- `inverse_dynamics.py`: Theorem 7, and the bound of Theorem 6 without process noise, on random systems with 2 to 5 states and real eigenvalues, for the most stable and the most unstable invariant subspace and for random encoders with affine readouts, and Proposition 8 for four pairs of growth rate and gain, all with exact linear algebra.
- `two_mode_example.py`: the numerical observation after Theorem 7.
- [`lewm/`](lewm/): the test with the code of [1]. `train_b2.py` adds the two terms to the training code of [1] (options `+b2.lam_inv`, `+b2.mu` and `+b2.mu_anneal=1`, which lets the weight fall linearly to 0), `distract.py` adds the distractor in training and evaluation (`B2_DISTRACT=1.0`), `eval_b2.py` runs the planning evaluation of [1], `run.sh` trains and evaluates one variant (about 45 minutes on a laptop GPU, or about 2 hours on one CPU core with `DEV=cpu`), `results.jsonl` holds the success counts of both tables, and `encoder_share.py` with `encoder_share.jsonl` gives the share of the encoder output for the 16 models.
- `pixel_toy.py`, `run_pixel.sh`, `pixel_table.py`, `pixel_runs.jsonl`: the pixel test. `run_pixel.sh` runs the 12 runs of the table and the 2 runs with T_H alone (about 4 minutes each on 2 CPU threads), and `pixel_table.py` prints the table from the results.

## References

1. L. Maes, Q. Le Lidec, D. Scieur, Y. LeCun, R. Balestriero. LeWorldModel: stable end-to-end joint-embedding predictive architecture from pixels. arXiv:2603.19312, 2026.
2. R. Balestriero, Y. LeCun. LeJEPA: provable and scalable self-supervised learning without the heuristics. arXiv:2511.08544, 2025.
3. Y. Chen, Q. Hou, J. Jeong, Y. Zhu, H. Jiang, A. Said. Motion-guided contrastive regularization for latent world models. arXiv:2611.06901, 2026.
4. F. Strohm, P. Wagner, J. Schwab, M. Huber. Keeping JEPA world models plannable when little of the frame moves. arXiv:2610.03137, 2026.
5. L. F. Toso, Y. LeCun, J. Anderson, O. Bounou. Preserving unstable modes through inverse dynamics in JEPA world models. arXiv:2610.07540, 2026.
6. P. Ivashkov, R. Balestriero, B. Schölkopf. Sensorimotor world models: perception for action via inverse dynamics. arXiv:2606.20104, 2026.
7. Z. Zhang, Y. Wang, Z. Guan, Y. Yang, B. Shi, T. Zong, H. Yi, G. Chao, X. Chen, T. Yang, C. Bao, T. Yu, J. Zhou, J. Xu. Delta-JEPA: learning action-sensitive world models via latent difference decoding. arXiv:2606.31232, 2026.
8. J. Boylan, C. Hokamp. No Gaussian required: contrastive inverse dynamics for JEPA world models. arXiv:2608.17542, 2026.
9. D. Klindt, Y. LeCun, R. Balestriero. When does LeJEPA learn a world model? arXiv:2605.26379, 2026.
10. X. Zhang, Y. Guan, B. Zhang, H. Li, Y.-Q. Zhang, S. E. Li. On the identifiability of controlled world models. arXiv:2607.22430, 2026.
11. M. Byrd, R. Wright, S. Ha. CF-JEPA: improving robustness of JEPA world models via controllability factorization. arXiv:2610.00727, 2026.
12. M. Karmann, S. Li, C. Internò, B. Andreis, D. Klindt, R. Balestriero. MotionJEPA: preventing temporal feature collapse by capturing visual changes in latent space. arXiv:2609.23881, 2026.
13. R. A. Horn, C. R. Johnson. Matrix Analysis, second edition. Cambridge University Press, 2013.
14. J. Sun, Y. Feng, M. Liu, H. Xu, L. Ye, Z. Han, et al. SADL: on the demand-supply geometry of representation collapse. arXiv:2611.21596, 2026.
15. H. Wu, R. Balestriero, M. Levine. VIScore: diagnosing planning-relevant quality in latent world models. arXiv:2608.11174, 2026.
16. P. Lutkus, L. Lindemann, S. Tu. Learning stabilizing latent feedback controllers via multi-step backward losses. arXiv:2610.40931, 2026.
17. A. Frandsen, R. Ge. Extracting latent state representations with linear dynamics from rich observations. arXiv:2006.16128, 2020.

## Use of AI

Claude Fable 5.2, Claude Opus 5.5 and Claude Opus 5.6 (Anthropic) were used throughout this research: to explore approaches, to develop and check the derivations, to write the simulation scripts, and to draft the text.
