# Latent prediction against masked reconstruction: a finite-sample threshold under view-specific nuisance

2026-11-30

Joint-embedding predictive methods predict the representation of one view from another, while masked autoencoders reconstruct the masked input itself. At the population level, linear latent prediction with whitened embeddings is canonical correlation analysis (the alignment objective of [4]) and linear masked reconstruction is reduced-rank regression (the prediction objective of [4]), and both can recover the shared signal. Finite-sample comparisons were named as open in [5] (Section 6) and [4]. This folder gives one such comparison: in a two-view spiked model whose views carry independent low-rank nuisance of variance ν, both linear encoders have the same leading error c/n, but the encoder of masked reconstruction has a second-order term κν²/n² that the whitened latent-prediction encoder does not have. Masked reconstruction therefore reaches its parametric rate only once n is of order ν, while the latent-prediction encoder does not depend on ν.

## Setting

Two views of a latent signal s ∼ N(0, I_r):

    x_v = A s + B_v n_v + σ e_v,   v = 1, 2,

with n_v ∼ N(0, ν I_q) independent across the views (view-specific nuisance, such as a texture that differs between crops), e_v ∼ N(0, I_d), A = U diag(a₁, …, a_r) with UᵀU = I, and B_v with orthonormal columns and Aᵀ B_v = 0. The sample size is n.

- **Masked linear reconstruction.** The rank-r least-squares map from x₁ to x₂, Ŵ = Û Ûᵀ Σ̂₂₁ Σ̂₁₁⁻¹ with Û the top r eigenvectors of Σ̂₂₁ Σ̂₁₁⁻¹ Σ̂₁₂. Its encoder is Ê = Ûᵀ Σ̂₂₁ Σ̂₁₁⁻¹.
- **Linear latent prediction with whitening.** Encoders for both views whose embeddings have identity sample covariance, trained to predict one embedding from the other. The minimizer is sample canonical correlation analysis; the view-1 encoder is the top r canonical weights. With exact whitening of normal data, the isotropy regularizer SIGReg [8] imposes the same constraint.
- **Measure.** The excess risk of the encoder for downstream use: the population error of the best linear probe of s from z = Ê x₁, minus the same error for the best rank-r encoder. It depends only on the row space of Ê.

## Results

Let c = (d − r) Σᵢ σ²(2aᵢ² + σ²) / (aᵢ²(aᵢ² + σ²)) and κ = q (d − r) Σᵢ (aᵢ² + σ²) / aᵢ⁶.

**Proposition 1 (an exact reduction).** For any encoder whose row space is span(U + W) with W orthogonal to U, the excess risk is tr(Rᵀ[D₀⁻¹ − (D₀ + WᵀΣ₁₁W)⁻¹]R) with R = diag(a) and D₀ = diag(a² + σ²); to leading order it is tr(Γ WᵀΣ₁₁W) with Γ = diag(aᵢ²/(aᵢ² + σ²)²). Both encoders have row space span(Σ̂₁₁⁻¹ Σ̂₁₂ V) for a direction V in view 2: V = Û for masked reconstruction and V = the view-2 canonical weights for latent prediction. With ξ = x₂ − Σ₂₁Σ₁₁⁻¹x₁ (independent of x₁) and Ŝ = (1/n) Σ x₁ξᵀ, (I − P) Σ̂₁₁⁻¹ Σ̂₁₂ V = (I − P) Σ̂₁₁⁻¹ Ŝ V exactly, P = UUᵀ, so only Ŝ, which does not contain the signal, moves the row space away from U.

**Theorem 2 (second-order expansion).** For fixed d, r, q, a, σ and ν, as n → ∞,

    E excess(masked reconstruction) = c/n + (κ ν² + O(1 + ν)) / n² + o(n⁻²),
    E excess(latent prediction)    = c/n + O(1) / n² + o(n⁻²),

where the O(1) of the second line is bounded uniformly in ν ≥ 0. The first-order constant c is the same for both encoders.

**Corollary 3 (threshold).** Masked reconstruction attains E excess ≤ (1 + η) c/n only for n of order ν √(κ/(η c)) or larger. The whitened latent-prediction encoder attains it for n ≥ C(η) with C(η) independent of ν.

The mechanism: the eigenvectors Û of masked reconstruction absorb the nuisance of view 2, with an error of size √(νq/n) along B₂, and this error meets the regression noise ξ, which carries the same nuisance. Their product is an encoder error of order ν/n. The canonical weights carry the factor Σ₂₂⁻¹, which shrinks the same error by 1/(ν + σ²), so the product stays of order 1/n.

## Proofs

Proposition 1. Since Aᵀ B₁ = 0, the covariance Σ₁₁ commutes with P. For W orthogonal to U, WᵀA = 0 and UᵀΣ₁₁W = 0, so the probe sees the cross-covariance R and the embedding covariance D₀ + WᵀΣ₁₁W, which gives the formula. Writing x₂ = Cx₁ + ξ with C = Σ₂₁Σ₁₁⁻¹ gives Σ̂₁₂ = Σ̂₁₁Cᵀ + Ŝ, and (I − P)Cᵀ = (I − P)Σ₁₁⁻¹AAᵀ = 0, so (I − P)Σ̂₁₁⁻¹Σ̂₁₂ = (I − P)Σ̂₁₁⁻¹Ŝ exactly; in the same way (I − P)Σ̂₂₁ = (I − P)Ŝᵀ.

Theorem 2 (sketch). The excess risk is bounded by r, so its expectation follows from an expansion on an event of probability 1 − e^{−Ω(n)}. To first order, W₁ = (I − P)Σ₁₁⁻¹Ŝ U N⁻¹ with N = diag(aᵢ²/(aᵢ² + σ²)), and E W₁ᵀΣ₁₁W₁ = (d − r)/n · N⁻¹ UᵀC_ξU N⁻¹ with UᵀC_ξU = diag(σ²(2aᵢ² + σ²)/(aᵢ² + σ²)); this gives c for both encoders. For masked reconstruction, (I − P)Û = (I − P)Ŝᵀ G + O(n⁻¹) with G = Σ₁₁⁻¹Σ₁₂ U M⁻¹, M = diag(aᵢ⁴/(aᵢ² + σ²)), so W contains W₂ = (I − P)Σ₁₁⁻¹ Ŝ (I − P) Ŝᵀ G N⁻¹. Only the direct pairing of the four normal factors survives in E W₂ᵀΣ₁₁W₂, since (I − P)G = 0 and the cross term with W₁ is odd in ξ; it equals (d − r) τ N⁻¹M⁻¹N⁻¹/n² with τ = tr((νB₂B₂ᵀ + σ²(I − P))²) = q(ν + σ²)² + (d − r − q)σ⁴. Its ν² part, weighted by Γ, is κν²/n². All other second-order terms see the nuisance only through UᵀC_ξU, which does not contain ν, or through the directions B₁ of x₁, which Σ₁₁⁻¹ shrinks by 1/(ν + σ²). For the canonical weights, (I − P)V carries the factor Σ₂₂⁻¹ on the directions B₂, so ξᵀ(I − P)V has variance O(1/n) uniformly in ν and the second-order term stays bounded.

## Scope and status

| Result | Scope | Status | Posted |
|---|---|---|---|
| Proposition 1 | The model above, any encoder of the form Σ̂₁₁⁻¹Σ̂₁₂V | Claim (exact algebra); checked numerically | 2026-11-30 |
| Theorem 2 | Fixed dimensions and ν, n → ∞; the leading ν² coefficient of the second-order term; uniformity in ν for latent prediction | Claim, with a proof sketch; checked numerically | 2026-11-30 |
| Corollary 3 | As Theorem 2 | Claim | 2026-11-30 |

Not covered: non-asymptotic bounds with explicit constants, the O(1 + ν) part of the second-order coefficient, nuisance that is not orthogonal to the signal, nonlinear encoders, the soft SIGReg penalty at finite batch size (only exact whitening is treated), and the proportional regime d/n → const. For the leading term, the minimax rate of canonical correlation analysis is known [1]; the contribution here is the second-order comparison of the two encoders.

## Simulations

Scripts in [`sim/`](sim/), NumPy, one core.

- `threshold.py` (with asserts): both encoders on two configurations, (d, r, q, σ) = (12, 2, 3, 0.5) with a = (1, 0.7) and (16, 3, 2, 0.6) with a = (1.2, 0.9, 0.8), 200 repetitions each. The first-order constant c = 12.98 and 27.62 against n·excess 13.22 ± 0.29 and 28.07 ± 0.49 at ν = 0 (both encoders). The second-order constant κ = 226.2 and 172.1 against 217.2 ± 16.4 and 175.6 ± 13.5 estimated at ν = 64, n = 64000. The latent-prediction encoder stays within 8 % of c for ν = 0, 16 and 64, while masked reconstruction reaches 26.9 and 38.9 at ν = 64, n = 64000.
- `scaling_probe.py`: n·excess for ν from 16 to 256 and n from 1000 to 64000. For masked reconstruction it is 169 at ν = 16, n = 1000 and 261 at ν = 256, n = 64000; for latent prediction it stays between 12.3 and 13.8 throughout.
- `first_order.py`: the column space of the reconstruction map, n E‖sin Θ‖² against its first-order value (ν‖B₂‖²_F + σ²(d − r)) Σᵢ (aᵢ² + σ²)/aᵢ⁴. This quantity grows with ν for both methods, which is why the encoder, not the column space, is the measure above.

## Related work

Contrastive learning against autoencoders in a spiked model with masking was compared in [2], where the autoencoder without masking is inconsistent under heteroscedastic noise. Masked linear autoencoders under coordinate-wise nuisance were analysed in [3]. The population phase diagram of alignment against prediction for two modalities, with alignment as two-sided and prediction as one-sided whitening, is in [4]. Spectral thresholds for self, cross and joint covariances [6] and for partial least squares [7] concern the proportional regime with isotropic noise.

## References

1. Z. Ma, X. Li. Subspace perspective on canonical correlation analysis: dimension reduction and minimax rates. arXiv:1605.03662.
2. W. Ji, Z. Deng, R. Nakada, J. Zou, L. Zhang. The power of contrast for feature learning: a theoretical analysis. arXiv:2110.02473.
3. J. Medina Moreira, L. Bardone, L. Zdeborová. The hidden advantage of mask resampling: a theory of masked autoencoders. arXiv:2610.01578.
4. I. Kamai, H. Van Assel, A. Regev, H. B. Perets, R. Balestriero. When to align, when to predict: a phase diagram for multimodal learning. arXiv:2606.11190.
5. H. Van Assel, M. Ibrahim, T. Biancalani, A. Regev, R. Balestriero. Joint embedding vs reconstruction: provable benefits of latent space prediction for self supervised learning. arXiv:2505.12477.
6. A. Swain, S. A. Ridout, I. Nemenman. Better together: cross and joint covariances enhance signal detectability in undersampled data. arXiv:2507.22207.
7. P. Mergny, L. Zdeborová. Spectral thresholds in correlated spiked models and fundamental limits of partial least squares. arXiv:2510.17561.
8. R. Balestriero, Y. LeCun. LeJEPA: provable and scalable self-supervised learning without the heuristics. arXiv:2511.08544, 2025.

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to explore approaches, to develop and check the derivations, to write the simulation scripts, and to draft the text.
