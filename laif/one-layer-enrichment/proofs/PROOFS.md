# Enrichment in one layer: the exact exponent is δ²/4

Theorem, lemma and section numbers with a reference to [1] are those of [1] in the README.

**Answer.** No for large sets, for every fixed δ < √2. The best overlap that one layer of m units
guarantees for all δ-separated sets in R^n, for n ≥ C_δ ln²m and m^{4/(4-δ²)} polylog(m) ≤ K ≤ m^{O(1)}, is
m^{-δ²/4} up to factors polylog(m), for threshold and for ReLU units. For δ = 0.01 this is m^{-0.000025}.
For K ≤ m the answer is yes, with overlap 0. Orthogonality is meant as in (6.1) of [1]. For cosines without a common scale, the answer is no
for threshold units when δ < 2/√3 (including 0.01); for ReLU units this case is not covered.

## 0. Setting

- Unit vectors x_1..x_K in R^n are δ-separated if ‖x_j-x_k‖ ≥ δ for j≠k, i.e. ⟨x_j,x_k⟩ ≤ ρ := 1-δ²/2.
- Pseudolinear ([1], Sec. 1.1): Φ(x) = φ(Vx-b), V any m×n matrix, b any vector, φ(t)=1{t>0} or t₊.
  Almost pseudolinear (Sec. 2.6): λΦ with λ ≥ 0.
- **η-orthogonal** (conclusion of Theorem 5.4 and hypothesis (6.1) of Lemma 6.1 in [1]): v_k = λΦ(x_k) satisfies
  ‖v_k‖ ≥ 1/2 for all k and ⟨v_j,v_k⟩ ≤ η for j≠k. (Theorem 5.2 also asks ‖v_k‖² ≤ 1+ε, which is stronger.)
- We allow more: any unit may have its own factor a_i ≥ 0 and its own choice of φ. So unit i is
  f_i(x) = a_i φ(⟨w_i,x⟩-b_i), and v_k = (f_1(x_k),...,f_m(x_k)). The weights may depend on the points.

Notation, for 0 < δ < √2: c = √(1-δ²/4) ∈ (1/√2, 1), s = δ/2, κ = 1/c² = 4/(4-δ²) = 2/(1+ρ) ∈ (1,2),
β = κ-1 = δ²/(4-δ²). Then **β/κ = δ²/4**. ℓ = ln m.

## 1. Theorem A (lower bound for every one-layer map)

Let 0 < δ < √2, ρ = 1-δ²/2, and let integers m, n, d, L satisfy

    (H)  m ≥ 404,   100 ln²m ≤ d ≤ n,   L ≥ e^{21} m^κ · ln m · d ln d,   4 ln(2L) ≤ ρ²(d-1).

Then there is a δ-separated set S of K = 2L unit vectors in R^n such that every map of m units as in
Section 0 (weights, biases, factors and activation types may depend on S) that makes S η-orthogonal has

    η ≥ e^{-18} m^{-δ²/4} / ln m                 if all units are threshold units,
    η ≥ e^{-19} m^{-δ²/4} / (d ln²m)             in general (ReLU or mixed).

(H) can be met: for δ ≤ 6/5, m ≥ 404, d = ⌈100 ln²m⌉ ≤ n and L = the smallest allowed value. So
K = m^{4/(4-δ²)} polylog(m), and the ReLU loss is also polylog(m).

**Corollary A1 (the question).** Let δ = 0.01 and m = n. For every C there is n_0 such that for n ≥ n_0 some
δ-separated set of K ≤ C' n^{4/(4-δ²)} ln³n · ln ln n unit vectors in R^n is not made (C/√n)-orthogonal by any
almost pseudolinear Φ : R^n → R^n, threshold or ReLU. Its overlap is at least n^{-0.000025}/polylog(n).
The same holds for every fixed δ < √2 (for δ > 6/5 take d a large constant, depending on δ, times ln²n).

**Corollary A2 (how orthogonal the input must be).** Fix a. If one layer of m = n units reaches overlap
(ln m)^a/√m on every ρ-correlated set (⟨x_j,x_k⟩ ≤ ρ) of polynomial size m^3, then
ρ ≤ C_a lnln m/ln m for large m. *Proof.* Suppose ρ > C lnln m/ln m. The hypothesis for ρ implies it for
smaller ρ, so take ρ = C lnln m/ln m. Put d = ⌈ln⁴m⌉; (H) holds for large m, with K = m^{κ+o(1)}, κ ≤ 2 (supersets
within (H) are allowed, so K = m^3 is too). As δ²/4 = 1/2-ρ/2, Theorem A gives (ln m)^a m^{-1/2} ≥
e^{-19} m^{-1/2} m^{ρ/2}/(2 ln⁶m), so m^{ρ/2} = (ln m)^{C/2} ≤ 2e^{19}(ln m)^{a+6}, false for C > 2(a+6) and m
large. ∎ So the hypothesis ε ≤ c/log d of Theorem 5.4 is optimal up to a factor lnln d for that kind of conclusion.

## 2. Proof of Theorem A

Let σ(b) = P(⟨w,X⟩ > b), X uniform on S^{d-1}, ‖w‖=1. Its density is C_d(1-u²)^{(d-3)/2},
C_d = Γ(d/2)/(√π Γ((d-1)/2)). Set τ = 1/√(dℓ). Under (H): ℓ ≥ 6, d ≥ 3600.

**Lemma 1.** (a) σ(b) ≤ ½(1-b²)^{(d-1)/2} ≤ ½e^{-(d-1)b²/2} for 0 ≤ b ≤ 1. (b) C_d, C_{d-1} ≥ √(d/4π).

*Proof.* (a) Substitute u² = b²+(1-b²)w², so 1-u² = (1-b²)(1-w²), du = (1-b²)(w/u)dw and w ≤ u. Then
∫_b^1(1-u²)^{(d-3)/2}du ≤ (1-b²)^{(d-1)/2}∫_0^1(1-w²)^{(d-3)/2}dw, and C_d times the last integral is ½.
(b) Wendel's inequality Γ(x+½)/Γ(x) ≥ x/√(x+½) gives (Γ(x+½)/Γ(x))² ≥ x-½. With x = (d-1)/2 or (d-2)/2
this is at least (d-3)/2 ≥ d/4. ∎

**Lemma 2 (pairs in a cap).** Let (X,X') be uniform among pairs of unit vectors in R^d with ⟨X,X'⟩ = ρ. Let
-1 ≤ b ≤ 1, p = σ(b) ≥ 1/(16m), b⁺ = max(b,0). Then
P(⟨w,X⟩ > b⁺+τ and ⟨w,X'⟩ > b⁺+τ) ≥ e^{-13} p^κ/ℓ.

*Proof.* Write X = cU+sV, X' = cU-sV with U uniform on S^{d-1} and V uniform on the unit sphere of U^⊥ (indeed
‖X+X'‖ = 2c, ‖X-X'‖ = 2s). Put u = ⟨w,U⟩. Then ⟨w,V⟩ = √(1-u²)·y, where y is independent of u and is distributed
as a coordinate of a uniform point of S^{d-2}. If |y| ≤ τ and u > b_1 := (b⁺+2τ)/c, both inner products exceed
b⁺+2τ-sτ ≥ b⁺+τ.

The density of y on |y| ≤ τ is at least C_{d-1}(1-dτ²/2) ≥ ½√(d/4π), so P(|y| ≤ τ) ≥ τ√(d/4π) = 1/√(4πℓ).
With B = b_1+τ also P(u > b_1) ≥ C_d τ(1-B²)^{(d-3)/2} ≥ (1/√(4πℓ))(1-B²)^{d/2}.

*Case b > 0.* By Lemma 1(a), 1/(8m) ≤ 2p ≤ e^{-(d-1)b²/2}, so db² ≤ 2ℓ(1+ln8/ℓ)d/(d-1) ≤ 1.65²ℓ. As 1/c ≤ √2,
B ≤ b/c+4τ ≤ √(ℓ/d)(√2·1.65+4/ℓ), so B² ≤ 9.1ℓ/d ≤ 1/2, and ln(1-B²) ≥ -B²-B⁴. Further
(d/2)B² ≤ κdb²/2 + 4√2·dbτ + 8dτ² ≤ κdb²/2 + 9.34 + 1.34, and (d/2)B⁴ ≤ 41.5ℓ²/d ≤ 0.42.
Also κdb²/2 ≤ κ(d-1)b²/2 + b² and b² ≤ 0.005. So (1-B²)^{d/2} ≥ e^{-11.11}e^{-κ(d-1)b²/2} ≥ e^{-11.11}(2p)^κ
≥ 2e^{-11.11}p^κ, using Lemma 1(a) again. The product is at least (2/(4πℓ))e^{-11.11}p^κ ≥ e^{-13}p^κ/ℓ.
*Case b ≤ 0.* Only the terms 1.34 and 0.42 remain: the bound is e^{-1.8}/(4πℓ) ≥ e^{-13}p^κ/ℓ. ∎

**Lemma 3 (one set for all half-spaces).** Under (H) there are L pairs (x_a,x_a') in S^{d-1} ⊂ R^n with
⟨x_a,x_a'⟩ = ρ whose 2L points form a δ-separated set S, such that for all unit w and all b ≤ 1, with
H = {⟨w,x⟩ > b} and H' = {⟨w,x⟩ > b⁺+τ/2} ⊂ H:

    p̂(H) ≥ 1/(8m)  implies  π̂(H') ≥ e^{-16} p̂(H)^κ/ℓ.

Here p̂(H) is the fraction of S in H, and π̂(H') is the fraction of the L pairs with both points in H'.

*Proof.* Draw the pairs independently as in Lemma 2. Let θ = τ/6, let 𝒩 be a θ-net of S^{d-1} with
|𝒩| ≤ (3/θ)^d, and take offsets in a grid of step θ in [-1-2θ,1] (at most 3/θ values). The number N of net
half-spaces satisfies ln N ≤ (d+1)(ln18+½ln(dℓ)), and this plus 2.5 is at most d ln d because ℓ ≤ √d/10, d ≥ 3600.
Let p be the measure of a net half-space (offset b_0). Chernoff's bounds give:
(i) the fraction of points in it, in the sample (x_a) and in the sample (x_a'), is < 2max(p,1/(32m)), except with
probability 2e^{-L/(96m)};
(ii) if p ≥ 1/(16m), then by Lemma 2 (use offset max(b_0,-1), which changes them only on a null set) the fraction of pairs with
both points in {⟨w',x⟩ > b_0⁺+τ} is at least ½e^{-13}p^κ/ℓ, except with probability e^{-Lπ_0/8},
π_0 = e^{-13}(16m)^{-κ}/ℓ.
All exceptional events together have probability at most 3N e^{-Lπ_0/8} ≤ 3e^{-2.5} < 1/4, since
L ≥ 8 d ln d/π_0 follows from (H) (8·16^κ·e^{13} ≤ e^{21}).
(iii) Points of different pairs are independent, so by Lemma 1(a) some two of them have inner product > ρ with
probability at most 2L²·½e^{-ρ²(d-1)/2} ≤ 1/4. Points of one pair are at distance exactly δ.
So with probability ≥ 1/2 all good events hold; fix such a set.

Given (w,b), choose w' ∈ 𝒩 with ‖w-w'‖ ≤ θ and a grid offset b_0 ∈ [b-2θ,b-θ]
(if b < -1, take b_0 = -1-2θ; then both half-spaces contain S, p = 1, b_0⁺ = b⁺ = 0, and the rest is the same). On unit vectors ⟨w,x⟩ and ⟨w',x⟩
differ by at most θ. Hence H ⊂ {⟨w',x⟩ > b_0}, and {⟨w',x⟩ > b_0⁺+τ} ⊂ H', since b_0⁺+τ-θ ≥ b⁺+τ-3θ = b⁺+τ/2.
If p̂(H) ≥ 1/(8m), (i) forces p > p̂(H)/2 ≥ 1/(16m), and (ii) gives
π̂(H') ≥ ½e^{-13}(p̂(H)/2)^κ/ℓ ≥ e^{-13}p̂(H)^κ/(8ℓ) ≥ e^{-16}p̂(H)^κ/ℓ. ∎

**Proof of Theorem A.** Only the projection of w_i to R^d matters on S; normalize it to a unit vector and move
its length into a_i and b_i. Let H_i = {f_i > 0} (as a subset of S), p̂_i = p̂(H_i), M_i = max_S f_i. Drop units
with M_i = 0. Put r = 1 for a threshold unit and r = τ/2 for a ReLU unit.

*Claim: f_i ≥ rM_i on H_i'.* This is clear for a threshold unit. For ReLU, f_i = a(⟨w,x⟩-b) on H_i with b < 1,
and on H_i' f_i ≥ a((b⁺-b)+τ/2) ≥ a(τ/2)((b⁺-b)+1) ≥ (τ/2)·a(1-b) ≥ (τ/2)M_i. (A constant unit, zero
projection, satisfies f_i = M_i on S.) So in all cases, if p̂_i ≥ 1/(8m), the fraction of pairs with
f_i(x), f_i(x') ≥ rM_i is at least c_2p̂_i^κ/ℓ, c_2 = e^{-16}. (1)

Let r be the smallest value over the units, so r = 1 if all are threshold units and r ≥ τ/2 always.
Call unit i *heavy* if p̂_i ≥ 1/(8m).

*Step 1: heavy units are weak.* If i is heavy, (1) gives a pair with f_i(x)f_i(x') ≥ r²M_i². All coordinates are
nonnegative, so r²M_i² ≤ ⟨v,v'⟩ ≤ η, that is M_i² ≤ η/r².

*Step 2: heavy units carry the norm.* The light units are nonzero on fewer than |S|/8 points together. On all other
points the heavy units alone give ‖v‖² ≥ 1/4. Averaging over S, Σ_heavy Avg f_i² ≥ (7/8)(1/4) = 7/32. With
S_i := p̂_iM_i² ≥ Avg f_i² we get Σ_heavy S_i ≥ 7/32, and Step 1 gives p̂_i ≥ r²S_i/η.

*Step 3: average over the δ-pairs.* By (1),
η ≥ Avg_pairs⟨v,v'⟩ ≥ Σ_heavy r²M_i²c_2p̂_i^κ/ℓ = (r²c_2/ℓ)Σ_heavy S_ip̂_i^β ≥ (r²c_2/ℓ)(r²/η)^βΣ_heavy S_i^{1+β}.
Hölder with at most m terms: ΣS_i^{1+β} ≥ m^{-β}(7/32)^{1+β}. Hence, with κ = 1+β,

    η^κ ≥ (7r²/32)^κ (c_2/ℓ) m^{-β},   so   η ≥ (7r²/32)(c_2/ℓ) m^{-β/κ} = (7r²/32)(e^{-16}/ℓ) m^{-δ²/4},

where (c_2/ℓ)^{1/κ} ≥ c_2/ℓ because c_2/ℓ < 1. For r = 1, 7/32·e^{-16} ≥ e^{-18}. For r² ≥ τ²/4 = 1/(4dℓ),
7/128·e^{-16} ≥ e^{-19}. ∎

**Remark (cosines, threshold units, all a_i = 1).** If one only asks Φ(x) ≠ 0 and cos(Φ(x),Φ(x')) ≤ η, with no common norm scale,
the same set gives η ≥ e^{-17}m^{-β}/ln m, β = δ²/(4-δ²). Proof: T = Σp̂_i = Avg‖Φ‖² ≥ 1, the heavy units have
Σp̂_i ≥ T-1/8 ≥ 7T/8, and (c_2/ℓ)m^{-β}(7T/8)^κ ≤ Avg_pairs⟨Φ,Φ'⟩ ≤ η Avg_pairs‖Φ‖‖Φ'‖ ≤ ηT. ∎ If the norms
‖Φ(x)‖ on S are within a factor R of each other, scale the smallest to 1/2: Theorem A then bounds cosines, for both
activations, with an extra factor 4/R².

## 3. Theorem B (upper bound: one random layer)

Let 0 < δ < √2, let x_1..x_K ∈ R^n be δ-separated unit vectors, λ = 4 ln(2K). There is an almost pseudolinear map
R^n → R^m that makes them η-orthogonal, even with ‖v_k‖ ≥ 1, where

    threshold:  η = 29 √(ln m) · (λ/m)^{δ²/4},
    ReLU:       η = 1020 (ln m)^{3/2} ln(4mK) · (λ/m)^{δ²/4},

provided this value is at most 1. No condition on n.

*Proof.* Let g_1..g_m be independent N(0,I_n), b = √((2/κ)ln(m/λ)), Φ_i(x) = φ(⟨g_i,x⟩-b). As η ≤ 1,
m/λ ≥ 29² and so 1 ≤ b ≤ √(2ln m). Let Ψ be the Gaussian tail and φ_0 the Gaussian density.
*Overlap count.* If both ⟨g,x⟩, ⟨g,x'⟩ > b, then ⟨g,x+x'⟩ > 2b, and ‖x+x'‖² = 2+2⟨x,x'⟩ ≤ 4c². So both are active
with probability ≤ Ψ(b/c) ≤ ½e^{-κb²/2} = λ/(2m). By Chernoff, P(Bin(m,q) ≥ t) ≤ (emq/t)^t: more than 2λ common
active units occur with probability ≤ (e/4)^{2λ} ≤ (2K)^{-3}; over all pairs ≤ 1/(16K).
*Norm, threshold.* p = Ψ(b) ≥ φ_0(b)/(2b) = (λ/m)^{1/κ}/(2√(2π)b), and 1/κ = 1-δ²/4. Then
4λ/(mp) ≤ 8√(2π)b(λ/m)^{δ²/4} ≤ η ≤ 1, so mp ≥ 4λ and ‖Φ(x)‖² ≥ mp/2 for all points except with probability
Ke^{-mp/8} ≤ 1/(4K). Scale by (mp/2)^{-1/2}: norms ≥ 1, inner products ≤ 2λ·2/(mp) ≤ η.
*Norm, ReLU.* Units with ⟨g,x⟩ > b+1/b have value ≥ 1/b and probability p' = Ψ(b+1/b) ≥ e^{-1.5}φ_0(b)/(4b). So
‖Φ(x)‖² ≥ mp'/(2b²) for all points except with probability Ke^{-mp'/8}. All values are ≤ √(2ln(4mK)) except with
probability 1/8. So the ratio of overlap to squared norm is at most
2λ·2ln(4mK)·2b²/(mp') ≤ 32e^{1.5}√(2π) b³ ln(4mK)(λ/m)^{δ²/4} ≤ η. As η ≤ 1, mp' ≥ 8λ. The failure
probabilities sum to less than 1. ∎

**Consequence.** For n ≥ C_δ ln²m and m^κ polylog(m) ≤ K ≤ m^{O(1)}, the best guaranteed overlap of one layer is
m^{-δ²/4} up to polylog(m), for both activations and every fixed δ ∈ (0,√2). Overlap 1/√m up to logs needs δ → √2,
that is almost orthogonal input. (Step 3 alone gives the exponent β. The combination with Step 1 changes it to β/(1+β) = δ²/4.)

**Small K.** For K ≤ m one threshold layer gives exactly orthonormal images: unit k is 1{⟨x_k,x⟩ > ρ}. With ReLU,
1/(1-ρ)·(⟨x_k,x⟩-ρ)₊ does the same. So a condition such as K > m is necessary in Theorem A.

## 4. What follows for the method

- With m = n units and K ≥ n^{4/(4-δ²)}polylog(n) points (about n^{1.000025} for δ = 0.01, inside the range that
  [1] uses), one layer cannot produce O(1/√n)-orthogonal vectors for every δ-separated set, even if the weights are
  fitted to the points. Two layers do it up to logs (Theorems 5.2 and 5.4 of [1]). So the second enrichment
  layer is needed for this intermediate goal.
- This is no statement on memory capacity. Theorem 1.1 with W = n_2n_3+...+n_{L-1}n_L may still be true by a proof
  that does not pass through 1/√n-orthogonal vectors, or that uses the labels.
- It is a worst-case statement: other δ-separated sets of the same size (for example random points, which are
  almost orthogonal) can be enriched in one layer.

## 5. Tools and limits

Classical facts used: Chernoff bounds, Wendel's inequality for Gamma ratios, the volume bound for nets, Hölder's inequality. Lemma 2 is the case of half-spaces of
small-set noise stability; the exponent 2/(1+ρ) is the standard one for the bivariate Gaussian tail.

Not covered:
- m < K < m^κ polylog(m): whether weights fitted to the points can beat m^{-δ²/4} there.
- Cosines without a common norm scale: for threshold units the bound is m^{-β}, and for ReLU units there is none. For ReLU units
  an average over the δ-pairs cannot give one: units with thresholds b_1 > b_2 > ... in one direction and
  fast decreasing factors make the cosine between points of different slabs almost 0.
- The powers of ln m. With the constants e^{21} and e^{-19} the statement is asymptotic.
