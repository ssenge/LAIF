# Proof: batch and sample complexity of PET with growth factor ρ

Setting and notation are those of [644]; its lemmas are used as stated there (numbers refer to [644]). K arms, σ = 1, Gaussian rewards, a pure exploration problem with complexity T*(μ) and worst-case complexity T(B) of a set B of instances (Definition 3.3). L = ln(1/δ). The stopping rule is the generalized likelihood ratio rule (1) with the threshold β(t, δ) of Lemma 3.2, nondecreasing in t. Assumption 3.8 holds with b(μ) = 1/√(8 T*(μ)) (best arm identification, Top-k and thresholding bandits, by Lemma 3.10).

## 1. The algorithm PET_ρ

Parameters ρ ≥ 2 and T0 ≥ 1. Phases r = 1, 2, …, with T_r = ρ^r T0.

- n_r = 16 T_r ln(8 K ρ T_r), p_r = (ρ T_r)^(-2), ε_r = √(2 ln(2K/p_r) / n_r).
- Phase r, first batch: pull every arm until it has at least n_r samples in total; let μ̃_r be the empirical means and B_r = B_∞(μ̃_r, 2 ε_r).
- Second batch, entered only if T(B_r) ≤ T_r: pull arm i another ⌈γ_r w*_i(B_r) T(B_r)⌉ times, where γ_r is the smallest solution of γ = β(t̄_r, δ) with t̄_r = 2 (K n_r + γ T_r).
- At the end of each phase: stop if the statistic (1) exceeds β(t, δ), and return the empirical best arm.

For ρ = 2 and radius ε_r this is the algorithm of [644]. δ-correctness is Lemma 3.1 with Lemma 3.2: the stopping rule and the returned arm are unchanged.

## 2. Good events

Let E_r be the event that ‖μ − μ̃_r‖_∞ ≤ ε_r and ‖μ − μ̂_r‖_∞ ≤ ε_r, where μ̂_r are the empirical means at the end of phase r. By Lemma C.1 (time-uniform concentration for n ≥ N), for any adaptive choice of the sample sizes, P(E_r^c) ≤ 4K e^(−n_r ε_r²/2) = 2 p_r. On E_r both μ and μ̂_r lie in B_r (triangle inequality, radius 2 ε_r), and B_r ⊂ B_∞(μ, 3 ε_r).

(2.1) ε_r² = ln(2 K ρ² T_r²) / (8 T_r ln(8 K ρ T_r)) ≤ 1/(4 T_r), since 2 K ρ² T² ≤ (8 K ρ T)². Hence 3 ε_r ≤ b(μ) as soon as T_r ≥ 18 T*(μ).

(2.2) On E_r we have T(B_r) ≥ T*(μ) (μ ∈ B_r). If T_r ≥ 18 T*, Assumption 3.8 with μ' = μ gives T(B_r) ≤ e T*(μ) ≤ T_r.

(2.3) On E_r, if the second batch is entered then the algorithm stops: Lemma 3.4 applied to B_r gives a statistic of at least γ_r, and the total number of samples at the end of phase r is at most K n_r + Σ_{s≤r}(γ_s T_s + K) ≤ t̄_r, because ρ ≥ 2 and γ_s is nondecreasing in s; so β(t, δ) ≤ γ_r.

Let r* = min{r : T_r ≥ 18 T*(μ)}, so that T_{r*} ≤ 18 ρ T* when T0 ≤ T*, and r* ≤ log_ρ(18 T*/T0) + 1. By (2.2) and (2.3), for r ≥ r*, E_r implies that the second batch is entered and the algorithm stops.

## 3. Number of batches

Let R* be the first phase such that E_{r'} implies T(B_{r'}) ≤ T_{r'} for all r' ≥ R*; then R* ≤ r*. As in the proof of Theorem 3.11 of [644], counting one batch per phase reached and one per second batch,

R ≤ R* + 1 + 2 Σ_r 1(E_r^c) + Σ_{r=1}^{R*} 1(T*(μ) ≤ T_r),

and with m = max(1, ⌈log_ρ(T*/T0)⌉) the last sum equals max(0, R* − m + 1). Therefore

E[R] ≤ 2 r* − m + 2 + 2 Σ_r P(E_r^c) ≤ log_ρ(T*/T0) + 2 log_ρ 18 + 4 + 4 Σ_r p_r,

and 4 Σ_r p_r ≤ 4 / (ρ² (ρ² − 1) T0²) ≤ 1/3. For ρ = 2 this reads log_2(T*/T0) + 12.7.

## 4. Number of samples

(4.1) Lemma B.6 of [644] bounds γ_r by 4L + 8K ln T_r + 4K(11 + ln K) for the phase sizes of that paper; its proof uses the phase size only as a number inside a logarithm. With T_{r+1} = ρ T_r inside the logarithm of n_r one gets γ_r ≤ max{4L + 8K ln(ρ T_r) + 26 K, 16 K ln(8 K ρ T_r)}; ρ enters only through ln ρ.

(4.2) Let G be the intersection of the events E_s over the phases s ≤ r* with T_s ≥ T*. Two kinds of phases occur. (a) Phases with T_s < T*: a second batch may be executed there, of size at most γ_s T_s; these sizes sum geometrically (ratio 1/ρ ≤ 1/2) to at most 2 γ_{s_0} T*, where s_0 is the last such phase and γ_{s_0} ≤ γ_{r*}. (b) Phases with T_s ≥ T*: on G a second batch executed there stops the algorithm (2.3), so it is executed at most once, at a phase F, with size at most γ_F T(B_F), and T(B_F) ≤ 18 T* (if T_F < 18 T* this is the entry condition T(B_F) ≤ T_F; if T_F ≥ 18 T* it is T(B_F) ≤ e T* by (2.2)). In addition the uniform exploration of the phases reached costs at most K n_{r*} in total, since n_r is increasing and counts total samples per arm.

(4.3) Therefore on G: τ ≤ K n_{r*} + 20 T* γ_{r*} + K r*, with n_{r*} ≤ 16 · 18 ρ T* ln(144 K ρ² T*).

(4.4) On G^c we use τ ≤ t̄_{r*} (all phases up to r* cost at most t̄_{r*}), with t̄_{r*} ≤ 2 (K n_{r*} + γ_{r*} T_{r*}) ≤ 36 ρ T* (16 K ln(144 K ρ² T*) + 4L + A), A = 8 K ln(18 ρ² T*) + 4K(11 + ln K). Since P(G^c) ≤ Σ_{r≤r*, T_r≥T*} 2 p_r ≤ 2 / ((ρ² − 1) T*²), the contribution of G^c is O((L + K ln(ρ T*)) / T*).

(4.5) For phases r > r*: tau ≤ t̄_r if E_{r−1}^c occurred, and E[τ 1(...)] ≤ Σ_{r>r*} 2 p_{r−1} t̄_r with p_{r−1} = T_r^(−2) and t̄_r / T_r ≤ 2 (16 K ln(8 K ρ T_r) + γ_r); the sum is geometric with ratio at most 1/ρ and equals O((L + K ln(ρ T*)) / T*).

**Result.** For T0 ≤ T*(μ),

E[τ] ≤ 80 T* L + (306 ρ + 320) K T* ln(144 K ρ² T*) + 520 K T* + (200 L + 1600 K ln(144 K ρ² T*) + 1400 K) / T*.

The coefficient of the leading term in L carries no factor ρ. The uniform exploration costs about 306 ρ K T* ln(K ρ² T*), a factor ρ without L. The constant 80 comes from the bound x + ln x + 1 ≤ 2x on the Lambert-type threshold and can be lowered to 20 + o(1).

## 5. Choice of ρ and the tradeoff

Let Tmin ≤ T0 ≤ T*(μ) ≤ Tmax. Take ρ = max{2, L / (16 K ln(144 K L² Tmax))}. Then (306 ρ + 320) K T* ln(144 K ρ² T*) ≤ 20 T* L + O(K T* ln(K L Tmax)), so E[τ] = O(T* L) uniformly on [T0, Tmax] once L ≥ c K ln(K L Tmax): the algorithm is γ-efficient with γ = O(1) (the notion of Theorem 2.3 of [644]), and

E[R] ≤ ln(T*/T0) / ln ρ + 2 ln 18 / ln ρ + 4.4, with ln ρ = ln L − ln(16 K ln(144 K L² Tmax)).

Theorem 2.3 of [644] states, for Top-k and thresholding bandits and any δ-correct algorithm with efficiency γ on the range (Tmin, Tmax), a lower bound on E[R] of the form ln(T*/Tmin) / (2 ln ln(T*/Tmin) + ln max{e, C_δ}) with C_δ = 1 + 4γ ln(1/δ) ln(T*/Tmin) (1 + √(T* Δ²/σ²))². At γ = O(1) one has ln C_δ = ln L + ln ln(T*/Tmin) + O(1). Hence, in the regime ln(T*/Tmin) ≥ c ln ln(1/δ), the lower bound and E[R] of PET_ρ are both of order ln(T*/Tmin) / ln ln(1/δ). Outside this regime (T*, Tmin, K fixed, δ → 0) the lower bound tends to 0 and PET_ρ uses a number of batches within an additive constant of 4.4 + ln(T*/Tmin)/ln ρ.
