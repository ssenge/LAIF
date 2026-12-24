# Culling in random environments

The pages [culling.md](culling.md) (CU below), [all-webs.md](all-webs.md) (AW) and [holding-the-cull.md](holding-the-cull.md) (HC) treat a constant environment. Here the growth rates change at random from year to year. Model and notation are those of AW, in yearly time. Overview: [README.md](README.md). Numbers in brackets refer to its reference list.

## Results in words

A community of n species, each breeding at one age, is culled for the largest long-run average yield. The growth rate of each species has a random part ξ_i(t) that is stationary, ergodic and bounded; species and years may be correlated. Within a year class competition is linear, and gains between species are not too strong (condition (B)). V is the two-year bound of AW for the constant environment, which holds for every timing of the interactions.

- **Without a forecast the old bound holds (Theorem 1(b)).** If the parents are chosen before the growth of the year is known, and the past gives no hint of the average growth factor, whose mean is 1, no cull yields more than V, for any timing.
- **With a forecast there is a new bound (Theorem 1(a)).** A manager who knows the noise, even all future noise, gets at most an average of two-year problems in which a year at quantile u of the noise is paired with a year at quantile 1-u. This bound can lie above V, and in one example with alternating good and bad years the yield is 0.4956 while V = 0.4130. If breeding ages and lags of two years are allowed and the best births depend continuously on u and need fewer parents than were born, the new bound is approached by some noises with the given laws of the single years (Theorem 1'). For noise that is independent between years it can be far too large.
- **The bound is convex in the growth rates (Theorem 2).** So for a manager who knows the noise, noise with mean zero in the growth rates does not lower the bound.
- **Culls without observation (Theorem 3).** With mean-zero noise, repeating the shares of a best constant cull yields at least as much on average as in the constant environment. Leaving fixed numbers of parents yields more than in the constant environment, if they are available every year. Both hold from starts in which the year classes in use are present.
- **What knowledge is worth (Theorem 4, Corollary 3).** If constant culling is best by the criterion (D) of CU, strictly, the gain over fixed shares from knowing all births and all noise is at most an explicit quadratic form in the standard deviations of the noise, for noise of any bounded size and for every timing. Here the growth rates have the same mean with and without noise. Without a forecast, for small noise that is independent between years and growth factors with mean 1, observing the births is worth at most about half the variance times the value of the parents, summed over the species.
- **Noise can change the best type of cull (Theorem 5).** One species in which the burden between year classes is slightly above the self-limitation: without noise it is best to use every second year class only. With small independent noise, whether the mean of the growth rate or that of the growth factor is kept, a constant number of parents yields more than that rotation with any fixed number. This is for breeding at age 2 and a burden from the births of the year before. Only these two kinds of cull are compared, and neither reacts to the state.

Whether noise raises or lowers a yield depends on which mean is kept fixed: that of the growth rate or that of the growth factor. Each statement names it.

Status: Proof.paper; Section 6 and the numbers of the examples: Empirical.computed. Script: `sim/random_environments.py`.

Relation to known results. For one stock with random growth, leaving a constant number of parents is optimal under known conditions [27]. For one species without age classes and with noise that is independent between years, it is known that no stationary policy without a forecast yields more than the best constant escapement of the model with averaged growth factors, and that under a condition of concavity a constant share yields less on average than without noise [39]. Theorem 1(b) extends the first of these statements to webs with year classes and any timing. For a single age-structured stock it is reported that random fluctuations shorten the optimal pulses, towards constant escapement [38]; Theorem 5 is in line with that. The identity (9) is the Lemma of HC. The proof of Theorem 1 extends that of AW. To our knowledge the bounds for webs, the convexity in the growth rates and the bound on the value of information are new.

## 0. Model

n species, breeding ages T_i, lags in {1,...,A}, T_i ≤ A, linear contest h_i(b) = b e^{q_i b}, c_i = e^{-r_i}, prices p_i > 0, totals P, M ≥ 0, Q = diag(q), and

  h_i(b_i(t)) = s_i(t) e^{r_i + ξ_i(t) - L_i(t)},  0 ≤ s_i(t) ≤ b_i(t-T_i),  L_i(t) = Σ_j [M_ij (k⁻_ij\*b_j)(t) - P_ij (k⁺_ij\*b_j)(t)].  (1)

(B): spectral radius of Q⁻¹P below 1. The noise ξ(t) ∈ Rⁿ is stationary and ergodic with |ξ_i| ≤ K; species and years may be correlated. J is the upper limit of (1/N)Σ\_{t<N}Σ_i p_i(b_i(t-T_i) - s_i(t)).

**Information.** G_t is the σ-field of what is known when s(t) is chosen: the whole past of ξ up to t-1, any independent randomization, and possibly more, up to ξ(t) or later years. s(t) is G_t-measurable, and G\_{t+1} contains G_t and ξ(t). The *forecast* is

  m_i(t) = log E[e^{ξ_i(t)} | G_t].  (2)

We assume (m(t)) is stationary and ergodic.
- (II), noise known: m = ξ. The same holds for a manager who knows all future noise.
- (I), noise not known, iid in time: m_i = log E e^{ξ_i}, a constant. Under the normalization E e^{ξ_i} = 1, m = 0.
- (III), fixed shares or fixed numbers: a special case of both.

A manager who has observed only since year 0 has less information than G_t, so upper bounds for G_t hold for that manager.

**Two-year function.** For μ, ν ∈ Rⁿ (noise of year 0 and of year 1) and x ≥ 0 in R^{2n} let E_i(t) = exp(q_i x_i(t) - r_i - (μ_i or ν_i) - Σ_j P_ij x_j(t) + Σ_j M_ij x_j(t+1)), years mod 2, and

  Φ(x; μ,ν) = ½ Σ_t Σ_i p_i x_i(t)(1 - E_i(t)),  V₂(μ,ν) = max\_{x≥0} Φ(x; μ,ν).  (3)

V = V₂(0,0) is the bound of AW, and V(r') denotes V for growth rates r'. For a random vector m let m_i^{inc}: (0,1) → R be the quantile function of m_i, and

  **𝒱(m) = ∫\_0^1 V₂( m^{inc}(u), m^{inc}(1-u) ) du.**  (4)

So 𝒱(m) is the two-year problem with one uniform random variable u: a year at quantile u of every species is paired with a year at quantile 1-u. It depends only on the law of each m_i, not on correlations.

**Lemma 0.** Assume (B). (a) Births are bounded, by a constant that depends on the history, K and the web. (b) For |μ|,|ν| ≤ K the maximum in (3) is attained in a box [0,X₀]^{2n} independent of μ, ν, so V₂ is continuous there. At a maximizer p_i E_i(t) x_i(t) ≤ σ_i, where **σ = (Q-Pᵀ)⁻¹p**.
*Proof.* (a) Let β_i be the maximum of b_i on [-A,N], not attained in the history, first attained at t. Then b_i(t) ≥ b_i(t-T_i) ≥ s_i(t), and (1) gives q_iβ_i ≤ r_i⁺ + K + Σ_jP_ijβ_j. Hence Qβ ≤ C + Pβ and β ≤ (Q-P)⁻¹C. (b) Maximize over [0,X]^{2n}. If x_i(t) > 0, the left derivative is ≥ 0: with S_i(t) = p_ix_i(t)E_i(t), S_i(t)(1/x_i(t) + q_i) ≤ p_i + Σ_kP_kiS_k(t). So QS(t) ≤ p + PᵀS(t), S(t) ≤ σ. If x_i(t) ≥ 1, S_i(t) ≤ σ_i gives q_ix_i(t) ≤ C + Σ_jP_ijx_j(t), and always q_ix_i(t) ≤ q_i + this bound, so x(t) ≤ (Q-P)⁻¹C'. This is independent of X. ∎

## 1. Upper bound for every timing and every information

**Theorem 1.** Assume (B). For every timing, every manager with information G_t and every history, almost surely

  **J ≤ 𝒱(m).**

In particular:
(a) *(II), and also with all future noise known:* J ≤ 𝒱(ξ).
(b) *(I), iid noise, or any noise with E[e^{ξ_i(t)} | G_t] = 1:* **J ≤ V**, the bound without noise. If the conditional mean is a constant e^{m_i}, J ≤ V(r+m).

*Proof.* **Step A (from noise to forecast).** By (1), s_i(t)e^{ξ_i(t)} = c_ih_i(b_i(t))e^{L_i(t)} for every realization. So

  s_i(t) = c_i h_i(b_i(t)) e^{L_i(t) - m_i(t)} - D_i(t),  D_i(t) = s_i(t)(e^{ξ_i(t)-m_i(t)} - 1).  (5)

s_i(t) and m_i(t) are G_t-measurable, so E[D_i(t)|G_t] = 0 by (2), D_i(t) is G\_{t+1}-measurable, and it is bounded. By the strong law for bounded martingale differences the averages of D_i tend to 0 almost surely. Hence, up to o(1),

  average yield on [0,N) = (1/N)Σ\_{t<N}Σ_i p_i[ b_i(t) - c_ih_i(b_i(t))e^{L_i(t)-m_i(t)} ].  (6)

This is the noiseless functional with -m added to the exponent, evaluated at the births that really occur. From here on the argument is for one realization. No independence is used, so it does not matter how births depend on earlier noise through the manager.

**Step B (relaxation).** Make b N-periodic. This changes L_i in at most A years, so (6) by O(1/N). On the circle k\*b_j ≺ b_j and -(k\*b_j) ≺ -b_j. Let m_i^N be the (nondecreasing) empirical quantile function of m_i(0..N-1). By (M2) of AW, applied with the additional summand -m_i, the function L_i - m_i, rescaled to [0,1], satisfies

  L_i - m_i ≺ w_i(s) := Σ_jM_ij x_j^{inc}(1-s) - Σ_jP_ij x_j^{inc}(s) - m_i^N(s),  x_j the births.  (7)

So (6) is at most sup F + O(1/N), where F(x,Λ) = ∫Σ_i[p_ix_i - p_ic_ih_i(x_i)e^{Λ_i}] over x_i: [0,1] → [0,X] and Λ_i ≺ w_i.

**Step C (Steps 2 to 7 of AW with the new w).** What these steps use of w_i is: w_i is nonincreasing; it depends on x only through the laws of the x_j; it is a sum of nonincreasing functions, two kinds of which are rearrangements of the births. The new summand -m_i^N is nonincreasing and does not depend on x. In detail:
- *Step 2* (monotone maximizer) uses the first two facts.
- *Step 3* (bounds): the comparison function becomes w'_k(s) = Σ_jM_kjx̃_j(1-s) - Σ_jP_kjx̃_j(s) - m_k^N(s). (M2) still gives w'_k ≺ w̃_k, and w'_k ≤ w_k + εP_ki1_A is unchanged, so σ ≤ (Q-Pᵀ)⁻¹p as before. The lower bound for Λ_i is lowered by K, which changes only X₀.
- *Steps 4 and 5* use only Λ_i ≺ w_i.
- *Step 6*: when births of species i are spread on an interval where the constraint is slack, each summand with x_i is replaced by a nonincreasing one that majorizes it, and -m_k^N is not changed. So w_k ≺ w̃_k by (M2), and the value rises strictly as before.
- *Step 7*: a maximizer has, after a change where x_i = 0, Λ_i = w_i a.e. with x_i nondecreasing.

Hence max F = ∫\_0^{1/2} 2Φ(x(s),x(1-s); m^N(s),m^N(1-s)) ds ≤ ∫\_0^{1/2} 2V₂(m^N(s),m^N(1-s)) ds = 𝒱(m^N).

**Step D.** By the ergodic theorem the empirical laws converge weakly to the law of m_i almost surely, so m_i^N → m_i^{inc} a.e. By Lemma 0(b) and dominated convergence 𝒱(m^N) → 𝒱(m). (a) is m = ξ; (b) is m constant. ∎

*Remarks.* 1. In (a) boundedness of ξ from below is not needed if E_i is read as ∞ for ξ = -∞: raising ξ_i to max(ξ_i,-K') and keeping the births only lowers the parents needed; let K' → ∞. Catastrophes are therefore covered in (II). 2. The remark of AW on other contest curves holds here as well: Step 6 uses strict concavity of log h_i, Step A no property of h_i.

**Theorem 1' (when the bound is attained).** Assume (B). Let gains have lag 2, burdens lag 1, T_i = 2. Suppose that for u in (0,½) a maximizer x(u) of Φ(·; ξ^{inc}(u), ξ^{inc}(1-u)) can be chosen such that ξ^{inc}, u ↦ ξ^{inc}(1-u) and x are uniformly continuous on (0,½), the set of (i,t) with x_i(t) > 0 does not depend on u, and there x_i(t) ≥ δ and E_i(t) ≤ 1-δ. Then 𝒱(ξ) is the supremum of J in (II) over all stationary ergodic noises with the given laws of the single ξ_i.
*Proof.* Let u_t be a stationary reflected random walk on (0,½) with uniform law and steps uniform in [-ρ,ρ], and let a fair coin fix which parity is "year 0". Put ξ(t) = ξ^{inc}(u_t) in years 0 and ξ^{inc}(1-u_t) in years 1. Given the parity, u_t is uniform on (0,½) (the reflection keeps the uniform law), so ξ_i(t) has the right law. The chain (u_t, parity) is ergodic: the parity is periodic and the walk is mixing. The manager prescribes the births y(t) = x\_{parity(t)}(u_t); with full information this is allowed, and Theorem 1(a) covers it. The share needed is y_i(t)E_i(t)/y_i(t-2) up to a factor 1+o(1) as ρ → 0, by continuity, hence below 1 for small ρ. The average yield tends to ∫\_0^{1/2}2Φ du = 𝒱(ξ). If ξ takes two values with probability ½ each, u plays no role: if a maximizer has E_i(t) ≤ 1 where x_i(t) > 0, alternation gives exactly 𝒱(ξ), and the next year is known from this one. ∎

**Corollary 1 (V fails, explicit).** One species, q = p = 1, r = 2, burden 0.6 from the year before, breeding age 2, ξ = a - log cosh a and -a - log cosh a in alternate years with random phase, so E e^ξ = 1. Since 0.6 < q, V is the best constant yield (CU, Theorem 3, and AW, Corollary 1), V = v₁(2)/1.6 = 0.4130, where v₁(r) = max_b b(1-e^{b-r}).
For a = 1 cull all animals born in bad years. Then no burden is felt in good years, and the yield is ½v₁(2 + 1 - log cosh 1) = 0.4956 > V. For a = ½ the births 1.4445, 0.0425 with shares 0.4026, 0.6246 yield 0.4395 > V, with both year classes kept. (These values are the exact suprema 𝒱(ξ) up to numerical maximization.)
So the bound V fails for predictable noise even under the normalization E e^ξ = 1, and in a web for which constant births are best for every timing without noise the best births can alternate with noise. The cull itself need not: for a = 1 the constant share 0.3835 in every year already yields 𝒱(ξ), since the year class born in bad years dies out; for a = ½ the best constant share yields 0.4391 (numerically). By Theorem 1(b) V cannot be exceeded if E[e^{ξ(t)}|past] = 1 and the manager decides first.
*Lower bound by hand for a = 1:* log cosh 1 < 0.434, so with b = 1.6 the yield is at least 0.8(1-e^{1.6-2.566}) > 0.49, while V = max_x x(1-e^{1.6x-2}) < 0.414, since v₁(2)= b²/(1+b) with (1+b)e^b = e², 1.207 < b < 1.209.

## 2. The bound is convex in the growth rates

**Theorem 2.** Assume (B). V₂ is convex and nondecreasing in (μ,ν) ∈ R^{2n}. In particular r ↦ V(r) is convex. At a maximizer x of Φ(·;μ,ν), ½(S_i(t)), S_i(t) = p_ix_i(t)E_i(t), is a subgradient. Hence:
(a) **If E m = 0, then 𝒱(m) ≥ V**, and in general 𝒱(m) ≥ V(r + E m).
(b) 𝒱(m) - V(r) ≤ Σ_i σ_i E m_i⁺, and V(r+a) - V(r) ≤ Σ_iσ_ia_i for constants a ≥ 0, with σ = (Q-Pᵀ)⁻¹p, for all r.

*Proof.* Write the 2n classes (i,t) as species k of one web with matrix N = Q - P within a year and +M between the years, so that log E_k = (Nx)\_k - ρ_k, ρ = r + (μ,ν). It suffices to show, for a maximizer x at ρ and any ρ' = ρ + δ, the inequality 2V₂(ρ') ≥ 2V₂(ρ) + Σ_kS_kδ_k. Let U = {x_k > 0}. *There is x' with support U and*

  log x'_k + (Nx')\_k = log x_k + (Nx)\_k + δ_k for k ∈ U.  (8)

Indeed (8) reads h_k(x'_k) = a_k exp((Px')\_k - (Mx')\_k) with a_k > 0. The map that sends x' to the solution of h_k(y_k) = right side is continuous, and since h_k(y) ≤ C_k e^{(Px')\_k} implies q_ky ≤ C'_k + (Px')\_k (with C'_k ≥ q_k), it maps the box [0,B], B = (Q-P)⁻¹C' (on U, in each year), into itself. Brouwer gives a fixed point, positive on U.
By (8) the parents S_k at x', ρ' equal those at x, ρ. So with d = x'-x,

  2Φ(x';ρ') - 2Φ(x;ρ) = Σ_kp_kd_k.

Stationarity at x is p_k = S_k/x_k + Σ_jS_jN_jk for k ∈ U. Hence Σp_kd_k = Σ_jS_j[d_j/x_j + (Nd)\_j] ≥ Σ_jS_j[log(x'_j/x_j) + (Nd)\_j] = Σ_jS_jδ_j. This is the claim, and a function with an affine support from below at every point is convex. Monotone: S ≥ 0. (a) Jensen, since u and 1-u are uniform. (b) S ≤ σ along the segment (Lemma 0) and V₂ is Lipschitz with these slopes. ∎

So mean-zero noise never lowers the bound for a manager who knows the noise. The next section shows that it does not lower what a manager without any observation gets.

## 3. Culls without observation

Let y be a constant best cull x (any timing, E_i < 1 where x_i > 0), or a maximizer of Φ(·;0,0) with E ≤ 1 at the timing of AW (c). Let S_i(t) = p_iŝ_i(t) be the value of the parents left under y without noise, S̄_i its average, and φ(z) = e^z - 1 - z ≥ 0. The identity (7) of HC, which already contains noise, reads for bounded b with the same year classes present, ν_i = log(b_i/y_i), σ_i(t) = log(s_i(t)/ŝ_i(t)) (not the vector σ of Lemma 0):

  Σ\_{t<N}[yield(b) - yield(y)] = Σ\_{t<N}Σ_iS_i(t)[φ(ν_i(t)) - φ(σ_i(t)) + ξ_i(t)] + O(1).  (9)

**Theorem 3.** Assume (B), and for a pulse that ξ is ergodic also under the shift by two years (for example ξ mixing).
(a) *Fixed shares.* From every start in which the year classes of y are present, the lower limit of the average yield is ≥ yield(y) + Σ_iS̄_iEξ_i. There is equality, with a limit, if (1/N) log b_i(N) → 0 for the classes used. For one species with constant shares this holds if r + log E + Eξ exceeds 0, P = M = 0 and ξ is ergodic under the shift by T years (for example mixing, or T = 1). (Without the last condition a year class can meet only bad years and die out, and the average can be larger.)
(b) *Fixed numbers.* If s_i(t) = ŝ_i(t) is available in every year, the average yield is yield(y) + Σ_iS̄_iEξ_i + avg_tΣ_iS_i(t)φ(ν_i(t)), up to o(1).
(c) So **for Eξ = 0 no best cull without observation loses anything on average**: fixed shares give at least yield(y), and fixed numbers, if available in every year, more than yield(y) as long as avg Σ S_iφ(ν_i) > 0, which holds whenever ξ_i is not a.s. constant for some i with S_i > 0.

*Proof.* Births are bounded (Lemma 0). (a) σ_i(t) = ν_i(t-T_i) and S_i(t) = S_i(t-T_i), so the φ-terms telescope to Σ\_{last T_i years}S_iφ(ν_i) - const ≥ -const. Since φ(ν) ≤ const + |ν| for ν bounded above, they are o(N) if log b_i(N) = o(N). One species: ℓ(t) = log b(t) satisfies ℓ(t) + q e^{ℓ(t)} = ℓ(t-T) + a + ξ(t), a = r + log E, along each residue class mod T. After the last time τ < N with ℓ ≥ -R, ℓ(N) ≥ -R - C + Σ\_{(τ,N]}(a + ξ - qe^{-R}); for R large the mean of the summand is positive, so by the ergodic theorem (for the T-step sequence; its mean is Eξ if ξ is mixing, or if T = 1) the sum is ≥ -o(N). (b) σ = 0. (c) If avg Σ S_iφ(ν_i) = 0 along some subsequence, then ν → 0 in density for all classes with S > 0, so b - y → 0 in density, and (1) gives ξ_i → 0 in density, contrary to the assumption. ∎

*Availability in (b).* For a constant x with diag(1/x) + H a nonsingular M-matrix (H = Q - P - M; implied by (D) or (N) of CU), history x and |ξ| ≤ ε small, sup|b - x| ≤ Cε, so fixed numbers are available. (Take v > 0 with (diag(1/x)+H)v > 0. If |b_j - x_j| ≤ Cεv_j before t, then (1) gives |d_i(t)|(1/(x_i+|d_i(t)|) + q_i) ≤ ε + CεΣ_j(P+M)\_ijv_j, which forces |d_i(t)| ≤ Cεv_i for C large and ε small.) For large noise the number can be missing in bad years. Then leave min(ŝ,b), which adds the loss S_iφ(σ_i) of (9).

**Corollary 2 (which mean matters).** Constant best cull x > 0 with all E_i < 1, small noise ε ζ with no ζ_i constant, availability as above, a_i = p_ix_iE_i.
(a) If Eξ = 0, noise raises the yield of fixed numbers, for every timing.
(b) If E e^{ξ_i} = 1 and condition (N) of CU holds strictly at x, small noise lowers the yield of fixed numbers, for every timing and all correlations. If (N) fails strictly but diag(1/x) + H is a nonsingular M-matrix, there are a timing and an alternating noise with E e^ξ = 1 that raise it.
(c) One species without links, noise known: E e^ξ = 1 and small noise raise the best yield if qb < √2-1 and lower it if qb > √2-1, b the best births, that is, for r below or above √2 - 1 + ½ log 2 = 0.761.
*Proof.* (b) The change is Σ_ia_i[Eξ_i + Eφ(ν_i)] = ½Σ_ia_i[E z_i² - Eξ_i²] + O(ε³), where z is the linear part of ν, (1+q_ix_i)z_i(t) - Σ_j(lagged effects of x_jz_j) = ξ_i(t). The root mean squares Z_i of z_i and R_i of ξ_i satisfy R_i ≥ (K'Z)\_i, K' = I + H diag(x), as in Theorem 2(b) of CU, and strict (N) says that K'⁻¹ ≥ 0 has norm < 1 in the norm with weights a. If (N) fails strictly, the vector y ≥ 0 of CU, Theorem 2(a), as noise ε(-1)^t y (up to weights) with gains at lag 2 and burdens at lag 1 gives equality R = K'Z and norm > 1; the correction for E e^ξ = 1 is -½Eξ²+O(ε⁴). (c) The yield is E v(r+ξ), v(r) = max_b b(1-e^{qb-r}). With y = qb: (1+y)e^y = e^r, v' = y/(q(1+y)), v'' = 1/(q(1+y)(2+y)). In the variable e^r the sign of the second derivative is that of v''-v' ∝ 1 - 2y - y². (The escapement needed is available for small noise.) ∎

## 4. What knowledge is worth

Fixed shares are the reference. They need no observation of births or noise. A mean of ξ can be moved into r, so in (II) let E ξ = 0.

**Theorem 4 (explicit bound, any size of noise, every timing).** Let x ≥ 0 satisfy the first-order conditions (F) of CU with α_i = κ_i = p_i, E_i = exp((M̂x)\_i - r_i) ≤ 1 where x_i > 0, w_i = p_iE_i, W = diag(w), H = Q - P - M, and let 𝒦 = ½(WH + HᵀW) be positive definite (condition (D) of CU, strict). Let η_i² = E m_i². Then for every manager with forecast m, E m = 0,

  **J ≤ Y\* + ¼ (Wη)ᵀ 𝒦⁻¹ (Wη).**  (10)

If E m ≠ 0, add Σ_iw_ix_iE m_i on the right.
*Proof.* As 𝒦 is positive definite and w > 0, H is a nonsingular M-matrix, and so is Q - P ≥ H. So (B) holds, births are bounded (Lemma 0), and (6) applies. Let u = b - x, C = P - M, and let λ_i(t) = -L_i(t) - (Cx)\_i. The exponential is E_ie^{q_iu_i-λ_i-m_i} ≥ E_i(1 + q_iu_i - λ_i - m_i), and p_ib_i ≥ 0. So the integrand is at most the one in the proof of CU, Theorem 1, plus Σ_iw_ib_im_i. Take N along a sequence that realizes J, with U_i the root mean square of u_i on [0,N). By that proof the average yield is at most Y\* + avg Σ_iw_i(x_i+u_i)m_i - Uᵀ𝒦U + o(1) ≤ Y\* + Σ_iw_ix_iE m_i + Σ_iw_iη_iU_i - Uᵀ𝒦U + o(1), by the ergodic theorem and Cauchy-Schwarz. The maximum of a·U - Uᵀ𝒦U over Rⁿ is ¼aᵀ𝒦⁻¹a. ∎

**Corollary 3 (value of information).** Let x > 0, 0 < E_i < 1, 𝒦 positive definite; a_i = w_ix_i.
(II) For E ξ = 0 and η_i the standard deviation of ξ_i:  0 ≤ sup J_II - Y\* ≤ ¼(Wη)ᵀ𝒦⁻¹(Wη), and fixed shares yield at least Y\*. So knowing all births and the noise, and even all future noise, is worth at most this quadratic form more than fixed shares.
(I) For iid noise normalized by E e^{ξ_i} = 1:  Y\* - Σa_i|Eξ_i| ≤ sup J_I ≤ Y\*, the lower bound being reached by fixed shares. So observing the births, without a forecast, is worth at most **Σ_ia_i|Eξ_i| = ½Σ_ia_iη_i² + O(E|ξ|³)**.
In both cases fixed numbers, if available, exceed the lower bound by Σ_ia_i avg φ(ν_i). For |ξ| ≤ ε, ε small, this is ½Σa_iZ_i² + O(ε|η|²), Z_i the root mean square of the linear part z_i of ν_i, and Σ_ia_iZ_i² ≥ Σa_iη_i²/‖D(I + (Q+P+M)diag(x))D⁻¹‖², D = diag(√a). So for (II) the difference between the best informed and the best uninformed cull and its bound are both O(η²), and the gain over Y\* is of exact order η².
*Proof.* Theorems 3 and 4; in (I) the forecast is m = 0, so (10) with η = 0 reads J ≤ Y\*. For the last inequality ξ_i = z_i(1+q_ix_i) - lagged terms gives η ≤ (I+(Q+P+M)diag(x))Z entrywise. ∎

**Corollary 4 (small noise, exact constant).** Assume (B). Let the maximizer of Φ(·;0,0) be unique, a constant x > 0 with E_i < 1, and nondegenerate. Let ξ = εζ with E ζ = 0 and ζ^{inc} uniformly continuous on (0,½) and (½,1). Put ζ_±(u) = ½(ζ^{inc}(u) ± ζ^{inc}(1-u)), S = diag(p_ix_iE_i), J_± = diag(1/x) + Q - P ± M and

  R_± = S J_±(J_±ᵀSJ_± - S diag(x)⁻²)⁻¹J_±ᵀ S - S  (positive semidefinite).

The supremum of J_II over all timings and all stationary ergodic noises with these one-year laws is  Y\* + ½ε²∫\_0^1(ζ_+ᵀR_+ζ_+ + ζ_-ᵀR_-ζ_-)du + o(ε²).
For one species and a symmetric law it is Y\* + ½η²S/(hx(2+hx)) + o(η²), h = q - P - M, against the bound w η²/(4h) of (10), S = wx: the ratio is 1/(1+hx/2), so (10) has the right constant for weak growth.
*Proof.* By the implicit function theorem the maximizer is smooth in (μ,ν), positive, with E < 1, so Theorem 1' applies. The second derivative of a maximum is Φ_rr - Φ_rxΦ_xx⁻¹Φ_xr. For μ = ν = ζ and μ = -ν = ζ the changes of x have the same symmetry, and with J = J_±: Φ_rr = -S, Φ_rx = SJ, -Φ_xx = JᵀSJ - S diag(x)⁻². The mixed terms vanish by the exchange of the years. Semidefinite by Theorem 2. ∎

*One species without links, noise iid, small, E ξ = 0, y = qx:* the gains over fixed shares are ½η²S/(1+y)² for fixed numbers, the same up to o(η²) for (I) (there the best policy is a fixed number, as is classical), and ½η²S/((1+y)²-1) for (II). So fixed numbers collect the fraction 1 - (1+y)⁻² = 1 - E² of what full knowledge can give.

## 5. Noise can change the type of the best cull: the tie at M = q

One species, r > 0, P = 0, burden M ≥ q at lag 1, breeding age 2. *Without noise:* for x₀+x₁ = X, x₀e^{(M-q)x₁} + x₁e^{(M-q)x₀} ≥ X, so Φ(x₀,x₁) ≤ Φ(X,0). Removing every second year class is a best cull and V = ½v(r), v(r) = max_b p b(1-e^{qb-r}). At M = q all splits of X tie, the constant included; for M > q the constant is strictly worse.

**Theorem 5.** Let ξ be iid, not constant, E ξ = 0, |ξ| ≤ ε. For ε small there is q' > q such that for q ≤ M < q' the constant number of parents of the best constant cull yields more than rotation (one year class removed) with any fixed number of parents. So for q < M < q' rotation is best without noise and loses against a constant number with noise.
*Proof.* Let x be the best constant for M = q, y = qx, S = pxE, η² = E ξ². By Theorem 3(b) the constant number gains ½S E z² + O(εη²) (|ν| ≤ Cε, rms ν ≤ Cη, rms(ν - z) ≤ Cεη) with (1+y)z_t + y z\_{t-1} = ξ_t, so E z² = η²/((1+y)² - y²) = η²/(1+2y). (Fixed numbers are available: E < 1 and y/(1+y) < 1.) Rotation has births 2x in every second year, no burden, parents 2S/p, and gains per year ½·2S·½η²/(1+2y)² = ½Sη²/(1+2y)²; choosing another fixed number near the best one changes this by O(η⁴), and other numbers are worse by a fixed amount. As y > 0 the constant number wins by ½Sη²·2y/(1+2y)² + O(εη²), which is positive for ε small, whatever the law. For fixed small ε the yield of the constant number is continuous in M, since b(t) is a contraction of its past uniformly in M near q; the rotation does not depend on M. ∎
The same holds with E e^ξ = 1: this lowers both yields by ½Sη² + O(εη²), since S̄ is S in both cases.
The reason: with constant numbers a good year is followed by a year with more burden, and this alternation enlarges the fluctuations, whose average φ is a gain by (9). Theorem 5 compares policies without observation; for observing managers see Section 6.

## 6. Numerical values (`sim/random_environments.py`; dynamic programming on a grid, not a proof)

One species, q = p = 1, r = 2, iid noise ±a, normalization E e^ξ = 1, burden M at lag 1. In (II) the manager knows the noise up to the current year, not later. The limit s ≤ b(t-T) is dropped, so the columns "best (I)" and "best (II)" are upper estimates, up to the error of the grid; for large noise they can be far above what is possible with the limit.

| M | a | V = bound for (I) | best (I) | best (II) | 𝒱(ξ), bound for (II) |
|---|---|---|---|---|---|
| 0 | 0.3 | 0.6609 | 0.6419 | 0.6432 | 0.6433 |
| 0.6 | 0.3 | 0.4130 | 0.4036 | 0.4069 | 0.4208 |
| 1 | 0.3 | 0.3304 | 0.3255 | 0.3352 | 0.4026 |
| 1 | 1 | 0.3304 | 0.2860 | 0.3460 | 0.4956 |
| 2 | 1 | 0.3304 | 0.2514 | 0.3304 | 0.4956 |

In the rows with M > 0 the estimates for iid noise stay below 𝒱(ξ).

## 7. Scope

- The exact value for iid noise in webs with links, in (I) and in (II), is not covered. In (II), for a manager who does not know later noise, L_i(t) depends on the past only and is independent of ξ(t), while the bound allows an order of L_i and ξ_i that is best for the yield. In (I) the bound V would need births at a maximizer of Φ in every year, which the noise prevents.
- 𝒱(ξ) uses the law of each ξ_i. For given correlations between species it is an upper bound that need not be attained.
- (D) strict is needed in Theorem 4. Between (D) and V = Y\* there is only 𝒱(ξ).
- Theorem 3(b), and the part of (c) on fixed numbers, need these numbers to be available; for large noise the loss Σ S_iφ(σ_i) of missing parents is not bounded here.
- (B), linear contest, one breeding age per species, selective culls as in AW, bounded noise, yearly time.
