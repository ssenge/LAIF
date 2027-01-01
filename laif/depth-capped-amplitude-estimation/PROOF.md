# Depth-capped amplitude estimation: explicit constants

**Scope.** "Every algorithm" means every algorithm in the one-bit-per-run Grover-power model of §1 (one run = n Grover iterations + one binary measurement; cost convention: depth n costs n, depth 0 costs 1). Circuits with extra ancillas, controlled/concatenated schemes or QPE-type constructions are outside this model. Cost counted in oracle calls changes constants by about 2 (Remark 2.5). "Sharp" is only claimed in the limit M→∞ (for fixed M the proved ratio is >1).
Labels: **[P]** proved here (every step written), **[C]** classical theorem cited, **[S]** sketch, **[N]** numerical sanity check (`sim/check_proof.py`, all asserts pass).

## 0. Result table
Model constants: F := 2M+1, L_M := 16M+16+4/M, Θ₀ := [t₀, π/2−t₀] (t₀>0 fixed).

| | statement | status |
|---|---|---|
| A1 | every algorithm: Q·sup_θ E(θ̂−θ)² ≥ 1/L_M · (1−o(1)); so M·Q·ε_rms² ≥ M²/(4F²) → 1/16 | [P] (+[C] van Trees) |
| A2 | every algorithm with P_θ(|θ̂−θ|>ε) ≤ δ on Θ₀ and 2ε<π/2−2t₀: M·Q·ε² ≥ (M/L_M)·α_δ², α_δ = π/2 − 2 arcsin√δ; → α_δ²/16 (M→∞), ≤ π²/64 | [P] |
| B1 | explicit two-stage protocol: M·sup_θQ·sup_θE(θ̂−θ)² ≤ (M²/(4F²))·(F/(F−2J*))²·(1+o(1)); upper/lower ≤ (1−6μ*−2/M)⁻²(1+o(1)) → **1** as M→∞, μ*→0 | [P] (+Hoeffding) |
| B2 | same protocol: P_θ(|θ̂−θ|>ε) ≤ δ with M·Q·ε² ≤ z_δ²·(M²/(4F²))·(F/(F−2J*))²·(1+o(1)), z_δ = Φ⁻¹(1−δ/2); → z_δ²/16 | [P] (+[C] Berry–Esseen) |
| gap | rms: ratio 1 (sharp). Quantile: ratio z_δ²/α_δ² (7.3 at 68 %, 3.06 at 95 %, 3.5 at 99 %, →∞ as δ→0). A lower bound growing like ln(1/δ) with an explicit constant is NOT proved. | |

## 1. Model (exact)
Unknown θ∈[0,π/2]. A *run* of depth n∈{0,…,M} (n Grover iterations) returns a bit X with P(X=1)=sin²(fθ), f=2n+1 (the "frequency"; amplitude √ of the two outcome probabilities is sin fθ, cos fθ).
**Cost convention (C1):** a run costs c(n)=max(n,1) queries (depth 0 costs 1; this is the convention of 2609.02715). **Convention (C2):** cost f=2n+1 oracle calls; see Remark 2.5 for the translation. Everything below is for C1 unless stated.
An algorithm is an adaptive policy: with internal randomness ω (any law μ independent of θ), it chooses depths n_i=n_i(ω,x_{<i}), may stop after any run (stopping time τ), and outputs θ̂=θ̂(ω,x_{≤τ}) ∈[0,π/2] (WLOG: projecting onto [0,π/2] never increases error). Cost = Σ_{i≤τ} c(n_i); Q_θ := E_θ[cost], Q := sup_θ Q_θ (or the π-average, where stated). "Error ε at confidence 1−δ": P_θ(|θ̂−θ|>ε)≤δ.

## 2. Lower bounds
**Lemma 2.1 (Fisher information) [P].** One run at frequency f has Fisher information I(f)=4f² for every θ∉(π/2f)ℤ: with p=sin²fθ, p'=f sin 2fθ, I=p'²/(p(1−p))=f²sin²2fθ/(¼sin²2fθ)=4f². Moreover I(f)/c(n) ≤ L_M for all 0≤n≤M, with equality at n=M: n=0 gives 4; for n≥1, 4(2n+1)²/n=4(4n+4+1/n), increasing in n (derivative 4−1/n²>0). ∎

**Reduction to T runs [P].** Pad: a *null* run (f=0, c=0, outcome deterministically 0, I=0) is allowed after stopping. Let A_T be A stopped after T runs, outputting π/4 if τ>T. Then cost(A_T)≤cost(A) pathwise, and P_θ(τ>T)≤E_θτ/T≤Q_θ/T (every run costs ≥1). For any θ, E_θ(θ̂_T−θ)² ≤ E_θ(θ̂−θ)²+(π²/4)Q_θ/T and P_θ(|θ̂_T−θ|>ε)≤P_θ(|θ̂−θ|>ε)+Q_θ/T. So it suffices to prove bounds for T-run algorithms and let T→∞ (all bounds below are continuous in δ, MSE).

**Setup for T-run algorithms [P].** Sample space Ω×{0,1}^T with reference measure μ⊗counting. Define v_θ(ω,x)=∏_{i≤T} g_i, g_i=sin(f_iθ) if x_i=1, cos(f_iθ) if x_i=0 (f_i=f_i(ω,x_{<i})∈{0,1,3,…,F}; null run: g=1 if x_i=0, 0 if x_i=1). Then the law of the history is P_θ=v_θ²·(μ⊗count), ‖v_θ‖₂=1, and θ↦v_θ(ω,x) is a trigonometric polynomial with |∂_θ v|≤TF√(·). Hence θ↦v_θ is C¹ into L². For θ outside the finite set N={θ: ∃f≤F, fθ∈(π/2)ℤ} all v_θ>0, ∂v_θ=½v_θS with the score S=Σ_i s_i, and (martingale differences, E[s_i²|past]=I(f_i))
 ‖∂_θv_θ‖² = ¼E_θS² = ¼E_θΣ_{i≤T}I(f_i) ≤ ¼ L_M Q_θ.  (2.1)

**Theorem A1 (rms, Bayesian) [P]+[C].** Let π₀(θ)=(2/w)cos²(π(θ−c)/w) be supported in a window of width w inside Θ₀ (or [0,π/2]); J(π₀)=4π²/w² (computed: ∫π₀'²/π₀ = (2/w)(4π²/w²)(w/π)(π/2)). For every algorithm with ∫π₀Q_θ dθ ≤ Q:
 ∫π₀E_θ(θ̂−θ)²dθ ≥ 1/(L_MQ+4π²/w²).
Hence sup_{θ∈Θ₀}E_θ(θ̂−θ)² ≥ 1/(L_MQ+4π²/w²), i.e. **M·Q·ε_rms² ≥ (M/L_M)/(1+4π²/(L_MQw²)) → M²/(4F²) ↑ 1/16.**
*Proof.* T-run version (then T→∞ as above). Van Trees (Gill–Levit 1995, a Cauchy–Schwarz proof): for each history h, θ↦p_θ(h)=v_θ² is smooth, so ∫∂_θ[(θ̂(h)−θ)p_θ(h)π₀(θ)]dθ=0 (π₀ vanishes at the ends). Summing over h: ∫π₀E_θ[(θ̂−θ)(S+π₀'/π₀)]dθ=1 (uses ∂(pπ₀)=pπ₀(S+π₀'/π₀) off the finite set N). Cauchy–Schwarz and E_θS=0 give 1≤MSE_Bayes·(∫π₀E_θS²+J(π₀)); and E_θS²=E_θΣI(f_i)≤L_ME_θcost by Lemma 2.1. ∎

**Theorem A2 (quantile) [P].** Let 0<δ<1/2, M≥1, ε>0 with **2ε<π/2−2t₀** (so that two test points at distance 2ε+ν lie in Θ₀; without this the claim is false: the algorithm "output π/4" has Q=0 and error ≤π/4−t₀), and suppose P_θ(|θ̂−θ|>ε)≤δ for all θ∈Θ₀ and sup_{θ∈Θ₀}Q_θ≤Q. Then
 **ε√(L_MQ) ≥ α_δ := arccos(2√(δ(1−δ))) = π/2 − 2 arcsin√δ**, i.e. M·Q·ε² ≥ (M/L_M)α_δ² = α_δ²/(16(1+1/M+1/(4M²))).
(Values for M→∞: α²/16 = 0.0085 (δ=0.32), 0.0784 (δ=0.05), 0.1174 (δ=0.01), 0.1538 (δ=10⁻⁶), → π²/64 (δ→0). [N] table.)
*Proof.* T-run version. Take θ₀=t₀, θ₁=θ₀+Δ, Δ=2ε+ν, ν>0 small enough that θ₁≤π/2−t₀ (possible by 2ε<π/2−2t₀). The events E_j={|θ̂−θ_j|≤ε} are disjoint, P_{θ_j}(E_j)≥1−δ'(δ'=δ+Q/T), so TV(P₀,P₁)≥1−2δ'. With ρ=⟨v₀,v₁⟩ (Hellinger affinity), TV≤√(1−ρ²) (Le Cam), so ρ≤2√(δ'(1−δ')). Spherical geometry: v_θ are unit vectors and c(θ)=‖v_θ−v₀‖ is Lipschitz; for u=⟨v₀,v_θ⟩=1−c²/2, ⟨v_θ,∂v_θ⟩=0 gives c c'=−⟨v₀,∂v_θ⟩ and |⟨v₀,∂v_θ⟩|≤‖v₀−uv_θ‖‖∂v_θ‖=c√(1−c²/4)‖∂v_θ‖, hence d/dθ[2arcsin(c/2)]≤‖∂v_θ‖ and
 arccos ρ ≤ ∫_{θ₀}^{θ₁}‖∂v_θ‖dθ ≤ ½Δ√(L_MQ) (by (2.1), Q_θ≤Q). Therefore ½(2ε+ν)√(L_MQ) ≥ arccos(2√(δ'(1−δ'))); let ν→0, T→∞. ∎
*Limits:* (i) α_δ≤π/2, so no ln(1/δ) growth is captured: the argument only uses that each v_θ lies on the unit sphere, not the multiplicativity over many runs. (ii) The true growth Θ(ln(1/δ)) is claimed in 2608.24434 Thm 3 (no constant). (iii) Remark 2.4 explains why a sharp δ→0 constant is delicate.

**Remark 2.4 [S, not used].** A two-point KL argument (Bretagnolle–Huber) would give ln(1/δ) growth if per-run KL(sin²fθ₀‖sin²fθ₁)≈2f²Δ², but KL is unbounded when θ₁ is a node of some f≤F, and an adaptive algorithm that has localized θ can choose such an f when ε≳1/M² (Q≲M³); then the Chernoff exponent can be up to 2× the Fisher value. So the Fisher-based ln(1/δ)/8-type constant is not even clearly true in that regime. Not claimed.
**Remark 2.5 (cost C2).** With cost f per run, L'=max 4f²/f=4F. A1: Q'·MSE ≥ 1/(4F)(1−o(1)); A2: ε√(4FQ') ≥ α_δ. Translation Q'≈2Q for runs at depth ≈M.

## 3. Upper bound: protocol and proofs
Assume θ∈Θ₀ is known. x₀:=2t₀/π, x=2θ/π∈[x₀,1−x₀]. ‖y‖:=dist(y,ℤ). p_f(θ)=sin²fθ; p_f' = f sin 2fθ; |p_f''|≤2f². With y=2fθ/π: sin(2fθ)=sin(πy), |sin πy|≥sin(π‖y‖).

**Lemma 3.1 (monotone arm) [P].** Let I⊂[0,π/2] be an interval, f odd, and suppose ‖2fθ'/π‖≥κ (0<κ<½) for all θ'∈I and I's image 2fI/π contains no integer. Then p_f is strictly monotone on I, |p_f'|≥f·sin(πκ) on I. If |p̂−p_f(θ)|≤τ, then I⁺:=I∩{θ':|p_f(θ')−p̂|≤τ} is an interval containing θ with width ≤4τ/(f sin πκ). *Proof.* sign of sin(πy) is constant on an interval avoiding integers; mean value theorem on two points of I⁺ against θ. ∎

**Lemma 3.2 (placement) [P].** Let 0<μ<¼, μ≤x₀, x∈[x₀,1−x₀], f_hi odd, J:=⌈2μf_hi/(1−2μ)⌉, f_hi≥2J+1. Then some j∈{0,…,J} has ‖(f_hi−2j)x‖≥μ.
*Proof.* Suppose not; f_j=f_hi−2j. Then ‖2x‖≤‖f_jx‖+‖f_{j+1}x‖<2μ, so |2x−m|<2μ for an integer m; m=0 gives x<μ≤x₀ and m=2 gives x>1−μ≥1−x₀, both impossible, so x=½+u, |u|<μ. For odd f, ‖f/2+fu‖=½−‖fu‖, so ‖f_ju‖>½−μ for all j≤J, i.e. y_j=f_ju lies within μ of a half-integer. y_{j+1}−y_j=−2u, |2u|<2μ<1−2μ=gap between the bands, so all y_j lie in one band; hence 2J|u|<2μ. But |y₀|=f_hi|u|>½−μ, so J<2μf_hi/(1−2μ), contradicting the definition of J. ∎ [N]: brute force over 4000 random x plus worst-case x=½+(k+½)/f_hi, μ∈{1/32,1/64,1/200}, f_hi up to 1001: no counterexample.

**Protocol Π.** Parameters: t₀; μ:=min(1/32,x₀) (chain margin), s:=sin(πμ/2), s₀:=sin 2t₀; final margin μ*∈(0,min(x₀,1/8)]; s*:=sin(πμ*/2); M≥5 (F≥11); N (final shots); failure budgets δ₀,δ_c,δ' (δ₁:=δ₀+δ_c+δ'). Hoeffding: P(|p̂−p|>τ)≤2e^{−2Nτ²}.
* Stage 0. Depth 0 (f=1), N₀=⌈ln(2/δ₀)/(2τ₀²)⌉ shots, τ₀=s₀πμ/88. I₁:=I₀∩{|p₁−p̂|≤τ₀}, I₀=Θ₀. By Lemma 3.1 (κ=x₀, image of Θ₀ ⊂(0,1)): W₁≤4τ₀/s₀=πμ/22=:W̄₁.
* Chain k=1,…,K. Nominal widths W̄_k=W̄₁4^{1−k}, a_k:=πμ/(2W̄_k)=11·4^{k−1}; K:=max{k:a_k≤F}≥1. f_hi,k:=largest odd ≤a_k (≥a_k−2≥9). Let x_c be the centre of I_k; apply Lemma 3.2 (μ) to x_c with f_hi,k to get f_k=f_hi,k−2j_k, with ‖f_kx_c‖≥μ, j_k≤J_k≤f_hi/15+1 (2μ/(1−2μ)≤1/15 for μ≤1/32; so f_k≥(13/15)f_hi−2≥a_k/2 since a_k≥11). Window half-width in x is W_k/π and f_kW_k≤f_hi W̄_k≤πμ/2, hence ‖2f_kθ'/π‖≥μ/2 on I_k and the image contains no integer: Lemma 3.1 applies with κ=μ/2 (|p'|≥f_k s). N_k=⌈ln(2/δ_{c,k})/(2τ²)⌉ shots at depth (f_k−1)/2, τ=πμs/64, I_{k+1}=I_k∩{|p_{f_k}−p̂|≤τ}; W_{k+1}≤4τ/(f_ks)≤16τW̄_k/(πμs)=W̄_k/4=W̄_{k+1}. δ_{c,k}:=δ_c2^{−(K−k+1)}.
* Cap stage. a_{K+1}>F, so W̄_{K+1}<πμ/(2F). Lemma 3.2 (μ) with f_hi=F gives f≥(13/15)F−2≥F/2 (F≥11); same argument; τ'=πμ*s/16, N'=⌈ln(2/δ')/(2τ'²)⌉ shots, giving W≤4τ'/(fs)≤πμ*/(2F)=:W*. Output window I*.
* Final stage. Lemma 3.2 (μ*) with f_hi=F, J*:=⌈2μ*F/(1−2μ*)⌉ (≤1+(8/3)μ*F), gives f*=F−2j*, j*≤J*, ‖f*x_c‖≥μ*; f*W*≤πμ*/2, so margin ≥μ*/2 on I*, |sin2f*θ'|≥s* on I*, p:=p_{f*} monotone on I*. n*:=(f*−1)/2=M−j*. Take N shots at depth n*; θ̂:=the point of I* with p(θ̂) nearest p̂ (clipped inverse).
(Adaptivity is used only to choose f_k, f* from the current window; stopping rule is deterministic.)

**Lemma 3.3 (localization) [P].** For every θ∈Θ₀, with probability ≥1−δ₀−δ_c−δ'=1−δ₁ all windows contain θ and I* has width ≤W*. The cost of Stages 0–cap is at most
 S ≤ N₀ + F(ln(2/δ_c)+1)/τ² + M(ln(2/δ')/(2τ'²)+1), τ=πμs/64, τ'=πμ*s/16,
which is C(t₀)·M·(ln(1/δ₁)+1)/μ*² (C depends on t₀ only; the dominant term is the cap stage, 128 M ln(2/δ')/(π²μ*²s²)).
*Proof.* Induction with Lemma 3.1 and the union bound (Σ_kδ_{c,k}≤δ_c). Cost: stage k costs ≤N_k·f_k/2 ≤N_k·a_k/2 and a_k≤F·4^{−(K−k)}; sum the geometric series with N_k≤(ℓ+(K−k+1)ln2)/(2τ²)+1, ℓ=ln(2/δ_c), using Σ4^{−i}(ℓ+(i+1)ln2)≤(4/3)ℓ+1.3. ∎

**Lemma 3.4 (final estimator, rms) [P].** Condition on a window I* containing θ with |sin2f*θ'|≥s* on I*. Then
 E(θ̂−θ)² ≤ (1+η)²/(4f*²N), η:=1/(s*³√N)  (N≥4).
*Proof.* σ²=p(1−p)=sin²(2f*θ)/4. Let g=p⁻¹ on p(I*), c:=clip(p̂ to the range p(I*)), so θ̂=g(c). Since p∈p(I*), clipping is a contraction towards p: |c−p|≤|p̂−p|, hence E(c−p)²≤E(p̂−p)²=σ²/N and E(c−p)⁴≤E(p̂−p)⁴. Taylor on the segment [p,c]⊂p(I*): err=g(c)−g(p)=g'(p)(c−p)+R, |R|≤½G₂(c−p)², G₂=sup|g''|=sup|p''|/|p'|³≤2f*²/(f*³s*³)=2/(f*s*³). g'(p)²E(c−p)²≤g'(p)²σ²/N=1/(4f*²N). E(p̂−p)⁴≤3σ⁴/N²+σ²/N³≤1/(4N²) (σ²≤¼, N≥4), so ER²≤¼G₂²E(c−p)⁴≤1/(4f*²s*⁶N²). (A+R)²≤(1+η)A²+(1+1/η)R² with this η gives (1+η)/(4f*²N)+(1+1/η)/(4f*²s*⁶N²)=(1+2η+η²)/(4f*²N). ∎ [N]: simulated E err² vs bound for s*>0.1: 2.19e-9 ≤ 2.28e-9 (bound), CRLB 2.22e-9.

**Theorem B1 (rms) [P].** Put f_min:=F−2J* (deterministic; f*≥f_min since j*≤J*), Q_max:=S+NM (deterministic; n*≤M, so sup_θE_θcost≤Q_max). For θ∈Θ₀ (on the failure event, of probability ≤δ₁, the error is ≤π/2 since θ̂∈[0,π/2]):
 sup_θ E_θ(θ̂−θ)² ≤ (1+η)²/(4f_min²N)+δ₁π²/4  (η=1/(s*³√N), Lemma 3.4 with f*≥f_min).
Take δ₁=1/(F²N²) (so δ₁π²/4=o(1/(4F²N))), μ*→0 with μ*³√N→∞ (η→0) and ln(FN)/(μ*²N)→0 (so S/(NM)→0, since S≤CM ln(1/δ₁)/μ*²). Then
 M·Q_max·sup_θMSE ≤ (M²/(4f_min²))(1+o(1)) = (M²/(4F²))·(F/(F−2J*))²·(1+o(1)).
Here J*≤(8/3)μ*F+1, so 2J*/F≤(16/3)μ*+2/F≤6μ*+2/M and (F/f_min)²≤(1−6μ*−2/M)⁻². (The per-θ product M·n*/f*² would give the smaller factor M/(M−j*), but Q_max and the MSE bound must be deterministic suprema, so the squared factor is the proved one.)
Together with A1 (lower bound M²/(4F²)(1−o(1))): **upper/lower ≤ (1−6μ*−2/M)⁻²(1+o(1)) → 1 as M→∞, μ*→0.** For fixed M the proved ratio is ≤ (F/(F−2))²·(1+o(1)) once μ*F<1 (J*=1), which is >1.

**Theorem B2 (quantile) [P]+[C].** Let a:=z*/(s*√N)≤1/3, ε:=z*(1+a)/(2f_min√N) (deterministic), where 2(1−Φ(z*))=δ−δ₁−2/(s*√N)>0. Then P_θ(|θ̂−θ|>ε)≤δ for all θ∈Θ₀.
*Proof.* Condition on the good window event (prob ≥1−δ₁). The computation below is for ε_*:=z*(1+a)/(2f*√N)≤ε (f*≥f_min); the event {|θ̂−θ|>ε} is contained in {|θ̂−θ|>ε_*}, so it suffices to bound the latter. If p is increasing (decreasing: mirror), {θ̂≥θ+ε}={p̂≥p(θ+ε)} (empty if θ+ε∉I*). Taylor: p(θ+ε)−p(θ)≥ε|p'|−f*²ε²≥ε|p'|(1−f*ε/s*). Berry–Esseen (C₀≤½; Shevtsova's 0.4748): one-sided error ≤C₀ρ/(σ³√N)≤C₀/(σ√N)≤1/(s*√N) with σ≥s*/2 and ρ/σ³=(p²+(1−p)²)/σ≤1/σ. With |p'|/σ=2f*, the normalized deviation is z'=2f*ε√N(1−f*ε/s*)=z*(1+a)(1−a(1+a)/2)=z*(1+a/2−a²−a³/2)≥z* for a≤1/3. Both tails: ≤2(1−Φ(z*))+2/(s*√N). Add δ₁. ∎ [N]: P(|e|>ε)=0.044 and 0.031 at δ=0.05 (two θ with s*>0.1).
Then M·Q_max·ε² = M(S+NM)z*²(1+a)²/(4f_min²N) = z_δ²·(M²/(4F²))·(F/(F−2J*))²·(1+o(1)) as N→∞, μ*→0 as in B1 (z*→z_δ=Φ⁻¹(1−δ/2)). Ratio upper/lower from A2 (valid for 2ε<π/2−2t₀, true for large N): (z_δ/α_δ)²·(F/(F−2J*))²(1+o(1)).

## 4. What is and is not established
* **Proved:** (A1)+(B1): for the rms criterion over Θ₀ the exact constant is lim Q·MSE=1/L_M·(1+o(1)) up to the placement factor (1−6μ*−2/M)⁻²; so M·Q·ε_rms²→1/16 (M→∞, then Q/(M ln Q)→∞, Mε→0). (A2): explicit quantile lower bound α_δ²/16 (≤π²/64). (B2): explicit quantile upper bound z_δ²/16 uniformly over θ∈Θ₀, with a non-asymptotic recipe.
* **Not proved:** the quantile constant. The conjecture "sharp = z_δ²/16" (Hajek–Le Cam style) has proved ratio z_δ²/α_δ² (3.06 at δ=0.05). Also not proved: any explicit ln(1/δ)-growing lower constant (Remark 2.4); exact constant for fixed small M (needs j*=0, i.e. a two-depth ML, [S] via regular-MLE theory since nodes of F and F−2 are ≥π/(2F(F−2)) apart); behaviour for θ within O(1/F) of 0 or π/2 (outside Θ₀; a lower bound still holds there, the protocol does not cover it); Q<M·ln-scale regimes (stage 1 costs O(M ln(1/δ₁)/μ*²) with large explicit C(t₀)).
* [N] files: `sim/check_proof.py` (L_M, α/z table, Lemma 3.2 brute force, Lemma 3.4/B2 simulation, van Trees sanity: posterior-mean Bayes MSE 3.97e-4 ≥ bound 2.06e-4).
