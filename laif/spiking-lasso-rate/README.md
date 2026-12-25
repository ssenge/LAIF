# LASSO with spiking neurons: explicit convergence rates

24 December 2026

Networks of integrate-and-fire neurons can solve the LASSO problem with non-negative variables. For exponentially decaying spikes with inhibition only it was shown in [1] that all limit points of the firing rates are solutions, so that the rates converge if the solution is unique. The proof assumes that the time between two spikes of a neuron stays bounded unless it stops spiking. In [8] an equation for the firing rates in the long run was derived for networks without leak and any time course of the synapses, under the conditions that the rates have a limit and that the potentials of active neurons stay bounded, and an error of about 1/t was observed in simulations, also with delays. This page removes the assumption of [1], for the network of [1] with threshold and decay time 1 and start potentials 0, and gives rates: after time t the distance of the firing rates to the set of solutions is O(1/t). The error of the objective is at most of order log(t)/t with explicit constants. The same holds for instant spikes and every matrix A with columns of length 1. For decaying spikes the rate O(1/t) holds for every such matrix as well, also if neurons excite each other. With inhibition only the results also hold if the effect of each spike arrives late and spread over time in any way with a finite mean arrival time, and for a simulation in sufficiently small time steps.

| Error after time t | Previous best bound | Here, instant spikes | Here, decaying spikes, inhibition only |
|---|---|---|---|
| Firing rates, distance of x(t) to the solutions | convergence without a rate, for decaying spikes, if the time between spikes stays bounded [1, Theorem 2 and Appendix C] | O(1/t) for every spike strength α ≤ 2η (Theorem 5) | O(1/t) (Theorem 5) |
| Objective f(x(t)) − f* | convergence without a rate, as above | ηX(1/2 + ln(t/t₀))/t (Theorem 1) | order log(t)/t, explicit (Theorem 1) |
| Objective, without the logarithm | none stated | O(1/t), constant depends on the dual slacks and on the spikes up to a time T₁ (Theorem 3) | the same (Theorem 3) |
| Decaying spikes with excitation, every matrix A with columns of length 1: rates, objective and fit | the equation of [8] for the rates, under the same conditions | | O(1/t) for all three (Theorem 7) |
| All of the bounds for inhibition only with delays, any time course of the synapses, and time steps | an error of about 1/t in simulations, and an equation for the rates in the long run if they have a limit and the potentials of active neurons stay bounded [8] | | the same orders in t, with constants that grow with the mean arrival times (Theorem 6) |
| Fit ‖Ax(t) − Ax*‖ | for the related problem λ = 0 and instant spikes: O(1/t) with an explicit constant, for rows of length 1, a niceness condition on A and small spike strength [2, Theorem 6] | (2ηX/t)^{1/2} explicit (Theorem 2), and O(1/t) for every spike strength α ≤ 2η (Theorem 4) | explicit order t^{−1/2} (Theorem 2), and O(1/t) (Theorem 4) |

Here X = ‖x*‖₁, η is the threshold and t₀ the time of the first spike. All results here are for λ > 0. To our knowledge the proofs of the rates are new, and so is the convergence for decaying spikes without the assumption on the time between spikes. A generalization of the network of [1] to other neuron models and penalties is studied in [6], also without a rate, and asymptotic convergence for non-convex penalties in [7].

## Model

**Problem.** Let A be a real m × n matrix with columns A_i of length 1, C = AᵀA, s a vector, λ > 0 and d = Aᵀs − λ (λ is subtracted from every entry). Minimize over x ≥ 0

 f(x) = xᵀCx/2 − dᵀx = ‖Ax − s‖²/2 + λΣx_i − ‖s‖²/2.

Let x* be a solution, f* = f(x*) and X = ‖x*‖₁. Assume max d_i > 0. Otherwise x* = 0 and no neuron spikes. LASSO with variables of any sign has this form with the columns A_i and −A_i. This doubles the number of neurons, and it needs excitation, so only the results for instant spikes and Theorem 7 apply to it.

The vector μ = Cx* − d satisfies μ ≥ 0 and μᵀx* = 0. Neither μ nor Ax* depends on the choice of x*. We call μ_i the dual slack of neuron i.

**Network I, instant spikes.** The potentials are v(t) = dt − αCk(t), where k_i(t) is the number of spikes of neuron i. Neuron i spikes when v_i is at least η and d_i > 0, or when v_i exceeds η, one neuron after the other until no neuron may spike. Then all v_i ≤ η. The spike strength satisfies 0 < α ≤ 2η, and x(t) = αk(t)/t.

**Network II, decaying spikes.** This is the network of [1] with threshold and decay time 1 and start potentials 0. Here C has no negative entries, and η = α = 1. A spike of neuron j at time r adds the current −C_ij exp(−(t − r)) to every other neuron i for t ≥ r. The potential v_i integrates d_i plus these currents, and neuron i spikes when v_i reaches 1, which lowers v_i by 1. So with q_j(t) = Σ exp(−(t − r)) over the spikes r ≤ t of j,

 v_i′ = d_i − Σ_{j≠i} C_ij q_j between spikes, and x(t) = k(t)/t.

*With excitation.* In Theorem 7 the entries of C may have any sign. Then a spike of neuron j excites neuron i if C_ij < 0. All other rules are the same.

**Network III, any time course.** Again C has no negative entries and η = α = 1. For each pair i ≠ j let g_ij(u) be the part of the effect of a spike of j that has arrived at i after the time u. It is a nondecreasing function with values in [0, 1], and its mean arrival time τ_ij, the integral of 1 − g_ij over all u ≥ 0, is finite. The potentials are

 v_i(t) = d_i t − k_i(t) − Σ_{j≠i} C_ij Σ_r g_ij(t − r), with the sum over the spikes r ≤ t of j,

and neuron i spikes when v_i reaches 1. If several neurons reach 1 at the same moment, they spike one after the other as long as their potential is at least 1. Network II has g_ij(u) = 1 − exp(−u) and τ_ij = 1. A delay δ followed by an exponential decay with time constant T has τ_ij = δ + T.

*Time steps.* The potentials follow the same formula at the times h, 2h, ..., where h·max d_i ≤ 1 and g_ij(0) = 0, so that a spike acts at the next step or later. In every step the input arrives first, and then each neuron with v_i ≥ 1 spikes once. In continuous time we put h = 0.

All networks start with v = 0 and have no leak in the potential, and t₀ is the time of the first spike. In continuous time t₀ = η/max d_i.

**Notation.** W = C − I, w = dt − αCk = −t∇f(x(t)), D(t) = f(x(t)) − f*. In network I w = v. In network II the integral of q_j is k_j − q_j, so w = v − Wq. Let P be the set of all i with d_i > 0, and for network II Q_i = Σ_{j∈P} W_ij(1 + d_j).

## Results

**Theorem 1.** *For t ≥ t₀:*

- *Network I: D(t) ≤ (t₀|f\*| + ηX ln(t/t₀))/t ≤ ηX(1/2 + ln(t/t₀))/t.*
- *Network II: D(t) ≤ (t₀|f\*| + X ln(t/t₀) + Σ_{i∈P} max(Q_i − 1/2, 0)(1/t₀ + d_i ln(t/t₀)))/t.*

**Theorem 2.** *For all t > 0, ‖Ax(t) − Ax\*‖² ≤ 2B/t, with B = ηX for network I and B = X + Σ_{i∈P} d_i max(Q_i − 1/2, 0) for network II.*

**Theorem 3.** *A neuron with μ_i > 0 spikes only up to a finite time T₁. If m₀ is the smallest positive μ_i (over i in P for network II), then T₁ = 2B/m₀² for network I, and for network II T₁ is the largest t with m₀t − max Q_i ≤ (2Bt)^{1/2}. For all t > 0*

 D(t) ≤ (B + Σ_{μ_i>0} μ_i αk_i(T₁))/t.

*If no such μ_i is positive, the sum is 0 and T₁ = 0.*

**Theorem 4.** *In both networks there is a constant C₁, depending on the problem and on α, with ‖Ax(t) − Ax\*‖ ≤ C₁/t for all t > 0.*

**Theorem 5.** *In both networks there is a constant C₂, depending on the problem and on α, such that the distance of x(t) to the set of all solutions is at most C₂/t for all t > 0. In particular x(t) converges to the solution if it is unique.*

**Theorem 6.** *Let Q_i = Σ_{j∈P, j≠i} C_ij(1 + d_j(τ_ij + h)). Theorems 1 to 5 hold for network III with these numbers Q_i in the place of those of network II, in continuous time as they stand, with spikes at the same moment counted one after the other. In time steps they hold at the times of the steps with 2X in the place of X in the bounds, and with (1 + d_i h)/t₀ in the place of 1/t₀ in the sum of Theorem 1.*

**Theorem 7.** *Let C have entries of any sign in network II. There is a constant C₃, depending on the problem, such that D(t), ‖Ax(t) − Ax\*‖ and the distance of x(t) to the set of all solutions are at most C₃/t for all t > 0. In particular x(t) converges to the solution if it is unique.*

No assumption on the firing rates or on the times between spikes is needed. LASSO with variables of any sign is the case of the columns A_i and −A_i.

By Theorem 4 and the formula in the proof of Theorem 3, D(t) = μᵀαk(T₁)/t + O(1/t²) for t ≥ T₁. So if no neuron with a positive slack ever spikes, the error of the objective is O(1/t²).

Theorems 4 and 7 use a variant of the perceptron cycling theorem [3], see also [4] for walks whose steps nearly minimize an inner product:

**Lemma.** *Let V be a finite set of vectors and K ≥ 0. There is a number M such that every finite or infinite sequence w_{t+1} = w_t + v_t with v_t in V and v_tᵀw_t ≤ K satisfies ‖w_t‖ ≤ ‖w₀‖ + M for all t. The same holds, with another M, for steps λ_t v_t with 0 ≤ λ_t ≤ 1.*

Status: Proof.paper, with simulations. The lemma, for full and for partial steps, is proved in Lean 4 with Mathlib (`exists_bound` and `exists_bound_partial` in `lean/BoundedWalk/Main.lean`), with only the standard axioms (`lean/axioms.txt`) and no assumed results. Two further statements there show that walks of every length exist and that the condition on the inner products is needed. The theorems themselves are not formalized.

## Proofs

**Network I is well defined.** By the formula for D below, a spike does not raise f(αk/t) for α ≤ 2η, and it raises ‖k‖₁. Since f(x) ≥ λ‖x‖₁ − ‖s‖²/2, only finitely many spikes fall into one moment. Theorem 1, applied from spike to spike, bounds ‖k‖₁ on bounded time intervals.

**Facts on network II.** (a) All currents into neuron i are at most d_i, so only neurons in P spike, and two spikes of neuron i are at least 1/d_i apart. (b) Hence q_j ≤ 1/(1 − exp(−1/d_j)) ≤ 1 + d_j for j in P and q_j = 0 otherwise, so 0 ≤ (Wq)_i ≤ Q_i. (c) k_i(t) ≤ d_i t for i in P.

**Theorem 1.** Between spikes x′ = −x/t, so D′ = wᵀx/t². By convexity D ≤ ∇f(x)ᵀ(x − x*) = wᵀ(x* − x)/t. Hence (tD)′ = D + wᵀx/t ≤ wᵀx*/t ≤ ηX/t, since w ≤ v ≤ η and x* ≥ 0.

At a spike of neuron i, D changes by −αw_i/t² + α²/(2t²). In network I w_i ≥ η ≥ α/2, so D does not grow. In network II w_i = 1 − (Wq)_i, so tD grows by at most (Q_i − 1/2)/t. The spikes of neuron i come at times t ≥ t₀ that are at least 1/d_i apart, so the sum of 1/t over them is at most 1/t₀ + d_i ln(t/t₀).

Before the spikes at t₀ we have x = 0 and D = |f*|. Integration gives the first bounds. Finally f* = −dᵀx*/2, so t₀|f*| ≤ ηX/2. ∎

**Theorem 2.** Let z = αAk − tAx* = t(Ax − Ax*) and E = ‖z‖²/2. Then Aᵀz = −w − tμ. Between spikes E′ = −zᵀAx* = x*ᵀ(w + tμ) = x*ᵀw ≤ ηX. At a spike of neuron i, E changes by −α(w_i + tμ_i) + α²/2, which is at most 0 in network I and at most Q_i − 1/2 in network II. With E(0) = 0 and fact (c) we get E(t) ≤ Bt. ∎

**Theorem 3.** Since f(x) − f* = ‖A(x − x*)‖²/2 + μᵀx, we have t²D = E + tμᵀαk. If a neuron with μ_i > 0 spikes at time t, then ‖z‖ ≥ −A_iᵀz = w_i + tμ_i, which is at least tμ_i in network I and at least tμ_i − Q_i in network II. By Theorem 2 ‖z‖ ≤ (2Bt)^{1/2}. So t ≤ T₁, and later the numbers k_i with μ_i > 0 do not change. With E ≤ Bt this gives the bound. ∎

**Lemma, full steps.** Induction on r = dim span V. The case r = 0 is trivial. The part u of w orthogonal to the space spanned by V never changes, and ‖w‖ = (‖u‖² + ‖w − u‖²)^{1/2} grows by at most as much as ‖w − u‖. So let w lie in span V.

*Constants.* Let a be the largest length of a vector in V and q the number of its elements. For a subset U let P_U be the projection onto span U. Let M₀ ≥ 1 be a bound as in the lemma, with the same K, for all subsets U with span U ≠ span V. Let κ ≥ 1 be such that ‖P_U n‖ ≤ κ max_{u∈U}|uᵀn| for all subsets U and all n. Choose ε₁ > ... > ε_{q+2} > 0 with κε₁ < 1, 8aκε_{j+1} ≤ ε_j and 4κM₀ε_{j+1} ≤ ε_j. Let R₀ = 1 + max((M₀ + a)², 4(K + aM₀)/3)/ε_{q+2}.

*A phase.* Let R = ‖w_s‖ ≥ R₀ and n = w_s/R. The q numbers |vᵀn| miss one of the q + 1 intervals (ε_{j+1}, ε_j]. Let U be the set of all v in V with |vᵀn| ≤ ε_{j+1}. Then span U ≠ span V, since otherwise 1 = ‖P_U n‖ ≤ κε_{j+1} < 1. As long as only steps from U follow, P_U w is a sequence of the same kind, since vᵀP_U w = vᵀw for v in U. So

 ‖w_t‖ ≤ R + M₀, ‖w_t‖² ≤ R² + 2κε_{j+1}RM₀ + M₀² ≤ R² + ε_jR/2 + M₀², ‖w_t − w_s‖ ≤ 2κε_{j+1}R + M₀.

Let v be the first step that is not in U, taken at w_t. Then |vᵀn| > ε_j, and |vᵀ(w_t − w_s)| ≤ ε_jR/4 + aM₀. If vᵀn > ε_j, then vᵀw_t ≥ 3ε_jR/4 − aM₀ > K, which is not allowed. So vᵀw_t ≤ −3ε_jR/4 + aM₀, and

 ‖w_{t+1}‖² ≤ R² + ε_jR/2 + M₀² − 3ε_jR/2 + 2aM₀ + a² = R² − ε_jR + (M₀ + a)² < R².

*Conclusion.* From every time s with ‖w_s‖ ≥ R₀ the norm stays at most ‖w_s‖ + M₀ until it is smaller than ‖w_s‖. Start a new phase at the end of each phase, or, if the norm is then below R₀, at the next time at which it is at least R₀. There it is at most R₀ + a. So ‖w_t‖ ≤ max(‖w₀‖, R₀ + a) + M₀ for all t. ∎

**Lemma, partial steps.** For each v in V collect the numbers λ_t of its steps, and make one full step v whenever the collected sum reaches 1. Keep the rest, which is less than 1. The new sequence ŵ differs from w by at most S = Σ_{v∈V}‖v‖. It makes a full step v only when a partial step along v occurs, so vᵀŵ ≤ K + aS there. The bound for full steps applies to ŵ. ∎

**Theorem 4.** Let y = −z = tAx* − αAk and let I₀ be the set of all i with μ_i = 0. After the spikes at time T₁ only neurons in I₀ spike. So y moves by pieces λAx* with 0 ≤ λ ≤ 1 while time passes, and by steps −αA_i with i in I₀. Between spikes (Ax*)ᵀy = x*ᵀw ≤ ηX. For i in I₀ we have A_iᵀy = w_i, so the product of a step −αA_i with y is −αw_i, which is at most 0 in network I and at most Q_i in network II. The lemma, with K the largest of ηX and the Q_i, bounds ‖y‖ after T₁, starting from ‖y‖ ≤ (2BT₁)^{1/2}. Before T₁ this bound follows from Theorem 2. ∎

**Theorem 5.** A vector x ≥ 0 is a solution if and only if Ax = Ax* and μᵀx = 0, since f(x) − f* = ‖A(x − x*)‖²/2 + μᵀx and both terms are non-negative. So the set of solutions is given by finitely many linear equations and inequalities. By the Hoffman bound [5] there is a constant H, depending on A and μ, such that every x ≥ 0 has at most the distance H(‖Ax − Ax*‖ + μᵀx) to this set. By Theorem 4 the first term is at most C₁/t for x = x(t). By Theorem 3 the second one is at most μᵀαk(T₁)/t. ∎

**Theorem 6.** Let p_ij = Σ_r (1 − g_ij(t − r)) ≥ 0 be the part of the spikes of j that is still on its way to i. Then w = dt − Ck satisfies w_i = v_i − Σ_{j≠i} C_ij p_ij.

*Potentials.* All effects of other neurons lower v_i, so v_i grows at most at the rate d_i, and only neurons in P spike. After the spikes of each moment v_i ≤ 1. In time steps v_i is at most 1 + d_i h ≤ 2 before the spikes, and one spike is enough.

*Number of spikes.* Let neuron i spike N times in a time interval of length u, first at its beginning. Before the first of these spikes v_i ≤ 1 + d_i h, and after the last one v_i ≥ 0. So N ≤ 1 + d_i(u + h). From the start v = 0 we get k_i(t) ≤ d_i t in the same way.

*Spikes on their way.* The number of spikes of j with an age of at most u is at most 1 + d_j(u + h), and 1 − g_ij does not increase with the age. Summation by parts gives p_ij ≤ (1 + d_j h) + d_j τ_ij. So Σ_{j≠i} C_ij p_ij ≤ Q_i.

*The proofs of Theorems 1 to 5* use only three facts on the network. First, w grows linearly with slope d between spikes, with w_i ≤ 1 for all i. In time steps we connect the values of w after the spikes of one step and before the spikes of the next step by a line. There w_i ≤ 1 + d_i h ≤ 2, which gives 2X. Second, w_i ≥ 1 − Q_i just before a spike of i. In time steps we count the spikes of one step one after the other. Then v_i ≥ 1 is the value before the own spike of i, and the spikes counted before are still completely on their way, since g_ij(0) = 0. They are included in p_ij. Third, the bound on the number of spikes. The sum of 1/t over the spikes of i between t₀ and t is at most (1 + d_i h)/t₀ + d_i ln(t/t₀), since at most 1 + d_i h + d_i u of them come within the time u after t₀. ∎

**Theorem 7.** Let q_j be as in the model, X = ‖x*‖₁, w = dt − Ck and y = tAx* − Ak, so that A_iᵀy = w_i + tμ_i.

*The network is well defined.* The potential v_i changes continuously except for the own spikes of i, so v_i ≤ 1, and at one moment a neuron spikes at most once. Since v_i′ ≤ |d_i| + Σ_j |C_ij|q_j, the number of spikes grows at most exponentially with time.

*An identity.* We have v = w + Wq, and between spikes v′ = d − Wq. Hence

 w = v + v′ − d between spikes.

Neuron i spikes when v_i reaches 1 from below, so v_i′ ≥ 0 just before. This gives w_i ≥ 1 − d_i before the spikes of this moment. We count these one after the other, and each of the others lowers w_i by at most max(C_ij, 0). So w_i ≥ 1 − Q_i at each spike of i, now with Q_i = max(d_i, 0) + Σ_{j≠i} max(C_ij, 0). A spike of i is a step −A_i of y, and its product with y is −w_i − tμ_i ≤ Q_i.

*Holding back the input.* While time passes, y moves by Σ x*_i A_i dt over the i with x*_i > 0. For these μ_i = 0, so A_iᵀy = w_i. Let K₀ = 2 + X + max|d_i|. While w_i ≤ K₀, the piece x*_i A_i dt is made at once. While w_i > K₀, it is put into a store of size b_i. A spike of i takes min(b_i, 1) from the store, so that only the step −(1 − min(b_i, 1))A_i is made. As soon as w_i ≤ K₀ again, the store is emptied by steps along A_i. Between spikes w is linear in t, so w_i crosses K₀ only finitely often in a bounded time.

*Size of the store.* Fix a time T and let R ≥ 1 be a bound of ‖y‖ up to T. For x*_i > 0 we have v_i′ = −v_i + w_i + d_i ≥ −v_i − R − |d_i|, and a spike sets v_i to 0. So v_i ≥ −R − |d_i|. While w_i > K₀, v_i′ ≥ −v_i + 2 + X ≥ 1 + X. So the first spike comes after a time of at most ln(1 + R + |d_i|) + 2. The later times between spikes are at most 1/(1 + X), and in each of them less than 1 is added to the store. So b_i ≤ x*_i(ln(1 + R + |d_i|) + 2) + 1.

*The walk.* The vector ŷ = y − Σ b_i A_i makes only partial steps along the finitely many vectors A_i and −A_i. The input for different i over the same time interval is cut into short parts, which are made one after the other. The products of the steps with y are at most max(K₀, Q_i) plus a constant, and the products with ŷ are larger by at most Σ b_i. So they are at most K = c(1 + ln R), where c ≥ 1 does not depend on T. For K ≥ 1 the number M of the lemma for K is at most K times the one for K = 1: divide the walk by K, and the steps λv become the partial steps (λ/K)v. Hence ‖ŷ‖, and with it ‖y‖, is at most c′(1 + ln R) up to T, where c′ does not depend on T. With R the larger of 1 and the maximum of ‖y‖ up to T this gives R ≤ c′(1 + ln R), so R is bounded by a number C₁ that does not depend on T. This is the bound on ‖Ax(t) − Ax*‖ = ‖y‖/t.

*Objective and rates.* If a neuron with μ_i > 0 spikes at time t, then tμ_i ≤ A_iᵀy + Q_i − 1 ≤ C₁ + Q_i. So these neurons stop after a finite time, and μᵀx(t) = O(1/t). With t²D = ‖y‖²/2 + tμᵀk this gives D(t) = O(1/t) for t ≥ 1. Before the first spike x = 0, and k is bounded for t ≤ 1, so D(t) is bounded there. The distance to the solutions follows as in the proof of Theorem 5. ∎

## Simulations

All scripts follow every spike. `sim/gate.py` confirms Theorem 1 for network I in 24 random problems with α = 1 and 0.2, up to t = 4000. At the sampled times t = 10, 100, 1000 and 4000 the error is at most 37 % of the bound. `sim/synapse.py` does the same for network II in 12 problems at t = 10, 100 and 1000. There the error is less than 1 % of the bound, so the constants for network II are far from sharp.

`sim/bounded.py` follows t‖Ax(t) − Ax*‖ in 8 problems for each network up to t = 4000, with α = 2, 1 and 0.3 in network I. The largest value for t > 2000 is at most 2 % above the largest value for t ≤ 2000. The same script follows t‖x(t) − x*‖ for problems with a unique solution. This holds for all 16 problems, and again the largest value for t > 2000 is at most 2 % above the one for t ≤ 2000.

`sim/delays.py` uses time steps with random delays up to 5 and random decay times up to 3 for each pair of neurons, in 12 problems with h·max d_i = 1 and 0.2, up to t = 3000. At the sampled times the formula for w and the bound on p_ij hold in all runs, and the error is at most 5 % of the bound of Theorem 1 and 12 % of the bound of Theorem 2. In 23 of the 24 runs the largest value of t‖x(t) − x*‖ for t > 1500 is at most 4 % above the one for t ≤ 1500. In the remaining run, a problem with a slack of 0.0005, it still grows from 609 to 726 and reaches its largest value, 974, before t = 20000.

`sim/excitation.py` follows network II with excitation from spike to spike in 58 random problems up to t = 300, a third of them with strongly correlated columns and half of them with the columns A_i and −A_i. The identity for w and the bound w_i ≥ 1 − Q_i hold at all spikes. In five problems in which ‖y‖ = t‖Ax(t) − Ax*‖ grows slowly the script goes on up to t = 2400 to 20000. In four of them ‖y‖ becomes constant, at values from 11 to 1132. In the fifth, with X = 528, it still grows at t = 4800, by 25 % during the last doubling of the time after 51 % and 71 % in the two doublings before. In these runs w_i never exceeds K₀ for a neuron with x*_i > 0, so the store stays empty.

`sim/store.py` tests the bound on the store in a separate set of 275 random problems. Their start states are not covered by Theorem 7: strong excitation is already present at the start, and R also bounds the potentials at the start. Here w_i > K₀ occurs in 194 problems, and the store reaches at most 21 % of its bound.

## Scope

- The constants in Theorems 4, 5 and 7 are not explicit. The one in Theorem 4 comes from the lemma and can be very large if vectors in V are nearly opposite to each other.
- In Theorem 3 the time T₁ grows like 1/m₀², so the bound is weak if a dual slack is close to 0. Theorems 1 and 2 do not depend on the slacks.
- The results need λ > 0. In [1] λ = 0, other thresholds, other decay times (there a longer decay also makes the effect of a spike larger) and other start potentials are allowed as well.
- For network III, and for network II in Theorems 1 to 6, C must have no negative entries. Theorem 7 covers exponentially decaying spikes without delays. For networks II and III the threshold, the spike strength and, in network II, the decay time are 1.
- The potentials have no leak. For network I time is continuous and spikes arrive without delay.

## References

[1] P. T. P. Tang, T.-H. Lin, M. Davies. Sparse coding by spiking neural networks: convergence theory and computational results. arXiv:1705.05475

[2] C.-N. Chou, K.-M. Chung, C.-J. Lu. On the algorithmic power of spiking neural networks. ITCS 2019. arXiv:1803.10375

[3] H. D. Block, S. A. Levin. On the boundedness of an iterative procedure for solving a system of linear inequalities. Proceedings of the American Mathematical Society 26, 1970.

[4] T. Harks. A robust perceptron cycling theorem and applications. arXiv:2609.18342

[5] A. J. Hoffman. On approximate solutions of systems of linear inequalities. Journal of Research of the National Bureau of Standards 49, 1952.

[6] X. Du, Z.-Q. K. Tian, S. Li, D. Zhou. A generalized spiking locally competitive algorithm for multiple optimization problems. arXiv:2407.03930

[7] X. Zhang, L. Yu, G. Zheng, Y. C. Eldar. Spiking sparse recovery with non-convex penalties. IEEE Transactions on Signal Processing, 2022. doi:10.1109/TSP.2023.3234460

[8] R. Moreno-Bote, J. Drugowitsch. Causal inference and explaining away in a spiking network. Scientific Reports 5, 17531, 2015. doi:10.1038/srep17531

## Use of AI

The results, proofs and simulations were produced with Claude Opus 5.6.
