# Hop-by-hop routing by road prices with late news: the largest safe price step

Posted 2026-12-23.

## Results

| Setting | Previous best bound | Our bound | Status |
|---|---|---|---|
| Routing by prices in a capacitated network: each road adapts its own price, each node splits its traffic by a logit rule on price plus the values its neighbours report, and these reports travel one hop per round; constant demand W, routes of at most h roads, logit sharpness θ, price step γ per round | Convergence of price updates with delayed news for sources that choose rates on given paths [1, 2]; soft-minimum routing as a convex program [3, 4], where convergence of the combined rate-control and routing protocols is listed as unsolved [4]; stability of local tolls in continuous time with current information, and oscillation for large delays in simulations [5]; link weights for optimal hop-by-hop routing, computed centrally [6]; to our knowledge no bound on the step when the news travels inside the hop-by-hop values | Convergence to the optimum of the entropy-regularized routing problem whenever γθWh² ≤ 1/4 (Theorem 1). The mean free-flow trip time in the limit is within log(Π)/θ of that of the best routing within the capacities ρC_a, if one that uses every allowed route exists and the price cap is large enough; Π is the largest number of routes of a trip | Proof.paper |
| The same rule, necessary step | As above | For every h there is a network whose equilibrium is linearly unstable as soon as γθW > 8 sin²(π/(2h)), and this is at most 2π²/h² (Theorem 2). So a step that keeps every such equilibrium stable is at most of order 1/(θWh²) | Proof.paper |
| Messages between nodes only every m rounds, beside constant background traffic that does not react | As above | Convergence whenever γθWh²m ≤ 1/4, with W the reacting demand only (Theorem 1); for h = 2 and m ≥ 3 steps with γθW(m − 2) > 8 can be unstable (Theorem 3) | Proof.paper |
| Reacting demand, background traffic and capacities that change from round to round, unknown to the nodes | As above | If γθh²mG ≤ 1/8, with G ≥ W a bound on the imbalance of a road in one round, the average excess over the optimum of each single round is at most W log(Π)/θ plus a term of order at most ((constant + total weighted change) / number of rounds)^{1/2} for a fixed step (Theorem 4) | Proof.paper |
| For constant demand, the same rule when each road chooses its own step from the flow it sees, without knowing the total demand | As above | With γ_a = 1/(5θh²mU_a), where U_a follows the largest flow or imbalance seen on road a, the rule converges to the same limit from every start of U (Theorem 5) | Proof.paper |
| For constant demand, price = g times the expected waiting time in a virtual queue of the road | As above | Converges if gθhκτ ≤ 1/5, with τ the largest age (min) of news from h hops away and κ ≥ 1 the largest ratio of possible demand to capacity ρC_a; for m = 1 and every h ≥ 2 a network with κ = 2 is linearly unstable above gθhτ = π² (Corollary of Theorems 2 and 5) | Proof.paper |
| Regions that pass combined road prices up and down a tree, so that all nodes use the prices of one same round; any two regions exchange a message in one round, whatever the distance | As above; to our knowledge no bound for prices combined over nested regions | Same limit whenever γθWh(2⌈log_q h⌉ + 1/2) < 1, with at most q parts per region (Theorem 6), against at most order 1/(θWh²) hop by hop; an instability threshold for prices of one common age A; a bound on the average excess when demand and capacities change (Theorem 7). In the network of Theorem 2 with q = 4 the threshold is about half the hop-by-hop one for h = 4, 1.1 times as high for h = 16 and 3.1 times higher for h = 64 | Proof.paper |
| Every routing rule, also randomized and with unlimited messages, when news travels one road per round; one origin and destination, changing capacities | To our knowledge no bound of this kind | On a network of two routes of h roads, every rule loses at least (h − 1)/4 times the total weighted change of the capacities on some sequence, and one rule never loses more than h − 1 times it; regions lose at most 2⌈log₂ h⌉ + 2 times it, which is less on that sequence for all h ≥ 66 (Theorem 8) | Proof.paper |

In words: road prices and local splits reach a routing that is near-optimal in free-flow time, even though every node works with old numbers, if prices move slowly
enough. The guaranteed step shrinks with the square of the route length and inversely with the time between messages, and it grows
when fewer vehicles react. On long routes, combining prices over regions keeps the news fresher than passing it from node to node, provided that messages between regions do not take longer with the distance.

## Model

A directed graph has roads a with free-flow time c_a > 0 and capacity C_a. For each destination b there is a fixed acyclic set of allowed next roads,
each of which leads on to b. No allowed route has more than h roads. The reacting demand from v to b is constant, w_{b,v} ≥ 0 per minute, with sum W. Road a also carries
a constant background flow B_a ≥ 0 that does not react. With 0 < ρ ≤ 1 let R_a = ρC_a − B_a, of any sign.

Time runs in rounds k = 0, 1, .... Flow is fluid and crosses its route within the round; F_a(k) is the planned inflow of reacting traffic into road a,
so hold-ups further up are not modelled. The node at the start of road a keeps its price λ_a, with a cap Λ > 0:

    λ_a(k+1) = λ_a(k) + γ_a (F_a(k) − R_a), cut to [0, Λ],    λ(0) = 0,    γ_a > 0,    γ = max γ_a.                      (1)

The value of node v for destination b computed in round k is

    V_k(v) = −(1/θ) log Σ_a exp(−θ y_a),    y_a = c_a + λ_a(k) + V_τ(head of a),    V_k(b) = 0,

and v splits its traffic to b with weights exp(−θ y_a). Here τ < k is the round whose value has reached v. **Messages every m rounds:** in the rounds nm, ..., nm + m − 1 a node uses
the values its neighbours computed in round nm − 1. For m = 1 the price of a road j hops further on is j rounds old. Before round 0 all values are those of λ = 0, which the map gives.

Write F(λ) for the flow if all nodes used the same prices λ, Φ(λ) = Σ w_{b,v} V(v) for the consistent values, g(λ) = Φ(λ) − Σ R_a λ_a, L = θhW, |·| for the Euclidean norm, and H(x) ≤ W log Π for the entropy of a route flow x
(demand-weighted entropy of the route choice). Φ is concave with gradient F.

## Theorem 1 (safe step)

*If γθWh²m ≤ 1/4, the flow F(k) converges to F\*, the road flow of the unique minimizer x\* of*

    cost(x) − H(x)/θ + Λ Σ_a (x_a − R_a)⁺        *over all route flows x of the reacting demand. So*

    cost(F\*) + Λ Σ_a (F\*_a − R_a)⁺ ≤ min_x [ cost(x) + Λ Σ_a (x_a − R_a)⁺ ] + W log(Π)/θ.

*Here cost(x) = Σ c_a x_a is the free-flow cost.* If there is no background traffic and some route flow that is positive on every allowed route meets the capacities ρC_a, then for Λ large enough the limit respects the capacities ρC_a and its mean free-flow trip time is within log(Π)/θ of the best such flow.

### Proof

For equal steps γ_a = γ; the general case follows at the end. Put κ₁ = γθWh²m, s(k) = λ(k+1) − λ(k), and e(k) = F(k) − F(λ(k)).

**1. Objective.** For a fixed x the maximum of Σ λ_a(x_a − R_a) over the box [0, Λ] is Λ Σ (x_a − R_a)⁺. By the minimax theorem max g over the box equals the minimum in the theorem. The objective is strictly convex in the route flows, so x\* is unique.

**2. Price moves.** No vehicle uses a road twice, so 0 ≤ F_a ≤ W. If R_a ≥ W the price stays 0. If R_a < 0 it rises by at least γ|R_a| per round until it stays at Λ. Otherwise |F_a − R_a| ≤ W. So after finitely many rounds |s_a(k)| ≤ γW for
all roads. The earlier rounds add a finite constant to the sums in step 7; from here on they are left out.

**3. Late news is a node cost.** Let P be the law of a vehicle's route in round k. The splits along a route v_0, a_0, v_1, a_1, ... multiply, and the values telescope:

    log P(route) = −θ [ Σ_j (c + λ(k))_{a_j} + Z − V_k(v_0) ],    Z = Σ over the interior nodes v of ζ(v),    ζ(v) = V_τ(v) − V_k(v).

So P is the exact route logit for the prices λ(k) and extra node costs ζ.

**4. Size of ζ.** The soft minimum is concave and its gradient is the split. Applied repeatedly along the route this gives

    E_M[ Σ_j (λ_{a_j}(t′_j) − λ_{a_j}(t_j)) ] ≥ V_τ(v) − V_k(v) ≥ E_{M′}[ the same sum ].

Here t_0 = k and t_{j+1} is the round whose value is used in round t_j; t′ is built in the same way from t′_0 = τ; and M, M′ are the laws of the route from v with the splits of the rounds t_j and t′_j. For k = nm + r these rounds are k, nm − 1, (n − 1)m − 1, ... and
nm − 1, (n − 1)m − 1, .... So the windows from t′_j to t_j do not overlap, each has at most m rounds, and all lie in the last hm rounds. Hence |ζ(v)| ≤ hmγW and |Z| ≤ h²mγW. Also log M telescopes to −θ[Σ (c + λ(t_j))_{a_j} − V_k(v)], and likewise for M′.
Compared with P from v, the prices contribute at most Σ_j (j + 1)mγW ≤ h²mγW, Z at most h²mγW, and the value at most hmγW. So M, M′ ≤ e^{3κ₁} P, and

    |ζ(v)| ≤ e^{3κ₁} Σ_j E_P[ Σ_{i in window j} |s_{a_j}(k − i)| given that the vehicle is at v ].

**5. Second moment.** Fix i, and with it j. Along a route the sum over its at most h nodes has a second moment of at most h times the sum of the second moments, and E[E[u|v]²] ≤ E[u²]. Different nodes of a route have different j-th next roads, so summed over all trips this is at most h Σ_a F_a(k) s_a(k − i)² ≤ hW|s(k − i)|².
By Minkowski's inequality

    (Σ w E_P[Z²])^{1/2} ≤ e^{3κ₁} (hW)^{1/2} Σ_{i=1..hm} |s(k − i)|.

**6. Error.** Move the node costs from 0 to ζ as tζ, 0 ≤ t ≤ 1. The route law P_t stays below e^{2κ₁} P. For a vector d on the roads let d(X) be its sum over the route X. Then d·F changes at the rate −θ Σ w Cov_t(d(X), Z), and Σ w E_t[d(X)²] ≤ h Σ_a (flow on a) d_a² ≤ hW|d|². By the Cauchy-Schwarz inequality

    |e(k)| ≤ L e^{4κ₁} Σ_{i=1..hm} |s(k − i)|.                                                                  (2)

The same estimate for the Hessian gives −d·∇²Φ·d = θ Σ w Var(d(X)) ≤ L|d|².                                   (3)

**7. Ascent.** (1) is a projected step along ∇g(λ(k)) + e(k), so (∇g + e)·s ≥ |s|²/γ. With (3), (2) and 2uv ≤ u² + v²,

    g(λ(k+1)) − g(λ(k)) ≥ (1/γ − L/2)|s(k)|² − (L e^{4κ₁}/2) Σ_{i=1..hm} (|s(k)|² + |s(k − i)|²).

Summed over k, each |s(k)|² has a factor of at least 1/γ − L/2 − L h m e^{4κ₁}. It is positive if κ₁(1/2 + e^{4κ₁}) < 1, and at κ₁ = 1/4 the left side is below 0.81. As g is bounded on the box, Σ|s(k)|² is finite. So s(k) → 0 and e(k) → 0, and every limit point of λ(k) is a fixed point of the
projected gradient step, that is, a maximizer of g. All maximizers have the flow F\*. By continuity F(k) → F\*. The inequality follows from cost(F\*) − H(x\*)/θ + ... ≤ cost(x) − H(x)/θ + ... and 0 ≤ H ≤ W log Π.

**Different steps.** Put λ_a = γ_a^{1/2} z_a. Then (1) is a step of length 1 in z, and (2) and (3) hold with L replaced by γL, since each squared price carries a factor γ_a ≤ γ. ∎

## Theorem 2 (the step must shrink like 1/h²)

*Take m = 1, one origin with demand W, a route A of h priced roads with R_a = W/2 each, and a route B of one road that is never priced, with A shorter by D > 0 (and hΛ > D). With one step γ on all roads the equilibrium with prices D/h on A is linearly unstable if γθW > 8 sin²(π/(2h)), and if γθW is smaller,
small disturbances of the flow decay geometrically.*

*Proof.* Let y(k) be the flow on A minus W/2. Every price on A moves by γy(k), and the origin sees the price of the j-th road, j = 0, ..., h − 1, with a delay of j rounds. The logit split has slope −θW/4 at 1/2. With κ = γθW/4 the linearization is
y(k+1) = y(k) − κ Σ_{j<h} y(k − j), so its modes satisfy z − 1 = −κ Σ_{j<h} z^{−j}. Multiplied by 1 − 1/z this is z + 1/z − 2 = −κ(1 − z^{−h}). On |z| = 1 the left side is real, so z^h = ±1. The value +1 forces z = 1, which does not solve the first equation.
So z^h = −1, z = e^{iω} with ω an odd multiple of π/h, and 2 sin²(ω/2) = κ. The smallest such κ is 2 sin²(π/(2h)). For small κ > 0 all modes lie inside the unit circle, one near 1 − κh and the others near 0. At a crossing z′/z = 2/(κh − 2i sin ω) has a positive real part, so modes only move outwards.
Hence all modes are inside below the threshold, and at least one is outside above it. ∎

The statement concerns small disturbances of the equilibrium. In the computed runs of `sim/` for h = 1, 2, 3, 5, 8, 12 and m = 1 the flow swings by 66% to 73% of the demand at a step 20% above the threshold.

## Theorem 3 (the step must shrink like 1/m)

*Take one origin with demand W and two alternatives, one of them shorter by D with 0 < D < Λ and with one priced road, at its second hop, with R = W/2; all other roads have R_a ≥ W and so are never priced. The equilibrium price is D. With messages every m ≥ 3 rounds the equilibrium is linearly unstable if γθW(m − 2) > 8.*

*Proof.* Let u_n be the deviation of the price that the origin uses in block n, the rounds nm, ..., nm + m − 1. The flow deviates by −(θW/4)u_n in that block. The value computed in round (n+1)m − 1 contains the price moves of the rounds nm − 1, ..., (n+1)m − 2, the first of which belongs to block n − 1. With κ = γθW/4 this gives
u_{n+1} = u_n − κ((m − 1)u_n + u_{n−1}), so z² − (1 − κ(m − 1))z + κ = 0. At z = −1 the left side is 2 − κ(m − 2). If it is negative, there is a real root below −1. ∎

## Theorem 4 (slowly changing demand)

*Setting.* Now the demand w(k), with sum at most W, and R(k) may change from round to round, and nodes don't know the changes. All roads have the same step γ. A road is active unless R_a(k) is at least the demand sum of round k in every round; there are n active roads, and |F_a(k) − R_a(k)| ≤ G on them, with G ≥ W. Overload is counted in every round:

    excess(k) = cost(F(k)) + Λ Σ_a (F_a(k) − R_a(k))⁺ − OPT(k) ≥ 0,    OPT(k) = min_x [ cost(x) + Λ Σ_a (x_a − R_a(k))⁺ ] over the route flows x of round k.

Let g_k be g with the demand and R of round k, V̂ a bound on |V(v)| over all prices in the box, and

    Var = Σ_{k=0..K−2} [ V̂ Σ_{b,v} |w_{b,v}(k+1) − w_{b,v}(k)| + Λ Σ_a |R_a(k+1) − R_a(k)| ],    D = max g_{K−1} − g_0(0).

*If γθh²mG ≤ 1/8, then for every K ≥ 1*

    average of excess(k) over k < K  ≤  W log(Π)/θ + ( √n (Λ + γG) + 1/(4θ) ) ( 1.4 (D + Var) / (γK) )^{1/2}.

*Proof.* **a. One round.** By step 3 above the route law of round k minimizes, for each trip, the expected c + λ(k) + node costs ζ minus entropy/θ. Comparing it with any route flow x of the same demand gives, with Ẑ the largest |Z|,
cost(F) + λ·(F − R) ≤ OPT(k) + W log(Π)/θ + 2WẐ, since λ_a(x_a − R_a) ≤ Λ(x_a − R_a)⁺. So excess(k) ≤ W log(Π)/θ + 2WẐ + Σ_a q_a with q_a = Λ(F_a − R_a)⁺ − λ_a(F_a − R_a).
If F_a > R_a, then q_a = (Λ − λ_a)(F_a − R_a): either |s_a| = γ(F_a − R_a) and q_a ≤ Λ|s_a|/γ, or the price is cut at Λ, |s_a| = Λ − λ_a and q_a ≤ G|s_a|. If F_a < R_a, then q_a = λ_a(R_a − F_a), with the same two bounds, the price being cut at 0. On inactive roads q_a = 0.
Hence Σ q_a ≤ (Λ/γ + G)√n |s(k)|. By step 4, Ẑ ≤ h Σ_{i=1..hm} |s(k − i)|.

**b. The steps are small on average.** Within a round demand and R are fixed, so steps 3 to 7 apply to g_k, where price moves are now at most γG and κ₁ is replaced by κ₂ = γθh²mG ≤ 1/8. From g_k to g_{k+1} at the prices λ(k+1) at most the k-th term of Var is lost. Summed over k,
(1/γ)(1 − κ₂(1/2 + e^{4κ₂})) Σ|s(k)|² ≤ D + Var, and the bracket is at least 0.73. So Σ|s(k)|² ≤ 1.4γ(D + Var).

**c.** Let S = (1.4γ(D + Var)/K)^{1/2}. By the Cauchy-Schwarz inequality the average of |s(k)| is at most S and that of Ẑ at most h²mS, and 2Wh²m ≤ 1/(4θγ). Part a now gives the bound. ∎

This is an upper bound on the order; the constant is a worst case and large for big networks. If demand and R are constant, the second term vanishes as K grows.

## Theorem 5 (each road chooses its own step)

*Setting of Theorem 1, except for the steps.* With a constant c = 1/5 let

    γ_a(k) = c / (θh²m U_a(k)).

*U_a(0) > 0 is arbitrary, for example ρC_a. In round k the node at the start of road a sees the total flow T_a = F_a(k) + B_a and forms M_a = max(T_a, |T_a − ρC_a|). If M_a exceeds U_a, it first sets U_a to 2M_a; then it changes the price. So it needs upper bounds on h and m, the common θ and Λ, its own ρC_a and its own flow, but
not the demand W or anything about other roads.*

*Then F(k) converges to the same F\* as in Theorem 1. U_a changes at most 1 + log₂ max(1, sup M_a/U_a(0)) times.*

*Proof.* M_a is bounded and each change at least doubles U_a, so U is constant from some round on. From then on F_a(k) ≤ U_a and |F_a(k) − R_a| ≤ U_a. The earlier rounds add a finite constant. Write |d|_U² = Σ U_a d_a².

**a.** Now θ|s_a(k)| ≤ θγ_aU_a = c/(h²m) for every road. This takes the place of θγW in steps 3 and 4 of Theorem 1, so M, M′ ≤ e^{3c}P, and P_t ≤ e^{2c}P in step 6.

**b.** In step 5 the bound h Σ F_a(k) s_a(k − i)² ≤ h|s(k − i)|_U² gives (Σ w E_P[Z²])^{1/2} ≤ e^{3c} h^{1/2} Σ_{i=1..hm} |s(k − i)|_U. In step 6 the flow of P_t on road a is at most e^{2c}F_a(k) ≤ e^{2c}U_a, so

    |d·e(k)| ≤ θh e^{5c} |d|_U Σ_{i=1..hm} |s(k − i)|_U.

**c.** The flow for the consistent prices λ(k) is at most e^{2c}U_a on road a, and at most e^{4c}U_a on the way from λ(k) to λ(k+1), where the cost of a route changes by at most c/(θhm). So g(λ(k+1)) ≥ g(λ(k)) + ∇g·s − (θh e^{4c}/2)|s(k)|_U².

**d.** Road by road, the projected step gives (∇g + e)·s ≥ Σ s_a²/γ_a = (θh²m/c)|s|_U². Summed over k as in step 7, |s(k)|_U² has a factor of at least (θh²m/c)(1 − c(e^{4c}/2 + e^{5c})), and c(e^{4c}/2 + e^{5c}) < 0.77 at c = 1/5. The end is that of Theorem 1. ∎

Compared with Theorem 1, W is replaced by at most the larger of U_a(0) and twice the largest total flow (background included) or imbalance that the road itself has seen, so demand that does not use the road does not slow it down. The own step is not always the larger one: if nearly all demand enters one road in the first round, U_a stays near 2W.
In `sim/check_own_step.py` one example network comes within 1% of the limit after 1441 rounds with own steps, for any number of copies of the network side by side, since the copies share no road. With the step of Theorem 1, which depends on the total demand of all copies, it takes 1143, 4569 and 18272 rounds for 1, 4 and 16 copies.
In the network of Theorem 2 with equal U_a(0) ≤ 2W on route A, for m = 1 and without background traffic, a constant c > 4π² makes the equilibrium unstable, so the order 1/h² is needed here as well.

## Corollary (price = expected waiting time)

*Setting of Theorem 5. Let the price of road a be g > 0 times the waiting time in a virtual queue that is served at ρC_a and never longer than Λ/g: with a price round every T min and flows in vehicles per min, γ_a = gT/(ρC_a). Put*

    τ = h·m·T,    κ = max(1, max_a (W + B_a)/(ρC_a)).

*τ is the largest age, in min, of news that has crossed h hops.*

1. *If gθhκτ ≤ 1/5, then F(k) converges to the same F\* as in Theorem 1.*
2. *If B = 0, some route flow that is positive on every allowed route meets the capacities ρC_a, θ = 1/(5ghκτ) and Λ is large enough, then the mean free-flow trip time in the limit is within 5ghκτ log(Π) min of that of the best routing within the capacities ρC_a.*
3. *For m = 1 and every h ≥ 2 there is a network with κ = 2 whose equilibrium is linearly unstable if gθhτ > π².*

*Proof.* 1. In every round T_a ≤ κρC_a and |T_a − ρC_a| ≤ κρC_a. So with the fixed values U_a = κρC_a the proof of Theorem 5 applies from the first round on. The steps are γ_a = c′/(θh²mU_a) with c′ = gTκθh²m = gθhκτ, the same for all roads. That proof uses c only through e^{3c}, e^{2c}, e^{4c}, e^{5c} and the condition c(e^{4c}/2 + e^{5c}) < 1, whose left side increases in c, so it holds for every c′ ≤ 1/5.
2. This is Theorem 1 with log(Π)/θ; κ does not depend on θ, T or Λ, so θ can be chosen first and Λ after it.
3. Take the network of Theorem 2 with ρC_a = W/2 and no background on route A, a road with ρC ≥ W as route B, and Λ > D/h. Then γθW = 2gθT, and instability starts at gθT = 4 sin²(π/(2h)) ≤ π²/h². Since τ = hT, this is reached if gθhτ > π². ∎

So the step and the number of roads drop out, and for given g, h and κ only the age of the news counts: news that is twice as fast allows drivers to react twice as sharply. The condition compares the drivers' reaction with the age of the news, and the bound in 2 is one on the order; its constant is large.

## Regional tables

So far each node knew only its neighbours' values, and the price of a road j hops away was j rounds old. Now regions pass on combined prices, so that all nodes decide on the prices of one same round.

*Regions.* Fix a destination b. The rank of a node is the largest number of roads on an allowed route from it to b. It lies between 1 and h for the nodes other than b that have an allowed route, and it falls along every allowed road. For q ≥ 2 split the ranks 1, ..., h into at most q intervals, each of these again, and so on, evenly, until every interval
is a single rank. This tree has depth ℓ = ⌈log_q h⌉. The region of an interval I is the set of nodes with rank in I. An allowed route visits the nodes of a region in one stretch, if at all.

*Tables.* An entry of a region is a node of it where trips can start in some round or that an allowed road from outside leads to. An exit is a node outside that an allowed road from inside leads to; b counts as an exit. The table of a region gives for an entry p and an exit x

    M_I(p, x) = −(1/θ) log Σ exp(−θ Σ_a (c_a + λ_a)),

where the sum is over the allowed routes from p to x that have all nodes except x in I, and is +∞ if there is none. A region of a single rank reads its table from its nodes' own roads.

*One pass.* (up) A region gets the tables of its parts and combines them, from low rank to high, by sums and soft minima. (down) From the values V of its own exits, a region computes with the tables of its parts the values V of all their exits and sends them on. The whole tree starts from V(b) = 0. Parts that are single ranks at a smaller depth wait, so that all of them act in the same round, and all destinations use the same ranks 1, ..., h. After ℓ messages up and ℓ messages down every node has the values
V of the ends of its roads. A new pass starts in every round, and a message takes one round.

*Splits.* In round k all nodes use the prices and values of the pass that started in round k − A: node v gives road a the weight exp(−θ(c_a + λ_a(k − A) + V(head of a))), also with its own prices from round k − A. So A = 2ℓ = 2⌈log_q h⌉. A message sent in round k can be used from round k + 1 on. If messages leave only in every m-th round, for all regions together, a node uses the newest pass that has reached it, and its age d_k varies from round to round and is at most A = 2ℓm. Before round 0 all prices are 0, and the nodes start with the values for these prices.
The prices are updated by (1) as before. This assumes that the regions can exchange a message in one round whatever their distance, for example over the internet, that a region at depth j keeps the tables of its parts for 2j rounds, and that nodes keep their prices of the last A rounds. The regions are sets of ranks, not areas on a map, and each destination has its own.

## Theorem 6 (safe step with regional tables)

*Let all nodes use, in each round k, the consistent splits for the prices λ(k − d_k) of one common round, with 0 ≤ d_k ≤ A.*

1. *If γθWh(A + 1/2) < 1, then F(k) converges to the same F\* as in Theorem 1. With regional tables and a message in every round, γθWh(2⌈log_q h⌉ + 1/2) < 1 is enough.*
2. *If d_k = A in every round, the equilibrium of the network of Theorem 2 is linearly unstable as soon as γθWh > 8 sin(π/(4A + 2)), and this is at most 4π/(2A + 1). Below this value small disturbances of the flow decay geometrically.*

*Proof.* **Tables.** An allowed route from an entry of I to an exit of I splits in exactly one way into its stretches in the parts of I, and each stretch starts at an entry of its part and ends at an exit of it. The terms exp(−θ·) multiply along the stretches and add over the routes. So the way up gives exactly M_I, and the way down gives
exactly V(v) = −(1/θ) log Σ exp(−θ·), the sum over all allowed routes from v to b, at the prices of the round in which the pass started. Every exit of a part of I is a node of another part of I or an exit of I, so its value is known when it is needed.

**1.** All nodes use the same prices, so F(k) = F(λ(k − d_k)) for the flow F(λ) of Theorem 1. By (3) the map F has Lipschitz constant L = θhW, so e(k) = F(k) − F(λ(k)) satisfies

    |e(k)| ≤ L Σ_{i=1..A} |s(k − i)|.

As in step 7 of the proof of Theorem 1, g(λ(k+1)) − g(λ(k)) ≥ (1/γ − L/2)|s(k)|² − (L/2) Σ_{i=1..A} (|s(k)|² + |s(k − i)|²). Summed over k, each |s(k)|² has a factor of at least 1/γ − L(A + 1/2) > 0. The end of that proof applies word for word, and different steps are treated as there.

**2.** Let y(k) be the flow on the first of the two routes minus W/2 and κ = γθWh/4. Each of the h prices moves by γy(k), and the origin sees all of them A rounds late, so y(k+1) = y(k) − κ·y(k − A) and the modes satisfy z^A(z − 1) = −κ. On z = e^{iω} this means 2|sin(ω/2)| = κ and, for 0 < ω ≤ π, (2A + 1)ω = π plus a multiple of 4π.
The smallest such κ is 2 sin(π/(4A + 2)). For small κ > 0 all modes lie inside the unit circle, one near 1 − κ and the others near 0. At a crossing the derivative z′ of z in κ satisfies Re(z′/z) = (2A + 1)(1 − cos ω)/(κ|(A + 1)z − A|²) > 0, so modes only move outwards. ∎

## Theorem 7 (changing demand with regional tables)

*Setting of Theorem 4, with the splits of Theorem 6. If γθWh(A + 1/2) ≤ 1/2, then for every K ≥ 1*

    average of excess(k) over k < K  ≤  W log(Π)/θ + ( √n (Λ + γG) + 1/θ ) ( 2 (D + Var) / (γK) )^{1/2}.

*Proof.* Put λ′ = λ(k − d_k). The route law of round k minimizes, for each trip, the expected c + λ′ minus entropy/θ. So for every route flow x of the same demand cost(F) + λ′·F ≤ cost(x) + λ′·x + W log(Π)/θ. Replacing λ′ by λ(k) changes the two sides by at most 2Wh max_a |λ′_a − λ_a(k)| together, and as in part a of the proof of Theorem 4,

    excess(k) ≤ W log(Π)/θ + 2Wh Σ_{i=1..A} |s(k − i)| + √n (Λ/γ + G)|s(k)|.

Part 1 of Theorem 6, applied to g_k as in part b there, gives (1/γ − L(A + 1/2)) Σ|s(k)|² ≤ D + Var, and the bracket is at least 1/(2γ). So the average of |s(k)| is at most S = (2γ(D + Var)/K)^{1/2}. With 2WhA ≤ 1/(θγ) the claim follows. ∎

*What the regions give.* For fixed q and routes of h roads the guaranteed safe step is of order 1/(θWh log h). With hop-by-hop news no guarantee for all networks can exceed order 1/(θWh²) (Theorem 2).
The advantage grows with the length of the routes and is absent on short ones: in the network of Theorem 2, with q = 4 and equal rounds, the instability threshold with regions is about half the one hop by hop for h = 4, about the same for h = 16, 3.1 times higher for h = 64 and more than 9.5 times higher for h = 256.
The gain comes only from messages that reach any distance in one round. If a message needed one round per road, A would be at least of order h, and the regions would gain nothing.
If every node could send its prices to every other node in one round, this would give A = 1, but each node would then receive the prices of the whole network. The regions stand between the two. When a node may receive at most q messages per round, on a schedule fixed in advance, news from at most (q + 1)^a nodes reaches it within a rounds,
so no such scheme brings the prices of h successive nodes to the origin with an age below log h / log(q + 1), and the age 2⌈log_q h⌉ has the best possible order for fixed q.
A table has one number per entry and exit, for each destination. Where every rank has few nodes and few roads skip ranks it is small; in general it can have more numbers than the network has roads, so the regions save time and messages per node, not always work.

## Any rule with hop-by-hop news against regions

Theorems 1 to 7 are about price rules. In this section the total loss is compared for every rule, and only the age of the news matters.

*Setting.* One origin s with constant demand W and one destination. Only the R_a(k) change, with R_a(k) ≥ 0, and the node at the start of road a sees R_a(k) in round k. As in Theorem 4, excess(k) = cost(F(k)) + Λ Σ_a (F_a(k) − R_a(k))⁺ − OPT(k) ≥ 0, and Var = Λ Σ_a Σ_{k≥1} |R_a(k) − R_a(k − 1)|. All nodes know the values R(0) from the start, and R(j) = R(0) for j < 0.
*Hop-by-hop news* means that in round k a node knows, about a road whose start is j hops away from it, only R(0) and the values up to round k − j. News may cross a road in both directions. Message lengths, memory, computation and random choices are not limited, and the rule may know the network, W and Λ.

*Regions on a series-parallel network.* A series-parallel network is built from single roads by series and parallel composition. Let it have n roads and let d be the largest number of nested compositions, alternately series and parallel, around one road. Order the regions as a binary tree: every road is a region, and the parts of each composition are merged in pairs, in their order, along an alphabetic code tree
weighted by numbers of roads. A region I keeps one curve, f_I(y): the least cost plus Λ times overload of sending y through it. For a road f_a(y) = c_a y + Λ(y − R_a)⁺; in series f = f_1 + f_2, in parallel f(y) = min { f_1(u) + f_2(y − u) : 0 ≤ u ≤ y }. Curves go up the tree. On the way down each region is told its flow and divides it among its two parts in the best way,
with the curves of the same pass, which it has kept. Each message goes one level per round, whatever the distance, a new pass starts in every round, and every node splits by the flows of the pass that started A rounds ago.

## Theorem 8 (loss and age of the news)

1. *(Hop by hop, every rule.) For all h ≥ 2, W, Λ > 0 and N ≥ 1 there are a series-parallel network of two disjoint routes of h roads each and, for every rule with hop-by-hop news, a sequence R of (N + 1)(h − 1) rounds with*

       expected total excess ≥ N(h − 1)WΛ/4    *and*    Var ≤ NWΛ,    *so*    expected total excess ≥ ((h − 1)/4) · Var.

   *On this network the rule that splits by R(k − h + 1) uses hop-by-hop news only and has total excess ≤ (h − 1) · Var for every R, so the order is right up to a factor of 4.*

2. *(Regions.) On every series-parallel network the regions give, for every sequence R, total excess ≤ A · Var with A ≤ 2(log₂ n + 2d). On the network of part 1, A = 2⌈log₂ h⌉ + 2.*
3. *(Rounded curves.) Let S ≥ 1 be an integer, and let each road first replace its curve by the linear interpolation between the points 0, W/S, 2W/S, ..., W. Then every message up the tree has S + 1 numbers, and total excess ≤ A · Var + MΛW/(4S), where M counts the pairs of a road and a round in which R_a < W is not a multiple of W/S. On the sequence of part 1, M = 0 already for S = 1.*

*So on the sequence of part 1 the regions lose at most a fraction 4A/(h − 1) = O(log h / h) of the expected loss of the rule with hop-by-hop news.*

*Proof.* **1.** Route A is shorter than route B by Λ/2. All R_a are W except that of the last road z of A. The rounds are cut into epochs 0, ..., N of h − 1 rounds; in epoch n, R_z = W·S_n with S_0 = 1 and independent fair coins S_1, ..., S_N ∈ {0, 1}. The start of z is h − 1 hops from s along A and h + 1 hops the other way round. So in every round of an epoch n ≥ 1 the origin knows
only S_0, ..., S_{n−1}, which are independent of S_n. No other node has a choice, and the origin sees no flow but its own. Let x be the flow it sends into A. If S_n = 1 all of W fits on A and the excess is (W − x)Λ/2. If S_n = 0 the best is to send everything to B, and the excess is xΛ − xΛ/2 = xΛ/2. Given what the origin knows, the mean is WΛ/4 whatever x is.
Summed over the N(h − 1) rounds of the epochs 1, ..., N the mean over the coins and the rule is N(h − 1)WΛ/4, so some sequence reaches it. Every sequence has at most N changes, each of WΛ. The origin is at most h − 1 hops from the start of every road, so it knows all of R(k − h + 1); the loss step of part 2 with h − 1 in place of A gives the upper bound.

**2.** *Exactness.* The curves are convex and the recursions are the definition of the least cost of a composition, so the root knows the least cost for W and the way down gives an optimal flow for the values R′ = R(k − A). So F(k) minimizes cost + ΛΣ(F_a − R′_a)⁺.
*Loss.* Let F° be optimal for R = R(k). Going over from R′ to R changes the total of F(k) minus the total of F° by the sum over a of φ_a(F_a(k)) − φ_a(F°_a), where φ_a(y) = Λ(y − R_a)⁺ − Λ(y − R′_a)⁺. The values of φ_a lie in an interval of length Λ|R_a − R′_a|, and for R′ the difference is at most 0. So
excess(k) ≤ Λ Σ_a |R_a(k) − R_a(k − A)| ≤ Λ Σ_a Σ_{i=0..A−1} |R_a(k − i) − R_a(k − i − 1)|, and summed over k each change counts at most A times.
*Age.* An alphabetic code gives a part with w of the w′ roads of its composition a depth of at most ⌈log₂(w′/w)⌉ + 1 < log₂(w′/w) + 2, in the given order. Along the at most d compositions around a road the logarithms telescope to at most log₂ n. So the tree has height at most log₂ n + 2d, and A is twice the height. In part 1 a balanced tree over the h roads of each route has height ⌈log₂ h⌉, and one more level joins the routes.

**3.** The interpolated curve is convex, equals the old one except on the interval with the kink, and is above it by at most ΛW/(4S); it equals the old one everywhere on [0, W] if R_a ≥ W or R_a is a grid point. Sums of convex functions that are linear between the grid points are of the same kind, and so is their minimum in the parallel rule. So S + 1 numbers are enough. The flow F(k) minimizes the interpolated total for R′, so its true total for R′ is above the least one by at most ΛW/(4S) for each road with a kink between grid points.
With this number in place of 0, the loss step of part 2 gives the claim. ∎

*Scope.* The gain comes only from the age of the news: a region is assumed to reach its parts and its parent in one round, whatever the distance. If a message needed one round per road, the regions would not be faster in order. If every node could send to every other node in one round, sending all R_a everywhere would give an age of 1, and one centre that hears all roads an age of 2; with regions, no region receives more than three messages per round.
The lower bound of part 1 exceeds the upper bound of part 2 for all h ≥ 66; the news of the regions is younger than the hop-by-hop news, A < h − 1, from h = 12 on. The comparison is for the sequence of part 1: if the capacities change completely in every round, no news is of use to either side. On other networks regions can have older news than hop-by-hop messages, for example with many nested compositions. Part 2 is for one origin and one destination on series-parallel networks, which general road networks are not.

## Scope

- Theorems 1 to 3 and 5 and the Corollary: constant demand and background traffic. Theorem 6: constant demand and background traffic. Theorems 4, 7 and 8: changes from round to round, not within a round, and the bounds say something only when the change per round is small. All: fluid; flow crosses its route within a round; planned inflow, no hold-ups; fixed acyclic next roads.
- The constants 1/4 and 2π² differ by a factor of about 80. No condition in terms of h, W and θ alone can allow more than γθW = 8 sin²(π/(2h)), which is 0.54 for h = 6, by the network of Theorem 2. Many networks tolerate more: in `sim/local_limit.py`, on 30 random layered networks (seed 1) with h from 2 to 6, the computed limit of local stability for m = 1 is at least 1.4, with medians between 2.1 and 3.0 for each h. For linear stability of the equilibrium the order in h is matched for m = 1 and the order in m for h = 2; the product h²m is not shown to be necessary for both large.
- The limit is in terms of free-flow time. Queues on the way to the limit are not bounded here, and Theorem 4 prices overload at Λ per vehicle instead of turning it into waiting time.
- The method, dual ascent with delayed gradients, is standard [1, 2, 7]. The new parts, to our knowledge, are steps 3 to 6 of the proof of Theorem 1, which treat news that travels inside the values, and instability thresholds of matching order in h (m = 1) and in m (h = 2).
- Not formalized in Lean.

## Files

- `sim/check_step.py`: error bound (2), convergence at the step 1/4 to the capped optimum with background traffic (against a linear program), and the thresholds of Theorems 2 and 3, on random layered networks.
- `sim/check_changing.py`: Theorem 4 with periodically changing demand and capacities, against the linear-programming optimum.
- `sim/check_own_step.py`: Theorem 5, its error bound, and rounds to the limit for copies of a network.
- `sim/check_regions.py`: Theorems 6 and 7. Tables passed up and down the regions against direct values, convergence to the capped optimum, the instability threshold, and the average excess against a linear program.
- `sim/check_any_rule.py`: Theorem 8. Curves passed up and down on random series-parallel networks against a linear program, and the network of part 1 with six hop-by-hop rules.
- `sim/check_waiting.py`: the Corollary, convergence at gθhκτ = 1/5 on random networks and the swings of the network of Theorem 2 just below and above the threshold.
- `sim/local_limit.py 1 30` (seed, number of networks): limit of local stability on random networks, from the eigenvalues of the delayed linear system.

## References

1. S. H. Low, D. E. Lapsley. Optimization flow control, I: basic algorithm and convergence. IEEE/ACM Transactions on Networking, 1999. doi:10.1109/90.811451.
2. S. H. Low, D. E. Lapsley. Convergence of asynchronous optimization flow control. 2000. doi:10.1007/978-0-387-35579-5_37.
3. J.-B. Baillon, R. Cominetti. Markovian traffic equilibrium. Mathematical Programming, 2006. doi:10.1007/s10107-006-0076-2.
4. R. Cominetti, C. Guzmán. Network congestion control with Markovian multipath routing. Mathematical Programming, 2013. doi:10.1007/s10107-013-0719-z.
5. G. Como, R. Maggistro. Distributed dynamic pricing of multiscale transportation networks. IEEE Transactions on Automatic Control, 2021. doi:10.1109/tac.2021.3065193.
6. D. Xu, M. Chiang, J. Rexford. Link-state routing with hop-by-hop forwarding can achieve optimal traffic engineering. IEEE/ACM Transactions on Networking, 2011. doi:10.1109/tnet.2011.2134866. Routing by optimal link weights that are computed centrally.
7. M. Bianchi, W. Ananduta, S. Grammatico. The distributed dual ascent algorithm is robust to asynchrony. IEEE Control Systems Letters, 2021. doi:10.1109/lcsys.2021.3084883.
