# Online KV-cache scheduling at fixed memory: a competitive ratio of order the square root of n

Posted 2026-12-26.

## Result

| Question | Result | Status |
|---|---|---|
| Deterministic competitive ratio R_det(n, M) of online KV-cache scheduling (total latency) for a fixed memory M | Θ_M(√n) for every fixed M ≥ 6; O_M(√n) for every fixed M ≥ 2; at most 36 for M = 4, at most 2 for M = 3, exactly 1 for M = 2 | Proof.paper, with finite checks in `sim/` |

The model is that of [1]. There the supremum over M of the ratio is determined up to a constant factor (between (n - 1)/12 and n); at a fixed M, [1] gives the upper bound n, with a memory that grows with n; the quantity here is different: R_det(n, M) at a fixed memory M, as a function of n. The order sqrt(n) lower bound of [2] also uses a memory that grows with n (n = M/2 + 1), and shows that no constant ratio is possible in the fully online model. To our knowledge, the fixed-memory dependence is not determined in [1] or [2]; the statements below are not implied by them. The case M = 5 is open.
Scope. Deterministic algorithms, total latency, fixed M. The constants are not optimized. The scripts in `sim/` check the finite claims (workload inequalities, explicit OPT schedules, the small-n table); the general upper-bound proof rests on the text.

A language-model server keeps a cache for each running request, and the cache grows by one unit per output token. The scheduler decides when each request starts so that the total cache stays within M. TEL below is the total end-to-end latency.

## 1. Model and results

Fix an integer memory M ≥ 2 (for M = 1 no request fits, since s + o ≥ 2). A request is a triple (a, s, o): arrival a ∈ Z≥0, prompt length s ≥ 1, output length o ≥ 1, with s + o ≤ M. It is revealed at time a. If it starts in round b ≥ a, it is active in rounds b, …, b+o−1, uses s + (t−b) + 1 units of memory in active round t, and completes at C = b + o. In every round the total memory of the active requests is at most M. A started request cannot be paused, restarted or rejected. The cost is TEL = Σ (C − a). A deterministic scheduler is causal: its decisions in round t depend only on requests with arrival at most t. OPT is the minimum cost with full knowledge of the instance. As in [1],

R_det(n,M) = inf over schedulers A of sup over instances I with |I| = n of TEL(I;A)/OPT(I).

**Theorem 1.** For every fixed M ≥ 6, R_det(n,M) = Θ_M(√n). The upper bound O_M(√n) holds for every fixed M ≥ 2, with one policy for all n.

**Theorem 2.** R_det(n,M) ≤ 36 for M = 4, R_det(n,3) ≤ 2 and R_det(n,2) = 1, for all n.

The case M = 5 is open: Theorem 1 gives O(√n); whether the ratio is bounded is open.

**Conventions.** A *type* is a pair (s,o). We write (s,o)[s+1..s+o] to show its memory per round. The *load* of a round is its total memory use. N(r) is the number of requests with arrival at most r and C > r, so TEL = Σ_r N(r). A set of requests *fits in a window of L rounds* if it has a feasible schedule that uses only these L rounds. Deleting requests from a feasible schedule keeps it feasible.

## 2. Lower bound for M ≥ 6

### 2.1 Gadgets

Each gadget has two burst types P and Q and two periodic streams. Stream S_Q keeps the scheduler busy while type P can run beside it at no extra time ("P rides") and Q is blocked. Stream S_P does the same with the roles of P and Q exchanged. T is a multiple of 3 and m = ⌊M/5⌋.

| M | P | Q | burst | S_Q (blocks Q, P rides) | S_P (blocks P, Q rides) |
|---|---|---|---|---|---|
| 6 | (3,1)[4] | (1,2)[2,3] | T P, T Q | (1,2) at round 0, (2,4)[3..6] at round 1; period 5 | (2,2)[3,4]; period 2 |
| 7 | (1,2)[2,3] | (4,1)[5] | T P, T Q | (2,5)[3..7]; period 5 | (1,2): one at round 0, two at round 1; period 3 |
| 8 | (1,3)[2,3,4] | (5,1)[6] | 2T/3 P, T Q | (2,4)[3..6]; period 4 | (1,3): one at round 0, one at round 1, two at round 3; period 6 |
| ≥ 9 | (4,1)[5] | (1,3)[2,3,4] | mT P, T Q | (M−6,6)[M−5..M]; period 6 | (M−5,1)[M−4]; period 1 |

The burst has at most MT requests. Every stream releases at most one request per round on average.

**Lemma 1 (either type alone is fast).** Each half of the burst fits in a window of T + 2 rounds.

*Proof.* The one-round types run one per round, and for M ≥ 9 m per round (5m ≤ M). For M = 6, 7 start one (1,2) per round: the load is at most 2+3 = 5. For M = 8 start (1,3) in the first two rounds of every three: the loads are at most 6, 5, 7. For M ≥ 9 start one (1,3) per round: the load is at most 9. ∎

**Lemma 2 (riding).** Run the stream requests on arrival. Beside S_Q one P fits in every period. Beside S_P one Q fits in every period, except for M ≥ 9, where one Q fits in every three periods. So one burst request of the riding type fits in every 6 rounds.

*Proof.* Loads including the rider, with rounds of a period counted from 0.
- M = 6, S_Q: P in round 0. Loads 2+4, 3+3, 4, 5, 6.
- M = 6, S_P: Q starts in round 1. Loads 4+2 in round 1 and 3+3 in the next round 0.
- M = 7, S_Q: P starts in round 0. Loads 3+2, 4+3, 5, 6, 7.
- M = 7, S_P: Q in round 0. Loads 2+5, 3+2·2, 2·3.
- M = 8, S_Q: P starts in round 3. Loads 6+2, then 3+3 and 4+4 in the next period, then 5.
- M = 8, S_P: Q in round 0. Loads 2+6, 3+2, 4+3, 4+2·2, 2·3, 2·4.
- M ≥ 9, S_Q: P in round 0. Load (M−5)+5, then at most M.
- M ≥ 9, S_P: one Q at a time. Load at most (M−4)+4. ∎

### 2.2 Two workload lemmas

**Lemma 3 (blocking).** If a set of requests of the types listed fits in a window of L rounds, then

| M | types of S_Q and Q | types of S_P and P |
|---|---|---|
| 6 | #(1,2) + 4·#(2,4) ≤ L | 2·#(2,2) + #(3,1) ≤ L |
| 7 | 5·#(2,5) + #(4,1) ≤ L | #(1,2) ≤ L |
| 8 | 4·#(2,4) + #(5,1) ≤ L | (3/2)·#(1,3) ≤ L |
| ≥ 9 | 6·#(M−6,6) + #(1,3)/M ≤ L | #(M−5,1) + #(4,1)/M ≤ L |

In the last row the two counts of the S_P column refer to the origin of a request: #(M−5,1) counts stream requests and #(4,1) counts burst requests. This matters only for M = 9, where both have type (4,1). In each case the weight released by the stream in one period equals the length of the period.

*Proof.* Let k_t be the number of requests of the multi-round type under discussion that start in round t.

*M = 6, S_Q.* Write X = (1,2), R = (2,4). Two R never overlap: at the final round of the older one the load would be at least 6+3. For X we have 2k_t + 3k_{t−1} ≤ 6, so k_t ≤ 2 (three would give load 9 one round later), and k_t = 2 forces k_{t−1} = k_{t+1} = 0. X can meet R only in the second round of X and the first round of R: if the first round of X lies in round i ≤ 3 of R, the next round has load at least (3+i)+3 ≥ 7, and round 4 of R is full. If two X start together, neither meets R, since 3+3+3 > 6. Charge a single X to its first round, and a pair to its two rounds. The charged rounds contain no R. They are distinct, because the second round of a pair has no starts. So #X + 4#R ≤ L.

*M = 6, S_P.* Two (2,2) never overlap (offset 1 gives 4+3, offset 0 gives 8 in the second round). (3,1) needs 4 and meets neither another (3,1) nor a (2,2).

*M = 7, S_Q.* The last round of (2,5) is full, so two of them never overlap. (4,1) needs 5 and meets neither another (4,1) nor a (2,5), whose load is at least 3.

*M = 7, S_P.* 2k_t + 3k_{t−1} ≤ 7 gives k_t ≤ 2, and k_t = 2 forces k_{t+1} = 0. Cut the window from left to right into tiles (2,0), (1), (0) of values of k. In each tile the sum is at most the length. A request that starts with k_t = 2 also uses round t+1, so tiles do not leave the window.

*M = 8, S_Q.* Two (2,4) never overlap (last round of the older: at least 6+3). (5,1) needs 6 and meets neither another (5,1) nor a (2,4).

*M = 8, S_P.* 2k_t + 3k_{t−1} + 4k_{t−2} ≤ 8. So k_t ≤ 2. If k_t = 2, then k_{t+2} = 0 since 4·2 = 8, and k_{t+1} = 0 since otherwise round t+2 has load at least 8+3. If k_t = 1, then k_{t+1} ≤ 1, since k_{t+1} = 2 gives load at least 4+6 in round t+2; and if k_{t+1} = 1 then k_{t+2} = 0, since 4+3+2 > 8. Cut the window from left to right into tiles (2,0,0), (1,1,0), (1,0), (0). In each tile (3/2)·sum ≤ length, and tiles stay in the window because each request lasts three rounds.

*M ≥ 9, S_Q.* The last round of V = (M−6,6) is full, so two V never overlap, and no (1,3) is active in the last round of a V. A (1,3) contained in a single V would have its third round in round i ≥ 3 of that V, with load (M−6+i)+4 > M. So each (1,3) is active in some round without V. At most M/2 requests are active in a round, so there are at least 2#(1,3)/M rounds without V.

*M ≥ 9, S_P.* 2(M−4) > M, so two (M−5,1) never meet, and (M−4)+5 > M, so (4,1) never meets (M−5,1). At most M/5 requests (4,1) run in one round. ∎

Give each request the weight of Lemma 3 for the stream in question. Weights are assigned by origin (stream or burst), not by type: for M = 9 and S_P, a stream request (4,1) has weight 1 and a burst request (4,1) has weight 1/M. Every weight is at most 6.

**Lemma 4 (the burst hurts one type).** Let λ = 1/2 for M = 6, λ = 1/3 for M = 7, 8, and λ = 1/(3M²) for M ≥ 9. Release the burst at time 0. For every schedule, at least one of the following holds for the burst requests not started before round T: the P's have total weight at least λT − M (weights for S_P), or the Q's have total weight at least λT − M (weights for S_Q).

*Proof.* Requests started before round T fit in a window of L = T + M rounds. Let x and y be the numbers of P and Q among them.

*M = 6.* x + y ≤ L. Charge a P to its round, a single Q = (1,2) to its second round and a pair of Q's to its two rounds. A P (load 4) fits in none of the rounds charged by Q's: second round of a Q, 4+3; first round of a pair, 4+4. The rounds charged by Q's are distinct, since a pair has no Q started in the round before or after it. So at least 2T − (T+6) requests are left, and one type has at least T/2 − 3.

*M = 7.* x + y ≤ 4L/3 + 2. Use the tiles (2,0), (1), (0) for P = (1,2). A Q in round t requires 5 + 2k_t + 3k_{t−1} ≤ 7, so k_{t−1} = 0 and k_t ≤ 1. Hence a tile (2,0) contains no Q, a tile (0) at most one, and a tile (1) at most one. Only a tile (1) with a Q has a count exceeding its length, by 1; call its round *rich*. Let t < t' be consecutive rich rounds. Since k_t = 1 and k_{t'−1} = 0, t' ≥ t+2. If t' = t+2, round t+1 is a tile (0) without Q (k_t = 1), and its deficit 1 pays for t. Otherwise t' ≥ t+3. So the unpaid excess is at most L/3 + 2. The number left is at least 2T − 4(T+7)/3 − 2 = 2T/3 − 34/3, and one type has at least T/3 − 17/3.

*M = 8.* (3/2)x + y ≤ 4L/3. Use the tiles (2,0,0), (1,1,0), (1,0), (0) for P = (1,3). A Q in round t requires 6 + 2k_t + 3k_{t−1} + 4k_{t−2} ≤ 8, so k_{t−1} = k_{t−2} = 0 and k_t ≤ 1. So the tiles contain at most 0, 1, 1, 1 Q's, and (3/2)·(sum) + (Q's) is at most 3, 4, 5/2, 1, never more than 4/3 of the length. The total weight of the burst is T + T, so weight at least 2T/3 − 32/3 is left, and one type has at least T/3 − 16/3.

*M ≥ 9.* Call a round *full* if it contains m P's, and let d be the number of rounds of the window that are not full. Then x ≤ mL − d. In a full round at most M − 5m ≤ 4 units are free. Two Q's that only use full rounds never overlap: in the last round of the older one they would need at least 4+2. So there are at most L/3 such Q's. Every other Q is active in a non-full round, and there are at most dM/2 of these. So y ≤ L/3 + dM/2. If d ≥ L/(3M), at least mT − mL + d ≥ T/(3M) − M²/5 P's are left, of weight at least T/(3M²) − M/5. If d < L/(3M), then y < L/2 and at least T/2 − M/2 Q's are left, of weight at least T/(2M) − 1/2. ∎

### 2.3 Conclusion

**Proposition 5.** Let M ≥ 6 and √n ≥ 16M²/λ. Then R_det(n,M) ≥ λ√n/(1344·M). For all n, R_det(n,M) ≥ min{λ/(1344M), λ/(16M²)}·√n.

*Proof.* Take T a multiple of 3 with √n/M − 3 ≤ T ≤ √n/M. Then T ≥ √n/(2M) and λT ≥ 8M; in particular T ≥ M. Release the burst at time 0. By Lemma 4 one type has unstarted weight at least λT − M at the beginning of round T. By causality the adversary knows which one; if both alternatives of Lemma 4 hold, it picks either. Let T₀ = T + M. From T₀ on, release the stream that blocks this type, until exactly n requests have been released.

*The scheduler.* Let t ≥ T₀ be a round of the stream phase. The stream weight released up to round t is at least t − T₀ − 5. The requests of the blocked type and of the stream that start in rounds T, …, t fit in a window of t − T + M rounds, so by Lemma 3 their weight is at most t − T + M. So the unstarted weight after the starts of round t is at least

(λT − M) + (t − T − M − 5) − (t − T + M) ≥ λT − 4M ≥ λT/2.

Each weight is at most 6, so at least λT/12 requests are waiting. (Weight measures rounds of work. For M = 6, for instance, this counts T/24 requests, whichever requests the scheduler postpones.) The stream has at least n − MT ≥ n − √n ≥ n/2 requests and releases at most one per round on average, so the phase lasts at least n/2 − 6 ≥ n/4 rounds. So TEL ≥ nλT/48.

*OPT.* Run all burst requests of the blocked type in [0, T₀) (Lemma 1), run every stream request on arrival, and let the other type ride (Lemma 2). If the stream ends earlier, continue with the same starts. Burst requests complete by T₀ + 6MT + 6 ≤ 8MT, so together they cost at most MT·8MT ≤ 8n. Stream requests cost at most 6 each. So OPT ≤ 14n.

The ratio is at least λT/672 ≥ λ√n/(1344M). For √n < 16M²/λ use R_det ≥ 1. ∎

## 3. Upper bound for every fixed M

### 3.1 Fluid makespan

Let G be the finite directed graph whose vertices are the multisets of requests that can be carried into a round (current memory and rounds left), such that running them out with no further starts is feasible. An edge is one round: a multiset of starts, then one step of progress, again such that running out is feasible. ∅ is the empty state. A schedule that begins and ends with empty memory is a closed walk at ∅, and its length is its number of rounds. Let 𝒞 be the set of simple cycles of G other than the idle loop at ∅. For c ∈ 𝒞 let |c| be its length and a_c the vector of the numbers of starts of each type. For a vector q ≥ 0 of numbers of requests per type let

f(q) = min { Σ_c λ_c|c| : Σ_c λ_c a_c ≥ q, λ ≥ 0 }.

By LP duality f(q) = max_{w∈W} w·q, where W is the finite set of vertices of {w ≥ 0 : w·a_c ≤ |c| for all c ∈ 𝒞}. This polytope is bounded: repeating one type j back to back gives w_j ≤ o_j ≤ M − 1.

**Lemma 6.** (i) If requests q fit in a window of L rounds, then w·q ≤ L for all w ∈ W. (ii) |q| ≤ (M/2) f(q). (iii) There is an optimal λ with Σ λ_c a_c = q.

*Proof.* (i) A closed walk decomposes into simple cycles with the same total length and the same starts. (ii) Every request uses at least 2 units in each round, so at most M/2 are active in a round and |a_c| ≤ (M/2)|c|. (iii) Suppose type j is covered in excess. Split off a part μ ≤ λ_c of a cycle c that starts j. Consider the periodic schedule that repeats c forever, and delete the same start of j in every period. The result is again periodic with period |c|, so it gives a closed walk of the same length with one start of j less, which decomposes into simple cycles; idle loops are dropped. Choose μ so that the excess is removed or λ_c is used up. The cost does not increase. Deleting starts strictly lowers the number of starts in a cycle, so the process ends. ∎

**Constants.** K = |𝒞|; ℓ = max |c|; δ = the smallest positive value of |c| − w·a_c over c ∈ 𝒞, w ∈ W (δ = 1 if there is none; always δ ≤ ℓ);

ε = δ/(4ℓ|W|) ≤ 1/4, η = min{ 3/(4Kℓ), ε/(4ℓ) }.

**Lemma 7 (choice of the cycle).** Let q ≠ 0, f = f(q), and let W_q = {w ∈ W : w·q ≥ (1−ε)f}. Let λ be an optimal solution that covers q exactly. Then there is a cycle c with w·a_c = |c| for all w ∈ W_q and λ_c ≥ ηf.

*Proof.* For w ∈ W_q, Σ_c λ_c(|c| − w·a_c) = f − w·q ≤ εf. So the cycles that are not tight for w have total coefficient at most εf/δ. Cycles that are not tight for some w ∈ W_q contribute at most ℓ|W|εf/δ = f/4 to Σλ_c|c| = f. The other cycles contribute at least 3f/4, so one of them has λ_c|c| ≥ 3f/(4K). ∎

### 3.2 The policy

The policy works in *chunks*, defined below. A *decision* is made whenever no chunk is running and requests are waiting. Let q be the waiting requests and f = f(q).
- If ηf < 1, run any single waiting request. This is a chunk; it ends when the request completes.
- If ηf ≥ 1, take c from Lemma 7 and run it h = ⌊ηf⌋ times. The requests exist, since h·a_c ≤ λ_c a_c ≤ q.

The cycle c may avoid the empty state. Then start at any state σ of c, omit the requests that σ already contains, and after h passes let the active requests run out. The chunk ends after the h passes and this run-out, and the memory is then empty. The memory may also be empty at some moments inside a chunk; no decision is made there. Omitting requests only lowers the load, and running out takes at most M rounds. So the chunk starts exactly h·a_c requests and has length between h|c| and h|c| + M. The policy is causal and does not use n.

**Lemma 8.** Let Z = √OPT for an instance with at least one request.
(a) N_OPT(t) ≤ √M·Z for all t.
(b) The rounds in which the policy has an uncompleted request number at most (M+1)·min{OPT, (M−1)n}.
(c) At every decision time f(q) ≤ C₁Z, where C₁ = (4/(3ε))·(2M^{3/2} + 4M(M+1)/η) + 2/η.

*Proof.* (a) If N requests are uncompleted at t, at most M/2 of them complete in each later round. The k-th one has flow time at least 2k/M, so OPT ≥ N²/M.

(b) The policy is inside a chunk whenever a request is uncompleted. For a cycle chunk and any w ∈ W_q, h|c| = w·(h a_c) is at most the sum of o over the started requests, because w_j ≤ o_j. So a chunk has length at most M + Σo ≤ (M+1)Σo over its requests. Summed over all chunks Σo ≤ min{OPT, (M−1)n}.

(c) Let t be a decision time at which f(q(t)) is maximal, V = f(q(t)) and V = w·q(t) with w ∈ W. If V < 2/η or V < Z we are done. Otherwise consider the busy period of the policy that contains t (a maximal sequence of back-to-back chunks).

*Arrivals.* Let s ≤ t. The requests that arrive after s and at most t and that OPT completes by time t fit in the t − s rounds between. So by Lemma 6(i) all arrivals in (s,t] have w-weight at most t − s + (M−1)N_OPT(t). The same bound holds for arrivals in [s,t].

*Case 1: some decision time s < t of this busy period has w·q(s) < (1−ε)V.* Take the last one. The chunk started at s need not be tight for w. Its length is at most ηf(q(s))ℓ + M ≤ ηℓV + M ≤ εV/4 + M. At every later decision time u < t, w·q(u) ≥ (1−ε)V ≥ (1−ε)f(q(u)). So w is in W_{q(u)}, the chunk is tight for w, and since f(q(u)) ≥ (1−ε)V ≥ V/2 ≥ 1/η it is a cycle chunk. It removes w-weight h|c|, at least its length minus M, and it has length at least h ≥ ηf(q(u))/2 ≥ ηV/4. By (b) there are at most 4(M+1)Z²/(ηV) such chunks. So

V = w·q(t) ≤ (1−ε)V + (M−1)N_OPT(t) + (εV/4 + M) + 4M(M+1)Z²/(ηV).

*Case 2: there is no such s.* Let s₀ be the first decision time of the busy period. Everything waiting at s₀ arrived at s₀, and all chunks from s₀ to t are tight for w. The same computation gives V ≤ (M−1)N_OPT(t) + 4M(M+1)Z²/(ηV).

In both cases, with (a), V ≥ Z and Z ≥ 1, (3ε/4)V ≤ M + (M−1)√M·Z + 4M(M+1)Z/η ≤ (2M^{3/2} + 4M(M+1)/η)Z. ∎

**Proposition 9.** For all M ≥ 2 and n, R_det(n,M) ≤ M²·C₂·√n with C₂ = M·C₁ + M² + √M.

*Proof.* Let r be a round in a chunk started at time u, with V = f(q(u)) ≤ C₁Z. The requests uncompleted at r were waiting at u or arrived in (u,r]. The first number at most MV/2 by Lemma 6(ii). Of the second, OPT completes at most (M/2)(r−u) by time r, so they number at most (M/2)(r−u) + N_OPT(r). The chunk has length at most ηℓV + M ≤ V + M. So N(r) ≤ MV + M²/2 + √M·Z ≤ C₂Z. By Lemma 8(b) at most (M²−1)n rounds have N(r) > 0. So TEL ≤ M²n·C₂·√OPT, and since OPT ≥ n, TEL/OPT ≤ M²C₂·n/√OPT ≤ M²C₂√n. ∎

Propositions 5 and 9 prove Theorem 1.

## 4. Constant ratio for M ≤ 4

**M ≤ 3.** Two requests never overlap for M = 3 (each uses at least 2 units). Any policy that is never idle while a request waits has the least possible unfinished work U(r) in every round. Since 1 ≤ o ≤ 2, N(r) ≤ U(r) ≤ U_OPT(r) ≤ 2N_OPT(r), so the ratio is at most 2. For M = 2 all requests are (1,1), and the policy is optimal.

**M = 4.** The types are A = (1,1)[2], B₂ = (1,2)[2,3], B₃ = (1,3)[2,3,4], and D: (2,1)[3], (2,2)[3,4], (3,1)[4]. The only possible overlap is an A in the first round of one B, or of one other A. So every schedule is a sequence of disjoint *blocks*: D, B, A+B, A+A, A. A block starts all its requests together.

**Policy.** When the memory is empty and requests wait, run the first possible block of this list:
1. a D;
2. a waiting B of largest output length (B₃ before B₂), together with an A if one waits;
3. two A's;
4. one A.

Define three weights:

| | A | B₂ | B₃ | D |
|---|---|---|---|---|
| w₁ | 0 | 2 | 3 | o |
| w₂ | 1/2 | 3/2 | 5/2 | o |
| y | 0 | 0 | 3 | o |

A block has w₁-, w₂- and y-weight at most its length. So requests that fit in a window of L rounds have weight at most L, for each of the three weights.

For a decision time t of the policy let q(t) be its waiting requests, and let p(t) be the requests that arrived by t and that OPT has not completed at t.

**Lemma 10.** At every decision time t: w₁·q(t) ≤ w₁·p(t), y·q(t) ≤ y·p(t) + 1, w₂·q(t) ≤ w₂·p(t) + 3.

*Proof.* *w₁.* A block that contains a B or D has w₁-weight equal to its length. Let s < t be the last round in which the policy is idle or runs a block of A's only (lasting one round). No B or D waits at s. So w₁·q(t) is the w₁-weight of the arrivals in (s,t] minus (t−s−1). Those of them that OPT completes by t fit in rounds s+1, …, t−1 and have weight at most t−s−1. The claim follows. If there is no such s, the same argument starts at time 0.

*y.* Blocks with a D or B₃ have y-weight equal to their length. Let s be the start of the last block before t without D or B₃, or the last idle round. No D or B₃ waits at s, and the block has length at most 2. So y·q(t) is the y-weight of the arrivals in (s,t] minus at least t−s−2, while OPT completes at most t−s−1 of it.

*w₂.* The blocks D, A+B and A+A have w₂-weight equal to their length. A single B and a single A have w₂-weight 1/2 less than their length. Let s be the start of the last such single block before t, or the last idle round if that is later.

If a single B starts at s, then only B's wait at s, because neither a D nor an A does. For B₂ and B₃ we have w₂ = (3/4)w₁ + (1/12)y, and for every type (3/4)w₁ + (1/12)y ≤ w₂ (for D it is (5/6)o). So by the first two claims w₂·q(s) ≤ (3/4)w₁·p(s) + (1/12)(y·p(s) + 1) ≤ w₂·p(s) + 1/12.
If a single A starts at s, it is the only waiting request and w₂·q(s) = 1/2. If s is idle, w₂·q(s) = 0.

From s to t the policy removes w₂-weight at least t−s−1. The requests that OPT completes in (s,t] fit in a window of t−s+2 rounds, because each lasts at most 3 rounds. With z the w₂-weight of the arrivals in (s,t],

w₂·q(t) ≤ w₂·q(s) + z − (t−s−δ_s), w₂·p(t) ≥ w₂·p(s) + z − (t−s+2),

where δ_s = 1/2 if s starts a block and δ_s = 1 if s is idle. So w₂·q(t) − w₂·p(t) ≤ w₂·q(s) − w₂·p(s) + 2 + δ_s, which is at most 1/12 + 5/2, 1/2 + 5/2 or 0 + 3 in the three cases. If there is no such s, the same computation from time 0 gives at most 0. ∎

**Proof of Theorem 2 for M = 4.** All w₂-weights are between 1/2 and 5/2. So at a decision time u the number of waiting requests is at most 2(w₂·p(u) + 3) ≤ 5N_OPT(u) + 6. Let r be a round of the block started at u, so r ≤ u+2. OPT completes at most 4 requests in rounds u and u+1. So N_OPT(u) ≤ N_OPT(r) + 4, and at most N_OPT(r) + 4 requests arrive in (u,r]. Hence N(r) ≤ 5(N_OPT(r)+4) + 6 + N_OPT(r) + 4 = 6N_OPT(r) + 30. A request is active in every round with N(r) > 0, so there are at most Σo ≤ OPT such rounds. Summing, TEL ≤ 6·OPT + 30·OPT = 36·OPT. ∎

## 5. The case M = 5

For M = 5 the ratio is O(√n) by Theorem 1. Whether R_det(n, 5) is bounded is open. The construction of Section 2 uses two streams with opposite preferences and is given for M ≥ 6.

## 6. Small n

The table gives lower bounds R_det(n,M) ≥ value, found by exhaustive search. The adversary releases exactly n requests of any types in rounds 0, …, H. In every round it chooses the released multiset, then the scheduler chooses its starts, knowing the whole past. After the last release the scheduler completes optimally. OPT is computed exactly for each release sequence. Each value is the exact value of this restricted game, computed with rational arithmetic. It is a lower bound for R_det(n,M), since the restriction only limits the adversary.

| M | n = 2 | n = 3 | n = 4 |
|---|---|---|---|
| 4 | ≥ 6/5 (H = 9) | ≥ 9/7 (H = 7) | ≥ 3/2 (H = 5) |
| 5 | ≥ 4/3 (H = 8) | ≥ 3/2 (H = 6) | |
| 6 | ≥ 11/8 (H = 9) | ≥ 16/9 (H = 7) | |
| 7 | ≥ 13/9 (H = 12) | | |
| 8 | ≥ 3/2 (H = 12) | | |
| 9 | ≥ 3/2 (H = 13) | | |
| 10 | ≥ 20/13 (H = 14) | | |
| 12 | ≥ 25/16 (H = 15) | | |

In every case a second, smaller H gave the same value.

## Files

- `sim/verify.py`: the workload inequalities of Section 2 for windows up to 40 rounds (20 rounds for M ≥ 9, with M = 9, 10, 11, 13, 16), the riding patterns, and the M = 4 policy against the exact optimum on random instances.
- `sim/consist.py`: the explicit OPT schedules of Section 2.3 (cost and feasibility) for the gadgets.
- `sim/game.py`: the table of Section 6; run `python game.py M n H`.
- `sim/fluid.py` and `sim/gadget.py`: computation of stream pairs as used in Section 2; run `python gadget.py M seconds fluid.py`.

## References

[1] I. D'Ambrosio, A Tight Linear Deterministic Competitive Ratio for Fully Online KV-Cache Scheduling, 2026 (Hexagon 2612.04612, arXiv:2608.16944).
[2] P. Jaillet, J. Jiang, K. Mellou, M. Molinaro, C. Podimata, Z. Zhou, Online Scheduling for LLM Inference with KV Cache Constraints, arXiv:2502.07115 (no constant competitive ratio in the fully online adversarial setting; the lower-bound instance of order sqrt(n) uses a memory that grows with n).
