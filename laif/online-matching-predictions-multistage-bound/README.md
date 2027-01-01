# Multi-stage matching with predictions: upper bounds on consistency for three or more stages

_30 December 2026_

Limits: these are upper bounds (impossibility) only. The achievable consistency is unchanged, and a gap remains for every k ≥ 3. There is no Lean proof.

## Problem

**Matching in stages.** There is a set of supplies. Supply j has a weight w_j > 0 and capacity 1, and all supplies are known at the start. Demands arrive in k stages, and k is known. When a stage arrives, its demands and their edges to the supplies are revealed, and the algorithm must at once and irrevocably assign the new demands fractionally: each demand gives out at most one unit in total, over its edges, and each supply receives at most one unit over all stages. The value of an assignment is the sum over all supplies of w_j times the load of supply j. Let ALG be the value of the algorithm and OPT the largest possible value for the whole graph.

**Predictions.** Together with each of the first k−1 stages the algorithm receives a suggested assignment for the demands of this stage. As in [1025], the suggestion for the last stage is defined as an optimal completion of the earlier ones, and the algorithm does not receive it. All suggestions together form a feasible matching of value PRD. In the online version every demand comes with its suggestion. The suggestions may be good or bad.

**Two guarantees.** An algorithm is

- C-consistent if ALG ≥ C · PRD for every instance and every prediction,
- R-robust if ALG ≥ R · OPT for every instance and every prediction.

Consistency measures how well a good prediction is used, and robustness is the guarantee when the prediction is bad. Without predictions the best possible guarantee is R_k = 1 − (1 − 1/k)^k (due to [1028], as reported in [1025]), so R ranges over (0, R_k]. The question is how large C can be for a given R. In the online version the demands arrive one by one and their number is unknown; it corresponds to k → ∞, with R at most 1 − 1/e.

For two stages the answer is known (due to [1026], as reported in [1025]): the best consistency is

C_2(R) = 2 (1−R)^(1/2) − (1−R).

For k ≥ 3 it is open. The authors of [1025] write that an upper bound better than C_2(R) would be an interesting result.

## Previous best bounds

| Setting | Achievable consistency | Previous best upper bound |
|---|---|---|
| k = 2 | C_2(R) [1026], as reported in [1025] | C_2(R) [1026], tight, as reported in [1025] |
| k ≥ 3 stages | C_k(R) = k (1−R)^(1/k) + R − (k−1), Theorem 1 of [1025] | C_2(R) [1026], as reported in [1025], which names it as the best known bound for general k |
| online | 1 + R + ln(1−R), Theorem 2 of [1025] | C_2(R) [1026], as reported in [1025]; for R in [1/2, 1 − 1/e] also the factor-revealing linear program (LP) of [1027], evaluated numerically, which is below C_2(R) for R above about 0.6 |

The LP of [1027] is for unweighted online matching and therefore also holds with weights. An online instance with 2n arrivals is also an instance with k ≥ 2n stages, so the LP gives bounds for finite k as well.

## Results

For m ≥ 1 let l_m(y) = (1 − y/m)^m − (1 − y), and let l_∞(y) = e^(−y) − (1 − y).

**Theorem A (two types of supplies).** Let k ≥ 2 and 0 < R ≤ R_k. Every R-robust algorithm for vertex-weighted k-stage fractional matching with predictions has consistency at most

U_k(R) = 1 − max_{0<y<R} y (R − y) / (1 − y − l_{k−1}(y)).

**Theorem B (three types of supplies).** Let k ≥ 3 and 0 < R ≤ R_k, and write l = l_{k−1}(y) and a = (R − y) / (1 − R − l). Every R-robust algorithm for vertex-weighted k-stage fractional matching with predictions has consistency at most

V_k(R) = 1 − max_{0<y<R, s≥0} [ a y + s ( a (y − l) − (1−R) s ) ] / (1 + a + s).

For every y the best s is explicit: it is −(1+a) + ( (1+a)² + a (a y − (1+a) l)/(1−R) )^(1/2) if a y > (1+a) l, and 0 otherwise. So V_k(R) is a maximum over the single variable y. The choice s = 0 gives U_k(R), and Theorem B is strictly stronger than Theorem A for all k ≥ 3 and 0 < R ≤ R_k.

**Corollary (online).** For 0 < R ≤ 1 − 1/e, every R-robust online algorithm has consistency at most V_∞(R), the same expression with l = l_∞(y).

| Result | Range | Status |
|---|---|---|
| Theorem A: C ≤ U_k(R) | all k ≥ 2, 0 < R ≤ R_k | Proof.paper; new for k ≥ 3, to our knowledge |
| Theorem B: C ≤ V_k(R) | all k ≥ 3, 0 < R ≤ R_k | Proof.paper; new, to our knowledge |
| V_k(R) < U_k(R) < C_2(R), and U_2(R) = C_2(R) | strict for all k ≥ 3, 0 < R ≤ R_k | Proof.paper; the bound C_2(R) itself is due to [1026], as reported in [1025] |
| Online: C ≤ V_∞(R) < U_∞(R) | 0 < R ≤ 1 − 1/e | Proof.paper; below the previous best bounds for R up to about 0.609 (numerical comparison with [1027]) |
| C ≤ 49393/57750 = 0.85529… for k = 3 and R = 3/5 | an instance with 15 supplies | Proof.paper, in exact arithmetic; C_2(3/5) = 0.86491… |

The bounds also hold for fractional AdWords and for fractional predictions, since both contain the setting above as a special case.

**Numbers** (rounded to five digits):

| k | R | achievable C_k(R) [1025] | V_k(R), Theorem B | U_k(R), Theorem A | C_2(R) [1026] |
|---|---|---|---|---|---|
| 3 | 0.50 | 0.88110 | **0.91117** | 0.91144 | 0.91421 |
| 3 | 0.55 | 0.84893 | **0.88623** | 0.88686 | 0.89164 |
| 3 | 0.60 | 0.81042 | **0.85527** | 0.85678 | 0.86491 |
| 3 | 0.62 | 0.79295 | **0.84069** | 0.84282 | 0.85288 |
| 3 | R_3 = 0.7037 | 0.70370 | **0.75753** | 0.76718 | 0.79237 |
| 4 | 0.50 | 0.86359 | **0.91035** | 0.91057 | 0.91421 |
| 4 | 0.55 | 0.82615 | **0.88481** | 0.88534 | 0.89164 |
| 4 | 0.60 | 0.78108 | **0.85285** | 0.85414 | 0.86491 |
| 4 | 0.62 | 0.76055 | **0.83768** | 0.83952 | 0.85288 |
| 5 | 0.50 | 0.85275 | **0.90994** | 0.91014 | 0.91421 |
| 5 | 0.55 | 0.81199 | **0.88411** | 0.88460 | 0.89164 |
| 5 | 0.60 | 0.76277 | **0.85165** | 0.85283 | 0.86491 |
| 5 | 0.62 | 0.74028 | **0.83617** | 0.83788 | 0.85288 |
| online | 0.50 | 0.80685 | **0.90875** | 0.90889 | 0.91421 |
| online | 0.55 | 0.75149 | **0.88205** | 0.88241 | 0.89164 |
| online | 0.60 | 0.68371 | **0.84805** | 0.84897 | 0.86491 |
| online | 0.62 | 0.65242 | **0.83164** | 0.83298 | 0.85288 |

Online the LP of [1027] has to be compared as well: it is the stronger bound for R above about 0.609, so also at R = 0.62; see below.

**Small examples for k = 3 and R = 3/5.** An instance with ten supplies (five of weight 5/14 and five of weight 9/14) already shows C ≤ 6/7 = 0.85714…. An instance with fifteen supplies gives C ≤ 49393/57750 = 0.85529…: there are five supplies each of weight 3/5, 1 and 2/25. Both values are the exact optima of the linear programs that describe these instances.

**Comparison with [1027], online.** The third column is from Table 1 of [1027]; the smallest value in each row is in bold.

| R | C_2(R) [1026] | LP of [1027], n = 1000 | V_∞(R) |
|---|---|---|---|
| 0.550 | 0.8916 | 0.944 | **0.8820** |
| 0.575 | 0.8788 | 0.908 | **0.8661** |
| 0.600 | 0.8649 | 0.862 | **0.8480** |
| 0.625 | 0.8497 | **0.788** | 0.8272 |

The two bounds cross at R of about 0.609, estimated numerically from the LP at n = 200 and Table 1 of [1027]. For larger R the LP of [1027] is stronger. For finite k, V_k(R) is below the bound implied by the LP for k = 3 to 21 at all tested values R = 0.5, 0.55, 0.6, 0.63 and R_k. For larger k and larger R the LP can be stronger, for example at k = 32 and R = 0.63 (0.8218 against 0.8233).

**What is added.** The idea of two adversaries that share a common beginning and then branch, one against robustness and one against consistency, is used in [1027]. For k = 2 the instance of Theorem A reduces to a two-stage weighted instance with two types of supplies; the bound in that case is the known one (as reported in [1025], due to [1026]). New, to our knowledge, are the intermediate stages with the optimized sequence of shrinking neighbourhoods, the third type of supplies with a second threat after stage 2, the explicit bounds for every k ≥ 3, and the comparison with C_2(R).

## Idea of the proof

**Theorem A.** There are n supplies of type A and n supplies of type B, with different weights. In stage 1, n demands arrive that are adjacent to all supplies, and the prediction assigns them to A. The algorithm puts some average load Y on B, so A has average load at most 1 − Y. Then one of two things happens.

- **The prediction is right.** The only further demands come in the last stage, one private demand for each supply of B. The algorithm loses at least the load Y on every supply of A, on average.
- **The prediction is wrong.** Stages 2 to k−1 bring demands that are adjacent to all remaining supplies of A, and after each stage a random fraction d of them is dropped for good. The last stage brings private demands for those that remain. The optimum fills everything, with B served in stage 1. The algorithm cannot know which supplies of A will be dropped, so it loses the free capacity on the dropped ones.

The best schedule against load y drops the fraction d = y/(k−1) each time, and the relative loss on A is l_{k−1}(y). This follows from the recursion l_m(y) = max_d [d(y−d) + (1−d) l_{m−1}(y−d)] and the inequality of arithmetic and geometric means. With k = 2 there is no intermediate stage, l_1 = 0, and the bound is C_2(R).

**Theorem B.** Now A has weight a, B has weight 1, and there are n further supplies S of a small weight s. If the prediction is right, stage 2 brings n demands that are adjacent to B and S, and the prediction assigns them to S. The algorithm is again torn: it can fill B now or follow the prediction. Let U be the average load that it puts on B in stage 2, so S has average load at most 1 − U.

- **The prediction is right.** The last stage has private demands for B, and the algorithm loses at least a·Y + s·U per group.
- **First threat, after stage 1.** This is the wrong prediction of Theorem A. It forces Y to be large.
- **Second threat, after stage 2.** The last stage has private demands for S. The optimum serves A in stage 1, B in stage 2 and S at the end. The algorithm can only collect Y + U on B, so this threat forces a combination of Y and U to be large.

A small positive weight s always helps, which gives the strict inequality V_k(R) < U_k(R).

**No knowledge of the algorithm is needed.** The weights and the schedule are fixed in advance. For a fixed schedule all inequalities are linear in the average loads, so the bounds hold for every algorithm, also for those that treat equal supplies differently.

**Online.** An algorithm for k stages can simulate an online algorithm. So the bounds hold online for every k, and k → ∞ gives V_∞.

## Proof

See [proof.md](proof.md).

## Scope and open questions

- The optimal tradeoff for k ≥ 3 remains open, and V_k(R) is not claimed to be tight. The gap between C_k(R) and V_k(R) is, for example, 0.8104 to 0.8553 for k = 3 and R = 0.6.
- At R = R_k the consistency C_k(R_k) = R_k is achievable [1025]. For k = 2 the bound of Theorem A equals it, U_2(R_2) = R_2. For k ≥ 3 we have V_k(R_k) > R_k, checked numerically for k = 3 to 59, so a gap remains there as well.
- For R → 0 the difference C_2(R) − U_k(R) is of order R^4 (k ≥ 3 fixed).
- The instances behind U_k(R) and V_k(R) use different weights, so the two theorems are statements about the vertex-weighted problem and not about the unweighted one.
- The comparison with the LP of [1027] is numerical, since the LP has no closed form. Online, the LP is the stronger bound for R above about 0.609.

## Status and checks

Proof.paper: complete written proofs of Theorem A, Theorem B, the comparison with C_2(R), the online corollary and the exact values for k = 3 and R = 3/5 in [proof.md](proof.md). No part is formalized in Lean. The comparison with [1027] is a numerical computation.

The script [code/verify.py](code/verify.py) reproduces the tables. In exact rational arithmetic it checks the bounds 6/7 and 49393/57750 and rational points close to the values of Theorem B for k = 3, 4, 5. It also solves linear programs for the small instances without any symmetry assumption; for the two examples above, exact primal and dual solutions confirm the optimal values. The output is in [code/verify.log](code/verify.log).
