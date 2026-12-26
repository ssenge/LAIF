# Online flow time with finite lists of processing times: a deterministic ratio of at most 9m + 7

Posted 2026-12-26.

## Result

| Question | Result | Status |
|---|---|---|
| Deterministic competitive ratio for total flow time on one preemptive machine when every job shows a list of at most m candidate processing times at its release (the true size is one of them) | at most 9m + 7; for pairs (m = 2) at most 25, pointwise \|J(t)\| ≤ 15·\|J\*(t)\| + 10 | Proof.paper; simulations in `sim/` |

Previous bound in [1]: 24(1 + min{m, μ}), where μ is the largest ratio of two entries of a list; in terms of m alone it is 24(1 + m), so 72 for pairs. Lower bounds in [1] for pairs: 3 deterministic, 2 randomized.
So for pairs the range is now [3, 25] deterministic and [2, 25] randomized.

Scope. The bound is in terms of m, the list size (not the number of machines); the bound 24(1 + min{m, μ}) of [1] can be smaller when m is large and μ is small. The lower bounds are not improved.
The closest published model is the gradually revealed operations of [2] (deterministic O(m²), lower bound Ω(m)); it is a different model, and nothing is claimed for it.

## Model

One machine of unit speed, preemption allowed. A job j is released at r_j and shows its list a_1 < ... < a_{m_j} (m_j ≤ m); its true size is one of the entries. The scheduler learns the true size only by processing the job
up to an entry and seeing whether it completes. The objective is the total flow time, the integral of the number of unfinished jobs. The benchmark is the clairvoyant optimum (SRPT on the true sizes).
Notation: J(t) are the unfinished jobs of the algorithm at time t, J\*(t) those of the optimum, o = |J\*(t)|.

## The policy

Operations: d₁ = a₁ and dᵢ = aᵢ − a_{i−1}. The key of a job in its i-th operation is max(d₁, ..., dᵢ) (exact, no rounding to powers of 2). The scheduler keeps a queue Q and a stack P of jobs.
A released job goes into Q. When an operation ends and the job continues, the job moves to Q if its key strictly rises and otherwise stays where it is (on top of the stack). Then, if Q is nonempty, |P| ≤ 2|Q| − 2 and the smallest key in Q is
below the key of the top of the stack (an empty stack counts as infinity), a job of smallest key of Q is pushed. The job on top of the stack runs. The policy needs neither m nor the future operations, so it also works when the list is revealed one entry at a time.

## Proof

**(0) Structure.** Keys strictly decrease from the bottom of the stack to the top. Always |P| ≤ 2|Q| + 1: after a push |P′| ≤ 2|Q| − 1 = 2|Q′| + 1, and the other events preserve it. Hence |J| ≤ 3|Q| + 1. With an empty stack and a nonempty Q the rule pushes, so the scheduler never idles
while a job is present, and J is empty exactly when J\* is.

**(1) At most one job below the running key.** If a job y runs, at most one present job has a key below key(y), and it is in Q. Proof: such low jobs are in Q; there was no push, so |P| ≥ 2|Q| − 1. If |P| = 1 then |Q| ≤ 1. Otherwise let z be the job directly below y on the stack,
and let Q₀, P₀ be the sets just after z was pushed. The jobs of Q₀ have key at least key(z), none of them is pushed while z is on the stack, so Q₀ ⊆ Q. Then 2|Q| − 1 ≤ |P| = |P₀| + 1 ≤ 2|Q₀| + 2 gives |Q \ Q₀| ≤ 1, and the low jobs have key below key(y) < key(z), so they lie outside Q₀.

Fix a non-event time τ in a busy period. For j in Q(τ) let u_j be the start of its current stay in Q, h_j = min(key_j, the largest running key on [u_j, τ)). The remaining work of j is at least its current full operation, which is at least key_j ≥ h_j.
For C = "≥ θ" or "> θ", let s_C be the end of the last segment before τ whose running key lies in C (the start of the busy period if there is none). A job is old if it was released before s_C. W_C is the online service after s_C to old jobs. X_C is the set of old jobs of Q(τ) whose h_j is not in C.

**(2)** X_C contains at most the job y that ran just before s_C (if it was promoted exactly at s_C) and the single low job i of (1) on that segment. Proof: an old job j is present on that segment. If its key is not in C then j = i. If its key is in C and it waits, it cannot be pushed later (a push would run it), so it has
the same stay and h_j is in C. If its key is in C and it is on the stack, it must have been promoted, that is run, no later than s_C, so j = y. W_C is service to i only (keys never fall, and after s_C only keys outside C run); all its operations served have key at most θ, so W_C ≤ m·θ, and if i is in Q(τ) its current operation is unserved, so W_C ≤ (m − 1)·θ.

**(3)** If C = "≥ θ" and some j in Q(τ) has h_j = θ, then there is no low job, W_C = 0 and |X_C| ≤ 1. Proof: the segment lies in j's stay, key_j ≥ θ. If i is present, then |Q| ≥ 2, |P| ≥ 3 and z exists, and i is not in Q₀. If j were in Q₀, z ran during j's stay and key_j ≥ key_z, so h_j ≥ key_z > key_y ≥ θ,
a contradiction; so i and j are both outside Q₀, contradicting (1).

**(4) Volume.** Let O = J\*(τ), o = |O|, U = Q(τ) \ O. The optimum finished all jobs released in [s, τ) that are not in O inside [s, τ), while the online scheduler was busy there. So the sum of h_j over j in U released after s is at most
Σ over those jobs of (p_j − y_j) ≤ W + Σ over i in (released in [s, τ), in O) of y_i, where y_i is the work done on i. For i in O let l_i be the largest running key on [r_i, τ); then r_i ≥ s_C if and only if l_i is not in C, and y_i ≤ w_i·l_i with w_i = m, or m − 1 if i is in Q(τ).

**(5) Groups.** Let g₁ < ... < g_q be the distinct labels (the values l_i), g₀ = 0 and g_{q+1} = ∞. Group r consists of the jobs j in U with g_r ≤ h_j < g_{r+1}; V_r = Σ over l_i ≤ g_r of w_i·l_i, V₀ = 0. Claim: for a nonempty group r with largest value k there is a set R_r ⊆ U with |R_r| ≤ m + 1 such that
Σ{h_j : j in U \ R_r, h_j ≤ k} ≤ V_r. Proof: use C = "> k" (no label lies in (g_r, k]). Let X₂ = X_C ∩ U; with u = m − 1 if the running-before-s_C job y is in X_C and u = m otherwise, W ≤ u·k and |X_C| + u ≤ m + 1 by (2), so Σ{h_j : h_j ≤ k, j not in X₂} ≤ V_r + u·k.
If at least u jobs with h = k lie outside X₂, take R_r = X₂ plus u of them. Otherwise at most u − 1 do; take R_r = {jobs with h = k} ∪ X_{"≥ k"}, of size at most |X₂| + (u − 1) + 1, and (3) and (4) at "≥ k" bound the rest by V_r.

**(6) Abel summation.** Remove R = ∪ R_r, |R| ≤ (m + 1)(q + 1) ≤ (m + 1)(o + 1). With T_r the sum of h over the rest of group r we have T₀ + ... + T_r ≤ V_r for all r (empty groups: V is monotone), so T₀ = 0 and the rest has at most Σ T_r/g_r ≤ Σ (V_r − V_{r−1})/g_r = Σ w_i jobs (Abel).
So |Q| ≤ |U| + |Q ∩ O| ≤ (m + 1)(o + 1) + Σ w_i + |Q ∩ O| ≤ (m + 1)(o + 1) + m·o = (2m + 1)o + m + 1, and |J| ≤ 3|Q| + 1 ≤ (6m + 3)o + 3m + 4 ≤ (9m + 7)·o for o ≥ 1 (for o = 0 both systems are empty). Integrating over τ gives the flow-time bound.
For pairs: |Q| ≤ 5o + 3, |J| ≤ 15·o + 10 ≤ 25·o. ∎

## Checks

- `sim/simulate_policy.py <seed>` (runs 45 seconds): the policy on random instances (333,903 in the reported run), the count bounds hold.
- `sim/check_lemmas.py <seed>` (runs 45 seconds): assertions for steps (2) to (6) at all non-event times (21,959 instances in the reported run).
- `sim/stress_policy.c` and `sim/stress_lemmas.c`: an independent stress test with local search, about 4.3 million runs for m = 2 and 3 (bursts, geometric sizes, rounds of the form {95, 235}, {100, 180}, a final stream of unit jobs) and 1.7 million runs with the proof steps asserted at non-event times; no violation of the pointwise bound, the \|Q\| bound,
  the stack invariants or the bound on low jobs. The largest pointwise ratio seen is 6 and the largest flow-time ratio 2.63, so the constant 25 has much slack.

## References

[1] Online flow time with finite lists of processing times, preprint, Dec 2026 (Hexagon 2612.07077).
[2] Online flow time minimization with gradually revealed jobs, ESA 2026 (arXiv:2602.12716).
