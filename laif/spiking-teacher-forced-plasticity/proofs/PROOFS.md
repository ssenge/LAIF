# Clamped local rules cannot learn every learnable task

"Clamped" is used here for what the README calls "teacher-forced": during training the output is set by the teacher.

Exact checks: `sim/check_main.py`, `sim/check_minimal.py` (rational arithmetic, asserts).

## 1. Model

**Task.** A list of m examples (x^e, y^e), x^e in {0,1}^n, y^e in {+,-}. P and N are the index sets of the positive and
negative examples, m+ = |P|, m- = |N|, both nonempty. (w, θ) *solves* the task if w·x^e > θ on P and w·x^e < θ on N.
The task is *learnable* if some (w, θ) solves it, and *nonnegatively learnable* if some w ≥ 0 does.
c_j = (x^e_j)_e is the column of input j; its *counts* are p_j = #{e in P : x^e_j = 1} and q_j = #{e in N : x^e_j = 1}.

**Presentation.** A training sequence is e_1, ..., e_T in [m]. A labelling is a bijection π from channels to task inputs:
channel i carries task input π(i). T may be any number, so many epochs are covered. T is fixed in advance, or random and independent of the examples shown, of π and of ω.
Training must not stop because the classifier has become correct: such a stopping rule is error feedback (Section 7).

**Clamped local rule.** A family g_1, ..., g_n. After training, channel i has the weight

  W_i = g_i( (x^{e_t}_{π(i)}, y^{e_t})_{t=1..T} ; ω ).

Each g_i is an arbitrary function: unlimited memory, its own initial weight, use of its own current weight, of the time t, of n, m, T,
and even of the description of the task (Sections 3 and 5; in Section 4 a rule for a family is not told which task it faces). ω is a random seed independent of the presentation, with any mix of
shared and private randomness. Write ω = (ω_0, ω_1, ..., ω_n) with a shared part and i.i.d. private parts when we speak of *one common rule* g:
then g_i(h; ω) = g(h; ω_0, ω_i). Channel i does not see the other channels, the potential, the undriven output, or the names
e_t. The threshold is Θ = H(everything): **no restriction at all is needed on H**. It may depend on all inputs, all weights and ω.

In task coordinates the learned weights are w_j = W_{π^{-1}(j)}; the run *succeeds* if (w, Θ) solves the task.

**Orders.** The *class group* is G = Sym(P) × Sym(N), acting on example names. The law of (e_t) is *exchangeable* if
it is invariant under e_t -> τ(e_t) for all τ in G. This covers
(a) a fixed schedule s: [T] -> [m], known to the rule, with e_t = σ(s(t)) and σ uniform in G (labels in a fixed known order,
the same order in all epochs), or σ uniform in Sym(m);
(b) independent reshuffling in every epoch;
(c) i.i.d. examples, uniform on the list.
π is uniform on Sym(n) and independent of (e_t). If all g_i are equal, π plays no role and may be fixed.

**What must stay unknown.** If the rule knows which example is shown at each time (one fixed order, one fixed task), then
g(column) = w*_j solves any learnable task with distinct columns, and equal columns can share their average weight.
If the g_i differ and π is known, constants W_i = w*_{π(i)} solve it.

## 2. The task T_K

Inputs α, β, a_1..a_K, b_1..b_K, so n = 2K+2. Examples, m = 4K, as sets of active inputs, for k = 1..K:

  positive: {α, β, b_k}, {α, a_k};  negative: {α, b_k}, {a_k}.

The weights α = β = 1, a_k = 2, b_k = 1 with θ = 5/2 solve T_K: the positive sums are 3, the negative sums are 2.
For K = 1, in the order (α, β, a, b): positive 1101, 1010; negative 1001, 0010.

**Lemma 1.** Let J = {a_1..a_K, b_1..b_K}. (i) If (w, θ) solves T_K, then w_{a_k} > w_{b_l} for all k, l.
(ii) For every permutation ρ of J there is τ in G with x^{τ(e)}_j = x^e_{ρ(j)} for all e and all j in J.

*Proof.* (i) w_α + w_{a_k} > θ > w_α + w_{b_l}. (ii) Each j in J is active in exactly one positive example r(j) and one negative
example s(j), and r: J -> P, s: J -> N are bijections (both sides have 2K elements). Put τ(r(ρ(j))) = r(j) and τ(s(ρ(j))) = s(j).
Then x^{τ(e)}_j = 1 iff τ(e) in {r(j), s(j)} iff e in {r(ρ(j)), s(ρ(j))} iff x^e_{ρ(j)} = 1. ∎

## 3. Main theorems

**Theorem 1 (deterministic, worst case).** Let K = 1 (4 inputs, 4 examples, positive weights 1,1,2,1). For every family (g_i),
every H and every schedule s there are a class-preserving order and a labelling on which training fails. If all g_i are equal,
one of any two orders σ, τσ fails, where τ exchanges the two positive examples and exchanges the two negative examples.
With T = 4 and one g, the rule fails on (1101, 1010, 1001, 0010) or on (1010, 1101, 0010, 1001).
For an infinite schedule there is one fixed order and labelling for which the classifier is wrong at infinitely many times T.

*Proof.* By Lemma 1(ii) with ρ = (a b), replacing σ by τσ exchanges the histories of inputs a and b. If the g_i differ, also
replace π by ρ^{-1}π. In both cases w_a and w_b are exchanged. Success in both runs would give w_a > w_b and w_b > w_a.
For the last claim, one of the two runs fails at each T, so one of them fails for infinitely many T. ∎

**Theorem 2 (randomized, sharp).** For every K ≥ 1, every randomized clamped local rule, every H, every T and every
exchangeable law of the training sequence,

  Pr[training solves T_K] ≤ 1 / C(2K, K), with C(2K,K) = (2K)!/(K!)^2.

No bound on the weights or the margin is assumed. So with n = 2K+2 inputs and 2n-4 examples the failure probability is at least
1 - 1/C(n-2, (n-2)/2): 1/2 for n = 4, 5/6 for n = 6, and 1 - O(√n 2^{-n}) in general.
The bound is attained: for a single pass in uniformly random order with a fixed label sequence there is one deterministic g, with
constant threshold 5/2, that succeeds with probability exactly 1/C(2K, K). A rule that ignores all later passes attains it for many passes.

*Proof.* Fix T and ω. For ρ in Sym(J) take τ_ρ from Lemma 1 and replace (e_t, π) by (τ_ρ(e_t), ρ^{-1}π). The law is unchanged, and labels are
unchanged. For j in J the new weight is
w'_j = g_{π^{-1}(ρ(j))}( (x^{τ_ρ(e_t)}_j, y^{e_t})_t ) = g_{π^{-1}(ρ(j))}( (x^{e_t}_{ρ(j)}, y^{e_t})_t ) = w_{ρ(j)}.
(With one common rule π may be fixed: permute the private seeds ω_i, i.i.d. and independent of the examples, along with the channels.
The law is again unchanged, and w'_j = w_{ρ(j)} holds with the permuted seeds.) So the success probability equals the mean over (e_t), π and uniform ρ of the
indicator of success in the transformed run. For fixed (e_t), π, Lemma 1(i) says that success at ρ requires
min_k w_{ρ(a_k)} > max_l w_{ρ(b_l)}, so ρ({a_1..a_K}) must be the set of the K largest values of w on J, which is one fixed K-set
(or none, if there is a tie at the cut). At most (K!)^2 of the (2K)! permutations do this. Average over ω.
*Attained.* α, β and the inputs of J have counts (2K, K), (K, 0) and (1, 1). Let g = 1 on the first two types. On type (1,1) let g = 2 if the
single positive activation falls in the first K positive presentations, else g = 1. If the a_k take the first K positive places,
an event of probability 1/C(2K,K), the weights are the solution of Section 2. ∎

**Corollary 3 (no learning in the limit, and error rate).** In the setting of Theorem 2:
(i) for i.i.d. examples the probability that the classifier is correct on the support for all large T is at most 1/C(2K,K);
unlimited data does not help.
(ii) The expected fraction of misclassified examples of T_K (under i.i.d. sampling, the expected population error) is at least

  ε_K = 1/4 - (4^K / C(2K,K) - 1) / (8K) = 1/4 - O(K^{-1/2}),  with ε_1 = 1/8,

for every T, every rule and every H. The equal weights w = 1, θ = 3/2 have error exactly 1/4, so 1/4 is the right limit for this family.

*Proof.* (i) The events "correct for all T ≥ T_0" increase in T_0 and each has probability at most 1/C(2K,K).
(ii) Put t = Θ - w_α. Example {α, a_k} is wrong if w_{a_k} ≤ t, and {α, b_l} is wrong if w_{b_l} ≥ t. Order the inputs of the original run by weight w,
largest first, with ties broken by a fixed order of the inputs i = ρ(j) of that run, so that the order does not depend on ρ. The number of errors is at least K - max_{r ≥ 0}(#a - #b among the first r). (At a tie with t the left side only grows.)
Under the averaging over ρ the sequence of letters a, b along this order is a uniform arrangement of K letters a and K letters b.
So the maximum is that of a ±1 bridge M of length 2K, for which reflection gives Pr[M ≥ r] = C(2K, K+r)/C(2K, K), hence
E M = Σ_{r≥1} C(2K,K+r)/C(2K,K) = (4^K/C(2K,K) - 1)/2. Divide K - E M by 4K. For the equal weights only the K examples {α, b_k} are wrong. ∎

(The bound on errors uses Θ, w_α of the transformed run, which may change with ρ; the maximum over r covers every value of t.)

**The 14-example task with 5 inputs.** Take the positive examples {0,i} for i = 1..4 and three copies of {1,2,3,4}, and the negative examples {i,j,k} for the four triples in 1..4 and three copies of {0}, with solution w = (3,1,1,1,1), θ = 7/2 (`sim/example5.py`). All inputs have counts (4, 3), and an equal weight c would need
2c > θ > 3c and θ > c, which is impossible, so Theorem 4 below applies. T_1 is smaller and gives the constant 1/2.

## 4. Which tasks can a clamped rule always learn

**Theorem 4 (characterization).** Let 𝓕 be a set of tasks with n inputs, closed under relabelling of inputs and under reordering of examples.
The g_i know n and the schedule and see their history, but are not told which task of 𝓕 is shown. Consider one pass over the list (or any fixed schedule that shows each example equally often). Equivalent are:
(A) some clamped local rule (g_i), H succeeds on every task in 𝓕;
(B) some clamped local rule with one common g succeeds on every task in 𝓕;
(C) there is a function f(p, q; m+, m-) such that for each task in 𝓕 the weights w_j = f(p_j, q_j; m+, m-) solve it with some threshold.
The equivalence also holds
* with H restricted to functions of the label sequence, if in (C) the threshold is a function of (m+, m-);
* with all weights ≥ 0 in (A), (B) and f ≥ 0 in (C);
* for randomized rules that succeed with probability 1 on every task of a countable 𝓕.
In particular, for a single task (with its orders and labellings), a rule exists iff it has a solution in which inputs with equal counts have equal weights.
If there is none, every randomized rule fails with probability at least 1/(n! m+! m-!) for uniform order and labelling, and at
least 1/(m+! m-!) if all g_i are equal and all randomness is shared. Here the order is uniform in G or in Sym(m), the same in all epochs.

*Proof.* (C) ⇒ (B): the counts and m± are functions of a channel's own history (divide by the number of repetitions). (B) ⇒ (A) is trivial.
(A) ⇒ (C): fix m± and present positives first. For a task in 𝓕, a class-preserving order σ and a labelling π, the run gives
w_j^{σ,π} = g_{π^{-1}(j)}(c_j∘σ∘s), and (w^{σ,π}, Θ^{σ,π}) solves the task. The set of solutions (w, θ) of a task is convex, so the
average over σ in G and π in Sym(n) is a solution. Its weights are

  w̄_j = (1/n) Σ_i (1/|G|) Σ_σ g_i(c_j∘σ∘s).

As σ runs over G, c_j∘σ runs uniformly over all 0/1 columns with p_j ones in P and q_j ones in N. So w̄_j is a function of
(p_j, q_j; m+, m-) only, the same function for all tasks. If H depends on the labels only, the average threshold is H(labels), a function
of m±. Averages of nonnegative weights are nonnegative. A rule that succeeds almost surely on countably many tasks and finitely many
runs of each does so for some fixed ω.
Last claim: for fixed ω at least one of the equally likely pairs (σ, π) fails, since otherwise (A) ⇒ (C) applies. With equal g_i, no average over
π is needed. ∎

**Remarks.** 1. (C) is a linear feasibility problem for a finite 𝓕. For one task, it asks for separability after inputs with equal counts have been summed.
2. *Tasks that are learnable one by one need not be learnable by one rule.* With n = 5, m± = 2 take
A: positive 11001, 10110, negative 10001, 00110; B: positive 11011, 10100, negative 10011, 00100. Both have the counts (2,1), (1,0), (1,1), (1,1), (1,1),
both have positive solutions, and both have count-based solutions. But the second positive minus the first negative example forces f(1,1) > 0 in A and
f(1,1) < 0 in B. So no clamped rule learns both under all orders and labellings, and no rule with one common g learns both under all orders. B alone has no count-based solution with f ≥ 0.
3. *One example in a class.* If m+ = 1, f = 1 for p = 1 and f = -1 for p = 0 solves every such task with distinct x^P and negatives: for the positive x and a
negative u, f·x - f·u is the Hamming distance of x and u. If m- = 1, use f = 1 for q = 0 and f = -1 for q = 1. For nonnegatively learnable
tasks, f = 1 for p = 1 (or q = 0) and 0 otherwise also works, since then no positive example is contained in a negative one. The threshold here
depends on the data. So a failure needs at least two examples in each class.

## 5. Smallest failing tasks

"Failing" means learnable, but no clamped local rule succeeds for all orders and labellings.

**Theorem 5.** (i) Every failing task has m ≥ 4 examples, with at least two in each class.
(ii) With weights of any sign, the smallest number of inputs is 3. The task: positive 100, 011; negative 000, 110; solution w = (2, -2, 4), θ = 1.
It has 4 examples, so it is minimal in both parameters. In the setting of Theorem 2, every randomized rule fails on it with probability at least 1/2.
(iii) Among nonnegatively learnable tasks the smallest number of inputs is 4, and T_1 (4 inputs, 4 examples) is minimal in both parameters.
With 3 inputs, for every nonnegatively learnable task there is a clamped rule with nonnegative weights that always succeeds on it.

*Proof.* (i) is Remark 3 with Theorem 4.
(ii) The solution gives the sums 2, 2 and 0, 0. Solutions satisfy w_1 > θ > 0 and w_1 + w_2 < θ, so w_1 > 0 > w_2. The counts of inputs 1 and 2 are
both (1, 1), and exchanging the two positive examples exchanges columns 1 and 2. The argument of Theorem 2 with ρ = (1 2) gives 1/2.
For n = 1 nothing is to show. For n = 2, if the counts of the two inputs differ, f can take any two values. If they agree, 10 and 01 occur equally often in P
and equally often in N. The list is then symmetric under the exchange of the inputs, and averaging a solution with its mirror image gives equal weights.
(iii) T_1 fails by Theorem 1. For n ≤ 3 an exact exhaustive check is used, with this finite reduction. A nonnegatively learnable task is contained in a
threshold function F on {0,1}^n with weights ≥ 0. Let Π be the partition of the inputs by counts. The nonnegative multiplicities on F^{-1}(+) with
equal counts inside the blocks of Π are closed under addition, so there is a largest support S+, and likewise S-. The supports of the task lie in S+ and S-.
If the task has no solution that is constant on the blocks of Π, neither has (S+, S-). `check_minimal.py` runs over all functions F (20 for n = 3)
and all Π, computes S±, and finds a solution that is constant on blocks, with weights ≥ 0, in every case. Each linear program is certified by an exact
rational solution or an exact Farkas vector. ∎

## 6. Spiking neurons

**Neuron.** Trials have a window [0, L] and start from rest. Channel i has a presynaptic spike train X_i. With output spikes S so far the potential is

  V(t) = b_S(t) + Σ_i w_i φ_S(X_i)(t),

affine in w for fixed S. Before the first output spike, φ(X)(t) = (ε*X)(t) with a kernel ε ≥ 0 that is the same for all channels. This covers the spike
response model (φ_S = ε*X, and b_S contains the after-potentials) and the leaky integrate-and-fire neuron with hard reset (φ_S counts only the drive since the last
output spike). Short-term synaptic dynamics may be included if they are identical in all channels. The neuron spikes at every time outside refractoriness at which
V ≥ ϑ, and spike times are attained: V(t) ≥ ϑ at the first of them.

**Clamped training.** In each trial the output spikes are exactly the teacher spikes, a train S^y that depends on the label y only. Undriven spikes
are suppressed and resets follow the teacher. A *clamped synaptic plasticity rule* gives channel i a final weight that is an arbitrary function
of its own presynaptic spike times and the teacher spike times over the whole training, its own initial state, and random seeds. This includes pair and triplet
STDP with any interaction scheme, additive or weight-dependent, with hard or soft bounds, any eligibility trace, and any homeostasis driven by these signals.
Not included are rules that use the membrane potential, undriven output spikes, a reward or error signal, or other synapses.

**Encoding.** Input j active: one spike at time 0. Inactive: no spike. Teacher: one spike at time t_0 for positive examples, none for negative ones.
A trained neuron *succeeds* if, without teacher, it fires in every positive trial and stays silent in every negative trial.

**Theorem 6.** For the task T_K in this encoding:
(i) *Implementable.* For ε with maximum 1, 2s < ϑ < 3s and b_S = 0 before the first spike, the weights s(1, 1, 2, 1) (pattern as in Section 2) succeed. All positive trials have
the first spike at the same time t_0 = min{t : 3sε(t) ≥ ϑ}. If the after-potential prevents a second spike, the output equals the teacher exactly. For the
leaky integrate-and-fire neuron with instantaneous synaptic jumps and reset to 0 this holds with t_0 = 0.
(ii) *Not learnable.* Every clamped synaptic plasticity rule, possibly different per synapse and randomized, succeeds with probability at most 1/C(2K,K) for
uniformly random order and labelling, for any number of trials, any schedule as in Section 1 and any threshold ϑ. For K = 1 (4 synapses,
4 patterns) and one common deterministic rule with equal initial states, it fails on one of the two orders in Theorem 1.

*Proof.* (i) The drive is 3s ε(t) in positive and 2s ε(t) < ϑ in negative trials.
(ii) In a trial, the presynaptic train is a function of the bit x_j and the teacher train a function of y. So the final weights have the form of
Section 1. It remains to replace Lemma 1(i). In success, {α, a_k} fires; at its first spike time t, b(t) + ε(t)(w_α + w_{a_k}) ≥ ϑ, where b is b_S for S empty. The trial {α, b_l}
is silent, so b(t) + ε(t)(w_α + w_{b_l}) < ϑ at the same t. Subtract: ε(t)(w_{a_k} - w_{b_l}) > 0, so w_{a_k} > w_{b_l}. The proof of Theorem 2 applies unchanged. ∎

If success demands the first spike of positive trials at the prescribed time t_0, part (ii) with random labelling also holds for kernels that differ between
channels, with any sign: apply the argument to the products of weight and kernel value at t_0, which move with the channel.

**Theorem 7 (general spike patterns).** Let a spike task be a list of patterns (X^e_1, ..., X^e_n) with finite target trains S^e. For input j let the histogram h_j count,
for each target train S and each presynaptic train X, the patterns e with S^e = S and X^e_j = X. Let the schedule show every pattern equally often. Then some clamped rule reproduces all targets exactly after
training in every target-preserving order and every labelling iff there are weights that reproduce all targets with w_j = f(h_j), so that inputs with equal
histograms have equal weights.

*Proof.* The free neuron reproduces S^e iff the potential V^e computed with the output S^e satisfies V^e(t) < ϑ at all times in [0, L] outside S^e and outside refractoriness, and V^e(t) ≥ ϑ on S^e.
To see this, go through the spikes in order: up to the next target time, the free and the clamped potential agree. With S^e fixed, the resets do not depend on w,
so V^e(t) is affine in w. The conditions define a convex set. Average the final weights over the orders that permute patterns with equal target and over all labellings,
as in Theorem 4; the average for input j depends on h_j only. Conversely, f(h_j) is computed from the channel's own history. ∎

A task with one pattern per target has only one relevant order, and inputs with equal histograms are then identical. Such a task, if it is implementable, is always learnable by some clamped
rule made for it. The two-pattern example of the 2005 paper is of this kind: it defeats STDP, not all clamped rules.

**Relation to the 2005 formulation** (Neural Computation 17, 2337, Section 3 and Appendix B). The conjecture there concerns STDP with clamped output. It
asks for convergence from *any* initial weights, and only for transformations that some weight setting implements *and that are stable under the rule* (an
equilibrium point there).

| | 2005 | here |
|---|---|---|
| rules | pair STDP with hard bounds, acting on weights or release probabilities | every clamped rule local to the synapse, randomized too |
| initial weights | some start fails | any start, chosen by the rule |
| order of the patterns | any sequence with sufficiently many positive trials | random, or the worse of two orders |
| target | implementable by weights stable under STDP | implementable; stability is not required |

Theorem 6 therefore does not contain the 2005 statement: for a given rule, T_K may have no solution that is stable under the rule. For example, for well
separated trials and t_0 > 0, additive pair STDP only potentiates here, and every input is active in a positive trial. Its only fixed point has all weights at the
upper bound, which does not solve T_K, so T_K is outside the scope of the 2005 conjecture for this rule. The two statements meet as follows.

**Corollary 8.** Let a common deterministic clamped rule have a solution of T_1 that is stable under it for all orders (a fixed point). Then the
convergence statement in the 2005 form is false for this rule: from every initial state in which synapses a and b start equal, training fails on at least
one of the two orders at every time T, and on one fixed order at infinitely many T, although a stable solution exists.
(Theorem 1 with these initial states.)

*Example.* A bistable synapse: each presynaptic spike followed by a teacher spike in the same trial changes w by η w(w - 1/2)(1 - w), with a small η > 0. The weights
(α, β, a, b) = (1, 1, 1, 0) with θ = 3/2 solve T_1, and they are an attracting fixed point for every order. From equal initial weights of a and b the rule fails: both
synapses are active in exactly one positive trial per epoch, so their weights are equal at the end of every epoch, and equal weights do not solve T_1.

## 7. One bit of error feedback is enough

**Theorem 9 (projected perceptron).** Let B ⊆ R^n be a product of closed intervals, possibly unbounded (sign constraints, upper bounds). Let u in B and θ_u satisfy
y^e(u·x^e - θ_u) ≥ γ > 0 for all examples, with y^e = ±1. Let R² = max_e(|x^e|² + 1) and 0 < η < 2γ/R². Start at any w(0) in B and any θ(0). At each presentation the synapses receive
one extra bit, whether the current output is wrong (y(w·x - θ) ≤ 0). If it is wrong, set

  w_i <- proj_{B_i}(w_i + η y x_i),  θ <- θ - η y,

otherwise change nothing. Then for every sequence of examples the number of errors is at most

  (|w(0) - u|² + (θ(0) - θ_u)²) / (η(2γ - ηR²)).

So if every example recurs infinitely often, the rule reaches a solution in B after finitely many changes. If B is a cone, such as w ≥ 0 or any choice of signs, every η > 0 works,
and from zero the number of errors is at most R²(|u|² + θ_u²)/γ².

*Proof.* Write v = (w, θ), z = (x, -1), v* = (u, θ_u). Projection onto B × R acts per coordinate, is nonexpansive and fixes v*. At an error,
|v' - v*|² ≤ |v + ηyz - v*|² = |v - v*|² + 2η y z·v - 2η y z·v* + η²|z|² ≤ |v - v*|² - 2ηγ + η²R².
Sum over the errors. If B is a cone, λv* is admissible with margin λγ for every λ > 0. From zero, the bound becomes λ²|v*|²/(η(2λγ - ηR²)); take λ = ηR²/γ. ∎

For B = R^n this is the classical perceptron convergence theorem; the sign-constrained form is also classical (cited in Section 3 of the 2005 paper).

**Remark.** The update of synapse i uses only x_i, y and the shared bit "the undriven output was wrong". By Theorem 2, without the bit, no local rule can do this, not
even with a threshold trained with full information. So one broadcast bit per presentation turns T_K from success probability at most 1/C(2K,K), for every T, into
success after a finite number of epochs that Theorem 9 bounds, for every order (and with probability 1 as T → ∞ for i.i.d. examples).
For the spiking task of Section 6 the bit is "the neuron without teacher would have responded wrongly", and Theorem 9 applies to the drive w·x with a fixed positive
threshold after the scaling of Theorem 6(i): keep θ fixed, use z = x and v* = u. The first error bound then holds with R² = max|x|² and η < 2γ/R². The statement for cones does not transfer, since θ is fixed
and (w, θ) cannot be rescaled: the step size must be small enough.

**Scope.** The bound concerns rules whose only shared signals are the labels and a seed. Input-side broadcasts, such as the number of active inputs per pattern, are extra signals and are not covered.
