# Approximate spike counting with O(log log t + log log(1/δ)) auxiliary neurons

8 December 2026

An approximate neural counter reads one input neuron x for t rounds and shows, in every round, a
constant-factor approximation of the number of spikes of x so far, with probability at least
1 − δ. In [1] such a counter is built from O(log log t + log(1/δ)) deterministic threshold gates
and one random spiking neuron as auxiliary neurons. This note shows that the same network, with a
larger counting base and a different switch point, needs only O(log log t + log log(1/δ))
auxiliary threshold gates. The change is in the analysis: the level of the counter is governed by
a sum of independent geometric variables, and the tail bounds of [2] for such sums replace the
variance bound. For counters in the streaming model the base 1 + Θ(1/log(1/δ)) and the resulting
O(log log n + log log(1/δ)) bits of memory are known from [3]; the contribution here is the
transfer to the neural counter of [1], where the random neuron gives the increment probability
1/(1 + α^Z) and some spikes are ignored. Neural counters also serve as modules of the
streaming networks of [4], which use the exact counter. To our knowledge this bound on the number of neurons is
new.

| Quantity | Previous best bound | Here | Status |
|---|---|---|---|
| Auxiliary threshold gates of an approximate neural counter for t rounds with error probability δ, beside one random spiking neuron | O(log log t + log(1/δ)) [1, Thm 4] | O(log log t + log log(1/δ)) (Theorem 1) | Claim; assuming the wiring properties (P1) to (P4) of the counter of [1] |
| Counting base α of the counter | 1 + Θ(δ) [1] | 1 + 1/(6 ln(2/δ)) | Claim |
| Probability that the estimate is off by more than a factor 8 | | at most e^{−0.179/a} + e^{−1/(4a)} for base 1 + a (Lemma 2) | Claim; exact numerical check |

## Model and the counter of [1]

The model is that of [1]: neurons fire in synchronous rounds, a deterministic threshold gate
fires if its potential (the weighted sum of the spikes of the previous round minus its threshold)
is at least 0, and a random spiking neuron fires with probability 1/(1 + e^{−pot}).

The counter of [1, Appendix C] has two parts. A deterministic counter counts the first s spikes
exactly. From then on a second deterministic counter holds a level Z, which starts at a value c.
One random spiking neuron reads the level and fires with probability 1/(1 + α^Z), and a spike of
x raises the level by one if this neuron fired. While the level counter updates, a wait timer
blocks further spikes of x. The output is computed from α^Z/(α − 1). We use the following
properties of this wiring. They are taken from the description in [1], where the delay of the
switch and the wait windows may be lengthened by a constant number of rounds so that the random
neuron always reads a settled level; they do not depend on the values of α, c and s.

- (P1) Up to the switch the output is a constant-factor approximation as in [1], and
  the switch happens after at least s spikes and at most s + W₀ spikes, with W₀ = O(log s).
- (P2) After the switch every spike of x is either ignored or is an *attempt*; an attempt at
  level j raises the level to j + 1 with probability 1/(1 + α^j), independently of all earlier
  rounds.
- (P3) Spikes are ignored only in a window of at most W rounds after each increment, where
  W = O(log K) and K is the largest level the counter can hold.
- (P4) The network has O(log s + log K) auxiliary threshold gates and one random spiking
  neuron, beside the log t output neurons.

## Result

Write α = 1 + a and N(k) = (α^k − 1)/a.

**Theorem 1.** Assume (P1) to (P4). For every t and every δ ∈ (0, 1/2) there is an approximate
neural counter for t rounds with error probability δ that has O(log log t + log log(1/δ))
auxiliary deterministic threshold gates and one random spiking neuron. It is the network of [1, Thm 4] with a = 1/(6 ln(2/δ)), with
c the least integer such that N(c) ≥ max(16 + 8W₀, 5(W + 1)/a, 1/a), and with s the largest power of two that is at most N(c).

**Lemma 2 (tails of the level).** Let 0 < a ≤ 1, let α^c ≥ 2, let s ≤ N(c) ≤ 2s and
N(c) ≥ max(16 + 8W₀, 5(W + 1)/a). Assume (P2) and (P3), and let Z be the level after n ≥ s spikes
of x, of which at least s came before the switch and at most s + W₀. Then

P(N(Z) > 8n) ≤ e^{−0.179/a} and P(N(Z) < n/8) ≤ e^{−1/(4a)}.

## Proofs

**Geometric sums.** Let G_j be the number of attempts the counter spends at level j. By (P2) the
G_j are independent and geometric with success probability p_j = 1/(1 + α^j), so E G_j = 1 + α^j.
For k > c the number of attempts needed to reach level k is S_k = G_c + ... + G_{k−1}, with

μ_k = E S_k = (k − c) + N(k) − N(c),

and the least success probability is p_{k−1}. By [2, Thm 2.1 and Thm 3.1], for λ ≥ 1 and for
λ ≤ 1 respectively,

P(S_k ≥ λ μ_k) ≤ e^{−p_{k−1} μ_k (λ − 1 − ln λ)},  P(S_k ≤ λ μ_k) ≤ e^{−p_{k−1} μ_k (λ − 1 − ln λ)}.

For k > c we have α^{k−1} ≥ α^c ≥ 2, so α^k − 1 ≥ α^k/2 and 1 + α^{k−1} ≤ 2α^{k−1}, and hence

p_{k−1} N(k) ≥ α/(4a) ≥ 1/(4a).  (1)

**Proof of Lemma 2, first bound.** Let k be the least level with N(k) > 8n. Since
8n ≥ 8s ≥ 4N(c), k > c. If N(Z) > 8n then Z ≥ k, so S_k is at most the number of attempts, which
is at most n − s < N(k)/8. Also μ_k ≥ N(k) − N(c) ≥ N(k) − 2n > (3/4) N(k). So S_k ≤ λ μ_k with
λ ≤ 1/6, where λ − 1 − ln λ ≥ ln 6 − 5/6 > 0.958. With (1) the exponent is at least
(3/4) · 0.958/(4a) > 0.179/a.

**Second bound.** Let k be the least level with N(k) ≥ n/8. If k ≤ c the event is empty, since
Z ≥ c. Otherwise put M = N(k). From N(k − 1) < n/8 and N(k) = α N(k − 1) + 1 we get
n > 8(M − 1)/α ≥ 4M − 4. If N(Z) < n/8 then Z ≤ k − 1, so at most k − 1 − c increments
happened, and by (P3) the number m of attempts is at least n − s − W₀ − W(k − c). With
J = W₀ + (W + 1)(k − c),

m ≥ m₀ := 4M − 4 − s − J  and  μ_k ≤ μ₀ := M − s + J  (as N(c) ≥ s),  and S_k > m.

We claim 4 + 2J ≤ M/2. First, 4 + 2W₀ ≤ N(c)/4 ≤ M/4, since M > N(c). Next,
α^k = 1 + aM and α^c = 1 + aN(c) give k − c ≤ log_α(M/N(c)) ≤ log₂(M/N(c))/a, because
ln(1 + a) ≥ a ln 2 for a ≤ 1. With log₂ x ≤ 0.531x and N(c) ≥ 5(W + 1)/a this gives
2(W + 1)(k − c) ≤ M/4.

The function g(μ) = m₀ − μ − μ ln(m₀/μ) decreases in μ on (0, m₀], and μ₀ ≤ m₀ by the claim, so
the exponent of the bound of [2] is at least p_{k−1} g(μ₀). Here m₀ − μ₀ = 3M − 4 − 2J ≥ 2.5M.
Since μ₀ ≤ 1.25M, m₀ ≤ 4M and μ ln(4M/μ) increases for μ ≤ 4M/e,
μ₀ ln(m₀/μ₀) ≤ 1.25M ln 3.2 < 1.454M. So g(μ₀) ≥ M, and by (1) the exponent is at least
1/(4a). ∎

**Proof of Theorem 1.** Take the parameters of the theorem. Then a ≤ 1, α^c = 1 + aN(c) ≥ 2 and
s ≤ N(c) ≤ 2s. For n ≤ s spikes the output is right by (P1). For n > s, Lemma 2 gives
n/8 ≤ N(Z) ≤ 8n with probability at least 1 − e^{−0.179/a} − e^{−1/(4a)} ≥ 1 − δ, since
0.179/a > ln(2/δ). The output of [1] uses α^Z/a = N(Z) + 1/a, and 1/a ≤ N(c) ≤ 2s ≤ 2n, so it is within
[n/8, 10n]. The copy of the level that the output reads may be one step behind, and the output
layer of [1] rounds to a power of two; both cost a constant factor. A level above the range of the
counter can only occur when N(Z) > 8n, which is part of the error event, so
K = c + log₂(1 + 8at)/a + 1 suffices.

Size. By the choice of c, N(c) ≤ α · max(16 + 8W₀, 5(W + 1)/a, 1/a) + 1, so
s = O(W₀ + W log(1/δ)) and c ≤ log₂(1 + aN(c))/a = O(log(1/δ) log(W + W₀)). With W₀ = O(log s)
and W = O(log K) this gives log s = O(log log(1/δ) + log log log t) and
log K = O(log log t + log log(1/δ)). The parameters exist, since W₀ and W grow only
logarithmically in s and K. By (P4) the number of gates is
O(log s + log K) = O(log log t + log log(1/δ)). ∎

## Numerical check

`sim/morris_tail.py` computes the exact distribution of the level by dynamic programming for
five parameter sets (δ from 0.25 to 10⁻⁴, n up to 300,000), with no ignored spikes for the upper
event and with every wait window fully used for the lower event. It asserts
P(N(Z) > 8n) + P(N(Z) < n/8) ≤ δ for every n, the two bounds of Lemma 2, and the tail bounds for
geometric sums on the exact distribution of S_k. The results are in `sim/results/morris_tail.csv`.

## Scope

- The network is that of [1, Appendix C]; only α, c and s differ. Properties (P1) to (P4) are
  assumptions on its wiring and timing, taken from [1], and are not proved here.
- The count is of auxiliary neurons, as in [1]; the log t output neurons come in addition.
- The constants of Lemma 2 are not optimized. In the numerical check the error probability is far
  below δ, so a larger base would also do.
- The approximation factor is a constant (8 for N(Z), a larger constant for the output of [1]).
- A lower bound on the number of neurons of an approximate counter is not part of this note.
- The proof is a written proof. The tail bounds are checked exactly by the script for the
  parameter sets named above.

## References

[1] Y. Hitron, M. Parter, Counting to ten with two fingers: compressed counting with spiking neurons, arXiv:1902.10369 (2019).

[2] S. Janson, Tail bounds for sums of geometric and exponential variables, Statistics and Probability Letters 135 (2018).

[3] J. Nelson, H. Yu, Optimal bounds for approximate counting, arXiv:2010.02116 (2020).

[4] Y. Hitron, C. Musco, M. Parter, Spiking neural networks through the lens of streaming algorithms, arXiv:2010.01423 (2020).

## Use of AI

This note was produced with Claude Fable 5.2 (Anthropic), which proposed the argument, wrote the proof and the script.
