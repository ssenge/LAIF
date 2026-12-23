# Sigmoid neurons simulated by threshold neurons and fair coins

23 December 2026

In the stochastic spiking network model of [1] a neuron fires with probability 1/(1 + e^{−x/λ}), where x is its potential minus its bias. The networks in [1] use this function only in two ways: as a threshold gate, and as a fair coin at potential 0. In [1, Section 2.2] it is stated as an interesting open question "if there are any problems which require using the full power of the sigmoidal probability function". On this page every network of sigmoid neurons is simulated by threshold gates and fair coins, in the same number of rounds after a start of four rounds. The number of neurons grows by a factor that is polylogarithmic in the number of neurons, the number of rounds and the inverse error. So for polynomially many rounds and an inverse polynomial error, the full sigmoid can save at most a polylogarithmic factor in the number of neurons and four rounds.

| | Previous best bound | Here | Status |
|---|---|---|---|
| Threshold neurons and fair coins that simulate N sigmoid neurons for T rounds with total variation error ε | none stated for these neurons; threshold circuits with independent logistic random biases in [1, Section 4.2] | O(N log³(2NT/ε)), four more rounds | Proof.paper |

To our knowledge the statement is new. It is an upper bound only. Whether a polylogarithmic factor is needed is not answered here.

## Model and statement

The network works in rounds. A neuron u has a bias b(u), and every edge (v, u) has a real weight w(v, u). Every neuron has only outgoing weights ≥ 0 or only outgoing weights ≤ 0. Let x_u(t) = Σ w(v, u) − b(u), where the sum is over the neurons v that fired in round t − 1. Given round t − 1 all neurons act independently of each other in round t. The inputs are neurons whose firing is prescribed, by any rule, also a random one, that depends only on the past of the inputs and of the neurons of G and is independent of the coins.

- A *sigmoid neuron* fires in round t with probability σ(x_u(t)/λ), where σ(y) = 1/(1 + e^{−y}) and λ > 0.
- A *threshold neuron* fires if x_u(t) > 0 and is silent if x_u(t) < 0. For x_u(t) = 0 any rule is allowed, also a random one that is independent of the coins.
- A *coin* has no incoming edges and fires with probability 1/2 in every round.

**Theorem.** *Let G be a network with N ≥ 1 sigmoid neurons, and let T ≥ 1, 0 < ε < 1 and m = ⌈log₂(NT/ε)⌉ ≥ 1. There is a network G' that contains the neurons of G as threshold neurons, with the same inputs, weights and biases, and in addition O(N m³) coins and O(N m²) threshold neurons, such that the following holds. Take any state of G' in round 0, and any round t₀ ≥ 4. Given the states of the inputs and of the neurons of G in the rounds up to t₀, the distribution of these states in the rounds t₀ + 1, ..., t₀ + T differs by at most ε in total variation from that in G, continued from the same history.*

The new neurons have no incoming edges from G or from the inputs, so they only produce noise. In [1] all biases are ≥ 0. Here the neurons of G keep their biases, but some of the new neurons have negative ones.

**Corollary (start with silent neurons).** *Let G start with all neurons silent except the inputs, and let the inputs be fixed. Then there is a network G'' of the same size as G' up to four neurons, such that the states of the neurons of G in the rounds 4, 5, ..., 4 + T of G'' and in the rounds 0, 1, ..., T of G have the same distribution up to ε in total variation. So if the outputs of G solve a problem with error probability δ within T rounds, those of G'' solve it with error probability at most δ + ε, four rounds later.*

*Proof.* Add a chain c_1, ..., c_4 to G', where c_1 has bias −1 and no incoming edges, and c_i for i ≥ 2 has bias 1 and an edge of weight 2 from c_{i−1}. If all neurons start silent, then c_4 is silent in the rounds 0 to 3 and fires in every round from round 4 on. Let C be larger than λ2^{M+2} plus the sum of all positive weights into any neuron of G, with the number M from below. Every neuron u of G gets an edge of weight C from c_4, and its bias is raised by C. In the rounds 1 to 4 its potential is then below its bias, so it is silent. From round 5 on the two changes cancel. So in round 4 the neurons of G are in the initial state of G, and the theorem with t₀ = 4 gives the claim. ∎

## The noise of one neuron

Let Z be a logistic random variable, P(Z ≤ z) = σ(z). Since Z is symmetric, a neuron that fires exactly when x_u(t) + λZ > 0, with a fresh Z in every round, fires with probability σ(x_u(t)/λ). This is the view of [1, Section 4.2], where a network with fixed inputs is written as a threshold circuit with logistic random biases. The noise Z does not depend on the state of the network, so it can be prepared in advance. The two lemmas show how to do this with few coins.

**Lemma 1.** *Let E_1, E_2, ... be independent exponential random variables with mean 1, let A be independent of them with P(A = a) = 2^{−a} for a ≥ 1, and let S = ±1 be a fair sign that is independent of A and of all E_i. Then S · max(E_1, ..., E_A) has the logistic distribution.*

*Proof.* Let z ≥ 0 and F = 1 − e^{−z}. The maximum is at most z with probability Σ_{a ≥ 1} 2^{−a} F^a = F/(2 − F) = (1 − e^{−z})/(1 + e^{−z}) = 2σ(z) − 1. This is P(|Z| ≤ z) for a logistic Z, which is symmetric. ∎

**Lemma 2 (known).** *Let B_k, k ∈ ℤ, be independent bits with P(B_k = 1) = p_k = 1/(1 + e^{2^k}). Then Σ_k 2^k B_k has the exponential distribution with mean 1.*

*Proof.* The sum over k ≥ −K of 2^k B_k is a multiple j2^{−K}. It has a given value with the probability Π_{k ≥ −K} (1 − p_k) · Π_{k: B_k = 1} p_k/(1 − p_k) = c_K · Π_{k: B_k = 1} e^{−2^k} = c_K e^{−j 2^{−K}}, where c_K > 0 since Σ_{k ≥ 0} p_k is finite. So this sum has the geometric distribution of ⌊2^K E⌋/2^K for an exponential E with mean 1. The terms with k < −K add at most 2^{−K}, and K → ∞ gives the claim. ∎

**Approximation.** Let η = 2^{−m} ≤ ε/(NT), and

- g = m + 2, the largest number of exponential variables that is used,
- K = m + 1 and M = ⌈log₂(2m + 4)⌉, so the digits k = −K, ..., M are used, and D = K + M + 1 is their number,
- c = m + 2 + ⌈log₂(gD)⌉, the number of coins for one digit.

Let B̃_k be 1 with probability p̃_k = ⌊2^c p_k⌋/2^c instead of p_k, let Ẽ_i = Σ_{k=−K}^{M} 2^k B̃_{i,k} for i ≤ g, and let Z̃ = S · max{Ẽ_i : i ≤ min(A, g)}.

**Lemma 3.** *There is a coupling of Z̃ with a logistic Z such that for every real x the events x + λZ > 0 and x + λZ̃ > 0 differ with probability at most η. The same holds if ties x + λZ̃ = 0 are resolved by any rule.*

*Proof.* Use the same A and S, and couple each B̃_{i,k} with B_{i,k} such that they differ with probability at most 2^{−c}. Consider the following events.

- A > g has probability 2^{−g} = η/4.
- For some i ≤ g a digit B_{i,k} with k > M is 1. Then E_i ≥ 2^{M+1} ≥ 4m + 8. This has probability at most (m + 2) e^{−4(m+2)} ≤ 2^{−(m+2)} = η/4.
- Some of the gD used digits differ. This has probability at most gD 2^{−c} ≤ η/4.

If none of them happens, then 0 ≤ E_i − Ẽ_i ≤ 2^{−K} for all i ≤ A, so |Z − Z̃| ≤ 2^{−K}. Then the two events, also with any rule for ties, can differ only if |x/λ + Z| ≤ 2^{−K}. The density of Z is at most 1/4, so this has probability at most 2 · 2^{−K}/4 = η/4. ∎

## The network

For every neuron u of G and every round t we need a variable Z̃ that is independent of all others. The following neurons belong to u. All of them work in every round, and the values for round t pass through the layers in the rounds t − 4, ..., t − 1. Let W = 2^{M+2}, which is larger than every Ẽ_i + 1.

- *Round t − 4, coins:* c coins for each pair (i, k), g − 1 coins f_1, ..., f_{g−1}, and one coin for the sign.
- *Round t − 3, digits:* for each (i, k) a neuron that fires if and only if the number with the binary digits given by its c coins is at least 2^c − ⌊2^c p_k⌋. Its probability is p̃_k. For each i a neuron a_i that fires if and only if f_1, ..., f_{i−1} all fire, which means A ≥ i (a_1 always fires). The sign is copied.
- *Round t − 2, comparisons:* let V_i = Ẽ_i + W a_i. For i < j one neuron fires if and only if V_i ≥ V_j, and one if and only if V_i < V_j. The digits and the sign are copied.
- *Round t − 1, selection:* exactly one i wins all its comparisons, the smallest i with the largest V_i. Since a_1 fires, it has a_i = 1. So Ẽ_i is the maximum over i ≤ min(A, g). For each (i, k) one neuron h⁺_{i,k} fires if and only if i wins its g − 1 comparisons, digit (i, k) is 1 and the sign is +, and one neuron h⁻_{i,k} does the same for the sign −.
- *Round t:* u gets the additional edges w(h⁺_{i,k}, u) = λ2^k and w(h⁻_{i,k}, u) = −λ2^k. So its potential minus its bias is x_u(t) + λZ̃.

Each of these conditions compares a sum with integer or dyadic values with a threshold, so the threshold can be put between two possible values, and ties occur only in the neurons of G. In the comparisons digits and the a_i are needed with both signs of the weight. So there are two copies of them, one with positive and one with negative outgoing weights. The sign is needed in both ways in the selection, and it also has two copies. The two copies have the same incoming edges, and the sign and the digits that go directly to the selection have positive weights there except for the copy of the sign that blocks h⁻. All other weights between the new neurons are positive.

*Proof of the theorem.* For one neuron of G the network has gDc + g coins, O(gD) digit neurons and their copies, g(g − 1) comparison neurons and 2gD selection neurons. Here g, D and c are O(m). This gives O(m³) coins and O(m²) threshold neurons.
Let t₀ ≥ 4. The noise for the rounds t > t₀ comes from the coins in the rounds t − 4 ≥ 1, so it does not depend on the initial state. Every coin firing is used for one neuron and one round only. So the variables Z̃_u(t) for t > t₀ are independent of each other and of everything that the neurons of G did up to round t₀, which depends on coins up to round t₀ − 4 and on the initial state. Give the network G the noise Z_u(t) of Lemma 3, coupled for each u and t. Continue both networks from the same history up to round t₀. As long as the states of the neurons of G are equal in both networks, the inputs and the values x_u(t) are equal, and in the next round each neuron differs with probability at most η. So the states differ somewhere in the T rounds with probability at most NTη ≤ ε. ∎

## Simulation

`sim/noise.py` builds the noise circuit of one neuron, checks for random coins that the layers compute Z̃, computes the distribution of Z̃ exactly for small m, and compares the firing probability with σ for all x at which the difference can be largest. The difference stays below 2^{−m}.

`sim/start.py` runs a network of 53 neurons for which the first four rounds matter. Without the chain of the corollary a neuron with a strong self-loop gets stuck in a state that the sigmoid network does not reach. With the chain the mean activities of both networks agree.

## References

1. N. Lynch, C. Musco, M. Parter. Neuro-RAM unit with applications to similarity testing and compression in spiking neural networks. arXiv:1706.01382, 2017.
