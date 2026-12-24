# An expansion condition under which assemblies form

24 December 2026

In the assembly model of [1] the neurons of a brain area are joined by a random graph. A stimulus fires again and again, in each step the k neurons with the largest input fire, and connections between neurons that fire one after the other become stronger. It is asked in [1] (Section 6, question 4) which deterministic condition on the base graph is enough for an assembly to form, for example expansion with roughly uniform degrees, and whether local properties can replace global expansion.

Theorem 1 gives such a condition on the expansion. It holds for every stimulus that gives each neuron at least half of the expected input, also if it is chosen in dependence on the graph, and for every plasticity above a threshold that depends on the expansion. It applies to large firing sets only: for p ≤ 1/2 the condition implies k ≥ 33√n. Theorem 2 shows that equal degrees alone are not enough for such stimuli. The question whether local properties can replace expansion is not covered.

| Question | Previous best bound | Here |
|---|---|---|
| Condition on the base graph for an assembly | random graphs G(n,p) only [1], there with smaller k and β | every graph with ‖E − pJ‖ ≤ σ ≤ pk/33, for β ≥ 10.1(σ/(pk))^{2/3} and every stimulus with X_j ≥ pk/2 (Theorem 1) |
| Equal in-degrees and out-degrees without expansion | none stated | not enough for any 0 < β ≤ 1, for some graphs with p = 1/m ≤ 1/4 and some stimuli with X_j ≥ pk/2 (Theorem 2) |

## Model

The area has n neurons and a fixed directed graph with adjacency matrix E, where E_ij = 1 if there is an edge from i to j. J is the matrix of ones, 0 < p < 1, and σ is a number with ‖E − pJ‖ ≤ σ in the spectral norm. Small σ means expansion. Neuron j gets an input X_j from the stimulus at the start. All weights of edges are 1 at the start. A_0 = ∅, and at each time t ≥ 1 the set A_t of the k neurons with the largest input fires, where the input is the sum of the current stimulus input and of the weights of the edges from A_{t−1}. Ties are broken in any way. If j fires at time t, then its stimulus input and the weights of the edges from A_{t−1} to j are multiplied by 1 + β.

**Assumption.** X_j ≥ pk/2 for all j. Otherwise the X_j are arbitrary.

**Theorem 1.** *Let 0 < σ ≤ pk/33 and β ≥ 10.1(σ/(pk))^{2/3}. Let d = 64σ²/(β²p²k). Then |A_{t+1} \ A_t| ≤ 2^{−(t−1)}d for all t ≥ 1. So the firing set is constant after at most 2 + log₂ k steps, at most k + 2d neurons fire at all, and at least k − 2d neurons of A_1 fire in every step.*

By the assumptions 2d ≤ k/8, and 2d ≤ βk/8 for β ≤ 1. The sum of the squares of the entries of E − pJ is at least n² min{p, 1 − p}² and at most nσ², so σ ≥ √n min{p, 1 − p}, and σ ≤ pk/33 implies k ≥ 33√n for p ≤ 1/2. For the random graph G(n,p) with constant p, σ is of order √(pn) whp, so the theorem applies if pk² is at least a large constant times n, with β of order (n/(pk²))^{1/3}.

**Theorem 2.** *Let p = 1/m with an integer m ≥ 4, n a multiple of m, 4 ≤ k ≤ n/m and pk ≥ 2. There is a graph in which every neuron has in-degree and out-degree pn, and a stimulus with X_j ∈ {pk − 1, pk}, such that for every 0 < β ≤ 1 the sets A_1, ..., A_m are pairwise disjoint, and A_{t+m} = A_t for all t ≥ 1. So the firing set never becomes constant, and two consecutive sets are always disjoint.*

Status: Proof.paper, with a small simulation. Not formalized in Lean.

## Proof of Theorem 1

**Few neurons deviate.** Let D be a set of d' neurons and e(D, j) the number of edges from D to j. The vector (e(D, j) − pd')_j is 1_D^T(E − pJ), so its squared length is at most σ²d'. So for y > 0 at most σ²d'/y² neurons j have |e(D, j) − pd'| ≥ y.

**First step.** Let i ∈ A_1 \ A_2 and j ∈ A_2 \ A_1. Then X_i ≥ X_j, and (1 + β)X_i + e(A_1, i) ≤ X_j + e(A_1, j). So e(A_1, j) − e(A_1, i) ≥ βX_i ≥ βpk/2. So i or j deviates from pk by at least βpk/4. If some i ∈ A_1 \ A_2 does not deviate so much, then all j ∈ A_2 \ A_1 do. Otherwise all i ∈ A_1 \ A_2 do. Both sets have the same size, so |A_2 \ A_1| ≤ 16σ²k/(βpk)² ≤ d.

**Later steps.** Let t ≥ 2, In = A_t \ A_{t−1} and Out = A_{t−1} \ A_t, both with d' neurons, and d' ≤ d. Let I_i be the input of neuron i at time t, and m_i the number of its firings before time t. Then the stimulus input of i is (1 + β)^{m_i}X_i, and all weights of edges to i are at most (1 + β)^{m_i}. So

 I_i ≥ (1 + β)^{m_i}X_i ≥ (1 + β)^{m_i}pk/2. (1)

Let i ∈ A_t \ A_{t+1} and j ∈ A_{t+1} \ A_t. Then I_i ≥ I_j. Since i fires at time t, its stimulus input and its weights from A_{t−1} are multiplied by 1 + β. At time t + 1 it only loses the edges from Out. So its input at time t + 1 is at least

 (1 + β)(I_i − (1 + β)^{m_i}e(Out, i)).

Neuron j does not fire at time t, so its weights do not change, and its input at time t + 1 is at most I_j + (1 + β)^{m_j}e(In, j). Since j fires at time t + 1 and i does not,

 βI_i ≤ (1 + β)(1 + β)^{m_i}e(Out, i) + (1 + β)^{m_j}e(In, j).

Let b = min{β, 1}, so β/(1 + β) ≥ b/2. The first term on the right is at least βI_i/2, or the second one is. In the first case (1) gives e(Out, i) ≥ bpk/8. In the second case I_i ≥ I_j and (1) for j give e(In, j) ≥ βpk/4. So with y = bpk/8, for each such pair e(Out, i) ≥ y or e(In, j) ≥ y. As above, |A_{t+1} \ A_t| is at most the larger one of the numbers of neurons with e(Out, ·) ≥ y and with e(In, ·) ≥ y.

We have d ≤ bk/16: for β ≤ 1 since β³ ≥ 1024σ²/(pk)², and for β > 1 since σ² ≤ (pk)²/1024. So pd' ≤ bpk/16 = y/2, and a neuron with e(Out, ·) ≥ y deviates from pd' by at least y/2. The same holds for In. So

 |A_{t+1} \ A_t| ≤ 4σ²d'/y² = 256σ²d'/(bpk)² ≤ d'/2,

since b² ≥ 512σ²/(pk)². For β ≤ 1 this follows from β² ≥ β³ ≥ 1024σ²/(pk)², and for β > 1 from σ ≤ pk/33. By induction the first claim follows. The numbers |A_{t+1} \ A_t| are integers and at most 2^{−(t−1)}k, so they are 0 for t > 1 + log₂ k, and once A_{t+1} = A_t, the set stays the same by the same argument with d' = 0. All neurons outside A_1 that ever fire are in some A_{t+1} \ A_t, and all neurons of A_1 that ever do not fire are in some A_t \ A_{t+1}. Both unions have at most Σ_t 2^{−(t−1)}d ≤ 2d neurons. ∎

## Proof of Theorem 2

Divide the neurons into m blocks B_0, ..., B_{m−1} of n/m = pn neurons, with all edges from B_r to B_{r+1}, indices mod m. All in-degrees and out-degrees are pn. Let A_1 be a set of k neurons in B_0 with X_j = pk, and X_j = pk − 1 for all others. Since pk ≤ k/4 and k ≥ 4, k > pk + 1.

*First round.* Suppose A_s ⊂ B_{s−1} for all s ≤ t, for some t < m. At time t + 1 the neurons of B_t have never fired and have the input pk − 1 + k. A neuron outside B_t gets nothing from A_t, and it has fired at most once, so its input is at most (1 + β)pk ≤ 2pk < pk − 1 + k. So A_{t+1} ⊂ B_t.

*Later rounds.* Let C_s = A_{s+1} ⊂ B_s for s = 0, ..., m − 1. Suppose that for some r ≥ 1 the sets C_0, ..., C_{m−1} have fired in this order in r rounds, and C_0, ..., C_{s−1} in round r + 1. We show that C_s fires next.

If s ≥ 1, then the neurons of C_s have fired r times, each time just after C_{s−1}, so their input is (1 + β)^r(pk − 1 + k). The other neurons of B_s have never fired and have the smaller input pk − 1 + k. Neurons outside B_s get nothing from C_{s−1} and have fired at most r + 1 times, so their input is at most (1 + β)^{r+1}pk ≤ (1 + β)^r·2pk, which is smaller.

If s = 0, then the neurons of C_0 have fired r times, r − 1 times of these just after C_{m−1}, so their input is (1 + β)^r pk + (1 + β)^{r−1}k. The other neurons of B_0 have the smaller input pk − 1 + k. Neurons outside B_0 have fired at most r times, so their input is at most (1 + β)^r pk, which is smaller. ∎

## Simulation

n = 4000, k = 100, p = 0.1, X_j = pk for the neurons of A_1 and X_j = pk − 1 for all others, 60 steps. On the random graph A_1 is a set of 100 neurons that all have an edge to the same neuron. The second graph is the one of Theorem 2.

| Base graph | β | Share of A_1 that fires at step 60 | Number of neurons that ever fire, over k | Last step with a new neuron |
|---|---|---|---|---|
| random graph | 0.4 | 0.39 | 1.97 | 3 |
| random graph | 0.7 | 0.58 | 1.45 | 3 |
| random graph | 1.0 | 0.78 | 1.22 | 2 |
| cycle of blocks | 0.4 | 0.00 | 10.00 | 10 |
| cycle of blocks | 0.7 | 0.00 | 10.00 | 10 |
| cycle of blocks | 1.0 | 0.00 | 10.00 | 10 |

These sizes are outside the range of Theorem 1, which needs k ≥ 33√n. On the random graph the firing set is constant from step 4, 3 and 2 on, for β = 0.4, 0.7 and 1, so it settles here at a smaller k and β than the theorem needs. On the cycle of blocks the sets repeat with period 10.

Run: `python sim/settle.py`

## Scope

- The theorem needs β above order (σ/(pk))^{2/3}. For random graphs and random stimuli assemblies form at a much smaller plasticity, of order √(ln n/(pk)) [2]. Whether order σ/(pk) is enough in Theorem 1 is open.
- For p ≤ 1/2 the theorem covers only k ≥ 33√n, not k of order √n, which is usual in this model.
- Question 4 of [1] is answered in part: by a condition on the spectral norm, for large k and a large plasticity. Sufficient conditions in terms of degrees or common neighbours are not given.

## References

[1] C. H. Papadimitriou, S. S. Vempala. Random projection in the brain and computation with assemblies of neurons. ITCS 2019, LIPIcs 124, article 57. doi:10.4230/LIPIcs.ITCS.2019.57

[2] Assemblies of neurons: a sharp phase transition in the plasticity. [spiking-assembly-support](../spiking-assembly-support/)
