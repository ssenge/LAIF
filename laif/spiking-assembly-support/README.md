# Assemblies of neurons: a sharp phase transition in the plasticity

23 December 2026

In the assembly model of [1] a stimulus of k neurons fires in every step into a brain area with n neurons, which are also connected with each other at random. In every step the k neurons with the largest input fire, and connections between neurons that fire one after the other become stronger by a factor 1 + β. The number β is the *plasticity*. The *support* is the set of all neurons of the area that ever fire. If it is only a little larger than k, the area has formed an *assembly*, a stable representation of the stimulus. The first open question in [1] is whether the size of the support has a phase transition, from ω(k) to k + o(k), as β increases. This page shows that it has one, at

 β\* = (√2 − 1) · √( 2(1 − p) ln(n/k) / (pk) ),

where p is the probability of a connection. Above β\*, up to any constant multiple of it, the process even reaches a single fixed set of k neurons after at most ln n steps.

| Plasticity | Previous best bound [1] | Here |
|---|---|---|
| (1 + δ)β\* ≤ β ≤ Bβ\* | support at most k/(1 − e^{−(β/β_0)²}) for β ≥ β_0, so k + o(k) if β/β_0 → ∞ | support at most k(1 + (k/n)^c), and A_t is one fixed set from some t ≤ ln n on (Theorem 1) |
| β ≤ (1 − δ)β\* | upper bounds only | almost all neurons that fire in one of the first T steps fire for the first time, so the support has at least (1 − o(1))Tk = ω(k) elements, where T is a power of n/k if pk is large enough (Theorem 2) |

Here δ > 0 and B are constants. The proof in [1] uses β_0 = ((√2 − 1)√(2 ln(n/k)) + √2)/(√(pk) + √(2 ln(n/k))), which is (1 + o(1))β\*/√(1 − p) for pk ≫ ln n. (The statement of the theorem in [1] has ln n in place of 2 ln(n/k).) So the threshold in the proof in [1] has the right order, and for small p also the right constant. In [2] it is stated that the process converges exponentially fast for high enough plasticity, in the sense that no new neurons fire after some time. To our knowledge the lower bound and the sharp threshold are new.

## Model

This is the model of [1] for one stimulus and one area. There are k stimulus neurons and n neurons in the area. Every edge from a stimulus neuron to a neuron of the area, and every directed edge between neurons of the area, is present with probability p, independently. All weights are 1 at the start. The stimulus neurons fire at all times 0, 1, 2, .... In the area the set A_t of k neurons fires at time t ≥ 1. The input I_{t+1}(j) of a neuron j is the sum of the weights of its edges from the stimulus and, for t ≥ 1, from A_t, all of which fire at time t, and A_{t+1} consists of the k neurons with the largest input I_{t+1} (ties are broken by a fixed order of the neurons). If i fires at time t and j fires at time t + 1, the weight of an edge from i to j is multiplied by 1 + β after that. So for every j ∈ A_{t+1} the edges from the stimulus and from A_t become stronger, and this counts from the input I_{t+2} on. In particular the edges from the stimulus to A_1 are stronger in the input I_2, as in the proofs in [1]. The support after T steps is A_1 ∪ ... ∪ A_T.

**Assumptions.** Let 0 < c_0 < 1 be a constant, k ≤ n^{1−c_0}, 0 < p ≤ 1/2 and pk ≥ (ln n)^5. The numbers k and p may depend on n. "Whp" means with probability 1 − o(1) as n → ∞.

**Theorem 1.** *Let δ > 0 and B > 1 be constants and (1 + δ)β\* ≤ β ≤ Bβ\*. There is a constant c > 0, which depends on c_0, δ and B, such that whp there is a set A of k neurons with A_t = A for all t ≥ ln n, and the support has at most k(1 + (k/n)^c) elements.*

**Theorem 2.** *Let 0 < δ ≤ 1 and 0 < α < (√2 − 1)²δ²/2 be constants and 0 ≤ β ≤ (1 − δ)β\*. Then whp the support after T steps has at least (1 − o(1))Tk elements for T = ⌊min((n/k)^{(√2−1)²δ²/2 − α}, (pk)^{1/5})⌋.*

If pk ≥ √(n/k), the first number is the smaller one. So then the support has at least k(n/k)^{(√2−1)²(1−β/β\*)²/2 − o(1)} elements for every constant value of β/β\* < 1.

In Theorem 2 T goes to infinity, so the support is ω(k). The case β = 0 without plasticity is included.

Status: Proof.paper, with simulations. Not formalized in Lean.

## Idea

Measure inputs in units of √(2 ln(n/k)) standard deviations of the number of edges from k neurons. In one such number, the k best out of n neurons have the value 1. In the sum of two independent ones, they have the value √2. In step 1 the neurons of A_1 win with the value 1. In step 2 the area gets a second, independent input from A_1. A neuron outside of A_1 now needs √2. A neuron of A_1 has only an average value in the new input, but its edges from the stimulus are stronger by the factor 1 + β, which is worth b = (√2 − 1)β/β\* units. So A_1 fires again if 1 + b > √2, and it is replaced by other neurons if 1 + b < √2. In the first case all later steps strengthen the same set. In the second case the same comparison repeats with a new set, for many steps.

## Notation

Let r = n/k ≥ n^{c_0}, λ = √(2 ln r), s = √(p(1 − p)k), and β = b · λs/(pk). Then b = (√2 − 1)β/β\*, since β\* = (√2 − 1)λs/(pk). We have λs ≥ (ln n)², λ/s → 0, and β ln n → 0. For a neuron j let X_j be the number of its edges from the stimulus and x_j = (X_j − pk)/(λs). For a set O of neurons let e(O, j) be the number of edges from O to j. Constants c, C > 0 depend on c_0, δ and B only, and b is at most a constant.

**Tails.** If a > 0 is a constant and the number m of trials satisfies m = (1 + o(1))k, then a binomial variable with parameters m and p is at least pm + aλs with probability r^{−a²+o(1)}, and at most pm − aλs with probability r^{−a²+o(1)}, since λ/s → 0. For m = (2 + o(1))k the exponent is −a²/2 + o(1).

**Lemma 1.** *Let ε > 0 be a constant. There are constants c_1 > 0 and C such that whp for every set O of neurons of the area with 1 ≤ |O| ≤ c_1k, the number of neurons j with |e(O, j) − p|O|| > ελs is at most C|O|(|O|/k + ln n/√(pk)).*

*Proof.* Let o = |O| and D = ελs. For different j the numbers e(O, j) are independent. By Bernstein's inequality one j has a deviation of more than D with probability at most 2e^{−E}, where E = D²/(4po) if po ≥ D, and E = D/4 otherwise. In the first case E ≥ ε²(ln r)k/(4o), and in the second case E ≥ ε√(pk)/8, because λ ≥ 1 and 1 − p ≥ 1/2. In both cases E ≥ 4 ln n, if c_1 is small enough, since ln r ≥ c_0 ln n. The probability that there are q such j for some set O with o elements is at most n^{o}·n^{q}·(2e^{−E})^q ≤ exp(o ln n − qE/2). For q ≥ 6o(ln n)/E this is at most n^{−2o}. The sum over o is o(1). And 6o(ln n)/E ≤ Co(o/k + ln n/√(pk)). ∎

We call the j in Lemma 1 *exceptional* for O. The lemma holds for all sets at once, so O may depend on the edges.

## Proof of Theorem 1

Let g = 1 + b − √2 ≥ (√2 − 1)δ > 0 and ε = min((√2 − 1)δ, 1)/8.

**Step 2.** The number of j with x_j ≥ 1 − ε has the mean n r^{−(1−ε)²+o(1)}, which is larger than k by a power of r. So whp all neurons of A_1 have x_j ≥ 1 − ε. The set A_1 depends only on the edges from the stimulus, so the numbers Y_j = e(A_1, j) are independent of them and of each other.

- For all but kr^{−c} neurons j of A_1 we have Y_j ≥ pk − ελs. They have the input I_2(j) = (1 + β)X_j + Y_j ≥ 2pk + (1 − ε)λs + βpk − ελs − o(λs) ≥ 2pk + (√2 + g − 3ε)λs, since βpk = bλs.
- For all but kr^{−c} neurons j of the area we have X_j + Y_j ≤ 2pk + (√2 + ε)λs, since the opposite has probability r^{−(√2+ε)²/2+o(1)} ≤ r^{−1−ε}. For j ∉ A_1 this is the input I_2(j).

Both statements hold whp by Markov's inequality, with a smaller c. Since g − 3ε > ε, a neuron of A_2 \ A_1 is one of the kr^{−c} exceptions of the second kind, or all neurons of A_1 that are not exceptions of the first kind belong to A_2. So |A_2 \ A_1| ≤ 2kr^{−c}.

**All later steps.** For t ≥ 2 let G = A_t \ A_{t−1}, H = A_{t−1} \ A_t and d_t = |G| = |H|. Let θ_t be the smallest input I_t(j) of a neuron j ∈ A_t. All neurons outside of A_t have I_t(j) ≤ θ_t. Let 2 ≤ t ≤ ln n and t d_t ≤ k r^{−c/2}. Suppose that j is not exceptional for G and for H in Lemma 1 with the constant ε = (√2 − 1)/16 ≤ b/16. All weights are between 1 and (1 + β)^t ≤ 1 + 2tβ. So the sum of the weights of the edges from G to j is between pd_t − bλs/16 and pd_t + bλs/16 + 2tβ(pd_t + bλs/16) ≤ pd_t + bλs/8 for large n, because tβpd_t = t(d_t/k)bλs and tβ → 0. The same holds for H.

- If j ∉ A_t, no edge to j has become stronger in step t, so I_{t+1}(j) ≤ I_t(j) + bλs/4 ≤ θ_t + bλs/4.
- If j ∈ A_t, all edges from the stimulus and from A_{t−1} to j have become stronger. So I_{t+1}(j) ≥ (1 + β)I_t(j) − (1 + β)(pd_t + bλs/8) + pd_t − bλs/16 ≥ θ_t + βθ_t − bλs/4 − o(λs).

Here θ_t ≥ pk, since more than k neurons have X_j ≥ pk, and inputs are at least X_j. So βθ_t ≥ bλs, and the inputs in the second case are larger than those in the first case. Hence, if a neuron outside of A_t that is not exceptional is in A_{t+1}, then all neurons of A_t that are not exceptional are in A_{t+1} too. So d_{t+1} is at most the number of exceptional neurons:

 d_{t+1} ≤ 2C d_t (d_t/k + ln n/√(pk)) ≤ d_t/ln n (3)

for large n, since d_t/k ≤ r^{−c/2} and (ln n)²/√(pk) → 0. By induction d_t ≤ 2kr^{−c}(ln n)^{−(t−2)} for all t with 2 ≤ t ≤ ln n, and the condition on t d_t holds. So d_t < 1 for some t ≤ ln n, that is, A_t = A_{t−1}. From then on the inputs of the neurons outside of this set do not change and those of the neurons in the set increase. So the set stays the same for all times. The support has at most k + Σ_{t≥2} d_t ≤ k + 4kr^{−c} elements, which gives the theorem with a smaller c. ∎

## Proof of Theorem 2

Let g = √2 − 1 − b, so g ≥ (√2 − 1)δ. Let T = ⌊min(r^{g²/2−α}, (pk)^{1/5})⌋, which is at least the number in the theorem. We prove a bound for every t ≤ T, so it holds for the number in the theorem too. Note that g²/2 < 0.09. Let ε be a small constant that depends on α and δ. Below C_0 is a constant that does not depend on ε. All estimates are uniform in b.

Let F_t = A_1 ∪ ... ∪ A_t, and let O_t = A_t ∩ F_{t−1} be the set of neurons of A_t that fired before (O_1 = ∅). Let Z_t be the set of neurons that fired at least twice in the first t steps, so O_t ⊂ Z_t. Let ζ = r^{−g²/2}. We show by induction that whp |Z_t| ≤ ζk for all t ≤ T. Then the support after any number t ≤ T of steps has at least Σ_{q≤t}(k − |O_q|) ≥ (1 − ζ)tk elements.

Whp all |x_j| are at most a constant C, because r ≥ n^{c_0}, and at least n r^{−(1−ε)²/2−o(1)} neurons have x_j ≥ (1 − ε)/√2, and for every x ≥ 0 in a finite grid at most n r^{−x²+C_0ε} neurons have x_j ∈ [x, x + ε]. Let these statements and Lemma 1 with this ε hold. (The probabilities below are computed without a condition on Lemma 1, and the small probability that the lemma fails is added.)

**The new input.** Let t < T and |Z_t| ≤ ζk. We look at the edges out of a neuron only after it has fired for the first time. The edges out of the neurons of A_t \ O_t are independent of A_1, ..., A_t and of all X_j. So, given the past, the numbers Y_j of edges from A_t \ O_t to j are independent binomial variables with parameters k − |O_t| and p. Let y_j = (Y_j − p(k − |O_t|))/(λs).

**Many new neurons have a large input.** Consider the neurons j ∉ F_t with x_j ≥ (1 − ε)/√2 and y_j ≥ (1 − ε)/√2 that are not exceptional for O_t. Before the condition on y_j there are at least n r^{−(1−ε)²/2−o(1)} − Tk ≥ n r^{−(1−ε)²/2−o(1)} of them, since n r^{−1/2} = kr^{1/2} and T ≤ r^{0.09}. Each fulfils the condition on y_j with probability r^{−(1−ε)²/2+o(1)}, independently. So with a failure probability of at most e^{−k}, which is o(1) also after summing over all T steps, there are at least k r^{1−(1−ε)²−o(1)} ≥ 2k of them, and less than k are exceptional. Their weights are still 1. So at least k neurons have an input of at least

 X_j + Y_j + p|O_t| − ελs ≥ 2pk + (√2(1 − ε) − ε)λs ≥ 2pk + (√2 − 3ε)λs, (4)

and all neurons of A_{t+1} have at least this input.

**Which old neurons fire again.** Let j ∈ F_t \ Z_t. This neuron fired exactly once, so the weights of its edges are 1 or 1 + β. If j is not exceptional for O_t, then its input in step t + 1 is at most

 (1 + β)X_j + Y_j + (1 + β)(p|O_t| + ελs) ≤ 2pk + (x_j + b + y_j + 2ε)λs for large n,

because βX_j = bλs + o(λs) and βp|O_t| ≤ ζbλs. If j ∈ A_{t+1}, then (4) gives

 y_j ≥ √2 − b − x_j − C_0ε. (5)

Given the past this has probability at most r^{−h(x_j)²+C_0ε}, where h(x) = max(1 + g − x, 0) and 1 + g = √2 − b. We count these j.

- *Neurons of A_1.* We use the bound above for the number of j with x_j ∈ [x, x + ε], and |A_1| = k. For x ≤ 1 we have h(x) ≥ g, and for x ≥ 1 we have x² + h(x)² ≥ 1 + g², since the derivative of the left side is positive for x ≥ 1 (because g < 1). So the expected number of j ∈ A_1 with (5) is at most k r^{−g²+C_0ε}.
- *Neurons that fired for the first time in step q + 1, where 1 ≤ q < t.* All their weights were 1 then. If such a neuron was not exceptional for O_q, its input was at most 2pk + (x_j + y'_j + ε)λs, where y'_j belongs to the edges from A_q \ O_q. By (4) for step q this gives y'_j ≥ √2 − x_j − C_0ε. The numbers y'_j are independent of the x_j, and the new numbers y_j are independent of both. So for each q the expected number of these j with (5) is at most n r^{−m+C_0ε}, where m is the minimum over x of x² + max(√2 − x, 0)² + h(x)². For x ≤ 1 + g this is at least the minimum without the maxima, which is

 2 + (1 + g)² − (√2 + 1 + g)²/3 = 1 + φ(g),

 and for larger x the function increases. We have φ(g) − 3g²/2 = (√2 − 1)²/3 + (4 − 2√2)g/3 − 5g²/6 > 0 for 0 ≤ g ≤ √2 − 1. So the expected number is at most k r^{−3g²/2+C_0ε} for each q.

**Sum.** Z_{t+1} consists of neurons that fulfilled (5) in one of the steps up to t + 1, and of neurons that were exceptional for one of the sets O_1, ..., O_t. We count the neurons of the first kind in step q + 1 only if |Z_q| ≤ ζk. By Markov's inequality these numbers, for all steps up to T together, add up whp to at most

 k r^{(C_0+1)ε}(T r^{−g²} + T² r^{−3g²/2}) ≤ k r^{(C_0+1)ε}(r^{−g²/2−α} + r^{−g²/2−2α}) ≤ ζk/2,

if (C_0 + 1)ε ≤ α/2. By Lemma 1 there are at most

 T · Cζk(ζ + ln n/√(pk)) = ζk · C(Tζ + T ln n/√(pk))

of the second kind. Here Tζ ≤ r^{−α} → 0, and T ln n/√(pk) ≤ (pk)^{−3/10} ln n → 0, since pk ≥ (ln n)^5. So |Z_{t+1}| ≤ ζk. ∎

## Simulations

`sim/support.py` runs the model. The table shows the size of the support after 20 steps in units of k, for p = 0.2 and k = 100, one run each.

| β/β\* | 0 | 0.5 | 0.8 | 1 | 1.2 | 1.5 | 2 | 3 |
|---|---|---|---|---|---|---|---|---|
| n = 20,000 | 10.77 | 1.86 | 1.43 | 1.22 | 1.13 | 1.08 | 1.01 | 1.00 |
| n = 200,000 | 13.20 | 1.59 | 1.28 | 1.13 | 1.07 | 1.02 | 1.01 | 1.00 |

For β > 0 the support did not grow after step 5 in these runs, also below β\*. This does not contradict Theorem 2, which is a statement about very large n/k: the part of A_1 that fires again in step 2 is only small if (n/k)^{(√2−1)²δ²} is large, and for δ = 1/2 the exponent is about 0.04. Also λs/(pk) is not small here (0.65 and 0.78), while the proof uses that it goes to 0. And pk = 20 is far below (ln n)^5. In these runs the support changes gradually with β.

Run: `python sim/support.py`

## Scope

- Both theorems are asymptotic in n, with k ≤ n^{1−c_0}. Since δ can be any positive constant, their conclusions, a support of k + o(k) and of ω(k), also hold for some δ that goes to 0 slowly enough. In this sense the window around β\* has a width of o(β\*).
- Theorem 1 is stated up to a constant multiple of β\*. For β/β\* → ∞ the bound in [1] gives a support of k + o(k).
- One stimulus fires in every step into one area. All weights start at 1 and grow without a bound, as in [1].
- Theorem 2 covers a number of steps that goes to infinity with n and gives a lower bound for the support. It does not say how large the support is in the end for β < β\*.

## References

[1] C. H. Papadimitriou, S. S. Vempala. Random projection in the brain and computation with assemblies of neurons. ITCS 2019, LIPIcs 124, article 57. doi:10.4230/LIPIcs.ITCS.2019.57

[2] C. H. Papadimitriou, S. S. Vempala, D. Mitropolsky, M. Collins, W. Maass. Brain computation by assemblies of neurons. PNAS 117(25), 14464–14472, 2020. doi:10.1073/pnas.2001893117
