# Proofs

Numbers in square brackets refer to the reference list of the [README](../README.md). "Corollary 15", "Assumption 8" and similar names without a bracket are those of [1].

## 0. Setting

The objects form a finite set O with a partition into K ≥ 2 classes. J is the set of selected neurons of the last hidden layer, n_k = |k| the number of objects in class k. Object o activates hidden neuron j with strength a_oj ∈ [0, 1] (the feature correlation ρ_o(S_j) of [1]); every j ∈ J is active for some object. Under constant factors that do not matter for the limit, the drive of output neuron k with weights q^k (a probability vector on J) is q^k·a_o. Averages over classes are averages of class averages, as in formula (8) of [1]:

D_jk = mean_{o∈k} a_oj − mean_{k'≠k} mean_{o∈k'} a_oj (feature discrepancy).

By Corollary 15 the output weights learned by the rule of [1] converge to w̄^k = uniform weights on argmax_j D_jk.

- A weight family is **correct** if q^k·a_o > q^{k'}·a_o for all o ∈ k and k' ≠ k.
- It is **strongly feasible** if q^k·a_o > 0 exactly for o ∈ k. This implies correct.
- A problem is **separable** if some weight family is correct.
- The correlations are **binary** if a_oj ∈ {0, p} for one p > 0. Then O_j = {o : a_oj = p}.
- Neuron j is **pure** for k if a_oj = 0 for all o ∉ k, otherwise **impure** for k.

Theorem 18 assumes binary correlations and equal |O_j| for all j. Corollary 15 uses neither.

**Lemma 1.** The average margin mean_k mean_{o∈k, k'≠k} (q^k − q^{k'})·a_o, with class averages as above, equals mean_k q^k·D_k. So the limit weights maximize the average margin.

*Proof.* Expand and collect the coefficient of q^k: it is (1/K)(mean_{o∈k} a_o − mean_{k'≠k} mean_{o∈k'} a_o) = D_k/K. A linear function on a simplex is maximal on the vertices with maximal D_jk. ∎

Correct classification asks for a positive minimum margin instead.

## 1. Examples

One hidden layer, two classes, bias 1/2. An object is a set of features. In E1, E2 and E4 inputs are independent, an input neuron spikes with rate p' ∈ (0, 1) if the object has its feature and with rate 0 otherwise. Then the selected hidden neurons are the pairs of features contained in some object, with a_oj = p = p'^2 or 0. Assumption 8 holds if every object activates at most half of the features and at most half of the pairs.

**Theorem 1.** In each of the following problems all assumptions of Corollary 15 hold and a strongly feasible family exists, but the limit weights are not correct.

- **E1.** Class 1 = {abf, cef, ef}, class 2 = {df}. Object abf has activity 0 at both outputs.
- **E2.** Class 1 = {adfgj, bcdej}, class 2 = {bceij, cdehj}. The margin of bcdej is −p/11.
- **E3.** Hidden sets {1}, {1}, {1}, {2}, {3}, {4}, {2, 3, 4} for objects 1, 2, 3, 4; class 1 = {1, 3}, class 2 = {2, 4}. The margins are 3/4, 2/3, −1/12, 2/3 times p. For this problem the weights proportional to exp(τ D_jk) are wrong for every τ > 0.
- **E4.** Class 1 = {abc, abd}, class 2 = {abe, fg, fgh}. Object abe has activity p at output 1 and 0 at output 2. The neuron with maximal discrepancy is unique for both classes, so the error remains under all sufficiently small changes of the positive values a_oj.
- **E5 (graded).** Rates per feature: o1: a, b 0.9, d 0.5; o2: a, b, c 0.5; o3: e, f 0.9. Class 1 = {o1}, class 2 = {o2, o3}. The margin of o2 is −1/4.

*Proof.* Finite computations with exact fractions (`sim/check.py examples`). We give E1, E3 and E4 by hand.

E1: the pair ef is contained in cef and ef and in no object of class 2, so D = 2p/3 for class 1. Every other pair has D ≤ p/3. The limit weights of output 1 sit on ef, which abf does not contain. Class 2 has only the pair df, which abf does not contain either. The pairs ab and ef are pure for class 1 and cover it with abf, cef, ef, and df covers class 2, so a strongly feasible family exists.

E3: for class 1 the discrepancy is p/2 for the three copies of {1} and for {3}, −p/2 for {2} and {4}, and −p/2 for {2, 3, 4}. For class 2 it is −p/2, p/2 and p/2 on the same groups. Let x = e^{τp/2}. After multiplying all weights by x, output 1 has weights x² (four neurons) and 1 (three neurons), output 2 has weights x² (three neurons) and 1 (four neurons). Object 3 activates {3} and {2, 3, 4}. Its drive is p(x² + 1)/(4x² + 3) at output 1 and p(x² + 1)/(3x² + 4) at output 2. The difference has the sign of 1 − x² < 0. The limit x → ∞ gives p/4 − p/3 = −p/12.
Realization: every hidden set belongs to its own pair of features. At each time step one of three slots is drawn with equal probability. An object with s ≤ 3 active sets has their pairs in s of the slots, and the two inputs of the pair in the drawn slot spike independently with rate p' < 1. So p = p'²/3, and two features of different pairs never spike in the same time step. Inputs of the same time step may depend on each other in [1]. At most 6 of 14 features and 3 of 7 hidden neurons are active, so Assumption 8 holds.

E4: the pair ab has D = p − p/3 = 2p/3 for class 1, all others at most p/2. The pair fg has D = 2p/3 for class 2, all others at most p/3. ∎

**Small cases.** (a) With binary correlations and at most 3 objects, the limit is strongly feasible whenever a strongly feasible family exists. (b) With independent inputs and at most 5 features the same holds for any number of pairwise different objects and binary correlations.

*Proof.* (a) A class with a single object: pure neurons have D = p, impure ones less. With two or three objects the only other case is {1, 2} | {3}. For class {1, 2} pure neurons have D ≥ p/2 and impure ones D ≤ 0. If some neuron has O_j = {1, 2}, the maximal pure neurons are exactly these and cover the class. If not, both {1} and {2} occur and are maximal. (b) By Assumption 8 an object activates at most 2 of 5 features, so a hidden neuron is a pair that belongs to exactly one object. All |O_j| are 1 and Theorem 18 applies. ∎

So E1 has the fewest objects and features among binary problems with independent inputs and pairwise different objects.

## 2. When the limit is strongly feasible

**Theorem 2.** Let the correlations be binary and let a strongly feasible family exist. Let m_k be the largest |O_j| among the neurons that are pure for k. The limit family is strongly feasible if and only if for every class k

(P) every impure j satisfies |O_j ∩ k| − (n_k/(K−1)) Σ_{k'≠k} |O_j ∩ k'|/n_{k'} < m_k, and
(C) the pure neurons with |O_j| = m_k cover k.

*Proof.* The left side of (P) is n_k D_jk/p, and for a pure j it is |O_j|. A strongly feasible family uses only pure neurons for k and covers k, so pure neurons exist. If (P) holds, argmax D_jk consists of the pure neurons with |O_j| = m_k, and output k is active exactly on their union, which is k if and only if (C) holds. If (P) fails, argmax D_jk contains an impure neuron, and output k is active for an object outside k. ∎

**Corollary 3.** It is sufficient that for each k the largest pure sets cover k and no impure set contains more than m_k objects of k. If all |O_j| are equal, this is the implication of Theorem 18.

*Proof.* For an impure j the sum in (P) is positive, so the left side is less than |O_j ∩ k| ≤ m_k. ∎

## 3. Learning from losses only

The gain of [1] for the connection from j to output k is positive when the presented object belongs to k and negative otherwise. The **loss-only rule** drops the positive part. If object o_m is presented for T steps and x_m^j is the mean activity of hidden neuron j, then

g_m^{j→k} = 0 if o_m ∈ k, and g_m^{j→k} = −c_m x_m^j if o_m ∉ k,

with c_m as in [1] (c_m = N/(N^{k'}(K−1)), N^{k'} the number of presented objects of the class of o_m) or c_m = 1. The weights are the exponentially weighted averages w^{j→k} ∝ exp(η Σ_m g_m^{j→k}) as before. The rule uses the presynaptic activity and the information whether the object belongs to the own class.

Every object is presented equally often. Let B_jk = (1/N) Σ_{m: o_m∉k} c_m a_{o_m j}.

**Theorem 4.** The limit weights of the loss-only rule, uniform on argmin_j B_jk, are strongly feasible if and only if a strongly feasible family exists. Binary correlations are not needed.

*Proof.* Let q be strongly feasible. The support of q^k consists of pure neurons, and it covers k. So min_j B_jk = 0, and it is attained exactly by the pure neurons. The uniform weights on all pure neurons give activity 0 outside k and positive activity on k. The converse is trivial. ∎

**Theorem 5 (finite time, for a given hidden layer).** Let a strongly feasible family exist. Let the hidden layer L select exactly J, let γ' = γ_L(1 − L/T) with γ_L = 2^{1−2^L}, and let the firing probability of j under object o differ from γ_L a_oj by at most h after the first L steps. Let 0 ≤ c_m ≤ R, Σ_{m: o_m∉k} c_m ≤ N for every k (true for both choices of c_m above), β = min B_jk over all k and all j impure for k, ρ = the least positive a_oj, α ∈ (0, 1), η > 0 constant and t = R √(N ln(2|J|K/α)/(2T)). With probability at least 1 − α the following holds for all k: the total weight of the impure neurons is at most

δ = |J| exp(−ηN(γ'β − 2h) + 2ηt),

and the weights of two pure neurons differ at most by the factor e^Λ, Λ = η(Nh + t), with Λ = 0 if h = 0. If δ ≤ 1/2 and δ < e^{−Λ} ρ/(2|J|), the learned weights are correct. (If no neuron is impure for k, put δ = 0 for this k.)

*Proof.* Given the hidden weights, the spikes of j in different time steps and presentations are independent, since they use inputs and uniform variables of different times. The sum Σ_m c_m x_m^j over o_m ∉ k has NT independent terms in [0, c_m/T]. The inequality of Hoeffding and Σ c_m² ≤ R²N bound its deviation from the mean by t, for all j and k at once, with probability 1 − α. For pure j the cumulated loss lies in [0, Nh + t] and is 0 if h = 0. For impure j it is at least N(γ'β − h) − t. The ratio of an impure weight to a pure weight is therefore at most exp(−ηN(γ'β − 2h) + 2ηt). For o ∈ k some pure j is active, and its weight is at least (1 − δ)e^{−Λ}/|J|, so the drive at output k is at least e^{−Λ}ρ/(2|J|) > δ. For o ∉ k the drive at output k is at most δ. ∎

**Corollary 6.** For an ideal hidden layer (h = 0), η = 1/R, every T > L and

N ≥ max{ (2R/(γ'β)) ln(3|J|²/ρ), 8R² ln(2|J|K/α)/(Tγ'²β²) }

the learned weights are correct with probability at least 1 − α.

*Proof.* The second bound gives 2ηt ≤ Nγ'β/(2R), so δ ≤ |J| exp(−Nγ'β/(2R)) ≤ ρ/(3|J|). ∎

For the full network the theorems of [1] on the hidden layers give h → 0 and the selection of J with high probability in the regime of Corollary 15. With the learning rate η of order N^{−1/2} of [1] one has ηNh → 0 there, and the limit is the one in Theorem 4. With a constant η this needs Nh → 0.

**Theorem 7 (the positive part has to go).** Take gains α·(positive part) + β·(negative part) with fixed real α, β, and limit weights uniform on argmax_j (α mean_{o∈k} a_oj − β mean_{k'≠k} mean_{o∈k'} a_oj). They are correct for all problems with a strongly feasible family if and only if α = 0 < β.

*Proof.* Sufficiency is Theorem 4. For the converse take class 1 = {ab, abx, cd}, class 2 = {efg} with independent inputs (7 pairs, at most 3 active, 8 features, at most 3 active). For class 1, ab has the score 2αp/3, the pairs ax, bx, cd have αp/3, and the pairs of efg have −βp. If α > 0, cd is not in the argmax, and object cd has activity 0 at output 1. If α < 0, ab is not in the argmax, and object ab has activity 0 at output 1. If α = 0 > β, the argmax contains only pairs of class 2. If α = β = 0, both outputs have the same weights. In each case the family is not correct. ∎

**Scope.** Without a strongly feasible family either rule can be the better one. Example: class 1 has objects with active neurons {3, 4} and {2, 4}, class 2 has {1, 2} and {2, 3}. The limit weights of [1] are correct, and those of the loss-only rule give a tie on {2, 3}. Conversely, let the hidden sets be {1, 2}, {3}, {3}, {1, 4}, {2, 4}, {3, 4} with class 1 = {1, 2, 3} and class 2 = {4}. The limit weights of [1] give object 3 the margin −p/3, and those of the loss-only rule are correct with margins 2/15, 2/15, 1/15, 3/5 times p.

## 4. What one-neuron statistics cannot see

**Theorem 8.** There are two separable problems with 4 objects, 5 hidden neurons and two classes of size 2, such that each hidden neuron has the same distribution of its activity within each class in both problems, and no weight family is correct for both. Hence every rule whose limit depends only on these distributions, |J|, K and the class sizes fails for at least one of them. This covers all gains φ(activity of j, class signal, class size) that are summed over the presentations, if the limit weights are a function of the average gains.

*Proof.* Write an object as the set of its active neurons, each with activity p. Problem P: class 1 = {{1}, {2, 4}}, class 2 = {{1, 3}, {5}}. Problem P': class 1 = {{1, 2}, {4}}, class 2 = {{1}, {3, 5}}. In both, neurons 1, 2, 4 are active for one of two objects of class 1, and neurons 1, 3, 5 for one of two objects of class 2. Let d = q^1 − q^2. In P object {1} is in class 1, so d_1 > 0. In P' it is in class 2, so d_1 < 0. Both are separable: d = (1, 1, −2, 1, −1)/4 and d = (−1, 2, −1, 1, −1)/4 satisfy all conditions, sum to 0 and have positive part of sum at most 1, so they are differences of probability vectors. ∎

By Theorem 4 such a pair does not exist among problems with a strongly feasible family.

**Theorem 9.** Let K ≥ 4. Consider rules in which the final weights of output k are any function (it may depend on k) of the hidden activities of all presentations, the bits 1[o_m ∈ k], the class sizes N^{k'} of the presented objects, and private randomness that is independent across outputs. Every object is presented equally often. For all T and all multiples N of 2K there is a separable problem with equal class sizes for which the rule finds correct weights with probability at most 2/3.

*Proof.* K = 4. Take 8 objects 0, ..., 7 and 6 hidden neurons with 4a_0, ..., 4a_7 =
(2,0,4,0,0,0), (0,1,2,0,0,0), (0,4,4,0,0,0), (3,0,4,0,0,0), (0,0,1,1,0,0), (0,0,0,2,0,0), (0,0,0,0,4,0), (0,0,0,0,0,4), times a common constant, and the partitions

{1,6}{3,7}{2,4}{0,5}, {0,6}{1,3}{2,4}{5,7}, {2,6}{1,3}{4,7}{0,5}.

Each is separable (exact weights in `sim/check.py information`). All class sizes are equal and carry no information. Each partition contains exactly two of the classes {1,3}, {2,4}, {0,5}. Give each of these three classes the same output neuron in every partition in which it occurs, and run the three problems on the same presentations and the same private randomness. The final weights f of {1,3}, g of {2,4} and h of {0,5} are then the same wherever the class occurs. If the rule were correct on all three problems, then

(g−h)·a_4 > 0 and (h−g)·a_5 > 0 (first partition), (f−g)·a_1 > 0 and (g−f)·a_2 > 0 (second), (f−h)·a_3 > 0 and (h−f)·a_0 > 0 (third).

Multiply by 4, 2, 4, 1, 2, 3 in this order and add. The coefficient of f is 4a_1 − a_2 + 2a_3 − 3a_0 = 0, that of g is 4a_4 − 2a_5 − 4a_1 + a_2 = 0, that of h is −4a_4 + 2a_5 − 2a_3 + 3a_0 = 0. So 0 > 0, a contradiction. The three success events never occur together, and the three probabilities sum to at most 2. For K > 4 add classes of two objects, each object with its own neuron. ∎

The problems in this section are realized with slots as in E3, for Theorem 9 with one slot per hidden neuron of the object, of probability (printed entry)/8, and an idle slot for the rest.

## 5. A rule for all separable problems

Let Γ be the maximum over weight families of the minimum margin min_{o∈k, k'≠k} (q^k − q^{k'})·a_o. The problem is separable if and only if Γ > 0. Let g = γ'Γ.

**Rule.** After the presentation of o_m ∈ k compute the drives p̂^i = w^i·x_m and the strongest rival r = argmax_{i≠k} p̂^i. If p̂^k − p̂^r ≤ θ, output k receives the gains +x_m and output r the gains −x_m; otherwise nothing changes. Output i uses exponential weights on its cumulated gains with rate √(8 ln|J|/(u_i + 1)), u_i the number of its own updates. Objects come in blocks that contain each object once, and learning stops after the first block without an update. This is multiplicative-weights learning of Winnow type, and the next statement is its standard margin bound, transferred to noisy spike averages.

**Theorem 10 (for a given hidden layer).** Let |x_m^j − γ' a_{o_m j}| ≤ ε for all m ≤ N and j, and 4ε ≤ θ ≤ g/2 − 2ε. The number U of updates is at most 64 K ln|J|/g². If N is at least |O| times (this number + 1), learning stops, and the final weights are correct with margin more than (θ − 2ε)/γ' for every object. The condition on ε holds with probability at least 1 − α if h ≤ ε/2 and T ≥ 2 ln(2|J|N/α)/ε².

*Proof.* An update is one round of prediction with expert advice for k and one for r, with gains in an interval of length 1. With the given rate, exponential weights have regret at most √(2u ln|J|) + √(ln|J|/8) after u rounds [4]. Let q attain Γ. Summing over the outputs, with Σu_i = 2U and the inequality of Cauchy and Schwarz,

Σ_updates [(q^k − q^r)·x_m − (w^k − w^r)·x_m] ≤ 2√(KU ln|J|) + K√(ln|J|/8).

Each summand on the left is at least g − 2ε − θ ≥ g/2. If U ≥ K/32, the last term is at most the one before it, so Ug/2 ≤ 4√(KU ln|J|), which is the bound. If U < K/32, the bound holds because |J| ≥ 2 and g ≤ 1. At most U blocks contain an update, so some block contains none. The weights are constant in it, and every object has the empirical margin more than θ against every rival, hence the margin more than θ − 2ε for γ'a_o. The last sentence is the inequality of Hoeffding with ε/2 and a union bound. ∎

For example ε = g/12 and θ = g/3 are allowed. The threshold needs a lower bound on Γ. The rule compares outputs, which the rule of [1] does not do; by Theorem 9, some information beyond the own-class bit and the class size is necessary for K ≥ 4.

**Remark (size of Γ).** Γ can be exponentially small in |J|. Let object j = 1, ..., n activate neuron j and all neurons i > j with i − j odd, with the class given by the parity of j, and add one object with two neurons of its own to the class of the even j. The problem is separable. Correct weights for these objects satisfy e_j ≥ Γ/p + Σ_{i>j, i−j odd} e_i for e_j = ±(q^1 − q^2)_j, so e_j grows like the Fibonacci numbers F and Γ ≤ 2p/(F_{n+3} − 2).
