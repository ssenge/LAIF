# When does a spiking classifier learn the right weights?

28 December 2026

In [1] a network of spiking neurons, modelled as a discrete-time Hawkes process, learns to classify objects with local rules only. Hidden neurons detect groups of features that spike together. Each output neuron, one per class, then spreads its weight over the hidden neurons with an exponential-weights rule: a connection gains when the hidden neuron spikes for an object of the own class and loses when it spikes for an object of another class. The weights have an explicit limit: output k connects uniformly to the hidden neurons with the largest difference between their average activity on class k and on the other classes.

Does the network with these limit weights classify correctly? In [1] this is proved if some weights make each output active exactly for its own class, the hidden neurons respond with one common strength or not at all, and every hidden neuron responds to the same number of objects. The last condition is described there as technical. For the general case it is stated that "we cannot say if this limit family is a strong feasible weight family, or even if it enables the network to correctly classify objects when noise is allowed". The same condition is used in the related work [3], and for the earlier network without hidden layers [2] correct classification by the limit weights is assumed in the general result and shown in special cases.

This page answers the question. In general neither holds, there is an exact criterion for the first property when the correlations are binary, and dropping the reward from the learning rule makes the condition unnecessary.

## Results

A weight family is *strongly feasible* if each output neuron is active exactly for the objects of its own class, and *correct* if for every object the right output is the most active one. Strongly feasible families are correct.

| | Limit weights of [1] | Learning from losses only (here) |
|---|---|---|
| binary correlations, all hidden neurons respond to equally many objects, a strongly feasible family exists | strongly feasible [1] | strongly feasible |
| a strongly feasible family exists | can be wrong; exact criterion for binary correlations in Theorem 2 | always strongly feasible (Theorem 4) |
| only some correct family exists | can be wrong | can be wrong; some problems need more information (Theorems 8, 9) |

**1. The limit weights can be wrong (Theorem 1).** All assumptions for the limit in [1] hold in these examples, and a strongly feasible family exists. Letters are features, and the hidden neurons are the pairs of features that occur together.

- Class 1 = {abf, cef, ef}, class 2 = {df}: object abf activates no output. With binary correlations, independent inputs and pairwise different objects no example has fewer objects or fewer features.
- Class 1 = {adfgj, bcdej}, class 2 = {bceij, cdehj}: object bcdej activates the wrong output more than the right one.
- For another problem with four objects (E3 in the proofs) the weights are wrong after any amount of training, if the average gains are used.

The reason is short: the limit weights maximize the average margin over the objects, while correct classification needs a positive margin for every single object.

**2. Exact criterion (Theorem 2, Corollary 3).** Let the correlations be binary (every hidden neuron responds to an object with the same fixed strength or not at all) and let a strongly feasible family exist. Call a hidden neuron pure for class k if it responds to objects of class k only. The limit weights are strongly feasible if and only if, for each class, the pure neurons that respond to the most objects cover the class, and no other neuron has an equal or larger difference between its average activity on the class and on the other classes. It is enough that they cover the class and no impure neuron responds to more objects of the class than they do.

**3. Learning from losses only (Theorems 4 to 7).** Drop the gain for objects of the own class and keep the loss for the others. The rule stays local: it uses the activity of the hidden neuron and the information whether the object belongs to the own class. Its limit is strongly feasible whenever a strongly feasible family exists, also for graded correlations. If such a family exists, the hidden layer is ideal and the learning rate is the constant 1/R, the learned weights are correct with probability at least 1 − α after the following number N of presented objects. With all other quantities fixed, this number grows only with the logarithm of the number of hidden neurons:

N ≥ max{ (2R/(γ'β)) ln(3|J|²/ρ), 8R² ln(2|J|K/α)/(Tγ'²β²) }.

Here |J| is the number of hidden neurons, K the number of classes, T the length of a presentation, α the failure probability, β the smallest average loss of an impure neuron, ρ the smallest positive correlation, R a bound on the gain factors and γ' the rate factor of the hidden layer. Among all mixtures of the two parts with fixed coefficients, only the one without the reward works for all these problems.

**4. Limits of local information (Theorems 8 and 9).** Some problems have correct weights but no strongly feasible ones. Two such problems with four objects look the same to every single hidden neuron, class by class, and have no common correct weights. So for every rule that adds up gains depending on one hidden neuron, the class signal and the class size, and whose weights have a limit fixed by the average gains, the limit weights are wrong on one of them. For four or more classes and equally often presented objects a similar statement holds for all rules in which an output neuron sees all hidden activities but only the own-class bit and the class size: for some problem they find correct weights with probability at most 2/3.

**5. A rule for all problems with correct weights (Theorem 10).** If the right output does not lead by a threshold, its weights are pushed towards the active hidden neurons and those of the strongest rival away from them. For a given hidden layer and long enough presentations this standard margin argument gives at most 64 K ln|J|/g² updates, where g is the best possible smallest margin times γ'. The outputs have to be compared for this, which goes beyond the rule of [1]. The threshold needs a lower bound on g, and g can be exponentially small in |J|.

## Simulation

Spiking network with one hidden layer, trained as in [1] (`sim/network.py`, seeds 0 to 3). Hidden layer: 400 presentations of 2000 steps. Output layer: 10000 presentations of 200 steps; the rule of Theorem 10 stops by itself, here after 8 to 32 of them. The table gives the share of 200 test presentations of 200 steps in which the critical object is classified correctly (a tie counts as an error), as the range over four seeds.

| Problem, critical object | Rule of [1] | Losses only | Rule of Theorem 10 |
|---|---|---|---|
| {abf, cef, ef}, {df}; object abf | 0.65 to 0.69 | 1.00 | 0.75 to 1.00 |
| {abc, abd}, {abe, fg, fgh}; object abe | 0.00 | 0.99 to 1.00 | 0.88 to 0.93 |
| the same with spontaneous rate 0.05 | 0.00 | 0.67 to 0.69 | 0.79 to 1.00 |
| Problem P of Theorem 8 (no strongly feasible family); object {1} | 0.12 to 0.18 | 0.13 to 0.18 | 0.68 to 0.94 |

In the first problem the margin of abf only tends to 0, so the rule of [1] is still right more often than not after this training. With the rule of Theorem 10 other objects can be the hardest: the lowest share over all objects is 0.71 to 0.82, 0.88 to 0.93, 0.79 to 0.90 and 0.56 to 0.75 in the four rows. The parameters are far below those required by Theorem 10, so the last column illustrates the rule and does not test the theorem.

## Scope

- The finite bounds for the output layer hold for a given hidden layer. For the full network the statements are about the limit and use the theorems of [1] on the hidden layers.
- The bias is 1/2 as in the main results of [1]. For a smaller bias, where the hidden layer is not ideal, an example with wrong limit weights is already given in [1] (Proposition 20).
- A positive spontaneous rate violates an assumption of [1] and is covered by the simulation only.
- Without a strongly feasible family neither rule is always better: there is a problem on which the rule of [1] is correct and learning from losses only gives a tie, and one on which it is the other way round, with an error of the rule of [1].
- Whether Theorem 9 also holds for three classes is open.
- To our knowledge the results are new. The doctoral thesis [5] on this network is not covered by this comparison.

## Files

- [`proofs/PROOFS.md`](proofs/PROOFS.md): all statements with proofs.
- `sim/check.py`: exact checks of the examples, of Theorem 2, Corollary 3 and Theorem 4 on 6000 random problems, of Theorem 7 on a grid of coefficients, and of Theorems 8 and 9.
- `sim/network.py`: the spiking simulation. Both scripts need numpy, `check.py` also scipy.

## References

1. S. Jaffard, S. Vaiter, P. Reynaud-Bouret. CHANI: Correlation-based Hawkes Aggregation of Neurons with bio-Inspiration. Journal of Machine Learning Research 27, 2026. [Paper](https://www.jmlr.org/papers/v27/24-0783.html)
2. S. Jaffard, S. Vaiter, A. Muzy, P. Reynaud-Bouret. Provable local learning rule by expert aggregation for a Hawkes network. AISTATS 2024. [arXiv:2304.08061](https://arxiv.org/abs/2304.08061)
3. S. Jaffard, I. F. Sbalzarini. Chemical Reaction Networks Learn Better than Spiking Neural Networks. 2026. [arXiv:2603.12060](https://arxiv.org/abs/2603.12060)
4. N. Cesa-Bianchi, G. Lugosi. Prediction, Learning, and Games. Cambridge University Press, 2006. Theorem 2.3.
5. S. Jaffard. Spiking neural networks: learning as point processes. Doctoral thesis, Université Côte d'Azur, 2025.
