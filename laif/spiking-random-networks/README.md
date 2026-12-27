# Random spiking networks: how far flipped inputs spread with depth and time

26 December 2026

A network of integrate-and-fire neurons with random Gaussian weights reads n inputs of ±1 for T time steps and names the output neuron with the most spikes. How likely is another label when a fraction ν of the inputs is flipped, and how many flips are needed to change the label at all? In [1] such networks are shown to be stable for a fixed pair of inputs that differ in few places. It is left open there whether large widths are needed, whether the dependence on the depth L and on the number of steps T is intrinsic, and how far the nearest input with another label is.

The answers below hold for neurons without leak (β = 1), for a threshold θ > 0, and for fixed L, T and θ where constants are not written out. The proofs are on paper, and nothing on this page is checked in Lean.

| Question | Previous best bound | Here |
|---|---|---|
| Number of flips to the nearest input with another label, inputs constant in time | open [1] | order n^(1/(1+2^(L−1))) up to powers of log n, matching bounds: n^(1/2), n^(1/3), n^(1/5) for L = 1, 2, 3 |
| Probability of another label for a fraction ν of flips, L ≥ 2 | order ν^(1/2^(2L+1)) for wide networks and small ν [1] | order ν^(1/2^L) for all widths and all ν, and this exponent is the best possible |
| Probability that the spike at time T differs, one neuron, constant inputs | order T²√ν [1] | order T√ν, matching bounds |
| The same with inputs that change with time | order T²√ν log n [1] | order T^(3/2)√ν, and at least order T√ν |

## Model

Layer l has n_l neurons, n_0 = n, and the weights into it are independent N(0, 1/n_(l−1)). A neuron with input vectors x_1, x_2, … starts at u_0 = 0 and adds w·x_t to its potential in step t. It spikes when the potential reaches θ, and after a spike θ is subtracted at the next step. The outputs are +1 (spike) and −1. The label is the output neuron with the largest number of spikes up to time T, with a fixed rule for ties. "Constant inputs" means x_t = x for all t. This is the model of [1] with β = 1.

## Results

**1. Distance to the nearest input with another label** ([proofs](proofs/DISTANCE.md)). Let D be the smallest number of flips of a constant input x that changes the label, with hidden layers of width n and

h_L(n) = n^(1/(1+2^(L−1))) · (log n)^(−2^(L−1)/(1+2^(L−1))).

- For every η > 0 there are 0 < a < b with P[a·h_L(n) ≤ D ≤ b·h_L(n)] ≥ 1 − η for all large n. The mean of min(D, n+1) has the same order. This holds for every fixed input x, and so for a random one.
- For L = 1 and two outputs there is a sharp law: D·√(log n / n) − Δ/2 → 0 in probability, where Δ is the distance in the plane from the two output currents to the region of the other label.
- The lower bound for D is explicit in T, θ and the widths.

The first layer sees h flips as a change of relative size √(h/n), and every further spiking layer takes a square root again. There are about n^h ways to choose the flips, so the largest change of an output current is (h/n)^(1/2^L)·√(h log n). The label can change when this is of order 1. For wide random networks in the Gaussian limit, the distance is of order √(n/log n) at any fixed depth when the correlation of two outputs is a differentiable function of the correlation of the inputs up to correlation 1, as for ReLU [2]; related guarantees for ReLU networks and other norms are in [6]. A spike threshold does not have this property: the correlation drops like a square root in every layer. So with one hidden layer or more the distance in spiking networks is smaller by a power of n.

There is no conflict with the stability result of [1]. For one fixed input y at such a distance the label rarely changes, but among the many inputs at that distance some input has another label.

**2. Depth and width** ([proofs](proofs/DEPTH.md)). Let f be the label and let x, y differ in at most νn places at each step.

- P[f(x) ≠ f(y)] ≤ n_L · K^(2−2^(1−L)) · ν^(1/2^L) with K = 1.3·T(T+1)/θ, for all widths, all ν and also for inputs that change with time.
- For constant inputs the constant can be chosen free of θ, again for all widths.
- For constant inputs, equal widths n ≥ m_0 and 1/n ≤ ν ≤ ν_0, also P[f(x) ≠ f(y)] ≥ c·ν^(1/2^L), where c, m_0 and ν_0 depend on T, L, θ and n_L. So the exponent 1/2^L cannot be improved.
- If the hidden widths stay fixed while n grows, the probability is at most n_1·K·√ν at every depth.

For L = 1 the order √ν up to a logarithm follows from [1], so the gain in the exponent starts at L = 2. For T = 1 the network is a random threshold network. There the number of differing neurons is a Markov chain over the layers with a square root law in each step, which is used in [3] to show noise sensitivity when the depth grows; the typical effect of input flips in wide networks with sign activation, and large deviations from it, are studied in [7]. In the limit of infinite width, the halving of the exponent with every layer is known for step activations: the covariance of the limiting Gaussian field at correlation 1 − t has a term of order t^(1/2^k) after k layers [4, 5]. New here, to our knowledge, are the bounds for spiking neurons with T steps, for all finite widths, and with inputs that change with time.

**3. Number of time steps** ([proofs](proofs/TIME.md)). One neuron, x and y differ in at most νn places at each step.

- Constant inputs: the spike at time T and the number of spikes up to T differ with probability of order min(1, 1/θ)·T√ν, and some spike up to time T differs with probability of order T²√ν for θ ≤ 1. The lower bounds hold for θ ≤ T and small ν, with ranges given in the proofs.
- Inputs that change with time: the spike at time T differs with probability at most 12(√(2T) + 2 + ln T)·T√ν/θ, with no condition on n and no logarithm of n. If the initial potential is uniform on [0, θ), the bound is 6.4·T√ν/θ.
- For θ ≤ 1 there are inputs for which this probability is at least 0.0021·T√ν/θ (T even, T√ν ≤ θ, n large enough). So for changing inputs the growth 1/θ for small θ is real. This hints at a possible gap in the form of Theorem 1 of [1] for changing inputs, where the constant does not depend on θ: for T = 2, ν = 1/n and θ = n^(−1/2) the probability is at least 0.158 for every n. For fixed θ and large n there is no conflict.

## Checks

The scripts in `sim/` run on one core in about two minutes in total and stop at the first failed assertion.

- `distance.py`: the closed form for constant inputs, the crossing lemma, the sharp law for L = 1 up to n = 524288, and the square root per layer for L ≤ 3.
- `depth.py`, `depth_limit.py`, `depth_wide.py`: the lemmas, narrow and mixed widths, small θ, and the exponent for L ≤ 3 with up to 25600 neurons per layer.
- `time_steps.py`: the lemmas on the number of spikes, and the lower and upper bounds with their constants. The constants of the upper bounds are far from tight.

The exponents 1/3 and 1/5 of the distance are not visible in simulations of this size: at n = 4000 the distance for L = 2 is about 5, and the logarithms still dominate.

## Scope

- L, T and θ are fixed while n grows in result 1. For L ≥ 2 the constants of the upper bound for D are not explicit.
- D is about the existence of a nearby input with another label. How to find it efficiently is not covered.
- For inputs that change with time, the exponent of T for a fixed θ lies between 1 and 3/2.
- Leak (β < 1) is not covered.

## References

[1] E. Araya, M. Datres, G. Kutyniok. Random spiking neural networks are stable and spectrally simple. ICLR 2026, arXiv:2511.00904

[2] G. De Palma, B. T. Kiani, S. Lloyd. Random deep neural networks are biased towards simple functions. NeurIPS 2019, arXiv:1812.10156

[3] J. Jonasson, J. E. Steif, O. Zetterqvist. Noise sensitivity and stability of deep neural networks for binary classification. Stochastic Processes and their Applications 165, 2023, arXiv:2308.09374

[4] S. Di Lillo, D. Marinucci, M. Salvi, S. Vigogna. Fractal and regular geometry of deep neural networks. arXiv:2504.06250

[5] A. Bietti, F. Bach. Deep equals shallow for ReLU networks in kernel regimes. ICLR 2021, arXiv:2009.14397

[6] G. De Palma, B. T. Kiani, S. Lloyd. Adversarial robustness guarantees for random deep neural networks. ICML 2021, arXiv:2004.05923

[7] B. Li, D. Saad. Large deviation analysis of function sensitivity in random deep neural networks. Journal of Physics A 53, 2020, arXiv:1910.05769

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
