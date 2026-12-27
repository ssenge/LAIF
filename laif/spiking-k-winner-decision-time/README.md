# How long a spiking k-winner circuit must wait

26 December 2026

A k-winner-take-all circuit sees n spike trains and has to name the k neurons with the highest rates. In [1] the spikes are independent Bernoulli variables, the rates come from a finite set R inside [c, C], and the question is how many time slots T are needed until every admissible input is decided with error at most δ. The bounds of [1] match in order for constant δ. This page gives the dependence on δ.

For rates a > b write

    λ(a,b) = −2 ln( √(ab) + √((1−a)(1−b)) ),

and let λ* be the smallest λ(a,b) over pairs in R. Let T_δ be the smallest number of slots with which some estimator, a circuit or not, has worst-case error at most δ.

## Results

**1. The waiting time.** For fixed n, k, R and δ → 0

    T_δ = [ ln(1/δ) + ln(k(n−k)) − ½ ln ln(1/δ) + O(1) ] / λ*.

Counting spikes and taking the k largest counts attains this. The leading term ln(1/δ)/λ* follows from classical large-deviation theory [2, 3]. Expansions of the same type for the error of selection by sample means or binomial counts, at given parameters, are in [4, 5]. The second-order terms come from the asymptotic worst-case error

    k(n−k) · (g+1)/(2(g−1)) · e^(−λT) / √(4πqT),   g = √(a(1−b)/(b(1−a))),   q = √(ab(1−a)(1−b)) e^λ,

maximized over the pairs a > b in R.

**2. All n, k, δ.** With T_R the parameter of [1], for every δ ≤ 1/16

    ¼ [ln(1/δ) + ln k(n−k)] T_R ≤ T_δ ≤ ⌈ [ln(1/δ) + ln k(n−k)] / λ* ⌉,

and 1/λ* lies between 2 T_R and T_R / min(c(1−c), C(1−C)). So the order is (ln(1/δ) + ln k(n−k)) T_R, with constants that depend only on c and C. The lower bound in Theorem 4 of [1] stays bounded as δ → 0.

**3. A circuit with the best constant.** In the model of [1], n(n−1) hidden threshold neurons with memory T output the k largest counts at time T+2. The error is at most k(n−k) e^(−λ*T).

**4. The race circuit.** Algorithm 1 of [1] lets the outputs race to a threshold. With deadline m, memory at least m and any integer threshold of 2 or more, its worst-case error decays more slowly than e^(−λ*m): the exponent is at most 0.87 λ* for rates 0.7 and 0.3, and at most 0.97 λ* for rates 0.6 and 0.5.

**5. Random decision times.** If the circuit may choose when to stop, the worst mean time is at least T_R (1−2δ) ln((1−δ)/δ). For two rates this is attained up to a factor 1 + o(1), by stopping once the k-th and (k+1)-th largest counts are a fixed distance apart. For δ → 0, T_R ln(1/δ) is therefore the exact mean time, and a fixed deadline needs at least twice as long.

Proofs: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Checks

`python sim/check.py` (NumPy, mpmath, about 10 seconds) compares the error formula with the exact Bayes error over all count vectors, tests the finite bounds on 6 rate pairs up to n = 40 and T = 60, simulates the circuit of result 3 slot by slot on every input of four small sizes, and simulates Algorithm 1 for one parameter set.

## Scope

- Results 3 and 4 read the circuits differently. In result 3 the output is read at the fixed time T+2; in result 4 the first k outputs that spike together decide, as in [1].
- Result 4 bounds the exponent of the race circuit from above. Its exact value is open.
- Result 1 is for fixed n, k, R. For k = 1, two rates, a fixed small δ and n → ∞, the waiting time is about ln n / d(a‖b) instead, with d the relative entropy.
- The hidden layer of result 3 is quadratic in n and its memory grows with T.
- The proofs are written proofs, not machine-checked.

## References

[1] L. Su, C.-J. Chang, N. Lynch. Spike-Based Winner-Take-All Computation: Fundamental Limits and Order-Optimal Circuits. arXiv:1904.10399.

[2] H. Chernoff. A measure of asymptotic efficiency for tests of a hypothesis based on the sum of observations. Annals of Mathematical Statistics, 1952.

[3] P. Glynn, S. Juneja. A large deviations perspective on ordinal optimization. Winter Simulation Conference, 2004.

[4] X. Shi, Y. Peng, B. Tuffin. Series expansion of probability of correct selection for improved finite budget allocation in ranking and selection. arXiv:2411.10695.

[5] Y. Wu, P. Chen. Least-favorable location for binomial top-t selection. arXiv:2609.03466.


## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
