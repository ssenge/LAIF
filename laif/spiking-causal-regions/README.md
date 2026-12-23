# Causal regions of time-to-first-spike networks

23 December 2026

In a time-to-first-spike network every neuron fires at most once, and it is influenced only by the inputs that arrive before it fires. These inputs form its *causal set*. The causal sets of all neurons divide the space of input times into *causal regions*, on which the output times are affine functions, like the activation regions of a ReLU network. The largest possible number of regions was bounded in [1], and an upper bound by poly-Bernoulli numbers is given in [3]. For one layer the largest number is known if all neurons have the same weight vector and only the thresholds are free [1], and it is left open in [1] how much larger it can be with free weights. This page shows that the bound by poly-Bernoulli numbers is attained asymptotically for a fixed number m of neurons and many inputs, and it gives the exact number for d = 2 and d = 3 inputs. For a fixed number d ≥ 3 of inputs and many neurons it gives a larger lower bound.

Let R(d, m) be the largest number of causal regions of one layer with d inputs and m neurons with positive weights. If all neurons have the same weight vector, with free thresholds, the largest number is (m + 1)^d − m^d [1]. We call this the case of equal weights.

| R(d, m) | Previous best bounds | Here | Status |
|---|---|---|---|
| m fixed, d → ∞ | at least (m + 1)^d − m^d [1]; at most about m!·(m + 1)^d, implied by [3] | m!·(m + 1)^d·(1 − o(1)) is attained (Theorem 1) | Proof.paper |
| d fixed, m → ∞ | Θ(m^{d−1}) [1]; the factor of m^{d−1} is at least d and at most 2^{O(d²)}, implied by [1] | the factor is at least a_d ≥ (2.15 − o(1))^d (Theorem 2) | Proof.paper |
| d = 3 | at least 3m² + 3m + 1 [1] | exactly 4m² + 2m + 1 (Theorem 3) | Proof.paper |

For d = 2 the freedom of the weights gains nothing: R(2, m) = 2m + 1 (see the remark after Lemma 2). To our knowledge the lower bounds of Theorems 1 and 2 and the exact number for d = 3 are new. The upper bounds of Lemma 2 are simple counts, and closely related upper bounds are given in [1] and [3].

So for m fixed neurons the freedom of the weights gains exactly the factor m! in the limit. For a fixed number d ≥ 3 of inputs and many neurons it gains at least a_d/d, for example 43/24 for d = 4, and this grows exponentially with d.

## Model

The model is that of [1]. A neuron with weights w_1, ..., w_d > 0 and threshold θ > 0 gets the spike times t_1, ..., t_d and fires at the only time T with Σ_i w_i (T − t_i)_+ = θ. Here x_+ = max(x, 0). Its causal set is S = {i : t_i < T}, which is never empty. In a layer, m neurons get the same input times. Neuron r has the weights w^r, the threshold θ_r, the firing time T_r and the causal set S_r. A *causal region* is the set of all t ∈ ℝ^d with a given tuple (S_1, ..., S_m), if this set is not empty. We divide the weights of each neuron by its threshold and write u^r = w^r/θ_r, so that Σ_i u_i^r (T_r − t_i)_+ = 1. A shift of all times changes no causal set, so we may work in the space 𝒯 = ℝ^d/ℝ(1, ..., 1) of dimension d − 1.

**Lemma 1.** *(a) Every causal region is convex. (b) Every causal region has inner points. So for a layer with a given number of regions all layers with weights close enough to it have at least as many, and R(d, m) is attained by weights outside any given set of measure zero.*

*Proof.* (a) If S is the causal set of a neuron, then T = (1 + Σ_{i∈S} u_i t_i)/Σ_{i∈S} u_i. So the region is given by the linear conditions t_i < T for i ∈ S and T ≤ t_j for j ∉ S, for every neuron [1]. These conditions are also sufficient.

(b) Let t be in the region. We may assume min t_i = 0, and then all T_r > 0. Let t' = (1 + ε)t. For each neuron Σ_i u_i ((1 + ε)T − t'_i)_+ = 1 + ε > 1, so T' < (1 + ε)T. For j ∉ S we get t'_j ≥ (1 + ε)T > T'. For i ∈ S we have t_i < T, and for small ε also t'_i < T', since T is continuous in t. So t' is in the same region and satisfies all conditions strictly. Strict conditions remain true for small changes of t and of the weights. ∎

**Lemma 2.** *For all d ≥ 2 and m ≥ 1, R(d, m) ≤ min(m!·((m + 1)^d − m^d), d!·Σ_{k=0}^{d−1} C(m(d − 1), k)).*

*Proof.* Let r_1, ..., r_m be the neurons in the order of their firing times, T_{r_1} ≤ ... ≤ T_{r_m}. Then S_{r_1} ⊆ ... ⊆ S_{r_m}, since S_r = {i : t_i < T_r}. There are m! orders, and for each order (m + 1)^d − m^d chains with S_{r_1} ≠ ∅: each input has one of m + 1 levels, the number of sets in the chain that do not contain it, and at least one input has level 0. This is the first bound. (The exact number of the tuples whose sets form a chain in some order is a poly-Bernoulli number [3], up to the condition that no set is empty.)

For the second bound let the order of the input times be fixed, t_{p(1)} ≤ ... ≤ t_{p(d)}. The input p(j) is not in S_r if and only if Σ_i u_i^r (t_{p(j)} − t_i)_+ ≥ 1. In the cone of this order the left side is linear, and for j = 1 it is 0. So the tuple is given by the position of t to m(d − 1) hyperplanes of 𝒯. By Lemma 1 (b) it is enough to count regions with inner points, and m(d − 1) hyperplanes divide ℝ^{d−1} into at most Σ_{k<d} C(m(d − 1), k) parts. Every region has an inner point with different input times, so it is counted in one of the d! cones. (The same method, hyperplanes for a fixed order of the input times, is used in [3, Theorem 6.2] for networks with several layers. For one layer and fixed d that bound also has the order m^{d−1}.) ∎

For d = 2 only one of the inputs can be missing in a causal set. With x = t_1 − t_2 neuron r has the causal set {1} for x ≤ −1/u_1^r, {2} for x ≥ 1/u_2^r and {1, 2} between them. These 2m points divide the line into at most 2m + 1 parts, and equal weights with different thresholds attain this.

## A fixed number of neurons

**Theorem 1.** *For every fixed m, R(d, m)/(m + 1)^d → m! for d → ∞. More exactly, R(d, m) ≥ m!·((m + 1)^d − 2m·(m + 1)^d (1 − 1/(m + 1))^{⌊d/m⌋}).*

*Proof.* The upper bound is Lemma 2. For the lower bound let input i have the type c(i) ∈ {1, ..., m}, where every type occurs at least ⌊d/m⌋ times, and let u_i^r = 1 + m if c(i) = r and u_i^r = 1 otherwise.

Let B_0, B_1, ..., B_m be a partition of the inputs such that B_0 contains an input of every type and B_1, ..., B_{m−1} are not empty, and let r_1, ..., r_m be an order of the neurons. *Claim: there are input times for which S_{r_a} = B_0 ∪ ... ∪ B_{a−1} for a = 1, ..., m.*

For a small η > 0 we want T_{r_a} = aη. Set t_i = (a + 1)η − η² for i ∈ B_a with 1 ≤ a ≤ m − 1, and t_i = (m + 1)η for i ∈ B_m. For i ∈ B_0 set t_i = −y_i, where the numbers y_i > 0 are still to be chosen. Neuron r = r_a fires at the time aη if and only if

Σ_{i∈B_0} u_i^r y_i = 1 − e_r, where e_r = aη Σ_{i∈B_0} u_i^r + Σ_{b=1}^{a−1} Σ_{i∈B_b} u_i^r ((a − b − 1)η + η²),

and e_r → 0 for η → 0. Give the same value z_c to all inputs of type c in B_0, and let n_c ≥ 1 be their number. With x_c = n_c z_c the conditions are Σ_c x_c + m x_r = 1 − e_r for all r. The matrix of this system is J + mI, where J is the matrix of ones, so it is invertible, and for e = 0 the solution is x_c = 1/(2m) > 0. So for small η there is a solution with all y_i > 0. Then neuron r_a fires at the time aη. The inputs of B_b with b ≥ 1 arrive after bη and before (b + 1)η, or for b = m after all neurons have fired. So the causal set of r_a is B_0 ∪ ... ∪ B_{a−1}, and the claim is proved.

Different choices give different tuples: B_1, ..., B_{m−1} are not empty, so the causal sets are different, their inclusions give the order, and then the sets B_a are determined. For each of the m! orders there are (m + 1)^d partitions. At most m(m + 1)^d (1 − 1/(m + 1))^{⌊d/m⌋} of them have a type that is missing in B_0, and at most (m − 1)(m + 1)^d (1 − 1/(m + 1))^d have an empty set among B_1, ..., B_{m−1}. ∎

## A fixed number of inputs

Let a_d be the coefficient of x^{d−1} in (2e^{x/2} − 1)^d.

| d | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| a_d | 2.00 | 3.75 | 7.17 | 13.98 | 27.72 |
| factor for equal weights, d | 2 | 3 | 4 | 5 | 6 |

**Theorem 2.** *For all d ≥ 2 and m ≥ d − 1, R(d, m) ≥ a_d · m(m − 1) ··· (m − d + 2). For fixed d and m → ∞, R(d, m) ≤ (d(d − 1)^{d−1} + o(1)) m^{d−1}. Moreover a_d^{1/d} → min_{x>0} (2e^{x/2} − 1)/x = 2.155...*

*Proof.* The upper bound is the second bound of Lemma 2, since d!·(m(d − 1))^{d−1}/(d − 1)! = d(d − 1)^{d−1} m^{d−1}.

*Regions and crossing points.* For a neuron r and an input j let H_{r,j} be the set of all t ∈ 𝒯 with T_r = t_j, that is, Σ_i u_i^r (t_j − t_i)_+ = 1. Let p ∈ 𝒯 be a point with different input times at which exactly d − 1 of the equations T_r = t_j hold, where the d − 1 linear equations that describe them near p are independent. We call p a crossing point. Choose a linear function ℓ on 𝒯 that is not constant on any of the finitely many lines that arise as an intersection of d − 2 of these d − 1 hyperplanes, for all crossing points. Near p the hyperplanes divide 𝒯 into 2^{d−1} cones, and all sign patterns of the d − 1 equations belong to different tuples. In exactly one of these cones ℓ has its only minimum at p. The region that contains the interior of this cone near p is convex, so p is the only minimum of ℓ on its closure. So different crossing points give different regions, and the number of regions is at least the number of crossing points.

*Weights.* Let u_i^r = 1 + εv_i^r with a small ε > 0. We count crossing points of the following kind. Choose d − 1 different neurons and assign an input to each. Let R_j be the set of the neurons that are assigned to input j, n_j = |R_j|, J = {j : n_j ≥ 1} and I = {1, ..., d} \ J. Then Σ_j n_j = d − 1, so |I| = 1 + Σ_{j∈J} (n_j − 1) ≥ 1. We look for a point with T_r = t_j for all j ∈ J and r ∈ R_j of the form t_i = −y_i for i ∈ I with y_i > 0 and Σ_{i∈I} y_i = 1, and t_j = ετ_j for j ∈ J. Every point of 𝒯 near such a point has only one such form. The condition for r ∈ R_j is

Σ_{i∈I} (1 + εv_i^r)(ετ_j + y_i) + Σ_{l∈J} (1 + εv_l^r) ε(τ_j − τ_l)_+ = 1.

We subtract Σ y_i = 1, divide by ε and let ε → 0. The limit is

|I| τ_j + Σ_{l∈J} (τ_j − τ_l)_+ = −Σ_{i∈I} v_i^r y_i for j ∈ J, r ∈ R_j.  (1)

For (1) the right sides must be equal for all r ∈ R_j. These are Σ_{j∈J} (n_j − 1) = |I| − 1 homogeneous linear equations for y ∈ ℝ^I, and together with Σ y_i = 1 they have exactly one solution for almost all v. If it satisfies y > 0, the values τ_j follow from (1) one after the other in increasing order: the left side of (1) grows with τ_j and depends only on the τ_l that are smaller. For almost all v the numbers τ_j are different, and so are the numbers y_i. For j ∈ J no other equation T_q = t_j holds in the limit, that is, for each q ∉ R_j the value of τ that belongs to −Σ_{i∈I} v_i^q y_i differs from τ_j. For j ∈ I no equation T_q = t_j holds either, since for ε → 0 the sum Σ_i u_i^q (t_j − t_i)_+ goes to Σ_{i∈I} (y_i − y_j)_+ < Σ_{i∈I} y_i = 1. The derivative of the system in the unknowns (y, τ) is invertible: the equations for y do not contain τ, and in the equations for τ in increasing order the matrix is triangular with the diagonal entries |I| + |{l : τ_l < τ_j}| > 0. By the implicit function theorem there is a solution near that of (1) for every small ε, and the d − 1 linear equations that hold there are independent, since the derivative stays invertible. So it is a crossing point. Different assignments give different crossing points, since the assignment can be read off from the equations that hold at the point.

*The number of assignments.* Let all v_i^r be independent and uniform on [−1, 1]. The solutions of the |I| − 1 homogeneous equations almost surely form a line through 0 with no coordinate equal to 0. If all v_i^r with a fixed i change their sign, the distribution stays the same, and the coordinate y_i of the line changes its sign. So all 2^{|I|} sign patterns of a direction vector of the line are equally likely up to the common sign, and the line contains a vector y > 0 with probability 2·2^{−|I|} = 2^{1−|I|} = Π_{j∈J} 2^{−(n_j − 1)}. There are m(m − 1) ··· (m − d + 2)/Π_j n_j! assignments with the numbers n_1, ..., n_d. So the expected number of crossing points is m(m − 1) ··· (m − d + 2) times

Σ_{n_1 + ... + n_d = d − 1} Π_{j : n_j ≥ 1} 2^{−(n_j − 1)}/n_j!,

and this is the coefficient of x^{d−1} in (1 + Σ_{n≥1} 2·(x/2)^n/n!)^d = (2e^{x/2} − 1)^d. Some v has at least the expected number.

*Growth.* The function g(x) = 2e^{x/2} − 1 has positive coefficients. So a_d ≤ g(x)^d/x^{d−1} for every x > 0. The saddle point method for coefficients of powers [2, Section VIII.8] gives a_d = Θ(d^{−1/2}) (min_{x>0} g(x)/x)^d. The minimum is at x = 1.536... and has the value 2.155... ∎

## Three inputs

**Theorem 3.** *R(3, m) = 4m² + 2m + 1 for every m ≥ 1.*

*Proof.* By Lemma 1 we may leave out a set of measure zero of weights, and we assume that u_i^r ≠ u_i^s for r ≠ s and all i. The space 𝒯 is a plane. Let H_{r,j} be the set of all t with T_r = t_j. For j = 3, a = t_3 − t_1 and b = t_3 − t_2 it is given by u_1^r a_+ + u_2^r b_+ = 1. This is a segment in the quadrant a, b ≥ 0 with a ray at each end. So the 3m sets H_{r,j} are curves that are homeomorphic to a line and go to infinity at both ends.

*Crossings of H_{r,j} and H_{s,j} for r ≠ s.* Let j = 3. The rays of the two curves are parallel and different. So the curves meet only inside the quadrant a, b > 0, in at most one point, and they do so if and only if (u_1^r − u_1^s)(u_2^r − u_2^s) < 0. Among the three signs of u_i^r − u_i^s, i = 1, 2, 3, at most two of the three pairs are different. So for each pair r ≠ s there are at most two inputs j for which the curves meet.

*Crossings of H_{r,j} and H_{s,k} for j ≠ k.* Let j = 3, k = 1, where r = s is allowed. We look for t with T_r = t_3 and T_s = t_1. If t_1 < t_3, the second condition is u_2^s (t_1 − t_2) = 1, and the first one is u_1^r (t_3 − t_1) + u_2^r (t_3 − t_2) = 1. Its left side grows with t_3 and has the value u_2^r/u_2^s at t_3 = t_1. So there is a solution if and only if u_2^r < u_2^s, and only one. By symmetry there is exactly one solution with t_3 < t_1 if u_2^s < u_2^r, and none otherwise. A solution with t_1 = t_3 needs u_2^r = u_2^s, so r = s, and then it is the only one. In all cases the curves meet in exactly one point.

*Regions.* So the number X of common points of two of the curves is at most 3m² + 2·m(m − 1)/2 = 4m² − m. We add a point at infinity. The curves then form a connected plane graph. If no three curves meet in a point, it has X + 1 vertices and 3m + 2X edges, and by Euler's formula 1 + 3m + X faces. If more curves meet in a point, the number is not larger than 1 + 3m + X with X counted by pairs. Inside a face no equation T_r = t_j holds, so the tuple of causal sets is constant there. Every region has inner points, so R(3, m) ≤ 1 + 3m + 4m² − m = 4m² + 2m + 1. On the other hand two different faces belong to different regions: a region is convex, so its interior is connected, and this interior contains no point of a curve H_{r,j}, since every point t of the curve is a limit of points with j ∉ S_r and of points with j ∈ S_r. To see this, let min t_i = 0. For (1 + ε)t the sum in the condition T_r = t_j has the value 1 + ε, so T_r < t_j, and for (1 − ε)t it has the value 1 − ε, so T_r > t_j.

*Weights that attain the bound.* Let u_1^r increase and u_2^r decrease with r. Then for each pair r ≠ s the signs for i = 1 and i = 2 are different, and the third sign agrees with one of them, so exactly two of the three pairs of signs are different. So X = 4m² − m, and it remains to show that for almost all such weights no three curves meet in a point. Three curves with the inputs 1, 2 and 3 never meet: at a common point the earliest input would have T_r = t_j, but no input arrives before it. Three curves with the same j can only meet in the quadrant above, where they are segments of three lines, and almost always these have no common point. Now let T_r = T_s = t_3 and T_q = t_1 with r ≠ s. If t_3 < t_1, then t_3 − t_2 = 1/u_2^r = 1/u_2^s, a contradiction, and the same holds for t_3 = t_1. If t_1 < t_3, then t_1 − t_2 = 1/u_2^q and t_3 − t_1 = (1 − u_2^r/u_2^q)/(u_1^r + u_2^r), and the same with s for r. If q = r, the first value is 0 and the second one is not, and likewise for q = s. Otherwise the two values are equal only on the zero set of a polynomial that is not identically 0, so for almost all weights they are different. The other cases are the same with other names of the inputs. ∎

## Numerical check

`sim/regions.py` counts the regions exactly with linear programs, in two ways: for every order of the inputs, and for every chain of causal sets. Both give the same regions in twelve random layers with d ≤ 4. For d = 3 and m ≤ 8 it finds 4m² + 2m + 1 regions for weights as in Theorem 3 (for m ≤ 5 in both ways), and never more in three random layers for each m. For m = 2 and weights close to those in the proof of Theorem 1 the share of m!·(m + 1)^d grows from 0.28 for d = 2 to 0.79 for d = 8, with 10,305 regions against 6,305 for equal weights. For d = 4 and m = 3 the mean number of crossing points in the proof of Theorem 2 is 43 within the sampling error, as 3!·a_4 = 43.

## Not covered

Theorem 2 leaves a gap between a factor of about 2.155^d and one of 2^{O(d log d)}. Theorem 1 is for m fixed; it says nothing on m and d growing together. Networks with several layers are not treated. The results are not formalized.

## References

[1] M. Singh, G. Montúfar, G. Kutyniok. Polyhedral geometry of time-to-first-spike neural networks. arXiv:2609.11227, 2026.
[2] P. Flajolet, R. Sedgewick. Analytic Combinatorics. Cambridge University Press, 2009.
[3] D. Dold, D. Elbrächter, P. Petersen. Upper bounds on the number of causal pieces in spiking neural networks. arXiv:2610.22484, 2026.
