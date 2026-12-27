# Proofs: samples needed for the best ratio with two variables

## 1. Setting and results

Two independent nonnegative random variables V0, V1 with 0 < E max(V0,V1) < ∞ have unknown laws. A learner with budget k knows neither law and may draw at most k samples from each law (adaptively, on every outcome). It then stops online: it sees the two values one after the other, may accept at most one, and decides at once. The order is chosen by the learner from the samples and private randomness before any online value is seen (**free order**), or is uniformly random (**random order**). In the **i.i.d.** version the two laws are equal and the learner knows this. The ratio is E[accepted value] / E[max], where the expectation includes the samples.

Let C_FO,2 and C_RO,2 be the best worst-case ratios for known laws, and C_iid,2 the same for i.i.d. pairs. For a target C let k(ε) be the least budget for which one learner has ratio at least C − ε on every instance. For n variables, [698] (free order) and [699] (random order) settle the rate when the target is the infimum of the best ratios over all horizons, minus ε, and ask for the rate when the target is the constant of the given horizon n, minus ε. The case treated here is n = 2. The i.i.d. version of the question is added here; it is not posed in [698, 699].

**Theorem 1 (free order).** C_FO,2 = 4/5, and for the target 4/5 − ε:
1. k(ε) ≤ 3 for every ε ≥ 0. In particular three samples per variable give the ratio 4/5 with no loss.
2. k(ε) ≤ 2 for ε ≥ 1/500, k(ε) ≤ 1 for ε ≥ 1/45, and k(ε) = 0 for ε ≥ 3/10.
3. k(ε) ≥ 1 for 0 ≤ ε < 3/10, and k(ε) ≥ 2 for 0 ≤ ε < 0.0067.
4. If decisions may depend only on the labels and the relative order of the values seen, then one sample gives at most 7/9 and this is attained, two samples give at most 0.799994 < 4/5, and three samples are necessary and sufficient for 4/5.

So 2 ≤ k(0) ≤ 3. Whether two samples can give exactly 4/5 with a rule that uses the magnitudes of the values is not decided here.

**Theorem 2 (random order; the one-sample rule and its ratio 3/4 are known [700]).** C_RO,2 = 3/4. For the target 3/4 − ε, k(ε) = 1 for 0 ≤ ε < 1/4 and k(ε) = 0 for ε ≥ 1/4.

**Theorem 3 (i.i.d.).** C_iid,2 = C := (2+√2)/4. For the target C − ε, k(ε) = Θ(log(1/ε)) as ε → 0. For every finite budget the worst-case ratio is strictly below C.

**What is known.** The value C_FO,2 = 4/5 is stated in [701] and proved in [703], Section 7.1; the matching example is from [702]. The value C_iid,2 = (2+√2)/4 is stated in [701], and [703], Section 7.1, proves the lower bound. ([701] was read for its statements on n = 2 and on finite-query access, which is access to distribution functions and not to samples; it contains no sample-based result.) The rule of Theorem 2 with ratio 3/4 is in [700], Section 2.1 and Appendix A.3, in the stronger two-sided model. The argument for learners without samples is that of [699], end of Section 11. The proofs below are self-contained.

**Conventions.** Attach to every value (sample or online) an independent uniform mark and compare pairs (value, mark) lexicographically. Then there are no ties, and each event {V > t} is an upper set in this order. "Above" and "larger" refer to this order. A learner that rejects the first value may accept the second, so it always does. Adaptive requests can be answered from an array of k samples per variable drawn in advance, so the learner may be assumed to see the whole array.

**Reduction to a threshold.** E[W] = ∫ Pr(W > t) dt for W ≥ 0. So ratio ρ follows if, for every pair of laws and every t,

Pr(reward > t) ≥ ρ Pr(max(V0,V1) > t).   (1)

## 2. Free order: upper bounds on the ratio

**C_FO,2 ≤ 4/5.** This is the example of [702], rescaled. Let X be 2 or 0 with probability 1/2 each. Let Y be 1/p with probability p and 1 otherwise. Then E Y = 2 − p. Opening X first gives at most E max(X, 2−p) = 2 − p/2, and opening Y first gives at most E max(Y,1) = 2 − p. The maximum has mean 1 + (1−p)·3/2. As p → 0 the ratio tends to 2/(5/2) = 4/5.

**No samples: at most 1/2.** The argument is that of [699], end of Section 11. Let R > 1 and give the values R^j, R^(j+1) to the two labels in random permutation. Whatever label is opened, its value is the larger one with probability 1/2. If a_j is the probability of accepting a first value R^j (averaged over the permutation and the label opened), the larger value is obtained with probability (a_(j+1) + 1 − a_j)/2. Among j = 0,…,J−1 some j has a_(j+1) − a_j ≤ 1/J, so on one assignment the ratio is at most 1/2 + 1/(2J) + 1/R. Let J, R → ∞. (The averages are well defined, since without samples the label opened is independent of the permutation.) Conversely, opening a random label and accepting gives (E V0 + E V1)/2 ≥ E max/2. Hence k(ε) = 0 exactly for ε ≥ 3/10. The same argument, with the same bound, holds in random order.

**One sample: below 4/5 for every learner.** The bound is 0.793244 (rounded up), by an exact finite computation, as follows.

*Step 1: averaged learners.* After averaging over the exchange of labels and over permutations of the samples, a learner with k samples per label is described by λ(S0,S1), the probability of opening label 0, and z(S0,S1,x), the probability of opening label 0 and accepting its value x, with 0 ≤ z ≤ λ and λ(S0,S1) + λ(S1,S0) = 1. For label 1 the function is z(S1,S0,x). Let its ratio be at least ρ on all instances. Multiplying all data by a positive constant before applying the learner gives a learner with the same guarantee. For 0 < η < 1 and (i,j) ∈ Z² put v(i,j) = 2^i η^(−j), so that v(c+c') = v(c)v(c'). For an integer L ≥ 1 let (λ_(L,η), z_(L,η)) be the average of the learner over the multipliers v(c), c ∈ {0,…,L−1}². It again has ratio at least ρ on every instance, with values on the lattice or not.

*Step 2: one inequality and three limits.* Fix finitely supported laws P0, P1 on the tuples (i,j), i ∈ {0,1}, j ∈ {0,1,2}, and m0, m1 ≥ 0. Let X0, X1 and the samples be independent draws from these laws. Give label l the value v(i,j) according to P_l and, independently with probability p, replace it by m_l η^(−2)/p. Apply the averaged learner to this instance.

*First p → 0, with η and L fixed.* The probability that some sample is replaced is at most 2kp, and samples are independent of the online values, whose means stay bounded, so these outcomes contribute O(p) to the reward. The event that both online values are replaced also contributes O(p). A replaced online value of label l contributes at most m_l η^(−2) times the probability that label l is reached, up to O(p). Label 1 is reached with probability 1 − E z(S0,S1,X0), and label 0 with probability 1 − E z(S1,S0,X1). The expected maximum tends to E max(v(X0),v(X1)) + (m0+m1)η^(−2). With e_l(η) = E v(X_l) and (λ, z) = (λ_(L,η), z_(L,η)) this gives

E[ λ(S0,S1)(e1(η) − e0(η)) + z(S0,S1,X0)(v(X0) − e1(η) − m1 η^(−2)) + z(S1,S0,X1)(v(X1) − e0(η) − m0 η^(−2)) ] + e0(η) + (m0+m1)η^(−2) ≥ ρ (E max(v(X0),v(X1)) + (m0+m1)η^(−2)).

The replaced values have disappeared from the arguments of λ and z: only finitely many tuples of lattice values occur.

*Then L → ∞, with η fixed.* Regard λ_(L,η) and z_(L,η) as functions of tuples in Z². Under a common shift of the tuple by s they change by O(|s|/L). There are countably many tuples and all values lie in [0,1], so along a subsequence the functions converge at every tuple. The limit (λ_η, z_η) is exactly invariant under common shifts, satisfies the constraints of Step 1, and satisfies the last inequality.

*Then η → 0.* Divide the inequality by η^(−2) and pass to a subsequence along which (λ_η, z_η) converges at every tuple. The limit rule (λ, z) is again invariant under common shifts and satisfies the constraints of Step 1. Since η² v(i,j) = 2^i η^(2−j), the scaled values tend to val(i,2) = 2^i and val(i,j) = 0 for j < 2. With e_l = E val X_l the limit rule satisfies

E[ λ(S0,S1)(e1 − e0) + z(S0,S1,X0)(val X0 − e1 − m1) + z(S1,S0,X1)(val X1 − e0 − m0) ] + e0 + m0 + m1 ≥ ρ (E max(val X0, val X1) + m0 + m1).   (2)

*Step 3: duality.* Divide (2) by the bracket on the right and take a convex combination over finitely many instances. For fixed weights, the maximum of the left side over all invariant rules is explicit: on each class of (S0,S1) under shifts the best z is λ or 0 according to the sign of its coefficient, and λ then goes to the better of the two labels (a class that equals its own label exchange has λ = 1/2). The file `certificates/lower_all_k1.json` lists 40 instances with rational data, and `certificates/lower_all.py` evaluates this maximum in rational arithmetic. The result is less than 0.793244. Hence k(ε) ≥ 2 whenever 4/5 − ε > 0.793244, in particular for ε < 0.0067.

**Order-only rules.** Such a rule with k samples is given by λ(w), the probability of opening label 0 when the 2k samples form the word w in {0,1} (labels from the largest to the smallest), and z(w,l,j), the probability of opening l and accepting when exactly j samples exceed the online value. For these rules (1) is also necessary for ratio ρ. Indeed, if (1) fails at t for some laws, replace the values monotonically by values in (1,1+δ) above t and in (0,δ) below t. This does not change the behaviour of the rule, and the ratio tends to Pr(reward > t)/Pr(max > t) as δ → 0. Taking a convex combination of finitely many normalized inequalities (1) and maximizing word by word as in Step 3 bounds every order-only rule.
- k = 1: the bound is 7/9, proved below.
- k = 2: `certificates/lower_k2.json` lists 15 instances with rational weights. The exact maximum computed by `certificates/lower.py` is less than 0.799994. So order-only rules with two samples do not reach 4/5.

*Proof of the bound 7/9 for k = 1.* Averaging with the label-exchanged rule, describe the rule by G and L = 1 − G, the probabilities of opening the label with the larger and with the smaller sample, by u_j, the probability of opening the larger label and accepting when j samples exceed the value, and by v_j, the same for the smaller label. So 0 ≤ u_j ≤ G and 0 ≤ v_j ≤ L. Put U = (u_0+u_1)/2 and v = (v_1+v_2)/2.

Instance A: V0 has mass 2/3 in a high block and 1/3 in a low block. V1 lies in a middle block, except for mass d above everything. Take t just below that top part. Divide (1) by d and let d → 0. The left side tends to the probability that V1 is taken when its value is on top. V0's sample is high with probability 2/3 (then label 0 has the larger sample), and otherwise low. So the limit is 1 − F_A with

F_A = (2/3)[(2/3)U + (1/3)u_2 + L − v_0] + (1/3)[(2/3)v_0 + (1/3)v + G − u_0].

Instance B: V0 has mass 1/3 in the high block and 2/3 in the low block, V1 lies in the middle block, and t is just below the middle block. Then the maximum always exceeds t, and the reward does not with probability

F_B = (1/3)(2/3)[u_2 + L − v] + (2/3)(2/3)[v + G − U].

A ratio ρ needs F_A ≤ 1−ρ and F_B ≤ 1−ρ. Now

9(8F_A + 5F_B) = 12U + 26u_2 + 18v + 58L − 32v_0 + 44G − 24u_0 ≥ 58L − 32L + 44G − 18G = 26,

using U ≥ u_0/2, v_0 ≤ L and u_0 ≤ G. Hence 13(1−ρ) ≥ 26/9, that is ρ ≤ 7/9. ∎

## 3. Free order: one sample gives 7/9

Rule: open the label with the **smaller** sample with probability 2/3, the other with probability 1/3. Accept the first value if and only if it exceeds both samples.

Fix t, let a = Pr(V0 > t), b = Pr(V1 > t). The four values (sample and online value of each label) are independent, and the two values of one label are exchangeable. Given the word formed by the labels of the four values from the top and the number c of values above t, average the indicator of {reward > t} minus 7/9 times the indicator of {max > t} over the four ways to choose which value of each label is the online one. Multiplied by 36 this gives

| word (or its label exchange) | c=0 | c=1 | c=2 | c=3 | c=4 |
|---|---|---|---|---|---|
| 0011 | 0 | 4 | 2 | 5 | 8 |
| 0101 | 0 | −2 | 0 | 5 | 8 |
| 0110 | 0 | 1 | 0 | −4 | 8 |

(`certificates/table_one_sample.py` prints the table.) Let D be 36 times the difference of the two sides of (1) for ρ = 7/9.

*c = 1.* Let the value above t have label 0. Condition on the other value x of label 0, below t, and let h be the conditional probability that a value of label 1 below t exceeds x. The words 0011, 0101, 0110 occur when x is above both, between, and below both values of label 1. Their conditional probabilities are (1−h)², 2h(1−h), h². The mean entry is 4(1−h)² − 4h(1−h) + h² = (2−3h)² ≥ 0.

*c = 3.* If the value below t has label 1, the words are 0011, 0101 (entry 5) and 1001 (entry −4), the last one when the value of label 1 above t exceeds both values of label 0. Let P be the probability of this last event given that two values of label 0 and one of label 1 lie above t. The mean entry is 5 − 9P. If the value below t has label 0, the mean entry is 5 − 9P', with P' defined by exchange of labels. Let r be the probability that a value of label 1 exceeds one of label 0, given that both lie above t. Then P ≤ r and P' ≤ 1 − r, so P + P' ≤ 1.

*Sum.* Dropping the c = 1 terms,

D/2 ≥ a²(1−b)² + b²(1−a)² + a²b(1−b)(5−9P) + ab²(1−a)(5−9P') + 4a²b².

The right side is linear and decreasing in P and P'. On {P, P' ≥ 0, P + P' ≤ 1} it is least at (1,0) or (0,1). By symmetry take (1,0). If ab = 0 the right side is nonnegative. Otherwise divide by a²b² and put x = (1−b)/b ≥ 0, y = (1−a)/a ≥ 0. The result is

x² + y² − 4x + 5y + 4 = (x−2)² + y² + 5y ≥ 0.

So (1) holds with ρ = 7/9, and k(ε) ≤ 1 for ε ≥ 4/5 − 7/9 = 1/45. ∎

## 4. Free order: two and three samples

Let k = 3. Write the word w of the six samples from the largest to the smallest. With probability λ(w) open label 0, and otherwise label 1. If label 0 is opened and j samples exceed its value, accept with probability 1 for j = 0, z1(w)/λ(w) for j = 1, z2(w)/λ(w) for j = 2, and 0 for j ≥ 3. If label 1 is opened, use the same rule with the labels exchanged, that is, with the word w' obtained by exchanging 0 and 1; note λ(w') = 1 − λ(w). All entries are multiples of 1/60:

| w | 60 λ | 60 z1 | 60 z2 |
|---|---|---|---|
| 000111 | 15 | 15 | 12 |
| 001011 | 15 | 14 | 3 |
| 001101 | 17 | 8 | 1 |
| 001110 | 13 | 11 | 0 |
| 010011 | 19 | 19 | 0 |
| 010101 | 20 | 19 | 0 |
| 010110 | 18 | 18 | 1 |
| 011001 | 28 | 28 | 4 |
| 011010 | 26 | 26 | 3 |
| 011100 | 38 | 37 | 17 |
| 100011 | 22 | 22 | 18 |
| 100101 | 34 | 32 | 9 |
| 100110 | 32 | 26 | 15 |
| 101001 | 42 | 40 | 9 |
| 101010 | 40 | 34 | 13 |
| 101100 | 41 | 36 | 22 |
| 110001 | 47 | 39 | 46 |
| 110010 | 43 | 32 | 31 |
| 110100 | 45 | 35 | 28 |
| 111000 | 45 | 22 | 6 |

**Proposition 4.** This rule satisfies (1) with ρ = 4/5 for all pairs of laws and all t.

*Proof.* Draw N = 4 independent values of each label. Let u be the word of the eight labels from the top and c the number of values above t. Choose uniformly one of the four values of each label as the online value and three as samples. Let A(u,c) be the average, over these choices, of Pr(reward > t) minus (4/5)·1{max > t}. Then the left side minus the right side of (1) equals E A(u,c).

Next, let σ be a word with two letters of each label together with a cut position. Its *slots* are the gaps between consecutive letters and the two ends, the gap that contains the cut being split into two. A *flag* is a pair (label, slot). Draw two values of each label; if they form σ, let f be the vector whose entry at a flag (l,s) is the conditional probability, given these four values, that a fresh value of label l falls in slot s. For a positive semidefinite matrix Q_σ,

E[ 1{σ} f^T Q_σ f ] ≥ 0.   (3)

The entry f_g f_h is the conditional probability that two further independent values fall in the slots of g and h. So (3) is the expectation of a function of six independent values, at most four of each label, and equals E B_σ(u,c), where B_σ(u,c) averages over the choices of these values among the eight. The file `certificates/certificate_FO_k3.json` gives rational matrices Q_σ = B Y B^T with Y positive definite, for one representative of each pair of types under label exchange; the other type gets the image of the same matrix. The program `certificates/verify_upper.py` checks in rational arithmetic that every Y is positive definite (all elimination pivots are positive), that the rule above is feasible, and that

A(u,c) − Σ_σ B_σ(u,c) ≥ 0 for all 70·9 = 630 pairs (u,c).

Taking expectations gives E A(u,c) ≥ 0. ∎

**Two samples.** The same check with k = 2, N = 4 and ρ = 399/500 gives a rule with two samples per variable and ratio at least 399/500 = 0.798, so k(ε) ≤ 2 for ε ≥ 1/500. This rule is not printed here: it is contained, together with its matrices, in `certificates/certificate_FO_k2.json` (entry `rule`: for each word of the four samples, λ followed by the joint probabilities of opening label 0 and accepting when j = 0, 1, … samples exceed the value), and `certificates/verify_upper.py` checks it.

Proposition 4 and Section 2 give C_FO,2 = 4/5 (a learner with samples can be simulated when the laws are known) and complete the proof of Theorem 1. ∎

## 5. Random order

The one-sample rule below and its ratio 3/4 are known from [700]. A short proof in the present notation is included for completeness, with an example for known laws that shows C_RO,2 ≤ 3/4.

**Upper bound.** Let V0 = 1 and V1 = 1/p with probability p, zero otherwise. If V0 comes first the reward has mean at most 1. If V1 comes first it is at most 1 + (1−p). The maximum has mean 2 − p. The ratio is at most (3−p)/(2(2−p)) → 3/4.

**One sample suffices.** Rule: accept the first value if and only if it exceeds both samples. Fix t, a, b as above. Let r be the probability that a value of label 1 exceeds one of label 0 given that both exceed t. Given that all three values involved exceed t, let θ0 be the probability that a value of label 1 exceeds two of label 0, and θ1 the probability that a value of label 0 exceeds two of label 1. Write x0, s0, x1, s1 for the online values and samples.

- T0 = Pr(x0 > t, x0 > s0, x0 > s1) = (1−b)(a − a²/2) + b[a(1−a)(1−r) + a²(1−θ0)/2].
- T1 = (1−a)(b − b²/2) + a[b(1−b)r + b²(1−θ1)/2].
- π0 = Pr(x0 exceeds both samples) = Pr(max(x0,s0) > s1)/2 ≤ [1 − (1−a)²b − 2a(1−a)br − a²bθ0]/2, by exchangeability of x0 and s0 and by keeping only the part s1 > t of the complementary event.
- π1 ≤ [1 − (1−b)²a − 2b(1−b)a(1−r) − b²aθ1]/2.

Then 2 Pr(reward > t) = T0 + T1 + (1−π0) b + (1−π1) a, and expansion gives

2 Pr(reward > t) − (3/2)(a + b − ab) ≥ (ab/2) [1 − a(1−b)θ0 − b(1−a)θ1] ≥ 0,

since θ0, θ1 ≤ 1 and a(1−b) + b(1−a) ≤ 1. The terms in r cancel. This is (1) with ρ = 3/4. With the bound 1/2 for no samples (Section 2), Theorem 2 follows. ∎

## 6. The i.i.d. case

Let C = (2+√2)/4, β = 2 − 2C = (2−√2)/2 and q* = 1/(2C) = 2 − √2. Then 8C(1−C) = 1, hence β = 1/(4C) = q* − C q*² and (1−q*)β = 1 − β − q*. Let N = 2k be the number of samples, all from the common law.

**Upper bound on k.** Let N ≥ 1200, m = ⌊β(N+1)⌋ and θ = β(N+1) − m. With probability 1−θ accept the first value if fewer than m samples exceed it, and with probability θ accept if at most m samples exceed it. For a value with upper quantile u (the probability of a larger draw), let A(u) be the acceptance probability. Then A(u) = Pr(U > u), where U is the upper quantile of the m-th largest sample with probability 1−θ and of the (m+1)-th largest with probability θ. So E U = (m+θ)/(N+1) = β, and U is a mixture of two beta variables. Each component has variance at most 1/(4N), and the means differ by 1/(N+1), so Var U ≤ 1/(4N) + 1/(4(N+1)²) ≤ 0.26/N.

For q = Pr(V > t), Pr(reward > t) = ∫_0^q A + q(1 − ∫_0^1 A) = ∫_0^q A + q(1−β). Since 1 − β = 2C − 1, the difference with C(2q − q²) is

D(q) = ∫_0^q A − q + Cq² = Cq² − E(q−U)^+.

- *q ≤ 0.2.* Pr(U ≤ u) ≤ Pr(Bin(N,u) ≥ m) ≤ C(N,2)u²/C(m,2) ≤ N²u²/(m−1)². As m − 1 > β(N+1) − 2 ≥ 0.291N, the bound is at most 11.9u². So E(q−U)^+ = ∫_0^q Pr(U ≤ u) du ≤ 3.97q³ ≤ 0.80q² < Cq², and D(q) ≥ 0.
- *0.2 ≤ q ≤ 0.45.* E(q−U)^+ ≤ (q−β)^+ + E|U−β| ≤ (q−β)^+ + (0.26/N)^(1/2) ≤ (q−β)^+ + 0.0148. If q ≤ β, Cq² ≥ 0.034. If q ≥ β, Cq² − (q−β) = C(q−q*)² ≥ C(0.1357)² ≥ 0.0157, since q ≤ 0.45 < q*. So D(q) ≥ 0.
- *q ≥ 0.45.* D(q) = Cq² − q + β − E(U−q)^+ = C(q−q*)² − E(U−q)^+ ≥ −Pr(U > 0.45) ≥ −Pr(Bin(N,0.45) ≤ m). Since m ≤ 0.293N + 0.3 ≤ 0.30N, Hoeffding's inequality bounds this by exp(−2(0.15)²N) = e^(−0.045N). Also 2q − q² ≥ 0.69.

So the ratio is at least C − 1.45 e^(−0.045N), and N = O(log(1/ε)) samples suffice.

**Known laws.** The bound C_iid,2 ≥ C follows from the rule above with N → ∞, since a learner with samples can be simulated when the law is known. For C_iid,2 ≤ C let V be 1 with probability q* and 0 otherwise, and replace it with probability p by (1−q*)/p. As p → 0 the mean tends to 1, so the best reward tends to E max(V,1) → 2 − q*. The expected maximum tends to 2q* − q*² + 2(1−q*) = 2 − q*². The ratio of the limits is (2−q*)/(2−q*²) = √2/(4√2−4) = C.

**Lower bound on k.** Let a learner have ratio at least C − ε on all i.i.d. pairs, and let N be its total number of samples. Note C q*² = β, so C(2q* − q*²) = 1 − β, and 1/(1−q*) = 1 + √2 < 2.42.

*(i) A two-point law.* For η > 0 let V be η with probability q* and 0 otherwise. Let g_η be the probability, over samples and private randomness, that a first value η is accepted. The reward is at most η[q* g_η + (1 − q* g_η) q*], and the expected maximum is η(2q* − q*²) ≤ η. The guarantee gives q* g_η (1−q*) ≥ 1 − β − q* − ε = (1−q*)β − ε, hence

q* g_η ≥ β − 2.42 ε.

*(ii) A nested law.* Let V be 1 with probability q*, and otherwise a draw from the law in (i). Let a be the probability that a first value 1 is accepted, b the probability that a first value is accepted given that it is not 1, and P = q* a + (1−q*) b. Now replace each value, independently with probability p, by M/p, and let p → 0 with η and M fixed. The samples contain no replaced value with probability tending to 1, and samples are independent of the online values. So the reward is at most

M + q* a + (1−P)(q* + M) + O(η) + o(1),

and the expected maximum is at least 2q* − q*² + 2M − o(1). Dividing by M and letting M → ∞ gives 2 − P ≥ 2(C−ε), so P ≤ β + 2ε. Taking M = 0 gives q* a + (1−P)q* ≥ 1 − β − ε − O(η). Inserting P and dividing by 1−q*, this reads q* a ≥ β − 2.42ε + q* b − O(η). Therefore β + 2ε ≥ P ≥ β − 2.42ε + b − O(η), and

b ≤ 4.42 ε + O(η).

*(iii) Comparison.* With probability (1−q*)^N no sample of the nested law equals 1. Given this, the samples are distributed as under (i), and a first value different from 1 is η with probability q*. So b ≥ (1−q*)^N q* g_η ≥ (√2−1)^N (β − 2.42ε). Letting η → 0,

(√2−1)^N (β − 2.42 ε) ≤ 4.42 ε.

For ε = 0 the left side is positive and the right side is zero, so every finite budget has ratio below C. For 0 < ε ≤ 0.06 the bracket is at least 0.147, so N ≥ ln(1/(31ε)) / ln(1+√2). With N = 2k this proves k(ε) = Ω(log(1/ε)). ∎

## 7. Files for the exact checks

The folder `certificates/` holds four short programs and four data files. The programs use rational arithmetic and only the Python standard library, and each runs in seconds. Run them inside `certificates/`.

- `python verify_upper.py certificate_FO_k3.json`: Proposition 4 (three samples, ratio 4/5). It checks that the rule is feasible, that all 15 matrices Y are positive definite, and that all 630 inequalities hold.
- `python verify_upper.py certificate_FO_k2.json`: the same for two samples and ratio 399/500.
- `python lower_all.py lower_all_k1.json`: every learner with one sample per variable in free order has ratio below 0.793244 (40 instances).
- `python lower.py lower_k2.json`: every order-only rule with two samples per variable in free order has ratio below 0.799994 (15 instances).
- `python table_one_sample.py`: the table in Section 3, for all six words.
