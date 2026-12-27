# Proof: a weighted Natarajan upper bound for query feedback, and a separation beyond refinement profiles

Numbers refer to the reference list of the root README; [660] is the source of the model and of the lemmas and theorems quoted below, [722] treats singleton queries (bandit feedback).

## 1. Setting and statements

**Model [660].** Finite label set Y with |Y| = K, instance set X, H ⊆ Y^X, a fixed query family Q ⊆ 2^Y, a target h\* ∈ H. In each round x_t is drawn i.i.d. from an unknown distribution, the learner picks Q_t ∈ Q (depending on x_t and the past) and sees 1{h\*(x_t) ∈ Q_t}. m_Q(H; ε, δ) is the least number of rounds such that for every distribution and every h\* ∈ H the output has error at most ε with probability at least 1 − δ; the output may be improper. As in [660], measurability is not discussed (it is no issue for countable X).

**Dimension [660].** H(x) = {h(x) : h ∈ H}. For a Q-decision tree T, Π_T(C) is the partition of C into nonempty cells. ρ_Q(C) = min_T depth(T)(|C| − 1)/(|Π_T(C)| − 1) over trees with at least two cells on C, ρ_Q(C) = ∞ if there is no such tree, and ρ_Q(C) = 0 if |C| = 1. A witness W is a finite nonempty subset of H|_{(x_1, …, x_n)} for distinct instances x_1, …, x_n, and D_Q(H) = sup_W Σ_i min_{v ∈ W} ρ_Q(i-line of W through v). The pair (H, Q) is non-trivial if D_Q(H) is finite and attained by a witness on at least two instances.

**Further notation.**
- τ_Q(C): least depth of a tree with singleton cells on C.
- c_Q(C, t): largest number of cells on C of a tree of depth at most t (the *refinement profile*). It determines ρ_Q(C) and τ_Q(C).
- hd_Q(C), for |C| ≥ 2: least depth of a tree whose cells on C have size at most |C|/2 (halving depth). b_Q(x) = max{hd_Q(C) : C ⊆ H(x), |C| ≥ 2}, and b_Q(x) = 0 if |H(x)| = 1. B = max_x b_Q(x).
- A finite set S ⊆ X is Natarajan-shattered by H if there are f_0, f_1 : S → Y with f_0(x) ≠ f_1(x) for all x ∈ S such that every pattern that takes one of the values f_0(x), f_1(x) at each x ∈ S belongs to H|_S. Ndim(H) is the largest size of such a set.
- **Weighted Natarajan parameter:** N_Q(H) = sup{Σ_{x ∈ S} b_Q(x) : S finite and Natarajan-shattered by H} (0 if there is no nonempty such S).

**Theorem A (upper bound).** Let 0 < N_Q(H) < ∞, K ≥ 2. For all ε, δ ∈ (0, 1/2), m_Q(H; ε, δ) = O((log³K/ε)(N_Q(H) log K + B log(1/δ))), with a universal constant; here B ≤ N_Q(H).

**Corollary B (arbitrary Q, linear in D).** Suppose that Π_{x ∈ S} H(x) ⊆ H|_S for every Natarajan-shattered S. If 0 < D_Q(H) < ∞, then N_Q(H) ≤ (1 + ln K) D_Q(H), so m_Q(H; ε, δ) = O((D_Q(H) log⁴K/ε)(log K + log(1/δ))) for every query family Q and all ε, δ ∈ (0, 1/2). If (H, Q) is non-trivial, this is tight up to factors polylogarithmic in K and 1/δ, for ε, δ ≤ 1/8. Examples: all product classes; and, on an infinite X, the class of all functions X → Y with at most n values different from a fixed label 0. For the latter, with n ≥ 2 and R = max_{C ⊆ Y} ρ_Q(C) < ∞, D_Q(H) = nR and m_Q(H; ε, δ) is of order nR/ε for ε, δ ≤ 1/8, up to factors polylogarithmic in K and 1/δ.

**Theorem C (one additional query set).** For every prime q ≥ 523 there are finite X, Y, a class H ⊂ Y^X, a family Q ⊂ 2^Y that separates the points of Y, and one further set A ⊂ Y such that, with Q′ = Q ∪ {A}, D = D_Q(H) and K = |Y|:
1. for all C ⊆ Y and t ≥ 0: c_Q(C, t) ≤ c_{Q′}(C, t) ≤ 2c_Q(C, t); hence ρ_{Q′}(C) ≤ ρ_Q(C) ≤ 3ρ_{Q′}(C) and τ_{Q′}(C) ≤ τ_Q(C) ≤ 2τ_{Q′}(C) + 1;
2. D = Θ(q log²q), D/3 ≤ D_{Q′}(H) ≤ D, log K = Θ(log²q), and (H, Q), (H, Q′) are both non-trivial;
3. m_Q(H; ε, δ) > D²/(128 ε log₂²K) for all ε ≤ 1/8, δ ≤ 1/2;
4. m_{Q′}(H; ε, δ) = O(D log K · log(1/δ)/ε) for all ε, δ ∈ (0, 1/2).

**Stable functionals.** Let Φ assign a number Φ(H, c) ≥ 0 to a class H and the refinement profile c of a query family that separates the points of Y. Φ is *stable* if Φ(H, c) ≤ L·Φ(H, c′) for all profiles c, c′ of such families with c ≤ c′ ≤ 2c pointwise, with L polylogarithmic in K.

**Corollary D.** Let Φ be stable. Then there is no P polylogarithmic in K with Φ(H, c_Q)/(Pε) ≤ m_Q(H; ε, 1/8) ≤ P·Φ(H, c_Q)/ε for all H, all Q that separate the points of Y, and all ε ≤ 1/8.

Section 7 proves Corollary D and lists functionals that it covers. For singleton queries, Corollary 8 of [722] shows that no function of the anchored dimension, the bandit DS dimension, the label width, ε and δ determines the sample complexity up to constant factors; it compares two classes with equal parameters at ε = 1/16 and δ = 2^(−n/4−2), for n ≥ 16 divisible by four. Corollary D keeps H and δ = 1/8 fixed, compares two query families, and allows Φ to depend on H and on the whole refinement profile.

## 2. Proof of Theorem A and Corollary B

Assume N = N_Q(H) finite and positive. Every x with |H(x)| ≥ 2 is a shattered singleton, so 1 ≤ b_Q(x) ≤ N, and B ≤ N is a maximum of integers. Finiteness of b_Q(x) means every pair in H(x) is separated by Q; splitting off at least one label per query gives b_Q(x) ≤ K − 1.

For j = 0, …, J, J = ⌊log₂K⌋, let X_j = {x : 2^j ≤ b_Q(x) < 2^(j+1)}. These sets and {x : |H(x)| = 1} partition X. For nonempty X_j let H_j be the class of restrictions h|_{X_j}, h ∈ H, extended by a fixed label outside X_j, and n_j its Natarajan dimension. A set shattered by H_j lies in X_j and is shattered by H, so n_j ≥ 1 and 2^j n_j ≤ N; also 2^j ≤ B. By Lemma 5.10 of [660], the class of functions (x, A) ↦ 1{h(x) ∈ A}, h ∈ H_j, has VC dimension d_j = O(n_j log K).

Run the list-halving learner of Lemma B.1 of [660] on each H_j, with depth bound 2^(j+1), accuracy ε/(J + 1) and confidence δ/(J + 1). It has σ = ⌈log₂K⌉ stages; a stage uses fresh examples (x, A), with x from the distribution and A from a law depending on x and on the current lists, and needs

O((2^(j+1) σ(J + 1)/ε)(d_j + log(σ(J + 1)/δ)))  (1)

of them. All J + 1 runs share one sample: each run gets the same number of examples per stage, namely the maximum of (1) over j, and every example is used by all runs. The query is chosen by the run j with x ∈ X_j. The other runs have singleton lists at x, so they need no real query there: their query law at x may be a point mass at a fixed query, whose answer is known to them, because their class has one label at x. So one query per example suffices, and each run sees exactly the examples it would see alone. The runs do not have to be independent of each other. The final prediction at x ∈ X_j is that of run j; if |H(x)| = 1, it is the only label in H(x). By a union bound, with probability at least 1 − δ all runs have error at most ε/(J + 1), so the total error is at most ε.

Since 2^j d_j = O(N log K), 2^j ≤ B ≤ N and log(σ(J + 1)) = O(log K), the maximum of (1) is O((log²K/ε)(N log K + B log(1/δ))). Multiplying by σ gives Theorem A. ∎

**Relation to [660].** Let D = D_Q(H) be finite. The proof of Lemma 5.8 of [660] gives τ_Q(C) ≤ (1 + ln K) D for C ⊆ H(x), so B = O(D log K). If S is Natarajan-shattered, the 2^|S| patterns form a witness whose lines have two elements, so |S| ≤ D. Hence N_Q ≤ Ndim(H)·B = O(D² log K), and the bound of Theorem A is O((D log⁴K/ε)(D log K + log(1/δ))), that is, at most a factor O(log K) above the general bound of [660] for all ε, δ. For γ-balanced Q one has b_Q = O(1/γ), so N_Q = O(D/γ) and Theorem A gives a bound linear in D, as Theorem 5.12 of [660] does. If one instance carries a product factor {1, …, K} and n others carry {1, 2}, with singleton queries, then N_Q ≤ K + n, while the product B·Ndim(H) is of order Kn.

**Singleton queries.** If Q contains all singletons, the learner of [722, Theorem 9] applies; with D₁ the bandit DS dimension of H (the query dimension for singleton queries, Proposition 5.7 of [660]), w = max_x |H(x)| and λ = max{1, log₂w}, it gives m_Q(H; ε, δ) = O((D₁λ² + w(1 + log(1/δ)))/ε) for every class with D₁ < ∞. If Q consists of the singletons only and D₁ > 0, then w ≤ D₁ + 1 and this bound is linear in D_Q(H) for every class.

**N_Q can exceed D_Q.** Let Q be the family of singletons, M ≥ 1, and let H consist of all h on {x_1, …, x_n} with h(x_i) ∈ {(a, 0), (a, 1)} for a common a ∈ {1, …, M}. A witness on one instance costs at most 2M − 1. In a witness on two or more instances every line has a fixed a, hence at most two elements, so the cost is at most n. Both values are attained, so D_Q = max{2M − 1, n}. The set {x_1, …, x_n} is shattered, and halving the 2M labels at one instance takes M singleton queries, so N_Q = nM. The affine multiplexer of [722, Section 5.1] has the same shape: apart from one instance with a constant label, the labels at the instances x ∈ F_2^n \ {0} are (j, ⟨θ, x⟩) with a common group j ∈ {1, …, n} and a common θ ∈ F_2^n. Its dimension is 2n − 1, the n unit vectors are shattered, and each has 2n labels, so N_Q ≥ n². For fixed δ ≤ 1/4, ε ≤ 1/16 and n ≥ 16 divisible by four, its sample complexity is of order n/ε [722, Theorem 7].

**Proof of Corollary B.** Let R(x) = max{ρ_Q(C) : ∅ ≠ C ⊆ H(x)}. The induction in the proof of Lemma 5.8 of [660], applied at the single instance x with R(x) in place of D, gives τ_Q(C) ≤ (1 + ln K) R(x) for C ⊆ H(x), so b_Q(x) ≤ (1 + ln K) R(x). For a shattered S let C_x ⊆ H(x) attain R(x). Then W = Π_{x ∈ S} C_x ⊆ H|_S, its x-lines are all equal to C_x, and so Σ_{x ∈ S} R(x) ≤ D_Q(H). Hence B ≤ N_Q ≤ (1 + ln K) D_Q. If D_Q > 0, some H(x) has two labels and N_Q > 0, so Theorem A applies and gives the stated bound. The lower bound under non-triviality is Theorem 6.3 of [660].

Product classes satisfy the hypothesis trivially. For the sparse class: in a pattern realized on a shattered S that at each x ∈ S takes a nonzero one of its two labels, all |S| values are nonzero, so |S| ≤ n; and for |S| ≤ n, H|_S = Y^S. So the hypothesis holds.

Dimension of the sparse class, n ≥ 2: let W be a witness and v ∈ W a vector with the largest number of nonzero entries. If v_i = 0, the i-line through v is the singleton {v}, since any other element would have one more nonzero entry; so coordinate i contributes 0. At most n coordinates remain, each contributing at most R, so D_Q ≤ nR. The witness C^n with ρ_Q(C) = R, on n distinct instances, has cost nR. So D_Q = nR, and the upper bound follows from the first part. As n ≥ 2, Lemma 6.8 of [660] gives m_Q(H; ε, δ) ≥ m_Q(H; ε, 1/8) ≥ nR/(128ε) for ε, δ ≤ 1/8. ∎

## 3. One extra query set changes every profile by at most a factor 2

**Lemma 1.** Let Q separate the points of Y, A ⊂ Y, Q′ = Q ∪ {A}. Then the inequalities of Theorem C, item 1, hold for every C ⊆ Y. Moreover, for every probability vector w on C, the best probability of naming a label drawn from w after t queries is at most twice as large with Q′ as with Q.

*Proof.* The inequalities c_Q ≤ c_{Q′}, ρ_{Q′} ≤ ρ_Q and τ_{Q′} ≤ τ_Q are clear. Let T be a Q′-tree of depth at most t. Let T₁ (T₀) be the Q-tree obtained by deleting every node with query A and continuing with its 1-branch (0-branch). Both have depth at most t. T and T₁ act identically on C ∩ A, T and T₀ on C \ A. So |Π_T(C)| ≤ |Π_{T₁}(C ∩ A)| + |Π_{T₀}(C \ A)| ≤ |Π_{T₁}(C)| + |Π_{T₀}(C)| ≤ 2c_Q(C, t). The success probability after t queries is max_T Σ_{cells} max_{y in cell} w(y), and splits in the same way.

*ρ.* Let |C| ≥ 2 and let T attain ρ_{Q′}(C), with depth t ≥ 1 and p ≥ 2 cells. If p = 2, one query of Q separating two labels of C has depth 1 and two cells, so ρ_Q(C) ≤ |C| − 1 ≤ ρ_{Q′}(C). If p ≥ 3, then p₁ = c_Q(C, t) ≥ ⌈p/2⌉ ≥ 2, and p₁ − 1 ≥ (p − 1)/3 (check p = 3; for p ≥ 4, p/2 − 1 ≥ (p − 1)/3). So ρ_Q(C) ≤ 3ρ_{Q′}(C).

*τ.* If T identifies C, ask T₁ and then T₀. At most one label of C ∩ A and one of C \ A agree with all answers; one more query of Q separates them. ∎

Also, for all C ⊆ H(x) with |C| ≥ 2, repeated halving gives

τ_Q(C) ≤ ⌈log₂K⌉ b_Q(x), and b_Q(x) ≤ max_{C ⊆ H(x)} τ_Q(C).  (2)

## 4. The construction for Theorem C

It extends the construction in the folder pac-query-feedback-dimension-tightness by one bit per label. Let q ≥ 523 be prime, d = q, k = 2⌈log₈(120 d)⌉ + 2, L = ⌈k log₂q⌉, r = ⌈log₂q⌉, κ = kr, s = 2κr. Then q ≥ 48 ln(100 d) and q ≥ 2k.

*Labels.* F : F_q^(2k) → F_q^k is the linear map of a k × 2k Vandermonde matrix with distinct nodes; Y_β = F^(−1)(β) has q^k elements, and any k coordinates of a uniform element of Y_β are independent and uniform. Number the elements of each Y_β from 0 to q^k − 1. Let Y = F_q^(2k) × {0, 1}, so K = 2q^(2k).

*Bits.* Let enc : F_q^k → F_2^κ be injective. For g_1, …, g_d ∈ F_2^κ put e_i(β) = ⟨g_i, enc(β)⟩.

**Lemma 2.** The g_i can be chosen such that for every index set S with |S| ≥ s and all bits (a_i), fewer than q values β satisfy e_i(β) = a_i for all i ∈ S.

*Proof.* Take the g_i independent and uniform. A fixed subspace U of codimension r contains at least s of them with probability at most C(d, s) 2^(−rs) ≤ (d/2^r)^s/s! ≤ 1/s!. There are at most 2^(κr) such U, and s! ≥ (s/e)^s > 2^s = 2^(2κr). So with positive probability every such U contains fewer than s of the g_i. Then for |S| ≥ s the g_i, i ∈ S, span a space of dimension at least κ − r + 1 (otherwise they lie in some U), and the linear system has at most 2^(r−1) < q solutions. ∎

(If s > d, the lemma holds because there is no such S.)

*Class.* X = {x_0, …, x_d}. H consists of all h with h(x_0) = (0, 0) for which some β satisfies h(x_i) = (y_i, e_i(β)), y_i ∈ Y_β, for all i ≥ 1.

*Queries.* Q consists of
- N_(j,c) = {(y, a) : y_j = c}, 1 ≤ j ≤ 2k, c ∈ F_q;
- I_(β,0) = {(y, a) : F(y) = β}; I_(β,l) = {(y, a) : F(y) = β, bit l of the number of y in Y_β is 1}, 1 ≤ l ≤ L; and I_(β,L+1) = {(y, a) : F(y) = β, a = 1}.

A = {(y, a) : a = 1}, and Q′ = Q ∪ {A}. The family Q separates the points of Y (the sets N_(j,c) separate different y, and I_(F(y),L+1) separates (y, 0) from (y, 1)), so Lemma 1 gives item 1.

**Item 2.** Let W be a witness. x_0 contributes 0. If only one x_i with i ≥ 1 occurs, its lines lie in H(x_i) = {(y, e_i(F(y)))}, where y determines the label; the sets N_(j,c) find y with at most 2k(q − 1) queries. If at least two occur, a line at x_i has β and hence the bit fixed, so L queries I_(β,l) identify the label. So D ≤ max{2k(q − 1), dL} ≤ q max{2k, L} ≤ q log₂K, using log₂K = 1 + 2k log₂q ≥ L. The witness {(y_i, e_i(β))_i : y_i ∈ Y_β} for a fixed β has lines of size q^k, and ρ ≥ log₂|C| (Lemma 5.3 of [660]), so D ≥ qk log₂q; the same holds for Q′. As k = Θ(log q), D = Θ(q log²q) and log K = Θ(log²q). From ρ_{Q′} ≤ ρ_Q ≤ 3ρ_{Q′} we get D_{Q′} ≤ D ≤ 3D_{Q′}. H is finite, so the suprema are attained, and a maximizer on one instance x_i extends by x_0 at cost 0; so both pairs are non-trivial.

## 5. Item 3: with Q the learner pays at every instance

Let μ(x_0) = 1 − 8ε, μ(x_i) = 8ε/d for i ≥ 1, and m = ⌊dq/(128ε)⌋. Draw β uniformly and, given β, y_1, …, y_d independently and uniformly from Y_β; the target is h(x_i) = (y_i, e_i(β)). Fix the seed of the learner. Let V_i be the number of visits to x_i, so E V_i ≤ q/16. Answers at x_0 are known.

*Reference process P_0.* The same learner, but the y_i are independent and uniform on F_q^(2k), and all queries I_(β′,l) at instances x_i, i ≥ 1, are answered 0. This law does not depend on β. In the true process P_β, queries I_(β′,l) with β′ ≠ β are answered 0 as well, and answers to N_(j,c) depend on y_i only. (Here it matters that A ∉ Q.)

A *hit* is a first positive answer to some N_(j,c) at (x_i, j). A transcript is *good* for β if (G1) V_i ≤ q/8 for all i ≥ 1; (G2) at most k/2 coordinates are hit at each x_i; (G3) no I_(β,l) was asked at any x_i, i ≥ 1.

*Step 1: P_0(not good) is small, on average over β.* G1 fails with probability at most d exp(−q/48) ≤ 0.01 by Chernoff's bound. While V_i ≤ q/8, a query is a new hit with conditional probability at most 1/(q − V_i) ≤ 8/(7q). With r₀ = k/2 + 1 the probability of r₀ hits at x_i is at most C(q/8, r₀)(8/(7q))^(r₀) ≤ 7^(−r₀)/r₀! ≤ 8^(−r₀) ≤ 1/(7680 d); so G2 fails (while G1 holds) with probability at most 1/7680. On G1 at most dq/8 values β′ are used in queries I_(β′,l), and β is independent of the P_0-transcript; so G3 fails with probability at most dq/(8q^k) < 10^(−5).

*Step 2: P_β(t) ≥ (1 − 1/600) P_0(t) for t good for β.* Given the instance sequence, both probabilities are products over i of the probability that y_i agrees with the answers at x_i. Fix i. Let J be the set of hit coordinates, u₀ = |J| ≤ k/2, and for j ∉ J let E_j be the set of excluded values and p_j = |E_j|/q; Σ p_j ≤ V_i/q ≤ 1/8. Under P_0 the factor is q^(−u₀) Π(1 − p_j) ≥ (7/8) q^(−u₀). Under P_β the hit values occur with probability q^(−u₀), and given them any k − u₀ further coordinates are independent and uniform. Let u be the largest odd integer at most k − u₀; then u ≥ k/2 − 1 = ⌈log₈(120 d)⌉ ≥ 3. By Bonferroni's inequalities the conditional probability that no y_j lies in E_j is at least Σ_{a ≤ u} (−1)^a e_a(p), and Π(1 − p_j) ≤ Σ_{a ≤ u−1} (−1)^a e_a(p), where e_a is the elementary symmetric polynomial. The difference is at most e_u(p) ≤ (1/8)^u/u! ≤ 1/(720 d). So the ratio at x_i is at least 1 − (8/7)/(720 d) ≥ 1 − 1/(600 d); multiply over i.

So in the true process the transcript is good for β with probability at least (1 − 1/600)(1 − 0.01 − 1/7680 − 10^(−5)) > 0.98.

*Step 3.* Given β and a good transcript, y_i is uniform on a subset of Y_β of size at least q^(k−u₀)(1 − Σ p_j) ≥ (7/8) q^(k/2) (union bound, u₀ + 1 ≤ k). So the output is correct at x_i with probability at most (8/7) q^(−k/2), and at some x_i, i ≥ 1, with probability below 0.001. Hence with probability above 0.97 the error is at least 8ε > ε, and some fixed target fails with probability above 0.97 > δ. So m_Q(H; ε, δ) ≥ m + 1 > q²/(128ε) ≥ D²/(128 ε log₂²K), by D ≤ q log₂K. ∎

**Theorem A on (H, Q).** Here b_Q(x_i) ≤ τ_Q(H(x_i)) ≤ 2k(q − 1), so N_Q ≤ 2kq² and Theorem A gives m_Q(H; ε, δ) = O((q²/ε) polylog(K) log(1/δ)). This matches item 3 up to factors polylogarithmic in K and 1/δ.

## 6. Item 4: with the extra set A the instances cooperate

Fix a distribution μ with p_i = μ(x_i), and ε, δ ∈ (0, 1/2). The label at x_0 is known.

**Phase 1.** Ask A on n₁ = ⌈(2d/ε) ln(4d/δ)⌉ examples. Let S be the set of i ≥ 1 with x_i seen; the bits e_i(β), i ∈ S, are now known. With probability at least 1 − δ/4 every i ≥ 1 with p_i ≥ ε/(2d) is in S. So the unseen instances have total mass at most ε/2.

**Case |S| ≥ s.** By Lemma 2 the set Z of values β′ consistent with the bits has fewer than q elements, and β ∈ Z.
*Phase 2:* on n₂ = ⌈(2q + 8 ln(4/δ))/ε⌉ examples, at each x_i with i ≥ 1 (whichever it is) ask I_(β′,0) for the next β′ ∈ Z until the answer is 1. If Σ_{i ≥ 1} p_i ≤ ε, any output that is right at x_0 has error at most ε. Otherwise, with probability at least 1 − δ/4 (Chernoff), at least q examples fall on x_1, …, x_d, and β is found.
*Phase 3:* on n₃ = ⌈(2d/ε)(2L + 8 ln(4d/δ))⌉ examples ask at x_i the queries I_(β,1), …, I_(β,L) in turn. With probability at least 1 − δ/4 every i with p_i ≥ ε/(2d) is visited at least L times; then y_i is known, and so is e_i(β). The remaining instances have total mass at most ε/2.

**Case |S| < s.** On n₄ = ⌈(2s/ε)(4kq + 8 ln(4d/δ))⌉ examples find y_i with the queries N_(j,c), at most 2k(q − 1) of them at each i ∈ S. With probability at least 1 − δ/4 this succeeds for all i ∈ S with p_i ≥ ε/(2s). The other i ∈ S have total mass at most ε/2, the unseen instances at most ε/2.

In both cases the error is at most ε with probability at least 1 − δ. The learner uses at most n₁ + n₂ + n₃ + n₄ examples. Here s = 2kr² = O(log²K), kr = O(log K), and k² = O(log K) because k = O(log q); so skq = 2k²r²q = O(q log²K). With d = q the total is O((q log²K + (q + log²K) log(q/δ))/ε). Since log q = O(log K), D = Θ(q log K) and log²K = O(q), this is O(D log K log(1/δ)/ε). ∎

## 7. Proof of Corollary D, and functionals it covers

Suppose Φ is stable and P as in the statement exists. Apply both to the pairs of Theorem C at δ = 1/8 and ε = 1/8, with q → ∞; Q and Q′ separate the points of Y. Items 3, 1 and 4 give, with a constant c₀,

D²/(128 log₂²K) < ε m_Q ≤ P Φ(H, c_Q) ≤ P L Φ(H, c_{Q′}) ≤ P² L ε m_{Q′} ≤ c₀ P² L D log K.

So D ≤ 128 c₀ P² L log₂²K log K, which is polylogarithmic in D because log K = Θ(log²D). This is false for large q. ∎

**Functionals covered.** Let c ≤ c′ ≤ 2c be the profiles of two families Q, Q′ that separate the points of Y (Q′ need not be of the form Q ∪ {A}).
- *Costs ρ.* The proof of the bound on ρ in Lemma 1 uses only c ≤ c′ ≤ 2c and that Q separates points. So ρ_{Q′}(C) ≤ ρ_Q(C) ≤ 3ρ_{Q′}(C) for all C. Hence D_Q is stable, and so is every functional of H and the values ρ_Q(C) that is non-decreasing in these values and grows by at most a constant factor when they are multiplied by 3. It may use H in any way, in particular all witnesses and all their lines.
- *Depths τ.* c ≤ c′ gives τ_{Q′} ≤ τ_Q. Conversely let t = τ_{Q′}(C), |C| ≥ 2. Every C₁ ⊆ C has c′(C₁, t) = |C₁|, so some Q-tree of depth at most t has at least |C₁|/2 cells on C₁, and each of them has at most ⌊|C₁|/2⌋ + 1 elements. So one such round replaces |C₁| − 2 by at most (|C₁| − 2)/2. After at most ⌈log₂K⌉ rounds all cells have at most two elements, and one further query separates these. So τ_Q(C) ≤ ⌈log₂K⌉ t + 1 ≤ (⌈log₂K⌉ + 1) τ_{Q′}(C). A functional that is non-decreasing in the values τ_Q(C) and grows by at most a factor polylogarithmic in K when these are multiplied by ⌈log₂K⌉ + 1 is therefore stable; this includes sums, maxima and weighted sums.
- *The parameter N_Q.* By (2), N_Q differs by a factor of at most ⌈log₂K⌉ from the supremum of Σ_{x ∈ S} max_{C ⊆ H(x)} τ_Q(C) over shattered S, which is stable by the previous point. So Corollary D applies to N_Q as well.

**Scope.** What is proved is that no stable functional of (H, refinement profile) characterizes m_Q up to factors polylogarithmic in K. Functionals that are not stable, and data on single instances that are not determined by the cell counts, are not covered. In the example the gap comes from how one query acts on several instances jointly: the answers to A at the instances x_i are bits of the common β.

**The value of N_Q on (H, Q′).** The set {x_1, …, x_d} is Natarajan-shattered (two labels from Y_β at each instance, for one β). Any Q-tree identifying H(x_i) has depth at least q/2: along the branch with only negative answers each query N_(j,c) removes at most a 1/q fraction of the labels and each query I_(β,l) at most q^k of the q^(2k), so after t < q/2 queries more than one label remains (1 − t/q − t/q^k > 1/3). By Lemma 1 and (2), N_{Q′}(H) = Ω(q²/log K), while ε m_{Q′} = O(D log K log(1/δ)) with D = Θ(q log K). So on (H, Q′) the bound of Theorem A exceeds the sample complexity by a factor of order at least q, up to factors polylogarithmic in K and 1/δ.
