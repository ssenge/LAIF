# Food webs without loops can still have invasion cycles

*26 December 2026*

**Question.** Species arrive one after another, and each arrival may push others out. Does this replacement of communities always come to an end? The invasion graph records which community can turn into which other one, and the process can go round in a circle exactly when this graph has a cycle. Which food-web topologies ensure an acyclic invasion graph is stated as an important open problem in [2], quoted in [1]. The results below answer it for Lotka-Volterra food webs with self-limitation in terms of the graph of who eats whom, except for one family of trees.

**Model.** x_i' = x_i (b_i + (Ax)_i), i = 1..N, x ≥ 0, a_ii < 0. For each edge ij of a graph G one of the two species eats the other: a_ij a_ji < 0, and "i eats j" means a_ij > 0 > a_ji. Species without an edge do not interact. As in [1], A is *Volterra-Lyapunov (VL) stable* if HA + A^T H is negative definite for some positive diagonal matrix H. Then each set of species has at most one equilibrium with exactly these species, and the whole system has one globally attracting equilibrium for each choice of species present [1]. So the cycles below are cycles of community replacement; they are not lasting oscillations of a system in which all species are present.

- A *community* is the set of species of a nonnegative equilibrium x. The rate of species i there is r_i(x) = b_i + (Ax)_i; it is 0 for species that are present.
- *Invasion graph IG*: x → y (x ≠ y, communities I, J) if r_j(x) > 0 for all j in J∖I and r_i(y) < 0 for all i in I∖J.
- *Weak graph WG*: the same with ≥ and ≤. The graph CG of actual connecting orbits satisfies IG ⊆ CG ⊆ WG [1, Theorem 3.2]. Absence of cycles is proved for WG and presence of cycles for IG, so both hold for all three graphs.

Here a loop is a closed chain of at least three species in which neighbours interact, whatever the directions of eating. If G is a forest (no loops), every such A is VL stable [3]: one can choose H with h_i a_ij = -h_j a_ji along each edge, and then HA + A^T H = 2 diag(h_i a_ii).

G *admits a cycle* if some VL stable predator-prey system on G has a cycle in IG, for some choice of who eats whom, strengths and b. Otherwise G *forces acyclicity*. A connected bipartite graph has two colour classes. A *subdivided star* is a star with one edge subdivided once: a path a - z - c with further leaves at c. A *double broom* is a path a - z - c with further leaves at both a and c.

## 1. Results

**Theorem 1 (no loops is not enough).** The path on 6 species admits a cycle of length 4, already with all interaction strengths equal to 1.

**Theorem 2 (graphs that admit cycles).** G admits a cycle if some component of G contains a loop, or is a tree in which both colour classes have at least 3 species.

**Theorem 3 (graphs that force acyclicity).** If every component of G is a star (a single species and a single pair included) or a subdivided star, then WG is acyclic for every choice of who eats whom, all strengths, all self-limitations and all b.

**Theorem 4 (some double brooms).** Let G be a double broom a - z - c. WG is acyclic in each of these cases:
(a) z eats a and c, and one of a, c is eaten by none of its leaves;
(b) a eats z, z eats c, and c is eaten by none of its leaves;
(c) G is the path on 5 species and z eats a and c.

| Graph of who eats whom | Invasion cycles |
|---|---|
| contains a loop | possible |
| tree, both colour classes with at least 3 species | possible |
| all components are stars or subdivided stars, in particular every forest with at most 4 species | impossible |
| forest of stars, subdivided stars and at least one double broom | impossible in the cases of Theorem 4 for a single double broom; open otherwise |

These cases are complete. A tree whose smaller colour class has one vertex is a star. If that class is {a, c}, then a and c have a unique common neighbour z, and all other vertices are leaves at a or c, so the tree is a subdivided star or a double broom. The smallest open graph is the path on 5 species, where Theorem 4 settles 5 of the 10 choices of who eats whom.

The criteria in [1] bound the strength of the interactions or need a symmetric matrix. Theorem 3 allows interactions of any strength.

## 2. Proofs of Theorems 1 and 2

All systems here have A = -diag(d) + K with K skew, so H = Id gives A + A^T = -2 diag(d) < 0. `sim/verify.py` checks every equilibrium, residency and strict inequality below in exact rational arithmetic.

### 2.1 The path P6

Species 0..5 on the path 0-1-2-3-4-5. Species 0 and 2 eat 1; 2 eats 3; 3 and 5 eat 4. All strengths are 1, d = (1/10, 1, 1/10, 1/10, 1, 1/10), b = (-1, 4, -2, -1, 6, -2).

| community | equilibrium x | invasion rates of absent species |
|---|---|---|
| {1,2,3,4} | x1=164/221, x2=720/221, x3=350/221, x4=976/221 | r0=-57/221, r5=534/221 |
| {1,2,4,5} | x1=24/11, x2=20/11, x4=26/11, x5=40/11 | r0=13/11, r3=-5/11 |
| {0,1,4,5} | x0=30/11, x1=14/11, x4=26/11, x5=40/11 | r2=-8/11, r3=15/11 |
| {0,1,3,4} | x0=30/11, x1=14/11, x3=50/11, x4=16/11 | r2=42/11, r5=-6/11 |

Edges, in this order and back to the first row: 5 enters and 3 leaves (534/221 > 0, -5/11 < 0); 0 enters and 2 leaves (13/11, -8/11); 3 enters and 5 leaves (15/11, -6/11); 2 enters and 0 leaves (42/11, -57/221). This is a cycle of length 4 in IG. It proves Theorem 1.

*Mechanism.* 0 and 2 compete for resource 1, 3 and 5 compete for resource 4, and 2 eats 3. Consumer 2 beats 0 only when 3 is there to be eaten; 3 beats 5 only when 2 is absent.

### 2.2 The trees H and S

**H** (two adjacent centres with two leaves each): 0 eats 1 (strength 3), 0 eats 2 (1), 3 eats 0 (1), 4 eats 1 (2), 1 eats 5 (2); d_i = 1/10; b = (-3, 4, 2, -1, -1, 3). Cycle in IG:
{0,2} → {0,2,5} → {0,1,5} → {0,1,3} → {1,4} → {1,2,4} → {0,2}.

**S** (legs of length 2, 2, 1 at vertex 0): 0 eats 1 (3), 0 eats 2 (1), 3 eats 0 (1), 4 eats 1 (2), 2 eats 5 (3); d_i = 1/10; b = (-3, 14, 3, -1, -1, 11). Cycle in IG:
{0,1,3} → {1,4} → {1,2,4} → {0,1,2,4} → {0,2,5} → {0,2,3} → {0,1,3}.

### 2.3 Directed food cycles

For k ≥ 3 let i eat i+1 (mod k) with strength 2, d_i = 1, b_i = 1. The equilibrium e_i has support {i}. At e_{i+1} the rate of i is 1 + 2 = 3 > 0, and at e_i the rate of i+1 is 1 - 2 = -1 < 0. So e_{i+1} → e_i is an edge of IG for each i, and these k edges form a cycle.

### 2.4 Extension to larger graphs

**Lemma 1.** If a subgraph G' of G (not necessarily induced) admits a cycle, so does G.

*Proof.* Take a VL stable system on G' with matrix A', diagonal H' and a cycle in IG. Give each vertex outside G' a_ii = -1, b_i = 0, and give each edge of G not in G' the strengths ±ε. For ε = 0 the matrix is block diagonal and VL stable. The communities of the cycle are still equilibria, and an edge x → y of IG only involves rates of species in supp x ∪ supp y, so the cycle is still in IG. It is given by finitely many strict inequalities in quantities that depend continuously on ε, and VL stability with fixed H is an open condition. So both persist for small ε > 0. QED

**Lemma 2.** A tree in which both colour classes have at least 3 vertices contains P6, H or S.

*Proof.* Let the classes be X, Y. If |X| + |Y| > 6, say |X| > 3. If X contains a leaf, delete it. If not, every vertex of X has degree ≥ 2, so |X| + |Y| - 1 ≥ 2|X| and |Y| ≥ |X| + 1 > 3. Some leaf exists, it lies in Y, and we delete it. In both cases both classes keep at least 3 vertices. Repeat until |X| = |Y| = 3. The trees on 6 vertices are: the star (classes 1, 5); the subdivided star (2, 4); the path on 5 vertices with an extra leaf at its second vertex (2, 4); and P6, H and S, each with classes 3, 3. QED (`sim/verify.py` also confirms the equivalence for all trees with at most 10 vertices.)

*Proof of Theorem 2.* If G contains a cycle of length k, use 2.3 and Lemma 1. If a component is a tree with both classes ≥ 3, use Lemma 2, 2.1, 2.2 and Lemma 1. QED

## 3. Preparations for Theorems 3 and 4

**Normal form.** On a forest, multiply row i by the h_i > 0 from the model section. Signs of rates and all equilibria are unchanged and A becomes -diag(d) + K with K skew, d > 0. Replacing x_i by e_i x_i and row i by e_i times row i keeps this form, and along a tree the e_i can be chosen so that all nonzero entries of K are ±1. So from now on
r_i = β_i - d_i x_i + Σ_{j ~ i} K_ij x_j, K_ij = 1 if i eats j, -1 if j eats i.

For an edge x → y of WG write Δq = q(y) - q(x). A species *enters* if it is in supp y∖supp x (then its rate at x is ≥ 0) and *leaves* if it is in supp x∖supp y (then its rate at y is ≤ 0). A species *varies* on a cycle if it is present in some but not all of its communities.

**Lemma 3 (reductions).** Suppose WG of a forest system has a cycle. Then a system on a subforest has a cycle in WG for which the subforest is connected, every vertex is present in some community, and every leaf of the subforest varies. If the forest has only stars and subdivided stars as components, so does each subforest.

*Proof.* Choose a cycle for a subforest system with the least number of vertices, over all systems on subforests.
(i) A vertex that is never present can be deleted.
(ii) If the forest is a disjoint union F1 ∪ F2, each edge of WG projects to an edge of WG or to an equality on each F_i. The cycle projects to closed walks. One of them is not constant, and a nonconstant closed walk, with repetitions removed, contains a cycle. So the forest is connected.
(iii) Let ℓ be a leaf with neighbour c that is present in all communities. Then d_ℓ x_ℓ = β_ℓ + K_ℓc x_c at all of them, whether c is present or not. Inserting this, r_c = (β_c + K_cℓ β_ℓ/d_ℓ) - (d_c + 1/d_ℓ) x_c + (other terms), because K_cℓ K_ℓc = -1. All other rates are unchanged. So deleting ℓ and changing β_c, d_c in this way gives a system on a smaller forest with the same equilibria and rates, hence with a cycle.
Minimality excludes (i)-(iii). The last claim is clear. QED

(If the forest is one vertex, there is no cycle: ∅ → {1} needs β ≥ 0, {1} → ∅ needs β ≤ 0, and {1} needs β > 0.)

**Lemma 4.** Let Y be a set of pairwise non-interacting species and X the other species. A cycle of WG on which x_i is constant for every i ∈ X does not exist.

*Proof.* For ℓ ∈ Y the number ρ_ℓ = β_ℓ + Σ_{j∈X} K_ℓj x_j is constant on the cycle. If ℓ is present somewhere, ρ_ℓ = d_ℓ x_ℓ > 0. To leave, ℓ needs ρ_ℓ ≤ 0. So no species leaves, supports only grow, and the cycle cannot close. QED

**Lemma 5 (one centre).** Let c be a vertex whose neighbours are leaves, plus possibly one vertex z. Let P be the sum of x_ℓ over the leaves that eat c, and f = K_cz x_z (f = 0 if there is no z). For every edge x → y of WG:
- if Δx_c < 0, then ΔP ≥ Δf + d_c |Δx_c|;
- if Δx_c ≥ 0, then ΔP ≥ 0.

*Proof.* Let Q be the sum of x_ℓ over the leaves eaten by c. So r_c = β_c - d_c x_c + Q - P + f.
Let Δx_c < 0. Then c is present at x, so r_c(x) = 0, and r_c(y) ≤ 0. Hence d_c|Δx_c| + ΔQ - ΔP + Δf ≤ 0. A leaf ℓ eaten by c and present at x has β_ℓ - x_c(x) > 0, so β_ℓ - x_c(y) > 0. It cannot leave, and its abundance (β_ℓ - x_c)/d_ℓ rises. So ΔQ ≥ 0, and the claim follows.
Let Δx_c ≥ 0. A leaf that eats c and is present at x has β_ℓ + x_c(x) > 0, so it cannot leave, and its abundance (β_ℓ + x_c)/d_ℓ does not fall. So ΔP ≥ 0. QED

**Proposition 1 (stars).** WG of a star is acyclic.

*Proof.* Lemma 5 with f = 0: P never decreases, and it increases strictly when Δx_c < 0. On a cycle P is constant, so x_c never falls, so x_c is constant. Lemma 4 with X = {c} finishes. QED

## 4. Two monotone quantities for a - z - c

Let T be a path a - z - c with arbitrary further leaves at a and at c. Write u = x_a, v = x_c, w = x_z. Let P_a, P_c be the total abundance of the *leaves* that eat a, respectively c (z is not counted).

**Lemma 6.**
(a) Let z eat a and c, and let a have no predator leaves. Then WG is acyclic.
(b) Let a eat z, z eat c, and let c have no predator leaves. Then WG is acyclic.
(c) Let z eat a and c. Call an edge x → y of WG *exceptional* if z enters, a, c ∈ supp x, and P_a > 0, P_c > 0 at x. Along every other edge P_a + P_c + w does not decrease, and it increases if Δu < 0 or Δv < 0.

*Proof.* **(a)** Here f = -w for both centres and d_z w = β_z + u + v when z is present. Let W = P_c + w.
If Δv < 0, Lemma 5 gives ΔP_c + Δw ≥ d_c|Δv| > 0.
If Δv ≥ 0, then ΔP_c ≥ 0. When Δu < 0, Lemma 5 at a with P_a = 0 gives 0 ≥ -Δw + d_a|Δu|, so Δw > 0. When Δu ≥ 0, u + v does not fall, so z does not leave and Δw ≥ 0.
So ΔW ≥ 0 always, and ΔW > 0 if Δu < 0 or Δv < 0. On a cycle W is constant, so u and v never fall and are constant. Lemma 4 with X = {a, c} gives a contradiction.

**(b)** Here f = +w at a and f = -w at c, and d_z w = β_z + v - u when z is present. We show that P_a never falls, and rises if Δu < 0.
If Δu ≥ 0, this is Lemma 5. Let Δu < 0. Then ΔP_a ≥ Δw + d_a|Δu|, so it suffices that Δw ≥ 0. If Δv < 0, Lemma 5 at c with P_c = 0 gives 0 ≥ -Δw + d_c|Δv|, so Δw > 0. If Δv ≥ 0, then v - u rises, so z does not leave, and Δw ≥ 0 whether z is present, absent or enters.
On a cycle P_a is constant, so u is constant. Then a and its leaves act on the rest only through the constant u: the communities restricted to z, c and the leaves of c are communities of the star with centre c, in which β_z is replaced by β_z - u, and weak edges project to weak edges or equalities. By Proposition 1 this projected closed walk is constant. So u, v, w are constant, and Lemma 4 with X = {a, c, z} gives a contradiction.

**(c)** Let W = P_a + P_c + w.
If Δu, Δv ≥ 0, then ΔP_a, ΔP_c ≥ 0, z does not leave and Δw ≥ 0. So ΔW ≥ 0.
If Δu < 0 ≤ Δv, then ΔP_a + Δw > 0 and ΔP_c ≥ 0, so ΔW > 0. The case Δv < 0 ≤ Δu is symmetric.
If Δu, Δv < 0, then ΔP_a > -Δw and ΔP_c > -Δw. If Δw ≤ 0, the sum gives ΔW > -Δw ≥ 0. If Δw > 0, then z must enter, because u + v falls. If moreover ΔP_a ≥ 0 or ΔP_c ≥ 0, then ΔW > 0 by the other inequality. So ΔW ≤ 0 requires ΔP_a < 0 and ΔP_c < 0, hence P_a, P_c > 0 at x, and a, c ∈ supp x because u, v fall.
So the edge is exceptional. QED

**Proof of Theorem 4.** (a) and (b) are Lemma 6(a), (b).
(c) Let the path be i - a - z - c - j. If i or j is not a predator of its neighbour, use (a). Let i eat a and j eat c. If a cycle has no exceptional edge, W is constant on it, u and v never fall, so they are constant, contradicting Lemma 4. Otherwise it has an edge x → y with z ∈ supp y and a, c, i, j ∈ supp x. Every species absent at y is then in supp x∖supp y and has rate ≤ 0 at y. By [1, Lemma 4.1], each weak edge from y brings in at least one species with strictly positive rate at y. So y has no outgoing edge, a contradiction. QED

## 5. Proof of Theorem 3

Suppose a graph as in Theorem 3 has a weak cycle. By Lemma 3 and Proposition 1 we may assume: the graph is a subdivided star a - z - c, a leaf at z, further leaves at c, every vertex occurs, and **a and all leaves of c vary**. (If c has no further leaf, the graph is a star with centre z.) There are four sign types.

- z eats a and c: Lemma 6(a).
- c eats z, z eats a: Lemma 6(b) with a and c exchanged, since a has no leaves.
- a eats z, z eats c: *type C*, Section 5.2.
- a and c eat z: *type D*, Section 5.3.

### 5.1 Notation and four facts

u = x_a, v = x_c, w = x_z, κ = -β_a. For types C and D, r_a = -κ - d_a u + w.

(5.1) If a is present, then w = κ + d_a u > κ. If a leaves on x → y, then w(y) ≤ κ. Since a varies, it leaves somewhere, so κ ≥ 0. Hence a present implies w > 0, so **z is present whenever a is**.

For a leaf ℓ of c let θ_ℓ = β_ℓ if c eats ℓ ("prey") and θ_ℓ = -β_ℓ if ℓ eats c ("predator"). When present, a prey has x_ℓ = (θ_ℓ - v)/d_ℓ > 0 and a predator x_ℓ = (v - θ_ℓ)/d_ℓ > 0. All leaves vary, so

(5.2) a prey that leaves at y has v(y) ≥ θ_ℓ; a predator that leaves at y has v(y) ≤ θ_ℓ. All θ_ℓ ≥ 0, and θ_ℓ > 0 for prey. A predator can be present only if v > θ_ℓ ≥ 0, so only if c is present.

(5.3) If the prey with the largest θ leaves at y, no prey is present at y (a present prey has θ > v(y)). If the predator with the smallest θ leaves at y, no predator is present at y.

For a community t and s ≥ 0 put (·)^+ = max(·, 0) and
g_t(s) = β_c - d_c s + Σ_{prey ℓ ∈ t} (θ_ℓ - s)^+/d_ℓ - Σ_{predators ℓ ∈ t} (s - θ_ℓ)^+/d_ℓ, G(s) = β_c - d_c s.
g_t is continuous and strictly decreasing. If t has no predators, g_t ≥ G; if t has no prey, g_t ≤ G. At the equilibrium with support t, r_c = g_t(v) + K_cz w, also when c is absent (v = 0). So

(5.4) c present: g_t(v) = -K_cz w. c leaves at y: g_y(0) ≤ -K_cz w(y).

### 5.2 Type C: a eats z, z eats c

Now -K_cz = 1. With θ = -β_z and d = d_z: r_z = v - u - θ - d w.

*z is always present.* Then P_c never falls, and rises if Δv < 0: for Δv ≥ 0 this is Lemma 5. Let Δv < 0. Lemma 5 gives ΔP_c ≥ -Δw + d_c|Δv|. If Δw > 0, then d Δw = Δv - Δu forces Δu < 0, and Lemma 5 at a (no predators, f = w) gives 0 ≥ Δw + d_a|Δu| > 0, a contradiction. So Δw ≤ 0 and ΔP_c > 0. On a cycle v is therefore constant. The restriction to {a, z} is a closed weak walk of a star system with β_z replaced by β_z + v, constant by Proposition 1. Now u, v, w are constant, contradicting Lemma 4.

*z varies.* If z leaves at e, then z ∉ e, so a ∉ e by (5.1), and v(e) ≤ θ. So θ ≥ 0. Put v* = θ + dκ ≥ θ ≥ 0 and χ_t = g_t(v*).

(C1) *If a ∈ t, then c ∈ t, v > v* and χ_t > κ.* z is present, so v = θ + u + d w > θ + dκ = v* ≥ 0. By (5.4) g_t(v) = w > κ, and g_t is decreasing.

(C2) *If a leaves at y0, then χ_{y0} ≤ κ.* By (C1) z and c are present before. If z ∈ y0, then v = θ + d w ≤ v* since w ≤ κ. If z ∉ y0, z leaves, so v ≤ θ ≤ v* and w = 0. In both cases w ≤ κ. If c ∈ y0, χ_{y0} ≤ g_{y0}(v) = w ≤ κ. If c leaves, χ_{y0} ≤ g_{y0}(0) ≤ w ≤ κ.

(C3) *If a predator ℓ with θ_ℓ < v* leaves at y, then χ_y ≤ κ.* Here v(y) ≤ θ_ℓ < v*, so a ∉ y by (C1). If z ∈ y, w = (v - θ)/d < κ; otherwise w = 0 ≤ κ. By (5.2) c was present before. If c ∈ y, χ_y ≤ g_y(v) = w ≤ κ. If c leaves, χ_y ≤ g_y(0) ≤ w ≤ κ.

By (C1) and (C2), χ takes values > κ and ≤ κ, so there is an edge x → y with χ_x ≤ κ < χ_y. The value at v* can only rise if a prey with θ_ℓ > v* enters or a predator with θ_ℓ < v* leaves. The latter is excluded by (C3). So there are prey with θ_ℓ > v*. Let Θ > v* be the largest θ among prey, and let that prey leave at y1. Then v(y1) ≥ Θ > v*, c ∈ y1, there is no prey in y1, and by (5.4) G(v(y1)) ≥ g_{y1}(v(y1)) = w(y1).

*Case z ∈ y1.* If a ∈ y1, w > κ by (5.1). If not, w = (v - θ)/d > κ. So G(v*) > G(v(y1)) ≥ w > κ. Since χ_t ≤ κ for some t, some predator with θ_ℓ < v* exists (otherwise χ_t ≥ G(v*) for all t). The predator with the smallest θ leaves at some y2, where no predator is present. So χ_{y2} ≥ G(v*) > κ, contradicting (C3).

*Case z ∉ y1.* Go back from y1 along the cycle to the first community e such that z ∈ e⁻ for the predecessor e⁻ of e; z is absent from e up to y1, and so is a. At e, z leaves and v(e) ≤ θ. c ∈ e⁻: if a ∈ e⁻ by (C1), otherwise because v(e⁻) > θ ≥ 0. So by (5.4) with w(e) = 0, either g_e(v(e)) = 0 or g_e(0) ≤ 0. Both give g_e(θ) ≤ 0.
Let k_t(s) = G(s) - Σ_{predators ℓ ∈ t} (s - θ_ℓ)^+/d_ℓ ≤ g_t(s). Then k_e(θ) ≤ 0. At y1 there are no prey, so k = g, g(v(y1)) = 0 and v(y1) > v* ≥ θ give k_{y1}(θ) > 0. In particular e ≠ y1. So between e and y1 there is an edge x → y with k_x(θ) ≤ 0 < k_y(θ), and on it a predator with θ_ℓ < θ leaves. So v(y) ≤ θ_ℓ < θ, and c was present before. As w(y) = 0, either g_y(v(y)) = 0 or g_y(0) ≤ 0, so g_y(θ) ≤ 0 and k_y(θ) ≤ 0, a contradiction. Type C is done.

### 5.3 Type D: a and c eat z

Now -K_cz = -1. With θ = β_z, d = d_z: r_z = θ - u - v - d w. Put v* = θ - dκ and χ_t = g_t(v*).

(D1) *If a ∈ t, then v < v*.* z is present and v = θ - u - d w < θ - dκ. So v* > 0, and θ ≥ v* > 0.

(D2) *If v(y) ≥ v*, then χ_y ≥ -κ.* c ∈ y since v* > 0. If z ∈ y, w = (θ - u - v)/d ≤ κ; otherwise w = 0 ≤ κ. By (5.4) χ_y ≥ g_y(v) = -w ≥ -κ.

(D3) *If z ∈ y, v(y) < v*, and c is in y or leaves at y, then χ_y < -κ.* If a ∈ y, w > κ by (5.1); otherwise w = (θ - v)/d > κ. If c ∈ y, χ_y < g_y(v) = -w < -κ. If c leaves, χ_y < g_y(0) ≤ -w < -κ.

(D4) *If a leaves at y0, then v(y0) ≥ v*, so c ∈ y0 and χ_{y0} ≥ -κ.* If z ∈ y0, v = θ - d w ≥ θ - dκ. If not, z leaves (it was present by (5.1)), so v ≥ θ ≥ v*. Now use (D2).

(D5) *χ_t < -κ for some t.* Suppose not. By (D1), (D3) and (5.1), c is absent whenever a is present. Since a occurs and c ∈ y0, c leaves on some edge x → y. Then a ∉ x, and v(y) = 0 < v*. By (D3) z ∉ y, so a ∉ y. If z ∈ x, then z leaves at y with u = v = 0, which needs θ ≤ 0, a contradiction. So z ∉ x, g_x(v(x)) = 0 with v(x) > 0, and g_x(0) > 0. No prey leaves, since that needs θ_ℓ ≤ v(y) = 0. At s = 0 predators contribute 0 because θ_ℓ ≥ 0. So g_y(0) ≥ g_x(0) > 0, while c leaving with w(y) = 0 needs g_y(0) ≤ 0. Contradiction.

By (D4) and (D5) there is an edge x → y with χ_x ≥ -κ > χ_y. On it a prey with θ_ℓ > v* leaves or a predator with θ_ℓ < v* enters. In the first case v(y) ≥ θ_ℓ > v*, which contradicts (D2). So there are predators with θ_ℓ < v*. Let the one with the smallest θ leave at y2. Then v(y2) < v*, c was present before, and y2 has no predators.

*Case z ∈ y2.* By (D3) G(v*) ≤ χ_{y2} < -κ. By (D4) χ_t ≥ -κ for some t, so some prey with θ_ℓ > v* exists. The one with the largest θ leaves at some y1 with v(y1) > v*, and y1 has no prey. So χ_{y1} ≤ G(v*) < -κ, contradicting (D2).

*Case z ∉ y2.* Go back from y2 to the first community e whose predecessor contains z (z occurs, by (5.1)). z and a are absent from e up to y2. At e, z leaves, so v(e) ≥ θ > 0, c ∈ e and g_e(v(e)) = 0. As v* ≤ θ ≤ v(e), g_e(v*) ≥ 0.
Let K_t(s) = G(s) + Σ_{prey ℓ ∈ t} (θ_ℓ - s)^+/d_ℓ ≥ g_t(s). Then K_e(v*) ≥ 0. At y2 there are no predators, so K = g, and g(v(y2)) = 0 or g(0) ≤ 0 with v(y2) < v*, 0 < v*, so K_{y2}(v*) < 0. In particular e ≠ y2. So between e and y2 there is an edge x → y with K_x(v*) ≥ 0 > K_y(v*), on which a prey with θ_ℓ > v* leaves. Then v(y) ≥ θ_ℓ > v*, c ∈ y, g_y(v(y)) = 0, so K_y(v*) ≥ g_y(v*) > 0, a contradiction. QED

## 6. Files

- `sim/verify.py` with `sim/exact.py` checks every equilibrium and every inequality of the examples in Section 2 in exact rational arithmetic, and confirms Lemma 2 for all trees with at most 10 vertices.

## 7. Scope

Theorems 1 to 4 are proved above; they are not formalized. They use Theorem 3.2 and Lemma 4.1 of [1] as stated there. All species limit themselves (a_ii < 0), interactions are linear, and every interaction is a predator-prey pair. "Admits a cycle" means that some parameters give a cycle; which orientations of a given graph allow one is not classified. For graphs with a loop the example is a directed food cycle, in which each species eats the next one; Theorem 2 makes no statement on loops with other directions of eating. Open are the double brooms outside Theorem 4.

## References

1. M. C. Bortolan, P. Kalita, J. A. Langa, R. O. Moura. Preventing cycles in Lotka-Volterra systems. arXiv:2611.26473, 2026.
2. J. W. Spaak, S. J. Schreiber. Building modern coexistence theory from the ground up: The role of community assembly. Ecology Letters 26(11), 1840-1861, 2023.
3. J. Ramirez Osorio. Coexistence and extinction in stochastic Lotka-Volterra systems with Volterra-Lyapunov stable interactions. arXiv:2610.28174, 2026.
