# Food webs without loops can still have invasion cycles

*26 December 2026*

**Question.** Species arrive one after another, and each arrival may push others out. Does this replacement of communities always come to an end? The invasion graph records which community can turn into which other one, and the process can go round in a circle exactly when this graph has a cycle. Which food-web topologies ensure an acyclic invasion graph is stated as an important open problem in [2], quoted in [1]. The results below answer it for Lotka-Volterra food webs with self-limitation in terms of the graph of who eats whom, except for one family of trees with at least 6 species.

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

**Theorem 4 (double brooms).** Let G be a double broom a - z - c. Call a centre a or c *mixed* if, among its leaves, it both eats some and is eaten by some. WG is acyclic, for all strengths, self-limitations and b, in each of these cases:
(a) some centre that eats z eats none of its leaves;
(b) some centre that is eaten by z is eaten by none of its leaves;
(c) no centre is mixed.

**Corollary.** On the path on 5 species WG is always acyclic, for all 10 choices of who eats whom, since each centre has only one leaf.

| Graph of who eats whom | Invasion cycles |
|---|---|
| contains a loop | possible |
| tree, both colour classes with at least 3 species | possible |
| all components are stars or subdivided stars, in particular every forest with at most 4 species | impossible |
| path on 5 species, and double brooms in which no centre is mixed | impossible |
| double brooms with a mixed centre | impossible in cases (a) and (b) of Theorem 4; open otherwise |
| forest whose components are of the kinds above | impossible if it is impossible for each component |

These cases are complete. A tree whose smaller colour class has one vertex is a star. If that class is {a, c}, then a and c have a unique common neighbour z, and all other vertices are leaves at a or c, so the tree is a subdivided star or a double broom. With Lemma 3 (ii) a forest forces acyclicity if each of its components does. So every forest with at most 5 species forces acyclicity, and 6 is the least number of species of a loop-free web with an invasion cycle. The smallest open graph is the path on 5 species with a second leaf at c, where 4 of the 24 choices of who eats whom are open: c is mixed in all of them, and a eats its leaf if a eats z and is eaten by its leaf if z eats a.

The criteria in [1] bound the strength of the interactions or need a symmetric matrix. Theorems 3 and 4 allow interactions of any strength.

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

## 6. Proof of Theorem 4

Let the tree be a double broom, with at least one leaf at each of the centres a, c. As before, a leaf of a centre is a *prey* if the centre eats it and a *predator* if it eats the centre. Case (b) is Lemma 6(a), (b). Section 6.3 proves (a) and Section 6.4 proves (c). The labels (D1) to (D5) and (C1) to (C4) below belong to this section.

### 6.1 Set-up

u = x_a, v = x_c, w = x_z, d = d_z. Suppose some system as in Theorem 4 has a weak cycle. Reduce by Lemma 3. The subforest is a star or subdivided star (excluded by Theorem 3) or a double broom with the same z, a, c and fewer leaves, and (a), (b), (c) still hold. So we may assume: **every species occurs and every leaf varies.**

For a leaf ℓ let θ_ℓ = β_ℓ for prey, θ_ℓ = -β_ℓ for predators. When present, a prey has x_ℓ = (θ_ℓ - s)/d_ℓ > 0 and a predator x_ℓ = (s - θ_ℓ)/d_ℓ > 0, with s the abundance of its centre.

(6.1) On x → y: a prey that leaves has θ_ℓ ≤ s(y), one that enters has θ_ℓ ≥ s(x). A predator that leaves has θ_ℓ ≥ s(y), one that enters has θ_ℓ ≤ s(x).

(6.2) θ_ℓ > 0 for prey (they occur), θ_ℓ ≥ 0 for predators (they leave somewhere). A predator is present only if its centre is.

For a centre, a community S and s ≥ 0:
prey part p_S(s) = Σ_{prey ℓ∈S} (θ_ℓ - s)^+/d_ℓ, predator part n_S(s) = Σ_{pred ℓ∈S} (s - θ_ℓ)^+/d_ℓ,
G(s) = β - d_centre s, g_S = G + p_S - n_S, K_S = G + p_S, k_S = G - n_S. So k_S ≤ g_S ≤ K_S, all three are strictly decreasing in s, and G does not depend on S. We write g^a, g^c where needed.

(6.3) With f = w if the centre eats z and f = -w if z eats it, the rate of the centre at an equilibrium with support S is g_S(s) + f. So g_S(s) + f = 0 if the centre is present; if it leaves at S, then s = 0 and g_S(0) + f ≤ 0, hence g_S(s') + f ≤ 0 for all s' ≥ 0.

(6.4) By (6.1), on x → y and for a fixed level s: p(s) falls only if s(y) > s; n(s) falls only if s(y) < s, and then the centre is in x. Entering prey can only raise p(s), entering predators can only raise n(s).

(6.5) If the prey with largest θ leaves at y, y has no prey of this centre. If the predator with smallest θ leaves at y, y has no predator of this centre.

**Lemma 7.** Let x → y be an edge with z ∉ y on which a centre leaves. Then the centre eats z and z ∈ x.

*Proof.* Otherwise f(x) ≤ 0 (f(x) = 0 if z ∉ x, f(x) = -w(x) if z eats the centre). At x, g_x(s(x)) = -f(x) ≥ 0 with s(x) > 0, so g_x(0) > 0. At y, s(y) = 0, and no prey leaves by (6.1), (6.2). Predators contribute 0 to g(0), since θ ≥ 0. So g_y(0) ≥ g_x(0) > 0. But f(y) = 0 and the centre leaves, so g_y(0) ≤ 0. QED

### 6.2 A monotone quantity and exceptional edges

Let P_a, P_c be the total abundance of the predator leaves of a and of c. Up to exchange of a and c there are three types.

| type | r_z | Φ | exceptional edge: z enters and |
|---|---|---|---|
| D: a, c eat z | θ - u - v - dw | P_a + P_c - w | Δu ≥ 0, Δv ≥ 0 |
| C: a eats z, z eats c | v - u - θ - dw | P_a + P_c | Δu ≥ 0, Δv < 0 |
| Z: z eats a, c | u + v - ζ - dw | P_a + P_c + w | Δu < 0, Δv < 0 |

(θ = β_z in type D, θ = -β_z in type C, ζ = -β_z in type Z.)

**Lemma 8.** On every edge of WG that is not exceptional, Φ does not fall, and it rises if Δu < 0 or Δv < 0. Every cycle of WG contains an exceptional edge. So on a cycle z varies.

*Proof.* Type Z follows from the proof of Lemma 6(c): there the claim is obtained in all cases except when Δu, Δv < 0 and z enters. By Lemma 5, ΔP_a ≥ 0 if Δu ≥ 0, and ΔP_a > Δf_a if Δu < 0; the same for c.

Type D, f_a = f_c = w.
Δu, Δv < 0: θ - u - v rises, so z does not leave and Δw ≥ 0. ΔΦ > 2Δw - Δw ≥ 0.
Δu < 0 ≤ Δv: ΔΦ > Δw + 0 - Δw = 0. Symmetric for Δv < 0 ≤ Δu.
Δu, Δv ≥ 0 and z does not enter: if z is in both, Δw ≤ 0; if z leaves, Δw < 0; else Δw = 0. So ΔΦ ≥ 0.

Type C, f_a = w, f_c = -w.
Δu, Δv < 0: ΔΦ > Δw - Δw = 0.
Δu, Δv ≥ 0: ΔΦ ≥ 0.
Δu < 0 ≤ Δv: v - u rises, z does not leave, Δw ≥ 0, so ΔΦ > Δw ≥ 0.
Δv < 0 ≤ Δu and z does not enter: v - u falls, so Δw ≤ 0 (both present, or z leaves, or absent in both), and ΔΦ > -Δw ≥ 0.

If a cycle has no exceptional edge, Φ is constant on it, so u and v never fall, so they are constant. This contradicts Lemma 4 with X = {a, c}. QED

An *absent phase* is a maximal stretch e, ..., x of consecutive communities of the cycle without z. Its predecessor e⁻ and its successor contain z. On it w = 0. z leaves on e⁻ → e. By Lemma 7 no centre leaves on an edge inside an absent phase, and an eaten centre does not leave on e⁻ → e.

**Lemma 9.** Let p → q be an edge inside an absent phase.
(i) If u(q) < u(p), then a ∈ q and a predator of a with θ_ℓ < u(q) enters.
(ii) If u(q) > u(p) and a has no prey, then a enters.

*Proof.* (i) a ∈ p, and a stays by Lemma 7. g_q(u(q)) = 0 = g_p(u(p)) < g_p(u(q)). So g(u(q)) fell. A leaving prey has θ ≤ u(q) and contributes 0 there. So a predator that contributes there entered.
(ii) a ∈ q. If a ∈ p, then g_p(u(p)) = 0 = g_q(u(q)) < g_q(u(p)), so g(u(p)) rose. Without prey, a predator with θ_ℓ < u(p) left, but then θ_ℓ ≥ u(q) > u(p) by (6.1). QED

### 6.3 Proof of (a)

Let a eat z. The type is D or C; c is arbitrary. By Lemma 8, z varies. We need a level s ≥ 0, a threshold κ ≥ 0 and a set of *high* communities, at least one, such that at every community of the cycle

(H) w ≤ κ implies u ≤ s; w > κ implies u ≥ s; high implies w > κ and u > s.

**Lemma 10.** (H) can be satisfied if
(i) β_a + Σ_{all prey ℓ of a} θ_ℓ/d_ℓ ≤ 0, with s = 0, κ the negative of this sum, and high = "a is present"; or
(ii) a has no prey and β_a > 0, with s = θ_0 the smallest θ among the predators of a, κ = -G^a(θ_0), and high = "u > θ_0".
If a has no prey, (i) or (ii) applies.

*Proof.* (i) If a ∈ S, then 0 = g_S(u) + w < g_S(0) + w ≤ -κ + w. So a present implies w > κ. The rest is clear, and a occurs.
(ii) g_S(0) = β_a > 0 for all S, so a never leaves and is always present. It has a leaf, which is a predator. No predator contributes at θ_0, so g_S(θ_0) = G(θ_0) = -κ for all S. As g_S(u) = -w and g_S is strictly decreasing, u > θ_0, u = θ_0, u < θ_0 are equivalent to w > κ, w = κ, w < κ. Where the predator with θ_0 is present, u > θ_0. Where it leaves, u ≤ θ_0, so κ ≥ w ≥ 0. QED

From now on (H) holds. Since κ ≥ 0, z is in every high community. Where z is absent, w = 0 ≤ κ and u ≤ s. g, G, K, k refer to c, and χ_t = g_t(v*).

#### Type D

r_z = θ - u - v - dw and g_t(v) = -w if c ∈ t; g_t(0) ≤ -w if c leaves at t. Put θ' = θ - s, v* = θ' - dκ ≤ θ'.

(D1) *High implies v < v*.* v = θ - u - dw < θ - s - dκ. So v* > 0 and θ' > 0.

(D2) *v(y) ≥ v* implies w ≤ κ and χ_y ≥ -κ.* If w > κ, then z ∈ y, u ≥ s and dw = θ - u - v ≤ θ' - v* = dκ, a contradiction. As v* > 0, c ∈ y, and χ_y ≥ g_y(v) = -w ≥ -κ.

(D3) *z ∈ y and v(y) < v* imply w > κ; if moreover c ∈ y or c leaves at y, then χ_y < -κ.* If w ≤ κ, then u ≤ s and dw = θ - u - v > θ' - v* = dκ, a contradiction. If c ∈ y, χ_y < g_y(v) = -w < -κ. If c leaves, χ_y < g_y(0) ≤ -w < -κ.

(D4) *If z leaves at e, then v(e) ≥ θ' ≥ v*, c ∈ e and g_e(v*) ≥ 0.* θ ≤ u + v at e and u(e) ≤ s. So v(e) ≥ θ' > 0 and g_e(v*) ≥ g_e(v(e)) = 0. In particular χ_e ≥ -κ.

(D5) *χ_t < -κ for some t.* Suppose not. By (D1), (D3) c is absent from high communities. There is one, and c ∈ e, so c leaves on some edge x → y. There v(y) = 0 < v*, so z ∉ y by (D3). By Lemma 7, z ∈ x. So z leaves at y and (D4) gives c ∈ y, a contradiction.

By (D4), (D5) there is an edge x → y with χ_x ≥ -κ > χ_y. By (6.4) a prey with θ_ℓ > v* leaves, so v(y) > v*, against (D2); or a predator with θ_ℓ < v* enters. So c has predators with θ_ℓ < v*. The one with the smallest θ leaves at some y2. Then c is in the community before y2, v(y2) ≤ θ_ℓ < v*, and y2 has no predators of c, so g_{y2} = K_{y2} ≥ G.

*z ∈ y2.* By (D3), G(v*) ≤ χ_{y2} < -κ. As χ_e ≥ -κ, some prey with θ_ℓ > v* occurs. The one with the largest θ leaves at some y1, v(y1) > v*, and y1 has no prey. So χ_{y1} ≤ G(v*) < -κ, against (D2).

*z ∉ y2.* Let e be the first community of the absent phase of y2. By (D4), K_e(v*) ≥ g_e(v*) ≥ 0. At y2, w = 0, so g(v(y2)) = 0 or g(0) ≤ 0, and v(y2) < v*, 0 < v* give K_{y2}(v*) = g_{y2}(v*) < 0. So between e and y2 there is an edge x → y with K_x(v*) ≥ 0 > K_y(v*). There a prey with θ_ℓ > v* leaves, so v(y) > v*, c ∈ y, g_y(v(y)) = 0 and K_y(v*) ≥ g_y(v*) > 0, a contradiction.

#### Type C

r_z = v - u - θ - dw and g_t(v) = w if c ∈ t; g_t(0) ≤ w if c leaves at t. Put θ' = θ + s, v* = θ' + dκ ≥ θ'.

(C1) *If z leaves at e, then 0 ≤ v(e) ≤ θ' and g_e(θ') ≤ 0. So θ' ≥ 0 and v* ≥ 0.* v(e) ≤ θ + u(e) ≤ θ'. If c ∈ e, g_e(v(e)) = 0. If c leaves at e, g_e(0) ≤ 0. Both give the claim. Otherwise c is in neither e⁻ nor e. Then -u(e⁻) - θ = d w(e⁻) > 0 ≥ -u(e) - θ, so u(e⁻) < u(e) and a ∈ e. As w(e) = 0 ≤ κ, this is impossible in case (i) of Lemma 10. In case (ii), a ∈ e⁻, and g^a_{e⁻}(u(e)) < g^a_{e⁻}(u(e⁻)) = -w(e⁻) < 0 = g^a_e(u(e)). As a has no prey, a predator of a with θ_ℓ < u(e) left at e, but then u(e) ≤ θ_ℓ, a contradiction.

(C2) *High implies c present, v > v* and χ > κ.* v = θ + u + dw > θ + s + dκ = v* ≥ 0 and χ > g(v) = w > κ.

(C3) *If v(y) ≤ v*, then w(y) ≤ κ.* If w > κ, then z ∈ y, u ≥ s and v = θ + u + dw > v*. *If moreover c ∈ y or c leaves at y, then χ_y ≤ κ,* since χ_y ≤ g_y(v(y)) ≤ w. In particular χ_y ≤ κ if a predator of c with θ_ℓ < v* leaves at y, since c was present before and v(y) ≤ θ_ℓ.

(C4) *If z ∈ y and v(y) > v*, then w(y) > κ.* Otherwise u ≤ s and v = θ + u + dw ≤ v*.

By (C1), χ_e ≤ g_e(θ') ≤ 0 ≤ κ, and by (C2) χ > κ somewhere. So there is an edge x → y with χ_x ≤ κ < χ_y. By (6.4) a predator with θ_ℓ < v* leaves, which (C3) excludes, or a prey with θ_ℓ > v* enters. So c has such prey. The prey with the largest θ leaves at some y1. Then v(y1) > v* ≥ 0, c ∈ y1, y1 has no prey of c, and G(v(y1)) ≥ g_{y1}(v(y1)) = w(y1).

*z ∈ y1.* By (C4), G(v*) > G(v(y1)) ≥ w(y1) > κ. As χ_e ≤ κ, a predator with θ_ℓ < v* occurs. The one with the smallest θ leaves at some y2 without predators of c, so χ_{y2} ≥ G(v*) > κ, against (C3).

*z ∉ y1.* Let e be the first community of the absent phase of y1. By (C1), k_e(θ') ≤ g_e(θ') ≤ 0. At y1, k = g, g(v(y1)) = 0 and v(y1) > v* ≥ θ', so k_{y1}(θ') > 0. So between e and y1 there is an edge x → y with k_x(θ') ≤ 0 < k_y(θ'). There a predator with θ_ℓ < θ' leaves, so v(y) < θ' and c was present before. As w(y) = 0, g_y(v(y)) = 0 or g_y(0) ≤ 0, so k_y(θ') ≤ g_y(θ') ≤ 0, a contradiction. This proves (a). QED

**Remark.** In case (i) of Lemma 10 the proof uses nothing else about a. So for every double broom, a reduced cycle (Lemma 3) also cannot exist if some centre that eats z satisfies β + Σ_{prey} θ_ℓ/d_ℓ ≤ 0, that is, if it cannot persist without z.

### 6.4 Proof of (c)

No centre is mixed. By (a), (b) we may assume that centres that eat z have only prey leaves and centres eaten by z have only predator leaves. By Lemma 8 there is an exceptional edge x → y. Let e, ..., x be the absent phase that ends at x.

#### Type D (both centres have only prey)

d w(y) = θ - u(y) - v(y) > 0 and Δu, Δv ≥ 0 give u(x) + v(x) < θ. As z leaves at e, u(e) + v(e) ≥ θ. So u or v falls on some edge of the phase. By Lemma 9(i) that centre has a predator, a contradiction.

#### Type C (a has only prey, c only predators)

Write ζ = β_z, so r_z = ζ + v - u - dw. Here g^c_S(0) = β_c and g^c ≤ G^c; g^a ≥ G^a and g^a_S(0) ≥ β_a.

*Step 1. For every exceptional edge x → y with phase e, ..., x: c ∉ e, c enters in the phase, β_c > 0, ζ > 0, a is in every community of the phase, and u(e) ≥ ζ.*
From Δu ≥ 0 > Δv, ζ + v(x) - u(x) > ζ + v(y) - u(y) = d w(y) > 0, and ζ + v(e) - u(e) ≤ 0. So v rises or u falls in the phase. u cannot fall by Lemma 9(i). So v rises on some edge p → q, and c enters there by Lemma 9(ii). So 0 = g^c_q(v(q)) < g^c_q(0) = β_c. By Lemma 7, c does not leave in the phase or at e, so c ∉ e and c ∉ e⁻. So d w(e⁻) = ζ - u(e⁻) > 0, and u(e) ≥ ζ > u(e⁻) ≥ 0. So ζ > 0 and a ∈ e, and a stays in the phase.

Fix such a phase.

*Step 2. The largest prey threshold Θ of a satisfies Θ > ζ and G^a(Θ) < 0.* We show that e contains a prey of a. Suppose not. If a ∈ e⁻, then g^a_{e⁻}(u(e)) < g^a_{e⁻}(u(e⁻)) = -w(e⁻) < 0 = g^a_e(u(e)). So g^a at u(e) rose, and as a has no predators, a prey entered, which is then in e. If a ∉ e⁻, then a enters at e and β_a = g^a_e(0) > g^a_e(u(e)) = 0. So g^a_S(0) > 0 for all S and a never leaves, against a ∉ e⁻, a ∈ e. So some prey ℓ is in e. Then Θ ≥ θ_ℓ > u(e) ≥ ζ, and G^a(Θ) ≤ g^a_e(Θ) < g^a_e(u(e)) = 0.

*Step 3. 0 < D < β_c for D = -G^a(Θ).* The prey with threshold Θ leaves at some y1; u(y1) ≥ Θ > 0, no prey of a is in y1, so w(y1) = -G^a(u(y1)) ≥ D > 0. So z ∈ y1 and v(y1) = d w(y1) + u(y1) - ζ > 0. So c ∈ y1 and D ≤ w(y1) = g^c(v(y1)) < β_c.

*Step 4.* As c ∉ e and c enters, c leaves on some edge t → y3. There v = 0 and w(y3) ≥ β_c > D > 0. So z ∈ y3 and u(y3) = ζ - d w(y3) < ζ.
If a ∈ y3, then g^a_{y3}(u(y3)) = -w(y3) < -D = G^a(Θ) ≤ g^a_{y3}(Θ), so u(y3) > Θ > ζ, a contradiction. So a ∉ y3 and d w(y3) = ζ, hence ζ/d ≥ β_c.
If a ∈ t, a leaves at y3 and β_a + w(y3) ≤ 0. But β_a > β_a - d_a Θ = -D > -w(y3), a contradiction. So a ∉ t, and c ∈ t.
If z ∈ t, then w(t) = (ζ + v(t))/d > ζ/d ≥ β_c > g^c_t(v(t)) = w(t), a contradiction.
So z ∉ t, and on t → y3 z enters, Δu = 0 and Δv < 0. This edge is exceptional, so a ∈ t by Step 1, a contradiction.

#### Type Z (both centres have only predators)

g_S(0) = β and g_S ≤ G for both centres. From Δu, Δv < 0 on the exceptional edge, u(x) + v(x) - ζ > d w(y) > 0, and u(e) + v(e) ≤ ζ. So u or v rises in the phase, say v. By Lemma 9(ii) c enters in the phase, so β_c > 0. By Lemma 7, c ∉ e and c ∉ e⁻. So d w(e⁻) = u(e⁻) - ζ > 0 and 0 ≤ u(e) ≤ ζ < u(e⁻). So a ∈ e⁻, a does not leave at e by Lemma 7, and 0 < u(e) ≤ ζ.
Now g^a_{e⁻}(u(e)) > g^a_{e⁻}(u(e⁻)) = w(e⁻) > 0 = g^a_e(u(e)). So g^a at u(e) fell, and as a has no prey, a predator with θ_ℓ < u(e) entered. Let θ_0 be the smallest threshold of the predators of a; θ_0 < u(e) ≤ ζ.
The predator with θ_0 leaves at some y2: u(y2) ≤ θ_0, no predator of a is in y2, and so G^a(u(y2)) ≤ w(y2), also if a leaves there. So w(y2) ≥ G^a(θ_0).
c leaves at some y3: w(y3) ≥ β_c > 0. So z ∈ y3, u(y3) = ζ + d w(y3) > ζ > 0, a ∈ y3 and w(y3) = g^a(u(y3)) ≤ G^a(u(y3)) < G^a(ζ) < G^a(θ_0) ≤ w(y2).
So w(y2) > β_c > 0. Then z ∈ y2, and c ∉ y2, since c ∈ y2 would give w(y2) = g^c(v(y2)) < β_c. So d w(y2) = u(y2) - ζ ≤ θ_0 - ζ < 0, a contradiction. This proves (c). QED

## 7. Files

- `sim/verify.py` with `sim/exact.py` checks every equilibrium and every inequality of the examples in Section 2 in exact rational arithmetic, and confirms Lemma 2 for all trees with at most 10 vertices.

## 8. Scope

Theorems 1 to 4 are proved above; they are not formalized. The statements for the graph CG use Theorem 3.2 of [1]. All species limit themselves (a_ii < 0), interactions are linear, and every interaction is a predator-prey pair. "Admits a cycle" means that some parameters give a cycle; which orientations of a given graph allow one is not classified. For graphs with a loop the example is a directed food cycle, in which each species eats the next one; Theorem 2 makes no statement on loops with other directions of eating. Open are the double brooms with a mixed centre outside cases (a) and (b) of Theorem 4.

## References

1. M. C. Bortolan, P. Kalita, J. A. Langa, R. O. Moura. Preventing cycles in Lotka-Volterra systems. arXiv:2611.26473, 2026.
2. J. W. Spaak, S. J. Schreiber. Building modern coexistence theory from the ground up: The role of community assembly. Ecology Letters 26(11), 1840-1861, 2023.
3. J. Ramirez Osorio. Coexistence and extinction in stochastic Lotka-Volterra systems with Volterra-Lyapunov stable interactions. arXiv:2610.28174, 2026.
