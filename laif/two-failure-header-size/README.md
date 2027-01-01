# Header size for routing around two link failures in directed networks

Posted 2026-12-27.

## Result

| Setting | Previous best bound | Our bound | Status |
|---|---|---|---|
| Local failover routing in a directed network with n nodes: a node knows only its own failed outgoing links and the packet header, and every packet must arrive under any two link failures that leave a route from every node it can reach. How many different header values are needed? The exact size is an open question of [1] | At least ⌊n/3⌋ and at most 1 + 2⌊2(n-1)/3⌋ values, at most 3 bits apart [1] | At least ⌊(n+5)/3⌋ values for n ≥ 7 (Theorem A), which brings the gap to **at most 2 bits**; and at most n+4 values (Theorem B), fewer than before for n = 16 and all n ≥ 18 | Proof.paper |

Header sizes in bits are logarithms rounded up, so an improvement in the number of values changes the number of bits only for some n. The lower bound is one bit higher than ⌈log⌊n/3⌋⌉ for n = 10 to 14, 22 to 26, 46 to 50 and so on,
and the upper bound is one bit lower than that of [1] for n = 25 to 28, 49 to 60, 97 to 124 and so on. Earlier lower bounds for two failures were doubly logarithmic in n [3]; bounds for more failures are in [4].

The idea of the lower bound: every pair of failures in a chain of small gadgets leaves its own set of routes, and a packet on such a route never meets a failed link, so only the header can tell it which route to take.
The idea of the upper bound: the network is cut into regions at places where all routes pass one node, the same header values are used again in every region, and a few extra values handle failures in two different regions.

## Model
Simple digraph G on n nodes, source s, destination t. The rule at a node sees in-arc, the set of its failed out-arcs, s, t and the header value b,
and returns out-arc and new value. F (|F|≤2) is *valid* if every node reachable from s in G-F reaches t in G-F. A scheme is correct if every valid F is
delivered. The rules may be computed from the whole graph. N(G) = least number of distinct header values; N(n) = max over n-node graphs. The header has a fixed length, so B bits give 2^B values, as in the proofs of [1].
Known from [1], in values: ⌊n/3⌋ ≤ N(n) (n ≥ 9, from the proof of its lower bound) and N(n) ≤ 1+2·⌊2(n-1)/3⌋.

## Lower bound

**Lemma 1.** Let s have the single out-arc (s,u), H = G-s. Let Fam be valid failure sets not containing (s,u), and for F in Fam let W(F) be the set of
u-t walks in H-F. Assume (a) no walk in W(F) visits a tail of an arc of F, (b) W(F) and W(F') are disjoint for F != F'. Then N(G) ≥ |Fam|.

Proof. Under F the packet is delivered, so it crosses (s,u) a last time, with value b(F); afterwards it stays in H-F, so what follows is a walk of W(F).
By (a) no node of that walk has a failed out-arc, so the walk depends only on b(F): each step applies the rule with empty failure set, starting with in-arc (s,u) and value b(F).
If b(F)=b(F'), the two walks are equal, contradicting (b). So b is injective on Fam. ∎

**Theorem A.** For all n ≥ 7, N(n) ≥ ⌊(n+5)/3⌋.

Proof. Let l ≥ 2 and n = 3l+1. Nodes: s, u, p, q, b\_1, v\_1; a\_j, b\_j, v\_j for 2≤j≤l-1; t = v\_l. Write nx(j) = a\_{j+1} if j+1<l and nx(l-1) = t. Arcs of H:
u->p, u->q; p->v\_1, p->b\_1, q->v\_1, q->b\_1; b\_j->nx(j) and v\_j->v\_{j+1} for 1≤j≤l-1; a\_j->b\_j, a\_j->v\_j for 2≤j≤l-1.
Plus s->u, and x->s for every x other than s, t. H is acyclic. A u-t route is a pair (x,i), x in {p,q}, i in {1..l}: go to x, along the b/a chain, enter the v-chain
first at v\_i (i=1 directly from x; 2≤i≤l-1 by a\_i->v\_i; i=l by b\_{l-1}->t), then along the v-chain. Failure sets, with surviving routes:
- {q->v\_1, b\_1->nx(1)}: only (p,1), since b\_1 is dead and only p reaches v\_1. Same with p,q exchanged: only (q,1).
- {q->b\_1, v\_{l-1}->t}: routes with i<l use v\_{l-1}->t; only (p,l) survives. Exchanged: only (q,l).
- for 2≤j≤l-1, {v\_{j-1}->v\_j, b\_j->nx(j)}: routes with i<j use the first arc, those with i>j the second; exactly (p,j),(q,j) survive.
These are 2+2+(l-2) = l+2 sets with disjoint surviving route sets. Hiddenness: (p,1) avoids q and b\_1; (p,l) avoids q and every v\_i with i<l; (x,j) avoids v\_{j-1} and b\_j
(it leaves the chain at a\_j). Validity: all arcs into s and s->u are intact and a route survives, so every node reaches t. Lemma 1 gives l+2 = (n+5)/3 values.
For other n add one or two nodes with a single arc to s (not reachable from s): ⌊(n+5)/3⌋. ∎

## Upper bound

**Theorem B.** For every digraph on n ≥ 2 nodes, all s, t: 2-resilient routing with at most n+4 header values. So N(n) ≤ n+4
(better than 1+2·⌊2(n-1)/3⌋ for n = 16 and all n ≥ 18).

*Reduction.* First delete the arcs out of t, then the nodes that s does not reach or that do not reach t. If F is valid in G, then F restricted to the rest is valid there, and a packet in G-F only
visits nodes of the rest. So assume every node is reachable from s and reaches t; n only drops. Call an arc (x,y) *failable* if x still reaches t in G-(x,y).

*Fact 0.* If F is valid and x is reachable from s in G-F, then every arc of F with tail x is failable in G, and if F={e,f}, e failable, x tail of f, then f is failable in G-e. (x reaches t in G-F.)

*Fact 1 (Edmonds [2], in the form of Lemma 1 of [1]).* If every node of a digraph H reaches t, H has two spanning in-arborescences to t that share only arcs not failable in H.
If e=(x,y) is failable in G, every node still reaches t in G-e (cut a path at x, continue from x without e), so Fact 1 applies to G-e.

*Layers.* d(v) = least number of failable arcs on a v-t path, L\_j={d=j}, S\_j={d≥j}, h=d(s). An arc leaving S\_j goes from L\_j to L\_{j-1} and is failable.
P = an s-t path with h failable arcs; d is nonincreasing on P, and its failable arcs are e\_h,...,e\_1 with e\_j from L\_j to L\_{j-1}.

*Fact 2.* For 1≤j≤h, |L\_j|+|L\_{j-1}|≥3. Otherwise L\_j={x}, L\_{j-1}={y}, and (x,y) is the only arc leaving S\_j, so it is not failable. Contradiction.

*Regions.* Let j\_1>...>j\_m be the j in [1,h] with |L\_j|=1, L\_{j\_c}={y\_c}; V\_c={v: j\_{c+1}<d(v)≤j\_c} for 1≤c<m, V\_m={d≤j\_m} (this includes L\_0), V\_0={d>j\_1}
(V\_0=V if m=0). Every arc leaving S\_{j\_c} has tail y\_c, so every walk from V\_0 ∪ ... ∪ V\_{c-1} into V\_c ∪ ... ∪ V\_m enters at y\_c, hence in V\_c.
A simple path to t that starts at y\_c never visits V\_0 ∪ ... ∪ V\_{c-1}: it would have to pass y\_c again.
Every failable P arc e\_j has its tail in one region; let i(e\_j)=j-j\_{c+1} for tail in V\_c (c<m, also for c=0), i(e\_j)=j for c=m. So i runs over 1..g\_c, g\_c = number of failable P arcs with tail in V\_c. g=max g\_c.

*Fact 3 (mixing).* Choose for each c a spanning in-arborescence T^c of G to t, and let M use at v in V\_c the arc of T^c. Then M is a spanning in-arborescence.
Proof. Follow M from v. Inside one region the walk is a piece of a simple path of T^c, so it stops at t or leaves the region. It either goes to a region of smaller index, which happens finitely often in a row,
or enters some V\_c at y\_c. From y\_c the T^c path stays in V\_c until it enters V\_{c+1} at y\_{c+1}, by the previous remark; so from then on the index only grows, until t. ∎

*Trees.* T\_0,T\_1: Fact 1 for G. For c and 1≤i≤g\_c let e be the P arc with tail in V\_c and index i, and A^{c,i}\_0, A^{c,i}\_1: Fact 1 for G-e. Let M\_{i,b} mix A^{c,i}\_b (regions with g\_c≥i) and T\_0 (others).
Let ρ = number of nonempty regions and q(ρ) = 0 if ρ≤1, else the least q with C(q-1, ⌈q/2⌉) ≥ ρ. There is a q x ρ 0/1 array in which every two columns show all of 00,01,10,11
(binary covering array of strength 2; row 0 zero, columns = distinct ⌈q/2⌉-subsets of the other q-1 rows: distinct sets give 01 and 10, and 2·⌈q/2⌉>q-1 gives 11).
Row k gives the mixture R\_k with T\_{bit} in each region.

*Scheme.* Value P: follow P. If the P arc at x is failed (x in V\_c, index i): value (i,0). Value (i,b): follow M\_{i,b}. Value R\_k: follow R\_k.
If the arc to use is failed locally: (i,0) -> (i,1) -> R\_1 -> R\_2 -> ... Values: 1+2g+q(ρ).

*Correctness.* If F misses P, done. Else let e be the first failed arc met, tail x in V\_c, index i. F={e} : M\_{i,0} avoids e, done. Let F={e,f}, z the tail of f. If z is never visited after this, or f is not on the tree used, M\_{i,0} delivers.
All visited nodes are reachable in G-F, so by Fact 0 e and f are failable in G and f is failable in G-e, once z is visited.

(a) z in V\_c. M\_{i,0} and M\_{i,1} avoid e: outside V\_c they do not use arcs with tail x, inside they are trees of G-e. f lies in at most one of A^{c,i}\_0, A^{c,i}\_1. So the packet is delivered with value (i,0) or (i,1).

(b) z in V\_c', c' != c. If (i,0) and (i,1) both fail, the packet tries R\_1, R\_2, ... Each of e, f lies in at most one of T\_0,T\_1. Some row k has in columns c and c' the tree without e and the tree without f. R\_k avoids F and delivers, if no earlier row did.
All value changes follow one fixed order and each value follows an arborescence, so the walk is finite. ∎

*Counting.* Claim: 2g≤n if ρ=1; 2g≤n-1 if ρ=2; 2g≤n-3ρ+6 if ρ≥3.
Every layer L\_j, 0≤j≤h, that is not a separator has ≥2 nodes, except possibly L\_0; and |L\_{j-1}|≥2 if L\_j is a separator (Fact 2).
- V\_c, 1≤c<m: y\_c plus g\_c-1 layers of size ≥2, so |V\_c|≥2g\_c-1; and g\_c≥2, so |V\_c|≥3.
- V\_m (m≥1): if g\_m=1, |V\_m|≥1+2=3; if g\_m≥2, |V\_m|≥1+2(g\_m-1)+1=2g\_m. So |V\_m|≥max(3,2g\_m).
- V\_0, m≥1: |V\_0|≥2g\_0. m=0: |V|≥2h+1.
ρ=1: V=V\_0 or V=V\_m, so 2g≤n. For ρ≥2, let the maximum g be in V\_c; at most one other region is V\_0 (≥1 node), the others have ≥3.
c=0: n≥2g+3(ρ-1). c=m: n≥2g+3(ρ-2)+1. 1≤c<m: n≥(2g-1)+3(ρ-1) if V\_0 is empty, else ρ≥3 and n≥(2g-1)+3(ρ-2)+1=2g+3ρ-6. This proves the claim.
Total 1+2g+q(ρ): ρ=1: ≤n+1. ρ=2: q=4, ≤n+4. ρ=3: q=4, ≤n+2. ρ=4: q=5, ≤n. ρ≥5: 7-3ρ+q(ρ)≤0, since q(ρ)≤ρ+1 for ρ≥4 (C(ρ,⌈(ρ+1)/2⌉)≥ρ). ∎

**Corollary.** For n ≥ 7 the header sizes in bits given by Theorem A and by the upper bound 1+2·⌊2(n-1)/3⌋ of [1] differ by at most 2. The same holds with Theorem B in place of the bound of [1].
Proof. ⌊(n+5)/3⌋ ≥ (n+3)/3, 1+2·⌊2(n-1)/3⌋ ≤ (4n-1)/3 and (4n-1)/(n+3) < 4; also 3(n+4)/(n+3) < 4. So the two logarithms differ by less than 2, and after rounding up by at most 2. ∎

## The graphs of Theorem A

**Proposition C.** For the graph G\_l (l≥2) of Theorem A and its pair (s,t), the exact number of values is l+2.

Proof. At least l+2 are needed by Theorem A. For the upper bound, the values are, in cyclic order, the routes (p,1),(q,1),(p,l),(q,l) and (p,j), 2≤j≤l-1. The packet follows the route of its value; on a failed arc at x it goes to s with the next value.
Case 1: x->s is never failed when it is needed. Then all values are tried. Suppose F is valid and no listed route survives. Some route survives, so it is (q,j) with 2≤j≤l-1 (l≥3). As (p,j) is dead,
F contains u->p or p->b\_1. The other arc kills (q,1) and (q,l); their only common arc is u->q, which lies on (q,j). Contradiction.

Case 2: F={y, x->s} with y another out-arc of x. If x is some v\_j or b\_j, x is reached and has no out-arc left, so F is not valid. If x is u, p, q or a\_j, one out-arc towards t is left; take it, with value (p,1) or (p,l)
according to whether its head is on the v-chain or not (from u: value (x',1), where x' in {p,q} is the head of the arc that is left). There is no further failure, so the packet arrives. ∎

## Numerical checks

- `sim/upper.py` runs the scheme of Theorem B on digraphs and tests every admissible set of at most two failures: all 384 digraphs on the nodes 0, 1, 2, 3 with s=0, t=3, no arc out of t and t reachable from s, and random networks. It asserts delivery and the bound n+4 on each.
- `sim/lower.py` computes, for the graphs of Theorem A with l = 2 to 6, the largest family of failure sets of the kind used in the proof; it has l+2 members.
- `sim/check.py` tests the failure sets of Theorem A for n = 7 to 39, the scheme of Proposition C for l = 2 to 7, the bounds in bits for n < 20000, and the scheme of Theorem B on the 384 small digraphs and 1500 random networks.
- `sim/regions.py` tests the scheme of Theorem B on 600 layered networks with one to six nonempty regions.

## Scope and limits

- The exact number of header values remains open between ⌊(n+5)/3⌋ and min(n+4, 1 + 2⌊2(n-1)/3⌋).
- Theorem B is stated for one source and one destination at a time, as the rules may use both names [1]. The values are shared by all pairs.
- Proposition C concerns the pair (s,t) of its graph only.
- The proofs are written, not machine-checked.

## Files

- `sim/upper.py`, `sim/lower.py`, `sim/check.py`, `sim/regions.py`: the checks above (Python, standard library only).

## References

[1] K. Harada, N. Kitamura, Y. Kawashima, Y. Terashima, "Constant Factor Optimal 2-Resilient Local Failover Routing Scheme on Directed Graphs", arXiv:2609.18990, 2026.

[2] J. Edmonds, "Edge-disjoint branchings", in: Combinatorial Algorithms, 1973.

[3] E. van den Akker, K.-T. Foerster, "An improved Lower Bound for Local Failover in Directed Networks via Binary Covering Arrays", arXiv:2602.23860, 2026.

[4] Y. Kawashima, N. Kitamura, T. Izumi, "Improved Algorithms for Local Failover Routing on Directed Graphs", arXiv:2607.11229, 2026.
