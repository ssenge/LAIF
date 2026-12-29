# Trees grown by leaf-degree attachment: degree and leaf degree have the same power law

## Problem
A tree grows by one vertex per step. A leaf is a vertex with exactly one neighbour, and the leaf degree l of a vertex is the number of its neighbours that are leaves. In the model of [1] the new vertex is joined to an existing vertex chosen with probability proportional to l + a, where a > 0 is a fixed number. So vertices with many leaves attract more vertices.

Let n_k and m_l be the fractions of vertices with degree k and with leaf degree l in a very large tree. The paper [1] finds the decay of m_l: a power law l^(-lambda) for a < 1, a stretched exponential (the logarithm falls like a power of l below 1) for a = 1, and an exponential for a > 1. It has no formula for n_k. It conjectures that for a < 1 both fractions follow a power law with the same exponent, at least when lambda lies in (2,3]. Is this true, and what is the law of the degree?

## Previous best
- [1]: the leaf fraction n1 = 1/2 - a + sqrt(a^2 + 1/4); the decay of m_l with lambda = (1 + n1)/(1 - a) for a < 1; closed forms of the generating function for a >= 1. These rest on the assumption that the fractions become nonrandom in large trees. The conjecture is supported there by simulation.
- [2]: the joint law of degree and leaf degree, by a recursion in both numbers, for other growth rules (attachment proportional to the degree, uniform attachment, a redirection model). For the rate l + a it expects the same approach to work and gives no result.
- For other models: the form 4^n n^(-5/6) exp(-c n^(1/3)) is known for lattice paths weighted by their height [6], [7], [8]. For planar trees weighted by e^(-mu h), h the height, the asymptotics is known for every real mu, with a transition at mu = 0 [5].

## Result
Put theta = n1 + a = 1/2 + sqrt(a^2 + 1/4). "f ~ g" means that f/g tends to 1.
1. **The conjecture holds for every a between 0 and 1**, not only for lambda in (2,3]. With s = theta/(1-a) = lambda - 1 and the Gamma function,

   n_k ~ s (1-a)^(-2s) Gamma(a+s)/Gamma(a) k^(-lambda),

   m_l ~ s (1-a)^(-s) Gamma(a+s)/Gamma(a) l^(-lambda).

   The two tails differ only by the factor (1-a)^(-s).

2. **Exact joint law, every a > 0.** With probability one, the fraction of vertices with degree k and leaf degree l converges to p(k,l). Here p is the law of a simple random process at an independent exponential time with rate theta: it starts at (k,l) = (1,0), both numbers go up by 1 at rate l + a, and l goes down by 1 at rate a l. This gives a short recursion for p, a generating function for n_k and a single integral for m_l. The assumption on nonrandom fractions in [1] becomes a theorem.
3. **a = 1: two different stretched exponentials.** The logarithm of n_k falls like k^(1/3), that of m_l like l^(1/2):

   n_k ~ 2 theta e^theta sqrt(pi/3) k^(-1/2) exp(-3 (pi theta/4)^(2/3) k^(1/3)), theta = (1 + sqrt 5)/2.

4. **A second transition, for the degree only,** at a_c = 3.32340..., the only root above 1 of a^3 - 2a^2 - 5a + 2 = 0. Let y_c = (1+a)^2/(4a).
   - 1 < a < a_c: n_k ~ C y_c^(-k) k^(-5/6) exp(-c k^(1/3)), with explicit c and C.
   - a = a_c: n_k ~ C' y_c^(-k) k^(-(a+1)/2).
   - a > a_c: n_k ~ C'' y_p^(-k) with y_p = X(1+a-X)/a < y_c, X = 1 + theta/a: a pure exponential.

   The leaf degree has no transition at a_c.

5. **Two details on [1].** The exact value of the amplitude of m_l at a = 1 is 5.7104; the rough estimate from simulation in [1], made for a figure, is 5.3. In the estimate of the largest leaf degree for a > 1, formula (B7) there, the criterion used in [1] gives the second term with an additional factor 1/log a. All other formulas of [1] for this model that were compared agree.

## Idea of the proof
- Group each vertex that is not a leaf with its leaves. These groups evolve independently of each other in continuous time and form a branching process. The general theory of such processes [3], [4] gives the limit law.
- For a < 1 the leaf degree of a vertex grows exponentially in this time, up to a random factor with a Gamma law. Stopping at an exponential time turns this into a power law. The degree grows at the same rate, with a factor 1/(1-a).
- For a >= 1 the generating function of the number of births solves an equation that becomes linear after a substitution. Its solutions oscillate beyond the point y_c. A vertex of large degree k then needs a long life, which costs a factor e^(-theta' t), and the best choice t of order k^(1/3) gives the exponent 1/3. At a_c the number theta' = theta - a(a-1)/2 changes its sign.

## Scope and limits
- Known in form, not claimed as new: the shape k^(-5/6) exp(-c k^(1/3)) and a transition with three cases, see [5] to [9]. The time here plays the role of the height there. Added here are the proof of the conjecture, the laws of this model, the constants and the value a_c.
- The limit law itself (point 2) is an application of a general theorem once the groups are seen. Its recursion is of the type introduced in [2].
- Open: the largest degree in the finite tree; the size and shape of the fluctuations.
- How far the sources were read: [1] in the parts on this model; [4] up to the theorem used; [7] and [8] in the passages quoted. [3] was not opened: its theorem and the conditions for it are taken from the survey [4]. [5], [6], [9], [10] are known to us only from abstracts, summaries and quotations. Three later works that cite [1] have not been examined yet. [2] in its arXiv version, in the main statements, the discussion and the appendix on the redirection model.
- To our knowledge the results are new, apart from the parts credited above. The proofs do not rely on computation; the program only checks them. Not peer reviewed.

## Files
- PROOF.md: complete proofs, constants, comparison with [1], checks, open points.
- sim/check.py: exact enumeration of small trees, recursion against the tail formulas, an exact integral up to k = 10^12, one simulation (numpy, scipy; a few seconds).

## References
- [1] Statistics of leaves in growing random trees. J. Stat. Mech. (2026) 023210, doi 10.1088/1742-5468/ae3a6a. arXiv 2511.04085.
- [2] Leaves of preferential attachment trees. J. Phys. A: Math. Theor. (2026), doi 10.1088/1751-8121/ae5bd7. arXiv 2602.01021.
- [3] On the convergence of supercritical general (C-M-J) branching processes. Z. Wahrsch. Verw. Gebiete 57, 365 (1981).
- [4] Fringe trees, Crump-Mode-Jagers branching processes and m-ary search trees. Probab. Surveys 14, 53 (2017), doi 10.1214/16-PS272.
- [5] Trees with exponential height dependent weight. Probab. Theory Relat. Fields 186, 999 (2023), doi 10.1007/s00440-023-01188-7. arXiv 2112.06570.
- [6] Analysis of series expansions for non-algebraic singularities. J. Phys. A: Math. Theor. 48, 045209 (2015), doi 10.1088/1751-8113/48/4/045209. arXiv 1405.5327.
- [7] On 1324-avoiding permutations. Adv. Appl. Math. 64, 50 (2015).
- [8] On-Line Encyclopedia of Integer Sequences, A287709.
- [9] On exponentially height-penalized random trees. Preprint (2025), arXiv 2512.17747.
- [10] Phase transition in evolving networks that combine preferential attachment and random node deletion. J. Stat. Mech. (2025) 013401, doi 10.1088/1742-5468/ad99c7.
