# Edge averaging with heavy-tailed opinions on grids and expanders

1 January 2027. Status: written proofs, with numerical checks.

## Question

Each vertex of a connected graph with n vertices holds a number, its opinion. Every edge rings at rate 1, and when it rings, the two opinions at its ends are replaced by their average. Let τ be the first time at which all opinions lie within a distance ε of each other. At the start the opinions are independent with the same law, and E|X|^p ≤ 1 for some p ≥ 1. How large can E[τ] be? For bounded opinions this was studied in [2].

In [1] it is shown that on every graph E[τ] is at most of order n² for p = 1, n^(3-p) for 1 < p < 2 and n^(2/p) for p ≥ 2, for fixed ε and up to logarithms, and that these powers are right on the cycle. Sharper bounds for specific graphs, such as grids of higher dimension and expanders, are stated there as open.

## Results

The torus of dimension d ≥ 2 has n = m^d vertices. For fixed ε and p:

| Graph | Largest order of E[τ] over all laws with E\|X\|^p ≤ 1 | Bound for all graphs [1] |
|---|---|---|
| cycle [1] | n² for p = 1, n^(3-p) for 1 < p < 2, n^(2/p) for p ≥ 2, up to logarithms | the same |
| torus, d ≥ 2 | n^(2/(dp)) for every p ≥ 1 | the same as for the cycle |
| expanders of bounded degree | log n for every p ≥ 1 | the same as for the cycle |

1. **Torus, p > 1.** The order is (n^(1/p)/ε)^(2/d) for n large, depending on ε, without a logarithm and with the exact dependence on ε. The change of behaviour at p = 2 on the cycle does not occur for d ≥ 2.
2. **Torus, p = 1.** The order is n^(2/d)·log(2/ε). The upper bound needs no independence.
3. **One law for all n.** The extreme cases in 1 and 2 use a law that depends on n. For a fixed law E[τ] is always of smaller order than n^(2/(dp)). Some fixed law reaches n^(2/(dp)) up to a power of log n (on the cycle a fixed law that loses an arbitrarily small power of n is given in [1]), and no better general rate is possible along a sequence of n.
4. **Expanders.** The order is log n for all p ≥ 1, already for opinions 1 and -1 with equal probability. The upper bound follows from the spectral gap by a standard argument.

## Idea

A single opinion of size M spreads over the torus, and after time t its height is about M/t^(d/2). It therefore delays consensus until a time of order (M/ε)^(2/d), and the largest of n opinions has a size up to about n^(1/p). This gives the lower bound.

For the upper bound one has to exclude that many moderate opinions act together. At time t the opinions above a small multiple of t^(d/2) are cut off. All weights with which the initial opinions enter the current ones are then at most of order t^(-d/2), so the remaining sum has small terms and a small variance, and Bennett's inequality applies. Opinions larger than n cost an additional time of order n^(2/d)·log(M/n). For d ≥ 2 they are too rare to matter, while on the cycle they cause the larger power for p < 2.

## Scope

- Bounds are for fixed p and ε and up to constants. The constants in the upper bound grow as p approaches 1 or infinity. For ε that tends to 0 together with n the torus result is not complete.
- The torus result for bounded opinions and the spreading estimate that is used here are from the page [edge-averaging-consensus](../edge-averaging-consensus/README.md).
- The script checks algebraic steps and simulates small tori of dimension 2 and one family of 4-regular graphs. Nothing on this page is formalized in Lean.

To our knowledge results 1 to 3 are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): statements and proofs
- [sim/check.py](sim/check.py): numerical checks (`python sim/check.py`)

## References

1. J. Zuo. Edge-averaging dynamics on finite graphs: moment dependence. 2026. arXiv:2605.08783
2. D. Elboim, Y. Peres, R. Peretz. The edge-averaging process on graphs with random initial opinions. Proceedings of the National Academy of Sciences, 2025. arXiv:2504.19942
