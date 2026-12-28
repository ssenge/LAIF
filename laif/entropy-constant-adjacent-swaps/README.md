# Entropy constant of random adjacent swaps for 4 ≤ n ≤ 10

*28 December 2026*

**Setting.** A deck of n labelled cards lies in a row. At rate one, each pair of neighbouring positions puts its two cards in uniformly random order. Let μ be the uniform law on the permutations. For f ≥ 0 let P_i f be the average of f over the two orders of the cards at the positions i and i+1, and let D_i(f) = Ent_μ(f) - Ent_μ(P_i f) ≥ 0 be the entropy lost in this update. The entropy constant κ_perm(n) is the largest κ with

&emsp;κ Ent_μ(f) ≤ D_1(f) + ... + D_{n-1}(f) for all f ≥ 0.

If only one card is followed, the same definition gives κ_one(n), and κ_one(n) = 1 - cos(π/n) for every n ≥ 2 [2, Theorem 2]. Always κ_perm(n) ≤ κ_one(n). Whether the two constants agree on the path was asked in [3, Section 1.4].

## Result

**Theorem 1.** κ_perm(n) = 1 - cos(π/n) for n = 4, 5, 6, 7, 8, 9, 10.

| n | before | here |
|---|---|---|
| 2, 3 | κ_perm(n) = 1 - cos(π/n) [2, Theorem 3] | |
| 4 to 10 | 1/⌊n²/4⌋ ≤ κ_perm(n) ≤ 1 - cos(π/n) [2, Theorem 3] | κ_perm(n) = 1 - cos(π/n) |
| all n ≥ N, for some N that is not given explicitly | κ_perm(n) = 1 - cos(π/n) [1, Theorem 1] | |

So for these n the relative entropy of the whole permutation shrinks at least by the factor exp(-(1 - cos(π/n)) t) in time t. For n = 10 the lower bound rises from 1/25 = 0.04 to 1 - cos(π/10) = 0.04894...

**The inequality that is proved.** Let h ≥ 0 be an array on the ordered pairs (i,j) of distinct labels in {1, ..., m}, and let

&emsp;Th({i,k},{j,l}) = (h_ij + h_il + h_kj + h_kl)/4 for distinct i, k, j, l.

By [1, Section 2], κ_perm(n) = 1 - cos(π/n) follows if for every m = n, n-2, n-4, ... with m ≥ 4

&emsp;‖Th‖\_{2p-1} ≤ ‖h‖\_p for all h ≥ 0, with p = sin((m-1)x) / (sin((m-1)x) - sin((m-3)x)) and x = π/(2n).

The norms are taken with respect to uniform probability measures.

**Theorem 2.** This inequality holds for the 16 pairs (m,n) = (4,4), (5,5), (4,6), (6,6), (5,7), (7,7), (4,8), (6,8), (8,8), (5,9), (7,9), (9,9), (4,10), (6,10), (8,10), (10,10).

## Proof

The proof is computer-assisted and uses ball arithmetic. It is in [`PROOF.md`](PROOF.md).

1. After a change of variables the inequality bounds the mean of the square of a power mean of four entries. A family of quadratic forms K_τ bounds it from above. The case τ = 0 is the bound of [1]; τ > 0 is used for m = n = 8, 9, 10.
2. An exact identity splits the remaining deficit into a part for pairs of opposite entries (i,j), (j,i) and a part for row and column means.
3. The arrays are sorted by two numbers, the mean V of a power of the entries and a measure y of the asymmetry of rows and columns. The (V,y) domain is covered by 63 to 205 cells for each pair (m,n), 1660 in total. On each cell a certificate reduces the claim to inequalities in a few real variables.
4. These inequalities are checked with the arbitrary-precision ball arithmetic library Arb, through python-flint (0.9.0, FLINT 3.6.0), at 80 bits. A check passes only if it holds for the whole ball. Near constant arrays, where the inequality is an equality, all terms are first divided by y².

## Files

- [`sim/recheck.py`](sim/recheck.py) checks all certificates of one pair: `python recheck.py m n seconds` works for about the given time and continues at the next call. It is complete when it prints `ok N of N`, with N from the table in `PROOF.md`, and `bad []`.
- [`sim/tile.py`](sim/tile.py) checks that the cells cover the whole domain: `python tile.py m n`.
- `sim/verify.py`, `mucert.py`, `rowcert.py`, `local2.py`, `maj.py` hold the checks for the different kinds of certificates. `ver_*`, `mu_*`, `mus_*`, `loc2_*` (`.json`) are the certificates.
- `sim/fc.py`, `cp.py`, `cover.py` propose certificates in floating point. The proof does not depend on how they were found.
- `sim/selfcheck.py` compares the majorant, the identity and the certificates with random arrays in floating point: `python selfcheck.py m n`.
- `sim/crosscheck/` holds a second program with a different subdivision, written from the text of the proof. `ind.py m n seconds` and `indloc.py m n seconds` accept the same 1660 cells, after a finer split of two cells of (7,7) in `sevens.py`, and `cover_ind.py` tests the covering again. Run `ind.py` and `indloc.py` for every pair first, then `sevens.py`, then `cover_ind.py`, all inside `sim/crosscheck/`. It uses double precision with an error margin when it splits boxes, so it is a numerical cross-check and not part of the proof.

The programs need Python with python-flint, numpy and scipy.

## Scope

The lengths 11 ≤ n < N, with the N of [1], are not covered. The proof is not formalized. To our knowledge the result is new.

## References

1. S. Li. The exact entropy constant for adjacent transpositions on sufficiently long paths. Hexagon 2612.05113v1, 2026.
2. S. Li. Entropy constants for random walks and permutations on paths and boxes. Hexagon 2612.04649v1, 2026.
3. A. Bristiel and P. Caputo. Entropy inequalities for random walks and permutations. Ann. Inst. Henri Poincaré Probab. Stat. 60 (2024), 54-81. arXiv:2109.06009.
