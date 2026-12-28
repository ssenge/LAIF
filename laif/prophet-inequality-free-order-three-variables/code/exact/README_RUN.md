# Exact verification of Lemma 4 (three independent variables, C_3 >= 4/5)

Python 3 (3.9 or newer), standard library only. All decisions use `int` and `fractions.Fraction`; no float, no rounding of an
operation, no square root, exp or log. (Floats appear only in printed messages.)

## What is verified

Domain: rationals or reals r, J, theta, s, z, xi, Y with 0 < r <= 1, 0 < J < 1, 0 <= theta <= 1, s >= 0, xi >= 0. Put
eps = rJ, l = 1-J, d = 1-J(1-r), g = d+theta(1-d), h = d-(1-r)theta l, lam = l-s, c = z-eps-s, x = z+xi, y = Y eps.
Admissible: c >= 0, lam >= z, h >= 0, x <= 1-s-eps, constraint (b), constraint (d) (part 0 only), u* <= min(y, lam-z).

Claim: M <= -1/1000000, with M as in Section 5 of `proof.md`, for
- part 0: 1 <= Y <= 3, all two or four pairs (u, A_2) of Lemma 3, with the second A_2 also allowed without the cut at x+eps;
- part 1: Y = 3, pi = 0, the pair (u*, A_2*), without (d).

Two charts cover the domain: chart 0 has s = rq with 0 <= q <= 3, chart 1 has r = sp with 0 < p <= 1/3 and s <= 1/2
(s < 1/2 follows from s+eps <= z <= 1-J-s). The proof that `bound()` is an upper bound of M on a box is in the docstring of `bound.py`.
It uses only the constraints above, never more. The constraint u* <= min(y, lam-z) is not used to reject boxes, but the proof uses it, as
A_1 <= lam: this makes the term with pi nonnegative.

## Run

From this folder. First a short test, then N shards in parallel (here N = 16; use N = number of cores):

    python3 -I test_points.py 1000
    N=16
    seq 0 $((N-1)) | xargs -P $N -I{} python3 -I verify.py --shard {} --of $N --out certs
    python3 -I check_cert.py certs/shard_*_of_$(printf %04d $N).json --all --points 2

`xargs` returns a nonzero code if a shard fails. The claim is proved only if the last command ends with
`ALL 4352 CELLS COVERED, 328646 leaves: M <= -1/1000000 on the whole admissible set`. Use one N per output folder. Do not use `python3 -O`.

## Files

- `bound.py`: the bound and its proof. `cells.py`: root boxes, 4352 cells (4096+64+128+64), shard map.
- `verify.py`: bisection; writes `certs/shard_IIII_of_NNNN.json`. A leaf is `[cell, [[lo,hi] x 7], label]`; the label is a rational upper bound
  of M, or `I:tag` if no admissible point lies in the box. `sha256` is the hash of the sorted leaf list.
- `check_cert.py`: hash, exact tiling of each cell, exact re-evaluation of each leaf with `bound.py`, coverage of all cells (`--all`),
  and `--points K` random exact points per leaf against `ref.py`.
- `ref.py`: point value of M from the formulas of `proof.md`, separate from `bound.py`. `test_points.py`: random test of `bound.py` against it.

## Tests that must fail

    python3 -I verify.py --shard 0 --of 1 --cells 261 --drop b --out neg             # VIOLATION with an exact point, exit code 1
    python3 -I verify.py --shard 0 --of 1 --cells 1348 --margin 1/50 --maxnodes 25000 --out neg   # UNDECIDED, exit code 1

## Expected size

328,646 leaves and 4,541,996 evaluations: about 7 minutes on one core of a laptop, and about 90 seconds more for `check_cert.py`. One cell (1284) takes
about 130 s alone, so more than about 4 cores saves little below 2 to 4 minutes. Certificates: about 46 MB.
