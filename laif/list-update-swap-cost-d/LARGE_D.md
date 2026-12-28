# One rule for all swap costs d ≥ 12

Setting as in [`PAIRS_TO_LISTS.md`](PAIRS_TO_LISTS.md): a list of n items, no free exchanges, every exchange costs the integer d.

**Theorem 2.** There is a deterministic online algorithm with cost at most rho(d) OPT + B(n,d) on every request sequence, where

| valid for | rho(d) | rho(d) if N divides d | N, file |
|---|---|---|---|
| all d >= 12 | 4.193 + 1.708/d | 4.193 | 12, sim/pl6_12.json |
| all d >= 24 | 4.108 + 2.447/d | 4.108 | 24, sim/pl6_24.json |
| all d >= 48 | 4.066 + 3.579/d | 4.066 | 48, sim/pl6_48.json |

and B(n,d) <= (4.51 d + 2.65) n(n-1)/2. For d >= 13 the best of these bounds is largest at d = 13, where it is
14054167/3250000 < 4.3244.

The inequalities in Section 1 are finitely many and are checked with exact fractions. Section 2 is a written argument that covers every integer d >= N.

## The rule
One marker per item (K = 1), six marks 0, ..., 5. Every item starts at mark 0 with its marker right behind it (the two
are adjacent). On a request to z, after the access, z takes at most one of the following actions, with "probability"
rate/d read from z's mark (the rest is: do nothing).

| mark | action | src | new mark | rate |
|---|---|---|---|---|
| 0 | marker of z to the front | (0,-1) | 0 | 6/5 |
| 0 | change mark only | (0,1) | 1 | 13/3 |
| 1 | marker of z to the front | (0,-1) | 1 | 6/5 |
| 1 | change mark only | (0,1) | 2 | 13/3 |
| 2 | marker of z to the front | (0,-1) | 2 | 11/12 |
| 2 | change mark only | (0,1) | 3 | 14/3 |
| 3 | marker of z to the front | (0,-1) | 3 | 1/2 |
| 3 | change mark only | (0,1) | 4 | 14/3 |
| 4 | change mark only | (0,1) | 5 | 11/2 |
| 4 | z moves to its marker, marker to the front | (1,-1) | 0 | 5/6 |
| 5 | z moves to its marker, marker to the front | (1,-1) | 0 | 11/2 |

src is as in [`PAIRS_TO_LISTS.md`](PAIRS_TO_LISTS.md): (i, j) means that the item goes to its old place number i and the marker to old place number j, where 0 is the place of the item, 1 the place of the marker and -1 the front of the list. The probabilities are only weights in the potential argument: the algorithm is
deterministic. The total rate per mark is at most 19/3, so they are probabilities for d >= 7.

## Proof

### 1. Continuous potential (finite exact check)
A pair state is (token order of the two items, their marks); 216 are reachable. u = e/d in [-1,1] is the scaled offset.
For requested item z in {0,1} put s = +1 (z = 0) or -1 (z = 1), the direction in which u moves. For a pair state k let
beh = 1 if the other item is ahead of z, and

    J_{k,z}(u) = sum over actions a of z's mark: rate_a ( sw_a + Phi(T_a k, u) - Phi(k, u) ),

sw_a = 1 if the action exchanges the order of the two items. Phi(k,.) is piecewise linear with breakpoints i/N.
sim/check_pl.py verifies in rational arithmetic, for all k, z and every cell I = [i/N,(i+1)/N] with slope Phi' on it:

    (A)  s Phi'(k,u) + J_{k,z}(u) + beh <= R inc_I     at BOTH end points u of I,
    (B)  J_{k,z}(s) + beh <= 0                          at the clipped end u = s,

where inc_I = 1 if the other item is preferred on I (I left of 0 for z = 0, right of 0 for z = 1) and 0 otherwise.
Since the left side of (A) is linear on I, (A) holds on all of I. It also computes, for inc = 0 and 1,
C_inc = max(0, max of s J'_{k,z} over all k, z and cells I with inc_I = inc).

### 2. Passage to integer d >= N
Put a_i = C_i/(4d) for i = 0, 1, and a_0 = a_1 = 0 if N divides d. Let
Phi_d(k,e) = d Phi(k, e/d) - a_0 |e| and rho = R + a_0 + a_1. With c_m(a) = rate_a/d and the idle action taking the
rest, inequality (*) of PAIRS_TO_LISTS.md for state (k,e), u = e/d, and next offset e', u' = e'/d is

    X - a_0 (|e'| - |e|) <= rho inc,   X = d ( Phi(k,u') - Phi(k,u) ) + J_{k,z}(u') + beh,

since actions do not change e' (the term a_0|e'| cancels in J, because the rates in J enter only through differences
at the same offset).
The offset: rel = s e is the other item's work function minus z's; the new rel is min(rel+1, d), and inc = [rel < 0].
- Clipped (rel = d): e' = e, u = s, inc = 0, and the inequality is (B).
- Otherwise e' = e + s. The step [u,u'] lies on one side of 0 (0 is a multiple of 1/d), so inc = inc_I for the cells
  it meets, and |e'| - |e| = 1 if inc = 0, and -1 if inc = 1. Claim: X <= R inc + a_inc. Then
  inc = 0: X - a_0 <= 0. inc = 1: X + a_0 <= R + a_1 + a_0 = rho. So the claim suffices.
  Proof of the claim. The step has length 1/d, at most the cell length 1/N, so it meets at most two cells.
  - One cell: d(Phi(k,u') - Phi(k,u)) = s Phi', and X <= R inc is (A) at u'.
  - A breakpoint b strictly inside, |b-u| = t/d with 0 < t < 1 (then N does not divide d): let S1, S2 be the values of
    s Phi' on the first and second cell. Then
    X = t (S1 + J(b) + beh) + (1-t) (S2 + J(u') + beh) + t (J(u') - J(b)).
    The first bracket is at most R inc by (A) at b on the first cell, the second by (A) at u' on the second cell, and
    J(u') - J(b) <= C_inc (1-t)/d, as J is linear on the second cell. So X <= R inc + t(1-t) C_inc/d <= R inc + a_inc.
QED

### 3. From (*) to the algorithm
(*) of PAIRS_TO_LISTS.md holds with the rows c_m, the potential Phi_d (finitely many rational values) and ratio rho(d).
Sections 0 to 5 of that file use nothing else: the algorithm chooses, among the actions of z's mark (idle included), the
one minimising the sum over all other items y of cost + Phi_d; all pairs share the row c_m because it depends on z's
mark only; the weighted average is at least the minimum; the pair optima add up to at most OPT. Its additive constant is
n(n-1)/2 (Phi_d(s0) - min Phi_d) <= n(n-1)/2 (d max Phi + C_0/4), with min Phi = 0 and max Phi <= 4.51. QED
