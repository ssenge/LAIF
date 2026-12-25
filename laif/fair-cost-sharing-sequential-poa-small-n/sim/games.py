"""The games of the README, checked by exact enumeration of all subgame perfect equilibria with all ties.

Run from this folder:  python3 games.py
Players move in the order 1, 2, (3). A strategy is a set of resources; a used resource's cost is shared equally."""
from fractions import Fraction as F
from brute_game import worst_ratio, spe_outcomes

# Result 1: two players. P1 has one strategy {x}; P2 chooses {x} or {y}.
st2 = [[frozenset({'x'})], [frozenset({'x'}), frozenset({'y'})]]
r = worst_ratio(st2, {'x': F(1), 'y': F(1, 2)})
print("n=2, c_y = 1/2:", r[0], "worst SPE profile", r[1], "OPT", r[2])
assert r[0] == F(3, 2)
r = worst_ratio(st2, {'x': F(1), 'y': F(1, 2) - F(1, 1000)})
print("n=2, c_y = 1/2 - 1/1000 (strict best reply):", r[0])
assert r[0] == F(3, 2) - F(1, 1000) * F(1, 1)

# Result 2: three players, ties allowed.
cost3 = {'r0': F(1, 2), 'r1': F(1, 8), 'r2': F(3, 4), 'r3': F(1, 4), 'r4': F(3, 4), 'r5': F(3, 4)}
st3 = [[frozenset({'r4'}), frozenset({'r5'})],
       [frozenset({'r3', 'r5'}), frozenset({'r2', 'r3'})],
       [frozenset({'r0'}), frozenset({'r1', 'r5'}), frozenset({'r2', 'r3'}), frozenset({'r3', 'r5'})]]
r = worst_ratio(st3, cost3)
print("n=3:", r[0], "worst SPE profile (strategy indices)", r[1], "OPT", r[2], "#SPE outcomes", len(spe_outcomes(st3, cost3)))
assert r[0] == F(9, 4) and r[2] == 1

# Result 2, tie-free version (unique SPE): the same structure with margins of size 1/1000.
cost3s = {'r0': F(62, 125), 'r1': F(99, 800), 'r25': F(1, 500), 'r35': F(1509, 2000), 'r59': F(487, 2000),
          'r63': F(297, 400), 'r64': F(1, 250), 'r87': F(3, 500), 'r153': F(1497, 2000)}
fs = frozenset
st3s = [[fs({'r63', 'r64', 'r87'}), fs({'r153'})],
        [fs({'r153', 'r25', 'r59', 'r87'}), fs({'r35', 'r59'})],
        [fs({'r0', 'r64'}), fs({'r1', 'r153', 'r25'}), fs({'r35', 'r59'}), fs({'r153', 'r25', 'r59', 'r87'})]]
r = worst_ratio(st3s, cost3s)
O = spe_outcomes(st3s, cost3s)
print("n=3 tie-free:", r[0], float(r[0]), "OPT", r[2], "#SPE outcomes", len(O))
assert len(O) == 1 and r[0] == F(897, 400) and r[2] == 1
print("OK")
