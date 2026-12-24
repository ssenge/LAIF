"""Schedule of Theorem 2, symbolic: a finite control, all counters are kept on stacks. A set is [value, links, operations as top set].
Asserts that the finite control finds the schedule of Theorem 1 and that L and R hold the tape. Prints the largest number of links of a set,
the largest number of operations for which a set is a top set, and the number of all operations."""
import random, sys
class Net:
    def __init__(s): s.t = 0; s.S = {x: [] for x in 'LRUVCADE'}; s.since = dict.fromkeys(s.S, 0); s.links = dict.fromkeys(s.S, 0); s.top = dict.fromkeys(s.S, 0)
    def tick(s, x):
        s.t += 1
        if s.S[x]: c = s.S[x][-1]; c[2] += s.t-s.since[x]; s.top[x] = max(s.top[x], c[2])
        s.since[x] = s.t
    def push(s, x, v):
        s.tick(x)
        if s.S[x]: c = s.S[x][-1]; c[1] += 1; s.links[x] = max(s.links[x], c[1])
        s.S[x].append([v, 0, 0])
    def pop(s, x):                                              # an empty stack gives a blank
        s.tick(x); return s.S[x].pop()[0] if s.S[x] else 0
def run(T, move):
    N = Net(); S = N.S; r = random.Random(T); word = [r.randrange(1, 4) for _ in range(min(T, 50))]; tape = dict(enumerate(word)); h = 0; down = True
    for v in reversed(word): N.push('R', v)
    def sweep():                                                # one move of the sweep of the counter C over A and back
        nonlocal down
        if down and not S['C']: down = False
        if not down and not S['A']: down = True
        N.push('A', N.pop('C')) if down else N.push('C', N.pop('A'))
    for t in range(1, T+1):
        assert N.pop('R') == tape.get(h, 0); b = r.randrange(4); tape[h] = b              # step of the machine
        if move(t, r): N.push('L', b); h += 1
        else: N.push('R', b); N.push('R', N.pop('L')); h -= 1
        carry = True                                            # C holds t-1, lowest bit on top; add 1 on the way to A, put v(t)+2 zeros on D
        while S['C']:
            x = N.pop('C')
            if carry and x: N.push('D', 0); N.push('A', 0)
            else: N.push('A', x or carry); carry = False
        if carry: N.push('A', 1)
        N.push('D', 0); N.push('D', 0)
        while S['A']: N.push('C', N.pop('A'))
        assert sum(int(c[0]) << i for i, c in enumerate(reversed(S['C']))) == t
        down, more, d = True, True, 0
        while more:                                             # one cell of L and of R, then D := D + 1 until it overflows
            N.push('U', N.pop('L')); N.push('V', N.pop('R')); d += 1; sweep()
            while S['D'] and S['D'][-1][0]: N.pop('D'); N.push('E', 0)
            more = bool(S['D'])
            if more: N.pop('D'); N.push('D', 1)
            while S['E']:
                N.pop('E')
                if more: N.push('D', 0)
        assert d == 4*(t & -t)
        while S['U']: N.push('L', N.pop('U')); N.push('R', N.pop('V')); sweep()
        while S['A']: N.push('C', N.pop('A'))
    return N
moves = {'random': lambda t, r: r.random() < .5, 'to and fro': lambda t, r: t % 2, 'right': lambda t, r: True, 'blocks of 37': lambda t, r: t//37 % 2, 'parity of t': lambda t, r: bin(t).count('1') % 2}
for T in (10**2, 10**3, 10**4, 10**5):
    for name, f in moves.items():
        N = run(T, f); print(f"T={T:6} {name:12} links {max(N.links.values())}  as top set {max(N.top.values())}  = {max(N.top.values())/T.bit_length():.1f} log2 T  operations {N.t/T/T.bit_length():.1f} T log2 T   {N.links}", flush=True)
