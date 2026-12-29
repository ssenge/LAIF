"""Second, stricter grading from the saved raw outputs. regrade.py <results folder> <data folder> <task> [<task> ...]. Every item must occur exactly once,
its prompt hash must match, no stripping of outputs."""
import glob, gzip, hashlib, json, re, sys, collections
import run_bench as rb
from validate import replay
assert __debug__
res, data = sys.argv[1:3]; H = lambda q: hashlib.sha256(q.encode()).hexdigest()[:16]
def strict(kind, g, t):
    if kind == 'exact': return t == g
    if kind == 'sat':
        if t == 'UNSAT': return g[0] == 'UNSAT'
        if not re.fullmatch(r'SAT( -?[1-9]\d*)+', t): return False
        v = list(map(int, t.split()[1:])); return list(map(abs, v)) == list(range(1, g[1] + 1)) and all(set(c) & set(v) for c in g[2])
    if kind == 'plan':
        try: replay(g[0], g[1], t); return True
        except (AssertionError, ValueError, KeyError, IndexError, TypeError): return False
    if kind == 'hanoi':
        if not re.fullmatch(r'\[(\[\d+, [012], [012]\](, )?)+\]', t): return False
        p = [list(range(g, 0, -1)), [], []]; m = json.loads(t)
        for x, a, b in m:
            if not p[a] or p[a].pop() != x or (p[b] and p[b][-1] < x): return False
            p[b].append(x)
        return len(p[2]) == g and len(m) == 2 ** g - 1
    if kind == 'nodes':
        if not re.fullmatch(r'Final Answer: \[([0-9a-f]{10}(, [0-9a-f]{10})*)?\]', t): return False
        v = re.findall(r'[0-9a-f]{10}', t); return len(v) == len(set(v)) and set(v) == set(g)
for task in sys.argv[3:]:
    rows = {}
    for f in glob.glob(f'{res}/*/{task}.jsonl.gz') + glob.glob(f'{res}/*/{task}_[0-9]*_[0-9]*.jsonl.gz'):
        for l in gzip.open(f, 'rt'):
            r = json.loads(l); assert r[0] not in rows, 'twice'; rows[r[0]] = r
    c = collections.Counter(); bad = []
    for i, (q, (kind, g)) in enumerate(rb.__dict__[task](data)):
        r = rows.pop(i); assert r[4] == H(q); ok = strict(kind, g, r[5]); c[str(r[3]), ok] += 1
        if not ok or ok != r[1]: bad.append((i, r[1], ok, r[5][:80]))
    assert not rows, 'extra items'; print(task, dict(c), 'wrong or graded differently:', len(bad), bad[:5])
