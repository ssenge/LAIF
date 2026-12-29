"""Run a network on the test items of the benchmarks other than CLRS-Text, and on the Hanoi examples. Only the weight file is used to answer.
Usage: run_bench.py <task> <weights.npz> <data folder> <out folder> [processes] [start stop]. Prints totals only."""
import csv, gzip, hashlib, json, os, re, sys, time
from multiprocessing import Pool
from fwd import Runner
CAP = 2_000_000_000     # loops; an item that does not stop counts as wrong
rows9 = lambda s, n: '\n'.join(s[i:i + n] for i in range(0, len(s), n))
exact = lambda want: lambda got: got.strip() == want.strip()

def sudoku(d):
    for r in csv.DictReader(open(d + '/sudoku_test.csv')): yield 'Solve this Sudoku:\n' + rows9(r['question'].replace('.', '0'), 9), ('exact', rows9(r['answer'], 9))
def maze(d):
    for r in csv.DictReader(open(d + '/maze_test.csv')): yield rows9(r['question'], 30), ('exact', rows9(r['answer'], 30))
def satlib(d):
    for l in open(d + '/satlib.jsonl'): r = json.loads(l); yield r['prompt'], ('sat', [r['label'], r['n_vars'], r['clauses'], r['set']])
def planbench(d):
    for l in open(d + '/planbench.jsonl'): r = json.loads(l); yield r['query'], ('plan', [r['domain'], r['query']])
def hanoi(d):
    for n in range(7, 15): yield f'Solve Tower of Hanoi with {n} disks. Move all disks from peg 0 to peg 2.', ('hanoi', n)
def _bbh(d, name):
    for r in json.load(open(f'{d}/{name}.json'))['examples']: yield r['input'], ('exact', r['target'])
def boolean_expressions(d): return _bbh(d, 'boolean_expressions')
def dyck_languages(d): return _bbh(d, 'dyck_languages')
def _bbeh(d, name):
    mini = {r['input'] for r in json.load(open(d + '/bbeh_mini.json'))['examples']}
    rows = [r for r in json.load(open(f'{d}/bbeh_{name}.json'))['examples'] if r['input'] not in mini]
    assert len(rows) == 180, len(rows)
    for r in rows: yield r['input'], ('exact', r['target'])
def web_of_lies(d): return _bbeh(d, 'web_of_lies')
def shuffled_objects(d): return _bbeh(d, 'shuffled_objects')
def _graph(d, kind):
    import pyarrow.parquet as pq
    for b in pq.ParquetFile(d + '/graphwalks_256k_to_1mil.parquet').iter_batches(4):
        for r in b.to_pylist():
            if r['problem_type'] == kind: yield r['prompt'], ('nodes', list(r['answer_nodes'] if 'answer_nodes' in r else r['answer']))
def graphwalks_bfs(d): return _graph(d, 'bfs')
def graphwalks_parents(d): return _graph(d, 'parents')

def grade(kind, g, got):
    if kind == 'exact': return got.strip() == g.strip()
    if kind == 'sat':
        lab, n, cl, _ = g
        if lab == 'UNSAT': return got == 'UNSAT'
        if not re.fullmatch(r'SAT( -?\d+)+', got): return False
        v = list(map(int, got.split()[1:])); s = set(v)
        return [abs(x) for x in v] == list(range(1, n + 1)) and all(s & set(c) for c in cl)
    if kind == 'plan':
        from validate import replay
        try: replay(g[0], g[1], got); return True
        except (AssertionError, ValueError, KeyError, IndexError, TypeError): return False
    if kind == 'hanoi':
        m = json.loads(got); p = [list(range(g, 0, -1)), [], []]
        for x, a, b in m:
            if not p[a] or p[a].pop() != x or (p[b] and p[b][-1] < x): return False
            p[b].append(x)
        return len(p[2]) == g and len(m) == 2 ** g - 1
    if kind == 'nodes':
        m = re.search(r'\[.*\]', got.split('\n')[-1])
        if 'Final Answer:' not in got.split('\n')[-1] or not m: return False
        return {x.strip() for x in m.group(0).strip('[]').split(',') if x.strip()} == set(g)
    raise ValueError(kind)

def init(w):
    global R
    R = Runner(w)
def one(job):
    q, (kind, g) = job; h = hashlib.sha256(q.encode()).hexdigest()[:16]
    tag = g[3] if kind == 'sat' else g[0] if kind == 'plan' else g if kind == 'hanoi' else ''
    try:
        r = next(iter(R.batch([q], max_loops=CAP, threads=1)))
        return bool(r.stopped and grade(kind, g, r.text)), r.loops, tag, h, r.text
    except Exception as e: return False, -1, tag, h, f'{type(e).__name__}: {e}'
if __name__ == '__main__':
    task, w, d, out = sys.argv[1:5]; procs = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    a, b = map(int, sys.argv[6:8]) if len(sys.argv) > 7 else (0, 10 ** 9)
    os.makedirs(out, exist_ok=True); name = f'{out}/{task}' + (f'_{a}_{b}' if len(sys.argv) > 7 else ''); assert not os.path.exists(name + '.json'), 'already run'
    t0 = time.time(); per = {}; loops = []; c = n = 0
    jobs = (x for i, x in enumerate(globals()[task](d)) if a <= i < b)
    with Pool(procs, init, (w,)) as P, gzip.open(name + '.jsonl.gz', 'wt') as f:
        for i, (ok, l, tag, h, text) in enumerate(P.imap(one, jobs, 1)):
            c += ok; n += 1; loops.append(l); s = per.setdefault(str(tag), [0, 0]); s[0] += ok; s[1] += 1
            f.write(json.dumps([a + i, ok, l, tag, h, text]) + '\n')
            if n % 5000 == 0: print(task, c, n, f'{time.time() - t0:.0f} s', flush=True)
    loops.sort(); res = dict(task=task, correct=c, items=n, parts=per, loops_median=loops[n // 2], loops_max=loops[-1], seconds=round(time.time() - t0),
        weights=hashlib.sha256(open(w, 'rb').read()).hexdigest())
    json.dump(res, open(name + '.json', 'w'), indent=1); print(json.dumps(res))
