"""Splits public benchmark files into dev (free to read) and closed (test, never read during development). Prints counts only."""
import csv, json, random, tarfile, io, pyarrow.parquet as pq
from collections import Counter
D, C = 'dev/', 'closed/'
def dump(p, rows):
    with open(p, 'w') as f:
        for r in rows: f.write(json.dumps(r) + '\n')
    print(p, len(rows))
PROMPT = open('satprompt.txt').read()
dev, test = [], []
for s, lab in (('uf20-91', 'SAT'), ('uf50-218', 'SAT'), ('uuf50-218', 'UNSAT')):
    rows = []
    with tarfile.open(f'dl/satlib/{s}.tar.gz') as t:
        for m in sorted((m for m in t if m.name.endswith('.cnf')), key=lambda m: m.name):
            L = t.extractfile(m).read().decode().split('\n'); toks = []; V = K = 0
            for l in L:
                if l.startswith('c'): continue
                if l.startswith('p'): V, K = map(int, l.split()[2:4]); continue
                if l.startswith('%'): break
                toks += map(int, l.split())
            cl, cur = [], []
            for x in toks:
                if x: cur.append(x)
                else: cl.append(cur); cur = []
            assert len(cl) == K and all(len(c) == 3 for c in cl), m.name
            rows.append(dict(id=m.name.split('/')[-1], set=s, label=lab, clauses=cl, n_vars=V,
                prompt=PROMPT + f'p cnf {V} {K}\n' + '\n'.join(' '.join(map(str, c)) + ' 0' for c in cl)))
    assert len(rows) == 1000
    random.Random(2026).shuffle(rows); dev += rows[:100]; test += rows[100:]
dump(D + 'satlib.jsonl', dev); dump(C + 'satlib.jsonl', test)
rows = pq.read_table('dl/planbench/t1.parquet').to_pylist(); print(list(rows[0])); print(Counter(r['domain'] for r in rows))
ids = {}
dev, test = [], []
for dom in sorted({r['domain'] for r in rows}):
    R = [r for r in rows if r['domain'] == dom]
    if dom in ('blocksworld', 'mystery_blocksworld'):
        ids.setdefault('b', set(random.Random(2026).sample(sorted(r['instance_id'] for r in R), 100))); S = ids['b']
    elif dom == 'logistics': S = set(random.Random(2026).sample(sorted(r['instance_id'] for r in R), 85))
    else: continue
    dev += [r for r in R if r['instance_id'] in S]; test += [r for r in R if r['instance_id'] not in S]
dump(D + 'planbench.jsonl', dev); dump(C + 'planbench.jsonl', test); print(Counter(r['domain'] for r in test))
rows = list(csv.DictReader(open('dl/maze/train.csv'))); dump(D + 'maze.jsonl', rows)
L = open('dl/sudoku/train_head.csv').read().split('\n')[:-1]; dump(D + 'sudoku.jsonl', list(csv.DictReader(L))[:5000])
ex = json.load(open('dl/bbeh/mini.json'))['examples']
dump(D + 'web_of_lies.jsonl', [e for e in ex if 'truth' in e['input'] and 'lies' in e['input']]); dump(D + 'shuffled_objects.jsonl', [e for e in ex if 'swap' in e['input'].lower()])
