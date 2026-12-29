"""Single run of the network on the official CLRS-Text test set (smcleish/CLRS-Text-test, five splits).
Only weights.npz is used to answer: embed the text, repeat the block until the hidden state no longer changes, read out.
Usage: run_test.py <folder with parquet files> <out folder> [processes]. Prints totals only."""
import collections, glob, gzip, hashlib, json, os, sys, time
from multiprocessing import Pool
import pyarrow.parquet as pq
from fwd import Runner
CAP = 20_000_000          # loops; an item that does not stop counts as wrong
final = lambda s: s.rstrip('\n').rsplit(' | ', 1)[-1]
def init():
    global R
    R = Runner('weights.npz')
def one(job):
    q, a, name, n = job
    try:
        r = next(iter(R.batch([q], max_loops=CAP, threads=1)))
        return name, n, r.text == final(a) and r.stopped, r.loops, r.text, hashlib.sha256(q.encode()).hexdigest()[:16]
    except Exception as e:      # too long, not ASCII, ...: counts as wrong
        return name, n, False, -1, f'{type(e).__name__}: {e}', hashlib.sha256(q.encode()).hexdigest()[:16]
def main(src, out, procs):
    os.makedirs(out, exist_ok=False); t0 = time.time(); total = collections.defaultdict(lambda: [0, 0])
    print('weights sha256', hashlib.sha256(open('weights.npz', 'rb').read()).hexdigest(), flush=True)
    for f in sorted(glob.glob(src + '/*.parquet')):
        t = pq.read_table(f, columns=['question', 'answer', 'algo_name', 'length']).to_pylist()
        split = os.path.basename(f).split('-')[0]
        per = collections.defaultdict(lambda: [0, 0, []]); size = collections.defaultdict(lambda: [0, 0])
        with Pool(procs, init) as P, gzip.open(f'{out}/{split}.jsonl.gz', 'wt') as g:
            for i, (name, n, ok, loops, text, h) in enumerate(P.imap(one, ((r['question'], r['answer'], r['algo_name'], r['length']) for r in t), 64)):
                per[name][0] += ok; per[name][1] += 1; per[name][2].append(loops); size[f'{name} {n}'][0] += ok; size[f'{name} {n}'][1] += 1
                g.write(json.dumps([i, name, n, bool(ok), loops, h, text]) + '\n')
        for k, v in per.items():
            total[k][0] += v[0]; total[k][1] += v[1]; v[2].sort(); v[2] = [v[2][len(v[2]) // 2], v[2][-1]]
        json.dump(dict(split=split, items=len(t), tasks=per, sizes=size), open(f'{out}/{split}.json', 'w'), indent=0)
        print(split, len(t), sum(v[0] for v in per.values()), f'{time.time() - t0:.0f} s', flush=True)
    for k in sorted(total): print(k, *total[k], f'{100 * total[k][0] / total[k][1]:.4f}')
    c, n = map(sum, zip(*total.values())); print('all', c, n, f'{100 * c / n:.4f}', 'mean over tasks', f'{100 * sum(a / b for a, b in total.values()) / len(total):.4f}')
if __name__ == '__main__': main(sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 4)
