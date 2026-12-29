"""Independent NumPy reference. Run from a folder with weights.npz.
Default shares identical score rows and zero-input wide MLP results.
--literal tiles all queries and MLP rows, including duplicates (very slow).
--normalize-first forms the probabilities before applying V and O.
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"

import argparse
import csv
import json
import time
import numpy as np


def load(path="weights.npz"):
    with np.load(path, allow_pickle=False) as archive:
        return {key: np.asarray(v, dtype=np.float64) if v.dtype.kind == "f" else v
                for key, v in archive.items()}


def random_weights(seed=73):
    rng = np.random.default_rng(seed)
    def draw(n, m):
        return rng.normal(0, .2, (n, m))
    return dict(token=draw(128, 5), position=draw(7, 5), readout=draw(5, 128),
                alphabet=np.array([""] + list(map(chr, range(1, 128)))),
                layers=1, version=1, limit=6, q_0=draw(5, 2), k_0=draw(5, 2),
                v_0=draw(5, 3), o_0=draw(3, 5), up_0=draw(5, 9), down_0=draw(9, 5))


def embed(w, text):
    if "\0" in text or len(text) > int(w["limit"]):
        raise ValueError("invalid input")
    ids = np.zeros(len(w["position"]), dtype=np.intp)
    ids[1:1+len(text)] = np.frombuffer(text.encode("ascii"), dtype=np.uint8)
    return w["position"] + w["token"][ids]


def attention(h, q, k, v, o, normalize_first, literal):
    # All keys and values participate, even for an all-zero query projection.
    queries = h @ q if literal or np.any(q) else h[:1] @ q
    keys = h @ k
    values = h @ v
    result = np.empty((len(queries), h.shape[1]))
    batch = max(1, 4_000_000 // len(h))
    for j in range(0, len(queries), batch):
        scores = queries[j:j+batch] @ keys.T
        scores -= scores.max(axis=1, keepdims=True)
        np.exp(scores, out=scores)
        total = scores.sum(axis=1, keepdims=True)
        if normalize_first:
            result[j:j+batch] = ((scores / total) @ values) @ o
        elif len(queries) == 1 or not np.any(q):
            result[j:j+batch] = (scores @ values) @ (o / total[0, 0])
        else:
            result[j:j+batch] = ((scores @ values) @ o) / total
    return result


def block(w, state, normalize_first=False, literal=False):
    h = state.copy()
    for i in range(int(w["layers"])):
        suffix = "_" + str(i)
        if "q" + suffix in w:
            h += attention(h, *(w[c+suffix] for c in "qkvo"), normalize_first, literal)
        up, down = w["up"+suffix], w["down"+suffix]
        if not literal and up.shape[1] > 512:
            # For rows zero on the support of up, both products are exactly zero.
            active = np.any(h[:, np.any(up, axis=1)] != 0, axis=1)
            rows = np.flatnonzero(active)
        else:
            rows = None
        batch = max(1, 8_000_000 // up.shape[1])
        for j in range(0, len(h) if rows is None else len(rows), batch):
            index = slice(j, j+batch) if rows is None else rows[j:j+batch]
            hidden = h[index] @ up
            np.maximum(hidden, 0, out=hidden)
            h[index] += hidden @ down
    return h


def decode(w, state):
    tokens = []
    for j in range(0, len(state), 8192):
        tokens.extend((state[j:j+8192] @ w["readout"]).argmax(axis=1))
    return "".join(w["alphabet"][tokens])


def run(w, text, cap=10000, **options):
    h = embed(w, text)
    for count in range(1, cap + 1):
        next_h = block(w, h, **options)
        if np.array_equal(next_h, h):
            return decode(w, next_h), count, True
        h = next_h
    return decode(w, h), cap, False


def dev_reference(w, text, cap=100000):
    """Additional check for long dev prompts only. Certify the action on
    whole intervals by evaluating a dense ReLU network at box corners.
    Specialized to this archive. Never used by block() or run().
    """
    if not __debug__:
        raise RuntimeError("interval checks require assertions")
    h = embed(w, text)
    n = len(h)
    # Memory rows start with identical features except for the unused
    # readout mask, position and a bounded scalar. Check this by reconstruction.
    mask, pos, value = 2, 3, 4
    proto = h[1].copy()
    proto[[pos, value]] = 0
    bound = 2**30
    test = np.tile(proto, (n-1, 1))
    test[:, mask] = h[1:, mask]
    test[:, pos] = np.arange(1, n)
    test[:, value] = h[1:, value]
    assert np.array_equal(test, h[1:]) and np.max(np.abs(test[:, value])) <= bound
    assert all(not a[mask].any() for k, a in w.items() if k.startswith(("v_", "up_")))
    assert not w["up_1"][value].any()
    assert not test[:, w["up_0"].any(axis=1)].any()
    assert not test[:, w["v_1"].any(axis=1)].any()
    # Cache the full attention distributions. All Q and K are identically
    # zero for every possible state. O includes the context length.
    heads = {}
    for i in ("1", "3"):
        q, k, v, o = (w[c+"_"+i] for c in "qkvo")
        assert not q.any() and not k.any()
        s = (h[:1] @ q) @ (h @ k).T
        a = np.exp(s - s.max())
        heads[i] = a, v, o / a.sum()
    def broadcast(i, rows, ids):
        a, v, o = heads[i]
        # All other V projections are proved zero.
        return (a[:, ids] @ (rows @ v)) @ o
    slope = w["up_1"][pos]
    varying = slope != 0
    for count in range(1, cap+1):
        first = h[:1].copy()
        first += np.maximum(first @ w["up_0"], 0) @ w["down_0"]
        delta = broadcast("1", first, [0])
        base = (proto + delta) @ w["up_1"]
        roots = -base[0, varying] / slope[varying]
        assert np.all(roots == np.trunc(roots))
        points = sorted({int(x) for x in roots if 1 <= x < n})
        ids = [0] + points
        # The exact rows at each knot may change. In between, the four
        # corners cover all possible (position, value) pairs by convexity.
        ranges = [(a+1, b-1) for a, b in zip(ids, points+[n]) if a+1 < b]
        corners = np.tile(proto, (4*len(ranges), 1))
        corners[:, pos] = np.repeat(ranges, 2)
        corners[:, value] = [-bound, bound] * (2*len(ranges))
        m = len(ids)
        rows = np.vstack((first, h[points], corners)) + delta
        for i in ("1", "2", "3"):
            if i == "3":
                assert not (rows[m:] @ w["v_3"]).any()
                rows += broadcast("3", rows[:m], ids)
            z = rows @ w["up_"+i]
            boxes = z[m:].reshape(len(ranges), 4, -1)
            # No ReLU changes branch inside a box. Its output remains affine.
            assert not ((boxes.min(1) < 0) & (boxes.max(1) > 0)).any()
            rows += np.maximum(z, 0) @ w["down_"+i]
        assert np.array_equal(rows[m:], corners)
        fixed = np.array_equal(rows[:m], h[ids])
        assert np.max(np.abs(rows[1:m, value]), initial=0) <= bound
        check = h[points]
        check[:, value] = rows[1:m, value]
        assert np.array_equal(check, rows[1:m])
        h[ids] = rows[:m]
        if fixed:
            return decode(w, h), count, True
    return decode(w, h), cap, False


examples = ["not False is", "C ( [", "SG", "Solve Tower of Hanoi with 1 disks. Move all disks from peg 0 to peg 2.",
            "minimum: key: [2 1]", "D\np cnf 1 1\n1 0\n"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--literal", action="store_true")
    parser.add_argument("--normalize-first", action="store_true")
    parser.add_argument("--random", action="store_true")
    parser.add_argument("--dev", action="store_true", help="run the first example of each dev set with the extra interval checks")
    parser.add_argument("--cap", type=int, default=None)
    parser.add_argument("texts", nargs="*")
    args = parser.parse_args()
    w = random_weights() if args.random else load()
    texts = args.texts or ([] if args.dev else ["sample"] if args.random else examples.copy())
    for prompt in texts:
        start = time.monotonic()
        result = run(w, prompt, args.cap if args.cap is not None else (12 if args.random else 10000), normalize_first=args.normalize_first, literal=args.literal)
        print(repr(prompt[:72]), repr(result), round(time.monotonic()-start, 3), flush=True)
    if args.dev:
        if args.random or args.literal or args.normalize_first:
            parser.error("--dev uses the separate interval evaluator on weights.npz")
        with open("dev/maze_test.csv") as f:
            s = next(csv.DictReader(f))["question"]
        dev = {"maze": "\n".join(s[i:i+30] for i in range(0, len(s), 30))}
        for name, key in [("planbench", "query"), ("satlib", "prompt")]:
            with open("dev/"+name+".jsonl") as f:
                dev[name] = json.loads(next(f))[key]
        for name, prompt in dev.items():
            result = dev_reference(w, prompt, args.cap if args.cap is not None else 100000)
            print(name, repr(result), flush=True)
