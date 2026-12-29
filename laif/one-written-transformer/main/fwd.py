"""Load weights once, then stream ordered results from a pool of native calls."""
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
import operator
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np


@lru_cache(maxsize=1)
def _library():
    source = Path(__file__).with_suffix(".c")
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "fwd.so")
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O3",
                        "-ffp-contract=off", "-fno-fast-math", "-fPIC",
                        "-dynamiclib" if sys.platform == "darwin" else "-shared",
                        str(source), "-lm", "-o", path], check=True)
        lib = ct.CDLL(path)
    lib.forward.argtypes = [ct.c_void_p, ct.c_int, ct.c_int, ct.c_int,
                            ct.c_void_p, ct.c_int64, ct.c_int, ct.c_void_p,
                            ct.c_void_p]
    lib.forward.restype = ct.c_int64
    lib.decode.argtypes = [ct.c_void_p, ct.c_int, ct.c_int, ct.c_void_p,
                           ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_int]
    lib.decode.restype = ct.c_int
    return lib


class _Layer(ct.Structure):
    _fields_ = ([(s, ct.c_int) for s in "width keys values shared used group axis".split()]
                + [(s, ct.c_void_p) for s in
                   "up down q k v o inputs offsets indices weights levels prefix".split()]
                + [("mass", ct.c_double)])


def _integer(a):
    return np.all(np.abs(a) < 2**53) and np.all(a == np.trunc(a))


def _prefix(layer, up, down, ptr):
    """Find a monotone run of columns differing in just one coefficient."""
    if layer.width < 32:
        return
    diff = np.flatnonzero(up[:, 0] != up[:, 1])
    if len(diff) != 1:
        return
    axis = int(diff[0])
    levels = up[axis]
    different = up != up[:, :1]
    different[axis] = False
    end = np.flatnonzero(different.any(axis=0) | np.r_[False, np.diff(levels) > 0])
    m = int(end[0]) if end.size else len(levels)
    if m < 32:
        return
    # Exact Python integer guard before either floating-point cumsum.
    mass = sum(map(int, np.abs(down[:m]).max(axis=1)))
    if mass * max(1, int(np.abs(levels[:m]).max())) >= 2**53:
        return
    prefix = np.stack((down[:m], levels[:m, None] * down[:m]), axis=1)
    layer.prefix = ptr(prefix.cumsum(axis=0))
    layer.levels = ptr(levels[:m])
    layer.group, layer.axis, layer.mass = m, axis, mass


@dataclass
class Result:
    text: str
    loops: int
    stopped: bool
    fast_loops: int
    hidden: np.ndarray | None = None
    trace: np.ndarray | None = None


class Runner:
    """A weight-only plan. Optional text settings are supplied by the caller."""

    def __init__(self, path, *, limit=None, alphabet=None):
        self.lib = _library()
        self._arrays = []

        def ptr(a):
            a = np.require(a, requirements=["C", "A"])
            self._arrays.append(a)
            return a.ctypes.data

        with np.load(path, allow_pickle=False) as z:
            def matrix(name, rows=None, cols=None):
                a = np.ascontiguousarray(z[name], dtype=np.float64)
                if (a.ndim != 2 or (rows is not None and rows != len(a))
                        or (cols is not None and cols != a.shape[1])
                        or a.size >= 2**30):
                    raise ValueError(f"invalid shape for {name}")
                return a

            self.position = matrix("position")
            n, d = self.position.shape
            self.token = matrix("token", cols=d)
            self.readout = matrix("readout", rows=d)
            if not (n and d and len(self.token) and self.readout.shape[1]):
                raise ValueError("empty embedding or readout")
            self.limit = n - 1 if limit is None else min(n - 1, limit)
            if alphabet is None:
                alphabet = ("",) + tuple(map(chr, range(1, self.readout.shape[1])))
            self.alphabet = tuple(alphabet)
            if len(self.alphabet) != self.readout.shape[1]:
                raise ValueError("wrong alphabet size")
            count = sum(key.startswith("up_") for key in z.files)
            self.layers = (_Layer * count)()
            self.exact = d <= 64
            for i, layer in enumerate(self.layers):
                up = matrix(f"up_{i}", d)
                layer.width = up.shape[1]
                down = matrix(f"down_{i}", layer.width, d)
                layer.up, layer.down = ptr(up), ptr(down)
                self.exact &= bool(_integer(up) and _integer(down))
                if self.exact:
                    _prefix(layer, up, down, ptr)
                inputs = np.flatnonzero(up.any(axis=1)).astype(np.int32)
                layer.used, layer.inputs = len(inputs), ptr(inputs)
                # CSR of alternating input and output vectors per neuron.
                pairs = np.stack((up.T, down), axis=1).reshape(-1, d)
                if any(f"{name}_{i}" in z for name in "qkvo"):
                    q = matrix(f"q_{i}", d)
                    layer.keys = q.shape[1]
                    k = matrix(f"k_{i}", d, layer.keys)
                    v = matrix(f"v_{i}", d)
                    layer.values = v.shape[1]
                    o = matrix(f"o_{i}", layer.values, d)
                    layer.shared = 0 if q.any() else (1 if k.any() else 2)
                    layer.q, layer.k, layer.v, layer.o = map(ptr, (q, k, v, o))
                    self.exact &= bool(layer.shared and not k.any() and
                                       _integer(v) and _integer(o / n))
                    if layer.shared == 2:
                        pairs = np.vstack((pairs, np.stack((v.T, o / n), axis=1)
                                           .reshape(-1, d)))
                if len(pairs) * d >= 2**31:
                    raise ValueError("sparse index overflow")
                r, c = np.nonzero(pairs)
                layer.offsets = ptr(np.r_[0, np.bincount(r, minlength=len(pairs))
                                          .cumsum()].astype(np.int32))
                layer.indices = ptr(c.astype(np.int32))
                layer.weights = ptr(pairs[r, c])
        self.cols = np.flatnonzero(self.readout.any(axis=1)).astype(np.int32)
        self.shape = n, d

    def run(self, text, max_loops=1_000_000, *, mode="fast", hidden=False, trace=False):
        """trace includes the embedding. The confirming unchanged loop is counted."""
        steps = operator.index(max_loops)
        if not 0 <= steps < 2**63 or mode not in ("fast", "sparse"):
            raise ValueError("invalid loop limit or mode")
        n, d = self.shape
        if len(text) > self.limit or "\0" in text or not text.isascii():
            raise ValueError("invalid input")
        ids = np.zeros(n, dtype=np.uint8)
        ids[1:1+len(text)] = np.frombuffer(text.encode("ascii"), dtype=np.uint8)
        if int(ids.max()) >= len(self.token):
            raise ValueError("missing token")
        h = np.ascontiguousarray(self.position + self.token[ids])
        history = np.empty((steps + 1, n, d)) if trace else None
        stats = (ct.c_int64 * 2)()
        done = self.lib.forward(self.layers, len(self.layers), n, d, h.ctypes.data,
                                steps, mode == "fast" and self.exact,
                                history.ctypes.data if trace else None, stats)
        if done < 0:
            raise MemoryError("forward workspace")
        winners = np.empty(n, dtype=np.int32)
        if not self.lib.decode(h.ctypes.data, n, d, self.readout.ctypes.data,
                               len(self.alphabet), winners.ctypes.data,
                               self.cols.ctypes.data, len(self.cols)):
            raise MemoryError("readout workspace")
        output = "".join(map(self.alphabet.__getitem__, winners))
        return Result(output, done, bool(stats[0]), stats[1], h if hidden else None,
                      history[:done+1] if trace else None)

    def batch(self, texts, max_loops=1_000_000, *, threads=1, **options):
        """Yield results in input order with bounded lookahead. ctypes releases the GIL."""
        if threads < 1:
            raise ValueError("expected a positive thread count")
        if threads == 1:
            for text in texts:
                yield self.run(text, max_loops, **options)
            return
        with ThreadPoolExecutor(max_workers=threads) as pool:
            pending = deque()
            for text in texts:
                pending.append(pool.submit(self.run, text, max_loops, **options))
                if len(pending) >= 2 * threads:
                    yield pending.popleft().result()
            while pending:
                yield pending.popleft().result()
