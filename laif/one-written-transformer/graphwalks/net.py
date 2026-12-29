"""Compile a Program to dense weights. Only the compiler and encode know the ISA."""
from dataclasses import dataclass
import numpy as np
from isa import B, RADIX, MEM, IMM, initial

# Generic forward. All matrices act on row vectors.
@dataclass
class Head:
    q: np.ndarray
    k: np.ndarray
    v: np.ndarray
    o: np.ndarray

    def __call__(self, h):
        # A zero query projection shares one score row across all queries.
        q = h @ self.q if self.q.any() else h[:1] @ self.q
        scores = q @ (h @ self.k).T
        weights = np.exp(scores - scores.max(axis=1, keepdims=True))
        denom = weights.sum(axis=1, keepdims=True)
        numerator = weights @ (h @ self.v)
        # Associate the softmax denominator with the output projection.
        if len(q) == 1:
            return numerator @ (self.o / denom)
        return (numerator @ self.o) / denom


@dataclass
class Layer:
    head: Head | None
    up: np.ndarray
    down: np.ndarray

    def __call__(self, h):
        if self.head is not None:
            h = h + self.head(h)
        # A bias-free MLP has zero update on a row whose inputs are
        # zero in every coordinate used by up. Avoid wide zero products.
        if self.up.shape[1] > 4 * h.shape[1]:
            cols = np.flatnonzero(self.up.any(axis=1))
            rows = np.flatnonzero(h[:, cols].any(axis=1))
            result = h.copy()
            result[rows] += np.maximum(h[rows] @ self.up, 0) @ self.down
            return result
        return h + np.maximum(h @ self.up, 0) @ self.down


@dataclass
class Net:
    token: np.ndarray
    position: np.ndarray
    layers: tuple[Layer, ...]
    readout: np.ndarray
    alphabet: tuple[str, ...]
    limit: int

    def embed(self, text):
        if len(text) > self.limit or "\0" in text:
            raise ValueError("invalid input")
        ids = np.zeros(len(self.position), dtype=int)
        ids[1:1+len(text)] = list(text.encode("ascii"))
        return self.position + self.token[ids]

    def block(self, h):
        for layer in self.layers:
            h = layer(h)
        return h

    def decode(self, h):
        return "".join(self.alphabet[i] for i in (h @ self.readout).argmax(axis=1))


def run(net, text, loops):
    h = net.embed(text)
    for _ in range(loops):
        h = net.block(h)
    return net.decode(h)


# Compiler. The constant coordinate implements biases.
names = """one cpu mask p v pc a x halt
           base idx store lo hi reset tax txa sub jn jz neg zero
           data""".split()
D = len(names)


def vec(**values):
    w = np.zeros(D)
    for name, value in values.items():
        w[names.index(name)] = value
    return w


def encode(state):
    """Dynamic coordinates only. Add net.position for the full state."""
    h = np.zeros((len(state.mem), D))
    h[0] = vec(pc=state.pc, a=state.a, x=state.x, halt=state.halted)
    h[:, names.index("v")] = state.mem
    return h


class MLP:
    def __init__(self):
        self.rows = []

    def add(self, source, target):
        self.rows.append((source, target))

    def pair(self, source, target, bias=0):
        # R(x+b) - R(-x+b)
        self.add(source + bias, target)
        self.add(-source + bias, -target)

    def gate(self, source, target, flag):
        self.pair(source, target, B * (flag - vec(one=1)))

    def clear(self, positive="", signed=""):
        for key in positive.split():
            e = vec(**{key: 1})
            self.add(e, -e)
        for key in signed.split():
            e = vec(**{key: 1})
            self.pair(e, -e)

    def layer(self, n=None, projections=()):
        head = None
        if projections:
            inputs, outputs = map(np.array, zip(*projections))
            head = Head(np.zeros((D, 1)), np.zeros((D, 1)), inputs.T, n * outputs)
        up, down = map(np.array, zip(*self.rows))
        return Layer(head, up.T, down)


def fields(i, ins):
    op, k = ins.op, ins.arg
    hi, lo = divmod(k, RADIX) if op in IMM else (0, 0)
    return vec(pc=0 if op == "HLT" else k-i if op == "JMP" else 1,
               halt=op == "HLT", base=k if op in MEM else 0,
               idx=ins.indexed, store=-(op == "STA"), lo=lo, hi=hi,
               reset=op in ("LDI", "LDA", "TXA"), tax=op == "TAX",
               txa=op == "TXA", sub=op == "SUB",
               jn=k-i-1 if op == "JN" else 0, jz=k-i-1 if op == "JZ" else 0)


def fetch(code):
    f = MLP()
    prev = older = vec()
    for i, ins in enumerate(code):
        y = fields(i, ins)
        f.add(vec(pc=1, cpu=1-i, halt=-len(code)), y - 2*prev + older)
        older, prev = prev, y
    # Certify the full and prefix fetch sums for the actual program.
    mass = sum(int(np.abs(down).max()) for _, down in f.rows)
    if 3 * len(code) * mass + 8 * B >= 1 << 53:
        raise ValueError("fetch absolute-sum bound exceeded")
    # Tests on the old accumulator, zero on memory rows.
    f.add(vec(a=-1, cpu=1), vec(zero=1))
    f.add(vec(a=-1), vec(zero=-2, neg=1))
    f.add(vec(a=-1, cpu=-1), vec(zero=1, neg=-1))
    return f.layer()


def prepare(n):
    f = MLP()
    # Branch corrections, immediate addition and register transfers.
    f.gate(vec(jn=1), vec(pc=1), vec(neg=1))
    f.gate(vec(jz=1), vec(pc=1), vec(zero=1))
    f.pair(vec(hi=1), vec(hi=-1, a=RADIX))
    f.add(vec(lo=1), vec(lo=-1, a=1))
    f.gate(vec(a=1), vec(a=-1), vec(reset=1))
    f.pair(vec(a=1, x=-1), vec(x=1), vec(tax=2*B, one=-2*B))
    f.gate(vec(x=1), vec(a=1), vec(txa=1))
    f.clear("reset tax txa neg zero", "base idx jn jz")
    # Reuse neg for hit. At most one candidate address can be active.
    for z in (vec(base=1, p=1), vec(idx=1, one=2*B, p=1)):
        f.add(z + vec(one=1), vec(neg=1))
        f.add(z, vec(neg=-2))
        f.add(z - vec(one=1), vec(neg=1))
    return f.layer(n, [
        (vec(base=-1, idx=2*B), vec(base=1)),
        (vec(base=-1, x=-1, idx=-2*B), vec(idx=1)),
        (vec(a=1), vec(data=1)),
        (vec(store=-1), vec(store=1)),
    ])


def select():
    f = MLP()
    # Reuse zero for the local contribution to a read.
    f.gate(vec(v=1), vec(zero=1), vec(neg=1, store=-1))
    f.pair(vec(data=1, v=-1), vec(v=1), vec(neg=2*B, store=2*B, one=-4*B))
    f.clear("neg store", "data")
    return f.layer()


def finish(n):
    f = MLP()
    # Reuse base for the sum.
    f.gate(vec(base=1), vec(a=1), vec(cpu=1))
    f.gate(vec(base=1), vec(a=-2), vec(sub=1))
    f.clear("sub", "base zero")
    return f.layer(n, [(vec(zero=1), vec(base=1))])


def build(program, M):
    initial(program, M, "")  # validate layout
    n = M + 1
    pos = np.zeros((n, D))
    pos[:] = vec(one=1, mask=1)
    pos[0] += vec(cpu=1, p=-1)
    pos[1:, names.index("p")] = np.arange(1, n)
    pos[program.output.start:program.output.stop:program.output.step, names.index("mask")] = 0
    tokens = np.array([vec(v=k) for k in range(128)])
    logits = np.array([vec(mask=1 << 52) if k == 0 else vec(v=2*k, one=-k*k)
                       for k in range(128)]).T
    return Net(tokens, pos, (fetch(program.code), prepare(n), select(), finish(n)),
               logits, ("",) + tuple(map(chr, range(1, 128))), min(program.input_limit, M))
