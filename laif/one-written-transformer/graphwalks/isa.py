"""One-based memory, zero-based pc. All numbers are signed integers."""
from dataclasses import dataclass

B = 1 << 43
RADIX = 1 << 23
MAX_P = 1 << 16  # net.fetch additionally checks the actual second differences
MEM = ("LDA", "STA", "ADD", "SUB")
IMM = ("LDI", "ADI")
JUMP = ("JMP", "JN", "JZ")
OPS = MEM + IMM + JUMP + ("TAX", "TXA", "HLT")


@dataclass(frozen=True)
class Ins:
    op: str
    arg: int = 0
    indexed: bool = False


@dataclass(frozen=True)
class Program:
    code: tuple[Ins, ...]
    output: range = range(0)
    input_limit: int = RADIX

    def __post_init__(self):
        if not 1 <= len(self.code) <= MAX_P:
            raise ValueError("invalid code length")
        for ins in self.code:
            op, k = ins.op, ins.arg
            if (op not in OPS or not isinstance(k, int) or
                    (ins.indexed and op not in MEM) or
                    (op in JUMP and not 0 <= k < len(self.code)) or
                    (op in MEM and abs(k) > RADIX) or abs(k) >= B):
                raise ValueError(ins)


def assemble(source, M):
    """Allocate .var and .out name [size] downwards from M. Use name,X for indexing."""
    if not 1 <= M <= RADIX:
        raise ValueError("invalid memory size")
    free = M
    labels, variables, lines = {}, {}, []
    output = range(0)

    def define(table, name, value):
        if not name.isidentifier() or name in labels or name in variables:
            raise ValueError(name)
        table[name] = value

    for raw in source.splitlines():
        line = raw.partition("#")[0].strip()
        if ":" in line:
            label, line = line.split(":", 1)
            define(labels, label.strip(), len(lines))
        if not line.strip():
            continue
        op, *args = line.split()
        if op in (".var", ".out"):
            name, *sizes = args
            size = int(sizes[0]) if sizes else 1
            if len(sizes) > 1 or not 1 <= size <= free:
                raise ValueError(line)
            free -= size
            define(variables, name, free + 1)
            if op == ".out":
                if output:
                    raise ValueError("duplicate output")
                output = range(free + 1, free + size + 1)
        else:
            lines.append((op.upper(), "".join(args)))

    code = []
    for op, arg in lines:
        idx = arg.upper().endswith(",X")
        if idx:
            arg = arg[:-2]
        if bool(arg) != (op in MEM + IMM + JUMP):
            raise ValueError((op, arg))
        table = labels if op in JUMP else variables
        k = table[arg] if arg in table else int(arg or "0")
        code.append(Ins(op, k, idx))
    return Program(tuple(code), output, free)


@dataclass(frozen=True)
class State:
    mem: tuple[int, ...]  # mem[0] is always 0
    pc: int = 0
    a: int = 0
    x: int = 0
    halted: bool = False

    def readout(self, program):
        return "".join(chr(self.mem[p]) for p in program.output if self.mem[p])


def initial(program, M, text):
    if (not 1 <= M <= RADIX or len(text) > min(M, program.input_limit)
            or (program.output and program.output[-1] > M)
            or not text.isascii() or "\0" in text):
        raise ValueError("invalid input or memory layout")
    return State((0,) + tuple(map(ord, text)) + (0,) * (M - len(text)))


def step(program, state):
    if state.halted:
        return state
    pc, a, x, mem = state.pc, state.a, state.x, state.mem
    ins = program.code[pc]
    op, k = ins.op, ins.arg
    if op in MEM:
        k += x if ins.indexed else 0
        if not 1 <= k < len(mem):
            raise IndexError(k)
    pc += 1
    if op == "LDA":
        a = mem[k]
    elif op == "STA":
        mem = mem[:k] + (a,) + mem[k+1:]
    elif op == "ADD":
        a += mem[k]
    elif op == "SUB":
        a -= mem[k]
    elif op == "LDI":
        a = k
    elif op == "ADI":
        a += k
    elif op == "TAX":
        x = a
    elif op == "TXA":
        a = x
    elif op == "HLT":
        pc -= 1
    elif op == "JMP" or (op == "JN" and a < 0) or (op == "JZ" and a == 0):
        pc = k
    if abs(a) >= B or not 0 <= pc < len(program.code):
        raise OverflowError((a, pc))
    return State(mem, pc, a, x, op == "HLT")
