"""Link the ten programs in ../programs and write the network weights.npz. Run in this folder: python link.py"""

import ast
from collections import Counter
import hashlib
from pathlib import Path

import comp
import export
import isa
import net

PROGRAMS = Path(__file__).parent / "../programs"
TASKS = (
    "sudoku",
    "maze",
    "satlib",
    "hanoi",
    "boolean_expressions",
    "dyck_languages",
    "web_of_lies",
    "shuffled_objects",
    "planbench",
)
# Largest input in characters.
LIMITS = {k: 7000 for k in TASKS} | dict(maze=16512, satlib=126000, shuffled_objects=32768, clrs=24576)
WEIGHTS = "weights.npz"

# Among valid prompts, only maze and the two Solve tasks can start
# with S. Maze has no lowercase o. CLRS names are lowercase and none
# starts with "no".
DISPATCH = """
if text[0]=='S' and text[1]=='o':
    if text[6]=='T':
        jump(hanoi__main)
    jump(sudoku__main)
if text[0]==' ' or text[0]=='#' or text[0]=='S' or text[0]=='G':
    jump(maze__main)
if text[0]=='I':
    if text[1]=='n':
        jump(web_of_lies__main)
    jump(planbench__main)
if text[0]=='D':
    jump(satlib__main)
if text[0]=='C':
    jump(dyck_languages__main)
if text[0]=='A':
    jump(shuffled_objects__main)
if text[0]=='(' or text[0]=='T' or text[0]=='F' or (text[0]=='n' and text[1]=='o'):
    jump(boolean_expressions__main)
jump(clrs__main)
"""

# Globals used by the shared functions are their calling convention.
SCAN = """
def lib__decimal():
    lib__num=0
    while text[lib__p]>=48 and text[lib__p]<=57:
        lib__two=lib__num+lib__num
        lib__four=lib__two+lib__two
        lib__num=lib__four+lib__four+lib__two+text[lib__p]-48
        lib__p=lib__p+1
"""
SHARE = {
    "satlib": dict(p="p", num="num", twice="two", four="four"),
    "shuffled_objects": dict(p="p", k="num", two="two", four="four"),
    "hanoi": dict(o="dest"),
    "web_of_lies": dict(o="dest"),
    "clrs": dict(dest="dest", comma="comma"),
}


def parse(s):
    return ast.parse(s).body


def normalized(body):
    return ast.dump(ast.Module(body=body, type_ignores=[]))


class Namespace(ast.NodeTransformer):
    def __init__(self, module):
        self.module = module

    def qualify(self, name):
        if name in ("text", "out", "array", "alias", "jump", "halt"):
            return name
        shared = SHARE.get(self.module, {})
        if name in shared:
            return "lib__" + shared[name]
        return self.module + "__" + name

    def visit_Name(self, node):
        node.id = self.qualify(node.id)
        return node

    def visit_FunctionDef(self, node):
        node.name = self.qualify(node.name)
        self.generic_visit(node)
        if node.name in ("satlib__number", "shuffled_objects__number"):
            decimal = parse(SCAN)[0].body
            assert normalized(node.body[-2:]) == normalized(decimal)
            node.body[-2:] = parse("lib__decimal()")
        return node

    def visit_If(self, node):
        self.generic_visit(node)
        if self.module in ("hanoi", "web_of_lies"):
            comma = parse(
                "out[lib__dest]=','\nout[lib__dest+1]=32\nlib__dest=lib__dest+2"
            )
            if normalized(node.body) == normalized(comma):
                node.body = parse("lib__comma()")
        return node

    def visit_Assign(self, node):
        self.generic_visit(node)
        if self.module == "satlib" and ast.unparse(node.targets[0]) == "out[0]":
            # Both SAT and UNSAT finish reading before starting to print.
            return parse("satlib__clear()") + [node]
        return node


def build():
    sources = {k: (PROGRAMS / (k + ".prog")).read_text() for k in LIMITS}
    limits = LIMITS
    low = max(v for k, v in limits.items() if k != "satlib") + 1
    # Reserve one terminator. Only SAT can extend into out, and never
    # into work. Zero its contiguous overhang before the first output.
    declarations, functions, widths, sizes = [], [], {}, {}
    for module, source in sources.items():
        tree = Namespace(module).visit(ast.parse(source))
        main = parse("def " + module + "__main():\n    halt()")[0]
        main.body = []
        functions.append(main)
        offset = 0
        for node in tree.body:
            if isinstance(node, ast.FunctionDef):
                functions.append(node)
            elif isinstance(node, ast.Assign) and isinstance(node.value, ast.Call):
                key = node.targets[0].id
                if node.value.func.id == "array":
                    n = node.value.args[0].value
                    if key == "out":
                        widths[module] = n
                    else:
                        declarations += parse(f"{key}=alias(work,{offset})")
                        offset += n
                else:
                    assert node.value.func.id == "alias"
                    declarations.append(node)
            else:
                main.body.append(node)
        sizes[module] = offset
    width, work = max(widths.values()), max(sizes.values())
    assert low + width > max(limits.values())
    prelude = parse(f"out=array({width})\nwork=array({work})")
    clear = parse("""
def satlib__clear():
    while out[satlib__offset]:
        out[satlib__offset]=0
        satlib__offset=satlib__offset+1
""")
    tree = ast.Module(
        prelude + declarations + parse(DISPATCH + SCAN) + clear + functions, []
    )
    combined = ast.unparse(tree) + "\n"
    assert (
        combined.count("lib__comma()") >= 6 and combined.count("satlib__clear()") == 3
    )
    c = comp.Compiler()
    c.free = low + 1
    compiled = c.compile(combined)
    assert c.M <= 2**18
    p = isa.Program(compiled.code, compiled.output, max(limits.values()))
    c.sources, c.limits, c.combined = sources, limits, combined
    c.counts = Counter()
    for part, count in c.parts.items():
        c.counts[part.split("__")[0]] += count
    return p, c


def fingerprint(p, c):
    return hashlib.sha256(repr((p, c.M)).encode()).hexdigest()


def write(p, c):
    Path("linked_prog").write_text(c.combined)
    export.export(net.build(p, c.M), WEIGHTS)
    print(fingerprint(p, c), len(p.code), c.M, p.output, c.counts, flush=True)


if __name__ == "__main__":
    write(*build())
