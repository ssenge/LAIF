"""Compare the saved CLRS-Text answers with exact calculation and find same-text pairs for the wrong ones.
Needs test/test_N-*.parquet and res/test_N.jsonl.gz beside this file, writes RESULTS_TEST.md and wrong_items.jsonl."""
import argparse
import gzip
import hashlib
import json
import os
import re
import resource
import sys
from collections import defaultdict
from dataclasses import dataclass, field
from decimal import Decimal
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
from statistics import median

for variable in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[variable] = "1"
if __name__ == "__main__":
    priority = os.getpriority(os.PRIO_PROCESS, 0)
    if priority < 10:
        os.nice(10 - priority)
sys.dont_write_bytecode = True

import pyarrow as pa
import pyarrow.parquet as pq
import oracle

pa.set_cpu_count(1)
pa.set_io_thread_count(1)
ROOT = Path(__file__).resolve().parent


def splits():
    files = {}
    for path in (ROOT / "res").glob("test_*.jsonl.gz"):
        match = re.fullmatch(r"test_(\d+)\.jsonl\.gz", path.name)
        if match:
            number = int(match[1])
            if number in files:
                raise ValueError(f"duplicate result files for split {number}")
            files[number] = path
    if not files:
        raise FileNotFoundError("no test result files")
    return dict(sorted(files.items()))


def final(answer):
    return answer.rsplit(" | ", 1)[-1].rstrip("\n")


def items(split, path):
    """Match by zero-based row even if results are shuffled. Hold one split at a time."""
    sources = sorted((ROOT / "test").glob(f"test_{split}-*.parquet"))
    if not sources:
        sources = [ROOT / "test" / f"test_{split}.parquet"]
    count = sum(pq.read_metadata(src).num_rows for src in sources)
    records = [None] * count
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        for line_no, line in enumerate(stream, 1):
            row, task, length, flag, loops, digest, output = json.loads(line)
            if type(row) is not int or not 0 <= row < count or records[row] is not None:
                raise ValueError(f"{path}:{line_no} invalid or duplicate row {row}")
            if type(loops) is not int or loops < 0 or not isinstance(output, str):
                raise ValueError(f"{path}:{line_no} invalid loop count or output")
            records[row] = task, length, flag, loops, digest, output
    if None in records:
        raise ValueError(f"{path} missing {records.count(None)} rows, first {records.index(None)}")

    row = 0
    columns = ["question", "answer", "algo_name", "length"]
    for source in sources:
        with pq.ParquetFile(source, pre_buffer=False) as table:
            for batch in table.iter_batches(256, columns=columns, use_threads=False):
                for question, answer, task, length in zip(*(c.to_pylist() for c in batch.columns)):
                    name, size, flag, loops, digest, output = records[row]
                    records[row] = None
                    if (name, size) != (task, length):
                        raise ValueError(f"split {split} row {row}: task or length mismatch")
                    if hashlib.sha256(question.encode("utf-8")).hexdigest()[:16] != digest:
                        raise ValueError(f"split {split} row {row}: question hash mismatch")
                    yield row, task, length, question, answer, output, loops, flag
                    row += 1
    if row != count:
        raise ValueError(f"split {split} read {row} of {count} rows")


# Independent final-answer implementations. Parse decimal strings directly,
# without oracle.parse, and do all geometric and cost arithmetic in Fraction.
DAG = "dag_shortest_paths"
GRAHAM = "graham_scan"
JARVIS = "jarvis_march"


def vector(values):
    return "[" + " ".join(map(str, values)) + "]"


def fields(task, question):
    line = question.splitlines()[1].split(", initial_trace: ")[0]
    if task == DAG:
        prefix, matrix = line.split(", A: ")
        return int(prefix.removeprefix("s: ")), [r.split() for r in matrix[2:-2].split("], [")]
    if task in (GRAHAM, JARVIS):
        return None, [part[1:-1].split() for part in line.removeprefix("x: ").split(", y: ")]
    raise ValueError(f"No independent implementation for {task}")


def predecessors(source, matrix, strict):
    # For equal costs choose the incoming edge whose tail occurs first in
    # reverse DFS postorder. Only vertices reachable from source participate.
    seen, order = set(), []

    def visit(u):
        seen.add(u)
        for v, weight in enumerate(matrix[u]):
            if weight and v not in seen:
                visit(v)
        order.append(u)

    visit(source)
    parent = list(range(len(matrix)))
    cost = {source: Fraction(0)}
    for v in reversed(order[:-1]):
        paths = [(d + matrix[u][v], u) for u, d in cost.items() if matrix[u][v]]
        if strict and len(set(d for d, _ in paths)) < len(paths):
            return None
        cost[v], parent[v] = min(paths, key=lambda pair: pair[0])
    return parent


def hull(task, x, y, strict):
    indices = range(len(x))
    origin = min(indices, key=lambda i: (y[i], x[i]))

    def area(a, b, c):
        return (x[a] * (y[b] - y[c]) + x[b] * (y[c] - y[a])
                + x[c] * (y[a] - y[b]))

    if task == GRAHAM:
        # Increasing angle equals decreasing cotangent above the anchor.
        # A duplicate of the anchor is tied with every ray, so it blocks
        # movement across its input position in the stable insertion order.
        def angle(i):
            dy = y[i] - y[origin]
            return (1, (x[origin] - x[i]) / dy) if dy else (0, 0)

        rays, block = [], []
        for i in indices:
            if i == origin:
                continue
            if (x[i], y[i]) == (x[origin], y[origin]):
                if strict:
                    return None
                rays.extend(sorted(block, key=angle))
                rays.append(i)
                block.clear()
            else:
                block.append(i)
        rays.extend(sorted(block, key=angle))
        if strict and any(angle(a) == angle(b) for a, b in zip(rays, rays[1:])):
            return None
        stack = [origin] + rays[:2]
        for point in rays[2:]:
            while len(stack) > 1:
                turn = area(stack[-2], stack[-1], point)
                if strict and not turn:
                    return None
                if turn > 0:
                    break
                stack.pop()
            stack.append(point)
        selected = set(stack)
    else:
        selected = set()
        point = origin
        while point not in selected:
            selected.add(point)
            others = iter(i for i in indices if i != point)
            endpoint = next(others)
            for candidate in others:
                turn = area(point, endpoint, candidate)
                if strict and not turn:
                    return None
                if turn <= 0:
                    endpoint = candidate
            point = endpoint
    return [int(i in selected) for i in indices]


def independent(task, source, values, strict=False):
    if task == DAG:
        result = predecessors(source, values, strict)
    else:
        result = hull(task, *values, strict)
    return vector(result) if result is not None else None


# Witnesses use the display model of three significant digits. A hull coordinate
# is rounded to a thousandth before the loss of significant digits in text.
COORDS = defaultdict(list)
for tick in range(-2000, 2001):
    COORDS[format(tick / 1000, ".3g")].append(tick)
COORDS["-0"] = [0]


def hull_samples(tokens, rng, trials):
    choices = []
    for a, b in zip(*tokens):
        # Require the point itself to be strictly inside the disk.
        valid = [(u, v) for u, v in product(COORDS[a], COORDS[b])
                 if u*u + v*v < 2000**2]
        if not valid:
            # A point just inside the disk can round to just outside.
            valid = [(u, v) for u, v in product(COORDS[a], COORDS[b])
                     if max(2*abs(u)-1, 0)**2 + max(2*abs(v)-1, 0)**2 < 4000**2]
            if not valid:
                return
        x, y = int(Decimal(a)*1000), int(Decimal(b)*1000)
        valid.sort(key=lambda p: (p[0]-x)**2 + (p[1]-y)**2)
        choices.append(valid)
    x, y = map(list, zip(*(v[0] for v in choices)))
    yield 1000, [x, y]
    # A horizontal bottom edge can collapse to three or more aligned points.
    # First try breaking this tie by moving just one point down one tick.
    bottom = min(y)
    if y.count(bottom) >= 3:
        for i, v in enumerate(y):
            if v == bottom and (x[i], v-1) in choices[i]:
                yield 1000, [x, y[:i] + [v-1] + y[i+1:]]
    for _ in range(trials):
        yield 1000, [list(axis) for axis in zip(*(rng.choice(v) for v in choices))]


def graph_samples(tokens, rng, trials):
    # Use integer units two decimal places finer than the finest last
    # significant digit. At powers of ten the lower half-cell is narrower.
    weights = [[Decimal(t) for t in row] for row in tokens]
    places = max(4 - w.adjusted() for row in weights for w in row if w)
    scale = 10**places
    edges = []
    for i, row in enumerate(weights):
        for j, w in enumerate(row):
            if w:
                step = 10**(places + w.adjusted() - 4)
                center = int(w * scale)
                low = 4 if center == 10000 * step else 49
                high = -1 if w == 1 else 49
                edges.append((i, j, center, step, low, high))
    for _ in range(trials):
        sample = [[0] * len(tokens) for _ in tokens]
        for i, j, center, step, low, high in edges:
            sample[i][j] = center + step * rng.randint(-low, high)
        yield scale, sample


def numbers(sample, scale, tokens):
    # The integer representation loses the sign bit of zero.
    return [[-0.0 if v == 0 and t == "-0" else v / scale for v, t in zip(row, old)]
            for row, old in zip(sample, tokens)]


def display(task, source, values):
    rows = [vector(format(v, ".3g") for v in row) for row in values]
    n = len(values[0])
    if task == DAG:
        line = f"s: {source}, A: [" + ", ".join(rows) + "]"
        hint, label = range(n), "pi"
    else:
        line = f"x: {rows[0]}, y: {rows[1]}"
        hint, label = [0] * n, "in_hull"
    return f"{task}:\n{line}, initial_trace: {vector(hint)}\ntrace | {label}:\n"


def kernel_final(task, args):
    # All three kernels emit their final vector as the last state.
    last = None

    def emit(state):
        nonlocal last
        last = state

    oracle.ALGORITHMS[task](emit, *args)
    return vector(last)


@dataclass
class Witness:
    values: list
    nondegenerate: bool
    full_trace: bool


TRIALS = 10000


def witnesses(split, row, question, answer, output):
    """Return checked preimages keyed by their exact final answers."""
    task = question.split(":", 1)[0]
    source, tokens = fields(task, question)
    rng = Random((split << 32) + row)
    samples = (graph_samples if task == DAG else hull_samples)(tokens, rng, TRIALS)
    reference = final(answer)
    found = {}
    for attempt, (scale, sample) in enumerate(samples):
        if attempt >= TRIALS:
            break
        args = [source, sample] if task == DAG else sample
        result = kernel_final(task, args)
        if result not in (output, reference):
            continue
        prev = found.get(result)
        if prev and prev.nondegenerate and (result == output or prev.full_trace):
            continue
        full = result == reference and oracle.run((task, args, None), oracle.ALGORITHMS) == answer
        if prev and prev.nondegenerate and not full:
            continue
        values = numbers(sample, scale, tokens)
        if display(task, source, values) != question:
            raise ValueError(f"display mismatch at {split}/{row}")
        exact = [[Fraction(v, scale) for v in r] for r in sample]
        check = independent(task, source, exact, strict=True)
        strict = check is not None
        if not strict:
            if prev and (prev.nondegenerate or prev.full_trace or not full):
                continue
            check = independent(task, source, exact)
        if check != result:
            raise ValueError(f"witness verification failed at {split}/{row}")
        found[result] = Witness(values, strict, full)
        if (len(found) == 2 and found[reference].full_trace
                and all(w.nondegenerate for w in found.values())):
            break
    return found


def show_pair(split, index):
    for row, task, _, question, answer, output, _, _ in items(split, splits()[split]):
        if row != index:
            continue
        if final(answer) == output:
            raise ValueError("This row is correct")
        source, _ = fields(task, question)
        found = witnesses(split, index, question, answer, output)
        data = {"split": split, "row": index, "question": question}
        for label, target in [("reference", final(answer)), ("network", output)]:
            if w := found.get(target):
                inputs = ({"s": source, "A": w.values} if task == DAG
                          else dict(zip(("x", "y"), w.values)))
                data[label] = dict(final=target, inputs=inputs, nondegenerate=w.nondegenerate)
                if label == "reference":
                    data[label]["full_trace"] = w.full_trace
        print(json.dumps(data, indent=2))
        return
    raise IndexError(index)


@dataclass
class Counts:
    loops: list = field(default_factory=list)
    wrong: int = 0
    differences: int = 0
    pairs: int = 0
    strict: int = 0
    fraction_matches: int = 0
    traces: int = 0

    def add(self, loops, wrong, differs, pair, strict, checked, trace):
        self.loops.append(loops)
        self.wrong += wrong
        self.differences += differs
        self.pairs += pair
        self.strict += strict
        self.fraction_matches += checked
        self.traces += trace


def compare(files):
    stats = defaultdict(Counts)
    errors, differences, flags, checks = [], [], [], []
    examples = []
    for split, path in files.items():
        for row, task, length, q, answer, output, loops, flag in items(split, path):
            reference = final(answer)
            wrong = output != reference
            expected = final(oracle.solve(q))
            differs = output != expected
            if differs:
                differences.append((split, row, task, length, output, expected))
            if flag != (not wrong):
                flags.append((split, row, task, length))
            pair = strict = checked = trace = False
            if wrong:
                if task in (DAG, GRAHAM, JARVIS):
                    source, tokens = fields(task, q)
                    result = independent(task, source, [[Fraction(t) for t in r] for r in tokens])
                    checked = result == expected
                    if not checked:
                        checks.append((split, row, task, length, result, expected))
                    found = witnesses(split, row, q, answer, output)
                    pair = output in found and reference in found
                    strict = pair and all(w.nondegenerate for w in found.values())
                    trace = reference in found and found[reference].full_trace
                    if pair and not strict and task == JARVIS:
                        net, ref = found[output].values, found[reference].values
                        changes = [(axis, i, a, b) for axis, u, v in zip("xy", net, ref)
                                   for i, (a, b) in enumerate(zip(u, v)) if a != b]
                        if len(changes) == 1 and net == [list(map(float, r)) for r in tokens]:
                            axis, i, a, b = changes[0]
                            examples.append(
                                f"Split {split}, row {row} gives the network mask at the printed "
                                f"coordinates. Changing only `{axis}[{i}]` from `{a:.3f}` to "
                                f"`{b:.3f}` gives the reference mask. Both print as `{a:.3g}`.")
                else:
                    checks.append((split, row, task, length, "unsupported task", expected))
                errors.append(dict(split=split, row=row, task=task, length=length,
                                   output=output, reference=reference, witness_found=pair,
                                   nondegenerate_witness=strict))
            for key in [(), (split,), (task,), (task, split), (None, length), (task, None, length)]:
                stats[key].add(loops, wrong, differs, pair, strict, checked, trace)
        print(f"Split {split} verified {len(stats[split,].loops):,} rows, "
              f"{stats[split,].wrong} wrong, {stats[split,].differences} oracle differences",
              flush=True)
    return stats, errors, differences, flags, checks, examples


def table(lines, header, rows):
    def line(cells):
        lines.append("| " + " | ".join(str(cell) for cell in cells) + " |")

    line(header)
    line(["---"] * len(header))
    for cells in rows:
        line(cells)
    lines.append("")


def report(files, stats, errors, differences, flags, checks, examples):
    total = stats[()]
    n = len(total.loops)
    tasks = sorted(k[0] for k in stats if len(k) == 1 and isinstance(k[0], str))
    lengths = sorted(k[1] for k in stats if len(k) == 2 and k[0] is None)
    pending = sorted({int(m[1]) for src in (ROOT / "test").glob("*.parquet")
                      if (m := re.match(r"test_(\d+)", src.name))} - set(files))
    lines = ["# CLRS-Text test, all answers", "",
             f"**{n-total.wrong:,} of {n:,} correct ({100*(n-total.wrong)/n:.5f}%).** "
             f"The network missed {total.wrong:,} reference answers across {len(files)} splits. "
             f"Network and oracle differed on **{len(differences):,}** items.", "",
             "Included splits " + ", ".join(map(str, files)) + ". " +
             ("No raw result file yet for " + ", ".join(map(str, pending)) + "." if pending else
              "All available test splits have raw results."), "",
             "Every zero-based Parquet row occurred exactly once in its result file. "
             "All tasks, lengths and first 16 hex digits of SHA-256 over the UTF-8 question matched. "
             "The network text was compared verbatim with the field after the last ` | ` "
             "(or the entire answer), removing only trailing LF characters from the reference. "
             "The same extraction was applied to `oracle.solve(question)`. "
             f"The stored correct flag was ignored for grading and disagreed {len(flags):,} times.", "",
             "## Wrong answers and independent checks", "",
             f"The independent Fraction implementation agreed with the integer oracle on "
             f"**{total.fraction_matches:,} of {total.wrong:,}** wrong items. "
             "It reads the printed decimals directly. Graham scan sorts by rational cotangent "
             "and tests signed areas. Jarvis march walks endpoints using signed areas. "
             "DAG shortest paths minimizes incoming costs in reverse DFS finish order, "
             "preserving the first parent on ties.", "",
             f"Same-text pairs found for **{total.pairs:,}** wrong items, "
             f"missing for **{total.wrong-total.pairs:,}**. "
             f"On {total.traces:,} items a reference input also reproduced the entire trace. "
             f"With zero turns or tied path candidates excluded, **{total.strict:,}** pairs "
             f"passed and **{total.wrong-total.strict:,}** did not.", ""]
    if differences or checks or flags or total.strict < total.wrong or total.traces < total.wrong:
        lines.extend(["**Special cases**", ""])
        for count, text in [(len(differences), "network/oracle differences"),
                            (len(checks), "failed or unavailable independent checks"),
                            (len(flags), "inconsistent stored grades"),
                            (total.wrong-total.pairs, "items without a same-text pair"),
                            (total.pairs-total.strict, "pairs only found with a tie"),
                            (total.wrong-total.traces, "reference traces not reproduced")]:
            if count:
                lines.append(f"- {text.capitalize()} ({count:,})")
        lines.append("")
    else:
        lines.extend(["No special cases.", ""])

    table(lines, ["Task", "Wrong", "Pairs", "Missing", "Nondegenerate", "Full trace", "Fraction matches"],
          ([t, c.wrong, c.pairs, c.wrong-c.pairs, c.strict, c.traces, c.fraction_matches]
           for t in tasks if (c := stats[t,]).wrong))

    lines.extend(["The search follows the display model of three significant digits. "
                  "Hull inputs use a thousandths grid and the radius-two disk rounding check. "
                  "DAG edges vary within their display intervals with zeros fixed. "
                  "Each candidate pair regenerates the entire question, including signed zeros, "
                  "the initial hint and whitespace. Both final strings are verified with exact fractions. "
                  "These examples establish ambiguity under this display model. They do not identify "
                  "the original samples.", "",
                  "In `wrong_items.jsonl`, `witness_found` denotes a pair giving the two requested "
                  "finals. `nondegenerate_witness` additionally excludes zero determinants in tested "
                  "turns and tied incoming costs for DAGs. "
                  f"The deterministic search tries up to {TRIALS:,} candidates per row. "
                  "Search failure alone cannot prove uniqueness.", ""])
    base = ["Split", "Row", "Task", "Length"]
    for title, data in [("Network and oracle differences", differences),
                        ("Fraction and oracle discrepancies", checks),
                        ("Stored grade discrepancies", flags)]:
        lines.extend([f"### {title} ({len(data)})", ""])
        if data:
            extra = [] if data is flags else ["Network" if data is differences else "Fraction", "Oracle"]
            table(lines, base + extra, data)
        else:
            lines.extend(["None.", ""])
    for title, key in [("Without a same-text pair", "witness_found"),
                       ("Without a nondegenerate pair", "nondegenerate_witness")]:
        missing = [e for e in errors if not e[key]]
        lines.extend([f"### {title} ({len(missing)})", ""])
        if missing:
            table(lines, base + ["Output", "Reference"],
                  ([e[k] for k in ("split", "row", "task", "length", "output", "reference")]
                   for e in missing))
        else:
            lines.extend(["None.", ""])
    for e in errors:
        if (e["task"] == JARVIS and e["witness_found"] and not e["nondegenerate_witness"]
                and e["output"][1:-1].split().count("1") == 2):
            lines.extend([f"Split {e['split']}, row {e['row']} has a two-point Jarvis mask. "
                          "On a zero turn the algorithm replaces the endpoint, so it can return "
                          "to a marked point before traversing the hull. A noncollinear point set "
                          "of this size needs at least three hull vertices. The same-text pair "
                          "therefore depends on the collinear case.", ""])

    def counts(title, header, groups, detail=False):
        lines.extend([f"## {title}", ""])
        columns = ["Items", "Correct", "Wrong", "Correct %"]
        if detail:
            columns += ["Oracle differences", "Pairs", "Median loops", "Max loops"]

        def rows():
            for label, c in groups:
                size = len(c.loops)
                cells = [size, size-c.wrong, c.wrong, f"{100*(size-c.wrong)/size:.5f}"]
                if detail:
                    cells += [c.differences, c.pairs, median(c.loops), max(c.loops)]
                yield label + cells

        table(lines, header + columns, rows())

    for example in examples:
        lines.extend([example, ""])
    lines.extend(["## Counting conventions", "",
                  "Loop medians use all rows in the group and average the two middle counts "
                  "for even samples. Size is the Parquet `length`.", ""])
    counts("By split", ["Split"], [([s], stats[s,]) for s in files] + [(["All"], total)], True)
    counts("By task", ["Task"], [([t], stats[t,]) for t in tasks], True)
    counts("By task and split", ["Task", "Split"],
           (([t, s], stats[t, s]) for t in tasks for s in files if (t, s) in stats), True)
    counts("By size", ["Length"], (([l], stats[None, l]) for l in lengths))
    counts("By task and size", ["Task", "Length"],
           (([t, l], stats[t, None, l]) for t in tasks for l in lengths if (t, None, l) in stats))
    lines.extend(["## Reproduce", "",
                  "Run the following command again as new result files arrive. "
                  "Use `--witness SPLIT ROW` to print the verified inputs for a wrong item.", "",
                  "```sh", "python tests/clrs_analysis.py", "```", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", nargs=2, type=int, metavar=("SPLIT", "ROW"))
    args = parser.parse_args()
    if args.witness:
        show_pair(*args.witness)
        return
    files = splits()
    results = compare(files)
    markdown = report(files, *results)
    with (ROOT / "wrong_items.jsonl").open("w", encoding="utf-8") as stream:
        for record in results[1]:
            print(json.dumps(record), file=stream)
    (ROOT / "RESULTS_TEST.md").write_text(markdown, encoding="utf-8")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    mib = rss / (1024**2 if sys.platform == "darwin" else 1024)
    print(f"Peak RSS {mib:.1f} MiB, nice {os.getpriority(os.PRIO_PROCESS, 0)}")


if __name__ == "__main__":
    main()
