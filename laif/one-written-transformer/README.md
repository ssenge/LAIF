# One looped transformer with fixed weights for tasks from seven benchmarks

29 December 2026

## Result

One transformer block, applied in a loop, answers tasks from seven public benchmarks: Sudoku-Extreme, Maze-Hard,
SATLIB, PlanBench, two tasks each of BIG-Bench Hard and BIG-Bench Extra Hard, and the final answers of all 30 tasks of
CLRS-Text. The same weight file is used for all rows of the first table. The weights come from compiling a program,
without training. The prompt is the only input, and the answer is read from the final state of the tokens.

**What the network is.** The weights hold a computer and a compiled program. Each pass through the block executes one
instruction, up to a halt instruction. One further pass confirms that nothing changes. The program recognizes the task
from the characters of the prompt and branches to a routine for it. The query and key matrices are zero, so attention
is a plain average over all tokens, and the MLPs select the memory cell. The routines are ordinary algorithms for
search, graph traversal, parsing and similar tasks, written as programs. The result is a measurement of this
construction. It makes no statement about what training finds.

| Benchmark, evaluated items | Correct | Median loops | Maximum loops |
|---|---:|---:|---:|
| Sudoku-Extreme [5], all 81 digits | 422,786 of 422,786 | 705,079 | 33,849,244 |
| Maze-Hard 30 x 30 [6], full grid | 1,000 of 1,000 | 80,314 | 96,312 |
| Random 3-SAT, SATLIB [7]: uf20-91, uf50-218, uuf50-218 | 2,700 of 2,700 (900 each) | 216,259 | 1,001,720 |
| PlanBench [8], plan generation | 1,000 of 1,000 (400 Blocksworld, 400 Mystery Blocksworld, 200 Logistics) | 36,872 | 136,521 |
| BIG-Bench Hard [9], Boolean Expressions | 250 of 250 | 701 | 749 |
| BIG-Bench Hard [9], Dyck Languages | 250 of 250 | 4,212 | 9,793 |
| BIG-Bench Extra Hard [10], Web of Lies | 180 of 180 | 676,414 | 1,858,247 |
| BIG-Bench Extra Hard [10], Shuffled Objects | 180 of 180 | 143,370 | 185,421 |
| CLRS-Text [4], final answers of all 30 tasks, five test splits | 501,561 of 502,800, see below | 15,286 | 1,567,944 |

A loop is one pass through the block, and the last pass, which changes nothing, is counted. Medians are taken over all
items of a row, with the mean of the two middle values for an even number, rounded to whole loops. The files in
`tests/results/` have the upper middle value instead, per task and split for CLRS-Text and per run for the rest, so
the medians of the table cannot be rebuilt from them alone.

- SATLIB: 100 formulas of each set of 1,000 were drawn with a fixed seed for development, the other 900 are the test.
  PlanBench: the evaluation covers plan generation in the domains Blocksworld, Mystery Blocksworld and Logistics, with
  1,285 problems. Of these, 285 were drawn for development in the same way. The other domains were not run. Both data
  sets come without a separate test split.
- BIG-Bench Hard: each count covers the whole file of 250 items, including three public examples used during
  development.
- BIG-Bench Extra Hard: each count covers the 180 items left without the 20 items of the public Mini set.

A second weight file, with the same block design, a longer context and its own program, answers the long GraphWalks
[11] prompts (256K to 1M tokens): 200 of 200 breadth-first search items and 200 of 200 parent items. In each task, 100
items need between 12.6 and 13.9 million loops and the other 100 between 51 and 55.5 million.

The first file also solves the Tower of Hanoi with 7 to 14 disks in the minimum number of moves. These eight inputs
were used during development too, so they are not a test.

### How the answers are scored

- Sudoku, mazes, BIG-Bench: the text must equal the reference, character for character. Separately from the graders in
  `tests/`, every Sudoku answer was checked to be a valid grid that keeps the given digits.
- SATLIB: a satisfying assignment must be written as `SAT` and one literal per variable, in order, with single spaces
  and no plus signs or leading zeros, and satisfy every clause. `UNSAT` is judged by the label of the set.
- PlanBench: the plan is replayed and must be legal, reach the goal and end with the line `[PLAN END]` and nothing
  after it. It need not be the reference plan or the shortest one.
- GraphWalks: the answer must have the form `Final Answer: [...]` with the nodes (ten lowercase hexadecimal digits
  each) separated by comma and space, and the set of nodes must equal the reference without repeated nodes.
- CLRS-Text: the text must equal the part of the reference after its last ` | `, or the whole reference if it has
  none. Line feeds at the end of the reference are removed.

The counts come from `tests/run_test.py` for CLRS-Text and `tests/run_bench.py` for the rest. The second one is more
tolerant than the rules above, for example with spaces at the ends of an answer. All saved answers were therefore
graded again by the rules above, with `tests/regrade.py`, and those of CLRS-Text with `tests/clrs_analysis.py`. The
counts are the same.

### CLRS-Text by task

On 27 of the 30 tasks every output equals the final answer of the reference in all five test splits. The other three:

| Task | Split 1 | Split 2 | Split 3 | Split 4 | Split 5 | All |
|---|---:|---:|---:|---:|---:|---:|
| `graham_scan` | 3,870 of 4,100 | 3,866 of 4,100 | 3,887 of 4,100 | 3,895 of 4,100 | 3,882 of 4,100 | 19,400 of 20,500 (94.63 %) |
| `jarvis_march` | 1,283 of 1,300 | 1,372 of 1,400 | 1,380 of 1,400 | 1,477 of 1,500 | 1,367 of 1,400 | 6,879 of 7,000 (98.27 %) |
| `dag_shortest_paths` | 2,296 of 2,300 | 2,298 of 2,300 | 2,298 of 2,300 | 2,297 of 2,300 | 2,293 of 2,300 | 11,482 of 11,500 (99.84 %) |
| all 30 tasks | 100,149 of 100,400 | 100,336 of 100,600 | 100,365 of 100,600 | 100,569 of 100,800 | 100,142 of 100,400 | 501,561 of 502,800 (99.75 %) |

All 1,239 differences are counted as errors. The prompts of these three tasks print their numbers with at most three
significant digits, and the errors are consistent with references that were computed before this rounding:

- All 502,800 outputs of the network agree with `tests/oracle.py`, which computes the final answer from the numbers as
  printed. On the 1,239 errors a second calculation with fractions gives the same answers.
- For each of the 1,239 prompts there are two candidate inputs that print to exactly this prompt when numbers are
  shown with three significant digits. With the tie rules of `tests/oracle.py`, one gives the reference and the other
  the network's output. Under this model of the printing, the prompt does not determine the answer. The original
  inputs are not known. In one `jarvis_march` item (split 2, row 65,646, counted from zero) the second candidate has
  three points on a line. There the walk around the points can close early, so its output need not be the full convex
  hull.

The routines produce the final answers, not the intermediate steps, and need not follow the named algorithm. The four
sorting tasks, for example, share one routine.

## The network

Token 0 is the processor. It holds the program counter, the accumulator, an index register and a halt flag. Every
other token is one memory cell. The prompt starts at token 1, one ASCII character per token, and the answer is read
from a fixed range of cells.

The block has four residual layers with ReLU MLPs and no normalization. The first MLP fetches the instruction. A
uniform attention head then broadcasts the address, the accumulator and a store flag. The second MLP handles branches
and register transfers and marks the addressed cell. The third MLP writes that cell or supplies its value. A second
uniform head broadcasts the value read, and the fourth MLP applies it to the accumulator. The runner repeats the block
until a pass changes nothing.

| | First network | GraphWalks network |
|---|---:|---:|
| Instructions in the program | 8,426 | 509 |
| Tokens | 248,439 | 3,528,265 |
| Numbers per token | 23 | 23 |
| MLP widths | 8,429, 32, 8, 9 | 512, 32, 8, 9 |
| Weights of the block (nonzero) | 390,310 (62,222) | 26,128 (3,916) |
| Position table (nonzero) | 5,714,097 (564,318) | 81,150,095 (9,720,780) |
| Token and readout tables (nonzero) | 5,888 (382) | 5,888 (382) |
| All weights (nonzero) | 6,110,295 (626,922) | 81,182,111 (9,725,078) |
| Declared input limit in characters | 126,000 | 1,800,000 |

Each routine expects the ASCII prompt format that the test scripts use for its task, and has its own input limit
(7,000 characters for most, see `main/link.py`). A prompt in another wording is outside the scope. The runners do not
check these limits. `tests/run_bench.py` and `tests/run_test.py` accept ASCII prompts without NUL up to the token
count minus one. `tests/plain.py` also enforces the declared input limit of the network. The prompt for the SATLIB
formulas is our own, `tests/satprompt.txt`. Its sentence breaks off before the formula, and the tests were run with it
as it is.

**Arithmetic.** The states are meant to be whole numbers, stored in 64-bit floating point. With N tokens, a uniform
head computes (sum of the projected values) x (output matrix / N), in this order, where the entries of the output
matrix divided by N are 0 and 1. Dividing the attention weights first is the same formula on paper, but its rounding
errors can change a later branch. With that order the two-character maze `SG` gives a wrong answer (`python
tests/plain.py --normalize-first --cap 240 SG`).

**Evaluation.** `main/fwd.c` computes the block with sparse matrices, prefix sums and bounds that skip unchanged rows.
It receives the weights and the state and nothing else. `tests/plain.py` is a NumPy version without these shortcuts.
Text and number of loops agree on its six short prompts. On three longer development prompts (a maze, a plan and a
formula) they agree with a separate NumPy calculation in the same file that works on intervals of positions.

## How the tests were run

`tests/PROTOCOL.md`, dated 28 December 2026, was fixed with the checksums of both weight files before the test runs.
Each item was run once. An item that does not stop or does not fit counts as wrong. Development used training files,
the examples named above, GraphWalks prompts of up to 128K tokens and generated inputs. Apart from the three examples
in each BIG-Bench Hard file, the only evaluation data looked at during development were the task names and sizes in
the first CLRS-Text split, to set the largest input sizes.

Five of the thirteen jobs (CLRS-Text splits 4 and 5 and three parts of the Sudoku file) stopped at the download of the
test file, before any item was run. They were repeated with the same weights and read the same files from a private
job repository.

The benchmark files are not part of this folder and are not redistributed here. The reference list identifies their
sources.

## Comparison

- In [1], transformers with written weights reach 100 % on tasks from all seven benchmarks, on the breadth-first search
  of GraphWalks and on the Tower of Hanoi with up to 20 disks, with a separate network for each task. From CLRS-Text it
  covers strongly connected components and longest common subsequence, and its code repository adds the minimum
  spanning tree (16,269 of 16,400, the other 131 being different trees of the same total weight). From Sudoku-Extreme
  141,040 puzzles of the test file were run. Its maze network has 19,936 weights and runs 1,800 loops, twice the number
  of cells, each of which updates all cells in parallel. Here one loop is one instruction, and the median for
  a maze is 80,314 loops. Combining many written modules in one transformer is named there as open.
- Computers inside transformers are known. Looped transformers that execute programs were constructed in [2]. A
  looped computer that runs programs compiled from C, a Sudoku solver among them, is given in [3]. The transformer of [12] executes arbitrary
  WebAssembly programs, given in the prompt or built into the weights, and its examples also include a Sudoku solver. Such
  a machine could in principle hold all solvers used here. It was proved in [13] that one looped transformer can
  simulate several graph algorithms.
- A compiler from Python to looped transformers is given in [14], with 26 separate networks, among them one that solves
  all 1,000 mazes of Maze-Hard, small solvers for Sudoku constraint propagation and 3-SAT, and a processor whose
  program is part of the input.
- A trained transformer that executes programs of a small language, given in the prompt, is described in [15].
- The contribution here is a concrete network and its measurement: one weight file for the tasks of the first table,
  with the counts given there. To our knowledge, no single network, trained or written, was reported before with these
  results on all of these tasks.

## Files

- `weights.npz.gz`: the first network. SHA-256 of the unpacked file:
  `9fd9d4cbde3f5a54d3c641fad98598e958f42942cbb05e6cd09913f0432ea744`.
- `programs/`: the ten source programs, in a small Python-like language.
- `main/`: compiler (`comp.py`), instruction set (`isa.py`), construction of the weights (`net.py`), linker
  (`link.py`) and runner (`fwd.py`, `fwd.c`).
- `graphwalks/`: program and builder of the second network (`graphwalks.npz`, 650 MB, SHA-256
  `50dc5b4c76b2702e6e06935c31678ad91f3e7a1c00c89353a3bcdd3f1e71d03c`). It uses the runner in `main/`.
- `tests/`: protocol, runners and graders, with their inputs explained in `tests/README.md`. `tests/results/` has the
  counts of every run and a list of the 1,239 CLRS-Text errors (split, row from zero, task, length).

Build both networks and run an example, from this folder:

```sh
gunzip -k weights.npz.gz
(cd main && python link.py)
(cd graphwalks && python build.py)
shasum -a 256 weights.npz main/weights.npz graphwalks/graphwalks.npz
export PYTHONPATH="$PWD/main"
python -c "import fwd; r = fwd.Runner('weights.npz').run('not False is', max_loops=10**6); print(r.text, r.loops)"
```

The example prints `True 274`. The code needs Python 3.10 or later with NumPy, a C11 compiler, and pyarrow for the
Parquet files. The checksums were obtained with Python 3.12 and NumPy 2.5.

## Not covered

- One prompt format per task, ASCII only.
- No intermediate steps for CLRS-Text.
- There is no general proof here that the arithmetic stays exact on every input.

## Use of AI

The programs, the network and the text were made with AI assistance, including Claude (Anthropic).

## References

1. Looped Weight-Space Programming: LLM-Written Transformers for Long Algorithmic Reasoning, arXiv:2612.41432, 2026.
2. Looped Transformers as Programmable Computers, arXiv:2301.13196, ICML 2023.
3. Loom: A Scalable Analytical Neural Computer Architecture, arXiv:2604.08816, 2026.
4. The CLRS-Text Algorithmic Reasoning Language Benchmark, arXiv:2406.04229, 2024. Test files:
   `smcleish/CLRS-Text-test` on Hugging Face.
5. Sudoku-Extreme, `sapientinc/sudoku-extreme` on Hugging Face.
6. Maze-Hard, `sapientinc/maze-30x30-hard-1k` on Hugging Face.
7. SATLIB, uniform random 3-SAT, sets uf20-91, uf50-218 and uuf50-218.
   https://www.cs.ubc.ca/~hoos/SATLIB/Benchmarks/SAT/RND3SAT/
8. PlanBench: An Extensible Benchmark for Evaluating Large Language Models on Planning and Reasoning about Change,
   arXiv:2206.10498. Data: `tasksource/planbench` on Hugging Face, `task_1_plan_generation`.
9. Challenging BIG-Bench Tasks and Whether Chain-of-Thought Can Solve Them, arXiv:2210.09261.
10. BIG-Bench Extra Hard, arXiv:2502.19187.
11. GraphWalks, `openai/graphwalks` on Hugging Face.
12. Transformer VM, https://github.com/Percepta-Core/transformer-vm, 2026.
13. Simulation of Graph Algorithms with Looped Transformers, arXiv:2402.01107, ICML 2024.
14. Weight-Space Programming as Compilation, arXiv:2612.46094, 2026.
15. Towards Training Transformers as a Universal Computer, Findings of the ACL: EMNLP 2026, 48933-48954,
    doi:10.18653/2026.findings-emnlp.2284.
