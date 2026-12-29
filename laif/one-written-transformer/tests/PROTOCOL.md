# Protocol of the test runs, fixed before the runs (28 December 2026)

One network, weights.npz, sha256 9fd9d4cbde3f5a54d3c641fad98598e958f42942cbb05e6cd09913f0432ea744: one block, one set of weights for all tasks except GraphWalks. GraphWalks uses a second network with the same block design and a longer context, sha256 50dc5b4c76b2702e6e06935c31678ad91f3e7a1c00c89353a3bcdd3f1e71d03c. No change after this commit. Nothing is trained.

Development data (no limit on runs): one shard of the CLRS-Text training split (430,000 items), training files of Maze-Hard (1,000) and of Sudoku-Extreme (first 5,000), 300 SATLIB formulas and 285 PlanBench problems drawn with a fixed seed, the 3 public examples per BIG-Bench Hard task, the 20 items per task of BBEH Mini, GraphWalks up to 128k tokens (750), and inputs that we generated.
Read from test files before the runs: only the columns algo_name and length of CLRS-Text test split test_1, to set the largest sizes. The SATLIB and PlanBench test items were separated by a script and not read.

Test runs, each item once, exact counts reported, all wrong items kept:
- CLRS-Text: all five test splits (502,800 items); exact equality of the text after the last " | " of the reference (the whole answer when there is none), trailing newlines removed.
- Maze-Hard test (1,000): the full grid. Sudoku-Extreme test (all puzzles of the file): all 81 digits.
- SATLIB (900 per set): every clause checked; UNSAT only for unsatisfiable formulas.
- PlanBench plan generation (400 Blocksworld, 400 Mystery Blocksworld, 200 Logistics): the plan is replayed.
- BIG-Bench Hard Boolean Expressions and Dyck Languages (250 each); BBEH Web of Lies and Shuffled Objects (180 each, without the Mini items): exact match.
- GraphWalks, 256K to 1M tokens: breadth-first search and parents, set equality.
- Tower of Hanoi, 7 to 14 disks: not a held-out test, these sizes were also run during development.
An item that does not stop, or does not fit, counts as wrong. A run that breaks for technical reasons (machine, download) is repeated with the same weights, and this is reported.
Known before the runs: the printed inputs of graham_scan, jarvis_march and dag_shortest_paths are rounded and do not always determine the reference answer.
