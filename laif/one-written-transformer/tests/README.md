# Running the tests

Commands run from the folder that holds `weights.npz.gz`, one level above this one. First unpack the weights with `gunzip -k weights.npz.gz` and set `export PYTHONPATH="$PWD/main"`. For GraphWalks also run `(cd graphwalks && python build.py)`. Assertions must stay enabled (no `python -O`).
Benchmark files are not included. Their sources are in the reference list of the main README.

| Script | Command | Needs |
|---|---|---|
| `run_bench.py` | `python tests/run_bench.py TASK weights.npz DATA runs/JOB 1 [START STOP]` | the data files below. For `graphwalks_bfs` and `graphwalks_parents` use `graphwalks/graphwalks.npz`. The 1 is the number of processes |
| `regrade.py` | `python tests/regrade.py runs DATA TASK [TASK ...]` | the `.jsonl.gz` files that `run_bench.py` wrote, one folder per job below `runs`. All items of a task must be there exactly once |
| `run_test.py` | `python tests/run_test.py tests/test tests/res 1` | `./weights.npz`, and in `tests/test` one file `test_N-*.parquet` per CLRS-Text split. `tests/res` must not exist yet |
| `clrs_analysis.py` | `python tests/clrs_analysis.py` | `tests/test` and `tests/res` as above. `--witness 2 65646` prints the two inputs for one error |
| `plain.py` | `python tests/plain.py [TEXT ...]` | `./weights.npz`. For `--dev`, copy `tests/dev/planbench.jsonl` and `tests/dev/satlib.jsonl` to `./dev`, and the `train.csv` of the maze data set to `./dev/maze_test.csv` |
| `prepare.py` | `(cd tests && mkdir -p dev closed && python prepare.py)` | the downloads below `tests/dl` that are named in the script. `dl/planbench/t1.parquet` is the file of `task_1_plan_generation` in `tasksource/planbench` on Hugging Face. `dl/sudoku/train_head.csv` is the header and the first 5,000 rows of the Sudoku training file, ending with a line feed. The script splits SATLIB and PlanBench into development (`dev`) and test (`closed`) |

Files in `DATA`:

- `sudoku_test.csv`, `maze_test.csv`: the `test.csv` of the two data sets, with columns `question` and `answer`.
- `satlib.jsonl`, `planbench.jsonl`: from `tests/closed`.
- `boolean_expressions.json`, `dyck_languages.json`: BIG-Bench Hard. `bbeh_web_of_lies.json`,
  `bbeh_shuffled_objects.json`, `bbeh_mini.json`: BIG-Bench Extra Hard, the last one is the Mini set.
- `graphwalks_256k_to_1mil.parquet`: GraphWalks.

Task names: `sudoku`, `maze`, `satlib`, `planbench`, `boolean_expressions`, `dyck_languages`, `web_of_lies`,
`shuffled_objects`, `graphwalks_bfs`, `graphwalks_parents`, `hanoi`. Hanoi needs no data:

```sh
python tests/run_bench.py hanoi weights.npz . runs/hanoi 1
python tests/regrade.py runs . hanoi
```
