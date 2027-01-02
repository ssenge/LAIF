# Training the repeated block of a written maze transformer

2 January 2027

## Result

In [1] a language model wrote the weights of a small looped transformer that solves the 30 x 30 mazes of the Maze-Hard
benchmark [2]. It has 19,936 weights and applies one block again and again. The loops first spread a search through
the maze and then trace a shortest path. Here this block is trained by gradient descent from random values, while the
embedding and the readout stay as written. Three networks, trained from three random seeds, each solve all 1,000 test
mazes of Maze-Hard.

| Network | Valid shortest path | Exactly the reference answer | Unfinished | Last loop that changed the state |
|---|---:|---:|---:|---:|
| Seed 11 | 1,000 of 1,000 | 1,000 of 1,000 | 0 | 219 to 307 |
| Seed 12 | 1,000 of 1,000 | 1,000 of 1,000 | 0 | 219 to 307 |
| Seed 13 | 1,000 of 1,000 | 1,000 of 1,000 | 0 | 219 to 307 |

The networks, the evaluation code and the scoring rules were fixed before the test, and each trained network was run
on the test file once. None of the test mazes occurs in the public training file of the benchmark.

## What is trained and what is written

- Trained: the repeated block, which has 10,621 weights for query, key, value, output and the MLP. Of these, 8,701
  receive a learning signal. The weight matrices start at random values and the MLP biases at zero.
- In the written states used for training, 20 of the 35 numbers per cell are zero between loops. The 1,280 query and
  key weights on them are set to zero, as in the written network. The 640 value weights on them receive no gradient
  and keep their random start.
- Written, taken from [1]: the input embedding and the readout, 9,315 numbers.
- The training targets come from the written network too: its single loops, and for each head and cell the one cell
  this head reads. The networks are trained to imitate the steps of a known algorithm, and do not discover it from
  mazes and answers.
- After each loop, every number of the state is rounded to the nearest whole number. Without this rounding, each of
  the three networks gives the reference answer on 0 of 200 generated corridor mazes. These runs went up to 540 loops,
  in groups of 50 mazes that ended early if nothing changed or a number was no longer finite.

## Training

1. **Attention.** A head is trained to give its target cell the highest score, with a cross-entropy loss and a penalty
   while its lead over the next best cell is below 30. The states come from 24 corridor mazes, 20 for the updates and
   4 to watch the progress. The position numbers are whitened by a fixed change of basis computed from all 24 mazes.
   The flags of half of each batch are random, to teach the heads to ignore them. This takes 6,001 updates with Adam.
2. **Value, output and MLP.** This step uses the target cells directly, in place of the learned attention. Then the
   next state of a cell depends only on the cell itself and on the four cells its heads read. So the training data are
   a table of local situations, where a situation is given by the flags of a cell and of its four neighbours, with a
   mark for a missing neighbour. Single loops on 3,000 generated mazes give 51,208 situations and 297,391 rows. At
   most three examples of a situation are considered per maze, and at most eight are kept overall. The last loop of a
   maze, which changes nothing, is left out. Half of each batch draws the situations evenly, so that rare ones are
   seen often. The other half draws from the 20,000 rows with the largest errors, listed anew every 500 updates. The
   main loss is proportional to the squared amount by which an absolute error exceeds 0.15, which is 30 % of half the
   distance between whole numbers. A small squared error on all numbers is added. This takes 300,000 updates with
   AdamW, without weight decay, and 4,096 rows per update.

The three seeds have their own random start in both steps and their own 24 mazes for the attention, and share one
table. On a laptop, the table takes about 16 minutes on one processor core, and each network about 6 minutes on the
built-in GPU.

The 3,000 mazes of the table are of two kinds. For random walls, one probability between 10 and 50 % is drawn per maze
and applied to every cell, border cells included. The others are corridor mazes with a random share of the walls
removed.

**Use of benchmark mazes.** No maze of Maze-Hard was used for an update. The public training file was used for checks,
and it shaped the generator: three earlier networks, trained on corridor mazes alone, solved 27, 19 and 15 of 100 of
its mazes, and about half of the different local situations in these mazes were missing from their table. The wider
generator followed from this. The three networks above solve all 1,000 mazes of the public training file. The written
network meets 45,312 different local situations on these mazes. Of these, 7,765 do not occur in the table, and every
maze has at least one of them.

## Comparison

Section 4 and Appendix E of [1] also report networks of this form that were trained to reproduce single loops of the
written network, with rounding after each loop. In the last row, a plain MLP replaces the block. An answer counts if
it is any valid shortest path, as in the column "Valid shortest path" above. Where given, ± is the standard error over
three seeds.

| Trained part, from [1] | Solved |
|---|---:|
| Whole block, single loops as targets, 30,000 or 100,000 updates | 0 % |
| Whole block, with an added loss that shows each head where to look, 100,000 updates | at most 9.6 % |
| Query and key only, with the added loss, 100,000 updates | 73 to 99.7 % |
| Value, output and MLP, with query and key written | 45.4 ± 9.9 % |
| MLP only, with all attention weights written | 97.7 ± 2.1 % |
| A plain MLP on 3 x 3 cells with 155,683 weights | 100 % |

The second row is the closest to the setup here. Data, training and evaluation differ in several ways, so the numbers
do not isolate the effect of any one of them. In [1] the training states come from 16 Maze-Hard training mazes, with
64 pairs of states per update and finished states included, and the whole block is trained at once in the second row.
The state is rounded to the values that occur in the written network, and the networks run for 1,800 loops. Here the
training has two steps and uses 3,000 generated mazes for the table and 24 more per network for the attention, a
table in which rare situations are drawn often, and more
updates. The state is rounded to whole numbers. Groups of 50 mazes run until no state changes, for at most 1,800
loops. A maze that still changes then, or has a number that is not finite, counts as not solved.

Other trained systems also come close to solving the benchmark, trained and scored under other conditions. In [3], a
network with 1.8 million weights, trained on sampled shortest paths, reaches 99.8 % on average over three seeds, with
the checkpoint of each run chosen on the test set. In [4], an energy model with 29 trained numbers gives 999 of 1,000
exact answers in each of three runs. In [5], a cellular automaton with about 41,000 weights reaches 86.6 % or 94.7 %
with a single run per maze, depending on the kind of answers and the data augmentation in training.

Training a network on the local steps of an algorithm and then repeating the learned step is a known idea. For
connected graphs with bounded degree and a bounded number of nodes, it is proved in [6, Theorem 6.2] that a graph
neural network built on an ensemble of infinitely wide MLPs, trained on local instructions, can learn to execute
breadth-first search exactly with arbitrarily high probability. A step function makes the local results binary before
they are passed on. In [7], networks with discrete states are trained on the true intermediate states of an algorithm.
Repeating the learned step gives all test answers correctly on larger graphs, for breadth-first search and shortest
paths among others.

## Scope

The networks were tested on 30 x 30 mazes. The result is a count on the test file, not a proof for all mazes of this
size. It says nothing about other sizes or tasks, or about training from mazes and answers alone. The networks were
not tested on Maze-Hard without rounding.

## Files

- `maze_net.py`: the network, the loader of the written weights, a generator of corridor mazes, and the check of
  answers.
- `train_attention.py`, `make_table.py`, `train_table.py`: the two training steps and the table. The commands are in
  the header of each file.
- `evaluate.py`: solves and scores all mazes of a benchmark file and prints the totals. The script used for the test
  has the same scoring. It also checked the files, looked for overlap with the public training file, and saved each
  answer. The benchmark itself is not included.
- `weights/seed11.pt`, `seed12.pt`, `seed13.pt`: the three trained blocks. The embedding and readout tensors in these
  files are unused placeholders. The ones in use are loaded from `weights/written.npz`, the written weights of [1].

`written.npz` and the check of answers are from the repository of [1], under the MIT licence in
`LICENSE-LoopedWSP.txt`.

SHA-256 checksums:

```
5120d52088fb3f8036e62e90103808a79ba58847d8601f9451f40991b0903a62  test.csv of Maze-Hard
cada538a5ca27c9f09bd39ec3fac7b04c397906ba9499d775c55dd0f40dbbc5c  weights/seed11.pt
425fc0f718bc8c6d0c4a7e5e7e27016888ca94d0c4ea4ea0e5be5984115e759b  weights/seed12.pt
892aab5cd5deab0c083cf3083c61dc312bc56f566bdae29c9dc1a04f2b53a7e1  weights/seed13.pt
d6bcb0e0c146b7eb2e594691b2e21a34c35310e3aaebce02ab7949eb5419c215  output file of the test, 3,000 answers
```

The output file contains the test mazes' answers and is therefore not included.

## Use of AI

The code, the networks and the text were made with AI assistance, including Claude (Anthropic).

## References

1. Looped Weight-Space Programming: LLM-Written Transformers for Long Algorithmic Reasoning, arXiv:2612.41432, 2026.
   Training: Section 4 and Appendix E.
2. Maze-Hard, `sapientinc/maze-30x30-hard-1k` on Hugging Face.
3. Lattice Deduction Transformers, arXiv:2605.08605, 2026.
4. Classical Energies Learn to Reason 1,000x Faster than Looped Models, arXiv:2611.17309, 2026. Maze-Hard: Appendix F.
5. Reasoning with Neural Cellular Automata, arXiv:2609.36126, 2026.
6. Learning to Execute Graph Algorithms Exactly with Graph Neural Networks, arXiv:2601.23207, 2026.
7. Discrete Neural Algorithmic Reasoning, arXiv:2402.11628, 2024.
