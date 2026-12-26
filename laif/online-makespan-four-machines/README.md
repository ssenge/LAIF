# Online makespan minimization on four identical machines: a lower bound of 730721651/421779125

Posted 2026-12-26.

## Result

| Question | Result | Status |
|---|---|---|
| Lower bound on the competitive ratio of deterministic online makespan minimization on m = 4 identical machines | no deterministic algorithm has ratio below 730721651/421779125 = 1.73247467..., shown by an explicit adversary tree with integer job sizes | Empirical.exhaustive (every machine choice at every node of a finite tree checked in exact integer arithmetic) |

The previous bound is 14350/8283 = 1.73246408 [1]; the value here is larger by about 1.06 · 10⁻⁵. The best known upper bound for
four machines is 26/15 = 1.7333 [1], and the optimal ratio is not determined. The result is a small improvement of the lower end.

## Model

Jobs with positive integer sizes arrive one by one. The algorithm assigns each job irrevocably to one of four machines when it
arrives. The sequence may end after any job. The ratio at a node is the maximum machine load divided by the offline optimum
makespan of the jobs seen so far; the adversary chooses the next job after seeing the algorithm's earlier assignments.

## The adversary tree

`adversary.json` holds a tree of 1009 nodes (the root is given by `root`). Node `i` carries the size `job` of the job that
arrives at it, an offline assignment `opt` of all jobs seen so far (including this one) to the four machines, which gives
an upper bound on the optimal makespan, and the list `next` of pairs (load of the machine that received the job before it
arrived, child node). Because the machines are identical, the continuation depends only on the load of the chosen machine.
If no child is listed for a load, the adversary stops there. Every root-to-leaf path has 29 jobs: a fixed prefix of 20 jobs, then
branching in the later layers; 660 distinct sizes occur.

## Verification

`python check.py adversary.json first` plays every algorithm choice against the tree in exact integer and fraction
arithmetic. At each node it re-sums the stored offline assignment against exactly the jobs seen so far (the optimum is
at most the makespan of that assignment), and takes the minimum, over all machine choices of the algorithm, of the maximum of
the ratio at the node and the value of the continuation. It reports the game value 730721651/421779125, with 2892 stopping
moves, none below the value. The tight stop is at job 12: a job of size 657885052 placed on a machine of load 803558250
against an offline optimum of at most 843558250. The same script also plays 100000 random strategies on labelled
machines, without using the identical-machine reduction, and none falls below the value.

The tree has the structure of the construction in [1] (seven layers of four jobs plus a final job, a fixed prefix, branching in
layers 5 and 6) with the job sizes re-chosen at finer resolution (sizes in units of 10⁷: 4, 18.567, 57.789 three times, 65.789, 282.107,
788.476 three times, 904.053 for the prefix, against 4, 19, 59, 67, 286, 800, 918) and with continuations that depend more finely on the state.

## Scope

Only a lower bound for deterministic algorithms and m = 4 is given. No algorithm and no bound for other m is claimed.

## References

[1] Lower bounds above sqrt(3) for online makespan minimization on four identical machines, arXiv:2611.10440.
