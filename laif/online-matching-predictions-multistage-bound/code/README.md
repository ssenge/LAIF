# Code

- `verify.py`: values of the bounds of Theorem A and Theorem B, grid checks, exact rational checks of the loss formula and of the bounds for k = 3 and R = 3/5 in [proof.md](../proof.md), exact rational points close to the values of Theorem B for k = 3, 4, 5, and, if scipy is available, linear programs for small explicit instances and for the comparison with [1027]. The optimal values 6/7 (ten supplies) and 49393/57750 (fifteen supplies) are confirmed by exact primal and dual solutions. The first six parts use the Python standard library only. Run `python verify.py` (a few seconds on one core). With `--long` it also solves the linear program of [1027] at n = 200 (about two minutes). The output with `--long` is in `verify.log`.

The reference numbers are those of the [page](../README.md).
