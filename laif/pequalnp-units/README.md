# Units of the open P vs NP effort

Written 29 Nov 2026.

The open P vs NP effort at pequalnp.com [1] cuts its programme into units, each one exact statement in Lean 4. This folder lists the units proved here whose proofs are merged into the effort's proofs repository [1].

| Unit | Statement | Result | Status |
|---|---|---|---|
| [L-meta-67508](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_67508.lean) | The 6 × 6 table 9081301279 has a monotone circuit of at most 21 gates of the kind below | 18 AND/OR gates | Lean |
| [L-meta-68526](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_68526.lean) | The 6 × 6 table 10160997573 has a monotone circuit of at most 19 gates of the kind below | 18 AND/OR gates | Lean |
| [L-meta-65764](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_65764.lean) | The 5 × 5 table 20395235 has a monotone circuit of at most 17 gates of the kind below | 16 AND/OR gates | Lean |
| [L-meta-68656](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_68656.lean) | The 6 × 6 table 23600191358 has a monotone circuit of at most 23 gates of the kind below | 21 AND/OR gates | Lean |
| [L-meta-80934](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_80934.lean) | The 6 × 6 table 53548946731 has a monotone circuit of at most 18 gates of the kind below | 18 AND/OR gates | Lean |

## The setting

An n × n table T with entries T(i, j) in {0, 1}, here with n = 5 or 6, is given by a number: T(i, j) is bit ni + j of it. The circuit has 2n inputs, n row wires x₀, …, x_{n−1} and n column wires y₀, …, y_{n−1}. On the input for cell (u, v), exactly x_u and y_v are 1. The circuit *represents* T when its output on that input is T(u, v), for all n² cells. Gates are AND or OR with at most two inputs, and gate j reads only the inputs and gates before it.

Each such table is one cell of the effort's census of the least sizes of such circuits.

## The construction

On these inputs an OR of row wires is 1 exactly on the cells of those rows, and an AND of such an OR with a column wire picks the cells of that column. Group the columns by their sets of active rows. For each group, the circuit ORs its column wires, builds the OR of its row set as a chain that shares prefixes with the chains already built, and takes the AND of the two; a group whose row set is a single row needs no OR chain, and a group whose row set is every row needs no AND. One final chain of ORs joins the groups. The same construction with the roles of rows and columns exchanged is also tried, and the smaller circuit is kept.

**L-meta-67508.** The rows of 9081301279 have the active columns {0, 1, 2, 3, 4}, {2, 5}, {1, 3, 4}, {1, 4}, {0, 2, 3, 4} and {3}. Grouped by columns, the circuit has seven OR gates in the shared row chains, six AND gates and five OR gates in the final chain: 18 gates, against the 21 that the unit allows.

**L-meta-68526.** The rows of 10160997573 have the active columns {0, 2}, {0, 1, 4}, {3}, {0, 3, 5}, {0, 2, 3, 4} and {0, 3}. Grouped by rows, the circuit has 18 gates, against the 19 that the unit allows.

**L-meta-65764.** The rows of the 5 × 5 table 20395235 have the active columns {0, 1}, {0, 1, 2}, {0, 2, 3}, {1, 2, 3} and {0, 1, 4}. The circuit has 16 gates, against the 17 that the unit allows.

**L-meta-68656.** The rows of 23600191358 have the active columns {1, 2, 3, 4, 5}, {0, 2, 3, 4}, {0, 2, 5}, {0, 1, 3, 5}, {1, 2, 3, 4, 5} and {0, 2, 4}. Grouped by rows, the circuit has 21 gates, against the 23 that the unit allows.

**L-meta-80934.** The rows of 53548946731 have the active columns {0, 1, 3, 5}, {2, 4}, {0}, {0, 4, 5}, {0, 1, 2, 4, 5} and {0, 4, 5}. Grouped by columns, the circuit has 18 gates, which meets the bound of 18 that the unit allows.

## Lean

Each file states its unit word for word and proves it by giving the gates and checking every condition by kernel evaluation (`decide +kernel`): the gates are AND or OR with at most two inputs, each reads only earlier wires, the size is within the bound, and the output is right on all n² inputs. A short lemma in each file turns a Boolean check of the gate types into the monotonicity condition. `#print axioms` shows `propext` and `Quot.sound` only, for every theorem here. The files build inside the effort's Lean project, which provides the definitions they import (`PEqualNP.Defs`).

## References

1. Open P vs NP effort, https://pequalnp.com, with the proofs repository https://github.com/open-goat/pequalnp-proofs (2026).
