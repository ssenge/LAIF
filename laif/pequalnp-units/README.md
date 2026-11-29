# Units of the open P vs NP effort

Written 29 Nov 2026.

The open P vs NP effort at pequalnp.com [1] cuts its programme into units, each one exact statement in Lean 4. This folder lists the units proved here whose proofs are merged into the effort's proofs repository [1].

| Unit | Statement | Result | Status |
|---|---|---|---|
| [L-meta-67508](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_67508.lean) | The 6 × 6 table with bit pattern 9081301279 has a monotone circuit of at most 21 gates of fan-in two, each gate reading only earlier wires, that is right on the 36 inputs with one active row and one active column | 18 AND/OR gates | Lean |

## The setting

A 6 × 6 table T with entries T(i, j) in {0, 1} is given by a number: T(i, j) is bit 6i + j of it. The circuit has twelve inputs, six row wires x₀, …, x₅ and six column wires y₀, …, y₅. On the input for cell (u, v), exactly x_u and y_v are 1. The circuit *represents* T when its output on that input is T(u, v), for all 36 cells. Gates are AND or OR with at most two inputs, and gate j reads only the inputs and gates before it.

Each such table is one cell of the effort's census of the least sizes of such circuits.

## L-meta-67508

The table 9081301279 has these sets of active columns per row:

| Row | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| Columns | 0, 1, 2, 3, 4 | 2, 5 | 1, 3, 4 | 1, 4 | 0, 2, 3, 4 | 3 |

**Construction.** On these inputs an OR of row wires is 1 exactly on the cells of those rows, and an AND of such an OR with a column wire picks the cells of that column. For each column j, let R_j be its set of active rows. The circuit builds the ORs of the sets R_j as chains that share their prefixes (seven OR gates), takes the AND of each with its column wire (six AND gates), and joins the six results with five OR gates. That makes 18 gates, against the 21 that the unit allows.

**Lean.** The file states the unit word for word and proves it by giving the 18 gates and checking every condition by kernel evaluation (`decide +kernel`): the gates are AND or OR with at most two inputs, each reads only earlier wires, the size is at most 21, and the output is right on all 36 inputs. A short lemma in the file turns a Boolean check of the gate types into the monotonicity condition. `#print axioms` shows `propext` and `Quot.sound` only. The file builds inside the effort's Lean project, which provides the definitions it imports (`PEqualNP.Defs`).

## References

1. Open P vs NP effort, https://pequalnp.com, with the proofs repository https://github.com/open-goat/pequalnp-proofs (2026).
