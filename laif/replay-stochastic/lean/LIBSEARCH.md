# Library search for general lemmas
| Lemma | Words | Result |
|---|---|---|
| splitting a permutation of Fin (k+1) into the image of 0 and the rest | "perm card last", "decomposeFin" | Mathlib `Equiv.Perm.decomposeFin`, used |
| shattering by set families | "shatters", "shatters inter", "vcDim" | Mathlib `Finset.Shatters` is for finite families of finsets only; the class here is a set of sets, so the VC bound is stated directly |
| closure operator of an intersection-closed class | "ClosureOperator" | Mathlib `ClosureOperator` needs the whole space closed, which fails here; `clos` is a plain intersection |
| free sequences for a closure, orders counted | "free sequence", "extreme points closure" | none |
