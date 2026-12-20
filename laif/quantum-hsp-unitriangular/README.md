# Hidden subgroups of the unitriangular group U₄(F_p) in time Õ(√p)

Written 26 Nov 2026.

The group U₄(F_p) of upper unitriangular 4 × 4 matrices over F_p has order p⁶ and nilpotency class 3. It is the smallest unitriangular group of class 3. For the hidden subgroup problem (HSP) over it, efficient quantum algorithms are known only for bounded p, from the nilpotent-group algorithm of [3]. For large p, [1] reduces the problem to two hard cases and shows where the pretty good measurement fails on them. To our knowledge no algorithm with time polynomial in log p is known.

Here the two hard cases are solved in time Õ(√p), by amplitude amplification over the single unknown that blocks the semidirect-product algorithm of [2].

**Theorem 1.** For primes p ≥ 5 there is a quantum algorithm that solves the HSP over U₄(F_p) with bounded error. It makes O(√p · polylog p) queries to the hiding function and uses O(√p · polylog p) further gates.

Since |U₄(F_p)| = p⁶, this is time |G|^{1/12+o(1)}. The query complexity of the HSP is polylog |G| for every group [7], so the comparison is about time. The reduction of [1] combined with quantum collision finding for p-to-1 functions [6] finds the hard cases in time Õ(p^{5/3}) with quantum random access memory, and the algorithm of [3] runs in time p^{O(p log p)} for these groups.

Status: Lean, assuming the cited results as named hypotheses ([1, Proposition 2], [2, Theorem 6], [5] and amplitude amplification [4]) in a cost model (Section 4). Lemmas 2 and 3, the correctness of the search over the direction and the cost bound O(√p polylog p) are checked in Lean (`lean/UnitriHSP.lean`, `lean/UnitriHSPMain.lean`), and the group-theoretic steps by brute force for p = 5 and p = 7 (`sim/reduction_check.py`).

## Before and after

| Problem | Previous best bound | This work |
|---|---|---|
| HSP over U₄(F_p), p prime, large (time) | Õ(p^{5/3}) with quantum random access memory, implied by [1] with [6]; p^{O(p log p)} [3] | Õ(p^{1/2}), no quantum random access memory |

## 1. Notation

Write an element as g = (b₁, z, c₂, b₂, c₁, a) for the matrix with first row (1, b₁, b₂, a), second row (0, 1, z, c₁) and third row (0, 0, 1, c₂). Then:

- The superdiagonal (b₁, z, c₂) is additive under multiplication, so g ↦ (b₁, z, c₂) is a homomorphism onto F_p³.
- K = {b₁ = c₂ = 0} is the abelian normal subgroup of the top-right 2 × 2 block, K ≅ F_p⁴, and U₄/K ≅ F_p² through (b₁, c₂).
- For p ≥ 5 every element other than the identity has order p.

For a direction δ ∈ F_p² \ {0}, let F_δ be the preimage of the line F_p·δ. It is a subgroup of order p⁵, K is normal in it, and F_δ = K ⋊ ⟨d⟩ for any d ∈ F_δ \ K, so F_δ ≅ F_p⁴ ⋊ Z_p.

## 2. The hard cases

The algorithm of [1, Proposition 2] runs in time polylog p. It finds H, or it reduces to one of two cases:

1. H = ⟨h⟩ is cyclic of order p, or trivial.
2. H = ⟨h₀, h₁⟩, where h₁ ∈ U₄′ is known and h₀ commutes with h₁.

In both cases it handles h ∈ K, h in the Heisenberg subgroup {z = 0} and the axis directions b₁ = 0 or c₂ = 0, by the algorithm of [2] for F_(1,0) and F_(0,1) and the algorithm of [5] for the Heisenberg group of order p⁵. What remains is the case where the entries b₁ and c₂ of h (resp. h₀) are both nonzero. This is where the pretty good measurement fails [1, Section 5].

**Lemma 2.** Let b₁ and c₂ of h be nonzero and r = c₂/b₁. In case 1, H ≤ F_(1,r), and H ∩ F_(1,s) is trivial for every s ≠ r. In case 2 with h = h₀, H ≤ F_(1,r), and H ∩ F_(1,s) = ⟨h₁⟩ for every s ≠ r.

*Proof.* The powers h^k have superdiagonal k·(b₁, z, c₂), so for k ≢ 0 they lie in F_(1,s) exactly when s = r. In case 2 every element of H is h₀^k h₁^j with h₁ ∈ U₄′ ≤ K, and the same argument applies. ∎

**Lemma 3.** Conjugation σ_r by diag(1, 1, 1, r) is an automorphism of U₄ that maps F_(1,r) onto F_(1,1).

*Proof.* It multiplies the entry in row i and column j by t_i/t_j, so it fixes b₁ and divides c₂ by r. ∎

## 3. The algorithm

For a candidate r ∈ F_p^*, restrict the hiding function f ∘ σ_r^{−1} to the fixed group F_(1,1) ≅ F_p⁴ ⋊ Z_p. It hides σ_r(H ∩ F_(1,r)). The algorithm of [2, Theorem 6] for F_p^m ⋊ Z_p with fixed m and any action finds this subgroup with bounded error in time polylog p. By Lemma 2 its output contains an element outside the known part (trivial in case 1, ⟨h₁⟩ in case 2) only when r is the right ratio. One query, f(x) = f(e), verifies such an element.

So the right ratio is the unique marked item among the p − 1 candidates, and a run marks it with probability at least 2/3. Amplitude amplification with unknown success probability [4] finds it after O(√p) coherent runs, each of cost polylog p. If no run succeeds, H is trivial in case 1 and H = ⟨h₁⟩ in case 2. For the right r the run of [2] returns σ_r(H), and σ_r^{−1} gives H.

## 4. Lean

`lean/UnitriHSP.lean` (Lean 4, Mathlib, standard axioms only, `lean/axioms.txt`) works in the coordinates of Section 1 over `ZMod p`, p prime:

- `mul_eq_matrix`: the coordinate product is the matrix product;
- `pw_b1`, `pw_c2`, `pw_inF_iff`, `direction_unique`: a power h^k with k ≢ 0 lies in F_(1,s) exactly when s·b₁ = c₂, and for b₁ ≠ 0 only one s works (Lemma 2, case 1);
- `inF_mul_K`: multiplying by an element of K does not change membership in F_(1,s) (Lemma 2, case 2);
- `inF_mul`: F_(1,s) is closed under the product;
- `sigma_mul`, `sigma_eq_conj`, `sigma_inF`: σ_r is conjugation by diag(1, 1, 1, r), respects the product and maps F_(1,r) onto F_(1,1) (Lemma 3);
- `example_instance`: for p = 5 an element with b₁ = 2, z = 1, c₂ = 1 lies in F_(1,3) and not in F_(1,2), so the notions are not vacuous.

`lean/UnitriHSPMain.lean` (standard axioms only, `lean/axioms.txt`) proves the cost bound of Theorem 1 in the shared-budget form (one budget B for the reduction and the solver calls, no overhead for state preparation and reflections) from the cited results. The model: a procedure is a normalized expectation over its outcomes together with an upper bound on its expected cost (queries and further gates). The cited results enter as hypotheses on such procedures, each a `def ... : Prop` and an argument of the theorem: `HSPReduction` (the reduction of [1, Proposition 2]: with solvers for the two easy branches it outputs the hidden subgroup or a residual oracle with a reconstruction map, with probability at least 9/10 and cost at most B), `HSP_FpmZp` ([2, Theorem 6]), `HSP_Heisenberg` ([5]) and `BBHT_unknown` (amplitude amplification with unknown success probability [4]: expected calls at most C√(N/M) for M marked items among N).

**Assuming**, as stated in Lean: `HSPReduction` uses one budget B for the reduction itself and for the calls to the two solvers `HSP_FpmZp` and `HSP_Heisenberg`: the cost of the reduction is at most B, and each solver is assumed to cost at most B. `BBHT_unknown` bounds the number of calls of the amplifier (at most C√(N/M) times the cost of one test) and charges nothing for state preparation and reflections; the cost bound of Theorem 1 therefore counts calls to the primitives, each costing at most c₀ (log p)^k.

- `lemma2_case1`, `lemma2_case2`, `lemma2_cyclic`, `lemma2_pair`: Lemma 2 for subgroups (the cyclic case and the case with a known part), with `remaining_direction` and `marked_unique`: the direction r = c₂/b₁ is the only marked candidate.
- `line_split`, `conjugate_line`, `restricted_hides`, `undo_hiddenAt`, `output_correct`: F_(1,s) is a semidirect product F_p⁴ ⋊ Z_p, σ_r maps F_(1,r) onto F_(1,1), the restricted oracle hides the image of H ∩ F_(1,r), and σ_r^{-1} recovers H.
- `verify_sound`, `verify_complete`, `wrong_output`, `trial_zero`: a verified witness is accepted exactly at the marked direction; a wrong direction never passes.
- `algorithm_success`, `algorithm_cost`, `hsp_total_cost`: the algorithm (reduction, amplification over the p − 1 directions, one fresh run at the selected direction) is correct with probability at least 2/3 and its expected cost is at most (2C + 3) c₀ √p (log p)^k when every primitive costs at most c₀ (log p)^k.
- `unitriangular_hsp`: the cost bound in this shared-budget form, for p ≥ 5 prime, every oracle f and every hidden subgroup H of U₄(F_p): the output equals H with probability at least 2/3 and the expected cost is at most (2C + 3) c₀ √p (log p)^k.
- Non-vacuity: `unitriangular_hsp_content` gives, for p = 5, explicit procedures that satisfy `HSPReduction`, `HSP_FpmZp`, `HSP_Heisenberg` and `BBHT_unknown` (a table look-up of cost 5⁶ and an exact amplifier), a cyclic instance whose marked direction is 3 (slope 2 returns only the identity), and shows that an incorrect reduction returning the trivial subgroup fails on it. `marked_content` and `hsp_total_cost_content` show that the marking and the cost bound can fail without their hypotheses.


`lean/Units/` (standard axioms only, `lean/axioms.txt`) holds the supporting steps of the Lean statement over `ZMod p`: `T04_Codec` (binary encoding of the group elements of U₄(p): decoding returns the element, the encoding is injective, the limb is the coordinate, and the bit oracle of a function agrees with it on encodings); `T07_Prep`, `T07_PrepA` to `T07_PrepF` (a circuit of X, CNOT, Toffoli and rotation gates prepares from the zero state the uniform superposition (p−1)^{−1/2} Σ_{r=1}^{p−1} |r⟩ on w = wid p qubits with all other qubits returned to zero: permutation gates and controlled rotation blocks, control ladders, prefix counts and rotation angles, one rotation stage, all stages, normalisation and the first and last gate); `T09_a_VerifyLogic` (the acceptance test on generators: membership in ⟨h₁⟩ is the linear test b₁ = z = c₂ = 0 with the (b₂, c₁, a) proportionality, `accept_sound`, `accept_complete`, `accept_instance`); `T12_Circ`, `T12_Subst`, `T12_Post` (circuits made of instructions and oracle queries act on amplitude vectors as permutations of the basis states, relocation and block extension; replacing an oracle query by a classical lookup gadget with one query to the real oracle; classical post-processing of a measured register as a push-forward of the outcome distribution). Definitions of the oracle model used by these modules are in `lean/Targets/`.

## 5. Script

`sim/reduction_check.py` checks by brute force, for p = 5 and p = 7, all of the following:

- the group law and that every element has order dividing p;
- that K is abelian and normal;
- that F_(1,r) is a subgroup of order p⁵ and σ_r maps it onto F_(1,1);
- for every element h with b₁, z and c₂ all nonzero (8000 elements for p = 5, 74088 for p = 7), that ⟨h⟩ lies in F_(1,r) exactly for r = c₂/b₁ and meets every other F_(1,s) trivially;
- on 200 random instances of case 2, that H meets F_(1,s) in ⟨h₁⟩ for s ≠ r.

## 6. Limits

- The algorithm is not polynomial in log p. A polynomial-time algorithm would have to find the ratio r, the image of H in U₄/K ≅ F_p², directly. That is the question of producing coset states of HK, and it remains open.
- The run on F_(1,1) uses [2, Theorem 6] with m = 4. There Z_p acts on K by one Jordan block of size 3 and one of size 1, so F_(1,1) has class 3, while F_(1,0) and F_(0,1) have class 2.
- Not formalized: the reduction of [1], the algorithms of [2] and [5] and amplitude amplification [4] themselves; they enter as the named hypotheses above. The cost model is an abstract expectation with a cost bound, not a circuit model. The Lean bound is on the expected number of queries and further gates for one prime p, with constants that are uniform in p exactly when the constants of the named hypotheses are; the cost is not tied to queries and gates separately in the model. `hsp_total_cost_content` also shows that the cost bound fails for an expected cost `E` that violates `hE`.

Modules `lean/U03T1_*` (Lean: cost model with named primitive costs): the algorithm of Theorem 1 as a randomized procedure that carries separate counters for queries to the hiding function and for further gates (`U03T1_Model`, `U03T1_Cited`, `U03T1_Alg`), correctness of its stages (`U03T1_Correct`, `U03T1_Group`, `U03T1_Gd`), the amplified solver with a one-sided check (`U03T1_Solve`), the gate and query accounting (`U03T1_Cost`) and the theorem for all primes p ≥ 5 for the explicitly defined procedure `algBox` with its law `algLaw` (`U03F_Main.theorem1_hsp_explicit`: success probability at least 0.76 and query and gate counts at most c √p λ^κ, where the counts of `algBox` are fixed by definition from the primitive costs, `U03F_Main.algBox_costs_not_free`; the arithmetic is in `U03T1_Main`), with a non-vacuity instance and the failure without the hypotheses (`U03T1_Nonvac`). The existential forms `U03T1_Main.theorem1_hsp` and `U03T1_Main.unitriangular_hsp_explicit` take the primitive costs for all real ℓ as a hypothesis, which no constant `cmul ≥ 1` satisfies (`U03F.prim_all_reals_false`); they are not part of the statement of Theorem 1, which is cited through `U03F.algBox_spec`, `U03F.theorem1_hsp_explicit` and the `U03Q_Main` statements below, with primitive costs for ℓ ≥ 0. The primitives are the gate costs of addition, multiplication and zero test on ℓ-bit numbers (`U03T1_Cost.Prim`) and three named hypotheses `def ... : Prop`: the reduction of [1, Proposition 2 with Section 4.4 and Propositions 3, 5, 6, 7, 8] (`CitedR`), the algorithm of [2, Theorem 6] for F_p⁴ ⋊ Z_p (`CitedB`) and amplitude amplification with unknown success probability [4] (`CitedQ`).

Modules `lean/U03CM_*` (Lean: cost model with named primitive costs): a second accounting of Theorem 1 with two counters for the reduction, the search over the nonzero slopes and a fresh run (`U03CM_Counts`, `U03CM_Search`), and the total (`U03CM_Main`): for a bound B = c (log p)^k of the cited procedures, the query bound has degree 2k in log p and the further gate bound has degree 4k, with constants independent of p. The primitives are named hypotheses: the reduction, residual oracle and decoding [1, Proposition 2], the semidirect product solver [2, Theorem 6], the order p⁵ solver [5, Theorem 1], amplification with unknown success probability [4, Theorem 3], and the local costs of arithmetic, label comparison, preparation and reflection [8, 9].

Modules `lean/U03F_Main` and `lean/U03Q_Main` (Lean: cost model with named primitive costs): Theorem 1 for the explicitly defined algorithm `algBox` with its law `algLaw`, for every prime p ≥ 5. `U03F.algBox_spec` and `U03F.theorem1_hsp_explicit` give success probability at least 76/100 and query and gate counts at most c √p λ^κ with c and κ independent of p, from the three named hypotheses `CitedR` ([1, Proposition 2 with Section 4.4 and Propositions 3, 5, 6, 7, 8]), `CitedB` ([2, Theorem 6]) and `CitedQ` ([4]) and primitive gate costs for ℓ ≥ 0. `U03Q_Main` shows that the statement has content for every p ≥ 5: with m = 6 ⌈log₂ p⌉ label bits, an injective hiding function `injHide p` that hides the trivial subgroup and is not constant (`injHide_injective`, `injHide_hides`, `injHide_not_const`) and the table primitives `tablePrims p m` satisfy `PrimsSpec`, and `algBox_spec_nonvac_all` gives the success probability at least 76/100 and the explicit query and gate bounds of `algBox_spec`. `nonvac_citedR_of`, `nonvac_citedB_of` and `algBox_spec_cited_all` show that `CitedR`, `CitedB` and `CitedQ` hold simultaneously (table reduction, five-generator solvers, exact search), so the hypotheses are satisfiable, with costs declared by the instance. `theorem1_hsp_nonvac` states the polynomial form with explicit constants: for every prime p ≥ 5, success probability at least 76/100 and declared query and gate counts at most 240000 √p λ² (c = 240000, κ = 2). The declared counts are not free: `U03F.algBox_cap_fail` (p = 5) and `U03Q.algBox_cap_fail_7` (p = 7, m = 18) replace the search cap by 100, which keeps `PrimsSpec` and violates the explicit query bound (declared count 4635 against a bound below 2161 for p = 5).

Module `lean/U03Q_Main`, separated overheads (Lean: cost model with named primitive costs): `HSPReductionS` is the reduction of [1, Proposition 2] with its own overhead Br and k calls of the two solvers of cost at most Bs (cost at most Br + k Bs, success probability at least 9/10), and `BBHT_src` is amplification with unknown success probability [4, Theorem 3] that charges the test cost D and a per-iteration overhead R for state preparation over the p − 1 candidates and the two reflections (`BBHT_unknown_of_src` recovers `BBHT_unknown` for R = 0, `HSPReduction_of_S` and `budget_condition_iff` relate the forms). `unitriangular_hsp_src` is Theorem 1 in this cost model: if Br, Bs and R are at most c₀ (log p)^k₀, the algorithm outputs H with probability at least 2/3 and its expected cost is at most (3C + k + 3) c₀ √p (log p)^k₀, for p ≥ 5 prime, every oracle f and every hidden subgroup H. `unitriangular_hsp_src_content` gives a p = 5 instance (zero-overhead table reduction, table solvers, an exact amplifier with R = 1) in which all hypotheses and the conclusion hold, and `redCall_valid` and `redCall_fails_old` give a reduction that satisfies `HSPReductionS` with Br = 5⁶ and k = 1 and violates the shared-budget `HSPReduction` at budget 5⁶ (its cost is 2 · 5⁶), so the separated form is strictly more permissive than the shared-budget one.


Modules `lean/U03M1_Main`, `U03M1_MainPrep`, `U03M1Axioms`, `U03M1AxiomsPrep`, `U03M1AxiomsMain` and `U03M1AxiomsMainPrep` (standard axioms only): the axiom check of the supporting units of `lean/Units/`. `U03M1Axioms` and `U03M1AxiomsPrep` hold the `#print axioms` lines of the 106 theorems of `T12_Circ`, `T12_Subst`, `T12_Post`, `T07_Prep` and `T07_PrepA` to `T07_PrepF`: each output lists only `propext`, `Classical.choice` and `Quot.sound`, or a subset of them, and none lists `sorryAx`. `U03M1AxiomsMain` and `U03M1AxiomsMainPrep` hold the lines for `substC_run`, `post_process` and the instances and failing cases below. Instances: `substC_run_nonvac` (the substitution lemma for the empty circuit, m = 0), `post_process_nonvac` (post-processing with k = k' = 0 and F = id) and `prep_uniform_nonvac` (the uniform preparation for p = 5). Failing cases: `post_process_wrong_F` (a map other than the one of the circuit makes the post-processing formula false), `substC_run_needs_hFG` (for an oracle pair with Or (FΦ z) ≠ G z the conclusion of the substitution lemma fails on a one-query circuit) and `prep_uniform_not_initial` (the prepared state has amplitude zero on the all-zero string, so the statement cannot hold with the initial state in place of the uniform one).

Modules `lean/U03M2_Lin`, `U03M2_Reloc`, `U03M2_Sub`, `U03M2_Gad`, `U03M2_Ctl`, `U03M2_Main`, `U03M2_Nonvac` and `U03M2Axioms` (standard axioms only): substitution of the queries of a circuit by gates, with a control register that holds the ratio. `run_sum` and `run_smul` show that the run of a circuit is linear in the amplitude vector. `substCtl_run` replaces every query of a circuit S by a lookup of a function that depends on the content ρ of a register `ctl`: on every state whose support lies on `ctl` = ρ, the substituted circuit with the oracle Or runs as S with the oracle G ρ, where Or (F ρ z) = G ρ z; `substCtl_run_sum` is the form for a superposition, a sum over ρ. `substSub_run` replaces every query by a reversible circuit that computes the oracle, and `substCtlSub_run` and `substCtlSub_run_sum` combine the two steps. `queries_substCtl`, `length_substCtl`, `wf_substCtl`, `queries_substSub`, `length_substSub` and `wf_substSub` bound the queries, the length and the well-formedness of the results, and `queries_substCtlSub` (the product of the numbers of queries of S and of R), `length_substCtlSub` (at most |S| + queries(S) (2 |cs| + |R|)) and `wf_substCtlSub` do so for the combination. The hypothesis `QAvoid ctl` on every instruction of S (no query input register meets the control register `ctl`) is part of the statement of each of these theorems, next to `FrozenBy ctl` (no query output register meets `ctl`). A query input register that meets `ctl` puts two lookup qubits on one circuit qubit, so the relocation of the lookup registers is not injective (`overlap_embed_merges`). The theorems therefore apply to circuits whose query input registers are disjoint from the register of the ratio; this disjointness is a condition on the circuit of Theorem 1 and is not derived in these modules. Instances: `nonvac_substCtl`, `nonvac_substSub`, `nonvac_substCtlSub` (one control qubit, F ρ z = z xor ρ; `SB_avoid` verifies `QAvoid`) and `nonvac_run_sum`. Failing cases: `fail_substCtl` (the identity fails on a state whose support is off `ctl` = ρ) and `fail_substSub` (a wrong circuit for the oracle).

Modules `lean/U03M3_Comp`, `U03M3_Eq`, `U03M3_Math`, `U03M3_Reg`, `U03M3_Main` and `U03M3Axioms` (standard axioms only; Assuming the named hypothesis `MulModCirc c`): the reversible glue of the circuit model. `MulModCirc c` states, for every prime p ≥ 5 and ℓ = wid p, that the product modulo p of two ℓ-bit numbers is computed into a clean register by a circuit of X, CNOT and Toffoli gates with clean ancillas, of size at most c ℓ² + c; it is the classical schoolbook multiplication with reduction, simulated reversibly, and it is not instantiated in these modules. From it, `twistCirc` gives a circuit of size at most `twC c` ℓ² + `twC c` that maps the bits of (r, g) to the encoding of `twist r g`, which equals σ_{r⁻¹}(g) (`twist_eq_sigma`), and `acceptCirc` gives a circuit of size at most `acC c` ℓ² + `acC c` that computes the acceptance bit `acceptBit` of r, a generator g and the known part h₁. Proved without `MulModCirc`: `acceptBit_iff` (the bit on the encodings is true iff the twisted candidate lies in F_(1,r) and not in the known part ⟨h₁⟩), `inKnown_iff_minors` (membership in the known part is the vanishing of b₁, z and c₂ together with the vanishing of the three 2 × 2 minors of the triples (b₂, c₁, a) of x and h, and a zero triple of h forces a zero triple of x), `accept_iff_bits` (the acceptance of a list of six generators is the disjunction of the classical bit and the label test f' 1 = f' (cand r g_i)) and `eqCirc` (a circuit of at most 6ℓ + 2 gates on 3ℓ + 1 qubits that tests the equality of two ℓ-bit strings; `eqCirc_zero` is the case ℓ = 0). Instances and boundary cases at p = 5: `acceptBit_true_five`, `acceptBit_false_five`, `twist_two_ne` and `twist_variant_ne`. The circuit statements `twistCirc` and `acceptCirc` hold relative to `MulModCirc c`.

## Status of the hypotheses

- **The cost fields of this model are declared in the model.** A procedure of the model (`Box`, `Prog`) carries its query count, gate count and expected cost as fields (`Box.q`, `Box.g`, `Prog.cost`); the model does not tie them to the oracle accesses of the procedure, and the primitive prices (`Prim`, `PrimsSpec`, the counters of `U03CM_Counts`) are declared the same way. The cost bound of Theorem 1 is therefore a bound on the declared costs, given the declared costs of the cited procedures; it is not a bound derived from a circuit or query model. The instances named above (table look-up reduction and solvers, exact amplifier) show that the hypotheses are satisfiable, with costs declared by the instance.
- **Cited results of other papers.** `CitedR` and `HSPReduction`, `HSPReductionS`: the reduction of [1, Proposition 2, with Section 4.4 and Propositions 3, 5, 6, 7, 8], a 2026 preprint; the quantified Lean statement (for every p ≥ 5, every f and every hidden subgroup, with cost and success probability) is our form. `CitedB`, `HSP_FpmZp`: [2, Theorem 6], specialised by us to the family of semidirect products that occur. `HSP_Heisenberg`: [5]. `CitedQ`, `BBHT_unknown`, `BBHT_src`: amplitude amplification with unknown success probability [4, Theorem 3], as a specification of the output law (`CitedQ`) or with the overheads D and R charged separately (`BBHT_src`).
- **Model definitions.** `Prim`, `PrimsSpec` (the cited solvers and the search packaged as data of the reduction), the counters `Within B` of `U03CM_Counts`, and the price records. `HSPReductionS` and `BBHT_src` are our separated forms of [1] and [4], and they reduce to the shared-budget forms `HSPReduction` and `BBHT_unknown` (`BBHT_unknown_of_src`, `HSPReduction_of_S`).
- **Open.** The reduction of [1], the algorithm of [2, Theorem 6] and the algorithm of [5] as programs in a query or circuit model, a derivation of `HSPReduction` for all solver pairs from the stage lemmas of `U03T1_Correct` in the program model, amplitude amplification [4] in a query model, and the expected (not worst-case) form of the cost bound.

## References

1. D. Poquillon. Perspectives on the hidden subgroup problem over unitriangular groups. arXiv:2611.23590 (2026).
2. D. Bacon, A. M. Childs, W. van Dam. From optimal measurement to efficient quantum algorithms for the hidden subgroup problem over semidirect product groups. FOCS 2005, arXiv:quant-ph/0504083.
3. M. Imran, G. Ivanyos. Zero sum subsequences and hidden subgroups. arXiv:2304.08376 (2023).
4. G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation. Contemporary Mathematics 305 (2002), arXiv:quant-ph/0005055.
5. H. Krovi, M. Rötteler. An efficient quantum algorithm for the hidden subgroup problem over Weyl-Heisenberg groups. Quantum Information and Computation 8 (2008), 330-351.
6. G. Brassard, P. Høyer, A. Tapp. Quantum cryptanalysis of hash and claw-free functions. LATIN 1998, arXiv:quant-ph/9705002.
7. M. Ettinger, P. Høyer, E. Knill. The quantum query complexity of the hidden subgroup problem is polynomial. Information Processing Letters 91 (2004), arXiv:quant-ph/0401083.

## Use of AI

The algorithm, the analysis, the script and this text were produced with the help of Claude Opus 5.5.
