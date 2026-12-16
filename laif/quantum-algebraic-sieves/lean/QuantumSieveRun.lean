import Mathlib
import QuantumSieveAll
/-! Runs of algebraic sieves over a field of characteristic two.

A run is the indicator of a sum of `2^L` terms, one for each subset `A` of the `L` labels. The term of `A`
adds the monomials of all walks whose labels lie in `A`. The walks, the labels of a walk for a given
partition and the monomials are explicit data of a `RunModel`. The model records the structure used by
the sieves: a walk whose labels are pairwise distinct and cover all labels is a solution that is
admissible for the partition, and every walk with a repeated label is paired with a distinct walk of the
same monomial and the same label set.

Proved here: in characteristic two the sum of the `2^L` terms equals the sum over the labelled solution
walks (inclusion and exclusion), the sum vanishes when no solution exists, it is nonzero with
probability at least `1/2` over the field values when the partition is admissible for a solution and the
field has at least twice as many elements as the degree, and the run is marked with probability at
least `P/2` over partition and field values when a solution exists and an admissible partition has
probability at least `P`.

The search bound of [3] is the named hypothesis `BBHT`, stated for explicit quantum search algorithms
(a unit vector, phase oracle uses and unitaries). The probability of [2, Lemma 7] for k-path is the named
hypothesis `KPathLemma7`. The Hamiltonicity probability is proved: it is `hamP` through the counting
theorem `ham_partition_count`. The final theorems `ham_run_cost` and `kpath_run_cost` combine the
search bound, the marked fraction and the exponents of `QuantumSieve` and `QuantumSieveAll`; the number
of oracle uses times `2^L` is bounded by a polynomial times `(8/3)^(n/2)`, respectively
`(8/3)^(k/2)`. The cost of one run (`2^L` times a polynomial number of gates) is not part of the
statements, and neither are the reversible circuit, the self-reduction, the threshold test of the
weighted problem beyond `tsp_test_identity`, and the set packing exponents.
-/
namespace QuantumSieveRun
open Finset
open scoped Classical

/-! ### Pairing in characteristic two -/

/-- In characteristic two a sum over a finite set with a fixed-point-free involution that preserves
the summand is zero. -/
theorem sum_pairing {α F : Type*} [Field F] [CharP F 2] (s : Finset α) (f : α → F) (ι : α → α)
    (hmem : ∀ a ∈ s, ι a ∈ s) (hne : ∀ a ∈ s, ι a ≠ a) (hinv : ∀ a ∈ s, ι (ι a) = a)
    (hval : ∀ a ∈ s, f (ι a) = f a) : ∑ a ∈ s, f a = 0 := by
  refine Finset.sum_involution (fun a _ => ι a) ?_ ?_ hmem ?_
  · intro a ha
    rw [hval a ha]
    exact CharTwo.add_self_eq_zero _
  · intro a ha _
    exact hne a ha
  · intro a ha
    exact hinv a ha

/-- The number of supersets of a proper subset of the labels is even, so it is zero in characteristic two. -/
theorem superset_count {F : Type*} [Field F] [CharP F 2] {L : ℕ} (S : Finset (Fin L)) (h : S ≠ univ) :
    ∑ A ∈ (univ : Finset (Finset (Fin L))).filter (fun A => S ⊆ A), (1 : F) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ S := by
    by_contra hc
    push_neg at hc
    exact h (eq_univ_of_forall hc)
  refine sum_pairing _ (fun _ => (1 : F)) (fun A => symmDiff A {a}) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    intro x hx
    rcases eq_or_ne x a with rfl | hxa
    · exact absurd hx ha
    · simp [symmDiff, hxa, hA hx]
  · intro A _ hA
    have : a ∈ symmDiff A {a} ↔ a ∈ A := by rw [hA]
    by_cases haA : a ∈ A <;> simp [symmDiff, haA] at this
  · intro A _
    simp [symmDiff_assoc]

/-- A sum over supersets of a label set is `1` for the full set and `0` otherwise. -/
theorem superset_count' {F : Type*} [Field F] [CharP F 2] {L : ℕ} (S : Finset (Fin L)) :
    ∑ A ∈ (univ : Finset (Finset (Fin L))).filter (fun A => S ⊆ A), (1 : F) =
      if S = univ then 1 else 0 := by
  by_cases h : S = univ
  · subst h
    rw [if_pos rfl]
    have : (univ : Finset (Finset (Fin L))).filter (fun A => univ ⊆ A) = {univ} := by
      ext A
      simp [univ_subset_iff]
    rw [this]
    simp
  · rw [if_neg h]
    exact superset_count S h

/-- Inclusion and exclusion in characteristic two: the sum over all subsets `A` of the sums over
the items with label set inside `A` equals the sum over the items with full label set. -/
theorem inclusion_exclusion {α F : Type*} [Field F] [CharP F 2] [Fintype α] {L : ℕ}
    (S : α → Finset (Fin L)) (f : α → F) :
    ∑ A : Finset (Fin L), ∑ a ∈ univ.filter (fun a => S a ⊆ A), f a =
      ∑ a ∈ univ.filter (fun a => S a = univ), f a := by
  have h1 : ∀ A : Finset (Fin L), ∑ a ∈ univ.filter (fun a => S a ⊆ A), f a =
      ∑ a, if S a ⊆ A then f a else 0 := fun A => by rw [sum_filter]
  simp_rw [h1]
  rw [sum_comm]
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  have := superset_count' (F := F) (S a)
  calc (∑ A : Finset (Fin L), if S a ⊆ A then f a else 0)
      = (∑ A ∈ (univ : Finset (Finset (Fin L))).filter (fun A => S a ⊆ A), (1 : F)) * f a := by
        rw [sum_filter, sum_mul]
        apply sum_congr rfl
        intro A _
        split <;> simp
    _ = _ := by rw [this]; split <;> simp


/-! ### The run model -/

/-- Labelled terms of a sieve. `Ω` is the finite set of partitions, `W` the finite set of walks, `L` the
number of labels and `M` the number of field values. For a partition `π` the walk `w` carries the labels
`items π w` and the monomial `mono π w` of total degree at most `d`. `Sol w` says that `w` is a solution
and `Adm π w` that `π` is admissible for it. The fields are the structure of the sieves:
a walk has pairwise distinct labels covering all of them exactly when it is an admissible solution;
every walk with a repeated label is paired with a distinct walk of the same monomial and the same label
set that also has a repeated label; the monomials of admissible solutions determine the solution. -/
structure RunModel (Ω W : Type) [Fintype Ω] [Fintype W] (L M d : ℕ) where
  items : Ω → W → List (Fin L)
  mono : Ω → W → (Fin M →₀ ℕ)
  Sol : W → Prop
  Adm : Ω → W → Prop
  bij_iff : ∀ π w, ((items π w).Nodup ∧ (items π w).toFinset = univ) ↔ (Sol w ∧ Adm π w)
  partner : Ω → W → W
  partner_ne : ∀ π w, ¬ (items π w).Nodup → partner π w ≠ w
  partner_inv : ∀ π w, ¬ (items π w).Nodup → partner π (partner π w) = w
  partner_mono : ∀ π w, ¬ (items π w).Nodup → mono π (partner π w) = mono π w
  partner_items : ∀ π w, ¬ (items π w).Nodup →
    (items π (partner π w)).toFinset = (items π w).toFinset ∧ ¬ (items π (partner π w)).Nodup
  mono_inj : ∀ π w w', Sol w → Adm π w → Sol w' → Adm π w' → mono π w = mono π w' → w = w'
  deg_le : ∀ π w, (mono π w).sum (fun _ e => e) ≤ d

variable {Ω W : Type} [Fintype Ω] [Fintype W] {L M d : ℕ}
variable {F : Type*} [Field F]

/-- The value of the monomial of the walk `w` for partition `π` at the field values `x`. -/
def wt (R : RunModel Ω W L M d) (π : Ω) (w : W) (x : Fin M → F) : F :=
  ∏ i, x i ^ (R.mono π w i)

/-- The sum of the `2^L` terms: the term of `A` adds the monomials of all walks with labels in `A`. -/
def runSum (R : RunModel Ω W L M d) (π : Ω) (x : Fin M → F) : F :=
  ∑ A : Finset (Fin L), ∑ w ∈ univ.filter (fun w => (R.items π w).toFinset ⊆ A), wt R π w x

/-- The run: the indicator that the sum is nonzero. -/
noncomputable def runBit (R : RunModel Ω W L M d) (π : Ω) (x : Fin M → F) : Prop :=
  runSum R π x ≠ 0

variable [CharP F 2]

/-- Walks with a repeated label and full label set contribute zero. -/
theorem repeated_sum_zero (R : RunModel Ω W L M d) (π : Ω) (x : Fin M → F) :
    ∑ w ∈ univ.filter (fun w => (R.items π w).toFinset = univ ∧ ¬ (R.items π w).Nodup),
      wt R π w x = 0 := by
  refine sum_pairing _ (fun w => wt R π w x) (R.partner π) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    have := R.partner_items π w hw.2
    exact ⟨this.1.trans hw.1, this.2⟩
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    exact R.partner_ne π w hw.2
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    exact R.partner_inv π w hw.2
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    simp only [wt, R.partner_mono π w hw.2]

/-- In characteristic two the sum of the `2^L` terms is the sum over the admissible solutions. -/
theorem runSum_eq (R : RunModel Ω W L M d) (π : Ω) (x : Fin M → F) :
    runSum R π x = ∑ w ∈ univ.filter (fun w => R.Sol w ∧ R.Adm π w), wt R π w x := by
  classical
  unfold runSum
  rw [inclusion_exclusion (fun w => (R.items π w).toFinset) (fun w => wt R π w x)]
  have hsplit : univ.filter (fun w => (R.items π w).toFinset = univ) =
      univ.filter (fun w => (R.items π w).toFinset = univ ∧ (R.items π w).Nodup) ∪
      univ.filter (fun w => (R.items π w).toFinset = univ ∧ ¬ (R.items π w).Nodup) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union]
    tauto
  have hdis : Disjoint (univ.filter (fun w => (R.items π w).toFinset = univ ∧ (R.items π w).Nodup))
      (univ.filter (fun w => (R.items π w).toFinset = univ ∧ ¬ (R.items π w).Nodup)) := by
    rw [Finset.disjoint_filter]
    intro w _ h1 h2
    exact h2.2 h1.2
  rw [hsplit, sum_union hdis, repeated_sum_zero R π x, add_zero]
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [mem_filter, mem_univ, true_and]
  rw [← R.bij_iff π w]
  tauto

/-- If no walk is a solution, every run gives zero. -/
theorem runSum_eq_zero (R : RunModel Ω W L M d) (h : ∀ w, ¬ R.Sol w) (π : Ω) (x : Fin M → F) :
    runSum R π x = 0 := by
  rw [runSum_eq]
  apply sum_eq_zero
  intro w hw
  simp only [mem_filter, mem_univ, true_and] at hw
  exact absurd hw.1 (h w)

theorem not_runBit_of_no_solution (R : RunModel Ω W L M d) (h : ∀ w, ¬ R.Sol w) (π : Ω)
    (x : Fin M → F) : ¬ runBit R π x := by
  simp [runBit, runSum_eq_zero R h π x]


/-! ### Probability over the field values -/

/-- The polynomial in the field values whose evaluation is the sum of the terms. -/
noncomputable def solPoly (R : RunModel Ω W L M d) (π : Ω) : MvPolynomial (Fin M) F :=
  ∑ w ∈ univ.filter (fun w => R.Sol w ∧ R.Adm π w), MvPolynomial.monomial (R.mono π w) 1

theorem eval_solPoly (R : RunModel Ω W L M d) (π : Ω) (x : Fin M → F) :
    MvPolynomial.eval x (solPoly R π) = runSum R π x := by
  rw [runSum_eq, solPoly, map_sum]
  apply sum_congr rfl
  intro w _
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem solPoly_ne_zero (R : RunModel Ω W L M d) (π : Ω) (w₀ : W) (h₀ : R.Sol w₀)
    (ha : R.Adm π w₀) : solPoly R π ≠ (0 : MvPolynomial (Fin M) F) := by
  intro h
  have hc := congrArg (fun p : MvPolynomial (Fin M) F => p.coeff (R.mono π w₀)) h
  simp only [solPoly, MvPolynomial.coeff_sum] at hc
  rw [show (0 : MvPolynomial (Fin M) F).coeff (R.mono π w₀) = 0 from rfl] at hc
  have : ∑ w ∈ univ.filter (fun w => R.Sol w ∧ R.Adm π w),
      (MvPolynomial.monomial (R.mono π w) (1 : F)).coeff (R.mono π w₀) = 1 := by
    rw [sum_eq_single w₀]
    · simp [MvPolynomial.coeff_monomial]
    · intro w hw hne
      simp only [mem_filter, mem_univ, true_and] at hw
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro he
      exact hne (R.mono_inj π w w₀ hw.1 hw.2 h₀ ha he)
    · intro hn
      simp [h₀, ha] at hn
  rw [this] at hc
  exact one_ne_zero hc

theorem solPoly_degree (R : RunModel Ω W L M d) (π : Ω) :
    (solPoly R π : MvPolynomial (Fin M) F).totalDegree ≤ d := by
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro w _
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (R.deg_le π w)

variable [Fintype F]

/-- **The sum is nonzero with probability at least one half.** If the partition `π` is admissible for
a solution and the field has at least twice as many elements as the degree bound, at least half of the
field values give a nonzero sum. -/
theorem runSum_ne_zero_prob (R : RunModel Ω W L M d) (π : Ω) (w₀ : W) (h₀ : R.Sol w₀)
    (ha : R.Adm π w₀) (hF : 2 * d ≤ Fintype.card F) :
    Fintype.card F ^ M ≤ 2 * (univ.filter (fun x : Fin M → F => runSum R π x ≠ 0)).card := by
  have hp := solPoly_ne_zero (F := F) R π w₀ h₀ ha
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hp (univ : Finset F)
  have hcard : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := by
    exact_mod_cast Fintype.card_pos
  have hdeg := solPoly_degree (F := F) R π
  set Z := (univ.filter (fun x : Fin M → F => runSum R π x = 0)).card with hZ
  have hzero : (Fintype.piFinset fun _ : Fin M => (univ : Finset F)).filter
      (fun f => MvPolynomial.eval f (solPoly R π) = 0) =
      univ.filter (fun x : Fin M → F => runSum R π x = 0) := by
    ext x
    simp [eval_solPoly]
  rw [hzero] at hsz
  simp only [card_univ, Fintype.piFinset_univ] at hsz
  have hle : (Z : ℚ≥0) / (Fintype.card F : ℚ≥0) ^ M ≤
      (d : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
    refine hsz.trans ?_
    gcongr
  have hpos : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) ^ M := pow_pos hcard M
  rw [div_le_div_iff₀ hpos hcard] at hle
  have hZ' : Z * Fintype.card F ≤ d * Fintype.card F ^ M := by exact_mod_cast hle
  have htot : Z + (univ.filter (fun x : Fin M → F => runSum R π x ≠ 0)).card = Fintype.card F ^ M := by
    rw [hZ, card_filter_add_card_filter_not (s := (univ : Finset (Fin M → F)))]
    simp
  have h2 : 2 * Z * Fintype.card F ≤ Fintype.card F ^ M * Fintype.card F := by
    calc 2 * Z * Fintype.card F = 2 * (Z * Fintype.card F) := by ring
      _ ≤ 2 * (d * Fintype.card F ^ M) := by omega
      _ = (2 * d) * Fintype.card F ^ M := by ring
      _ ≤ Fintype.card F * Fintype.card F ^ M := Nat.mul_le_mul_right _ hF
      _ = _ := by ring
  have h3 : 2 * Z ≤ Fintype.card F ^ M :=
    Nat.le_of_mul_le_mul_right h2 Fintype.card_pos
  omega


/-! ### Probability over partitions and field values -/

/-- At least a fraction `P` of the partitions is admissible for some solution. -/
def AdmFrac (R : RunModel Ω W L M d) (P : ℝ) : Prop :=
  P * (Fintype.card Ω : ℝ) ≤ ((univ.filter (fun π : Ω => ∃ w, R.Sol w ∧ R.Adm π w)).card : ℝ)

/-- The marked pairs (partition, field values): the runs that give one. -/
noncomputable def marked (R : RunModel Ω W L M d) : Finset (Ω × (Fin M → F)) :=
  univ.filter (fun px => runSum R px.1 px.2 ≠ 0)

/-- **Marked fraction.** If a fraction `P` of the partitions is admissible for a solution and the field
has at least twice as many elements as the degree bound, the runs give one with probability at least
`P / 2` over partition and field values. -/
theorem marked_fraction (R : RunModel Ω W L M d) (P : ℝ) (hP : AdmFrac R P)
    (hF : 2 * d ≤ Fintype.card F) :
    P / 2 * ((Fintype.card Ω : ℝ) * (Fintype.card F : ℝ) ^ M) ≤ ((marked (F := F) R).card : ℝ) := by
  set A := univ.filter (fun π : Ω => ∃ w, R.Sol w ∧ R.Adm π w) with hA
  have hcard : (marked (F := F) R).card = ∑ π : Ω, (univ.filter
      (fun x : Fin M → F => runSum R π x ≠ 0)).card := by
    unfold marked
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp [Finset.card_filter]
  have hsum : ∑ π ∈ A, (Fintype.card F ^ M : ℝ) / 2 ≤ ((marked (F := F) R).card : ℝ) := by
    rw [hcard]
    push_cast
    calc ∑ π ∈ A, (Fintype.card F ^ M : ℝ) / 2
        ≤ ∑ π ∈ A, ((univ.filter (fun x : Fin M → F => runSum R π x ≠ 0)).card : ℝ) := by
          apply sum_le_sum
          intro π hπ
          obtain ⟨w, hw1, hw2⟩ := (mem_filter.mp hπ).2
          have := runSum_ne_zero_prob R π w hw1 hw2 hF
          have h' : (Fintype.card F ^ M : ℝ) ≤ 2 * ((univ.filter
              (fun x : Fin M → F => runSum R π x ≠ 0)).card : ℝ) := by exact_mod_cast this
          linarith
      _ ≤ ∑ π : Ω, ((univ.filter (fun x : Fin M → F => runSum R π x ≠ 0)).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  rw [sum_const, nsmul_eq_mul] at hsum
  unfold AdmFrac at hP
  have hpos : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ M := by positivity
  calc P / 2 * ((Fintype.card Ω : ℝ) * (Fintype.card F : ℝ) ^ M)
      = (P * (Fintype.card Ω : ℝ)) * ((Fintype.card F : ℝ) ^ M / 2) := by ring
    _ ≤ (A.card : ℝ) * ((Fintype.card F : ℝ) ^ M / 2) :=
        mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ _ := by simpa [mul_div_assoc] using hsum

/-- Without a solution no pair is marked. -/
theorem marked_eq_empty (R : RunModel Ω W L M d) (h : ∀ w, ¬ R.Sol w) :
    marked (F := F) R = ∅ := by
  ext px
  simp [marked, runSum_eq_zero R h]


/-! ### Amplitude amplification over the runs -/

/-- A quantum search algorithm over `Fin N` with a workspace of dimension `a`: a unit initial vector and
`q` unitaries, each applied after one use of the phase oracle `f`. -/
structure QSearch (N a : ℕ) where
  q : ℕ
  init : Fin N × Fin a → ℂ
  init_norm : ∑ i, Complex.normSq (init i) = 1
  U : ℕ → Matrix.unitaryGroup (Fin N × Fin a) ℂ

/-- The phase oracle of `f`: the sign of the amplitude of `i` flips when `f i` holds. -/
noncomputable def phaseOracle {N a : ℕ} (f : Fin N → Prop) (v : Fin N × Fin a → ℂ) :
    Fin N × Fin a → ℂ :=
  fun i => if f i.1 then -v i else v i

/-- The state after `j` uses of the oracle. -/
noncomputable def QSearch.state {N a : ℕ} (alg : QSearch N a) (f : Fin N → Prop) :
    ℕ → (Fin N × Fin a → ℂ)
  | 0 => alg.init
  | j + 1 => (alg.U j : Matrix (Fin N × Fin a) (Fin N × Fin a) ℂ).mulVec
      (phaseOracle f (alg.state f j))

/-- The probability that measuring the search register at the end gives a marked element. -/
noncomputable def QSearch.accept {N a : ℕ} (alg : QSearch N a) (f : Fin N → Prop) : ℝ :=
  ∑ i : Fin N × Fin a, if f i.1 then Complex.normSq (alg.state f alg.q i) else 0

/-- No element is marked: the algorithm never accepts. -/
theorem QSearch.accept_of_none {N a : ℕ} (alg : QSearch N a) (f : Fin N → Prop)
    (h : ∀ i, ¬ f i) : alg.accept f = 0 := by
  simp [QSearch.accept, h]

/-- Search for `N` elements with a known lower bound `p` on the marked fraction: one algorithm, chosen
before the marked set, with at most `C / √p` oracle uses, accepts with probability at least `1/2` for
every marked set with at least `p N` elements. -/
def BBHTAt (C : ℝ) (N : ℕ) (p : ℝ) : Prop :=
  ∃ (a : ℕ) (alg : QSearch N a), (alg.q : ℝ) ≤ C / Real.sqrt p ∧
    ∀ f : Fin N → Prop, p * (N : ℝ) ≤ ((univ.filter f).card : ℝ) → 1 / 2 ≤ alg.accept f

/-- Boyer, Brassard, Hoyer, Tapp, Tight bounds on quantum searching (Fortschr. Phys. 46, 1998),
[3] of the README, Theorem 3 (the cutoff version): with a lower bound `p` on the fraction of marked
elements, a search with `O(1 / √p)` oracle uses finds a marked element with probability at least `1/2`
(Markov's inequality applied to the expected number `(9/2) √(N / t)` of Theorem 3). -/
def BBHT (C : ℝ) : Prop :=
  0 < C ∧ ∀ (N : ℕ) (p : ℝ), 0 < N → 0 < p → p ≤ 1 → BBHTAt C N p


/-- The runs as a marking of `Fin N`, `N` the number of pairs (partition, field values). -/
noncomputable def markFun (R : RunModel Ω W L M d) :
    Fin (Fintype.card (Ω × (Fin M → F))) → Prop :=
  fun i => runSum R ((Fintype.equivFin (Ω × (Fin M → F))).symm i).1
    ((Fintype.equivFin (Ω × (Fin M → F))).symm i).2 ≠ 0

theorem card_markFun (R : RunModel Ω W L M d) :
    (univ.filter (markFun (F := F) R)).card = (marked (F := F) R).card := by
  symm
  refine Finset.card_equiv (Fintype.equivFin (Ω × (Fin M → F))) ?_
  intro px
  simp [marked, markFun]

/-- **Amplitude amplification over the runs.** Assume the cited search bound. If the field has at least
twice as many elements as the degree bound, there is a search algorithm over the pairs (partition,
field values) with at most `C / √(P / 2)` oracle uses, where the oracle marks the pairs whose run gives
one. If a fraction `P` of the partitions is admissible for a solution, the algorithm accepts with
probability at least `1/2`. If there is no solution, it never accepts. -/
theorem search_runs (R : RunModel Ω W L M d) (C : ℝ) (hB : BBHT C) (P : ℝ) (hP0 : 0 < P)
    (hP1 : P ≤ 1) (hF : 2 * d ≤ Fintype.card F) [Nonempty Ω] :
    ∃ (a : ℕ) (alg : QSearch (Fintype.card (Ω × (Fin M → F))) a),
      (alg.q : ℝ) ≤ C / Real.sqrt (P / 2) ∧
      (AdmFrac R P → 1 / 2 ≤ alg.accept (markFun (F := F) R)) ∧
      ((∀ w, ¬ R.Sol w) → alg.accept (markFun (F := F) R) = 0) := by
  have hN : 0 < Fintype.card (Ω × (Fin M → F)) := Fintype.card_pos
  obtain ⟨a, alg, hq, hacc⟩ := hB.2 _ (P / 2) hN (by positivity) (by linarith)
  refine ⟨a, alg, hq, ?_, ?_⟩
  · intro hA
    apply hacc
    rw [card_markFun]
    have := marked_fraction R P hA hF
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    exact this
  · intro h
    apply alg.accept_of_none
    intro i hi
    exact not_runBit_of_no_solution R h _ _ hi


/-! ### Costs -/

/-- The search cost bound `C / √(P / 2)` times `x` is at most `C √2 B` when `x² / P ≤ B²`. -/
theorem cost_step (q C P B x : ℝ) (hx : 0 ≤ x) (hq : q ≤ C / Real.sqrt (P / 2)) (hP : 0 < P)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (h : x ^ 2 / P ≤ B ^ 2) : q * x ≤ C * Real.sqrt 2 * B := by
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have h2 : 0 < Real.sqrt 2 := by positivity
  have e : C / Real.sqrt (P / 2) = C * Real.sqrt 2 / Real.sqrt P := by
    rw [Real.sqrt_div hP.le]
    field_simp
  have hxB : x / Real.sqrt P ≤ B := by
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_left₀ hc hB (two_ne_zero)
    rw [div_pow, Real.sq_sqrt hP.le] at this
    linarith
  calc q * x ≤ C / Real.sqrt (P / 2) * x := mul_le_mul_of_nonneg_right hq hx
    _ = C * Real.sqrt 2 * (x / Real.sqrt P) := by rw [e]; ring
    _ ≤ C * Real.sqrt 2 * B := mul_le_mul_of_nonneg_left hxB (by positivity)


/-! ### Hamiltonicity -/

/-- Partitions of the vertices into two halves: the subsets of `Fin n` of size `n / 2`. -/
abbrev Halves (n : ℕ) : Type := {S : Finset (Fin n) // S.card = n / 2}

theorem card_halves (n : ℕ) : Fintype.card (Halves n) = n.choose (n / 2) := by
  unfold Halves
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- The probability bound of the Hamiltonicity run: a fraction `hamP n m` of the balanced partitions
has exactly `m` arcs of the solution cycle inside the first half. -/
theorem ham_adm_frac {W : Type} [Fintype W] {M d : ℕ} (n : ℕ) [NeZero n] (he : Even n) (m : ℕ)
    (hm : m < n / 2) (R : RunModel (Halves n) W (n / 2 + m) M d) (w₀ : W) (h₀ : R.Sol w₀)
    (hadm : ∀ π, R.Adm π w₀ ↔ QuantumSieveAll.arcsInside π.1 = m) :
    AdmFrac R (QuantumSieveAll.hamP n m) := by
  unfold AdmFrac
  have hpos : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
    obtain ⟨k, hk⟩ := he
    exact_mod_cast Nat.choose_pos (show n / 2 ≤ n by omega)
  rw [card_halves, QuantumSieveAll.hamP, div_mul_cancel₀ _ hpos.ne']
  have hcount := QuantumSieveAll.ham_partition_count n he m hm
  have hsub : (univ : Finset (Finset (Fin n))).filter
        (fun S => S.card = n / 2 ∧ QuantumSieveAll.arcsInside S = m) ≤
      (((univ : Finset (Halves n)).filter (fun π => ∃ w, R.Sol w ∧ R.Adm π w)).map
        ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨⟨S, hS.1⟩, ⟨w₀, h₀, (hadm _).2 hS.2⟩, rfl⟩
  have := card_le_card hsub
  rw [card_map] at this
  have h2 : ((n / 2 - 1).choose (n / 2 - m - 1) : ℕ) ^ 2 ≤
      ((univ : Finset (Halves n)).filter (fun π => ∃ w, R.Sol w ∧ R.Adm π w)).card :=
    hcount.trans this
  exact_mod_cast h2


/-- **Hamiltonicity run statements.** For every even `n ≥ 6` there is `m < n / 2`, with `L = n / 2 + m`
labels, such that for the run models `R m` of the balanced partitions the following hold, assuming the
cited search bound and a field of characteristic two with at least twice as many elements as each degree
bound. The search over (partition, field values) uses `q` oracle uses with
`q · 2^L ≤ C √2 (n + 1)^3 (8/3)^(n/2)`, accepts with probability at least `1/2` when a solution
exists, and never accepts when none exists. The solution cycle is the cycle `0 → 1 → … → n - 1 → 0`
after renaming the vertices, and a partition is admissible for it exactly when it has `m` arcs inside
the first half. -/
theorem ham_run_cost {F : Type*} [Field F] [CharP F 2] [Fintype F] (C : ℝ) (hB : BBHT C) (n : ℕ)
    [NeZero n] (hn : 6 ≤ n) (he : Even n) (W : ℕ → Type) [∀ m, Fintype (W m)] (M d : ℕ → ℕ)
    (R : ∀ m, RunModel (Halves n) (W m) (n / 2 + m) (M m) (d m))
    (hF : ∀ m, 2 * d m ≤ Fintype.card F)
    (hadm : ∀ m, m < n / 2 → (∃ w, (R m).Sol w) →
      ∃ w, (R m).Sol w ∧ ∀ π, (R m).Adm π w ↔ QuantumSieveAll.arcsInside π.1 = m) :
    ∃ m, m < n / 2 ∧ ∃ (a : ℕ) (alg : QSearch (Fintype.card (Halves n × (Fin (M m) → F))) a),
      (alg.q : ℝ) * 2 ^ (n / 2 + m) ≤ C * Real.sqrt 2 * (((n : ℝ) + 1) ^ 3 * (8 / 3 : ℝ) ^ (n / 2)) ∧
      ((∃ w, (R m).Sol w) → 1 / 2 ≤ alg.accept (markFun (F := F) (R m))) ∧
      ((∀ w, ¬ (R m).Sol w) → alg.accept (markFun (F := F) (R m)) = 0) := by
  obtain ⟨m, hm, hcost⟩ := QuantumSieveAll.hamiltonicity_cost_all n hn he
  obtain ⟨hP0, hP1⟩ := QuantumSieveAll.hamP_pos_le_one n m he (by omega) hm
  have hne : Nonempty (Halves n) := by
    have : 0 < Fintype.card (Halves n) := by
      rw [card_halves]
      obtain ⟨k, hk⟩ := he
      exact Nat.choose_pos (by omega)
    exact Fintype.card_pos_iff.mp this
  have hC : 0 ≤ C := hB.1.le
  obtain ⟨a, alg, hq, hacc, hnone⟩ := search_runs (F := F) (R m) C hB _ hP0 hP1 (hF m)
  refine ⟨m, hm, a, alg, ?_, ?_, hnone⟩
  · refine cost_step _ C _ _ _ (by positivity) hq hP0 hC (by positivity) ?_
    have hsq : (((2 : ℝ) ^ (n / 2 + m)) ^ 2) = 4 ^ (n / 2 + m) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hn2 : (((n : ℝ) + 1) ^ 3 * (8 / 3 : ℝ) ^ (n / 2)) ^ 2 =
        ((n : ℝ) + 1) ^ 6 * (8 / 3 : ℝ) ^ n := by
      obtain ⟨k, hk⟩ := he
      rw [mul_pow, ← pow_mul, ← pow_mul, show n = 2 * (n / 2) by omega]
      congr 2
      omega
    rw [hsq, hn2]
    exact hcost
  · rintro ⟨w, hw⟩
    obtain ⟨w₀, h₀, ha⟩ := hadm m hm ⟨w, hw⟩
    exact hacc (ham_adm_frac n he m hm (R m) w₀ h₀ ha)


/-! ### k-path -/

/-- The probability of [2, Lemma 7] for `k = 6 t`, `k₁ = 3 t`, `ℓ₂ = t`:
`2^(-k) C(k₁ + 1, k - k₁ - ℓ₂) C(k - k₁ - 1, ℓ₂)`, that is `2^(-6t) C(3t + 1, 2t) C(3t - 1, t)`. -/
noncomputable def kpathP (t : ℕ) : ℝ :=
  (((3 * t + 1).choose (2 * t) * (3 * t - 1).choose t : ℕ) : ℝ) / 2 ^ (6 * t)

/-- Lemma 7 of Bjorklund, Husfeldt, Kaski, Koivisto, Narrow sieves for parameterized paths and packings
(J. Comput. Syst. Sci. 87, 2017), [2] of the README, for `k = 6 t`, `k₁ = 3 t`, `ℓ₂ = t`: for a fixed path
and a uniformly random colouring of the vertices with two colours, the probability that the path has
`k₁` vertices of colour 1 and `ℓ₂` edges inside colour 2 is `2^(-k) C(k₁ + 1, k - k₁ - ℓ₂)
C(k - k₁ - 1, ℓ₂)`. Here, for a run model whose partitions are the colourings, it is the statement that a
fraction at least `kpathP t` of the partitions is admissible for the solution. -/
def KPathLemma7 (R : RunModel Ω W L M d) (t : ℕ) : Prop := AdmFrac R (kpathP t)

theorem kpathP_pos (t : ℕ) (ht : 1 ≤ t) : 0 < kpathP t := by
  unfold kpathP
  have h1 : 0 < (3 * t + 1).choose (2 * t) := Nat.choose_pos (by omega)
  have h2 : 0 < (3 * t - 1).choose t := Nat.choose_pos (by omega)
  positivity

theorem kpathP_le_one (t : ℕ) : kpathP t ≤ 1 := by
  unfold kpathP
  rw [div_le_one (by positivity)]
  exact_mod_cast QuantumSieve.kpath_prob_le_one t

/-- **k-path run statements.** For `k = 6 t`, `t ≥ 1`, and a run model with `L = 4 t` labels whose
partitions satisfy the cited probability bound, the search over (partition, field values) uses
`q` oracle uses with `q · 2^L ≤ C √3 (3 t + 1) (8/3)^(3 t)`, accepts with probability at least `1/2`
when a solution exists, and never accepts when none exists. -/
theorem kpath_run_cost {F : Type*} [Field F] [CharP F 2] [Fintype F] (C : ℝ) (hB : BBHT C) (t : ℕ)
    (ht : 1 ≤ t) {Ω W : Type} [Fintype Ω] [Fintype W] [Nonempty Ω] {M d : ℕ}
    (R : RunModel Ω W (4 * t) M d) (hF : 2 * d ≤ Fintype.card F) (hL7 : KPathLemma7 R t) :
    ∃ (a : ℕ) (alg : QSearch (Fintype.card (Ω × (Fin M → F))) a),
      (alg.q : ℝ) * 2 ^ (4 * t) ≤ C * Real.sqrt 3 * (((3 * t : ℝ) + 1) * (8 / 3 : ℝ) ^ (3 * t)) ∧
      ((∃ w, R.Sol w) → 1 / 2 ≤ alg.accept (markFun (F := F) R)) ∧
      ((∀ w, ¬ R.Sol w) → alg.accept (markFun (F := F) R) = 0) := by
  have hP0 := kpathP_pos t ht
  have hC : 0 ≤ C := hB.1.le
  obtain ⟨a, alg, hq, hacc, hnone⟩ := search_runs (F := F) R C hB _ hP0 (kpathP_le_one t) hF
  refine ⟨a, alg, ?_, ?_, hnone⟩
  · have key := cost_step (alg.q : ℝ) C (kpathP t)
      (Real.sqrt (3 / 2) * (((3 * t : ℝ) + 1) * (8 / 3 : ℝ) ^ (3 * t))) ((2 : ℝ) ^ (4 * t))
      (by positivity) hq hP0 hC (by positivity) ?_
    · calc _ ≤ C * Real.sqrt 2 * (Real.sqrt (3 / 2) * (((3 * t : ℝ) + 1) * (8 / 3 : ℝ) ^ (3 * t))) := key
        _ = _ := by
          rw [← mul_assoc (C * Real.sqrt 2), mul_assoc C, ← Real.sqrt_mul (by norm_num)]
          norm_num
    · have hsq : (((2 : ℝ) ^ (4 * t)) ^ 2) = 4 ^ (4 * t) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hcost := QuantumSieve.kpath_cost t ht
      have hB2 : (Real.sqrt (3 / 2) * (((3 * t : ℝ) + 1) * (8 / 3 : ℝ) ^ (3 * t))) ^ 2 =
          3 / 2 * ((3 * (t : ℝ) + 1) ^ 2) * (8 / 3 : ℝ) ^ (6 * t) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, ← pow_mul]
        ring_nf
      have h1 : (0 : ℝ) < ((3 * t + 1).choose (2 * t) : ℝ) := by
        exact_mod_cast Nat.choose_pos (show 2 * t ≤ 3 * t + 1 by omega)
      have h2 : (0 : ℝ) < ((3 * t - 1).choose t : ℝ) := by
        exact_mod_cast Nat.choose_pos (show t ≤ 3 * t - 1 by omega)
      rw [hsq, hB2, kpathP, div_div_eq_mul_div, div_le_iff₀ (by push_cast; positivity)]
      have e : ((((3 * t + 1).choose (2 * t) * (3 * t - 1).choose t : ℕ) : ℝ)) =
          ((3 * t + 1).choose (2 * t) : ℝ) * ((3 * t - 1).choose t : ℝ) := by push_cast; ring
      rw [e]
      calc (4 : ℝ) ^ (4 * t) * 2 ^ (6 * t)
          ≤ _ := hcost
        _ = _ := by ring
  · rintro ⟨w, hw⟩
    exact hacc hL7


/-! ### Concrete instances -/

/-- A run model with one walk. Its label list is the list of all labels exactly when the partition is
admissible, and the list of all labels but the last otherwise. Its monomial is `μ`. -/
noncomputable def simpleModel (Ω : Type) [Fintype Ω] (L M : ℕ) (hL : 1 ≤ L) (μ : Fin M →₀ ℕ)
    (adm : Ω → Prop) : RunModel Ω Unit L M (μ.sum fun _ e => e) where
  items π _ := if adm π then List.finRange L else (List.finRange L).dropLast
  mono _ _ := μ
  Sol _ := True
  Adm π _ := adm π
  bij_iff := by
    intro π w
    by_cases h : adm π
    · simp [h, List.nodup_finRange]
    · simp only [h, if_false, true_and, iff_false]
      rintro ⟨hn, hs⟩
      have hc := List.toFinset_card_of_nodup hn
      rw [hs] at hc
      simp at hc
      omega
  partner _ w := w
  partner_ne := by
    intro π w h
    exfalso
    apply h
    by_cases ha : adm π
    · simp [ha, List.nodup_finRange]
    · simp only [ha, ite_false]
      exact (List.nodup_finRange L).sublist (List.dropLast_sublist _)
  partner_inv := fun _ _ _ => rfl
  partner_mono := fun _ _ _ => rfl
  partner_items := by
    intro π w h
    exfalso
    apply h
    by_cases ha : adm π
    · simp [ha, List.nodup_finRange]
    · simp only [ha, ite_false]
      exact (List.nodup_finRange L).sublist (List.dropLast_sublist _)
  mono_inj := fun _ w w' _ _ _ _ _ => Subsingleton.elim w w'
  deg_le := fun _ _ => le_rfl

theorem simpleModel_sol (Ω : Type) [Fintype Ω] (L M : ℕ) (hL : 1 ≤ L) (μ : Fin M →₀ ℕ)
    (adm : Ω → Prop) : (simpleModel Ω L M hL μ adm).Sol () := trivial

/-- The sum of the terms of the one-walk model is its monomial for admissible partitions and zero
otherwise. -/
theorem simpleModel_runSum {F : Type*} [Field F] [CharP F 2] (Ω : Type) [Fintype Ω] (L M : ℕ)
    (hL : 1 ≤ L) (μ : Fin M →₀ ℕ) (adm : Ω → Prop) (π : Ω) (x : Fin M → F) :
    runSum (simpleModel Ω L M hL μ adm) π x = if adm π then ∏ i, x i ^ μ i else 0 := by
  rw [runSum_eq]
  by_cases h : adm π
  · simp [h, simpleModel, wt]
  · simp [h, simpleModel]

/-- Non-vacuity of the search hypothesis at `p = 1`: every element is marked, and no oracle use is
needed. -/
theorem BBHTAt_one (C : ℝ) (hC : 0 ≤ C) (N : ℕ) (hN : 0 < N) : BBHTAt C N 1 := by
  refine ⟨1, ⟨0, Pi.single (⟨0, hN⟩, 0) 1, ?_, fun _ => 1⟩, ?_, ?_⟩
  · rw [Finset.sum_eq_single (⟨0, hN⟩, 0)]
    · simp
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · simp
  · simpa using hC
  · intro f hf
    have hall : ∀ i, f i := by
      intro i
      by_contra hi
      have : (univ.filter f).card < N := by
        calc (univ.filter f).card < (univ : Finset (Fin N)).card := by
              apply Finset.card_lt_card
              refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
              exact hi (by simpa using (h (Finset.mem_univ i)))
          _ = N := by simp
      have h2 : (N : ℝ) ≤ ((univ.filter f).card : ℝ) := by simpa using hf
      have h3 : ((univ.filter f).card : ℝ) < N := by exact_mod_cast this
      linarith
    simp only [QSearch.accept, QSearch.state, hall, if_true]
    rw [Finset.sum_eq_single (⟨0, hN⟩, 0)]
    · simp
      norm_num
    · intro b _ hb
      simp [hb]
    · simp



/-- One partition, one walk, one field value, monomial `x`. -/
noncomputable def xModel : RunModel Unit Unit 4 1 ((Finsupp.single (0 : Fin 1) 1).sum fun _ e => e) :=
  simpleModel Unit 4 1 (by norm_num) (Finsupp.single 0 1) (fun _ => True)

theorem marked_xModel : marked (F := ZMod 2) xModel = {((), fun _ => 1)} := by
  ext ⟨u, x⟩
  simp only [marked, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq, xModel,
    simpleModel_runSum, ite_true]
  simp
  constructor
  · intro h
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    revert h
    generalize x 0 = y
    revert y
    decide
  · rintro rfl
    simp

/-- Non-vacuity of the run model and of the marked fraction: over the field with two elements, with one
partition and the monomial `x`, the run is marked for one of the two field values, which meets the
bound `1/2`. -/
theorem xModel_content :
    (∃ w, xModel.Sol w) ∧ 2 * ((Finsupp.single (0 : Fin 1) 1).sum fun _ e => e) ≤ Fintype.card (ZMod 2) ∧
      AdmFrac xModel 1 ∧ (marked (F := ZMod 2) xModel).card = 1 ∧
      Fintype.card (ZMod 2) ^ 1 ≤ 2 * (marked (F := ZMod 2) xModel).card := by
  refine ⟨⟨(), trivial⟩, ?_, ?_, ?_, ?_⟩
  · simp [ZMod.card]
  · simp [AdmFrac, xModel, simpleModel]
  · rw [marked_xModel]; simp
  · rw [marked_xModel]; simp [ZMod.card]

/-- One partition, one walk, two field values, monomial `x₀ x₁` of degree `2`. -/
noncomputable def x2Model : RunModel Unit Unit 4 2
    ((Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum fun _ e => e) :=
  simpleModel Unit 4 2 (by norm_num) (Finsupp.single 0 1 + Finsupp.single 1 1) (fun _ => True)

/-- Without the bound `2 d ≤ |F|` the marked fraction bound fails: the monomial `x₀ x₁` over the field
with two elements is nonzero for one of four field values, and `2 d = 4 > 2 = |F|`. -/
theorem marked_x2Model : (marked (F := ZMod 2) x2Model).card = 1 := by
  have : marked (F := ZMod 2) x2Model = {((), fun _ => 1)} := by
    ext ⟨u, x⟩
    simp only [marked, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq, x2Model,
      simpleModel_runSum, ite_true]
    simp [Fin.prod_univ_two]
    have key : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
    constructor
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact key _ h0
      · exact key _ h1
    · rintro rfl
      simp
  rw [this]; simp

theorem x2Model_fails :
    ¬ 2 * ((Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum fun _ e => e) ≤
        Fintype.card (ZMod 2) ∧
      ¬ Fintype.card (ZMod 2) ^ 2 ≤ 2 * (marked (F := ZMod 2) x2Model).card := by
  rw [marked_x2Model]
  constructor
  · simp [ZMod.card, Finsupp.sum_add_index']
  · simp [ZMod.card]

/-- Without the pairing the vanishing fails: one walk with the repeated label list `[0, 0]`, no solution
and no partner, over the field with two elements. The sum of its single term over both subsets of the
one label is `1`. -/
theorem vanishing_fails_without_pairing :
    ∑ A : Finset (Fin 1), ∑ _w ∈ (univ : Finset Unit).filter
      (fun _ => ([0, 0] : List (Fin 1)).toFinset ⊆ A), (1 : ZMod 2) ≠ 0 := by
  decide +kernel

/-- Non-vacuity of the Hamiltonicity statement: for `n = 6` the family of one-walk models over the
field with two elements satisfies every hypothesis other than the search bound. -/
theorem ham_run_hypotheses_content :
    ∃ R : ∀ m, RunModel (Halves 6) Unit (6 / 2 + m) 0 0,
      (∀ _m : ℕ, 2 * 0 ≤ Fintype.card (ZMod 2)) ∧
      ∀ m, m < 6 / 2 → (∃ w, (R m).Sol w) →
        ∃ w, (R m).Sol w ∧ ∀ π, (R m).Adm π w ↔ QuantumSieveAll.arcsInside π.1 = m := by
  refine ⟨fun m => simpleModel (Halves 6) (6 / 2 + m) 0 (by omega) 0
    (fun π => QuantumSieveAll.arcsInside π.1 = m), fun _ => by simp, ?_⟩
  intro m _ _
  exact ⟨(), trivial, fun π => Iff.rfl⟩

/-- Non-vacuity of the k-path statement for `t = 1`: the one-walk model with `L = 4` labels over the
field with two elements, one partition and a solution, satisfies the probability hypothesis
`kpathP 1 = 3/16`. -/
theorem kpath_hypotheses_content :
    kpathP 1 = 3 / 16 ∧ ∃ R : RunModel Unit Unit (4 * 1) 0 0, (∃ w, R.Sol w) ∧ KPathLemma7 R 1 := by
  refine ⟨?_, ?_⟩
  · norm_num [kpathP, Nat.choose]
  · refine ⟨simpleModel Unit (4 * 1) 0 (by norm_num) 0 (fun _ => True), ⟨(), trivial⟩, ?_⟩
    have h1 := kpathP_le_one 1
    simp [KPathLemma7, AdmFrac, simpleModel, h1]

end QuantumSieveRun
