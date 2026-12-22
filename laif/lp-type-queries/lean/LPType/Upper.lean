import LPType.Chernoff
import LPType.Queries
import QueryModel

/-!
# Theorem 1: the quantum Clarkson algorithm as a query program

The constraints are read from an input `x : Fin n → Fin k`: constraint `j` is the element `x j` of
a fixed LP-type problem `Q` on the alphabet `Fin k`. The algorithm `theorem1Prog` sees `x` only
through the answers to its queries.

The two quantum searches are answered by laws of the pair (result, number of queries used), with a
success probability and an expected number of queries as cited. A search call carries the remaining
budget `b`: it returns no result if it would need more than `b` queries, and the program is then
charged exactly the queries used.
-/

open Finset QueryModel
open scoped ENNReal

namespace LPType

variable {n k : ℕ}

/-! ## The problem induced by an input -/

section Pull

variable {R : Type*} [PartialOrder R]

/-- The LP-type problem on the positions `Fin n` induced by the input `x`. -/
def pull (Q : Problem (Fin k) R) (x : Fin n → Fin k) : Problem (Fin n) R where
  f S := Q.f (S.image x)
  mono h := Q.mono (image_subset_image h)
  locality := by
    intro F G h hFG hval hlt
    rw [image_insert] at hlt ⊢
    exact Q.locality (image_subset_image hFG) hval hlt

theorem pull_violates {Q : Problem (Fin k) R} {x : Fin n → Fin k} {j : Fin n} {S : Finset (Fin n)} :
    (pull Q x).Violates j S ↔ Q.f (S.image x) < Q.f (insert (x j) (S.image x)) := by
  simp [Problem.Violates, pull, image_insert]

/-- The induced problem has no larger combinatorial dimension. -/
theorem pull_combDim_le (Q : Problem (Fin k) R) (x : Fin n → Fin k) :
    (pull Q x).combDim ≤ Q.combDim := by
  refine Problem.combDim_le fun B S hB => ?_
  have hinj : Set.InjOn x B := by
    intro a ha b hb hab
    by_contra hne
    refine hB.2.2 (B.erase b) (erase_ssubset hb) ?_
    have : (B.erase b).image x = B.image x := by
      refine Subset.antisymm (image_subset_image (erase_subset _ _)) fun c hc => ?_
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
      by_cases hdb : d = b
      · exact mem_image.2 ⟨a, mem_erase.2 ⟨hne, ha⟩, by rw [hdb, hab]⟩
      · exact mem_image.2 ⟨d, mem_erase.2 ⟨hdb, hd⟩, rfl⟩
    exact congrArg Q.f this
  have hbasis : Q.IsBasis (B.image x) (B.image x) := by
    refine ⟨Subset.rfl, rfl, fun C hC hval => ?_⟩
    have hsub : B.filter (fun j => x j ∈ C) ⊂ B := by
      refine (filter_subset _ _).ssubset_of_ne fun e => hC.not_subset fun c hc => ?_
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
      rw [← e] at hd
      exact (mem_filter.1 hd).2
    refine hB.2.2 _ hsub ?_
    have : (B.filter fun j => x j ∈ C).image x = C := by
      ext c
      constructor
      · intro hc
        obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
        exact (mem_filter.1 hd).2
      · intro hc
        obtain ⟨d, hd, rfl⟩ := mem_image.1 (hC.subset hc)
        exact mem_image.2 ⟨d, mem_filter.2 ⟨hd, hc⟩, rfl⟩
    change Q.f _ = Q.f _
    rw [this]; exact hval
  have := hbasis.card_le
  rwa [card_image_of_injOn hinj] at this

end Pull

/-! ## Queries -/

/-- The queries of the algorithm. -/
inductive LQ (n k : ℕ) : Type
  /-- Read one constraint. -/
  | read (j : Fin n)
  /-- Find all marked positions with at most `b` queries. -/
  | findAll (m : Fin n → Fin k → Bool) (b : ℕ)
  /-- Find one marked position or report none with at most `b` queries. -/
  | findOne (m : Fin n → Fin k → Bool) (b : ℕ)
  /-- Fresh classical randomness: independent bits with the given probabilities. -/
  | flip (p : Fin n → Fin k → ℝ)
  /-- Account for `c` queries used inside a search. -/
  | charge (c : ℕ)

/-- The answer types. -/
abbrev LR {n k : ℕ} : LQ n k → Type
  | .read _ => Fin k
  | .findAll _ _ => Option (Finset (Fin n)) × ℕ
  | .findOne _ _ => Option (Option (Fin n)) × ℕ
  | .flip _ => Fin n → Fin k → Bool
  | .charge _ => Unit

/-- The number of queries of each call. -/
def lcost : LQ n k → ℕ
  | .read _ => 1
  | .charge c => c
  | _ => 0

/-! ## The laws of the primitives -/

/-- A probability clipped to `[0, 1]`. -/
noncomputable def clip (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clip_isProb (t : ℝ) : 0 ≤ clip t ∧ clip t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The weight of a table of independent bits. -/
noncomputable def coinWeight (p : Fin n → Fin k → ℝ) (M : Fin n → Fin k → Bool) : ℝ :=
  ∏ j, ∏ c, if M j c then clip (p j c) else 1 - clip (p j c)

theorem coinWeight_nonneg (p : Fin n → Fin k → ℝ) (M : Fin n → Fin k → Bool) :
    0 ≤ coinWeight p M := by
  refine prod_nonneg fun j _ => prod_nonneg fun c _ => ?_
  split_ifs
  · exact (clip_isProb _).1
  · linarith [(clip_isProb (p j c)).2]

theorem coinWeight_sum (p : Fin n → Fin k → ℝ) : ∑ M, coinWeight p M = 1 := by
  unfold coinWeight
  rw [← Fintype.prod_sum (fun j (row : Fin k → Bool) =>
    ∏ c, if row c then clip (p j c) else 1 - clip (p j c))]
  refine prod_eq_one fun j _ => ?_
  rw [← Fintype.prod_sum (fun c (b : Bool) => if b then clip (p j c) else 1 - clip (p j c))]
  exact prod_eq_one fun c _ => by simp

/-- The law of a table of independent bits. -/
noncomputable def coinLaw (p : Fin n → Fin k → ℝ) : PMF (Fin n → Fin k → Bool) :=
  PMF.ofFintype (fun M => ENNReal.ofReal (coinWeight p M)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun M _ => coinWeight_nonneg p M, coinWeight_sum,
      ENNReal.ofReal_one])

/-- The marked set of a table of independent bits, on a given input, has the product law. -/
theorem coin_marked (p : Fin n → Fin k → ℝ) (x : Fin n → Fin k) (φ : Finset (Fin n) → ℝ) :
    ∑ M, coinWeight p M * φ (markedSet M x)
      = prodExp (fun j => clip (p j (x j))) φ := by
  classical
  have hfib : ∀ S : Finset (Fin n),
      ∑ M ∈ univ.filter (fun M : Fin n → Fin k → Bool => markedSet M x = S), coinWeight p M
        = prodWeight (fun j => clip (p j (x j))) S := by
    intro S
    have hset : univ.filter (fun M : Fin n → Fin k → Bool => markedSet M x = S)
        = Fintype.piFinset fun j => univ.filter fun row : Fin k → Bool =>
            row (x j) = decide (j ∈ S) := by
      ext M
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro rfl j
        simp [markedSet]
      · intro h
        ext j
        simp [markedSet, h j]
    rw [hset]
    unfold coinWeight prodWeight
    rw [← prod_univ_sum (fun j => univ.filter fun row : Fin k → Bool => row (x j) = decide (j ∈ S))
      (fun j row => ∏ c, if row c then clip (p j c) else 1 - clip (p j c))]
    refine prod_congr rfl fun j _ => ?_
    have h2 : univ.filter (fun row : Fin k → Bool => row (x j) = decide (j ∈ S))
        = Fintype.piFinset fun c => if c = x j then {decide (j ∈ S)} else univ := by
      ext row
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h c
        split_ifs with hc
        · simp [hc, h]
        · exact mem_univ _
      · intro h
        have := h (x j)
        simpa using this
    rw [h2, ← prod_univ_sum (fun c => if c = x j then ({decide (j ∈ S)} : Finset Bool) else univ)
      (fun c b => if b then clip (p j c) else 1 - clip (p j c))]
    rw [prod_eq_single (x j)]
    · simp
    · intro c _ hc
      simp [hc]
    · simp
  unfold prodExp
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun M => markedSet M x)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun S _ => ?_
  rw [← hfib S, sum_mul]
  exact sum_congr rfl fun M hM => by rw [(mem_filter.1 hM).2]

/-- Truncation of a search at budget `b`. -/
def trunc {α : Type*} (b : ℕ) (y : α × ℕ) : Option α × ℕ :=
  (if y.2 ≤ b then some y.1 else none, min y.2 b)

/-- **Finding all marked positions** (arXiv:2510.08348, Claim 6), as a law of (result, queries):
error at most `1/n³` and at most `κ (√(n K) + √(n log n))` expected queries, `K` the number of
marked positions. -/
def FindAllSpec (κ : ℝ) (x : Fin n → Fin k)
    (μ : (Fin n → Fin k → Bool) → PMF (Finset (Fin n) × ℕ)) : Prop :=
  ∀ m, (μ m).toOuterMeasure {y | y.1 ≠ markedSet m x} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 3) ∧
    ∑' y, μ m y * (y.2 : ℝ≥0∞)
      ≤ ENNReal.ofReal (κ * (√((n : ℝ) * #(markedSet m x)) + √((n : ℝ) * Real.log n)))

/-- A correct answer of the search for one marked position. -/
def OneGood (m : Fin n → Fin k → Bool) (x : Fin n → Fin k) : Option (Fin n) → Prop
  | some j => j ∈ markedSet m x
  | none => markedSet m x = ∅

/-- **Finding one marked position or reporting none** (arXiv:cs/9904019): error at most `1/n³` and
at most `κ √(n log n)` expected queries. -/
def FindOneSpec (κ : ℝ) (x : Fin n → Fin k)
    (μ : (Fin n → Fin k → Bool) → PMF (Option (Fin n) × ℕ)) : Prop :=
  ∀ m, (μ m).toOuterMeasure {y | ¬ OneGood m x y.1} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 3) ∧
    ∑' y, μ m y * (y.2 : ℝ≥0∞) ≤ ENNReal.ofReal (κ * √((n : ℝ) * Real.log n))

/-- The answer laws on the input `x`, built from the laws of the two searches. -/
noncomputable def answers (x : Fin n → Fin k)
    (μA : (Fin n → Fin k → Bool) → PMF (Finset (Fin n) × ℕ))
    (μO : (Fin n → Fin k → Bool) → PMF (Option (Fin n) × ℕ)) : (q : LQ n k) → PMF (LR q)
  | .read j => PMF.pure (x j)
  | .findAll m b => (μA m).map (trunc b)
  | .findOne m b => (μO m).map (trunc b)
  | .flip p => coinLaw p
  | .charge _ => PMF.pure ()

/-! ## The program -/

/-- Call a search with the remaining budget, charge what it used, and go on. -/
def searchCall {α β : Type} (q : LQ n k) (e : LR q → Option α × ℕ) (b : ℕ)
    (fail : β) (next : α → ℕ → Prog (LQ n k) LR β) : Prog (LQ n k) LR β :=
  .query q fun r => .query (.charge (min (e r).2 b)) fun _ =>
    match (e r).1 with
    | some a => next a (b - min (e r).2 b)
    | none => .pure fail

/-- Read the positions of a list. -/
def readList {β : Type} : List (Fin n) → (Fin n → Option (Fin k)) →
    ((Fin n → Option (Fin k)) → Prog (LQ n k) LR β) → Prog (LQ n k) LR β
  | [], v, next => next v
  | j :: l, v, next => .query (.read j) fun c => readList l (Function.update v j (some c)) next

/-- Read a set of positions if the budget allows it. -/
noncomputable def readSet {β : Type} (A : Finset (Fin n)) (b : ℕ) (fail : β)
    (next : (Fin n → Option (Fin k)) → ℕ → Prog (LQ n k) LR β) : Prog (LQ n k) LR β :=
  if #A ≤ b then readList A.toList (fun _ => none) fun v => next v (b - #A) else .pure fail

/-- The contents of the read positions. -/
def contents (v : Fin n → Option (Fin k)) (A : Finset (Fin n)) : Finset (Fin k) :=
  univ.filter fun c => ∃ j ∈ A, v j = some c

theorem contents_eq {v : Fin n → Option (Fin k)} {x : Fin n → Fin k} {A : Finset (Fin n)}
    (h : ∀ j ∈ A, v j = some (x j)) : contents v A = A.image x := by
  ext c
  simp only [contents, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j, hj, hv⟩
    exact ⟨j, hj, Option.some.inj ((h j hj).symm.trans hv)⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, h j hj⟩

section Alg

variable {R : Type*} [PartialOrder R] (Q : Problem (Fin k) R) (δ : ℕ)

/-- The sample parameter `s = 2 δ²`. -/
noncomputable def sPar : ℝ := 2 * (δ : ℝ) ^ 2

/-- The sample parameter `s' = ⌈32 ln n⌉` of the estimates. -/
noncomputable def sPar' (n : ℕ) : ℝ := (⌈32 * Real.log n⌉₊ : ℝ)

open scoped Classical in
/-- A basis of the sample `S`, computed from the read contents. -/
noncomputable def pickBasis (v : Fin n → Option (Fin k)) (S : Finset (Fin n)) : Finset (Fin n) :=
  if h : ∃ B, B ⊆ S ∧ Q.f (contents v B) = Q.f (contents v S) ∧
      ∀ B' : Finset (Fin n), B' ⊂ B → Q.f (contents v B') ≠ Q.f (contents v B)
  then h.choose else ∅

theorem pickBasis_isBasis {v : Fin n → Option (Fin k)} {x : Fin n → Fin k} {S : Finset (Fin n)}
    (h : ∀ j ∈ S, v j = some (x j)) : (pull Q x).IsBasis (pickBasis Q v S) S := by
  have hc : ∀ B ⊆ S, Q.f (contents v B) = (pull Q x).f B := fun B hB => by
    rw [contents_eq fun j hj => h j (hB hj)]
    rfl
  have hex : ∃ B, B ⊆ S ∧ Q.f (contents v B) = Q.f (contents v S) ∧
      ∀ B' : Finset (Fin n), B' ⊂ B → Q.f (contents v B') ≠ Q.f (contents v B) := by
    obtain ⟨B, hB1, hB2, hB3⟩ := Problem.exists_isBasis (P := pull Q x) S
    refine ⟨B, hB1, by rw [hc B hB1, hc S Subset.rfl]; exact hB2, fun B' hB' => ?_⟩
    rw [hc B' (hB'.subset.trans hB1), hc B hB1]
    exact hB3 B' hB'
  rw [pickBasis, dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  refine ⟨h1, by rw [← hc _ h1, ← hc S Subset.rfl]; exact h2, fun B' hB' => ?_⟩
  rw [← hc B' (hB'.subset.trans h1), ← hc _ h1]
  exact h3 B' hB'

/-- The weight of a constraint with content `c`. -/
noncomputable def wc (cnt : Fin k → ℕ) (c : Fin k) : ℝ := 2 ^ cnt c

/-- The sampling probabilities of a draw with parameter `s` and estimate `Z`. -/
noncomputable def probTable (n : ℕ) (s : ℝ) (cnt : Fin k → ℕ) (Z : ℝ) : Fin n → Fin k → ℝ :=
  fun _ c => if 0 < Z then min 1 (s * wc cnt c / Z) else 1

/-- The estimate of the total weight from the read sample `A`. -/
noncomputable def estOf (s' : ℝ) (cnt : Fin k → ℕ) (Z : ℝ) (v : Fin n → Option (Fin k))
    (A : Finset (Fin n)) : ℝ :=
  (∑ j ∈ A, (v j).elim 0 fun c => wc cnt c / (if 0 < Z then min 1 (s' * wc cnt c / Z) else 1)) / 2

open scoped Classical in
/-- The violation counts after the sample with contents `C`. -/
noncomputable def bump (cnt : Fin k → ℕ) (C : Finset (Fin k)) : Fin k → ℕ :=
  fun c => cnt c + if Q.f C < Q.f (insert c C) then 1 else 0

open scoped Classical in
/-- The marks of the violators of the sample with contents `C`. -/
noncomputable def vmarks (n : ℕ) (C : Finset (Fin k)) : Fin n → Fin k → Bool :=
  fun _ c => decide (Q.f C < Q.f (insert c C))

/-- **The rounds** of Section 3, with `t` rounds left and a budget of `b` queries. -/
noncomputable def rounds : ℕ → (Fin k → ℕ) → ℝ → ℕ →
    Prog (LQ n k) LR (Option (Finset (Fin n)))
  | 0, _, _, _ => .pure none
  | t + 1, cnt, Z, b =>
    .query (.flip (probTable n (sPar' n) cnt Z)) fun M =>
    searchCall (.findAll M b) id b none fun A b₁ =>
    readSet A b₁ none fun v b₂ =>
    .query (.flip (probTable n (sPar δ) cnt (estOf (sPar' n) cnt Z v A))) fun M' =>
    searchCall (.findAll M' b₂) id b₂ none fun S b₃ =>
    readSet S b₃ none fun v' b₄ =>
    searchCall (.findOne (vmarks Q n (contents v' S)) b₄) id b₄ none fun o b₅ =>
    match o with
    | none => .pure (some (pickBasis Q v' S))
    | some _ => rounds t (bump Q cnt (contents v' S)) (estOf (sPar' n) cnt Z v A) b₅

/-- The number of rounds `T = ⌈12 δ ln n⌉`. -/
noncomputable def numRounds (δ n : ℕ) : ℕ := ⌈12 * (δ : ℝ) * Real.log n⌉₊

/-- The bound `δ² √n ln n + δ √n ln^{3/2} n` of Theorem 1. -/
noncomputable def lpBound (δ n : ℕ) : ℝ :=
  (δ : ℝ) ^ 2 * √(n : ℝ) * Real.log n + δ * √(n : ℝ) * (Real.log n * √(Real.log n))

/-- The query budget, `⌈2800 (κ + 1) (δ² √n ln n + δ √n ln^{3/2} n)⌉`. -/
noncomputable def budget (κ : ℝ) (δ n : ℕ) : ℕ := ⌈2800 * (κ + 1) * lpBound δ n⌉₊

/-- **The algorithm of Theorem 1**: read everything if `n ≤ 8 δ²` or if the budget is at least `n`,
and run the rounds with the budget otherwise. -/
noncomputable def theorem1Prog (κ : ℝ) (n : ℕ) : Prog (LQ n k) LR (Option (Finset (Fin n))) :=
  if n ≤ 8 * δ ^ 2 ∨ n ≤ budget κ δ n then
    readList (univ : Finset (Fin n)).toList (fun _ => none) fun v =>
      .pure (some (pickBasis Q v univ))
  else rounds Q δ (numRounds δ n) (fun _ => 0) n (budget κ δ n)

end Alg

/-! ## Query bound on every run -/

theorem searchCall_costLE {α β : Type} (q : LQ n k) (hq : lcost q = 0) (e : LR q → Option α × ℕ)
    (b : ℕ) (fail : β) (next : α → ℕ → Prog (LQ n k) LR β)
    (h : ∀ a b', b' ≤ b → Prog.CostLE lcost (next a b') b') :
    Prog.CostLE lcost (searchCall q e b fail next) b := by
  refine .query _ _ _ (by omega) fun r => ?_
  rw [hq, Nat.sub_zero]
  refine .query _ _ _ (min_le_right _ _) fun _ => ?_
  change Prog.CostLE lcost _ (b - min (e r).2 b)
  cases (e r).1 with
  | none => exact .pure _ _
  | some a => exact h a _ (Nat.sub_le _ _)

theorem readList_costLE {β : Type} (l : List (Fin n)) (v : Fin n → Option (Fin k))
    (next : (Fin n → Option (Fin k)) → Prog (LQ n k) LR β) (m : ℕ)
    (h : ∀ v, Prog.CostLE lcost (next v) m) :
    Prog.CostLE lcost (readList l v next) (l.length + m) := by
  induction l generalizing v with
  | nil => simpa [readList] using h v
  | cons j l ih =>
    refine .query _ _ _ (by simp [lcost]; omega) fun c => ?_
    have e : (j :: l).length + m - lcost (LQ.read j : LQ n k) = l.length + m := by
      simp [lcost]; try omega
    rw [e]; exact ih _

theorem readSet_costLE {β : Type} (A : Finset (Fin n)) (b : ℕ) (fail : β)
    (next : (Fin n → Option (Fin k)) → ℕ → Prog (LQ n k) LR β)
    (h : ∀ v b', b' ≤ b → Prog.CostLE lcost (next v b') b') :
    Prog.CostLE lcost (readSet A b fail next) b := by
  unfold readSet
  split_ifs with hA
  · have := readList_costLE A.toList (fun _ => none) (fun v => next v (b - #A)) (b - #A)
      (fun v => h v _ (Nat.sub_le _ _))
    rw [length_toList] at this
    exact this.mono _ (by omega)
  · exact .pure _ _

section Alg

variable {R : Type*} [PartialOrder R] (Q : Problem (Fin k) R) (δ : ℕ)

theorem rounds_costLE (t : ℕ) (cnt : Fin k → ℕ) (Z : ℝ) (b : ℕ) :
    Prog.CostLE lcost (rounds (n := n) Q δ t cnt Z b) b := by
  induction t generalizing cnt Z b with
  | zero => exact .pure _ _
  | succ t ih =>
    refine .query _ _ _ (Nat.zero_le _) fun M => ?_
    refine searchCall_costLE _ (by rfl) _ b _ _ fun A b₁ _ => ?_
    refine readSet_costLE _ _ _ _ fun v b₂ _ => ?_
    refine .query _ _ _ (Nat.zero_le _) fun M' => ?_
    refine searchCall_costLE _ (by rfl) _ b₂ _ _ fun S b₃ _ => ?_
    refine readSet_costLE _ _ _ _ fun v' b₄ _ => ?_
    refine searchCall_costLE _ (by rfl) _ b₄ _ _ fun o b₅ _ => ?_
    cases o with
    | none => exact .pure _ _
    | some _ => exact ih _ _ _

/-- The budget is at least `n` when `n ≤ 8 δ²` and `n ≥ 2`. -/
theorem le_budget_of_small {κ : ℝ} (hκ : 0 ≤ κ) {δ n : ℕ} (hn : 2 ≤ n) (h : n ≤ 8 * δ ^ 2) :
    n ≤ budget κ δ n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : (0.69 : ℝ) ≤ Real.log n := by
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_log (by norm_num) hn2
    linarith
  have hs : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by linarith)
  have h8 : (n : ℝ) ≤ 8 * (δ : ℝ) ^ 2 := by exact_mod_cast h
  have h1 : (δ : ℝ) ^ 2 * 0.69 ≤ (δ : ℝ) ^ 2 * √(n : ℝ) * Real.log n := by
    have := mul_le_mul hs hL (by norm_num) (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_left this (sq_nonneg (δ : ℝ))
    nlinarith
  have h2 : 0 ≤ (δ : ℝ) * √(n : ℝ) * (Real.log n * √(Real.log n)) := by
    have : 0 ≤ Real.log n := by linarith
    positivity
  have h3 : (n : ℝ) ≤ 2800 * (κ + 1) * lpBound δ n := by
    have h4 : (δ : ℝ) ^ 2 * 0.69 ≤ lpBound δ n := by unfold lpBound; linarith
    have h5 : 0 ≤ lpBound δ n := le_trans (by positivity) h4
    have h6 : 2800 * lpBound δ n ≤ 2800 * (κ + 1) * lpBound δ n :=
      mul_le_mul_of_nonneg_right (by linarith) h5
    nlinarith
  have := h3.trans (Nat.le_ceil _)
  exact_mod_cast this

/-- **Every run** of the algorithm costs at most `min n ⌈2800 (κ+1) (δ² √n ln n + δ √n ln^{3/2} n)⌉`
queries. -/
theorem theorem1Prog_costLE {κ : ℝ} (hκ : 0 ≤ κ) (hn : 2 ≤ n) :
    Prog.CostLE lcost (theorem1Prog Q δ κ n) (min n (budget κ δ n)) := by
  have hread : Prog.CostLE lcost (readList (univ : Finset (Fin n)).toList (fun _ => none) fun v =>
      (.pure (some (pickBasis Q v univ)) : Prog (LQ n k) LR _)) n := by
    have := readList_costLE (univ : Finset (Fin n)).toList (fun _ => (none : Option (Fin k)))
      (fun v => (.pure (some (pickBasis Q v univ)) : Prog (LQ n k) LR _)) 0 (fun v => .pure _ _)
    simpa using this
  unfold theorem1Prog
  split_ifs with h
  · have hb : n ≤ budget κ δ n := h.elim (le_budget_of_small hκ hn) id
    rwa [min_eq_left hb]
  · push Not at h
    rw [min_eq_right h.2.le]; exact rounds_costLE Q δ _ _ _ _

end Alg

end LPType
