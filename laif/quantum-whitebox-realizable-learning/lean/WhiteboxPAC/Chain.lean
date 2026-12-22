import WhiteboxPAC.Steps

/-!
# The closure learner on a stream and on counterexamples (Lemmas 2 to 4, finite domain)

`C` is closed under nonempty intersections, `c ∈ C` is the target and `D` a distribution on the finite domain `X`.
A state is a finite set `S ⊆ c` of positive points; its hypothesis is `cl S` and its error is `D(c \ cl S)`.

* `loo`: from any state, after `n` independent points the expected error is at most `d/(n + 1)` (Lemma 2).
* `Ch g S` is the expected value of `Σ_t g(e_t)/e_t` over the chain of hypotheses obtained by feeding the learner
  counterexamples drawn from `D` restricted to `c \ cl S` (the counterexamples of Section 2). On an iid stream a
  hypothesis of error `e` lasts `1/e` steps in expectation, so this is the expected stream value of `Σ_τ g(e_τ)`
  (`ch_step`, Lemma 4).
* `chain_time`: `Ch g_s S ≤ 6d/s` for the indicator `g_s` of `[s, ∞)`, so the expected stream time to error below
  `s` is at most `6d/s` (Lemma 3).
-/

namespace WhiteboxChain

open WhiteboxPAC Finset

variable {X : Type} [Fintype X] [DecidableEq X] (C : Set (Set X)) (c : Set X) (D : X → ℝ)

open Classical in
/-- The error of the closure hypothesis of `S`. -/
noncomputable def err (S : Finset X) : ℝ := ∑ x, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x else 0

theorem err_nonneg (hD : ∀ x, 0 ≤ D x) (S : Finset X) : 0 ≤ err C c D S :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hD x]

theorem err_anti (hD : ∀ x, 0 ≤ D x) {S S' : Finset X} (h : cl C (S : Set X) ⊆ cl C (S' : Set X)) :
    err C c D S' ≤ err C c D S := by
  unfold err
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h1 : x ∈ c ∧ x ∉ cl C (S' : Set X)
  · have : x ∈ c ∧ x ∉ cl C (S : Set X) := ⟨h1.1, fun hx => h1.2 (h hx)⟩
    rw [if_pos h1, if_pos this]
  · rw [if_neg h1]
    split_ifs
    · exact hD x
    · exact le_rfl

theorem err_congr {S S' : Finset X} (h : cl C (S : Set X) = cl C (S' : Set X)) : err C c D S = err C c D S' := by
  unfold err; rw [h]

open Classical in
/-- The number of points outside the hypothesis, which decreases along the chain. -/
noncomputable def μ (S : Finset X) : ℕ := (Finset.univ.filter fun x => x ∉ cl C (S : Set X)).card

theorem μ_lt {S : Finset X} {x : X} (hx : x ∉ cl C (S : Set X)) : μ C (insert x S) < μ C S := by
  classical
  unfold μ
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, by simp [hx], ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact subset_cl C _ (by simp)
  · intro y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun hy h => hy (cl_mono C (by simp [Set.subset_insert]) h)

open Classical in
/-- The expected value of `Σ_t g(e_t)/e_t` over the chain of hypotheses started at `S`. -/
noncomputable def Ch (g : ℝ → ℝ) (S : Finset X) : ℝ :=
  if 0 < err C c D S then
    (g (err C c D S) + ∑ x : X, if h : x ∈ c ∧ x ∉ cl C (S : Set X) then D x * Ch g (insert x S) else 0) /
      err C c D S
  else 0
termination_by μ C S
decreasing_by exact μ_lt C h.2

/-- One step of the stream: a positive point outside the hypothesis is added. -/
noncomputable def next (S : Finset X) (x : X) : Finset X := by
  classical exact if x ∈ c ∧ x ∉ cl C (S : Set X) then insert x S else S

/-- The state after the points `xs`, in order. -/
noncomputable def fold : (n : ℕ) → Finset X → (Fin n → X) → Finset X
  | 0, S, _ => S
  | n + 1, S, xs => fold n (next C c S (xs 0)) (Fin.tail xs)

/-- The probability weight of a sequence of independent points. -/
def wt {n : ℕ} (xs : Fin n → X) : ℝ := ∏ i, D (xs i)

variable {C c D}
variable (hC : ∀ F ⊆ C, F.Nonempty → ⋂₀ F ∈ C) (hc : c ∈ C) (hD : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1)
include hD

theorem wt_nonneg {n : ℕ} (xs : Fin n → X) : 0 ≤ wt D xs := Finset.prod_nonneg fun i _ => hD _

omit hD in
theorem sum_succ {n : ℕ} (F : (Fin (n + 1) → X) → ℝ) :
    ∑ ys, F ys = ∑ x, ∑ xs : Fin n → X, F (Fin.cons x xs) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => X) _ _ fun p => rfl).symm

omit hD in
theorem wt_cons {n : ℕ} (x : X) (xs : Fin n → X) : wt D (Fin.cons x xs : Fin (n + 1) → X) = D x * wt D xs := by
  simp [wt, Fin.prod_univ_succ]

include hD1 in
theorem wt_sum (n : ℕ) : ∑ xs : Fin n → X, wt D xs = 1 := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [sum_succ]
    simp only [wt_cons, ← Finset.mul_sum, ih, mul_one, hD1]

/-! ### The chain and the stream -/

omit hD in
open Classical in
theorem Ch_eq (g : ℝ → ℝ) (S : Finset X) :
    Ch C c D g S = if 0 < err C c D S then
      (g (err C c D S) + ∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x * Ch C c D g (insert x S) else 0) /
        err C c D S else 0 := by
  rw [Ch]
  congr 2

omit hD in
theorem Ch_of_err (g : ℝ → ℝ) {S : Finset X} (h : ¬ 0 < err C c D S) : Ch C c D g S = 0 := by
  rw [Ch, if_neg h]

theorem Ch_zero (g : ℝ → ℝ) {S : Finset X} (h : err C c D S = 0) {x : X} :
    Ch C c D g (next C c S x) = 0 := by
  apply Ch_of_err
  have : err C c D (next C c S x) ≤ err C c D S := by
    apply err_anti C c D hD
    unfold next
    split_ifs
    · exact cl_mono C (by simp [Set.subset_insert])
    · exact le_rfl
  linarith

/-- **Lemma 4** in recursion form: the chain value equals one stream step plus the chain value after it. -/
theorem ch_step (hD1 : ∑ x, D x = 1) (g : ℝ → ℝ) (S : Finset X) :
    Ch C c D g S = (if 0 < err C c D S then g (err C c D S) else 0) +
      ∑ x, D x * Ch C c D g (next C c S x) := by
  classical
  by_cases he : 0 < err C c D S
  · have hsplit : ∑ x, D x * Ch C c D g (next C c S x) =
        (∑ x, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x * Ch C c D g (insert x S) else 0) +
          (1 - err C c D S) * Ch C c D g S := by
      have h1 : 1 - err C c D S = ∑ x, if x ∈ c ∧ x ∉ cl C (S : Set X) then 0 else D x := by
        rw [← hD1, err, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [h1, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold next
      split_ifs <;> ring
    have hmul : err C c D S * Ch C c D g S = g (err C c D S) +
        ∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x * Ch C c D g (insert x S) else 0 := by
      rw [Ch_eq, if_pos he]
      field_simp
    rw [hsplit, if_pos he]
    linear_combination hmul
  · have h0 : err C c D S = 0 := le_antisymm (not_lt.1 he) (err_nonneg C c D hD S)
    rw [Ch_of_err g he, if_neg he]
    simp [Ch_zero hD g h0]

/-- Iterating `ch_step`: with `g ≤ 1`, the chain value is at most `n` plus its expected value after `n` stream
points. -/
theorem ch_iter (hD1 : ∑ x, D x = 1) {g : ℝ → ℝ} (hg : ∀ e, 0 < e → g e ≤ 1) (n : ℕ) (S : Finset X) :
    Ch C c D g S ≤ n + ∑ xs : Fin n → X, wt D xs * Ch C c D g (fold C c n S xs) := by
  induction n generalizing S with
  | zero => simp [fold, wt]
  | succ n ih =>
    rw [ch_step hD hD1 g S, sum_succ]
    have h1 : (if 0 < err C c D S then g (err C c D S) else 0) ≤ 1 := by
      split_ifs with h
      · exact hg _ h
      · norm_num
    have h2 : ∑ x, D x * Ch C c D g (next C c S x) ≤
        ∑ x, D x * (n + ∑ xs : Fin n → X, wt D xs * Ch C c D g (fold C c n (next C c S x) xs)) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _) (hD x)
    have h3 : ∑ x, D x * (n + ∑ xs : Fin n → X, wt D xs * Ch C c D g (fold C c n (next C c S x) xs)) =
        n + ∑ x, ∑ xs : Fin n → X, wt D (Fin.cons x xs : Fin (n + 1) → X) *
          Ch C c D g (fold C c (n + 1) S (Fin.cons x xs)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hD1, one_mul, Finset.mul_sum, wt_cons,
        fold, Fin.cons_zero, Fin.tail_cons, mul_assoc]
    push_cast
    linarith

/-! ### Closures along the stream -/

include hC hc

theorem cl_mem_C {S : Set X} (hS : S ⊆ c) : cl C S ∈ C := cl_mem C hC ⟨c, hc, hS⟩

theorem cl_insert_of_mem {S : Set X} (hS : S ⊆ c) {x : X} (hx : x ∈ cl C S) : cl C (insert x S) = cl C S :=
  le_antisymm (cl_le C (cl_mem_C hC hc hD hS) (Set.insert_subset hx (subset_cl C S)))
    (cl_mono C (Set.subset_insert _ _))

theorem cl_union_congr {A A' B : Set X} (hA : A ⊆ c) (hA' : A' ⊆ c) (hB : B ⊆ c) (h : cl C A = cl C A') :
    cl C (A ∪ B) = cl C (A' ∪ B) := by
  have one : ∀ {P Q : Set X}, P ⊆ c → Q ⊆ c → cl C P = cl C Q → cl C (P ∪ B) ⊆ cl C (Q ∪ B) := by
    intro P Q hP hQ hPQ
    apply cl_le C (cl_mem_C hC hc hD (Set.union_subset hQ hB))
    apply Set.union_subset
    · exact (subset_cl C P).trans (hPQ ▸ cl_mono C Set.subset_union_left)
    · exact Set.subset_union_right.trans (subset_cl C _)
  exact le_antisymm (one hA hA' h) (one hA' hA h.symm)

omit hC hc hD in
theorem range_eq_insert {n : ℕ} (xs : Fin (n + 1) → X) :
    Set.range xs = insert (xs 0) (Set.range (Fin.tail xs)) := by
  conv_lhs => rw [← Fin.cons_self_tail xs]
  rw [Fin.range_cons]

theorem fold_spec (n : ℕ) (S : Finset X) (hS : (S : Set X) ⊆ c) (xs : Fin n → X) :
    (fold C c n S xs : Set X) ⊆ c ∧ cl C (fold C c n S xs : Set X) = cl C ((S : Set X) ∪ (Set.range xs ∩ c)) := by
  classical
  induction n generalizing S with
  | zero => exact ⟨hS, by simp [fold]⟩
  | succ n ih =>
    have hnext : (next C c S (xs 0) : Set X) ⊆ c ∧ cl C (next C c S (xs 0) : Set X) =
        cl C ((S : Set X) ∪ ({xs 0} ∩ c)) := by
      unfold next
      split_ifs with h
      · refine ⟨by simp [Set.insert_subset_iff, h.1, hS], ?_⟩
        congr 1; ext y; simp [h.1, or_comm]
      · refine ⟨hS, ?_⟩
        by_cases h0 : xs 0 ∈ c
        · have hcl : xs 0 ∈ cl C (S : Set X) := by by_contra h'; exact h ⟨h0, h'⟩
          rw [show (S : Set X) ∪ ({xs 0} ∩ c) = insert (xs 0) (S : Set X) by ext y; simp [h0, or_comm],
            cl_insert_of_mem hC hc hD hS hcl]
        · congr 1; ext y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · intro hy; exact Or.inl hy
          · rintro (hy | ⟨rfl, hy⟩)
            · exact hy
            · exact absurd hy h0
    obtain ⟨ih1, ih2⟩ := ih (next C c S (xs 0)) hnext.1 (Fin.tail xs)
    refine ⟨ih1, ?_⟩
    simp only [fold]
    rw [ih2, cl_union_congr hC hc hD hnext.1 (Set.union_subset hS Set.inter_subset_right)
      Set.inter_subset_right hnext.2, range_eq_insert]
    congr 1; ext y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto

/-! ### Lemma 2: leave-one-out from any state -/

omit hC hc hD in
theorem image_ne_zero {n : ℕ} (x : X) (xs : Fin n → X) :
    (Fin.cons x xs : Fin (n + 1) → X) '' {j | j ≠ 0} = Set.range xs := by
  ext y
  simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact ⟨k, by simp⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.succ, Fin.succ_ne_zero k, by simp⟩

/-- `ys i` is a positive point outside the closure of `S₀` and the other positive points. -/
def Ev (C : Set (Set X)) (c : Set X) (S₀ : Finset X) {n : ℕ} (ys : Fin (n + 1) → X) (i : Fin (n + 1)) : Prop :=
  ys i ∈ c ∧ ys i ∉ cl C ((S₀ : Set X) ∪ (ys '' {j | j ≠ i} ∩ c))

theorem card_ev {d : ℕ} (hVC : ∀ S : Finset X, (∀ T ⊆ (S : Set X), ∃ h ∈ C, h ∩ S = T) → S.card ≤ d)
    (S₀ : Finset X) (hS₀ : (S₀ : Set X) ⊆ c) {n : ℕ} (ys : Fin (n + 1) → X)
    [DecidablePred fun i => Ev C c S₀ ys i] :
    (Finset.univ.filter fun i => Ev C c S₀ ys i).card ≤ d := by
  classical
  let T : Finset X := S₀ ∪ Finset.univ.filter fun x => x ∈ Set.range ys ∧ x ∈ c
  have hTc : (T : Set X) ⊆ c := by
    intro x hx
    simp only [T, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_union,
      Set.mem_setOf_eq, Finset.mem_coe] at hx
    rcases hx with hx | hx
    · exact hS₀ hx
    · exact hx.2
  have hess := essential_card C hC hVC T ⟨c, hc, hTc⟩
  refine le_trans (Finset.card_le_card_of_injOn ys ?_ ?_) hess
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
    have hiT : ys i ∈ T := by simp [T, hi.1]
    refine ⟨hiT, fun heq => hi.2 ?_⟩
    have hsub : (T : Set X) \ {ys i} ⊆ (S₀ : Set X) ∪ (ys '' {j | j ≠ i} ∩ c) := by
      rintro t ⟨ht, hne⟩
      simp only [T, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_union,
        Set.mem_setOf_eq, Finset.mem_coe] at ht
      rcases ht with ht | ⟨⟨j, rfl⟩, hjc⟩
      · exact Or.inl ht
      · refine Or.inr ⟨⟨j, fun hji => hne (by simp [hji]), rfl⟩, hjc⟩
    have : ys i ∈ cl C (T : Set X) := subset_cl C _ (Finset.mem_coe.2 hiT)
    rw [← heq] at this
    exact cl_mono C hsub this
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi hj
    by_contra hne
    exact hi.2 (subset_cl C _ (Or.inr ⟨⟨j, Ne.symm hne, hij.symm⟩, hi.1⟩))

include hD1 in
/-- **Lemma 2.** From any state `S₀ ⊆ c`, the expected error after `n` independent points is at most
`d/(n + 1)`. -/
theorem loo {d : ℕ} (hVC : ∀ S : Finset X, (∀ T ⊆ (S : Set X), ∃ h ∈ C, h ∩ S = T) → S.card ≤ d)
    (S₀ : Finset X) (hS₀ : (S₀ : Set X) ⊆ c) (n : ℕ) :
    ∑ xs : Fin n → X, wt D xs * err C c D (fold C c n S₀ xs) ≤ d / (n + 1) := by
  classical
  let F : (Fin (n + 1) → X) → Fin (n + 1) → ℝ := fun ys i => wt D ys * if Ev C c S₀ ys i then 1 else 0
  -- the left side is the probability of the event at index 0
  have ha : ∑ xs : Fin n → X, wt D xs * err C c D (fold C c n S₀ xs) = ∑ ys, F ys 0 := by
    rw [sum_succ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [err, (fold_spec hC hc hD n S₀ hS₀ xs).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [F, Ev, wt_cons, Fin.cons_zero, image_ne_zero]
    split_ifs <;> ring
  -- every index has the same probability
  have hb : ∀ i, ∑ ys, F ys i = ∑ ys, F ys 0 := by
    intro i
    let σ := Equiv.swap (0 : Fin (n + 1)) i
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl X)) _ _ fun ys => ?_
    have hw : wt D (Equiv.arrowCongr σ (Equiv.refl X) ys) = wt D ys := by
      simp only [wt, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_id, Function.comp_apply]
      exact Equiv.prod_comp σ.symm (fun j => D (ys j))
    have hs : σ.symm '' {j | j ≠ 0} = {j | j ≠ i} := by
      ext y
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩ h
        apply hj
        simpa [σ, Equiv.swap_apply_eq_iff] using h
      · intro hy
        refine ⟨σ y, ?_, by simp⟩
        simpa [σ, Equiv.swap_apply_eq_iff] using hy
    have hfun : Equiv.arrowCongr σ (Equiv.refl X) ys = ys ∘ σ.symm := by
      ext j; simp [Equiv.arrowCongr_apply]
    have h0i : σ.symm 0 = i := by simp [σ]
    have he : Ev C c S₀ (Equiv.arrowCongr σ (Equiv.refl X) ys) 0 ↔ Ev C c S₀ ys i := by
      simp only [Ev, hfun, Function.comp_apply, h0i]
      rw [show (fun a => ys (σ.symm a)) '' {j | j ≠ 0} = ys '' {j | j ≠ i} by
        rw [show (fun a => ys (σ.symm a)) = ys ∘ σ.symm from rfl, Set.image_comp, hs]]
    simp only [F, hw, he]
  have hc' : ((n : ℝ) + 1) * ∑ ys, F ys 0 ≤ d := by
    calc ((n : ℝ) + 1) * ∑ ys, F ys 0 = ∑ i : Fin (n + 1), ∑ ys, F ys i := by
          rw [Finset.sum_congr rfl fun i _ => hb i]; simp
      _ = ∑ ys, wt D ys * (Finset.univ.filter fun i => Ev C c S₀ ys i).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ys _ => ?_
          simp only [F, ← Finset.mul_sum, Finset.sum_boole]
      _ ≤ ∑ ys : Fin (n + 1) → X, wt D ys * d :=
          Finset.sum_le_sum fun ys _ => mul_le_mul_of_nonneg_left
            (by exact_mod_cast card_ev hC hc hD hVC S₀ hS₀ ys) (wt_nonneg hD ys)
      _ = d := by rw [← Finset.sum_mul, wt_sum hD hD1, one_mul]
  rw [ha, le_div_iff₀ (by positivity)]
  linarith

/-! ### Lemma 3: the expected time to error below `s` -/

/-- The indicator of `[s, ∞)`. -/
noncomputable def ind (s : ℝ) (e : ℝ) : ℝ := if s ≤ e then 1 else 0

omit hC hc in
theorem Ch_nonneg {g : ℝ → ℝ} (hg : ∀ e, 0 ≤ g e) (S : Finset X) : 0 ≤ Ch C c D g S := by
  classical
  induction h : μ C S using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    rw [Ch_eq]
    split_ifs with he
    · refine div_nonneg (add_nonneg (hg _) (Finset.sum_nonneg fun x _ => ?_)) he.le
      split_ifs with hx
      · exact mul_nonneg (hD x) (ih _ (h ▸ μ_lt C hx.2) _ rfl)
      · exact le_rfl
    · exact le_rfl

omit hC hc in
theorem Ch_ind_zero {s : ℝ} (S : Finset X) (hS : err C c D S < s) : Ch C c D (ind s) S = 0 := by
  classical
  induction h : μ C S using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    rw [Ch_eq]
    split_ifs with he
    · have hsum : (∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x * Ch C c D (ind s) (insert x S) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx
        · rw [ih _ (h ▸ μ_lt C hx.2) _ (lt_of_le_of_lt (err_anti C c D hD
            (cl_mono C (by simp [Set.subset_insert]))) hS) rfl, mul_zero]
        · rfl
      rw [hsum, ind, if_neg (not_le.2 hS)]
      simp
    · rfl

include hD1 in
/-- **Lemma 3** (with Lemma 4): the chain value of the indicator of `[s, ∞)`, which is the expected number of
stream steps with error at least `s`, is at most `6d/s`. -/
theorem chain_time {d : ℕ} (hd : 1 ≤ d)
    (hVC : ∀ S : Finset X, (∀ T ⊆ (S : Set X), ∃ h ∈ C, h ∩ S = T) → S.card ≤ d)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (S : Finset X) (hS : (S : Set X) ⊆ c) :
    Ch C c D (ind s) S ≤ 6 * d / s := by
  classical
  have hind0 : ∀ e, 0 ≤ ind s e := fun e => by unfold ind; split_ifs <;> norm_num
  obtain ⟨S', hS'mem, hmax⟩ := (Finset.univ.filter fun T : Finset X => (T : Set X) ⊆ c).exists_max_image
    (Ch C c D (ind s)) ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'mem
  set A := Ch C c D (ind s) S' with hA
  have hA0 : 0 ≤ A := Ch_nonneg hD hind0 S'
  set n := ⌈2 * (d : ℝ) / s⌉₊ with hn
  have h1 := ch_iter (C := C) (c := c) hD hD1 (g := ind s) (fun e _ => by unfold ind; split_ifs <;> norm_num) n S'
  have h2 : ∀ xs : Fin n → X, Ch C c D (ind s) (fold C c n S' xs) ≤ A / s * err C c D (fold C c n S' xs) := by
    intro xs
    have hfc := (fold_spec hC hc hD n S' hS'mem xs).1
    by_cases hlt : err C c D (fold C c n S' xs) < s
    · rw [Ch_ind_zero hD _ hlt]
      exact mul_nonneg (div_nonneg hA0 hs.le) (err_nonneg C c D hD _)
    · have hle := hmax _ (by simpa using hfc)
      calc Ch C c D (ind s) (fold C c n S' xs) ≤ A := hle
        _ = A / s * s := by field_simp
        _ ≤ A / s * err C c D (fold C c n S' xs) :=
            mul_le_mul_of_nonneg_left (not_lt.1 hlt) (div_nonneg hA0 hs.le)
  have h3 : ∑ xs : Fin n → X, wt D xs * Ch C c D (ind s) (fold C c n S' xs) ≤ A / s * (d / (n + 1)) := by
    calc ∑ xs : Fin n → X, wt D xs * Ch C c D (ind s) (fold C c n S' xs)
        ≤ ∑ xs : Fin n → X, wt D xs * (A / s * err C c D (fold C c n S' xs)) :=
          Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left (h2 xs) (wt_nonneg hD xs)
      _ = A / s * ∑ xs : Fin n → X, wt D xs * err C c D (fold C c n S' xs) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun xs _ => by ring
      _ ≤ A / s * (d / (n + 1)) :=
          mul_le_mul_of_nonneg_left (loo hC hc hD hD1 hVC S' hS'mem n) (div_nonneg hA0 hs.le)
  have hceil : 2 * (d : ℝ) / s ≤ n := Nat.le_ceil _
  have hceil' : (n : ℝ) < 2 * d / s + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4 : A / s * (d / (n + 1)) ≤ A / 2 := by
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have : (d : ℝ) / (n + 1) ≤ s / 2 := by
      rw [div_le_iff₀ hpos]
      have := (div_le_iff₀ hs).1 hceil
      nlinarith
    calc A / s * (d / (n + 1)) ≤ A / s * (s / 2) := mul_le_mul_of_nonneg_left this (div_nonneg hA0 hs.le)
      _ = A / 2 := by field_simp
  have hA2 : A ≤ 2 * n := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h5 : 2 * (n : ℝ) ≤ 6 * d / s := by
    have h22 : 2 ≤ 2 * (d : ℝ) / s := by
      rw [le_div_iff₀ hs]; nlinarith
    have : 6 * (d : ℝ) / s = 3 * (2 * d / s) := by ring
    rw [this]; linarith
  have hSA : Ch C c D (ind s) S ≤ A := hmax S (by simpa using hS)
  linarith

omit hC hc in
include hD1 in
/-- Non-vacuity: the chain value is at least `1` at every state with error at least `s > 0`. -/
theorem chain_time_content {s : ℝ} (hs : 0 < s) (S : Finset X) (hS : s ≤ err C c D S) :
    1 ≤ Ch C c D (ind s) S := by
  have hind0 : ∀ e, 0 ≤ ind s e := fun e => by unfold ind; split_ifs <;> norm_num
  rw [ch_step hD hD1, if_pos (lt_of_lt_of_le hs hS), ind, if_pos hS]
  have : 0 ≤ ∑ x, D x * Ch C c D (ind s) (next C c S x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hD x) (Ch_nonneg hD hind0 _)
  linarith

end WhiteboxChain
