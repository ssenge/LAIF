import TTNSTest.Acc
import TTNSTest.Distance

/-!
# The acceptance identity of the joint cut test on classical tree states

A rooted tree is a `CutTree` (`TTNSTest.Distance`) whose first end `e1 k` of every edge lies in
`side k`: then `e1 k` is the lower end (the child), `e2 k` the upper end (the parent), and
`side k` the set of vertices below `k`. The sets `side k` are laminar. Every finite tree with a
chosen root is an instance (take `side k` the component of the tree minus `k` that avoids the
root); `pathTree m` (the path rooted at an end) and `star3` (the star with three leaves rooted at
its centre) are given explicitly with `pathTree_rooted` and `star3_rooted`.

`N` copies of the classical tree state `ψ_p` form the vector `stateN p Z = ∏ i, state p (Z i)`.
For an edge `k` and a permutation `π` of the copies, `act k π` lets every vertex of `side k` take
its data from copy `π i`. The projector of edge `k` is `proj (coef k) k`, the operator
`f ↦ (Z ↦ ∑ π, coef k π * f (act k π Z))`, and for a list `l` of the edges, `projL coef l` is the
composite of the projectors in the order of `l`. The acceptance is
`accept p coef l = ∑ Z, stateN p Z * projL coef l (stateN p) Z`.

Main results, for a site-factor law `p x = c ∏_v φ_v(x_δ(v))` with `c ≥ 0`, `φ ≥ 0`:

* `projL_eq`: the composite of the projectors is a sum over tuples of permutations.
* `sum_stateN_reidx`: the overlap of `N` copies with a vertexwise rearrangement of the copies is the
  weight of the configurations whose rearrangement stays consistent at every edge.
* `tuple_sum`: a triangular change of variables on the tuples of permutations, using that every
  coefficient function is a class function.
* `acceptance_identity`: if every `coef k` satisfies `WSSCoeff`, then for every order of the edges
  `accept p coef l = AccS p r N univ`, the expectation over `N` independent samples of the product
  over the edges of the probability that a uniform rearrangement of the edge word has no strictly
  decreasing subsequence of length `r + 1`.

The one assumed classical input is `WSSCoeff` (weak Schur sampling). Content: `wss_two` and
`wss_one` show that `WSSCoeff` holds for the symmetric projector on two copies and for one copy,
and `ex_accept` evaluates the acceptance of the uniform law on one edge with two copies to `3/4`.
-/

namespace TTNSTest

open Finset

noncomputable section

/-- Coefficients of the projector of weak Schur sampling onto the shapes with at most `r` rows,
written as a combination `∑ π, coef π • π` of permutations of `N` copies: `coef` is a class
function, and for every word `w` the sum of the coefficients over the permutations that fix `w`
equals the probability that a uniformly random rearrangement of `w` has no strictly decreasing
subsequence of length `r + 1`. This follows from the identity of [4] for weak Schur sampling of
`ρ^⊗N` with `ρ` diagonal (Schur-Weyl duality), together with the fact that the number of rows of
the shape given by the Robinson-Schensted correspondence is the length of the longest strictly
decreasing subsequence. -/
def WSSCoeff (A : Type*) [LinearOrder A] (r N : ℕ) (coef : Equiv.Perm (Fin N) → ℝ) : Prop :=
  (∀ π σ : Equiv.Perm (Fin N), coef (σ * π * σ⁻¹) = coef π) ∧
    ∀ w : Fin N → A,
      ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin N) => w ∘ ⇑π = w), coef π = shuf r w

/-- Indicator that the permutation `ρ` of the positions fixes the word `w`. -/
def fixInd {A : Type*} [DecidableEq A] {N : ℕ} (w : Fin N → A) (ρ : Equiv.Perm (Fin N)) : ℝ :=
  if w ∘ ⇑ρ = w then 1 else 0

/-- Splitting a sum over functions at one coordinate. -/
theorem sum_split {K P : Type*} [Fintype K] [DecidableEq K] [Fintype P] [DecidableEq P] [One P]
    (a : K) (G : (K → P) → ℝ) :
    ∑ π, G π = ∑ ρ : P, ∑ π : K → P, if π a = 1 then G (Function.update π a ρ) else 0 := by
  have h1 : ∑ x ∈ univ.filter (fun x : P × (K → P) => x.2 a = 1), G (Function.update x.2 a x.1) =
      ∑ ρ : P, ∑ π : K → P, if π a = 1 then G (Function.update π a ρ) else 0 := by
    simp only [Finset.sum_filter, Fintype.sum_prod_type]
  rw [← h1]
  symm
  refine Finset.sum_nbij' (fun x => Function.update x.2 a x.1)
    (fun π => (π a, Function.update π a 1)) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_univ _
  · intro π _
    simp
  · rintro ⟨ρ, π⟩ hx
    have hx' : π a = 1 := by simpa using hx
    refine Prod.ext (by simp) (funext fun k => ?_)
    by_cases hk : k = a
    · subst hk
      simp [hx']
    · simp [Function.update_apply, hk]
  · intro π _
    funext k
    by_cases hk : k = a
    · subst hk
      simp
    · simp [Function.update_apply, hk]
  · intro x _
    rfl

/-- Every permutation of two elements is the identity or the swap. -/
theorem perm_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have hne : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
  have h0 := (σ 0).isLt
  have h1 := (σ 1).isLt
  have hv : (σ 0).val ≠ (σ 1).val := fun e => hne (Fin.ext e)
  rcases Nat.lt_or_ge (σ 0).val 1 with h | h
  · left
    refine Equiv.ext (Fin.forall_fin_two.mpr ⟨Fin.ext ?_, Fin.ext ?_⟩) <;>
      simp only [Equiv.Perm.one_apply, Fin.val_zero, Fin.val_one] <;> omega
  · right
    refine Equiv.ext (Fin.forall_fin_two.mpr ⟨Fin.ext ?_, Fin.ext ?_⟩) <;>
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.val_zero, Fin.val_one] <;>
      omega

/-- A sum over the permutations of two elements. -/
theorem sum_perm_two {M : Type*} [AddCommMonoid M] (g : Equiv.Perm (Fin 2) → M) :
    ∑ σ, g σ = g 1 + g (Equiv.swap 0 1) := by
  have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact perm_two σ
  rw [huniv, Finset.sum_pair]
  intro h
  have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  simp at this

variable {A : Type*} [LinearOrder A]

/-- `shuf 1` on words of length two: `1` for a constant word, `1/2` otherwise. -/
theorem shuf_two (w : Fin 2 → A) : shuf 1 w = if w 0 = w 1 then 1 else 1 / 2 := by
  by_cases h : w 0 = w 1
  · rw [if_pos h]
    have hw : w = fun _ => w 0 := funext (Fin.forall_fin_two.mpr ⟨rfl, h.symm⟩)
    rw [hw]
    exact shuf_const one_pos _
  · rw [if_neg h]
    unfold shuf
    rw [Finset.card_filter, sum_perm_two]
    simp only [rejL_two, Function.comp_apply, Equiv.Perm.one_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Nat.factorial_two]
    rcases lt_or_gt_of_ne h with h' | h' <;> norm_num [h', not_lt.2 h'.le]

/-- Content: the symmetric projector `(1 + swap)/2` on two copies satisfies `WSSCoeff` with
`r = 1`, so the hypothesis is satisfiable. -/
theorem wss_two : WSSCoeff A 1 2 (fun _ => 1 / 2) := by
  refine ⟨fun _ _ => rfl, fun w => ?_⟩
  show ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin 2) => w ∘ ⇑π = w), (1 / 2 : ℝ) = shuf 1 w
  rw [Finset.sum_filter, sum_perm_two, shuf_two]
  have h1 : w ∘ ⇑(1 : Equiv.Perm (Fin 2)) = w := funext fun _ => rfl
  have h2 : w ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = w ↔ w 0 = w 1 := by
    constructor
    · intro e
      have := congrFun e 0
      simp only [Function.comp_apply, Equiv.swap_apply_left] at this
      exact this.symm
    · intro e
      exact funext (Fin.forall_fin_two.mpr ⟨by simp [e], by simp [e]⟩)
  rw [if_pos h1]
  by_cases h : w 0 = w 1
  · rw [if_pos (h2.2 h), if_pos h]
    norm_num
  · rw [if_neg (fun e => h (h2.1 e)), if_neg h]
    norm_num

/-- Content: with one copy the identity coefficient satisfies `WSSCoeff` for every `r ≥ 1`. -/
theorem wss_one {r : ℕ} (hr : 0 < r) : WSSCoeff A r 1 (fun _ => 1) := by
  refine ⟨fun _ _ => rfl, fun w => ?_⟩
  show ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin 1) => w ∘ ⇑π = w), (1 : ℝ) = shuf r w
  have hs : shuf r w = 1 := by
    have hw : w = fun _ => w 0 := funext fun i => congrArg w (Subsingleton.elim i 0)
    rw [hw]
    exact shuf_const hr _
  have hf : univ.filter (fun π : Equiv.Perm (Fin 1) => w ∘ ⇑π = w) = univ :=
    Finset.filter_true_of_mem fun π _ => funext fun i => congrArg w (Subsingleton.elim (π i) i)
  rw [hs, hf, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

/-- Rearranging the copies: `(∀ i, w (s i) = w (t i))` means that `s * t⁻¹` fixes `w`. -/
theorem cond_iff {K : Type*} {N : ℕ} (X : Fin N → K → A) (j : K) (s t : Equiv.Perm (Fin N)) :
    (∀ i, X (s i) j = X (t i) j) ↔ (fun i => X i j) ∘ ⇑(s * t⁻¹) = fun i => X i j := by
  constructor
  · intro h
    funext i
    have := h (t⁻¹ i)
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    simpa using this
  · intro h i
    simpa [Equiv.Perm.mul_apply] using congrFun h (t i)

namespace CutTree

variable {V K : Type*} (T : CutTree V K) [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  [Fintype A] {N : ℕ}

/-- Edge `k` and a permutation `π` of the copies: every vertex of `side k` takes its data from
copy `π i`. -/
def act (k : K) (π : Equiv.Perm (Fin N)) (Z : Fin N → T.Conf A) : Fin N → T.Conf A :=
  fun i v => if v ∈ T.side k then Z (π i) v else Z i v

/-- The projector of edge `k` with coefficients `c`, acting on functions of `N` copies. -/
def proj (c : Equiv.Perm (Fin N) → ℝ) (k : K) (f : (Fin N → T.Conf A) → ℝ)
    (Z : Fin N → T.Conf A) : ℝ :=
  ∑ π, c π * f (T.act k π Z)

/-- The composite of the projectors of the edges of `l`, in the order of `l`. -/
def projL (coef : K → Equiv.Perm (Fin N) → ℝ) :
    List K → ((Fin N → T.Conf A) → ℝ) → (Fin N → T.Conf A) → ℝ
  | [], f => f
  | a :: t, f => T.proj (coef a) a (projL coef t f)

/-- The amplitude of `N` copies of the classical tree state. -/
def stateN (p : (K → A) → ℝ) (Z : Fin N → T.Conf A) : ℝ := ∏ i, T.state p (Z i)

/-- Acceptance of the test with the projectors in the order of `l`. -/
def accept (p : (K → A) → ℝ) (coef : K → Equiv.Perm (Fin N) → ℝ) (l : List K) : ℝ :=
  ∑ Z : Fin N → T.Conf A, T.stateN p Z * T.projL coef l (T.stateN p) Z

/-- The action of a tuple of permutations, one per edge, in the order of `l`. -/
def actL (π : K → Equiv.Perm (Fin N)) : List K → (Fin N → T.Conf A) → (Fin N → T.Conf A)
  | [], Z => Z
  | a :: t, Z => actL π t (T.act a (π a) Z)

/-- The permutation that moves vertex `v`: the ordered product of the `π k` over the edges `k` of
`l` with `v ∈ side k`. -/
def sig (π : K → Equiv.Perm (Fin N)) : List K → V → Equiv.Perm (Fin N)
  | [], _ => 1
  | a :: t, v => if v ∈ T.side a then π a * sig π t v else sig π t v

/-- Rearranging the copies vertex by vertex. -/
def reidx (σ : V → Equiv.Perm (Fin N)) (Z : Fin N → T.Conf A) : Fin N → T.Conf A :=
  fun i v => Z (σ v i) v

/-- The weight of a permutation of edge `k` in the expansion over the edges of `l`; edges outside
`l` carry the identity. -/
def wt (coef : K → Equiv.Perm (Fin N) → ℝ) (l : List K) (k : K) (ρ : Equiv.Perm (Fin N)) : ℝ :=
  if k ∈ l then coef k ρ else if ρ = 1 then 1 else 0

/-- The permutation that compares the copies at the two ends of edge `j`. -/
def edgePerm (π : K → Equiv.Perm (Fin N)) (l : List K) (j : K) : Equiv.Perm (Fin N) :=
  T.sig π l (T.e1 j) * (T.sig π l (T.e2 j))⁻¹

theorem actL_congr (l : List K) {π π' : K → Equiv.Perm (Fin N)} (h : ∀ k ∈ l, π k = π' k)
    (Z : Fin N → T.Conf A) : T.actL π l Z = T.actL π' l Z := by
  induction l generalizing Z with
  | nil => rfl
  | cons a t ih =>
    simp only [actL]
    rw [h a (by simp), ih (fun k hk => h k (by simp [hk]))]

theorem actL_eq (π : K → Equiv.Perm (Fin N)) (l : List K) (Z : Fin N → T.Conf A) :
    T.actL π l Z = T.reidx (T.sig π l) Z := by
  induction l generalizing Z with
  | nil =>
    funext i v
    simp only [actL, reidx, sig, Equiv.Perm.one_apply]
  | cons a t ih =>
    funext i v
    simp only [actL, ih, reidx, act, sig]
    by_cases h : v ∈ T.side a
    · simp only [if_pos h, Equiv.Perm.mul_apply]
    · simp only [if_neg h]

/-- The composite of the projectors as a sum over tuples of permutations. -/
theorem projL_eq (coef : K → Equiv.Perm (Fin N) → ℝ) (l : List K) (hl : l.Nodup) :
    ∀ (f : (Fin N → T.Conf A) → ℝ) (Z : Fin N → T.Conf A),
      T.projL coef l f Z =
        ∑ π : K → Equiv.Perm (Fin N), (∏ k, wt coef l k (π k)) * f (T.actL π l Z) := by
  induction l with
  | nil =>
    intro f Z
    have h : ∀ π : K → Equiv.Perm (Fin N), (∏ k, wt coef [] k (π k)) = if π = 1 then 1 else 0 := by
      intro π
      by_cases hπ : π = 1
      · rw [if_pos hπ]
        subst hπ
        exact Finset.prod_eq_one fun k _ => by simp [wt]
      · rw [if_neg hπ]
        obtain ⟨k, hk⟩ : ∃ k, π k ≠ 1 := by
          by_contra hc
          push_neg at hc
          exact hπ (funext hc)
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [wt, hk])
    simp only [projL, actL, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  | cons a t ih =>
    intro f Z
    obtain ⟨hat, htl⟩ := List.nodup_cons.mp hl
    have hw_ne : ∀ k, k ≠ a → wt coef (a :: t) k = wt coef t k := fun k hk => by
      funext ρ
      simp [wt, hk]
    have hwa : wt coef (a :: t) a = coef a := by
      funext ρ
      simp [wt]
    have hwt1 : wt coef t a 1 = 1 := by simp [wt, hat]
    refine Eq.trans ?_ (sum_split a _).symm
    simp only [projL, proj]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [ih htl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hua : Function.update π a ρ a = ρ := by simp
    by_cases hπ : π a = 1
    · rw [if_pos hπ]
      have hprod : (∏ k, wt coef (a :: t) k (Function.update π a ρ k)) =
          coef a ρ * ∏ k, wt coef t k (π k) := by
        rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase univ _ (Finset.mem_univ a)]
        rw [hua, hwa, hπ, hwt1, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        have hka : k ≠ a := Finset.ne_of_mem_erase hk
        rw [hw_ne k hka, Function.update_apply, if_neg hka]
      have hact : T.actL (Function.update π a ρ) (a :: t) Z = T.actL π t (T.act a ρ Z) := by
        simp only [actL]
        rw [hua]
        exact T.actL_congr t (fun k hk => by
          rw [Function.update_apply, if_neg (fun h => hat (by rw [← h]; exact hk))]) _
      rw [hprod, hact]
      ring
    · rw [if_neg hπ]
      have h0 : ∏ k, wt coef t k (π k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by simp [wt, hat, hπ])
      rw [h0, zero_mul, mul_zero]

/-- `N` copies of the classical tree state as a sum over `N` letter configurations. -/
theorem stateN_eq (p : (K → A) → ℝ) (Z : Fin N → T.Conf A) :
    T.stateN p Z = ∑ X : Fin N → K → A,
      if (fun i => T.loc (X i)) = Z then ∏ i, √(p (X i)) else 0 := by
  simp only [stateN, state, amp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h : (fun i => T.loc (X i)) = Z
  · rw [if_pos h]
    exact Finset.prod_congr rfl fun i _ => if_pos (congrFun h i)
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, T.loc (X i) ≠ Z i := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem sum_stateN_mul (p : (K → A) → ℝ) (g : (Fin N → T.Conf A) → ℝ) :
    ∑ Z, T.stateN p Z * g Z =
      ∑ X : Fin N → K → A, (∏ i, √(p (X i))) * g (fun i => T.loc (X i)) := by
  simp only [T.stateN_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {p : (K → A) → ℝ} {c : ℝ} {φ : ∀ v, (T.δ v → A) → ℝ}

/-- The overlap of `N` copies with a vertexwise rearrangement `σ` of the copies: a configuration
`X` of the copies contributes its weight if the rearranged configuration is consistent at every
edge, and nothing otherwise. Each vertex block moves as a whole, so for a site-factor law the
weight does not change. -/
theorem sum_stateN_reidx (hc : 0 ≤ c) (hφ : ∀ v y, 0 ≤ φ v y)
    (hp : ∀ x, p x = c * ∏ v, φ v (T.loc x v)) (σ : V → Equiv.Perm (Fin N)) :
    ∑ Z, T.stateN p Z * T.stateN p (T.reidx σ Z) =
      ∑ X : Fin N → K → A, wtN p X *
        ∏ j, (if ∀ i, X (σ (T.e1 j) i) j = X (σ (T.e2 j) i) j then (1 : ℝ) else 0) := by
  have hp0 : ∀ x, 0 ≤ p x := fun x => by
    rw [hp]; exact mul_nonneg hc (Finset.prod_nonneg fun v _ => hφ v _)
  rw [T.sum_stateN_mul]
  refine Finset.sum_congr rfl fun X _ => ?_
  obtain ⟨Y, hY⟩ : ∃ Y, Y = T.reidx σ (fun i => T.loc (X i)) := ⟨_, rfl⟩
  rw [← hY]
  have hYv : ∀ i v, Y i v = T.loc (X (σ v i)) v := fun i v => by
    rw [hY] <;> rfl
  have hcons : ∀ i, T.Consistent (Y i) ↔ ∀ j, X (σ (T.e1 j) i) j = X (σ (T.e2 j) i) j :=
    fun i => by rw [hY] <;> exact Iff.rfl
  by_cases hall : ∀ j i, X (σ (T.e1 j) i) j = X (σ (T.e2 j) i) j
  · have hYc : ∀ i, T.Consistent (Y i) := fun i => (hcons i).2 fun j => hall j i
    have hst : ∀ i, T.state p (Y i) = √(p (T.glob (Y i))) := fun i => by
      simp only [state, amp]
      exact T.sum_loc_of_consistent _ (hYc i)
    have key : ∏ i, p (T.glob (Y i)) = ∏ i, p (X i) := by
      have h1 : ∀ i, p (T.glob (Y i)) = c * ∏ v, φ v (T.loc (X (σ v i)) v) := fun i => by
        rw [hp, T.loc_glob (hYc i)]
        simp only [hYv]
      rw [Finset.prod_congr rfl fun i _ => h1 i]
      simp only [hp, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_comm]
      conv_rhs => rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun v _ => Equiv.prod_comp (σ v) (fun i => φ v (T.loc (X i) v))
    have hone : ∏ j, (if ∀ i, X (σ (T.e1 j) i) j = X (σ (T.e2 j) i) j then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun j _ => if_pos (hall j)
    have e1 : ∏ i, √(p (X i)) = √(∏ i, p (X i)) := by
      rw [Real.sqrt_prod _ fun i _ => hp0 (X i)]
    have e2 : T.stateN p Y = √(∏ i, p (X i)) := by
      rw [← key, Real.sqrt_prod _ fun i _ => hp0 (T.glob (Y i)), stateN]
      exact Finset.prod_congr rfl fun i _ => hst i
    rw [hone, mul_one, e1, e2]
    exact Real.mul_self_sqrt (Finset.prod_nonneg fun i _ => hp0 _)
  · push_neg at hall
    obtain ⟨j, i, hji⟩ := hall
    have hni : ¬ T.Consistent (Y i) := fun h => hji ((hcons i).1 h j)
    have h0 : T.stateN p Y = 0 := by
      unfold stateN
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp only [state, amp]; exact T.sum_loc_of_not_consistent _ hni)
    have h0' : ∏ j, (if ∀ i, X (σ (T.e1 j) i) j = X (σ (T.e2 j) i) j then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun h => hji (h i))
    simp only [h0, h0', mul_zero]

theorem sig_congr (π : K → Equiv.Perm (Fin N)) {v v' : V} (l : List K)
    (h : ∀ k ∈ l, (v ∈ T.side k ↔ v' ∈ T.side k)) : T.sig π l v = T.sig π l v' := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ht := ih (fun k hk => h k (by simp [hk]))
    by_cases ha : v ∈ T.side a
    · simp only [sig, if_pos ha, if_pos ((h a (by simp)).1 ha), ht]
    · simp only [sig, if_neg ha, if_neg (fun h' => ha ((h a (by simp)).2 h')), ht]

/-- At the edge `j` between `v = e1 j` and its parent `u = e2 j`, one has `σ_v = α π_j β` and
`σ_u = α β`, where `α` depends only on the permutations of the edges `k` with `u ∈ side k`. -/
theorem sig_split (hmem : ∀ k, T.e1 k ∈ T.side k) (j : K) (l : List K) (hl : l.Nodup)
    (hj : j ∈ l) :
    ∃ α β : (K → Equiv.Perm (Fin N)) → Equiv.Perm (Fin N),
      (∀ π π' : K → Equiv.Perm (Fin N), (∀ k, T.e2 j ∈ T.side k → π k = π' k) → α π = α π') ∧
      ∀ π, T.sig π l (T.e1 j) = α π * π j * β π ∧ T.sig π l (T.e2 j) = α π * β π := by
  induction l with
  | nil => simp at hj
  | cons a t ih =>
    obtain ⟨hat, htl⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hj with h | hjt
    · rw [h]
      have h2 : T.e2 a ∉ T.side a := (T.cross a).1 (hmem a)
      have hc : ∀ π : K → Equiv.Perm (Fin N), T.sig π t (T.e1 a) = T.sig π t (T.e2 a) :=
        fun π => T.sig_congr π t fun k hk => T.sep k a (fun e => hat (by rw [e]; exact hk))
      refine ⟨fun _ => 1, fun π => T.sig π t (T.e2 a), fun _ _ _ => rfl, fun π => ⟨?_, ?_⟩⟩
      · simp only [sig, if_pos (hmem a), hc, one_mul]
      · simp only [sig, if_neg h2, one_mul]
    · have haj : a ≠ j := fun e => hat (by rw [e]; exact hjt)
      obtain ⟨α, β, hα, hαβ⟩ := ih htl hjt
      have hiff : T.e1 j ∈ T.side a ↔ T.e2 j ∈ T.side a := T.sep a j haj.symm
      by_cases hu : T.e2 j ∈ T.side a
      · refine ⟨fun π => π a * α π, β, fun π π' h => by
          show π a * α π = π' a * α π'
          rw [h a hu, hα π π' h],
          fun π => ⟨?_, ?_⟩⟩
        · simp only [sig, if_pos (hiff.2 hu), (hαβ π).1, mul_assoc]
        · simp only [sig, if_pos hu, (hαβ π).2, mul_assoc]
      · refine ⟨α, β, hα, fun π => ⟨?_, ?_⟩⟩
        · simp only [sig, if_neg (fun h => hu (hiff.1 h)), (hαβ π).1]
        · simp only [sig, if_neg hu, (hαβ π).2]

/-- An edge `k` whose side contains the parent of `j` lies strictly above `j`. -/
theorem card_lt_of_mem (hmem : ∀ k, T.e1 k ∈ T.side k)
    (hlam : ∀ j k, T.side j ⊆ T.side k ∨ T.side k ⊆ T.side j ∨ Disjoint (T.side j) (T.side k))
    {j k : K} (h : T.e2 j ∈ T.side k) : (T.side j).card < (T.side k).card := by
  have hj2 : T.e2 j ∉ T.side j := (T.cross j).1 (hmem j)
  have hkj : j ≠ k := by
    rintro rfl
    exact hj2 h
  have h1 : T.e1 j ∈ T.side k := (T.sep k j hkj).2 h
  rcases hlam j k with hs | hs | hs
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨hs, fun he => hj2 (by rw [he]; exact h)⟩)
  · exact absurd (hs h) hj2
  · exact absurd h1 (Finset.disjoint_left.1 hs (hmem j))

/-- The change of variables `π ↦ (edgePerm π l j)_j` is a bijection that preserves class
functions, so the sum over tuples factorizes over the edges. -/
theorem tuple_sum (hmem : ∀ k, T.e1 k ∈ T.side k)
    (hlam : ∀ j k, T.side j ⊆ T.side k ∨ T.side k ⊆ T.side j ∨ Disjoint (T.side j) (T.side k))
    (coef : K → Equiv.Perm (Fin N) → ℝ)
    (hcl : ∀ k, ∀ π σ : Equiv.Perm (Fin N), coef k (σ * π * σ⁻¹) = coef k π)
    (l : List K) (hl : l.Nodup) (hall : ∀ k, k ∈ l) (F : K → Equiv.Perm (Fin N) → ℝ) :
    ∑ π : K → Equiv.Perm (Fin N), (∏ k, coef k (π k)) * ∏ j, F j (T.edgePerm π l j) =
      ∏ j, ∑ ρ, coef j ρ * F j ρ := by
  choose α β hα hαβ using fun j => T.sig_split (N := N) hmem j l hl (hall j)
  have hΦ : ∀ π j, T.edgePerm π l j = α j π * π j * (α j π)⁻¹ := fun π j => by
    obtain ⟨h1, h2⟩ := hαβ j π
    rw [edgePerm, h1, h2]
    group
  have hinj : Function.Injective fun π : K → Equiv.Perm (Fin N) => fun j => T.edgePerm π l j := by
    intro π π' hpp
    have key : ∀ n j, Fintype.card V - (T.side j).card = n → π j = π' j := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro j hn
        have hα' : α j π = α j π' := hα j π π' fun k hk => by
          have h1 := T.card_lt_of_mem hmem hlam hk
          have h2 := Finset.card_le_univ (T.side k)
          exact ih _ (by omega) k rfl
        have h := congrFun hpp j
        simp only [hΦ, hα'] at h
        exact mul_left_cancel (mul_right_cancel h)
    funext j
    exact key _ j rfl
  have hbij := Finite.injective_iff_bijective.mp hinj
  calc ∑ π : K → Equiv.Perm (Fin N), (∏ k, coef k (π k)) * ∏ j, F j (T.edgePerm π l j)
      = ∑ π : K → Equiv.Perm (Fin N),
          ∏ k, (coef k (T.edgePerm π l k) * F k (T.edgePerm π l k)) := by
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl fun k _ => by rw [hΦ, hcl]
    _ = ∑ ρ : K → Equiv.Perm (Fin N), ∏ k, (coef k (ρ k) * F k (ρ k)) :=
        hbij.sum_comp (fun ρ => ∏ k, (coef k (ρ k) * F k (ρ k)))
    _ = ∏ j, ∑ ρ, coef j ρ * F j ρ := (Fintype.prod_sum fun j ρ => coef j ρ * F j ρ).symm

/-- **Acceptance identity.** For a rooted tree, a site-factor law `p`, coefficient functions that
satisfy `WSSCoeff`, and every order `l` of the edges, the acceptance of the composite of the edge
projectors on `N` copies of `ψ_p` equals `AccS p r N univ`, the expectation over `N` independent
samples of `∏_k shuf r (w_k)`. -/
theorem acceptance_identity (hc : 0 ≤ c) (hφ : ∀ v y, 0 ≤ φ v y)
    (hp : ∀ x, p x = c * ∏ v, φ v (T.loc x v)) (hmem : ∀ k, T.e1 k ∈ T.side k)
    (hlam : ∀ j k, T.side j ⊆ T.side k ∨ T.side k ⊆ T.side j ∨ Disjoint (T.side j) (T.side k))
    {r : ℕ} (coef : K → Equiv.Perm (Fin N) → ℝ) (hW : ∀ k, WSSCoeff A r N (coef k))
    (l : List K) (hl : l.Nodup) (hall : ∀ k, k ∈ l) :
    T.accept p coef l = AccS p r N univ := by
  have hw : ∀ π : K → Equiv.Perm (Fin N), ∏ k, wt coef l k (π k) = ∏ k, coef k (π k) :=
    fun π => Finset.prod_congr rfl fun k _ => if_pos (hall k)
  have h1 : T.accept p coef l = ∑ π : K → Equiv.Perm (Fin N), (∏ k, coef k (π k)) *
      ∑ Z, T.stateN p Z * T.stateN p (T.reidx (T.sig π l) Z) := by
    unfold accept
    simp only [T.projL_eq coef l hl, T.actL_eq, Finset.mul_sum, hw]
    refine Finset.sum_comm.trans
      (Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun Z _ => ?_)
    ring
  rw [h1]
  simp only [T.sum_stateN_reidx hc hφ hp, Finset.mul_sum]
  unfold AccS
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun X _ => ?_)
  have ht := T.tuple_sum hmem hlam coef (fun k => (hW k).1) l hl hall
    (fun j => fixInd (fun i => X i j))
  have hind : ∀ (π : K → Equiv.Perm (Fin N)) (j : K),
      (if ∀ i, X (T.sig π l (T.e1 j) i) j = X (T.sig π l (T.e2 j) i) j then (1 : ℝ) else 0) =
        fixInd (fun i => X i j) (T.edgePerm π l j) := fun π j => by
    unfold fixInd edgePerm
    by_cases h : ∀ i, X (T.sig π l (T.e1 j) i) j = X (T.sig π l (T.e2 j) i) j
    · rw [if_pos h, if_pos ((cond_iff X j _ _).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((cond_iff X j _ _).2 h'))]
  have hs : ∀ j, ∑ ρ, coef j ρ * fixInd (fun i => X i j) ρ = shuf r (fun c => X c j) :=
    fun j => by
      rw [← (hW j).2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      unfold fixInd
      split_ifs <;> simp
  calc ∑ π : K → Equiv.Perm (Fin N), (∏ k, coef k (π k)) * (wtN p X *
        ∏ j, if ∀ i, X (T.sig π l (T.e1 j) i) j = X (T.sig π l (T.e2 j) i) j then (1 : ℝ) else 0)
      = wtN p X * ∑ π : K → Equiv.Perm (Fin N),
          (∏ k, coef k (π k)) * ∏ j, fixInd (fun i => X i j) (T.edgePerm π l j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        simp only [hind]
        ring
    _ = wtN p X * ∏ k ∈ univ, shuf r (fun c => X c k) := by
        rw [ht]
        congr 1
        exact Finset.prod_congr rfl fun j _ => hs j

end CutTree

/-! ### Instances of the tree model and content -/

open CutTree

/-- The path on `m + 1` vertices, edge `k` between `k` and `k + 1`, rooted at vertex `m`: the side
of edge `k` is the set of vertices up to `k`. -/
def pathTree (m : ℕ) : CutTree (Fin (m + 1)) (Fin m) where
  e1 k := k.castSucc
  e2 k := k.succ
  ne _ := Fin.castSucc_lt_succ.ne
  side k := univ.filter fun v => v ≤ k.castSucc
  cross k := by
    simp only [mem_filter, mem_univ, true_and, Fin.le_iff_val_le_val, Fin.val_castSucc,
      Fin.val_succ]
    constructor <;> intro <;> omega
  sep k j h := by
    have : j.val ≠ k.val := fun e => h (Fin.ext e)
    simp only [mem_filter, mem_univ, true_and, Fin.le_iff_val_le_val, Fin.val_castSucc,
      Fin.val_succ]
    constructor <;> intro <;> omega

/-- The path is a rooted tree in the sense of `acceptance_identity`. -/
theorem pathTree_rooted (m : ℕ) : (∀ k, (pathTree m).e1 k ∈ (pathTree m).side k) ∧
    ∀ j k, (pathTree m).side j ⊆ (pathTree m).side k ∨ (pathTree m).side k ⊆ (pathTree m).side j ∨
      Disjoint ((pathTree m).side j) ((pathTree m).side k) := by
  refine ⟨fun k => by simp [pathTree], fun j k => ?_⟩
  rcases le_total j k with h | h
  · left
    intro v hv
    simp only [pathTree, mem_filter, mem_univ, true_and, Fin.le_iff_val_le_val,
      Fin.val_castSucc] at hv ⊢
    have := Fin.le_iff_val_le_val.1 h
    omega
  · right
    left
    intro v hv
    simp only [pathTree, mem_filter, mem_univ, true_and, Fin.le_iff_val_le_val,
      Fin.val_castSucc] at hv ⊢
    have := Fin.le_iff_val_le_val.1 h
    omega

/-- The star with three leaves `1, 2, 3`, rooted at its centre `0`. -/
def star3 : CutTree (Fin 4) (Fin 3) where
  e1 k := k.succ
  e2 _ := 0
  ne k := Fin.succ_ne_zero k
  side k := {k.succ}
  cross := by decide
  sep := by decide

/-- The star is a rooted tree in the sense of `acceptance_identity`. -/
theorem star3_rooted : (∀ k, star3.e1 k ∈ star3.side k) ∧
    ∀ j k, star3.side j ⊆ star3.side k ∨ star3.side k ⊆ star3.side j ∨
      Disjoint (star3.side j) (star3.side k) := by
  decide

/-- `AccS` of the uniform law on one edge with two copies and `r = 1`. -/
theorem ex_AccS : AccS exP 1 2 (univ : Finset Unit) = 3 / 4 := by
  unfold AccS
  let e : (Fin 2 → Unit → Fin 2) ≃ Fin 2 × Fin 2 :=
    (Equiv.arrowCongr (Equiv.refl (Fin 2)) (Equiv.funUnique Unit (Fin 2))).trans
      (piFinTwoEquiv fun _ => Fin 2)
  have he : ∀ x, e x = (x 0 default, x 1 default) := fun x => rfl
  have h : ∀ x : Fin 2 → Unit → Fin 2,
      wtN exP x * ∏ k ∈ (univ : Finset Unit), shuf 1 (fun c => x c k) =
        (fun y : Fin 2 × Fin 2 => 1 / 4 * (if y.1 = y.2 then (1 : ℝ) else 1 / 2)) (e x) := by
    intro x
    rw [he x]
    simp only [wtN, exP, Fin.prod_univ_two, Finset.univ_unique, Finset.prod_singleton, shuf_two]
    norm_num
  rw [Fintype.sum_equiv e _
    (fun y : Fin 2 × Fin 2 => 1 / 4 * (if y.1 = y.2 then (1 : ℝ) else 1 / 2)) h]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Content: on one edge with the uniform law on two letters, two copies and the symmetric
projector, the hypotheses of `acceptance_identity` hold and the acceptance is `3/4 < 1`. -/
theorem ex_accept :
    ex.accept exP (fun _ _ => (1 / 2 : ℝ) : Unit → Equiv.Perm (Fin 2) → ℝ) [()] = 3 / 4 := by
  rw [ex.acceptance_identity (c := 1 / 2) (φ := exφ) (by norm_num) (fun _ _ => by norm_num [exφ])
    ex_law (fun _ => by simp) (fun j k => by cases j; cases k; exact Or.inl (Finset.Subset.refl _))
    (r := 1) _ (fun _ => wss_two) [()] (List.nodup_singleton _) (fun k => by cases k; simp)]
  exact ex_AccS

theorem ex_accept_lt_one :
    ex.accept exP (fun _ _ => (1 / 2 : ℝ) : Unit → Equiv.Perm (Fin 2) → ℝ) [()] < 1 := by
  rw [ex_accept]
  norm_num

#print axioms CutTree.acceptance_identity
#print axioms wss_two
#print axioms wss_one
#print axioms ex_accept
#print axioms star3_rooted
#print axioms pathTree_rooted

end

end TTNSTest
