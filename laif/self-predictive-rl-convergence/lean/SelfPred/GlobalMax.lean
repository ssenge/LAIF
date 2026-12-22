import SelfPred.Inertia

/-!
# Linear self-predictive learning: when the global maximum of `f` is reached

For a symmetric `T : n × n` with eigenvalues `λ₀ ≥ λ₁ ≥ …` and `p ≤ k ≤ n` let `F(T, p)` be the sum of the squares
of the `p` largest and the `k - p` smallest eigenvalues. This file gives the algebraic part of Corollary 4:

* `f_le_max`: `f(Φ) ≤ M` on orthonormal frames, where `M` is the sum of the `k` largest values of `λᵢ²`, and `M` is
  attained by `k` orthonormal eigenvectors;
* `F_eq_max_iff`: if the `k`-th largest absolute value of an eigenvalue is nonzero and separated (larger than the
  next one, or attained with one sign only), the number `q` of positive eigenvalues among `k` of largest absolute value
  is well defined, `F(T, q) = M`, and `F(T, p) < M` for every other admissible `p`;
* `lt_max_of_wrong_sign`: an orthonormal frame whose predictor is nonsingular with `p ≠ q` positive eigenvalues has
  `f(Φ) < M`;
* `psd_p_eq_k`: for positive semidefinite `T` a nonsingular predictor is positive definite;
* `open_signs`: the frames with nonsingular predictor and `p` positive eigenvalues form an open set;
* `wrong_sign_open_nonempty`: the example `T = diag(1, -4/5)`, `k = 1`.
-/

set_option linter.unusedSectionVars false

open Matrix Finset Filter Topology

namespace SelfPred

/-! ### Definitions -/

section Defs

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian)

/-- `F(T, p)`: the sum of the squares of the `p` largest and the `k - p` smallest eigenvalues. -/
noncomputable def Fsum (k p : ℕ) : ℝ :=
  ∑ i ∈ range p, sortedEig hT i ^ 2 + ∑ j ∈ range (k - p), sortedEig hT (n - 1 - j) ^ 2

/-- `p` is admissible: the `p` largest eigenvalues are positive and the `k - p` smallest are negative. -/
def Admissible (k p : ℕ) : Prop :=
  (∀ i < p, 0 < sortedEig hT i) ∧ ∀ j < k - p, sortedEig hT (n - 1 - j) < 0

/-- The sum of the `k` largest values of `λᵢ²`: the maximum of `Σ_{i ∈ s} λᵢ²` over sets `s` of `k` indices. -/
noncomputable def maxSq (k : ℕ) (hkn : k ≤ n) : ℝ :=
  (powersetCard k (range n)).sup' (powersetCard_nonempty.2 (by simpa using hkn))
    fun s => ∑ i ∈ s, sortedEig hT i ^ 2

/-- `s` is a set of `k` indices of eigenvalues of largest absolute value. -/
def IsTop (k : ℕ) (s : Finset ℕ) : Prop :=
  s ∈ powersetCard k (range n) ∧ ∀ i ∈ s, ∀ j ∈ range n, j ∉ s → |sortedEig hT j| ≤ |sortedEig hT i|

/-- `a` is the `k`-th largest absolute value of an eigenvalue: fewer than `k` eigenvalues (with multiplicity) exceed
`a` in absolute value and at least `k` reach it. -/
def KthAbs (k : ℕ) (a : ℝ) : Prop :=
  #{i ∈ range n | a < |sortedEig hT i|} < k ∧ k ≤ #{i ∈ range n | a ≤ |sortedEig hT i|}

/-- The `k`-th largest absolute value `a` is larger than the `(k+1)`-th, or it is attained with one sign only. -/
def Separated (k : ℕ) (a : ℝ) : Prop :=
  #{i ∈ range n | a ≤ |sortedEig hT i|} = k ∨ (∀ i < n, |sortedEig hT i| = a → sortedEig hT i = a) ∨
    ∀ i < n, |sortedEig hT i| = a → sortedEig hT i = -a

end Defs

/-! ### Sums over sets of indices -/

/-- Exchange bound: of two sets of the same size, the one whose private elements have the larger values has the
larger sum. -/
lemma sum_le_of_exchange {α : Type*} [DecidableEq α] {s t : Finset α} (g : α → ℝ) (hc : #t = #s)
    (h : ∀ i ∈ s \ t, ∀ j ∈ t \ s, g j ≤ g i) : ∑ j ∈ t, g j ≤ ∑ i ∈ s, g i := by
  rw [← sum_inter_add_sum_sdiff t s g, ← sum_inter_add_sum_sdiff s t g, inter_comm]
  apply add_le_add le_rfl
  have hc' : #(t \ s) = #(s \ t) := card_sdiff_comm hc
  rcases (s \ t).eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, card_eq_zero] at hc'
    simp [he, hc']
  · obtain ⟨i0, hi0, hmin⟩ := exists_min_image _ g hne
    calc ∑ j ∈ t \ s, g j ≤ #(t \ s) • g i0 := sum_le_card_nsmul _ _ _ fun j hj => h i0 hi0 j hj
      _ = #(s \ t) • g i0 := by rw [hc']
      _ ≤ ∑ i ∈ s \ t, g i := card_nsmul_le_sum _ _ _ fun i hi => hmin i hi

section Main

variable {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsHermitian)

lemma sortedEig_anti {i j : ℕ} (hij : i ≤ j) (hj : j < n) : sortedEig hT j ≤ sortedEig hT i := by
  have hj' : j < Fintype.card (Fin n) := by simpa using hj
  rw [sortedEig_of_lt hT hj', sortedEig_of_lt hT (lt_of_le_of_lt hij hj')]
  exact hT.eigenvalues₀_antitone (Fin.mk_le_mk.2 hij)

lemma sum_bottom (g : ℕ → ℝ) {m : ℕ} (hm : m ≤ n) :
    ∑ i ∈ Ico (n - m) n, g i = ∑ j ∈ range m, g (n - 1 - j) := by
  rw [sum_Ico_eq_sum_range, show n - (n - m) = m by omega, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  congr 1
  omega

/-- The indices entering `F(T, p)`. -/
def Fset (n k p : ℕ) : Finset ℕ := range p ∪ Ico (n - (k - p)) n

lemma Fset_disj {k p : ℕ} (hp : p ≤ k) (hkn : k ≤ n) : Disjoint (range p) (Ico (n - (k - p)) n) := by
  rw [disjoint_left]
  intro i hi hi'
  rw [mem_range] at hi
  rw [mem_Ico] at hi'
  omega

lemma Fset_mem {k p : ℕ} (hp : p ≤ k) (hkn : k ≤ n) : Fset n k p ∈ powersetCard k (range n) := by
  rw [mem_powersetCard]
  constructor
  · intro i hi
    rw [Fset, mem_union, mem_range, mem_Ico] at hi
    rw [mem_range]; omega
  · rw [Fset, card_union_of_disjoint (Fset_disj hp hkn), card_range, Nat.card_Ico]
    omega

lemma Fsum_eq {k p : ℕ} (hp : p ≤ k) (hkn : k ≤ n) :
    Fsum hT k p = ∑ i ∈ Fset n k p, sortedEig hT i ^ 2 := by
  rw [Fset, sum_union (Fset_disj hp hkn), sum_bottom (fun i => sortedEig hT i ^ 2) (by omega), Fsum]

lemma le_maxSq {k : ℕ} (hkn : k ≤ n) {s : Finset ℕ} (hs : s ∈ powersetCard k (range n)) :
    ∑ i ∈ s, sortedEig hT i ^ 2 ≤ maxSq hT k hkn :=
  le_sup' (fun s => ∑ i ∈ s, sortedEig hT i ^ 2) hs

lemma exists_maxSq {k : ℕ} (hkn : k ≤ n) :
    ∃ s ∈ powersetCard k (range n), maxSq hT k hkn = ∑ i ∈ s, sortedEig hT i ^ 2 :=
  exists_mem_eq_sup' _ _

lemma Fsum_le_maxSq {k p : ℕ} (hp : p ≤ k) (hkn : k ≤ n) : Fsum hT k p ≤ maxSq hT k hkn := by
  rw [Fsum_eq hT hp hkn]
  exact le_maxSq hT hkn (Fset_mem hp hkn)

/-- The number of nonnegative entries of an antitone sequence gives its sign pattern. -/
lemma sign_split {k : ℕ} (μ : ℕ → ℝ) (hμ : ∀ i j, i ≤ j → j < k → μ j ≤ μ i) :
    ∃ p ≤ k, (∀ i < p, 0 ≤ μ i) ∧ ∀ i, p ≤ i → i < k → μ i ≤ 0 := by
  classical
  by_cases h : ∃ i < k, μ i < 0
  · obtain ⟨hk, hneg⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hk.le, fun i hi => ?_, fun i hi hik => ?_⟩
    · have := Nat.find_min h hi
      push Not at this
      exact this (hi.trans hk)
    · exact (hμ _ _ hi hik).trans hneg.le
  · push Not at h
    exact ⟨k, le_rfl, h, fun i hi hik => absurd hik (not_lt.2 hi)⟩

/-- The bound `f(Φ) ≤ M` on orthonormal frames. -/
lemma fobj_le_maxSq (hI : CauchyInterlacing) {k : ℕ} (hkn : k ≤ n) {Φ : Matrix (Fin n) (Fin k) ℝ}
    (hΦ : Φᵀ * Φ = 1) : fobj T Φ ≤ maxSq hT k hkn := by
  have hTt : Tᵀ = T := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hT
  have hQ := Qm_isHermitian hTt Φ
  obtain ⟨p, hp, hpos, hneg⟩ := sign_split (k := k) (sortedEig hQ) fun i j hij hj => sortedEig_anti hQ hij hj
  exact (f_le_of_signs hI hkn hT hΦ hQ hp hpos hneg).trans (Fsum_le_maxSq hT hp hkn)

/-- The maximum is attained by `k` orthonormal eigenvectors. -/
lemma exists_fobj_eq_maxSq {k : ℕ} (hkn : k ≤ n) :
    ∃ (U : Matrix (Fin n) (Fin k) ℝ) (m : Fin k → ℝ), Uᵀ * U = 1 ∧ T * U = U * diagonal m ∧
      fobj T U = maxSq hT k hkn := by
  obtain ⟨s, hs, hmax⟩ := exists_maxSq hT hkn
  rw [mem_powersetCard] at hs
  set e := s.orderEmbOfFin hs.2
  have he : ∀ j, e j < Fintype.card (Fin n) := fun j => by
    simpa using hs.1 (s.orderEmbOfFin_mem hs.2 j)
  set a : Fin k → Fin (Fintype.card (Fin n)) := fun j => ⟨e j, he j⟩
  set U : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j => sortedVec hT (a j) i
  set m : Fin k → ℝ := fun j => hT.eigenvalues₀ (a j)
  have hU : Uᵀ * U = 1 := by
    ext i j
    have h := sortedVec_dot hT (a i) (a j)
    have hiff : a i = a j ↔ i = j := by
      simp only [a, Fin.mk.injEq]
      exact e.injective.eq_iff
    simp only [hiff] at h
    simpa only [Matrix.mul_apply, transpose_apply, U, of_apply, dotProduct, Matrix.one_apply] using h
  have hTU : T * U = U * diagonal m := by
    ext i j
    have h := congrFun (mulVec_sortedVec hT (a j)) i
    rw [mul_diagonal]
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simpa only [Matrix.mul_apply, U, of_apply, m, mul_comm (sortedVec hT (a j) i)] using h
  refine ⟨U, m, hU, hTU, ?_⟩
  rw [f_of_invariant hU hTU, hmax]
  have hm : ∀ j, m j = sortedEig hT (e j) := fun j => (sortedEig_of_lt hT (he j)).symm
  simp only [hm]
  conv_rhs => rw [← s.map_orderEmbOfFin_univ hs.2, sum_map]
  rfl

/-- **The maximum of `f`.** On orthonormal frames `f(Φ) ≤ M`, the sum of the `k` largest values of `λᵢ²`, and `M` is
attained by a frame of `k` orthonormal eigenvectors. -/
theorem f_le_max (hI : CauchyInterlacing) {k : ℕ} (hkn : k ≤ n) :
    (∀ Φ : Matrix (Fin n) (Fin k) ℝ, Φᵀ * Φ = 1 → fobj T Φ ≤ maxSq hT k hkn) ∧
      ∃ (U : Matrix (Fin n) (Fin k) ℝ) (m : Fin k → ℝ), Uᵀ * U = 1 ∧ T * U = U * diagonal m ∧
        fobj T U = maxSq hT k hkn :=
  ⟨fun _ hΦ => fobj_le_maxSq hT hI hkn hΦ, exists_fobj_eq_maxSq hT hkn⟩

/-! ### The sets of eigenvalues of largest absolute value -/

/-- A set attaining the maximum consists of eigenvalues of largest absolute value. -/
lemma isTop_of_sum_eq {k : ℕ} (hkn : k ≤ n) {s : Finset ℕ} (hs : s ∈ powersetCard k (range n))
    (h : ∑ i ∈ s, sortedEig hT i ^ 2 = maxSq hT k hkn) : IsTop hT k s := by
  refine ⟨hs, fun i hi j hj hjs => ?_⟩
  by_contra hlt
  push Not at hlt
  rw [mem_powersetCard] at hs
  have hje : j ∉ s.erase i := fun h' => hjs (mem_of_mem_erase h')
  have ht : insert j (s.erase i) ∈ powersetCard k (range n) := by
    rw [mem_powersetCard]
    refine ⟨insert_subset hj ((erase_subset _ _).trans hs.1), ?_⟩
    rw [card_insert_of_notMem hje, card_erase_of_mem hi]
    have : 0 < #s := card_pos.2 ⟨i, hi⟩
    omega
  have h1 := le_maxSq hT hkn ht
  rw [sum_insert hje, ← h, ← add_sum_erase s _ hi] at h1
  exact absurd (sq_lt_sq.2 hlt) (not_lt.2 (le_of_add_le_add_right h1))

/-- Every set of eigenvalues of largest absolute value attains the maximum. -/
lemma sum_eq_of_isTop {k : ℕ} (hkn : k ≤ n) {s : Finset ℕ} (hs : IsTop hT k s) :
    ∑ i ∈ s, sortedEig hT i ^ 2 = maxSq hT k hkn := by
  refine le_antisymm (le_maxSq hT hkn hs.1) ?_
  obtain ⟨t, ht, hmax⟩ := exists_maxSq hT hkn
  rw [hmax]
  rw [mem_powersetCard] at ht
  have hs1 := mem_powersetCard.1 hs.1
  refine sum_le_of_exchange _ (ht.2.trans hs1.2.symm) fun i hi j hj => ?_
  rw [Finset.mem_sdiff] at hi hj
  exact sq_le_sq.2 (hs.2 i hi.1 j (ht.1 hj.1) hj.2)

lemma exists_isTop {k : ℕ} (hkn : k ≤ n) : ∃ s, IsTop hT k s := by
  obtain ⟨s, hs, hmax⟩ := exists_maxSq hT hkn
  exact ⟨s, isTop_of_sum_eq hT hkn hs hmax.symm⟩

lemma isTop_bounds {k : ℕ} {a : ℝ} (ha : KthAbs hT k a) {s : Finset ℕ} (hs : IsTop hT k s) :
    {i ∈ range n | a < |sortedEig hT i|} ⊆ s ∧ s ⊆ {i ∈ range n | a ≤ |sortedEig hT i|} := by
  have hs1 := mem_powersetCard.1 hs.1
  constructor
  · intro j hj
    rw [mem_filter] at hj
    by_contra hjs
    have hsub : s ⊆ {i ∈ range n | a < |sortedEig hT i|} := fun i hi =>
      mem_filter.2 ⟨hs1.1 hi, hj.2.trans_le (hs.2 i hi j hj.1 hjs)⟩
    have := card_le_card hsub
    have := ha.1
    omega
  · intro i hi
    refine mem_filter.2 ⟨hs1.1 hi, ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : {i ∈ range n | a ≤ |sortedEig hT i|} ⊆ s.erase i := by
      intro j hj
      rw [mem_filter] at hj
      refine mem_erase.2 ⟨fun h => ?_, ?_⟩
      · subst h; exact absurd hj.2 (not_le.2 hlt)
      · by_contra hjs
        exact absurd (hj.2.trans (hs.2 i hi j hj.1 hjs)) (not_le.2 hlt)
    have h1 := card_le_card hsub
    rw [card_erase_of_mem hi] at h1
    have := ha.2
    have : 0 < #s := card_pos.2 ⟨i, hi⟩
    omega

/-- **The number `q` is well defined.** Under the separation assumption all sets of `k` eigenvalues of largest
absolute value contain the same number of positive eigenvalues. -/
theorem card_pos_isTop_eq {k : ℕ} {a : ℝ} (ha0 : 0 < a) (ha : KthAbs hT k a) (hsep : Separated hT k a)
    {s t : Finset ℕ} (hs : IsTop hT k s) (ht : IsTop hT k t) :
    #{i ∈ s | 0 < sortedEig hT i} = #{i ∈ t | 0 < sortedEig hT i} := by
  set H := {i ∈ range n | a < |sortedEig hT i|} with hH
  have key : ∀ u, IsTop hT k u → H ⊆ u ∧ u ⊆ {i ∈ range n | a ≤ |sortedEig hT i|} ∧ #u = k :=
    fun u hu => ⟨(isTop_bounds hT ha hu).1, (isTop_bounds hT ha hu).2, (mem_powersetCard.1 hu.1).2⟩
  obtain ⟨hs1, hs2, hs3⟩ := key s hs
  obtain ⟨ht1, ht2, ht3⟩ := key t ht
  have split : ∀ u : Finset ℕ, H ⊆ u →
      #{i ∈ u | 0 < sortedEig hT i} = #{i ∈ u \ H | 0 < sortedEig hT i} + #{i ∈ H | 0 < sortedEig hT i} := by
    intro u hu
    rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
      sdiff_union_of_subset hu]
  have eqa : ∀ u : Finset ℕ, u ⊆ {i ∈ range n | a ≤ |sortedEig hT i|} → ∀ i ∈ u \ H,
      i < n ∧ |sortedEig hT i| = a := by
    intro u hu i hi
    rw [Finset.mem_sdiff] at hi
    have h := mem_filter.1 (hu hi.1)
    refine ⟨mem_range.1 h.1, le_antisymm ?_ h.2⟩
    by_contra hlt
    exact hi.2 (mem_filter.2 ⟨h.1, not_le.1 hlt⟩)
  rcases hsep with hc | hplus | hminus
  · rw [eq_of_subset_of_card_le hs2 (by omega), eq_of_subset_of_card_le ht2 (by omega)]
  · have all : ∀ u : Finset ℕ, u ⊆ {i ∈ range n | a ≤ |sortedEig hT i|} →
        #{i ∈ u \ H | 0 < sortedEig hT i} = #(u \ H) := by
      intro u hu
      rw [filter_true_of_mem]
      intro i hi
      obtain ⟨h1, h2⟩ := eqa u hu i hi
      rw [hplus i h1 h2]; exact ha0
    rw [split s hs1, split t ht1, all s hs2, all t ht2, card_sdiff_of_subset hs1, card_sdiff_of_subset ht1,
      hs3, ht3]
  · have none : ∀ u : Finset ℕ, u ⊆ {i ∈ range n | a ≤ |sortedEig hT i|} →
        #{i ∈ u \ H | 0 < sortedEig hT i} = 0 := by
      intro u hu
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i hi
      obtain ⟨h1, h2⟩ := eqa u hu i hi
      rw [hminus i h1 h2]; linarith
    rw [split s hs1, split t ht1, none s hs2, none t ht2]

/-- A set with `q` positive eigenvalues forces the `q` largest to be positive. -/
lemma pos_of_card {s : Finset ℕ} (hs : s ⊆ range n) :
    ∀ i < #{i ∈ s | 0 < sortedEig hT i}, 0 < sortedEig hT i := by
  intro i hi
  by_contra h
  push Not at h
  have hsub : {i ∈ s | 0 < sortedEig hT i} ⊆ range i := by
    intro j hj
    rw [mem_filter] at hj
    rw [mem_range]
    by_contra hij
    have := sortedEig_anti hT (not_lt.1 hij) (mem_range.1 (hs hj.1))
    linarith [hj.2]
  have := card_le_card hsub
  rw [card_range] at this
  omega

/-- A set with `r` negative eigenvalues forces the `r` smallest to be negative. -/
lemma neg_of_card {s : Finset ℕ} (hs : s ⊆ range n) :
    ∀ j < #{i ∈ s | sortedEig hT i < 0}, sortedEig hT (n - 1 - j) < 0 := by
  intro j hj
  by_contra h
  push Not at h
  have hsub : {i ∈ s | sortedEig hT i < 0} ⊆ Ico (n - j) n := by
    intro i hi
    rw [mem_filter] at hi
    have hin := mem_range.1 (hs hi.1)
    refine mem_Ico.2 ⟨?_, hin⟩
    by_contra hij
    have := sortedEig_anti hT (i := i) (j := n - 1 - j) (by omega) (by omega)
    linarith [hi.2]
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

/-- For an admissible `p` the set of indices of `F(T, p)` has exactly `p` positive eigenvalues. -/
lemma card_pos_Fset {k p : ℕ} (hp : p ≤ k) (hkn : k ≤ n) (h : Admissible hT k p) :
    #{i ∈ Fset n k p | 0 < sortedEig hT i} = p := by
  have e1 : {i ∈ range p | 0 < sortedEig hT i} = range p :=
    filter_true_of_mem fun i hi => h.1 i (mem_range.1 hi)
  have e2 : {i ∈ Ico (n - (k - p)) n | 0 < sortedEig hT i} = ∅ := by
    rw [filter_eq_empty_iff]
    intro i hi
    rw [mem_Ico] at hi
    have := h.2 (n - 1 - i) (by omega)
    rw [show n - 1 - (n - 1 - i) = i by omega] at this
    linarith
  rw [Fset, filter_union, e1, e2, union_empty, card_range]

/-- For a set `s` of largest absolute values with `q` positive eigenvalues, `q` is admissible and `F(T, q) = M`. -/
lemma F_eq_max_of_isTop {k : ℕ} (hkn : k ≤ n) {a : ℝ} (ha0 : 0 < a) (ha : KthAbs hT k a) {s : Finset ℕ}
    (hs : IsTop hT k s) :
    #{i ∈ s | 0 < sortedEig hT i} ≤ k ∧ Admissible hT k #{i ∈ s | 0 < sortedEig hT i} ∧
      Fsum hT k #{i ∈ s | 0 < sortedEig hT i} = maxSq hT k hkn := by
  have hs1 := mem_powersetCard.1 hs.1
  set P := {i ∈ s | 0 < sortedEig hT i} with hP
  set N := {i ∈ s | sortedEig hT i < 0} with hN
  have hne : ∀ i ∈ s, sortedEig hT i ≠ 0 := by
    intro i hi h0
    have := (mem_filter.1 ((isTop_bounds hT ha hs).2 hi)).2
    rw [h0, abs_zero] at this
    linarith
  have hNeq : N = {i ∈ s | ¬ 0 < sortedEig hT i} := by
    refine filter_congr fun i hi => ⟨fun h => not_lt.2 h.le, fun h => ?_⟩
    exact lt_of_le_of_ne (not_lt.1 h) (hne i hi)
  have hPN : #P + #N = k := by
    rw [hNeq, hP, card_filter_add_card_filter_not, hs1.2]
  have hq : #P ≤ k := by omega
  have hadm : Admissible hT k #P :=
    ⟨pos_of_card hT hs1.1, fun j hj => neg_of_card hT hs1.1 j (by rw [← hN]; omega)⟩
  refine ⟨hq, hadm, le_antisymm (Fsum_le_maxSq hT hq hkn) ?_⟩
  rw [← sum_eq_of_isTop hT hkn hs, ← sum_filter_add_sum_filter_not s (fun i => 0 < sortedEig hT i), ← hP,
    ← hNeq]
  unfold Fsum
  rw [← sum_bottom (fun i => sortedEig hT i ^ 2) (by omega : k - #P ≤ n)]
  apply add_le_add
  · refine sum_le_of_exchange _ (card_range _).symm fun i hi j hj => ?_
    rw [Finset.mem_sdiff, mem_range] at hi hj
    have hj' := mem_filter.1 hj.1
    have h1 := sortedEig_anti hT (i := i) (j := j) (by omega) (mem_range.1 (hs1.1 hj'.1))
    exact pow_le_pow_left₀ hj'.2.le h1 2
  · have hcard : #N = #(Ico (n - (k - #P)) n) := by
      rw [Nat.card_Ico]; omega
    refine sum_le_of_exchange _ hcard fun i hi j hj => ?_
    rw [Finset.mem_sdiff, mem_Ico] at hi
    rw [Finset.mem_sdiff] at hj
    have hj' := mem_filter.1 hj.1
    have hjn := mem_range.1 (hs1.1 hj'.1)
    have hjlt : j < n - (k - #P) := by
      by_contra h
      exact hj.2 (mem_Ico.2 ⟨not_lt.1 h, hjn⟩)
    have h1 := sortedEig_anti hT (i := j) (j := i) (by omega) hi.1.2
    have h2 := pow_le_pow_left₀ (neg_nonneg.2 hj'.2.le) (neg_le_neg h1) 2
    simpa only [neg_sq] using h2

/-- **When `F(T, p)` is the maximum.** Let the `k`-th largest absolute value `a` of an eigenvalue be nonzero and
separated. Then there is a number `q ≤ k` such that every set of `k` eigenvalues of largest absolute value (there is
one) has exactly `q` positive eigenvalues, `q` is admissible with `F(T, q) = M`, and `F(T, p) < M` for every
admissible `p ≤ k` different from `q`. -/
theorem F_eq_max_iff {k : ℕ} (hkn : k ≤ n) {a : ℝ} (ha0 : 0 < a) (ha : KthAbs hT k a)
    (hsep : Separated hT k a) :
    ∃ q ≤ k, (∃ s, IsTop hT k s) ∧ (∀ s, IsTop hT k s → #{i ∈ s | 0 < sortedEig hT i} = q) ∧
      Admissible hT k q ∧ Fsum hT k q = maxSq hT k hkn ∧
      ∀ p ≤ k, Admissible hT k p → p ≠ q → Fsum hT k p < maxSq hT k hkn := by
  obtain ⟨s, hs⟩ := exists_isTop hT hkn
  obtain ⟨hq, hadm, hF⟩ := F_eq_max_of_isTop hT hkn ha0 ha hs
  refine ⟨_, hq, ⟨s, hs⟩, fun t ht => card_pos_isTop_eq hT ha0 ha hsep ht hs, hadm, hF, ?_⟩
  intro p hp hpadm hpq
  refine lt_of_le_of_ne (Fsum_le_maxSq hT hp hkn) fun h => hpq ?_
  have htop : IsTop hT k (Fset n k p) :=
    isTop_of_sum_eq hT hkn (Fset_mem hp hkn) (by rw [← Fsum_eq hT hp hkn]; exact h)
  rw [← card_pos_Fset hT hp hkn hpadm]
  exact card_pos_isTop_eq hT ha0 ha hsep htop hs

/-- **A wrong sign count misses the maximum.** Under the assumption of `F_eq_max_iff`, an orthonormal frame whose
predictor is nonsingular and whose number of positive eigenvalues differs from the number `q` of positive eigenvalues
in a set of `k` largest absolute values has `f(Φ) < M`. -/
theorem lt_max_of_wrong_sign (hI : CauchyInterlacing) {k : ℕ} (hkn : k ≤ n) {a : ℝ} (ha0 : 0 < a)
    (ha : KthAbs hT k a) (hsep : Separated hT k a) {s : Finset ℕ} (hs : IsTop hT k s)
    {Φ : Matrix (Fin n) (Fin k) ℝ} (hΦ : Φᵀ * Φ = 1) (hQ : (Qm T Φ).IsHermitian) (hdet : (Qm T Φ).det ≠ 0)
    (hne : #{i | 0 < hQ.eigenvalues i} ≠ #{i ∈ s | 0 < sortedEig hT i}) :
    fobj T Φ < maxSq hT k hkn := by
  have hnz : ∀ i < k, sortedEig hQ i ≠ 0 := by
    intro i hi h0
    have hi' : i < Fintype.card (Fin k) := by simpa using hi
    rw [sortedEig_of_lt hQ hi'] at h0
    apply hdet
    rw [hQ.det_eq_prod_eigenvalues]
    refine prod_eq_zero (mem_univ (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨i, hi'⟩)) ?_
    simp [IsHermitian.eigenvalues, h0]
  obtain ⟨p, hp, hpos, hneg⟩ := sign_split (k := k) (sortedEig hQ) fun i j hij hj => sortedEig_anti hQ hij hj
  have hpos' : ∀ i < p, 0 < sortedEig hQ i := fun i hi => lt_of_le_of_ne (hpos i hi) (hnz i (by omega)).symm
  have hneg' : ∀ i, p ≤ i → i < k → sortedEig hQ i < 0 := fun i hi hik => lt_of_le_of_ne (hneg i hi hik) (hnz i hik)
  have hcount : #{i | 0 < hQ.eigenvalues i} = p := by
    have h := sum_eig_fun hQ (fun x => if 0 < x then (1 : ℝ) else 0)
    rw [sum_boole, sum_boole] at h
    have e : {i ∈ range k | 0 < sortedEig hQ i} = range p := by
      ext i
      rw [mem_filter, mem_range, mem_range]
      constructor
      · rintro ⟨hik, hi⟩
        by_contra hip
        exact absurd (hneg' i (not_lt.1 hip) hik) (not_lt.2 hi.le)
      · exact fun hi => ⟨by omega, hpos' i hi⟩
    rw [e, card_range] at h
    exact_mod_cast h
  have hI' := hI n k T Φ hT hQ hΦ
  have hadm : Admissible hT k p := by
    refine ⟨fun i hi => (hpos' i hi).trans_le (hI' i (by omega)).1, fun j hj => ?_⟩
    have h := (hI' (k - 1 - j) (by omega)).2
    rw [show n - k + (k - 1 - j) = n - 1 - j by omega] at h
    exact h.trans_lt (hneg' _ (by omega) (by omega))
  obtain ⟨q, -, -, hq, -, -, hlt⟩ := F_eq_max_iff hT hkn ha0 ha hsep
  refine (f_le_of_signs hI hkn hT hΦ hQ hp hpos hneg).trans_lt (hlt p hp hadm ?_)
  rw [← hq s hs, ← hcount]
  exact hne

end Main

/-! ### Positive semidefinite `T`, and openness of the sign pattern -/

/-- **Positive semidefinite `T`.** A nonsingular predictor `Φᵀ T Φ` has only positive eigenvalues. -/
theorem psd_p_eq_k {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] {T : Matrix n n ℝ}
    (hT : T.PosSemidef) (Φ : Matrix n k ℝ) (hQ : (Qm T Φ).IsHermitian) (hdet : (Qm T Φ).det ≠ 0) :
    (∀ i, 0 < hQ.eigenvalues i) ∧ #{i | 0 < hQ.eigenvalues i} = Fintype.card k := by
  have hpsd : (Qm T Φ).PosSemidef := by
    have h := hT.conjTranspose_mul_mul_same Φ
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hpos : ∀ i, 0 < hQ.eigenvalues i := by
    intro i
    refine lt_of_le_of_ne (hpsd.eigenvalues_nonneg i) fun h => hdet ?_
    rw [hQ.det_eq_prod_eigenvalues]
    exact prod_eq_zero (mem_univ i) (by simp [← h])
  refine ⟨hpos, ?_⟩
  rw [filter_true_of_mem fun i _ => hpos i, card_univ]

/-- **Openness of the sign pattern.** For symmetric `T` and every `p`, the frames whose predictor is nonsingular with
exactly `p` positive eigenvalues form an open set of matrices. -/
theorem open_signs {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] {T : Matrix n n ℝ}
    (hT : Tᵀ = T) (p : ℕ) :
    IsOpen {Φ : Matrix n k ℝ | (Qm T Φ).det ≠ 0 ∧ #{i | 0 < (Qm_isHermitian hT Φ).eigenvalues i} = p} := by
  rw [isOpen_iff_mem_nhds]
  rintro Φ0 ⟨hdet, hp⟩
  have hQ : Tendsto (fun Φ : Matrix n k ℝ => Qm T Φ) (𝓝 Φ0) (𝓝 (Qm T Φ0)) := (continuous_Qm T).tendsto Φ0
  have hsign : ∀ᶠ Φ in 𝓝 Φ0, ∀ i, (Qm_isHermitian hT Φ).eigenvalues i ≠ 0 ∧
      (0 < (Qm_isHermitian hT Φ).eigenvalues i ↔ 0 < (Qm_isHermitian hT Φ0).eigenvalues i) := by
    rw [eventually_all]
    intro i
    have hev := tendsto_eigenvalues (fun Φ => Qm_isHermitian hT Φ) (Qm_isHermitian hT Φ0) hQ i
    have hne : (Qm_isHermitian hT Φ0).eigenvalues i ≠ 0 := by
      intro h0
      apply hdet
      rw [(Qm_isHermitian hT Φ0).det_eq_prod_eigenvalues]
      exact prod_eq_zero (mem_univ i) (by simp [h0])
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hev.eventually_lt_const h] with Φ hΦ
      exact ⟨hΦ.ne, iff_of_false (not_lt.2 hΦ.le) (not_lt.2 h.le)⟩
    · filter_upwards [hev.eventually_const_lt h] with Φ hΦ
      exact ⟨hΦ.ne', iff_of_true hΦ h⟩
  filter_upwards [hsign] with Φ hΦ
  refine ⟨?_, ?_⟩
  · rw [(Qm_isHermitian hT Φ).det_eq_prod_eigenvalues, prod_ne_zero_iff]
    intro i _
    simpa using (hΦ i).1
  · rw [← hp]
    exact congrArg card (filter_congr fun i _ => (hΦ i).2)

/-! ### The example `T = diag(1, -4/5)`, `k = 1` -/

/-- The matrix `diag(1, -4/5)`. -/
noncomputable def wT : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -(4 / 5)]

lemma wT_herm : wT.IsHermitian :=
  IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [wT]

lemma wT_transpose : wTᵀ = wT := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wT]

lemma wT_eig : sortedEig wT_herm 0 = 1 ∧ sortedEig wT_herm 1 = -(4 / 5) := by
  have hs := trace_eq_sum_sorted wT_herm
  have hq := trace_sq_eq wT_herm
  rw [sum_eig_sq wT_herm] at hq
  have h01 := sortedEig_anti wT_herm (i := 0) (j := 1) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs hq
  have tr1 : trace wT = 1 / 5 := by simp [wT, trace_fin_two]; norm_num
  have tr2 : trace (wT * wT) = 41 / 25 := by
    simp [wT, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [tr1] at hs; rw [tr2] at hq
  set a := sortedEig wT_herm 0; set b := sortedEig wT_herm 1
  have hb : b = 1 / 5 - a := by linarith
  rw [hb] at hq h01 ⊢
  have : (a - 1) * (a + 4 / 5) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · constructor <;> linarith
  · exfalso; linarith

lemma wT_kth : KthAbs wT_herm 1 1 := by
  obtain ⟨h0, h1⟩ := wT_eig
  have e1 : {i ∈ range 2 | (1 : ℝ) < |sortedEig wT_herm i|} = ∅ := by
    rw [filter_eq_empty_iff]
    intro i hi
    have : i = 0 ∨ i = 1 := by rw [mem_range] at hi; omega
    rcases this with rfl | rfl
    · simp [h0]
    · rw [h1, abs_neg, abs_of_nonneg (by norm_num)]; norm_num
  refine ⟨by rw [e1]; simp, card_pos.2 ⟨0, mem_filter.2 ⟨by simp, by simp [h0]⟩⟩⟩

lemma wT_sep : Separated wT_herm 1 1 := by
  obtain ⟨h0, h1⟩ := wT_eig
  refine Or.inr (Or.inl fun i hi h => ?_)
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · exact h0
  · rw [h1, abs_neg, abs_of_nonneg (by norm_num)] at h; norm_num at h

lemma wT_top : IsTop wT_herm 1 {0} := by
  obtain ⟨h0, h1⟩ := wT_eig
  refine ⟨mem_powersetCard.2 ⟨by simp, by simp⟩, fun i hi j hj hjs => ?_⟩
  rw [mem_singleton] at hi hjs
  have : j = 1 := by rw [mem_range] at hj; omega
  subst hi this
  rw [h0, h1, abs_neg, abs_of_nonneg (by norm_num), abs_one]; norm_num

lemma wT_q : #{i ∈ ({0} : Finset ℕ) | 0 < sortedEig wT_herm i} = 1 := by
  rw [filter_true_of_mem, card_singleton]
  intro i hi
  rw [mem_singleton] at hi
  rw [hi, wT_eig.1]; norm_num

lemma wT_max : maxSq wT_herm 1 (by norm_num) = 1 := by
  rw [← sum_eq_of_isTop wT_herm (by norm_num) wT_top, sum_singleton, wT_eig.1, one_pow]

lemma wT_F0 : Fsum wT_herm 1 0 = 16 / 25 := by
  have h : Fsum wT_herm 1 0 = sortedEig wT_herm 1 ^ 2 := by
    simp [Fsum]
  rw [h, wT_eig.2]; norm_num

lemma wT_Q : Qm wT exΨ = !![-(4 / 5)] := by
  ext i j; fin_cases i; fin_cases j; simp [Qm, wT, exΨ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The eigenvalue of a symmetric `1 × 1` matrix is its entry. -/
lemma eig_fin_one {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.IsHermitian) (i : Fin 1) : hA.eigenvalues i = A 0 0 := by
  have h := hA.trace_eq_sum_eigenvalues
  rw [Fin.sum_univ_one, trace_fin_one] at h
  rw [Subsingleton.elim i 0]
  simpa using h.symm

/-- **The example.** For `T = diag(1, -4/5)` and `k = 1`: the unit vectors with `Q < 0` form a nonempty relatively
open subset of the unit vectors; `q = 1` (the assumption of `F_eq_max_iff` holds with `a = 1`); `p = 0` is admissible
and `F(T, 0) = 16/25 < 1 = M`; and `M = 1` is the maximum of `f` over unit vectors. -/
theorem wrong_sign_open_nonempty (hI : CauchyInterlacing) :
    (∃ V : Set (Matrix (Fin 2) (Fin 1) ℝ), IsOpen V ∧
      {Φ : Matrix (Fin 2) (Fin 1) ℝ | Φᵀ * Φ = 1 ∧ Qm wT Φ 0 0 < 0} = V ∩ {Φ | Φᵀ * Φ = 1}) ∧
    {Φ : Matrix (Fin 2) (Fin 1) ℝ | Φᵀ * Φ = 1 ∧ Qm wT Φ 0 0 < 0}.Nonempty ∧
    (KthAbs wT_herm 1 1 ∧ Separated wT_herm 1 1 ∧ IsTop wT_herm 1 {0} ∧
      #{i ∈ ({0} : Finset ℕ) | 0 < sortedEig wT_herm i} = 1) ∧
    (Admissible wT_herm 1 0 ∧ Fsum wT_herm 1 0 = 16 / 25 ∧ Fsum wT_herm 1 0 < 1) ∧
    maxSq wT_herm 1 (by norm_num) = 1 ∧
    (∀ Φ : Matrix (Fin 2) (Fin 1) ℝ, Φᵀ * Φ = 1 → fobj wT Φ ≤ 1) ∧
    ∃ Φ : Matrix (Fin 2) (Fin 1) ℝ, Φᵀ * Φ = 1 ∧ fobj wT Φ = 1 := by
  obtain ⟨hle, U, -, hU, -, hfU⟩ := f_le_max wT_herm hI (k := 1) (by norm_num)
  rw [wT_max] at hle hfU
  refine ⟨⟨{Φ | Qm wT Φ 0 0 < 0}, ?_, ?_⟩, ⟨exΨ, exΨ_orth, ?_⟩, ⟨wT_kth, wT_sep, wT_top, wT_q⟩,
    ⟨⟨fun i hi => absurd hi (by omega), fun j hj => ?_⟩, wT_F0, by rw [wT_F0]; norm_num⟩, wT_max, hle,
    U, hU, hfU⟩
  · exact isOpen_Iio.preimage ((continuous_Qm wT).matrix_elem 0 0)
  · ext Φ; exact and_comm
  · rw [wT_Q]; norm_num
  · have : j = 0 := by omega
    subst this
    show sortedEig wT_herm 1 < 0
    rw [wT_eig.2]; norm_num

/-! ### Non-vacuity -/

/-- Instance for `f_le_max`: for `T = diag(1, -4/5)`, `k = 1` the maximum is `1`, and the unit vector `e₂` stays
strictly below it. -/
theorem f_le_max_content : maxSq wT_herm 1 (by norm_num) = 1 ∧ exΨᵀ * exΨ = 1 ∧ fobj wT exΨ < 1 := by
  refine ⟨wT_max, exΨ_orth, ?_⟩
  rw [fobj, wT_Q]; simp [trace_fin_one]; norm_num

/-- Instance for `F_eq_max_iff` and `lt_max_of_wrong_sign`: `T = diag(1, -4/5)`, `k = 1`, `a = 1`, with `q = 1`, and
the unit vector `e₂` has a nonsingular predictor with no positive eigenvalue. -/
theorem F_eq_max_content (hI : CauchyInterlacing) : fobj wT exΨ < maxSq wT_herm 1 (by norm_num) := by
  have hQ := Qm_isHermitian wT_transpose exΨ
  refine lt_max_of_wrong_sign wT_herm hI (by norm_num) one_pos wT_kth wT_sep wT_top exΨ_orth hQ ?_ ?_
  · rw [wT_Q]; simp
  · have h0 : #{i | 0 < hQ.eigenvalues i} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _
      rw [eig_fin_one, wT_Q]; norm_num
    rw [h0, wT_q]; norm_num

/-- Instance for `psd_p_eq_k`: `T = 1` is positive semidefinite with a nonsingular predictor; and for the indefinite
`diag(1, -4/5)` a nonsingular predictor can be negative. -/
theorem psd_content : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧ (Qm 1 exΦ).det ≠ 0 ∧
    (Qm wT exΨ).det ≠ 0 ∧ Qm wT exΨ 0 0 < 0 := by
  refine ⟨PosSemidef.one, ?_, ?_, ?_⟩
  · rw [Qm, Matrix.mul_one, exΦ_orth]; simp
  · rw [wT_Q]; simp
  · rw [wT_Q]; norm_num

/-- Instance for `open_signs`: the set for `T = diag(1, -4/5)`, `p = 0` contains `e₂`. -/
theorem open_signs_content :
    exΨ ∈ {Φ : Matrix (Fin 2) (Fin 1) ℝ | (Qm wT Φ).det ≠ 0 ∧
      #{i | 0 < (Qm_isHermitian wT_transpose Φ).eigenvalues i} = 0} := by
  refine ⟨by rw [wT_Q]; simp, ?_⟩
  rw [card_eq_zero, filter_eq_empty_iff]
  intro i _
  rw [eig_fin_one, wT_Q]; norm_num

end SelfPred
