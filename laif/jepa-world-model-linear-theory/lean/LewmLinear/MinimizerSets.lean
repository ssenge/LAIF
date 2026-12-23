import LewmLinear.Stationary

/-!
# Minimizer sets

* `trace_extremal`: the extremal property of the trace, with its equality cases (`trace_eq_smallest_iff`,
  `trace_eq_largest_iff`), and the maximizers of the action-covariance term (`T_max_iff`).
* `decoupled_minimizers`: the minimizers of the prediction loss for decoupled modes.
* `thm4d`: the minimizers of `L - μ T_H` for decoupled modes.
* `thm5b_local_min`: static latents are local minimizers below the local threshold.
* `thm5c`: no action-blind latent is a local minimizer of `L - μ N_H`.
-/

set_option linter.unusedSectionVars false

open Matrix Filter Topology
open scoped MatrixOrder

namespace LewmLinear

variable {d m k : Type*} [Fintype d] [Fintype m] [Fintype k] [DecidableEq d] [DecidableEq m] [DecidableEq k]

/-! ### Weights in `[0, 1]` with integer total -/

/-- The values of `f` in increasing order. -/
noncomputable def sortedVals (f : d → ℝ) : List ℝ := ((Finset.univ : Finset d).val.map f).sort (· ≤ ·)

lemma eigSorted_eq (S : Matrix d d ℝ) (hS : S.IsHermitian) : eigSorted S hS = sortedVals hS.eigenvalues := rfl

/-- There is a gap after the `K`-th value of the list. -/
def GapAt (l : List ℝ) (K : ℕ) : Prop := ∀ (h : K < l.length), 0 < K → l[K - 1]'(by omega) < l[K]

/-- The first `K` indices of an enumeration. -/
def lowSet {n : ℕ} (e : Fin n ≃ d) (K : ℕ) : Finset d :=
  (Finset.univ.filter fun i : Fin n => (i : ℕ) < K).map e.toEmbedding

lemma mem_lowSet {n : ℕ} (e : Fin n ≃ d) (K : ℕ) (x : d) : x ∈ lowSet e K ↔ (e.symm x : ℕ) < K := by
  simp only [lowSet, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]

lemma card_lowSet {n : ℕ} (e : Fin n ≃ d) {K : ℕ} (hK : K ≤ n) : (lowSet e K).card = K := by
  rw [lowSet, Finset.card_map, Fin.card_filter_val_lt, min_eq_right hK]

lemma sum_lowSet {n : ℕ} (e : Fin n ≃ d) (K : ℕ) (f : d → ℝ) :
    ∑ x ∈ lowSet e K, f x = ((List.ofFn (f ∘ e)).take K).sum := by
  rw [lowSet, Finset.sum_map, List.sum_take_ofFn]
  rfl

lemma exists_sorted_enum (f : d → ℝ) :
    ∃ e : Fin (Fintype.card d) ≃ d, Monotone (f ∘ e) ∧ sortedVals f = List.ofFn (f ∘ e) := by
  set e0 := (Fintype.equivFin d).symm with he0
  set e : Fin (Fintype.card d) ≃ d := (Tuple.sort (f ∘ e0)).trans e0 with he
  have hm : Monotone (f ∘ e) := Tuple.monotone_sort (f ∘ e0)
  refine ⟨e, hm, ?_⟩
  have h1 : (Finset.univ : Finset d).val.map f = ((List.ofFn (f ∘ e) : List ℝ) : Multiset ℝ) := by
    rw [← Fin.univ_val_map, ← Multiset.map_map]
    congr 1
    have : (Finset.univ : Finset (Fin (Fintype.card d))).map e.toEmbedding = Finset.univ :=
      Finset.map_univ_equiv e
    exact (congrArg Finset.val this).symm
  rw [sortedVals, h1, Multiset.coe_sort]
  refine List.mergeSort_eq_self _ ?_
  exact hm.sortedLE_ofFn.pairwise

lemma weights_min (f c : d → ℝ) (T : Finset d) (hT : ∀ i ∈ T, ∀ j ∉ T, f i ≤ f j) (h0 : ∀ i, 0 ≤ c i)
    (h1 : ∀ i, c i ≤ 1) (hs : ∑ i, c i = T.card) : ∑ i ∈ T, f i ≤ ∑ i, f i * c i := by
  obtain ⟨t, ht1, ht2⟩ : ∃ t, (∀ i ∈ T, f i ≤ t) ∧ ∀ j ∉ T, t ≤ f j := by
    by_cases h : Tᶜ.Nonempty
    · obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image Tᶜ f h
      rw [Finset.mem_compl] at hj0
      exact ⟨f j0, fun i hi => hT i hi j0 hj0, fun j hj => hmin j (Finset.mem_compl.mpr hj)⟩
    · refine ⟨∑ i, |f i|, fun i _ => (le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)), fun j hj => ?_⟩
      exact absurd ⟨j, Finset.mem_compl.mpr hj⟩ h
  have key : ∑ i, f i * c i - ∑ i ∈ T, f i = ∑ i, (f i - t) * (c i - if i ∈ T then 1 else 0) := by
    have e : ∀ i, (f i - t) * (c i - if i ∈ T then (1 : ℝ) else 0) =
        f i * c i - (if i ∈ T then f i else 0) - t * c i + (if i ∈ T then t else 0) := by
      intro i; split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hs]
    ring
  have : 0 ≤ ∑ i, (f i - t) * (c i - if i ∈ T then 1 else 0) := by
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs with hi
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [ht1 i hi]) (by linarith [h1 i])
    · exact mul_nonneg (by linarith [ht2 i hi]) (by linarith [h0 i])
  linarith

lemma weights_eq (f c : d → ℝ) (T : Finset d) (hT : ∀ i ∈ T, ∀ j ∉ T, f i < f j) (h0 : ∀ i, 0 ≤ c i)
    (h1 : ∀ i, c i ≤ 1) (hs : ∑ i, c i = T.card) (heq : ∑ i, f i * c i = ∑ i ∈ T, f i) :
    ∀ i, c i = if i ∈ T then 1 else 0 := by
  by_cases hne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Finset.card_empty, Nat.cast_zero] at hs
    intro i
    simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp hs i (Finset.mem_univ i)
  by_cases hne' : Tᶜ.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hne'
    subst hne'
    have : ∑ i, (1 - c i) = 0 := by
      rw [Finset.sum_sub_distrib, hs]; simp
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by linarith [h1 i])).mp this i (Finset.mem_univ i)
    simp only [Finset.mem_univ, if_true]; linarith
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image T f hne
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image Tᶜ f hne'
  rw [Finset.mem_compl] at hj0
  have h01 := hT i0 hi0 j0 hj0
  set t := (f i0 + f j0) / 2 with ht
  have ht1 : ∀ i ∈ T, f i < t := fun i hi => by have := hmax i hi; rw [ht]; linarith
  have ht2 : ∀ j ∉ T, t < f j := fun j hj => by
    have := hmin j (Finset.mem_compl.mpr hj); rw [ht]; linarith
  have key : ∑ i, f i * c i - ∑ i ∈ T, f i = ∑ i, (f i - t) * (c i - if i ∈ T then 1 else 0) := by
    have e : ∀ i, (f i - t) * (c i - if i ∈ T then (1 : ℝ) else 0) =
        f i * c i - (if i ∈ T then f i else 0) - t * c i + (if i ∈ T then t else 0) := by
      intro i; split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hs]
    ring
  have hz : ∑ i, (f i - t) * (c i - if i ∈ T then 1 else 0) = 0 := by rw [← key, heq, sub_self]
  have hnn : ∀ i ∈ (Finset.univ : Finset d), 0 ≤ (f i - t) * (c i - if i ∈ T then 1 else 0) := by
    intro i _
    split_ifs with hi
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [ht1 i hi]) (by linarith [h1 i])
    · exact mul_nonneg (by linarith [ht2 i hi]) (by linarith [h0 i])
  intro i
  have hi' := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz i (Finset.mem_univ i)
  have hne0 : f i - t ≠ 0 := by
    by_cases hi : i ∈ T
    · have := ht1 i hi; intro h; linarith
    · have := ht2 i hi; intro h; linarith
  have := (mul_eq_zero.mp hi').resolve_left hne0
  linarith

lemma gap_strict (f : d → ℝ) {e : Fin (Fintype.card d) ≃ d} (hm : Monotone (f ∘ e))
    (hl : sortedVals f = List.ofFn (f ∘ e)) {K : ℕ} (hgap : GapAt (sortedVals f) K) :
    ∀ i ∈ lowSet e K, ∀ j ∉ lowSet e K, f i < f j := by
  intro i hi j hj
  rw [mem_lowSet] at hi hj
  have hK : K < Fintype.card d := lt_of_le_of_lt (not_lt.mp hj) (e.symm j).isLt
  have hK0 : 0 < K := by omega
  have h := hgap (by rw [hl]; simpa using hK) hK0
  simp only [hl, List.getElem_ofFn] at h
  have h1 : (f ∘ e) (e.symm i) ≤ (f ∘ e) ⟨K - 1, by omega⟩ := hm (Fin.le_def.mpr (show (e.symm i : ℕ) ≤ K - 1 by omega))
  have h2 : (f ∘ e) ⟨K, hK⟩ ≤ (f ∘ e) (e.symm j) := hm (Fin.le_def.mpr (show K ≤ (e.symm j : ℕ) by omega))
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2 h
  linarith

lemma low_le (f : d → ℝ) {e : Fin (Fintype.card d) ≃ d} (hm : Monotone (f ∘ e)) (K : ℕ) :
    ∀ i ∈ lowSet e K, ∀ j ∉ lowSet e K, f i ≤ f j := by
  intro i hi j hj
  rw [mem_lowSet] at hi hj
  have h : (f ∘ e) (e.symm i) ≤ (f ∘ e) (e.symm j) := hm (Fin.le_def.mpr (by omega))
  simpa using h

/-! ### Frames -/

/-- The weight of the coordinate `i` in the span of the frame `U`: the diagonal entry of `U Uᵀ`. -/
def cw (U : Matrix d k ℝ) (i : d) : ℝ := (U * Uᵀ) i i

/-- The indicator of a set of coordinates. -/
def ind (T : Finset d) : d → ℝ := fun i => if i ∈ T then 1 else 0

lemma cw_eq (U : Matrix d k ℝ) (i : d) : cw U i = ∑ j, U i j ^ 2 := by
  simp [cw, Matrix.mul_apply, sq]

lemma cw_nonneg (U : Matrix d k ℝ) (i : d) : 0 ≤ cw U i := by
  rw [cw_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frame_idem {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]

lemma cw_row {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) (i : d) : ∑ j, (U * Uᵀ) i j ^ 2 = cw U i := by
  have h := congrFun (congrFun (frame_idem hU) i) i
  rw [Matrix.mul_apply] at h
  rw [cw, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (U * Uᵀ) j i = (U * Uᵀ) i j := by
    have := congrFun (congrFun (show (U * Uᵀ)ᵀ = U * Uᵀ by simp [transpose_mul]) i) j
    simpa [transpose_apply] using this
  rw [this, sq]

lemma cw_le_one {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) (i : d) : cw U i ≤ 1 := by
  have h : cw U i ^ 2 ≤ cw U i := by
    conv_rhs => rw [← cw_row hU i]
    exact Finset.single_le_sum (f := fun j => (U * Uᵀ) i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [cw_nonneg U i]

lemma sum_cw {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) : ∑ i, cw U i = Fintype.card k := by
  have h : trace (U * Uᵀ) = Fintype.card k := by rw [trace_mul_comm, hU, trace_one]
  exact h

lemma trace_diag_frame (U : Matrix d k ℝ) (f : d → ℝ) :
    trace (Uᵀ * diagonal f * U) = ∑ i, f i * cw U i := by
  rw [trace_mul_cycle]
  simp only [trace, diag_apply, mul_diagonal, cw]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma card_le_of_frame {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) : Fintype.card k ≤ Fintype.card d := by
  have h : ∑ i, cw U i ≤ ∑ _i : d, (1 : ℝ) := Finset.sum_le_sum fun i _ => cw_le_one hU i
  rw [sum_cw hU] at h
  simpa using h

lemma proj_of_cw {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) {T : Finset d} (h : ∀ i, cw U i = ind T i) :
    U * Uᵀ = diagonal (ind T) := by
  ext i j
  have hr := cw_row hU i
  rw [h i] at hr
  by_cases hij : i = j
  · subst hij; rw [diagonal_apply_eq]; exact h i
  rw [diagonal_apply_ne _ hij]
  have hii : (U * Uᵀ) i i = ind T i := h i
  have hsplit : ∑ l, (U * Uᵀ) i l ^ 2 = (U * Uᵀ) i i ^ 2 + ∑ l ∈ Finset.univ.erase i, (U * Uᵀ) i l ^ 2 :=
    (Finset.add_sum_erase _ (fun l => (U * Uᵀ) i l ^ 2) (Finset.mem_univ i)).symm
  have h2 : ind T i ^ 2 = ind T i := by unfold ind; split_ifs <;> simp
  have h0 : ∑ l ∈ Finset.univ.erase i, (U * Uᵀ) i l ^ 2 = 0 := by rw [hsplit, hii, h2] at hr; linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 j
    (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)
  exact pow_eq_zero_iff two_ne_zero |>.mp this

lemma cw_of_proj {U : Matrix d k ℝ} {T : Finset d} (h : U * Uᵀ = diagonal (ind T)) (i : d) :
    cw U i = ind T i := by
  rw [cw, h, diagonal_apply_eq]

lemma sum_ind (f : d → ℝ) (T : Finset d) : ∑ i, f i * ind T i = ∑ i ∈ T, f i := by
  simp [ind, Finset.sum_ite_mem]

/-- A frame of coordinate vectors for the set `T`. -/
lemma exists_coord_frame (T : Finset d) (hT : T.card = Fintype.card k) :
    ∃ U : Matrix d k ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = diagonal (ind T) := by
  let g : k ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hT])
  have hg : Function.Injective (fun j => (g j : d)) := Subtype.val_injective.comp g.injective
  refine ⟨incl (fun j => (g j : d)), incl_orth hg, proj_of_cw (incl_orth hg) fun i => ?_⟩
  rw [cw_eq]
  simp only [incl, of_apply, ind]
  by_cases hi : i ∈ T
  · rw [if_pos hi, Finset.sum_eq_single (g.symm ⟨i, hi⟩)]
    · simp
    · intro j _ hj
      have : i ≠ (g j : d) := fun h => hj (by
        have : g j = ⟨i, hi⟩ := Subtype.ext h.symm
        rw [← this, g.symm_apply_apply])
      simp [this]
    · simp
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : i ≠ (g j : d) := fun h => hi (h ▸ (g j).2)
    simp [this]

lemma frame_trace_min {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) (f : d → ℝ) {T : Finset d}
    (hc : T.card = Fintype.card k) (hT : ∀ i ∈ T, ∀ j ∉ T, f i ≤ f j) :
    ∑ i ∈ T, f i ≤ ∑ i, f i * cw U i :=
  weights_min f (cw U) T hT (cw_nonneg U) (cw_le_one hU) (by rw [sum_cw hU, hc])

lemma frame_trace_eq {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) (f : d → ℝ) {T : Finset d}
    (hc : T.card = Fintype.card k) (hT : ∀ i ∈ T, ∀ j ∉ T, f i < f j)
    (h : ∑ i, f i * cw U i = ∑ i ∈ T, f i) : U * Uᵀ = diagonal (ind T) :=
  proj_of_cw hU (weights_eq f (cw U) T hT (cw_nonneg U) (cw_le_one hU) (by rw [sum_cw hU, hc]) h)

/-! ### The extremal property of the trace -/

/-- The eigenvector matrix of a symmetric matrix. -/
noncomputable def evec {S : Matrix d d ℝ} (hS : S.IsHermitian) : Matrix d d ℝ := hS.eigenvectorUnitary

/-- The orthogonal projector on the eigenvectors with index in `T`. -/
noncomputable def eigProj {S : Matrix d d ℝ} (hS : S.IsHermitian) (T : Finset d) : Matrix d d ℝ :=
  evec hS * diagonal (ind T) * (evec hS)ᵀ

lemma evec_orth {S : Matrix d d ℝ} (hS : S.IsHermitian) : (evec hS)ᵀ * evec hS = 1 := by
  have := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  simpa [evec, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

lemma evec_orth' {S : Matrix d d ℝ} (hS : S.IsHermitian) : evec hS * (evec hS)ᵀ = 1 :=
  mul_eq_one_comm.mp (evec_orth hS)

lemma spectral {S : Matrix d d ℝ} (hS : S.IsHermitian) :
    S = evec hS * diagonal hS.eigenvalues * (evec hS)ᵀ := by
  conv_lhs => rw [hS.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  simp [evec, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

lemma evec_frame {S : Matrix d d ℝ} (hS : S.IsHermitian) {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) :
    ((evec hS)ᵀ * U)ᵀ * ((evec hS)ᵀ * U) = 1 := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (evec hS), evec_orth',
    Matrix.one_mul, hU]

lemma trace_spectral {S : Matrix d d ℝ} (hS : S.IsHermitian) (U : Matrix d k ℝ) :
    trace (Uᵀ * S * U) = ∑ i, hS.eigenvalues i * cw ((evec hS)ᵀ * U) i := by
  rw [← trace_diag_frame]
  conv_lhs => rw [spectral hS]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

lemma proj_iff {S : Matrix d d ℝ} (hS : S.IsHermitian) (U : Matrix d k ℝ) (T : Finset d) :
    U * Uᵀ = eigProj hS T ↔ ((evec hS)ᵀ * U) * ((evec hS)ᵀ * U)ᵀ = diagonal (ind T) := by
  have e : ((evec hS)ᵀ * U) * ((evec hS)ᵀ * U)ᵀ = (evec hS)ᵀ * (U * Uᵀ) * evec hS := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [e, eigProj]
  constructor
  · intro h
    rw [h]
    simp only [← Matrix.mul_assoc]
    rw [evec_orth, Matrix.one_mul, Matrix.mul_assoc, evec_orth, Matrix.mul_one]
  · intro h
    rw [← h]
    simp only [← Matrix.mul_assoc]
    rw [evec_orth', Matrix.one_mul, Matrix.mul_assoc, evec_orth', Matrix.mul_one]

lemma exists_eig_frame {S : Matrix d d ℝ} (hS : S.IsHermitian) (T : Finset d) (hT : T.card = Fintype.card k) :
    ∃ U : Matrix d k ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = eigProj hS T ∧ trace (Uᵀ * S * U) = ∑ i ∈ T, hS.eigenvalues i := by
  obtain ⟨W, hW, hP⟩ := exists_coord_frame (k := k) T hT
  have e : (evec hS)ᵀ * (evec hS * W) = W := by rw [← Matrix.mul_assoc, evec_orth, Matrix.one_mul]
  refine ⟨evec hS * W, ?_, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (evec hS)ᵀ, evec_orth, Matrix.one_mul, hW]
  · rw [proj_iff, e, hP]
  · rw [trace_spectral hS, e]
    simp only [cw_of_proj hP, sum_ind]

/-- The data of the `K` smallest eigenvalues. -/
lemma smallest_data {S : Matrix d d ℝ} (hS : S.IsHermitian) {K : ℕ} (hK : K ≤ Fintype.card d) :
    ∃ T : Finset d, T.card = K ∧ (∀ i ∈ T, ∀ j ∉ T, hS.eigenvalues i ≤ hS.eigenvalues j) ∧
      ∑ i ∈ T, hS.eigenvalues i = sumSmallest S hS K ∧
      (GapAt (eigSorted S hS) K → ∀ i ∈ T, ∀ j ∉ T, hS.eigenvalues i < hS.eigenvalues j) := by
  obtain ⟨e, hm, hl⟩ := exists_sorted_enum hS.eigenvalues
  refine ⟨lowSet e K, card_lowSet e hK, low_le _ hm K, ?_, fun hg => gap_strict _ hm hl (by rwa [← eigSorted_eq S])⟩
  rw [sum_lowSet, sumSmallest, eigSorted_eq, hl]

/-- There is a gap after the `K`-th largest value. -/
def GapTop (l : List ℝ) (K : ℕ) : Prop :=
  ∀ (h : K < l.length), 0 < K → l[l.length - 1 - K]'(by omega) < l[l.length - 1 - (K - 1)]'(by omega)

lemma largest_data {S : Matrix d d ℝ} (hS : S.IsHermitian) {K : ℕ} (hK : K ≤ Fintype.card d) :
    ∃ T : Finset d, T.card = K ∧ (∀ i ∈ T, ∀ j ∉ T, hS.eigenvalues j ≤ hS.eigenvalues i) ∧
      ∑ i ∈ T, hS.eigenvalues i = sumLargest S hS K ∧
      (GapTop (eigSorted S hS) K → ∀ i ∈ T, ∀ j ∉ T, hS.eigenvalues j < hS.eigenvalues i) := by
  obtain ⟨e, hm, hl⟩ := exists_sorted_enum hS.eigenvalues
  set e' : Fin (Fintype.card d) ≃ d := Fin.revPerm.trans e with he'
  have hanti : ∀ a b : Fin (Fintype.card d), a ≤ b → hS.eigenvalues (e' b) ≤ hS.eigenvalues (e' a) :=
    fun a b hab => hm (Fin.rev_le_rev.mpr hab)
  refine ⟨lowSet e' K, card_lowSet e' hK, ?_, ?_, ?_⟩
  · intro i hi j hj
    rw [mem_lowSet] at hi hj
    have := hanti (e'.symm i) (e'.symm j) (Fin.le_def.mpr (by omega))
    simpa using this
  · have hrev : (List.ofFn (hS.eigenvalues ∘ e)).reverse = List.ofFn (hS.eigenvalues ∘ e') := by
      apply List.ext_getElem
      · simp
      · intro n h1 h2
        simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp_apply, he',
          Equiv.trans_apply, Fin.revPerm_apply]
        congr 2
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
    rw [sum_lowSet, sumLargest, eigSorted_eq, hl, hrev]
  · intro hg i hi j hj
    rw [mem_lowSet] at hi hj
    have hK' : K < Fintype.card d := lt_of_le_of_lt (not_lt.mp hj) (e'.symm j).isLt
    have hK0 : 0 < K := by omega
    have h := hg (by rw [eigSorted_eq, hl]; simpa using hK') hK0
    simp only [eigSorted_eq, hl, List.getElem_ofFn, List.length_ofFn, Function.comp_apply] at h
    have hr : ∀ n (hn : n < Fintype.card d), hS.eigenvalues (e' ⟨n, hn⟩) =
        hS.eigenvalues (e ⟨Fintype.card d - 1 - n, by omega⟩) := by
      intro n hn
      simp only [he', Equiv.trans_apply, Fin.revPerm_apply]
      congr 2
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    rw [← hr K hK', ← hr (K - 1) (by omega)] at h
    have h1 := hanti (e'.symm i) ⟨K - 1, by omega⟩ (Fin.le_def.mpr (show (e'.symm i : ℕ) ≤ K - 1 by omega))
    have h2 := hanti ⟨K, hK'⟩ (e'.symm j) (Fin.le_def.mpr (show K ≤ (e'.symm j : ℕ) by omega))
    simp only [Equiv.apply_symm_apply] at h1 h2
    linarith

/-- The extremal property of the trace. -/
theorem trace_extremal : TraceExtremal d k := by
  intro S hS
  refine ⟨fun U hU => ?_, fun hK => ?_⟩
  · have hK := card_le_of_frame hU
    obtain ⟨T, hc, hle, hsum, -⟩ := smallest_data hS hK
    obtain ⟨T', hc', hle', hsum', -⟩ := largest_data hS hK
    rw [trace_spectral hS, ← hsum, ← hsum']
    refine ⟨frame_trace_min (evec_frame hS hU) _ hc hle, ?_⟩
    have := frame_trace_min (evec_frame hS hU) (fun i => -hS.eigenvalues i) hc'
      (fun i hi j hj => neg_le_neg (hle' i hi j hj))
    simp only [neg_mul, Finset.sum_neg_distrib] at this
    linarith
  · obtain ⟨T, hc, -, hsum, -⟩ := smallest_data hS hK
    obtain ⟨T', hc', -, hsum', -⟩ := largest_data hS hK
    obtain ⟨U, hU, -, htr⟩ := exists_eig_frame (k := k) hS T hc
    obtain ⟨U', hU', -, htr'⟩ := exists_eig_frame (k := k) hS T' hc'
    exact ⟨⟨U, hU, by rw [htr, hsum]⟩, ⟨U', hU', by rw [htr', hsum']⟩⟩

/-- Equality case at the bottom: if the `K`-th and `(K+1)`-th smallest eigenvalues differ, the trace equals the
sum of the `K` smallest eigenvalues exactly when `U Uᵀ` is the projector on their eigenvectors. -/
theorem trace_eq_smallest_iff {S : Matrix d d ℝ} (hS : S.IsHermitian) (hK : Fintype.card k ≤ Fintype.card d)
    (hgap : GapAt (eigSorted S hS) (Fintype.card k)) :
    ∃ T : Finset d, T.card = Fintype.card k ∧ (∀ i ∈ T, ∀ j ∉ T, hS.eigenvalues i < hS.eigenvalues j) ∧
      ∀ U : Matrix d k ℝ, Uᵀ * U = 1 →
        (trace (Uᵀ * S * U) = sumSmallest S hS (Fintype.card k) ↔ U * Uᵀ = eigProj hS T) := by
  obtain ⟨T, hc, -, hsum, hst⟩ := smallest_data hS hK
  refine ⟨T, hc, hst hgap, fun U hU => ?_⟩
  rw [trace_spectral hS, ← hsum, proj_iff]
  constructor
  · exact frame_trace_eq (evec_frame hS hU) _ hc (hst hgap)
  · intro h
    simp only [cw_of_proj h, sum_ind]

/-- Equality case at the top: if the `K`-th and `(K+1)`-th largest eigenvalues differ, the trace equals the sum
of the `K` largest eigenvalues exactly when `U Uᵀ` is the projector on the top `K` eigenvectors. -/
theorem trace_eq_largest_iff {S : Matrix d d ℝ} (hS : S.IsHermitian) (hK : Fintype.card k ≤ Fintype.card d)
    (hgap : GapTop (eigSorted S hS) (Fintype.card k)) :
    ∃ T : Finset d, T.card = Fintype.card k ∧ (∀ i ∈ T, ∀ j ∉ T, hS.eigenvalues j < hS.eigenvalues i) ∧
      ∀ U : Matrix d k ℝ, Uᵀ * U = 1 →
        (trace (Uᵀ * S * U) = sumLargest S hS (Fintype.card k) ↔ U * Uᵀ = eigProj hS T) := by
  obtain ⟨T, hc, -, hsum, hst⟩ := largest_data hS hK
  refine ⟨T, hc, hst hgap, fun U hU => ?_⟩
  rw [trace_spectral hS, ← hsum, proj_iff]
  constructor
  · intro h
    refine frame_trace_eq (evec_frame hS hU) (fun i => -hS.eigenvalues i) hc
      (fun i hi j hj => neg_lt_neg (hst hgap i hi j hj)) ?_
    simp only [neg_mul, Finset.sum_neg_distrib, h]
  · intro h
    simp only [cw_of_proj h, sum_ind]

/-- **Theorem 4 (b).** If the `K`-th and `(K+1)`-th largest eigenvalues of `W̃_H` differ, the maximizers of `T_H`
over `Uᵀ U = 1` are exactly the frames whose span is that of the top `K` eigenvectors. -/
theorem T_max_iff (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (H : ℕ) (hK : Fintype.card k ≤ Fintype.card d)
    (hgap : GapTop (eigSorted (Wt At Bt H) (Wt_isHermitian At Bt H)) (Fintype.card k)) :
    ∃ T : Finset d, T.card = Fintype.card k ∧
      (∀ i ∈ T, ∀ j ∉ T, (Wt_isHermitian At Bt H).eigenvalues j < (Wt_isHermitian At Bt H).eigenvalues i) ∧
      (∃ U : Matrix d k ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = eigProj (Wt_isHermitian At Bt H) T) ∧
      ∀ U : Matrix d k ℝ, Uᵀ * U = 1 →
        ((∀ V : Matrix d k ℝ, Vᵀ * V = 1 → TH At Bt V H ≤ TH At Bt U H) ↔
          U * Uᵀ = eigProj (Wt_isHermitian At Bt H) T) := by
  obtain ⟨T, hc, hst, h⟩ := trace_eq_largest_iff (Wt_isHermitian At Bt H) hK hgap
  obtain ⟨U0, hU0, hP0, -⟩ := exists_eig_frame (k := k) (Wt_isHermitian At Bt H) T hc
  have hmax := T_max (trace_extremal (d := d) (k := k)) At Bt H
  obtain ⟨U1, hU1, h1⟩ := hmax.2 hK
  refine ⟨T, hc, hst, ⟨U0, hU0, hP0⟩, fun U hU => ?_⟩
  rw [← h U hU, ← cov_action]
  constructor
  · intro hV
    exact le_antisymm (hmax.1 U hU) (h1 ▸ hV U1 hU1)
  · intro he V hV
    rw [he]; exact hmax.1 V hV

/-! ### Decoupled modes -/

/-- A function on frames that is bounded below by `∑ fᵢ cᵢ` and equals `∑_{i ∈ T} fᵢ` on the coordinate frames
has as minimum the sum of the `K` smallest `fᵢ`. -/
lemma coord_argmin (F : Matrix d k ℝ → ℝ) (f : d → ℝ)
    (hlow : ∀ U : Matrix d k ℝ, Uᵀ * U = 1 → ∑ i, f i * cw U i ≤ F U)
    (hat : ∀ (U : Matrix d k ℝ) (T : Finset d), Uᵀ * U = 1 → U * Uᵀ = diagonal (ind T) → F U = ∑ i ∈ T, f i)
    (hK : Fintype.card k ≤ Fintype.card d) :
    ∃ T : Finset d, T.card = Fintype.card k ∧ (∀ i ∈ T, ∀ j ∉ T, f i ≤ f j) ∧
      ∑ i ∈ T, f i = ((sortedVals f).take (Fintype.card k)).sum ∧
      IsLeast (F '' {U : Matrix d k ℝ | Uᵀ * U = 1}) (((sortedVals f).take (Fintype.card k)).sum) ∧
      (GapAt (sortedVals f) (Fintype.card k) → (∀ i ∈ T, ∀ j ∉ T, f i < f j) ∧
        ∀ U : Matrix d k ℝ, Uᵀ * U = 1 →
          (F U = ((sortedVals f).take (Fintype.card k)).sum ↔ U * Uᵀ = diagonal (ind T))) := by
  obtain ⟨e, hm, hl⟩ := exists_sorted_enum f
  set T := lowSet e (Fintype.card k) with hT
  have hc : T.card = Fintype.card k := card_lowSet e hK
  have hle := low_le f hm (Fintype.card k)
  have hsum : ∑ i ∈ T, f i = ((sortedVals f).take (Fintype.card k)).sum := by rw [hT, sum_lowSet, hl]
  have hlb : ∀ U : Matrix d k ℝ, Uᵀ * U = 1 → ∑ i ∈ T, f i ≤ F U :=
    fun U hU => (frame_trace_min hU f hc hle).trans (hlow U hU)
  obtain ⟨U0, hU0, hP0⟩ := exists_coord_frame (k := k) T hc
  refine ⟨T, hc, hle, hsum, ⟨⟨U0, hU0, by rw [hat U0 T hU0 hP0, hsum]⟩, ?_⟩, fun hg => ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    rw [← hsum]; exact hlb U hU
  · have hst := gap_strict f hm hl hg
    refine ⟨hst, fun U hU => ⟨fun h => ?_, fun h => by rw [hat U T hU h, hsum]⟩⟩
    refine frame_trace_eq hU f hc hst (le_antisymm ?_ (frame_trace_min hU f hc hle))
    exact (hlow U hU).trans (by rw [h, hsum])

/-- A latent spanned by coordinates has no leakage in a diagonal world. -/
lemma leak_coord (a : d → ℝ) {U : Matrix d k ℝ} {T : Finset d} (hP : U * Uᵀ = diagonal (ind T)) :
    trace (Uᵀ * diagonal a * (1 - U * Uᵀ) * (diagonal a)ᵀ * U) = 0 := by
  have e : Uᵀ * diagonal a * (1 - U * Uᵀ) * (diagonal a)ᵀ * U =
      Uᵀ * (diagonal a * (1 - U * Uᵀ) * diagonal a) * U := by
    simp only [diagonal_transpose, Matrix.mul_assoc]
  rw [e, trace_mul_cycle, hP, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal, diagonal_mul_diagonal,
    diagonal_mul_diagonal, trace_diagonal]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold ind; split_ifs <;> simp

lemma loss_coord {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) {U : Matrix d k ℝ} {T : Finset d}
    (hU : Uᵀ * U = 1) (hP : U * Uᵀ = diagonal (ind T)) : loss (diagonal a) Bt U = ∑ i ∈ T, q i := by
  rw [loss_eq hW hU, leak_coord a hP, add_zero, trace_diag_frame]
  simp only [cw_of_proj hP, sum_ind]

/-- **Theorem 1, decoupled modes.** The minimum of the loss over `Uᵀ U = 1` is the sum of the `K` smallest noise
shares; if the `K`-th smallest is strictly below the `(K+1)`-th, the minimizers are exactly the frames that span the
coordinate subspace of those modes. -/
theorem decoupled_minimizers {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (hK : Fintype.card k ≤ Fintype.card d) :
    ∃ T : Finset d, T.card = Fintype.card k ∧ (∀ i ∈ T, ∀ j ∉ T, q i ≤ q j) ∧
      ∑ i ∈ T, q i = ((sortedVals q).take (Fintype.card k)).sum ∧
      IsLeast ((fun U : Matrix d k ℝ => loss (diagonal a) Bt U) '' {U | Uᵀ * U = 1})
        (((sortedVals q).take (Fintype.card k)).sum) ∧
      (GapAt (sortedVals q) (Fintype.card k) → (∀ i ∈ T, ∀ j ∉ T, q i < q j) ∧
        ∀ U : Matrix d k ℝ, Uᵀ * U = 1 →
          (loss (diagonal a) Bt U = ((sortedVals q).take (Fintype.card k)).sum ↔ U * Uᵀ = diagonal (ind T))) := by
  refine coord_argmin _ q (fun U hU => ?_) (fun U T hU hP => loss_coord hW hU hP) hK
  rw [← trace_diag_frame]
  exact noise_le_loss hW hU

/-- The action share `bᵢ² = 1 - αᵢ² - qᵢ` of a mode. -/
def bsq (a q : d → ℝ) (i : d) : ℝ := 1 - a i ^ 2 - q i

/-- The weight `wᵢ = ∑_{h<H} αᵢ^{2h} bᵢ²` of a mode. -/
def wgt (a q : d → ℝ) (H : ℕ) (i : d) : ℝ := ∑ h ∈ Finset.range H, (a i ^ h) ^ 2 * bsq a q i

lemma gram_diag {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) : Bt * Btᵀ = diagonal (bsq a q) := by
  have h : Bt * Btᵀ = 1 - diagonal a * (diagonal a)ᵀ - diagonal q := by rw [← hW]; abel
  rw [h, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub, diagonal_sub]
  refine congrArg diagonal (funext fun i => ?_)
  unfold bsq; ring

lemma bsq_nonneg {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (i : d) : 0 ≤ bsq a q i := by
  have h := congrFun (congrFun (gram_diag hW) i) i
  rw [diagonal_apply_eq, Matrix.mul_apply] at h
  rw [← h]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma Wt_diag {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (H : ℕ) :
    Wt (diagonal a) Bt H = diagonal (wgt a q H) := by
  unfold Wt
  have e : ∀ h, diagonal a ^ h * (Bt * Btᵀ) * (diagonal a ^ h)ᵀ =
      diagonal (fun i => (a i ^ h) ^ 2 * bsq a q i) := by
    intro h
    rw [gram_diag hW, diagonal_pow, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    simp only [Pi.pow_apply]; ring
  simp only [e]
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij; simp [wgt]
  · simp [hij]

lemma TH_diag {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (H : ℕ) (U : Matrix d k ℝ) :
    TH (diagonal a) Bt U H = ∑ i, wgt a q H i * cw U i := by
  rw [cov_action, Wt_diag hW, trace_diag_frame]

/-- **Theorem 4 (d).** In a diagonal world the minimum of `L - μ T_H` over `Uᵀ U = 1` is the sum of the `K`
smallest `qᵢ - μ wᵢ`; with a gap the minimizers are exactly the frames that keep those modes. -/
theorem thm4d {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (H : ℕ) (μ : ℝ)
    (hK : Fintype.card k ≤ Fintype.card d) :
    ∃ T : Finset d, T.card = Fintype.card k ∧ (∀ i ∈ T, ∀ j ∉ T, q i - μ * wgt a q H i ≤ q j - μ * wgt a q H j) ∧
      ∑ i ∈ T, (q i - μ * wgt a q H i) =
        ((sortedVals (fun i => q i - μ * wgt a q H i)).take (Fintype.card k)).sum ∧
      IsLeast ((fun U : Matrix d k ℝ => loss (diagonal a) Bt U - μ * TH (diagonal a) Bt U H) '' {U | Uᵀ * U = 1})
        (((sortedVals (fun i => q i - μ * wgt a q H i)).take (Fintype.card k)).sum) ∧
      (GapAt (sortedVals (fun i => q i - μ * wgt a q H i)) (Fintype.card k) →
        (∀ i ∈ T, ∀ j ∉ T, q i - μ * wgt a q H i < q j - μ * wgt a q H j) ∧
        ∀ U : Matrix d k ℝ, Uᵀ * U = 1 →
          (loss (diagonal a) Bt U - μ * TH (diagonal a) Bt U H =
              ((sortedVals (fun i => q i - μ * wgt a q H i)).take (Fintype.card k)).sum ↔
            U * Uᵀ = diagonal (ind T))) := by
  have split : ∀ U : Matrix d k ℝ, ∑ i, (q i - μ * wgt a q H i) * cw U i =
      trace (Uᵀ * diagonal q * U) - μ * TH (diagonal a) Bt U H := by
    intro U
    rw [trace_diag_frame, TH_diag hW, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine coord_argmin _ (fun i => q i - μ * wgt a q H i) (fun U hU => ?_) (fun U T hU hP => ?_) hK
  · rw [split]
    linarith [noise_le_loss hW hU]
  · rw [loss_coord hW hU hP, TH_diag hW]
    simp only [cw_of_proj hP, sum_ind, Finset.sum_sub_distrib, Finset.mul_sum]

/-- A static mode (`α = 1`) has `q = 0`, `b = 0` and weight `0`, so its value `q - μ w` is `0`. -/
theorem static_mode_value {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (hq : ∀ i, 0 ≤ q i) {i : d} (ha : a i = 1)
    (H : ℕ) : q i = 0 ∧ bsq a q i = 0 ∧ wgt a q H i = 0 := by
  have hb := bsq_nonneg hW i
  have h : bsq a q i = -q i := by unfold bsq; rw [ha]; ring
  have h0 : q i = 0 := le_antisymm (by linarith) (hq i)
  have h1 : bsq a q i = 0 := by rw [h, h0, neg_zero]
  exact ⟨h0, h1, by simp [wgt, h1]⟩

/-- A mode with action beats a static mode (value `0`) exactly when `μ > qᵢ/wᵢ`. -/
theorem mode_beats_static {a q : d → ℝ} {i : d} (hb : 0 < bsq a q i) {H : ℕ} (hH : 1 ≤ H) (μ : ℝ) :
    0 < wgt a q H i ∧ (q i - μ * wgt a q H i < 0 ↔ q i / wgt a q H i < μ) := by
  have hw : 0 < wgt a q H i := by
    refine lt_of_lt_of_le hb ?_
    have := Finset.single_le_sum (f := fun h => (a i ^ h) ^ 2 * bsq a q i)
      (fun h _ => mul_nonneg (sq_nonneg _) hb.le) (Finset.mem_range.mpr hH)
    simpa [wgt] using this
  refine ⟨hw, ?_⟩
  rw [div_lt_iff₀ hw]; constructor <;> intro h <;> linarith

/-! ### Local minima at static latents -/

lemma sq_entries_le {d' : d → ℝ} (hd : ∀ i, 0 ≤ d' i) (U : Matrix d k ℝ) :
    trace ((Uᵀ * diagonal d' * U) * (Uᵀ * diagonal d' * U)) ≤ (∑ i, d' i * cw U i) ^ 2 := by
  set X := Uᵀ * diagonal d' * U with hX
  have hXe : ∀ j l, X j l = ∑ i, d' i * U i j * U i l := by
    intro j l
    rw [hX, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_diagonal, transpose_apply]; ring
  have htr : ∑ j, X j j = ∑ i, d' i * cw U i := by
    have := trace_diag_frame U d'
    rwa [← hX] at this
  have hcs : ∀ j l, X j l * X l j ≤ X j j * X l l := by
    intro j l
    have hsym : X l j = X j l := by
      rw [hXe, hXe]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsym, ← sq, hXe, hXe, hXe]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ => ?_) (fun i _ => ?_) (fun i _ => le_of_eq (by ring))
    · rw [mul_assoc]; exact mul_nonneg (hd i) (mul_self_nonneg _)
    · rw [mul_assoc]; exact mul_nonneg (hd i) (mul_self_nonneg _)
  rw [← htr, sq, Finset.sum_mul_sum, trace]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun l _ => hcs j l

/-- The exact value of `L - μ T_H` in a diagonal world. -/
lemma value_diag {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (H : ℕ) (μ : ℝ) {U : Matrix d k ℝ}
    (hU : Uᵀ * U = 1) :
    loss (diagonal a) Bt U - μ * TH (diagonal a) Bt U H =
      (∑ i, (q i + (1 - a i) ^ 2 - μ * wgt a q H i) * cw U i) -
        trace ((Uᵀ * diagonal (fun i => 1 - a i) * U) * (Uᵀ * diagonal (fun i => 1 - a i) * U)) := by
  set D : Matrix d d ℝ := diagonal (fun i => 1 - a i) with hD
  have hA : diagonal a = 1 - D := by
    rw [hD, ← diagonal_one, diagonal_sub]
    exact congrArg diagonal (funext fun i => by ring)
  have h1 : Uᵀ * (1 - U * Uᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  have h2 : (1 - U * Uᵀ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
  have hleak : Uᵀ * diagonal a * (1 - U * Uᵀ) * (diagonal a)ᵀ * U = Uᵀ * D * (1 - U * Uᵀ) * D * U := by
    have e1 : Uᵀ * diagonal a * (1 - U * Uᵀ) = -(Uᵀ * D * (1 - U * Uᵀ)) := by
      rw [hA, Matrix.mul_sub Uᵀ 1 D, Matrix.mul_one, Matrix.sub_mul, h1, zero_sub]
    have e2 : (1 - U * Uᵀ) * ((diagonal a)ᵀ * U) = -((1 - U * Uᵀ) * (D * U)) := by
      rw [diagonal_transpose, hA, Matrix.sub_mul 1 D U, Matrix.one_mul, Matrix.mul_sub (1 - U * Uᵀ) U, h2, zero_sub]
    calc Uᵀ * diagonal a * (1 - U * Uᵀ) * (diagonal a)ᵀ * U
        = (Uᵀ * diagonal a * (1 - U * Uᵀ)) * ((diagonal a)ᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = -(Uᵀ * D * ((1 - U * Uᵀ) * ((diagonal a)ᵀ * U))) := by
          rw [e1, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [e2, Matrix.mul_neg, neg_neg]; simp only [Matrix.mul_assoc]
  have hsq : Uᵀ * D * (1 - U * Uᵀ) * D * U =
      Uᵀ * diagonal (fun i => (1 - a i) ^ 2) * U - (Uᵀ * D * U) * (Uᵀ * D * U) := by
    have : D * D = diagonal (fun i => (1 - a i) ^ 2) := by
      rw [hD, diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun i => by ring)
    rw [← this]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [loss_eq hW hU, TH_diag hW, hleak, hsq, trace_sub, trace_diag_frame, trace_diag_frame]
  have : ∑ i, (q i + (1 - a i) ^ 2 - μ * wgt a q H i) * cw U i =
      (∑ i, q i * cw U i) + (∑ i, (1 - a i) ^ 2 * cw U i) - μ * ∑ i, wgt a q H i * cw U i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

/-- **Theorem 5 (b).** If `μ wⱼ < qⱼ + (1 - αⱼ)²` for every mode `j` that is not static, every latent spanned by
static modes is a local minimizer of `L - μ T_H` on `{Uᵀ U = 1}`. -/
theorem thm5b_local_min {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (hq : ∀ i, 0 ≤ q i) (H : ℕ) (μ : ℝ)
    (hμ : ∀ j, a j ≠ 1 → μ * wgt a q H j < q j + (1 - a j) ^ 2) {U0 : Matrix d k ℝ} (hU0 : U0ᵀ * U0 = 1)
    (hs : ∀ i, a i ≠ 1 → ∀ j, U0 i j = 0) :
    IsLocalMinOn (fun U : Matrix d k ℝ => loss (diagonal a) Bt U - μ * TH (diagonal a) Bt U H)
      {U | Uᵀ * U = 1} U0 := by
  have habs : ∀ i, 0 ≤ 1 - a i ∧ 1 - a i ≤ 2 := by
    intro i
    have h1 := bsq_nonneg hW i
    unfold bsq at h1
    have h2 : a i ^ 2 ≤ 1 := by linarith [hq i]
    have := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h2)
    constructor <;> linarith [this.1, this.2]
  set N : Finset d := Finset.univ.filter fun i => a i ≠ 1 with hN
  set e : d → ℝ := fun i => q i + (1 - a i) ^ 2 - μ * wgt a q H i with he
  have he0 : ∀ i ∉ N, e i = 0 ∧ 1 - a i = 0 := by
    intro i hi
    have ha : a i = 1 := by simpa [hN] using hi
    obtain ⟨h1, -, h3⟩ := static_mode_value hW hq ha H
    simp only [he, h1, h3, ha]; norm_num
  have h0N : ∀ i ∈ N, cw U0 i = 0 := by
    intro i hi
    have ha : a i ≠ 1 := by simpa [hN] using hi
    rw [cw_eq]; exact Finset.sum_eq_zero fun j _ => by rw [hs i ha j]; ring
  have hval0 : loss (diagonal a) Bt U0 - μ * TH (diagonal a) Bt U0 H = 0 := by
    rw [value_diag hW H μ hU0]
    have h1 : diagonal (fun i => 1 - a i) * U0 = 0 := by
      ext i j
      rw [diagonal_mul, Matrix.zero_apply]
      by_cases ha : a i = 1
      · rw [ha]; ring
      · rw [hs i ha j, mul_zero]
    have h2 : ∑ i, (q i + (1 - a i) ^ 2 - μ * wgt a q H i) * cw U0 i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ N
      · rw [h0N i hi, mul_zero]
      · have := (he0 i hi).1
        simp only [he] at this
        rw [this, zero_mul]
    have h3 : U0ᵀ * diagonal (fun i => 1 - a i) * U0 = 0 := by rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
    rw [h2, h3]; simp
  obtain ⟨c, hc, hce⟩ : ∃ c > 0, ∀ i ∈ N, c ≤ e i := by
    by_cases h : N.Nonempty
    · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image N e h
      have ha : a i0 ≠ 1 := by simpa [hN] using hi0
      exact ⟨e i0, by simp only [he]; linarith [hμ i0 ha], hmin⟩
    · exact ⟨1, one_pos, fun i hi => absurd ⟨i, hi⟩ h⟩
  have hcont : Continuous fun U : Matrix d k ℝ => ∑ i ∈ N, cw U i := by
    simp only [cw_eq]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_id.matrix_elem i j).pow 2
  have h00 : ∑ i ∈ N, cw U0 i = 0 := Finset.sum_eq_zero h0N
  have hev : ∀ᶠ U in 𝓝 U0, ∑ i ∈ N, cw U i < c / 4 :=
    hcont.continuousAt.eventually_lt continuousAt_const (by rw [h00]; linarith)
  rw [IsLocalMinOn, IsMinFilter]
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with U hsmall hU
  replace hU : Uᵀ * U = 1 := hU
  rw [hval0, value_diag hW H μ hU]
  set s := ∑ i ∈ N, cw U i with hsdef
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => cw_nonneg U i
  have h1 : c * s ≤ ∑ i, e i * cw U i := by
    have : ∑ i, e i * cw U i = ∑ i ∈ N, e i * cw U i :=
      (Finset.sum_subset (Finset.subset_univ N) fun i _ hi => by rw [(he0 i hi).1, zero_mul]).symm
    rw [this, hsdef, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hce i hi) (cw_nonneg U i)
  have h2 : ∑ i, (1 - a i) * cw U i ≤ 2 * s := by
    have : ∑ i, (1 - a i) * cw U i = ∑ i ∈ N, (1 - a i) * cw U i :=
      (Finset.sum_subset (Finset.subset_univ N) fun i _ hi => by rw [(he0 i hi).2, zero_mul]).symm
    rw [this, hsdef, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (habs i).2 (cw_nonneg U i)
  have h3 : 0 ≤ ∑ i, (1 - a i) * cw U i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (habs i).1 (cw_nonneg U i)
  have h4 := sq_entries_le (d' := fun i => 1 - a i) (fun i => (habs i).1) U
  have h5 : (∑ i, (1 - a i) * cw U i) ^ 2 ≤ (2 * s) ^ 2 := by
    exact pow_le_pow_left₀ h3 h2 2
  have h6 : (2 * s) ^ 2 ≤ c * s := by nlinarith
  show 0 ≤ ∑ i, e i * cw U i - _
  linarith

/-! ### The unsquared norm -/

/-- `N_H(U) = ∑_{h<H} |Uᵀ At^h Bt|_F`. -/
noncomputable def NH (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (U : Matrix d k ℝ) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.range H, Real.sqrt (trace ((Uᵀ * At ^ h * Bt) * (Uᵀ * At ^ h * Bt)ᵀ))

/-- **Theorem 5 (c).** If `W̃_H ≠ 0` and `μ > 0`, no action-blind latent with `K ≥ 1` is a local minimizer of
`L - μ N_H` on `{Uᵀ U = 1}`. -/
theorem thm5c [Nonempty k] (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (H : ℕ) (hW0 : Wt At Bt H ≠ 0) {μ : ℝ}
    (hμ : 0 < μ) {U0 : Matrix d k ℝ} (hU0 : U0ᵀ * U0 = 1) (hblind : ∀ h < H, U0ᵀ * At ^ h * Bt = 0) :
    ¬ IsLocalMinOn (fun U : Matrix d k ℝ => loss At Bt U - μ * NH At Bt U H) {U | Uᵀ * U = 1} U0 := by
  intro hmin
  obtain ⟨j0⟩ := ‹Nonempty k›
  -- a unit vector in the range of `W̃_H`
  obtain ⟨x, hx⟩ : ∃ x : d → ℝ, Wt At Bt H *ᵥ x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hW0
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa using this
  set y : d → ℝ := Wt At Bt H *ᵥ x with hy
  have hyy : 0 < y ⬝ᵥ y := lt_of_le_of_ne (dotProduct_self_star_nonneg y)
    (fun h => hx (dotProduct_self_eq_zero.mp h.symm))
  set v : d → ℝ := (Real.sqrt (y ⬝ᵥ y))⁻¹ • y with hv
  have hvv : v ⬝ᵥ v = 1 := by
    rw [hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hyy.le, inv_mul_cancel₀ hyy.ne']
  have hUW : U0ᵀ * Wt At Bt H = 0 := by
    unfold Wt
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun h hh => ?_
    have := hblind h (Finset.mem_range.mp hh)
    calc U0ᵀ * (At ^ h * (Bt * Btᵀ) * (At ^ h)ᵀ) = (U0ᵀ * At ^ h * Bt) * (Btᵀ * (At ^ h)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [this, Matrix.zero_mul]
  have hUv : U0ᵀ *ᵥ v = 0 := by
    rw [hv, mulVec_smul, hy, Matrix.mulVec_mulVec, hUW, zero_mulVec, smul_zero]
  have hvW : Wt At Bt H *ᵥ v ≠ 0 := by
    intro h
    have hsym : (Wt At Bt H)ᵀ = Wt At Bt H := by
      have := Wt_isHermitian At Bt H
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have h1 : y ⬝ᵥ v = 0 := by
      rw [hy, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsym, h, zero_dotProduct]
    rw [hv, dotProduct_smul, smul_eq_mul] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact (inv_ne_zero (Real.sqrt_ne_zero'.mpr hyy)) h2
    · exact hyy.ne' h2
  set u : d → ℝ := fun i => U0 i j0 with hu
  set e : k → ℝ := Pi.single j0 1 with he
  have hUe : U0 *ᵥ e = u := by
    ext i; simp [he, hu, Matrix.mulVec, dotProduct, Pi.single_apply]
  -- the rotated frame
  set Uc : ℝ → Matrix d k ℝ := fun t =>
    U0 + (Real.cos t - 1) • vecMulVec u e + Real.sin t • vecMulVec v e with hUc
  have hUc0 : Uc 0 = U0 := by simp [hUc]
  have horth : ∀ t, (Uc t)ᵀ * Uc t = 1 := by
    intro t
    have hUU : ∀ j l, ∑ i, U0 i j * U0 i l = (1 : Matrix k k ℝ) j l := by
      intro j l; rw [← hU0, Matrix.mul_apply]; rfl
    have hUvj : ∀ j, ∑ i, U0 i j * v i = 0 := fun j => by
      simpa [Matrix.mulVec, dotProduct] using congrFun hUv j
    have huu : ∑ i, u i * u i = 1 := by simpa [hu] using hUU j0 j0
    have huv : ∑ i, u i * v i = 0 := hUvj j0
    have hvv' : ∑ i, v i * v i = 1 := hvv
    ext j l
    have expand : ((Uc t)ᵀ * Uc t) j l = (∑ i, U0 i j * U0 i l) +
        (Real.cos t - 1) * e l * (∑ i, U0 i j * u i) + Real.sin t * e l * (∑ i, U0 i j * v i) +
        (Real.cos t - 1) * e j * (∑ i, U0 i l * u i) + Real.sin t * e j * (∑ i, U0 i l * v i) +
        e j * e l * ((Real.cos t - 1) ^ 2 * (∑ i, u i * u i) + Real.sin t ^ 2 * (∑ i, v i * v i) +
          2 * (Real.cos t - 1) * Real.sin t * (∑ i, u i * v i)) := by
      rw [Matrix.mul_apply]
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hUc, transpose_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      ring
    have hUuj : ∀ j, ∑ i, U0 i j * u i = e j := by
      intro j
      rw [show (∑ i, U0 i j * u i) = (1 : Matrix k k ℝ) j j0 from hUU j j0]
      simp [he, Matrix.one_apply, Pi.single_apply]
    rw [expand, hUU, hUvj, hUvj, hUuj, hUuj, huu, huv, hvv']
    have := Real.sin_sq_add_cos_sq t
    linear_combination (e j * e l) * this
  have hC : ∀ h < H, ∀ t, (Uc t)ᵀ * At ^ h * Bt = Real.sin t • (vecMulVec e v * (At ^ h * Bt)) := by
    intro h hh t
    have hb := hblind h hh
    rw [Matrix.mul_assoc] at hb ⊢
    have hu0 : vecMulVec e u * (At ^ h * Bt) = 0 := by
      have : vecMulVec e u = vecMulVec e e * U0ᵀ := by
        rw [← hUe, vecMulVec_eq Unit, vecMulVec_eq Unit, Matrix.mul_assoc, ← replicateRow_vecMul,
          vecMul_transpose]
      rw [this, Matrix.mul_assoc, hb, Matrix.mul_zero]
    simp only [hUc, transpose_add, transpose_smul, transpose_vecMulVec, Matrix.add_mul, Matrix.smul_mul, hb,
      hu0, smul_zero, add_zero, zero_add]
  set C : ℕ → Matrix k m ℝ := fun h => vecMulVec e v * (At ^ h * Bt) with hCdef
  set n := ∑ h ∈ Finset.range H, Real.sqrt (trace (C h * (C h)ᵀ)) with hn
  have hN : ∀ t, NH At Bt (Uc t) H = |Real.sin t| * n := by
    intro t
    rw [hn, NH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [hC h (Finset.mem_range.mp hh), transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
      smul_eq_mul, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]
  have hnpos : 0 < n := by
    obtain ⟨h, hh, hne⟩ : ∃ h ∈ Finset.range H, C h ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hvW
      unfold Wt
      rw [Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun h hh => ?_
      have h0 : v ᵥ* (At ^ h * Bt) = 0 := by
        funext i
        have := congrFun (congrFun (hcon h hh) j0) i
        rw [hCdef] at this
        simpa [vecMulVec_mul, vecMulVec_apply, he] using this
      have : (At ^ h * (Bt * Btᵀ) * (At ^ h)ᵀ) *ᵥ v = (At ^ h * Bt) *ᵥ (v ᵥ* (At ^ h * Bt)) := by
        rw [← mulVec_transpose, Matrix.mulVec_mulVec, transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [this, h0, mulVec_zero]
    refine Finset.sum_pos' (fun _ _ => Real.sqrt_nonneg _) ⟨h, hh, Real.sqrt_pos.mpr ?_⟩
    exact lt_of_le_of_ne (trace_mul_transpose_nonneg _) (fun h0 => hne (trace_mul_transpose_eq_zero h0.symm))
  -- the loss along the curve is differentiable
  set g : ℝ → ℝ := fun t => loss At Bt (Uc t) with hg
  have hUe' : ∀ i j, DifferentiableAt ℝ (fun t => Uc t i j) 0 := by
    intro i j
    simp only [hUc, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    fun_prop
  have hgd : DifferentiableAt ℝ g 0 := by
    have hM : ∀ i j, DifferentiableAt ℝ (fun t => Mm At (Uc t) i j) 0 := by
      intro i j
      simp only [Mm, Matrix.mul_apply, transpose_apply]
      exact DifferentiableAt.fun_sum fun l _ => (DifferentiableAt.fun_sum fun r _ =>
        (hUe' r i).mul_const _).mul (hUe' l j)
    have hG : ∀ i j, DifferentiableAt ℝ (fun t => Gm Bt (Uc t) i j) 0 := by
      intro i j
      simp only [Gm, Matrix.mul_apply, transpose_apply]
      exact DifferentiableAt.fun_sum fun l _ => (hUe' l i).mul_const _
    simp only [hg, loss, trace, diag_apply, Matrix.mul_apply (M := Mm At _), Matrix.mul_apply (M := Gm Bt _),
      transpose_apply]
    refine ((differentiableAt_const _).sub ?_).sub ?_
    · exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => (hM i j).mul (hM i j)
    · exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => (hG i j).mul (hG i j)
  have hsum : HasDerivAt (fun t => g t + g (-t)) 0 0 := by
    have h1 := hgd.hasDerivAt
    have h2 : HasDerivAt (fun t => g (-t)) (-(deriv g 0)) 0 := by
      have h1' : HasDerivAt g (deriv g 0) (-0) := by rw [neg_zero]; exact h1
      exact (h1'.comp 0 (hasDerivAt_neg 0)).congr_deriv (by ring)
    have := h1.add h2
    rwa [add_neg_cancel] at this
  have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  -- the two sided estimate
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), g 0 - μ * NH At Bt U0 H ≤ g t - μ * NH At Bt (Uc t) H := by
    have hc : ContinuousAt Uc 0 := by
      have : Continuous Uc := by
        refine continuous_matrix fun i j => ?_
        simp only [hUc, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
        fun_prop
      exact this.continuousAt
    have ht : Tendsto Uc (𝓝 0) (𝓝[{U | Uᵀ * U = 1}] U0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall horth⟩
      rw [← hUc0]; exact hc
    have := ht.eventually (show ∀ᶠ U in 𝓝[{U | Uᵀ * U = 1}] U0, loss At Bt U0 - μ * NH At Bt U0 H ≤
      loss At Bt U - μ * NH At Bt U H from hmin)
    simpa only [hg, hUc0] using this
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), g 0 - μ * NH At Bt U0 H ≤ g (-t) - μ * NH At Bt (Uc (-t)) H := by
    have : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact this.eventually hev
  have h0 : NH At Bt U0 H = 0 := by rw [← hUc0, hN]; simp
  have ho1 := hsum.isLittleO
  have ho2 := hsin.isLittleO
  have hfin : ∀ᶠ t in 𝓝 (0 : ℝ), t = 0 := by
    have hμn : 0 < μ * n := mul_pos hμ hnpos
    filter_upwards [hev, hev', ho1.def (half_pos hμn), ho2.def (show (0 : ℝ) < 1 / 2 by norm_num)]
      with t h1 h2 h3 h4
    simp only [sub_zero, smul_eq_mul, mul_zero, neg_zero, Real.sin_zero, mul_one, Real.norm_eq_abs] at h3 h4
    rw [h0, hN] at h1 h2
    rw [Real.sin_neg, abs_neg] at h2
    have h5 : |t| / 2 ≤ |Real.sin t| := by
      have := abs_sub_abs_le_abs_sub t (Real.sin t)
      rw [abs_sub_comm] at this
      linarith
    have h6 := (le_abs_self _).trans h3
    by_contra ht
    have htpos : 0 < |t| := abs_pos.mpr ht
    nlinarith [mul_le_mul_of_nonneg_left h5 hμn.le, mul_pos hμn htpos]
  have : ∀ᶠ t in 𝓝[≠] (0 : ℝ), False := by
    filter_upwards [nhdsWithin_le_nhds hfin, self_mem_nhdsWithin] with t h1 h2
    exact h2 h1
  exact this.exists.elim fun _ h => h

/-! ### Theorem 3 (c): prediction loss plus inverse dynamics, one latent coordinate -/

/-- The objective `L + λ L_inv` of a one-dimensional latent. -/
noncomputable def Jinv (a : d → ℝ) (Bt : Matrix d m ℝ) (lam : ℝ) (U : Matrix d (Fin 1) ℝ) : ℝ :=
  loss (diagonal a) Bt U + lam * invLoss (Mm (diagonal a) U) (Gm Bt U)

/-- The same objective as a function of the weights `cᵢ` of the modes, with `M = ∑ αᵢ cᵢ` and
`|G|² = ∑ bᵢ² cᵢ` (and `|G|²/0 = 0`). -/
noncomputable def Phi (a q : d → ℝ) (n lam : ℝ) (c : d → ℝ) : ℝ :=
  (1 - (∑ i, a i * c i) ^ 2 - ∑ i, bsq a q i * c i) +
    lam * (n - (∑ i, bsq a q i * c i) / (1 - (∑ i, a i * c i) ^ 2))

/-- The cost of a single mode: the smaller of the cost at full scale and the limiting cost on a static latent. -/
noncomputable def modeCost (a q : d → ℝ) (lam : ℝ) (i : d) : ℝ :=
  min (costFull (Real.sqrt (bsq a q i)) (q i) lam) (costStatic (a i) (Real.sqrt (bsq a q i)) (q i) lam)

lemma invLoss_zero_of_unit (M : Matrix (Fin 1) (Fin 1) ℝ) (h : M * Mᵀ = 1) :
    invLoss M (0 : Matrix (Fin 1) m ℝ) = Fintype.card m := by
  have h' : Mᵀ * M = 1 := mul_eq_one_comm.mp h
  have key : ∀ H₁ H₂ : Matrix m (Fin 1) ℝ, invErr M (0 : Matrix (Fin 1) m ℝ) H₁ H₂ =
      (Fintype.card m : ℝ) + trace ((H₁ + H₂ * M) * (H₁ + H₂ * M)ᵀ) := by
    intro H₁ H₂
    have e2 : trace (H₂ * M * H₁ᵀ) = trace (H₁ * Mᵀ * H₂ᵀ) := by
      rw [← trace_transpose]; simp [transpose_mul, Matrix.mul_assoc]
    have e3 : H₂ * M * (Mᵀ * H₂ᵀ) = H₂ * H₂ᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h, Matrix.one_mul]
    rw [invErr_eq_scalar]
    simp only [Matrix.mul_zero, trace_zero, mul_zero, sub_zero, transpose_add, transpose_mul, Matrix.add_mul,
      Matrix.mul_add, trace_add]
    rw [e3, e2, ← Matrix.mul_assoc H₁]
    ring
  have : IsLeast (Set.range fun p : Matrix m (Fin 1) ℝ × Matrix m (Fin 1) ℝ =>
      invErr M (0 : Matrix (Fin 1) m ℝ) p.1 p.2) (Fintype.card m : ℝ) := by
    refine ⟨⟨(0, 0), by simp [key]⟩, ?_⟩
    rintro _ ⟨⟨H₁, H₂⟩, rfl⟩
    simp only [key]
    linarith [trace_mul_transpose_nonneg (H₁ + H₂ * M)]
  exact this.csInf_eq

lemma resid_nonneg {a q : d → ℝ} (hq : ∀ i, 0 ≤ q i) {c : d → ℝ} (hc : c ∈ stdSimplex ℝ d) :
    0 ≤ 1 - (∑ i, a i * c i) ^ 2 - ∑ i, bsq a q i * c i := by
  obtain ⟨h0, h1⟩ := hc
  have cs : (∑ i, a i * c i) ^ 2 ≤ (∑ i, a i ^ 2 * c i) * ∑ i, c i :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ => mul_nonneg (sq_nonneg _) (h0 i))
      (fun i _ => h0 i) (fun i _ => le_of_eq (by ring))
  rw [h1, mul_one] at cs
  have e : ∑ i, bsq a q i * c i = 1 - (∑ i, a i ^ 2 * c i) - ∑ i, q i * c i := by
    rw [← h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold bsq; ring
  have : 0 ≤ ∑ i, q i * c i := Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (h0 i)
  linarith

lemma cw_mem_simplex {U : Matrix d (Fin 1) ℝ} (hU : Uᵀ * U = 1) : cw U ∈ stdSimplex ℝ d :=
  ⟨cw_nonneg U, by rw [sum_cw hU]; simp⟩

lemma Jinv_eq {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (hq : ∀ i, 0 ≤ q i) (lam : ℝ)
    {U : Matrix d (Fin 1) ℝ} (hU : Uᵀ * U = 1) :
    Jinv a Bt lam U = Phi a q (Fintype.card m) lam (cw U) ∧
      trace (Gm Bt U * (Gm Bt U)ᵀ) = ∑ i, bsq a q i * cw U i := by
  set M := Mm (diagonal a) U with hMdef
  set G := Gm Bt U with hGdef
  set x := ∑ i, a i * cw U i with hx
  set g := ∑ i, bsq a q i * cw U i with hg
  have hM00 : M 0 0 = x := by
    have := trace_diag_frame U a
    rw [trace_fin_one] at this
    exact this
  have hG : trace (G * Gᵀ) = g := by
    have : G * Gᵀ = Uᵀ * (Bt * Btᵀ) * U := by
      simp only [hGdef, Gm, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [this, gram_diag hW, trace_diag_frame]
  have hMM : M * Mᵀ = x ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, hM00, sq]
  have hloss : loss (diagonal a) Bt U = 1 - x ^ 2 - g := by
    unfold loss
    rw [← hMdef, ← hGdef, hG, hMM, trace_smul, trace_one]
    simp
  have hres : 0 ≤ 1 - x ^ 2 - g := resid_nonneg hq (cw_mem_simplex hU)
  have hg0 : 0 ≤ g := hG ▸ trace_mul_transpose_nonneg G
  have hC : 1 - M * Mᵀ = (1 - x ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rw [hMM, sub_smul, one_smul]
  have hinv : invLoss M G = Fintype.card m - g / (1 - x ^ 2) := by
    by_cases hv : 1 - x ^ 2 = 0
    · have hg' : g = 0 := by linarith
      have hG0 : G = 0 := trace_mul_transpose_eq_zero (by rw [hG, hg'])
      have h1 : M * Mᵀ = 1 := by rw [hMM, show x ^ 2 = 1 by linarith, one_smul]
      rw [hG0, invLoss_zero_of_unit M h1, hv]; simp
    · have hQ : (diagonal q).PosSemidef := posSemidef_diagonal_iff.mpr hq
      have hdet : IsUnit (1 - M * Mᵀ).det := by
        rw [hC]; simpa using isUnit_iff_ne_zero.mpr hv
      rw [hMdef, hGdef, inv_loss hW hQ hU (hMdef ▸ hdet), ← hMdef, ← hGdef, hC]
      have hi : ((1 - x ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 - x ^ 2)⁻¹ • 1 := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hv, one_smul]
      rw [hi, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul, trace_mul_comm, hG, smul_eq_mul,
        inv_mul_eq_div]
  refine ⟨?_, hG⟩
  unfold Jinv Phi
  rw [hloss, ← hMdef, ← hGdef, hinv]

/-- The frame with the given weights. -/
noncomputable def sqrtFrame (c : d → ℝ) : Matrix d (Fin 1) ℝ := Matrix.of fun i _ => Real.sqrt (c i)

lemma sqrtFrame_spec {c : d → ℝ} (hc : c ∈ stdSimplex ℝ d) :
    (sqrtFrame c)ᵀ * sqrtFrame c = 1 ∧ cw (sqrtFrame c) = c := by
  obtain ⟨h0, h1⟩ := hc
  constructor
  · ext j l
    fin_cases j; fin_cases l
    simp [sqrtFrame, Matrix.mul_apply, Real.mul_self_sqrt (h0 _), h1]
  · funext i
    rw [cw_eq]
    simp [sqrtFrame, Real.sq_sqrt (h0 i)]

/-- The values of the objective over unit latents are the values of `Phi` over the simplex of mode weights. -/
theorem thm3c_simplex {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (hq : ∀ i, 0 ≤ q i) (lam : ℝ) :
    Jinv a Bt lam '' {U | Uᵀ * U = 1} = Phi a q (Fintype.card m) lam '' stdSimplex ℝ d := by
  ext y
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨cw U, cw_mem_simplex hU, (Jinv_eq hW hq lam hU).1.symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h1, h2⟩ := sqrtFrame_spec hc
    exact ⟨sqrtFrame c, h1, by rw [(Jinv_eq hW hq lam h1).1, h2]⟩

lemma sum_mul_single (f : d → ℝ) (i : d) (t : ℝ) : ∑ j, f j * (Pi.single i t : d → ℝ) j = f i * t := by
  simp [Pi.single_apply]

lemma single_mem (i : d) : (Pi.single i 1 : d → ℝ) ∈ stdSimplex ℝ d := single_mem_stdSimplex ℝ i

/-- The mixture of a static mode `s` and a mode `i` with weight `t` on the latter. -/
def mixw (s i : d) (t : ℝ) : d → ℝ := Pi.single s (1 - t) + Pi.single i t

lemma sum_mul_mixw (f : d → ℝ) (s i : d) (t : ℝ) : ∑ j, f j * mixw s i t j = f s * (1 - t) + f i * t := by
  simp only [mixw, Pi.add_apply, mul_add, Finset.sum_add_distrib, sum_mul_single]

lemma mixw_mem (s i : d) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : mixw s i t ∈ stdSimplex ℝ d := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [mixw, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  · have := sum_mul_mixw (fun _ => (1 : ℝ)) s i t
    simp only [one_mul] at this
    rw [this]; ring

lemma full_value {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (n lam : ℝ) (i : d) :
    Phi a q n lam (Pi.single i 1) = lam * (n - 1) + costFull (Real.sqrt (bsq a q i)) (q i) lam := by
  unfold Phi costFull
  rw [sum_mul_single, sum_mul_single, mul_one, mul_one, Real.sq_sqrt (bsq_nonneg hW i)]
  have : 1 - a i ^ 2 = bsq a q i + q i := by unfold bsq; ring
  rw [this]; ring

/-- For a mode with `α ≠ 1` the limiting cost on a static latent is approached by the mixtures with a static mode,
with action response `t bᵢ²`. -/
lemma static_value_tendsto {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (hq : ∀ i, 0 ≤ q i) (n lam : ℝ) {s i : d}
    (hs : a s = 1) (hi : a i ≠ 1) :
    Tendsto (fun t => Phi a q n lam (mixw s i t)) (𝓝[>] 0)
      (𝓝 (lam * (n - 1) + costStatic (a i) (Real.sqrt (bsq a q i)) (q i) lam)) := by
  set δ := 1 - a i with hδ
  set b2 := bsq a q i with hb2
  have hδ0 : δ ≠ 0 := by rw [hδ]; exact sub_ne_zero.mpr (Ne.symm hi)
  have hbs : bsq a q s = 0 := (static_mode_value hW hq hs 0).2.1
  have hval : ∀ t : ℝ, t ≠ 0 → Phi a q n lam (mixw s i t) =
      t * (δ * (2 - t * δ) - b2) + lam * (n - b2 / (δ * (2 - t * δ))) := by
    intro t ht
    unfold Phi
    rw [sum_mul_mixw, sum_mul_mixw, hs, hbs, ← hb2]
    have e1 : 1 - (1 * (1 - t) + a i * t) ^ 2 = t * (δ * (2 - t * δ)) := by rw [hδ]; ring
    rw [e1, zero_mul, zero_add, mul_comm b2 t, mul_div_mul_left _ _ ht]
    ring
  have hlim : Tendsto (fun t : ℝ => t * (δ * (2 - t * δ) - b2) + lam * (n - b2 / (δ * (2 - t * δ)))) (𝓝 0)
      (𝓝 (0 * (δ * (2 - 0 * δ) - b2) + lam * (n - b2 / (δ * (2 - 0 * δ))))) := by
    have hc : ContinuousAt (fun t : ℝ => δ * (2 - t * δ)) 0 := by fun_prop
    refine Tendsto.add (tendsto_id.mul (hc.tendsto.sub tendsto_const_nhds))
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div hc.tendsto ?_)))
    simpa using hδ0
  have e : lam * (n - 1) + costStatic (a i) (Real.sqrt b2) (q i) lam =
      0 * (δ * (2 - 0 * δ) - b2) + lam * (n - b2 / (δ * (2 - 0 * δ))) := by
    unfold costStatic
    have : b2 + q i + (1 - a i) ^ 2 = δ * 2 := by rw [hb2, hδ]; unfold bsq; ring
    rw [Real.sq_sqrt (bsq_nonneg hW i), this, ← hb2]
    ring
  rw [e]
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hval t (ne_of_gt ht)).symm

/-- The static limit of a mode is approached by unit latents whose action response tends to `0`. -/
theorem thm3c_static_limit {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (hq : ∀ i, 0 ≤ q i) (lam : ℝ) {s i : d}
    (hs : a s = 1) (hi : a i ≠ 1) :
    ∃ U : ℝ → Matrix d (Fin 1) ℝ, (∀ t ∈ Set.Ioc (0 : ℝ) 1, (U t)ᵀ * U t = 1) ∧
      Tendsto (fun t => trace (Gm Bt (U t) * (Gm Bt (U t))ᵀ)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => Jinv a Bt lam (U t)) (𝓝[>] 0)
        (𝓝 (lam * (Fintype.card m - 1) + costStatic (a i) (Real.sqrt (bsq a q i)) (q i) lam)) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hspec : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (sqrtFrame (mixw s i t))ᵀ * sqrtFrame (mixw s i t) = 1 ∧
      cw (sqrtFrame (mixw s i t)) = mixw s i t := fun t ht => sqrtFrame_spec (mixw_mem s i ht.1.le ht.2)
  refine ⟨fun t => sqrtFrame (mixw s i t), fun t ht => (hspec t ht).1, ?_, ?_⟩
  · have hbs : bsq a q s = 0 := (static_mode_value hW hq hs 0).2.1
    have h0 : Tendsto (fun t : ℝ => bsq a q i * t) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => bsq a q i * t) (𝓝 0) (𝓝 (bsq a q i * 0)) := tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [hev] with t ht
    rw [(Jinv_eq hW hq lam (hspec t ht).1).2, (hspec t ht).2, sum_mul_mixw, hbs, zero_mul, zero_add]
  · refine (static_value_tendsto hW hq _ lam hs hi).congr' ?_
    filter_upwards [hev] with t ht
    rw [(Jinv_eq hW hq lam (hspec t ht).1).1, (hspec t ht).2]

/-- Every lower bound of the objective is at most `λ(m-1)` plus the cost of each single mode. -/
lemma lower_le_modeCost {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (hq : ∀ i, 0 ≤ q i) (n lam : ℝ) {s : d}
    (hs : a s = 1) {x : ℝ} (hx : x ∈ lowerBounds (Phi a q n lam '' stdSimplex ℝ d)) (i : d) :
    x ≤ lam * (n - 1) + modeCost a q lam i := by
  have hfull : x ≤ lam * (n - 1) + costFull (Real.sqrt (bsq a q i)) (q i) lam := by
    rw [← full_value hW]; exact hx ⟨_, single_mem i, rfl⟩
  unfold modeCost
  rw [← min_add_add_left]
  refine le_min hfull ?_
  by_cases hi : a i = 1
  · obtain ⟨h1, h2, -⟩ := static_mode_value hW hq hi 0
    have : costStatic (a i) (Real.sqrt (bsq a q i)) (q i) lam = costFull (Real.sqrt (bsq a q i)) (q i) lam := by
      unfold costStatic costFull
      rw [h1, h2]; simp
    rwa [this]
  · refine ge_of_tendsto (static_value_tendsto hW hq n lam hs hi) ?_
    filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
    exact hx ⟨_, mixw_mem s i ht.1.le ht.2, rfl⟩

/-- If `H` has derivative `H'` on `[0,1]`, `H 0 = 0`, `H' 0 = 2κ` and `H'` is quasi-concave, then every `h` below
both `2κδ` and `H` satisfies `∑ cᵢ h(δᵢ) ≤ H(∑ cᵢ δᵢ)`. -/
lemma mix_le_of_quasiconcave {H H' : ℝ → ℝ} {κ : ℝ} (hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (H' x) x)
    (h0 : H 0 = 0) (h0' : H' 0 = 2 * κ)
    (hqc : ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 1 → min (H' x) (H' z) ≤ H' y)
    {c δ h : d → ℝ} (hc : c ∈ stdSimplex ℝ d) (hδ : ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1) (h1 : ∀ i, h i ≤ 2 * κ * δ i)
    (h2 : ∀ i, h i ≤ H (δ i)) (hD : 0 < ∑ i, c i * δ i) : ∑ i, c i * h i ≤ H (∑ i, c i * δ i) := by
  obtain ⟨c0, c1⟩ := hc
  set D := ∑ i, c i * δ i with hDdef
  have hD1 : D ≤ 1 := by
    rw [← c1]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (c0 i) (hδ i).2
  have hDm : D ∈ Set.Icc (0 : ℝ) 1 := ⟨hD.le, hD1⟩
  by_cases hcase : 2 * κ * D ≤ H D
  · refine le_trans ?_ hcase
    rw [hDdef, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      calc c i * h i ≤ c i * (2 * κ * δ i) := mul_le_mul_of_nonneg_left (h1 i) (c0 i)
        _ = 2 * κ * (c i * δ i) := by ring
  push_neg at hcase
  have hslope : H' D < H' 0 := by
    have hcont : ContinuousOn H (Set.Icc 0 D) := fun x hx =>
      (hd x ⟨hx.1, hx.2.trans hD1⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope H H' hD hcont
      (fun x hx => hd x ⟨hx.1.le, hx.2.le.trans hD1⟩)
    rw [h0, sub_zero, sub_zero] at he
    have hlt : H' ξ < H' 0 := by rw [he, h0', div_lt_iff₀ hD]; exact hcase
    have := hqc 0 ξ D le_rfl hξ.1.le hξ.2.le hD1
    rcases min_le_iff.mp this with h | h
    · exact absurd h (not_le.mpr hlt)
    · exact lt_of_le_of_lt h hlt
  have tangent : ∀ x ∈ Set.Icc (0 : ℝ) 1, H x ≤ H D + H' D * (x - D) := by
    set ψ : ℝ → ℝ := fun x => H x - H' D * x with hψ
    have hψd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (H' x - H' D) x := by
      intro x hx
      exact ((hd x hx).sub ((hasDerivAt_id x).const_mul (H' D))).congr_deriv (by ring)
    have hcont : ∀ s : Set ℝ, s ⊆ Set.Icc 0 1 → ContinuousOn ψ s := fun s hs x hx =>
      (hψd x (hs hx)).continuousAt.continuousWithinAt
    have hsub1 : Set.Icc 0 D ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc le_rfl hD1
    have hsub2 : Set.Icc D 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hD.le le_rfl
    have mono : MonotoneOn ψ (Set.Icc 0 D) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => H' x - H' D) (convex_Icc _ _)
        (hcont _ hsub1) (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hψd x (hsub1 ⟨hx.1.le, hx.2.le⟩)).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have := hqc 0 x D le_rfl hx.1.le hx.2.le hD1
        rw [min_eq_right hslope.le] at this
        linarith
    have anti : AntitoneOn ψ (Set.Icc D 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => H' x - H' D) (convex_Icc _ _)
        (hcont _ hsub2) (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (hψd x (hsub2 ⟨hx.1.le, hx.2.le⟩)).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have := hqc 0 D x le_rfl hD.le hx.1.le hx.2.le
        rcases min_le_iff.mp this with h | h
        · exact absurd h (not_le.mpr hslope)
        · linarith
    intro x hx
    have : ψ x ≤ ψ D := by
      rcases le_total x D with h | h
      · exact mono ⟨hx.1, h⟩ ⟨hD.le, le_rfl⟩ h
      · exact anti ⟨le_rfl, hD1⟩ ⟨h, hx.2⟩ h
    simp only [hψ] at this
    linarith
  calc ∑ i, c i * h i ≤ ∑ i, c i * (H D + H' D * (δ i - D)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((h2 i).trans (tangent _ (hδ i))) (c0 i)
    _ = H D := by
        have e : ∀ i, c i * (H D + H' D * (δ i - D)) = (H D - H' D * D) * c i + H' D * (c i * δ i) :=
          fun i => by ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [c1, ← hDdef]; ring

/-- The bound on the action response of a mixture: with `v(δ) = δ(2-δ)` and `H(δ) = v(v+κλ)/(v+λ)`, weights of
modes with `h ≤ min(2κδ, H(δ))` satisfy `∑ cᵢ hᵢ ≤ H(∑ cᵢ δᵢ)`. -/
lemma mix_le {κ lam : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hlam : 0 < lam) {c δ h : d → ℝ} (hc : c ∈ stdSimplex ℝ d)
    (hδ : ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1) (h1 : ∀ i, h i ≤ 2 * κ * δ i)
    (h2 : ∀ i, h i ≤ δ i * (2 - δ i) * (δ i * (2 - δ i) + κ * lam) / (δ i * (2 - δ i) + lam))
    (hD : 0 < ∑ i, c i * δ i) :
    ∑ i, c i * h i ≤ (∑ i, c i * δ i) * (2 - ∑ i, c i * δ i) *
      ((∑ i, c i * δ i) * (2 - ∑ i, c i * δ i) + κ * lam) / ((∑ i, c i * δ i) * (2 - ∑ i, c i * δ i) + lam) := by
  set m0 := (1 - κ) * lam with hm0
  have hm00 : 0 ≤ m0 := mul_nonneg (by linarith) hlam.le
  set w : ℝ → ℝ := fun x => x * (2 - x) + lam with hw
  have hwpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < w x := by
    intro x hx
    have : 0 ≤ x * (2 - x) := mul_nonneg hx.1 (by linarith [hx.2])
    simp only [hw]; linarith
  have hwmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → w x ≤ w y := by
    intro x y _ hxy hy
    have : 0 ≤ (y - x) * (2 - x - y) := mul_nonneg (by linarith) (by linarith)
    simp only [hw]; nlinarith
  set H : ℝ → ℝ := fun x => x * (2 - x) - m0 * (x * (2 - x)) / w x with hH
  set H' : ℝ → ℝ := fun x => 2 * (1 - x) * (1 - m0 * lam / w x ^ 2) with hH'
  have hHeq : ∀ x ∈ Set.Icc (0 : ℝ) 1, H x = x * (2 - x) * (x * (2 - x) + κ * lam) / (x * (2 - x) + lam) := by
    intro x hx
    have h0 := (hwpos x hx).ne'
    simp only [hw] at h0
    simp only [hH, hw, hm0]
    field_simp
    ring
  have hwd : ∀ x : ℝ, HasDerivAt w (2 * (1 - x)) x := by
    intro x
    have := ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 2)).add_const lam
    exact this.congr_deriv (by simp only [id]; ring)
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (H' x) x := by
    intro x hx
    have h0 := (hwpos x hx).ne'
    have hv : HasDerivAt (fun x : ℝ => x * (2 - x)) (2 * (1 - x)) x :=
      ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 2)).congr_deriv (by simp only [id]; ring)
    have := hv.sub ((hv.const_mul m0).div (hwd x) h0)
    refine this.congr_deriv ?_
    have e : x * (2 - x) = w x - lam := by simp only [hw]; ring
    simp only [hH', e]
    field_simp
    ring
  set G : ℝ → ℝ := fun x => -(w x) ^ 3 + m0 * lam * (4 * lam + 4 - 3 * w x) with hG
  have hd' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H' (2 * G x / w x ^ 3) x := by
    intro x hx
    have h0 := (hwpos x hx).ne'
    have ha : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) x :=
      (((hasDerivAt_id x).const_sub 1).const_mul 2).congr_deriv (by ring)
    have hb := ((hasDerivAt_const x (m0 * lam)).div ((hwd x).pow 2) (pow_ne_zero 2 h0)).const_sub 1
    refine (ha.mul hb).congr_deriv ?_
    have e : (1 - x) ^ 2 = 1 + lam - w x := by simp only [hw]; ring
    have e2 : 4 * lam + 4 - 3 * w x = w x + 4 * (1 - x) ^ 2 := by rw [e]; ring
    simp only [hG, e2, Pi.div_apply, Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hGanti : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → G y ≤ G x := by
    intro x y hx hxy hy
    have h3 := hwmono x y hx hxy hy
    have hp := (hwpos x ⟨hx, hxy.trans hy⟩).le
    have h4 := pow_le_pow_left₀ hp h3 3
    have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hm00 hlam.le)
    simp only [hG]; linarith
  have hsign : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → ∀ z ∈ Set.Ioo x y, z ∈ Set.Icc (0 : ℝ) 1 :=
    fun x y hx hy z hz => ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩
  have hcont : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → ContinuousOn H' (Set.Icc x y) := fun x y hx hy z hz =>
    (hd' z ⟨hx.trans hz.1, hz.2.trans hy⟩).continuousAt.continuousWithinAt
  have hqc : ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 1 → min (H' x) (H' z) ≤ H' y := by
    intro x y z hx hxy hyz hz
    rcases le_total 0 (G y) with hGy | hGy
    · have mono : MonotoneOn H' (Set.Icc x y) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 2 * G t / w t ^ 3) (convex_Icc _ _)
          (hcont x y hx (hyz.trans hz)) (fun t ht => ?_) (fun t ht => ?_)
        · rw [interior_Icc] at ht
          exact (hd' t (hsign x y hx (hyz.trans hz) t ht)).hasDerivWithinAt
        · rw [interior_Icc] at ht
          have htm := hsign x y hx (hyz.trans hz) t ht
          have : 0 ≤ G t := hGy.trans (hGanti t y htm.1 ht.2.le (hyz.trans hz))
          exact div_nonneg (by linarith) (pow_nonneg (hwpos t htm).le 3)
      exact (min_le_left _ _).trans (mono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy)
    · have hy0 : 0 ≤ y := hx.trans hxy
      have anti : AntitoneOn H' (Set.Icc y z) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => 2 * G t / w t ^ 3) (convex_Icc _ _)
          (hcont y z hy0 hz) (fun t ht => ?_) (fun t ht => ?_)
        · rw [interior_Icc] at ht
          exact (hd' t (hsign y z hy0 hz t ht)).hasDerivWithinAt
        · rw [interior_Icc] at ht
          have htm := hsign y z hy0 hz t ht
          have : G t ≤ 0 := (hGanti y t hy0 ht.1.le htm.2).trans hGy
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (hwpos t htm).le 3)
      exact (min_le_right _ _).trans (anti ⟨le_rfl, hyz⟩ ⟨hyz, le_rfl⟩ hyz)
  have hDm : ∑ i, c i * δ i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨hD.le, ?_⟩
    rw [← hc.2]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hc.1 i) (hδ i).2
  rw [← hHeq _ hDm]
  refine mix_le_of_quasiconcave (κ := κ) hd (by simp [hH]) ?_ hqc hc hδ h1
    (fun i => by rw [hHeq _ (hδ i)]; exact h2 i) hD
  have : w 0 = lam := by simp [hw]
  simp only [hH', this, hm0]
  field_simp
  ring

/-- **Theorem 3 (c), one latent coordinate.** For modes with `αᵢ ∈ [0, 1]`, at least one of them static, and
`λ ≥ 0`, the infimum of `L + λ L_inv` over unit latents is `λ(m-1)` plus the least single-mode cost: no mixture of
modes does better than the better of full scale and the static limit. -/
theorem thm3c {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (hq : ∀ i, 0 ≤ q i)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) {s : d} (hs : a s = 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGLB (Jinv a Bt lam '' {U | Uᵀ * U = 1})
      (lam * (Fintype.card m - 1) + Finset.univ.inf' ⟨s, Finset.mem_univ s⟩ (modeCost a q lam)) := by
  rw [thm3c_simplex hW hq]
  set n : ℝ := (Fintype.card m : ℝ) with hn
  set μ0 := Finset.univ.inf' ⟨s, Finset.mem_univ s⟩ (modeCost a q lam) with hμ0
  refine ⟨?_, fun x hx => ?_⟩
  swap
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' ⟨s, Finset.mem_univ s⟩ (modeCost a q lam)
    rw [hμ0, hi]
    exact lower_le_modeCost hW hq n lam hs hx i
  rintro _ ⟨c, hc, rfl⟩
  have hle : ∀ i, μ0 ≤ modeCost a q lam i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨hqs, hbs, -⟩ := static_mode_value hW hq hs 0
  have hμlam : μ0 ≤ lam := by
    refine (hle s).trans ((min_le_left _ _).trans (le_of_eq ?_))
    unfold costFull; rw [hqs, hbs]; simp
  set δ : d → ℝ := fun i => 1 - a i with hδdef
  have hδ : ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    have := ha i
    constructor <;> simp only [hδdef] <;> linarith [this.1, this.2]
  set D := ∑ i, c i * δ i with hD
  have hM : ∑ i, a i * c i = 1 - D := by
    rw [hD, ← hc.2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [hδdef]; ring
  set g := ∑ i, bsq a q i * c i with hg
  have hres := resid_nonneg (a := a) hq hc
  rw [← hg] at hres
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun i _ => mul_nonneg (bsq_nonneg hW i) (hc.1 i)
  have hv : 1 - (∑ i, a i * c i) ^ 2 = D * (2 - D) := by rw [hM]; ring
  have hPhi : Phi a q n lam c = D * (2 - D) - g + lam * (n - g / (D * (2 - D))) := by
    unfold Phi; rw [← hg, hv]
  rw [hv] at hres
  rw [hPhi]
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (hc.1 i) (hδ i).1
  have hD1 : D ≤ 1 := by
    rw [← hc.2]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hc.1 i) (hδ i).2
  rcases hlam.eq_or_lt with hl0 | hlpos
  · rw [← hl0] at hμlam ⊢
    linarith
  rcases hD0.eq_or_lt with hDz | hDpos
  · have : g = 0 := by rw [← hDz] at hres; linarith
    rw [← hDz, this]; simp only [zero_mul, sub_zero, div_zero, zero_add]; linarith
  have hμ00 : 0 ≤ μ0 := by
    rw [hμ0]
    refine Finset.le_inf' _ _ fun i _ => le_min ?_ ?_
    · unfold costFull
      rw [Real.sq_sqrt (bsq_nonneg hW i)]
      have : bsq a q i / (bsq a q i + q i) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [hq i]) (add_nonneg (bsq_nonneg hW i) (hq i))
      exact add_nonneg (hq i) (mul_nonneg hlam (by linarith))
    · unfold costStatic
      rw [Real.sq_sqrt (bsq_nonneg hW i)]
      have : bsq a q i / (bsq a q i + q i + (1 - a i) ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [hq i, sq_nonneg (1 - a i)])
          (add_nonneg (add_nonneg (bsq_nonneg hW i) (hq i)) (sq_nonneg _))
      exact mul_nonneg hlam (by linarith)
  set κ := 1 - μ0 / lam with hκ
  have hκ0 : 0 ≤ κ := by
    have : μ0 / lam ≤ 1 := (div_le_one hlpos).mpr hμlam
    linarith
  have hκ1 : κ ≤ 1 := by
    have : 0 ≤ μ0 / lam := div_nonneg hμ00 hlam
    linarith
  have hκl : κ * lam = lam - μ0 := by rw [hκ]; field_simp
  have hb : ∀ i, bsq a q i ≤ 2 * κ * δ i ∧
      bsq a q i ≤ δ i * (2 - δ i) * (δ i * (2 - δ i) + κ * lam) / (δ i * (2 - δ i) + lam) := by
    intro i
    have hb0 := bsq_nonneg hW i
    have hvi : δ i * (2 - δ i) = bsq a q i + q i := by simp only [hδdef]; unfold bsq; ring
    have h2δ : bsq a q i + q i + (1 - a i) ^ 2 = 2 * δ i := by simp only [hδdef]; unfold bsq; ring
    rcases (hδ i).1.eq_or_lt with hz | hz
    · have : bsq a q i = 0 := by
        have h1 := hvi
        rw [← hz, zero_mul] at h1
        linarith [hq i]
      rw [this, ← hz]; simp
    have hvpos : 0 < bsq a q i + q i := by
      rw [← hvi]; exact mul_pos hz (by linarith [(hδ i).2])
    have hfull : μ0 ≤ q i + lam * (1 - bsq a q i / (bsq a q i + q i)) := by
      refine (hle i).trans ((min_le_left _ _).trans (le_of_eq ?_))
      unfold costFull; rw [Real.sq_sqrt hb0]
    have hstat : μ0 ≤ lam * (1 - bsq a q i / (2 * δ i)) := by
      refine (hle i).trans ((min_le_right _ _).trans (le_of_eq ?_))
      unfold costStatic; rw [Real.sq_sqrt hb0, h2δ]
    constructor
    · have h1 : lam * (bsq a q i / (2 * δ i)) ≤ lam * κ := by
        rw [mul_comm lam κ, hκl]; linarith
      have h3 := le_of_mul_le_mul_left h1 hlpos
      rw [div_le_iff₀ (by linarith)] at h3
      linarith
    · rw [hvi, le_div_iff₀ (by linarith)]
      set v := bsq a q i + q i with hvdef
      have h1 : lam * bsq a q i / v ≤ v - bsq a q i + κ * lam := by
        have e : lam * (1 - bsq a q i / v) = lam - lam * bsq a q i / v := by ring
        have e2 : q i = v - bsq a q i := by rw [hvdef]; ring
        rw [e] at hfull
        linarith
      rw [div_le_iff₀ hvpos] at h1
      nlinarith
  have hmix := mix_le hκ0 hκ1 hlpos hc hδ (fun i => (hb i).1) (fun i => (hb i).2) hDpos
  have hgeq : ∑ i, c i * bsq a q i = g := by
    rw [hg]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← hD, hgeq] at hmix
  set v := D * (2 - D) with hvdef
  have hvpos : 0 < v := mul_pos hDpos (by linarith)
  rw [le_div_iff₀ (by linarith)] at hmix
  have key : v - g + lam * (n - g / v) - (lam * (n - 1) + μ0) =
      (v * (v + κ * lam) - g * (v + lam)) / v := by
    rw [hκl]; field_simp; ring
  have : 0 ≤ (v * (v + κ * lam) - g * (v + lam)) / v := div_nonneg (by linarith) hvpos.le
  linarith

/-! ### Theorem 3 (c): general modes, reduction to two modes -/

lemma two_point (f δ : d → ℝ) :
    ∀ c ∈ stdSimplex ℝ d, ∃ c' ∈ stdSimplex ℝ d, (Finset.univ.filter fun i => c' i ≠ 0).card ≤ 2 ∧
      ∑ i, δ i * c' i = ∑ i, δ i * c i ∧ ∑ i, f i * c' i ≤ ∑ i, f i * c i := by
  intro c
  induction hN : (Finset.univ.filter fun i => c i ≠ 0).card using Nat.strong_induction_on generalizing c with
  | _ N ih =>
    intro hc
    by_cases h2 : N ≤ 2
    · exact ⟨c, hc, hN ▸ h2, rfl, le_rfl⟩
    obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ :=
      Finset.two_lt_card_iff.mp (show 2 < (Finset.univ.filter fun i => c i ≠ 0).card by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hl
    obtain ⟨z, hz1, hzδ, hzne, hzs⟩ : ∃ z : d → ℝ, ∑ t, z t = 0 ∧ ∑ t, δ t * z t = 0 ∧ z ≠ 0 ∧
        ∀ t, z t ≠ 0 → c t ≠ 0 := by
      have mk : ∀ α β γ : ℝ, α + β + γ = 0 → δ i * α + δ j * β + δ l * γ = 0 → (α ≠ 0 ∨ β ≠ 0) →
          ∃ z : d → ℝ, ∑ t, z t = 0 ∧ ∑ t, δ t * z t = 0 ∧ z ≠ 0 ∧ ∀ t, z t ≠ 0 → c t ≠ 0 := by
        intro α β γ h1 h3 hne
        refine ⟨Pi.single i α + Pi.single j β + Pi.single l γ, ?_, ?_, ?_, ?_⟩
        · simpa [Finset.sum_add_distrib] using h1
        · simpa [mul_add, Finset.sum_add_distrib, sum_mul_single] using h3
        · intro h0
          rcases hne with h | h
          · have := congrFun h0 i
            simp [hij, hil] at this
            exact h this
          · have := congrFun h0 j
            simp [Ne.symm hij, hjl] at this
            exact h this
        · intro t ht
          by_cases h1' : t = i
          · rw [h1']; exact hi
          by_cases h2' : t = j
          · rw [h2']; exact hj
          by_cases h3' : t = l
          · rw [h3']; exact hl
          exact absurd (by simp [h1', h2', h3']) ht
      by_cases h : δ j - δ l = 0 ∧ δ l - δ i = 0
      · exact mk 1 (-1) 0 (by ring) (by linear_combination (-1 : ℝ) * h.1 + (-1 : ℝ) * h.2)
          (Or.inl one_ne_zero)
      · exact mk (δ j - δ l) (δ l - δ i) (δ i - δ j) (by ring) (by ring) (not_and_or.mp h)
    obtain ⟨y, hy1, hyδ, hyne, hys, hyf⟩ : ∃ y : d → ℝ, ∑ t, y t = 0 ∧ ∑ t, δ t * y t = 0 ∧ y ≠ 0 ∧
        (∀ t, y t ≠ 0 → c t ≠ 0) ∧ ∑ t, f t * y t ≤ 0 := by
      rcases le_total (∑ t, f t * z t) 0 with h | h
      · exact ⟨z, hz1, hzδ, hzne, hzs, h⟩
      · refine ⟨-z, by simp [hz1], by simp [hzδ], neg_ne_zero.mpr hzne, fun t ht => hzs t (by simpa using ht), ?_⟩
        simpa using h
    have hneg : (Finset.univ.filter fun t => y t < 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have hnn : ∀ t ∈ Finset.univ, 0 ≤ y t := fun t ht => not_lt.mp (h ht)
      exact hyne (funext fun t => (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hy1 t (Finset.mem_univ t))
    obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun t => c t / -y t) hneg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    set τ := c p / -y p with hτ
    have hτ0 : 0 ≤ τ := div_nonneg (hc.1 p) (by linarith)
    set c2 : d → ℝ := fun t => c t + τ * y t with hc2
    have hsum : ∀ w : d → ℝ, ∑ t, w t * c2 t = (∑ t, w t * c t) + τ * ∑ t, w t * y t := by
      intro w
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by simp only [hc2]; ring
    have hc2m : c2 ∈ stdSimplex ℝ d := by
      refine ⟨fun t => ?_, ?_⟩
      · rcases lt_or_ge (y t) 0 with h | h
        · have := hmin t (by simpa using h)
          rw [le_div_iff₀ (by linarith)] at this
          simp only [hc2]; linarith
        · exact add_nonneg (hc.1 t) (mul_nonneg hτ0 h)
      · have := hsum (fun _ => 1)
        simp only [one_mul] at this
        rw [this, hc.2, hy1, mul_zero, add_zero]
    have hp0 : c2 p = 0 := by
      have h0 : y p ≠ 0 := hp.ne
      simp only [hc2, hτ]
      rw [div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self h0, mul_one, add_neg_cancel]
    have hlt : (Finset.univ.filter fun t => c2 t ≠ 0).card < N := by
      rw [← hN]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun t ht => ?_).mpr ⟨p, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        intro h0
        have hy0 : y t = 0 := by
          by_contra hy'
          exact hys t hy' h0
        exact ht (by simp [hc2, h0, hy0])
      · simpa using hys p hp.ne
      · simpa using hp0
    obtain ⟨c', hc', hcard, hd', hf'⟩ := ih _ hlt c2 rfl hc2m
    refine ⟨c', hc', hcard, ?_, ?_⟩
    · rw [hd', hsum δ, hyδ, mul_zero, add_zero]
    · refine hf'.trans ?_
      rw [hsum f]
      linarith [mul_nonpos_of_nonneg_of_nonpos hτ0 hyf]

/-- For arbitrary modes, every unit latent is matched or beaten by one that carries at most two modes. -/
theorem thm3c_two_modes {a q : d → ℝ} {Bt : Matrix d m ℝ}
    (hW : diagonal a * (diagonal a)ᵀ + Bt * Btᵀ + diagonal q = 1) (hq : ∀ i, 0 ≤ q i) (lam : ℝ)
    {U : Matrix d (Fin 1) ℝ} (hU : Uᵀ * U = 1) :
    ∃ U' : Matrix d (Fin 1) ℝ, U'ᵀ * U' = 1 ∧ (Finset.univ.filter fun i => cw U' i ≠ 0).card ≤ 2 ∧
      Jinv a Bt lam U' ≤ Jinv a Bt lam U := by
  set c := cw U with hcdef
  have hc : c ∈ stdSimplex ℝ d := cw_mem_simplex hU
  set n : ℝ := (Fintype.card m : ℝ) with hn
  suffices h : ∃ c' ∈ stdSimplex ℝ d, (Finset.univ.filter fun i => c' i ≠ 0).card ≤ 2 ∧
      Phi a q n lam c' ≤ Phi a q n lam c by
    obtain ⟨c', hc', hcard, hle⟩ := h
    obtain ⟨h1, h2⟩ := sqrtFrame_spec hc'
    refine ⟨sqrtFrame c', h1, by rw [h2]; exact hcard, ?_⟩
    rw [(Jinv_eq hW hq lam h1).1, (Jinv_eq hW hq lam hU).1, h2]
    exact hle
  set x := ∑ i, a i * c i with hx
  set g := ∑ i, bsq a q i * c i with hg
  have hres := resid_nonneg (a := a) hq hc
  rw [← hx, ← hg] at hres
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun i _ => mul_nonneg (bsq_nonneg hW i) (hc.1 i)
  by_cases hv : 1 - x ^ 2 = 0
  · have hg' : g = 0 := by linarith
    have ha2 : ∀ i, a i ^ 2 ≤ 1 := fun i => by
      have h1 := bsq_nonneg hW i
      unfold bsq at h1
      linarith [hq i]
    have cs : x ^ 2 ≤ (∑ i, a i ^ 2 * c i) * ∑ i, c i :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ => mul_nonneg (sq_nonneg _) (hc.1 i))
        (fun i _ => hc.1 i) (fun i _ => le_of_eq (by ring))
    rw [hc.2, mul_one] at cs
    have hz : ∑ i, (1 - a i ^ 2) * c i = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [ha2 i]) (hc.1 i))
      have : ∑ i, (1 - a i ^ 2) * c i = (∑ i, c i) - ∑ i, a i ^ 2 * c i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hc.2] at this
      linarith
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h
      push_neg at h
      have := hc.2
      simp [h] at this
    have hai : a i ^ 2 = 1 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (by linarith [ha2 i]) (hc.1 i))).mp hz i
        (Finset.mem_univ i)
      have := (mul_eq_zero.mp this).resolve_right hi
      linarith
    have hbi : bsq a q i = 0 := by
      refine le_antisymm ?_ (bsq_nonneg hW i)
      unfold bsq; linarith [hq i]
    refine ⟨Pi.single i 1, single_mem i, ?_, le_of_eq ?_⟩
    · refine le_trans (Finset.card_le_card (t := {i}) fun t ht => ?_) (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.single_apply] at ht
      by_contra h
      rw [Finset.mem_singleton] at h
      exact ht (if_neg h)
    · unfold Phi
      rw [sum_mul_single, sum_mul_single, ← hx, ← hg, mul_one, mul_one, hai, hbi, hg', hv]
      simp
  · have hvpos : 0 < 1 - x ^ 2 := lt_of_le_of_ne (le_trans hg0 (by linarith)) (Ne.symm hv)
    set f : d → ℝ := fun i => (a i ^ 2 + q i) - lam * bsq a q i / (1 - x ^ 2) with hf
    have hPhi : ∀ c' ∈ stdSimplex ℝ d, ∑ i, a i * c' i = x →
        Phi a q n lam c' = (∑ i, f i * c' i) - x ^ 2 + lam * n := by
      intro c' hc' hx'
      have e : ∑ i, f i * c' i =
          1 - (∑ i, bsq a q i * c' i) - lam * (∑ i, bsq a q i * c' i) / (1 - x ^ 2) := by
        have e1 : ∀ i, f i * c' i = c' i - bsq a q i * c' i - lam * (bsq a q i * c' i) / (1 - x ^ 2) :=
          fun i => by simp only [hf]; unfold bsq; ring
        simp only [e1, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        rw [hc'.2]
      unfold Phi
      rw [hx', e]; ring
    obtain ⟨c', hc', hcard, hd', hf'⟩ := two_point f a c hc
    refine ⟨c', hc', hcard, ?_⟩
    rw [hPhi c' hc' (hd'.trans hx.symm), hPhi c hc hx.symm]
    linarith

/-! ### Non-vacuity -/

/-- A diagonal world with prescribed `α` and `q`: the action matrix is `diag(bᵢ)`. -/
lemma diag_world (a q : d → ℝ) (h : ∀ i, 0 ≤ bsq a q i) :
    diagonal a * (diagonal a)ᵀ + diagonal (fun i => Real.sqrt (bsq a q i)) *
      (diagonal (fun i => Real.sqrt (bsq a q i)))ᵀ + diagonal q = 1 := by
  rw [diagonal_transpose, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add,
    diagonal_add, ← diagonal_one]
  refine congrArg diagonal (funext fun i => ?_)
  rw [Real.mul_self_sqrt (h i)]; unfold bsq; ring

lemma sortedVals_mono {n : ℕ} (f : Fin n → ℝ) (hf : Monotone f) : sortedVals f = List.ofFn f := by
  have h1 : (Finset.univ : Finset (Fin n)).val.map f = ((List.ofFn f : List ℝ) : Multiset ℝ) := by
    rw [Fin.univ_val_map]
  rw [sortedVals, h1, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hf.sortedLE_ofFn.pairwise

lemma mono_pair {x y : ℝ} (h : x ≤ y) : Monotone ![x, y] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact h | exact absurd hij (by decide)

lemma sorted_pair {x y : ℝ} (h : x ≤ y) : sortedVals ![x, y] = [x, y] := by
  rw [sortedVals_mono _ (mono_pair h)]; simp [List.ofFn_succ]

lemma exU_orth : exUᵀ * exU = 1 := response_zero_nonvacuous.2.2.1

/-- **Non-vacuity of `decoupled_minimizers`.** For `α = (1, 0)`, `q = (0, 3/4)`, `K = 1` there is a gap, the
minimum is `0`, and the latent on the second mode has the larger loss `3/4`. -/
theorem decoupled_minimizers_nonvacuous :
    (diagonal ![(1 : ℝ), 0] * (diagonal ![(1 : ℝ), 0])ᵀ + exB * exBᵀ + diagonal ![(0 : ℝ), 3 / 4] = 1) ∧
    GapAt (sortedVals ![(0 : ℝ), 3 / 4]) (Fintype.card (Fin 1)) ∧
    ((sortedVals ![(0 : ℝ), 3 / 4]).take (Fintype.card (Fin 1))).sum = 0 ∧
    loss (diagonal ![(1 : ℝ), 0]) exB (incl (fun _ : Fin 1 => (1 : Fin 2))) = 3 / 4 := by
  have h : sortedVals ![(0 : ℝ), 3 / 4] = [0, 3 / 4] := sorted_pair (by norm_num)
  refine ⟨?_, ?_, ?_, decoupled_min_nonvacuous.2.1⟩
  · exact decoupled_min_nonvacuous.1
  · rw [h]; intro _ _; simp
  · rw [h]; simp

lemma eig_pair (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.IsHermitian) {t : ℝ} (ht : 0 < t) (htr : S.trace = t)
    (hdet : S.det = 0) : eigSorted S hS = [0, t] := by
  obtain ⟨e, hm, hl⟩ := exists_sorted_enum hS.eigenvalues
  have h1 : S.trace = ∑ i, hS.eigenvalues (e i) := by
    rw [Equiv.sum_comp e hS.eigenvalues]; simpa using hS.trace_eq_sum_eigenvalues
  have h2 : S.det = ∏ i, hS.eigenvalues (e i) := by
    rw [Equiv.prod_comp e hS.eigenvalues]; simpa using hS.det_eq_prod_eigenvalues
  have key : ∀ (n : ℕ) (g : Fin n → ℝ), n = 2 → Monotone g → ∑ i, g i = t → ∏ i, g i = 0 →
      List.ofFn g = [0, t] := by
    intro n g hn hg hs hp
    subst hn
    rw [Fin.sum_univ_two] at hs
    rw [Fin.prod_univ_two] at hp
    have h01 : g 0 ≤ g 1 := hg (by decide)
    have g0 : g 0 = 0 := by
      rcases mul_eq_zero.mp hp with h | h
      · exact h
      · linarith
    have g1 : g 1 = t := by linarith
    simp [List.ofFn_succ, g0, g1]
  rw [eigSorted_eq, hl]
  exact key _ _ (by simp) hm (h1.symm.trans htr) (h2.symm.trans hdet)

/-- **Non-vacuity of `T_max_iff` and of the equality cases of the trace.** In the world `exA, exB` with `H = 2`
and `K = 1` both gaps hold, and the static latent does not maximize `T_H`. -/
theorem T_max_iff_nonvacuous :
    Fintype.card (Fin 1) ≤ Fintype.card (Fin 2) ∧
    GapTop (eigSorted (Wt exA exB 2) (Wt_isHermitian _ _ 2)) (Fintype.card (Fin 1)) ∧
    GapAt (eigSorted (Wt exA exB 2) (Wt_isHermitian _ _ 2)) (Fintype.card (Fin 1)) ∧
    exUᵀ * exU = 1 ∧ ¬ (∀ V : Matrix (Fin 2) (Fin 1) ℝ, Vᵀ * V = 1 → TH exA exB V 2 ≤ TH exA exB exU 2) := by
  have h : eigSorted (Wt exA exB 2) (Wt_isHermitian _ _ 2) = [0, 1 / 4] := by
    refine eig_pair _ _ (by norm_num) ?_ ?_
    · rw [Wt_ex]; simp [Matrix.trace_fin_two]
    · rw [Wt_ex]; simp [Matrix.det_fin_two]
  refine ⟨by simp, ?_, ?_, exU_orth, fun hmax => ?_⟩
  · rw [h]; intro _ _; simp
  · rw [h]; intro _ _; simp
  · have h1 : (!![(0 : ℝ); 1])ᵀ * (!![(0 : ℝ); 1]) = 1 := loss_zero_iff_nonvacuous.2.2.2.2.2.2.1
    have := hmax _ h1
    rw [cov_action_nonvacuous.2.1, cov_action_nonvacuous.2.2.2.1] at this
    norm_num at this

/-- **Non-vacuity of `thm4d` and `mode_beats_static`.** For `α = (0, 1)`, `q = (3/4, 0)`, `H = 1`, `μ = 4` the
values `q - μ w` are `(-1/4, 0)`, with a gap, and the mode with action beats the static one. -/
theorem thm4d_nonvacuous :
    let a : Fin 2 → ℝ := ![0, 1]
    let q : Fin 2 → ℝ := ![3 / 4, 0]
    (diagonal a * (diagonal a)ᵀ + diagonal (fun i => Real.sqrt (bsq a q i)) *
      (diagonal (fun i => Real.sqrt (bsq a q i)))ᵀ + diagonal q = 1) ∧
    0 < bsq a q 0 ∧ GapAt (sortedVals (fun i => q i - 4 * wgt a q 1 i)) (Fintype.card (Fin 1)) ∧
    ((sortedVals (fun i => q i - 4 * wgt a q 1 i)).take (Fintype.card (Fin 1))).sum = -(1 / 4) := by
  intro a q
  have hf : (fun i => q i - 4 * wgt a q 1 i) = ![-(1 / 4), 0] := by
    funext i; fin_cases i <;> simp [a, q, wgt, bsq]; norm_num
  have h : sortedVals (fun i => q i - 4 * wgt a q 1 i) = [-(1 / 4), 0] := by
    rw [hf]; exact sorted_pair (by norm_num)
  refine ⟨diag_world a q (fun i => by fin_cases i <;> simp [a, q, bsq]; norm_num), by simp [a, q, bsq]; norm_num,
    ?_, ?_⟩
  · rw [h]; intro _ _; simp
  · rw [h]; simp

/-- **Non-vacuity of `thm5b_local_min`.** For `α = (1, 0)`, `q = (0, 3/4)`, `H = 1`, `μ = 5` the static latent
satisfies the hypotheses, so it is a local minimizer, but the latent on the second mode has a smaller value. -/
theorem thm5b_nonvacuous :
    let a : Fin 2 → ℝ := ![1, 0]
    let q : Fin 2 → ℝ := ![0, 3 / 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i => Real.sqrt (bsq a q i))
    (diagonal a * (diagonal a)ᵀ + B * Bᵀ + diagonal q = 1) ∧ (∀ i, 0 ≤ q i) ∧
    (∀ j, a j ≠ 1 → 5 * wgt a q 1 j < q j + (1 - a j) ^ 2) ∧ exUᵀ * exU = 1 ∧
    (∀ i, a i ≠ 1 → ∀ j, exU i j = 0) ∧
    loss (diagonal a) B (incl (fun _ : Fin 1 => (1 : Fin 2))) -
        5 * TH (diagonal a) B (incl (fun _ : Fin 1 => (1 : Fin 2))) 1 <
      loss (diagonal a) B exU - 5 * TH (diagonal a) B exU 1 := by
  intro a q B
  have hW : diagonal a * (diagonal a)ᵀ + B * Bᵀ + diagonal q = 1 :=
    diag_world a q (fun i => by fin_cases i <;> simp [a, q, bsq]; norm_num)
  have hstat : ∀ i, a i ≠ 1 → ∀ j, exU i j = 0 := by
    intro i hi j
    fin_cases i
    · exact absurd rfl hi
    · fin_cases j; simp [exU]
  refine ⟨hW, fun i => by fin_cases i <;> simp [q]; norm_num, fun j hj => ?_, exU_orth, hstat, ?_⟩
  · fin_cases j
    · exact absurd rfl hj
    · simp [a, q, wgt, bsq]; norm_num
  · have hinc : (incl (fun _ : Fin 1 => (1 : Fin 2)))ᵀ * incl (fun _ : Fin 1 => (1 : Fin 2)) = 1 :=
      incl_orth (fun _ _ _ => Subsingleton.elim _ _)
    have e0 : exU = incl (fun _ : Fin 1 => (0 : Fin 2)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [exU, incl]
    rw [value_diag hW 1 5 hinc, value_diag hW 1 5 exU_orth]
    have z : diagonal (fun i => 1 - a i) * exU = 0 := by
      ext i j
      rw [diagonal_mul, Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;> simp [a, exU]
    rw [Matrix.mul_assoc exUᵀ, z]
    simp only [Matrix.mul_zero, Matrix.zero_mul, trace_zero, sub_zero]
    rw [e0]
    simp [incl, cw, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_one, a, q, wgt, bsq]
    norm_num

/-- **Non-vacuity of `thm5c`.** In the world `exA, exB` with `H = 2` the static latent is action-blind and
`W̃_H ≠ 0`. -/
theorem thm5c_nonvacuous :
    Wt exA exB 2 ≠ 0 ∧ exUᵀ * exU = 1 ∧ (∀ h < 2, exUᵀ * exA ^ h * exB = 0) ∧
    ¬ IsLocalMinOn (fun U : Matrix (Fin 2) (Fin 1) ℝ => loss exA exB U - 1 * NH exA exB U 2) {U | Uᵀ * U = 1} exU := by
  have h0 := W_le_one_nonvacuous.2.2.2.2.1
  have hb : ∀ h < 2, exUᵀ * exA ^ h * exB = 0 := by
    intro h hh
    interval_cases h <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [exU, exA, exB, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨h0, exU_orth, hb, thm5c _ _ _ h0 one_pos exU_orth hb⟩

/-- **Non-vacuity of `thm3c`.** For `α = (1, 1/2)`, `q = (0, 1/2)`, `λ = 1` (so `m = 2`) the infimum is `7/4`,
below the value `2` of the static latent. -/
theorem thm3c_nonvacuous :
    let a : Fin 2 → ℝ := ![1, 1 / 2]
    let q : Fin 2 → ℝ := ![0, 1 / 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i => Real.sqrt (bsq a q i))
    IsGLB (Jinv a B 1 '' {U : Matrix (Fin 2) (Fin 1) ℝ | Uᵀ * U = 1}) (7 / 4) := by
  intro a q B
  have hb : ∀ i, 0 ≤ bsq a q i := fun i => by fin_cases i <;> simp [a, q, bsq]; norm_num
  have := thm3c (diag_world a q hb) (fun i => by fin_cases i <;> simp [q])
    (fun i => by fin_cases i <;> simp [a] <;> norm_num) (s := 0) (by simp [a]) (lam := 1) zero_le_one
  have c0 : modeCost a q 1 0 = 1 := by
    have : bsq a q 0 = 0 := by simp [a, q, bsq]
    have hq0 : q 0 = 0 := by simp [q]
    have ha0 : a 0 = 1 := by simp [a]
    simp [modeCost, costFull, costStatic, this, hq0, ha0]
  have c1 : modeCost a q 1 1 = 3 / 4 := by
    have h1 : bsq a q 1 = 1 / 4 := by simp [a, q, bsq]; norm_num
    have hq1 : q 1 = 1 / 2 := by simp [q]
    have ha1 : a 1 = 1 / 2 := by simp [a]
    unfold modeCost costFull costStatic
    rw [Real.sq_sqrt (hb 1), h1, hq1, ha1]
    norm_num
  have hi : Finset.univ.inf' ⟨(0 : Fin 2), Finset.mem_univ _⟩ (modeCost a q 1) = 3 / 4 := by
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans c1.le) (Finset.le_inf' _ _ fun i _ => ?_)
    fin_cases i
    · show (3 / 4 : ℝ) ≤ modeCost a q 1 0
      rw [c0]; norm_num
    · show (3 / 4 : ℝ) ≤ modeCost a q 1 1
      rw [c1]
  rw [hi] at this
  have e : (1 : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1) + 3 / 4 = 7 / 4 := by simp; norm_num
  rwa [e] at this

/-- **The single-mode formula fails for negative `α`.** With one static mode and the modes `α = -3/5, q = 1/5`
and `α = -24/25, q = 1/20`, at `λ = 1/2` a latent carrying the two non-static modes lies strictly below
`λ(m-1)` plus every single-mode cost. -/
theorem thm3c_mixture_beats :
    let a : Fin 3 → ℝ := ![1, -(3 / 5), -(24 / 25)]
    let q : Fin 3 → ℝ := ![0, 1 / 5, 1 / 20]
    let B : Matrix (Fin 3) (Fin 3) ℝ := diagonal (fun i => Real.sqrt (bsq a q i))
    (diagonal a * (diagonal a)ᵀ + B * Bᵀ + diagonal q = 1) ∧ (∀ i, 0 ≤ q i) ∧ (∀ i, |a i| ≤ 1) ∧ a 0 = 1 ∧
    ∃ U : Matrix (Fin 3) (Fin 1) ℝ, Uᵀ * U = 1 ∧ ∀ i, Jinv a B (1 / 2) U <
      (1 / 2) * ((Fintype.card (Fin 3) : ℝ) - 1) + modeCost a q (1 / 2) i := by
  intro a q B
  have b0 : bsq a q 0 = 0 := by simp [a, q, bsq]
  have b1 : bsq a q 1 = 11 / 25 := by simp [a, q, bsq]; norm_num
  have b2 : bsq a q 2 = 71 / 2500 := by simp [a, q, bsq]; norm_num
  have hb : ∀ i, 0 ≤ bsq a q i := fun i => by
    fin_cases i
    · exact b0.ge
    · exact le_of_le_of_eq (by norm_num : (0 : ℝ) ≤ 11 / 25) b1.symm
    · exact le_of_le_of_eq (by norm_num : (0 : ℝ) ≤ 71 / 2500) b2.symm
  have hW := diag_world a q hb
  have hq : ∀ i, 0 ≤ q i := fun i => by fin_cases i <;> simp [q]
  refine ⟨hW, hq, fun i => by fin_cases i <;> simp [a, abs_le] <;> norm_num, by simp [a], ?_⟩
  set c : Fin 3 → ℝ := ![0, 25 / 169, 144 / 169] with hc
  have hcm : c ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => by fin_cases i <;> simp [hc] <;> norm_num, ?_⟩
    simp [hc, Fin.sum_univ_three]; norm_num
  obtain ⟨h1, h2⟩ := sqrtFrame_spec hcm
  refine ⟨sqrtFrame c, h1, fun i => ?_⟩
  rw [(Jinv_eq hW hq (1 / 2) h1).1, h2]
  have a0 : a 0 = 1 := by simp [a]
  have a1 : a 1 = -(3 / 5) := by simp [a]
  have a2 : a 2 = -(24 / 25) := by simp [a]
  have q0 : q 0 = 0 := by simp [q]
  have q1 : q 1 = 1 / 5 := by simp [q]
  have q2 : q 2 = 1 / 20 := by simp [q]
  have c0' : c 0 = 0 := by simp [hc]
  have c1' : c 1 = 25 / 169 := by simp [hc]
  have c2' : c 2 = 144 / 169 := by simp [hc]
  have hm : (35625 / 100000 : ℝ) ≤ modeCost a q (1 / 2) i := by
    unfold modeCost costFull costStatic
    rw [Real.sq_sqrt (hb i)]
    fin_cases i
    · simp only [Fin.zero_eta, b0, q0, a0]; norm_num
    · simp only [Fin.mk_one, b1, q1, a1]; norm_num
    · simp only [Fin.reduceFinMk, b2, q2, a2]; norm_num
  have hP : Phi a q (Fintype.card (Fin 3)) (1 / 2) c < (1 / 2) * ((Fintype.card (Fin 3) : ℝ) - 1) + 35625 / 100000 := by
    unfold Phi
    simp only [Fin.sum_univ_three, Fintype.card_fin, a0, a1, a2, b0, b1, b2, c0', c1', c2']
    norm_num
  linarith

end LewmLinear
