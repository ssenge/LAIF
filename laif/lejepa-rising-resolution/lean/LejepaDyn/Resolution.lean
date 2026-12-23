import LejepaDyn.Spectra

/-!
# Smaller images: when the optimum of linear LeJEPA is unchanged

* `smaller_images`: the comparison of the two minima, from `gap_bounds` and `gap_pos_iff`.
* `gap_zero_all_weights`: if the smaller images keep the `K` smallest costs, the minima agree at every weight.
* `smaller_images_nonvacuous`: the hypotheses can be met, with and without a rise of the smallest cost.
-/

open MeasureTheory Finset Set Real Filter Topology ProbabilityTheory SigregDim

namespace LejepaDyn

variable {K d m : ℕ} {ν : Measure (Fin K → ℝ)} {h : ℝ → ℝ} {C0 μ : ℝ}

/-- The number of features learned at the spectrum `lam`. -/
noncomputable def active (lam : Fin K → ℝ) : ℕ := (Finset.univ.filter fun k => lam k ≠ 0).card

/-- In a decreasing nonnegative spectrum the active entries come first. -/
lemma active_iff {lam : Fin K → ℝ} (ha : Antitone lam) (h0 : ∀ k, 0 ≤ lam k) (i : Fin K) :
    0 < lam i ↔ (i : ℕ) < active lam := by
  constructor
  · intro hi
    have : Finset.Iic i ⊆ Finset.univ.filter fun k => lam k ≠ 0 := fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (lt_of_lt_of_le hi (ha (Finset.mem_Iic.1 hk))).ne'
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    exact this
  · intro hi
    by_contra hn
    have z : lam i = 0 := le_antisymm (not_lt.1 hn) (h0 i)
    have : (Finset.univ.filter fun k => lam k ≠ 0) ⊆ Finset.Iio i := fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_Iio]
      by_contra hki
      exact hk (le_antisymm (z ▸ ha (not_lt.1 hki)) (h0 k))
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    exact absurd hi (not_lt.2 this)

lemma active_perm (lam : Fin K → ℝ) (τ : Equiv.Perm (Fin K)) : active (lam ∘ τ) = active lam := by
  unfold active
  refine Finset.card_bij (fun k _ => τ k) (fun k hk => by simpa using hk) (fun a _ b _ e => τ.injective e)
    fun k hk => ⟨τ.symm k, by simpa using hk, by simp⟩

lemma objective_sub (c c' lam : Fin K → ℝ) :
    objective ν h c' μ lam = objective ν h c μ lam + ∑ k, (c' k - c k) * lam k := by
  unfold objective
  simp only [sub_mul, Finset.sum_sub_distrib]; ring

section Compare

variable {c c' lam lam' : Fin K → ℝ}

/-- The minimum cannot fall, and rises by at most `Σ (c'ₖ - cₖ) λₖ` for every minimizer `λ`. -/
theorem gap_bounds (hcc : ∀ k, c k ≤ c' k) (hl : IsMinimizer ν h c μ lam) (hl' : IsMinimizer ν h c' μ lam') :
    0 ≤ objective ν h c' μ lam' - objective ν h c μ lam ∧
      objective ν h c' μ lam' - objective ν h c μ lam ≤ ∑ k, (c' k - c k) * lam k := by
  have h1 := hl.2 lam' hl'.1
  have h2 := hl'.2 lam hl.1
  have h3 : 0 ≤ ∑ k, (c' k - c k) * lam' k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sub_nonneg.2 (hcc k)) (hl'.1 k)
  rw [objective_sub c c' lam] at h2
  constructor
  · rw [objective_sub c c' lam']; linarith
  · linarith

/-- **When smaller images lose.** Let `r` be the smallest number of active entries of a minimizer for the costs
`c`. The minimum rises exactly if one of the first `r` costs rises. -/
theorem gap_pos_iff (hrot : RotInv K ν) (hc : Continuous h) (hcm : Monotone c) (hcm' : Monotone c')
    (hcc : ∀ k, c k ≤ c' k) (hl : IsMinimizer ν h c μ lam) (hl' : IsMinimizer ν h c' μ lam') {r : ℕ}
    (hr : ∃ l, IsMinimizer ν h c μ l ∧ active l = r) (hr' : ∀ l, IsMinimizer ν h c μ l → r ≤ active l) :
    objective ν h c μ lam < objective ν h c' μ lam' ↔ ∃ i : Fin K, (i : ℕ) < r ∧ c i < c' i := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    obtain ⟨l, hml, hal⟩ := hr
    obtain ⟨τ, anti, hmin⟩ := exists_antitone_minimizer hrot hc hcm hml
    have hz : ∑ k, (c' k - c k) * (l ∘ τ) k = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : (k : ℕ) < r
      · rw [le_antisymm (hno k hk) (hcc k), sub_self, zero_mul]
      · have : ¬ 0 < (l ∘ τ) k := by
          rw [active_iff anti hmin.1, active_perm, hal]; exact hk
        rw [le_antisymm (not_lt.1 this) (hmin.1 k), mul_zero]
    have h1 := (gap_bounds hcc hmin hl').2
    have h2 := hmin.2 lam hl.1
    rw [hz] at h1
    linarith
  · rintro ⟨i, hir, hi⟩
    obtain ⟨τ, anti, hmin'⟩ := exists_antitone_minimizer hrot hc hcm' hl'
    refine lt_of_le_of_ne (by linarith [(gap_bounds hcc hl hl').1]) fun heq => ?_
    have e1 : objective ν h c' μ (lam' ∘ τ) = objective ν h c' μ lam' :=
      le_antisymm (hmin'.2 _ hl'.1) (hl'.2 _ hmin'.1)
    have e2 := objective_sub (ν := ν) (h := h) (μ := μ) c c' (lam' ∘ τ)
    have nn : ∀ k ∈ Finset.univ, 0 ≤ (c' k - c k) * (lam' ∘ τ) k := fun k _ =>
      mul_nonneg (sub_nonneg.2 (hcc k)) (hmin'.1 k)
    have h3 := hl.2 _ hmin'.1
    have s0 := Finset.sum_nonneg nn
    have hm : IsMinimizer ν h c μ (lam' ∘ τ) := ⟨hmin'.1, fun l hl0 => by linarith [hl.2 l hl0]⟩
    have sz : ∑ k, (c' k - c k) * (lam' ∘ τ) k = 0 := by linarith
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg nn).1 sz i (Finset.mem_univ i)
    have hpos : 0 < (lam' ∘ τ) i := (active_iff anti hmin'.1 i).2 (lt_of_lt_of_le hir (hr' _ hm))
    exact (mul_pos (sub_pos.2 hi) hpos).ne' hi0

end Compare

/-- **Smaller images and linear LeJEPA.** `Σ = R R`, views `P x`, `P x'` with `P Σ Pᵀ = R' R'`, costs `γ`, `γ'` in
increasing order. For minimizers `W` of the loss and `V` of the loss on smaller images: `γₖ ≤ γ'ₖ`; the
minimum cannot fall and rises by at most `Σ (γ'ₖ - γₖ) λₖ` for every minimizer `λ` of the reduced objective; and
it rises exactly if one of the first `r` costs rises, `r` the least number of active features of such a `λ`. -/
theorem smaller_images (hrot : RotInv K ν) (hK : 0 < K) (hs : Slice h C0)
    (hμ : 0 ≤ μ) {P : Matrix (Fin m) (Fin d) ℝ} {Δ R Ri : Fin d → Fin d → ℝ} {R' Ri' : Fin m → Fin m → ℝ}
    (hR : Root R Ri) (hR' : Root R' Ri') (hP : SmallRoot P R R') (hKm : K ≤ m) (hmd : m ≤ d)
    (hG : (Matrix.of (gam Ri Δ)).PosDef) (hG' : (Matrix.of (gam Ri' (small P Δ))).PosDef)
    {W : Fin K → Fin d → ℝ} {V : Fin K → Fin m → ℝ} (hW : IsGlobalMin ν h μ Δ R W)
    (hV : IsGlobalMin ν h μ (small P Δ) R' V) :
    let c := low (hKm.trans hmd) (costs hG.isHermitian)
    let c' := low hKm (costs hG'.isHermitian)
    (∀ k, c k ≤ c' k) ∧ loss ν h μ Δ R W ≤ loss ν h μ (small P Δ) R' V ∧
      (∀ lam, IsMinimizer ν h c μ lam →
        loss ν h μ (small P Δ) R' V - loss ν h μ Δ R W ≤ ∑ k, (c' k - c k) * lam k) ∧
      ∀ r : ℕ, (∃ l, IsMinimizer ν h c μ l ∧ active l = r) → (∀ l, IsMinimizer ν h c μ l → r ≤ active l) →
        (loss ν h μ Δ R W < loss ν h μ (small P Δ) R' V ↔ ∃ i : Fin K, (i : ℕ) < r ∧ c i < c' i) := by
  intro c c'
  obtain ⟨u, hu⟩ := exists_eig hG
  obtain ⟨u', hu'⟩ := exists_eig hG'
  have hcc : ∀ k, c k ≤ c' k := fun k =>
    cost_le_cost hR hR' hP hG.isHermitian hG'.isHermitian hmd (Fin.castLE hKm k)
  obtain ⟨-, ⟨lam, hl⟩, hval⟩ := loss_eq_objective hrot hK hs hμ hR hu (hKm.trans hmd)
  obtain ⟨-, ⟨lam', hl'⟩, hval'⟩ := loss_eq_objective hrot hK hs hμ hR' hu' hKm
  have mc : Monotone c := fun i j hij => hu.mono (by rw [Fin.le_def]; exact hij)
  have mc' : Monotone c' := fun i j hij => hu'.mono (by rw [Fin.le_def]; exact hij)
  refine ⟨hcc, ?_, fun l hml => ?_, fun r h1 h2 => ?_⟩
  · rw [hval W lam hW hl, hval' V lam' hV hl']
    linarith [(gap_bounds hcc hl hl').1]
  · rw [hval W l hW hml, hval' V lam' hV hl']
    exact (gap_bounds hcc hml hl').2
  · rw [hval W lam hW hl, hval' V lam' hV hl']
    exact gap_pos_iff hrot hs.cont mc mc' hcc hl hl' h1 h2

/-- **Kept costs, every weight.** If the smaller images keep the `K` smallest costs, the two minima agree for every
weight `μ ≥ 0`. -/
theorem gap_zero_all_weights (hrot : RotInv K ν) (hK : 0 < K) (hs : Slice h C0)
    {P : Matrix (Fin m) (Fin d) ℝ} {Δ R Ri : Fin d → Fin d → ℝ} {R' Ri' : Fin m → Fin m → ℝ}
    (hR : Root R Ri) (hR' : Root R' Ri') (hKm : K ≤ m) (hmd : m ≤ d)
    (hG : (Matrix.of (gam Ri Δ)).PosDef) (hG' : (Matrix.of (gam Ri' (small P Δ))).PosDef)
    (heq : low (hKm.trans hmd) (costs hG.isHermitian) = low hKm (costs hG'.isHermitian))
    {μ : ℝ} (hμ : 0 ≤ μ) {W : Fin K → Fin d → ℝ} {V : Fin K → Fin m → ℝ} (hW : IsGlobalMin ν h μ Δ R W)
    (hV : IsGlobalMin ν h μ (small P Δ) R' V) : loss ν h μ (small P Δ) R' V = loss ν h μ Δ R W := by
  obtain ⟨u, hu⟩ := exists_eig hG
  obtain ⟨u', hu'⟩ := exists_eig hG'
  obtain ⟨-, ⟨lam, hl⟩, hval⟩ := loss_eq_objective hrot hK hs hμ hR hu (hKm.trans hmd)
  have hval' := (loss_eq_objective hrot hK hs hμ hR' hu' hKm).2.2
  rw [hval W lam hW hl, hval' V lam hV (heq ▸ hl), heq]

/-! ## The hypotheses can be met, with and without a rise of the cost -/

/-- The slice function `exp (-x)` satisfies `Slice`. -/
lemma slice_exp : Slice (fun x => exp (-x)) 1 where
  cont := by fun_prop
  bd0 x hx := by rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (by linarith)

lemma root_idm (n : ℕ) : Root (idm n) (idm n) := by
  have one : Matrix.of (idm n) = 1 := by ext p q; simp [idm, Matrix.one_apply]
  exact ⟨fun p q => by simp [idm, eq_comm], fun p q => by simp [idm, eq_comm], by rw [one, Matrix.one_mul]⟩

/-- **Non-vacuity of `smaller_images` and `gap_zero_all_weights`.** Two features with costs 1 and 2, one
dimensional embedding, and smaller images that keep only feature `j`. For `j = 0` the smallest cost is kept, for
`j = 1` it rises from 1 to 2. All hypotheses hold, and both losses have global minimizers at every weight. -/
theorem smaller_images_nonvacuous (j : Fin 2) :
    ∃ (P : Matrix (Fin 1) (Fin 2) ℝ) (Δ : Fin 2 → Fin 2 → ℝ) (hG : (Matrix.of (gam (idm 2) Δ)).PosDef)
      (hG' : (Matrix.of (gam (idm 1) (small P Δ))).PosDef),
      Root (idm 2) (idm 2) ∧ Root (idm 1) (idm 1) ∧ SmallRoot P (idm 2) (idm 1) ∧
      costs hG.isHermitian 0 = 1 ∧ costs hG'.isHermitian 0 = (![1, 2] : Fin 2 → ℝ) j ∧
      ∀ μ : ℝ, 0 ≤ μ → (∃ W, IsGlobalMin (uniLaw 1) (fun x => exp (-x)) μ Δ (idm 2) W) ∧
        ∃ V, IsGlobalMin (uniLaw 1) (fun x => exp (-x)) μ (small P Δ) (idm 1) V := by
  have one : ∀ n, Matrix.of (idm n) = 1 := fun n => by ext p q; simp [idm, Matrix.one_apply]
  set P : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ q => if q = j then 1 else 0 with hP
  set Δ : Fin 2 → Fin 2 → ℝ := Matrix.of.symm (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) with hΔ
  have pos : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> simp
  have e : Matrix.of (gam (idm 2) Δ) = Matrix.diagonal (![1, 2] : Fin 2 → ℝ) := by simp [gam, one, hΔ]
  have e' : Matrix.of (gam (idm 1) (small P Δ)) = Matrix.diagonal fun _ => (![1, 2] : Fin 2 → ℝ) j := by
    have : Matrix.of (gam (idm 1) (small P Δ)) = P * Matrix.diagonal (![1, 2] : Fin 2 → ℝ) * P.transpose := by
      simp [gam, small, one, hΔ]
    rw [this]
    ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha; subst hb
    fin_cases j <;> simp [hP, Matrix.mul_apply, Matrix.diagonal_apply]
  have hG : (Matrix.of (gam (idm 2) Δ)).PosDef := by rw [e]; exact Matrix.posDef_diagonal_iff.2 pos
  have hG' : (Matrix.of (gam (idm 1) (small P Δ))).PosDef := by
    rw [e']; exact Matrix.posDef_diagonal_iff.2 fun _ => pos j
  have hrot := rotInv_uniLaw (K := 1) one_pos
  refine ⟨P, Δ, hG, hG', root_idm 2, root_idm 1, ?_, ?_, ?_, fun μ hμ => ⟨?_, ?_⟩⟩
  · unfold SmallRoot
    rw [one, one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha; subst hb
    fin_cases j <;> simp [hP, Matrix.mul_apply]
  · have h1 := (costs_sum hG.isHermitian).trans (congrArg Matrix.trace e)
    have h2 := (costs_prod hG.isHermitian).trans (congrArg Matrix.det e)
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.diagonal_apply] at h1 h2
    norm_num at h1 h2
    obtain ⟨u, hu⟩ := exists_eig hG
    have h3 : costs hG.isHermitian 0 ≤ costs hG.isHermitian 1 := hu.mono (by simp)
    nlinarith
  · have h1 := (costs_sum hG'.isHermitian).trans (congrArg Matrix.trace e')
    simpa [Matrix.trace] using h1
  · obtain ⟨u, hu⟩ := exists_eig hG
    exact (loss_eq_objective hrot one_pos slice_exp hμ (root_idm 2) hu one_le_two).1
  · obtain ⟨u, hu⟩ := exists_eig hG'
    exact (loss_eq_objective hrot one_pos slice_exp hμ (root_idm 1) hu le_rfl).1

end LejepaDyn
