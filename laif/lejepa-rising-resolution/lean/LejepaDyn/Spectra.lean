import LejepaDyn.SmallImages

/-!
# Spectra of the embedding covariance at the minimizers

* `reg_eq`, `cost_ge`: for an embedding covariance with decreasing spectrum `λ` the regularizer is `S_h(λ)` and the
  invariance term is at least `Σ γₖ λₖ`.
* `spectra_eq`: the spectra at the global minimizers of the loss are the decreasing minimizers of the reduced
  objective.
* `loss_eq_objective`: the minimum of the loss equals the minimum of the reduced objective; equal costs are allowed.
* `spectra_agree`: if smaller images keep the `K` smallest costs, the two losses have the same spectra.
-/

open MeasureTheory Finset Set Real Filter Topology ProbabilityTheory SigregDim

namespace LejepaDyn

variable {K d m : ℕ} {ν : Measure (Fin K → ℝ)} {h : ℝ → ℝ} {C0 μ : ℝ}

/-- `lam` is the spectrum of `M` in decreasing order. -/
def Spec (M : Matrix (Fin K) (Fin K) ℝ) (lam : Fin K → ℝ) : Prop :=
  Antitone lam ∧ ∃ Q : Matrix (Fin K) (Fin K) ℝ, Q * Q.transpose = 1 ∧ M = Q.transpose * Matrix.diagonal lam * Q

/-- The embedding covariance `W Σ Wᵀ`, `Σ = R R`. -/
noncomputable def embCov (R : Fin d → Fin d → ℝ) (W : Fin K → Fin d → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of W * (Matrix.of R * Matrix.of R) * (Matrix.of W).transpose

/-- Every symmetric matrix has a spectrum in this sense. -/
lemma exists_spec {M : Matrix (Fin K) (Fin K) ℝ} (hM : M.IsHermitian) : ∃ lam, Spec M lam := by
  set U : Matrix (Fin K) (Fin K) ℝ := (hM.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ) with hU
  set τ := Tuple.sort fun k => -hM.eigenvalues k
  have UtU : U.transpose * U = 1 := by
    have := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  have spec : M = U * Matrix.diagonal hM.eigenvalues * U.transpose := by
    have := hM.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using this
  refine ⟨hM.eigenvalues ∘ τ, fun i j hij => ?_, Matrix.of fun k l => U l (τ k), ?_, ?_⟩
  · have := Tuple.monotone_sort (fun k => -hM.eigenvalues k) hij
    simpa [τ] using this
  · ext i j
    have := Matrix.ext_iff.2 UtU (τ i) (τ j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, τ.injective.eq_iff] at this
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] using this
  · ext i j
    conv_lhs => rw [spec]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp]
    exact (Equiv.sum_comp τ fun k => U i k * hM.eigenvalues k * U j k).symm

/-! ## Two facts on finite sums -/

lemma weights_min (f c : Fin d → ℝ) (T : Finset (Fin d)) (hT : ∀ i ∈ T, ∀ j ∉ T, f i ≤ f j) (h0 : ∀ i, 0 ≤ c i)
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

/-- Abel summation: nonnegative partial sums stay nonnegative under a decreasing nonnegative weight. -/
lemma sum_mul_nonneg_of_partial : ∀ (K : ℕ) (lam g : Fin K → ℝ), Antitone lam → (∀ k, 0 ≤ lam k) →
    (∀ n : ℕ, 0 ≤ ∑ k : Fin K, if (k : ℕ) < n then g k else 0) → 0 ≤ ∑ k, lam k * g k
  | 0, _, _, _, _, _ => by simp
  | K + 1, lam, g, ha, h0, hS => by
    have h1 : 0 ≤ ∑ k, g k := by
      have := hS (K + 1)
      simpa only [Fin.is_lt, if_true] using this
    have ih := sum_mul_nonneg_of_partial K (fun k => lam k.castSucc - lam (Fin.last K)) (fun k => g k.castSucc)
      (fun i j hij => sub_le_sub_right (ha (Fin.castSucc_le_castSucc_iff.2 hij)) _)
      (fun k => sub_nonneg.2 (ha (Fin.le_last _))) fun n => by
        have := hS (min n K)
        rw [Fin.sum_univ_castSucc] at this
        have last0 : (if ((Fin.last K : Fin (K + 1)) : ℕ) < min n K then g (Fin.last K) else 0) = 0 :=
          if_neg (by simp)
        rw [last0, add_zero] at this
        refine this.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
        have hk : (k : ℕ) < K := k.isLt
        have e : ((k.castSucc : Fin (K + 1)) : ℕ) < min n K ↔ (k : ℕ) < n := by
          rw [Fin.val_castSucc, lt_min_iff]; exact ⟨fun x => x.1, fun x => ⟨x, hk⟩⟩
        simp only [e]
    have split : ∑ k, lam k * g k = lam (Fin.last K) * ∑ k, g k +
        ∑ k : Fin K, (lam k.castSucc - lam (Fin.last K)) * g k.castSucc := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := g)]
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [split]
    exact add_nonneg (mul_nonneg (h0 _) h1) ih

/-! ## The loss in terms of the spectrum -/

/-- The regularizer depends only on the spectrum of the embedding covariance. -/
lemma reg_eq (hrot : RotInv K ν) (hc : Continuous h) {R : Fin d → Fin d → ℝ} (hR : ∀ p q, R p q = R q p)
    {W : Fin K → Fin d → ℝ} {lam : Fin K → ℝ} (hM : Spec (embCov R W) lam) :
    ∫ a, h (qf (bW R W) a) ∂ν = sliced ν h lam := by
  obtain ⟨-, Q, hQ, hM⟩ := hM
  have e : ∀ a, qf (bW R W) a = sliceVar lam fun k => dot (Q k) a := by
    intro a
    rw [qf_bW_eq hR]
    change ∑ k, ∑ l, a k * a l * embCov R W k l = _
    have ent : ∀ k l, embCov R W k l = ∑ j, lam j * (Q j k * Q j l) := by
      intro k l
      rw [hM]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun j _ => by ring
    have r : ∀ j, lam j * dot (Q j) a ^ 2 = ∑ k, ∑ l, a k * a l * (lam j * (Q j k * Q j l)) := by
      intro j
      rw [dot, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [sliceVar, ent, r, Finset.mul_sum]
    calc ∑ k, ∑ l, ∑ j, a k * a l * (lam j * (Q j k * Q j l))
        = ∑ k, ∑ j, ∑ l, a k * a l * (lam j * (Q j k * Q j l)) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have cols : ∀ i j, ∑ k, Q k i * Q k j = if i = j then 1 else 0 := by
    intro i j
    have := Matrix.ext_iff.2 (mul_eq_one_comm.1 hQ) i j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  simp only [e]
  exact hrot.integral_rot cols (f := fun a => h (sliceVar lam a)) (hc.comp (by unfold sliceVar; fun_prop))

/-- **The invariance term is at least `Σ γₖ λₖ`** for the spectrum `λ` of `Y Yᵀ` and the `K` smallest costs. -/
theorem cost_ge {Γ u : Fin d → Fin d → ℝ} {γ : Fin d → ℝ} (hE : Eig Γ u γ) (hKd : K ≤ d)
    {Y : Fin K → Fin d → ℝ} {lam : Fin K → ℝ} (hM : Spec (Matrix.of Y * (Matrix.of Y).transpose) lam) :
    (∀ k, 0 ≤ lam k) ∧ ∑ k, low hKd γ k * lam k ≤ invc Γ Y := by
  obtain ⟨ha, Q, hQ, hM⟩ := hM
  have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.1 hQ
  set Z : Matrix (Fin K) (Fin d) ℝ := Q * Matrix.of Y with hZ
  have ZZ : Z * Z.transpose = Matrix.diagonal lam := by
    calc Z * Z.transpose = Q * (Matrix.of Y * (Matrix.of Y).transpose) * Q.transpose := by
          rw [hZ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Q * Q.transpose) * Matrix.diagonal lam * (Q * Q.transpose) := by rw [hM]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
  have zz : ∀ k l, ∑ p, Z k p * Z l p = if k = l then lam k else 0 := by
    intro k l
    have := Matrix.ext_iff.2 ZZ k l
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] using this
  have h0 : ∀ k, 0 ≤ lam k := fun k => by
    have := zz k k
    rw [if_pos rfl] at this
    rw [← this]; exact Finset.sum_nonneg fun p _ => mul_self_nonneg _
  refine ⟨h0, ?_⟩
  set c : Fin K → Fin d → ℝ := fun k i => ∑ p, Z k p * u i p with hc
  have inv : invc Γ Y = ∑ k, ∑ i, γ i * c k i ^ 2 := by
    have e1 : invc Γ Y = invc Γ (Matrix.of.symm Z) := by
      rw [invc_eq_trace, invc_eq_trace, Equiv.apply_symm_apply, hZ, Matrix.transpose_mul]
      calc Matrix.trace (Matrix.of Y * Matrix.of Γ * (Matrix.of Y).transpose)
          = Matrix.trace (Q.transpose * Q * (Matrix.of Y * Matrix.of Γ * (Matrix.of Y).transpose)) := by
            rw [hQ', Matrix.one_mul]
        _ = Matrix.trace (Q * (Matrix.of Y * Matrix.of Γ * (Matrix.of Y).transpose) * Q.transpose) := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e1, invc_eq hE.comp hE.eig, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [nsq, Finset.mul_sum]; rfl
  -- row sums: Parseval in the basis `u`
  have row : ∀ k, ∑ i, c k i ^ 2 = lam k := by
    intro k
    have e : ∀ i, c k i ^ 2 = ∑ p, ∑ q, Z k p * Z k q * (u i p * u i q) := by
      intro i
      rw [hc, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    calc ∑ i, c k i ^ 2 = ∑ p, ∑ q, Z k p * Z k q * ∑ i, u i p * u i q := by
          simp only [e, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p, Z k p * Z k p := by simp [hE.comp]
      _ = lam k := by rw [zz, if_pos rfl]
  -- weighted Bessel inequality
  have bes : ∀ (T : Finset (Fin K)), (∀ k ∈ T, 0 < lam k) → ∀ i, ∑ k ∈ T, c k i ^ 2 / lam k ≤ 1 := by
    intro T hT i
    have e0 : ∑ p, u i p * u i p = 1 := by rw [hE.orth, if_pos rfl]
    set s : Fin d → ℝ := fun p => ∑ k ∈ T, c k i / lam k * Z k p with hs
    have e1 : ∑ p, u i p * s p = ∑ k ∈ T, c k i ^ 2 / lam k := by
      simp only [hs, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ∑ p, u i p * (c k i / lam k * Z k p) = c k i / lam k * c k i := by
        simp only [hc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [this]; ring
    have e2 : ∑ p, s p * s p = ∑ k ∈ T, c k i ^ 2 / lam k := by
      calc ∑ p, s p * s p
          = ∑ p, ∑ k ∈ T, ∑ l ∈ T, c k i / lam k * (c l i / lam l) * (Z k p * Z l p) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            show (∑ k ∈ T, c k i / lam k * Z k p) * (∑ l ∈ T, c l i / lam l * Z l p) = _
            rw [Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ k ∈ T, ∑ l ∈ T, c k i / lam k * (c l i / lam l) * ∑ p, Z k p * Z l p := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        _ = _ := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp only [zz, mul_ite, mul_zero, Finset.sum_ite_eq, hk, if_true]
            field_simp [(hT k hk).ne']
    have e3 : 0 ≤ ∑ p, (u i p - s p) * (u i p - s p) := Finset.sum_nonneg fun p _ => mul_self_nonneg _
    have e4 : ∑ p, (u i p - s p) * (u i p - s p) = ∑ p, u i p * u i p - 2 * ∑ p, u i p * s p + ∑ p, s p * s p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e4, e0, e1, e2] at e3
    linarith
  set g : Fin K → ℝ := fun k => if 0 < lam k then ∑ i, γ i * (c k i ^ 2 / lam k) - low hKd γ k else 0 with hg
  have part : ∀ n : ℕ, 0 ≤ ∑ k : Fin K, if (k : ℕ) < n then g k else 0 := by
    intro n
    set T : Finset (Fin K) := Finset.univ.filter fun k => (k : ℕ) < n ∧ 0 < lam k with hT
    have posT : ∀ k ∈ T, 0 < lam k := fun k hk => (Finset.mem_filter.1 hk).2.2
    set A : Finset (Fin d) := T.map (Fin.castLEEmb hKd) with hA
    have e1 : (∑ k : Fin K, if (k : ℕ) < n then g k else 0) =
        ∑ k ∈ T, (∑ i, γ i * (c k i ^ 2 / lam k) - low hKd γ k) := by
      rw [hT, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hg]
      by_cases h1 : (k : ℕ) < n <;> by_cases h2 : 0 < lam k <;> simp [h1, h2]
    have w := weights_min γ (fun i => ∑ k ∈ T, c k i ^ 2 / lam k) A (fun i hi j hj => ?_)
      (fun i => Finset.sum_nonneg fun k hk => div_nonneg (sq_nonneg _) (h0 k)) (bes T posT) ?_
    · have e2 : ∑ i ∈ A, γ i = ∑ k ∈ T, low hKd γ k := by
        rw [hA, Finset.sum_map]; rfl
      have e3 : ∑ i, γ i * ∑ k ∈ T, c k i ^ 2 / lam k = ∑ k ∈ T, ∑ i, γ i * (c k i ^ 2 / lam k) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [e1, Finset.sum_sub_distrib]
      rw [e2, e3] at w
      linarith
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
      refine hE.mono (not_lt.1 fun hlt => hj ?_)
      have hlt' : (j : ℕ) < (k : ℕ) := hlt
      have hjK : (j : ℕ) < K := hlt'.trans k.isLt
      refine Finset.mem_map.2 ⟨⟨j, hjK⟩, ?_, by ext; rfl⟩
      have hk' := (Finset.mem_filter.1 hk).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'.trans hk'.1,
        lt_of_lt_of_le hk'.2 (ha (by rw [Fin.le_def]; exact hlt'.le))⟩
    · rw [Finset.sum_comm, hA, Finset.card_map]
      have : ∀ k ∈ T, ∑ i, c k i ^ 2 / lam k = 1 := fun k hk => by
        rw [← Finset.sum_div, row, div_self (posT k hk).ne']
      rw [Finset.sum_congr rfl this]; simp
  have key := sum_mul_nonneg_of_partial K lam g ha h0 part
  have e : ∀ k, lam k * g k = ∑ i, γ i * c k i ^ 2 - low hKd γ k * lam k := by
    intro k
    by_cases hk : 0 < lam k
    · simp only [hg, if_pos hk, mul_sub, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by field_simp [hk.ne']
      · ring
    · have z : lam k = 0 := le_antisymm (not_lt.1 hk) (h0 k)
      have r := row k
      rw [z] at r
      have cz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (c k i)).1 r
      rw [z, zero_mul, mul_zero, sub_zero]
      exact (Finset.sum_eq_zero fun i hi => by rw [cz i hi, mul_zero]).symm
  simp only [e, Finset.sum_sub_distrib] at key
  rw [inv]; linarith

/-! ## The spectra at the minimizers -/

lemma embCov_eq {R Ri : Fin d → Fin d → ℝ} (hR : Root R Ri) (W : Fin K → Fin d → ℝ) :
    embCov R W = Matrix.of (sub R W) * (Matrix.of (sub R W)).transpose := by
  have tR : (Matrix.of R).transpose = Matrix.of R := by ext p q; exact hR.symm q p
  rw [embCov, of_sub hR.symm, Matrix.transpose_mul, tR]; simp only [Matrix.mul_assoc]

lemma embCov_herm {R Ri : Fin d → Fin d → ℝ} (hR : Root R Ri) (W : Fin K → Fin d → ℝ) :
    (embCov R W).IsHermitian := by
  rw [embCov_eq hR, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- The loss is at least the reduced objective at the spectrum of the embedding covariance. -/
theorem objective_le_loss (hrot : RotInv K ν) (hc : Continuous h) {Δ R Ri u : Fin d → Fin d → ℝ} {γ : Fin d → ℝ}
    (hR : Root R Ri) (hE : Eig (gam Ri Δ) u γ) (hKd : K ≤ d) {W : Fin K → Fin d → ℝ} {lam : Fin K → ℝ}
    (hM : Spec (embCov R W) lam) :
    (∀ k, 0 ≤ lam k) ∧ objective ν h (low hKd γ) μ lam ≤ loss ν h μ Δ R W := by
  have h1 := cost_ge hE hKd (embCov_eq hR W ▸ hM)
  have hI : invc (gam Ri Δ) (sub R W) = invc Δ W := by
    have := loss_sub hR ν h 0 Δ W
    simp only [loss, zero_mul, add_zero] at this
    exact this.symm
  refine ⟨h1.1, ?_⟩
  unfold objective loss
  rw [reg_eq hrot hc hR.symm hM, ← hI]
  linarith [h1.2]

/-- Every decreasing nonnegative spectrum is attained with the loss equal to the reduced objective. -/
theorem exists_with_spec (hrot : RotInv K ν) (hc : Continuous h) {Δ R Ri u : Fin d → Fin d → ℝ} {γ : Fin d → ℝ}
    (hR : Root R Ri) (hE : Eig (gam Ri Δ) u γ) (hKd : K ≤ d) {lam : Fin K → ℝ} (ha : Antitone lam)
    (h0 : ∀ k, 0 ≤ lam k) :
    ∃ W : Fin K → Fin d → ℝ, Spec (embCov R W) lam ∧ loss ν h μ Δ R W = objective ν h (low hKd γ) μ lam := by
  set Y : Fin K → Fin d → ℝ := fun k p => √(lam k) * u (Fin.castLE hKd k) p with hY
  have yy : Matrix.of Y * (Matrix.of Y).transpose = Matrix.diagonal lam := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply, hY]
    have : ∑ p, √(lam k) * u (Fin.castLE hKd k) p * (√(lam l) * u (Fin.castLE hKd l) p) =
        √(lam k) * √(lam l) * ∑ p, u (Fin.castLE hKd k) p * u (Fin.castLE hKd l) p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    rw [this, hE.orth]
    by_cases hkl : k = l
    · subst hkl; simp [Real.mul_self_sqrt (h0 k)]
    · have : Fin.castLE hKd k ≠ Fin.castLE hKd l := (Fin.castLE_injective hKd).ne hkl
      simp [hkl, this]
  have sp : Spec (embCov R (sub Ri Y)) lam := by
    rw [embCov_eq hR, sub_sub hR, yy]
    exact ⟨ha, 1, by simp, by simp⟩
  refine ⟨sub Ri Y, sp, ?_⟩
  have hI : invc (gam Ri Δ) Y = ∑ k, low hKd γ k * lam k := by
    unfold invc
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ∀ p, ∑ q, Y k p * gam Ri Δ p q * Y k q =
        lam k * γ (Fin.castLE hKd k) * (u (Fin.castLE hKd k) p * u (Fin.castLE hKd k) p) := by
      intro p
      have : ∑ q, Y k p * gam Ri Δ p q * Y k q =
          √(lam k) * √(lam k) * u (Fin.castLE hKd k) p * ∑ q, gam Ri Δ p q * u (Fin.castLE hKd k) q := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by simp only [hY]; ring
      rw [this, hE.eig, Real.mul_self_sqrt (h0 k)]; ring
    simp only [e, ← Finset.mul_sum, hE.orth, if_true, low]
    ring
  have hreg := reg_eq hrot hc hR.symm sp
  have h1 : loss ν h μ Δ R (sub Ri Y) = invc (gam Ri Δ) Y + μ * ∫ a, h (qf (bW R (sub Ri Y)) a) ∂ν := by
    have := loss_sub hR ν h 0 Δ (sub Ri Y)
    simp only [loss, zero_mul, add_zero, sub_sub hR] at this
    rw [loss, this]
  rw [h1, hreg, hI]; rfl

/-- **The spectra at the global minimizers.** `λ`, in decreasing order, is the spectrum of `W Σ Wᵀ` for a global
minimizer `W` of the loss exactly if it minimizes the reduced objective with the `K` smallest costs. -/
theorem spectra_eq (hrot : RotInv K ν) (hc : Continuous h) {Δ R Ri u : Fin d → Fin d → ℝ} {γ : Fin d → ℝ}
    (hR : Root R Ri) (hE : Eig (gam Ri Δ) u γ) (hKd : K ≤ d) (lam : Fin K → ℝ) :
    (∃ W : Fin K → Fin d → ℝ, IsGlobalMin ν h μ Δ R W ∧ Spec (embCov R W) lam) ↔
      Antitone lam ∧ IsMinimizer ν h (low hKd γ) μ lam := by
  constructor
  · rintro ⟨W, hW, hS⟩
    have h1 := objective_le_loss (μ := μ) hrot hc hR hE hKd hS
    refine ⟨hS.1, h1.1, fun l hl => ?_⟩
    -- sort `l`; the objective does not rise
    have mono : Monotone (low hKd γ) := fun i j hij => hE.mono (by rw [Fin.le_def]; exact hij)
    set τ := Tuple.sort fun k => -l k
    have anti : Antitone (l ∘ τ) := fun i j hij => by
      have := Tuple.monotone_sort (fun k => -l k) hij
      simpa [τ] using this
    have hle : objective ν h (low hKd γ) μ (l ∘ τ) ≤ objective ν h (low hKd γ) μ l := by
      unfold objective
      rw [sliced_perm hrot hc]
      have := (mono.antivary anti).sum_mul_le_sum_mul_comp_perm (σ := τ.symm)
      simp only [Function.comp, Equiv.apply_symm_apply] at this
      have t : ∑ k, low hKd γ k * (l ∘ τ) k ≤ ∑ k, low hKd γ k * l k := this
      linarith
    obtain ⟨V, -, hV⟩ := exists_with_spec (μ := μ) hrot hc hR hE hKd anti fun k => hl _
    calc _ ≤ loss ν h μ Δ R W := h1.2
      _ ≤ loss ν h μ Δ R V := hW V
      _ = _ := hV
      _ ≤ _ := hle
  · rintro ⟨ha, hl⟩
    obtain ⟨W, hS, hW⟩ := exists_with_spec (μ := μ) hrot hc hR hE hKd ha hl.1
    refine ⟨W, fun W' => ?_, hS⟩
    obtain ⟨l, hS'⟩ := exists_spec (embCov_herm hR W')
    have h1 := objective_le_loss (μ := μ) hrot hc hR hE hKd hS'
    rw [hW]
    exact (hl.2 l h1.1).trans h1.2

/-- **The minimum of the loss is the minimum of the reduced objective** with the `K` smallest costs. Equal costs
are allowed. Both minima exist. -/
theorem loss_eq_objective (hrot : RotInv K ν) (hK : 0 < K) (hs : Slice h C0) (hμ : 0 ≤ μ)
    {Δ R Ri u : Fin d → Fin d → ℝ} {γ : Fin d → ℝ} (hR : Root R Ri) (hE : Eig (gam Ri Δ) u γ) (hKd : K ≤ d) :
    (∃ W : Fin K → Fin d → ℝ, IsGlobalMin ν h μ Δ R W) ∧
      (∃ lam, IsMinimizer ν h (low hKd γ) μ lam) ∧
      ∀ W lam, IsGlobalMin ν h μ Δ R W → IsMinimizer ν h (low hKd γ) μ lam →
        loss ν h μ Δ R W = objective ν h (low hKd γ) μ lam := by
  have mono : Monotone (low hKd γ) := fun i j hij => hE.mono (by rw [Fin.le_def]; exact hij)
  obtain ⟨lam, hl⟩ := exists_minimizer (hrot.sphereLike hK) hs.cont.continuousOn (lo := -C0)
    (fun x hx => neg_le_of_abs_le (hs.bd0 x hx)) (hE.pos (Fin.castLE hKd ⟨0, hK⟩))
    (c := low hKd γ) (fun k => hE.mono (by rw [Fin.le_def]; simp)) hμ
  obtain ⟨τ, anti, hmin⟩ := exists_antitone_minimizer hrot hs.cont mono hl
  obtain ⟨W0, hW0, -⟩ := (spectra_eq hrot hs.cont hR hE hKd _).2 ⟨anti, hmin⟩
  refine ⟨⟨W0, hW0⟩, ⟨lam, hl⟩, fun W l hW hml => le_antisymm ?_ ?_⟩
  · obtain ⟨σ, anti', hm⟩ := exists_antitone_minimizer hrot hs.cont mono hml
    obtain ⟨V, -, hV⟩ := exists_with_spec (μ := μ) hrot hs.cont hR hE hKd anti' hm.1
    exact (hW V).trans (hV.le.trans (hm.2 l hml.1))
  · obtain ⟨l', hS⟩ := exists_spec (embCov_herm hR W)
    have h1 := objective_le_loss (μ := μ) hrot hs.cont hR hE hKd hS
    exact (hml.2 l' h1.1).trans h1.2

/-- **Kept costs, equal spectra at every weight.** If the smaller images keep the `K` smallest costs, the embedding
covariances at the global minimizers of the two losses have the same spectra, for every weight. -/
theorem spectra_agree (hrot : RotInv K ν) (hc : Continuous h) {P : Matrix (Fin m) (Fin d) ℝ}
    {Δ R Ri : Fin d → Fin d → ℝ} {R' Ri' : Fin m → Fin m → ℝ} (hR : Root R Ri) (hR' : Root R' Ri')
    (hKm : K ≤ m) (hmd : m ≤ d) (hG : (Matrix.of (gam Ri Δ)).PosDef)
    (hG' : (Matrix.of (gam Ri' (small P Δ))).PosDef)
    (heq : low (hKm.trans hmd) (costs hG.isHermitian) = low hKm (costs hG'.isHermitian)) (μ : ℝ)
    (lam : Fin K → ℝ) :
    (∃ W : Fin K → Fin d → ℝ, IsGlobalMin ν h μ Δ R W ∧ Spec (embCov R W) lam) ↔
      ∃ V : Fin K → Fin m → ℝ, IsGlobalMin ν h μ (small P Δ) R' V ∧ Spec (embCov R' V) lam := by
  obtain ⟨u, hu⟩ := exists_eig hG
  obtain ⟨u', hu'⟩ := exists_eig hG'
  rw [spectra_eq hrot hc hR hu (hKm.trans hmd), spectra_eq hrot hc hR' hu' hKm, heq]

end LejepaDyn
