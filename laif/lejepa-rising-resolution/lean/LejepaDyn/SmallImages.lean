import LejepaDyn.Minimizers
import SigregDim.Exists
import LejepaDyn.CauchyInterlacing

/-!
# Smaller images: costs and the loss

* `loss_downsample`: the loss for the views `P x`, `P x'` at `V` is the loss for `x`, `x'` at `V P`.
* `cost_le_cost`: the costs cannot fall when the images get smaller.
* `small_posDef`: positive costs stay positive.
-/

open MeasureTheory Finset Set Real Filter Topology ProbabilityTheory SigregDim

namespace LejepaDyn

variable {K d m : ℕ}

/-- The assumptions on the slice function: continuous, and bounded on `[0, ∞)`. -/
structure Slice (h : ℝ → ℝ) (C0 : ℝ) : Prop where
  cont : Continuous h
  bd0 : ∀ x, 0 ≤ x → |h x| ≤ C0

/-- An orthonormal eigenbasis `u` of `Γ` with positive eigenvalues `γ` in increasing order. -/
structure Eig (Γ u : Fin d → Fin d → ℝ) (γ : Fin d → ℝ) : Prop where
  orth : ∀ i j, ∑ p, u i p * u j p = if i = j then 1 else 0
  comp : ∀ p q, ∑ i, u i p * u i q = if p = q then 1 else 0
  eig : ∀ i q, ∑ p, Γ q p * u i p = γ i * u i q
  pos : ∀ i, 0 < γ i
  mono : Monotone γ

/-- The `K` smallest costs. -/
def low (hKd : K ≤ d) (γ : Fin d → ℝ) : Fin K → ℝ := fun k => γ (Fin.castLE hKd k)

variable {ν : Measure (Fin K → ℝ)} {h : ℝ → ℝ} {μ : ℝ}

/-! ## Smaller images -/

/-- The covariance `P A Pᵀ` of the smaller images. -/
noncomputable def small (P : Matrix (Fin m) (Fin d) ℝ) (A : Fin d → Fin d → ℝ) : Fin m → Fin m → ℝ :=
  Matrix.of.symm (P * Matrix.of A * P.transpose)

/-- `R'` is a square root of the covariance `P Σ Pᵀ` of the smaller images, `Σ = R R`. -/
def SmallRoot (P : Matrix (Fin m) (Fin d) ℝ) (R : Fin d → Fin d → ℝ) (R' : Fin m → Fin m → ℝ) : Prop :=
  Matrix.of R' * Matrix.of R' = P * (Matrix.of R * Matrix.of R) * P.transpose

lemma qf_bW_eq {R : Fin d → Fin d → ℝ} (hR : ∀ p q, R p q = R q p) (W : Fin K → Fin d → ℝ) (a : Fin K → ℝ) :
    qf (bW R W) a = ∑ k, ∑ l, a k * a l *
      (Matrix.of W * (Matrix.of R * Matrix.of R) * (Matrix.of W).transpose) k l := by
  have e : Matrix.of W * (Matrix.of R * Matrix.of R) * (Matrix.of W).transpose =
      Matrix.of (sub R W) * (Matrix.of (sub R W)).transpose := by
    have tR : (Matrix.of R).transpose = Matrix.of R := by ext p q; exact hR q p
    rw [of_sub hR, Matrix.transpose_mul, tR]; simp only [Matrix.mul_assoc]
  rw [e]
  have t : ∀ k l, a k * a l * (Matrix.of (sub R W) * (Matrix.of (sub R W)).transpose) k l =
      ∑ r, a k * a l * (bW R W r k * bW R W r l) := by
    intro k l
    rw [Matrix.mul_apply, Finset.mul_sum]; rfl
  simp only [t]
  have s : ∀ r, dot (bW R W r) a ^ 2 = ∑ k, ∑ l, a k * a l * (bW R W r k * bW R W r l) := by
    intro r
    rw [dot, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [qf]; simp only [s]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- **The loss on smaller images is the loss on the full images at `V P`.** -/
theorem loss_downsample {P : Matrix (Fin m) (Fin d) ℝ} {Δ R : Fin d → Fin d → ℝ} {R' : Fin m → Fin m → ℝ}
    (hR : ∀ p q, R p q = R q p) (hR' : ∀ p q, R' p q = R' q p) (hP : SmallRoot P R R')
    (V : Fin K → Fin m → ℝ) :
    loss ν h μ (small P Δ) R' V = loss ν h μ Δ R (Matrix.of.symm (Matrix.of V * P)) := by
  have hq : ∀ a, qf (bW R' V) a = qf (bW R (Matrix.of.symm (Matrix.of V * P))) a := by
    intro a
    rw [qf_bW_eq hR', qf_bW_eq hR, hP]
    simp only [Equiv.apply_symm_apply, Matrix.transpose_mul, Matrix.mul_assoc]
  have hi : invc (small P Δ) V = invc Δ (Matrix.of.symm (Matrix.of V * P)) := by
    rw [invc_eq_trace, invc_eq_trace]
    simp only [small, Equiv.apply_symm_apply, Matrix.transpose_mul, Matrix.mul_assoc]
  unfold loss
  rw [hi]; simp only [hq]

/-- The eigenvalues of a Hermitian matrix in increasing order. -/
noncomputable def costs {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) (i : Fin d) : ℝ :=
  hG.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i.rev)

/-- The indexing that puts the eigenvalues in increasing order. -/
noncomputable def incr (d : ℕ) : Fin d ≃ Fin d := Fin.revPerm.trans
  ((finCongr (Fintype.card_fin d).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _)))

lemma eigenvalues_incr {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) (i : Fin d) :
    hG.eigenvalues (incr d i) = costs hG i := by
  simp [Matrix.IsHermitian.eigenvalues, incr, costs]

lemma costs_sum {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) : ∑ i, costs hG i = G.trace := by
  have h1 : ∑ i, costs hG i = ∑ i, hG.eigenvalues i :=
    (Finset.sum_congr rfl fun i _ => (eigenvalues_incr hG i).symm).trans (Equiv.sum_comp (incr d) hG.eigenvalues)
  have h2 := hG.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at h2
  rw [h1, h2]

lemma costs_prod {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.IsHermitian) : ∏ i, costs hG i = G.det := by
  have h1 : ∏ i, costs hG i = ∏ i, hG.eigenvalues i :=
    (Finset.prod_congr rfl fun i _ => (eigenvalues_incr hG i).symm).trans (Equiv.prod_comp (incr d) hG.eigenvalues)
  have h2 := hG.det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at h2
  rw [h1, h2]

/-- The increasing eigenvalues come with an orthonormal eigenbasis. -/
theorem exists_eig {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    ∃ u, Eig (Matrix.of.symm G) u (costs hG.isHermitian) := by
  set H := hG.isHermitian
  set e : Fin d ≃ Fin d := incr d
  have hev : ∀ i, H.eigenvalues (e i) = costs H i := eigenvalues_incr H
  have hon : ∀ i j, ∑ p, H.eigenvectorBasis i p * H.eigenvectorBasis j p = if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.1 H.eigenvectorBasis.orthonormal i j
    simpa [PiLp.inner_apply, mul_comm] using this
  set u : Fin d → Fin d → ℝ := fun i p => H.eigenvectorBasis (e i) p with hu
  have horth : ∀ i j, ∑ p, u i p * u j p = if i = j then 1 else 0 := by
    intro i j
    simp only [hu, hon, e.injective.eq_iff]
  refine ⟨u, horth, fun p q => ?_, fun i q => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have h1 : Matrix.of u * (Matrix.of u).transpose = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]; exact horth i j
    have h2 := Matrix.ext_iff.2 (mul_eq_one_comm.1 h1) p q
    rw [Matrix.mul_apply, Matrix.one_apply] at h2
    exact h2
  · have := congrFun (H.mulVec_eigenvectorBasis (e i)) q
    rw [hev] at this
    simpa [Matrix.mulVec, dotProduct, hu] using this
  · rw [← hev]; exact hG.eigenvalues_pos _
  · exact H.eigenvalues₀_antitone (by
      rw [Fin.le_def]; simp only [Fin.val_cast, Fin.val_rev]
      have := Fin.le_def.1 hij; omega)

/-- The matrix `Γ'` of the smaller images is a compression `Vᵀ Γ V` with `V = R Pᵀ R'⁻¹`, `Vᵀ V = 1`. -/
lemma compression {P : Matrix (Fin m) (Fin d) ℝ} {Δ R Ri : Fin d → Fin d → ℝ}
    {R' Ri' : Fin m → Fin m → ℝ} (hR : Root R Ri) (hR' : Root R' Ri') (hP : SmallRoot P R R') :
    ∃ V : Matrix (Fin d) (Fin m) ℝ, V.conjTranspose * V = 1 ∧
      V.conjTranspose * Matrix.of (gam Ri Δ) * V = Matrix.of (gam Ri' (small P Δ)) := by
  set A := Matrix.of R; set Ai := Matrix.of Ri; set B := Matrix.of R'; set Bi := Matrix.of Ri'
  have tA : A.transpose = A := by ext p q; exact hR.symm q p
  have tBi : Bi.transpose = Bi := by ext p q; exact hR'.symmi q p
  have AAi : A * Ai = 1 := hR.inv
  have AiA : Ai * A = 1 := mul_eq_one_comm.1 AAi
  have BBi : B * Bi = 1 := hR'.inv
  have BiB : Bi * B = 1 := mul_eq_one_comm.1 BBi
  set V : Matrix (Fin d) (Fin m) ℝ := A * P.transpose * Bi with hV
  have tV : V.conjTranspose = Bi * P * A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hV, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, tA, tBi, Matrix.mul_assoc]
  have iso : V.conjTranspose * V = 1 := by
    calc V.conjTranspose * V = Bi * (P * (A * A) * P.transpose) * Bi := by
          rw [tV, hV]; simp only [Matrix.mul_assoc]
      _ = Bi * (B * B) * Bi := by rw [← hP]
      _ = (Bi * B) * (B * Bi) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [BiB, BBi, Matrix.one_mul]
  have comp : V.conjTranspose * Matrix.of (gam Ri Δ) * V = Matrix.of (gam Ri' (small P Δ)) := by
    have g : Matrix.of (gam Ri Δ) = Ai * Matrix.of Δ * Ai := by simp [gam, Ai]
    have g' : Matrix.of (gam Ri' (small P Δ)) = Bi * (P * Matrix.of Δ * P.transpose) * Bi := by
      simp [gam, small, Bi]
    calc V.conjTranspose * Matrix.of (gam Ri Δ) * V
        = Bi * P * (A * Ai) * Matrix.of Δ * (Ai * A) * P.transpose * Bi := by
          rw [tV, hV, g]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [AAi, AiA, g']; simp only [Matrix.mul_assoc, Matrix.one_mul]
  exact ⟨V, iso, comp⟩

/-- Positive costs stay positive on smaller images. -/
lemma small_posDef {P : Matrix (Fin m) (Fin d) ℝ} {Δ R Ri : Fin d → Fin d → ℝ}
    {R' Ri' : Fin m → Fin m → ℝ} (hR : Root R Ri) (hR' : Root R' Ri') (hP : SmallRoot P R R')
    (hG : (Matrix.of (gam Ri Δ)).PosDef) : (Matrix.of (gam Ri' (small P Δ))).PosDef := by
  obtain ⟨V, iso, comp⟩ := compression (Δ := Δ) hR hR' hP
  rw [← comp]
  refine hG.conjTranspose_mul_mul_same ?_
  exact Function.LeftInverse.injective (g := V.conjTranspose.mulVec) fun x => by
    rw [Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]

/-- **The costs cannot fall on smaller images**, by Cauchy interlacing for the compression
`Γ' = Vᵀ Γ V` with `V = R Pᵀ R'⁻¹`. -/
theorem cost_le_cost {P : Matrix (Fin m) (Fin d) ℝ} {Δ R Ri : Fin d → Fin d → ℝ}
    {R' Ri' : Fin m → Fin m → ℝ} (hR : Root R Ri) (hR' : Root R' Ri') (hP : SmallRoot P R R')
    (hG : (Matrix.of (gam Ri Δ)).IsHermitian) (hG' : (Matrix.of (gam Ri' (small P Δ))).IsHermitian)
    (hmd : m ≤ d) (i : Fin m) : costs hG (Fin.castLE hmd i) ≤ costs hG' i := by
  obtain ⟨V, iso, comp⟩ := compression (Δ := Δ) hR hR' hP
  have key := (hG.cauchyInterlacing_isometry iso (Fin.cast (Fintype.card_fin m).symm i.rev)).1
  have e2 : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (h1 : M.IsHermitian)
      (_ : M = Matrix.of (gam Ri' (small P Δ))), h1.eigenvalues₀ = hG'.eigenvalues₀ := by
    intro M h1 hM; subst hM; rfl
  rw [e2 _ _ comp] at key
  refine le_trans (le_of_eq ?_) key
  unfold costs
  congr 1
  ext
  simp only [Fin.val_cast, Fin.val_rev, Fin.val_castLE, Fintype.card_fin]
  have := i.isLt; omega

/-! ## Order of the spectrum -/

/-- The sliced regularizer does not change under a permutation of the spectrum. -/
lemma sliced_perm (hrot : RotInv K ν) (hc : Continuous h) (τ : Equiv.Perm (Fin K)) (lam : Fin K → ℝ) :
    sliced ν h (lam ∘ τ) = sliced ν h lam := by
  have hQ : ∀ i j, ∑ k, unit (τ k) i * unit (τ k) j = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [Equiv.sum_comp τ fun k => unit k i * unit k j]
    simp only [unit]
    simp [eq_comm]
  have := hrot.integral_rot (Q := fun k => unit (τ k)) hQ
    (f := fun a => h (sliceVar (lam ∘ τ) a)) (hc.comp (by unfold sliceVar; fun_prop))
  unfold sliced
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [dot_unit, sliceVar, Function.comp]
  rw [Equiv.sum_comp τ fun k => lam k * a k ^ 2]

/-- For increasing costs every minimizer can be put in decreasing order. -/
lemma exists_antitone_minimizer (hrot : RotInv K ν) (hc : Continuous h) {c : Fin K → ℝ} (hcm : Monotone c)
    {lam : Fin K → ℝ} (hl : IsMinimizer ν h c μ lam) :
    ∃ τ : Equiv.Perm (Fin K), Antitone (lam ∘ τ) ∧ IsMinimizer ν h c μ (lam ∘ τ) := by
  set τ := Tuple.sort fun k => -lam k
  have anti : Antitone (lam ∘ τ) := fun i j hij => by
    have := Tuple.monotone_sort (fun k => -lam k) hij
    simpa [τ] using this
  have hav : Antivary c (lam ∘ τ) := hcm.antivary anti
  have hle : objective ν h c μ (lam ∘ τ) ≤ objective ν h c μ lam := by
    unfold objective
    rw [sliced_perm hrot hc]
    have := hav.sum_mul_le_sum_mul_comp_perm (σ := τ.symm)
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    have t : ∑ k, c k * (lam ∘ τ) k ≤ ∑ k, c k * lam k := this
    linarith
  exact ⟨τ, anti, fun k => hl.1 _, fun l hl' => hle.trans (hl.2 l hl')⟩

end LejepaDyn
