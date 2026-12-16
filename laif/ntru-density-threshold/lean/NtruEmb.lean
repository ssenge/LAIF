import Mathlib
import NtruOrth
namespace NtruThreshold
open Real

/-- The embedding `σ_j : R[x]/(x^n+1) → ℂ`, `f ↦ f(ζ^{2j+1})` with `ζ = exp(iπ/n)`, applied to the
coefficient vector `f`; `j` runs over the `n` embeddings. -/
noncomputable def emb (n : ℕ) (j : Fin n) (f : Fin n → ℝ) : ℂ :=
  ∑ k : Fin n, (f k : ℂ) * Complex.exp (((2 * (j : ℝ) + 1) * k * π / n : ℝ) * Complex.I)

/-- `σ_j (f f̄ + g ḡ) = |σ_j f|² + |σ_j g|²` (the embedding is a ring map compatible with conjugation). -/
noncomputable def embNormSq (n : ℕ) (j : Fin n) (f g : Fin n → ℝ) : ℝ :=
  ‖emb n j f‖ ^ 2 + ‖emb n j g‖ ^ 2

/-- Field norm of `f f̄ + g ḡ`: the product of its `n` embeddings. -/
noncomputable def Nm (n : ℕ) (f g : Fin n → ℝ) : ℝ := ∏ j : Fin n, embNormSq n j f g

/-- `GM(f,g) = Nm(f f̄ + g ḡ)^{1/n}`. -/
noncomputable def GM (n : ℕ) (f g : Fin n → ℝ) : ℝ := (Nm n f g) ^ (1 / (n : ℝ))

lemma emb_sq (n : ℕ) (j : Fin n) (f : Fin n → ℝ) :
    ‖emb n j f‖ ^ 2 = (∑ k : Fin n, f k * Real.cos ((2 * (j : ℝ) + 1) * k * π / n)) ^ 2 +
      (∑ k : Fin n, f k * Real.sin ((2 * (j : ℝ) + 1) * k * π / n)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (emb n j f).re = ∑ k : Fin n, f k * Real.cos ((2 * (j : ℝ) + 1) * k * π / n) := by
    simp only [emb, Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (emb n j f).im = ∑ k : Fin n, f k * Real.sin ((2 * (j : ℝ) + 1) * k * π / n) := by
    simp only [emb, Complex.im_sum, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]; ring

lemma embNormSq_rev (n : ℕ) (j : Fin n) (f g : Fin n → ℝ) :
    embNormSq n j.rev f g = embNormSq n j f g := by
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := j.pos
    exact_mod_cast this.ne'
  have hcast : ((j.rev : ℕ) : ℝ) = (n : ℝ) - 1 - j := by
    rw [Fin.val_rev]
    have : (j : ℕ) + 1 ≤ n := j.2
    push_cast [Nat.cast_sub this]
    ring
  have key : ∀ k : Fin n,
      Real.cos ((2 * ((j.rev : ℕ) : ℝ) + 1) * k * π / n) = Real.cos ((2 * (j : ℝ) + 1) * k * π / n) ∧
      Real.sin ((2 * ((j.rev : ℕ) : ℝ) + 1) * k * π / n) = -Real.sin ((2 * (j : ℝ) + 1) * k * π / n) := by
    intro k
    have : (2 * ((j.rev : ℕ) : ℝ) + 1) * k * π / n
        = ((k : ℕ) : ℕ) * (2 * π) - (2 * (j : ℝ) + 1) * k * π / n := by
      rw [hcast]; field_simp; ring
    rw [this]
    exact ⟨Real.cos_nat_mul_two_pi_sub _ _, Real.sin_nat_mul_two_pi_sub _ _⟩
  unfold embNormSq
  rw [emb_sq, emb_sq, emb_sq, emb_sq]
  simp only [(fun k => (key k).1), (fun k => (key k).2), mul_neg, Finset.sum_neg_distrib, neg_sq]

lemma Nm_eq (m : ℕ) (f g : Fin (m + m) → ℝ) :
    Nm (m + m) f g = (∏ j : Fin m, embNormSq (m + m) (Fin.castAdd m j) f g) ^ 2 := by
  unfold Nm
  rw [Fin.prod_univ_add, pow_two]
  congr 1
  have : ∀ i : Fin m, embNormSq (m + m) (Fin.natAdd m i) f g
      = embNormSq (m + m) (Fin.castAdd m (Fin.rev i)) f g := by
    intro i
    have : Fin.natAdd m i = (Fin.castAdd m (Fin.rev i)).rev := by
      ext; simp [Fin.val_rev]; omega
    rw [this, embNormSq_rev]
  simp_rw [this]
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)

lemma Xj_eq (m : ℕ) (f g : Fin (m + m) → ℝ) (j : Fin m) :
    embNormSq (m + m) (Fin.castAdd m j) f g
      = ∑ i : Fin 4, (∑ a, Mcoef m (j, i) a * Sum.elim f g a) ^ 2 := by
  unfold embNormSq
  rw [emb_sq, emb_sq, Fin.sum_univ_four]
  simp only [Fintype.sum_sum_type, Mcoef, Tcoef, ang, Sum.elim_inl, Sum.elim_inr, Fin.coe_castAdd]
  simp [mul_comm]
  try ring

end NtruThreshold
