import NcConv.Lyap

/-!
# The stop-gradient flow with scalar input: reduction to the pair `(a, w)`

For a scalar input (`m = 1`, `Σ = ρ`, `Σyx = τ`, target `C = A`) the encoder `A` is a column `a`. On the balanced set
`Bᵀ B = A Aᵀ` the predictor has rank one, `B = (B a) aᵀ / |a|²` (`rank_one`), and with `w = B a / |a|` every solution
of the full flow gives a solution of the reduced flow of `NcConv.Lyap` (`reduce`). Since the gap decays as
`e^{-2λt}` (`gap_law`), a balanced start suffices (`reduce_of_start`), and the Lyapunov function `u = (w ⬝ a)/|a|²`
is nondecreasing along every such solution of the full flow for `τ ≥ 0` (`full_mono`).
`reduce_nonvacuous` gives a solution of the full flow with a balanced start, `a ≠ 0` and `τ > 0`.
-/

set_option linter.unusedSectionVars false

open Matrix

namespace NcConv

open SelfPred

variable {n : Type*} [Fintype n]

/-- The column of an `n × 1` matrix. -/
def colv (A : Matrix n (Fin 1) ℝ) : n → ℝ := fun i => A i 0

lemma outer_self (A : Matrix n (Fin 1) ℝ) : A * Aᵀ = vecMulVec (colv A) (colv A) := by
  ext i j; simp [Matrix.mul_apply, vecMulVec_apply, colv]

lemma vmv_mulVec (u v w : n → ℝ) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma norm_mulVec {a : n → ℝ} {B : Matrix n n ℝ} (hB : Bᵀ * B = vecMulVec a a) (u : n → ℝ) :
    (B *ᵥ u) ⬝ᵥ (B *ᵥ u) = (a ⬝ᵥ u) * (a ⬝ᵥ u) := by
  have : u ⬝ᵥ ((Bᵀ * B) *ᵥ u) = (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [← this, hB, vmv_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm u a]

/-- On the balanced set the predictor has rank one: `B = |a|⁻² (B a) aᵀ`. -/
lemma rank_one [DecidableEq n] {a : n → ℝ} (ha : a ≠ 0) {B : Matrix n n ℝ} (hB : Bᵀ * B = vecMulVec a a) :
    B = (a ⬝ᵥ a)⁻¹ • vecMulVec (B *ᵥ a) a := by
  have hq := dot_self_pos ha
  have hv : ∀ v, B *ᵥ v = ((a ⬝ᵥ v) / (a ⬝ᵥ a)) • (B *ᵥ a) := fun v => by
    set c := (a ⬝ᵥ v) / (a ⬝ᵥ a)
    have h0 : a ⬝ᵥ (v - c • a) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; simp only [c]; field_simp; ring
    have h1 : B *ᵥ (v - c • a) = 0 := dotProduct_self_eq_zero.1 (by rw [norm_mulVec hB, h0, mul_zero])
    rw [mulVec_sub, mulVec_smul, sub_eq_zero] at h1
    exact h1
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  rw [mulVec_single_one] at this
  simp only [col_apply, dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul] at this
  rw [this, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  ring

lemma colv_mul {k : Type*} [Fintype k] (M : Matrix n k ℝ) (X : Matrix k (Fin 1) ℝ) :
    colv (M * X) = M *ᵥ colv X := by
  ext i; simp [colv, Matrix.mul_apply, mulVec, dotProduct]

lemma colv_smul_one (X : Matrix n (Fin 1) ℝ) (c : ℝ) : colv (X * (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))) = c • colv X := by
  ext i; simp [colv, Matrix.mul_smul]

lemma colv_fieldA (lam rho tau : ℝ) (A : Matrix n (Fin 1) ℝ) (B : Matrix n n ℝ) :
    colv (fieldA lam (rho • 1) (tau • 1) A B A)
      = -(Bᵀ *ᵥ (rho • (B *ᵥ colv A) - tau • colv A) + lam • colv A) := by
  have e : ∀ X Y : Matrix n (Fin 1) ℝ, colv (X - Y) = colv X - colv Y := fun _ _ => rfl
  have e2 : ∀ X Y : Matrix n (Fin 1) ℝ, colv (X + Y) = colv X + colv Y := fun _ _ => rfl
  have e3 : ∀ X : Matrix n (Fin 1) ℝ, colv (-X) = -colv X := fun _ => rfl
  have e4 : ∀ (c : ℝ) (X : Matrix n (Fin 1) ℝ), colv (c • X) = c • colv X := fun _ _ => rfl
  simp only [fieldA, resid, e2, e3, e4]
  rw [colv_mul Bᵀ, e, colv_smul_one, colv_smul_one, colv_mul B A]

lemma fieldB_mulVec (lam rho tau : ℝ) (A : Matrix n (Fin 1) ℝ) (B : Matrix n n ℝ) :
    fieldB lam (rho • 1) (tau • 1) A B A *ᵥ colv A
      = -((colv A ⬝ᵥ colv A) • (rho • (B *ᵥ colv A) - tau • colv A) + lam • (B *ᵥ colv A)) := by
  have hR : colv (resid (rho • 1) (tau • 1) A B A) = rho • (B *ᵥ colv A) - tau • colv A := by
    have e : ∀ X Y : Matrix n (Fin 1) ℝ, colv (X - Y) = colv X - colv Y := fun _ _ => rfl
    simp only [resid, e, colv_smul_one]
    simp only [colv_mul]
  have hc : ∀ (X : Matrix n (Fin 1) ℝ) (v : Fin 1 → ℝ), X *ᵥ v = v 0 • colv X := fun X v => by
    ext i; simp [mulVec, dotProduct, colv, mul_comm]
  have ht : (Aᵀ *ᵥ colv A) 0 = colv A ⬝ᵥ colv A := by simp [mulVec, dotProduct, colv]
  rw [fieldB, neg_mulVec, add_mulVec, ← mulVec_mulVec, hc, ht, hR, smul_mulVec]

/-- The reduced predictor `w = B a / |a|`. -/
noncomputable def wOf (A : Matrix n (Fin 1) ℝ) (B : Matrix n n ℝ) : n → ℝ :=
  (Real.sqrt (colv A ⬝ᵥ colv A))⁻¹ • (B *ᵥ colv A)

lemma wOf_bal {A : Matrix n (Fin 1) ℝ} {B : Matrix n n ℝ} (hD : gap A B = 0) :
    wOf A B ⬝ᵥ wOf A B = colv A ⬝ᵥ colv A := by
  have hbal : Bᵀ * B = vecMulVec (colv A) (colv A) := by rw [← outer_self]; exact sub_eq_zero.1 hD
  have hq := dotProduct_self_star_nonneg (colv A)
  simp only [wOf, dotProduct_smul, smul_dotProduct, smul_eq_mul, norm_mulVec hbal]
  rcases (star_trivial (colv A) ▸ hq).eq_or_lt with h | h
  · rw [← h]; simp
  · have hs := Real.mul_self_sqrt h.le
    have hs0 : Real.sqrt (colv A ⬝ᵥ colv A) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    field_simp
    nlinarith [hs]

/-- **Reduction.** On the balanced set, a solution of the full flow with scalar input gives a solution of the
reduced flow for `(a, w) = (A, B A / |A|)`. -/
theorem reduce [DecidableEq n] {rho tau lam : ℝ} {A : ℝ → Matrix n (Fin 1) ℝ} {B : ℝ → Matrix n n ℝ}
    (h : IsSol lam (rho • 1) (tau • 1) A B A) (hD : ∀ t, gap (A t) (B t) = 0) (ha0 : ∀ t, colv (A t) ≠ 0) :
    IsRed rho tau lam (fun t => colv (A t)) (fun t => wOf (A t) (B t)) := by
  intro t
  obtain ⟨hA, hB⟩ := h t
  have hq : 0 < colv (A t) ⬝ᵥ colv (A t) := dot_self_pos (ha0 t)
  have hbal : (B t)ᵀ * B t = vecMulVec (colv (A t)) (colv (A t)) := by
    rw [← outer_self]; exact sub_eq_zero.1 (hD t)
  have hBf := rank_one (ha0 t) hbal
  have hbb := norm_mulVec hbal (colv (A t))
  have hr : 0 < Real.sqrt (colv (A t) ⬝ᵥ colv (A t)) := Real.sqrt_pos.2 hq
  have hrr := Real.mul_self_sqrt hq.le
  have hda : colv (fieldA lam (rho • 1) (tau • 1) (A t) (B t) (A t))
      = kA rho tau lam (colv (A t)) (wOf (A t) (B t)) • colv (A t) := by
    rw [colv_fieldA]
    simp only [wOf]
    generalize B t *ᵥ colv (A t) = b at hBf hbb ⊢
    generalize colv (A t) = a at hBf hbb hq hr hrr ⊢
    rw [hBf, transpose_smul, transpose_vecMulVec, smul_mulVec, vmv_mulVec]
    ext i
    simp only [kA, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct_sub, dotProduct_smul,
      smul_dotProduct, hbb]
    obtain ⟨r, hr0, hrq⟩ : ∃ r, 0 < r ∧ a ⬝ᵥ a = r ^ 2 := ⟨_, hr, (Real.sq_sqrt hq.le).symm⟩
    simp only [hrq, Real.sqrt_sq hr0.le]
    field_simp
    ring
  have ha' : HasDerivAt (fun s => colv (A s)) (kA rho tau lam (colv (A t)) (wOf (A t) (B t)) • colv (A t)) t := by
    rw [← hda]; exact hasDerivAt_pi.2 fun i => hA i 0
  refine ⟨ha', ?_⟩
  have hqd : HasDerivAt (fun s => colv (A s) ⬝ᵥ colv (A s))
      (2 * kA rho tau lam (colv (A t)) (wOf (A t) (B t)) * (colv (A t) ⬝ᵥ colv (A t))) t := by
    convert hasDerivAt_dot ha' ha' using 1
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hinv := (hqd.sqrt hq.ne').inv hr.ne'
  have hBa : HasDerivAt (fun s => B s *ᵥ colv (A s))
      (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t) *ᵥ colv (A t)
        + B t *ᵥ (kA rho tau lam (colv (A t)) (wOf (A t) (B t)) • colv (A t))) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    simp only [mulVec, dotProduct, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun j _ => (hB i j).fun_mul ((hasDerivAt_pi.1 ha') j)
  have hw := hinv.smul hBa
  show HasDerivAt (fun s => (Real.sqrt (colv (A s) ⬝ᵥ colv (A s)))⁻¹ • (B s *ᵥ colv (A s))) _ t
  refine (show HasDerivAt (fun s => (Real.sqrt (colv (A s) ⬝ᵥ colv (A s)))⁻¹ • (B s *ᵥ colv (A s))) _ t
    from hw).congr_deriv ?_
  simp only [Pi.inv_apply]
  rw [fieldB_mulVec, mulVec_smul]
  generalize kA rho tau lam (colv (A t)) (wOf (A t) (B t)) = k
  simp only [fieldW, wOf]
  generalize B t *ᵥ colv (A t) = b
  generalize colv (A t) = a at hq hr hrr ⊢
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
  obtain ⟨r, hr0, hrq⟩ : ∃ r, 0 < r ∧ a ⬝ᵥ a = r ^ 2 := ⟨_, hr, (Real.sq_sqrt hq.le).symm⟩
  simp only [hrq, Real.sqrt_sq hr0.le]
  field_simp
  ring

/-- A balanced start suffices: the gap stays `0` by `gap_law`. -/
theorem reduce_of_start [DecidableEq n] {rho tau lam : ℝ} {A : ℝ → Matrix n (Fin 1) ℝ} {B : ℝ → Matrix n n ℝ}
    (h : IsSol lam (rho • 1) (tau • 1) A B A) (hD0 : gap (A 0) (B 0) = 0) (ha0 : ∀ t, colv (A t) ≠ 0) :
    IsRed rho tau lam (fun t => colv (A t)) (fun t => wOf (A t) (B t)) :=
  reduce h (fun t => by rw [gap_law h t, hD0, smul_zero]) ha0

/-- **Monotonicity for the full flow.** From a balanced start with `a ≠ 0` throughout and `τ ≥ 0`, the function
`u = (w ⬝ a)/|a|²` with `w = B a / |a|` is nondecreasing. -/
theorem full_mono [DecidableEq n] {rho tau lam : ℝ} {A : ℝ → Matrix n (Fin 1) ℝ} {B : ℝ → Matrix n n ℝ}
    (h : IsSol lam (rho • 1) (tau • 1) A B A) (hD0 : gap (A 0) (B 0) = 0) (ha0 : ∀ t, colv (A t) ≠ 0)
    (htau : 0 ≤ tau) : Monotone (lyapU (fun t => colv (A t)) (fun t => wOf (A t) (B t))) :=
  lyap_mono (reduce_of_start h hD0 ha0) ha0
    (fun t => wOf_bal (by rw [gap_law h t, hD0, smul_zero])) htau

/-- **Non-vacuity.** For `ρ = 1`, `τ = 3`, `λ = 2` the constant pair `A = B = 1` (`n = 1`) solves the full flow,
starts balanced and has `a ≠ 0`. -/
theorem reduce_nonvacuous :
    ∃ (A : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (B : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      IsSol 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) A B A ∧ gap (A 0) (B 0) = 0 ∧ ∀ t, colv (A t) ≠ 0 := by
  have hA : fieldA 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [fieldA, resid]; norm_num
  have hB : fieldB 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [fieldB, resid]; norm_num
  refine ⟨fun _ => 1, fun _ => 1, fun t => ⟨?_, ?_⟩, by simp [gap], fun t h0 => ?_⟩
  · rw [hA]; exact hasMatDeriv_const _ t
  · rw [hB]; exact hasMatDeriv_const _ t
  · have := congrFun h0 0
    simp [colv] at this

end NcConv
