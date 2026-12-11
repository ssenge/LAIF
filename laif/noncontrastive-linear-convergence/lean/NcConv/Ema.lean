import NcConv.Reduce

/-!
# The moving-average flow with scalar input: reduction to `(r, p, u)`

The target `C` of the moving-average flow follows `C' = κ (A - C)`. For a scalar input (`m = 1`, `Σ = ρ`, `Σyx = τ`),
on the balanced set `Bᵀ B = A Aᵀ` with `a ≠ 0`:
* `ema_par`: the encoder velocity is parallel to `a`, for every target `c`, so the direction of `a` is constant;
* `ema_reduce`: if moreover `c` is parallel to `a`, then `r = |a|`, `p = c ⬝ a / r` and `u = (w ⬝ a)/|a|²`
  (`w = B a / |a|`) satisfy `r' = r (τ u p - ρ r² - λ)`, `p' = κ (r - p)` and `u' = τ p (1 - u²)`.
`ema_reduce_nonvacuous` gives a solution of the moving-average flow satisfying all hypotheses with `τ > 0`.
-/

set_option linter.unusedSectionVars false

open Matrix

namespace NcConv

open SelfPred

variable {n : Type*} [Fintype n]

/-- Solutions of the moving-average flow with rate `κ`. -/
def IsSolE (lam rho tau kap : ℝ) (A : ℝ → Matrix n (Fin 1) ℝ) (B : ℝ → Matrix n n ℝ)
    (C : ℝ → Matrix n (Fin 1) ℝ) : Prop :=
  IsSol lam (rho • 1) (tau • 1) A B C ∧
    ∀ t, HasDerivAt (fun s => colv (C s)) (kap • (colv (A t) - colv (C t))) t

lemma colv_fieldA_gen (lam rho tau : ℝ) (A C : Matrix n (Fin 1) ℝ) (B : Matrix n n ℝ) :
    colv (fieldA lam (rho • 1) (tau • 1) A B C)
      = -(Bᵀ *ᵥ (rho • (B *ᵥ colv A) - tau • colv C) + lam • colv A) := by
  have e : ∀ X Y : Matrix n (Fin 1) ℝ, colv (X - Y) = colv X - colv Y := fun _ _ => rfl
  have e2 : ∀ X Y : Matrix n (Fin 1) ℝ, colv (X + Y) = colv X + colv Y := fun _ _ => rfl
  have e3 : ∀ X : Matrix n (Fin 1) ℝ, colv (-X) = -colv X := fun _ => rfl
  have e4 : ∀ (c : ℝ) (X : Matrix n (Fin 1) ℝ), colv (c • X) = c • colv X := fun _ _ => rfl
  simp only [fieldA, resid, e2, e3, e4]
  rw [colv_mul Bᵀ, e, colv_smul_one, colv_smul_one, colv_mul B A]

lemma fieldB_mulVec_gen (lam rho tau : ℝ) (A C : Matrix n (Fin 1) ℝ) (B : Matrix n n ℝ) :
    fieldB lam (rho • 1) (tau • 1) A B C *ᵥ colv A
      = -((colv A ⬝ᵥ colv A) • (rho • (B *ᵥ colv A) - tau • colv C) + lam • (B *ᵥ colv A)) := by
  have hR : colv (resid (rho • 1) (tau • 1) A B C) = rho • (B *ᵥ colv A) - tau • colv C := by
    have e : ∀ X Y : Matrix n (Fin 1) ℝ, colv (X - Y) = colv X - colv Y := fun _ _ => rfl
    simp only [resid, e, colv_smul_one]
    simp only [colv_mul]
  have hc : ∀ (X : Matrix n (Fin 1) ℝ) (v : Fin 1 → ℝ), X *ᵥ v = v 0 • colv X := fun X v => by
    ext i; simp [mulVec, dotProduct, colv, mul_comm]
  have ht : (Aᵀ *ᵥ colv A) 0 = colv A ⬝ᵥ colv A := by simp [mulVec, dotProduct, colv]
  rw [fieldB, neg_mulVec, add_mulVec, ← mulVec_mulVec, hc, ht, hR, smul_mulVec]

/-- The growth rate of the encoder, `-ρ q + τ (B a ⬝ c)/q - λ` with `q = |a|²`. -/
noncomputable def kE (rho tau lam : ℝ) (a b c : n → ℝ) : ℝ :=
  -rho * (a ⬝ᵥ a) + tau * (b ⬝ᵥ c) / (a ⬝ᵥ a) - lam

/-- On the balanced set the encoder velocity is parallel to `a`, whatever the target. -/
theorem ema_par [DecidableEq n] (lam rho tau : ℝ) {A C : Matrix n (Fin 1) ℝ} {B : Matrix n n ℝ}
    (hD : gap A B = 0) (ha : colv A ≠ 0) :
    colv (fieldA lam (rho • 1) (tau • 1) A B C) = kE rho tau lam (colv A) (B *ᵥ colv A) (colv C) • colv A := by
  have hq : 0 < colv A ⬝ᵥ colv A := dot_self_pos ha
  have hbal : Bᵀ * B = vecMulVec (colv A) (colv A) := by rw [← outer_self]; exact sub_eq_zero.1 hD
  have hBf := rank_one ha hbal
  have hbb := norm_mulVec hbal (colv A)
  rw [colv_fieldA_gen]
  generalize B *ᵥ colv A = b at hBf hbb ⊢
  generalize colv C = c
  generalize colv A = a at hBf hbb hq ⊢
  rw [hBf, transpose_smul, transpose_vecMulVec, smul_mulVec, vmv_mulVec]
  ext i
  simp only [kE, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct_sub, dotProduct_smul, hbb]
  field_simp
  ring

/-- `r = |a|`. -/
noncomputable def rE (A : ℝ → Matrix n (Fin 1) ℝ) (t : ℝ) : ℝ := Real.sqrt (colv (A t) ⬝ᵥ colv (A t))

/-- `p = c ⬝ a / |a|`. -/
noncomputable def pE (A C : ℝ → Matrix n (Fin 1) ℝ) (t : ℝ) : ℝ := (colv (C t) ⬝ᵥ colv (A t)) / rE A t

/-- **Reduction of the moving-average flow.** On the balanced set, with `a ≠ 0` and the target parallel to `a`,
`(r, p, u)` follows `r' = r (τ u p - ρ r² - λ)`, `p' = κ (r - p)`, `u' = τ p (1 - u²)`. -/
theorem ema_reduce [DecidableEq n] {lam rho tau kap : ℝ} {A C : ℝ → Matrix n (Fin 1) ℝ} {B : ℝ → Matrix n n ℝ}
    (h : IsSolE lam rho tau kap A B C) (hD : ∀ t, gap (A t) (B t) = 0) (ha0 : ∀ t, colv (A t) ≠ 0)
    (hpar : ∀ t, ∃ μ : ℝ, colv (C t) = μ • colv (A t)) (t : ℝ) :
    let u := lyapU (fun t => colv (A t)) (fun t => wOf (A t) (B t))
    HasDerivAt (rE A) (rE A t * (tau * u t * pE A C t - rho * rE A t ^ 2 - lam)) t ∧
      HasDerivAt (pE A C) (kap * (rE A t - pE A C t)) t ∧
      HasDerivAt u (tau * pE A C t * (1 - u t ^ 2)) t := by
  intro u
  obtain ⟨hA, hB⟩ := h.1 t
  have hC := h.2 t
  have hq : 0 < colv (A t) ⬝ᵥ colv (A t) := dot_self_pos (ha0 t)
  have hr : 0 < Real.sqrt (colv (A t) ⬝ᵥ colv (A t)) := Real.sqrt_pos.2 hq
  have hbal : (B t)ᵀ * B t = vecMulVec (colv (A t)) (colv (A t)) := by
    rw [← outer_self]; exact sub_eq_zero.1 (hD t)
  have hbb := norm_mulVec hbal (colv (A t))
  set k := kE rho tau lam (colv (A t)) (B t *ᵥ colv (A t)) (colv (C t)) with hk
  have ha' : HasDerivAt (fun s => colv (A s)) (k • colv (A t)) t := by
    rw [hk, ← ema_par lam rho tau (C := C t) (hD t) (ha0 t)]; exact hasDerivAt_pi.2 fun i => hA i 0
  have hqd : HasDerivAt (fun s => colv (A s) ⬝ᵥ colv (A s)) (2 * k * (colv (A t) ⬝ᵥ colv (A t))) t := by
    convert hasDerivAt_dot ha' ha' using 1
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hrd := hqd.sqrt hq.ne'
  have hca := hasDerivAt_dot hC ha'
  have hBa : HasDerivAt (fun s => B s *ᵥ colv (A s))
      (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (C t) *ᵥ colv (A t) + B t *ᵥ (k • colv (A t))) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    simp only [mulVec, dotProduct, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun j _ => (hB i j).fun_mul ((hasDerivAt_pi.1 ha') j)
  have hs := hasDerivAt_dot ha' hBa
  have hu : u = fun s => (colv (A s) ⬝ᵥ (B s *ᵥ colv (A s)))
      / ((colv (A s) ⬝ᵥ colv (A s)) * Real.sqrt (colv (A s) ⬝ᵥ colv (A s))) := by
    funext s
    have hs0 := dot_self_pos (ha0 s)
    have hr0 := Real.sqrt_pos.2 hs0
    simp only [u, lyapU, wOf, smul_dotProduct, smul_eq_mul, dotProduct_comm (B s *ᵥ colv (A s))]
    field_simp
  have hud := hs.div (hqd.mul hrd) (mul_pos hq hr).ne'
  obtain ⟨μ, hμ⟩ := hpar t
  have hfa := fieldB_mulVec_gen lam rho tau (A t) (C t) (B t)
  refine ⟨?_, ?_, ?_⟩
  · show HasDerivAt (fun s => Real.sqrt (colv (A s) ⬝ᵥ colv (A s))) _ t
    convert hrd using 1
    simp only [u, lyapU, wOf, pE, rE, hk, kE, hμ, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    generalize B t *ᵥ colv (A t) ⬝ᵥ colv (A t) = s0
    generalize colv (A t) ⬝ᵥ colv (A t) = q at hq hr ⊢
    obtain ⟨r, hr0, hrq⟩ : ∃ r, 0 < r ∧ q = r ^ 2 := ⟨_, hr, (Real.sq_sqrt hq.le).symm⟩
    subst hrq
    simp only [Real.sqrt_sq hr0.le]
    field_simp
    ring
  · show HasDerivAt (fun s => (colv (C s) ⬝ᵥ colv (A s)) / Real.sqrt (colv (A s) ⬝ᵥ colv (A s))) _ t
    convert hca.div hrd hr.ne' using 1
    simp only [pE, rE, hk, kE, hμ, smul_dotProduct, dotProduct_smul, dotProduct_sub, sub_dotProduct, smul_eq_mul]
    generalize B t *ᵥ colv (A t) ⬝ᵥ colv (A t) = s0
    generalize colv (A t) ⬝ᵥ colv (A t) = q at hq hr ⊢
    obtain ⟨r, hr0, hrq⟩ : ∃ r, 0 < r ∧ q = r ^ 2 := ⟨_, hr, (Real.sq_sqrt hq.le).symm⟩
    subst hrq
    simp only [Real.sqrt_sq hr0.le]
    field_simp
    ring
  · rw [hu]
    convert hud using 1
    rw [hfa, mulVec_smul]
    simp only [u, lyapU, wOf, pE, rE, hk, kE, hμ, smul_dotProduct, dotProduct_smul, dotProduct_sub,
      dotProduct_add, dotProduct_neg, smul_eq_mul, Pi.mul_apply, dotProduct_comm (B t *ᵥ colv (A t)) (colv (A t))]
    generalize colv (A t) ⬝ᵥ (B t *ᵥ colv (A t)) = s0
    generalize colv (A t) ⬝ᵥ colv (A t) = q at hq hr ⊢
    obtain ⟨r, hr0, hrq⟩ : ∃ r, 0 < r ∧ q = r ^ 2 := ⟨_, hr, (Real.sq_sqrt hq.le).symm⟩
    subst hrq
    simp only [Real.sqrt_sq hr0.le]
    field_simp
    ring

/-- **Non-vacuity.** For `ρ = 1`, `τ = 3`, `λ = 2`, `κ = 1` the constant triple `A = B = C = 1` (`n = 1`) solves the
moving-average flow and satisfies every hypothesis of `ema_reduce`. -/
theorem ema_reduce_nonvacuous :
    ∃ (A : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (B : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      IsSolE 2 1 3 1 A B C ∧ (∀ t, gap (A t) (B t) = 0) ∧ (∀ t, colv (A t) ≠ 0) ∧
        ∀ t, ∃ μ : ℝ, colv (C t) = μ • colv (A t) := by
  have hA : fieldA 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [fieldA, resid]; norm_num
  have hB : fieldB 2 ((1 : ℝ) • 1) ((3 : ℝ) • 1) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [fieldB, resid]; norm_num
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, ⟨fun t => ⟨?_, ?_⟩, fun t => ?_⟩, fun t => by simp [gap],
    fun t h0 => ?_, fun t => ⟨1, by simp⟩⟩
  · rw [hA]; exact hasMatDeriv_const _ t
  · rw [hB]; exact hasMatDeriv_const _ t
  · simpa using hasDerivAt_const t (colv (1 : Matrix (Fin 1) (Fin 1) ℝ))
  · have := congrFun h0 0
    simp [colv] at this

end NcConv
