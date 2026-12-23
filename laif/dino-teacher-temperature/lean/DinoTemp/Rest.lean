import Mathlib
import DinoTemp.TwoProto
import DinoTemp.Linearize
import DinoTemp.GradFlow
import DinoTemp.EmaMatrix

/-!
# EMA teacher, general cross moment and centring

* `two_proto_reduction`: for two prototypes `w₁ + w₂` is constant and `(w₁ - w₂)/2` solves the flow in `w`.
* `ema_k2_stable`: local stability of the EMA flow in `(w, w̄)` at `(r* e, r* e)` for every rate.
* `forms_are_derivatives`: the student and teacher forms are the derivatives of the head field.
* `ema_count`, `ema_block_count`: the number of unstable eigenvalues of the damped system and of the EMA
  linearization, and `dampedInstability`.
* `rank_one_invariant`: heads with all rows along an eigenvector of the cross moment are invariant.
* `pencil_eq_iff`: when centring of the teacher alone does not lower the threshold.
-/

namespace DinoTemp.Rest

/-! ## The eigenvalue count for the damped system -/

section Count

open Matrix ComplexOrder Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sesquilinear form `a^* P b`. -/
noncomputable def hform (P : Matrix ι ι ℂ) (a b : ι → ℂ) : ℂ := star a ⬝ᵥ (P *ᵥ b)

theorem hform_conj (P : Matrix ι ι ℂ) (hP : P.IsHermitian) (a b : ι → ℂ) :
    star (hform P a b) = hform P b a := by
  unfold hform
  rw [star_dotProduct, star_star, star_mulVec, hP.eq, ← dotProduct_mulVec]

theorem hform_lyap (M P Q : Matrix ι ι ℂ) (s : ℂ) (h : Mᴴ * P + P * M = -Q) (hs : star s = s)
    (a b : ι → ℂ) :
    hform P ((s • M) *ᵥ a) b + hform P a ((s • M) *ᵥ b) = -(s * hform Q a b) := by
  have e1 : hform P ((s • M) *ᵥ a) b = s * (star a ⬝ᵥ ((Mᴴ * P) *ᵥ b)) := by
    unfold hform
    rw [star_mulVec, conjTranspose_smul, hs, ← dotProduct_mulVec, smul_mulVec, dotProduct_smul,
      mulVec_mulVec, smul_eq_mul]
  have e2 : hform P a ((s • M) *ᵥ b) = s * (star a ⬝ᵥ ((P * M) *ᵥ b)) := by
    unfold hform
    rw [mulVec_mulVec, Matrix.mul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [e1, e2, ← mul_add, ← dotProduct_add, ← add_mulVec, h, neg_mulVec, dotProduct_neg, mul_neg]
  rfl

/-- On a finite dimensional complex space, the powers of an operator with all eigenvalues in the open unit disc
tend to zero. -/
theorem tendsto_pow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (B : Module.End ℂ E) (h : ∀ (μ : ℂ) (v : E), v ≠ 0 → B v = μ • v → ‖μ‖ < 1) (v : E) :
    Filter.Tendsto (fun n : ℕ => (B ^ n) v) Filter.atTop (nhds 0) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : (fun n : ℕ => (B ^ n) v) = fun _ => 0 := funext fun n => Subsingleton.elim _ _
    rw [this]; exact tendsto_const_nhds
  set Bc : E →L[ℂ] E := Module.End.toContinuousLinearMap E B with hBc
  have hsp : spectrum ℂ Bc = spectrum ℂ B := AlgEquiv.spectrum_eq (Module.End.toContinuousLinearMap E) B
  have hspecB : ∀ μ ∈ spectrum ℂ Bc, ‖μ‖₊ < 1 := by
    intro μ hμ
    rw [hsp] at hμ
    obtain ⟨w, hw⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.2 hμ).exists_hasEigenvector
    exact_mod_cast h μ w hw.2 hw.apply_eq_smul
  have hpow : Filter.Tendsto (fun n : ℕ => ‖Bc ^ n‖) Filter.atTop (nhds 0) := by
    have hrad : spectralRadius ℂ Bc < 1 := by
      have := spectrum.spectralRadius_lt_of_forall_lt_of_nonempty (𝕜 := ℂ) (spectrum.nonempty Bc)
        (r := 1) hspecB
      simpa using this
    obtain ⟨r, hr1, hr2⟩ := exists_between hrad
    have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius Bc).eventually_lt_const hr1
    have hrtop : r ≠ ⊤ := (hr2.trans ENNReal.one_lt_top).ne
    have hr3 : r.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal hrtop ENNReal.one_ne_top).2 hr2
      simpa using this
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hr3)
    filter_upwards [hev, Filter.eventually_gt_atTop 0] with n hn hn0
    have h1 := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hrtop).1 hn
    have h2 := pow_le_pow_left₀ (by positivity) h1.le n
    rwa [← Real.rpow_natCast (‖Bc ^ n‖ ^ (1 / (n : ℝ))) n, ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel (by exact_mod_cast hn0.ne'), Real.rpow_one] at h2
  have e : ∀ n : ℕ, (Bc ^ n) v = (B ^ n) v := fun n => by
    rw [hBc, ← map_pow]; rfl
  refine squeeze_zero_norm (fun n => ?_) (by simpa using hpow.mul_const ‖v‖)
  rw [← e]; exact (Bc ^ n).le_opNorm v

set_option maxHeartbeats 1000000 in
/-- **Lyapunov argument.** Let `M^* P + P M = -Q` with `P` Hermitian and `Q ⪰ 0`, and let `T` be an `M`-invariant
subspace on which every eigenvalue of `s M` (`s = ±1`) has positive real part. If no nonzero `v ∈ T` with
`Q v = 0` and `Q M v = 0` exists, then `s v^* P v < 0` for every nonzero `v ∈ T`. -/
theorem lyapunov_definite (M P Q : Matrix ι ι ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1) (hP : P.IsHermitian)
    (hQ : Q.PosSemidef) (h : Mᴴ * P + P * M = -Q) (T : Submodule ℂ (ι → ℂ))
    (hT : ∀ v ∈ T, M *ᵥ v ∈ T)
    (hspec : ∀ (μ : ℂ), ∀ v ∈ T, v ≠ 0 → M *ᵥ v = μ • v → 0 < s * μ.re)
    (hobs : ∀ v ∈ T, Q *ᵥ v = 0 → Q *ᵥ (M *ᵥ v) = 0 → M *ᵥ v = 0) :
    ∀ v ∈ T, v ≠ 0 → s * (hform P v v).re < 0 := by
  have hs2 : (s : ℂ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : (s : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hs2
  have hsstar : star (s : ℂ) = s := Complex.conj_ofReal s
  set N : Matrix ι ι ℂ := (s : ℂ) • M with hN
  have hNT : ∀ v ∈ T, N *ᵥ v ∈ T := fun v hv => by
    rw [hN, smul_mulVec]; exact T.smul_mem _ (hT v hv)
  set A : End ℂ T := (Matrix.toLin' N).restrict (p := T) (q := T) (fun v hv => by simpa using hNT v hv) with hA
  have hAv : ∀ v : T, (A v : ι → ℂ) = N *ᵥ (v : ι → ℂ) := fun v => by
    simp [hA]
  have eig : ∀ (μ : ℂ) (v : T), v ≠ 0 → A v = μ • v → 0 < μ.re := by
    intro μ v hv hμ
    have h1 : N *ᵥ (v : ι → ℂ) = μ • (v : ι → ℂ) := by rw [← hAv, hμ]; rfl
    have h2 : M *ᵥ (v : ι → ℂ) = ((s : ℂ) * μ) • (v : ι → ℂ) := by
      have := congrArg ((s : ℂ) • ·) h1
      simp only [hN, smul_mulVec, smul_smul, hs2, one_smul] at this
      exact this
    have := hspec _ v v.2 (by simpa using hv) h2
    rw [Complex.re_ofReal_mul, ← mul_assoc] at this
    have e : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rwa [e, one_mul] at this
  have inj1 : Function.Injective (A + 1 : End ℂ T) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra h0
    have : A v = (-1 : ℂ) • v :=
      (eq_neg_of_add_eq_zero_left hv).trans (neg_one_smul ℂ v).symm
    have := eig _ v h0 this
    norm_num at this
  set e : T ≃ₗ[ℂ] T := LinearEquiv.ofInjectiveEndo (A + 1) inj1 with he
  have he1 : ∀ v : T, A (e.symm v) + e.symm v = v := fun v => by
    exact e.apply_symm_apply v
  set B : End ℂ T := (A - 1).comp (e.symm : T →ₗ[ℂ] T) with hB
  have hBv : ∀ v : T, B v = A (e.symm v) - e.symm v := fun v => by simp [hB]
  have eigB : ∀ (μ : ℂ) (v : T), v ≠ 0 → B v = μ • v → ‖μ‖ < 1 := by
    intro μ v hv0' hv1
    set w := e.symm v with hw
    have hw0 : w ≠ 0 := fun h0 => hv0' (e.symm.injective (by rw [← hw, h0, map_zero]))
    have h3 : A w - w = μ • (A w + w) := by rw [← hBv, hv1, he1]
    have h4 : (1 - μ) • A w = (1 + μ) • w := by
      rw [← sub_eq_zero, ← sub_eq_zero.2 h3]
      module
    have hμ1 : 1 - μ ≠ 0 := by
      intro h0
      have : μ = 1 := (sub_eq_zero.1 h0).symm
      rw [h0, zero_smul, this] at h4
      have h2 : (1 + 1 : ℂ) ≠ 0 := by norm_num
      exact hw0 ((smul_eq_zero.1 h4.symm).resolve_left h2)
    have h5 : A w = ((1 + μ) / (1 - μ)) • w := by
      rw [div_eq_inv_mul, mul_smul, ← h4, smul_smul, inv_mul_cancel₀ hμ1, one_smul]
    have h6 := eig _ w hw0 h5
    have h7 : 0 < Complex.normSq (1 - μ) := Complex.normSq_pos.2 hμ1
    have h8 : Complex.normSq μ < 1 := by
      rw [Complex.div_re, ← add_div] at h6
      have := (div_pos_iff_of_pos_right h7).1 h6
      simp [Complex.normSq_apply] at this ⊢
      nlinarith
    have h9 : ‖μ‖ < 1 := by
      rw [Complex.normSq_eq_norm_sq] at h8
      exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h8
    exact h9
  set V : (ι → ℂ) → ℝ := fun v => s * (hform P v v).re with hV
  have hmono : ∀ v : T, V v ≤ V (B v : T) := by
    intro v
    have hv : (v : ι → ℂ) = N *ᵥ (e.symm v : ι → ℂ) + (e.symm v : ι → ℂ) := by
      rw [← hAv]; exact_mod_cast congrArg Subtype.val (he1 v).symm
    have hb : (B v : ι → ℂ) = N *ᵥ (e.symm v : ι → ℂ) - (e.symm v : ι → ℂ) := by
      rw [hBv, ← hAv]; rfl
    set w : ι → ℂ := (e.symm v : ι → ℂ)
    have l := hform_lyap M P Q s h hsstar w w
    rw [← hN] at l
    have key : hform P (N *ᵥ w - w) (N *ᵥ w - w)
        = hform P (N *ᵥ w + w) (N *ᵥ w + w) + 2 * ((s : ℂ) * hform Q w w) := by
      have : hform P (N *ᵥ w - w) (N *ᵥ w - w) = hform P (N *ᵥ w + w) (N *ᵥ w + w)
          - 2 * (hform P (N *ᵥ w) w + hform P w (N *ᵥ w)) := by
        simp only [hform, mulVec_sub, mulVec_add, star_sub, star_add, sub_dotProduct, add_dotProduct,
          dotProduct_sub, dotProduct_add]
        ring
      rw [this, l]; ring
    have hq := hQ.dotProduct_mulVec_nonneg w
    rw [Complex.nonneg_iff] at hq
    have hq1 : 0 ≤ (hform Q w w).re := hq.1
    simp only [hV]
    rw [hv, hb, key, Complex.add_re]
    have : (2 * ((s : ℂ) * hform Q w w)).re = 2 * (s * (hform Q w w).re) := by
      simp [Complex.mul_re]
    rw [this]
    have e2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    nlinarith
  have hle : ∀ v : T, V v ≤ 0 := by
    intro v
    have hn : ∀ n : ℕ, V v ≤ V ((B ^ n) v : T) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        refine ih.trans ?_
        have : (B ^ (n + 1)) v = B ((B ^ n) v) := by rw [pow_succ']; rfl
        rw [this]; exact hmono _
    have ht := tendsto_pow_apply B eigB v
    have hc : Continuous fun v : T => V v := by
      have h0 : Continuous fun v : T => (v : ι → ℂ) := continuous_subtype_val
      simp only [hV, hform, dotProduct]
      refine continuous_const.mul (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ?_))
      exact (((continuous_apply i).comp h0).star).mul
        ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_const h0))
    have := (hc.tendsto 0).comp ht
    have z : V ((0 : T) : ι → ℂ) = 0 := by simp [hV, hform]
    rw [z] at this
    exact ge_of_tendsto' this hn
  intro v hv hv0
  refine lt_of_le_of_ne (hle ⟨v, hv⟩) fun hz => hv0 ?_
  -- the radical of the form on `T` is invariant
  have rad : ∀ v ∈ T, V v = 0 → ∀ w ∈ T, hform P w v = 0 := by
    intro v hv hz w hw
    have re0 : ∀ w ∈ T, (hform P v w).re = 0 := by
      intro w hw
      have q : ∀ t : ℝ, (2 * s * (hform P v w).re) * t + (s * (hform P w w).re) * t ^ 2 ≤ 0 := by
        intro t
        have := hle ⟨v + (t : ℂ) • w, T.add_mem hv (T.smul_mem _ hw)⟩
        have e1 : hform P (v + (t : ℂ) • w) (v + (t : ℂ) • w)
            = hform P v v + (t : ℂ) * (hform P v w + hform P w v) + (t : ℂ) ^ 2 * hform P w w := by
          have ht : star (t : ℂ) = t := Complex.conj_ofReal t
          simp only [hform, mulVec_add, mulVec_smul, star_add, star_smul, ht, add_dotProduct,
            dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        have e2 : (hform P w v).re = (hform P v w).re := by
          rw [← hform_conj P hP v w]; simp
        simp only [hV] at this hz
        rw [e1] at this
        rw [← Complex.ofReal_pow] at this
        simp only [Complex.add_re, Complex.re_ofReal_mul, e2] at this
        nlinarith
      have d := discrim_le_zero (K := ℝ) (a := -(s * (hform P w w).re))
        (b := -(2 * s * (hform P v w).re)) (c := 0) (fun t => by have := q t; nlinarith)
      unfold discrim at d
      have : 2 * s * (hform P v w).re = 0 := by
        have := sq_nonneg (2 * s * (hform P v w).re)
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith) this)
      rcases hs with rfl | rfl <;> linarith
    have h1 := re0 w hw
    have h2 := re0 (Complex.I • w) (T.smul_mem _ hw)
    have e : hform P v (Complex.I • w) = Complex.I * hform P v w := by
      simp [hform, mulVec_smul, dotProduct_smul]
    rw [e, Complex.I_mul_re, neg_eq_zero] at h2
    have : hform P v w = 0 := Complex.ext h1 h2
    rw [← hform_conj P hP v w, this, star_zero]
  have step : ∀ v ∈ T, V v = 0 → M *ᵥ v = 0 := by
    intro v0 hv0' hz0
    have key : ∀ v ∈ T, V v = 0 → Q *ᵥ v = 0 ∧ V (N *ᵥ v) = 0 := by
      intro v hv hz
      have r := rad v hv hz
      have l := hform_lyap M P Q s h hsstar v v
      rw [← hN] at l
      have a : hform P (N *ᵥ v) v = 0 := r _ (hNT v hv)
      have b : hform P v (N *ᵥ v) = 0 := by rw [← hform_conj P hP, a, star_zero]
      rw [a, b, add_zero, eq_comm, neg_eq_zero, mul_eq_zero] at l
      have hq : Q *ᵥ v = 0 := (hQ.dotProduct_mulVec_zero_iff).1 (l.resolve_left hs0)
      refine ⟨hq, ?_⟩
      have zero : ∀ w ∈ T, hform P w (N *ᵥ v) = 0 := by
        intro w hw
        have l' := hform_lyap M P Q s h hsstar w v
        rw [← hN] at l'
        have c : hform P (N *ᵥ w) v = 0 := r _ (hNT w hw)
        have d : hform Q w v = 0 := by rw [hform, hq, dotProduct_zero]
        rwa [c, d, zero_add, mul_zero, neg_zero] at l'
      simp only [hV]
      rw [zero _ (hNT v hv), Complex.zero_re, mul_zero]
    obtain ⟨q1, z1⟩ := key v0 hv0' hz0
    obtain ⟨q2, -⟩ := key _ (hNT _ hv0') z1
    refine hobs v0 hv0' q1 ?_
    rw [hN, smul_mulVec, mulVec_smul] at q2
    exact (smul_eq_zero.1 q2).resolve_left hs0
  have h0 := step v hv hz
  by_contra hne
  have := hspec 0 v hv hne (by rw [h0, zero_smul])
  simp at this

/-! ### Dimension bounds -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `y^* K y` in the eigenbasis of the Hermitian matrix `K`. -/
theorem form_eigen (K : Matrix n n ℂ) (hK : K.IsHermitian) (y : n → ℂ) :
    (star y ⬝ᵥ (K *ᵥ y)).re
      = ∑ i, hK.eigenvalues i * Complex.normSq ((star (hK.eigenvectorUnitary : Matrix n n ℂ) *ᵥ y) i) := by
  set U : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ) with hU
  set c := star U *ᵥ y with hc
  have h : K = U * diagonal (fun i => (hK.eigenvalues i : ℂ)) * star U := by
    conv_lhs => rw [hK.spectral_theorem]
    rfl
  have e : star y ⬝ᵥ (K *ᵥ y) = star c ⬝ᵥ (diagonal (fun i => (hK.eigenvalues i : ℂ)) *ᵥ c) := by
    conv_lhs => rw [h]
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hc, dotProduct_mulVec]
    congr 1
    rw [hc, star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [e, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem eigen_coords_zero (K : Matrix n n ℂ) (hK : K.IsHermitian) (y : n → ℂ)
    (h : ∀ i, (star (hK.eigenvectorUnitary : Matrix n n ℂ) *ᵥ y) i = 0) : y = 0 := by
  have h0 : star (hK.eigenvectorUnitary : Matrix n n ℂ) *ᵥ y = 0 := funext h
  have := congrArg ((hK.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ·) h0
  simpa [mulVec_mulVec] using this

/-- The energy matrix `diag(K, I)`. -/
def energy (K : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks K 0 0 1

theorem energy_form (K : Matrix n n ℂ) (u : n ⊕ n → ℂ) :
    (hform (energy K) u u).re = (star (u ∘ Sum.inl) ⬝ᵥ (K *ᵥ (u ∘ Sum.inl))).re
      + ∑ i, Complex.normSq (u (Sum.inr i)) := by
  have : hform (energy K) u u = star (u ∘ Sum.inl) ⬝ᵥ (K *ᵥ (u ∘ Sum.inl))
      + star (u ∘ Sum.inr) ⬝ᵥ (u ∘ Sum.inr) := by
    unfold hform energy
    rw [fromBlocks_mulVec]
    simp only [zero_mulVec, one_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Function.comp]
  rw [this, Complex.add_re]
  congr 1
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply, Complex.mul_re]

theorem finrank_neg_le (K : Matrix n n ℂ) (hK : K.IsHermitian) (T : Submodule ℂ (n ⊕ n → ℂ))
    (hT : ∀ u ∈ T, u ≠ 0 → (hform (energy K) u u).re < 0) :
    finrank ℂ T ≤ (Finset.univ.filter fun i => hK.eigenvalues i < 0).card := by
  set S := Finset.univ.filter fun i => hK.eigenvalues i < 0 with hS
  let f : T →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun i =>
    (LinearMap.proj (i : n)).comp ((Matrix.mulVecLin (star (hK.eigenvectorUnitary : Matrix n n ℂ))).comp
      ((LinearMap.funLeft ℂ ℂ Sum.inl).comp T.subtype))
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra h0
    have h1 := hT u u.2 (by simpa using h0)
    rw [energy_form, form_eigen K hK] at h1
    refine absurd h1 (not_lt.2 (add_nonneg (Finset.sum_nonneg fun i _ => ?_)
      (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)))
    by_cases hi : hK.eigenvalues i < 0
    · have : (star (hK.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ((u : n ⊕ n → ℂ) ∘ Sum.inl)) i = 0 :=
        congrFun (LinearMap.mem_ker.1 hu) ⟨i, by simp [hS, hi]⟩
      rw [this, map_zero, mul_zero]
    · exact mul_nonneg (not_lt.1 hi) (Complex.normSq_nonneg _)
  have := LinearMap.finrank_le_finrank_of_injective inj
  simpa using this

theorem finrank_pos_le (K : Matrix n n ℂ) (hK : K.IsHermitian) (T : Submodule ℂ (n ⊕ n → ℂ))
    (hT : ∀ u ∈ T, u ≠ 0 → 0 < (hform (energy K) u u).re) :
    finrank ℂ T ≤ Fintype.card n + (Finset.univ.filter fun i => 0 < hK.eigenvalues i).card := by
  set S := Finset.univ.filter fun i => 0 < hK.eigenvalues i with hS
  let f : T →ₗ[ℂ] (n → ℂ) × (S → ℂ) := ((LinearMap.funLeft ℂ ℂ Sum.inr).comp T.subtype).prod
    (LinearMap.pi fun i => (LinearMap.proj (i : n)).comp
      ((Matrix.mulVecLin (star (hK.eigenvectorUnitary : Matrix n n ℂ))).comp
        ((LinearMap.funLeft ℂ ℂ Sum.inl).comp T.subtype)))
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra h0
    have h1 := hT u u.2 (by simpa using h0)
    have hu' := LinearMap.mem_ker.1 hu
    have hv : ∀ i, (u : n ⊕ n → ℂ) (Sum.inr i) = 0 := fun i => congrFun (congrArg Prod.fst hu') i
    rw [energy_form, form_eigen K hK] at h1
    simp only [hv, map_zero, Finset.sum_const_zero, add_zero] at h1
    refine absurd h1 (not_lt.2 (Finset.sum_nonpos fun i _ => ?_))
    by_cases hi : ¬ 0 < hK.eigenvalues i
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hi) (Complex.normSq_nonneg _)
    · have : (star (hK.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ((u : n ⊕ n → ℂ) ∘ Sum.inl)) i = 0 :=
        congrFun (congrArg Prod.snd hu') ⟨i, by simp only [hS, Finset.mem_filter_univ]; exact not_not.1 hi⟩
      rw [this, map_zero, mul_zero]
  have := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_prod] using this

/-! ### The companion matrix -/

/-- The companion matrix of `y'' + C y' + K y = 0` on `(y, y')`. -/
def companion (C K : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 0 1 (-K) (-C)

theorem companion_mulVec (C K : Matrix n n ℂ) (u : n ⊕ n → ℂ) :
    companion C K *ᵥ u = Sum.elim (u ∘ Sum.inr) (-(K *ᵥ (u ∘ Sum.inl)) - C *ᵥ (u ∘ Sum.inr)) := by
  unfold companion
  rw [fromBlocks_mulVec]
  congr 1
  · simp
  · rw [neg_mulVec, neg_mulVec, sub_eq_add_neg]

/-- The characteristic polynomial of the companion matrix is `det(λ² + λ C + K)`. -/
theorem companion_charpoly_eval (C K : Matrix n n ℂ) (l : ℂ) :
    (companion C K).charpoly.eval l = (l ^ 2 • (1 : Matrix n n ℂ) + l • C + K).det := by
  rw [Matrix.eval_charpoly]
  have e : Matrix.scalar (n ⊕ n) l - companion C K
      = fromBlocks (l • 1) (-1) K (l • 1 + C) := by
    unfold companion
    ext (i | i) (j | j) <;>
      simp [Matrix.scalar_apply, diagonal_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq]
  rw [e]
  by_cases hl : l = 0
  · subst hl
    have h2 : (fromBlocks ((0 : ℂ) • 1) (-1) K ((0 : ℂ) • 1 + C) : Matrix (n ⊕ n) (n ⊕ n) ℂ)
        * fromBlocks 1 0 C 1 = fromBlocks (-C) (-1) (K + C * C) C := by
      rw [fromBlocks_multiply]; simp
    have h3 : (fromBlocks (-C) (-1) (K + C * C) C : Matrix (n ⊕ n) (n ⊕ n) ℂ)
        = fromBlocks 1 0 (-C) 1 * fromBlocks (-C) (-1) K 0 := by
      rw [fromBlocks_multiply]; simp [add_comm]
    have h4 : (fromBlocks (-C) (-1) K 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ) * fromBlocks 1 0 (-C) 1
        = fromBlocks 0 (-1) K 0 := by
      rw [fromBlocks_multiply]; simp
    have h5 : (fromBlocks 0 (-1) K 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ) * fromBlocks 1 0 (-1) 1
        = fromBlocks 1 (-1) K 0 := by
      rw [fromBlocks_multiply]; simp
    have d1 := congrArg Matrix.det h2
    have d3 := congrArg Matrix.det h3
    have d4 := congrArg Matrix.det h4
    have d5 := congrArg Matrix.det h5
    rw [det_mul] at d1 d3 d4 d5
    simp only [det_fromBlocks_zero₁₂, det_one, mul_one, one_mul] at d1 d3 d4 d5
    rw [d1, d3, d4, d5, det_fromBlocks_one₁₁]
    simp
  · have : Invertible (l • (1 : Matrix n n ℂ)) :=
      ⟨l⁻¹ • 1, by rw [smul_mul_smul_comm, inv_mul_cancel₀ hl, one_smul, mul_one],
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hl, one_smul, mul_one]⟩
    rw [det_fromBlocks₁₁]
    have h1 : (⅟ (l • (1 : Matrix n n ℂ))) = l⁻¹ • 1 := invOf_eq_right_inv
      (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hl, one_smul, mul_one])
    rw [h1, ← det_mul]
    congr 1
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_smul,
      sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hl, one_smul, sq]

/-! ### Generalized eigenspaces -/

theorem finrank_sup_maxGen (f : End ℂ (ι → ℂ)) (s : Finset ℂ) :
    finrank ℂ (s.sup f.maxGenEigenspace : Submodule ℂ (ι → ℂ)) = ∑ μ ∈ s, f.charpoly.rootMultiplicity μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have d : Disjoint (f.maxGenEigenspace a) (s.sup f.maxGenEigenspace) := by
      rw [Finset.sup_eq_iSup]
      exact f.independent_maxGenEigenspace.disjoint_biSup (y := (s : Set ℂ)) (by simpa using ha)
    have := Submodule.finrank_sup_add_finrank_inf_eq (f.maxGenEigenspace a) (s.sup f.maxGenEigenspace)
    rw [d.eq_bot, finrank_bot, add_zero] at this
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih, ← LinearMap.finrank_maxGenEigenspace_eq]
    exact this

theorem mem_of_eigen_sup (f : End ℂ (ι → ℂ)) (s : Finset ℂ) (μ : ℂ) (v : ι → ℂ)
    (hv : v ∈ s.sup f.maxGenEigenspace) (hv0 : v ≠ 0) (h : f v = μ • v) : μ ∈ s := by
  by_contra hμ
  have d : Disjoint (f.maxGenEigenspace μ) (s.sup f.maxGenEigenspace) := by
    rw [Finset.sup_eq_iSup]
    exact f.independent_maxGenEigenspace.disjoint_biSup (y := (s : Set ℂ)) (by simpa using hμ)
  refine hv0 (Submodule.disjoint_def.1 d v ?_ hv)
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by simp [h]⟩

theorem sup_maxGen_invariant (f : End ℂ (ι → ℂ)) (s : Finset ℂ) :
    ∀ v ∈ s.sup f.maxGenEigenspace, f v ∈ s.sup f.maxGenEigenspace := by
  intro v hv
  have h : (s.sup f.maxGenEigenspace).map f ≤ s.sup f.maxGenEigenspace := by
    rw [Finset.sup_eq_iSup, Submodule.map_iSup]
    refine iSup_le fun μ => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hμ => ?_
    refine le_iSup_of_le μ (le_iSup_of_le hμ ?_)
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    exact Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hx
  exact h (Submodule.mem_map_of_mem hv)

/-! ### The count -/

set_option maxHeartbeats 1000000 in
/-- The count for complex Hermitian matrices. -/
theorem count_complex (C K : Matrix n n ℂ) (hC : C.PosDef) (hK : K.IsHermitian) :
    ((companion C K).charpoly.roots.filter fun l => 0 < l.re).card
      = (Finset.univ.filter fun i => hK.eigenvalues i < 0).card := by
  set M := companion C K with hM
  set P := energy K with hPdef
  set Q : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks 0 0 0 (C + C) with hQdef
  set f : End ℂ (n ⊕ n → ℂ) := Matrix.toLin' M with hf
  have hfv : ∀ v, f v = M *ᵥ v := fun v => by simp [hf]
  have hfc : f.charpoly = M.charpoly := by rw [hf, Matrix.charpoly_toLin']
  have hP : P.IsHermitian := by
    rw [hPdef, energy]
    exact IsHermitian.fromBlocks hK (by simp) isHermitian_one
  have hQv : ∀ v : n ⊕ n → ℂ, Q *ᵥ v = Sum.elim (0 : n → ℂ) ((C + C) *ᵥ (v ∘ Sum.inr)) := fun v => by
    rw [hQdef, fromBlocks_mulVec]; simp
  have hCC : (C + C).PosDef := hC.add hC
  have hQ : Q.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · exact IsHermitian.fromBlocks isHermitian_zero (by simp) hCC.isHermitian
    · have : star v ⬝ᵥ (Q *ᵥ v) = star (v ∘ Sum.inr) ⬝ᵥ ((C + C) *ᵥ (v ∘ Sum.inr)) := by
        rw [hQv]
        simp [dotProduct, Fintype.sum_sum_type]
      rw [this]; exact hCC.posSemidef.dotProduct_mulVec_nonneg _
  have hly : Mᴴ * P + P * M = -Q := by
    have hKt : Kᴴ = K := hK
    have hCt : Cᴴ = C := hC.isHermitian
    rw [hM, hPdef, hQdef, companion, energy, fromBlocks_conjTranspose, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_add, fromBlocks_neg]
    simp [hKt, hCt, add_comm]
  have hQ0 : ∀ v : n ⊕ n → ℂ, Q *ᵥ v = 0 → v ∘ Sum.inr = 0 := by
    intro v hv
    rw [hQv] at hv
    have h1 : (C + C) *ᵥ (v ∘ Sum.inr) = 0 := by
      funext i; simpa using congrFun hv (Sum.inr i)
    by_contra h0
    have := hCC.dotProduct_mulVec_pos h0
    rw [h1, dotProduct_zero] at this
    exact lt_irrefl _ this
  have hobs : ∀ v : n ⊕ n → ℂ, Q *ᵥ v = 0 → Q *ᵥ (M *ᵥ v) = 0 → M *ᵥ v = 0 := by
    intro v h1 h2
    have a := hQ0 v h1
    have b := hQ0 _ h2
    rw [hM, companion_mulVec] at b ⊢
    rw [a]
    have b' : -(K *ᵥ (v ∘ Sum.inl)) - C *ᵥ (v ∘ Sum.inr) = 0 := by
      funext i; simpa using congrFun b i
    rw [a] at b'
    rw [b']
    ext (i | i) <;> simp
  set R := M.charpoly.roots with hR
  set sp := R.toFinset.filter fun l => 0 < l.re with hsp
  set sn := R.toFinset.filter fun l => l.re < 0 with hsn
  have count : ∀ p : ℂ → Prop, [DecidablePred p] →
      (R.filter p).card = ∑ μ ∈ R.toFinset.filter p, f.charpoly.rootMultiplicity μ := by
    intro p _
    rw [← Multiset.toFinset_sum_count_eq (R.filter p), Multiset.toFinset_filter]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [Multiset.count_filter_of_pos (Finset.mem_filter.1 hμ).2, hR, Polynomial.count_roots, hfc]
  set Tp := sp.sup f.maxGenEigenspace with hTp
  set Tn := sn.sup f.maxGenEigenspace with hTn
  have dp : finrank ℂ Tp = (R.filter fun l => 0 < l.re).card := by
    rw [hTp, finrank_sup_maxGen, count]
  have dn : finrank ℂ Tn = (R.filter fun l => l.re < 0).card := by
    rw [hTn, finrank_sup_maxGen, count]
  have neg : ∀ u ∈ Tp, u ≠ 0 → (hform P u u).re < 0 := by
    intro u hu hu0
    have := lyapunov_definite M P Q 1 (Or.inl rfl) hP hQ hly Tp
      (fun v hv => by rw [← hfv]; exact sup_maxGen_invariant f sp v hv)
      (fun μ v hv hv0 h => by
        have := mem_of_eigen_sup f sp μ v hv hv0 (by rw [hfv, h])
        rw [one_mul]; exact (Finset.mem_filter.1 this).2)
      (fun v _ => hobs v) u hu hu0
    rwa [one_mul] at this
  have pos : ∀ u ∈ Tn, u ≠ 0 → 0 < (hform P u u).re := by
    intro u hu hu0
    have := lyapunov_definite M P Q (-1) (Or.inr rfl) hP hQ hly Tn
      (fun v hv => by rw [← hfv]; exact sup_maxGen_invariant f sn v hv)
      (fun μ v hv hv0 h => by
        have := mem_of_eigen_sup f sn μ v hv hv0 (by rw [hfv, h])
        have := (Finset.mem_filter.1 this).2
        linarith)
      (fun v _ => hobs v) u hu hu0
    linarith
  have le_p := finrank_neg_le K hK Tp neg
  have le_n := finrank_pos_le K hK Tn pos
  -- eigenvectors at `0`
  have ker1 : ∀ v : n ⊕ n → ℂ, M *ᵥ v = 0 → v ∘ Sum.inr = 0 ∧ K *ᵥ (v ∘ Sum.inl) = 0 := by
    intro v hv
    rw [hM, companion_mulVec] at hv
    have a : v ∘ Sum.inr = 0 := by funext i; simpa using congrFun hv (Sum.inl i)
    refine ⟨a, ?_⟩
    have b : -(K *ᵥ (v ∘ Sum.inl)) - C *ᵥ (v ∘ Sum.inr) = 0 := by
      funext i; simpa using congrFun hv (Sum.inr i)
    rwa [a, mulVec_zero, sub_zero, neg_eq_zero] at b
  have ss : ∀ v : n ⊕ n → ℂ, M *ᵥ (M *ᵥ v) = 0 → M *ᵥ v = 0 := by
    intro v hv
    obtain ⟨-, h2⟩ := ker1 _ hv
    have e1 : (M *ᵥ v) ∘ Sum.inl = v ∘ Sum.inr := by rw [hM, companion_mulVec]; rfl
    have e2 : (M *ᵥ v) ∘ Sum.inr = -(K *ᵥ (v ∘ Sum.inl)) - C *ᵥ (v ∘ Sum.inr) := by
      rw [hM, companion_mulVec]; rfl
    rw [e1] at h2
    have h3 : (M *ᵥ v) ∘ Sum.inr = 0 := (ker1 _ hv).1
    rw [e2] at h3
    have z : v ∘ Sum.inr = 0 := by
      by_contra h0
      have := hC.dotProduct_mulVec_pos h0
      have e3 : C *ᵥ (v ∘ Sum.inr) = -(K *ᵥ (v ∘ Sum.inl)) := by
        rw [sub_eq_zero] at h3; exact h3.symm
      have e4 : star (v ∘ Sum.inr) ᵥ* K = 0 := by
        have := congrArg star h2
        rw [star_mulVec, hK.eq] at this
        simpa using this
      rw [e3, dotProduct_neg, dotProduct_mulVec, e4, zero_dotProduct, neg_zero] at this
      exact lt_irrefl _ this
    have h4 : K *ᵥ (v ∘ Sum.inl) = 0 := by
      rw [z, mulVec_zero, sub_zero, neg_eq_zero] at h3; exact h3
    rw [hM, companion_mulVec, z, h4]
    ext (i | i) <;> simp
  have gen0 : ∀ v ∈ f.maxGenEigenspace 0, M *ᵥ v = 0 := by
    intro v hv
    rw [Module.End.mem_maxGenEigenspace] at hv
    obtain ⟨k, hk⟩ := hv
    rw [zero_smul, sub_zero] at hk
    induction k generalizing v with
    | zero => rw [pow_zero, Module.End.one_apply] at hk; rw [hk, mulVec_zero]
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply] at hk
      have := ih (f v) hk
      rw [hfv] at this
      exact ss v this
  have zcount : (R.filter fun l => l = 0).card
      ≤ (Finset.univ.filter fun i => ¬ hK.eigenvalues i < 0).card
        - (Finset.univ.filter fun i => 0 < hK.eigenvalues i).card := by
    have e0 : (R.filter fun l => l = 0).card = finrank ℂ (f.maxGenEigenspace 0) := by
      rw [LinearMap.finrank_maxGenEigenspace_eq, hfc, ← Polynomial.count_roots, ← hR,
        Multiset.filter_eq', Multiset.card_replicate]
    set S0 := Finset.univ.filter fun i => hK.eigenvalues i = 0 with hS0
    have le0 : finrank ℂ (f.maxGenEigenspace 0) ≤ S0.card := by
      let g : f.maxGenEigenspace 0 →ₗ[ℂ] (S0 → ℂ) := LinearMap.pi fun i =>
        (LinearMap.proj (i : n)).comp ((Matrix.mulVecLin (star (hK.eigenvectorUnitary : Matrix n n ℂ))).comp
          ((LinearMap.funLeft ℂ ℂ Sum.inl).comp (f.maxGenEigenspace 0).subtype))
      have inj : Function.Injective g := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro u hu
        obtain ⟨a, b⟩ := ker1 _ (gen0 _ u.2)
        have coords : ∀ i, (star (hK.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ((u : n ⊕ n → ℂ) ∘ Sum.inl)) i = 0 := by
          intro i
          by_cases hi : hK.eigenvalues i = 0
          · exact congrFun (LinearMap.mem_ker.1 hu) ⟨i, by simp [hS0, hi]⟩
          · set U : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ) with hU
            have hsp' : K = U * diagonal (fun i => (hK.eigenvalues i : ℂ)) * star U := by
              conv_lhs => rw [hK.spectral_theorem]
              rfl
            have : diagonal (fun i => (hK.eigenvalues i : ℂ)) *ᵥ (star U *ᵥ ((u : n ⊕ n → ℂ) ∘ Sum.inl)) = 0 := by
              have h5 := congrArg (star U *ᵥ ·) b
              simp only [mulVec_zero] at h5
              rw [hsp'] at h5
              rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU,
                Unitary.coe_star_mul_self, Matrix.one_mul, ← mulVec_mulVec] at h5
              exact h5
            have h6 := congrFun this i
            rw [mulVec_diagonal, Pi.zero_apply] at h6
            exact (mul_eq_zero.1 h6).resolve_left (by exact_mod_cast hi)
        have x := eigen_coords_zero K hK _ coords
        apply Subtype.ext
        ext (i | i)
        · exact congrFun x i
        · exact congrFun a i
      have := LinearMap.finrank_le_finrank_of_injective inj
      simpa using this
    have split : (Finset.univ.filter fun i => ¬ hK.eigenvalues i < 0).card
        = (Finset.univ.filter fun i => 0 < hK.eigenvalues i).card + S0.card := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun i => ¬ hK.eigenvalues i < 0) (p := fun i => 0 < hK.eigenvalues i)
      rw [Finset.filter_filter, Finset.filter_filter] at h1
      have a : (Finset.univ.filter fun i => ¬ hK.eigenvalues i < 0 ∧ 0 < hK.eigenvalues i)
          = Finset.univ.filter fun i => 0 < hK.eigenvalues i :=
        Finset.filter_congr fun i _ => ⟨fun h => h.2, fun h => ⟨h.le.not_gt, h⟩⟩
      have b : (Finset.univ.filter fun i => ¬ hK.eigenvalues i < 0 ∧ ¬ 0 < hK.eigenvalues i) = S0 :=
        Finset.filter_congr fun i _ =>
          ⟨fun h => le_antisymm (not_lt.1 h.2) (not_lt.1 h.1), fun h => by rw [h]; simp⟩
      rw [a, b] at h1
      exact h1.symm
    omega
  -- no other eigenvalues on the imaginary axis
  have imag : ∀ l ∈ R, l.re = 0 → l = 0 := by
    intro l hl hre
    by_contra h0
    have hr : M.charpoly.IsRoot l := (Polynomial.mem_roots'.1 hl).2
    have hd : (l ^ 2 • (1 : Matrix n n ℂ) + l • C + K).det = 0 := by
      rw [← companion_charpoly_eval]; exact hr
    obtain ⟨y, hy, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    have h2 := congrArg (star y ⬝ᵥ ·) h1
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_zero] at h2
    have hm : 0 < star y ⬝ᵥ y := by
      simpa using (PosDef.one (n := n) (R := ℂ)).dotProduct_mulVec_pos hy
    have hc := hC.dotProduct_mulVec_pos hy
    have hk : (star y ⬝ᵥ (K *ᵥ y)).im = 0 := hK.im_star_dotProduct_mulVec_self y
    rw [Complex.pos_iff] at hm hc
    have el : l = (l.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    have hi : l.im ≠ 0 := fun h => h0 (by rw [el, h]; simp)
    have h3 := congrArg Complex.im h2
    rw [el] at h3
    simp [Complex.mul_im, Complex.mul_re, pow_two, ← hm.2, ← hc.2, hk] at h3
    rcases h3 with h3 | h3
    · exact hi h3
    · exact absurd h3 hc.1.ne'
  have total : (R.filter fun l => 0 < l.re).card + (R.filter fun l => l.re < 0).card
      + (R.filter fun l => l = 0).card = Fintype.card n + Fintype.card n := by
    have hcard : R.card = Fintype.card n + Fintype.card n := by
      rw [hR, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum]
    have h1 := congrArg Multiset.card (Multiset.filter_add_not (fun l : ℂ => 0 < l.re) R)
    have h2 := congrArg Multiset.card (Multiset.filter_add_not (fun l : ℂ => l.re < 0)
      (R.filter fun l => ¬ 0 < l.re))
    rw [Multiset.card_add] at h1 h2
    rw [Multiset.filter_filter, Multiset.filter_filter] at h2
    have a : (R.filter fun l => l.re < 0 ∧ ¬ 0 < l.re) = R.filter fun l => l.re < 0 :=
      Multiset.filter_congr fun l _ => ⟨fun h => h.1, fun h => ⟨h, h.le.not_gt⟩⟩
    have b : (R.filter fun l => ¬ l.re < 0 ∧ ¬ 0 < l.re) = R.filter fun l => l = 0 :=
      Multiset.filter_congr fun l hl =>
        ⟨fun h => imag l hl (le_antisymm (not_lt.1 h.2) (not_lt.1 h.1)), fun h => by rw [h]; simp⟩
    rw [a, b] at h2
    omega
  have c1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => hK.eigenvalues i < 0)
  rw [Finset.card_univ] at c1
  have c2 : (Finset.univ.filter fun i => 0 < hK.eigenvalues i).card
      ≤ (Finset.univ.filter fun i => ¬ hK.eigenvalues i < 0).card :=
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter_univ] at hi ⊢
      exact hi.le.not_gt
  omega

/-- The complex copy of a real matrix. -/
noncomputable abbrev cx {m : Type*} (A : Matrix m m ℝ) : Matrix m m ℂ := A.map Complex.ofReal

theorem cx_isHermitian (A : Matrix n n ℝ) (hA : A.IsHermitian) : (cx A).IsHermitian := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [conjTranspose_apply, star_trivial] at this
  simp [cx, this]

theorem form_cx (A : Matrix n n ℝ) (hA : A.IsHermitian) (z : n → ℂ) :
    (star z ⬝ᵥ (cx A *ᵥ z)).re = (fun i => (z i).re) ⬝ᵥ (A *ᵥ fun i => (z i).re)
      + (fun i => (z i).im) ⬝ᵥ (A *ᵥ fun i => (z i).im) := by
  simp only [dotProduct, mulVec, cx, Matrix.map_apply, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

theorem cx_posDef (A : Matrix n n ℝ) (hA : A.PosDef) : (cx A).PosDef := by
  have hh := cx_isHermitian A hA.isHermitian
  refine PosDef.of_dotProduct_mulVec_pos hh fun z hz => ?_
  have him := hh.im_star_dotProduct_mulVec_self z
  rw [Complex.pos_iff]
  refine ⟨?_, him.symm⟩
  rw [form_cx A hA.isHermitian]
  have nn : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) := fun x => by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg x
  have ps : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) := fun x hx => by
    simpa using hA.dotProduct_mulVec_pos hx
  by_cases h : (fun i => (z i).re) = 0
  · have h' : (fun i => (z i).im) ≠ 0 := fun h' =>
      hz (funext fun i => Complex.ext (congrFun h i) (congrFun h' i))
    exact add_pos_of_nonneg_of_pos (nn _) (ps _ h')
  · exact add_pos_of_pos_of_nonneg (ps _ h) (nn _)

theorem card_eigen_cx (K : Matrix n n ℝ) (hK : K.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i => p ((cx_isHermitian K hK).eigenvalues i)).card
      = (Finset.univ.filter fun i => p (hK.eigenvalues i)).card := by
  have key : Finset.univ.val.map (cx_isHermitian K hK).eigenvalues = Finset.univ.val.map hK.eigenvalues := by
    have a := (cx_isHermitian K hK).roots_charpoly_eq_eigenvalues
    have b : (cx K).charpoly = ∏ i, (Polynomial.X - Polynomial.C (hK.eigenvalues i : ℂ)) := by
      have : cx K = K.map Complex.ofRealHom := rfl
      rw [this, Matrix.charpoly_map, hK.charpoly_eq, Polynomial.map_prod]
      simp
    rw [b, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (hK.eigenvalues i : ℂ))
        = (Finset.univ.val.map fun i => (hK.eigenvalues i : ℂ)).map fun a => Polynomial.X - Polynomial.C a by
        rw [Multiset.map_map]; rfl, Polynomial.roots_multiset_prod_X_sub_C] at a
    apply Multiset.map_injective Complex.ofReal_injective
    rw [Multiset.map_map, Multiset.map_map]
    exact a.symm
  have h := congrArg (fun m => (m.filter p).card) key
  simpa [Multiset.filter_map, Finset.card_def, Function.comp] using h

/-- **The eigenvalue count.** For `C` positive definite and `K` symmetric, the number of eigenvalues with positive
real part of `y'' + C y' + K y = 0` (roots of the characteristic polynomial of the companion matrix, with
multiplicity) equals the number of negative eigenvalues of `K`. -/
theorem ema_count (C K : Matrix n n ℝ) (hC : C.PosDef) (hK : K.IsHermitian) :
    ((companion (cx C) (cx K)).charpoly.roots.filter fun l => 0 < l.re).card
      = (Finset.univ.filter fun i => hK.eigenvalues i < 0).card := by
  rw [count_complex (cx C) (cx K) (cx_posDef C hC) (cx_isHermitian K hK)]
  exact card_eigen_cx K hK (fun x => x < 0)

/-- The characteristic polynomial used in `ema_count` is `det(λ² + λ C + K)`. -/
theorem ema_count_charpoly (C K : Matrix n n ℝ) (l : ℂ) :
    (companion (cx C) (cx K)).charpoly.eval l = (l ^ 2 • (1 : Matrix n n ℂ) + l • cx C + cx K).det :=
  companion_charpoly_eval _ _ _

/-- The classical instability theorem for fully damped systems holds in every finite dimension. -/
theorem dampedInstability (n : Type*) [Fintype n] [DecidableEq n] : DinoTemp.DampedInstability n := by
  intro C K hC hK ⟨z, hz⟩
  have h := count_complex C K hC hK
  have hneg : 0 < (Finset.univ.filter fun i => hK.eigenvalues i < 0).card := by
    rw [Finset.card_pos]
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h0
    rw [form_eigen K hK] at hz
    exact absurd hz (not_lt.2 (Finset.sum_nonneg fun i _ =>
      mul_nonneg (not_lt.1 (h0 (Finset.mem_univ i))) (Complex.normSq_nonneg _)))
  rw [← h, Multiset.card_pos_iff_exists_mem] at hneg
  obtain ⟨l, hl⟩ := hneg
  rw [Multiset.mem_filter] at hl
  have hr := (Polynomial.mem_roots'.1 hl.1).2
  rw [Polynomial.IsRoot, companion_charpoly_eval] at hr
  obtain ⟨y, hy, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hr
  refine ⟨l, y, hy, hl.2, ?_⟩
  simpa only [add_mulVec, smul_mulVec, one_mulVec] using h1

/-- Non-vacuity of the count: with `C = 1` and `K = -1` in dimension one there is exactly one eigenvalue with
positive real part, and with `K = 1` there is none, so the count depends on `K`. -/
theorem ema_count_nonvacuous :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    ((companion (cx (1 : Matrix (Fin 1) (Fin 1) ℝ)) (cx (-1))).charpoly.roots.filter fun l => 0 < l.re).card = 1 ∧
    ((companion (cx (1 : Matrix (Fin 1) (Fin 1) ℝ)) (cx 1)).charpoly.roots.filter fun l => 0 < l.re).card = 0 := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := isHermitian_one
  refine ⟨PosDef.one, ?_, ?_⟩
  · rw [ema_count _ _ PosDef.one h1.neg]
    have : ∀ i, h1.neg.eigenvalues i < 0 := fun i => by
      have h := h1.neg.mulVec_eigenvectorBasis i
      rw [neg_mulVec, one_mulVec] at h
      have hv : (⇑(h1.neg.eigenvectorBasis i) : Fin 1 → ℝ) ≠ 0 := fun h0 =>
        h1.neg.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h0 j)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
      have := congrFun h j
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this
      have e : (h1.neg.eigenvalues i + 1) * (h1.neg.eigenvectorBasis i) j = 0 := by linear_combination -this
      have := (mul_eq_zero.1 e).resolve_right hj
      linarith
    simp [this]
  · rw [ema_count _ _ PosDef.one h1]
    have : ∀ i, ¬ h1.eigenvalues i < 0 := fun i =>
      not_lt.2 ((PosSemidef.one (n := Fin 1) (R := ℝ)).eigenvalues_nonneg i)
    simp [this]

/-- **The count for the EMA linearization.** For `A_s` positive semidefinite, `A_t - A_s` symmetric and `η > 0`,
the linearization `x' = -A_s x + A_t y`, `y' = η (x - y)` has as many eigenvalues with positive real part, with
multiplicity, as `A_s - A_t` has negative eigenvalues. -/
theorem ema_block_count (As At : Matrix n n ℝ) (hAs : As.PosSemidef) (hK : (As - At).IsHermitian) (η : ℝ)
    (hη : 0 < η) :
    ((cx (fromBlocks (-As) At (η • 1) (-(η • 1)))).charpoly.roots.filter fun l => 0 < l.re).card
      = (Finset.univ.filter fun i => hK.eigenvalues i < 0).card := by
  have hC : (η • (1 : Matrix n n ℝ) + As).PosDef := (PosDef.one.smul hη).add_posSemidef hAs
  have hKη : (η • (As - At)).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_smul, star_trivial, hK.eq]
  set T : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 0 1 (η • 1) (-(η • 1)) with hT
  set T' : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 (η⁻¹ • 1) 1 0 with hT'
  have h1 : T * T' = 1 := by
    rw [hT, hT', fromBlocks_multiply, ← fromBlocks_one]
    simp [smul_smul, mul_inv_cancel₀ hη.ne', inv_mul_cancel₀ hη.ne']
  have h2 : T' * T = 1 := mul_eq_one_comm.1 h1
  set comp : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    fromBlocks 0 1 (-(η • (As - At))) (-(η • (1 : Matrix n n ℝ) + As)) with hcomp
  have hsim : T * fromBlocks (-As) At (η • 1) (-(η • 1)) = comp * T := by
    rw [hT, hcomp, fromBlocks_multiply, fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_zero, zero_add, Matrix.add_mul]
      module
    · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.add_mul, smul_neg, neg_neg, smul_sub, smul_add]
      module
  have hcp : (fromBlocks (-As) At (η • 1) (-(η • 1))).charpoly = comp.charpoly := by
    have e : comp = T * (fromBlocks (-As) At (η • 1) (-(η • 1)) * T') := by
      rw [← Matrix.mul_assoc, hsim, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [e, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hcx : ∀ M : Matrix (n ⊕ n) (n ⊕ n) ℝ, (cx M).charpoly = M.charpoly.map Complex.ofRealHom :=
    fun M => Matrix.charpoly_map M Complex.ofRealHom
  have hcc : cx comp = companion (cx (η • 1 + As)) (cx (η • (As - At))) := by
    rw [hcomp]
    unfold companion
    ext (i | i) (j | j) <;> simp [cx, Matrix.one_apply, apply_ite Complex.ofReal]
  rw [hcx, hcp, ← hcx, hcc, ema_count _ _ hC hKη]
  have hKc := card_eigen_cx _ hKη (fun x => x < 0)
  have hKc' := card_eigen_cx _ hK (fun x => x < 0)
  rw [← hKc, ← hKc']
  -- negative eigenvalues are unchanged by a positive factor
  have key : ∀ A B : Matrix n n ℂ, ∀ (hA : A.IsHermitian) (hB : B.IsHermitian), B = (η : ℂ) • A →
      (Finset.univ.filter fun i => hB.eigenvalues i < 0).card
        ≤ (Finset.univ.filter fun i => hA.eigenvalues i < 0).card ∧
      (Finset.univ.filter fun i => hA.eigenvalues i < 0).card
        ≤ (Finset.univ.filter fun i => hB.eigenvalues i < 0).card := by
    intro A B hA hB hAB
    have c1 := count_complex (1 : Matrix n n ℂ) A PosDef.one hA
    have c2 := count_complex (1 : Matrix n n ℂ) B PosDef.one hB
    have dim : ∀ (X Y : Matrix n n ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) (c : ℝ), 0 < c →
        Y = (c : ℂ) • X → (Finset.univ.filter fun i => hY.eigenvalues i < 0).card
          ≤ (Finset.univ.filter fun i => hX.eigenvalues i < 0).card := by
      intro X Y hX hY c hc hXY
      set S := Finset.univ.filter fun i => hY.eigenvalues i < 0 with hS
      set U : Matrix n n ℂ := (hY.eigenvectorUnitary : Matrix n n ℂ) with hU
      let ext0 : (S → ℂ) →ₗ[ℂ] (n → ℂ) := LinearMap.pi fun i =>
        if h : i ∈ S then LinearMap.proj (⟨i, h⟩ : S) else 0
      let g : (S → ℂ) →ₗ[ℂ] (n ⊕ n → ℂ) :=
        (LinearMap.pi fun s => Sum.elim (fun i => (LinearMap.proj i).comp ((Matrix.mulVecLin U).comp ext0))
          (fun _ => 0) s)
      have gl : ∀ a, g a ∘ Sum.inl = U *ᵥ ext0 a := fun a => rfl
      have gr : ∀ a i, g a (Sum.inr i) = 0 := fun a i => rfl
      have hco : ∀ a, star U *ᵥ (U *ᵥ ext0 a) = ext0 a := fun a => by
        rw [mulVec_mulVec, hU, Unitary.coe_star_mul_self, one_mulVec]
      have ex : ∀ a (i : S), ext0 a i = a i := fun a i => by
        simp [ext0, i.2]
      have inj : Function.Injective g := by
        intro a b hab
        funext i
        have := congrArg (fun u => star U *ᵥ (u ∘ Sum.inl)) hab
        simp only [gl, hco] at this
        rw [← ex a i, ← ex b i, this]
      have neg : ∀ u ∈ LinearMap.range g, u ≠ 0 → (hform (energy X) u u).re < 0 := by
        rintro u ⟨a, rfl⟩ hu
        rw [energy_form, gl]
        simp only [gr, map_zero, Finset.sum_const_zero, add_zero]
        have hy : (star (U *ᵥ ext0 a) ⬝ᵥ (Y *ᵥ (U *ᵥ ext0 a))).re < 0 := by
          rw [form_eigen Y hY, ← hU, hco]
          have ha : a ≠ 0 := fun h => hu (by rw [h, map_zero])
          obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
          have hi' : hY.eigenvalues i < 0 := (Finset.mem_filter.1 i.2).2
          refine Finset.sum_neg' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
          · by_cases hj : j ∈ S
            · exact mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.1 hj).2.le (Complex.normSq_nonneg _)
            · have : ext0 a j = 0 := by simp [ext0, hj]
              simp [this]
          · rw [ex]
            exact mul_neg_of_neg_of_pos hi' (Complex.normSq_pos.2 hi)
        rw [hXY, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hy
        exact neg_of_mul_neg_right hy hc.le
      have := finrank_neg_le X hX _ neg
      rw [LinearMap.finrank_range_of_inj inj] at this
      simpa using this
    refine ⟨dim A B hA hB η hη hAB, dim B A hB hA η⁻¹ (inv_pos.2 hη) ?_⟩
    rw [hAB, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast hη.ne'), one_smul]
  have e : cx (η • (As - At)) = (η : ℂ) • cx (As - At) := by
    ext i j; simp [cx]
  obtain ⟨a, b⟩ := key _ _ (cx_isHermitian _ hK) (cx_isHermitian _ hKη) e
  exact le_antisymm a b

end Count

/-! ## The head fields with an instantaneous and with an EMA teacher -/

section Fields

open MeasureTheory Matrix Finset DinoTemp.Lin

variable {K d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The head field with student head `W` and teacher head `Wb`:
`-(1/τ_s) E[(softmax(W z/τ_s) - softmax(Wb y/τ_t)) zᵀ]`. -/
noncomputable def field2 (μ : Measure Ω) (z y : Ω → Fin d → ℝ) (ts tt : ℝ) (W Wb : Fin K → Fin d → ℝ) :
    Fin K → Fin d → ℝ :=
  fun k j => -(1 / ts) * ∫ ω, (softmax (logits ts W (z ω)) k - softmax (logits tt Wb (y ω)) k) * z ω j ∂μ

theorem headField_eq_field2 (z y : Ω → Fin d → ℝ) (ts tt : ℝ) (W : Fin K → Fin d → ℝ) :
    headField μ z y ts tt W = field2 μ z y ts tt W W := rfl

/-- The field of the head flow with an EMA teacher of rate `η` on the pair (student, teacher). -/
noncomputable def emaField (μ : Measure Ω) (z y : Ω → Fin d → ℝ) (ts tt η : ℝ)
    (p : (Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ)) : (Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ) :=
  (field2 μ z y ts tt p.1 p.2, η • (p.1 - p.2))

/-- The mean teacher logit vanishes for a centred second view, so the centring of the teacher does not change the
field or its derivative. -/
theorem teacher_centre_zero (y : Ω → Fin d → ℝ) (hy : ∀ j, Integrable (fun ω => y ω j) μ)
    (hy0 : ∀ j, ∫ ω, y ω j ∂μ = 0) (tt : ℝ) (W : Fin K → Fin d → ℝ) (k : Fin K) :
    ∫ ω, logits tt W (y ω) k ∂μ = 0 := by
  unfold logits
  rw [integral_div, integral_finsetSum _ fun j _ => (hy j).const_mul _]
  simp [integral_const_mul, hy0]

/-- `diag p - p pᵀ`. -/
noncomputable def Jmat (p : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ := diagonal p - vecMulVec p p

theorem softmaxD_eq_Jmat (x v : Fin K → ℝ) : softmaxD x v = Jmat (softmax x) *ᵥ v := by
  funext k
  rw [softmaxD_apply, Jmat, sub_mulVec, Pi.sub_apply, mulVec_diagonal, vecMulVec_mulVec]
  simp [dotProduct, mul_sub]

theorem logits_eq_mulVec (τ : ℝ) (W : Fin K → Fin d → ℝ) (x : Fin d → ℝ) :
    logits τ W x = τ⁻¹ • (Matrix.of W *ᵥ x) := by
  funext k
  simp [logits, mulVec, dotProduct, div_eq_inv_mul]

theorem logits_zero (τ : ℝ) (x : Fin d → ℝ) : logits τ (0 : Fin K → Fin d → ℝ) x = 0 := by
  funext k; simp [logits]

theorem integrable_D [IsFiniteMeasure μ] (z a : Ω → Fin d → ℝ)
    (hz : ∀ j, MemLp (fun ω => z ω j) 2 μ) (ha : ∀ j, MemLp (fun ω => a ω j) 2 μ)
    (τ : ℝ) (W U : Fin K → Fin d → ℝ) (k : Fin K) (j : Fin d) :
    Integrable (fun ω => softmaxD (logits τ W (a ω)) (logits τ U (a ω)) k * z ω j) μ := by
  have ham := aesm_vec fun i => (ha i).aestronglyMeasurable
  have hb : Integrable (fun ω => (2 * (‖U‖ / |τ|)) * ∑ i, |a ω i * z ω j|) μ :=
    (integrable_finsetSum _ fun i _ => ((ha i).integrable_mul (hz j)).abs).const_mul _
  refine hb.mono' (AEStronglyMeasurable.mul ?_ (hz j).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  · have hc : Continuous fun x : Fin d → ℝ => softmaxD (logits τ W x) (logits τ U x) k := by
      simp only [softmaxD_apply]
      have h1 := fun i : Fin K => (continuous_softmax i).comp (continuous_logits (d := d) τ W)
      have h2 := fun i : Fin K => (continuous_apply i).comp (continuous_logits (d := d) τ U)
      exact (h1 k).mul ((h2 k).sub (continuous_finsetSum _ fun i _ => (h1 i).mul (h2 i)))
    exact hc.comp_aestronglyMeasurable ham
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := (abs_softmaxD_le (logits τ W (a ω)) (logits τ U (a ω)) k).trans
      (mul_le_mul_of_nonneg_left (norm_logits_le τ U (a ω)) zero_le_two)
    refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq ?_
    simp only [abs_mul, ← Finset.sum_mul]
    ring

/-- The head `[W, Wb]` on the features `(x, x')`. -/
noncomputable def stack : ((Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ)) →L[ℝ] (Fin K → Fin (d + d) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p k => Fin.append (p.1 k) (p.2 k)
      map_add' := fun p q => by
        funext k j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Fin.append_left]
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Fin.append_right]
      map_smul' := fun c p => by
        funext k j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Fin.append_left, RingHom.id_apply]
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Fin.append_right, RingHom.id_apply] }

theorem stack_apply (p : (Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ)) (k : Fin K) :
    stack p k = Fin.append (p.1 k) (p.2 k) := rfl

theorem logits_stack_left (τ : ℝ) (p : (Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ)) (x : Fin d → ℝ) :
    logits τ (stack p) (Fin.append x 0) = logits τ p.1 x := by
  funext k
  unfold logits
  rw [Fin.sum_univ_add]
  simp only [stack_apply, Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]

theorem logits_stack_right (τ : ℝ) (p : (Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ)) (x : Fin d → ℝ) :
    logits τ (stack p) (Fin.append 0 x) = logits τ p.2 x := by
  funext k
  unfold logits
  rw [Fin.sum_univ_add]
  simp only [stack_apply, Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, sum_const_zero, zero_add]

/-- The student form operator `V ↦ (1/τ_s) E[(J_s (V z / τ_s)) zᵀ]`. -/
noncomputable def studentOp (μ : Measure Ω) (z : Ω → Fin d → ℝ) (ts : ℝ) (W V : Fin K → Fin d → ℝ) :
    Fin K → Fin d → ℝ :=
  fun k j => (1 / ts) * ∫ ω, softmaxD (logits ts W (z ω)) (logits ts V (z ω)) k * z ω j ∂μ

/-- The teacher form operator `V ↦ (1/τ_s) E[(J_t (V y / τ_t)) zᵀ]`. -/
noncomputable def teacherOp (μ : Measure Ω) (z y : Ω → Fin d → ℝ) (ts tt : ℝ) (Wb V : Fin K → Fin d → ℝ) :
    Fin K → Fin d → ℝ :=
  fun k j => (1 / ts) * ∫ ω, softmaxD (logits tt Wb (y ω)) (logits tt V (y ω)) k * z ω j ∂μ

theorem field2_hasFDerivAt [IsFiniteMeasure μ] (z y : Ω → Fin d → ℝ)
    (hz : ∀ j, MemLp (fun ω => z ω j) 2 μ) (hy : ∀ j, MemLp (fun ω => y ω j) 2 μ) (ts tt : ℝ)
    (W0 Wb0 : Fin K → Fin d → ℝ) :
    ∃ As At : (Fin K → Fin d → ℝ) →L[ℝ] (Fin K → Fin d → ℝ),
      (∀ V, As V = studentOp μ z ts W0 V) ∧ (∀ V, At V = teacherOp μ z y ts tt Wb0 V) ∧
      HasFDerivAt (fun p : (Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ) => field2 μ z y ts tt p.1 p.2)
        (-(As.comp (ContinuousLinearMap.fst ℝ (Fin K → Fin d → ℝ) (Fin K → Fin d → ℝ)))
          + At.comp (ContinuousLinearMap.snd ℝ (Fin K → Fin d → ℝ) (Fin K → Fin d → ℝ))) (W0, Wb0) := by
  set z' : Ω → Fin (d + d) → ℝ := fun ω => Fin.append (z ω) 0 with hz'
  set y' : Ω → Fin (d + d) → ℝ := fun ω => Fin.append 0 (y ω) with hy'
  have mz : ∀ j, MemLp (fun ω => z' ω j) 2 μ := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [hz', Fin.append_left]; exact hz i
    · simp only [hz', Fin.append_right]; exact MemLp.zero
  have my : ∀ j, MemLp (fun ω => y' ω j) 2 μ := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [hy', Fin.append_left]; exact MemLp.zero
    · simp only [hy', Fin.append_right]; exact hy i
  choose D hD hDf using fun (k : Fin K) (j : Fin d) =>
    hasFDerivAt_entry z' y' mz my ts tt k (Fin.castAdd d j) (stack (W0, Wb0))
  set DF : ((Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ)) →L[ℝ] (Fin K → Fin d → ℝ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun j => (-(1 / ts)) • (D k j).comp stack with hDF
  have hder : HasFDerivAt (fun p : (Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ) => field2 μ z y ts tt p.1 p.2)
      DF (W0, Wb0) := by
    refine hasFDerivAt_pi.2 fun k => hasFDerivAt_pi.2 fun j => ?_
    have h := ((hD k j).comp (W0, Wb0) (stack.hasFDerivAt)).const_mul (-(1 / ts))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    simp only [field2, Function.comp, hz', hy', logits_stack_left, logits_stack_right, Fin.append_left]
  set As := -(DF.comp (ContinuousLinearMap.inl ℝ _ _)) with hAs
  set At := DF.comp (ContinuousLinearMap.inr ℝ _ _) with hAt
  have hD' : ∀ k j (p : (Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ)), D k j (stack p)
      = ∫ ω, (softmaxD (logits ts W0 (z ω)) (logits ts p.1 (z ω)) k
          - softmaxD (logits tt Wb0 (y ω)) (logits tt p.2 (y ω)) k) * z ω j ∂μ := by
    intro k j p
    rw [hDf]
    simp only [hz', hy', logits_stack_left, logits_stack_right, Fin.append_left]
  refine ⟨As, At, fun V => ?_, fun V => ?_, ?_⟩
  · funext k j
    have : As V k j = -((-(1 / ts)) * D k j (stack (V, 0))) := rfl
    rw [this, hD']
    simp only [logits_zero, map_zero, Pi.zero_apply, sub_zero, studentOp]
    ring
  · funext k j
    have : At V k j = (-(1 / ts)) * D k j (stack (0, V)) := rfl
    rw [this, hD']
    simp only [logits_zero, map_zero, Pi.zero_apply, zero_sub, neg_mul, integral_neg, neg_neg, teacherOp]
    ring
  · refine hder.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    have e : p = (ContinuousLinearMap.inl ℝ _ _ p.1) + (ContinuousLinearMap.inr ℝ _ _ p.2) := by simp
    conv_lhs => rw [e, map_add]
    simp [hAs, hAt]

/-- `⟨U, A V⟩` for the form operators is the second-derivative form `E[(U a)ᵀ J (V a') ]`. -/
theorem pairing_form [IsFiniteMeasure μ] (z a : Ω → Fin d → ℝ)
    (hz : ∀ j, MemLp (fun ω => z ω j) 2 μ) (ha : ∀ j, MemLp (fun ω => a ω j) 2 μ)
    (c τ : ℝ) (W U V : Fin K → Fin d → ℝ) :
    ∑ k, ∑ j, U k j * (c * ∫ ω, softmaxD (logits τ W (a ω)) (logits τ V (a ω)) k * z ω j ∂μ)
      = c * τ⁻¹ * ∫ ω, (Matrix.of U *ᵥ z ω) ⬝ᵥ (Jmat (softmax (logits τ W (a ω))) *ᵥ (Matrix.of V *ᵥ a ω)) ∂μ := by
  have hi := fun k j => (integrable_D z a hz ha τ W V k j).const_mul (U k j)
  have e : (fun ω => τ⁻¹ * ((Matrix.of U *ᵥ z ω) ⬝ᵥ (Jmat (softmax (logits τ W (a ω))) *ᵥ (Matrix.of V *ᵥ a ω))))
      = fun ω => ∑ k, ∑ j, U k j * (softmaxD (logits τ W (a ω)) (logits τ V (a ω)) k * z ω j) := by
    funext ω
    have h : softmaxD (logits τ W (a ω)) (logits τ V (a ω))
        = τ⁻¹ • (Jmat (softmax (logits τ W (a ω))) *ᵥ (Matrix.of V *ᵥ a ω)) := by
      rw [softmaxD_eq_Jmat, logits_eq_mulVec τ V, mulVec_smul]
    rw [h, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    generalize Jmat (softmax (logits τ W (a ω))) *ᵥ (Matrix.of V *ᵥ a ω) = v
    change τ⁻¹ * ((∑ j, U k j * z ω j) * v k) = ∑ j, U k j * (τ⁻¹ * v k * z ω j)
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [mul_assoc, ← integral_const_mul τ⁻¹, e,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hi k j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun j _ => hi k j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring

/-- **The forms are derivatives.** At every pair of heads `(W0, Wb0)` there are operators `A_s`, `A_t` with
`⟨U, A_s V⟩ = τ_s⁻² E[(U z)ᵀ J_s (V z)]` and `⟨U, A_t V⟩ = (τ_s τ_t)⁻¹ E[(U z)ᵀ J_t (V y)]`, the derivative of the
field with student `W` and teacher `Wb` is `(x, y) ↦ -A_s x + A_t y`, and the derivative of the EMA field is
`(x, y) ↦ (-A_s x + A_t y, η (x - y))`. At `Wb0 = W0` the derivative of the instantaneous head field is
`A_t - A_s`. -/
theorem forms_are_derivatives [IsFiniteMeasure μ] (z y : Ω → Fin d → ℝ)
    (hz : ∀ j, MemLp (fun ω => z ω j) 2 μ) (hy : ∀ j, MemLp (fun ω => y ω j) 2 μ) (ts tt η : ℝ)
    (W0 Wb0 : Fin K → Fin d → ℝ) :
    ∃ As At : (Fin K → Fin d → ℝ) →L[ℝ] (Fin K → Fin d → ℝ),
      (∀ U V, ∑ k, ∑ j, U k j * As V k j = (ts ^ 2)⁻¹ *
        ∫ ω, (Matrix.of U *ᵥ z ω) ⬝ᵥ (Jmat (softmax (logits ts W0 (z ω))) *ᵥ (Matrix.of V *ᵥ z ω)) ∂μ) ∧
      (∀ U V, ∑ k, ∑ j, U k j * At V k j = (ts * tt)⁻¹ *
        ∫ ω, (Matrix.of U *ᵥ z ω) ⬝ᵥ (Jmat (softmax (logits tt Wb0 (y ω))) *ᵥ (Matrix.of V *ᵥ y ω)) ∂μ) ∧
      (∃ L : ((Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ)) →L[ℝ] ((Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ)),
        HasFDerivAt (emaField μ z y ts tt η) L (W0, Wb0) ∧
        ∀ x v, L (x, v) = (-(As x) + At v, η • (x - v))) ∧
      (Wb0 = W0 → HasFDerivAt (headField (K := K) μ z y ts tt) (At - As) W0) := by
  obtain ⟨As, At, h1, h2, h3⟩ := field2_hasFDerivAt z y hz hy ts tt W0 Wb0
  refine ⟨As, At, fun U V => ?_, fun U V => ?_, ?_, fun h => ?_⟩
  · rw [h1]
    simp only [studentOp]
    rw [pairing_form z z hz hz, sq, mul_inv, one_div]
  · rw [h2]
    simp only [teacherOp]
    rw [pairing_form z y hz hy, mul_inv, one_div]
  · have hlin := (((ContinuousLinearMap.fst ℝ (Fin K → Fin d → ℝ) (Fin K → Fin d → ℝ))
      - ContinuousLinearMap.snd ℝ _ _).hasFDerivAt (x := (W0, Wb0))).const_smul η
    refine ⟨_, h3.prodMk hlin, fun x v => ?_⟩
    simp
  · subst h
    have hdiag := ((ContinuousLinearMap.id ℝ (Fin K → Fin d → ℝ)).prod
      (ContinuousLinearMap.id ℝ (Fin K → Fin d → ℝ))).hasFDerivAt (x := Wb0)
    have := HasFDerivAt.comp (g := fun p : (Fin K → Fin d → ℝ) × (Fin K → Fin d → ℝ) => field2 μ z y ts tt p.1 p.2)
      (f := fun W => (W, W)) Wb0 h3 hdiag
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun W => rfl)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun V => ?_
    simp [sub_eq_neg_add]

/-- Non-vacuity: for two points `±1`, two prototypes and the zero head, the student form is not zero. -/
theorem forms_nonvacuous :
    (∀ j, MemLp (fun ω => sign1 1 ω j) 2 coin) ∧
    (∫ ω, (Matrix.of ![![(1 : ℝ)], ![-1]] *ᵥ sign1 1 ω) ⬝ᵥ
        (Jmat (softmax (logits 1 (0 : Fin 2 → Fin 1 → ℝ) (sign1 1 ω))) *ᵥ
          (Matrix.of ![![(1 : ℝ)], ![-1]] *ᵥ sign1 1 ω)) ∂coin) = 1 := by
  refine ⟨(views_coin 1).memLp, ?_⟩
  have h : ∀ x : Fin 1 → ℝ, softmax (logits 1 (0 : Fin 2 → Fin 1 → ℝ) x) = fun _ => 1 / 2 := by
    intro x
    funext k
    rw [logits_zero]
    exact (softmax_const 0 k).trans (by norm_num)
  rw [integral_coin]
  simp [h, sign1, Jmat, mulVec, dotProduct, Fin.sum_univ_two, vecMulVec_apply, diagonal_apply]
  norm_num

end Fields

/-! ## Two prototypes -/

section TwoDef

open DinoTemp.TwoProto

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two prototype field in the difference variable, student at `w`, teacher at `wb`. -/
noncomputable def twoFieldE (R : E →L[ℝ] E) (ts tt : ℝ) (w wb : E) : E :=
  (2 / ts) • (coef tt ‖wb‖ • R wb - coef ts ‖w‖ • w)

theorem twoFieldE_diag (R : E →L[ℝ] E) (ts tt : ℝ) (w : E) : twoFieldE R ts tt w w = field R ts tt w := rfl

/-- The EMA flow for two prototypes in the difference variables `(w, w̄)`. -/
noncomputable def emaTwoE (R : E →L[ℝ] E) (ts tt η : ℝ) (p : E × E) : E × E :=
  (twoFieldE R ts tt p.1 p.2, η • (p.1 - p.2))

end TwoDef

section Two

open MeasureTheory ProbabilityTheory Matrix Finset DinoTemp.Lin DinoTemp.TwoProto
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem softmax_two (x : Fin 2 → ℝ) : softmax x 0 = Real.sigmoid (x 0 - x 1) ∧
    softmax x 1 = 1 - Real.sigmoid (x 0 - x 1) := by
  have h : softmax x 0 = Real.sigmoid (x 0 - x 1) := by
    unfold softmax Real.sigmoid
    rw [Fin.sum_univ_two, neg_sub, Real.exp_sub, inv_eq_one_div]
    field_simp
  refine ⟨h, ?_⟩
  have : softmax x 0 + softmax x 1 = 1 := by
    unfold softmax
    rw [← add_div, Fin.sum_univ_two, div_self (by positivity)]
  linarith

/-- `w = (w₁ - w₂)/2`. -/
noncomputable def diffL : (Fin 2 → Fin d → ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W => WithLp.toLp 2 fun j => (W 0 j - W 1 j) / 2
      map_add' := fun U V => by ext j; simp; ring
      map_smul' := fun c U => by ext j; simp; ring }

theorem diffL_apply (W : Fin 2 → Fin d → ℝ) (j : Fin d) : diffL W j = (W 0 j - W 1 j) / 2 := rfl

theorem sigmoid_views {R : E →L[ℝ] E} {z z' : Ω → E} (h : Views P R z z') (τ : ℝ) (w : E) :
    (∫ ω, Real.sigmoid (2 * ⟪w, z ω⟫ / τ) • z ω ∂P = (2 * coef τ ‖w‖) • w) ∧
    (∫ ω, Real.sigmoid (2 * ⟪w, z' ω⟫ / τ) • z ω ∂P = (2 * coef τ ‖w‖) • R w) := by
  have hP : IsProbabilityMeasure P := h.gauss.isProbabilityMeasure
  have hsig : ∀ x, ‖Real.sigmoid x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Real.sigmoid_pos x).le]; exact (Real.sigmoid_lt_one x).le
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Real.sigmoid (2 * x / τ)) ((2 / τ) * sig' (2 * x / τ)) x := by
    intro x
    have := (hasDerivAt_sig (2 * x / τ)).comp x (((hasDerivAt_id x).const_mul 2).div_const τ)
    refine this.congr_deriv ?_
    ring
  have hb : ∀ x : ℝ, ‖(2 / τ) * sig' (2 * x / τ)‖ ≤ ‖2 / τ‖ * (1 / 4) := fun x => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (abs_sig'_le _) (norm_nonneg _)
  have st := stein_views h w (fun x => Real.sigmoid (2 * x / τ))
    (fun x => (2 / τ) * sig' (2 * x / τ)) hd (by unfold sig'; fun_prop) 1 _ (fun x => hsig _) hb
  have val : ∀ y : Ω → E, HasGaussianLaw y P → (∀ a : E, ∫ ω, ⟪a, y ω⟫ ∂P = 0) →
      (∀ a b : E, ∫ ω, ⟪a, y ω⟫ * ⟪b, y ω⟫ ∂P = ⟪a, b⟫) →
      ∫ ω, (2 / τ) * sig' (2 * ⟪w, y ω⟫ / τ) ∂P = 2 * coef τ ‖w‖ := by
    intro y hy hm hw
    have hYG : HasGaussianLaw (fun ω => ⟪w, y ω⟫) P := hy.map_fun (innerSL ℝ w)
    have hYv : Var[fun ω => ⟪w, y ω⟫; P] = ‖w‖ ^ 2 := by
      rw [variance_of_integral_eq_zero hYG.aemeasurable (hm w), ← real_inner_self_eq_norm_sq, ← hw w w]
      simp only [sq]
    have hlaw : P.map (fun ω => ⟪w, y ω⟫) = TwoProto.γ.map (‖w‖ * ·) := by
      rw [hYG.map_eq_gaussianReal, hm w, hYv, TwoProto.γ, gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp
    rw [integral_law_scaled (Or.inr hYG.aemeasurable) hlaw (fun x => (2 / τ) * sig' (2 * x / τ))
      (by unfold sig'; fun_prop), integral_const_mul]
    unfold coef phi
    rw [← mul_assoc, mul_one_div]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show sig' (2 * (‖w‖ * x) / τ) = sig' (2 * ‖w‖ / τ * x)
    congr 1; ring
  exact ⟨by rw [st.1, val z h.gauss.fst h.mean h.white],
    by rw [st.2, val z' h.gauss.snd h.mean' h.white']⟩

theorem logits_two (W : Fin 2 → Fin d → ℝ) (τ : ℝ) (x : E) :
    logits τ W (⇑x) 0 - logits τ W (⇑x) 1 = 2 * ⟪diffL W, x⟫ / τ := by
  unfold logits
  rw [← sub_div, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diffL_apply]
  simp
  ring

/-- For Gaussian whitened views and two prototypes the rows of the head field are `±` the field in `w`. -/
theorem field2_two {R : E →L[ℝ] E} {z z' : Ω → E} (h : Views P R z z') (ts tt : ℝ)
    (W Wb : Fin 2 → Fin d → ℝ) (j : Fin d) :
    field2 P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt W Wb 0 j
        = twoFieldE R ts tt (diffL W) (diffL Wb) j ∧
    field2 P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt W Wb 1 j
        = -(twoFieldE R ts tt (diffL W) (diffL Wb) j) := by
  have hP : IsProbabilityMeasure P := h.gauss.isProbabilityMeasure
  have hzi : Integrable z P := h.gauss.fst.integrable
  have int : ∀ (τ : ℝ) (w : E) (y : Ω → E), AEMeasurable y P →
      Integrable (fun ω => Real.sigmoid (2 * ⟪w, y ω⟫ / τ) • z ω) P := by
    intro τ w y hy
    have hm : AEStronglyMeasurable (fun ω => Real.sigmoid (2 * ⟪w, y ω⟫ / τ)) P :=
      ((by fun_prop : Continuous fun v : E => Real.sigmoid (2 * ⟪w, v⟫ / τ)).measurable.comp_aemeasurable
        hy).aestronglyMeasurable
    refine hzi.bdd_smul (1 : ℝ) hm (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.sigmoid_pos _).le]; exact (Real.sigmoid_lt_one _).le
  have proj : ∀ f : Ω → E, Integrable f P → ∫ ω, f ω j ∂P = (∫ ω, f ω ∂P) j := fun f hf =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hf
  set f : Ω → E := fun ω => Real.sigmoid (2 * ⟪diffL W, z ω⟫ / ts) • z ω
    - Real.sigmoid (2 * ⟪diffL Wb, z' ω⟫ / tt) • z ω with hf
  have hfi : Integrable f P := (int _ _ z h.gauss.fst.aemeasurable).sub (int _ _ z' h.gauss.snd.aemeasurable)
  have hfv : ∫ ω, f ω ∂P = (2 * coef ts ‖diffL W‖) • diffL W - (2 * coef tt ‖diffL Wb‖) • R (diffL Wb) := by
    rw [hf, integral_sub (int _ _ z h.gauss.fst.aemeasurable) (int _ _ z' h.gauss.snd.aemeasurable),
      (sigmoid_views h ts _).1, (sigmoid_views h tt _).2]
  have val : -(1 / ts) * ∫ ω, f ω j ∂P = twoFieldE R ts tt (diffL W) (diffL Wb) j := by
    rw [proj f hfi, hfv]
    simp only [twoFieldE, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e0 : (fun ω => (softmax (logits ts W (⇑(z ω))) 0 - softmax (logits tt Wb (⇑(z' ω))) 0) * z ω j)
      = fun ω => f ω j := by
    funext ω
    rw [(softmax_two _).1, (softmax_two _).1, logits_two, logits_two]
    simp [hf, sub_mul]
  have e1 : (fun ω => (softmax (logits ts W (⇑(z ω))) 1 - softmax (logits tt Wb (⇑(z' ω))) 1) * z ω j)
      = fun ω => -(f ω j) := by
    funext ω
    rw [(softmax_two _).2, (softmax_two _).2, logits_two, logits_two]
    simp [hf]
    ring
  refine ⟨?_, ?_⟩
  · simp only [field2]
    rw [e0, val]
  · simp only [field2]
    rw [e1, integral_neg, ← val]
    ring

theorem diffL_field2 {R : E →L[ℝ] E} {z z' : Ω → E} (h : Views P R z z') (ts tt : ℝ)
    (W Wb : Fin 2 → Fin d → ℝ) :
    diffL (field2 P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt W Wb)
      = twoFieldE R ts tt (diffL W) (diffL Wb) := by
  ext j
  rw [diffL_apply, (field2_two h ts tt W Wb j).1, (field2_two h ts tt W Wb j).2]
  ring

/-- **Reduction for two prototypes.** Along the head flow `w₁ + w₂` is constant and `w = (w₁ - w₂)/2` solves the
flow in `w`. -/
theorem two_proto_reduction {R : E →L[ℝ] E} {z z' : Ω → E} (h : Views P R z z') (ts tt : ℝ)
    (W : ℝ → Fin 2 → Fin d → ℝ)
    (hW : ∀ t, 0 ≤ t → HasDerivWithinAt W
      (headField P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt (W t)) (Set.Ici 0) t) :
    (∀ t, 0 ≤ t → W t 0 + W t 1 = W 0 0 + W 0 1) ∧ IsSol R ts tt (fun t => diffL (W t)) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · let S : (Fin 2 → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin d → ℝ) 0
        + ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin d → ℝ) 1
    have hS : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => S (W t)) 0 (Set.Ici 0) t := by
      intro t ht
      have := S.hasFDerivAt.comp_hasDerivWithinAt t (hW t ht)
      refine this.congr_deriv ?_
      funext j
      show headField P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt (W t) 0 j
        + headField P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt (W t) 1 j = 0
      rw [headField_eq_field2, (field2_two h ts tt _ _ j).1, (field2_two h ts tt _ _ j).2, add_neg_cancel]
    have := constant_of_has_deriv_right_zero (f := fun t => S (W t)) (a := 0) (b := t)
      (fun s hs => ((hS s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self))
      (fun s hs => (hS s hs.1).mono (Set.Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
    exact this
  · have := (diffL (d := d)).hasFDerivAt.comp_hasDerivWithinAt t (hW t ht)
    refine this.congr_deriv ?_
    rw [headField_eq_field2, diffL_field2 h, twoFieldE_diag]

/-- The EMA head flow for two prototypes and Gaussian whitened views is `emaTwoE` in the difference variables. -/
theorem ema_two_reduction {R : E →L[ℝ] E} {z z' : Ω → E} (h : Views P R z z') (ts tt η : ℝ)
    (p : (Fin 2 → Fin d → ℝ) × (Fin 2 → Fin d → ℝ)) :
    let F := emaField P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt η p
    (diffL F.1, diffL F.2) = emaTwoE R ts tt η (diffL p.1, diffL p.2) := by
  simp only [emaField, emaTwoE, diffL_field2 h, map_smul, map_sub]

end Two

/-! ## Local stability of the EMA flow for two prototypes -/

section Stable

open Matrix DinoTemp.TwoProto ComplexOrder
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of `w ↦ coef τ |w| w` at `r e`: `c` across `e` and `m` along `e`. -/
noncomputable def dG (e : E) (c m : ℝ) : E →L[ℝ] E :=
  c • ContinuousLinearMap.id ℝ E + ((m - c) • innerSL ℝ e).smulRight e

theorem dG_apply (e : E) (c m : ℝ) (x : E) : dG e c m x = c • x + ((m - c) * ⟪e, x⟫) • e := by
  simp [dG]

theorem hasFDerivAt_coef_smul (e : E) (he : ‖e‖ = 1) (τ r : ℝ) (hr : 0 < r) :
    HasFDerivAt (fun w : E => coef τ ‖w‖ • w) (dG e (coef τ r) ((1 / τ) * mom (2 * r / τ))) (r • e) := by
  set b := 2 * r / τ with hb
  set φ' := ∫ x, x * sig'' (b * x) ∂TwoProto.γ with hφ'
  have hmom : mom b = phi b + b * φ' := by
    have h1 := (hasDerivAt_id b).mul (hasDerivAt_phi b)
    have h2 : HasDerivAt psi (1 * phi b + b * φ') b := h1
    rw [(hasDerivAt_psi b).unique h2, one_mul]
  have hc : HasDerivAt (coef τ) ((1 / τ) * (φ' * (2 / τ))) r := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s / τ) (2 / τ) r := by
      simpa using ((hasDerivAt_id r).const_mul 2).div_const τ
    exact ((hasDerivAt_phi b).comp r h1).const_mul (1 / τ)
  have hn0 : ‖r • e‖ = r := by rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one]
  have hn : HasFDerivAt (fun w : E => ‖w‖) (innerSL ℝ e) (r • e) := by
    have h1 := (hasStrictFDerivAt_norm_sq (r • e)).hasFDerivAt.sqrt (by rw [hn0]; positivity)
    have e1 : (fun w : E => Real.sqrt (‖w‖ ^ 2)) = fun w => ‖w‖ :=
      funext fun w => Real.sqrt_sq (norm_nonneg w)
    rw [e1] at h1
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    rw [hn0, Real.sqrt_sq hr.le]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_smul_left, smul_eq_mul,
      nsmul_eq_mul, RCLike.conj_to_real]
    field_simp
    push_cast
    ring
  rw [← hn0] at hc
  have h := (hc.comp_hasFDerivAt (r • e) hn).smul (hasFDerivAt_id (r • e))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  have key : (1 / τ) * (φ' * (2 / τ)) * r = (1 / τ) * mom b - coef τ r := by
    rw [hmom]; unfold coef; rw [← hb, hb]; ring
  rw [dG_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, Function.comp, hn0, id]
  rw [smul_smul]
  congr 2
  rw [← key]; ring

variable [FiniteDimensional ℝ E]

/-- A symmetric operator with positive quadratic form has a positive definite matrix in an orthonormal basis. -/
theorem toMatrix_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) (T : E →ₗ[ℝ] E)
    (hs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) (hp : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) :
    (LinearMap.toMatrix b.toBasis b.toBasis T).PosDef := by
  have ent : ∀ i j, LinearMap.toMatrix b.toBasis b.toBasis T i j = ⟪b i, T (b j)⟫ := fun i j => by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial, ent, ent, real_inner_comm, hs]
  · set v : E := ∑ i, x i • b i with hv
    have hrepr : ∀ i, b.toBasis.repr v i = x i := fun i => by
      have : v = b.toBasis.equivFun.symm x := by
        rw [Module.Basis.equivFun_symm_apply, hv]; simp
      rw [this, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    have hv0 : v ≠ 0 := fun h0 => hx (funext fun i => by rw [← hrepr, h0]; simp)
    have hm := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T v
    have hx' : (⇑(b.toBasis.repr v) : ι → ℝ) = x := funext hrepr
    rw [hx'] at hm
    have : star x ⬝ᵥ (LinearMap.toMatrix b.toBasis b.toBasis T *ᵥ x) = ⟪v, T v⟫ := by
      rw [hm, star_trivial, ← b.sum_inner_mul_inner v (T v)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, real_inner_comm (b i) v,
        show ⟪b i, v⟫ = x i by
          rw [← b.repr_apply_apply, ← b.coe_toBasis_repr_apply]; exact hrepr i]
    rw [this]; exact hp v hv0

/-- Every root of the characteristic polynomial of `(x, y) ↦ (-B x + A y, η (x - y))` has negative real part if
`B` and `B - A` are symmetric with positive quadratic forms and `η > 0`. -/
theorem ema_block_stable (B A : E →ₗ[ℝ] E)
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hBp : ∀ x, x ≠ 0 → 0 < ⟪x, B x⟫) (hBA : ∀ x, x ≠ 0 → ⟪x, A x⟫ < ⟪x, B x⟫)
    (η : ℝ) (hη : 0 < η) (L : E × E →ₗ[ℝ] E × E) (hL : ∀ x y, L (x, y) = (-(B x) + A y, η • (x - y)))
    (l : ℂ) (hl : (L.charpoly.map (algebraMap ℝ ℂ)).IsRoot l) : l.re < 0 := by
  set b := stdOrthonormalBasis ℝ E with hb
  set bb := b.toBasis.prod b.toBasis with hbb
  set Bm := LinearMap.toMatrix b.toBasis b.toBasis B with hBm
  set Am := LinearMap.toMatrix b.toBasis b.toBasis A with hAm
  have hM : LinearMap.toMatrix bb bb L = fromBlocks (-Bm) Am (η • 1) (-(η • 1)) := by
    ext (i | i) (j | j) <;>
      simp [hbb, LinearMap.toMatrix_apply, hL, hBm, hAm, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    all_goals split_ifs <;> simp
  have hBpd : Bm.PosDef := toMatrix_posDef b B hB hBp
  have hdiff : (Bm - Am).PosDef := by
    rw [hBm, hAm, ← map_sub]
    refine toMatrix_posDef b (B - A) (fun x y => ?_) (fun x hx => ?_)
    · rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hB, hA]
    · rw [LinearMap.sub_apply, inner_sub_right]; exact sub_pos.2 (hBA x hx)
  have hroot : (cx (LinearMap.toMatrix bb bb L)).charpoly.IsRoot l := by
    have : cx (LinearMap.toMatrix bb bb L) = (LinearMap.toMatrix bb bb L).map (algebraMap ℝ ℂ) := rfl
    rw [this, Matrix.charpoly_map, LinearMap.charpoly_toMatrix]
    exact hl
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hroot
  obtain ⟨u, hu, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  set x := u ∘ Sum.inl with hx
  set y := u ∘ Sum.inr with hy
  have hcx : cx (LinearMap.toMatrix bb bb L)
      = fromBlocks (-(cx Bm)) (cx Am) ((η : ℂ) • 1) (-((η : ℂ) • 1)) := by
    rw [hM]
    ext (i | i) (j | j) <;> simp [cx, Matrix.one_apply, apply_ite Complex.ofReal]
  have h1 : cx (LinearMap.toMatrix bb bb L) *ᵥ u = l • u := by
    have e : (Matrix.scalar _ l) *ᵥ u = l • u := by
      funext i; rw [Matrix.scalar_apply, mulVec_diagonal]; rfl
    rw [sub_mulVec, e, sub_eq_zero] at h0
    exact h0.symm
  rw [hcx, fromBlocks_mulVec] at h1
  have e1 : -(cx Bm *ᵥ x) + cx Am *ᵥ y = l • x := by
    funext i
    have := congrFun h1 (Sum.inl i)
    simpa [neg_mulVec, hx, hy] using this
  have e2 : (η : ℂ) • (x - y) = l • y := by
    funext i
    have := congrFun h1 (Sum.inr i)
    simp only [Sum.elim_inr, neg_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, ← hx, ← hy] at this
    rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, sub_eq_add_neg, this]
    rfl
  have hxy : (x, y) ≠ 0 := by
    intro h
    refine hu (funext fun i => ?_)
    rcases i with i | i
    · exact congrFun (congrArg Prod.fst h) i
    · exact congrFun (congrArg Prod.snd h) i
  have hsub : cx Bm - cx Am = cx (Bm - Am) := by
    ext i j; simp [cx]
  have hK : (cx Bm - cx Am).PosDef := hsub ▸ cx_posDef _ hdiff
  rcases DinoTemp.ema_eig_re_neg (cx Bm) (cx Am) (cx_posDef _ hBpd).posSemidef hK.posSemidef η hη l x y hxy
      e1 e2 with h | h
  swap
  · exact h
  exfalso
  have hxy' : x = y := by
    rw [h, zero_smul] at e2
    exact sub_eq_zero.1 ((smul_eq_zero.1 e2).resolve_left (by exact_mod_cast hη.ne'))
  have hz : (cx Bm - cx Am) *ᵥ y = 0 := by
    rw [h, zero_smul, hxy', neg_add_eq_sub, sub_eq_zero] at e1
    rw [sub_mulVec, e1, sub_self]
  have hy0 : y = 0 := by
    by_contra hne
    have := hK.dotProduct_mulVec_pos hne
    rw [hz, dotProduct_zero] at this
    exact lt_irrefl _ this
  exact hxy (by rw [hxy', hy0]; rfl)

/-- **The EMA flow for two prototypes is locally stable at `r* e`**: for `τ_t < ρ₁ τ_s`, `ρ₁ < 1` a simple top
eigenvalue of the symmetric `R` with unit eigenvector `e`, there is a unique positive root `r*` of
`ρ₁ ψ(2r/τ_t) = ψ(2r/τ_s)`, `(r* e, r* e)` is an equilibrium, and for every rate `η > 0` every eigenvalue of the
derivative of the EMA field there has negative real part. -/
theorem ema_k2_stable (R : E →L[ℝ] E) (ρ1 ρ2 ts tt : ℝ) (hts : 0 < ts) (htt : 0 < tt) (hρ1 : ρ1 < 1)
    (hsub : tt < ρ1 * ts) (hsym : ∀ x y : E, ⟪R x, y⟫ = ⟪x, R y⟫) (e : E) (he : ‖e‖ = 1)
    (hRe : R e = ρ1 • e) (h21 : ρ2 < ρ1) (hgap : ∀ v : E, ⟪v, e⟫ = 0 → ⟪v, R v⟫ ≤ ρ2 * ‖v‖ ^ 2) :
    ∃ r : ℝ, 0 < r ∧ ρ1 * psi (2 * r / tt) = psi (2 * r / ts) ∧
      (∀ r' : ℝ, 0 < r' → ρ1 * psi (2 * r' / tt) = psi (2 * r' / ts) → r' = r) ∧
      ∀ η : ℝ, 0 < η → emaTwoE R ts tt η (r • e, r • e) = 0 ∧
        ∃ L : E × E →L[ℝ] E × E, HasFDerivAt (emaTwoE R ts tt η) L (r • e, r • e) ∧
          ∀ l : ℂ, (L.toLinearMap.charpoly.map (algebraMap ℝ ℂ)).IsRoot l → l.re < 0 := by
  have hρ0 : 0 < ρ1 := by
    have h := htt.trans hsub
    exact (pos_iff_pos_of_mul_pos h).2 hts
  obtain ⟨r, ⟨hr, hroot⟩, huniq⟩ := fixed_point_unique hρ1 htt hts hsub
  refine ⟨r, hr, hroot, fun r' h1 h2 => huniq r' ⟨h1, h2⟩, fun η hη => ?_⟩
  set cs := coef ts r with hcs
  set ct := coef tt r with hct
  set ms := (1 / ts) * mom (2 * r / ts) with hms
  set mt := (1 / tt) * mom (2 * r / tt) with hmt
  have hpsi : ∀ τ : ℝ, τ ≠ 0 → psi (2 * r / τ) = 2 * r * coef τ r := fun τ hτ => by
    unfold psi coef; field_simp
  have hfix : ρ1 * ct = cs := by
    rw [hpsi tt htt.ne', hpsi ts hts.ne', ← hct, ← hcs] at hroot
    have : 2 * r * (ρ1 * ct - cs) = 0 := by linear_combination hroot
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by positivity))
  have hct0 : 0 < ct := coef_pos htt r
  have hcs0 : 0 < cs := coef_pos hts r
  have hms0 : 0 < ms := mul_pos (by positivity) (mom_pos _)
  have hdown : ρ1 * mt < ms := by
    set x := 2 * r / ts with hx
    set κ := ts / tt with hκ
    have hx0 : 0 < x := by positivity
    have hκ1 : 1 < κ := by
      rw [hκ, one_lt_div htt]
      exact hsub.trans (by have := mul_lt_mul_of_pos_right hρ1 hts; rwa [one_mul] at this)
    have hxx : 2 * r / tt = κ * x := by rw [hκ, hx]; field_simp
    have h := mom_mul_phi_lt hx0 (lt_mul_left hx0 hκ1)
    rw [hxx] at hroot
    unfold psi at hroot
    have hr1 : ρ1 * κ * phi (κ * x) = phi x := by
      have : x * (ρ1 * κ * phi (κ * x) - phi x) = 0 := by linear_combination hroot
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hx0.ne')
    have h2 : ρ1 * κ * mom (κ * x) < mom x := by
      rw [← hr1] at h
      refine lt_of_mul_lt_mul_right ?_ (phi_pos (κ * x)).le
      linear_combination h
    have e1 : ρ1 * mt = (1 / ts) * (ρ1 * κ * mom (κ * x)) := by
      rw [hmt, hxx, hκ]; field_simp
    rw [e1, hms]
    exact mul_lt_mul_of_pos_left h2 (by positivity)
  -- the two operators
  set Bo : E →L[ℝ] E := (2 / ts) • dG e cs ms with hBo
  set Ao : E →L[ℝ] E := (2 / ts) • R.comp (dG e ct mt) with hAo
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have heR : ∀ x : E, ⟪e, R x⟫ = ρ1 * ⟪e, x⟫ := fun x => by
    rw [← hsym, hRe, real_inner_smul_left]
  have hBq : ∀ x y : E, ⟪x, Bo y⟫ = (2 / ts) * (cs * ⟪x, y⟫ + (ms - cs) * ⟪e, x⟫ * ⟪e, y⟫) := fun x y => by
    rw [hBo, ContinuousLinearMap.smul_apply, real_inner_smul_right, dG_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm x e]
    ring
  have hAq : ∀ x y : E, ⟪x, Ao y⟫ = (2 / ts) * (ct * ⟪x, R y⟫ + (mt - ct) * ρ1 * ⟪e, x⟫ * ⟪e, y⟫) := fun x y => by
    rw [hAo, ContinuousLinearMap.smul_apply, real_inner_smul_right, ContinuousLinearMap.comp_apply, dG_apply,
      map_add, map_smul, map_smul, hRe, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm x e]
    ring
  have hBs : ∀ x y : E, ⟪Bo x, y⟫ = ⟪x, Bo y⟫ := fun x y => by
    rw [real_inner_comm, hBq, hBq, real_inner_comm x y]; ring
  have hAs : ∀ x y : E, ⟪Ao x, y⟫ = ⟪x, Ao y⟫ := fun x y => by
    rw [real_inner_comm, hAq, hAq, show ⟪y, R x⟫ = ⟪x, R y⟫ by rw [real_inner_comm, hsym]]; ring
  -- decomposition along `e`
  have dec : ∀ x : E, x ≠ 0 → ∀ a p, a = ⟪e, x⟫ → p = x - a • e →
      ⟪x, x⟫ = a ^ 2 + ‖p‖ ^ 2 ∧ ⟪x, R x⟫ ≤ ρ1 * a ^ 2 + ρ2 * ‖p‖ ^ 2 ∧ (a ≠ 0 ∨ 0 < ‖p‖ ^ 2) := by
    intro x hx a p ha hp
    have hpe : ⟪e, p⟫ = 0 := by rw [hp, inner_sub_right, real_inner_smul_right, hee, ← ha]; ring
    have hpe' : ⟪p, e⟫ = 0 := by rw [real_inner_comm, hpe]
    have hxp : x = a • e + p := by rw [hp]; abel
    refine ⟨?_, ?_, ?_⟩
    · rw [hxp]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hee, hpe, hpe',
        real_inner_self_eq_norm_sq p]
      ring
    · have h1 := hgap p hpe'
      have h2 : ⟪e, R p⟫ = 0 := by rw [heR, hpe, mul_zero]
      have h3 : ⟪p, R e⟫ = 0 := by rw [hRe, real_inner_smul_right, hpe', mul_zero]
      rw [hxp]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, h2, h3, heR e, hee]
      nlinarith
    · by_cases h0 : a = 0
      · refine Or.inr (pow_pos (norm_pos_iff.2 fun h => hx ?_) 2)
        rw [hxp, h0, h, zero_smul, add_zero]
      · exact Or.inl h0
  have hBp : ∀ x : E, x ≠ 0 → 0 < ⟪x, Bo x⟫ := fun x hx => by
    obtain ⟨d1, -, d3⟩ := dec x hx _ _ rfl rfl
    rw [hBq, d1]
    refine mul_pos (by positivity) ?_
    have e1 : cs * (⟪e, x⟫ ^ 2 + ‖x - ⟪e, x⟫ • e‖ ^ 2) + (ms - cs) * ⟪e, x⟫ * ⟪e, x⟫
        = ms * ⟪e, x⟫ ^ 2 + cs * ‖x - ⟪e, x⟫ • e‖ ^ 2 := by ring
    rw [e1]
    rcases d3 with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos hms0 (by positivity)) (mul_nonneg hcs0.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hms0.le (sq_nonneg _)) (mul_pos hcs0 h)
  have hBA : ∀ x : E, x ≠ 0 → ⟪x, Ao x⟫ < ⟪x, Bo x⟫ := fun x hx => by
    obtain ⟨d1, d2, d3⟩ := dec x hx _ _ rfl rfl
    rw [hAq, hBq, d1]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    set a := ⟪e, x⟫
    set q := ‖x - a • e‖ ^ 2 with hq
    have h1 := mul_le_mul_of_nonneg_left d2 hct0.le
    have h2 : 0 < (ms - ρ1 * mt) * a ^ 2 + ct * (ρ1 - ρ2) * q := by
      have p1 : 0 < ms - ρ1 * mt := sub_pos.2 hdown
      have p2 : 0 < ct * (ρ1 - ρ2) := mul_pos hct0 (sub_pos.2 h21)
      rcases d3 with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos p1 (by positivity)) (mul_nonneg p2.le (sq_nonneg _))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg p1.le (sq_nonneg _)) (mul_pos p2 h)
    rw [← hfix]
    nlinarith
  have hfield : twoFieldE R ts tt (r • e) (r • e) = 0 := by
    have hn : ‖r • e‖ = r := by rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one]
    unfold twoFieldE
    rw [hn, ← hcs, ← hct, map_smul, hRe, smul_smul, smul_smul, smul_smul, ← hfix]
    have : ct * r * ρ1 = ρ1 * ct * r := by ring
    rw [this, sub_self, smul_zero]
  refine ⟨?_, ?_⟩
  · simp [emaTwoE, hfield]
  have hGs := hasFDerivAt_coef_smul e he ts r hr
  have hGt := hasFDerivAt_coef_smul e he tt r hr
  rw [← hcs, ← hms] at hGs
  rw [← hct, ← hmt] at hGt
  have h1 : HasFDerivAt (fun p : E × E => coef tt ‖p.2‖ • R p.2)
      ((R.comp (dG e ct mt)).comp (ContinuousLinearMap.snd ℝ E E)) (r • e, r • e) := by
    have := (R.hasFDerivAt.comp (r • e) hGt).comp (r • e, r • e) (hasFDerivAt_snd (𝕜 := ℝ))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    simp [Function.comp]
  have h2 : HasFDerivAt (fun p : E × E => coef ts ‖p.1‖ • p.1)
      ((dG e cs ms).comp (ContinuousLinearMap.fst ℝ E E)) (r • e, r • e) :=
    HasFDerivAt.comp (g := fun w : E => coef ts ‖w‖ • w) (r • e, r • e) hGs
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (r • e, r • e)))
  have h3 := (h1.sub h2).const_smul (2 / ts)
  have h4 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (r • e, r • e))).sub (hasFDerivAt_snd (𝕜 := ℝ))).const_smul η
  have h5 := h3.prodMk h4
  refine ⟨_, h5, fun l hl => ?_⟩
  refine ema_block_stable Bo.toLinearMap Ao.toLinearMap hBs hAs hBp hBA η hη _ (fun x y => ?_) l hl
  refine Prod.ext ?_ (by simp)
  simp [hBo, hAo, smul_sub, neg_add_eq_sub]

end Stable

/-! ## Heads with all rows along one eigenvector -/

section Line

open MeasureTheory ProbabilityTheory Matrix Finset DinoTemp.Lin DinoTemp.TwoProto
open scoped RealInnerProductSpace

variable {K d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `E[X f(Y)] = k E[G f(G)]` for jointly Gaussian centred `(X, Y)` with `Y ∼ N(0, 1)` and `E X Y = k`. -/
theorem gauss_cond {X Y : Ω → ℝ} (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (k : ℝ)
    (hX : ∫ ω, X ω ∂P = 0) (hY : ∫ ω, Y ω ∂P = 0) (hYY : ∫ ω, Y ω * Y ω ∂P = 1)
    (hXY : ∫ ω, X ω * Y ω ∂P = k) (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    ∫ ω, X ω * f (Y ω) ∂P = k * ∫ x, x * f x ∂TwoProto.γ := by
  have hP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hXG : HasGaussianLaw X P := h.fst
  have hYG : HasGaussianLaw Y P := h.snd
  have hYm : AEMeasurable Y P := hYG.aemeasurable
  have hgY : AEStronglyMeasurable (fun ω => f (Y ω)) P :=
    (hf.measurable.comp_aemeasurable hYm).aestronglyMeasurable
  have hYv : Var[Y; P] = 1 := by
    rw [variance_of_integral_eq_zero hYm hY, ← hYY]; simp only [sq]
  have hlaw : P.map Y = TwoProto.γ.map (1 * ·) := by
    rw [hYG.map_eq_gaussianReal, hY, hYv, TwoProto.γ]; simp
  set Z : Ω → ℝ := fun ω => X ω - k * Y ω with hZ
  have hZY : HasGaussianLaw (fun ω => (Z ω, Y ω)) P :=
    h.map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ - k • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hXm : MemLp X 2 P := hXG.memLp_two
  have hYm2 : MemLp Y 2 P := hYG.memLp_two
  have hXi : Integrable X P := hXm.integrable one_le_two
  have hYi : Integrable Y P := hYm2.integrable one_le_two
  have hXYi : Integrable (fun ω => X ω * Y ω) P := hXm.integrable_mul hYm2
  have hYYi : Integrable (fun ω => Y ω * Y ω) P := hYm2.integrable_mul hYm2
  have hZ0 : ∫ ω, Z ω ∂P = 0 := by
    simp only [hZ]
    rw [integral_sub hXi (hYi.const_mul k), integral_const_mul, hX, hY]; ring
  have hZm : MemLp Z 2 P := hXm.sub (hYm2.const_mul k)
  have hcov : cov[Z, Y; P] = 0 := by
    rw [covariance_eq_sub hZm hYm2, hZ0, zero_mul, sub_zero]
    have e1 : (fun ω => (Z * Y) ω) = fun ω => X ω * Y ω - k * (Y ω * Y ω) := by
      funext ω; simp only [Pi.mul_apply, hZ]; ring
    rw [e1, integral_sub hXYi (hYYi.const_mul k), integral_const_mul, hXY, hYY]; ring
  have hind : Z ⟂ᵢ[P] Y := hZY.indepFun_of_covariance_eq_zero hcov
  have hind' : Z ⟂ᵢ[P] (fun ω => f (Y ω)) := hind.comp measurable_id hf.measurable
  have hZi : Integrable Z P := hZm.integrable one_le_two
  have hZg : Integrable (fun ω => Z ω * f (Y ω)) P :=
    hZi.mul_bdd (c := C) hgY (ae_of_all _ fun ω => hC _)
  have hYg : Integrable (fun ω => Y ω * f (Y ω)) P :=
    hYi.mul_bdd (c := C) hgY (ae_of_all _ fun ω => hC _)
  have e2 : (fun ω => X ω * f (Y ω)) = fun ω => Z ω * f (Y ω) + k * (Y ω * f (Y ω)) := by
    funext ω; simp only [hZ]; ring
  rw [e2, integral_add hZg (hYg.const_mul k), integral_const_mul,
    hind'.integral_fun_mul_eq_mul_integral hZi.aestronglyMeasurable hgY, hZ0, zero_mul, zero_add]
  rw [integral_law_scaled (Or.inr hYm) hlaw (fun x => x * f x) (by fun_prop)]
  simp

/-- The head with rows `v_k e`. -/
noncomputable def lineHead (e : E) (v : GradFlow.Head K 1) : Fin K → Fin d → ℝ := fun k j => v k 0 * e j

/-- The coefficients `w_k · e` of the rows. -/
noncomputable def lineCoef (e : E) (W : Fin K → Fin d → ℝ) : GradFlow.Head K 1 := fun k _ => ∑ j, W k j * e j

theorem sum_sq_unit (e : E) (he : ‖e‖ = 1) : ∑ j, e j * e j = 1 := by
  have h := real_inner_self_eq_norm_sq e
  rw [he, PiLp.inner_apply] at h
  simpa [sq] using h

theorem lineCoef_lineHead (e : E) (he : ‖e‖ = 1) (v : GradFlow.Head K 1) : lineCoef e (lineHead e v) = v := by
  funext k i
  rw [Subsingleton.elim i 0]
  unfold lineCoef lineHead
  simp only [mul_assoc, ← Finset.mul_sum, sum_sq_unit e he, mul_one]

theorem logits_line (e : E) (v : GradFlow.Head K 1) (τ : ℝ) (x : E) :
    logits τ (lineHead e v) (⇑x) = fun k => v k 0 * ⟪e, x⟫ / τ := by
  funext k
  unfold logits lineHead
  rw [PiLp.inner_apply, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp; ring

theorem gradF_one (τ : ℝ) (v : GradFlow.Head K 1) (k : Fin K) :
    GradFlow.gradF τ v k 0 = ∫ s, s * DinoTemp.Lin.softmax (fun i => v i 0 * s / τ) k ∂TwoProto.γ := by
  have hc : Continuous fun s : ℝ => s * DinoTemp.Lin.softmax (fun i => v i 0 * s / τ) k :=
    continuous_id.mul ((DinoTemp.Lin.continuous_softmax k).comp
      (by fun_prop : Continuous fun s : ℝ => fun i : Fin K => v i 0 * s / τ))
  unfold GradFlow.gradF GradFlow.γ TwoProto.γ
  have hcomp := integral_comp_eval (μ := fun _ : Fin 1 => gaussianReal 0 1) (i := 0)
    (f := fun s : ℝ => s * DinoTemp.Lin.softmax (fun i => v i 0 * s / τ) k) hc.aestronglyMeasurable
  rw [← hcomp]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have e : (fun i => GradFlow.logits v g i / τ) = fun i => v i 0 * g 0 / τ := by
    funext i; simp [GradFlow.logits]
  simp only [e]
  rw [mul_comm]
  rfl

/-- For Gaussian whitened views with `R e = ρ₁ e`, the head field at a head with all rows along `e` is the
gradient flow field with `ρ = ρ₁`, along `e`. -/
theorem headField_line {R : E →L[ℝ] E} {z z' : Ω → E} (h : Views P R z z') (ρ1 ts tt : ℝ) (e : E)
    (he : ‖e‖ = 1) (hRe : R e = ρ1 • e) (v : GradFlow.Head K 1) :
    headField P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt (lineHead e v)
      = lineHead e (ts⁻¹ • GradFlow.gradPhi ρ1 tt ts v) := by
  have hP : IsProbabilityMeasure P := h.gauss.isProbabilityMeasure
  funext k j
  set a : E := EuclideanSpace.single j (1 : ℝ) with ha
  have haz : ∀ x : E, ⟪a, x⟫ = x j := fun x => by rw [ha, EuclideanSpace.inner_single_left]; simp
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set f : ℝ → ℝ → ℝ := fun τ s => DinoTemp.Lin.softmax (fun i => v i 0 * s / τ) k with hf
  have hfc : ∀ τ, Continuous (f τ) := fun τ =>
    (DinoTemp.Lin.continuous_softmax k).comp
      (by fun_prop : Continuous fun s : ℝ => fun i : Fin K => v i 0 * s / τ)
  have hfb : ∀ τ x, ‖f τ x‖ ≤ 1 := fun τ x => by
    rw [Real.norm_eq_abs]; exact DinoTemp.Lin.abs_softmax_le _ _
  have key : ∀ (y : Ω → E), HasGaussianLaw (fun ω => (z ω, y ω)) P → (∀ b : E, ∫ ω, ⟪b, y ω⟫ ∂P = 0) →
      (∀ b c : E, ∫ ω, ⟪b, y ω⟫ * ⟪c, y ω⟫ ∂P = ⟪b, c⟫) → ∀ (c : ℝ),
      (∫ ω, ⟪a, z ω⟫ * ⟪e, y ω⟫ ∂P = c) → ∀ τ,
      ∫ ω, z ω j * f τ ⟪e, y ω⟫ ∂P = c * GradFlow.gradF τ v k 0 := by
    intro y hg hm hw c hc τ
    have hj : HasGaussianLaw (fun ω => (⟪a, z ω⟫, ⟪e, y ω⟫)) P :=
      hg.map_fun (((innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)))
    have := gauss_cond hj c (h.mean a) (hm e) (by rw [hw, hee]) hc (f τ) (hfc τ) 1 (hfb τ)
    simp only [haz] at this
    rw [this, gradF_one]
  have hzz : HasGaussianLaw (fun ω => (z ω, z ω)) P :=
    h.gauss.map_fun ((ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.fst ℝ E E))
  have hae : ⟪a, e⟫ = e j := haz e
  have s1 := key z hzz h.mean h.white (e j) (by rw [h.white, hae]) ts
  have s2 := key z' h.gauss h.mean' h.white' (ρ1 * e j)
    (by rw [h.cross, hRe, real_inner_smul_right, hae]) tt
  have hzi : Integrable (fun ω => z ω j) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp h.gauss.fst.integrable
  have int : ∀ (τ : ℝ) (y : Ω → E), AEMeasurable y P → Integrable (fun ω => z ω j * f τ ⟪e, y ω⟫) P := by
    intro τ y hy
    refine hzi.mul_bdd (c := 1) ?_ (ae_of_all _ fun ω => hfb τ _)
    exact (((hfc τ).comp (by fun_prop : Continuous fun x : E => ⟪e, x⟫)).measurable.comp_aemeasurable
      hy).aestronglyMeasurable
  have pt : (fun ω => (DinoTemp.Lin.softmax (logits ts (lineHead e v) (⇑(z ω))) k
        - DinoTemp.Lin.softmax (logits tt (lineHead e v) (⇑(z' ω))) k) * z ω j)
      = fun ω => z ω j * f ts ⟪e, z ω⟫ - z ω j * f tt ⟪e, z' ω⟫ := by
    funext ω
    rw [logits_line, logits_line]; simp only [hf]; ring
  unfold headField
  rw [pt, integral_sub (int ts z h.gauss.fst.aemeasurable) (int tt z' h.gauss.snd.aemeasurable), s1, s2]
  simp only [lineHead, GradFlow.gradPhi, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The head field is Lipschitz. -/
theorem headField_lipschitz [IsFiniteMeasure P] (z y : Ω → Fin d → ℝ)
    (hz : ∀ j, MemLp (fun ω => z ω j) 2 P) (hy : ∀ j, MemLp (fun ω => y ω j) 2 P) (ts tt : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W W' : Fin K → Fin d → ℝ,
      ‖headField P z y ts tt W - headField P z y ts tt W'‖ ≤ C * ‖W - W'‖ := by
  have lip : ∀ (p q : Fin K → ℝ) (k : Fin K),
      |DinoTemp.Lin.softmax p k - DinoTemp.Lin.softmax q k| ≤ 2 * ‖p - q‖ := by
    intro p q k
    have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := Set.univ) (C := 2)
      (f := fun x : Fin K → ℝ => DinoTemp.Lin.softmax x k)
      (f' := fun x => DinoTemp.Lin.softmax x k • DinoTemp.Lin.logD x k)
      (fun x _ => (DinoTemp.Lin.hasFDerivAt_softmax_apply x k).hasFDerivWithinAt)
      (fun x _ => by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun u => ?_
        have e : (DinoTemp.Lin.softmax x k • DinoTemp.Lin.logD x k) u = DinoTemp.Lin.softmaxD x u k := by
          rw [DinoTemp.Lin.softmaxD_apply, ContinuousLinearMap.smul_apply, DinoTemp.Lin.logD_apply, smul_eq_mul]
        rw [e, Real.norm_eq_abs]; exact DinoTemp.Lin.abs_softmaxD_le _ _ _)
      convex_univ (Set.mem_univ q) (Set.mem_univ p)
    rwa [Real.norm_eq_abs] at this
  set M : Fin d → Ω → ℝ := fun j ω => (2 / |ts|) * ∑ i, |z ω i * z ω j| + (2 / |tt|) * ∑ i, |y ω i * z ω j|
    with hM
  have hMi : ∀ j, Integrable (M j) P := fun j =>
    ((integrable_finsetSum _ fun i _ => ((hz i).integrable_mul (hz j)).abs).const_mul _).add
      ((integrable_finsetSum _ fun i _ => ((hy i).integrable_mul (hz j)).abs).const_mul _)
  have hM0 : ∀ j ω, 0 ≤ M j ω := fun j ω => by simp only [hM]; positivity
  set c : Fin d → ℝ := fun j => ∫ ω, M j ω ∂P with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => integral_nonneg (hM0 j)
  set C := |1 / ts| * ∑ j, c j with hC
  have hC0 : 0 ≤ C := mul_nonneg (abs_nonneg _) (sum_nonneg fun j _ => hc0 j)
  refine ⟨C, hC0, fun W W' => ?_⟩
  have i : ∀ (V : Fin K → Fin d → ℝ) k j, Integrable (fun ω => (DinoTemp.Lin.softmax (logits ts V (z ω)) k
      - DinoTemp.Lin.softmax (logits tt V (y ω)) k) * z ω j) P := by
    intro V k j
    have zm := aesm_vec fun i => (hz i).aestronglyMeasurable
    have ym := aesm_vec fun i => (hy i).aestronglyMeasurable
    refine ((hz j).integrable one_le_two).bdd_mul (c := 2) (AEStronglyMeasurable.sub ?_ ?_)
      (ae_of_all _ fun ω => ?_)
    · exact ((DinoTemp.Lin.continuous_softmax k).comp (DinoTemp.Lin.continuous_logits ts V)).comp_aestronglyMeasurable zm
    · exact ((DinoTemp.Lin.continuous_softmax k).comp (DinoTemp.Lin.continuous_logits tt V)).comp_aestronglyMeasurable ym
    · refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← one_add_one_eq_two]
      exact add_le_add (DinoTemp.Lin.abs_softmax_le _ _) (DinoTemp.Lin.abs_softmax_le _ _)
  have sub : ∀ (τ : ℝ) (x : Fin d → ℝ), logits τ W x - logits τ W' x = logits τ (W - W') x := by
    intro τ x; funext k
    simp only [logits, Pi.sub_apply, sub_mul, sum_sub_distrib, sub_div]
  have bnd : ∀ k j, ‖headField P z y ts tt W k j - headField P z y ts tt W' k j‖ ≤ C * ‖W - W'‖ := by
    intro k j
    unfold headField
    rw [← mul_sub, ← integral_sub (i W k j) (i W' k j), norm_mul, Real.norm_eq_abs, abs_neg, hC, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : ‖∫ ω, ((DinoTemp.Lin.softmax (logits ts W (z ω)) k - DinoTemp.Lin.softmax (logits tt W (y ω)) k) * z ω j
        - (DinoTemp.Lin.softmax (logits ts W' (z ω)) k - DinoTemp.Lin.softmax (logits tt W' (y ω)) k) * z ω j) ∂P‖
        ≤ ∫ ω, M j ω * ‖W - W'‖ ∂P := by
      refine norm_integral_le_of_norm_le ((hMi j).mul_const _) (ae_of_all _ fun ω => ?_)
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have a1 := (lip (logits ts W (z ω)) (logits ts W' (z ω)) k).trans
        (mul_le_mul_of_nonneg_left ((congrArg norm (sub ts (z ω))).trans_le (norm_logits_le ts (W - W') (z ω))) zero_le_two)
      have a2 := (lip (logits tt W (y ω)) (logits tt W' (y ω)) k).trans
        (mul_le_mul_of_nonneg_left ((congrArg norm (sub tt (y ω))).trans_le (norm_logits_le tt (W - W') (y ω))) zero_le_two)
      have a3 := abs_sub (DinoTemp.Lin.softmax (logits ts W (z ω)) k - DinoTemp.Lin.softmax (logits ts W' (z ω)) k)
        (DinoTemp.Lin.softmax (logits tt W (y ω)) k - DinoTemp.Lin.softmax (logits tt W' (y ω)) k)
      rw [sub_sub_sub_comm] at a3
      refine (mul_le_mul_of_nonneg_right (a3.trans (add_le_add a1 a2)) (abs_nonneg _)).trans_eq ?_
      simp only [hM, abs_mul, ← Finset.sum_mul]
      ring
    rw [integral_mul_const] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact single_le_sum (f := c) (fun j _ => hc0 j) (mem_univ j)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg _))).2 fun k => ?_
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg _))).2 fun j => bnd k j

/-- **Invariance of the heads along `e`.** For Gaussian whitened views with general cross moment `R` and a unit
vector `e` with `R e = ρ₁ e`: at a head with all rows along `e` the head field is the gradient flow field with
`ρ = ρ₁`; every solution of that gradient flow gives a solution of the head flow; and every solution of the head
flow that starts with all rows along `e` keeps this form and its coefficients solve that gradient flow. -/
theorem rank_one_invariant {R : E →L[ℝ] E} {z z' : Ω → E} (h : Views P R z z') (ρ1 ts tt : ℝ) (e : E)
    (he : ‖e‖ = 1) (hRe : R e = ρ1 • e) :
    (∀ v : GradFlow.Head K 1, headField P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt (lineHead e v)
      = lineHead e (ts⁻¹ • GradFlow.gradPhi ρ1 tt ts v)) ∧
    (∀ v : ℝ → GradFlow.Head K 1, GradFlow.IsSolution ρ1 tt ts v → ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun t => lineHead e (v t))
        (headField P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt (lineHead e (v t))) (Set.Ici 0) t) ∧
    (∀ (W : ℝ → Fin K → Fin d → ℝ) (v0 : GradFlow.Head K 1), W 0 = lineHead e v0 →
      (∀ t, 0 ≤ t → HasDerivWithinAt W
        (headField P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt (W t)) (Set.Ici 0) t) →
      (∀ t, 0 ≤ t → W t = lineHead e (lineCoef e (W t))) ∧
      GradFlow.IsSolution ρ1 tt ts (fun t => lineCoef e (W t))) := by
  have hP : IsProbabilityMeasure P := h.gauss.isProbabilityMeasure
  have hfield := fun v : GradFlow.Head K 1 => headField_line h ρ1 ts tt e he hRe v
  set L : GradFlow.Head K 1 →L[ℝ] (Fin K → Fin d → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := lineHead e
      map_add' := fun u v => by funext k j; simp [lineHead, add_mul]
      map_smul' := fun c v => by funext k j; simp [lineHead, mul_assoc] } with hL
  set Cf : (Fin K → Fin d → ℝ) →L[ℝ] GradFlow.Head K 1 := LinearMap.toContinuousLinearMap
    { toFun := lineCoef e
      map_add' := fun U V => by funext k i; simp [lineCoef, add_mul, sum_add_distrib]
      map_smul' := fun c V => by funext k i; simp [lineCoef, mul_assoc, mul_sum] } with hCf
  have hLa : ∀ v, L v = lineHead e v := fun _ => rfl
  have hCa : ∀ W, Cf W = lineCoef e W := fun _ => rfl
  have hCL : ∀ v, Cf (L v) = v := fun v => lineCoef_lineHead e he v
  refine ⟨hfield, fun v hv t ht => ?_, fun W v0 h0 hW => ?_⟩
  · have := L.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)
    rw [hfield]; exact this
  set F := headField (K := K) P (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω)) ts tt with hF
  set Q := ContinuousLinearMap.id ℝ (Fin K → Fin d → ℝ) - L.comp Cf with hQ
  have memz : ∀ (y : Ω → E), HasGaussianLaw y P → ∀ j, MemLp (fun ω => y ω j) 2 P := fun y hy j =>
    (hy.map_fun (EuclideanSpace.proj (𝕜 := ℝ) j)).memLp_two
  obtain ⟨C, hC0, hC⟩ := headField_lipschitz (K := K) (P := P) (fun ω => ⇑(z ω)) (fun ω => ⇑(z' ω))
    (memz z h.gauss.fst) (memz z' h.gauss.snd) ts tt
  have hQv : ∀ V, Q V = V - L (Cf V) := fun V => rfl
  have hQF : ∀ V, Q (F (L (Cf V))) = 0 := fun V => by
    rw [hQv, hLa, hfield, ← hLa, hCL, sub_self]
  have hD : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => Q (W t)) (Q (F (W t))) (Set.Ici 0) t := fun t ht =>
    Q.hasFDerivAt.comp_hasDerivWithinAt t (hW t ht)
  have zero : ∀ t, 0 ≤ t → Q (W t) = 0 := by
    intro t ht
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => Q (W t)) (f' := fun t => Q (F (W t)))
      (δ := 0) (K := ‖Q‖ * C) (ε := 0) (a := 0) (b := t)
      (fun s hs => (hD s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
      (fun s hs => (hD s hs.1).mono (Set.Ici_subset_Ici.2 hs.1))
      (by simp [h0, hQv, ← hLa, hCL])
      (fun s _ => by
        have e1 : Q (F (W s)) = Q (F (W s) - F (L (Cf (W s)))) := by rw [map_sub, hQF, sub_zero]
        rw [add_zero, e1, mul_assoc, hQv (W s)]
        exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC _ _) (norm_nonneg _)))
      t ⟨ht, le_rfl⟩
    rw [gronwallBound_ε0_δ0] at this
    exact norm_le_zero_iff.1 this
  have form : ∀ t, 0 ≤ t → W t = L (Cf (W t)) := fun t ht => sub_eq_zero.1 (zero t ht)
  refine ⟨form, fun t ht => ?_⟩
  have := Cf.hasFDerivAt.comp_hasDerivWithinAt t (hW t ht)
  refine this.congr_deriv ?_
  show Cf (F (W t)) = ts⁻¹ • GradFlow.gradPhi ρ1 tt ts (Cf (W t))
  conv_lhs => rw [form t ht]
  rw [hLa, hfield, ← hLa, hCL]

end Line

/-! ## Equality of the two centred thresholds -/

section Pencil

open Matrix DinoTemp.Lin

variable {d : ℕ}

/-- **Equality of thresholds.** For symmetric `R` with `ρ₁ = sup vᵀRv/|v|² > 0`, the pencil value
`ρ̃₁ = sup vᵀRv/(vᵀ(I + m mᵀ)v)` equals `ρ₁` iff some top eigenvector of `R` is orthogonal to `m`. -/
theorem pencil_eq_iff (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.IsSymm) (m : Fin d → ℝ) (h0 : 0 < rho R 1) :
    rho R (1 + vecMulVec m m) = rho R 1 ↔
      ∃ v : Fin d → ℝ, v ≠ 0 ∧ R *ᵥ v = rho R 1 • v ∧ m ⬝ᵥ v = 0 := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : rho R 1 = 0 := by
        unfold rho
        have e : {r | ∃ v : Fin 0 → ℝ, v ≠ 0 ∧ r = v ⬝ᵥ R *ᵥ v / v ⬝ᵥ (1 : Matrix (Fin 0) (Fin 0) ℝ) *ᵥ v} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun r ⟨v, hv, _⟩ => hv (Subsingleton.elim _ _)
        rw [e, Real.sSup_empty]
      linarith
    · exact hd
  have hsq : ∀ v : Fin d → ℝ, v ⬝ᵥ ((1 + vecMulVec m m) *ᵥ v) = v ⬝ᵥ v + (m ⬝ᵥ v) ^ 2 := fun v => by
    rw [add_mulVec, one_mulVec, dotProduct_add, form_vecMulVec]
  constructor
  · intro h
    have hbdd := rho_attained hd R (1 + vecMulVec m m) (posDef_one_add m)
    obtain ⟨v, hv, hg⟩ := hbdd
    have he : rho R (1 + vecMulVec m m) = (v ⬝ᵥ (R *ᵥ v)) / (v ⬝ᵥ ((1 + vecMulVec m m) *ᵥ v)) := hg.csSup_eq
    have hpos := form_pos (posDef_one_add m) hv
    have hpos1 := form_pos (PosDef.one (n := Fin d) (R := ℝ)) hv
    rw [eq_div_iff hpos.ne', h, hsq] at he
    have h3 := le_rho R 1 PosDef.one v hv
    rw [div_le_iff₀ hpos1, one_mulVec] at h3
    have hm0 : (m ⬝ᵥ v) ^ 2 = 0 :=
      le_antisymm (by
        have : rho R 1 * (m ⬝ᵥ v) ^ 2 ≤ 0 := by nlinarith
        exact nonpos_of_mul_nonpos_right this h0) (sq_nonneg _)
    have hmv : m ⬝ᵥ v = 0 := pow_eq_zero_iff two_ne_zero |>.1 hm0
    refine ⟨v, hv, ?_, hmv⟩
    have hPSD : (rho R 1 • (1 : Matrix (Fin d) (Fin d) ℝ) - R).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · have hRh : R.IsHermitian := by
          unfold IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]; exact hR
        refine IsHermitian.sub ?_ hRh
        unfold IsHermitian
        rw [conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_one]
      · rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        by_cases hx : x = 0
        · simp [hx]
        have h4 := le_rho R 1 PosDef.one x hx
        rw [div_le_iff₀ (form_pos (PosDef.one (n := Fin d) (R := ℝ)) hx), one_mulVec] at h4
        linarith
    have hz : (rho R 1 • (1 : Matrix (Fin d) (Fin d) ℝ) - R) *ᵥ v = 0 := by
      refine (hPSD.dotProduct_mulVec_zero_iff).1 ?_
      rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hm0, add_zero] at he
      linarith
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hz
    exact hz.symm
  · rintro ⟨v, hv, hRv, hmv⟩
    refine le_antisymm (pencil_le_of_nonneg R m h0.le) ?_
    have hvv : 0 < v ⬝ᵥ v := by simpa using form_pos (PosDef.one (n := Fin d) (R := ℝ)) hv
    have h := le_rho R (1 + vecMulVec m m) (posDef_one_add m) v hv
    rwa [hsq, hmv, zero_pow two_ne_zero, add_zero, hRv, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ hvv.ne'] at h

/-- Non-vacuity, both sides: for `R = I` in dimension two and `m = (1, 0) ≠ 0` equality holds; for `R = (1)` in
dimension one and `m = (1)` the two thresholds differ. -/
theorem pencil_eq_nonvacuous :
    (0 < rho (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 ∧
      rho (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 + vecMulVec ![1, 0] ![1, 0]) = rho (1 : Matrix (Fin 2) (Fin 2) ℝ) 1) ∧
    (0 < rho (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ∧
      rho (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 + vecMulVec ![1] ![1]) ≠ rho (1 : Matrix (Fin 1) (Fin 1) ℝ) 1) := by
  have one : ∀ n : ℕ, 0 < n → rho (1 : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
    intro n hn
    obtain ⟨v, hv, hg⟩ := rho_attained hn (1 : Matrix (Fin n) (Fin n) ℝ) 1 PosDef.one
    have he : rho (1 : Matrix (Fin n) (Fin n) ℝ) 1 = (v ⬝ᵥ (1 *ᵥ v)) / (v ⬝ᵥ (1 *ᵥ v)) := hg.csSup_eq
    rw [he, div_self (form_pos PosDef.one hv).ne']
  have h2 := one 2 two_pos
  have h1 := one 1 one_pos
  refine ⟨⟨by rw [h2]; exact one_pos, ?_⟩, ⟨by rw [h1]; exact one_pos, fun h => ?_⟩⟩
  · refine (pencil_eq_iff 1 isSymm_one _ (by rw [h2]; exact one_pos)).2 ⟨![0, 1], ?_, ?_, ?_⟩
    · intro h; simpa using congrFun h 1
    · rw [one_mulVec, h2, one_smul]
    · simp [dotProduct, Fin.sum_univ_two]
  · obtain ⟨v, hv, -, hm⟩ := (pencil_eq_iff 1 isSymm_one _ (by rw [h1]; exact one_pos)).1 h
    refine hv (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    simpa [dotProduct] using hm

end Pencil

/-! ## Instances for two prototypes and for the invariant set -/

section Instances

open MeasureTheory ProbabilityTheory Matrix DinoTemp.Lin DinoTemp.TwoProto
open scoped RealInnerProductSpace

/-- The second basis vector. -/
noncomputable def e1 : E2 := EuclideanSpace.single 1 1

/-- All hypotheses of `ema_k2_stable`, `two_proto_reduction`, `ema_two_reduction` and `rank_one_invariant` hold for
Gaussian views with `R = diag(0.6, 0.8)`, `ρ₁ = 0.8`, `ρ₂ = 0.6`, `τ_s = 0.1`, `τ_t = 0.05`; the head with rows
`± r* e` is then a nonzero constant solution of the head flow. -/
theorem instance_nonvacuous :
    ∃ (R : E2 →L[ℝ] E2) (z z' : E2 × E2 → E2),
      Views ((stdGaussian E2).prod (stdGaussian E2)) R z z' ∧
      (∀ x y : E2, ⟪R x, y⟫ = ⟪x, R y⟫) ∧ ‖e1‖ = 1 ∧ R e1 = (4 / 5 : ℝ) • e1 ∧
      (∀ v : E2, ⟪v, e1⟫ = 0 → ⟪v, R v⟫ ≤ (3 / 5) * ‖v‖ ^ 2) ∧
      ∃ r : ℝ, 0 < r ∧ (4 / 5 : ℝ) * psi (2 * r / (1 / 20)) = psi (2 * r / (1 / 10)) ∧
        ∃ W0 : Fin 2 → Fin 2 → ℝ, W0 ≠ 0 ∧ ∀ t : ℝ, HasDerivWithinAt (fun _ => W0)
          (headField ((stdGaussian E2).prod (stdGaussian E2)) (fun p => ⇑(z p)) (fun p => ⇑(z' p))
            (1 / 10) (1 / 20) W0) (Set.Ici 0) t := by
  have he : ‖e1‖ = 1 := by simp [e1]
  have hRe : diag2 (3 / 5) (4 / 5) e1 = (4 / 5 : ℝ) • e1 := by
    ext i; rw [diag2_apply]; fin_cases i <;> simp [e1]
  have hsym : ∀ x y : E2, ⟪diag2 (3 / 5) (4 / 5) x, y⟫ = ⟪x, diag2 (3 / 5) (4 / 5) y⟫ := diag2_sym _ _
  have hgap : ∀ v : E2, ⟪v, e1⟫ = 0 → ⟪v, diag2 (3 / 5) (4 / 5) v⟫ ≤ (3 / 5) * ‖v‖ ^ 2 := by
    intro v hv
    have h1 : v 1 = 0 := by simpa [inner_E2, e1] using hv
    rw [inner_E2, normSq_E2, diag2_apply, diag2_apply, h1]
    simp; nlinarith
  obtain ⟨r, hr, hroot, -, hst⟩ := ema_k2_stable (diag2 (3 / 5) (4 / 5)) (4 / 5) (3 / 5) (1 / 10) (1 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsym e1 he hRe (by norm_num) hgap
  refine ⟨_, _, _, views_nonvacuous, hsym, he, hRe, hgap, r, hr, hroot, ?_⟩
  have h0 := congrArg Prod.fst (hst 1 one_pos).1
  simp only [emaTwoE, Prod.fst_zero] at h0
  set W0 : Fin 2 → Fin 2 → ℝ := fun k j => (![1, -1] : Fin 2 → ℝ) k * (r • e1) j with hW0
  have hdiff : diffL W0 = r • e1 := by
    ext j
    rw [diffL_apply]
    simp only [hW0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  refine ⟨W0, fun h => ?_, fun t => ?_⟩
  · have h1 := congrFun (congrFun h 0) 1
    simp [hW0, e1] at h1
    exact hr.ne' h1
  · have : headField ((stdGaussian E2).prod (stdGaussian E2)) (fun p => ⇑(p.1))
        (fun p => ⇑(diag2 (3 / 5) (4 / 5) p.1 + diag2 (4 / 5) (3 / 5) p.2)) (1 / 10) (1 / 20) W0 = 0 := by
      funext k j
      have h2 := field2_two views_nonvacuous (1 / 10) (1 / 20) W0 W0 j
      rw [hdiff, h0] at h2
      fin_cases k
      · exact h2.1.trans rfl
      · exact h2.2.trans (by simp)
    rw [this]
    exact hasDerivWithinAt_const _ _ _

end Instances

end DinoTemp.Rest
