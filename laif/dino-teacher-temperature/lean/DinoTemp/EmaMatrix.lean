import Mathlib
import DinoTemp.Ema

/-!
# EMA teacher: the eigenvalue count in matrix form

Near an equilibrium the head flow with an EMA teacher of rate `η` linearizes to
`x' = -A_s x + A_t y`, `y' = η (x - y)`, with `A_s` the Hessian form of the student and `A_t` the teacher form.

* `ema_eig_iff`: `(x, y)` is an eigenvector with eigenvalue `l` iff `x = ((η + l)/η) y` and `y` solves the damped
  quadratic problem `l² y + l (η y + A_s y) + η (A_s - A_t) y = 0`.
* `damped_eig_re_neg`: if `A_s` is positive semidefinite, `A_s - A_t` is positive semidefinite (the instantaneous
  Jacobian `A_t - A_s` is negative semidefinite) and `η > 0`, every eigenvalue of the damped problem is `0` or has
  negative real part.
* `damped_zero_semisimple`: no Jordan chain at `0` when `A_s` is positive definite.
* `ema_eig_re_neg`: hence every eigenvalue of the EMA linearization is `0` or has negative real part.
* `ema_unstable`: if `A_s - A_t` takes a negative value, the EMA linearization has an eigenvalue with positive real
  part, assuming the classical instability theorem for fully damped systems (`DampedInstability`).
-/

namespace DinoTemp

open Matrix ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The damped quadratic map `l² y + l (η y + A_s y) + η (A_s - A_t) y`. -/
def dampedQ (As At : Matrix n n ℂ) (η l : ℂ) (y : n → ℂ) : n → ℂ :=
  l ^ 2 • y + l • (η • y + As *ᵥ y) + η • ((As - At) *ᵥ y)

theorem ema_eig_iff (As At : Matrix n n ℂ) (η : ℂ) (hη : η ≠ 0) (l : ℂ) (x y : n → ℂ) :
    (-(As *ᵥ x) + At *ᵥ y = l • x ∧ η • (x - y) = l • y) ↔
      (x = ((η + l) / η) • y ∧ dampedQ As At η l y = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = ((η + l) / η) • y := by
      funext i
      have := congrFun h2 i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
      field_simp
      linear_combination this
    refine ⟨hx, ?_⟩
    subst hx
    funext i
    have := congrFun h1 i
    simp only [dampedQ, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mulVec_smul, sub_mulVec,
      Pi.sub_apply, Pi.zero_apply] at this ⊢
    field_simp at this
    linear_combination -this
  · rintro ⟨hx, hQ⟩
    subst hx
    refine ⟨?_, ?_⟩
    · funext i
      have := congrFun hQ i
      simp only [dampedQ, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mulVec_smul, sub_mulVec,
        Pi.sub_apply, Pi.zero_apply] at this ⊢
      field_simp
      linear_combination -this
    · funext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring

/-- The quadratic form of the damped map. -/
theorem dampedQ_form (As At : Matrix n n ℂ) (η l : ℂ) (y : n → ℂ) :
    star y ⬝ᵥ dampedQ As At η l y =
      l ^ 2 * (star y ⬝ᵥ y) + l * (η * (star y ⬝ᵥ y) + star y ⬝ᵥ (As *ᵥ y))
        + η * (star y ⬝ᵥ ((As - At) *ᵥ y)) := by
  simp only [dampedQ, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem damped_eig_re_neg (As At : Matrix n n ℂ) (hAs : As.PosSemidef) (hK : (As - At).PosSemidef)
    (η : ℝ) (hη : 0 < η) (l : ℂ) (y : n → ℂ) (hy : y ≠ 0)
    (h : dampedQ As At (η : ℂ) l y = 0) : l = 0 ∨ l.re < 0 := by
  by_cases hl : l = 0
  · exact Or.inl hl
  right
  have hform := dampedQ_form As At (η : ℂ) l y
  rw [h, dotProduct_zero] at hform
  have hm : 0 < star y ⬝ᵥ y := by
    simpa using (PosDef.one (n := n) (R := ℂ)).dotProduct_mulVec_pos hy
  have ha : 0 ≤ star y ⬝ᵥ (As *ᵥ y) := hAs.dotProduct_mulVec_nonneg y
  have hk : 0 ≤ star y ⬝ᵥ ((As - At) *ᵥ y) := hK.dotProduct_mulVec_nonneg y
  rw [Complex.pos_iff] at hm
  rw [Complex.nonneg_iff] at ha hk
  set m := star y ⬝ᵥ y with hmdef
  set a := star y ⬝ᵥ (As *ᵥ y)
  set k := star y ⬝ᵥ ((As - At) *ᵥ y)
  have em : m = (m.re : ℂ) := Complex.ext (by simp) (by simp [hm.2])
  have ea : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [ha.2])
  have ek : k = (k.re : ℂ) := Complex.ext (by simp) (by simp [hk.2])
  refine damped_root_re_neg m.re (η * m.re + a.re) (η * k.re) hm.1 (by nlinarith [hm.1, ha.1])
    (by nlinarith [hk.1]) l hl ?_
  rw [em, ea, ek] at hform
  push_cast
  linear_combination -hform

theorem damped_zero_semisimple (As At : Matrix n n ℂ) (hAs : As.PosDef) (hK : (As - At).IsHermitian)
    (η : ℂ) (y₀ y₁ : n → ℂ) (h0 : (As - At) *ᵥ y₀ = 0)
    (h1 : (η • (As - At)) *ᵥ y₁ = -(η • y₀ + As *ᵥ y₀)) (hη : 0 ≤ η) : y₀ = 0 := by
  by_contra hy
  have hpos := hAs.dotProduct_mulVec_pos hy
  have hself : 0 < star y₀ ⬝ᵥ y₀ := by
    simpa using (PosDef.one (n := n) (R := ℂ)).dotProduct_mulVec_pos hy
  have hzero : star y₀ ⬝ᵥ ((η • (As - At)) *ᵥ y₁) = 0 := by
    have hv : star y₀ ᵥ* (As - At) = 0 := by
      have := congrArg star h0
      rw [star_mulVec, hK.eq] at this
      simpa using this
    rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec, hv, zero_dotProduct, smul_zero]
  rw [h1, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul, neg_eq_zero] at hzero
  have : 0 < η * (star y₀ ⬝ᵥ y₀) + star y₀ ⬝ᵥ (As *ᵥ y₀) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hη hself.le) hpos
  rw [hzero] at this
  exact lt_irrefl 0 this

theorem ema_eig_re_neg (As At : Matrix n n ℂ) (hAs : As.PosSemidef) (hK : (As - At).PosSemidef)
    (η : ℝ) (hη : 0 < η) (l : ℂ) (x y : n → ℂ) (hxy : (x, y) ≠ 0)
    (h1 : -(As *ᵥ x) + At *ᵥ y = l • x) (h2 : (η : ℂ) • (x - y) = l • y) : l = 0 ∨ l.re < 0 := by
  have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  obtain ⟨hx, hQ⟩ := (ema_eig_iff As At (η : ℂ) hη' l x y).mp ⟨h1, h2⟩
  have hy : y ≠ 0 := by
    rintro rfl
    apply hxy
    simp [hx]
  exact damped_eig_re_neg As At hAs hK η hη l y hy hQ

/-- The classical instability theorem for fully damped systems (the Kelvin-Tait-Chetaev theorem): if the damping
matrix is positive definite and the stiffness takes a negative value, `l² y + l C y + K y = 0` has a solution with
`Re l > 0`. -/
def DampedInstability (n : Type*) [Fintype n] : Prop :=
  ∀ C K : Matrix n n ℂ, C.PosDef → K.IsHermitian → (∃ z, (star z ⬝ᵥ (K *ᵥ z)).re < 0) →
    ∃ (l : ℂ) (y : n → ℂ), y ≠ 0 ∧ 0 < l.re ∧ l ^ 2 • y + l • (C *ᵥ y) + K *ᵥ y = 0

theorem ema_unstable (hKTC : DampedInstability n) (As At : Matrix n n ℂ) (hAs : As.PosSemidef)
    (hK : (As - At).IsHermitian) (η : ℝ) (hη : 0 < η)
    (hneg : ∃ z, (star z ⬝ᵥ ((As - At) *ᵥ z)).re < 0) :
    ∃ (l : ℂ) (x y : n → ℂ), (x, y) ≠ 0 ∧ 0 < l.re ∧
      -(As *ᵥ x) + At *ᵥ y = l • x ∧ (η : ℂ) • (x - y) = l • y := by
  have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hC : ((η : ℂ) • (1 : Matrix n n ℂ) + As).PosDef :=
    (PosDef.smul (PosDef.one (n := n) (R := ℂ)) (by simpa using hη : (0 : ℂ) < η)).add_posSemidef hAs
  have hKη : ((η : ℂ) • (As - At)).IsHermitian := by
    simpa [IsHermitian, conjTranspose_smul] using congrArg ((η : ℂ) • ·) hK
  obtain ⟨z, hz⟩ := hneg
  obtain ⟨l, y, hy, hl, hQ⟩ := hKTC _ _ hC hKη ⟨z, by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg hη hz⟩
  refine ⟨l, ((η + l) / η) • y, y, by simp [hy], hl, ?_⟩
  have hQ' : dampedQ As At (η : ℂ) l y = 0 := by
    rw [← hQ]
    simp only [dampedQ, add_mulVec, smul_mulVec, one_mulVec, smul_add]
  exact (ema_eig_iff As At (η : ℂ) hη' l _ y).mpr ⟨rfl, hQ'⟩

/-- Non-vacuity: for `n = Unit`, `A_s = 1`, `A_t = 0`, `η = 1` the pair `(0, 1)` is an eigenvector with eigenvalue
`-1`, so the hypotheses of `ema_eig_re_neg` hold. -/
theorem ema_nonvacuous :
    let As : Matrix Unit Unit ℂ := 1
    let At : Matrix Unit Unit ℂ := 0
    As.PosSemidef ∧ (As - At).PosSemidef ∧
      -(As *ᵥ (0 : Unit → ℂ)) + At *ᵥ (fun _ => 1) = (-1 : ℂ) • (0 : Unit → ℂ) ∧
      ((1 : ℝ) : ℂ) • ((0 : Unit → ℂ) - fun _ => 1) = (-1 : ℂ) • (fun _ : Unit => (1 : ℂ)) := by
  refine ⟨PosSemidef.one, by simpa using PosSemidef.one, ?_, ?_⟩
  · funext i; simp
  · funext i; simp

/-- Non-vacuity of `DampedInstability`: it holds in dimension one. -/
theorem dampedInstability_unit : DampedInstability Unit := by
  intro C K hC hK ⟨z, hz⟩
  have hc : 0 < (C () ()).re := by
    have := hC.dotProduct_mulVec_pos (x := fun _ => 1) (by intro h; simpa using congrFun h ())
    have h2 := (Complex.pos_iff.mp this).1
    simpa [dotProduct, mulVec] using h2
  have hkim : (K () ()).im = 0 := by
    have h := (Complex.ext_iff.mp (congrFun (congrFun hK ()) ())).2
    simp [conjTranspose_apply] at h
    linarith
  have hcim : (C () ()).im = 0 := by
    have h := (Complex.ext_iff.mp (congrFun (congrFun hC.isHermitian ()) ())).2
    simp [conjTranspose_apply] at h
    linarith
  have ek : K () () = ((K () ()).re : ℂ) := Complex.ext (by simp) (by simp [hkim])
  have ec : C () () = ((C () ()).re : ℂ) := Complex.ext (by simp) (by simp [hcim])
  have hkre : (K () ()).re < 0 := by
    have hz' : (star (z ()) * (K () () * z ())).re < 0 := by simpa [dotProduct, mulVec] using hz
    have : (star (z ()) * (K () () * z ())).re = (K () ()).re * Complex.normSq (z ()) := by
      rw [ek]
      simp [Complex.mul_re, Complex.normSq_apply]
      ring
    rw [this] at hz'
    by_contra hk
    push Not at hk
    exact absurd hz' (not_lt.mpr (mul_nonneg hk (Complex.normSq_nonneg _)))
  obtain ⟨l, hl, hpos⟩ := (decoupled_unstable_iff (C () ()).re (K () ()).re hc).mpr hkre
  refine ⟨l, fun _ => 1, by intro h; simpa using congrFun h (), hpos, ?_⟩
  funext u
  cases u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.univ_unique,
    Finset.sum_singleton, mul_one, Pi.zero_apply]
  rw [ec, ek]
  linear_combination hl

end DinoTemp
