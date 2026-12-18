import Mathlib
import U12N_Main

/-!
# Theorem 21(a): a concrete instance and the role of the lower bound for q

Instance: conductor `c = 4`, `n = phi(4) = 2`, `d = 1`, `D = 2`, `q = 3`. The space is `E = C` with the real inner
product, `zeta` is multiplication by `i` (matrix `[[0,-1],[1,0]]` in the basis `1, i`), the module lattice is the ring
of Gaussian integers `Z[i]`, and the output is the basis `1, i`. The finite ring and module of the generator draw
are `Z/2` and `Z/2` (a free module of rank one), for which the proportion of invertible `1 x 1` matrices is `1/2`.
All hypotheses of `theorem21a` hold together (`theorem21a_nonvacuous`).

Failing case (`theorem21a_needs_q`): with `C = 100`, `beta = 1`, `D = 2`, `q = 3` the condition
`q >= C beta D^{1/2} ln D` fails; the hypothesis `ThmAa` holds for the output consisting of two zero vectors, and the
conclusion fails for it. So the lower bound for `q` cannot be dropped.
-/

open Finset Matrix Polynomial
open CycF CycH CycJ

namespace U12N

/-! ## The lattice and the coordinates -/

/-- The Gaussian integers as a sublattice of `C`. -/
def gaussLat : Submodule ℤ ℂ where
  carrier := {z | ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * Complex.I}
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨a + a', b + b', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro k _ ⟨a, b, rfl⟩
    exact ⟨k * a, k * b, by rw [zsmul_eq_mul]; push_cast; ring⟩

/-- A nonzero Gaussian integer has norm at least one. -/
lemma gauss_norm_ge {z : ℂ} (hz : z ∈ gaussLat) (h0 : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨a, b, rfl⟩ := hz
  have hsq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im]
    ring
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨rfl, rfl⟩ := h
    simp at h0
  have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rcases hab with h | h
    · have h2 : (1 : ℤ) ≤ a ^ 2 := by
        have := Int.one_le_abs h
        nlinarith [sq_abs a]
      have h3 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast h2
      nlinarith [sq_nonneg (b : ℝ)]
    · have h2 : (1 : ℤ) ≤ b ^ 2 := by
        have := Int.one_le_abs h
        nlinarith [sq_abs b]
      have h3 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast h2
      nlinarith [sq_nonneg (a : ℝ)]
  by_contra hlt
  push_neg at hlt
  nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I)]

/-- Orthonormal coordinates `z ↦ (Re z, Im z)`. -/
noncomputable def coordC : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFun

lemma coordC_apply (z : ℂ) : coordC z = ![z.re, z.im] := by
  simpa [coordC] using Complex.coe_basisOneI_repr z

lemma coordC_norm (x : ℂ) : ‖x‖ ^ 2 = nsq (coordC x) := by
  rw [coordC_apply, Complex.sq_norm, Complex.normSq_apply]
  simp [nsq, dotProduct, Fin.sum_univ_two]

/-! ## The isometry `zeta`, multiplication by `i` -/

/-- Multiplication by `i` as an additive map. -/
def TI : ℂ →ₗ[ℤ] ℂ where
  toFun z := Complex.I * z
  map_add' x y := mul_add _ _ _
  map_smul' k x := by simp only [RingHom.id_apply, zsmul_eq_mul]; ring

/-- Multiplication by `-i`, the inverse of `TI`. -/
def UI : ℂ →ₗ[ℤ] ℂ where
  toFun z := -Complex.I * z
  map_add' x y := mul_add _ _ _
  map_smul' k x := by simp only [RingHom.id_apply, zsmul_eq_mul]; ring

lemma TI_apply (z : ℂ) : TI z = Complex.I * z := rfl

lemma UI_apply (z : ℂ) : UI z = -Complex.I * z := rfl

lemma TI_UI (x : ℂ) : TI (UI x) = x := by
  rw [UI_apply, TI_apply]
  linear_combination (-x) * Complex.I_sq

lemma gauss_map_TI : gaussLat.map TI ≤ gaussLat := by
  rintro _ ⟨z, ⟨a, b, rfl⟩, rfl⟩
  exact ⟨-b, a, by rw [TI_apply]; push_cast; linear_combination (b : ℂ) * Complex.I_sq⟩

lemma gauss_map_UI : gaussLat.map UI ≤ gaussLat := by
  rintro _ ⟨z, ⟨a, b, rfl⟩, rfl⟩
  exact ⟨b, -a, by rw [UI_apply]; push_cast; linear_combination (-(b : ℂ)) * Complex.I_sq⟩

lemma coordC_TI (x : ℂ) :
    coordC (TI x) = (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ coordC x := by
  rw [coordC_apply, coordC_apply, TI_apply]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma Zrot_orth : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma Zrot_cyc : aeval (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) (cyclotomic 4 ℝ) = 0 := by
  rw [cyclotomic_four_real]
  simp only [map_add, map_pow, aeval_X, map_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## The output `1, i` -/

lemma vstd_mem : ∀ i : Fin 2, (![1, Complex.I] : Fin 2 → ℂ) i ∈ gaussLat := by
  intro i
  fin_cases i
  · exact ⟨1, 0, by simp⟩
  · exact ⟨0, 1, by simp⟩

lemma vstd_norm (i : Fin 2) : ‖(![1, Complex.I] : Fin 2 → ℂ) i‖ = 1 := by
  fin_cases i <;> simp

lemma sqrt_two_ge : 1 ≤ Real.sqrt ((2 : ℕ) : ℝ) := by
  rw [Real.one_le_sqrt]; norm_num

/-- Every vector of `C` lies in the real span of the vectors `1, i` of norm at most `t`, if `t >= 1`. -/
lemma span_std_mem {t : ℝ} (ht : 1 ≤ t) (x : ℂ) :
    x ∈ Submodule.span ℝ {y : ℂ | ∃ i : Fin 2, y = (![1, Complex.I] : Fin 2 → ℂ) i ∧
      ‖(![1, Complex.I] : Fin 2 → ℂ) i‖ ≤ t} := by
  have h1 : (1 : ℂ) ∈ {y : ℂ | ∃ i : Fin 2, y = (![1, Complex.I] : Fin 2 → ℂ) i ∧
      ‖(![1, Complex.I] : Fin 2 → ℂ) i‖ ≤ t} := ⟨0, by simp, by rw [vstd_norm]; exact ht⟩
  have h2 : Complex.I ∈ {y : ℂ | ∃ i : Fin 2, y = (![1, Complex.I] : Fin 2 → ℂ) i ∧
      ‖(![1, Complex.I] : Fin 2 → ℂ) i‖ ≤ t} := ⟨1, by simp, by rw [vstd_norm]; exact ht⟩
  have hx : x = x.re • (1 : ℂ) + x.im • Complex.I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one]
    exact (Complex.re_add_im x).symm
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
    (Submodule.smul_mem _ _ (Submodule.subset_span h2))

lemma approx_gauss {K : ℝ} (hK : 1 ≤ K) :
    ApproxMinima K gaussLat (![1, Complex.I] : Fin 2 → ℂ) := by
  intro t ht
  refine ⟨?_, vecSpan_le_lowSpan _ _ vstd_mem t⟩
  refine Submodule.span_le.mpr ?_
  rintro x ⟨hxΛ, hxt⟩
  by_cases h1 : t < 1
  · have hx0 : x = 0 := by
      by_contra hx0
      have := gauss_norm_ge hxΛ hx0
      linarith
    rw [hx0]
    exact Submodule.zero_mem _
  · push_neg at h1
    have hKt : 1 ≤ K * t := by nlinarith
    exact span_std_mem hKt x

lemma one_le_minK_inst : 1 ≤ minK 2 1 1 2 1 := by
  unfold minK
  have h2 := Real.log_two_gt_d9
  have hs := Real.one_le_sqrt.mpr
    (show (1 : ℝ) ≤ ((2 : ℕ) : ℝ) * Real.log (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 1) by
      norm_num; linarith)
  nlinarith [hs]

lemma good_std : GoodOutMin gaussLat (fun _ _ => (1 : ℝ)) 2 1 1 2 1
    (![1, Complex.I] : Fin 2 → ℂ) := by
  refine ⟨⟨?_, vstd_mem, ?_, ?_⟩, approx_gauss one_le_minK_inst⟩
  · have h := Complex.basisOneI.linearIndependent
    rwa [Complex.coe_basisOneI] at h
  · intro i j _
    simp [vstd_norm]
  · intro L' _ _ x _
    refine span_std_mem ?_ x
    show (1 : ℝ) ≤ 2 * 1 * Real.sqrt ((2 : ℕ) : ℝ) * 1
    have := sqrt_two_ge
    linarith

lemma fail_std : (CycH.Dist.uniform Unit).pr (fun _ : Unit => ¬ GoodOutMin gaussLat (fun _ _ => (1 : ℝ))
    2 1 1 2 1 (![1, Complex.I] : Fin 2 → ℂ)) ≤ (1 / 2 : ℝ) ^ 2 := by
  have h := good_std
  norm_num [CycH.Dist.pr, h]

/-! ## The numerical hypotheses -/

lemma lemma13b_mono {A : Type*} [CommRing A] [Fintype A] {k : ℕ} {b b' : ℝ} (h : Lemma13b A k b)
    (hb : b' ≤ b) : Lemma13b A k b' := le_trans hb h

lemma bound_le_half :
    Real.exp (-(4 * (0 : ℝ))) / (2 * Real.sqrt (Real.log (2 * 3))) ≤ 1 / 2 := by
  have hl : (1 : ℝ) ≤ Real.log (2 * 3) := by
    have h2 := Real.log_two_gt_d9
    have h4 : Real.log 4 ≤ Real.log (2 * 3) := Real.log_le_log (by norm_num) (by norm_num)
    have h4' : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hs : 1 ≤ Real.sqrt (Real.log (2 * 3)) := by
    rw [Real.one_le_sqrt]; exact hl
  simp only [mul_zero, neg_zero, Real.exp_zero]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma hq_inst : (2 : ℝ) * 1 * Real.sqrt ((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ 3 := by
  have h1 : Real.sqrt (2 : ℝ) ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have h2 := Real.log_two_lt_d9
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : Real.sqrt (2 : ℝ) * Real.log 2 ≤ 3 / 2 * 0.6931471808 :=
    mul_le_mul h1 h2.le h3 (by norm_num)
  simp only [Nat.cast_ofNat]
  linarith

lemma hnot_inst : ¬ ((100 : ℝ) * 1 * Real.sqrt ((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ 3) := by
  have h1 := sqrt_two_ge
  have h2 := Real.log_two_gt_d9
  have h4 : 1 * 0.6931471803 ≤ Real.sqrt ((2 : ℕ) : ℝ) * Real.log 2 :=
    mul_le_mul h1 h2.le (by norm_num) (Real.sqrt_nonneg _)
  simp only [Nat.cast_ofNat] at h4 ⊢
  intro h
  linarith

lemma hw_inst : (0 : ℝ) ≤ Real.logb 2 ((4 : ℕ) : ℝ) + 1 := by
  have := Real.logb_nonneg (b := 2) (x := ((4 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  linarith

lemma hlq_inst : Real.log (2 * 3) ≤ ((10 : ℕ) : ℝ) := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 3 by norm_num)
  norm_num at this ⊢
  linarith

/-! ## Non-vacuity and the failing case -/

/-- Non-vacuity of Theorem 21(a): at conductor four with `q = 3` all hypotheses hold together, and the conclusion
is a real statement: `i` acts as an isometry and the basis `1, i` of `Z[i]` is returned with probability at least
`1 - 2^{-2}`. -/
theorem theorem21a_nonvacuous :
    (∀ x : ℂ, ‖TI x‖ = ‖x‖) ∧
    1 - (1 / 2 : ℝ) ^ 2 ≤ (CycH.Dist.uniform Unit).pr
      (fun _ : Unit => GoodOutMin gaussLat (fun _ _ => (1 : ℝ)) 2 1 1 2 1
        (![1, Complex.I] : Fin 2 → ℂ)) := by
  obtain ⟨e, h13half, -⟩ := lemma22_nonvacuous
  have h := theorem21a (E := ℂ) (A := ZMod 2) (V := ZMod 2) (Ω := Unit) (c := 4) (n := 2) (d := 1)
    (D := 2) (hc := by norm_num) (hn := by decide) (hD := by norm_num) (hD2 := le_refl 2)
    (hdim := Complex.finrank_real_complex) (coord := coordC) (hcoord := coordC_norm)
    (Z := !![0, -1; 1, 0]) (hZ := Zrot_orth) (hΦ := Zrot_cyc)
    (T := TI) (U := UI) (hTZ := coordC_TI) (hUT := TI_UI)
    (L := gaussLat) (hLT := gauss_map_TI) (hLU := gauss_map_UI)
    (ηE := fun _ _ => (1 : ℝ)) (hηT := fun _ _ => rfl) (hηU := fun _ _ => rfl)
    (k := 1) (e := e) (C := 2) (Cd := 3) (β := 1) (δ := 1) (q := 3) (w := 0) (m := 1) (s := 10)
    (hC := le_refl _) (hCd := le_refl _) (hβ := le_refl _) (hδ0 := one_pos) (hδ1 := le_refl _)
    (hm := le_refl _) (hq2 := by norm_num) (hq := hq_inst) (hw := hw_inst) (hcn := by norm_num)
    (h13 := lemma13b_mono h13half bound_le_half) (hns := by norm_num) (hDs := by norm_num)
    (hlq := hlq_inst) (hlm := by norm_num)
    (Reduce := True) (Strong := True)
    (Dm := CycH.Dist.uniform Unit) (out := fun _ : Unit => (![1, Complex.I] : Fin 2 → ℂ))
    (plan := ⟨0, 0, 0, 0⟩) (dc := 0) (sc := 0)
    (ct := 0) (et := 0) (cs := 0) (es := 0) (ca := 0) (ea := 0) (cd := 0) (ed := 0) (csc := 0)
    (esc := 0)
    (hdraws := Nat.zero_le _) (hdc := by simp) (hsc := by simp)
    (hDil := fun _ _ => trivial) (hTrial := fun _ _ _ => trivial)
    (hA := fun _ _ _ => fail_std) (hAcost := fun _ _ => ⟨by simp, by simp, by simp⟩)
  exact ⟨h.1, h.2.2.2.1⟩

/-- Without the condition `q >= C beta D^{1/2} ln D` the conclusion fails: for `C = 100`, `beta = 1`, `D = 2`,
`q = 3` the condition is false, `ThmAa` holds for the output of two zero vectors, and the failure probability
bound `2^{-2}` of the conclusion is violated. -/
theorem theorem21a_needs_q :
    ThmAa True True (CycH.Dist.uniform Unit) gaussLat (fun _ _ => (1 : ℝ)) 100 1 1 2 1 3
      (fun _ : Unit => (fun _ : Fin 2 => (0 : ℂ))) ∧
    ¬ ((100 : ℝ) * 1 * Real.sqrt ((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ 3) ∧
    ¬ ((CycH.Dist.uniform Unit).pr (fun _ : Unit => ¬ GoodOutMin gaussLat (fun _ _ => (1 : ℝ))
        100 1 1 2 1 (fun _ : Fin 2 => (0 : ℂ))) ≤ (1 / 2 : ℝ) ^ 2) := by
  refine ⟨fun _ _ hq' => absurd hq' hnot_inst, hnot_inst, ?_⟩
  have hng : ¬ GoodOutMin gaussLat (fun _ _ => (1 : ℝ)) 100 1 1 2 1 (fun _ : Fin 2 => (0 : ℂ)) :=
    fun h => (h.1.1.ne_zero 0) rfl
  intro h
  have h1 : (CycH.Dist.uniform Unit).pr (fun _ : Unit => True) ≤
      (CycH.Dist.uniform Unit).pr (fun _ : Unit => ¬ GoodOutMin gaussLat (fun _ _ => (1 : ℝ))
        100 1 1 2 1 (fun _ : Fin 2 => (0 : ℂ))) :=
    (CycH.Dist.uniform Unit).pr_mono (fun _ _ => hng)
  rw [(CycH.Dist.uniform Unit).pr_true] at h1
  linarith

end U12N
