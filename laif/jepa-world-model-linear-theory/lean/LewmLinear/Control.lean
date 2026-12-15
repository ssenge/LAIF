import LewmLinear.InverseDyn

/-!
# Theorem 4: the action-covariance term

`Wt At Bt H = ∑_{h<H} At^h Bt Btᵀ (At^h)ᵀ` is the whitened `H`-step controllability matrix and
`TH At Bt U H = ∑_{h<H} ‖Uᵀ At^h Bt‖²_F` the action-covariance term.

* `cov_action`: `TH = tr(Uᵀ Wt U)`.
* `W_le_one`: `0 ⪯ Wt ⪯ 1`.
* `T_max`: the maximum of `TH` over `Uᵀ U = 1` is the sum of the `K` largest eigenvalues of `Wt`.
* `reach_ellipsoid`: the displacements reachable with unit energy form the image of the unit ball under a map `L`
  with `L Lᵀ = Uᵀ Wt U`.
* `T_static`: static directions are not controlled, and the tilted latent has `TH = ε² vᵀ Wt v/(1+ε²)`.
* `mu_threshold`: the scalar weights `w = b² (1 - α^{2H})/(1 - α²) ≥ b²`.
-/

set_option linter.unusedSectionVars false

open Matrix
open scoped MatrixOrder

namespace LewmLinear

variable {d m k : Type*} [Fintype d] [Fintype m] [Fintype k] [DecidableEq d] [DecidableEq m] [DecidableEq k]

/-- The whitened controllability matrix `W̃_H = ∑_{h<H} At^h Bt Btᵀ (At^h)ᵀ`. -/
noncomputable def Wt (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (H : ℕ) : Matrix d d ℝ :=
  ∑ h ∈ Finset.range H, At ^ h * (Bt * Btᵀ) * (At ^ h)ᵀ

/-- The action-covariance term `T_H(U) = ∑_{h=1}^{H} ‖Uᵀ At^{h-1} Bt‖²_F`. -/
noncomputable def TH (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (U : Matrix d k ℝ) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.range H, trace ((Uᵀ * At ^ h * Bt) * (Uᵀ * At ^ h * Bt)ᵀ)

/-- `T_H(U) = tr(Uᵀ W̃_H U)`. -/
theorem cov_action (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (U : Matrix d k ℝ) (H : ℕ) :
    TH At Bt U H = trace (Uᵀ * Wt At Bt H * U) := by
  unfold TH Wt
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

lemma Wt_isHermitian (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (H : ℕ) : (Wt At Bt H).IsHermitian := by
  unfold Wt
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [transpose_mul, Matrix.mul_assoc]

lemma psd_conj_pow {X : Matrix d d ℝ} (hX : X.PosSemidef) (A : Matrix d d ℝ) (h : ℕ) :
    (A ^ h * X * (A ^ h)ᵀ).PosSemidef := by
  have := hX.mul_mul_conjTranspose_same (A ^ h)
  simpa [conjTranspose_eq_transpose_of_trivial] using this

lemma psd_self_mul_transpose' (B : Matrix d m ℝ) : (B * Bᵀ).PosSemidef := by
  have := posSemidef_self_mul_conjTranspose B
  simpa [conjTranspose_eq_transpose_of_trivial] using this

/-- The telescoping identity `1 = (At^H)(At^H)ᵀ + ∑_{h<H} At^h (Bt Btᵀ + Qt) (At^h)ᵀ`. -/
lemma telescope {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) (H : ℕ) :
    (1 : Matrix d d ℝ) = At ^ H * (At ^ H)ᵀ +
      ∑ h ∈ Finset.range H, At ^ h * (Bt * Btᵀ + Qt) * (At ^ h)ᵀ := by
  induction H with
  | zero => simp
  | succ n ih =>
    have e : At ^ n * (At ^ n)ᵀ = At ^ (n + 1) * (At ^ (n + 1))ᵀ + At ^ n * (Bt * Btᵀ + Qt) * (At ^ n)ᵀ := by
      have : At ^ n * (At ^ n)ᵀ = At ^ n * (At * Atᵀ + Bt * Btᵀ + Qt) * (At ^ n)ᵀ := by rw [hW, Matrix.mul_one]
      rw [this, pow_succ, transpose_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [Finset.sum_range_succ]
    calc (1 : Matrix d d ℝ) = At ^ n * (At ^ n)ᵀ + ∑ h ∈ Finset.range n, At ^ h * (Bt * Btᵀ + Qt) * (At ^ h)ᵀ := ih
      _ = _ := by rw [e]; abel

/-- `0 ⪯ W̃_H ⪯ 1`. -/
theorem W_le_one {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) (hQ : Qt.PosSemidef) (H : ℕ) :
    (Wt At Bt H).PosSemidef ∧ (1 - Wt At Bt H).PosSemidef := by
  refine ⟨posSemidef_sum _ fun h _ => psd_conj_pow (psd_self_mul_transpose' Bt) At h, ?_⟩
  have h1 := telescope hW H
  have e : (1 : Matrix d d ℝ) - Wt At Bt H =
      At ^ H * (At ^ H)ᵀ + ∑ h ∈ Finset.range H, At ^ h * Qt * (At ^ h)ᵀ := by
    unfold Wt
    conv_lhs => rw [h1]
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    abel
  rw [e]
  refine PosSemidef.add ?_ (posSemidef_sum _ fun h _ => psd_conj_pow hQ At h)
  have := posSemidef_self_mul_conjTranspose (At ^ H)
  simpa [conjTranspose_eq_transpose_of_trivial] using this

/-- Over all `U` with `Uᵀ U = 1`, `T_H(U)` is at most the sum of the `K` largest eigenvalues of
`W̃_H`, and when `K ≤ d` this value is attained. -/
theorem T_max (hT : TraceExtremal d k) (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (H : ℕ) :
    (∀ U : Matrix d k ℝ, Uᵀ * U = 1 →
      TH At Bt U H ≤ sumLargest (Wt At Bt H) (Wt_isHermitian At Bt H) (Fintype.card k)) ∧
    (Fintype.card k ≤ Fintype.card d →
      ∃ U : Matrix d k ℝ, Uᵀ * U = 1 ∧
        TH At Bt U H = sumLargest (Wt At Bt H) (Wt_isHermitian At Bt H) (Fintype.card k)) := by
  obtain ⟨h1, h2⟩ := hT (Wt At Bt H) (Wt_isHermitian At Bt H)
  refine ⟨fun U hU => ?_, fun hc => ?_⟩
  · rw [cov_action]; exact (h1 U hU).2
  · obtain ⟨U, hU, htr⟩ := (h2 hc).2
    exact ⟨U, hU, by rw [cov_action]; exact htr⟩

/-! ### The reachable set -/

/-- The displacement `∑_h Uᵀ At^{H-1-h} Bt a_h` of the latent produced by the action sequence `a`. -/
noncomputable def disp (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (U : Matrix d k ℝ) (H : ℕ)
    (a : Fin H → m → ℝ) : k → ℝ :=
  ∑ h : Fin H, (Uᵀ * At ^ (H - 1 - (h : ℕ)) * Bt) *ᵥ a h

lemma Wt_conj (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (U : Matrix d k ℝ) (H : ℕ) :
    Uᵀ * Wt At Bt H * U = ∑ h ∈ Finset.range H, (Uᵀ * At ^ h * Bt) * (Uᵀ * At ^ h * Bt)ᵀ := by
  unfold Wt
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- The displacements of the latent over action sequences with `∑ |a_h|² ≤ 1` are the image of the
unit ball under a linear map `L` with `L Lᵀ = Uᵀ W̃_H U`. -/
theorem reach_ellipsoid (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (U : Matrix d k ℝ) (H : ℕ) :
    ∃ L : Matrix k (Fin H × m) ℝ, L * Lᵀ = Uᵀ * Wt At Bt H * U ∧
      {y : k → ℝ | ∃ a : Fin H → m → ℝ, ∑ h, a h ⬝ᵥ a h ≤ 1 ∧ y = disp At Bt U H a} =
        (fun x => L *ᵥ x) '' {x : Fin H × m → ℝ | x ⬝ᵥ x ≤ 1} := by
  let L : Matrix k (Fin H × m) ℝ := Matrix.of fun i p => (Uᵀ * At ^ (H - 1 - (p.1 : ℕ)) * Bt) i p.2
  refine ⟨L, ?_, ?_⟩
  · rw [Wt_conj, ← Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range
      (fun n => (Uᵀ * At ^ (H - 1 - n) * Bt) * (Uᵀ * At ^ (H - 1 - n) * Bt)ᵀ) H]
    ext i i'
    simp only [L, Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, of_apply, Matrix.sum_apply]
  · ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun p => a p.1 p.2, ?_, ?_⟩
      · simpa [dotProduct, Fintype.sum_prod_type] using ha
      · ext i
        simp [disp, L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun h j => x (h, j), ?_, ?_⟩
      · simpa [dotProduct, Fintype.sum_prod_type] using hx
      · ext i
        simp [disp, L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

/-! ### Static directions -/

lemma pow_transpose_static {At : Matrix d d ℝ} {u : d → ℝ} (hs : Atᵀ *ᵥ u = u) (h : ℕ) :
    (At ^ h)ᵀ *ᵥ u = u := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, transpose_mul, ← Matrix.mulVec_mulVec, ih, hs]

/-- For a static direction `u`, `W̃_H u = 0`, and for the tilted unit vector `u_ε`,
`u_εᵀ W̃_H u_ε = ε² vᵀ W̃_H v/(1+ε²)`. -/
theorem T_static {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) (hQ : Qt.PosSemidef) {u : d → ℝ} (hu : u ⬝ᵥ u = 1)
    (hs : Atᵀ *ᵥ u = u) (H : ℕ) (v : d → ℝ) :
    Wt At Bt H *ᵥ u = 0 ∧
    ∀ ε : ℝ, uEps u v ε ⬝ᵥ (Wt At Bt H *ᵥ uEps u v ε) = ε ^ 2 / (1 + ε ^ 2) * (v ⬝ᵥ (Wt At Bt H *ᵥ v)) := by
  obtain ⟨hB, -, -⟩ := static_dir hW hQ hu hs
  have h0 : Wt At Bt H *ᵥ u = 0 := by
    unfold Wt
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [← Matrix.mulVec_mulVec, pow_transpose_static hs, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB]
    simp
  refine ⟨h0, fun ε => ?_⟩
  have hsym : (Wt At Bt H)ᵀ = Wt At Bt H := by
    have := Wt_isHermitian At Bt H
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have h1 : u ⬝ᵥ (Wt At Bt H *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, h0, zero_dotProduct]
  have h2 : v ⬝ᵥ (Wt At Bt H *ᵥ u) = 0 := by rw [h0, dotProduct_zero]
  have h3 : u ⬝ᵥ (Wt At Bt H *ᵥ u) = 0 := by rw [h0, dotProduct_zero]
  simp only [uEps, mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_add, dotProduct_add, add_dotProduct,
    smul_eq_mul, h1, h2, h3]
  have hq := sq_inv ε
  generalize (Real.sqrt (1 + ε ^ 2))⁻¹ = s at *
  generalize v ⬝ᵥ (Wt At Bt H *ᵥ v) = w at *
  calc _ = s * s * (ε ^ 2 * w) := by ring
    _ = _ := by rw [hq]; field_simp

/-! ### Scalar modes -/

/-- For a scalar mode with `|α| < 1`, `b > 0`, `q ≥ 0` and `H ≥ 1`: the weight
`w = ∑_{h<H} (α^h b)²` equals `b² (1 - α^{2H})/(1 - α²)`, satisfies `w ≥ b²`, `q/w ≤ q/b²`, and
`q/b² = λ/(2(1+α))` for `λ = 2(1+α)q/b²`; the mode is kept (`q - μ w < 0`) iff `μ > q/w`. -/
theorem mu_threshold {α b q : ℝ} {H : ℕ} (hH : 1 ≤ H) (hb : 0 < b) (hq : 0 ≤ q) (hα : |α| < 1) :
    ∑ h ∈ Finset.range H, (α ^ h * b) ^ 2 = b ^ 2 * (1 - α ^ (2 * H)) / (1 - α ^ 2) ∧
    b ^ 2 ≤ b ^ 2 * (1 - α ^ (2 * H)) / (1 - α ^ 2) ∧
    q / (b ^ 2 * (1 - α ^ (2 * H)) / (1 - α ^ 2)) ≤ q / b ^ 2 ∧
    q / b ^ 2 = lamThr α b q / (2 * (1 + α)) ∧
    (∀ μ : ℝ, q - μ * (b ^ 2 * (1 - α ^ (2 * H)) / (1 - α ^ 2)) < 0 ↔
      q / (b ^ 2 * (1 - α ^ (2 * H)) / (1 - α ^ 2)) < μ) := by
  have hα1 : 0 < 1 - α := by have := (abs_lt.mp hα).2; linarith
  have hα2 : 0 < 1 + α := by have := (abs_lt.mp hα).1; linarith
  have hα3 : 0 < 1 - α ^ 2 := by nlinarith
  have hb2 : 0 < b ^ 2 := by positivity
  have hgeom : ∑ h ∈ Finset.range H, (α ^ h * b) ^ 2 = b ^ 2 * (1 - α ^ (2 * H)) / (1 - α ^ 2) := by
    have : ∀ h : ℕ, (α ^ h * b) ^ 2 = b ^ 2 * (α ^ 2) ^ h := fun h => by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm h 2]; ring
    simp only [this]
    rw [← Finset.mul_sum, geom_sum_eq (by nlinarith [sq_nonneg α] : α ^ 2 ≠ 1), ← pow_mul]
    field_simp
    have hne : α ^ 2 - 1 ≠ 0 := by linarith
    rw [div_eq_iff hne]; ring
  have hw : b ^ 2 ≤ ∑ h ∈ Finset.range H, (α ^ h * b) ^ 2 := by
    have h0 : (0 : ℕ) ∈ Finset.range H := Finset.mem_range.mpr hH
    have := Finset.single_le_sum (f := fun h : ℕ => (α ^ h * b) ^ 2) (fun h _ => sq_nonneg _) h0
    simpa using this
  rw [← hgeom]
  have hwpos : 0 < ∑ h ∈ Finset.range H, (α ^ h * b) ^ 2 := lt_of_lt_of_le hb2 hw
  refine ⟨rfl, hw, div_le_div_of_nonneg_left hq hb2 hw, ?_, fun μ => ?_⟩
  · rw [lamThr]; field_simp
  · rw [div_lt_iff₀ hwpos]; constructor <;> intro h <;> linarith

/-! ### Non-vacuity -/

lemma Wt_ex : Wt exA exB 2 = !![(0 : ℝ), 0; 0, 1 / 4] := by
  unfold Wt
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one,
    Matrix.one_mul, transpose_one, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exA, exB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num

/-- **Non-vacuity of `cov_action`.** In the world `exA, exB, exQ` with `H = 2`, the latent along the second
coordinate has `T_H = 1/4` and the static latent has `T_H = 0`; both equal `tr(Uᵀ W̃ U)`. -/
theorem cov_action_nonvacuous :
    Wt exA exB 2 = !![(0 : ℝ), 0; 0, 1 / 4] ∧
    TH exA exB !![(0 : ℝ); 1] 2 = 1 / 4 ∧ trace ((!![(0 : ℝ); 1])ᵀ * Wt exA exB 2 * !![(0 : ℝ); 1]) = 1 / 4 ∧
    TH exA exB exU 2 = 0 ∧ trace (exUᵀ * Wt exA exB 2 * exU) = 0 := by
  have h1 : TH exA exB !![(0 : ℝ); 1] 2 = 1 / 4 := by
    rw [cov_action, Wt_ex]
    simp [trace_fin_one, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : TH exA exB exU 2 = 0 := by
    rw [cov_action, Wt_ex]
    simp [exU, trace_fin_one, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨Wt_ex, h1, ?_, h2, ?_⟩
  · rw [← cov_action]; exact h1
  · rw [← cov_action]; exact h2

/-- **Non-vacuity of `W_le_one`.** In the world `exA, exB, exQ`, `W̃_2 = diag(0, 1/4)` is strictly between `0` and
`1`, and the hypotheses hold. -/
theorem W_le_one_nonvacuous :
    exA * exAᵀ + exB * exBᵀ + exQ = 1 ∧ exQ.PosSemidef ∧
    (Wt exA exB 2).PosSemidef ∧ (1 - Wt exA exB 2).PosSemidef ∧ Wt exA exB 2 ≠ 0 ∧ Wt exA exB 2 ≠ 1 := by
  obtain ⟨h1, hQ, -⟩ := loss_zero_iff_nonvacuous
  obtain ⟨hp, hq⟩ := W_le_one h1 hQ 2
  refine ⟨h1, hQ, hp, hq, ?_, ?_⟩
  · intro h; have := congrFun (congrFun h 1) 1; rw [Wt_ex] at this; simp at this
  · intro h; have := congrFun (congrFun h 0) 0; rw [Wt_ex] at this; simp at this

/-- **Non-vacuity of `T_max`.** In the scalar world `At = Bt = 1/2` with `H = 1`: `W̃_1 = 1/4`, the extremal
property holds for `d = k = 1`, the maximum `1/4` is attained, and `T_1(1) = 1/4`. -/
theorem T_max_nonvacuous :
    TraceExtremal (Fin 1) (Fin 1) ∧ Wt !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] 1 = !![(1 / 4 : ℝ)] ∧
    sumLargest (Wt !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] 1) (Wt_isHermitian _ _ 1) (Fintype.card (Fin 1)) = 1 / 4 ∧
    TH !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 1 / 4 ∧
    (∃ U : Matrix (Fin 1) (Fin 1) ℝ, Uᵀ * U = 1 ∧ TH !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] U 1 =
      sumLargest (Wt !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] 1) (Wt_isHermitian _ _ 1) (Fintype.card (Fin 1))) := by
  have hW : Wt !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] 1 = !![(1 / 4 : ℝ)] := by
    unfold Wt
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]; norm_num
  have hs : sumLargest (Wt !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] 1) (Wt_isHermitian _ _ 1) (Fintype.card (Fin 1)) = 1 / 4 := by
    rw [Fintype.card_fin, sumLargest_fin_one, hW]; simp
  have h1 : TH !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 1 / 4 := by
    rw [cov_action, hW]; simp [trace_fin_one]
  refine ⟨traceExtremal_fin_one, hW, hs, h1, ?_⟩
  exact ((T_max traceExtremal_fin_one _ _ 1).2 (le_refl _))

/-- **Non-vacuity of `reach_ellipsoid`.** In the scalar world `At = Bt = 1/2` with `H = 1`, `U = 1`: the reachable
set is `{|y| ≤ 1/2}`: the displacement `1/2` is reached and `1` is not, and the Gram matrix is `1/4`. -/
theorem reach_ellipsoid_nonvacuous :
    (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * Wt !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] 1 * 1 = !![(1 / 4 : ℝ)] ∧
    (∃ a : Fin 1 → Fin 1 → ℝ, ∑ h, a h ⬝ᵥ a h ≤ 1 ∧
      ![(1 / 2 : ℝ)] = disp !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 a) ∧
    ¬ ∃ a : Fin 1 → Fin 1 → ℝ, ∑ h, a h ⬝ᵥ a h ≤ 1 ∧
      ![(1 : ℝ)] = disp !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 a := by
  refine ⟨?_, ⟨fun _ _ => 1, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, hW, -⟩ := T_max_nonvacuous
    rw [hW]; simp
  · simp [dotProduct]
  · ext i; fin_cases i
    simp [disp, Matrix.mulVec, dotProduct]
  · rintro ⟨a, ha, h⟩
    have h0 := congrFun h 0
    simp [disp, Matrix.mulVec, dotProduct] at h0 ha
    nlinarith [sq_nonneg (a 0 0 - 1), sq_nonneg (a 0 0 + 1)]

/-- **Non-vacuity of `T_static`.** In the world `exA, exB, exQ`, `u = e₁` is static, `v = e₂`, `vᵀ W̃_2 v = 1/4`, and
`u_εᵀ W̃_2 u_ε = ε²/(4(1+ε²))`. -/
theorem T_static_nonvacuous :
    exA * exAᵀ + exB * exBᵀ + exQ = 1 ∧ exQ.PosSemidef ∧ exAᵀ *ᵥ ![(1 : ℝ), 0] = ![(1 : ℝ), 0] ∧
    Wt exA exB 2 *ᵥ ![(1 : ℝ), 0] = 0 ∧ (![(0 : ℝ), 1] ⬝ᵥ (Wt exA exB 2 *ᵥ ![(0 : ℝ), 1]) = 1 / 4) ∧
    ∀ ε : ℝ, uEps ![(1 : ℝ), 0] ![(0 : ℝ), 1] ε ⬝ᵥ (Wt exA exB 2 *ᵥ uEps ![(1 : ℝ), 0] ![(0 : ℝ), 1] ε) =
      ε ^ 2 / (1 + ε ^ 2) * (1 / 4) := by
  obtain ⟨h1, hQ, hu, hs, -, -⟩ := static_dir_nonvacuous
  have hv : (![(0 : ℝ), 1] ⬝ᵥ (Wt exA exB 2 *ᵥ ![(0 : ℝ), 1]) = 1 / 4) := by
    rw [Wt_ex]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨h0, hε⟩ := T_static h1 hQ hu hs 2 ![(0 : ℝ), 1]
  refine ⟨h1, hQ, hs, h0, hv, fun ε => ?_⟩
  rw [hε ε, hv]

/-- **Non-vacuity of `mu_threshold`.** For `α = b = q = 1/2` and `H = 2`: `w = 5/16 > b² = 1/4`, `q/w = 8/5 < q/b² = 2`. -/
theorem mu_threshold_nonvacuous :
    (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 + 1 / 2 = 1 ∧
    (1 / 2 : ℝ) ^ 2 * (1 - (1 / 2) ^ (2 * 2)) / (1 - (1 / 2) ^ 2) = 5 / 16 ∧
    (1 / 2 : ℝ) / (5 / 16) = 8 / 5 ∧ (1 / 2 : ℝ) / (1 / 2) ^ 2 = 2 ∧ (8 / 5 : ℝ) < 2 ∧
    (1 / 2 : ℝ) / ((1 / 2) ^ 2 * (1 - (1 / 2) ^ (2 * 2)) / (1 - (1 / 2) ^ 2)) ≤ (1 / 2) / (1 / 2) ^ 2 := by
  have h := mu_threshold (α := 1 / 2) (b := 1 / 2) (q := 1 / 2) (H := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [abs_of_pos])
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, h.2.2.1⟩

end LewmLinear
