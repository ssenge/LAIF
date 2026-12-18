import Mathlib
import U11H2_Lattice
import U11H2_Model
import U11H2_Integral

/-!
# Smooth sublattices and the second-moment difference

For a parameter triple with width `σ`, the map `J p = (p, -<p, ū>)` of norm at most
`c̄ = (1 + |||ū|||²)^{1/2}` and a smooth sublattice `X'` of the lattice `X`: if
`σ ≥ √2 κ c̄ s` and `X'` is `s`-smooth, then
`‖Γ J w‖ ≤ 21 m ε'^{κ²} ‖J w‖` for `w` in the span of `X'`, where `ε' = (1+ε)^n - 1 ≤ 1/2`.
The derivation uses the behaviour of smoothness under linear images, the dual mass bound for a
scaled smooth lattice and the bound for the second-moment difference on the span of a
sublattice; these three enter as named hypotheses.
-/

open Real MeasureTheory

noncomputable section

namespace U11H2

/-- The map `J p = (p, -ip p)` from `V` to `V ⊕ W` with the Euclidean norm. -/
def slotJ {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (ip : V →L[ℝ] W) :
    V →L[ℝ] WithLp 2 (V × W) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.id ℝ V).prod (-ip)

section Slot

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem slotJ_norm_sq (ip : V →L[ℝ] W) (p : V) :
    ‖slotJ ip p‖ ^ 2 = ‖p‖ ^ 2 + ‖ip p‖ ^ 2 := by
  have h : slotJ ip p = WithLp.toLp 2 (p, -ip p) := rfl
  rw [h, WithLp.prod_norm_sq_eq_of_L2]
  simp

/-- `‖w‖ ≤ ‖J w‖`. -/
theorem slotJ_low (ip : V →L[ℝ] W) (p : V) : ‖p‖ ≤ ‖slotJ ip p‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [slotJ_norm_sq]
  nlinarith [sq_nonneg ‖ip p‖]

/-- `‖J w‖ ≤ (1 + t²)^{1/2} ‖w‖` when the second component is bounded by `t ‖w‖`. -/
theorem slotJ_up (ip : V →L[ℝ] W) {t : ℝ} (ht : ‖ip‖ ≤ t) (p : V) :
    ‖slotJ ip p‖ ≤ Real.sqrt (1 + t ^ 2) * ‖p‖ := by
  have h0 : 0 ≤ t := (norm_nonneg _).trans ht
  have hip : ‖ip p‖ ≤ t * ‖p‖ := (ip.le_opNorm p).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [slotJ_norm_sq, mul_pow, Real.sq_sqrt (by positivity)]
  have : ‖ip p‖ ^ 2 ≤ (t * ‖p‖) ^ 2 := by gcongr
  nlinarith

end Slot

/-- `c̄ = (1 + |||ū|||²)^{1/2} ≤ √2` when `|||ū||| ≤ 1`. -/
theorem cbar_le_sqrt2 {t : ℝ} (ht : |t| ≤ 1) : Real.sqrt (1 + t ^ 2) ≤ Real.sqrt 2 := by
  apply Real.sqrt_le_sqrt
  have : t ^ 2 ≤ 1 := by
    have := sq_le_one_iff_abs_le_one t |>.2 ht
    exact this
  linarith

section Core

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A parameter triple together with its experiment model: the width `σ`, the map `J : V → E`
with `‖w‖ ≤ ‖J w‖` and `‖J‖ ≤ c̄`, the lattice `X`, the model whose second-moment difference
is `Γ(c)` with acceptance function at least `1/2`, and `σ⁻¹ J X ⊆ Λ(u)`. -/
structure Triple (V E : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] where
  D : Model E
  σ : ℝ
  hσ : 0 < σ
  cbar : ℝ
  J : V →L[ℝ] E
  hJup : ‖J‖ ≤ cbar
  hJlow : ∀ w, ‖w‖ ≤ ‖J w‖
  X : Submodule ℤ V
  hX : IsLat X
  hΛ : ∀ v ∈ X, σ⁻¹ • J v ∈ D.Λ
  hΦ : ∀ g, 1 / 2 ≤ D.Φ g

/-- `ε' = (1 + ε)^n - 1`. -/
def epsP (ε : ℝ) (n : ℕ) : ℝ := (1 + ε) ^ n - 1

theorem Triple.one_half_le_F (t : Triple V E) : 1 / 2 ≤ t.D.F := by
  unfold Model.F
  have hint : Integrable t.D.Φ (Measure.pi fun _ : Fin t.D.m => t.D.μ) := by
    refine Integrable.of_bound t.D.hΦm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(t.D.hΦ01 g).1, (t.D.hΦ01 g).2]
  calc (1 / 2 : ℝ) = ∫ _g, (1 / 2 : ℝ) ∂(Measure.pi fun _ : Fin t.D.m => t.D.μ) := by simp
    _ ≤ _ := integral_mono (integrable_const _) hint (fun g => t.hΦ g)

theorem ofReal_bound (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (21 : ENNReal) * (m : ENNReal) * ENNReal.ofReal a * ENNReal.ofReal b =
      ENNReal.ofReal (21 * m * a * b) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

/-- Proposition 20.9(b) for a parameter triple with smoothness parameter `κ`. -/
theorem prop209b (hLI : LinearImages V E) (hC : Cor54a E) (hL : Lemma205 E)
    (t : Triple V E) {ε s κ : ℝ} {n : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε' : epsP ε n ≤ 1 / 2) (hκ : 1 ≤ κ) (hs : 0 < s)
    (X' : Submodule ℤ V) (hX'X : X' ≤ t.X) (hrk : rk X' ≤ n) (hsm : SmoothAt ε s X')
    (hσ : Real.sqrt 2 * κ * t.cbar * s ≤ t.σ) :
    ∀ w ∈ Submodule.span ℝ (X' : Set V),
      ‖t.D.Γ (t.J w)‖ ≤ 21 * t.D.m * (epsP ε n) ^ (κ ^ 2) * ‖t.J w‖ := by
  by_cases hX0 : ∀ x ∈ X', x = 0
  · intro w hw
    have hsub : Submodule.span ℝ (X' : Set V) ≤ ⊥ := by
      rw [Submodule.span_le]
      intro x hx
      simp [hX0 x hx]
    have : w = 0 := by simpa using hsub hw
    subst this
    simp
  push_neg at hX0
  obtain ⟨x0, hx0X, hx0⟩ := hX0
  have hc1 : 1 ≤ t.cbar := by
    have h1 : ‖x0‖ ≤ ‖t.J x0‖ := t.hJlow x0
    have h2 : ‖t.J x0‖ ≤ ‖t.J‖ * ‖x0‖ := t.J.le_opNorm x0
    have h3 : 0 < ‖x0‖ := norm_pos_iff.2 hx0
    by_contra hlt
    push_neg at hlt
    have : ‖t.J‖ * ‖x0‖ ≤ t.cbar * ‖x0‖ := mul_le_mul_of_nonneg_right t.hJup h3.le
    nlinarith
  have hLat : IsLat X' := isLat_mono hX'X t.hX
  set Λ0 : Submodule ℤ E := imgSub t.J X' with hΛ0
  have hΛ0lat : IsLat Λ0 := imgSub_isLat t.hJlow hLat
  have hΛ0set : (Λ0 : Set E) = t.J '' (X' : Set V) := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_image]
    rw [hΛ0, mem_imgSub]
  have hspan : Submodule.span ℝ (Λ0 : Set E) =
      Submodule.map (t.J : V →ₗ[ℝ] E) (Submodule.span ℝ (X' : Set V)) := by
    rw [hΛ0set, Submodule.map_span]
    rfl
  have hrk0 : rk Λ0 ≤ n := by
    unfold rk
    rw [hspan]
    exact (Submodule.finrank_map_le _ _).trans hrk
  have hrk1 : 1 ≤ rk Λ0 := by
    unfold rk
    apply Submodule.one_le_finrank_iff.2
    intro hbot
    have hmem : t.J x0 ∈ Submodule.span ℝ (Λ0 : Set E) :=
      Submodule.subset_span (by rw [hΛ0set]; exact ⟨x0, hx0X, rfl⟩)
    rw [hbot] at hmem
    have : t.J x0 = 0 := by simpa using hmem
    have h1 := t.hJlow x0
    rw [this, norm_zero] at h1
    exact hx0 (norm_le_zero_iff.1 h1)
  have hsm0 : SmoothAt ε (t.cbar * s) Λ0 := by
    refine hLI ε s t.cbar X' t.J Λ0 hε0 hε1 hs hLat hΛ0lat hsm t.hJup ?_ ?_
    · intro x hx
      rw [hΛ0, mem_imgSub]
      exact ⟨x, hx, rfl⟩
    · intro y hy
      rw [hΛ0set] at hy
      exact Submodule.subset_span hy
  have hκ0 : 0 ≤ κ ^ 2 := by positivity
  have hbase : (1 + ε) ^ rk Λ0 - 1 ≤ epsP ε n := by
    unfold epsP
    have : (1 + ε) ^ rk Λ0 ≤ (1 + ε) ^ n := pow_le_pow_right₀ (by linarith) hrk0
    linarith
  have hbase0 : 0 ≤ (1 + ε) ^ rk Λ0 - 1 := by
    have : 1 ≤ (1 + ε) ^ rk Λ0 := one_le_pow₀ (by linarith)
    linarith
  have hεP0 : 0 ≤ epsP ε n := hbase0.trans hbase
  have hcs : 0 < t.cbar * s := mul_pos (by linarith) hs
  have hσ' : Real.sqrt 2 * κ * (t.cbar * s) ≤ t.σ := by
    rw [← mul_assoc]; exact hσ
  have hrho := hC ε (t.cbar * s) κ t.σ Λ0 hε0 hε1 hcs hκ hΛ0lat hrk1 hsm0 hσ'
  have hpow : ((1 + ε) ^ rk Λ0 - 1) ^ (κ ^ 2) ≤ (epsP ε n) ^ (κ ^ 2) :=
    Real.rpow_le_rpow hbase0 hbase hκ0
  have hle1 : (epsP ε n) ^ (κ ^ 2) ≤ epsP ε n := by
    have h1 : epsP ε n ≤ 1 := by linarith
    have h2 : (1 : ℝ) ≤ κ ^ 2 := by nlinarith
    calc (epsP ε n) ^ (κ ^ 2) ≤ (epsP ε n) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' hεP0 h1 (by norm_num) h2
      _ = epsP ε n := Real.rpow_one _
  set L' : Submodule ℤ E := scaleSub t.σ⁻¹ Λ0 with hL'
  have hL'le : L' ≤ t.D.Λ := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_scaleSub.1 hy
    obtain ⟨x, hx, rfl⟩ := mem_imgSub.1 hz
    exact t.hΛ x (hX'X hx)
  have hρ : rho (Real.sqrt 2) (dualIn L' \ {0}) ≤ ENNReal.ofReal ((epsP ε n) ^ (κ ^ 2)) :=
    hrho.trans (ENNReal.ofReal_le_ofReal (hpow))
  have hρhalf : rho (Real.sqrt 2) (dualIn L' \ {0}) ≤ ENNReal.ofReal (1 / 2) :=
    hρ.trans (ENNReal.ofReal_le_ofReal (hle1.trans hε'))
  have hmain := hL t.D L' hL'le t.one_half_le_F hρhalf
  intro w hw
  have hJw : t.J w ∈ Submodule.span ℝ (L' : Set E) := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      have hmem : t.σ⁻¹ • t.J x ∈ L' := smul_mem_scaleSub (by rw [hΛ0, mem_imgSub]; exact ⟨x, hx, rfl⟩)
      have : t.J x = t.σ • (t.σ⁻¹ • t.J x) := by
        rw [smul_smul, mul_inv_cancel₀ t.hσ.ne', one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have h := hmain (t.J w) hJw
  have h2 : ENNReal.ofReal ‖t.D.Γ (t.J w)‖ ≤
      21 * (t.D.m : ENNReal) * ENNReal.ofReal ((epsP ε n) ^ (κ ^ 2)) * ENNReal.ofReal ‖t.J w‖ := by
    refine h.trans ?_
    gcongr
  rw [ofReal_bound _ _ _ (Real.rpow_nonneg hεP0 _) (norm_nonneg _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- With the factor `ε' κ²` in place of `ε'^{κ²}` (a weaker bound, as `ε' ≤ 1/2`). -/
theorem prop209b_weak (hLI : LinearImages V E) (hC : Cor54a E) (hL : Lemma205 E)
    (t : Triple V E) {ε s κ : ℝ} {n : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε' : epsP ε n ≤ 1 / 2) (hκ : 1 ≤ κ) (hs : 0 < s)
    (X' : Submodule ℤ V) (hX'X : X' ≤ t.X) (hrk : rk X' ≤ n) (hsm : SmoothAt ε s X')
    (hσ : Real.sqrt 2 * κ * t.cbar * s ≤ t.σ) :
    ∀ w ∈ Submodule.span ℝ (X' : Set V),
      ‖t.D.Γ (t.J w)‖ ≤ 21 * t.D.m * (epsP ε n * κ ^ 2) * ‖t.J w‖ := by
  intro w hw
  have h := prop209b hLI hC hL t hε0 hε1 hε' hκ hs X' hX'X hrk hsm hσ w hw
  have hεP0 : 0 ≤ epsP ε n := by
    unfold epsP
    have : 1 ≤ (1 + ε) ^ n := one_le_pow₀ (by linarith)
    linarith
  have h1 : (epsP ε n) ^ (κ ^ 2) ≤ epsP ε n := by
    have h1 : epsP ε n ≤ 1 := by linarith
    have h2 : (1 : ℝ) ≤ κ ^ 2 := by nlinarith
    calc (epsP ε n) ^ (κ ^ 2) ≤ (epsP ε n) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' hεP0 h1 (by norm_num) h2
      _ = epsP ε n := Real.rpow_one _
  have h2 : epsP ε n ≤ epsP ε n * κ ^ 2 :=
    le_mul_of_one_le_right hεP0 (by nlinarith)
  refine h.trans ?_
  gcongr
  exact h1.trans h2

/-- The conclusion for a segment of triples `c_μ`, `0 ≤ μ ≤ h`, that share the width `σ₀`:
`‖Γ_μ J_μ w‖ ≤ 21 m' ε' √2 ‖w‖` for `w` in the span of `X'`. -/
def Prop209bSlot (seg : ℝ → Triple V E) (h : ℝ) (m' : ℕ) (ε' : ℝ)
    (X' : Submodule ℤ V) : Prop :=
  ∀ μ : ℝ, 0 ≤ μ → μ ≤ h → ∀ w ∈ Submodule.span ℝ (X' : Set V),
    ‖(seg μ).D.Γ ((seg μ).J w)‖ ≤ 21 * m' * ε' * Real.sqrt 2 * ‖w‖

/-- Proposition 20.9(b) for a slot segment: `κ = 1`, `s = σ₀/2`, `c̄_μ ≤ √2`. -/
theorem prop209b_slot (hLI : LinearImages V E) (hC : Cor54a E) (hL : Lemma205 E)
    (seg : ℝ → Triple V E) {ε σ₀ h : ℝ} {n m' : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε' : epsP ε n ≤ 1 / 2) (hσ₀ : 0 < σ₀)
    (hm : ∀ μ, 0 ≤ μ → μ ≤ h → (seg μ).D.m = m')
    (hwidth : ∀ μ, 0 ≤ μ → μ ≤ h → (seg μ).σ = σ₀)
    (hcbar : ∀ μ, 0 ≤ μ → μ ≤ h → (seg μ).cbar ≤ Real.sqrt 2)
    (X' : Submodule ℤ V) (hX'X : ∀ μ, 0 ≤ μ → μ ≤ h → X' ≤ (seg μ).X) (hrk : rk X' ≤ n)
    (hsm : SmoothAt ε (σ₀ / 2) X') :
    Prop209bSlot seg h m' (epsP ε n) X' := by
  intro μ hμ0 hμh w hw
  have hs : 0 < σ₀ / 2 := by positivity
  have hc := hcbar μ hμ0 hμh
  have hσ : Real.sqrt 2 * (1 : ℝ) * (seg μ).cbar * (σ₀ / 2) ≤ (seg μ).σ := by
    rw [hwidth μ hμ0 hμh]
    have h2 : Real.sqrt 2 * (seg μ).cbar ≤ Real.sqrt 2 * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (by norm_num)] at h2
    nlinarith
  have h1 := prop209b hLI hC hL (seg μ) hε0 hε1 hε' le_rfl hs X' (hX'X μ hμ0 hμh) hrk hsm hσ w hw
  rw [hm μ hμ0 hμh, show ((1 : ℝ) ^ 2) = 1 by norm_num, Real.rpow_one] at h1
  have hJw : ‖(seg μ).J w‖ ≤ Real.sqrt 2 * ‖w‖ :=
    ((seg μ).J.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (((seg μ).hJup).trans hc) (norm_nonneg _))
  have hεP0 : 0 ≤ epsP ε n := by
    unfold epsP
    have : 1 ≤ (1 + ε) ^ n := one_le_pow₀ (by linarith)
    linarith
  calc ‖(seg μ).D.Γ ((seg μ).J w)‖ ≤ 21 * m' * epsP ε n * ‖(seg μ).J w‖ := h1
    _ ≤ 21 * m' * epsP ε n * (Real.sqrt 2 * ‖w‖) := by gcongr
    _ = 21 * m' * epsP ε n * Real.sqrt 2 * ‖w‖ := by ring

/-- The version with the scaling `κ = e^λ`: for widths `σ_λ ≥ e^λ σ₀` the integral over
`λ ∈ [0, ∞)` of `‖Γ_λ J_λ w‖` is at most `30 m' ε' ‖w‖`. -/
theorem prop209b_lambda (hLI : LinearImages V E) (hC : Cor54a E) (hL : Lemma205 E)
    (seg : ℝ → Triple V E) {ε σ₀ : ℝ} {n m' : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε' : epsP ε n ≤ 1 / 2) (hσ₀ : 0 < σ₀)
    (hm : ∀ l, 0 ≤ l → (seg l).D.m = m')
    (hwidth : ∀ l, 0 ≤ l → Real.exp l * σ₀ ≤ (seg l).σ)
    (hcbar : ∀ l, 0 ≤ l → (seg l).cbar ≤ Real.sqrt 2)
    (X' : Submodule ℤ V) (hX'X : ∀ l, 0 ≤ l → X' ≤ (seg l).X) (hrk : rk X' ≤ n)
    (hsm : SmoothAt ε (σ₀ / 2) X') :
    ∀ w ∈ Submodule.span ℝ (X' : Set V),
      ∫⁻ l in Set.Ici (0 : ℝ), ENNReal.ofReal ‖(seg l).D.Γ ((seg l).J w)‖ ≤
        ENNReal.ofReal (30 * m' * epsP ε n * ‖w‖) := by
  intro w hw
  have hs : 0 < σ₀ / 2 := by positivity
  have hεP0 : 0 ≤ epsP ε n := by
    unfold epsP
    have : 1 ≤ (1 + ε) ^ n := one_le_pow₀ (by linarith)
    linarith
  set C : ℝ := 21 * m' * Real.sqrt 2 * ‖w‖ with hC0
  have hCnn : 0 ≤ C := by positivity
  have hpt : ∀ l, 0 ≤ l → ‖(seg l).D.Γ ((seg l).J w)‖ ≤ C * (epsP ε n) ^ (Real.exp (2 * l)) := by
    intro l hl
    have hc := hcbar l hl
    have hκ : 1 ≤ Real.exp l := Real.one_le_exp hl
    have hσ : Real.sqrt 2 * Real.exp l * (seg l).cbar * (σ₀ / 2) ≤ (seg l).σ := by
      refine le_trans ?_ (hwidth l hl)
      have h2 : Real.sqrt 2 * (seg l).cbar ≤ Real.sqrt 2 * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (by norm_num)] at h2
      have := Real.exp_pos l
      calc Real.sqrt 2 * Real.exp l * (seg l).cbar * (σ₀ / 2)
          = (Real.sqrt 2 * (seg l).cbar) * (Real.exp l * (σ₀ / 2)) := by ring
        _ ≤ 2 * (Real.exp l * (σ₀ / 2)) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = Real.exp l * σ₀ := by ring
    have h1 := prop209b hLI hC hL (seg l) hε0 hε1 hε' hκ hs X' (hX'X l hl) hrk hsm hσ w hw
    rw [hm l hl, show Real.exp l ^ 2 = Real.exp (2 * l) by
      rw [← Real.exp_nat_mul]; norm_num] at h1
    have hJw : ‖(seg l).J w‖ ≤ Real.sqrt 2 * ‖w‖ :=
      ((seg l).J.le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (((seg l).hJup).trans hc) (norm_nonneg _))
    have hr : 0 ≤ (epsP ε n) ^ (Real.exp (2 * l)) := Real.rpow_nonneg hεP0 _
    calc ‖(seg l).D.Γ ((seg l).J w)‖
        ≤ 21 * m' * (epsP ε n) ^ (Real.exp (2 * l)) * ‖(seg l).J w‖ := h1
      _ ≤ 21 * m' * (epsP ε n) ^ (Real.exp (2 * l)) * (Real.sqrt 2 * ‖w‖) := by gcongr
      _ = C * (epsP ε n) ^ (Real.exp (2 * l)) := by rw [hC0]; ring
  have hsqrt : 21 * Real.sqrt 2 ≤ 30 := by
    have : Real.sqrt 2 ≤ 10 / 7 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  calc ∫⁻ l in Set.Ici (0 : ℝ), ENNReal.ofReal ‖(seg l).D.Γ ((seg l).J w)‖
      ≤ ∫⁻ l in Set.Ici (0 : ℝ), ENNReal.ofReal (C * (epsP ε n) ^ (Real.exp (2 * l))) := by
        apply setLIntegral_mono' measurableSet_Ici
        intro l hl
        exact ENNReal.ofReal_le_ofReal (hpt l hl)
    _ ≤ ENNReal.ofReal (30 * m' * epsP ε n * ‖w‖) := by
        rcases hεP0.eq_or_lt with h0 | hpos
        · have hz : ∀ l : ℝ, (epsP ε n) ^ (Real.exp (2 * l)) = 0 := fun l => by
            rw [← h0]; exact Real.zero_rpow (Real.exp_pos _).ne'
          simp [← h0]
        · simp_rw [ENNReal.ofReal_mul hCnn]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          calc ENNReal.ofReal C * ∫⁻ l in Set.Ici (0 : ℝ), ENNReal.ofReal ((epsP ε n) ^ (Real.exp (2 * l)))
              ≤ ENNReal.ofReal C * ENNReal.ofReal (epsP ε n) := by
                gcongr
                exact lintegral_rpow_exp_le hpos hε'
            _ = ENNReal.ofReal (C * epsP ε n) := (ENNReal.ofReal_mul hCnn).symm
            _ ≤ ENNReal.ofReal (30 * m' * epsP ε n * ‖w‖) := by
                apply ENNReal.ofReal_le_ofReal
                have hm0 : (0 : ℝ) ≤ m' := Nat.cast_nonneg _
                have : C * epsP ε n = (21 * Real.sqrt 2) * m' * epsP ε n * ‖w‖ := by
                  rw [hC0]; ring
                rw [this]
                have : 0 ≤ (m' : ℝ) * epsP ε n * ‖w‖ := by positivity
                nlinarith

end Core

end U11H2

end
