import Mathlib

/-!
# The threshold from the second-order expansion (Corollaries 4 and 6)

`Ex n ν` is the mean excess risk of masked reconstruction with `n` samples and nuisance level `ν`. The expansion
`Ex n ν = c / n + Ψ(ν / n) + R` with `|R| ≤ C (ν / n² + 1 / n²)` and the small-argument form
`|Ψ(τ) − κ τ²| ≤ C τ³` are taken as hypotheses (`MaskedExpansion`, `PsiQuadratic`). From them the threshold
statement follows by elementary inequalities, with the explicit constant `C' = C · max(1, 1/κ)`.
-/

set_option linter.unusedVariables false

namespace MaskThr

/-- **Expansion of the mean excess** (the form of the scaling law): for all `n ≥ n₀` and `ν ≥ 0`,
`|Ex n ν − c / n − Ψ(ν / n)| ≤ C (ν / n² + 1 / n²)`. -/
def MaskedExpansion (Ex : ℕ → ℝ → ℝ) (Ψ : ℝ → ℝ) (c C : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → ∀ ν : ℝ, 0 ≤ ν → |Ex n ν - c / n - Ψ (ν / n)| ≤ C * (ν / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2)

/-- **Small-argument form of the limit profile:** `|Ψ(τ) − κ τ²| ≤ C τ³` for all `τ ≥ 0`. -/
def PsiQuadratic (Ψ : ℝ → ℝ) (κ C : ℝ) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → |Ψ τ - κ * τ ^ 2| ≤ C * τ ^ 3

/-- The explicit constant `C' = C · max(1, 1/κ)`. -/
noncomputable def threshC (C κ : ℝ) : ℝ := C * max 1 κ⁻¹

theorem threshC_ge {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) : C ≤ threshC C κ ∧ C ≤ κ * threshC C κ := by
  unfold threshC
  refine ⟨?_, ?_⟩
  · exact le_mul_of_one_le_right hC (le_max_left _ _)
  · have : κ * max 1 κ⁻¹ ≥ 1 := by
      have h1 : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ.ne'
      calc (1 : ℝ) = κ * κ⁻¹ := h1.symm
        _ ≤ κ * max 1 κ⁻¹ := by gcongr; exact le_max_right _ _
    calc C = C * 1 := (mul_one C).symm
      _ ≤ C * (κ * max 1 κ⁻¹) := by gcongr
      _ = κ * (C * max 1 κ⁻¹) := by ring

/-- The two-sided bound on the excess in the variables `t = ν / n` and `n`, multiplied by `n²`. -/
theorem excess_two_sided {Ex : ℕ → ℝ → ℝ} {Ψ : ℝ → ℝ} {c C κ : ℝ} {n₀ : ℕ} (hME : MaskedExpansion Ex Ψ c C n₀)
    (hΨ : PsiQuadratic Ψ κ C) {n : ℕ} (hn : n₀ ≤ n) (hn1 : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (n : ℝ) ^ 2 * (Ex n (t * n) - c / n - κ * t ^ 2) ≤ C * t ^ 3 * (n : ℝ) ^ 2 + C * (t * n + 1) ∧
    -(C * t ^ 3 * (n : ℝ) ^ 2 + C * (t * n + 1)) ≤ (n : ℝ) ^ 2 * (Ex n (t * n) - c / n - κ * t ^ 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 := hME n hn (t * n) (by positivity)
  have h2 := hΨ t ht
  have e : t * n / n = t := by field_simp
  rw [e] at h1
  rw [abs_le] at h1 h2
  have hR : C * (t * n / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = C * (t * n + 1) := by
    field_simp
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  constructor
  · have : Ex n (t * n) - c / n - κ * t ^ 2 ≤ C * (t * n / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2) + C * t ^ 3 := by
      linarith [h1.2, h2.2]
    have := mul_le_mul_of_nonneg_left this hn2.le
    nlinarith [hR]
  · have : -(C * (t * n / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2) + C * t ^ 3) ≤ Ex n (t * n) - c / n - κ * t ^ 2 := by
      linarith [h1.1, h2.1]
    have := mul_le_mul_of_nonneg_left this hn2.le
    nlinarith [hR]

/-- **Corollary 6(b), necessity.** If masked reconstruction attains `Ex ≤ (1 + η) c / n`, then
`η c n ≥ κ ν² (1 − C' ν / n) − C' (1 + ν)` with `C' = C max(1, 1/κ)`. -/
theorem threshold_necessary {Ex : ℕ → ℝ → ℝ} {Ψ : ℝ → ℝ} {c C κ : ℝ} {n₀ : ℕ}
    (hME : MaskedExpansion Ex Ψ c C n₀) (hΨ : PsiQuadratic Ψ κ C) (hκ : 0 < κ) (hC : 0 ≤ C) {n : ℕ}
    (hn : n₀ ≤ n) (hn1 : 1 ≤ n) {ν : ℝ} (hν : 0 ≤ ν) {η : ℝ} (h : Ex n ν ≤ (1 + η) * c / n) :
    κ * ν ^ 2 * (1 - threshC C κ * ν / n) - threshC C κ * (1 + ν) ≤ η * c * n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ ν = t * n := ⟨ν / n, by positivity, by field_simp⟩
  obtain ⟨hlo, hhi⟩ := excess_two_sided hME hΨ hn hn1 ht
  obtain ⟨hC1, hC2⟩ := threshC_ge hC hκ
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hh : (n : ℝ) ^ 2 * (Ex n (t * n) - c / n - κ * t ^ 2) ≤ (n : ℝ) ^ 2 * (η * c / n - κ * t ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hn2.le
    have : (1 + η) * c / n = c / n + η * c / n := by ring
    linarith
  have e1 : (n : ℝ) ^ 2 * (η * c / n - κ * t ^ 2) = η * c * n - κ * t ^ 2 * (n : ℝ) ^ 2 := by
    field_simp
  have e2 : κ * (t * n) ^ 2 * (1 - threshC C κ * (t * n) / n) = κ * t ^ 2 * (n : ℝ) ^ 2 -
      κ * threshC C κ * t ^ 3 * (n : ℝ) ^ 2 := by
    field_simp
  have hp : 0 ≤ t ^ 3 * (n : ℝ) ^ 2 := by positivity
  have hq : 0 ≤ t * n + 1 := by positivity
  rw [e2]
  nlinarith [mul_le_mul_of_nonneg_right hC2 hp, mul_le_mul_of_nonneg_right hC1 hq]

/-- **Corollary 6(b), sufficiency.** If `η c n ≥ κ ν² (1 + C' ν / n) + C' (1 + ν)` (and `ν ≤ n / C'`), then
`Ex ≤ (1 + η) c / n`. -/
theorem threshold_sufficient {Ex : ℕ → ℝ → ℝ} {Ψ : ℝ → ℝ} {c C κ : ℝ} {n₀ : ℕ}
    (hME : MaskedExpansion Ex Ψ c C n₀) (hΨ : PsiQuadratic Ψ κ C) (hκ : 0 < κ) (hC : 0 ≤ C) {n : ℕ}
    (hn : n₀ ≤ n) (hn1 : 1 ≤ n) {ν : ℝ} (hν : 0 ≤ ν) (hνn : ν ≤ n / threshC C κ) {η : ℝ}
    (h : κ * ν ^ 2 * (1 + threshC C κ * ν / n) + threshC C κ * (1 + ν) ≤ η * c * n) :
    Ex n ν ≤ (1 + η) * c / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ ν = t * n := ⟨ν / n, by positivity, by field_simp⟩
  obtain ⟨hlo, hhi⟩ := excess_two_sided hME hΨ hn hn1 ht
  obtain ⟨hC1, hC2⟩ := threshC_ge hC hκ
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have e2 : κ * (t * n) ^ 2 * (1 + threshC C κ * (t * n) / n) = κ * t ^ 2 * (n : ℝ) ^ 2 +
      κ * threshC C κ * t ^ 3 * (n : ℝ) ^ 2 := by
    field_simp
  have hp : 0 ≤ t ^ 3 * (n : ℝ) ^ 2 := by positivity
  have hq : 0 ≤ t * n + 1 := by positivity
  rw [e2] at h
  have key : (n : ℝ) ^ 2 * (Ex n (t * n) - c / n - κ * t ^ 2) ≤ (n : ℝ) ^ 2 * (η * c / n - κ * t ^ 2) := by
    have e1 : (n : ℝ) ^ 2 * (η * c / n - κ * t ^ 2) = η * c * n - κ * t ^ 2 * (n : ℝ) ^ 2 := by field_simp
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right hC2 hp, mul_le_mul_of_nonneg_right hC1 hq]
  have := le_of_mul_le_mul_left key hn2
  have e3 : (1 + η) * c / n = c / n + η * c / n := by ring
  rw [e3]
  linarith

/-! ### Inconsistency when `ν / n` stays above a threshold -/

/-- **Corollary 6(a), bounded ratio.** If `Ψ ≥ ψ₀ > 0` on `[τ₀, ∞)` and `c ≥ 0`, then for `n` large every `ν` with
`τ₀ n ≤ ν ≤ K n` gives `Ex n ν ≥ ψ₀ / 2`. -/
theorem inconsistent {Ex : ℕ → ℝ → ℝ} {Ψ : ℝ → ℝ} {c C : ℝ} {n₀ : ℕ} (hME : MaskedExpansion Ex Ψ c C n₀)
    (hc : 0 ≤ c) (hC : 0 ≤ C) {ψ₀ τ₀ : ℝ} (hψ : 0 < ψ₀) (hΨ : ∀ τ, τ₀ ≤ τ → ψ₀ ≤ Ψ τ) (K : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ν : ℝ, τ₀ * n ≤ ν → ν ≤ K * n → 0 ≤ ν → ψ₀ / 2 ≤ Ex n ν := by
  refine ⟨max n₀ (max 1 ⌈2 * C * (K + 1) / ψ₀⌉₊), fun n hn ν h1 h2 h3 => ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : ⌈2 * C * (K + 1) / ψ₀⌉₊ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn3 : 2 * C * (K + 1) / ψ₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
  have hτ : τ₀ ≤ ν / n := by rw [le_div_iff₀ hnpos]; exact h1
  have hΨν := hΨ _ hτ
  have hb := hME n hn0 ν h3
  rw [abs_le] at hb
  have hK : ν / n ≤ K := by rw [div_le_iff₀ hnpos]; exact h2
  have hcn : 0 ≤ c / n := by positivity
  have hν1 : 0 ≤ ν / n := by positivity
  have e : C * (ν / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2) = C * (ν / n + 1 / n) / n := by
    field_simp
  have hRle : C * (ν / n + 1 / n) / n ≤ ψ₀ / 2 := by
    have h5 : C * (ν / n + 1 / n) ≤ C * (K + 1) := by
      apply mul_le_mul_of_nonneg_left _ hC
      have : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact_mod_cast hn1
      linarith
    rw [div_le_iff₀ hnpos]
    have h6 : 2 * C * (K + 1) ≤ ψ₀ * n := by have := (div_le_iff₀ hψ).mp hn3; linarith
    nlinarith
  rw [e] at hb
  linarith [hb.1]

/-- **Uniform approximation** (the form of the scaling law in which the error is uniform in `ν`):
`sup_ν |Ex n ν − Ψ(ν / n)| → 0`. -/
def UniformApprox (Ex : ℕ → ℝ → ℝ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ ν : ℝ, 0 ≤ ν → |Ex n ν - Ψ (ν / n)| ≤ ε

/-- **Corollary 6(a), unbounded ratio.** Under the uniform approximation, `ν / n ≥ τ₀` gives `Ex n ν ≥ ψ₀ / 2` for
all large `n`, with no upper bound on `ν`. -/
theorem inconsistent_uniform {Ex : ℕ → ℝ → ℝ} {Ψ : ℝ → ℝ} (hU : UniformApprox Ex Ψ) {ψ₀ τ₀ : ℝ} (hψ : 0 < ψ₀)
    (hΨ : ∀ τ, τ₀ ≤ τ → ψ₀ ≤ Ψ τ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n → ∀ ν : ℝ, 0 ≤ ν → τ₀ ≤ ν / n → ψ₀ / 2 ≤ Ex n ν := by
  obtain ⟨N, hN⟩ := hU (ψ₀ / 2) (by positivity)
  refine ⟨N, fun n hn hn1 ν hν hτ => ?_⟩
  have := hN n hn ν hν
  rw [abs_le] at this
  linarith [hΨ _ hτ, this.1]

/-! ### The bounded ratio is needed -/

/-- A profile with `Ψ(τ) = min(τ², 1)`. -/
noncomputable def psiEx (τ : ℝ) : ℝ := min (τ ^ 2) 1

/-- A mean-excess function consistent with the expansion whose value is `0` at `ν = n³`. -/
noncomputable def excessEx (n : ℕ) (ν : ℝ) : ℝ :=
  max 0 (1 / n + psiEx (ν / n) - (ν / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2))

/-- **The literal claim without a bound on `ν / n` fails from the expansion alone.** The functions `psiEx`,
`excessEx` satisfy `MaskedExpansion` (`c = C = 1`, `n₀ = 1`) and `PsiQuadratic` (`κ = C = 1`), `Ψ ≥ 1` on `[1, ∞)`,
`Ex ≥ 0`, yet `Ex n n³ = 0` with `ν / n ≥ 1` for every `n ≥ 2`. -/
theorem inconsistent_needs_bound :
    MaskedExpansion excessEx psiEx 1 1 1 ∧ PsiQuadratic psiEx 1 1 ∧ (∀ τ, 1 ≤ τ → 1 ≤ psiEx τ) ∧
      (∀ n ν, 0 ≤ excessEx n ν) ∧ ∀ n : ℕ, 2 ≤ n → 1 ≤ (n : ℝ) ^ 3 / n ∧ excessEx n ((n : ℝ) ^ 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn ν hν
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hX : 0 ≤ 1 / (n : ℝ) + psiEx (ν / n) := by
      have : 0 ≤ psiEx (ν / n) := by unfold psiEx; exact le_min (sq_nonneg _) zero_le_one
      positivity
    have hY : 0 ≤ ν / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 := by positivity
    unfold excessEx
    rw [one_mul]
    rcases le_total 0 (1 / (n : ℝ) + psiEx (ν / n) - (ν / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2)) with h | h
    · rw [max_eq_right h, abs_le]; constructor <;> linarith
    · rw [max_eq_left h, abs_le]; constructor <;> linarith
  · intro τ hτ
    unfold psiEx
    rw [one_mul, abs_le]
    rcases le_total (τ ^ 2) 1 with h | h
    · rw [min_eq_left h]; constructor <;> nlinarith [pow_nonneg hτ 3]
    · rw [min_eq_right h]
      constructor
      · nlinarith [pow_nonneg hτ 3, sq_nonneg τ]
      · nlinarith [pow_nonneg hτ 3]
  · intro τ hτ
    unfold psiEx
    exact le_min (by nlinarith) le_rfl
  · intro n ν; exact le_max_left _ _
  · intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have e : (n : ℝ) ^ 3 / n = (n : ℝ) ^ 2 := by field_simp
    refine ⟨by rw [e]; nlinarith, ?_⟩
    unfold excessEx
    have hp : psiEx ((n : ℝ) ^ 3 / n) = 1 := by
      have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      unfold psiEx; rw [e]; exact min_eq_right (by nlinarith [h4])
    rw [hp]
    apply max_eq_left
    have e2 : (n : ℝ) ^ 3 / (n : ℝ) ^ 2 = n := by field_simp
    rw [e2]
    have : 1 / (n : ℝ) ≤ 1 / 2 := by gcongr
    have : 0 < 1 / (n : ℝ) ^ 2 := by positivity
    linarith

/-! ### Non-vacuity of the threshold -/

/-- The exact quadratic profile `Ψ(τ) = τ²`. -/
noncomputable def psiQuad (τ : ℝ) : ℝ := τ ^ 2

/-- The mean excess `1 / n + (ν / n)²` (`c = κ = 1`, no remainder). -/
noncomputable def excessQuad (n : ℕ) (ν : ℝ) : ℝ := 1 / n + (ν / n) ^ 2

/-- **Content of the threshold.** The hypotheses hold for `excessQuad`, `psiQuad` (`c = κ = C = 1`), and then
`Ex ≤ (1 + η) c / n` holds exactly when `ν² ≤ η n`, so the threshold `n ≥ ν² / η` is attained. -/
theorem threshold_content :
    MaskedExpansion excessQuad psiQuad 1 1 1 ∧ PsiQuadratic psiQuad 1 1 ∧
      ∀ n : ℕ, 1 ≤ n → ∀ ν η : ℝ, (excessQuad n ν ≤ (1 + η) * 1 / n ↔ ν ^ 2 ≤ η * n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn ν hν
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    unfold excessQuad psiQuad
    have : 1 / (n : ℝ) + (ν / n) ^ 2 - 1 / n - (ν / n) ^ 2 = 0 := by ring
    rw [this, abs_zero]; positivity
  · intro τ hτ
    unfold psiQuad
    rw [one_mul, sub_self, abs_zero]; positivity
  · intro n hn ν η
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    unfold excessQuad
    rw [div_pow, show (1 + η) * 1 / n = 1 / n + η / n by ring, add_le_add_iff_left, div_le_div_iff₀ (by positivity) hnpos]
    constructor <;> intro h <;> nlinarith

end MaskThr
