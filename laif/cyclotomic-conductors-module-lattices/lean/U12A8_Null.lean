import Mathlib
import U12A8_Args

/-!
# Elementary facts on the explicit space: a general norm bound and null sets of the coefficient laws
-/

open MeasureTheory NumberField RingOfIntegers U12L13

namespace U12A8

variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable (q : ℕ) [NeZero q] {d m : ℕ}

theorem norm_gen_eq_one (φ : K →+* ℂ) : ‖φ ((pbZ c K).gen : K)‖ = 1 := by
  have hpow : (pbZ c K).gen ^ c = 1 := by
    rw [pbZ_gen]
    exact (IsCyclotomicExtension.zeta_spec c ℚ K).toInteger_isPrimitiveRoot.pow_eq_one
  have h1 : (φ ((pbZ c K).gen : K)) ^ c = 1 := by
    have := congrArg (fun x : 𝓞 K => φ (x : K)) hpow
    simpa using this
  exact Complex.norm_eq_one_of_pow_eq_one h1 (NeZero.ne c)

theorem emb_ofCoef (φ : K →+* ℂ) (z : Fin (nn c K) → ℤ) :
    φ ((ofCoef c K z : 𝓞 K) : K) = ∑ j, (z j : ℂ) * (φ ((pbZ c K).gen : K)) ^ (j : ℕ) := by
  unfold ofCoef
  push_cast
  simp only [map_sum, map_mul, map_intCast, map_pow, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [basis_eq_pow c K j]
  push_cast
  rw [map_pow]

theorem Nrm_ofCoef_le (z : Fin (nn c K) → ℤ) :
    Nrm K (ofCoef c K z) ≤ (nn c K : ℝ) * ∑ j, ((z j : ℤ) : ℝ) ^ 2 := by
  unfold Nrm
  have hcard : (0 : ℝ) < Fintype.card (K →+* ℂ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hcard]
  have hb : ∀ φ : K →+* ℂ, ‖φ ((ofCoef c K z : 𝓞 K) : K)‖ ^ 2 ≤ (nn c K : ℝ) * ∑ j, ((z j : ℤ) : ℝ) ^ 2 := by
    intro φ
    rw [emb_ofCoef]
    have h1 : ‖∑ j, (z j : ℂ) * (φ ((pbZ c K).gen : K)) ^ (j : ℕ)‖ ≤ ∑ j, |((z j : ℤ) : ℝ)| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_pow, norm_gen_eq_one c K φ, one_pow, mul_one]
      simp
    have h2 : (∑ j, |((z j : ℤ) : ℝ)|) ^ 2 ≤ (nn c K : ℝ) * ∑ j, ((z j : ℤ) : ℝ) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (nn c K))))
        (f := fun j => |((z j : ℤ) : ℝ)|)
      simpa [sq_abs] using this
    calc _ ≤ (∑ j, |((z j : ℤ) : ℝ)|) ^ 2 := by gcongr
      _ ≤ _ := h2
  calc ∑ φ : K →+* ℂ, ‖φ ((ofCoef c K z : 𝓞 K) : K)‖ ^ 2
      ≤ ∑ _φ : K →+* ℂ, (nn c K : ℝ) * ∑ j, ((z j : ℤ) : ℝ) ^ 2 := Finset.sum_le_sum fun φ _ => hb φ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The norm bound holds for every sample, with `τ = √n` (the bound with the sharper constant `τ_c` is stated
for the norm of ring elements). -/
theorem normBound_gen (ω B0 σe : ℝ) : NormBoundP c K q (d := d) (m := m) ω (Real.sqrt (nn c K)) B0 σe := by
  intro x _
  unfold nrmOf
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  unfold NrmW SXof sOf eOf
  have hn : (0 : ℝ) ≤ nn c K := Nat.cast_nonneg _
  have h1 : ∀ i, Nrm K (ofCoef c K (x.2.1 i)) ≤ (nn c K : ℝ) * ∑ j, ((x.2.1 i j : ℤ) : ℝ) ^ 2 :=
    fun i => Nrm_ofCoef_le c K _
  have h2 : ∀ i, Nrm K (ofCoef c K (x.2.2 i)) ≤ (nn c K : ℝ) * ∑ j, ((x.2.2 i j : ℤ) : ℝ) ^ 2 :=
    fun i => Nrm_ofCoef_le c K _
  calc ω ^ 2 * ∑ i, Nrm K (ofCoef c K (x.2.1 i)) + ∑ i, Nrm K (ofCoef c K (x.2.2 i))
      ≤ ω ^ 2 * ∑ i, (nn c K : ℝ) * ∑ j, ((x.2.1 i j : ℤ) : ℝ) ^ 2 +
        ∑ i, (nn c K : ℝ) * ∑ j, ((x.2.2 i j : ℤ) : ℝ) ^ 2 := by
        gcongr with i hi i hi
        · exact h1 i
        · exact h2 i
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

theorem pi2_null {a b : ℕ} (μ : Fin a → Fin b → Measure ℤ) [∀ i j, IsProbabilityMeasure (μ i j)]
    (S : Fin a → Fin b → Set ℤ) (hS : ∀ i j, μ i j (S i j) = 0) :
    (Measure.pi fun i => Measure.pi fun j => μ i j) {f : Fin a → Fin b → ℤ | ∃ i j, f i j ∈ S i j} = 0 := by
  have : {f : Fin a → Fin b → ℤ | ∃ i j, f i j ∈ S i j} =
      ⋃ i, ⋃ j, (Function.eval i) ⁻¹' ((Function.eval j) ⁻¹' S i j) := by
    ext f; simp
  rw [this]
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
  exact Measure.pi_eval_preimage_null _ (Measure.pi_eval_preimage_null _ (hS i j))

/-- The coefficient laws charge a bad coordinate with probability zero, so does the law of the sample. -/
theorem mu_null_coords (laws_s : Fin d → Fin (nn c K) → Measure ℤ) (laws_e : Fin m → Fin (nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (S : Fin d → Fin (nn c K) → Set ℤ) (T : Fin m → Fin (nn c K) → Set ℤ)
    (hS : ∀ i j, laws_s i j (S i j) = 0) (hT : ∀ i j, laws_e i j (T i j) = 0) :
    mu c K q d m laws_s laws_e
      {x | (∃ i j, x.2.1 i j ∈ S i j) ∨ ∃ i j, x.2.2 i j ∈ T i j} = 0 := by
  haveI : IsProbabilityMeasure (mu c K q d m laws_s laws_e) := mu_prob c K q d m laws_s laws_e
  have hsub : {x : Omega c K q d m | (∃ i j, x.2.1 i j ∈ S i j) ∨ ∃ i j, x.2.2 i j ∈ T i j} ⊆
      (Set.univ ×ˢ ({f : Fin d → Fin (nn c K) → ℤ | ∃ i j, f i j ∈ S i j} ×ˢ Set.univ)) ∪
      (Set.univ ×ˢ (Set.univ ×ˢ {f : Fin m → Fin (nn c K) → ℤ | ∃ i j, f i j ∈ T i j})) := by
    intro x hx
    rcases hx with h | h
    · exact Or.inl ⟨trivial, h, trivial⟩
    · exact Or.inr ⟨trivial, trivial, h⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · unfold mu
    rw [Measure.prod_prod, Measure.prod_prod, pi2_null laws_s S hS]; simp
  · unfold mu
    rw [Measure.prod_prod, Measure.prod_prod, pi2_null laws_e T hT]; simp

end U12A8
