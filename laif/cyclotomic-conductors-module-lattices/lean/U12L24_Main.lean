import Mathlib
import U12L24_Action
import U12L24_Trace

open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

namespace U12L24

variable {c d D : ℕ} (S : Setting c d D)

/-- `Σ_z` restricted to a `ζ`-invariant subspace `V` of `ℚ^D`, as an endomorphism of `V`. -/
noncomputable def Setting.SigV {V : Submodule ℚ (Fin D → ℚ)} (hV : S.Inv V) {m : ℕ}
    (z : Fin m → ℤ[X]) : Module.End ℚ V :=
  aeval (S.T hV) (∑ i, z i * conj c (z i))

theorem Setting.SigV_apply {V : Submodule ℚ (Fin D → ℚ)} (hV : S.Inv V) {m : ℕ}
    (z : Fin m → ℤ[X]) (v : V) :
    (fun k => (((S.SigV hV z v : V) : Fin D → ℚ) k : ℝ)) = S.Sig z *ᵥ (fun k => ((v : Fin D → ℚ) k : ℝ)) := by
  unfold Setting.SigV
  rw [S.aeval_T hV, S.Sig_eq]
  funext k
  simp [Setting.Mr, Matrix.mulVec, dotProduct]

/-- Lemma 24 (the action of `R`). -/
theorem lemma24 :
    (∀ p : ℤ[X], S.Mr (conj c p) = (S.Mr p)ᵀ ∧
      (∀ ξ ∈ primitiveRoots c ℂ, ‖aeval ξ p‖ ≤ ‖S.Mr p‖) ∧
      (∃ ξ ∈ primitiveRoots c ℂ, ‖S.Mr p‖ = ‖aeval ξ p‖) ∧
      ‖S.Mr p‖ ≤ Real.sqrt (Nat.totient c) * cnorm c p) ∧
    (∀ {m : ℕ} (z : Fin m → ℤ[X]),
      S.Sig z = S.Mr (∑ i, z i * conj c (z i)) ∧ (S.Sig z)ᵀ = S.Sig z ∧
      (S.Sig z).PosSemidef ∧ ‖S.Sig z‖ ≤ Nat.totient c * znorm c z ^ 2 ∧
      ∀ (V : Submodule ℚ (Fin D → ℚ)) (hV : S.Inv V) (k : ℕ),
        Module.finrank ℚ V = k * Nat.totient c →
        (∀ v : V, (fun j => (((S.SigV hV z v : V) : Fin D → ℚ) j : ℝ)) =
          S.Sig z *ᵥ (fun j => ((v : Fin D → ℚ) j : ℝ))) ∧
        ((LinearMap.trace ℚ V (S.SigV hV z) : ℚ) : ℝ) = k * Nat.totient c * znorm c z ^ 2) ∧
    (∀ {m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (z : Fin m → ℤ[X]),
      vnorm (S.act X z) ≤ Real.sqrt (Nat.totient c) * znorm c z * fnorm X) := by
  refine ⟨fun p => ⟨S.Mr_conj p, fun ξ hξ => S.sigma_le_norm p hξ, S.exists_norm_eq p,
    S.opnorm_le_sqrt p⟩, fun {m} z => ⟨S.Sig_eq z, S.Sig_symm z, S.Sig_posSemidef z, S.Sig_norm_le z,
    fun V hV k hk => ⟨fun v => S.SigV_apply hV z v, S.trace_Sig hV k hk z⟩⟩,
    fun {m} X z => S.act_norm_le X z⟩

/-! ### Non-vacuity: conductor `4`, rank `1` -/

theorem cyclotomic_four : cyclotomic 4 ℤ = X ^ 2 + 1 := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h
  rw [h]; ring

/-- The rotation by a quarter turn, a rational orthogonal matrix with `Φ_4(ζ) = 0`. -/
def rot : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]

/-- A setting of conductor `4`, rank `1`, `D = 2`: all hypotheses of Lemma 24 hold. -/
def settingFour : Setting 4 1 2 where
  hD := by decide
  hc := by norm_num
  hd := le_refl _
  Z := rot
  orth := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two]
  root := by
    rw [cyclotomic_four]
    simp only [map_add, map_pow, aeval_X, map_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Instance of Lemma 24 (a): for `y = 1 + ζ`, the operator norm is `√2 = max_σ |σ(y)|`. -/
theorem lemma24_instance_a :
    (∀ ξ ∈ primitiveRoots 4 ℂ, ‖aeval ξ (1 + X : ℤ[X])‖ ≤ ‖settingFour.Mr (1 + X)‖) ∧
    ‖settingFour.Mr (1 + X)‖ ≤ Real.sqrt (Nat.totient 4) * cnorm 4 (1 + X) :=
  ⟨fun ξ hξ => settingFour.sigma_le_norm _ hξ, settingFour.opnorm_le_sqrt _⟩

/-- Instance of Lemma 24 (b): the trace of `Σ_z` on the whole space `ℚ^2` (rank `k' = 1`). -/
theorem lemma24_instance_b (z : Fin 1 → ℤ[X]) :
    ((LinearMap.trace ℚ (⊤ : Submodule ℚ (Fin 2 → ℚ))
      (settingFour.SigV (V := ⊤) (fun _ _ => Submodule.mem_top) z) : ℚ) : ℝ) =
      1 * Nat.totient 4 * znorm 4 z ^ 2 := by
  have hk : Module.finrank ℚ (⊤ : Submodule ℚ (Fin 2 → ℚ)) = 1 * Nat.totient 4 := by
    simp; decide
  have := (((lemma24 settingFour).2.1 z).2.2.2.2 ⊤ (fun _ _ => Submodule.mem_top) 1 hk).2
  simpa using this

/-! ### The conclusion fails when a hypothesis is dropped -/

/-- Without orthogonality: a rational matrix with `Φ_4(ζ') = 0` and operator norm `2`. -/
def rotBad : Matrix (Fin 2) (Fin 2) ℚ := !![0, -2; 1 / 2, 0]

theorem rotBad_root : aeval rotBad (cyclotomic 4 ℤ) = 0 := by
  rw [cyclotomic_four]
  simp only [map_add, map_pow, aeval_X, map_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotBad, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem two_le_norm_rotBad : 2 ≤ ‖rotBad.map (fun x : ℚ => (x : ℝ))‖ := by
  have h := mulVec_vnorm_le (rotBad.map (fun x : ℚ => (x : ℝ))) ![0, 1]
  have e1 : vnorm (![0, 1] : Fin 2 → ℝ) = 1 := by
    have := vnorm_sq (![0, 1] : Fin 2 → ℝ)
    simp [Fin.sum_univ_two] at this
    rcases this with h | h
    · exact h
    · linarith [vnorm_nonneg (![0, 1] : Fin 2 → ℝ)]
  have hv : rotBad.map (fun x : ℚ => (x : ℝ)) *ᵥ ![0, 1] = ![-2, 0] := by
    ext i; fin_cases i <;> simp [rotBad, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e2 : vnorm (rotBad.map (fun x : ℚ => (x : ℝ)) *ᵥ ![0, 1]) = 2 := by
    rw [hv]
    have := vnorm_sq (![-2, 0] : Fin 2 → ℝ)
    simp [Fin.sum_univ_two, Real.norm_eq_abs] at this
    nlinarith [vnorm_nonneg (![-2, 0] : Fin 2 → ℝ)]
  rw [e1, e2] at h; linarith

/-- Without orthogonality, the operator norm of `M(ζ)` is not `max_σ |σ(ζ)| = 1`. -/
theorem lemma24_fails_without_orth :
    ¬ ∃ ξ ∈ primitiveRoots 4 ℂ,
      ‖(aeval rotBad (X : ℤ[X])).map (fun x : ℚ => (x : ℝ))‖ = ‖aeval ξ (X : ℤ[X])‖ := by
  rintro ⟨ξ, hξ, h⟩
  have hξ' : IsPrimitiveRoot ξ 4 := (mem_primitiveRoots (by norm_num)).mp hξ
  have h1 : ‖ξ‖ = 1 := hξ'.norm'_eq_one (by norm_num)
  have := two_le_norm_rotBad
  simp only [aeval_X] at h
  rw [h] at this
  simp [h1] at this

/-- Without `Φ_c(ζ) = 0`: `ζ = 1` is orthogonal, but `M(ζ - 1) = 0` is not `σ(ζ - 1)` for any `σ`. -/
theorem lemma24_fails_without_root :
    ¬ ∃ ξ ∈ primitiveRoots 4 ℂ,
      ‖((aeval (1 : Matrix (Fin 2) (Fin 2) ℚ) (X - 1 : ℤ[X])).map (fun x : ℚ => (x : ℝ)))‖ =
        ‖aeval ξ (X - 1 : ℤ[X])‖ := by
  rintro ⟨ξ, hξ, h⟩
  have hξ' : IsPrimitiveRoot ξ 4 := (mem_primitiveRoots (by norm_num)).mp hξ
  have hne : ξ ≠ 1 := hξ'.ne_one (by norm_num)
  simp at h
  exact hne (sub_eq_zero.mp (by simpa using h.symm))

end U12L24
