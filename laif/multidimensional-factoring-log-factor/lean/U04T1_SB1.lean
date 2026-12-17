import Mathlib
import U04T1_SBCount
namespace U04T1

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

/-- A spanning set of `ℝ^s` contains `s` linearly independent vectors. -/
lemma exists_fin_indep {s : ℕ} (E : Set (Fin s → ℝ)) (h : Submodule.span ℝ E = ⊤) :
    ∃ g : Fin s → (Fin s → ℝ), (∀ k, g k ∈ E) ∧ LinearIndependent ℝ g := by
  obtain ⟨b, hbE, hspan, hli⟩ := exists_linearIndependent ℝ E
  have hspan' : Submodule.span ℝ b = ⊤ := hspan.trans h
  let B : Module.Basis b ℝ (Fin s → ℝ) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe]; simp [hspan'])
  haveI : Finite b := Module.Finite.finite_basis B
  have hcard : Nat.card b = s := by
    rw [← Module.finrank_eq_nat_card_basis B]; simp
  let e : Fin s ≃ b := (Finite.equivFinOfCardEq hcard).symm
  exact ⟨fun k => (e k : Fin s → ℝ), fun k => hbE (e k).2, hli.comp e e.injective⟩

/-- If the integer points of a set do not contain `s` independent vectors, they lie in a hyperplane. -/
lemma hyperplane_of_not_indep {s : ℕ} (E : Finset (Fin s → ℤ))
    (hno : ¬ ∃ g : Fin s → (Fin s → ℤ), (∀ k, g k ∈ E) ∧
      LinearIndependent ℝ (fun k => fun j => ((g k j : ℤ) : ℝ))) :
    ∃ v : Fin s → ℝ, v ≠ 0 ∧ ∀ e ∈ E, ∑ i, v i * (e i : ℝ) = 0 := by
  set Vs : Set (Fin s → ℝ) := (fun e : Fin s → ℤ => fun j => ((e j : ℤ) : ℝ)) '' (E : Set (Fin s → ℤ))
    with hVs
  by_cases htop : Submodule.span ℝ Vs = ⊤
  · exfalso
    obtain ⟨g', hg', hli⟩ := exists_fin_indep Vs htop
    choose e he hee using fun k => (Set.mem_image _ _ _).mp (hg' k)
    apply hno
    refine ⟨e, fun k => he k, ?_⟩
    have : (fun k => fun j => ((e k j : ℤ) : ℝ)) = g' := funext fun k => hee k
    rw [this]; exact hli
  · have hlt : Submodule.span ℝ Vs < ⊤ := lt_top_iff_ne_top.mpr htop
    obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    refine ⟨fun i => f (fun j => if i = j then 1 else 0), ?_, ?_⟩
    · intro hv
      apply hf0
      apply LinearMap.ext
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      have := fun i => congrFun hv i
      simp only [Pi.zero_apply] at this
      simp [this]
    · intro e he
      have hmem : (fun j => ((e j : ℤ) : ℝ)) ∈ Submodule.span ℝ Vs :=
        Submodule.subset_span ⟨e, he, rfl⟩
      have h0 := hker hmem
      rw [LinearMap.mem_ker] at h0
      rw [LinearMap.pi_apply_eq_sum_univ f] at h0
      simp only [smul_eq_mul] at h0
      have : ∑ i, f (fun j => if i = j then 1 else 0) * (e i : ℝ) =
          ∑ i, (e i : ℝ) * f (fun j => if i = j then 1 else 0) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this]; exact h0

/-- Numerical core of the contradiction. -/
lemma contra_numeric (s Λ H0 : ℕ) (hs : 1 ≤ s) (hΛ : Λ = 2 ^ (s + 3) * s) (hH0 : s ≤ H0) :
    ¬ (((2 * (Λ * H0) + 1 : ℕ) : ℝ) ^ s ≤
      2 * ((s : ℝ) * ((2 * Λ + 1 : ℕ) : ℝ) ^ (s - 1)) * ((2 * H0 + 1 : ℕ) : ℝ) ^ s) := by
  intro h
  have hH0pos : 0 < H0 := by omega
  have hΛs : s ≤ Λ := by
    rw [hΛ]; calc s = 1 * s := by ring
      _ ≤ 2 ^ (s + 3) * s := Nat.mul_le_mul_right _ (Nat.one_le_two_pow)
  set A : ℝ := 2 * (H0 : ℝ) with hA
  have hApos : 0 < A := by rw [hA]; have : (0 : ℝ) < H0 := by exact_mod_cast hH0pos
                           linarith
  set Lm : ℝ := (Λ : ℝ) with hLm
  have hLmpos : 0 < Lm := by
    have : 0 < Λ := by omega
    show (0 : ℝ) < (Λ : ℝ)
    exact_mod_cast this
  have hsr : (s : ℝ) ≤ H0 := by exact_mod_cast hH0
  have hΛr : (s : ℝ) ≤ Λ := by exact_mod_cast hΛs
  -- bounds
  have h1 : ((2 * H0 + 1 : ℕ) : ℝ) ^ s ≤ 2 * A ^ s := by
    have e : ((2 * H0 + 1 : ℕ) : ℝ) = A * (1 + 1 / A) := by
      rw [hA]; push_cast; field_simp
    rw [e, mul_pow]
    have hu : 0 ≤ 1 / A := by positivity
    have hsu : (s : ℝ) * (1 / A) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hApos]; rw [hA]; linarith
    have := pow_one_add_le hu s hsu
    have hAs : 0 ≤ A ^ s := by positivity
    nlinarith
  have h2 : ((2 * Λ + 1 : ℕ) : ℝ) ^ (s - 1) ≤ 2 * (2 * Lm) ^ (s - 1) := by
    have hB : 0 < 2 * Lm := by linarith
    have e : ((2 * Λ + 1 : ℕ) : ℝ) = (2 * Lm) * (1 + 1 / (2 * Lm)) := by
      have hΛne : (Λ : ℝ) ≠ 0 := by rw [← hLm]; exact hLmpos.ne'
      rw [hLm]; push_cast; field_simp
    rw [e, mul_pow]
    have hu : 0 ≤ 1 / (2 * Lm) := by positivity
    have hs1 : ((s - 1 : ℕ) : ℝ) ≤ Lm := by
      have : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
      linarith
    have hsu : ((s - 1 : ℕ) : ℝ) * (1 / (2 * Lm)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hB]; linarith
    have := pow_one_add_le hu (s - 1) hsu
    have hAs : 0 ≤ (2 * Lm) ^ (s - 1) := by positivity
    nlinarith
  have h3 : (Lm * A) ^ s ≤ ((2 * (Λ * H0) + 1 : ℕ) : ℝ) ^ s := by
    apply pow_le_pow_left₀ (by positivity)
    rw [hLm, hA]; push_cast; linarith
  have h4 : (Lm * A) ^ s ≤ 2 * ((s : ℝ) * (2 * (2 * Lm) ^ (s - 1))) * (2 * A ^ s) := by
    calc (Lm * A) ^ s ≤ _ := h3
      _ ≤ 2 * ((s : ℝ) * ((2 * Λ + 1 : ℕ) : ℝ) ^ (s - 1)) * ((2 * H0 + 1 : ℕ) : ℝ) ^ s := h
      _ ≤ _ := by
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
        gcongr
  have hspow : Lm ^ s = Lm * Lm ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h5 : Lm * Lm ^ (s - 1) * A ^ s ≤ (8 * s * 2 ^ (s - 1) * Lm ^ (s - 1)) * A ^ s := by
    rw [mul_pow, hspow] at h4
    have e : 2 * ((s : ℝ) * (2 * (2 * Lm) ^ (s - 1))) * (2 * A ^ s) =
        (8 * s * 2 ^ (s - 1) * Lm ^ (s - 1)) * A ^ s := by
      rw [mul_pow]; ring
    rw [e] at h4; exact h4
  have hApow : 0 < A ^ s := by positivity
  have h6 := le_of_mul_le_mul_right h5 hApow
  have hLp : 0 < Lm ^ (s - 1) := by positivity
  have h7 : Lm ≤ 8 * s * 2 ^ (s - 1) := by
    have : Lm * Lm ^ (s - 1) ≤ (8 * s * 2 ^ (s - 1)) * Lm ^ (s - 1) := by linarith
    exact le_of_mul_le_mul_right this hLp
  have h8 : (8 : ℝ) * s * 2 ^ (s - 1) < Lm := by
    rw [hLm, hΛ]; push_cast
    have : (2 : ℝ) ^ (s + 3) = 8 * 2 * 2 ^ (s - 1) := by
      have : s + 3 = (s - 1) + 4 := by omega
      rw [this, pow_add]; norm_num; ring
    rw [this]
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    have : (0 : ℝ) < 2 ^ (s - 1) := by positivity
    nlinarith
  linarith

end U04T1
