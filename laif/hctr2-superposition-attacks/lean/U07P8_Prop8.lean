import Mathlib
import HctrG

/-!
# Proposition 8 (CHCTR) with the concrete event `w₁ = w₂`

Block size `n = 128`, rest of two blocks. The hash keys are `w_i = f(π_i 0)` for an injective map `f`
and the block ciphers are the uniform independent permutations `π₁, π₂`. The failure set contains
`Δ(π₁) ≥ 2n`, `Δ(π₂) ≥ 2n`, `Φ(π₂) ≥ n` and the event `w₁ = w₂`.

* `prop8_concrete`: the failure set has probability below `2^{-127}`. Outside it `w₁ ≠ w₂`, and for
  every shift `t ∉ S_C`, `p(t) ≤ (Δ(π₁) + Φ(π₂) Δ(π₂)) / 2^n` and
  `p(t) < (2n + 2n²)/2^n < 2^{-112}`.
* `prop8_concrete_content`: the hypotheses hold together for `f = id`, and the conclusion fails
  for the zero shift and for a constant `f`.
-/
namespace U07P8
open Finset HctrE SimonHCTR HctrG

section
variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- **Proposition 8 (CHCTR), concrete.** For `w_i = f(π_i 0)` with `f` injective, the failure set
`Δ(π₁) ≥ 2n ∨ Δ(π₂) ≥ 2n ∨ Φ(π₂) ≥ n ∨ w₁ = w₂` has probability below `2^{-127}`; outside it
`w₁ ≠ w₂`, and each shift `t ∉ S_C` has `p(t) ≤ (Δ(E₁) + Φ(E₂)Δ(E₂))/2^n` and
`p(t) < (2n + 2n²)/2^n < 2^{-112}`. -/
theorem prop8_concrete (hcard : Fintype.card K = 2 ^ 128) {f : K → K}
    (hf : Function.Injective f) :
    ((HctrC.badC (WConc f)).card * 2 ^ 127 < Fintype.card (Equiv.Perm K × Equiv.Perm K)) ∧
    ∀ (π1 π2 : Equiv.Perm K) (w1 w2 : K) (k1 k2 : HCTR2Key K 2), (⇑π1 = k1.E) → (⇑π2 = k2.E) →
      w1 = f (π1 0) → w2 = f (π2 0) →
      k1.lam = lamPoly 2 w1 → k2.lam = lamPoly 2 w2 → (π1, π2) ∉ HctrC.badC (WConc f) →
      (∀ S, k1.X S 0 = k1.E (S + 1)) → (∀ S, k2.X S 0 = k2.E (S + 1)) →
      w1 ≠ w2 ∧
      ∀ (a : K) (δ : Fin 2 → K), (a + k1.lam δ ≠ 0 ∨ (k1.lam + k2.lam) δ ≠ 0) →
        HctrC.collProb (HctrC.gC k1 k2) (a, δ) ≤
            ((HctrC.deltaMax k1.E : ℝ) + HctrC.phiMax k2.E * HctrC.deltaMax k2.E) / 2 ^ 128 ∧
        HctrC.collProb (HctrC.gC k1 k2) (a, δ) < (2 * 128 + 2 * 128 ^ 2 : ℝ) / 2 ^ 128 ∧
        HctrC.collProb (HctrC.gC k1 k2) (a, δ) < 1 / 2 ^ 112 := by
  have h6 := lemma6Delta_of_card (K := K) 128 (by norm_num) hcard
  have h6' := lemma6Phi_of_card (K := K) 128 (by norm_num) hcard
  have P8 := HctrC.prop8 (l := 2) hcard h6 h6' (WConc f) (hW_conc hcard hf)
  refine ⟨P8.1, ?_⟩
  intro π1 π2 w1 w2 k1 k2 hπ1 hπ2 hw1 hw2 hl1 hl2 hbad hX1 hX2
  have hne : w1 ≠ w2 := by
    intro h
    apply hbad
    have : WConc f π1 π2 := by
      show f (π1 0) = f (π2 0)
      rw [← hw1, ← hw2]; exact h
    simp [HctrC.badC, this]
  have hΛ : Function.Surjective (k1.lam + k2.lam) := by
    rw [hl1, hl2]; exact surj_of_ne hne
  refine ⟨hne, ?_⟩
  intro a δ huw
  have hE1 : Function.Injective k1.E := hπ1 ▸ π1.injective
  have hE2 : Function.Injective k2.E := hπ2 ▸ π2.injective
  have h1 := HctrC.prop8_prob k1 k2 hE1 hE2 hX1 hX2 hΛ a δ huw
  have hc : (Fintype.card K : ℝ) = 2 ^ 128 := by exact_mod_cast hcard
  rw [hc] at h1
  have h2 := P8.2 π1 π2 k1 k2 hπ1 hπ2 hbad hX1 hX2 (fun h => (h hΛ).elim) a δ huw
  exact ⟨h1, h2.1, h2.2⟩

/-- Non-vacuity. For `f = id` the hypotheses of `prop8_concrete` hold together (with `w_i = π_i 0`),
and the conclusion fails if a hypothesis is dropped: for the zero shift (excluded by the shift
condition) `p(0) = 1`, and for a constant `f` the event `w₁ = w₂` has probability one, so the size
bound on it fails. -/
theorem prop8_concrete_content (hcard : Fintype.card K = 2 ^ 128) :
    Function.Injective (id : K → K) ∧
    (∃ (π1 π2 : Equiv.Perm K) (k1 k2 : HCTR2Key K 2), (⇑π1 = k1.E) ∧ (⇑π2 = k2.E) ∧
      k1.lam = lamPoly 2 (id (π1 0)) ∧ k2.lam = lamPoly 2 (id (π2 0)) ∧
      (π1, π2) ∉ HctrC.badC (WConc id) ∧
      (∀ S, k1.X S 0 = k1.E (S + 1)) ∧ (∀ S, k2.X S 0 = k2.E (S + 1)) ∧
      π1 0 ≠ π2 0) ∧
    (∀ (k1 k2 : HCTR2Key K 2),
      ¬ (HctrC.collProb (HctrC.gC k1 k2) ((0 : K), (0 : Fin 2 → K)) < 1 / 2 ^ 112)) ∧
    (∀ c : K, ¬ ((univ.filter (fun p : Equiv.Perm K × Equiv.Perm K =>
        WConc (fun _ => c) p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm K × Equiv.Perm K))) := by
  obtain ⟨h1, -, h3⟩ := thm1_chctr_concrete_content hcard
  refine ⟨h1, h3, ?_, fun c => hW_fails_const hcard c⟩
  intro k1 k2 h
  have h0 := HctrC.collProb_zero (HctrC.gC k1 k2)
  rw [show ((0 : K), (0 : Fin 2 → K)) = 0 from rfl, h0] at h
  have : (1 : ℝ) / 2 ^ 112 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  linarith

end

end U07P8

#print axioms U07P8.prop8_concrete
#print axioms U07P8.prop8_concrete_content
