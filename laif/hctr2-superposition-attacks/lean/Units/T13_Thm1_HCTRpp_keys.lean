import Mathlib
import HctrG

/-!
# T13 Theorem 1 for HCTR++: both `2n`-bit hash keys `h1`, `h2` from encryption and decryption

Statement (`n = 128`, one-block rest, messages of three blocks, ideal cipher model, concrete
model `HctrF.Model`): outside a fraction below `2^{-57}` of the keys `ω = (K0, (E_u))`, i.e. for
keys at which the collision bound `p(t) ≤ 2^{-63}` holds outside `S_1` on encryption and on
decryption: for every bit identification `e`, Simon's procedure on the rest of `Enc + id`
(respectively `Dec + id`) stopped at dimension `2n = 256` outputs exactly `S_1`
(respectively the subgroup of the exchanged instance) with at most `258` expected samples each;
a nonzero element `s = (a, δ)` of `S_1` gives `h1 = ι((ι⁻¹(a, 0) / ι⁻¹ δ) ξ^{-1}) = (E_{K0}(1), E_{K0}(2))`
and one of the decryption subgroup gives `h2 = (E_{K0}(3), E_{K0}(4))`.

Proof: README, Section 5 step 2 (HCTR++: `w1 = (a, 0)/d` from
encryption, `w2` from decryption, `h_i = w_i x^{2n}` with `ξ = x^{-2n}`).
Existing pieces: `HctrG.thm1_hctrpp_concrete_rec`, `HctrG.recover_concrete`, `HctrF.wOf`.
Depends on: T07 (collision bound for the README parameters).
-/

open SimonHCTR SimonHCTR.Simon HctrE HctrF
open Classical

namespace Targets

variable {K F : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] [Field F] [CharP F 2]

/-- The collision bound of Proposition 9 holds for the key `ω`, on encryption and on decryption. -/
def PPGood (ι : F ≃+ K × K) (M : HctrF.Model K F) (ω : Omega K) : Prop :=
  (∀ t, t ∉ S1 (keyOf ι M ω) → HctrC.collProb (gpp (keyOf ι M ω)) t ≤ 1 / 2 ^ 63) ∧
  (∀ t, t ∉ S1 (keyOf ι M ω).swap → HctrC.collProb (gppDec (keyOf ι M ω)) t ≤ 1 / 2 ^ 63)

set_option exponentiation.threshold 1000 in
theorem thm1_hctrpp_keys (ι : F ≃+ K × K) (M : HctrF.Model K F) (hM : M.Good)
    (hcard : Fintype.card K = 2 ^ 128) :
    ((Finset.univ.filter (fun ω : Omega K => ¬ PPGood ι M ω)).card : ℝ) /
        Fintype.card (Omega K) < 1 / 2 ^ 57 ∧
    ∀ ω : Omega K, PPGood ι M ω →
      (∀ e : (K × (Fin 1 → K × K)) ≃+ Vec 384,
        (∀ (n : ℕ) (v : Fin n → Vec 384),
          (∀ i, simonProb (bitFn e (gpp (keyOf ι M ω))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S1 (keyOf ι M ω)) ∧
        Summable (HctrB.tailProb (bitFn e (gpp (keyOf ι M ω))) 256) ∧
        HctrB.expectedSamples (bitFn e (gpp (keyOf ι M ω))) 256 ≤ 258 ∧
        (∀ (n : ℕ) (v : Fin n → Vec 384),
          (∀ i, simonProb (bitFn e (gppDec (keyOf ι M ω))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔
            e.symm t ∈ S1 (keyOf ι M ω).swap) ∧
        Summable (HctrB.tailProb (bitFn e (gppDec (keyOf ι M ω))) 256) ∧
        HctrB.expectedSamples (bitFn e (gppDec (keyOf ι M ω))) 256 ≤ 258) ∧
      (∃ s ∈ S1 (keyOf ι M ω), s.2 0 ≠ 0) ∧ (∃ s ∈ S1 (keyOf ι M ω).swap, s.2 0 ≠ 0) ∧
      (∀ s ∈ S1 (keyOf ι M ω), s.2 0 ≠ 0 →
        (sF ι M ω 0, sF ι M ω 1) = ι (ι.symm (s.1, 0) / ι.symm (s.2 0) * M.ξ⁻¹)) ∧
      (∀ s ∈ S1 (keyOf ι M ω).swap, s.2 0 ≠ 0 →
        (sF ι M ω 2, sF ι M ω 3) = ι (ι.symm (s.1, 0) / ι.symm (s.2 0) * M.ξ⁻¹)) := by
  obtain ⟨hA, hB, hC, -, -⟩ := HctrF.thm1_hctrpp_concrete ι M hM hcard
  have h63 : (1 : ℝ) / 2 ^ 63 = 2 / 2 ^ 64 := by norm_num
  have hcard1 : 1 < Fintype.card K := by rw [hcard]; norm_num
  have hξ : M.ξ ≠ 0 := hM.ξ_ne
  have hgood : ∀ ω : Omega K, epsF ι M ω ≤ 2 / 2 ^ 64 → PPGood ι M ω := by
    intro ω hω
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [h63]; exact (hA ω t ht).trans hω
    · rw [h63]; exact (hB ω t ht).trans hω
  refine ⟨?_, ?_⟩
  · have hsub : (Finset.univ.filter (fun ω : Omega K => ¬ PPGood ι M ω)) ⊆
        Finset.univ.filter fun ω : Omega K => 2 / (2 : ℝ) ^ 64 < epsF ι M ω := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      by_contra h
      exact hω (hgood ω (not_lt.mp h))
    have hle : ((Finset.univ.filter (fun ω : Omega K => ¬ PPGood ι M ω)).card : ℝ) /
        Fintype.card (Omega K) ≤ 4 / 2 ^ 64 + 1 / 2 ^ 900 :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
        (by positivity)) hC
    exact lt_of_le_of_lt hle (by norm_num)
  · intro ω hω
    have hε : epsF ι M ω ≤ 2 / 2 ^ 64 → True := fun _ => trivial
    have h1 := phi_surj ι M hM ω
    have h2 := phi_surj_swap ι M hM ω
    have hf : gppDec (keyOf ι M ω) = gpp (keyOf ι M ω).swap := funext (gppDec_eq (keyOf ι M ω))
    have hc1 : ∀ t, t ∉ S1 (keyOf ι M ω) →
        HctrC.collProb (gpp (keyOf ι M ω)) t ≤ 2 / 2 ^ 64 := by
      intro t ht; rw [← h63]; exact hω.1 t ht
    have hc2 : ∀ t, t ∉ S1 (keyOf ι M ω).swap →
        HctrC.collProb (gpp (keyOf ι M ω).swap) t ≤ 2 / 2 ^ 64 := by
      intro t ht; rw [← h63, ← hf]; exact hω.2 t ht
    have hr := HctrG.recover_concrete ι M ω
    refine ⟨fun e => ?_, S1_exists_ne _ hcard1 h1, S1_exists_ne _ hcard1 h2, ?_, ?_⟩
    · obtain ⟨a1, a2, a3⟩ := HctrE.pp_simon hcard (keyOf ι M ω) h1 (2 / 2 ^ 64) (by positivity)
        le_rfl hc1 e
      obtain ⟨b1, b2, b3⟩ := HctrE.pp_simon hcard (keyOf ι M ω).swap h2 (2 / 2 ^ 64)
        (by positivity) le_rfl hc2 e
      rw [hf]
      exact ⟨a1, a2, a3, b1, b2, b3⟩
    · intro s hs h0
      have := hr.1 s hs h0
      unfold w1F at this
      rw [← this, mul_assoc, mul_inv_cancel₀ hξ, mul_one, ι.apply_symm_apply]
    · intro s hs h0
      have := hr.2 s hs h0
      unfold w2F at this
      rw [← this, mul_assoc, mul_inv_cancel₀ hξ, mul_one, ι.apply_symm_apply]

/-- Non-vacuity and failure: with `ξ = 0` the key formula cannot hold (it divides by `ξ`, and the
point `w = ι⁻¹ k · ξ` is `0` for every key). -/
theorem thm1_hctrpp_keys_content :
    (∃ (K F : Type) (_ : CommRing K) (_ : CharP K 2) (_ : Fintype K) (_ : DecidableEq K)
        (_ : Field F) (_ : CharP F 2) (_ : F ≃+ K × K) (M : HctrF.Model K F),
        M.Good ∧ Fintype.card K = 2 ^ 128) ∧
    (∃ (K F : Type) (_ : CommRing K) (_ : CharP K 2) (_ : Fintype K) (_ : DecidableEq K)
        (_ : Field F) (_ : CharP F 2) (ι : F ≃+ K × K) (M : HctrF.Model K F) (ω : Omega K),
        M.ξ = 0 ∧ HctrF.wOf ι M (sF ι M ω 0, sF ι M ω 1) = 0) := by
  obtain ⟨ι, M, hM, hc, -⟩ := HctrF.thm1_hctrpp_concrete_content
  refine ⟨⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, M, hM, hc⟩, ?_⟩
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, { M with ξ := 0 }, (0, fun _ => Equiv.refl _), rfl, ?_⟩
  simp [HctrF.wOf]

end Targets
