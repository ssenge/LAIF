import Mathlib
import U07W1_Tail
import U07M1_Main

/-!
# Instances of the gate-level statements

The three gate-level claims hold together over `GF(2^128)` and `GF(2^256)`, and the hypotheses of
the HCTR++ claim are met: a key `omega` with `epsF <= 2 / 2^64` exists, the bit identifications
exist, and the sample law is nonzero at some outcome.
-/

set_option exponentiation.threshold 1000

open Finset SimonHCTR SimonHCTR.Simon HctrE HctrF U07T1 Targets Targets.Circuit U07Y U07M2

namespace U07W1

/-- All three gate-level claims over `GF(2^128)` with the hash model of the HCTR++ instance, with
the hypotheses of the HCTR++ claim satisfiable together. -/
theorem theorem1_gate_level_content_all :
    ∃ (ι : F256 ≃+ F128 × F128) (M : HctrF.Model F128 F256) (hM : M.Good),
      Hctr2GateClaim F128 card_F128 ∧
      ChctrGateClaim F128 card_F128 id Function.injective_id ∧
      PPGateClaim F128 F256 ι M hM card_F128 ∧
      (∃ ω : Omega F128, epsF ι M ω ≤ 2 / 2 ^ 64 ∧
        ∃ (e : (F128 × (Fin 1 → F128 × F128)) ≃+ Vec 384) (e' : (Fin 1 → F128 × F128) ≃+ Vec 256),
          ∃ y : Vec 384, ppLaw (keyOf ι M ω) e e' y ≠ 0) := by
  obtain ⟨ι, M, hM, hcl, -, -, -, ⟨ω0⟩, ⟨e⟩⟩ := U07M1.theorem1_content_all
  obtain ⟨e'⟩ : Nonempty ((Fin 1 → F128 × F128) ≃+ Vec 256) :=
    exists_bitEquiv (fun x => by ext <;> simp [CharTwo.add_self_eq_zero]) (by
      rw [Fintype.card_fun, Fintype.card_prod, card_F128, Fintype.card_fin, ← pow_add, pow_one])
  have hbad := (HctrF.thm1_hctrpp_concrete ι M hM card_F128).2.2.1
  have hex : ∃ ω : Omega F128, epsF ι M ω ≤ 2 / 2 ^ 64 := by
    by_contra hno
    push_neg at hno
    have hall : (Finset.univ.filter fun ω : Omega F128 => 2 / (2 : ℝ) ^ 64 < epsF ι M ω) =
        Finset.univ := Finset.filter_true_of_mem fun ω _ => hno ω
    rw [hall, Finset.card_univ, div_self (by
      exact_mod_cast (Fintype.card_pos (α := Omega F128)).ne')] at hbad
    have : (4 : ℝ) / 2 ^ 64 + 1 / 2 ^ 900 < 1 := by norm_num
    linarith
  obtain ⟨ω, hω⟩ := hex
  refine ⟨ι, M, hM, hctr2_gate_claim card_F128, chctr_gate_claim card_F128 Function.injective_id,
    pp_gate_claim ι M hM card_F128, ω, hω, e, e', ?_⟩
  by_contra hno
  push_neg at hno
  have h1 := HctrB.sum_simonProb_one (bitFn e (gpp (keyOf ι M ω)))
  have h0 : ∀ y, simonProb (bitFn e (gpp (keyOf ι M ω))) y = 0 := fun y => by
    rw [← pp_gate_law (keyOf ι M ω) e e' card_F128 y]
    exact hno y
  simp [h0] at h1

end U07W1
