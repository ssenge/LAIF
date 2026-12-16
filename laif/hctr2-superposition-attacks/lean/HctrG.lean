import Mathlib
import HctrE
import HctrF

/-!
# Concrete hash-key event for CHCTR, and key recovery for concrete HCTR++

(1) CHCTR. The hash keys are `w₁ = f(π₁ 0)` and `w₂ = f(π₂ 0)` for an injective map `f`
(for instance the identity). The event `W` of `HctrE.thm1_chctr` is instantiated by
`{ f(π₁ 0) = f(π₂ 0) }`. The size hypothesis `hW` is proved for it (the event has probability
`1/2^128`), and `hWs` follows from `surj_of_ne`.

(2) HCTR++. The concrete theorem `HctrF.thm1_hctrpp_concrete` is combined with the recovery of the
hash key from a nonzero element of `S_1`.
-/
namespace HctrG
open Finset HctrE SimonHCTR SimonHCTR.Simon

section CHCTR
variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- The event `f(π₁ 0) = f(π₂ 0)` on pairs of permutations. -/
def WConc (f : K → K) (p q : Equiv.Perm K) : Prop := f (p 0) = f (q 0)

instance (f : K → K) (p q : Equiv.Perm K) : Decidable (WConc f p q) :=
  inferInstanceAs (Decidable (f (p 0) = f (q 0)))

/-- The permutations with prescribed value at `0` have all the same number. -/
lemma card_fiber_eq (a b : K) :
    (univ.filter (fun q : Equiv.Perm K => q 0 = a)).card =
      (univ.filter (fun q : Equiv.Perm K => q 0 = b)).card := by
  refine Finset.card_nbij' (fun q => Equiv.swap a b * q) (fun q => Equiv.swap a b * q) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hq ⊢
    simp [hq]
  · intro q hq
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hq ⊢
    simp [hq]
  · intro q _; simp [← mul_assoc]
  · intro q _; simp [← mul_assoc]

lemma card_fiber_mul (a : K) :
    (univ.filter (fun q : Equiv.Perm K => q 0 = a)).card * Fintype.card K =
      Fintype.card (Equiv.Perm K) := by
  have h1 : (univ : Finset (Equiv.Perm K)).card =
      ∑ b : K, (univ.filter (fun q : Equiv.Perm K => q 0 = b)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun q : Equiv.Perm K => q 0)
      (fun _ _ => mem_univ _)]
  rw [Finset.card_univ] at h1
  rw [h1, Finset.sum_congr rfl (fun b _ => card_fiber_eq b a)]
  simp [mul_comm]

/-- The event `{f(π₁ 0) = f(π₂ 0)}` has probability at most `1/2^128` for injective `f`
(so it meets the size hypothesis `hW` of `thm1_chctr`). -/
theorem hW_conc (hcard : Fintype.card K = 2 ^ 128) {f : K → K} (hf : Function.Injective f) :
    (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => WConc f p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm K × Equiv.Perm K) := by
  have hsub : (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => WConc f p.1 p.2)) =
      univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => p.1 0 = p.2 0) := by
    ext p; simp [WConc, hf.eq_iff]
  rw [hsub]
  have hc : (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => p.1 0 = p.2 0)).card *
      Fintype.card K = Fintype.card (Equiv.Perm K) * Fintype.card (Equiv.Perm K) := by
    have : (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => p.1 0 = p.2 0)).card =
        ∑ a : Equiv.Perm K, (univ.filter (fun q : Equiv.Perm K => a 0 = q 0)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun a _ => (Finset.card_filter _ _).symm)
    rw [this, Finset.sum_mul]
    have h2 : ∀ a : Equiv.Perm K,
        (univ.filter (fun q : Equiv.Perm K => a 0 = q 0)).card * Fintype.card K =
          Fintype.card (Equiv.Perm K) := by
      intro a
      have := card_fiber_mul (K := K) (a 0)
      simpa [eq_comm] using this
    rw [Finset.sum_congr rfl (fun a _ => h2 a)]
    simp
  rw [Fintype.card_prod]
  set A := (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => p.1 0 = p.2 0)).card
  set P := Fintype.card (Equiv.Perm K)
  rw [hcard] at hc
  have h3 : A * 2 ^ 128 = P * P := hc
  have hN : (2 : ℕ) ^ 256 = 2 ^ 128 * 2 ^ 128 := by norm_num
  rw [hN, ← mul_assoc]
  have h4 : A * 2 ^ 128 * 2 ^ 128 = P * P * 2 ^ 128 := by rw [h3]
  rw [h4]
  have : P * P * 2 ^ 128 ≤ (2 ^ 128 + 1) * (P * P) := by nlinarith [Nat.zero_le (P * P)]
  exact this

/-- Without injectivity the size hypothesis fails: for a constant `f` the event is everything. -/
theorem hW_fails_const (hcard : Fintype.card K = 2 ^ 128) (c : K) :
    ¬ ((univ.filter (fun p : Equiv.Perm K × Equiv.Perm K =>
        WConc (fun _ => c) p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm K × Equiv.Perm K)) := by
  intro h
  have hall : (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K =>
      WConc (fun _ => c) p.1 p.2)) = univ := by
    ext p; simp [WConc]
  rw [hall, Finset.card_univ] at h
  have hP : 0 < Fintype.card (Equiv.Perm K × Equiv.Perm K) := Fintype.card_pos
  have : (2 : ℕ) ^ 128 + 1 < 2 ^ 256 := by norm_num
  nlinarith

/-- **Theorem 1 for CHCTR with the concrete event** `W = {f(π₁ 0) = f(π₂ 0)}`: the hash keys are
`w_i = f(π_i 0)` with `f` injective, and neither `hW` nor `hWs` is assumed. -/
theorem thm1_chctr_concrete (hcard : Fintype.card K = 2 ^ 128) {f : K → K}
    (hf : Function.Injective f) :
    ((HctrC.badC (WConc f)).card * 2 ^ 127 < Fintype.card (Equiv.Perm K × Equiv.Perm K)) ∧
    ∀ (π1 π2 : Equiv.Perm K) (w1 w2 : K) (k1 k2 : HCTR2Key K 2), (⇑π1 = k1.E) → (⇑π2 = k2.E) →
      w1 = f (π1 0) → w2 = f (π2 0) →
      k1.lam = lamPoly 2 w1 → k2.lam = lamPoly 2 w2 → (π1, π2) ∉ HctrC.badC (WConc f) →
      (∀ S, k1.X S 0 = k1.E (S + 1)) → (∀ S, k2.X S 0 = k2.E (S + 1)) →
      ∀ e : (K × (Fin 2 → K)) ≃+ Vec 384,
        w1 ≠ w2 ∧
        (∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (HctrC.gC k1 k2)) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ SC k1 k2) ∧
        Summable (HctrB.tailProb (bitFn e (HctrC.gC k1 k2)) 256) ∧
        HctrB.expectedSamples (bitFn e (HctrC.gC k1 k2)) 256 ≤ 258 ∧
        (∃ s ∈ SC k1 k2, s.2 0 ≠ 0) ∧
        (∀ s ∈ SC k1 k2, s.2 0 ≠ 0 → ∀ X : K,
          X ^ 2 + (s.2 1 / s.2 0) * X + s.1 / s.2 0 = 0 ↔ X = w1 ∨ X = w2) := by
  have H := thm1_chctr hcard (WConc f) (hW_conc hcard hf)
  refine ⟨H.1, ?_⟩
  intro π1 π2 w1 w2 k1 k2 hπ1 hπ2 hw1 hw2 hl1 hl2 hbad hX1 hX2 e
  refine H.2 π1 π2 w1 w2 k1 k2 hπ1 hπ2 hl1 hl2 hbad hX1 hX2 ?_ e
  intro hns
  by_contra hW
  apply hns
  have hne : w1 ≠ w2 := by
    intro h; apply hW; rw [hw1, hw2] at h; exact h
  rw [hl1, hl2]
  exact surj_of_ne hne

/-- Non-vacuity of the concrete CHCTR statement (`f = id`): the size hypothesis holds and the
remaining hypotheses are met together, with `w_i = π_i 0`. -/
theorem thm1_chctr_concrete_content (hcard : Fintype.card K = 2 ^ 128) :
    Function.Injective (id : K → K) ∧
    (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => WConc id p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm K × Equiv.Perm K) ∧
    ∃ (π1 π2 : Equiv.Perm K) (k1 k2 : HCTR2Key K 2), (⇑π1 = k1.E) ∧ (⇑π2 = k2.E) ∧
      k1.lam = lamPoly 2 (id (π1 0)) ∧ k2.lam = lamPoly 2 (id (π2 0)) ∧
      (π1, π2) ∉ HctrC.badC (WConc id) ∧
      (∀ S, k1.X S 0 = k1.E (S + 1)) ∧ (∀ S, k2.X S 0 = k2.E (S + 1)) ∧
      π1 0 ≠ π2 0 := by
  refine ⟨Function.injective_id, hW_conc hcard Function.injective_id, ?_⟩
  have h := (thm1_chctr_concrete hcard Function.injective_id).1
  have hex : ∃ p : Equiv.Perm K × Equiv.Perm K, p ∉ HctrC.badC (WConc id) := by
    by_contra hcon
    push_neg at hcon
    have : HctrC.badC (WConc id) = Finset.univ := Finset.eq_univ_of_forall hcon
    rw [this, Finset.card_univ] at h
    have hP : 0 < Fintype.card (Equiv.Perm K × Equiv.Perm K) := Fintype.card_pos
    have h2 : Fintype.card (Equiv.Perm K × Equiv.Perm K) * 1 ≤
        Fintype.card (Equiv.Perm K × Equiv.Perm K) * 2 ^ 127 :=
      Nat.mul_le_mul_left _ Nat.one_le_two_pow
    omega
  obtain ⟨⟨π1, π2⟩, hp⟩ := hex
  refine ⟨π1, π2,
    { E := π1, Einv := π1.symm, L := 0, X := fun S _ => π1 (S + 1), c := 0,
      lam := lamPoly 2 (id (π1 0)) },
    { E := π2, Einv := π2.symm, L := 0, X := fun S _ => π2 (S + 1), c := 0,
      lam := lamPoly 2 (id (π2 0)) }, rfl, rfl, rfl, rfl, hp, fun _ => rfl, fun _ => rfl, ?_⟩
  intro h0
  apply hp
  simp only [HctrC.badC, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr (Or.inr h0))

end CHCTR

section PP
open HctrF
variable {K F : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] [Field F] [CharP F 2]
  (ι : F ≃+ K × K) (M : HctrF.Model K F)

/-- Key recovery for the concrete HCTR++ key: a nonzero element `s = (a, δ)` of `S_1` gives the
hash key `w₁ = ι⁻¹(a, 0) / ι⁻¹(δ)`; for the exchanged key `S_1` gives `w₂`. -/
theorem recover_concrete (ω : Omega K) :
    (∀ s ∈ S1 (keyOf ι M ω), s.2 0 ≠ 0 →
      w1F ι M ω = ι.symm (s.1, 0) / ι.symm (s.2 0)) ∧
    (∀ s ∈ S1 (keyOf ι M ω).swap, s.2 0 ≠ 0 →
      w2F ι M ω = ι.symm (s.1, 0) / ι.symm (s.2 0)) := by
  refine ⟨fun s hs h0 => recover_S1 ι _ (keyOf ι M ω) rfl hs h0,
    fun s hs h0 => recover_S1 ι _ (keyOf ι M ω).swap rfl hs h0⟩

/-- **Theorem 1 for HCTR++, concrete, with key recovery**: `thm1_hctrpp_concrete` together with the
recovery of the hash keys `w₁` (encryption) and `w₂` (decryption) from a nonzero element of `S_1`,
and the existence of such an element on every key with `ε(ω) ≤ 2^(1-n/2)`. -/
theorem thm1_hctrpp_concrete_rec (hM : M.Good) (hcard : Fintype.card K = 2 ^ 128) :
    (∀ ω : Omega K, ∀ t, t ∉ S1 (keyOf ι M ω) →
        HctrC.collProb (gpp (keyOf ι M ω)) t ≤ epsF ι M ω) ∧
    (∀ ω : Omega K, ∀ t, t ∉ S1 (keyOf ι M ω).swap →
        HctrC.collProb (gppDec (keyOf ι M ω)) t ≤ epsF ι M ω) ∧
    ((((Finset.univ.filter fun ω : Omega K => 2 / (2 : ℝ) ^ 64 < epsF ι M ω).card : ℕ) : ℝ)
        / Fintype.card (Omega K) ≤ 4 / 2 ^ 64 + 1 / 2 ^ 900) ∧
    (∀ ω : Omega K, epsF ι M ω ≤ 2 / 2 ^ 64 →
      ∀ e : (K × (Fin 1 → K × K)) ≃+ Vec 384,
        (∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (gpp (keyOf ι M ω))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S1 (keyOf ι M ω)) ∧
        Summable (HctrB.tailProb (bitFn e (gpp (keyOf ι M ω))) 256) ∧
        HctrB.expectedSamples (bitFn e (gpp (keyOf ι M ω))) 256 ≤ 258) ∧
    (∀ ω : Omega K, epsF ι M ω ≤ 2 / 2 ^ 64 →
      ∀ e : (K × (Fin 1 → K × K)) ≃+ Vec 384,
        (∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (gppDec (keyOf ι M ω))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S1 (keyOf ι M ω).swap) ∧
        Summable (HctrB.tailProb (bitFn e (gppDec (keyOf ι M ω))) 256) ∧
        HctrB.expectedSamples (bitFn e (gppDec (keyOf ι M ω))) 256 ≤ 258) ∧
    (∀ ω : Omega K,
      (∃ s ∈ S1 (keyOf ι M ω), s.2 0 ≠ 0) ∧
      (∀ s ∈ S1 (keyOf ι M ω), s.2 0 ≠ 0 →
        w1F ι M ω = ι.symm (s.1, 0) / ι.symm (s.2 0)) ∧
      (∀ s ∈ S1 (keyOf ι M ω).swap, s.2 0 ≠ 0 →
        w2F ι M ω = ι.symm (s.1, 0) / ι.symm (s.2 0))) := by
  obtain ⟨a, b, c, d, e⟩ := thm1_hctrpp_concrete ι M hM hcard
  refine ⟨a, b, c, d, e, fun ω => ⟨?_, (recover_concrete ι M ω).1, (recover_concrete ι M ω).2⟩⟩
  have : 1 < Fintype.card K := by rw [hcard]; norm_num
  exact S1_exists_ne (keyOf ι M ω) this (phi_surj ι M hM ω)

/-- Without `s.2 0 ≠ 0` the recovery formula fails: `0 ∈ S_1`, and it would give `w₁ = 0`, but
`w₁ ≠ 0` for a good model. -/
theorem recover_fails_without_h0 (hM : M.Good) (ω : Omega K) :
    (0 : K × (Fin 1 → K × K)) ∈ S1 (keyOf ι M ω) ∧
      ¬ (w1F ι M ω = ι.symm ((0 : K × (Fin 1 → K × K)).1, 0) /
        ι.symm ((0 : K × (Fin 1 → K × K)).2 0)) := by
  have hw : w1F ι M ω ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) hM.ξ_ne
    have h0 := ι.symm.injective (h.trans (map_zero ι.symm).symm)
    have a : sF ι M ω 0 = 0 := congrArg Prod.fst h0
    have b : sF ι M ω 1 = 0 := congrArg Prod.snd h0
    exact sF_ne ι M ω (i := 0) (j := 1) (by decide) (a.trans b.symm)
  refine ⟨(S1 (keyOf ι M ω)).zero_mem, ?_⟩
  simp
  exact hw
end PP

#print axioms WConc
#print axioms hW_conc
#print axioms hW_fails_const
#print axioms thm1_chctr_concrete
#print axioms thm1_chctr_concrete_content
#print axioms recover_concrete
#print axioms thm1_hctrpp_concrete_rec
#print axioms recover_fails_without_h0

end HctrG
