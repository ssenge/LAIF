import Mathlib
import U12L13_Split

/-!
# Lemma 13(c): the number of ideals dividing a prime `q`
-/

open Ideal NumberField RingOfIntegers

namespace U12L13
variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [hK : IsCyclotomicExtension {c} ℚ K]

lemma card_T (p : ℕ) [hp : Fact p.Prime] :
    (T K p).card = (primesOver (span {(p:ℤ)}) (𝓞 K)).ncard := by
  unfold T
  rw [dif_pos hp.out]
  rw [Set.ncard_eq_toFinset_card _ (IsDedekindDomain.primesOver_finite (span {((p : ℕ) : ℤ)}) (𝓞 K))]

lemma map_qI (p : ℕ) : (span {(p:ℤ)}).map (algebraMap ℤ (𝓞 K)) = qI K p := by
  simp [qI, Ideal.map_span]

include hK in
/-- For `P` above `p`, the multiplicity of `P` in `p R` is the ramification index. -/
lemma mult_eq (p : ℕ) [hp : Fact p.Prime] (P : Ideal (𝓞 K)) (hP : P ∈ T K p) :
    mult (qI K p) P = (span {(p:ℤ)}).ramificationIdxIn (𝓞 K) := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {c} ℚ K
  obtain ⟨h1, h2⟩ := (mem_T K hp.out).1 hP
  have hne : (span {(p:ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rw [map_qI]; exact qI_ne_bot K hp.out.ne_zero
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (span {(p:ℤ)}) P Gal(K/ℚ),
    IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (span {(p:ℤ)}) P hne, map_qI]
  rfl

include hK in
/-- Lemma 13(c): at most `2^n` ideals of `R` divide a prime `q`. -/
theorem lemma13c (q : ℕ) (hq : q.Prime) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ a, a ∈ S ↔ a ∣ qI K q) : S.card ≤ 2 ^ c.totient := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hI := qI_ne_bot K hq.ne_zero
  have hSd : S = divs (qI K q) := by
    ext a; rw [hS, mem_divs_iff hI]
  rw [hSd, card_divs]
  have h1 : ∏ P : pf (qI K q), (mult (qI K q) P + 1) ≤ ∏ P : pf (qI K q), 2 ^ mult (qI K q) P :=
    Finset.prod_le_prod' (fun P _ => Nat.succ_le_of_lt Nat.lt_two_pow_self)
  refine h1.trans ?_
  have h2 := prod_pf_qI K hq.ne_zero (fun P => 2 ^ mult (qI K q) P)
  rw [h2, hq.primeFactors, Finset.prod_singleton]
  rw [Finset.prod_congr rfl (fun P hP => by rw [mult_eq c K q P hP])]
  rw [Finset.prod_const, card_T K q]
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  have := gef_eq c K q
  have hf : 1 ≤ (span {(q:ℤ)}).inertiaDegIn (𝓞 K) := by
    rcases Nat.eq_zero_or_pos ((span {(q:ℤ)}).inertiaDegIn (𝓞 K)) with h | h
    · rw [h] at this; simp at this; exact absurd this.symm (Nat.totient_pos.2 (NeZero.pos c)).ne'
    · exact h
  nlinarith [this]

end U12L13
