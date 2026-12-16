import Mathlib
import U12L13_Window
import U12L13_LemB
import U12L13_SumA
import U12L13_Count

/-!
# Lemma 13(d), the ideal-count quantity, and non-vacuity statements

`R = 𝓞 K` is the ring of integers of the cyclotomic field `K = ℚ(ζ_c)`, `n = φ(c)`.
-/

open Ideal NumberField RingOfIntegers

namespace U12L13
variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [hK : IsCyclotomicExtension {c} ℚ K]

section D
variable (q : ℕ) [hq : Fact q.Prime] (a : Ideal (𝓞 K))

include hK in
/-- Lemma 13(d). Let `q` be prime and `a ⊇ qR` an ideal with `Nm(a) ≤ q^{n/2}`. Let `W` be a set of
coefficient positions `j` of the basis `1, ζ, ..., ζ^{n-1}`, either all with `j < n/2`, or all with
`n/2 ≤ j`. Then the map `a / qR → F_q^W` sending an element to its coefficients at the positions of
`W` is surjective and all its fibres have the same size `|a/qR| / q^{|W|}`. Hence a uniform element
of `a / qR` has uniform coefficients on `W`; equivalently the coefficients are uniform in `F_q`
and independent. -/
theorem lemma13d (hqa : qI K q ≤ a)
    (hN : ((absNorm a : ℕ) : ℝ) ≤ (q : ℝ) ^ ((c.totient : ℝ) / 2))
    (W : Finset (Fin (pbZ c K).dim))
    (hW : (∀ j ∈ W, 2 * (j : ℕ) < c.totient) ∨ (∀ j ∈ W, c.totient ≤ 2 * (j : ℕ))) :
    Function.Surjective (piW c K q a W) ∧
      ∀ t : W → ZMod q,
        Nat.card {x : Ma K q a // piW c K q a W x = t} * q ^ W.card = Nat.card (Ma K q a) := by
  have hdim := pbZ_dim c K
  have hN' : absNorm a ^ 2 ≤ q ^ (pbZ c K).dim := by
    have h1 : (((absNorm a : ℕ) : ℝ)) ^ 2 ≤ ((q : ℝ) ^ ((c.totient : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hN 2
    have h2 : ((q : ℝ) ^ ((c.totient : ℝ) / 2)) ^ 2 = (q : ℝ) ^ c.totient := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [show ((c.totient : ℝ) / 2 * ((2 : ℕ) : ℝ)) = (c.totient : ℝ) by push_cast; ring]
      exact Real.rpow_natCast _ _
    rw [h2] at h1
    rw [hdim]
    exact_mod_cast h1
  have hW' : (∀ j ∈ W, 2 * (j : ℕ) < (pbZ c K).dim) ∨ (∀ j ∈ W, (pbZ c K).dim ≤ 2 * (j : ℕ)) := by
    rcases hW with h | h
    · left; intro j hj; have := h j hj; omega
    · right; intro j hj; have := h j hj; omega
  exact ⟨piW_surj c K q a hqa hN' W hW', fun t => piW_fibres c K q a hqa hN' W hW' t⟩

include hK in
/-- Non-vacuity of (d), hypotheses: the whole ring satisfies them. -/
theorem lemma13d_hyp_sat :
    qI K q ≤ ⊤ ∧ ((absNorm (⊤ : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ (q : ℝ) ^ ((c.totient : ℝ) / 2) := by
  refine ⟨le_top, ?_⟩
  rw [Ideal.absNorm_top]
  have : (1 : ℝ) ≤ q := by exact_mod_cast hq.out.one_lt.le
  simpa using Real.one_le_rpow this (by positivity)

include hK in
/-- Non-vacuity of (d), conclusion: for `a = qR` (the norm bound fails) the coefficient map onto
the position `0` is not surjective. -/
theorem lemma13d_fails_without_norm_bound :
    ¬ Function.Surjective (piW c K q (qI K q)
      ({⟨0, by rw [pbZ_dim]; exact Nat.totient_pos.2 (NeZero.pos c)⟩} :
        Finset (Fin (pbZ c K).dim))) := by
  intro hs
  obtain ⟨x, hx⟩ := hs (fun _ => 1)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x.1
  have hmem : Ideal.Quotient.mk (qI K q) y ∈ Ma K q (qI K q) := hy ▸ x.2
  have hyq : y ∈ qI K q := (mk_mem_Ma K q (qI K q) le_rfl y).1 hmem
  have hdv : (q : 𝓞 K) ∣ y := Ideal.mem_span_singleton.1 hyq
  have hcf : cf c K q y = 0 := (cf_eq_zero_iff c K q y).2 hdv
  have hxe : x = ⟨Ideal.Quotient.mk (qI K q) y, hmem⟩ := Subtype.ext hy.symm
  have h1 := congr_fun hx ⟨⟨0, by rw [pbZ_dim]; exact Nat.totient_pos.2 (NeZero.pos c)⟩, by simp⟩
  rw [hxe, piW_mk, hcf] at h1
  simp at h1

end D
end U12L13
