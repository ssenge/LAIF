import Mathlib
import U05T1_Cost
/-!
# Theorem 1 (reduction) with the recursion tree, the gcd cost and the remaining stages

For a monic squarefree `f` of degree at most `n` and `t = ceil (n ^ (1 / (1 + gamma)))`, the small part of `f`
leaves a monic squarefree rest `h` with at most `n / t` irreducible factors, all of degree greater than `t`, and
`a ^ (q ^ L) = a` on `K[X] / (h)` for some `0 < L < 2 ^ ell`. For every recursion tree whose root lists the
irreducible degrees of `h`, the total cost (squarefree stage, extraction, the recursion with order finding,
factorization of the order and gcds, and the equal-degree stage) is at most
`lam n * n ^ (1 + gamma / (1 + gamma)) * B` with `B` a polylogarithmic factor.
-/
namespace U05T1
open PolyFactor Polynomial

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem sum_degs_eq (h : K[X]) (hh : h.Monic) (R : RT)
    (hR : (R.degs : Multiset ℕ) = (UniqueFactorizationMonoid.normalizedFactors h).map natDegree) :
    R.degs.sum = h.natDegree := by
  rw [natDegree_eq_sum_factors h hh]
  have h1 : R.degs.sum = ((R.degs : Multiset ℕ)).sum := by simp
  rw [h1, hR]
  conv_lhs => rw [← Multiset.coe_toList (UniqueFactorizationMonoid.normalizedFactors h)]
  simp

/-- **Theorem 1 (reduction), with the recursion tree.** Correctness of the split of `f` into the small part and
the rest `h`, and for every well-formed recursion tree `R` whose root lists the irreducible degrees of `h`, the
cost of the squarefree stage, the extraction, the recursion (order finding, factorization of the order, gcds)
over its at most `2 * log2 n + 1` generations, and the equal-degree stage is at most
`lam n * n ^ (1 + gamma / (1 + gamma)) * (2 * (C_x 2 ^ gamma + C_o + 2 C_g + C_f) * (log2 n + 2) ^ 2 + C_s + C_e)`. -/
theorem theorem1_tree {γ Cx Co Cg Cf Cs Ce : ℝ} {lam : ℕ → ℝ} {ext : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℕ → ℝ}
    {fac : ℕ → ℝ} {gcdc : ℕ → ℕ → ℝ} {sqf edf : ℕ → ℝ}
    (hγ : 0 ≤ γ) (hCx : 0 ≤ Cx) (hCo : 0 ≤ Co) (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf) (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hlam : ∀ n, 0 ≤ lam n) (hext : ∀ n t, 0 ≤ ext n t) (hg0 : ∀ n m, 0 ≤ gcdc n m)
    (hx : ExtractionBound γ Cx lam ext) (ho : OrderFindingBoundN Co lam ordf) (hfb : FactorBound Cf lam fac)
    (hg : GcdBound Cg lam gcdc) (hs : SquarefreeBound Cs lam sqf) (he : EqualDegreeBound Ce lam edf)
    (f : K[X]) (hf : f.Monic) (hsq : Squarefree f) {n t : ℕ} (hn : 2 ≤ n) (hdeg : f.natDegree ≤ n)
    (ht : t = ⌈(n : ℝ) ^ (1 / (1 + γ))⌉₊) (S T : Finset ℕ)
    (_hS : ∀ s ∈ S, 0 < s) (_hT : ∀ s ∈ T, 0 < s)
    (hcov : DivisorCover t (S.image (fun s : ℕ => (s : ℤ))) (T.image (fun s : ℕ => (s : ℤ)))) :
    ∃ h : K[X], f = smallPart f S T * h ∧ h.Monic ∧ Squarefree h ∧
      (∀ p : K[X], Irreducible p → p ∣ h → t < p.natDegree) ∧
      (UniqueFactorizationMonoid.normalizedFactors h).card ≤ n / t ∧
      (∃ L : ℕ, L < 2 ^ ell n t ∧ 0 < L ∧ ∀ a : AdjoinRoot h, a ^ (Fintype.card K ^ L) = a) ∧
      ∀ R : RT, Wf n t R →
        (R.degs : Multiset ℕ) = (UniqueFactorizationMonoid.normalizedFactors h).map natDegree →
        sqf n + treeCost ext ordf fac gcdc n t R (2 * Nat.log 2 n + 1) + edf n ≤
          lam n * (n : ℝ) ^ (1 + γ / (1 + γ)) *
            (2 * ((Cx * 2 ^ γ + (Co + 2 * Cg) + Cf) * ((Nat.log 2 n : ℝ) + 2) ^ 2) + Cs + Ce) := by
  have htpos : 0 < t := by
    rw [ht]
    apply Nat.ceil_pos.2
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  obtain ⟨h, hfh, hhm, hhs, hbig, hcard, hL⟩ := reduction_correct f hf hsq htpos hdeg S T hcov
  refine ⟨h, hfh, hhm, hhs, hbig, hcard, hL, ?_⟩
  intro R hR hroot
  have hdegh : h.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_le_of_dvd ⟨smallPart f S T, hfh.trans (mul_comm _ _)⟩ hf.ne_zero) hdeg
  have hRsum : R.degs.sum ≤ n := by rw [sum_degs_eq h hhm R hroot]; exact hdegh
  have hCo' : 0 ≤ Co + 2 * Cg := by positivity
  have hcost1 := treeCost_le htpos hg0 hR hRsum (2 * Nat.log 2 n + 1) (ext := ext) (ordf := ordf) (fac := fac)
  have hcost2 := total_cost_double hγ hCx hCo' hCf hlam hext hx (ordfG_bound hCo hCg hlam ho hg) hfb hn ht
    (levels := levels R (2 * Nat.log 2 n + 1)) (by rw [levels_length]) (levels_valid hR hRsum _)
  set N : ℝ := (n : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ n)
  set P : ℝ := N ^ (1 + γ / (1 + γ)) with hP
  have hNP : N ≤ P := by
    calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ P := Real.rpow_le_rpow_of_exponent_le hN1 (by
          have : 0 ≤ γ / (1 + γ) := by positivity
          linarith)
  have hl := hlam n
  have h1 : sqf n ≤ Cs * lam n * P :=
    (hs n).trans (by
      have := mul_le_mul_of_nonneg_left hNP (mul_nonneg hCs hl)
      linarith)
  have h2 : edf n ≤ Ce * lam n * P :=
    (he n).trans (by
      have := mul_le_mul_of_nonneg_left hNP (mul_nonneg hCe hl)
      linarith)
  have : lam n * P * (2 * ((Cx * 2 ^ γ + (Co + 2 * Cg) + Cf) * ((Nat.log 2 n : ℝ) + 2) ^ 2) + Cs + Ce) =
      2 * (lam n * P * ((Cx * 2 ^ γ + (Co + 2 * Cg) + Cf) * ((Nat.log 2 n : ℝ) + 2) ^ 2)) +
        Cs * lam n * P + Ce * lam n * P := by ring
  rw [this]
  linarith

end U05T1
