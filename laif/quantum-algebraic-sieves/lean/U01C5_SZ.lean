import Mathlib

/-!
Counting nonvanishing points of a nonzero multivariate polynomial over a finite field,
from the polynomial zero-count bound [2, Lemma 9].
-/

namespace U01C5

open MvPolynomial Finset
open scoped Classical

/-- A nonzero polynomial of total degree at most `d` over a finite field `K`
is nonzero at at least a `1 - d/|K|` fraction of the points of `K^V`. -/
theorem szero {K V : Type*} [Field K] [Fintype K] [Fintype V] (P : MvPolynomial V K)
    (hP : P ≠ 0) (d : ℕ) (hd : P.totalDegree ≤ d) :
    (1 - (d : ℝ) / Fintype.card K) * (Fintype.card K : ℝ) ^ Fintype.card V ≤
      ((Finset.univ.filter fun a : V → K => eval a P ≠ 0).card : ℝ) := by
  set e := Fintype.equivFin V
  set m := Fintype.card V
  set P' : MvPolynomial (Fin m) K := rename e P with hP'
  have hP'0 : P' ≠ 0 := fun h => hP (rename_injective _ e.injective (by simpa using h))
  have hdeg : P'.totalDegree ≤ d := (totalDegree_rename_le _ _).trans hd
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hP'0 (Finset.univ : Finset K)
  have hcardK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hzero : (Finset.univ.filter fun a : V → K => eval a P = 0).card =
      ((Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset K)).filter
        fun f => eval f P' = 0).card := by
    refine Finset.card_nbij' (fun a => a ∘ e.symm) (fun f => f ∘ e) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        implies_true, hP', eval_rename] at ha ⊢
      simpa [Function.comp_assoc] using ha
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        implies_true, hP', eval_rename] at hf ⊢
      simpa using hf
    · intro a _; ext v; simp
    · intro f _; ext i; simp
  have hsz' : (((Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset K)).filter
        fun f => eval f P' = 0).card : ℝ) ≤
      (P'.totalDegree : ℝ) / Fintype.card K * (Fintype.card K : ℝ) ^ m := by
    have h := hsz
    simp only [Finset.card_univ] at h
    rw [div_le_iff₀ (by positivity)] at h
    have h2 : (((Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset K)).filter
        fun f => eval f P' = 0).card : ℝ) ≤ ((P'.totalDegree : ℝ) / Fintype.card K) * (Fintype.card K : ℝ) ^ m := by
      have := (NNRat.cast_le (K := ℝ)).2 h
      simpa [NNRat.cast_div, NNRat.cast_pow, NNRat.cast_natCast] using this
    exact h2
  have htot : (Finset.univ.filter fun a : V → K => eval a P ≠ 0).card +
      (Finset.univ.filter fun a : V → K => eval a P = 0).card = (Fintype.card K) ^ m := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (V → K)))
      (fun a : V → K => eval a P = 0)
    rw [add_comm]
    simpa [m] using this
  have htot' : (((Finset.univ.filter fun a : V → K => eval a P ≠ 0).card : ℕ) : ℝ) +
      (((Finset.univ.filter fun a : V → K => eval a P = 0).card : ℕ) : ℝ) = (Fintype.card K : ℝ) ^ m := by
    exact_mod_cast htot
  have hdd : (P'.totalDegree : ℝ) / Fintype.card K ≤ (d : ℝ) / Fintype.card K :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdeg) hcardK.le
  have hpow : (0 : ℝ) ≤ (Fintype.card K : ℝ) ^ m := by positivity
  have := mul_le_mul_of_nonneg_right hdd hpow
  rw [hzero] at htot'
  nlinarith
end U01C5
