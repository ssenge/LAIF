import MultiFactorNV
namespace MultiFactor
open Finset

/-- Lemma 1 (second-moment bound), final form. Under the zero-free half plane `Re s > 1/2`
for non-principal Dirichlet L-functions (`GRH_Dirichlet`) and the character sum bound
`CharSumBound` ([1, Prop. 3.9] with `α = 1/2`), for all large `d`, every `N ≤ e^{d²}` and
every `H ≥ e^{10 d}`, the sum over the characters mod `N` of order at least `e^{10 d}` of
`E[|F_{χ,H}(b)|²]^{1/2}`, with `b_1, …, b_d` independent uniform primes `≤ ⌊e^{21 d}⌋` not
dividing `N`, is at most `d^{-2d} H^d`. -/
theorem U04L1_lemma1 (hGRH : GRH_Dirichlet) (hCSB : CharSumBound) :
    ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) →
      ∀ H : ℕ, Real.exp (10 * (d : ℝ)) ≤ H →
        ∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ N =>
            Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)),
          Real.sqrt (avgR (Fintype.piFinset fun _ : Fin d =>
              primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊) (fun b => ‖Fchar χ H d b‖ ^ 2)) ≤
        (d : ℝ) ^ (-(2 * (d : ℝ))) * (H : ℝ) ^ d :=
  lemma1 hGRH hCSB

/-- Non-vacuity: the side conditions of the final form are satisfiable together
(`d = 1`, `N = 1`, `H = ⌈e^{10}⌉`), and the zero-free hypothesis is not needed for them. -/
theorem U04L1_conditions_satisfiable :
    ∃ (d N H : ℕ), 1 ≤ d ∧ 1 ≤ N ∧ (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) ∧
      Real.exp (10 * (d : ℝ)) ≤ H := by
  refine ⟨1, 1, ⌈Real.exp 10⌉₊, le_refl _, le_refl _, ?_, ?_⟩
  · simp
  · simpa using Nat.le_ceil (Real.exp 10)

/-- The restriction to characters of large order cannot be dropped: summing over all
characters modulo `1` with `d = 1`, `H = 1` gives `3 > 1 = d^{-2d} H^d`. -/
theorem U04L1_order_restriction_needed :
    ¬ (∑ χ : DirichletCharacter ℂ 1,
        Real.sqrt (avgR (Fintype.piFinset fun _ : Fin 1 =>
          primesUpTo 1 ⌊Real.exp (21 * ((1 : ℕ) : ℝ))⌋₊) (fun b => ‖Fchar χ 1 1 b‖ ^ 2)) ≤
      ((1 : ℕ) : ℝ) ^ (-(2 * ((1 : ℕ) : ℝ))) * ((1 : ℕ) : ℝ) ^ 1) := by
  intro h
  have hne : (Fintype.piFinset fun _ : Fin 1 =>
      primesUpTo 1 ⌊Real.exp (21 * ((1 : ℕ) : ℝ))⌋₊).Nonempty := by
    refine ⟨fun _ => 2, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    simp only [primesUpTo, mem_filter, mem_range]
    refine ⟨?_, Nat.prime_two, by simp⟩
    have : (22 : ℝ) ≤ Real.exp (21 * ((1 : ℕ) : ℝ)) := by
      have := Real.add_one_le_exp (21 * ((1 : ℕ) : ℝ)); simp at this ⊢; linarith
    have h22 : 22 ≤ ⌊Real.exp (21 * ((1 : ℕ) : ℝ))⌋₊ := Nat.le_floor (by exact_mod_cast this)
    omega
  have hF : ∀ (χ : DirichletCharacter ℂ 1) (b : Fin 1 → ℕ), Fchar χ 1 1 b = 3 := by
    intro χ b
    have := dir1_eq_one χ
    subst this
    simp only [Fchar, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    rw [MulChar.one_apply (isUnit_of_subsingleton _)]
    simp
  have hs : ∀ χ : DirichletCharacter ℂ 1, Real.sqrt (avgR (Fintype.piFinset fun _ : Fin 1 =>
      primesUpTo 1 ⌊Real.exp (21 * ((1 : ℕ) : ℝ))⌋₊) (fun b => ‖Fchar χ 1 1 b‖ ^ 2)) = 3 := by
    intro χ
    simp only [hF, avgR]
    have hc : ((Fintype.piFinset fun _ : Fin 1 =>
      primesUpTo 1 ⌊Real.exp (21 * ((1 : ℕ) : ℝ))⌋₊).card : ℝ) ≠ 0 := by
      exact_mod_cast hne.card_pos.ne'
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc]
    rw [show ‖(3 : ℂ)‖ ^ 2 = 3 ^ 2 by simp, one_mul]
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  simp only [hs] at h
  have : (Finset.univ : Finset (DirichletCharacter ℂ 1)).card = 1 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 1]; simp
  rw [Finset.sum_const, this] at h
  norm_num at h

end MultiFactor
