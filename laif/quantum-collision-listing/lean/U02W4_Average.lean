import U02W4_Iterate

/-!
# The average success law over a random iteration count

For `0 < θ < π/2` and `M ≥ 1 / sin (2θ)` the average of `sin² ((2j+1) θ)` over `j < M` equals
`1/2 - sin (4Mθ) / (4 M sin (2θ))` and is at least `1/4`.  This gives the success law of one round.
-/

open scoped BigOperators

namespace U02W4

/-- Closed form of the sum of `sin²((2j+1)θ)`. -/
theorem sum_sin_sq (θ : ℝ) (hs : Real.sin (2 * θ) ≠ 0) (M : ℕ) :
    ∑ j ∈ Finset.range M, Real.sin ((2 * j + 1) * θ) ^ 2 =
      M / 2 - Real.sin (4 * M * θ) / (4 * Real.sin (2 * θ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    set ψ := (4 * (M : ℝ) + 2) * θ with hψ
    have e1 : 4 * (M : ℝ) * θ = ψ - 2 * θ := by rw [hψ]; ring
    have e2 : 4 * ((M + 1 : ℕ) : ℝ) * θ = ψ + 2 * θ := by rw [hψ]; push_cast; ring
    have e3 : 2 * ((2 * (M : ℝ) + 1) * θ) = ψ := by rw [hψ]; ring
    have e4 : Real.sin ((2 * (M : ℝ) + 1) * θ) ^ 2 = (1 - Real.cos ψ) / 2 := by
      rw [← e3]
      have a1 := Real.sin_sq_add_cos_sq ((2 * (M : ℝ) + 1) * θ)
      have a2 := Real.cos_two_mul ((2 * (M : ℝ) + 1) * θ)
      linarith
    rw [e4, e1, e2]
    push_cast
    rw [Real.sin_add, Real.sin_sub]
    field_simp
    ring


/-- Average of `sin²((2j+1)θ)` over `j < M`: closed form and the bound `≥ 1/4` for
`M ≥ 1 / sin (2θ)`. -/
theorem bbht_average (θ : ℝ) (h0 : 0 < θ) (hπ : θ < Real.pi / 2) (hs : Real.sin (2 * θ) ≠ 0)
    (M : ℕ) (hM : 1 / Real.sin (2 * θ) ≤ M) :
    (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, Real.sin ((2 * j + 1) * θ) ^ 2 =
        1 / 2 - Real.sin (4 * M * θ) / (4 * M * Real.sin (2 * θ)) ∧
      1 / 4 ≤ (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, Real.sin ((2 * j + 1) * θ) ^ 2 := by
  have hpos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hMs : 1 ≤ (M : ℝ) * Real.sin (2 * θ) := by
    rw [div_le_iff₀ hpos] at hM; exact hM
  have hform : (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, Real.sin ((2 * j + 1) * θ) ^ 2 =
      1 / 2 - Real.sin (4 * M * θ) / (4 * M * Real.sin (2 * θ)) := by
    rw [sum_sin_sq θ hs M]; field_simp
  refine ⟨hform, ?_⟩
  rw [hform]
  have h4 : Real.sin (4 * M * θ) / (4 * M * Real.sin (2 * θ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := Real.sin_le_one (4 * M * θ)
    nlinarith
  linarith

/-- Failing case: `M = 1`, `N = 16`, `t = 1` has average `1/16 < 1/4`, and `M < 1 / sin (2θ)`. -/
theorem average_fails_small :
    (1 / ((1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range 1, Real.sin ((2 * j + 1) * theta (one0 16)) ^ 2
        = 1 / 16 ∧
      (1 / ((1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range 1, Real.sin ((2 * j + 1) * theta (one0 16)) ^ 2
        < 1 / 4 ∧ ((1 : ℕ) : ℝ) < 1 / Real.sin (2 * theta (one0 16)) := by
  have h1 : 1 ≤ (one0 16).card := by simp [one0]
  have hs : Real.sin (theta (one0 16)) ^ 2 = 1 / 16 := by
    rw [sin_theta h1, Real.sq_sqrt (by positivity)]; simp [one0]
  have hval : (1 / ((1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range 1,
      Real.sin ((2 * j + 1) * theta (one0 16)) ^ 2 = 1 / 16 := by
    simpa using hs
  refine ⟨hval, by rw [hval]; norm_num, ?_⟩
  set θ := theta (one0 16)
  have hc : Real.cos θ ^ 2 = 15 / 16 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsp : 0 < Real.sin θ := by rw [sin_theta h1]; apply Real.sqrt_pos.2; simp [one0]
  have hcp : 0 ≤ Real.cos θ := by
    rw [cos_theta h1]; exact Real.sqrt_nonneg _
  have hcp' : 0 < Real.cos θ := by
    rcases hcp.lt_or_eq with h | h
    · exact h
    · rw [← h] at hc; norm_num at hc
  have h2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hlt : Real.sin (2 * θ) < 1 := by
    rw [h2]
    nlinarith [sq_nonneg (Real.sin θ - Real.cos θ), Real.sin_sq_add_cos_sq θ]
  have hpos : 0 < Real.sin (2 * θ) := by rw [h2]; positivity
  rw [lt_div_iff₀ hpos]; simpa using hlt

/-- The success probability of one round with `j` uniform in `{0, .., M-1}` followed by a
measurement. -/
noncomputable def roundProb {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) (M : ℕ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, succProb S ((G S)^[j] (unif X))

/-- Expected number of calls in a round: `j` oracle calls for the iterations and one more call for
the check of the measured element, averaged over `j < M`. -/
noncomputable def roundCalls (M : ℕ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, (j + 1 : ℝ)

lemma roundCalls_eq (M : ℕ) (hM : 1 ≤ M) : roundCalls M = ((M : ℝ) + 1) / 2 := by
  unfold roundCalls
  have : ∑ j ∈ Finset.range M, ((j : ℝ) + 1) = (M : ℝ) * (M + 1) / 2 := by
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · rw [ih hn]; push_cast; ring
  rw [this]
  have : (0 : ℝ) < M := by exact_mod_cast hM
  field_simp

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Finset X}

lemma theta_pos (h1 : 1 ≤ S.card) : 0 < theta S := by
  unfold theta
  rw [Real.arcsin_pos]
  apply Real.sqrt_pos.2
  have : (0 : ℝ) < Fintype.card X := by exact_mod_cast card_pos h1
  have : (0 : ℝ) < S.card := by exact_mod_cast h1
  positivity

lemma theta_lt (h1 : 1 ≤ S.card) (hlt : S.card < Fintype.card X) : theta S < Real.pi / 2 := by
  unfold theta
  rw [Real.arcsin_lt_pi_div_two, Real.sqrt_lt' one_pos]
  · rw [one_pow, div_lt_one (by exact_mod_cast card_pos h1)]; exact_mod_cast hlt

lemma theta_full (h1 : 1 ≤ S.card) (hfull : S.card = Fintype.card X) : theta S = Real.pi / 2 := by
  unfold theta
  rw [hfull, div_self (by exact_mod_cast (card_pos h1).ne'), Real.sqrt_one, Real.arcsin_one]
  
/-- One round: success probability at least `1/4` once `M ≥ 1 / sin (2θ)` (no condition is needed
when every element is marked), and at most `M - 1` iterations plus one check call. -/
theorem round_success (h1 : 1 ≤ S.card) (M : ℕ) (hM1 : 1 ≤ M)
    (hM : 1 / Real.sin (2 * theta S) ≤ M) :
    1 / 4 ≤ roundProb S M ∧
      (∀ j < M, calls (circ j) + 1 ≤ M ∧ calls (circ j ++ [Gate.oracle]) ≤ M) ∧
      roundCalls M = ((M : ℝ) + 1) / 2 := by
  refine ⟨?_, ?_, roundCalls_eq M hM1⟩
  · unfold roundProb
    simp_rw [succProb_pow h1]
    rcases (Finset.card_le_univ S).lt_or_eq with hlt | hfull
    · have h0 := theta_pos h1
      have hπ := theta_lt h1 hlt
      have hs : Real.sin (2 * theta S) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      exact (bbht_average (theta S) h0 hπ hs M hM).2
    · rw [theta_full h1 hfull]
      have : ∀ j ∈ Finset.range M, Real.sin ((2 * (j : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
        intro j _
        have : (2 * (j : ℝ) + 1) * (Real.pi / 2) = (j : ℝ) * Real.pi + Real.pi / 2 := by ring
        rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
        rw [← pow_mul]; simp
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have : (0 : ℝ) < M := by exact_mod_cast hM1
      rw [one_div_mul_cancel this.ne']; norm_num
  · intro j hj
    refine ⟨by rw [calls_circ]; omega, ?_⟩
    rw [calls_append, calls_circ]; simp [calls]; omega

end U02W4
