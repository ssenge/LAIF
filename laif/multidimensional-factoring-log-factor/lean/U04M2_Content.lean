import Mathlib
import MultiFactorSBHyp
import U04M2_Main

/-!
# Concrete instances of the lemma on `M_*`

The hypotheses `N ≤ e^{d²}` hold for `(N, d) = (7, 2)` and `(3, 11)`. For `N = 7` the kernel counts
`K(2) = 2`, `K(3) = 3`, `K(6) = 6` are computed. For `N = 3`, `d = 11` one has `M_* = 1`, and the
factor `h^{d/10}` in the second bound cannot be dropped: `K(M_* · 2) = 2 > 1 = K(M_*)`.
-/

namespace U04M2

open MultiFactor

theorem hyp_7_2 : ((7 : ℕ) : ℝ) ≤ Real.exp (((2 : ℕ) : ℝ) ^ 2) := by
  have h2 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have e : Real.exp (((2 : ℕ) : ℝ) ^ 2) = Real.exp 2 * Real.exp 2 := by
    rw [← Real.exp_add]
    norm_num
  rw [e]
  push_cast
  nlinarith

theorem kfun_7_2 : Kfun 7 2 = 2 := by
  unfold Kfun
  rw [Nat.card_eq_fintype_card]
  first
    | decide
    | decide +kernel
    | rfl

theorem kfun_7_3 : Kfun 7 3 = 3 := by
  unfold Kfun
  rw [Nat.card_eq_fintype_card]
  first
    | decide
    | decide +kernel
    | rfl

theorem kfun_7_6 : Kfun 7 6 = 6 := by
  unfold Kfun
  rw [Nat.card_eq_fintype_card]
  first
    | decide
    | decide +kernel
    | rfl

theorem card_units_three : Nat.card (ZMod 3)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Nat.prime_three]

theorem kf3_le (m : ℕ) : Kfun 3 m ≤ 2 := by
  have h := Kg_le (G := (ZMod 3)ˣ) m
  rw [card_units_three] at h
  exact h

theorem kf3_two : Kfun 3 2 = 2 := by
  have h : ∀ g : (ZMod 3)ˣ, g ^ 2 = 1 := fun g => by
    have h1 := pow_card_eq_one' (x := g)
    rwa [card_units_three] at h1
  unfold Kfun
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), card_units_three]

theorem hyp_3_11 : ((3 : ℕ) : ℝ) ≤ Real.exp (((11 : ℕ) : ℝ) ^ 2) :=
  calc ((3 : ℕ) : ℝ) ≤ ((11 : ℕ) : ℝ) ^ 2 + 1 := by norm_num
    _ ≤ Real.exp (((11 : ℕ) : ℝ) ^ 2) := Real.add_one_le_exp _

/-- For `N = 3` and `d = 11` every `m_p` vanishes, so `M_* = 1`. -/
theorem Mstar_three : Mstar 3 11 = 1 := by
  unfold Mstar
  apply Finset.prod_eq_one
  intro p hp
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2
  rw [mp_eq_zero_of_le 3 11 p (by norm_num) hpp.two_le
    (fun j => (kf3_le _).trans hpp.two_le), pow_zero]

/-- The factor `h^{d/10}` in the second bound is needed: with `N = 3`, `d = 11`, `h = 2` one has
`K(M_* h) = 2 > 1 = K(M_*)`. -/
theorem part2_needs_exponent :
    Mstar 3 11 = 1 ∧ Kfun 3 (Mstar 3 11 * 2) = 2 ∧ Kfun 3 (Mstar 3 11) = 1 ∧
      ¬ (Kfun 3 (Mstar 3 11 * 2) ≤ Kfun 3 (Mstar 3 11)) := by
  rw [Mstar_three]
  refine ⟨rfl, ?_, kf_one 3, ?_⟩
  · rw [one_mul]
    exact kf3_two
  · rw [one_mul, kf_one, kf3_two]
    omega

/-- The proved lemma at `N = 3`, `d = 11`, `h = 2`: `K(2) ≤ K(1) · 2^{11/10}`. -/
theorem lemma34_content : (Kfun 3 2 : ℝ) ≤ (Kfun 3 1 : ℝ) * (2 : ℝ) ^ ((11 : ℝ) / 10) := by
  have h := (lemma34_proved 3 11 (by norm_num) hyp_3_11).2 2 (by norm_num)
  rw [Mstar_three] at h
  simpa using h

end U04M2
