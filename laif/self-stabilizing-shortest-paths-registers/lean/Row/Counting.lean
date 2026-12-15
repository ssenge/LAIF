import Mathlib

/-!
# Counting step

Bit strings of length at most `S` and the injection bound: if a matrix `M` with `N` rows of `p` entries of
`L` bits is determined by an advice from a set of at most `2 ^ A` elements and, for each row, a message from a
set of at most `2 ^ K` elements, then `N p L ≤ A + N K`.
-/

namespace Row

/-- Bit strings of length at most `S`. -/
abbrev BitStr (S : ℕ) := Σ k : Fin (S + 1), List.Vector Bool k

theorem card_bitStr (S : ℕ) : Fintype.card (BitStr S) = 2 ^ (S + 1) - 1 := by
  rw [Fintype.card_sigma]
  simp only [card_vector, Fintype.card_bool]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) (S + 1), Nat.geomSum_eq le_rfl]
  simp

theorem card_bitStr_lt (S : ℕ) : Fintype.card (BitStr S) < 2 ^ (S + 1) := by
  rw [card_bitStr]; exact Nat.sub_lt (by positivity) one_pos

/-- `Option (BitStr S)` has exactly `2 ^ (S + 1)` elements. -/
theorem card_option_bitStr (S : ℕ) : Fintype.card (Option (BitStr S)) = 2 ^ (S + 1) := by
  rw [Fintype.card_option, card_bitStr]
  have := Nat.one_le_two_pow (n := S + 1)
  omega

/-- The counting inequality for an injective encoding by advice and one message per row. -/
theorem count_inj {Adv Msg : Type*} [Fintype Adv] [Fintype Msg] (N p L K A : ℕ)
    (hAdv : Fintype.card Adv ≤ 2 ^ A) (hMsg : Fintype.card Msg ≤ 2 ^ K)
    (f : (Fin N → Fin p → Fin (2 ^ L)) → Adv × (Fin N → Msg)) (hf : Function.Injective f) :
    N * p * L ≤ A + N * K := by
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_prod, Finset.prod_const,
    Finset.card_univ] at hc
  have lhs : ((2 ^ L) ^ p) ^ N = 2 ^ (N * p * L) := by
    rw [← pow_mul, ← pow_mul]; ring_nf
  have rhs : ((2 : ℕ) ^ K) ^ N = 2 ^ (N * K) := by rw [← pow_mul, mul_comm]
  have h2 : 2 ^ (N * p * L) ≤ 2 ^ (A + N * K) := by
    rw [← lhs, pow_add, ← rhs]
    exact hc.trans (Nat.mul_le_mul hAdv (Nat.pow_le_pow_left hMsg N))
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

/-- Non-vacuity: the advice may be the whole matrix (no messages), and the bound is then attained. -/
theorem count_inj_nonvacuous (N p L : ℕ) :
    ∃ f : (Fin N → Fin p → Fin (2 ^ L)) → (Fin N → Fin p → Fin (2 ^ L)) × (Fin N → Fin 1),
      Function.Injective f ∧ Fintype.card (Fin N → Fin p → Fin (2 ^ L)) ≤ 2 ^ (N * p * L) ∧
      Fintype.card (Fin 1) ≤ 2 ^ 0 := by
  refine ⟨fun M => (M, fun _ => 0), fun M M' h => (Prod.mk.inj h).1, ?_, by simp⟩
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← pow_mul, ← pow_mul]; apply le_of_eq; ring_nf

end Row
