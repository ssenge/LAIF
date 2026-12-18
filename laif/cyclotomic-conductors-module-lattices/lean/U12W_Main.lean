import U12W_Descent
import U12W_Cost

/-!
# Theorem 20. List decoding for every rational γ > 1

Lean: cost model with named primitive costs. The primitives are exact arithmetic,
Gram-Schmidt with basis reduction, enumeration at level zero and canonical
filtration. The first query gives the minimum normalized determinant. The
remaining queries correspond to the chain from conductor c to the integer ring.
The multiplier of Theorem 3(a) is either the Gaussian oracle bound or the
quantum bound under (Sampler).
-/

noncomputable section
namespace U12W
open CycE U12XT20
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {c k : ℕ}

def Run.rankAt (R : Run E H c k) (i : ℕ) :=
  if i ≤ R.t then R.queryRank i else k

def Run.conductorAt (R : Run E H c k) (i : ℕ) :=
  if i ≤ R.t then R.d i else c

def Run.lastRank (R : Run E H c k) := (R.Q 0).rank (R.Q 0).cut

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]

/-- Theorem 20. The returned list is exactly the closed ball in the lattice.
All queries have rank at most k*, and the total cost is bounded by the sum of
the polynomial arithmetic, filtration, reduction and enumeration bounds. -/
theorem theorem20 (γ : ℚ) (hγ : 1 < γ) (hc : 3 ≤ c)
    (R : Run E H c k) (L : Ledger) (quantum : Bool) (C β : ℕ) (hC : 1 ≤ C)
    (h : N1 R) (u : N2 R) (e : E1 R) (b : E23 R)
    (ar : RadiusArithmetic R γ) (a : Slices R (Jleast γ c)) (en : Enumeration R)
    (bits : ∀ i, i < R.t+2 → BitEstimates C (dim c k) (Jleast γ c) β (L.call i).size)
    (ac : ArithmeticCost L C (dim c k) (Jleast γ c) β R.t)
    (gs : GramSchmidtCost L C (dim c k) (Jleast γ c) R.t)
    (fc : FiltrationCost L C (dim c k) (Jleast γ c) R.t (factor quantum C c k (Jleast γ c))
      c (kstar k c (Jleast γ c)) R.rankAt R.conductorAt)
    (ec : EnumerationCost L C (dim c k) (Jleast γ c) β R.lastRank) :
    let J := Jleast γ c
    let K := kstar k c J
    Good γ c J ∧ (∀ j, Good γ c j → J ≤ j) ∧
    J ≤ max (J1 (Real.sqrt γ)) ⌈2 * Real.log (1 / nu c) / Real.log γ⌉₊ ∧
    Real.log (1 / nu c) ≤ 0.112 * (c.primeFactors.card : ℝ) ∧
    J + 1 ≤ 2 * K ∧ 2 * (K : ℝ) ≤ Real.log (m C c k J) ∧
    Minimum R.L R.ndmin ∧ Window γ c R.ndmin R.rho ∧
    (∀ x, x ∈ R.points ↔ x ∈ LinearMap.range R.emb ∧ ‖R.target - x‖ ≤ R.rho) ∧
    (R.points.card : ℝ) ≤ listBound γ c ∧
    (2 < (γ : ℝ) * nu c → J = 1 ∧ R.points.card ≤ 1) ∧
    R.lastRank ≤ J ∧ R.t + 2 ≤ Nat.log 2 c + 2 ∧
    (∀ i, i < R.t+2 → R.conductorAt i ∣ c ∧ R.rankAt i ≤ K) ∧
    L.time R.t R.lastRank ≤ polynomial C (dim c k) J β (m C c k J)
      (Nat.log 2 c + 2) (factor quantum C c k J) := by
  let J := Jleast γ c
  obtain ⟨good, least, hJ, hν, one, hk⟩ := theorem20_constants γ hγ c hc
  have win := radius R γ hγ hc h ar
  have gap : vJ J * R.rho < R.ndmin * nu c ^ (1 / (J : ℝ)) := by
    have hu := Real.rpow_pos_of_pos (nu_pos c) (1 / (J : ℝ))
    rw [← div_lt_iff₀ hu, ← div_mul_eq_mul_div]
    exact win.2.2.2
  have small := small_kernel R hc good.1 win.1 gap h u e b a
  have base : R.lastRank ≤ J := by
    have hr := (small 0 (Nat.zero_le _)).2
    rw [base_degree R, mul_one] at hr
    exact hr
  have ok := exact_points R h a en win.1
  have card := packed R γ hγ hc h u b en win.1 gap (small 0 (Nat.zero_le _)).1 ok
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) (chain_length_le R.chain)
  have queries : ∀ i, i < R.t+2 → R.conductorAt i ∣ c ∧ R.rankAt i ≤ kstar k c J := by
    intro i _
    unfold Run.conductorAt Run.rankAt
    by_cases hi : i ≤ R.t
    · rw [if_pos hi, if_pos hi]
      exact ⟨R.chain.dvd' hi, query_le R hc (fun j hj => (small j hj).1) i⟩
    · rw [if_neg hi, if_neg hi]
      exact ⟨dvd_refl _, (Nat.le_succ k).trans (le_max_left _ _)⟩
  refine ⟨good, least, hJ, hν, hk k, CycG.two_kstar_le_log C c.totient (kstar k c J) (bigP c) hC
    (CycG.two_le_totient c hc) (bigP_ge_two (by omega)), h.2.1, win, ok, card, ?_,
    base, by omega, queries, total_le hc hC (hk k) ht base queries bits ac gs fc ec⟩
  intro h2
  obtain ⟨hj, he⟩ := one h2
  rw [he] at card
  exact ⟨hj, by exact_mod_cast card⟩

/-- Two points in a ball violate the dimension zero packing estimate
when the affine dimension condition is removed. -/
theorem without_dimension :
    (∀ x ∈ ({0, 1} : Finset ℝ), ‖(1 / 2 : ℝ) - x‖ ≤ 1) ∧
    (∀ x ∈ ({0, 1} : Finset ℝ), ∀ y ∈ ({0, 1} : Finset ℝ), x ≠ y → (1 : ℝ) * 1 ≤ ‖x - y‖) ∧
    ¬ ((({0, 1} : Finset ℝ).card : ℝ) ≤ (1 + 2 / (1 : ℝ)) ^ 0) :=
  list_bound_fails_without_dim

end U12W
