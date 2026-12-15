-- Formalization of: multidimensional factoring / discrete logarithms, one logarithmic factor less.
-- Targets: cost_arithmetic, char_bound_arith, union_arith (statements as given), then Lemma 1.
-- Statement adjustments: `GRH_Dirichlet` gets the instance binder `[NeZero q]` (needed for the
-- L-function of a Dirichlet character), and `cost_arithmetic` has its stray comment removed.
import Mathlib
import MultiFactorMoment
import MultiFactorPrimes
namespace MultiFactor

open Finset

set_option linter.unusedSectionVars false


/-- Cost arithmetic of Theorem 1. With `n = log₂ N`, `d = ⌈√n⌉` and numbers of `m ≤ 31 d` bits,
the product cost `m d log d log (m d)` is at most `2000 n (log n)^2`. -/
theorem cost_arithmetic (n : ℕ) (hn : 4 ≤ n) (d : ℕ) (hd : d = ⌈Real.sqrt n⌉₊) (m : ℕ)
    (hm : m ≤ 31 * d) :
    ((m * d : ℕ) : ℝ) * Real.log d * Real.log (m * d) ≤ 2000 * n * (Real.log n) ^ 2 := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (2 : ℝ) ≤ Real.sqrt n := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4:ℝ) = 2^2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hn4
  have hxsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  have hdlt : (d : ℝ) < Real.sqrt n + 1 := by
    rw [hd]; exact Nat.ceil_lt_add_one (by positivity)
  have hdge : Real.sqrt n ≤ d := by rw [hd]; exact Nat.le_ceil _
  have hd2 : (2 : ℝ) ≤ d := le_trans hx hdge
  have hd15 : (d : ℝ) ≤ 3 / 2 * Real.sqrt n := by linarith
  have hdsq : (d : ℝ) * d ≤ 9 / 4 * n := by
    have : (d : ℝ) * d ≤ (3 / 2 * Real.sqrt n) * (3 / 2 * Real.sqrt n) :=
      mul_le_mul hd15 hd15 (by positivity) (by positivity)
    nlinarith
  have hdn : (d : ℝ) ≤ n := by nlinarith
  have hm' : (m : ℝ) ≤ 31 * d := by exact_mod_cast hm
  have hmd : (m : ℝ) * d ≤ 70 * n := by
    have : (m : ℝ) * d ≤ 31 * d * d := mul_le_mul_of_nonneg_right hm' (by positivity)
    nlinarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogd0 : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hlogd : Real.log d ≤ Real.log n := Real.log_le_log (by linarith) hdn
  have h70 : (70 : ℝ) * n ≤ (n : ℝ) ^ 5 := by
    have h4 : (256 : ℝ) ≤ (n : ℝ) ^ 4 := by
      calc (256 : ℝ) = 4 ^ 4 := by norm_num
        _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn4 4
    nlinarith
  have hmd0 : (0 : ℝ) ≤ (m : ℝ) * d := by positivity
  have hlogmd : Real.log ((m : ℝ) * d) ≤ 5 * Real.log n := by
    rcases hmd0.eq_or_lt with h0 | hp
    · rw [← h0]; simp; positivity
    · calc Real.log ((m : ℝ) * d) ≤ Real.log ((n : ℝ) ^ 5) :=
            Real.log_le_log hp (le_trans hmd h70)
        _ = 5 * Real.log n := by rw [Real.log_pow]; norm_num
  have hlogmd0 : 0 ≤ Real.log ((m : ℝ) * d) := by
    rcases hmd0.eq_or_lt with h0 | hp
    · rw [← h0]; simp
    · refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ m := by
        have : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · subst h; simp at hp
          · exact h
        exact_mod_cast this
      nlinarith
  push_cast
  calc (m : ℝ) * d * Real.log d * Real.log ((m : ℝ) * d)
      ≤ (70 * n) * Real.log n * (5 * Real.log n) := by
        apply mul_le_mul (mul_le_mul hmd hlogd hlogd0 (by positivity)) hlogmd hlogmd0
          (by positivity)
    _ = 350 * n * (Real.log n) ^ 2 := by ring
    _ ≤ 2000 * n * (Real.log n) ^ 2 := by
        have : (0 : ℝ) ≤ n * (Real.log n) ^ 2 := by positivity
        nlinarith

/-- Union bound arithmetic: `e^{d²} 30^{d/2} e^{-5 d²} ≤ d^{-2d}` for `d ≥ 2`. -/
theorem union_arith (d : ℕ) (hd : 2 ≤ d) :
    Real.exp ((d : ℝ) ^ 2) * (30 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-5 * (d : ℝ) ^ 2) ≤
      (d : ℝ) ^ (-(2 * (d : ℝ))) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hl30 : Real.log 30 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (2.7 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans_le' (by norm_num)
    have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1.le 4
    nlinarith
  have hld : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hdpos
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 30), Real.rpow_def_of_pos hdpos,
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have : Real.log 30 * ((d : ℝ) / 2) ≤ 2 * d := by nlinarith
  nlinarith

/-- Character sum bound, arithmetic: for every `A ≥ 1` and all large `d`,
`2 A (d² + 21 d)³ e^{-10.5 d} ≤ e^{-10 d}`. -/
theorem char_bound_arith (A : ℝ) (hA : 1 ≤ A) :
    ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d →
      2 * A * ((d : ℝ) ^ 2 + 21 * d) ^ 3 * Real.exp (-(10.5) * d) ≤ Real.exp (-10 * (d : ℝ)) := by
  refine ⟨⌈2 * A * 10648 * 645120⌉₊ + 1, fun d hd => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by omega
    exact_mod_cast this
  have hdA : 2 * A * 10648 * 645120 ≤ (d : ℝ) := by
    have h1 := Nat.le_ceil (2 * A * 10648 * 645120)
    have h2 : ((⌈2 * A * 10648 * 645120⌉₊ + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
    push_cast at h2
    linarith
  have hpoly : ((d : ℝ) ^ 2 + 21 * d) ^ 3 ≤ 10648 * (d : ℝ) ^ 6 := by
    have h : (d : ℝ) ^ 2 + 21 * d ≤ 22 * (d : ℝ) ^ 2 := by nlinarith
    calc ((d : ℝ) ^ 2 + 21 * d) ^ 3 ≤ (22 * (d : ℝ) ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h 3
      _ = 10648 * (d : ℝ) ^ 6 := by ring
  have hexp : (d : ℝ) ^ 7 / 645120 ≤ Real.exp ((d : ℝ) / 2) := by
    have := Real.pow_div_factorial_le_exp ((d : ℝ) / 2) (by positivity) 7
    have hf : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hf] at this
    calc (d : ℝ) ^ 7 / 645120 = ((d : ℝ) / 2) ^ 7 / 5040 := by ring
      _ ≤ _ := this
  have key : 2 * A * ((d : ℝ) ^ 2 + 21 * d) ^ 3 ≤ Real.exp ((d : ℝ) / 2) := by
    have hd6 : (0 : ℝ) ≤ (d : ℝ) ^ 6 := by positivity
    have h1 : 2 * A * ((d : ℝ) ^ 2 + 21 * d) ^ 3 ≤ 2 * A * (10648 * (d : ℝ) ^ 6) :=
      mul_le_mul_of_nonneg_left hpoly (by linarith)
    have h2 : 2 * A * (10648 * (d : ℝ) ^ 6) ≤ (d : ℝ) ^ 7 / 645120 := by
      have : 2 * A * 10648 * (d : ℝ) ^ 6 * 645120 ≤ (d : ℝ) * (d : ℝ) ^ 6 :=
        by nlinarith [mul_le_mul_of_nonneg_right hdA hd6]
      have e7 : (d : ℝ) ^ 7 = (d : ℝ) * (d : ℝ) ^ 6 := by ring
      rw [e7]; linarith
    linarith
  have e : Real.exp (-(10.5) * d) = Real.exp (-10 * (d : ℝ)) * Real.exp (-((d : ℝ) / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  have hpos : 0 < Real.exp (-10 * (d : ℝ)) := Real.exp_pos _
  have : 2 * A * ((d : ℝ) ^ 2 + 21 * d) ^ 3 * Real.exp (-((d : ℝ) / 2)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right key (Real.exp_pos (-((d : ℝ) / 2))).le
    rw [← Real.exp_add] at this; simpa using this
  nlinarith



/-- Zero-free half plane `Re s > 1/2` for the L-functions of all non-principal Dirichlet
characters (the generalized Riemann hypothesis for Dirichlet L-functions, source [5], in the form
used in Lemma 1; imprimitive characters included). -/
def GRH_Dirichlet : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0

/-- Bound for character sums over primes under a zero-free half plane `Re s > 1/2`
([1, Prop. 3.9] with `α = 1/2`): there is an absolute constant `A ≥ 1` such that for every
non-principal `ψ` modulo `N` whose L-function has no zero with `Re s > 1/2` and every `X ≥ 2`,
`|∑_{p ≤ X} ψ(p)| ≤ A π(X) X^{-1/2} log³(N X)`. -/
def CharSumBound : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N) (X : ℕ), 2 ≤ X → ψ ≠ 1 →
    (∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction ψ s ≠ 0) →
    ‖∑ p ∈ (range (X + 1)).filter Nat.Prime, ψ (p : ZMod N)‖ ≤
      A * (Nat.primeCounting X : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log ((N : ℝ) * X)) ^ 3

/-- The number of prime factors of `N ≤ e^{d²}` is at most `2 d²`. -/
lemma card_primeFactors_le (N d : ℕ) (hN0 : N ≠ 0) (hN : (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2)) :
    (N.primeFactors.card : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
  have h1 : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card = ∏ p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.prod_primeFactors_dvd N)
  have h2 : ((2 : ℝ) ^ N.primeFactors.card) ≤ Real.exp ((d : ℝ) ^ 2) :=
    le_trans (by exact_mod_cast h1) hN
  have h3 : (N.primeFactors.card : ℝ) * Real.log 2 ≤ (d : ℝ) ^ 2 := by
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Real.log_exp] at this
  have hlog2 : (0.6931 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hc : (0 : ℝ) ≤ N.primeFactors.card := Nat.cast_nonneg _
  nlinarith

/-- Lemma 1, step 1: under `GRH_Dirichlet` and `CharSumBound`, for `d` large and `N ≤ e^{d²}`,
every non-principal character mod `N` has first moment at most `e^{-10 d}` over the primes
`≤ ⌊e^{21 d}⌋` not dividing `N`. -/
theorem first_moment_bound (hGRH : GRH_Dirichlet) (hCSB : CharSumBound) :
    ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) →
      (primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊).Nonempty ∧
      ∀ ψ : DirichletCharacter ℂ N, ψ ≠ 1 →
        ‖avgC (primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊) (fun p => ψ (p : ZMod N))‖ ≤
          Real.exp (-10 * (d : ℝ)) := by
  obtain ⟨A, hA1, hA⟩ := hCSB
  obtain ⟨d0, hd0⟩ := char_bound_arith (2 * A) (by linarith)
  refine ⟨max d0 1, fun d hd N _ hN => ?_⟩
  have hdd0 : d0 ≤ d := le_trans (le_max_left _ _) hd
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  have hd1r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  set x := Real.exp (21 * (d : ℝ)) with hx
  set X := ⌊x⌋₊ with hXdef
  have hx22 : (22 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (21 * (d : ℝ)); linarith
  have hXle : (X : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hXge : x - 1 < X := Nat.sub_one_lt_floor x
  have hX2 : 2 ≤ X := by
    have : (2 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  set P := primesUpTo N X with hP
  set Q := (range (X + 1)).filter Nat.Prime with hQ
  have hPQ : P ⊆ Q := by
    intro p hp
    simp only [hP, hQ, primesUpTo, mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hQdiff : ∀ p ∈ Q, p ∉ P → p ∈ N.primeFactors := by
    intro p hp hnp
    simp only [hP, hQ, primesUpTo, mem_filter, not_and, not_not] at hp hnp
    exact Nat.mem_primeFactors.mpr ⟨hp.2, hnp hp.1 hp.2, NeZero.ne N⟩
  have hQcard : (Q.card : ℝ) = Nat.primeCounting X := by
    have : Q = Nat.primesLE X := by
      ext p; simp [hQ, Nat.mem_primesLE, and_comm]
    rw [this, Nat.primesLE_card_eq_primeCounting]
  have hωN := card_primeFactors_le N d (NeZero.ne N) hN
  have hdiffcard : ((Q \ P).card : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
    refine le_trans ?_ hωN
    exact_mod_cast Finset.card_le_card fun p hp => hQdiff p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have hcardsplit : (Q.card : ℝ) = P.card + (Q \ P).card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hPQ).symm.trans (by ring)
  have hpi := pi_lower d hd1
  have hPcard : (Nat.primeCounting X : ℝ) / 2 ≤ P.card := by
    have : (4 : ℝ) * d ^ 2 ≤ Nat.primeCounting X := hpi
    rw [← hQcard] at this ⊢
    linarith
  have hπpos : (0 : ℝ) < Nat.primeCounting X := by
    have : (0 : ℝ) < 4 * (d : ℝ) ^ 2 := by positivity
    linarith [hpi]
  have hPpos : (0 : ℝ) < P.card := lt_of_lt_of_le (by positivity) hPcard
  refine ⟨Finset.card_pos.mp (by exact_mod_cast hPpos), fun ψ hψ => ?_⟩
  have hzero : ∀ p ∈ Q, p ∉ P → ψ (p : ZMod N) = 0 := by
    intro p hp hnp
    have hpN := (Nat.mem_primeFactors.mp (hQdiff p hp hnp)).2.1
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime]
    intro hc
    have := Nat.Coprime.eq_one_of_dvd hc hpN
    exact (Nat.mem_primeFactors.mp (hQdiff p hp hnp)).1.one_lt.ne' this
  have hsumeq : ∑ p ∈ Q, ψ (p : ZMod N) = ∑ p ∈ P, ψ (p : ZMod N) :=
    (Finset.sum_subset hPQ hzero).symm
  -- the character sum bound
  have hsum := hA N ψ X hX2 hψ (hGRH N ψ hψ)
  rw [hsumeq] at hsum
  -- bounds on the pieces
  have hL0 : 0 ≤ Real.log ((N : ℝ) * X) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    nlinarith
  have hL : Real.log ((N : ℝ) * X) ≤ (d : ℝ) ^ 2 + 21 * d := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    calc Real.log ((N : ℝ) * X) ≤ Real.log (Real.exp ((d : ℝ) ^ 2) * x) :=
          Real.log_le_log (by positivity) (mul_le_mul hN hXle (by positivity) (by positivity))
      _ = (d : ℝ) ^ 2 + 21 * d := by rw [Real.log_mul (by positivity) (by positivity),
          Real.log_exp, hx, Real.log_exp]
  have hS : (X : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.exp (-(10.5) * d) := by
    have hsq : Real.exp (10.5 * d) / 2 ≤ Real.sqrt X := by
      apply Real.le_sqrt_of_sq_le
      have : (Real.exp (10.5 * d) / 2) ^ 2 = x / 4 := by
        rw [div_pow, ← Real.exp_nat_mul, hx]; norm_num; ring_nf
      rw [this]; linarith
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    have hepos : 0 < Real.exp (10.5 * d) := Real.exp_pos _
    have : Real.exp (-(10.5) * d) = (Real.exp (10.5 * d))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [this]
    have hspos : 0 < Real.sqrt X := lt_of_lt_of_le (by positivity) hsq
    rw [inv_le_comm₀ hspos (by positivity)]
    rw [mul_inv, inv_inv]
    linarith
  have hS0 : 0 ≤ (X : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hL3 : (Real.log ((N : ℝ) * X)) ^ 3 ≤ ((d : ℝ) ^ 2 + 21 * d) ^ 3 :=
    pow_le_pow_left₀ hL0 hL 3
  -- assemble
  have hnorm : ‖avgC P (fun p => ψ (p : ZMod N))‖ =
      ‖∑ p ∈ P, ψ (p : ZMod N)‖ / P.card := by
    unfold avgC
    rw [norm_mul, norm_inv]; simp [div_eq_inv_mul]
  rw [hnorm, div_le_iff₀ hPpos]
  have hd0' := hd0 d hdd0
  have hepos : 0 < Real.exp (-(10.5) * d) := Real.exp_pos _
  have hexp : Real.exp (-10 * (d : ℝ)) = Real.exp (-10 * (d : ℝ)) := rfl
  set T := (d : ℝ) ^ 2 + 21 * d with hT
  set E := Real.exp (-10 * (d : ℝ)) with hE
  have hT0 : 0 ≤ T := by positivity
  have hAπ : 0 ≤ A * (Nat.primeCounting X : ℝ) := by positivity
  calc ‖∑ p ∈ P, ψ (p : ZMod N)‖
      ≤ A * (Nat.primeCounting X : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log ((N : ℝ) * X)) ^ 3 :=
        hsum
    _ ≤ A * (Nat.primeCounting X : ℝ) * (2 * Real.exp (-(10.5) * d)) * T ^ 3 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hS hAπ) hL3 (by positivity) (by positivity)
    _ = (Nat.primeCounting X : ℝ) / 2 * (2 * (2 * A) * T ^ 3 * Real.exp (-(10.5) * d)) := by
        ring
    _ ≤ (Nat.primeCounting X : ℝ) / 2 * E := by
        apply mul_le_mul_of_nonneg_left hd0' (by positivity)
    _ ≤ E * P.card := by
        have hE0 : 0 ≤ E := (Real.exp_pos _).le
        nlinarith

/-- Lemma 1 (assembled). Under `GRH_Dirichlet` and `CharSumBound`, for all large `d`, every
`N ≤ e^{d²}` and every `H ≥ e^{10 d}`, the sum over the characters mod `N` of order at least
`e^{10 d}` of `E[|F_{χ,H}(b)|²]^{1/2}`, with `b_1, …, b_d` independent uniform primes
`≤ ⌊e^{21 d}⌋` not dividing `N`, is at most `d^{-2d} H^d`. -/
theorem lemma1 (hGRH : GRH_Dirichlet) (hCSB : CharSumBound) :
    ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) →
      ∀ H : ℕ, Real.exp (10 * (d : ℝ)) ≤ H →
        ∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ N =>
            Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)),
          Real.sqrt (avgR (Fintype.piFinset fun _ : Fin d =>
              primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊) (fun b => ‖Fchar χ H d b‖ ^ 2)) ≤
        (d : ℝ) ^ (-(2 * (d : ℝ))) * (H : ℝ) ^ d := by
  obtain ⟨d0, hd0⟩ := first_moment_bound hGRH hCSB
  refine ⟨max d0 2, fun d hd N _ hN H hH => ?_⟩
  have hd2 : 2 ≤ d := le_trans (le_max_right _ _) hd
  obtain ⟨hne, hmom⟩ := hd0 d (le_trans (le_max_left _ _) hd) N hN
  set B : ℝ := (30 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-5 * (d : ℝ) ^ 2) * (H : ℝ) ^ d with hB
  have hB0 : 0 ≤ B := by positivity
  have hB2 : B ^ 2 = 30 ^ d * Real.exp (-10 * (d : ℝ) ^ 2) * (H : ℝ) ^ (2 * d) := by
    rw [hB, mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.exp_nat_mul, ← pow_mul]
    have h1 : (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
    have h2 : ((2 : ℕ) : ℝ) * (-5 * (d : ℝ) ^ 2) = -10 * (d : ℝ) ^ 2 := by push_cast; ring
    rw [h1, h2, Real.rpow_natCast, mul_comm d 2]
  have hterm : ∀ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ N =>
      Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)),
      Real.sqrt (avgR (Fintype.piFinset fun _ : Fin d =>
        primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊) (fun b => ‖Fchar χ H d b‖ ^ 2)) ≤ B := by
    intro χ hχ
    rw [Finset.mem_filter] at hχ
    apply Real.sqrt_le_iff.mpr ⟨hB0, ?_⟩
    rw [hB2]
    exact second_moment_bound _ d H hne hH χ hχ.2 hmom
  have hcard : ((Finset.univ.filter fun χ : DirichletCharacter ℂ N =>
      Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)).card : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) := by
    have h1 : (Finset.univ.filter fun χ : DirichletCharacter ℂ N =>
        Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)).card ≤ N := by
      calc _ ≤ (Finset.univ : Finset (DirichletCharacter ℂ N)).card := Finset.card_filter_le _ _
        _ = Nat.card (DirichletCharacter ℂ N) := (Nat.card_eq_fintype_card).symm
        _ = N.totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N
        _ ≤ N := Nat.totient_le N
    exact le_trans (by exact_mod_cast h1) hN
  calc _ ≤ ∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ N =>
            Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ)), B := Finset.sum_le_sum hterm
    _ = _ := Finset.sum_const _ |>.trans (nsmul_eq_mul _ _)
    _ ≤ Real.exp ((d : ℝ) ^ 2) * B := mul_le_mul_of_nonneg_right hcard hB0
    _ = (Real.exp ((d : ℝ) ^ 2) * (30 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-5 * (d : ℝ) ^ 2)) *
          (H : ℝ) ^ d := by rw [hB]; ring
    _ ≤ (d : ℝ) ^ (-(2 * (d : ℝ))) * (H : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right (union_arith d hd2) (by positivity)


end MultiFactor
