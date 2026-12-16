import Mathlib
import MultiFactorFix1
import MultiFactorNV
import MultiFactorSBContent
namespace MultiFactor

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-! Non-vacuity of the changed statements, with moduli `N > 1`. -/

instance unitsZMod2_subsingleton : Subsingleton (ZMod 2)ˣ := ⟨by decide⟩

lemma dir2_eq_one (ψ : DirichletCharacter ℂ 2) : ψ = 1 := by
  ext a
  have : a = 1 := Subsingleton.elim _ _
  subst this
  simp

/-- For a modulus `N < e^{10 d}` there is no character of order at least `e^{10 d}`. -/
lemma no_big_order (N d : ℕ) [NeZero N] (hN : (N : ℝ) < Real.exp (10 * (d : ℝ))) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
        Real.exp (10 * (d : ℝ)) ≤ (orderOf χ : ℝ))) = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun χ _ => ?_
  have h1 : orderOf χ ≤ N :=
    calc orderOf χ ≤ Fintype.card (DirichletCharacter ℂ N) := orderOf_le_card_univ
      _ = N.totient := by
          rw [← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N
      _ ≤ N := Nat.totient_le N
  push_neg
  exact lt_of_le_of_lt (by exact_mod_cast h1) hN

lemma unitOf_one (N : ℕ) : unitOf N 1 = 1 := by
  unfold unitOf
  split_ifs with h
  · ext; simp
  · exact absurd (by simpa using (isUnit_one : IsUnit (1 : ZMod N))) h

lemma inRel_ones (N : ℕ) (x : Fin 0 → (ZMod N)ˣ) (v : Fin (2 + 0) → ℤ) :
    InRel N 2 0 (fun _ => 1) x v := by
  simp [InRel, unitOf_one]

/-- `ShortBasisFromMomentsDep` (and so `ShortBasisFromMoments` with `x` depending on `b`),
instance with every modulus `1 ≤ N ≤ 54`, in particular `N > 1`, `d = 2`, `r = 0`: all hypotheses
hold (no character has order at least `e^{20}`) and the lattice is `ℤ²` with basis `e_1, e_2`. -/
theorem shortBasisDep_instance (N : ℕ) [NeZero N] (hN54 : N ≤ 54) :
    let S : Finset (Fin 2 → ℕ) := {fun _ => 1}
    (2 ≤ 2 ∧ 0 ≤ 2 ∧ (N : ℝ) ≤ Real.exp (((2 : ℕ) : ℝ) ^ 2) ∧ S.Nonempty ∧
      (∀ b ∈ S, ∀ i, IsUnit ((b i : ℕ) : ZMod N)) ∧
      (∀ H : ℕ, Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ H →
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
            Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)),
          Real.sqrt (avgR S (fun b => ‖Fchar χ H 2 b‖ ^ 2)) ≤
            ((2 : ℕ) : ℝ) ^ (-(2 * ((2 : ℕ) : ℝ))) * (H : ℝ) ^ 2)) ∧
    (S.filter (fun b => HasShortBasis (2 + 0) (InRel N 2 0 b ((fun _ => fun j => j.elim0) b))
        (Real.exp (42 * (((2 : ℕ) : ℝ) + (0 : ℕ)))))).card = S.card := by
  intro S
  have hexp1 := Real.exp_one_gt_d9
  have he4 : Real.exp (((2 : ℕ) : ℝ) ^ 2) = (Real.exp 1) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he20 : Real.exp (10 * ((2 : ℕ) : ℝ)) = (Real.exp 1) ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hbig : (N : ℝ) < Real.exp (10 * ((2 : ℕ) : ℝ)) := by
    rw [he20]
    have h1 : (54 : ℝ) < (Real.exp 1) ^ 20 := by
      calc (54 : ℝ) < (2.7182818283 : ℝ) ^ 20 := by norm_num
        _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) hexp1.le 20
    have : (N : ℝ) ≤ 54 := by exact_mod_cast hN54
    linarith
  refine ⟨⟨le_refl _, Nat.zero_le _, ?_, ⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, ?_⟩
  · rw [he4]
    have h1 : (54 : ℝ) ≤ (Real.exp 1) ^ 4 := by
      calc (54 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1.le 4
    have : (N : ℝ) ≤ 54 := by exact_mod_cast hN54
    linarith
  · intro b hb i
    rw [Finset.mem_singleton] at hb; subst hb
    simpa using (isUnit_one : IsUnit (1 : ZMod N))
  · intro H hH
    rw [no_big_order N 2 hbig, Finset.sum_empty]
    positivity
  · rw [Finset.filter_true_of_mem]
    intro b hb
    rw [Finset.mem_singleton] at hb; subst hb
    refine ⟨fun i j => if i = j then 1 else 0, ?_, ?_, ?_⟩
    · intro i; exact inRel_ones N _ _
    · intro i
      have : ∑ j : Fin 2, (((if i = j then (1 : ℤ) else 0 : ℤ) : ℝ)) ^ 2 = 1 := by
        fin_cases i <;> simp
      rw [this, Real.sqrt_one]; exact Real.one_le_exp (by positivity)
    · intro v _
      refine ⟨v, ?_⟩
      funext j
      simp [Finset.sum_apply]

/-- Without the moment bound the dependent form fails as well (take `x` constant in
`shortBasis_needs_moments`). -/
theorem shortBasisDep_needs_moments (K : ℝ) :
    ∃ (N : ℕ) (_ : NeZero N) (d r : ℕ) (x : (Fin d → ℕ) → Fin r → (ZMod N)ˣ)
      (S : Finset (Fin d → ℕ)),
      2 ≤ d ∧ r ≤ d ∧ (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) ∧ S.Nonempty ∧
      (∀ b ∈ S, ∀ i, IsUnit ((b i : ℕ) : ZMod N)) ∧
      ¬ ((1 - K * (d : ℝ) ^ (-(d : ℝ))) * (S.card : ℝ) ≤
        ((S.filter (fun b => HasShortBasis (d + r) (InRel N d r b (x b))
          (Real.exp (42 * ((d : ℝ) + r))))).card : ℝ)) := by
  obtain ⟨N, hN, d, r, x, S, h⟩ := shortBasis_needs_moments K
  exact ⟨N, hN, d, r, fun _ => x, S, h⟩

/-- The two hypothesis forms are compatible: the dependent form implies the fixed form, and the
moment bound is needed in both. -/
theorem shortBasisDep_content (h : ShortBasisFromMomentsDep) : ShortBasisFromMoments :=
  shortBasisFromMoments_of_dep h

/-- Non-vacuity of `CircuitCostBoundSqrt`: it holds for the cost functions
`T m d = m d log d log (m d)`, `G n d m = d (n log n + T m d)`, `Q n d m = n log n + T m d`. -/
theorem circuitCostBoundSqrt_content :
    ∃ (T : ℕ → ℕ → ℝ) (G Q : ℕ → ℕ → ℕ → ℝ), ProductCostBound T ∧ CircuitCostBoundSqrt T G Q := by
  obtain ⟨T, G, Q, hT, hC⟩ := theorem1_content
  exact ⟨T, G, Q, hT, circuitCostBoundSqrt_of_all hC⟩

/-- Without the cost hypothesis the cost conclusion of `cost_theorem_sqrt` fails: for
`G n d m = n^5` and every constant `C` there are `n ≥ 4`, `d = ⌈√n⌉`, `m ≤ 31 d` violating it
(so `CircuitCostBoundSqrt` fails for this `G`). -/
theorem cost_needs_hypothesis (C : ℝ) :
    ∃ n d m : ℕ, 4 ≤ n ∧ d = ⌈Real.sqrt n⌉₊ ∧ m ≤ 31 * d ∧
      ¬ (((fun (n _ _ : ℕ) => (n : ℝ) ^ 5) n d m) ≤ C * (Real.sqrt n * n) * (Real.log n) ^ 2) := by
  set k : ℕ := ⌈|C|⌉₊ + 2 with hk
  have hk2 : 2 ≤ k := by omega
  have hkC : |C| < k := by
    have := Nat.le_ceil |C|
    have h2 : ((k : ℕ) : ℝ) = (⌈|C|⌉₊ : ℝ) + 2 := by rw [hk]; push_cast; ring
    linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hn : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
  have hs : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = k := by
    rw [hn]; exact Real.sqrt_sq hk0.le
  refine ⟨k ^ 2, k, 0, by nlinarith, ?_, by omega, ?_⟩
  · rw [hs]; simp
  · intro h
    simp only at h
    rw [hs, hn] at h
    have hlog : Real.log ((k : ℝ) ^ 2) ≤ (k : ℝ) ^ 2 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)
      linarith
    have hlog0 : 0 ≤ Real.log ((k : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    have hl2 : (Real.log ((k : ℝ) ^ 2)) ^ 2 ≤ ((k : ℝ) ^ 2) ^ 2 := by
      exact pow_le_pow_left₀ hlog0 hlog 2
    have h3 : C * ((k : ℝ) * (k : ℝ) ^ 2) * (Real.log ((k : ℝ) ^ 2)) ^ 2 ≤
        |C| * ((k : ℝ) * (k : ℝ) ^ 2) * (((k : ℝ) ^ 2) ^ 2) := by
      have hp : 0 ≤ (k : ℝ) * (k : ℝ) ^ 2 := by positivity
      calc C * ((k : ℝ) * (k : ℝ) ^ 2) * (Real.log ((k : ℝ) ^ 2)) ^ 2
          ≤ |C| * ((k : ℝ) * (k : ℝ) ^ 2) * (Real.log ((k : ℝ) ^ 2)) ^ 2 := by
            gcongr; exact le_abs_self C
        _ ≤ |C| * ((k : ℝ) * (k : ℝ) ^ 2) * (((k : ℝ) ^ 2) ^ 2) := by
            gcongr
    have h4 : |C| * ((k : ℝ) * (k : ℝ) ^ 2) * (((k : ℝ) ^ 2) ^ 2) < ((k : ℝ) ^ 2) ^ 5 := by
      have hk3 : |C| < (k : ℝ) ^ 3 := by nlinarith
      have : |C| * (k : ℝ) ^ 7 < (k : ℝ) ^ 3 * (k : ℝ) ^ 7 := by
        have := pow_pos hk0 7
        nlinarith
      calc |C| * ((k : ℝ) * (k : ℝ) ^ 2) * (((k : ℝ) ^ 2) ^ 2) = |C| * (k : ℝ) ^ 7 := by ring
        _ < (k : ℝ) ^ 3 * (k : ℝ) ^ 7 := this
        _ = ((k : ℝ) ^ 2) ^ 5 := by ring
    linarith

/-- `lemma1`, an instance with `N = 2 > 1`, `d = 0`, `H = 1`: the sum over the (single) character
equals the bound `d^{-2d} H^d = 1`. -/
theorem lemma1_content_N2 :
    ∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ 2 =>
        Real.exp (10 * ((0 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)),
      Real.sqrt (avgR (Fintype.piFinset fun _ : Fin 0 => primesUpTo 2 ⌊Real.exp (21 * ((0 : ℕ) : ℝ))⌋₊)
        (fun b => ‖Fchar χ 1 0 b‖ ^ 2)) = ((0 : ℕ) : ℝ) ^ (-(2 * ((0 : ℕ) : ℝ))) * ((1 : ℕ) : ℝ) ^ 0 := by
  have hfil : (Finset.univ.filter fun χ : DirichletCharacter ℂ 2 =>
      Real.exp (10 * ((0 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)) = {1} := by
    ext χ
    simp [dir2_eq_one χ]
  rw [hfil, Finset.sum_singleton]
  simp [avgR, Fchar]

/-- `lemma1`, an instance with `d = 2`, `N > 1` (any `1 ≤ N ≤ 54`) and every `H ≥ e^{20}`: the
hypotheses of the statement hold, no character has order at least `e^{20}`, and the conclusion
holds (the sum is empty). -/
theorem lemma1_content_small (N : ℕ) [NeZero N] (hN54 : N ≤ 54) (H : ℕ)
    (hH : Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ H) :
    (N : ℝ) ≤ Real.exp (((2 : ℕ) : ℝ) ^ 2) ∧
    (Finset.univ.filter fun χ : DirichletCharacter ℂ N =>
        Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)) = ∅ ∧
    ∑ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ N =>
        Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)),
      Real.sqrt (avgR (Fintype.piFinset fun _ : Fin 2 => primesUpTo N ⌊Real.exp (21 * ((2 : ℕ) : ℝ))⌋₊)
        (fun b => ‖Fchar χ H 2 b‖ ^ 2)) ≤ ((2 : ℕ) : ℝ) ^ (-(2 * ((2 : ℕ) : ℝ))) * (H : ℝ) ^ 2 := by
  have hexp1 := Real.exp_one_gt_d9
  have he20 : Real.exp (10 * ((2 : ℕ) : ℝ)) = (Real.exp 1) ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hbig : (N : ℝ) < Real.exp (10 * ((2 : ℕ) : ℝ)) := by
    rw [he20]
    have h1 : (54 : ℝ) < (Real.exp 1) ^ 20 := by
      calc (54 : ℝ) < (2.7182818283 : ℝ) ^ 20 := by norm_num
        _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) hexp1.le 20
    have : (N : ℝ) ≤ 54 := by exact_mod_cast hN54
    linarith
  have hempty := no_big_order N 2 hbig
  refine ⟨?_, hempty, ?_⟩
  · have he4 : Real.exp (((2 : ℕ) : ℝ) ^ 2) = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he4]
    have h1 : (54 : ℝ) ≤ (Real.exp 1) ^ 4 := by
      calc (54 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1.le 4
    have : (N : ℝ) ≤ 54 := by exact_mod_cast hN54
    linarith
  · rw [hempty, Finset.sum_empty]
    positivity

/-- `second_moment_bound`, (1): an instance with `N = 2 > 1` (and `d = 0`; a positive `d` needs a
modulus with a character of order at least `e^{10 d}` and the character sum bound for all
non-principal characters, which is not available as an explicit instance). -/
theorem second_moment_content_N2 :
    ∃ (X d H : ℕ) (χ : DirichletCharacter ℂ 2), (primesUpTo 2 X).Nonempty ∧
        Real.exp (10 * d) ≤ H ∧ Real.exp (10 * d) ≤ (orderOf χ : ℝ) ∧
        (∀ ψ : DirichletCharacter ℂ 2, ψ ≠ 1 →
          ‖avgC (primesUpTo 2 X) (fun p => ψ (p : ZMod 2))‖ ≤ Real.exp (-10 * d)) := by
  have hne : (primesUpTo 2 3).Nonempty := ⟨3, by simp [primesUpTo]; norm_num⟩
  exact ⟨3, 0, 1, 1, hne, by simp, by simp, fun ψ hψ => absurd (dir2_eq_one ψ) hψ⟩

/-- `second_moment_bound`, (2) with `N = 2 > 1`: without the order hypothesis the conclusion
fails (`d = 1`, `X = 3`, `H = 22027`, `χ = 1`). -/
theorem second_moment_content_N2_fails :
    ∃ (X d H : ℕ) (χ : DirichletCharacter ℂ 2), (primesUpTo 2 X).Nonempty ∧
        Real.exp (10 * d) ≤ H ∧
        (∀ ψ : DirichletCharacter ℂ 2, ψ ≠ 1 →
          ‖avgC (primesUpTo 2 X) (fun p => ψ (p : ZMod 2))‖ ≤ Real.exp (-10 * d)) ∧
        ¬ (avgR (Fintype.piFinset fun _ : Fin d => primesUpTo 2 X)
            (fun b => ‖Fchar χ H d b‖ ^ 2) ≤
          30 ^ d * Real.exp (-10 * (d : ℝ) ^ 2) * (H : ℝ) ^ (2 * d)) := by
  have hne : (primesUpTo 2 3).Nonempty := ⟨3, by simp [primesUpTo]; norm_num⟩
  refine ⟨3, 1, 22027, 1, hne, ?_, fun ψ hψ => absurd (dir2_eq_one ψ) hψ, ?_⟩
  · have h := Real.exp_one_lt_d9
    have : Real.exp (10 * ((1 : ℕ) : ℝ)) = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h2 : Real.exp 1 ≤ 2.7182818286 := h.le
    calc (Real.exp 1) ^ 10 ≤ 2.7182818286 ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le h2 10
      _ ≤ 22027 := by norm_num
  · intro h
    have hF : ∀ b ∈ (Fintype.piFinset fun _ : Fin 1 => primesUpTo 2 3),
        ‖Fchar (1 : DirichletCharacter ℂ 2) 22027 1 b‖ ^ 2 = (44055 : ℝ) ^ 2 := by
      intro b hb
      have hu : IsUnit ((b 0 : ℕ) : ZMod 2) :=
        coprime_isUnit ((Fintype.mem_piFinset.mp hb) 0)
      have hone : (1 : DirichletCharacter ℂ 2) ((b 0 : ℕ) : ZMod 2) = 1 := MulChar.one_apply hu
      simp [Fchar, hone]
    have hne2 : (Fintype.piFinset fun _ : Fin 1 => primesUpTo 2 3).Nonempty :=
      Fintype.piFinset_nonempty.mpr fun _ => hne
    have hc : (0 : ℝ) < (Fintype.piFinset fun _ : Fin 1 => primesUpTo 2 3).card := by
      exact_mod_cast hne2.card_pos
    unfold avgR at h
    rw [Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc.ne', one_mul] at h
    have he : Real.exp (-10 * ((1 : ℕ) : ℝ) ^ 2) ≤ 1 / 11 := by
      have h1 : (11 : ℝ) ≤ Real.exp 10 := by
        have := Real.add_one_le_exp (10 : ℝ); linarith
      have : Real.exp (-10 * ((1 : ℕ) : ℝ) ^ 2) = (Real.exp 10)⁻¹ := by
        rw [← Real.exp_neg]; norm_num
      rw [this, one_div]
      exact inv_anti₀ (by norm_num) h1
    norm_num at h he ⊢
    nlinarith [Real.exp_pos (-10)]

#print axioms shortBasisDep_instance
#print axioms shortBasisDep_needs_moments
#print axioms circuitCostBoundSqrt_content
#print axioms cost_needs_hypothesis
#print axioms lemma1_content_N2
#print axioms lemma1_content_small
#print axioms second_moment_content_N2
#print axioms second_moment_content_N2_fails

end MultiFactor
