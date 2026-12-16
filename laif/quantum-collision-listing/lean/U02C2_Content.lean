import U02C2_Cor2

/-!
# Non-vacuity of Corollary 2

* The named statement for the upper bound can hold (a listing algorithm with the required guarantees).
* In a concrete query model the zero-query property and the cited lower bound hold, and an algorithm meeting the
  correctness requirement exists, so the hypotheses of the lower bound are satisfiable together.
* The cited lower bound cannot be dropped: in a model where one query suffices, the conclusion fails.
-/

namespace U02C2

open Finset CollListMain

section
open Classical

/-- An algorithm that outputs the classes at no cost satisfies the promise version of Theorem 1. -/
theorem promiseTheorem1_content : PromiseTheorem1 := by
  refine ⟨fun N M => ⟨fun f => PMF.pure (classes f), fun _ => 0⟩, 1, 0, one_pos, ?_⟩
  intro N M _ f hN _
  refine ⟨by simp [PMF.pure_apply]; norm_num, ?_⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have : 0 ≤ Real.log N := Real.log_nonneg hN1
  simp only [pow_zero, mul_one, one_mul]
  positivity

/-- A model in which an algorithm makes either no query and ignores its input, or at least `N` queries. -/
def fullModel : AlgModel := fun N _ T law => (T = 0 ∧ ∀ f g, law f = law g) ∨ (1 ≤ N ∧ N ≤ T)

theorem zero_fullModel : ZeroQuery fullModel := by
  intro N M law h
  rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact h
  · omega

theorem sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h : ∑ a, p a = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe]
  have := ENNReal.toReal_sum (s := (univ : Finset α)) (f := p) (fun a _ => PMF.apply_ne_top _ _)
  rw [h] at this
  simpa using this.symm

variable {N M : ℕ} [NeZero M]

theorem Pr_succ_le {j : ℕ} (hj : 1 ≤ j) (S : Out N) :
    Pr (fun g : Fin N → Fin M => Succ j g S) ≤ 1 / (M:ℝ) := by
  have hM : (0:ℝ) < M := card_fin_pos
  by_cases h : ∃ e ∈ S, e.card = 2
  · obtain ⟨e, heS, hec⟩ := h
    rw [← Pr_coll2 (M := M) e hec]
    exact Pr_mono fun g hg => hg.2.1 e heS |>.2
  · have hnone : ∀ g : Fin N → Fin M, ¬ Succ j g S := by
      intro g hg
      have hS : 0 < S.card := by have := hg.1; omega
      obtain ⟨e, he⟩ := Finset.card_pos.1 hS
      exact h ⟨e, he, (hg.2.1 e he).1⟩
    have : Pr (fun g : Fin N → Fin M => Succ j g S) = 0 := by
      rw [Pr_congr (B := fun _ => False) (fun g => ⟨fun h => hnone g h, fun h => h.elim⟩)]
      exact Pr_false
    rw [this]; positivity

theorem succProb_const_le {j : ℕ} (hj : 1 ≤ j) (p : PMF (Out N)) :
    succProb j (fun _ : Fin N → Fin M => p) ≤ 1 / (M:ℝ) := by
  have hM : (0:ℝ) < M := card_fin_pos
  unfold succProb prob
  rw [E_sum]
  have h1 : ∀ S ∈ (univ : Finset (Out N)),
      E (fun g : Fin N → Fin M => if Succ j g S then (p S).toReal else 0) ≤ (p S).toReal * (1 / M) := by
    intro S _
    have e : (fun g : Fin N → Fin M => if Succ j g S then (p S).toReal else 0) =
        fun g => (p S).toReal * (if Succ j g S then (1:ℝ) else 0) := by
      funext g; split_ifs <;> simp
    rw [e, E_mul_left, E_ite]
    exact mul_le_mul_of_nonneg_left (Pr_succ_le hj S) ENNReal.toReal_nonneg
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, sum_toReal_pmf]; simp

theorem LZ_fullModel : LiuZhandry fullModel (1/3) := by
  refine ⟨by norm_num, ?_⟩
  intro N M _ j T law hN hj hNM hjM hA hs
  rcases hA with ⟨_, hc⟩ | ⟨_, hT⟩
  · exfalso
    have hM : (0:ℝ) < M := card_fin_pos
    have hc' : law = fun _ => law (fun _ => ⟨0, NeZero.pos M⟩) := funext fun g => hc _ _
    rw [hc'] at hs
    have := succProb_const_le (N := N) (M := M) hj (law (fun _ => ⟨0, NeZero.pos M⟩))
    have hNr : (100000:ℝ) ≤ M := by exact_mod_cast hN.trans hNM
    have : 1 / (M:ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num) hNr
    linarith
  · have hjr : (0:ℝ) < j := by exact_mod_cast hj
    have hMr : (0:ℝ) < M := card_fin_pos
    have hNr : (0:ℝ) < N := by exact_mod_cast hN.trans_lt' (by norm_num : 0 < 100000) |> fun h => h
    have hjM' : (j:ℝ) * M ≤ 4 * (N:ℝ)^2 := by exact_mod_cast hjM
    have hNM' : (N:ℝ) ≤ M := by exact_mod_cast hNM
    have hj4 : (j:ℝ) ≤ 4 * N := by
      by_contra hcon
      push_neg at hcon
      nlinarith
    have hcube := (balance_identities hjr hMr).1
    have h27 : ((j:ℝ) ^ ((2:ℝ)/3) * (M:ℝ) ^ ((1:ℝ)/3)) ^ 3 ≤ (3 * N) ^ 3 := by
      rw [hcube]
      nlinarith [mul_pos hNr hNr]
    have h3 : (j:ℝ) ^ ((2:ℝ)/3) * (M:ℝ) ^ ((1:ℝ)/3) ≤ 3 * N :=
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h27
    have hTr : (N:ℝ) ≤ T := by exact_mod_cast hT
    linarith

end

/-- The classes-listing algorithm with `N` queries lies in the full model and is correct on every function. -/
theorem fullModel_alg (N M : ℕ) [NeZero M] (hN : 1 ≤ N) :
    fullModel N M N (fun f : Fin N → Fin M => PMF.pure (classes f)) ∧
    ∀ f : Fin N → Fin M, (2:ℝ)/3 ≤ ((PMF.pure (classes f) : PMF (Out N)) (classes f)).toReal := by
  refine ⟨Or.inr ⟨hN, le_rfl⟩, fun f => ?_⟩
  simp [PMF.pure_apply]; norm_num

/-- The hypotheses of the lower bound hold together: the model `fullModel` has the zero-query property and
the cited statement, and an algorithm meeting the correctness requirement exists for `N = 4`, `K = 1`,
`M = 16`. -/
theorem cor2_lower_content :
    ZeroQuery fullModel ∧ LiuZhandry fullModel (1/3) ∧
    ∃ (N M K T : ℕ) (_ : NeZero M) (law : (Fin N → Fin M) → PMF (Out N)),
      2 ≤ N ∧ 1 ≤ K ∧ (K:ℝ) ≤ (N:ℝ) ^ ((2:ℝ)/5) ∧ M = ⌈(N:ℝ) ^ 2 / K⌉₊ ∧ fullModel N M T law ∧
      (∀ f, Promised K f → (2:ℝ)/3 ≤ (law f (classes f)).toReal) := by
  refine ⟨zero_fullModel, LZ_fullModel, 4, 16, 1, 4, ⟨by norm_num⟩, _, by norm_num, le_rfl, ?_, ?_,
    (fullModel_alg 4 16 (by norm_num)).1, fun f _ => (fullModel_alg 4 16 (by norm_num)).2 f⟩
  · simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 2/5)
  · norm_num

/-- A model in which one query always suffices. -/
def cheatModel : AlgModel := fun _ _ T _ => 1 ≤ T

theorem zero_cheatModel : ZeroQuery cheatModel := by
  intro N M law h; exact absurd h (by simp [cheatModel])

/-- Without the cited lower bound the conclusion fails: in `cheatModel` the classes-listing algorithm makes one
query and is correct on every function, while `10^(-4) N^(2/3) K^(1/3) > 1` for `N = 2^30`, `K = 1`. -/
theorem cor2_lower_needs_LZ :
    ZeroQuery cheatModel ∧
    (∀ (N M : ℕ) [NeZero M], cheatModel N M 1 (fun f : Fin N → Fin M => PMF.pure (classes f)) ∧
      ∀ f : Fin N → Fin M, (2:ℝ)/3 ≤ ((PMF.pure (classes f) : PMF (Out N)) (classes f)).toReal) ∧
    ¬ ((1/10000 : ℝ) * (((2:ℝ) ^ 30) ^ ((2:ℝ)/3) * (1:ℝ) ^ ((1:ℝ)/3)) ≤ ((1:ℕ) : ℝ)) := by
  refine ⟨zero_cheatModel, fun N M _ => ⟨le_rfl, fun f => by simp [PMF.pure_apply]; norm_num⟩, ?_⟩
  have h : ((2:ℝ) ^ 30) ^ ((2:ℝ)/3) = 2 ^ 20 := by
    have : (2:ℝ) ^ 30 = (2:ℝ) ^ (30:ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h]
  norm_num

/-- The parameter regime of the random-function argument is satisfiable: `N = 10^5`, `K = 1`, `M = N^2`. -/
theorem reg_content : Reg 100000 (100000 ^ 2) 1 :=
  ⟨le_rfl, le_rfl, by norm_num, by norm_num, by norm_num⟩

/-- The range `K ≤ N^(2/5)` of the upper bound cannot be dropped: for `N = K = 2` the second term of the
bound of Theorem 1 exceeds `N^(2/3) K^(1/3)`. -/
theorem cor2_upper_needs_range' :
    ∃ N K : ℝ, 1 ≤ N ∧ 1 ≤ K ∧ N ^ ((2:ℝ)/5) < K ∧
      N ^ ((2:ℝ)/3) * K ^ ((1:ℝ)/3) < Real.sqrt N * K ^ ((3:ℝ)/4) :=
  cor2_upper_needs_range

end U02C2
