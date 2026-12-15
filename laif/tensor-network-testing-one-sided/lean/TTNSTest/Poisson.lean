import Mathlib

/-!
# Poisson facts for Poissonization and splitting

`poi μ n = exp (-μ) μ^n / n!` is the Poisson weight with mean `μ`.

* `poi_nonneg`, `hasSum_poi`: the weights form a probability distribution for `μ ≥ 0`.
* `poi_succ`: `poi μ (n + 1) = poi μ n · μ / (n + 1)`.
* `poi_le_half`: a Poisson variable with mean `M / 2` is at most `M` with probability at least
  `1 / 2`.
* `antitone_le_two_mix`: for an antitone `a` with values in `[0, 1]`,
  `a M ≤ 2 ∑ₙ poi (M / 2) n · a n`.
* `poi_lower_tail`: for `μ ≥ L > 0`, `∑_{n < L} poi μ n ≤ exp (-μ) (e μ / L)^L`, and
  `tail_bound_antitone`: the right hand side is antitone in `μ` on `[L, ∞)`.
* `cnt x`: the count vector of a word `x : Fin N → B`. `sum_ite_cnt`: the total weight
  `∏ q (x c)` of the words with count vector `n` is `multinomial(n) ∏ q_b^{n_b}`.
* `poisson_split`: a Poisson number of letters drawn independently from `q` has independent
  Poisson counts with means `μ q_b`:
  `mixSum μ q F = ∑' n, (∏ b, poi (μ q b) (n b)) F n`, with `summable_mixSum`,
  `summable_split`.
* `hasSum_pi_prod`: for nonnegative summable families, the sum over `I → β` of
  `∏ i, f i (x i)` is the product of the sums (`I` finite).
* `poisson_indep`: with letters `B = Y × Option K` (block `k` is `Y × {some k}`, the
  letters `Y × {none}` belong to no block), functions of disjoint blocks of independent Poisson
  counts integrate as a product.
* Content lemmas: `poi_zero_zero`, `mixSum_unit`, `split_unit`, `hasSum_prod_poi`,
  `poi_lower_tail_nontrivial`.
-/

namespace TTNSTest

open Finset

/-- Poisson weight with mean `μ` at `n`. -/
noncomputable def poi (μ : ℝ) (n : ℕ) : ℝ := Real.exp (-μ) * μ ^ n / n.factorial

lemma poi_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) : 0 ≤ poi μ n := by
  unfold poi; positivity

lemma hasSum_poi {μ : ℝ} (hμ : 0 ≤ μ) : HasSum (poi μ) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure ⟨μ, hμ⟩

lemma summable_poi {μ : ℝ} (hμ : 0 ≤ μ) : Summable (poi μ) := (hasSum_poi hμ).summable

lemma poi_zero_zero : poi 0 0 = 1 := by simp [poi]

lemma poi_succ (μ : ℝ) (n : ℕ) : poi μ (n + 1) = poi μ n * (μ / (n + 1)) := by
  unfold poi
  have h1 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- Median-type bound: `Pr[Poisson(M/2) ≤ M] ≥ 1/2`. -/
lemma poi_le_half (M : ℕ) : 1 / 2 ≤ ∑ n ∈ range (M + 1), poi ((M : ℝ) / 2) n := by
  set μ : ℝ := (M : ℝ) / 2 with hμdef
  have hμ : 0 ≤ μ := by positivity
  have hs := summable_poi hμ
  have hsplit : ∑ n ∈ range (M + 1), poi μ n + ∑' k, poi μ (k + (M + 1)) = 1 := by
    rw [hs.sum_add_tsum_nat_add (M + 1), (hasSum_poi hμ).tsum_eq]
  have hsM : ∑ n ∈ range M, poi μ n + ∑' k, poi μ (k + M) = 1 := by
    rw [hs.sum_add_tsum_nat_add M, (hasSum_poi hμ).tsum_eq]
  have hle1 : ∑' k, poi μ (k + M) ≤ 1 := by
    have : 0 ≤ ∑ n ∈ range M, poi μ n := sum_nonneg fun n _ => poi_nonneg hμ n
    linarith
  have hsM' : Summable fun k => poi μ (k + M) := (summable_nat_add_iff M).2 hs
  have hsM1 : Summable fun k => poi μ (k + (M + 1)) := (summable_nat_add_iff (M + 1)).2 hs
  have hterm : ∀ k, poi μ (k + (M + 1)) ≤ μ / (M + 1) * poi μ (k + M) := by
    intro k
    rw [show k + (M + 1) = (k + M) + 1 by ring, poi_succ, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (poi_nonneg hμ _)
    apply div_le_div_of_nonneg_left hμ (by positivity)
    push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have htail : ∑' k, poi μ (k + (M + 1)) ≤ μ / (M + 1) := by
    calc ∑' k, poi μ (k + (M + 1)) ≤ ∑' k, μ / (M + 1) * poi μ (k + M) :=
          hsM1.tsum_le_tsum hterm (hsM'.mul_left _)
      _ = μ / (M + 1) * ∑' k, poi μ (k + M) := tsum_mul_left
      _ ≤ μ / (M + 1) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = μ / (M + 1) := mul_one _
  have hhalf : μ / (M + 1) ≤ 1 / 2 := by
    rw [hμdef, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- An antitone sequence with values in `[0, 1]` is at most twice its Poisson mixture with mean
`M / 2`. -/
lemma antitone_le_two_mix (a : ℕ → ℝ) (ha : Antitone a) (h0 : ∀ n, 0 ≤ a n)
    (h1 : ∀ n, a n ≤ 1) (M : ℕ) :
    Summable (fun n => poi ((M : ℝ) / 2) n * a n) ∧
      a M ≤ 2 * ∑' n, poi ((M : ℝ) / 2) n * a n := by
  have hμ : (0 : ℝ) ≤ (M : ℝ) / 2 := by positivity
  have hsm : Summable (fun n => poi ((M : ℝ) / 2) n * a n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (poi_nonneg hμ n) (h0 n))
      (fun n => mul_le_of_le_one_right (poi_nonneg hμ n) (h1 n)) (summable_poi hμ)
  refine ⟨hsm, ?_⟩
  have hA : a M * (1 / 2) ≤ a M * ∑ n ∈ range (M + 1), poi ((M : ℝ) / 2) n :=
    mul_le_mul_of_nonneg_left (poi_le_half M) (h0 M)
  have hB : a M * ∑ n ∈ range (M + 1), poi ((M : ℝ) / 2) n
      ≤ ∑ n ∈ range (M + 1), poi ((M : ℝ) / 2) n * a n := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (ha (Nat.lt_succ_iff.1 (mem_range.1 hn))) (poi_nonneg hμ n)
  have hC : ∑ n ∈ range (M + 1), poi ((M : ℝ) / 2) n * a n
      ≤ ∑' n, poi ((M : ℝ) / 2) n * a n :=
    hsm.sum_le_tsum (range (M + 1)) (fun n _ => mul_nonneg (poi_nonneg hμ n) (h0 n))
  linarith

/-- Lower tail: for `μ ≥ L > 0`, `Pr[Poisson(μ) < L] ≤ exp (-μ) (e μ / L)^L`. -/
lemma poi_lower_tail (μ : ℝ) (L : ℕ) (hL : 0 < L) (hμ : (L : ℝ) ≤ μ) :
    ∑ n ∈ range L, poi μ n ≤ Real.exp (-μ) * (Real.exp 1 * μ / L) ^ L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hμ0 : 0 < μ := lt_of_lt_of_le hL0 hμ
  have hr : 1 ≤ μ / L := by rw [le_div_iff₀ hL0]; linarith
  have hsum : ∑ n ∈ range L, μ ^ n / n.factorial ≤ (Real.exp 1 * μ / L) ^ L := by
    calc ∑ n ∈ range L, μ ^ n / n.factorial
        = ∑ n ∈ range L, (μ / L) ^ n * ((L : ℝ) ^ n / n.factorial) := by
          refine sum_congr rfl fun n _ => ?_
          have hLne : (L : ℝ) ^ n ≠ 0 := pow_ne_zero n hL0.ne'
          rw [div_pow]; field_simp
      _ ≤ ∑ n ∈ range L, (μ / L) ^ L * ((L : ℝ) ^ n / n.factorial) := by
          refine sum_le_sum fun n hn => ?_
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ hr (le_of_lt (mem_range.1 hn))
      _ = (μ / L) ^ L * ∑ n ∈ range L, (L : ℝ) ^ n / n.factorial := by rw [mul_sum]
      _ ≤ (μ / L) ^ L * Real.exp L :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hL0.le L) (by positivity)
      _ = (Real.exp 1 * μ / L) ^ L := by
          rw [mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm]
  calc ∑ n ∈ range L, poi μ n = Real.exp (-μ) * ∑ n ∈ range L, μ ^ n / n.factorial := by
        rw [mul_sum]; exact sum_congr rfl fun n _ => by unfold poi; rw [mul_div_assoc]
    _ ≤ Real.exp (-μ) * (Real.exp 1 * μ / L) ^ L :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

/-- The lower tail bound is antitone in the mean on `[L, ∞)`. -/
lemma tail_bound_antitone (L : ℕ) (hL : 0 < L) :
    AntitoneOn (fun μ : ℝ => Real.exp (-μ) * (Real.exp 1 * μ / L) ^ L) (Set.Ici (L : ℝ)) := by
  intro μ hμ ν hν hle
  simp only [Set.mem_Ici] at hμ hν
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hμ0 : 0 < μ := lt_of_lt_of_le hL0 hμ
  have hμne : μ ≠ 0 := hμ0.ne'
  have hLne : (L : ℝ) ≠ 0 := hL0.ne'
  have h1 : ν / μ ≤ Real.exp ((ν - μ) / μ) := by
    have h := Real.add_one_le_exp ((ν - μ) / μ)
    have e : (ν - μ) / μ + 1 = ν / μ := by rw [div_add_one hμne, sub_add_cancel]
    rw [e] at h; exact h
  have h2 : (ν / μ) ^ L ≤ Real.exp (ν - μ) := by
    calc (ν / μ) ^ L ≤ (Real.exp ((ν - μ) / μ)) ^ L :=
          pow_le_pow_left₀ (div_nonneg (by linarith) hμ0.le) h1 L
      _ = Real.exp (L * ((ν - μ) / μ)) := (Real.exp_nat_mul _ L).symm
      _ ≤ Real.exp (ν - μ) := by
          apply Real.exp_le_exp.2
          rw [mul_div_assoc', div_le_iff₀ hμ0]
          nlinarith
  have h3 : Real.exp 1 * ν / L = (Real.exp 1 * μ / L) * (ν / μ) := by
    field_simp
  have hA : 0 ≤ (Real.exp 1 * μ / L) ^ L :=
    pow_nonneg (div_nonneg (mul_nonneg (Real.exp_pos 1).le hμ0.le) hL0.le) L
  have h4 : Real.exp (-ν) * Real.exp (ν - μ) = Real.exp (-μ) := by
    rw [← Real.exp_add]; ring_nf
  show Real.exp (-ν) * (Real.exp 1 * ν / L) ^ L ≤ Real.exp (-μ) * (Real.exp 1 * μ / L) ^ L
  rw [h3, mul_pow]
  calc Real.exp (-ν) * ((Real.exp 1 * μ / L) ^ L * (ν / μ) ^ L)
      ≤ Real.exp (-ν) * ((Real.exp 1 * μ / L) ^ L * Real.exp (ν - μ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hA) (Real.exp_pos _).le
    _ = (Real.exp (-ν) * Real.exp (ν - μ)) * (Real.exp 1 * μ / L) ^ L := by ring
    _ = Real.exp (-μ) * (Real.exp 1 * μ / L) ^ L := by rw [h4]

/-- The tail bound is below `1` for `L = 1`, `μ = 4`, so `poi_lower_tail` has content. -/
lemma poi_lower_tail_nontrivial :
    ∑ n ∈ range 1, poi 4 n ≤ Real.exp (-4) * (Real.exp 1 * 4 / ((1 : ℕ) : ℝ)) ^ (1 : ℕ) ∧
      Real.exp (-4) * (Real.exp 1 * 4 / ((1 : ℕ) : ℝ)) ^ (1 : ℕ) < 1 := by
  refine ⟨poi_lower_tail 4 1 one_pos (by norm_num), ?_⟩
  have h : (3 : ℝ) + 1 < Real.exp 3 := Real.add_one_lt_exp (by norm_num)
  have e : Real.exp (-4) * (Real.exp 1 * 4 / ((1 : ℕ) : ℝ)) ^ (1 : ℕ) = 4 / Real.exp 3 := by
    rw [Nat.cast_one, div_one, pow_one, div_eq_mul_inv, ← Real.exp_neg]
    calc Real.exp (-4) * (Real.exp 1 * 4) = 4 * (Real.exp (-4) * Real.exp 1) := by ring
      _ = 4 * Real.exp (-3) := by rw [← Real.exp_add]; norm_num
  rw [e, div_lt_one (Real.exp_pos 3)]
  linarith

/-! ### Count vectors and splitting -/

section Split

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Count vector of a word: `cnt x b` is the number of positions carrying the letter `b`. -/
def cnt {N : ℕ} (x : Fin N → B) : B → ℕ :=
  fun b => (Finset.univ.filter (fun c => x c = b)).card

lemma sum_cnt {N : ℕ} (x : Fin N → B) : ∑ b, cnt x b = N := by
  calc ∑ b, cnt x b = ∑ b, ∑ c ∈ univ.filter (fun c => x c = b), 1 := by simp [cnt]
    _ = ∑ c : Fin N, 1 := Finset.sum_fiberwise univ x (fun _ => 1)
    _ = N := by simp

lemma prod_comp_cnt {M : Type*} [CommMonoid M] (f : B → M) {N : ℕ} (x : Fin N → B) :
    ∏ c, f (x c) = ∏ b, f b ^ cnt x b := by
  calc ∏ c, f (x c) = ∏ b, ∏ c ∈ univ.filter (fun c => x c = b), f (x c) :=
        (Finset.prod_fiberwise univ x _).symm
    _ = ∏ b, f b ^ cnt x b := by
        refine prod_congr rfl fun b _ => ?_
        rw [prod_congr rfl (fun c hc => by rw [(mem_filter.1 hc).2]), prod_const]
        rfl

/-- Total weight of the words with a given count vector. -/
lemma sum_ite_cnt (q : B → ℝ) (N : ℕ) (n : B → ℕ) :
    ∑ x : Fin N → B, (if cnt x = n then ∏ c, q (x c) else 0)
      = if ∑ b, n b = N then (Nat.multinomial univ n : ℝ) * ∏ b, q b ^ n b else 0 := by
  classical
  set s : B →₀ ℕ := Finsupp.equivFunOnFinite.symm n with hs
  have hsn : ∀ b, s b = n b := fun b => by simp [hs]
  have h1 := MvPolynomial.coeff_linearCombination_X_pow_of_fintype (R := ℝ) q s N
  have hsum : s.sum (fun _ m => m) = ∑ b, n b := by
    rw [Finsupp.sum_fintype s (fun _ m => m) (fun _ => rfl)]
    exact sum_congr rfl fun b _ => hsn b
  have hmult : s.multinomial = Nat.multinomial univ n := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    congr 1
  have hprod : s.prod (fun r m => q r ^ m) = ∏ b, q b ^ n b := by
    rw [Finsupp.prod_fintype s (fun r m => q r ^ m) (fun _ => pow_zero _)]
    exact prod_congr rfl fun b _ => by rw [hsn]
  rw [hsum, hmult, hprod] at h1
  rw [← h1, ← Fin.prod_const, Fintype.prod_sum, MvPolynomial.coeff_sum]
  refine sum_congr rfl fun x _ => ?_
  have hX : ∏ c, (q (x c) • MvPolynomial.X (x c) : MvPolynomial B ℝ)
      = MvPolynomial.C (∏ c, q (x c)) * ∏ b, MvPolynomial.X b ^ cnt x b := by
    rw [← prod_comp_cnt (MvPolynomial.X : B → MvPolynomial B ℝ) x, map_prod,
      ← Finset.prod_mul_distrib]
    simp_rw [MvPolynomial.smul_eq_C_mul]
  have hiff : (s = Finsupp.indicator univ fun i _ => cnt x i) ↔ cnt x = n := by
    constructor
    · intro h
      funext b
      have hb := DFunLike.congr_fun h b
      rw [hsn, Finsupp.indicator_apply, dif_pos (mem_univ b)] at hb
      exact hb.symm
    · intro h
      ext b
      rw [hsn, Finsupp.indicator_apply, dif_pos (mem_univ b), h]
  rw [hX, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
  by_cases h : cnt x = n
  · rw [if_pos h, if_pos (hiff.2 h), mul_one]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h')), mul_zero]

/-- Grouping the words by their count vector. -/
lemma inner_eq (q : B → ℝ) (F : (B → ℕ) → ℝ) (N : ℕ) :
    ∑ x : Fin N → B, (∏ c, q (x c)) * F (cnt x)
      = ∑ n ∈ piAntidiag univ N, F n * ((Nat.multinomial univ n : ℝ) * ∏ b, q b ^ n b) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (g := fun x : Fin N → B => cnt x)
    (t := piAntidiag univ N)
    (fun x _ => by simp [mem_piAntidiag, sum_cnt])]
  refine sum_congr rfl fun n hn => ?_
  have hN : ∑ b, n b = N := (mem_piAntidiag.1 hn).1
  have h := sum_ite_cnt q N n
  rw [if_pos hN] at h
  rw [← h, mul_sum, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : cnt x = n
  · rw [if_pos hx, if_pos hx, hx, mul_comm]
  · rw [if_neg hx, if_neg hx, mul_zero]

/-- `poi μ N · multinomial(n) · ∏ q_b^{n_b} = ∏ poi (μ q_b) n_b` when `∑ q = 1`, `N = ∑ n`. -/
lemma poi_mul_multinomial (μ : ℝ) (q : B → ℝ) (hq : ∑ b, q b = 1) (n : B → ℕ) :
    poi μ (∑ b, n b) * ((Nat.multinomial univ n : ℝ) * ∏ b, q b ^ n b)
      = ∏ b, poi (μ * q b) (n b) := by
  have hspec : (∏ b, ((n b).factorial : ℝ)) * (Nat.multinomial univ n : ℝ)
      = ((∑ b, n b).factorial : ℝ) := by
    exact_mod_cast Nat.multinomial_spec univ n
  have hexp : ∏ b, Real.exp (-(μ * q b)) = Real.exp (-μ) := by
    rw [← Real.exp_sum]; congr 1
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hq, mul_one]
  have hpow : ∏ b, (μ * q b) ^ n b = μ ^ (∑ b, n b) * ∏ b, q b ^ n b := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hm : (Nat.multinomial univ n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos _ _).ne'
  have hf : ∏ b, ((n b).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b _ => by exact_mod_cast Nat.factorial_ne_zero _
  unfold poi
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hexp, hpow, ← hspec]
  field_simp <;> ring

/-- Sums over `B → ℕ` grouped by the total `∑ b, n b`. -/
lemma tsum_fiber (G : (B → ℕ) → ℝ) (hG : ∀ n, 0 ≤ G n)
    (hs : Summable fun N => ∑ n ∈ piAntidiag univ N, G n) :
    Summable G ∧ ∑' n, G n = ∑' N, ∑ n ∈ piAntidiag univ N, G n := by
  let e := Equiv.sigmaFiberEquiv (fun n : B → ℕ => ∑ b, n b)
  let hsub : ∀ N, {n : B → ℕ // ∑ b, n b = N} ≃ {n // n ∈ piAntidiag (univ : Finset B) N} :=
    fun N => Equiv.subtypeEquivRight (fun n => by simp [mem_piAntidiag])
  have hfib : ∀ N, ∑' y : {n : B → ℕ // ∑ b, n b = N}, G y = ∑ n ∈ piAntidiag univ N, G n := by
    intro N
    rw [← Finset.tsum_subtype]
    exact (hsub N).tsum_eq (fun y => G y)
  have hfs : ∀ N, Summable fun y : {n : B → ℕ // ∑ b, n b = N} => G y := by
    intro N
    haveI : Finite {n : B → ℕ // ∑ b, n b = N} := Finite.of_equiv _ (hsub N).symm
    exact Summable.of_finite
  have hsig : Summable (G ∘ e) := by
    refine (summable_sigma_of_nonneg (f := G ∘ e) (fun _ => hG _)).2 ?_
    refine ⟨fun N => hfs N, ?_⟩
    convert hs using 1
    funext N
    exact hfib N
  refine ⟨e.summable_iff.1 hsig, ?_⟩
  calc ∑' n, G n = ∑' c, G (e c) := (e.tsum_eq G).symm
    _ = ∑' N, ∑' y : {n : B → ℕ // ∑ b, n b = N}, G y := hsig.tsum_sigma' hfs
    _ = _ := tsum_congr hfib

/-- Poisson mixture over the number of letters of i.i.d. words with letter law `q`. -/
noncomputable def mixSum (μ : ℝ) (q : B → ℝ) (F : (B → ℕ) → ℝ) : ℝ :=
  ∑' N, poi μ N * ∑ x : Fin N → B, (∏ c, q (x c)) * F (cnt x)

variable {μ : ℝ} {q : B → ℝ} {F : (B → ℕ) → ℝ}

lemma inner_bounds (hq0 : ∀ b, 0 ≤ q b) (hq : ∑ b, q b = 1) (hF : ∀ n, 0 ≤ F n ∧ F n ≤ 1)
    (N : ℕ) :
    0 ≤ ∑ x : Fin N → B, (∏ c, q (x c)) * F (cnt x) ∧
      ∑ x : Fin N → B, (∏ c, q (x c)) * F (cnt x) ≤ 1 := by
  have hp : ∀ x : Fin N → B, 0 ≤ ∏ c, q (x c) := fun x => prod_nonneg fun c _ => hq0 _
  refine ⟨sum_nonneg fun x _ => mul_nonneg (hp x) (hF _).1, ?_⟩
  calc ∑ x : Fin N → B, (∏ c, q (x c)) * F (cnt x) ≤ ∑ x : Fin N → B, ∏ c, q (x c) :=
        sum_le_sum fun x _ => mul_le_of_le_one_right (hp x) (hF _).2
    _ = ∏ _c : Fin N, ∑ b, q b := (Fintype.prod_sum (fun (_ : Fin N) b => q b)).symm
    _ = 1 := by rw [hq, prod_const_one]

lemma summable_mixSum (hμ : 0 ≤ μ) (hq0 : ∀ b, 0 ≤ q b) (hq : ∑ b, q b = 1)
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ 1) :
    Summable fun N => poi μ N * ∑ x : Fin N → B, (∏ c, q (x c)) * F (cnt x) :=
  Summable.of_nonneg_of_le
    (fun N => mul_nonneg (poi_nonneg hμ N) (inner_bounds hq0 hq hF N).1)
    (fun N => mul_le_of_le_one_right (poi_nonneg hμ N) (inner_bounds hq0 hq hF N).2)
    (summable_poi hμ)

lemma fiber_split (hq : ∑ b, q b = 1) (N : ℕ) :
    ∑ n ∈ piAntidiag univ N, (∏ b, poi (μ * q b) (n b)) * F n
      = poi μ N * ∑ x : Fin N → B, (∏ c, q (x c)) * F (cnt x) := by
  rw [inner_eq, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hN : ∑ b, n b = N := (mem_piAntidiag.1 hn).1
  subst hN
  rw [← poi_mul_multinomial μ q hq n]
  ring

lemma split_nonneg (hμ : 0 ≤ μ) (hq0 : ∀ b, 0 ≤ q b) (hF : ∀ n, 0 ≤ F n ∧ F n ≤ 1)
    (n : B → ℕ) : 0 ≤ (∏ b, poi (μ * q b) (n b)) * F n :=
  mul_nonneg (prod_nonneg fun b _ => poi_nonneg (mul_nonneg hμ (hq0 b)) _) (hF n).1

lemma summable_split (hμ : 0 ≤ μ) (hq0 : ∀ b, 0 ≤ q b) (hq : ∑ b, q b = 1)
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ 1) :
    Summable fun n : B → ℕ => (∏ b, poi (μ * q b) (n b)) * F n :=
  (tsum_fiber _ (split_nonneg hμ hq0 hF)
    (by simpa only [fiber_split hq] using summable_mixSum hμ hq0 hq hF)).1

/-- Poisson splitting: a Poisson(`μ`) number of i.i.d. letters with law `q` has independent
Poisson counts with means `μ q b`. -/
theorem poisson_split (hμ : 0 ≤ μ) (hq0 : ∀ b, 0 ≤ q b) (hq : ∑ b, q b = 1)
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ 1) :
    mixSum μ q F = ∑' n : B → ℕ, (∏ b, poi (μ * q b) (n b)) * F n := by
  rw [(tsum_fiber (fun n : B → ℕ => (∏ b, poi (μ * q b) (n b)) * F n) (split_nonneg hμ hq0 hF)
    (by simpa only [fiber_split hq] using summable_mixSum hμ hq0 hq hF)).2]
  simp only [fiber_split hq]
  rfl

end Split

/-- Content check of `mixSum` on a one letter alphabet: it is the plain Poisson mixture. -/
lemma mixSum_unit (μ : ℝ) (F : (Unit → ℕ) → ℝ) :
    mixSum μ (fun _ => 1) F = ∑' N, poi μ N * F (fun _ => N) := by
  unfold mixSum
  congr 1; funext N; congr 1
  have hc : ∀ x : Fin N → Unit, cnt x = fun _ => N := fun x => by funext u; simp [cnt]
  simp [hc]

/-- Content check of the right hand side of `poisson_split` on a one letter alphabet. -/
lemma split_unit (μ : ℝ) (F : (Unit → ℕ) → ℝ) :
    ∑' n : Unit → ℕ, (∏ b, poi (μ * (fun _ : Unit => (1 : ℝ)) b) (n b)) * F n
      = ∑' N, poi μ N * F (fun _ => N) := by
  let e : ℕ ≃ (Unit → ℕ) :=
    { toFun := fun N _ => N, invFun := fun n => n (), left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  simp [e]

/-! ### Independence over blocks -/

lemma hasSum_pi_prod_fin {β : Type*} : ∀ (n : ℕ) (f : Fin n → β → ℝ) (s : Fin n → ℝ),
    (∀ i j, 0 ≤ f i j) → (∀ i, HasSum (f i) (s i)) →
      HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, s i)
  | 0, f, s, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact hasSum_single default (fun b hb => (hb (Subsingleton.elim _ _)).elim)
  | n + 1, f, s, hf, hs => by
      have ih := hasSum_pi_prod_fin n (fun i => f i.succ) (fun i => s i.succ)
        (fun i j => hf _ _) (fun i => hs _)
      have hm := (hs 0).mul ih ((hs 0).summable.mul_of_nonneg ih.summable (fun j => hf 0 j)
        (fun x => Finset.prod_nonneg fun i _ => hf _ _))
      refine (Fin.consEquiv (fun _ => β)).hasSum_iff.1 ?_
      convert hm using 1
      · funext p
        simp [Fin.consEquiv, Fin.prod_univ_succ]
      · rw [Fin.prod_univ_succ]

/-- Sum over `I → β` of a product of nonnegative summable families is the product of the
sums. -/
lemma hasSum_pi_prod {I β : Type*} [Fintype I] (f : I → β → ℝ) (s : I → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (hs : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun x : I → β => ∏ i, f i (x i)) (∏ i, s i) := by
  let e := Fintype.equivFin I
  have h := hasSum_pi_prod_fin (Fintype.card I) (fun j => f (e.symm j)) (fun j => s (e.symm j))
    (fun _ _ => hf _ _) (fun _ => hs _)
  let φ : (I → β) ≃ (Fin (Fintype.card I) → β) := e.arrowCongr (Equiv.refl β)
  rw [← φ.hasSum_iff] at h
  convert h using 1
  · funext x
    exact (Equiv.prod_comp e.symm (fun i => f i (x i))).symm
  · exact (Equiv.prod_comp e.symm s).symm

/-- Independent Poisson counts on a finite set of letters form a probability distribution. -/
lemma hasSum_prod_poi {Y : Type*} [Fintype Y] (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y) :
    HasSum (fun m : Y → ℕ => ∏ y, poi (r y) (m y)) 1 := by
  simpa using hasSum_pi_prod (fun y => poi (r y)) (fun _ => 1)
    (fun y _ => poi_nonneg (hr y) _) (fun y => hasSum_poi (hr y))

/-- Independence over blocks. Letters are `Y × Option K`: block `k` consists of the letters
`(y, some k)`, and the letters `(y, none)` belong to no block and integrate out to `1`. -/
theorem poisson_indep {Y K : Type*} [Fintype Y] [Fintype K] (r : Y × Option K → ℝ)
    (hr : ∀ b, 0 ≤ r b) (G : K → (Y → ℕ) → ℝ) (hG : ∀ k m, 0 ≤ G k m ∧ G k m ≤ 1) :
    ∑' n : Y × Option K → ℕ, (∏ b, poi (r b) (n b)) * ∏ k, G k (fun y => n (y, some k))
      = ∏ k, ∑' m : Y → ℕ, (∏ y, poi (r (y, some k)) (m y)) * G k m := by
  set h : Option K → (Y → ℕ) → ℝ :=
    fun o m => (∏ y, poi (r (y, o)) (m y)) * Option.elim o 1 (fun k => G k m) with hh
  have hP : ∀ o, HasSum (fun m : Y → ℕ => ∏ y, poi (r (y, o)) (m y)) 1 :=
    fun o => hasSum_prod_poi (fun y => r (y, o)) (fun y => hr _)
  have hel : ∀ o m, 0 ≤ Option.elim o 1 (fun k => G k m) ∧
      Option.elim o (1 : ℝ) (fun k => G k m) ≤ 1 := by
    intro o m; cases o <;> simp [hG]
  have hpn : ∀ o (m : Y → ℕ), 0 ≤ ∏ y, poi (r (y, o)) (m y) :=
    fun o m => prod_nonneg fun _ _ => poi_nonneg (hr _) _
  have hh0 : ∀ o m, 0 ≤ h o m := fun o m => mul_nonneg (hpn o m) (hel o m).1
  have hhs : ∀ o, Summable (h o) := fun o =>
    Summable.of_nonneg_of_le (hh0 o) (fun m => mul_le_of_le_one_right (hpn o m) (hel o m).2)
      (hP o).summable
  have key := hasSum_pi_prod h (fun o => ∑' m, h o m) hh0 (fun o => (hhs o).hasSum)
  let φ : (Y × Option K → ℕ) ≃ (Option K → Y → ℕ) :=
    { toFun := fun n o y => n (y, o), invFun := fun m b => m b.2 b.1,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hcomp : (fun n : Y × Option K → ℕ =>
      (∏ b, poi (r b) (n b)) * ∏ k, G k (fun y => n (y, some k)))
      = (fun m : Option K → Y → ℕ => ∏ o, h o (m o)) ∘ φ := by
    funext n
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    simp [hh, φ, Finset.prod_mul_distrib, Fintype.prod_option]
  rw [hcomp, (φ.hasSum_iff.2 key).tsum_eq, Fintype.prod_option]
  have hnone : ∑' m, h none m = 1 := by simpa [hh] using (hP none).tsum_eq
  rw [hnone, one_mul]
  rfl

end TTNSTest

#print axioms TTNSTest.poisson_split
#print axioms TTNSTest.poisson_indep
#print axioms TTNSTest.poi_le_half
#print axioms TTNSTest.antitone_le_two_mix
#print axioms TTNSTest.poi_lower_tail
#print axioms TTNSTest.tail_bound_antitone
#print axioms TTNSTest.summable_split
#print axioms TTNSTest.summable_mixSum
#print axioms TTNSTest.mixSum_unit
#print axioms TTNSTest.split_unit
#print axioms TTNSTest.poi_lower_tail_nontrivial
#print axioms TTNSTest.hasSum_prod_poi
#print axioms TTNSTest.poi_zero_zero
#print axioms TTNSTest.hasSum_poi
