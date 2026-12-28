import LatentRotation.RootMeanSquare

/-! # Growth of the criterion without correlations away from the signed permutations (for Theorem 4) -/

open Matrix Finset

namespace LatentRotation

variable {R K : Type*} [Fintype R] [Fintype K]

/-- The smallest positive entry, `min {v_j : v_j > 0}`. -/
noncomputable def minAct (v : K → ℝ) : ℝ := ⨅ j : {j // 0 < v j}, v j

open Classical in
/-- `Σ_r min {a_rj : a_rj > 0}` over the rows `r` in which exactly one of `k`, `l` is active. -/
noncomputable def sep (a : R → K → ℝ) (k l : K) : ℝ :=
  ∑ r, if (0 < a r k ↔ 0 < a r l) then 0 else minAct (a r)

/-- `σ`, the minimum of `sep a k l` over the pairs `k ≠ l`. -/
noncomputable def sig (a : R → K → ℝ) : ℝ := ⨅ p : {p : K × K // p.1 ≠ p.2}, sep a p.1.1 p.1.2

theorem minAct_nonneg (v : K → ℝ) : 0 ≤ minAct v := Real.iInf_nonneg fun j => j.2.le

theorem minAct_le (v : K → ℝ) {j : K} (h : 0 < v j) : minAct v ≤ v j :=
  ciInf_le (Set.finite_range fun j : {j // 0 < v j} => v j).bddBelow ⟨j, h⟩

theorem sig_le (a : R → K → ℝ) {k l : K} (h : k ≠ l) : sig a ≤ sep a k l :=
  ciInf_le (Set.finite_range fun p : {p : K × K // p.1 ≠ p.2} => sep a p.1.1 p.1.2).bddBelow ⟨(k, l), h⟩

theorem sep_nonneg (a : R → K → ℝ) (k l : K) : 0 ≤ sep a k l :=
  sum_nonneg fun r _ => by split_ifs; exacts [le_rfl, minAct_nonneg _]

open Classical in
/-- The mass of `u²` on the active latents. -/
noncomputable def mass (v u : K → ℝ) : ℝ := ∑ k, if 0 < v k then u k ^ 2 else 0

theorem mass_nonneg (v u : K → ℝ) : 0 ≤ mass v u := sum_nonneg fun k _ => by split_ifs <;> positivity

theorem mass_le (v u : K → ℝ) (hu : ∑ k, u k ^ 2 = 1) : mass v u ≤ 1 := by
  rw [← hu]
  exact sum_le_sum fun k _ => by split_ifs; exacts [le_rfl, sq_nonneg _]

theorem le_mass (v u : K → ℝ) {k : K} (hk : 0 < v k) : u k ^ 2 ≤ mass v u := by
  classical
  have h := single_le_sum (s := univ) (f := fun k => if 0 < v k then u k ^ 2 else 0)
    (fun k _ => by split_ifs <;> positivity) (mem_univ k)
  simp only [if_pos hk] at h
  exact h

theorem mass_add_le (v u : K → ℝ) (hu : ∑ k, u k ^ 2 = 1) {k : K} (hk : ¬ 0 < v k) : mass v u + u k ^ 2 ≤ 1 := by
  classical
  have e : u k ^ 2 = ∑ j, if j = k then u j ^ 2 else 0 := by simp
  rw [← hu, mass, e, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j = k
  · rw [if_neg (by rw [hj]; exact hk), if_pos hj, zero_add]
  · rw [if_neg hj, add_zero]
    split_ifs
    exacts [le_rfl, sq_nonneg _]

/-- The excess of one term of the criterion: `δ ≥ q^(1/2) (1 - q^(1/2)) min a`. -/
theorem excess_ge (v u : K → ℝ) (hv : ∀ k, 0 ≤ v k) (hu : ∑ k, u k ^ 2 = 1) :
    √(mass v u) * (1 - √(mass v u)) * minAct v ≤ √(∑ k, u k ^ 2 * v k ^ 2) - ∑ k, u k ^ 2 * v k := by
  classical
  have hq0 := mass_nonneg v u
  have hq1 : √(mass v u) ≤ 1 := Real.sqrt_le_one.2 (mass_le v u hu)
  have hS : 0 ≤ ∑ k, u k ^ 2 * v k ^ 2 := sum_nonneg fun k _ => by positivity
  have h1 : ∑ k, u k ^ 2 * v k ≤ √(mass v u) * √(∑ k, u k ^ 2 * v k ^ 2) := by
    rw [← Real.sqrt_mul hq0]
    refine Real.le_sqrt_of_sq_le ?_
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun k => if 0 < v k then u k else 0) fun k => u k * v k
    have e1 : ∀ k, (if 0 < v k then u k else 0) * (u k * v k) = u k ^ 2 * v k := fun k => by
      split_ifs with h
      · ring
      · rw [le_antisymm (not_lt.1 h) (hv k)]; ring
    have e2 : ∀ k, (if 0 < v k then u k else 0) ^ 2 = if 0 < v k then u k ^ 2 else 0 := fun k => by
      split_ifs <;> ring
    simp_rw [e1, e2, mul_pow] at hc
    exact hc
  have h2 : √(mass v u) * minAct v ≤ √(∑ k, u k ^ 2 * v k ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hq0, mass, sum_mul]
    refine sum_le_sum fun k _ => ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (minAct_nonneg v) (minAct_le v h) 2) (sq_nonneg _)
    · rw [zero_mul]; positivity
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hq1)
  nlinarith

/-- If less than half of the mass is on active latents, `δ ≥ 0.2928 q^(1/2) min a`. -/
theorem excess_ge_half (v u : K → ℝ) (hv : ∀ k, 0 ≤ v k) (hu : ∑ k, u k ^ 2 = 1) (hq : mass v u ≤ 1 / 2) :
    0.2928 * √(mass v u) * minAct v ≤ √(∑ k, u k ^ 2 * v k ^ 2) - ∑ k, u k ^ 2 * v k := by
  refine le_trans ?_ (excess_ge v u hv hu)
  have h1 : √(mass v u) ≤ 0.7072 := Real.sqrt_le_iff.2 ⟨by norm_num, hq.trans (by norm_num)⟩
  have h2 := mul_nonneg (mul_nonneg (Real.sqrt_nonneg (mass v u)) (sub_nonneg.2 h1)) (minAct_nonneg v)
  nlinarith

open Classical in
/-- `2 q (1 - q)` is the sum of `u_k² u_l²` over the ordered pairs separated by the row. -/
theorem mass_pairs (v u : K → ℝ) (hu : ∑ k, u k ^ 2 = 1) :
    2 * (mass v u * (1 - mass v u)) = ∑ k, ∑ l, if (0 < v k ↔ 0 < v l) then 0 else u k ^ 2 * u l ^ 2 := by
  have h1 : 1 - mass v u = ∑ k, if 0 < v k then 0 else u k ^ 2 := by
    rw [← hu, mass, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by split_ifs <;> ring
  have h2 : mass v u * (1 - mass v u) = ∑ k, ∑ l, (if 0 < v k then u k ^ 2 else 0) * if 0 < v l then 0 else u l ^ 2 := by
    rw [h1, mass, sum_mul_sum]
  have h3 : mass v u * (1 - mass v u) = ∑ k, ∑ l, (if 0 < v k then 0 else u k ^ 2) * if 0 < v l then u l ^ 2 else 0 := by
    rw [mul_comm, h1, mass, sum_mul_sum]
  rw [two_mul]
  nth_rewrite 1 [h2]
  rw [h3, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases hk : 0 < v k <;> by_cases hl : 0 < v l <;> simp [hk, hl]

variable [DecidableEq K] {U : Matrix K K ℝ} {a : R → K → ℝ}

/-- Quadratic growth, for every single column. -/
theorem growth_quad (hU : U ∈ orthogonalGroup K ℝ) (ha : ∀ r k, 0 ≤ a r k) (i : K) :
    sig a / 4 * (1 - ∑ k, (U k i ^ 2) ^ 2) ≤ F0 a U - ∑ r, ∑ i, a r i := by
  classical
  have hu := col_sq hU i
  have hn : ∀ r i, 0 ≤ √(∑ k, U k i ^ 2 * a r k ^ 2) - ∑ k, U k i ^ 2 * a r k :=
    fun r i => sub_nonneg.2 (jens_le _ _ (col_sq hU i))
  rw [F0_sub hU]
  have h1 : ∀ r, 1 / 4 * (minAct (a r) * ∑ k, ∑ l, if (0 < a r k ↔ 0 < a r l) then 0 else U k i ^ 2 * U l i ^ 2)
      ≤ ∑ i, (√(∑ k, U k i ^ 2 * a r k ^ 2) - ∑ k, U k i ^ 2 * a r k) := by
    intro r
    refine le_trans ?_ (single_le_sum (fun i _ => hn r i) (mem_univ i))
    refine le_trans ?_ (excess_ge (a r) (fun k => U k i) (ha r) hu)
    rw [← mass_pairs (a r) (fun k => U k i) hu]
    set q := mass (a r) fun k => U k i with hq
    have hq0 : 0 ≤ q := mass_nonneg _ _
    have ht1 : √q ≤ 1 := Real.sqrt_le_one.2 (mass_le _ _ hu)
    have ht0 := Real.sqrt_nonneg q
    have hq2 : q = √q ^ 2 := (Real.sq_sqrt hq0).symm
    have h5 : 1 / 2 * (q * (1 - q)) ≤ √q * (1 - √q) := by
      have : √q * (1 - √q) - 1 / 2 * (√q ^ 2 * (1 - √q ^ 2))
          = √q * (1 - √q) * (1 - 1 / 2 * (√q * (1 + √q))) := by ring
      have h6 : 0 ≤ √q * (1 - √q) * (1 - 1 / 2 * (√q * (1 + √q))) :=
        mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (by nlinarith)
      nth_rewrite 1 [hq2]
      nth_rewrite 2 [hq2]
      linarith
    have := mul_le_mul_of_nonneg_right h5 (minAct_nonneg (a r))
    linarith
  refine le_trans ?_ (sum_le_sum fun r _ => h1 r)
  have h2 : ∑ r, 1 / 4 * (minAct (a r) * ∑ k, ∑ l, if (0 < a r k ↔ 0 < a r l) then 0 else U k i ^ 2 * U l i ^ 2)
      = 1 / 4 * ∑ k, ∑ l, U k i ^ 2 * U l i ^ 2 * sep a k l := by
    rw [← mul_sum]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sep, mul_sum]
    exact sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [h2]
  have h3 : sig a * (1 - ∑ k, (U k i ^ 2) ^ 2) ≤ ∑ k, ∑ l, U k i ^ 2 * U l i ^ 2 * sep a k l := by
    have e : sig a * (1 - ∑ k, (U k i ^ 2) ^ 2)
        = ∑ k, ∑ l, (U k i ^ 2 * U l i ^ 2 * sig a - if k = l then U k i ^ 2 * U l i ^ 2 * sig a else 0) := by
      simp_rw [sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← sum_mul, ← mul_sum, hu]
      rw [show ∑ k, U k i ^ 2 * U k i ^ 2 = ∑ k, (U k i ^ 2) ^ 2 from sum_congr rfl fun k _ => by ring]
      simp_rw [mul_one, hu]
      ring
    rw [e]
    refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    split_ifs with hkl
    · rw [sub_self]; exact mul_nonneg (by positivity) (sep_nonneg a k l)
    · rw [sub_zero]; exact mul_le_mul_of_nonneg_left (sig_le a hkl) (by positivity)
  linarith

/-- If the excess is below `σ/8`, every column has an entry with square above 1/2, in different rows. -/
theorem dominant (hU : U ∈ orthogonalGroup K ℝ) (ha : ∀ r k, 0 ≤ a r k)
    (hX : F0 a U - ∑ r, ∑ i, a r i < sig a / 8) : ∃ σ : Equiv.Perm K, ∀ i, 1 / 2 < U (σ i) i ^ 2 := by
  have hX0 := F0_ge hU a
  have hs : 0 < sig a := by linarith
  have h1 : ∀ i, ∃ k, 1 / 2 < U k i ^ 2 := by
    intro i
    by_contra hn
    push Not at hn
    have h2 := growth_quad hU ha i
    have h3 : ∑ k, (U k i ^ 2) ^ 2 ≤ 1 / 2 := by
      calc ∑ k, (U k i ^ 2) ^ 2 ≤ ∑ k, 1 / 2 * U k i ^ 2 := sum_le_sum fun k _ => by
            rw [sq (U k i ^ 2)]; exact mul_le_mul_of_nonneg_right (hn k) (sq_nonneg _)
        _ = 1 / 2 := by rw [← mul_sum, col_sq hU, mul_one]
    nlinarith
  choose f hf using h1
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ {i, j}) (f := fun m => U (f i) m ^ 2)
      fun m _ _ => sq_nonneg _
    rw [sum_pair hne, row_sq hU] at h2
    have h3 := hf i
    have h4 := hf j
    rw [← hij] at h4
    linarith
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

/-- Linear growth: the excess is at least `0.2928 σ |U_li|` for every entry outside the dominant ones. -/
theorem growth_lin (hU : U ∈ orthogonalGroup K ℝ) (ha : ∀ r k, 0 ≤ a r k) (σ : Equiv.Perm K)
    (hσ : ∀ i, 1 / 2 < U (σ i) i ^ 2) {l i : K} (hl : l ≠ σ i) :
    0.2928 * |U l i| * sig a ≤ F0 a U - ∑ r, ∑ i, a r i := by
  classical
  have hn : ∀ r i, 0 ≤ √(∑ k, U k i ^ 2 * a r k ^ 2) - ∑ k, U k i ^ 2 * a r k :=
    fun r i => sub_nonneg.2 (jens_le _ _ (col_sq hU i))
  -- a column whose dominant latent is not active has mass at most 1/2
  have hhalf : ∀ r j, ¬ 0 < a r (σ j) → mass (a r) (fun k => U k j) ≤ 1 / 2 := fun r j hj => by
    have h1 := mass_add_le (a r) (fun k => U k j) (col_sq hU j) hj
    have h2 := hσ j
    linarith
  have hrow : ∀ r, (0.2928 * |U l i| * if (0 < a r l ↔ 0 < a r (σ i)) then 0 else minAct (a r))
      ≤ ∑ j, (√(∑ k, U k j ^ 2 * a r k ^ 2) - ∑ k, U k j ^ 2 * a r k) := by
    intro r
    have hm := minAct_nonneg (a r)
    split_ifs with hs
    · rw [mul_zero]; exact sum_nonneg fun j _ => hn r j
    · by_cases h1 : 0 < a r l
      · have h2 : ¬ 0 < a r (σ i) := fun h2 => hs ⟨fun _ => h2, fun _ => h1⟩
        refine le_trans ?_ (single_le_sum (fun j _ => hn r j) (mem_univ i))
        refine le_trans ?_ (excess_ge_half (a r) (fun k => U k i) (ha r) (col_sq hU i) (hhalf r i h2))
        have h3 : |U l i| ≤ √(mass (a r) fun k => U k i) := Real.abs_le_sqrt (le_mass (a r) (fun k => U k i) h1)
        gcongr
      · have h2 : 0 < a r (σ i) := by
          by_contra h2
          exact hs ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        set y : K → ℝ := fun j => if 0 < a r (σ j) then 0 else √(mass (a r) fun k => U k j) with hy
        have hy0 : ∀ j, 0 ≤ y j := fun j => by
          simp only [hy]; split_ifs; exacts [le_rfl, Real.sqrt_nonneg _]
        have h3 : ∀ j, 0.2928 * y j * minAct (a r) ≤ √(∑ k, U k j ^ 2 * a r k ^ 2) - ∑ k, U k j ^ 2 * a r k := by
          intro j
          simp only [hy]
          split_ifs with hj
          · rw [mul_zero, zero_mul]; exact hn r j
          · exact excess_ge_half (a r) (fun k => U k j) (ha r) (col_sq hU j) (hhalf r j hj)
        have h4 : ∑ j, mass (a r) (fun k => U k j) = ∑ j, if 0 < a r (σ j) then (1 : ℝ) else 0 := by
          rw [Equiv.sum_comp σ fun k => if 0 < a r k then (1 : ℝ) else 0]
          unfold mass
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          split_ifs
          · exact row_sq hU k
          · simp
        have h5 : ∑ j, y j ^ 2 = ∑ j, if 0 < a r (σ j) then 1 - mass (a r) (fun k => U k j) else 0 := by
          have e : ∀ j, y j ^ 2 = (mass (a r) (fun k => U k j) - if 0 < a r (σ j) then (1 : ℝ) else 0)
              + if 0 < a r (σ j) then 1 - mass (a r) (fun k => U k j) else 0 := fun j => by
            by_cases hj : 0 < a r (σ j)
            · simp only [hy, if_pos hj]; ring
            · simp only [hy, if_neg hj]
              rw [Real.sq_sqrt (mass_nonneg _ _)]; ring
          rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_sub_distrib, h4, sub_self, zero_add]
        have h6 : U l i ^ 2 ≤ ∑ j, y j ^ 2 := by
          rw [h5]
          refine le_trans ?_ (single_le_sum (fun j _ => ?_) (mem_univ i))
          · rw [if_pos h2]
            linarith [mass_add_le (a r) (fun k => U k i) (col_sq hU i) h1]
          · split_ifs
            exacts [sub_nonneg.2 (mass_le _ _ (col_sq hU j)), le_rfl]
        have h7 : |U l i| ≤ ∑ j, y j :=
          abs_le_of_sq_le_sq (h6.trans (sum_sq_le_sq_sum_of_nonneg fun j _ => hy0 j)) (sum_nonneg fun j _ => hy0 j)
        refine le_trans ?_ (sum_le_sum fun j _ => h3 j)
        rw [← sum_mul, ← mul_sum]
        gcongr
  rw [F0_sub hU]
  refine le_trans ?_ (sum_le_sum fun r _ => hrow r)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sig_le a hl) (by positivity)

end LatentRotation
