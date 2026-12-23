import PatternClustering.Good
import PatternClustering.Hits
import PatternClustering.Scales

/-!
# Few indices are bad

The values `c0 + ∑ v ∈ F, g v` over all sets `F` of `N` neurons have only `O(N log N)` scales. So for a random
order of the inputs few indices are bad for a neuron.
-/

namespace PatternClustering

open Finset

/-- A finite set of positive numbers is covered, up to the factor `2`, by elements that halve in every step. -/
theorem exists_cover : ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) → ∃ (r : ℕ) (v : ℕ → ℝ), (∀ q < r, v q ∈ A) ∧
    (∀ q, q + 1 < r → 2 * v (q + 1) ≤ v q) ∧ ∀ a ∈ A, ∃ q < r, a ≤ v q ∧ v q < 2 * a := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun _ => 0, by simp, by simp, by simp⟩
    · have hM := max'_mem A hne
      have hle : ∀ a ∈ A, a ≤ A.max' hne := fun a ha => le_max' A a ha
      generalize A.max' hne = M at hM hle
      have hB : A.filter (fun a => 2 * a ≤ M) ⊂ A := by
        refine ⟨filter_subset _ _, fun h => ?_⟩
        have h1 := (mem_filter.1 (h hM)).2
        linarith [hA M hM]
      obtain ⟨r, v, h1, h2, h3⟩ := ih _ hB fun a ha => hA a (mem_filter.1 ha).1
      refine ⟨r + 1, fun q => Nat.casesOn q M v, ?_, ?_, ?_⟩
      · rintro (_ | q) hq
        · exact hM
        · exact (mem_filter.1 (h1 q (by omega))).1
      · rintro (_ | q) hq
        · exact (mem_filter.1 (h1 0 (by omega))).2
        · exact h2 q (by omega)
      · intro a ha
        by_cases h4 : 2 * a ≤ M
        · obtain ⟨q, hq, h5⟩ := h3 a (mem_filter.2 ⟨ha, h4⟩)
          exact ⟨q + 1, by omega, h5⟩
        · exact ⟨0, by omega, hle a ha, not_le.1 h4⟩

/-- The sums `c + ∑ v ∈ F, g v` that halve in every step are few. -/
theorem two_pow_le_of_sums {N r : ℕ} (c : ℝ) (g : Fin N → ℝ) (v : ℕ → ℝ)
    (hF : ∀ q < r, ∃ F : Finset (Fin N), v q = c + ∑ u ∈ F, g u) (hv : ∀ q < r, 0 < v q)
    (hh : ∀ q, q + 1 < r → 2 * v (q + 1) ≤ v q) : 2 ^ r ≤ (2 * r + 1) ^ (N + 1) := by
  classical
  have h1 : ∀ q, ∃ F : Finset (Fin N), q < r → v q = c + ∑ u ∈ F, g u := by
    intro q
    by_cases hq : q < r
    · obtain ⟨F, h⟩ := hF q hq
      exact ⟨F, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hq⟩
  choose F hF' using h1
  let z : Fin (N + 1) → ℝ := Fin.cons c g
  let y : ℕ → Fin (N + 1) → ℤ := fun q => Fin.cons 1 (fun u => if u ∈ F q then 1 else 0)
  have key : ∀ q < r, ∑ i, (y q i : ℝ) * z i = v q := by
    intro q hq
    rw [hF' q hq, Fin.sum_univ_succ]
    simp only [y, z, Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul]
    congr 1
    rw [← sum_filter_add_sum_filter_not univ (fun u => u ∈ F q)]
    rw [sum_congr rfl (g := g) (fun u hu => by rw [if_pos (mem_filter.1 hu).2]; simp),
      sum_eq_zero (s := univ.filter fun u => ¬ u ∈ F q) (fun u hu => by rw [if_neg (mem_filter.1 hu).2]; simp),
      add_zero]
    exact sum_congr (by ext u; simp) fun _ _ => rfl
  refine two_pow_le z y ?_ (fun q hq => by rw [key q hq]; exact hv q hq) (fun q hq => ?_)
  · intro q i
    refine Fin.cases ?_ (fun u => ?_) i
    · simp [y]
    · simp only [y, Fin.cons_succ]
      split_ifs <;> simp
  · rw [key q (by omega), key (q + 1) hq]
    exact hh q hq

/-- `2 ^ r ≤ (2 r + 1) ^ d` gives `r = O(d log d)`. -/
theorem lt_of_two_pow_le {d r : ℕ} (hd : 0 < d) (h : 2 ^ r ≤ (2 * r + 1) ^ d) :
    r < 2 * d * (Nat.log 2 d + 3) := by
  set L := Nat.log 2 d + 3 with hL
  have hk : 2 ^ (r / d) ≤ 2 * r + 1 := by
    have h1 : (2 ^ (r / d)) ^ d ≤ (2 * r + 1) ^ d := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self r d)).trans h
    exact le_of_not_gt fun h2 => absurd h1 (not_le.2 (Nat.pow_lt_pow_left h2 hd.ne'))
  have hr : r < d * (r / d + 1) := Nat.lt_mul_div_succ r hd
  have hdL : 4 * d ≤ 2 ^ L := by
    have h3 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) d
    have e : 2 ^ L = 4 * 2 ^ (Nat.log 2 d + 1) := by rw [hL]; ring
    rw [Nat.succ_eq_add_one] at h3
    omega
  have hgrow : ∀ j, 2 * d * (2 * L + j + 1) ≤ 2 ^ (2 * L + j) := by
    intro j
    induction j with
    | zero =>
      have h4 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
      calc 2 * d * (2 * L + 0 + 1) ≤ 4 * d * (L + 1) := by nlinarith
        _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hdL h4
        _ = 2 ^ (2 * L + 0) := by rw [← pow_add]; congr 1; omega
    | succ j ih =>
      calc 2 * d * (2 * L + (j + 1) + 1) ≤ 2 * (2 * d * (2 * L + j + 1)) := by nlinarith
        _ ≤ 2 * 2 ^ (2 * L + j) := by omega
        _ = 2 ^ (2 * L + (j + 1)) := by rw [← add_assoc, pow_succ]; ring
  have hlt : r / d < 2 * L := by
    by_contra hge
    have h5 := hgrow (r / d - 2 * L)
    have e : 2 * L + (r / d - 2 * L) = r / d := by omega
    rw [e] at h5
    have h6 : 2 * d * (r / d + 1) = 2 * (d * (r / d + 1)) := by ring
    omega
  calc r < d * (r / d + 1) := hr
    _ ≤ d * (2 * L) := Nat.mul_le_mul_left d hlt
    _ = 2 * d * L := by ring

theorem hit_of_mem {γ θ W W' : ℝ} (hθ : 0 < θ) {J : ℕ} (hJ : 0 < J) (h4 : 4 * γ ≤ θ * 2 ^ J) (hW : W ≤ W')
    (h1 : W < 4 * γ) (h2 : θ < W') : ∃ j < J, W < 2 * (θ * 2 ^ j) ∧ θ * 2 ^ j ≤ W' := by
  classical
  let P : ℕ → Prop := fun j => θ * 2 ^ j ≤ W'
  have h0 : P 0 := by simp only [P, pow_zero, mul_one]; exact h2.le
  have hs := Nat.findGreatest_spec (P := P) (Nat.zero_le (J - 1)) h0
  have hl := Nat.findGreatest_le (P := P) (J - 1)
  have hg : ∀ k, Nat.findGreatest P (J - 1) < k → k ≤ J - 1 → ¬ P k := fun k a b => Nat.findGreatest_is_greatest a b
  generalize Nat.findGreatest P (J - 1) = j at hs hl hg
  refine ⟨j, by omega, ?_, hs⟩
  have e : 2 * (θ * 2 ^ j) = θ * 2 ^ (j + 1) := by rw [pow_succ]; ring
  rw [e]
  by_cases hj : j + 1 ≤ J - 1
  · exact hW.trans_lt (not_le.1 (hg (j + 1) (by omega) hj))
  · have : j + 1 = J := by omega
    rw [this]
    exact h1.trans_le h4

/-- A bad index hits one of the scales `θ 2 ^ j` or one of the scales of the covering sequence `v`. -/
theorem hit_of_bad {S : Set ℝ} {γ θ W W' : ℝ} (hθ : 0 < θ) {J : ℕ} (hJ : 0 < J) (h4 : 4 * γ ≤ θ * 2 ^ J)
    (hW : W ≤ W') {r : ℕ} {v : ℕ → ℝ} (hv : ∀ c ∈ S, 4 * γ < c + γ → ∃ q < r, c + γ ≤ v q ∧ v q < 2 * (c + γ))
    (h : ¬ Good S γ θ W W') :
    (∃ j < J, W < 2 * (θ * 2 ^ j) ∧ θ * 2 ^ j ≤ W') ∨
      ∃ q < r, (W < 2 * (v q / 2) ∧ v q / 2 ≤ W') ∨ (W < 2 * (v q / 4) ∧ v q / 4 ≤ W') := by
  rcases hits_of_not_good h with ⟨h1, h2⟩ | ⟨c, hc, h1, h2, h3⟩
  · exact Or.inl (hit_of_mem hθ hJ h4 hW h1 h2)
  · obtain ⟨q, hq, h5, h6⟩ := hv c hc h1
    refine Or.inr ⟨q, hq, ?_⟩
    by_cases h7 : v q / 2 ≤ W'
    · exact Or.inl ⟨by linarith, h7⟩
    · exact Or.inr ⟨by linarith [not_le.1 h7], by linarith⟩

theorem wt_mono {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (σ : Equiv.Perm (Fin N)) {a b : ℕ} (hab : a ≤ b) :
    wt w σ a ≤ wt w σ b := by
  unfold wt
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · exact hw _
  · exact le_rfl

open Classical in
/-- Averaged over the orders of the inputs, at most `8 / 3 * (J + 2 r)` indices are bad for a neuron. -/
theorem sum_bad_le {M : ℕ} {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i) {S : Set ℝ} {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ)
    {J : ℕ} (hJ : 0 < J) (h4 : 4 * γ ≤ θ * 2 ^ J) {r : ℕ} {v : ℕ → ℝ} (hpos : ∀ q < r, 0 < v q)
    (hv : ∀ c ∈ S, 4 * γ < c + γ → ∃ q < r, c + γ ≤ v q ∧ v q < 2 * (c + γ)) {m : ℕ} (hm : 4 ^ m ≤ M) :
    ∑ σ : Equiv.Perm (Fin M), ∑ i ∈ range m,
      (if Good S γ θ (wt w σ (4 ^ i)) (wt w σ (4 ^ (i + 1))) then (0 : ℝ) else 1) ≤
      (J + 2 * r) * (8 / 3 * (M.factorial : ℝ)) := by
  have h1 : ∀ σ : Equiv.Perm (Fin M), ∀ i ∈ range m,
      (if Good S γ θ (wt w σ (4 ^ i)) (wt w σ (4 ^ (i + 1))) then (0 : ℝ) else 1) ≤
        ∑ j ∈ range J, (if Hit w (θ * 2 ^ j) σ i then (1 : ℝ) else 0) +
          ∑ q ∈ range r, ((if Hit w (v q / 2) σ i then (1 : ℝ) else 0) + if Hit w (v q / 4) σ i then (1 : ℝ) else 0) := by
    intro σ i _
    have p1 : ∀ D : ℝ, (0 : ℝ) ≤ if Hit w D σ i then (1 : ℝ) else 0 := fun D => by split_ifs <;> norm_num
    have p2 : 0 ≤ ∑ j ∈ range J, (if Hit w (θ * 2 ^ j) σ i then (1 : ℝ) else 0) := sum_nonneg fun j _ => p1 _
    have p3 : 0 ≤ ∑ q ∈ range r, ((if Hit w (v q / 2) σ i then (1 : ℝ) else 0) +
        if Hit w (v q / 4) σ i then (1 : ℝ) else 0) := sum_nonneg fun q _ => add_nonneg (p1 _) (p1 _)
    by_cases hG : Good S γ θ (wt w σ (4 ^ i)) (wt w σ (4 ^ (i + 1)))
    · rw [if_pos hG]; exact add_nonneg p2 p3
    · rw [if_neg hG]
      have hW : wt w σ (4 ^ i) ≤ wt w σ (4 ^ (i + 1)) :=
        wt_mono hw σ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ i))
      rcases hit_of_bad hθ hJ h4 hW hv hG with ⟨j, hj, hh⟩ | ⟨q, hq, hh⟩
      · have h5 := single_le_sum (f := fun j => if Hit w (θ * 2 ^ j) σ i then (1 : ℝ) else 0)
          (fun j _ => p1 _) (mem_range.2 hj)
        have h6 : (if Hit w (θ * 2 ^ j) σ i then (1 : ℝ) else 0) = 1 := if_pos hh
        simp only [h6] at h5
        linarith
      · have h5 := single_le_sum (f := fun q => (if Hit w (v q / 2) σ i then (1 : ℝ) else 0) +
            if Hit w (v q / 4) σ i then (1 : ℝ) else 0) (fun q _ => add_nonneg (p1 _) (p1 _)) (mem_range.2 hq)
        rcases hh with hh | hh
        · have h6 : (if Hit w (v q / 2) σ i then (1 : ℝ) else 0) = 1 := if_pos hh
          simp only [h6] at h5
          linarith [p1 (v q / 4)]
        · have h6 : (if Hit w (v q / 4) σ i then (1 : ℝ) else 0) = 1 := if_pos hh
          simp only [h6] at h5
          linarith [p1 (v q / 2)]
  have h2 : ∀ σ : Equiv.Perm (Fin M), ∑ i ∈ range m,
      (if Good S γ θ (wt w σ (4 ^ i)) (wt w σ (4 ^ (i + 1))) then (0 : ℝ) else 1) ≤
        ∑ j ∈ range J, hits w (θ * 2 ^ j) m σ + ∑ q ∈ range r, (hits w (v q / 2) m σ + hits w (v q / 4) m σ) := by
    intro σ
    refine (sum_le_sum (h1 σ)).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_add_distrib
  refine (sum_le_sum fun σ _ => h2 σ).trans ?_
  rw [sum_add_distrib, sum_comm, sum_comm (t := range r)]
  have h5 : ∑ j ∈ range J, ∑ σ : Equiv.Perm (Fin M), hits w (θ * 2 ^ j) m σ ≤
      ∑ _j ∈ range J, 8 / 3 * (M.factorial : ℝ) :=
    sum_le_sum fun j _ => sum_hits_le hw (by positivity) hm
  have h6 : ∑ q ∈ range r, ∑ σ : Equiv.Perm (Fin M), (hits w (v q / 2) m σ + hits w (v q / 4) m σ) ≤
      ∑ _q ∈ range r, 2 * (8 / 3 * (M.factorial : ℝ)) := by
    refine sum_le_sum fun q hq => ?_
    have h7 := hpos q (mem_range.1 hq)
    rw [sum_add_distrib, two_mul]
    exact add_le_add (sum_hits_le hw (by positivity) hm) (sum_hits_le hw (by positivity) hm)
  rw [sum_const, card_range, nsmul_eq_mul] at h5 h6
  linarith

end PatternClustering
