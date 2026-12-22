import WhiteboxPAC.Chain
import WhiteboxPAC.GroverTrial

/-!
# The closure learner with randomized amplitude amplification (Theorem 1, finite domain)

The learner keeps a set `S` of positive points and the hypothesis `cl S`. A *trial* with budget `B` runs amplitude
amplification on the marked part `c \ cl S` of the example state for a number of iterations drawn uniformly from
`{0, ..., B - 1}`. Cost model of a trial, by [4, Lemma 2] and the analysis of amplitude amplification: it makes `2B`
oracle calls, it succeeds with probability `trialProb B θ` where `sin²θ = D(c \ cl S)`, and on success it returns a
point `x` of `c \ cl S` with probability `D(x)/D(c \ cl S)`.

A run tries budgets `2^i` for `i = 0, 1, ...`, six trials per level, restarts at level `0` after every new point,
and stops when the virtual time `Σ B²` would pass `m` or the number of calls would pass `cap`.

* `Ex φ σ` is the expected value of `φ` at the stopping state of a run started at `σ`.
* `calls_le`: every reachable state of a run has made at most `cap` oracle calls.
* `fail_le`: the probability that a run stops with error at least `ε` is at most `Ψ/m + Γ/cap` for explicit
  potentials built from the chain functional of `Chain.lean`.
* `closure_learner`: `L` consecutive runs (each starting from the points of the previous one) with
  `m ≥ 2280 d/ε` and `cap ≥ 50400 d/√ε` end with error at least `ε` with probability at most `10^{-L}`.
-/

namespace WhiteboxRun

open WhiteboxPAC WhiteboxChain GroverTrial Finset

variable {X : Type} [Fintype X] [DecidableEq X] (C : Set (Set X)) (c : Set X) (D : X → ℝ)

/-- The function `√e` on `[ε, ∞)`. -/
noncomputable def gq (ε : ℝ) (e : ℝ) : ℝ := if ε ≤ e then √e else 0

theorem gq_nonneg (ε e : ℝ) : 0 ≤ gq ε e := by unfold gq; split_ifs <;> simp [Real.sqrt_nonneg]

theorem ind_nonneg (s e : ℝ) : 0 ≤ ind s e := by unfold ind; split_ifs <;> norm_num

/-! ### Algebra of the chain functional -/

section ChainAlgebra

variable {C c D}

theorem err_le_one (hD : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1) (S : Finset X) : err C c D S ≤ 1 := by
  rw [← hD1]; unfold err
  exact Finset.sum_le_sum fun x _ => by split_ifs <;> simp [hD x]

theorem Ch_mono (hD : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1) {g g' : ℝ → ℝ}
    (hg : ∀ e, 0 < e → e ≤ 1 → g e ≤ g' e) (S : Finset X) : Ch C c D g S ≤ Ch C c D g' S := by
  classical
  induction h : μ C S using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    rw [Ch_eq g S, Ch_eq g' S]
    split_ifs with he
    · apply div_le_div_of_nonneg_right _ he.le
      apply add_le_add (hg _ he (err_le_one hD hD1 S))
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hx
      · exact mul_le_mul_of_nonneg_left (ih _ (h ▸ μ_lt C hx.2) _ rfl) (hD x)
      · exact le_rfl
    · exact le_rfl

theorem Ch_add (g g' : ℝ → ℝ) (S : Finset X) :
    Ch C c D (fun e => g e + g' e) S = Ch C c D g S + Ch C c D g' S := by
  classical
  induction h : μ C S using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    rw [Ch_eq (fun e => g e + g' e) S, Ch_eq g S, Ch_eq g' S]
    split_ifs with he
    · rw [← add_div]; congr 1
      rw [add_add_add_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rw [ih _ (h ▸ μ_lt C hx.2) _ rfl]; ring
      · simp
    · simp

theorem Ch_smul (a : ℝ) (g : ℝ → ℝ) (S : Finset X) :
    Ch C c D (fun e => a * g e) S = a * Ch C c D g S := by
  classical
  induction h : μ C S using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    rw [Ch_eq (fun e => a * g e) S, Ch_eq g S]
    split_ifs with he
    · rw [mul_div_assoc', mul_add, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rw [ih _ (h ▸ μ_lt C hx.2) _ rfl]; ring
      · simp
    · simp

theorem Ch_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (S : Finset X) :
    Ch C c D (fun e => ∑ j ∈ s, g j e) S = ∑ j ∈ s, Ch C c D (g j) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ch_smul (C := C) (c := c) (D := D) 0 (fun _ => 0) S
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [Ch_add, ih]

/-- The dyadic bound: the chain value of `√e` on `[ε, ∞)`, which bounds the expected cost of all hypotheses of
error at least `ε`, is at most `60 d/√ε`. -/
theorem chain_sqrt (hC : ∀ F ⊆ C, F.Nonempty → ⋂₀ F ∈ C) (hc : c ∈ C) (hD : ∀ x, 0 ≤ D x)
    (hD1 : ∑ x, D x = 1) {d : ℕ} (hd : 1 ≤ d)
    (hVC : ∀ S : Finset X, (∀ T ⊆ (S : Set X), ∃ h ∈ C, h ∩ S = T) → S.card ≤ d)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (S : Finset X) (hS : (S : Set X) ⊆ c) :
    Ch C c D (gq ε) S ≤ 60 * d / √ε := by
  classical
  set t : ℝ := √2 with ht
  have ht2 : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have ht75 : 7 / 5 ≤ t := by nlinarith
  have hex : ∃ J : ℕ, 1 / ε ≤ 2 ^ J := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 2)
    exact ⟨J, hJ.le⟩
  set J := Nat.find hex with hJdef
  have hJ : 1 / ε ≤ 2 ^ J := Nat.find_spec hex
  have hJ2 : (2 : ℝ) ^ J ≤ 2 / ε := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · rw [h0, pow_zero, le_div_iff₀ hε]; linarith
    · have hmin := Nat.find_min hex (Nat.sub_lt h0 one_pos)
      have hlt : (2 : ℝ) ^ (J - 1) < 1 / ε := lt_of_not_ge hmin
      have h' : (2 : ℝ) ^ J = 2 * 2 ^ (J - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [h', le_div_iff₀ hε]
      rw [lt_div_iff₀ hε] at hlt
      linarith
  have hpt : ∀ e, 0 < e → e ≤ 1 →
      gq ε e ≤ ∑ j ∈ range (J + 1), (t ^ j)⁻¹ * ind (1 / 2 ^ (j + 1)) e := by
    intro e he he1
    have hnn : ∀ j ∈ range (J + 1), 0 ≤ (t ^ j)⁻¹ * ind (1 / 2 ^ (j + 1)) e :=
      fun j _ => mul_nonneg (by positivity) (ind_nonneg _ _)
    unfold gq
    split_ifs with hεe
    · have hex' : ∃ j : ℕ, 1 / 2 ^ (j + 1) < e := by
        obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / e) (by norm_num : (1 : ℝ) < 2)
        refine ⟨j, ?_⟩
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ he] at hj
        have : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
        nlinarith
      set j0 := Nat.find hex' with hj0
      have hj0s : 1 / 2 ^ (j0 + 1) < e := Nat.find_spec hex'
      have hj0u : e ≤ 1 / 2 ^ j0 := by
        rcases Nat.eq_zero_or_pos j0 with h0 | h0
        · rw [h0]; simpa using he1
        · have hmin := Nat.find_min hex' (Nat.sub_lt h0 one_pos)
          have := le_of_not_gt hmin
          rw [show Nat.find hex' - 1 + 1 = Nat.find hex' from Nat.sub_add_cancel h0] at this
          exact this
      have hj0J : j0 ∈ range (J + 1) := by
        rw [mem_range, Nat.lt_succ_iff]
        by_contra hlt
        push_neg at hlt
        have h1 : (2 : ℝ) ^ J < 2 ^ j0 := pow_lt_pow_right₀ (by norm_num) hlt
        have h2 : 1 / (2 : ℝ) ^ j0 < 1 / 2 ^ J := one_div_lt_one_div_of_lt (by positivity) h1
        have h3 : 1 / (2 : ℝ) ^ J ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ hε] at hJ
          linarith
        linarith
      have hterm : √e ≤ (t ^ j0)⁻¹ * ind (1 / 2 ^ (j0 + 1)) e := by
        rw [ind, if_pos hj0s.le, mul_one]
        have hsq : ((t ^ j0)⁻¹) ^ 2 = 1 / 2 ^ j0 := by
          rw [inv_pow, ← pow_mul, mul_comm, pow_mul, ht2, one_div]
        calc √e ≤ √(((t ^ j0)⁻¹) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; exact hj0u)
          _ = (t ^ j0)⁻¹ := Real.sqrt_sq (by positivity)
      exact hterm.trans (Finset.single_le_sum hnn hj0J)
    · exact Finset.sum_nonneg hnn
  have hCh := Ch_mono (C := C) (c := c) hD hD1 hpt S
  rw [Ch_sum] at hCh
  simp_rw [Ch_smul] at hCh
  have hterm : ∀ j ∈ range (J + 1),
      (t ^ j)⁻¹ * Ch C c D (ind (1 / 2 ^ (j + 1))) S ≤ 12 * d * t ^ j := by
    intro j _
    have hs : (0 : ℝ) < 1 / 2 ^ (j + 1) := by positivity
    have hs1 : 1 / (2 : ℝ) ^ (j + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have hct := chain_time hC hc hD hD1 hd hVC hs hs1 S hS
    have h2 : (2 : ℝ) ^ j = t ^ j * t ^ j := by rw [← mul_pow, ← sq, ht2]
    have htj : t ^ j ≠ 0 := by positivity
    calc (t ^ j)⁻¹ * Ch C c D (ind (1 / 2 ^ (j + 1))) S
        ≤ (t ^ j)⁻¹ * (6 * d / (1 / 2 ^ (j + 1))) := mul_le_mul_of_nonneg_left hct (by positivity)
      _ = (t ^ j)⁻¹ * t ^ j * (12 * d * t ^ j) := by
          rw [div_div_eq_mul_div, div_one, pow_succ, h2]; ring
      _ = 12 * d * t ^ j := by rw [inv_mul_cancel₀ htj, one_mul]
  have hgeom : (∑ j ∈ range (J + 1), t ^ j) * (t - 1) = t ^ (J + 1) - 1 := geom_sum_mul t (J + 1)
  have htJ : t ^ (J + 1) ≤ 2 / √ε := by
    have hsq : (t ^ (J + 1)) ^ 2 = 2 ^ (J + 1) := by rw [← pow_mul, mul_comm, pow_mul, ht2]
    have hse : (2 / √ε) ^ 2 = 4 / ε := by rw [div_pow, Real.sq_sqrt hε.le]; norm_num
    have h4 : (2 : ℝ) ^ (J + 1) ≤ 4 / ε := by
      rw [pow_succ]
      have : (4 : ℝ) / ε = 2 / ε * 2 := by ring
      rw [this]; linarith
    calc t ^ (J + 1) = √((t ^ (J + 1)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ = √(2 ^ (J + 1)) := by rw [hsq]
      _ ≤ √(4 / ε) := Real.sqrt_le_sqrt h4
      _ = 2 / √ε := by rw [← hse, Real.sqrt_sq (by positivity)]
  have ht1 : 0 < t - 1 := by linarith
  have hsε : 0 < √ε := Real.sqrt_pos.2 hε
  have hgs : ∑ j ∈ range (J + 1), t ^ j ≤ (2 / √ε) / (t - 1) := by
    rw [le_div_iff₀ ht1, hgeom]; linarith
  have hkey : (2 / √ε) / (t - 1) ≤ 5 / √ε := by
    rw [div_le_iff₀ ht1]
    have hu : 0 < 1 / √ε := by positivity
    rw [show 2 / √ε = 2 * (1 / √ε) by ring, show 5 / √ε = 5 * (1 / √ε) by ring]
    nlinarith
  calc Ch C c D (gq ε) S ≤ ∑ j ∈ range (J + 1), (t ^ j)⁻¹ * Ch C c D (ind (1 / 2 ^ (j + 1))) S := hCh
    _ ≤ ∑ j ∈ range (J + 1), 12 * d * t ^ j := Finset.sum_le_sum hterm
    _ = 12 * d * ∑ j ∈ range (J + 1), t ^ j := by rw [Finset.mul_sum]
    _ ≤ 12 * d * (5 / √ε) := mul_le_mul_of_nonneg_left (hgs.trans hkey) (by positivity)
    _ = 60 * d / √ε := by ring

end ChainAlgebra

/-! ### Potentials of the trial schedule -/

/-- Weights of the six trials of a level. -/
noncomputable def lw (j : ℕ) : ℝ := 4 + 8 * (4 / 3) ^ j

theorem lw_ge (j : ℕ) : 12 ≤ lw j := by
  unfold lw; have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4 / 3) (n := j); linarith

theorem lw_succ (j : ℕ) : lw j = 1 + 3 / 4 * lw (j + 1) := by unfold lw; rw [pow_succ]; ring

theorem lw_five : 37 ≤ lw 5 := by unfold lw; norm_num

theorem lw_zero : lw 0 = 12 := by unfold lw; norm_num

/-- Potential of the remaining trials on one hypothesis: a trial at level `i` weighs `κ β^i`; from level `i₀` on,
each trial is reached with probability at most `3/4` of the previous one. -/
noncomputable def Wp (β κ : ℝ) (i₀ n : ℕ) : ℝ :=
  if 6 * i₀ ≤ n then κ * β ^ (n / 6) * lw (n % 6)
  else ∑ t ∈ Ico n (6 * i₀), κ * β ^ (t / 6) + κ * β ^ i₀ * lw 0

theorem Wp_nonneg {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (i₀ n : ℕ) : 0 ≤ Wp β κ i₀ n := by
  unfold Wp
  split_ifs
  · exact mul_nonneg (by positivity) (by linarith [lw_ge (n % 6)])
  · exact add_nonneg (Finset.sum_nonneg fun t _ => by positivity)
      (mul_nonneg (by positivity) (by linarith [lw_ge 0]))

theorem Wp_ge {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (i₀ n : ℕ) : κ * β ^ (n / 6) ≤ Wp β κ i₀ n := by
  unfold Wp
  split_ifs with hn
  · exact le_mul_of_one_le_right (by positivity) (by linarith [lw_ge (n % 6)])
  · have hmem : n ∈ Ico n (6 * i₀) := by rw [mem_Ico]; omega
    have h1 : κ * β ^ (n / 6) ≤ ∑ t ∈ Ico n (6 * i₀), κ * β ^ (t / 6) :=
      Finset.single_le_sum (f := fun t => κ * β ^ (t / 6)) (fun t _ => by positivity) hmem
    have h2 : 0 ≤ κ * β ^ i₀ * lw 0 := mul_nonneg (by positivity) (by linarith [lw_ge 0])
    linarith

/-- One trial of the schedule: its weight plus the potential after a failure is at most the potential before. -/
theorem Wp_step {β κ : ℝ} (hβ1 : 1 ≤ β) (hβ4 : β ≤ 4) (hκ : 0 ≤ κ) {i₀ n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : 6 * i₀ ≤ n → 1 / 4 ≤ p) :
    κ * β ^ (n / 6) + (1 - p) * Wp β κ i₀ (n + 1) ≤ Wp β κ i₀ n := by
  have hβ0 : 0 ≤ β := by linarith
  by_cases hn : 6 * i₀ ≤ n
  · have hp' := hp hn
    have hn1 : 6 * i₀ ≤ n + 1 := by omega
    simp only [Wp, if_pos hn, if_pos hn1]
    have hk : 0 ≤ κ * β ^ (n / 6) := by positivity
    rcases (by omega : n % 6 < 5 ∨ n % 6 = 5) with h5 | h5
    · have e1 : (n + 1) / 6 = n / 6 := by omega
      have e2 : (n + 1) % 6 = n % 6 + 1 := by omega
      rw [e1, e2, lw_succ (n % 6)]
      have ha := lw_ge (n % 6 + 1)
      nlinarith [mul_nonneg (mul_nonneg hk (by linarith : (0 : ℝ) ≤ lw (n % 6 + 1)))
        (by linarith : (0 : ℝ) ≤ p - 1 / 4)]
    · have e1 : (n + 1) / 6 = n / 6 + 1 := by omega
      have e2 : (n + 1) % 6 = 0 := by omega
      rw [e1, e2, h5, lw_zero, pow_succ]
      have hq : (1 - p) * β ≤ 3 := by nlinarith
      have h37 := lw_five
      nlinarith [mul_le_mul_of_nonneg_left (show 1 + 12 * ((1 - p) * β) ≤ lw 5 by linarith) hk]
  · have heq : Wp β κ i₀ n = κ * β ^ (n / 6) + Wp β κ i₀ (n + 1) := by
      simp only [Wp, if_neg hn]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      by_cases hn1 : 6 * i₀ ≤ n + 1
      · rw [if_pos hn1]
        have h6 : n + 1 = 6 * i₀ := by omega
        rw [h6, Finset.Ico_self, Finset.sum_empty, show 6 * i₀ / 6 = i₀ by omega,
          show 6 * i₀ % 6 = 0 by omega]
        ring
      · rw [if_neg hn1]; ring
    have hW := Wp_nonneg hβ0 hκ i₀ (n + 1)
    nlinarith [mul_nonneg hp0 hW]

theorem sum_six (β : ℝ) (i : ℕ) : ∑ t ∈ range (6 * i), β ^ (t / 6) = 6 * ∑ l ∈ range i, β ^ l := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 6 * (i + 1) = 6 * i + 6 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun l => β ^ l) i]
    have : ∑ x ∈ range 6, β ^ ((6 * i + x) / 6) = ∑ x ∈ range 6, β ^ i :=
      Finset.sum_congr rfl fun x hx => by
        rw [mem_range] at hx; rw [show (6 * i + x) / 6 = i by omega]
    rw [this]; simp; ring

theorem Wp_zero (β κ : ℝ) (i : ℕ) : Wp β κ i 0 = 6 * κ * ∑ l ∈ range i, β ^ l + 12 * κ * β ^ i := by
  unfold Wp
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [if_pos (by norm_num)]; norm_num [lw_zero]; try ring
  · rw [if_neg (by omega), ← Finset.range_eq_Ico, ← Finset.mul_sum, sum_six, lw_zero]; ring

/-! ### The first level with success probability at least `1/4` -/

theorem exists_level {e : ℝ} (he : 0 < e) : ∃ i : ℕ, 1 / 4 ≤ e ∨ 1 ≤ 3 * e * 4 ^ i := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 / (3 * e)) (by norm_num : (1 : ℝ) < 4)
  refine ⟨i, Or.inr ?_⟩
  rw [div_lt_iff₀ (by positivity)] at hi
  linarith

open Classical in
/-- The first level at which a trial succeeds with probability at least `1/4`. -/
noncomputable def istar (e : ℝ) : ℕ := if he : 0 < e then Nat.find (exists_level he) else 0

theorem istar_spec {e : ℝ} (he : 0 < e) : 1 / 4 ≤ e ∨ 1 ≤ 3 * e * 4 ^ istar e := by
  unfold istar; rw [dif_pos he]; exact Nat.find_spec (exists_level he)

theorem four_istar {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) : (4 : ℝ) ^ istar e * e ≤ 4 / 3 := by
  unfold istar; rw [dif_pos he]
  rcases Nat.eq_zero_or_pos (Nat.find (exists_level he)) with h0 | h0
  · rw [h0, pow_zero]; linarith
  · have hmin := Nat.find_min (exists_level he) (Nat.sub_lt h0 one_pos)
    push_neg at hmin
    have h4 : (4 : ℝ) ^ Nat.find (exists_level he) = 4 * 4 ^ (Nat.find (exists_level he) - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h4]
    nlinarith [hmin.2]

theorem two_istar {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) : (2 : ℝ) ^ istar e * √e ≤ 7 / 6 := by
  have h4 := four_istar he he1
  have h24 : ((2 : ℝ) ^ istar e) ^ 2 = 4 ^ istar e := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hx2 : ((2 : ℝ) ^ istar e * √e) ^ 2 = 4 ^ istar e * e := by
    rw [mul_pow, Real.sq_sqrt he.le, h24]
  have hx0 : 0 ≤ (2 : ℝ) ^ istar e * √e := by positivity
  nlinarith

theorem Wv0_le {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) : Wp 4 1 (istar e) 0 ≤ 19 / e := by
  rw [Wp_zero, le_div_iff₀ he]
  have hg := geom_sum_mul (4 : ℝ) (istar e)
  have h4 := four_istar he he1
  have hs : ∑ l ∈ range (istar e), (4 : ℝ) ^ l = (4 ^ istar e - 1) / 3 := by linarith
  rw [hs]
  nlinarith

theorem Wc0_le {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) : Wp 2 2 (istar e) 0 ≤ 42 * √e / e := by
  rw [Wp_zero, le_div_iff₀ he]
  have hg := geom_sum_mul (2 : ℝ) (istar e)
  have h2 := two_istar he he1
  have hs : ∑ l ∈ range (istar e), (2 : ℝ) ^ l = 2 ^ istar e - 1 := by linarith
  rw [hs]
  have he' : e = √e * √e := (Real.mul_self_sqrt he.le).symm
  have hpos : 0 ≤ (2 : ℝ) ^ istar e := by positivity
  calc (6 * 2 * (2 ^ istar e - 1) + 12 * 2 * 2 ^ istar e) * e ≤ 36 * 2 ^ istar e * e := by nlinarith
    _ = 36 * (2 ^ istar e * √e) * √e := by
        rw [show (36 : ℝ) * (2 ^ istar e * √e) * √e = 36 * 2 ^ istar e * (√e * √e) by ring,
          Real.mul_self_sqrt he.le]
    _ ≤ 36 * (7 / 6) * √e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (Real.sqrt_nonneg e)
    _ = 42 * √e := by ring

/-! ### Success probability of a trial -/

theorem trialProb_nonneg (B : ℕ) (θ : ℝ) : 0 ≤ trialProb B θ := by unfold trialProb; positivity

theorem trialProb_le_one (B : ℕ) (θ : ℝ) : trialProb B θ ≤ 1 := by
  unfold trialProb
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  rw [div_le_one (by exact_mod_cast hB)]
  calc ∑ t ∈ range B, Real.sin ((2 * t + 1) * θ) ^ 2 ≤ ∑ t ∈ range B, (1 : ℝ) :=
        Finset.sum_le_sum fun t _ => Real.sin_sq_le_one _
    _ = B := by simp

theorem pr_quarter {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) {n : ℕ} (hn : 6 * istar e ≤ n) :
    1 / 4 ≤ trialProb (2 ^ (n / 6)) (angle e) := by
  apply trial_quarter_e Nat.one_le_two_pow he.le he1
  rcases istar_spec he with h | h
  · exact Or.inl h
  · right
    have hi : istar e ≤ n / 6 := by omega
    have h44 : (4 : ℝ) ^ istar e ≤ 4 ^ (n / 6) := pow_le_pow_right₀ (by norm_num) hi
    have h24 : ((2 : ℝ) ^ (n / 6)) ^ 2 = 4 ^ (n / 6) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    push_cast
    rw [h24]
    nlinarith

/-! ### One run -/

/-- State of a run: positive points `S`, index `n` of the next trial on the current hypothesis (level `n / 6`,
budget `2^(n/6)`), virtual time `V` and oracle calls `q` so far. -/
structure St (X : Type) where
  S : Finset X
  n : ℕ
  V : ℕ
  q : ℕ

/-- Virtual time `B²` of the trial with index `n`. -/
def vt (n : ℕ) : ℕ := 4 ^ (n / 6)

/-- Oracle calls `2B` of the trial with index `n`. -/
def qc (n : ℕ) : ℕ := 2 * 2 ^ (n / 6)

variable (m cap : ℕ)

/-- The run stops before a trial that would pass the virtual-time budget `m` or the call budget `cap`. -/
def stops (σ : St X) : Prop := m < σ.V + vt σ.n ∨ cap < σ.q + qc σ.n

/-- State after a successful trial returning `x`. -/
def succ (σ : St X) (x : X) : St X := ⟨insert x σ.S, 0, σ.V + vt σ.n, σ.q + qc σ.n⟩

/-- State after a failed trial. -/
def fail (σ : St X) : St X := ⟨σ.S, σ.n + 1, σ.V + vt σ.n, σ.q + qc σ.n⟩

/-- Success probability of the next trial. -/
noncomputable def pr (σ : St X) : ℝ := trialProb (2 ^ (σ.n / 6)) (angle (err C c D σ.S))

open Classical in
/-- Expected value of `φ` at the stopping state of the run started at `σ`. -/
noncomputable def Ex (φ : St X → ℝ) (σ : St X) : ℝ :=
  if h : stops m cap σ then φ σ else
    pr C c D σ * (∑ x : X, if x ∈ c ∧ x ∉ cl C (σ.S : Set X) then
        D x / err C c D σ.S * Ex φ (succ σ x) else 0)
      + (1 - pr C c D σ) * Ex φ (fail σ)
termination_by m - σ.V
decreasing_by
  all_goals
    simp only [stops, not_or, not_lt] at h
    have : 1 ≤ vt σ.n := Nat.one_le_pow _ _ (by norm_num)
    simp only [succ, fail]
    omega

open Classical in
theorem Ex_eq (φ : St X → ℝ) (σ : St X) :
    Ex C c D m cap φ σ = if stops m cap σ then φ σ else
      pr C c D σ * (∑ x : X, if x ∈ c ∧ x ∉ cl C (σ.S : Set X) then
          D x / err C c D σ.S * Ex C c D m cap φ (succ σ x) else 0)
        + (1 - pr C c D σ) * Ex C c D m cap φ (fail σ) := by
  conv_lhs => rw [Ex]
  try simp only [dite_eq_ite]

/-- States reachable from `σ₀` by a run, through trials that do not stop and points of `c \ cl S`. -/
inductive Reach (σ₀ : St X) : St X → Prop
  | base : Reach σ₀ σ₀
  | step_fail {σ : St X} : Reach σ₀ σ → ¬ stops m cap σ → Reach σ₀ (fail σ)
  | step_succ {σ : St X} (x : X) : Reach σ₀ σ → ¬ stops m cap σ → x ∈ c ∧ x ∉ cl C (σ.S : Set X) →
      Reach σ₀ (succ σ x)

/-- Every reachable state of a run started with no calls has made at most `cap` oracle calls. -/
theorem calls_le {σ₀ σ : St X} (h0 : σ₀.q = 0) (h : Reach C c m cap σ₀ σ) : σ.q ≤ cap := by
  induction h with
  | base => omega
  | step_fail _ hs _ =>
    simp only [stops, not_or, not_lt] at hs; simp only [fail]; omega
  | step_succ x _ hs _ _ =>
    simp only [stops, not_or, not_lt] at hs; simp only [succ]; omega

/-- Every reachable state of a run started inside `c` stays inside `c`, so its hypothesis is a member of `C`
below `c`. -/
theorem reach_sub {σ₀ σ : St X} (h0 : (σ₀.S : Set X) ⊆ c) (h : Reach C c m cap σ₀ σ) :
    (σ.S : Set X) ⊆ c := by
  induction h with
  | base => exact h0
  | step_fail _ _ ih => exact ih
  | step_succ x _ _ hx ih =>
    simp only [succ, Finset.coe_insert]; exact Set.insert_subset hx.1 ih

/-! ### The failure bound of one run -/

variable (ε : ℝ)

open Classical in
/-- Expected future virtual time after the next new point, on hypotheses of error at least `ε`. -/
noncomputable def Rv (S : Finset X) : ℝ :=
  19 * ∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x / err C c D S * Ch C c D (ind ε) (insert x S) else 0

open Classical in
/-- Expected future oracle calls after the next new point, on hypotheses of error at least `ε`. -/
noncomputable def Rc (S : Finset X) : ℝ :=
  42 * ∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x / err C c D S * Ch C c D (gq ε) (insert x S) else 0

/-- The potential `Ψ/m + Γ/cap`, counted only while the error is at least `ε`. -/
noncomputable def Bd (σ : St X) : ℝ :=
  if ε ≤ err C c D σ.S then
    (σ.V + Wp 4 1 (istar (err C c D σ.S)) σ.n + Rv C c D ε σ.S) / m
      + (σ.q + Wp 2 2 (istar (err C c D σ.S)) σ.n + Rc C c D ε σ.S) / cap
  else 0

variable {C c D m cap ε}

theorem pr_nonneg (σ : St X) : 0 ≤ pr C c D σ := trialProb_nonneg _ _

theorem pr_le_one (σ : St X) : pr C c D σ ≤ 1 := trialProb_le_one _ _

theorem Rv_nonneg (hD : ∀ x, 0 ≤ D x) (S : Finset X) : 0 ≤ Rv C c D ε S := by
  unfold Rv
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => ?_)
  split_ifs
  · exact mul_nonneg (div_nonneg (hD x) (err_nonneg C c D hD S)) (Ch_nonneg hD (ind_nonneg ε) _)
  · exact le_rfl

theorem Rc_nonneg (hD : ∀ x, 0 ≤ D x) (S : Finset X) : 0 ≤ Rc C c D ε S := by
  unfold Rc
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => ?_)
  split_ifs
  · exact mul_nonneg (div_nonneg (hD x) (err_nonneg C c D hD S)) (Ch_nonneg hD (gq_nonneg ε) _)
  · exact le_rfl

open Classical in
theorem wsum {S : Finset X} (he : 0 < err C c D S) :
    (∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x / err C c D S else 0) = 1 := by
  calc (∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x / err C c D S else 0)
      = (∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x else 0) / err C c D S := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    _ = err C c D S / err C c D S := rfl
    _ = 1 := div_self he.ne'

open Classical in
theorem sum_div_eq (S : Finset X) (F : X → ℝ) :
    (∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x / err C c D S * F x else 0)
      = (∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x * F x else 0) / err C c D S := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp [div_mul_eq_mul_div]

/-- On a new hypothesis of error at least `ε`, the virtual-time potential is at most `19` times the chain value. -/
theorem hyp_v (hD : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1) (hε : 0 < ε) {S : Finset X}
    (he : ε ≤ err C c D S) :
    Wp 4 1 (istar (err C c D S)) 0 + Rv C c D ε S ≤ 19 * Ch C c D (ind ε) S := by
  have he0 : 0 < err C c D S := hε.trans_le he
  have hW := Wv0_le he0 (err_le_one hD hD1 S)
  rw [Ch_eq, if_pos he0, ind, if_pos he]
  unfold Rv
  rw [sum_div_eq]
  have key : ∀ T : ℝ, Wp 4 1 (istar (err C c D S)) 0 + 19 * (T / err C c D S)
      ≤ 19 * ((1 + T) / err C c D S) := fun T => by
    rw [add_div, mul_add]
    have : 19 * (1 / err C c D S) = 19 / err C c D S := by ring
    linarith
  convert key _ using 4 <;> exact Finset.sum_congr rfl fun x _ => by congr

/-- On a new hypothesis of error at least `ε`, the call potential is at most `42` times the chain value of
`gq ε`. -/
theorem hyp_c (hD : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1) (hε : 0 < ε) {S : Finset X}
    (he : ε ≤ err C c D S) :
    Wp 2 2 (istar (err C c D S)) 0 + Rc C c D ε S ≤ 42 * Ch C c D (gq ε) S := by
  have he0 : 0 < err C c D S := hε.trans_le he
  have hW := Wc0_le he0 (err_le_one hD hD1 S)
  rw [Ch_eq, if_pos he0, gq, if_pos he]
  unfold Rc
  rw [sum_div_eq]
  have key : ∀ T : ℝ, Wp 2 2 (istar (err C c D S)) 0 + 42 * (T / err C c D S)
      ≤ 42 * ((√(err C c D S) + T) / err C c D S) := fun T => by
    rw [add_div, mul_add]
    have : 42 * (√(err C c D S) / err C c D S) = 42 * √(err C c D S) / err C c D S := by ring
    linarith
  convert key _ using 4 <;> exact Finset.sum_congr rfl fun x _ => by congr

open Classical in
theorem step_mono (hD : ∀ x, 0 ≤ D x) {S : Finset X} {p E a b : ℝ} {F G : X → ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hE : 0 ≤ E) (hFG : ∀ x, x ∈ c ∧ x ∉ cl C (S : Set X) → F x ≤ G x) (hab : a ≤ b) :
    p * (∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x / E * F x else 0) + (1 - p) * a
      ≤ p * (∑ x : X, if x ∈ c ∧ x ∉ cl C (S : Set X) then D x / E * G x else 0) + (1 - p) * b := by
  refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hp0)
    (mul_le_mul_of_nonneg_left hab (by linarith))
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hFG x h) (div_nonneg (hD x) hE)
  · exact le_rfl

theorem Bd_new_le (hD : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1) (hε : 0 < ε) (S : Finset X) (V q : ℕ) :
    Bd C c D m cap ε ⟨S, 0, V, q⟩ ≤
      (V + 19 * Ch C c D (ind ε) S) / m + (q + 42 * Ch C c D (gq ε) S) / cap := by
  unfold Bd
  split_ifs with he
  · exact add_le_add (div_le_div_of_nonneg_right (by linarith [hyp_v hD hD1 hε he]) (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right (by linarith [hyp_c hD hD1 hε he]) (Nat.cast_nonneg _))
  · have h1 := Ch_nonneg (C := C) (c := c) hD (ind_nonneg ε) S
    have h2 := Ch_nonneg (C := C) (c := c) hD (gq_nonneg ε) S
    exact add_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _))
      (div_nonneg (by positivity) (Nat.cast_nonneg _))

theorem alg {P m cap V q v w Wv Wv' Wc Wc' R1 R2 : ℝ} (hm : 0 < m) (hcap : 0 < cap)
    (h1 : v + (1 - P) * Wv' ≤ Wv) (h2 : w + (1 - P) * Wc' ≤ Wc) :
    P * ((V + v) / m * 1 + R1 / m + (q + w) / cap * 1 + R2 / cap)
      + (1 - P) * ((V + v + Wv' + R1) / m + (q + w + Wc' + R2) / cap)
      ≤ (V + Wv + R1) / m + (q + Wc + R2) / cap := by
  have e : P * ((V + v) / m * 1 + R1 / m + (q + w) / cap * 1 + R2 / cap)
      + (1 - P) * ((V + v + Wv' + R1) / m + (q + w + Wc' + R2) / cap)
      = (V + R1 + (v + (1 - P) * Wv')) / m + (q + R2 + (w + (1 - P) * Wc')) / cap := by ring
  rw [e]
  exact add_le_add (div_le_div_of_nonneg_right (by linarith) hm.le)
    (div_le_div_of_nonneg_right (by linarith) hcap.le)

/-- **The failure bound of one run.** The probability that a run started at `σ` stops with error at least `ε` is
at most `Bd σ`. -/
theorem fail_le (hD : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1) (hm : 0 < m) (hcap : 0 < cap) (hε : 0 < ε)
    (σ : St X) :
    Ex C c D m cap (fun τ => if ε ≤ err C c D τ.S then 1 else 0) σ ≤ Bd C c D m cap ε σ := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcap' : (0 : ℝ) < cap := by exact_mod_cast hcap
  induction hk : m - σ.V using Nat.strong_induction_on generalizing σ with
  | _ k ih =>
    rw [Ex_eq]
    by_cases hs : stops m cap σ
    · rw [if_pos hs]
      show (if ε ≤ err C c D σ.S then (1 : ℝ) else 0) ≤ _
      unfold Bd
      split_ifs with he
      · have hW1 := Wp_ge (β := 4) (κ := 1) (by norm_num) (by norm_num) (istar (err C c D σ.S)) σ.n
        have hW2 := Wp_ge (β := 2) (κ := 2) (by norm_num) (by norm_num) (istar (err C c D σ.S)) σ.n
        have hW1' := Wp_nonneg (β := 4) (κ := 1) (by norm_num) (by norm_num) (istar (err C c D σ.S)) σ.n
        have hW2' := Wp_nonneg (β := 2) (κ := 2) (by norm_num) (by norm_num) (istar (err C c D σ.S)) σ.n
        have hR1 := Rv_nonneg (ε := ε) (C := C) (c := c) hD σ.S
        have hR2 := Rc_nonneg (ε := ε) (C := C) (c := c) hD σ.S
        have hV0 : (0 : ℝ) ≤ σ.V := Nat.cast_nonneg _
        have hq0 : (0 : ℝ) ≤ σ.q := Nat.cast_nonneg _
        rcases hs with hs | hs
        · have hlt : (m : ℝ) < σ.V + 4 ^ (σ.n / 6) := by
            have : ((m : ℕ) : ℝ) < ((σ.V + vt σ.n : ℕ) : ℝ) := by exact_mod_cast hs
            simpa [vt] using this
          have h1 : 1 ≤ (σ.V + Wp 4 1 (istar (err C c D σ.S)) σ.n + Rv C c D ε σ.S) / m := by
            rw [le_div_iff₀ hm']; linarith
          have h2 : 0 ≤ (σ.q + Wp 2 2 (istar (err C c D σ.S)) σ.n + Rc C c D ε σ.S) / cap :=
            div_nonneg (by linarith) hcap'.le
          linarith
        · have hlt : (cap : ℝ) < σ.q + 2 * 2 ^ (σ.n / 6) := by
            have : ((cap : ℕ) : ℝ) < ((σ.q + qc σ.n : ℕ) : ℝ) := by exact_mod_cast hs
            simpa [qc] using this
          have h1 : 1 ≤ (σ.q + Wp 2 2 (istar (err C c D σ.S)) σ.n + Rc C c D ε σ.S) / cap := by
            rw [le_div_iff₀ hcap']; linarith
          have h2 : 0 ≤ (σ.V + Wp 4 1 (istar (err C c D σ.S)) σ.n + Rv C c D ε σ.S) / m :=
            div_nonneg (by linarith) hm'.le
          linarith
      · exact le_rfl
    · rw [if_neg hs]
      have hs' := hs
      simp only [stops, not_or, not_lt] at hs'
      have hv1 : 1 ≤ vt σ.n := Nat.one_le_pow _ _ (by norm_num)
      have ihs : ∀ x, Ex C c D m cap (fun τ => if ε ≤ err C c D τ.S then 1 else 0) (succ σ x)
          ≤ Bd C c D m cap ε (succ σ x) := fun x =>
        ih _ (by rw [← hk]; show m - (σ.V + vt σ.n) < m - σ.V; omega) _ rfl
      have ihf : Ex C c D m cap (fun τ => if ε ≤ err C c D τ.S then 1 else 0) (fail σ)
          ≤ Bd C c D m cap ε (fail σ) :=
        ih _ (by rw [← hk]; show m - (σ.V + vt σ.n) < m - σ.V; omega) _ rfl
      have hp0 := pr_nonneg (C := C) (c := c) (D := D) σ
      have hp1 := pr_le_one (C := C) (c := c) (D := D) σ
      have hE0 : 0 ≤ err C c D σ.S := err_nonneg C c D hD _
      refine (step_mono hD hp0 hp1 hE0 (fun x _ => ihs x) ihf).trans ?_
      by_cases he : ε ≤ err C c D σ.S
      · have hE : 0 < err C c D σ.S := hε.trans_le he
        have hE1 : err C c D σ.S ≤ 1 := err_le_one hD hD1 _
        have hsb : ∀ x, Bd C c D m cap ε (succ σ x) ≤
            (((σ.V + vt σ.n : ℕ) : ℝ) + 19 * Ch C c D (ind ε) (insert x σ.S)) / m
              + (((σ.q + qc σ.n : ℕ) : ℝ) + 42 * Ch C c D (gq ε) (insert x σ.S)) / cap :=
          fun x => Bd_new_le hD hD1 hε (insert x σ.S) (σ.V + vt σ.n) (σ.q + qc σ.n)
        refine (step_mono hD hp0 hp1 hE0 (fun x _ => hsb x) le_rfl).trans ?_
        have hsum : (∑ x : X, if x ∈ c ∧ x ∉ cl C (σ.S : Set X) then D x / err C c D σ.S *
            ((((σ.V + vt σ.n : ℕ) : ℝ) + 19 * Ch C c D (ind ε) (insert x σ.S)) / m
              + (((σ.q + qc σ.n : ℕ) : ℝ) + 42 * Ch C c D (gq ε) (insert x σ.S)) / cap) else 0)
            = ((σ.V + vt σ.n : ℕ) : ℝ) / m * (∑ x : X, if x ∈ c ∧ x ∉ cl C (σ.S : Set X) then
                D x / err C c D σ.S else 0) + Rv C c D ε σ.S / m
              + ((σ.q + qc σ.n : ℕ) : ℝ) / cap * (∑ x : X, if x ∈ c ∧ x ∉ cl C (σ.S : Set X) then
                D x / err C c D σ.S else 0) + Rc C c D ε σ.S / cap := by
          simp only [Rv, Rc, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
        rw [hsum, wsum hE]
        have hq : 6 * istar (err C c D σ.S) ≤ σ.n → 1 / 4 ≤ pr C c D σ := fun h => pr_quarter hE hE1 h
        have hl1 := Wp_step (β := 4) (κ := 1) (by norm_num) (by norm_num) (by norm_num) hp0 hp1 hq
        have hl2 := Wp_step (β := 2) (κ := 2) (by norm_num) (by norm_num) (by norm_num) hp0 hp1 hq
        have hl1' : ((vt σ.n : ℕ) : ℝ) + (1 - pr C c D σ) * Wp 4 1 (istar (err C c D σ.S)) (σ.n + 1)
            ≤ Wp 4 1 (istar (err C c D σ.S)) σ.n := by simp only [vt]; push_cast; linarith
        have hl2' : ((qc σ.n : ℕ) : ℝ) + (1 - pr C c D σ) * Wp 2 2 (istar (err C c D σ.S)) (σ.n + 1)
            ≤ Wp 2 2 (istar (err C c D σ.S)) σ.n := by simp only [qc]; push_cast; linarith
        have key := alg (V := (σ.V : ℝ)) (q := (σ.q : ℝ)) (R1 := Rv C c D ε σ.S) (R2 := Rc C c D ε σ.S)
          hm' hcap' hl1' hl2'
        have hfail : Bd C c D m cap ε (fail σ) =
            (((σ.V + vt σ.n : ℕ) : ℝ) + Wp 4 1 (istar (err C c D σ.S)) (σ.n + 1) + Rv C c D ε σ.S) / m
              + (((σ.q + qc σ.n : ℕ) : ℝ) + Wp 2 2 (istar (err C c D σ.S)) (σ.n + 1) + Rc C c D ε σ.S)
                / cap := by
          unfold Bd; rw [if_pos (show ε ≤ err C c D (fail σ).S from he)]; rfl
        have hσ : Bd C c D m cap ε σ =
            ((σ.V : ℝ) + Wp 4 1 (istar (err C c D σ.S)) σ.n + Rv C c D ε σ.S) / m
              + ((σ.q : ℝ) + Wp 2 2 (istar (err C c D σ.S)) σ.n + Rc C c D ε σ.S) / cap := by
          unfold Bd; rw [if_pos he]
        rw [hfail, hσ]
        push_cast at key ⊢
        linarith
      · have h0s : ∀ x, Bd C c D m cap ε (succ σ x) = 0 := fun x => by
          unfold Bd
          rw [if_neg]
          intro h
          apply he
          exact h.trans (err_anti C c D hD (cl_mono C (by simp [succ, Set.subset_insert])))
        have h0f : Bd C c D m cap ε (fail σ) = 0 := by
          unfold Bd; rw [if_neg (show ¬ ε ≤ err C c D (fail σ).S from he)]
        have h0 : Bd C c D m cap ε σ = 0 := by unfold Bd; rw [if_neg he]
        rw [h0, h0f]
        simp [h0s]

/-! ### Consecutive runs -/

theorem Ex_mono (hD : ∀ x, 0 ≤ D x) {φ ψ : St X → ℝ}
    (hφ : ∀ τ : St X, (τ.S : Set X) ⊆ c → φ τ ≤ ψ τ) (σ : St X) (hσ : (σ.S : Set X) ⊆ c) :
    Ex C c D m cap φ σ ≤ Ex C c D m cap ψ σ := by
  classical
  induction hk : m - σ.V using Nat.strong_induction_on generalizing σ with
  | _ k ih =>
    rw [Ex_eq C c D m cap φ σ, Ex_eq C c D m cap ψ σ]
    by_cases hs : stops m cap σ
    · rw [if_pos hs, if_pos hs]; exact hφ σ hσ
    · rw [if_neg hs, if_neg hs]
      have hs' := hs
      simp only [stops, not_or, not_lt] at hs'
      have hv1 : 1 ≤ vt σ.n := Nat.one_le_pow _ _ (by norm_num)
      refine step_mono hD (pr_nonneg σ) (pr_le_one σ) (err_nonneg C c D hD _) (fun x hx => ?_) ?_
      · refine ih _ (by rw [← hk]; show m - (σ.V + vt σ.n) < m - σ.V; omega) _ ?_ rfl
        show ((insert x σ.S : Finset X) : Set X) ⊆ c
        rw [Finset.coe_insert]; exact Set.insert_subset hx.1 hσ
      · exact ih _ (by rw [← hk]; show m - (σ.V + vt σ.n) < m - σ.V; omega) _ hσ rfl

theorem Ex_smul (a : ℝ) (φ : St X → ℝ) (σ : St X) :
    Ex C c D m cap (fun τ => a * φ τ) σ = a * Ex C c D m cap φ σ := by
  classical
  induction hk : m - σ.V using Nat.strong_induction_on generalizing σ with
  | _ k ih =>
    rw [Ex_eq C c D m cap (fun τ => a * φ τ) σ, Ex_eq C c D m cap φ σ]
    by_cases hs : stops m cap σ
    · rw [if_pos hs, if_pos hs]
    · rw [if_neg hs, if_neg hs]
      have hs' := hs
      simp only [stops, not_or, not_lt] at hs'
      have hv1 : 1 ≤ vt σ.n := Nat.one_le_pow _ _ (by norm_num)
      have hx : ∀ x, Ex C c D m cap (fun τ => a * φ τ) (succ σ x) = a * Ex C c D m cap φ (succ σ x) :=
        fun x => ih _ (by rw [← hk]; show m - (σ.V + vt σ.n) < m - σ.V; omega) _ rfl
      have hf : Ex C c D m cap (fun τ => a * φ τ) (fail σ) = a * Ex C c D m cap φ (fail σ) :=
        ih _ (by rw [← hk]; show m - (σ.V + vt σ.n) < m - σ.V; omega) _ rfl
      simp only [hx, hf]
      have hs2 : (∑ x : X, if x ∈ c ∧ x ∉ cl C (σ.S : Set X) then
            D x / err C c D σ.S * (a * Ex C c D m cap φ (succ σ x)) else 0)
          = a * ∑ x : X, if x ∈ c ∧ x ∉ cl C (σ.S : Set X) then
            D x / err C c D σ.S * Ex C c D m cap φ (succ σ x) else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hs2]; ring

variable (C c D m cap)

/-- `L` consecutive runs, each starting from the points found by the previous one with fresh budgets;
`ExL L φ S` is the expected value of `φ` at the final set of points. -/
noncomputable def ExL : ℕ → (Finset X → ℝ) → Finset X → ℝ
  | 0, φ, S => φ S
  | L + 1, φ, S => Ex C c D m cap (fun σ => ExL L φ σ.S) ⟨S, 0, 0, 0⟩

variable {C c D m cap}

theorem start_bd (hC : ∀ F ⊆ C, F.Nonempty → ⋂₀ F ∈ C) (hc : c ∈ C) (hD : ∀ x, 0 ≤ D x)
    (hD1 : ∑ x, D x = 1) {d : ℕ} (hd : 1 ≤ d)
    (hVC : ∀ S : Finset X, (∀ T ⊆ (S : Set X), ∃ h ∈ C, h ∩ S = T) → S.card ≤ d)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 2280 * d / ε ≤ m) (hcap : 50400 * d / √ε ≤ cap)
    (S : Finset X) (hS : (S : Set X) ⊆ c) :
    Bd C c D m cap ε ⟨S, 0, 0, 0⟩ ≤ 1 / 10 * (if ε ≤ err C c D S then 1 else 0) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hsε : 0 < √ε := Real.sqrt_pos.2 hε
  have hcap' : (0 : ℝ) < cap := lt_of_lt_of_le (by positivity) hcap
  unfold Bd
  split_ifs with he
  · simp only [Nat.cast_zero, zero_add]
    have hv := hyp_v hD hD1 hε he
    have hc' := hyp_c hD hD1 hε he
    have ht := chain_time hC hc hD hD1 hd hVC hε hε1 S hS
    have hs := chain_sqrt hC hc hD hD1 hd hVC hε hε1 S hS
    have h1 : (Wp 4 1 (istar (err C c D S)) 0 + Rv C c D ε S) / m ≤ 1 / 20 := by
      rw [div_le_iff₀ hm']
      have : 19 * Ch C c D (ind ε) S ≤ 19 * (6 * d / ε) := by linarith
      have e1 : 2280 * (d : ℝ) / ε = 20 * (19 * (6 * d / ε)) := by ring
      linarith
    have h2 : (Wp 2 2 (istar (err C c D S)) 0 + Rc C c D ε S) / cap ≤ 1 / 20 := by
      rw [div_le_iff₀ hcap']
      have : 42 * Ch C c D (gq ε) S ≤ 42 * (60 * d / √ε) := by linarith
      have e1 : 50400 * (d : ℝ) / √ε = 20 * (42 * (60 * d / √ε)) := by ring
      linarith
    linarith
  · simp

/-- **Theorem 1** (finite domain). For a class `C` closed under nonempty intersections with VC dimension at most
`d`, a target `c ∈ C` and a distribution `D`, `L` consecutive runs with virtual-time budget `m ≥ 2280 d/ε` and call
budget `cap ≥ 50400 d/√ε` starting from any `S ⊆ c` end with a hypothesis of error at least `ε` with probability at
most `10^{-L}`. Each run makes at most `cap` oracle calls (`calls_le`), so the learner makes at most
`L · cap = O(d log(1/δ)/√ε)` calls for `L = ⌈log₁₀(1/δ)⌉`, and its hypothesis `cl S` lies in `C` (`reach_sub`,
`cl_mem_C`). -/
theorem closure_learner (hC : ∀ F ⊆ C, F.Nonempty → ⋂₀ F ∈ C) (hc : c ∈ C) (hD : ∀ x, 0 ≤ D x)
    (hD1 : ∑ x, D x = 1) {d : ℕ} (hd : 1 ≤ d)
    (hVC : ∀ S : Finset X, (∀ T ⊆ (S : Set X), ∃ h ∈ C, h ∩ S = T) → S.card ≤ d)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 2280 * d / ε ≤ m) (hcap : 50400 * d / √ε ≤ cap)
    (L : ℕ) (S : Finset X) (hS : (S : Set X) ⊆ c) :
    ExL C c D m cap L (fun S => if ε ≤ err C c D S then 1 else 0) S
      ≤ (1 / 10) ^ L * (if ε ≤ err C c D S then 1 else 0) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast this
  have hcap0 : 0 < cap := by
    have hsε : 0 < √ε := Real.sqrt_pos.2 hε
    have : (0 : ℝ) < cap := lt_of_lt_of_le (by positivity) hcap
    exact_mod_cast this
  induction L generalizing S with
  | zero => simp [ExL]
  | succ L ih =>
    show Ex C c D m cap (fun σ => ExL C c D m cap L _ σ.S) ⟨S, 0, 0, 0⟩ ≤ _
    calc Ex C c D m cap (fun σ => ExL C c D m cap L (fun S => if ε ≤ err C c D S then 1 else 0) σ.S)
          ⟨S, 0, 0, 0⟩
        ≤ Ex C c D m cap (fun σ => (1 / 10) ^ L * (if ε ≤ err C c D σ.S then 1 else 0)) ⟨S, 0, 0, 0⟩ :=
          Ex_mono hD (fun τ hτ => ih τ.S hτ) _ hS
      _ = (1 / 10) ^ L * Ex C c D m cap (fun σ => if ε ≤ err C c D σ.S then 1 else 0) ⟨S, 0, 0, 0⟩ :=
          Ex_smul _ _ _
      _ ≤ (1 / 10) ^ L * Bd C c D m cap ε ⟨S, 0, 0, 0⟩ :=
          mul_le_mul_of_nonneg_left (fail_le hD hD1 hm0 hcap0 hε _) (by positivity)
      _ ≤ (1 / 10) ^ L * (1 / 10 * (if ε ≤ err C c D S then 1 else 0)) :=
          mul_le_mul_of_nonneg_left (start_bd hC hc hD hD1 hd hVC hε hε1 hm hcap S hS) (by positivity)
      _ = (1 / 10) ^ (L + 1) * (if ε ≤ err C c D S then 1 else 0) := by ring

/-! ### Non-vacuity -/

/-- The class `{∅, univ}` on a one-point domain. -/
def Cu : Set (Set Unit) := {∅, Set.univ}

/-- The hypotheses of `closure_learner` hold for `{∅, univ}` on a one-point domain with `d = 1`, and there the
error of the empty start is `1`, so without runs the failure value is `1`: the bound `10^{-L}` is not trivial. -/
theorem closure_learner_content :
    (∀ F ⊆ Cu, F.Nonempty → ⋂₀ F ∈ Cu) ∧ (Set.univ : Set Unit) ∈ Cu ∧
    (∀ S : Finset Unit, (∀ T ⊆ (S : Set Unit), ∃ h ∈ Cu, h ∩ S = T) → S.card ≤ 1) ∧
    (∑ _x : Unit, (1 : ℝ)) = 1 ∧
    ∀ m cap : ℕ, ExL Cu Set.univ (fun _ => 1) m cap 0
      (fun S => if 1 / 2 ≤ err Cu Set.univ (fun _ => 1) S then 1 else 0) ∅ = 1 := by
  refine ⟨?_, by simp [Cu], fun S _ => ?_, by simp, fun m cap => ?_⟩
  · intro F hF hne
    by_cases h0 : (∅ : Set Unit) ∈ F
    · have : ⋂₀ F = ∅ := Set.eq_empty_of_subset_empty (Set.sInter_subset_of_mem h0)
      rw [this]; simp [Cu]
    · have : ⋂₀ F = Set.univ := Set.sInter_eq_univ.2 fun s hs => by
        rcases hF hs with h | h
        · exact absurd (h ▸ hs) h0
        · exact h
      rw [this]; simp [Cu]
  · simpa using Finset.card_le_univ S
  · have hcl : () ∉ cl Cu (∅ : Set Unit) := by
      intro h
      have := Set.mem_sInter.1 h ∅ ⟨by simp [Cu], Set.empty_subset _⟩
      exact this
    have herr : err Cu Set.univ (fun _ => (1 : ℝ)) ∅ = 1 := by
      unfold err; simp [hcl]
    simp [ExL, herr]
    norm_num

end WhiteboxRun
