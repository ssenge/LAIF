import BiasedWalk.Main

/-! # The constant `2 ^ (-ε)` for vertices of small probability -/

open Finset

namespace BiasedWalk

variable {V : Type*} [Fintype V]

/-- The new weights come from a rule of the controller, and the stationary probability of `v` is the old weight of
`v` over the new total weight. -/
lemma tilt_control (N : Network V) (hc : N.Connected) (hd : ∀ x, 0 < N.deg x) {e : ℝ}
    (h0 : 0 < e) (h1 : e < 1) (v : V) {u : V → ℝ} (hu : ∀ x, 0 < u x) (hu1 : ∀ x, u x ≤ 1)
    (huv : u v = 1) (hum : ∀ x, disc e * ∑ y, N.w x y * u y ≤ N.deg x * u x) :
    ∃ K, N.IsControl K ∧ (∃ μ, IsStat (N.mix e K) μ) ∧
      ∀ μ, IsStat (N.mix e K) μ → μ v = N.deg v / ∑ x, (tilt N u hu e).deg x := by
  classical
  have : Nonempty V := ⟨v⟩
  have hs : 0 < 1 - e := sub_pos.2 h1
  set T := tilt N u hu e with hT
  have hTd : ∀ x, 0 < T.deg x := fun x =>
    lt_of_lt_of_le (mul_pos (hd x) (Real.rpow_pos_of_pos (hu x) _)) (le_tilt_deg hu h0 x)
  have hstep : ∀ x y, (1 - e) * N.step x y ≤ T.step x y := by
    intro x y
    have h2 : N.w x y * u x ^ e ≤ T.w x y := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hu x).le (le_max_left _ _) h0.le) (N.nonneg x y)
    have h3 := tilt_deg_le hu h0 h1 x (hum x)
    simp only [Network.step]
    rw [← mul_div_assoc, div_le_div_iff₀ (hd x) (hTd x)]
    calc (1 - e) * N.w x y * T.deg x = N.w x y * ((1 - e) * T.deg x) := by ring
      _ ≤ N.w x y * (N.deg x * u x ^ e) := mul_le_mul_of_nonneg_left h3 (N.nonneg x y)
      _ = N.w x y * u x ^ e * N.deg x := by ring
      _ ≤ T.w x y * N.deg x := mul_le_mul_of_nonneg_right h2 (hd x).le
  have hmix : N.mix e (fun x y => (T.step x y - (1 - e) * N.step x y) / e) = T.step := by
    funext x y
    simp only [Network.mix]
    rw [mul_div_cancel₀ _ h0.ne']
    ring
  refine ⟨fun x y => (T.step x y - (1 - e) * N.step x y) / e, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x y => div_nonneg (sub_nonneg.2 (hstep x y)) h0.le
  · intro x
    rw [← sum_div, sum_sub_distrib, ← mul_sum, sum_step hTd, sum_step hd]
    rw [mul_one, sub_sub_cancel, div_self h0.ne']
  · intro x y h
    have h2 : T.w x y = 0 := by
      show N.w x y * _ = 0
      rw [h, zero_mul]
    simp [Network.step, h, h2]
  · rw [hmix]
    exact ⟨_, isStat_prob T hTd⟩
  · intro μ hμ
    rw [hmix] at hμ
    have hv : T.deg v = N.deg v := by
      refine sum_congr rfl fun y _ => ?_
      show N.w v y * max (u v) (u y) ^ e = N.w v y
      rw [huv, max_eq_left (hu1 y), Real.one_rpow, mul_one]
    rw [stat_eq T (tilt_connected hu hc) hTd hμ v, Network.prob, hv]

/-- **Small probabilities.** If `v` has no loop and `p = N.prob v` satisfies
`(2 p) ^ (1 - e) + k ^ e * (1 - 2 p) ^ (1 - e) ≤ 1` with `k = q / (1 - q)` and `q = (1 - e) ^ (1 / e)`, then the
controller reaches `2 ^ (-e) * p ^ (1 - e)`. -/
theorem small_control (N : Network V) (hc : N.Connected) (hd : ∀ x, 0 < N.deg x) {e : ℝ}
    (h0 : 0 < e) (h1 : e < 1) (v : V) (hl : N.w v v = 0)
    (hsmall : (2 * N.prob v) ^ (1 - e) +
      (disc e / (1 - disc e)) ^ e * (1 - 2 * N.prob v) ^ (1 - e) ≤ 1) :
    ∃ K, N.IsControl K ∧ (∃ μ, IsStat (N.mix e K) μ) ∧
      ∀ μ, IsStat (N.mix e K) μ → 2 ^ (-e) * N.prob v ^ (1 - e) ≤ μ v := by
  classical
  have : Nonempty V := ⟨v⟩
  have hs : 0 < 1 - e := sub_pos.2 h1
  have hq0 := disc_pos h1
  have hq : 0 < 1 - disc e := sub_pos.2 (disc_lt_one h0 h1)
  have hD : 0 < ∑ x, N.deg x := sum_pos (fun x _ => hd x) univ_nonempty
  obtain ⟨u, hu, hu1, huv, hum, hut⟩ := exists_potential hc hd hq0 (disc_lt_one h0 h1) v
  obtain ⟨K, hK, hst, hval⟩ := tilt_control N hc hd h0 h1 v hu hu1 huv hum
  refine ⟨K, hK, hst, fun μ hμ => ?_⟩
  rw [hval μ hμ]
  set D := ∑ x, N.deg x with hDdef
  set d := N.deg v with hddef
  have hdv : 0 < d := hd v
  set k := disc e / (1 - disc e) with hk
  have hk0 : 0 < k := div_pos hq0 hq
  have hp : 0 < N.prob v := div_pos hdv hD
  -- weights of the pairs that avoid `v`
  set w' : V → V → ℝ := fun x y => if x = v ∨ y = v then 0 else N.w x y with hw'
  have hw0 : ∀ x y, 0 ≤ w' x y := fun x y => by
    simp only [hw']; split_ifs; exacts [le_rfl, N.nonneg x y]
  have hwle : ∀ x y, w' x y ≤ if x = v then 0 else N.w x y := fun x y => by
    by_cases hx : x = v
    · simp [hw', hx]
    · by_cases hy : y = v
      · simp only [hw', hy, or_true, if_true, if_neg hx]; exact N.nonneg _ _
      · simp [hw', hx, hy]
  have hwsymm : ∀ x y, w' x y = w' y x := fun x y => by
    simp only [hw', or_comm, N.symm x y]
  have hsplit : ∀ f : V → V → ℝ, (∀ x, f x v = 1) → (∀ y, f v y = 1) →
      ∑ x, ∑ y, N.w x y * f x y = 2 * d + ∑ x, ∑ y, w' x y * f x y := by
    intro f hf1 hf2
    have h2 : ∀ x y, N.w x y * f x y =
        (if x = v then N.w v y else 0) + (if y = v then N.w v x else 0) + w' x y * f x y := by
      intro x y
      by_cases hx : x = v
      · by_cases hy : y = v
        · simp [hw', hx, hy, hl]
        · simp [hw', hx, hy, hf2]
      · by_cases hy : y = v
        · simp [hw', hx, hy, hf1, N.symm x v]
        · simp [hw', hx, hy]
    simp only [h2, sum_add_distrib]
    have e1 : ∑ x, ∑ y, (if x = v then N.w v y else 0) = d := by
      rw [sum_comm]
      simp [hddef, Network.deg]
    have e2 : ∑ x, ∑ y, (if y = v then N.w v x else 0) = d := by
      simp [hddef, Network.deg]
    rw [e1, e2]
    ring
  have hD' : D = 2 * d + ∑ x, ∑ y, w' x y := by
    have := hsplit (fun _ _ => 1) (fun _ => rfl) (fun _ => rfl)
    simpa [hDdef, Network.deg] using this
  set r := ∑ x, ∑ y, w' x y with hr
  have hr0 : 0 ≤ r := sum_nonneg fun x _ => sum_nonneg fun y _ => hw0 x y
  have hTsum : ∑ x, (tilt N u hu e).deg x =
      2 * d + ∑ x, ∑ y, w' x y * max (u x) (u y) ^ e := by
    refine hsplit (fun x y => max (u x) (u y) ^ e) (fun x => ?_) (fun y => ?_)
    · rw [huv, max_eq_right (hu1 x), Real.one_rpow]
    · rw [huv, max_eq_left (hu1 y), Real.one_rpow]
  -- mass of `u` on the pairs that avoid `v`
  have hmass : ∑ x, ∑ y, w' x y * (u x + u y) ≤ 2 * d * k := by
    have h2 : ∑ x, ∑ y, w' x y * u x ≤ d * k := by
      have h3 : ∑ x, ∑ y, w' x y * u x ≤ ∑ x, (if x = v then 0 else N.deg x * u x) := by
        refine sum_le_sum fun x _ => ?_
        rw [← sum_mul]
        have h4 : ∑ y, w' x y ≤ if x = v then 0 else N.deg x := by
          refine (sum_le_sum fun y _ => hwle x y).trans (le_of_eq ?_)
          by_cases hx : x = v <;> simp [hx, Network.deg]
        refine (mul_le_mul_of_nonneg_right h4 (hu x).le).trans (le_of_eq ?_)
        by_cases hx : x = v <;> simp [hx]
      have h5 : ∑ x, N.deg x * u x = d + ∑ x, (if x = v then 0 else N.deg x * u x) := by
        have : ∀ x, N.deg x * u x = (if x = v then d else 0) + if x = v then 0 else N.deg x * u x :=
          fun x => by
            by_cases hx : x = v
            · simp [hx, huv, hddef]
            · simp [hx]
        rw [sum_congr rfl fun x _ => this x, sum_add_distrib, sum_ite_eq' univ v]
        simp
      have h6 : d / (1 - disc e) = d + d * k := by
        have := hq.ne'
        rw [hk]
        field_simp
        ring
      linarith
    have h7 : ∑ x, ∑ y, w' x y * u y = ∑ x, ∑ y, w' x y * u x := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hwsymm y x]
    simp only [mul_add, sum_add_distrib]
    rw [h7]
    linarith
  -- concavity on these pairs
  have hrest : ∑ x, ∑ y, w' x y * max (u x) (u y) ^ e ≤ r ^ (1 - e) * (2 * d * k) ^ e := by
    rcases hr0.eq_or_lt with hz | hpos
    · have h2 : ∀ x y, w' x y = 0 := fun x y => by
        have h3 := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => hw0 x y).1 hz.symm x
          (mem_univ x)
        exact (sum_eq_zero_iff_of_nonneg fun y _ => hw0 x y).1 h3 y (mem_univ y)
      simp only [h2, zero_mul, sum_const_zero]
      exact mul_nonneg (Real.rpow_nonneg hr0 _) (Real.rpow_nonneg (by positivity) _)
    · set A := 2 * d * k / r with hA
      have hA0 : 0 < A := by positivity
      have hAe : 0 < A ^ e := Real.rpow_pos_of_pos hA0 _
      have h2 : ∀ x y, w' x y * max (u x) (u y) ^ e ≤
          A ^ e * (e / A * (w' x y * (u x + u y)) + (1 - e) * w' x y) := by
        intro x y
        have h3 : max (u x) (u y) ^ e ≤ A ^ e * (e * ((u x + u y) / A) + (1 - e)) :=
          (Real.rpow_le_rpow (le_trans (hu x).le (le_max_left _ _))
            (max_le (by linarith [hu y]) (by linarith [hu x])) h0.le).trans
            (rpow_le_tangent h0 h1 (add_pos (hu x) (hu y)).le hA0)
        calc w' x y * max (u x) (u y) ^ e
            ≤ w' x y * (A ^ e * (e * ((u x + u y) / A) + (1 - e))) :=
              mul_le_mul_of_nonneg_left h3 (hw0 x y)
          _ = _ := by ring
      have h4 : ∑ x, ∑ y, w' x y * max (u x) (u y) ^ e ≤
          A ^ e * (e / A * (∑ x, ∑ y, w' x y * (u x + u y)) + (1 - e) * r) := by
        refine (sum_le_sum fun x _ => sum_le_sum fun y _ => h2 x y).trans (le_of_eq ?_)
        simp only [← mul_sum, sum_add_distrib]
        rw [hr]
      have h5 : e / A * (∑ x, ∑ y, w' x y * (u x + u y)) ≤ e * r := by
        refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans (le_of_eq ?_)
        rw [hA]
        field_simp
      have h6 : A ^ e * r = r ^ (1 - e) * (2 * d * k) ^ e := by
        rw [hA, Real.div_rpow (by positivity) hr0, Real.rpow_sub hpos, Real.rpow_one]
        ring
      rw [← h6]
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ hAe.le)
      linarith
  -- division by the total weight
  have hdp : d = N.prob v * D := by rw [Network.prob, div_mul_cancel₀ _ hD.ne']
  have hrp : r = (1 - 2 * N.prob v) * D := by
    have h2 : r = D - 2 * d := by linarith
    rw [h2, hdp]
    ring
  have h1p : 0 ≤ 1 - 2 * N.prob v := by
    rw [hrp] at hr0
    exact nonneg_of_mul_nonneg_left hr0 hD
  have h2p : 0 < 2 * N.prob v := by linarith
  have hDD : D ^ (1 - e) * D ^ e = D := by
    rw [← Real.rpow_add hD, sub_add_cancel, Real.rpow_one]
  have hPP : (2 * N.prob v) ^ (1 - e) * (2 * N.prob v) ^ e = 2 * N.prob v := by
    rw [← Real.rpow_add h2p, sub_add_cancel, Real.rpow_one]
  have hpe : 0 < (2 * N.prob v) ^ e := Real.rpow_pos_of_pos h2p _
  have htot : ∑ x, (tilt N u hu e).deg x ≤ (2 * N.prob v) ^ e * D := by
    rw [hTsum]
    have h3 : r ^ (1 - e) * (2 * d * k) ^ e =
        (2 * N.prob v) ^ e * (k ^ e * (1 - 2 * N.prob v) ^ (1 - e)) * D := by
      have h4 : 2 * d * k = 2 * N.prob v * k * D := by rw [hdp]; ring
      rw [h4, hrp, Real.mul_rpow h1p hD.le, Real.mul_rpow (by positivity) hD.le,
        Real.mul_rpow h2p.le hk0.le]
      calc (1 - 2 * N.prob v) ^ (1 - e) * D ^ (1 - e) *
            ((2 * N.prob v) ^ e * k ^ e * D ^ e)
          = (2 * N.prob v) ^ e * (k ^ e * (1 - 2 * N.prob v) ^ (1 - e)) * (D ^ (1 - e) * D ^ e) := by
            ring
        _ = _ := by rw [hDD]
    have h5 : 2 * d = (2 * N.prob v) ^ e * (2 * N.prob v) ^ (1 - e) * D := by
      rw [mul_comm ((2 * N.prob v) ^ e), hPP, hdp]
      ring
    have h6 := mul_le_mul_of_nonneg_left hsmall (mul_pos hpe hD).le
    calc 2 * d + ∑ x, ∑ y, w' x y * max (u x) (u y) ^ e
        ≤ 2 * d + r ^ (1 - e) * (2 * d * k) ^ e := by linarith
      _ = (2 * N.prob v) ^ e * D * ((2 * N.prob v) ^ (1 - e) +
            k ^ e * (1 - 2 * N.prob v) ^ (1 - e)) := by rw [h3, h5]; ring
      _ ≤ (2 * N.prob v) ^ e * D * 1 := h6
      _ = _ := by ring
  have hTpos : 0 < ∑ x, (tilt N u hu e).deg x := by
    rw [hTsum]
    have : 0 ≤ ∑ x, ∑ y, w' x y * max (u x) (u y) ^ e := sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (hw0 x y) (Real.rpow_nonneg (le_trans (hu x).le (le_max_left _ _)) _)
    linarith
  rw [le_div_iff₀ hTpos]
  have hc0 : 0 < (2 : ℝ) ^ (-e) * N.prob v ^ (1 - e) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hp _)
  refine (mul_le_mul_of_nonneg_left htot hc0.le).trans (le_of_eq ?_)
  have h7 : N.prob v ^ (1 - e) * N.prob v ^ e = N.prob v := by
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  have h8 : (2 : ℝ) ^ (-e) * 2 ^ e = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  rw [Real.mul_rpow zero_le_two hp.le]
  calc (2 : ℝ) ^ (-e) * N.prob v ^ (1 - e) * (2 ^ e * N.prob v ^ e * D)
      = (2 ^ (-e) * 2 ^ e) * (N.prob v ^ (1 - e) * N.prob v ^ e) * D := by ring
    _ = d := by rw [h7, h8, one_mul, ← hdp]

/-- The condition of `small_control` can hold: two vertices have `2 p = 1`. -/
theorem pair_small {e : ℝ} (h1 : e < 1) : (2 * pair.prob true) ^ (1 - e) +
    (disc e / (1 - disc e)) ^ e * (1 - 2 * pair.prob true) ^ (1 - e) ≤ 1 := by
  rw [pair_prob, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.one_rpow, sub_self,
    Real.zero_rpow (sub_pos.2 h1).ne', mul_zero, add_zero]

end BiasedWalk
