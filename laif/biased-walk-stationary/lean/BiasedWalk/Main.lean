import BiasedWalk.Basic

/-! # The main theorem, and the network with two vertices -/

open Finset

namespace BiasedWalk

variable {V : Type*} [Fintype V]

/-- New edge weights: the old weight times the larger of the two values of `u`, to the power `ε`. -/
noncomputable def tilt (N : Network V) (u : V → ℝ) (hu : ∀ x, 0 < u x) (ε : ℝ) : Network V where
  w x y := N.w x y * max (u x) (u y) ^ ε
  symm x y := by rw [N.symm x y, max_comm]
  nonneg x y := mul_nonneg (N.nonneg x y)
    (Real.rpow_nonneg (le_trans (hu x).le (le_max_left _ _)) _)

/-- The base `(1 - ε) ^ (1 / ε)` of the discount. -/
noncomputable def disc (ε : ℝ) : ℝ := (1 - ε) ^ (1 / ε)

lemma disc_pos {ε : ℝ} (h1 : ε < 1) : 0 < disc ε := Real.rpow_pos_of_pos (sub_pos.2 h1) _

lemma disc_lt_one {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : disc ε < 1 :=
  Real.rpow_lt_one (sub_pos.2 h1).le (by linarith) (by positivity)

lemma disc_rpow {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : disc ε ^ ε = 1 - ε := by
  rw [disc, ← Real.rpow_mul (sub_pos.2 h1).le, one_div, inv_mul_cancel₀ h0.ne', Real.rpow_one]

lemma disc_le_exp {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : disc ε ≤ Real.exp (-1) := by
  have hs : 0 < 1 - ε := sub_pos.2 h1
  rw [disc, Real.rpow_def_of_pos hs]
  refine Real.exp_le_exp.2 ?_
  have h := Real.log_le_sub_one_of_pos hs
  rw [mul_one_div, div_le_iff₀ h0]
  linarith

/-- With at least two vertices, every vertex of a connected network has positive weight. -/
lemma deg_pos_of_connected [Nontrivial V] (N : Network V) (hc : N.Connected) (x : V) :
    0 < N.deg x := by
  obtain ⟨y, hy⟩ := exists_ne x
  rcases Relation.ReflTransGen.cases_head (hc x y) with h | ⟨c, hxc, _⟩
  · exact absurd h.symm hy
  · exact lt_of_lt_of_le hxc
      (single_le_sum (f := fun y => N.w x y) (fun y _ => N.nonneg x y) (mem_univ c))

section Tilt

variable {N : Network V} {u : V → ℝ} {ε : ℝ}

lemma tilt_connected (hu : ∀ x, 0 < u x) (hc : N.Connected) : (tilt N u hu ε).Connected := by
  intro x y
  induction hc x y with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    exact ih.tail (mul_pos hab
      (Real.rpow_pos_of_pos (lt_of_lt_of_le (hu a) (le_max_left _ _)) _))

lemma le_tilt_deg (hu : ∀ x, 0 < u x) (h0 : 0 < ε) (x : V) :
    N.deg x * u x ^ ε ≤ (tilt N u hu ε).deg x := by
  simp only [Network.deg, sum_mul]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hu x).le (le_max_left _ _) h0.le) (N.nonneg x y)

/-- The total weight at `x` grows by at most the factor `1 / (1 - ε)` compared with `deg x * u x ^ ε`. -/
lemma tilt_deg_le (hu : ∀ x, 0 < u x) (h0 : 0 < ε) (h1 : ε < 1) (x : V)
    (hm : disc ε * ∑ y, N.w x y * u y ≤ N.deg x * u x) :
    (1 - ε) * (tilt N u hu ε).deg x ≤ N.deg x * u x ^ ε := by
  have hs : 0 < 1 - ε := sub_pos.2 h1
  have hx := hu x
  have hxe : 0 < u x ^ ε := Real.rpow_pos_of_pos hx _
  have hc : 0 < ε / (1 - ε) := div_pos h0 hs
  have key : ∀ y, max (u x) (u y) ^ ε ≤ u x ^ ε * (1 + ε / (1 - ε) * (disc ε * (u y / u x))) := by
    intro y
    have hr : 0 ≤ u y / u x := (div_pos (hu y) hx).le
    rcases le_total (u y) (u x) with h | h
    · rw [max_eq_left h]
      refine le_mul_of_one_le_right hxe.le ?_
      have := mul_nonneg hc.le (mul_nonneg (disc_pos h1).le hr)
      linarith
    · rw [max_eq_right h]
      calc u y ^ ε = (u x * (u y / u x)) ^ ε := by rw [mul_div_cancel₀ _ hx.ne']
        _ = u x ^ ε * (u y / u x) ^ ε := Real.mul_rpow hx.le hr
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (rpow_le_of_rpow_eq h0 h1 (disc_pos h1).le hr (disc_rpow h0 h1)) hxe.le
  have h2 : (tilt N u hu ε).deg x ≤
      u x ^ ε * (N.deg x + ε / (1 - ε) * (disc ε * ∑ y, N.w x y * u y) / u x) := by
    calc (tilt N u hu ε).deg x
        ≤ ∑ y, N.w x y * (u x ^ ε * (1 + ε / (1 - ε) * (disc ε * (u y / u x)))) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (key y) (N.nonneg x y)
      _ = _ := by
          simp only [Network.deg, mul_sum, sum_div, ← sum_add_distrib]
          exact sum_congr rfl fun y _ => by ring
  have h3 : ε / (1 - ε) * (disc ε * ∑ y, N.w x y * u y) / u x ≤ ε / (1 - ε) * N.deg x := by
    rw [div_le_iff₀ hx, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm hc.le
  have h4 : (tilt N u hu ε).deg x ≤ u x ^ ε * (N.deg x + ε / (1 - ε) * N.deg x) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith) hxe.le)
  calc (1 - ε) * (tilt N u hu ε).deg x
      ≤ (1 - ε) * (u x ^ ε * (N.deg x + ε / (1 - ε) * N.deg x)) :=
        mul_le_mul_of_nonneg_left h4 hs.le
    _ = N.deg x * u x ^ ε := by
        field_simp
        ring

/-- The total new weight, by concavity of `t ↦ t ^ ε`. -/
lemma tilt_total_le (hu : ∀ x, 0 < u x) (h0 : 0 < ε) (h1 : ε < 1) {A : ℝ} (hA : 0 < A)
    (hm : 2 * ∑ x, N.deg x * u x ≤ A * ∑ x, N.deg x) :
    ∑ x, (tilt N u hu ε).deg x ≤ A ^ ε * ∑ x, N.deg x := by
  have hAe : 0 < A ^ ε := Real.rpow_pos_of_pos hA _
  have h2 : ∀ x y, N.w x y * max (u x) (u y) ^ ε ≤
      A ^ ε * (ε / A * (N.w x y * u x + N.w x y * u y) + (1 - ε) * N.w x y) := by
    intro x y
    have hs : 0 ≤ u x + u y := (add_pos (hu x) (hu y)).le
    have h3 : max (u x) (u y) ^ ε ≤ A ^ ε * (ε * ((u x + u y) / A) + (1 - ε)) :=
      (Real.rpow_le_rpow (le_trans (hu x).le (le_max_left _ _))
        (max_le (by linarith [hu y]) (by linarith [hu x])) h0.le).trans
        (rpow_le_tangent h0 h1 hs hA)
    calc N.w x y * max (u x) (u y) ^ ε
        ≤ N.w x y * (A ^ ε * (ε * ((u x + u y) / A) + (1 - ε))) :=
          mul_le_mul_of_nonneg_left h3 (N.nonneg x y)
      _ = _ := by ring
  have e1 : ∑ x, ∑ y, N.w x y * u x = ∑ x, N.deg x * u x :=
    sum_congr rfl fun x _ => by rw [Network.deg, sum_mul]
  have e2 : ∑ x, ∑ y, N.w x y * u y = ∑ x, N.deg x * u x := by
    rw [sum_comm, ← e1]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [N.symm y x]
  calc ∑ x, (tilt N u hu ε).deg x
      ≤ ∑ x, ∑ y, A ^ ε * (ε / A * (N.w x y * u x + N.w x y * u y) + (1 - ε) * N.w x y) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => h2 x y
    _ = A ^ ε * (ε / A * (2 * ∑ x, N.deg x * u x) + (1 - ε) * ∑ x, N.deg x) := by
        simp only [← mul_sum, sum_add_distrib]
        rw [e1, e2]
        simp only [Network.deg]
        ring
    _ ≤ A ^ ε * (ε / A * (A * ∑ x, N.deg x) + (1 - ε) * ∑ x, N.deg x) := by
        refine mul_le_mul_of_nonneg_left ?_ hAe.le
        have := mul_le_mul_of_nonneg_left hm (div_pos h0 hA).le
        linarith
    _ = A ^ ε * ∑ x, N.deg x := by
        field_simp
        ring

end Tilt

/-- **Main theorem.** On every connected network, for every vertex `v` and every `0 < ε < 1`, the controller
has a rule under which the biased walk has a stationary distribution, and every stationary distribution gives
`v` at least `((1 - q) / 2) ^ ε * p ^ (1 - ε)`, where `q = (1 - ε) ^ (1 / ε)` and `p` is the stationary
probability of `v` without control. -/
theorem exists_control (N : Network V) (hc : N.Connected) (hd : ∀ x, 0 < N.deg x) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) (v : V) :
    ∃ K, N.IsControl K ∧ (∃ μ, IsStat (N.mix ε K) μ) ∧
      ∀ μ, IsStat (N.mix ε K) μ → ((1 - disc ε) / 2) ^ ε * N.prob v ^ (1 - ε) ≤ μ v := by
  classical
  have : Nonempty V := ⟨v⟩
  have hs : 0 < 1 - ε := sub_pos.2 h1
  have hq : 0 < 1 - disc ε := sub_pos.2 (disc_lt_one h0 h1)
  have hD : 0 < ∑ x, N.deg x := sum_pos (fun x _ => hd x) univ_nonempty
  obtain ⟨u, hu, hu1, huv, hum, hut⟩ :=
    exists_potential hc hd (disc_pos h1) (disc_lt_one h0 h1) v
  set T := tilt N u hu ε with hT
  have hTd : ∀ x, 0 < T.deg x := fun x =>
    lt_of_lt_of_le (mul_pos (hd x) (Real.rpow_pos_of_pos (hu x) _)) (le_tilt_deg hu h0 x)
  have hTc : T.Connected := tilt_connected hu hc
  have hstep : ∀ x y, (1 - ε) * N.step x y ≤ T.step x y := by
    intro x y
    have h2 : N.w x y * u x ^ ε ≤ T.w x y := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hu x).le (le_max_left _ _) h0.le) (N.nonneg x y)
    have h3 := tilt_deg_le hu h0 h1 x (hum x)
    simp only [Network.step]
    rw [← mul_div_assoc, div_le_div_iff₀ (hd x) (hTd x)]
    calc (1 - ε) * N.w x y * T.deg x = N.w x y * ((1 - ε) * T.deg x) := by ring
      _ ≤ N.w x y * (N.deg x * u x ^ ε) := mul_le_mul_of_nonneg_left h3 (N.nonneg x y)
      _ = N.w x y * u x ^ ε * N.deg x := by ring
      _ ≤ T.w x y * N.deg x := mul_le_mul_of_nonneg_right h2 (hd x).le
  have hmix : N.mix ε (fun x y => (T.step x y - (1 - ε) * N.step x y) / ε) = T.step := by
    funext x y
    simp only [Network.mix]
    rw [mul_div_cancel₀ _ h0.ne']
    ring
  refine ⟨fun x y => (T.step x y - (1 - ε) * N.step x y) / ε, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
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
    rw [stat_eq T hTc hTd hμ v]
    have hv : T.deg v = N.deg v := by
      refine sum_congr rfl fun y _ => ?_
      show N.w v y * max (u v) (u y) ^ ε = N.w v y
      rw [huv, max_eq_left (hu1 y), Real.one_rpow, mul_one]
    have hp : 0 < N.prob v := div_pos (hd v) hD
    have hB : 0 < (1 - disc ε) / 2 := by linarith
    have hA : 0 < N.prob v / ((1 - disc ε) / 2) := div_pos hp hB
    have htot : ∑ x, T.deg x ≤ (N.prob v / ((1 - disc ε) / 2)) ^ ε * ∑ x, N.deg x := by
      refine tilt_total_le hu h0 h1 hA ?_
      refine (mul_le_mul_of_nonneg_left hut zero_le_two).trans (le_of_eq ?_)
      have := hD.ne'
      have := hq.ne'
      simp only [Network.prob]
      field_simp
    have hTD : 0 < ∑ x, T.deg x := sum_pos (fun x _ => hTd x) univ_nonempty
    have e : ((1 - disc ε) / 2) ^ ε * N.prob v ^ (1 - ε) =
        N.deg v / ((N.prob v / ((1 - disc ε) / 2)) ^ ε * ∑ x, N.deg x) := by
      have hBe := (Real.rpow_pos_of_pos hB ε).ne'
      have hpe := (Real.rpow_pos_of_pos hp ε).ne'
      have hN : N.deg v = N.prob v * ∑ x, N.deg x := by
        rw [Network.prob, div_mul_cancel₀ _ hD.ne']
      rw [Real.div_rpow hp.le hB.le, Real.rpow_sub hp, Real.rpow_one, hN]
      have := hD.ne'
      field_simp
    have hTp : T.prob v = N.deg v / ∑ x, T.deg x := by rw [Network.prob, hv]
    rw [e, hTp]
    exact div_le_div_of_nonneg_left (hd v).le hTD htot

/-- The same with the universal constant `(1 - 1 / e) / 2`. -/
theorem exists_control_universal (N : Network V) (hc : N.Connected) (hd : ∀ x, 0 < N.deg x) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) (v : V) :
    ∃ K, N.IsControl K ∧ (∃ μ, IsStat (N.mix ε K) μ) ∧
      ∀ μ, IsStat (N.mix ε K) μ → (1 - Real.exp (-1)) / 2 * N.prob v ^ (1 - ε) ≤ μ v := by
  obtain ⟨K, hK, hμ, h⟩ := exists_control N hc hd h0 h1 v
  refine ⟨K, hK, hμ, fun μ hm => le_trans ?_ (h μ hm)⟩
  have hp : 0 ≤ N.prob v := div_nonneg (hd v).le (sum_nonneg fun x _ => (hd x).le)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp _)
  have h2 := disc_le_exp h0 h1
  have h3 := disc_lt_one h0 h1
  have h4 := disc_pos h1
  have h5 : (1 - disc ε) / 2 ≤ ((1 - disc ε) / 2) ^ ε := by
    have := Real.rpow_le_rpow_of_exponent_ge (x := (1 - disc ε) / 2) (by linarith) (by linarith) h1.le
    rwa [Real.rpow_one] at this
  linarith

theorem const_gt : (0.316 : ℝ) < (1 - Real.exp (-1)) / 2 := by
  have h := Real.exp_one_gt_d9
  have h2 : Real.exp (-1) < 0.368 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    refine lt_trans ?_ h
    norm_num
  linarith

/-! ### Two vertices: the hypotheses can hold, and no constant above `1 / 2` is possible -/

/-- Two vertices joined by one edge. -/
def pair : Network Bool where
  w x y := if x = y then 0 else 1
  symm x y := by simp only [eq_comm]
  nonneg x y := by split_ifs <;> norm_num

lemma pair_deg (x : Bool) : pair.deg x = 1 := by
  cases x <;> simp [Network.deg, pair]

lemma pair_connected : pair.Connected := by
  intro x y
  by_cases h : x = y
  · rw [h]
  · exact Relation.ReflTransGen.single (by simp [pair, h])

lemma pair_prob (v : Bool) : pair.prob v = 1 / 2 := by
  simp only [Network.prob, pair_deg, Fintype.sum_bool]
  norm_num

/-- On two vertices no rule changes the stationary probability `1 / 2`. -/
theorem pair_stat {ε : ℝ} {K : Bool → Bool → ℝ} (hK : pair.IsControl K) {μ : Bool → ℝ}
    (hμ : IsStat (pair.mix ε K) μ) (v : Bool) : μ v = 1 / 2 := by
  have a := hK.support true true (by simp [pair])
  have b := hK.support false false (by simp [pair])
  have c := hK.sum_one true
  have d := hK.sum_one false
  have e := hμ.inv true
  have f := hμ.sum_one
  rw [Fintype.sum_bool] at c d e f
  rw [a, zero_add] at c
  rw [b, add_zero] at d
  simp only [Network.mix, Network.step, pair_deg, a, d] at e
  simp [pair] at e
  cases v <;> linarith

/-- A constant `c` that works for two vertices and all `ε` is at most `1 / 2`. -/
theorem const_le_half {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ K, pair.IsControl K ∧ ∃ μ, IsStat (pair.mix ε K) μ ∧
      c * pair.prob true ^ (1 - ε) ≤ μ true) : c ≤ 1 / 2 := by
  by_contra hc
  push_neg at hc
  have hb : ∀ ε : ℝ, 0 < ε → ε < 1 → c * (1 / 2 : ℝ) ^ (1 - ε) ≤ 1 / 2 := by
    intro ε h0 h1
    obtain ⟨K, hK, μ, hμ, hle⟩ := h ε h0 h1
    rwa [pair_stat hK hμ, pair_prob] at hle
  have hl : Filter.Tendsto (fun ε : ℝ => c * (1 / 2 : ℝ) ^ (1 - ε)) (nhdsWithin 1 (Set.Iio 1))
      (nhds (c * (1 / 2 : ℝ) ^ (1 - 1 : ℝ))) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine ContinuousAt.tendsto ?_
    have : Continuous fun ε : ℝ => c * (1 / 2 : ℝ) ^ (1 - ε) :=
      continuous_const.mul (Real.continuous_const_rpow (by norm_num) |>.comp
        (continuous_const.sub continuous_id))
    exact this.continuousAt
  rw [sub_self, Real.rpow_zero, mul_one] at hl
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 1 (Set.Iio 1), c * (1 / 2 : ℝ) ^ (1 - ε) ≤ 1 / 2 := by
    have hpos : ∀ᶠ ε : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < ε :=
      nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    filter_upwards [hpos, self_mem_nhdsWithin] with ε h0 h1
    exact hb ε h0 h1
  exact absurd (le_of_tendsto hl hev) (not_le.2 hc)

end BiasedWalk
