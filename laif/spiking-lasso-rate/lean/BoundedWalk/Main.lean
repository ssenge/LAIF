import BoundedWalk.Basic

namespace BoundedWalk

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma Bound.mono {V : Finset E} {K M M' : ℝ} (h : Bound V K M) (hM : M ≤ M') : Bound V K M' :=
  fun w N hw h0 => (h w N hw h0).trans (by linarith)

lemma Walk.mem_span {V : Finset E} {K : ℝ} {w : ℕ → E} {N : ℕ} (h : Walk V K w N)
    (h0 : w 0 ∈ span ℝ (V : Set E)) : ∀ t ≤ N, w t ∈ span ℝ (V : Set E) := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht
    obtain ⟨v, hv, h1, -⟩ := h t (by omega)
    rw [h1]
    exact add_mem (ih (by omega)) (subset_span (by exact_mod_cast hv))

/-- A step that leaves the slab: the norm drops below its old value. -/
lemma drop {x y v : E} {K M a R e : ℝ} (hR : ‖x‖ = R) (hM : 0 ≤ M) (ha : ‖v‖ ≤ a)
    (hy : ‖y‖ ^ 2 ≤ R ^ 2 + e * R / 2 + M ^ 2) (hd : a * ‖y - x‖ ≤ e * R / 4 + a * M)
    (hv : e * R < |inner ℝ v x|) (hK : inner ℝ v y ≤ K)
    (hbig : (M + a) ^ 2 + 2 * (K + a * M) < e * R) (hK0 : 0 ≤ K) : ‖y + v‖ < R := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hR0 : 0 ≤ R := hR ▸ norm_nonneg x
  have haM : 0 ≤ a * M := mul_nonneg ha0 hM
  have h1 : |inner ℝ v (y - x)| ≤ e * R / 4 + a * M :=
    ((abs_real_inner_le_norm v (y - x)).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))).trans hd
  rw [inner_sub_right] at h1
  have h2 := abs_le.1 h1
  have h3 : inner ℝ v x < -(e * R) := by
    rcases lt_abs.1 hv with h | h
    · nlinarith [h2.1, sq_nonneg (M + a)]
    · linarith
  have h4 : ‖y + v‖ ^ 2 = ‖y‖ ^ 2 + 2 * inner ℝ v y + ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_comm]
  have h5 : ‖v‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have h6 : ‖y + v‖ ^ 2 < R ^ 2 := by nlinarith [h2.2]
  exact lt_of_pow_lt_pow_left₀ 2 hR0 h6

lemma step (V : Finset E) {K : ℝ} (hK : 0 ≤ K)
    (ih : ∀ U ⊂ V, ∃ M, 0 ≤ M ∧ Bound U K M) : ∃ M, 0 ≤ M ∧ Bound V K M := by
  classical
  -- common constants for all proper subsets
  have ih' : ∀ U : Finset E, ∃ M, 0 ≤ M ∧ (U ⊂ V → Bound U K M) := fun U => by
    by_cases h : U ⊂ V
    · obtain ⟨M, h0, h1⟩ := ih U h
      exact ⟨M, h0, fun _ => h1⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose m hm0 hm using ih'
  choose g hg1 hg using fun U : Finset E => exists_gamma U
  obtain ⟨M, hM1, hM⟩ : ∃ M, 1 ≤ M ∧ ∀ U ⊂ V, Bound U K M := by
    refine ⟨1 + ∑ U ∈ V.powerset, m U, ?_, fun U hU => (hm U hU).mono ?_⟩
    · linarith [Finset.sum_nonneg fun U (_ : U ∈ V.powerset) => hm0 U]
    · linarith [Finset.single_le_sum (fun U _ => hm0 U) (Finset.mem_powerset.2 hU.subset)]
  obtain ⟨γ, hγ1, hγ⟩ : ∃ γ, 1 ≤ γ ∧ ∀ U ⊆ V, g U ≤ γ := by
    have hg0 : ∀ U, 0 ≤ g U := fun U => zero_le_one.trans (hg1 U)
    refine ⟨1 + ∑ U ∈ V.powerset, g U, ?_, fun U hU => ?_⟩
    · linarith [Finset.sum_nonneg fun U (_ : U ∈ V.powerset) => hg0 U]
    · linarith [Finset.single_le_sum (fun U _ => hg0 U) (Finset.mem_powerset.2 hU)]
  obtain ⟨a, ha1, ha⟩ : ∃ a, 1 ≤ a ∧ ∀ v ∈ V, ‖v‖ ≤ a := by
    refine ⟨1 + ∑ v ∈ V, ‖v‖, ?_, fun v hv => ?_⟩
    · linarith [Finset.sum_nonneg fun v (_ : v ∈ V) => norm_nonneg v]
    · linarith [Finset.single_le_sum (fun v _ => norm_nonneg v) hv]
  have haγ : 1 ≤ a * γ := one_le_mul_of_one_le_of_one_le ha1 hγ1
  have haM : 1 ≤ a * M := one_le_mul_of_one_le_of_one_le ha1 hM1
  have hγM : 1 ≤ γ * M := one_le_mul_of_one_le_of_one_le hγ1 hM1
  have hD : 1 ≤ a * γ * M := one_le_mul_of_one_le_of_one_le haγ hM1
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (8 * (a * γ * M)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδe : δ * (a * γ * M) = 1 / 8 := by rw [hδ]; field_simp
  have hδ1 : δ < 1 := by nlinarith
  have d1 : γ * δ ≤ 1 / 8 := by
    have : γ * δ * 1 ≤ γ * δ * (a * M) := mul_le_mul_of_nonneg_left haM (by positivity)
    linarith [show γ * δ * (a * M) = δ * (a * γ * M) by ring]
  have d2 : a * γ * δ ≤ 1 / 8 := by
    have : a * γ * δ * 1 ≤ a * γ * δ * M := mul_le_mul_of_nonneg_left hM1 (by positivity)
    linarith [show a * γ * δ * M = δ * (a * γ * M) by ring]
  have d3 : γ * M * δ ≤ 1 / 8 := by
    have : γ * M * δ * 1 ≤ γ * M * δ * a := mul_le_mul_of_nonneg_left ha1 (by positivity)
    linarith [show γ * M * δ * a = δ * (a * γ * M) by ring]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ ^ (V.card + 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (M + a) ^ 2 + 2 * (K + a * M) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, R0 = 1 + T / c := ⟨_, rfl⟩
  have hR01 : 1 ≤ R0 := by rw [hR0]; linarith [div_nonneg hT0 hc0.le]
  have hcR : T < c * R0 := by
    rw [hR0, mul_add, mul_div_cancel₀ _ hc0.ne']; linarith
  -- as long as the norm does not drop below its value at time `s`, it grows by at most `M`
  have exc : ∀ (w : ℕ → E) (N : ℕ), Walk V K w N → w 0 ∈ span ℝ (V : Set E) →
      R0 ≤ ‖w 0‖ → (∀ t, 0 < t → t ≤ N → ‖w 0‖ ≤ ‖w t‖) → ‖w N‖ ≤ ‖w 0‖ + M := by
    intro w N hw h0 hR hno
    obtain ⟨R, hRd⟩ : ∃ R, R = ‖w 0‖ := ⟨_, rfl⟩
    have hRpos : 0 < R := by rw [hRd]; linarith
    obtain ⟨j, hj, hgap⟩ := exists_gap V (fun v => |inner ℝ v (w 0)| / R) hδ0 hδ1
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = δ ^ (j + 1) := ⟨_, rfl⟩
    have he0 : 0 < e := by rw [he]; positivity
    have hee : δ ^ (j + 2) = δ * e := by rw [he]; ring
    have hce : c ≤ e := by
      rw [hc, he]; exact pow_le_pow_of_le_one hδ0.le hδ1.le (by omega)
    have hbig : (M + a) ^ 2 + 2 * (K + a * M) < e * R := by
      rw [← hT]
      calc T < c * R0 := hcR
        _ ≤ e * R := mul_le_mul hce (hRd ▸ hR) (by linarith) he0.le
    let U := V.filter fun v => |inner ℝ v (w 0)| ≤ δ * e * R
    have hUV : U ⊆ V := Finset.filter_subset _ _
    have hP : ‖(span ℝ (U : Set E)).starProjection (w 0)‖ ≤ γ * (δ * e * R) :=
      (hg U (w 0) (δ * e * R) (by positivity) fun u hu => (Finset.mem_filter.1 hu).2).trans
        (mul_le_mul_of_nonneg_right (hγ U hUV) (by positivity))
    have heR : 0 < e * R := by positivity
    have he1 : e ≤ 1 := by rw [he]; exact pow_le_one₀ hδ0.le hδ1.le
    have hU : U ⊂ V := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨hUV, fun hE => ?_⟩
      rw [hE, Submodule.starProjection_eq_self_iff.2 h0, ← hRd] at hP
      nlinarith [mul_le_mul_of_nonneg_right d1 heR.le, mul_le_mul_of_nonneg_right he1 hRpos.le]
    have hout : ∀ v ∈ V, v ∉ U → e * R < |inner ℝ v (w 0)| := by
      intro v hv hvU
      rcases hgap v hv with h | h
      · refine absurd (Finset.mem_filter.2 ⟨hv, ?_⟩) hvU
        rw [hee] at h
        exact (div_le_iff₀ hRpos).1 h
      · rw [← he] at h
        exact (lt_div_iff₀ hRpos).1 h
    have hwU : ∀ n ≤ N, Walk U K w n := by
      intro n
      induction n with
      | zero => intro _ t ht; omega
      | succ n ihn =>
        intro hn
        have hw' := ihn (by omega)
        obtain ⟨v, hv, h1, h2⟩ := hw n (by omega)
        have hvU : v ∈ U := by
          by_contra hvU
          obtain ⟨-, n2, n3⟩ := near (by linarith) (hM U hU) hw' hP
          rw [← hRd] at n2
          have := drop hRd.symm (by linarith) (ha v hv) (e := e) (y := w n)
            (by nlinarith [mul_le_mul_of_nonneg_right d3 heR.le])
            (by nlinarith [mul_le_mul_of_nonneg_left n3 (by linarith : (0 : ℝ) ≤ a),
              mul_le_mul_of_nonneg_right d2 heR.le])
            (hout v hv hvU) h2 hbig hK
          have h5 := hno (n + 1) (by omega) hn
          rw [h1, ← hRd] at h5
          linarith
        intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
        · exact hw' t h
        · subst h; exact ⟨v, hvU, h1, h2⟩
    exact (near (by linarith) (hM U hU) (hwU N le_rfl) hP).1
  -- the last time at which the norm is at most `B`
  refine ⟨R0 + a + M, by linarith, fun w N hw h0 => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ‖w 0‖ + R0 + a := ⟨_, rfl⟩
  have hw0 := norm_nonneg (w 0)
  let s := Nat.findGreatest (fun t => ‖w t‖ ≤ B) N
  have hsN : s ≤ N := Nat.findGreatest_le _
  have hsB : ‖w s‖ ≤ B :=
    Nat.findGreatest_spec (P := fun t => ‖w t‖ ≤ B) (Nat.zero_le N) (by linarith)
  have hs : ∀ t, s < t → t ≤ N → B < ‖w t‖ := fun t h1 h2 =>
    not_le.1 (Nat.findGreatest_is_greatest h1 h2)
  rcases hsN.eq_or_lt with h | h
  · rw [← h]; linarith
  · have hsR : R0 ≤ ‖w s‖ := by
      by_contra hlt
      push Not at hlt
      obtain ⟨v, hv, h1, -⟩ := hw s h
      have h2 := hs (s + 1) (by omega) (by omega)
      rw [h1] at h2
      linarith [norm_add_le (w s) v, ha v hv]
    have h3 := exc (fun i => w (s + i)) (N - s)
      (fun t ht => by simpa [add_assoc] using hw (s + t) (by omega))
      (by simpa using hw.mem_span h0 s hsN) (by simpa using hsR)
      (fun t h1 h2 => by
        have := hs (s + t) (by omega) (by omega)
        simp only [add_zero]
        linarith)
    simp only [add_zero, Nat.add_sub_cancel' hsN] at h3
    linarith

/-- **Bounded walks, full steps.** The norm of a walk that adds `v ∈ V` only when
`⟪v, w⟫ ≤ K` exceeds its first value by at most a constant that depends only on `V` and `K`. -/
theorem exists_bound (V : Finset E) {K : ℝ} (hK : 0 ≤ K) :
    ∃ M, 0 ≤ M ∧ ∀ (w : ℕ → E) (N : ℕ), Walk V K w N → ‖w N‖ ≤ ‖w 0‖ + M := by
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ Bound V K M := by
    induction V using Finset.strongInduction with
    | H V ih => exact step V hK ih
  refine ⟨M, hM0, fun w N hw => ?_⟩
  exact (near (c := ‖(span ℝ (V : Set E)).starProjection (w 0)‖) (γ := 1) hM0 hM hw
    (by simp)).1

/-- A walk whose steps may be shortened by factors in `[0, 1]`. -/
def PartialWalk (V : Finset E) (K : ℝ) (w : ℕ → E) (N : ℕ) : Prop :=
  ∀ t < N, ∃ v ∈ V, ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ w (t + 1) = w t + l • v ∧ inner ℝ v (w t) ≤ K

/-- **Bounded walks, partial steps.** -/
theorem exists_bound_partial (V : Finset E) {K : ℝ} (hK : 0 ≤ K) :
    ∃ M, 0 ≤ M ∧ ∀ (w : ℕ → E) (N : ℕ), PartialWalk V K w N → ‖w N‖ ≤ ‖w 0‖ + M := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ v ∈ V, ‖v‖ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun v _ => norm_nonneg v
  obtain ⟨M, hM0, hM⟩ := exists_bound V (K := K + S * S) (by positivity)
  refine ⟨M + S, by positivity, fun w N hw => ?_⟩
  -- a full walk `u` of length `n` and remainders `r v` in `[0, 1)`
  have key : ∀ t ≤ N, ∃ (u : ℕ → E) (n : ℕ) (r : E → ℝ), Walk V (K + S * S) u n ∧ u 0 = w 0 ∧
      (∀ v, 0 ≤ r v ∧ r v < 1) ∧ w t = u n + ∑ v ∈ V, r v • v := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ => w 0, 0, fun _ => 0, fun t ht => by omega, rfl,
        fun _ => ⟨le_rfl, one_pos⟩, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨u, n, r, hu, hu0, hr, he⟩ := ih (by omega)
      obtain ⟨v, hv, l, hl0, hl1, h1, h2⟩ := hw t (by omega)
      have hsum : ∀ x : ℝ, ∑ y ∈ V, (Function.update r v x) y • y
          = ∑ y ∈ V, r y • y + (x - r v) • v := by
        intro x
        rw [← Finset.add_sum_erase V _ hv, ← Finset.add_sum_erase V (fun y => r y • y) hv]
        have : ∑ y ∈ V.erase v, (Function.update r v x) y • y = ∑ y ∈ V.erase v, r y • y :=
          Finset.sum_congr rfl fun y hy => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
        rw [this, Function.update_self, sub_smul]
        abel
      by_cases hlt : r v + l < 1
      · refine ⟨u, n, Function.update r v (r v + l), hu, hu0, fun y => ?_, ?_⟩
        · by_cases hy : y = v
          · subst hy; rw [Function.update_self]; exact ⟨by linarith [(hr y).1], hlt⟩
          · rw [Function.update_of_ne hy]; exact hr y
        · rw [h1, he, hsum, add_sub_cancel_left, add_assoc]
      · refine ⟨fun i => if i ≤ n then u i else u n + v, n + 1,
          Function.update r v (r v + l - 1), ?_, by simpa using hu0, fun y => ?_, ?_⟩
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
          · obtain ⟨y, hy, h3, h4⟩ := hu i h
            refine ⟨y, hy, ?_, ?_⟩
            · simp only [if_pos (show i + 1 ≤ n by omega), if_pos h.le, h3]
            · simpa only [if_pos h.le] using h4
          · subst h
            refine ⟨v, hv, by simp, ?_⟩
            simp only [le_refl, if_true]
            have h5 : ‖∑ y ∈ V, r y • y‖ ≤ S := by
              rw [hS]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr y).1]
              exact mul_le_of_le_one_left (norm_nonneg _) (hr y).2.le
            have h6 : ‖v‖ ≤ S := by
              rw [hS]; exact Finset.single_le_sum (fun y _ => norm_nonneg y) hv
            have h7 : u i = w t - ∑ y ∈ V, r y • y := by rw [he]; abel
            rw [h7, inner_sub_right]
            have h8 := (abs_real_inner_le_norm v (∑ y ∈ V, r y • y)).trans
              (mul_le_mul h6 h5 (norm_nonneg _) hS0)
            linarith [(abs_le.1 h8).1]
        · by_cases hy : y = v
          · subst hy; rw [Function.update_self]
            exact ⟨by linarith, by linarith [(hr y).2]⟩
          · rw [Function.update_of_ne hy]; exact hr y
        · rw [h1, he, hsum]
          simp only [show ¬ (n + 1 ≤ n) by omega, if_false]
          rw [show r v + l - 1 - r v = l - 1 by ring, sub_smul, one_smul]
          abel
  obtain ⟨u, n, r, hu, hu0, hr, he⟩ := key N le_rfl
  have h1 := hM u n hu
  have h5 : ‖∑ y ∈ V, r y • y‖ ≤ S := by
    rw [hS]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr y).2.le
  rw [he]
  rw [hu0] at h1
  linarith [norm_add_le (u n) (∑ y ∈ V, r y • y)]

/-- The condition on the inner products is needed: without it a walk can leave every ball. -/
theorem unbounded_without_condition (v : E) (hv : v ≠ 0) (M : ℝ) :
    ∃ (w : ℕ → E) (N : ℕ), (∀ t < N, w (t + 1) = w t + v) ∧ ‖w 0‖ + M < ‖w N‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ‖v‖)
  refine ⟨fun t => (t : ℝ) • v, n, fun t _ => by simp [add_smul], ?_⟩
  have := (div_lt_iff₀ (norm_pos_iff.2 hv)).1 hn
  simpa [norm_smul] using this

/-- Walks of every length exist: in dimension one, steps `1` and `-1` in turn, with `K = 0`. -/
theorem exists_walk (N : ℕ) :
    Walk ({1, -1} : Finset ℝ) 0 (fun t => if Even t then 0 else 1) N := by
  intro t _
  by_cases h : Even t
  · exact ⟨1, by simp, by simp [h, Nat.even_add_one], by simp [h]⟩
  · exact ⟨-1, by simp, by simp [h, Nat.even_add_one], by simp [h]⟩

end BoundedWalk
