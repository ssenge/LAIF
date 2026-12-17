import Mathlib

/-!
# Cost calculus: bounds of the form `n ^ (e + o(1)) * poly(L)`

Here `L = log q + 2` stands for the size of the field. A cost function `F n L` has the bound `Bnd e F` when for
every `η > 0` there is a constant `K` with `F n L ≤ K * n ^ (e + η) * L ^ C` for all `n ≥ 1`, `L ≥ 2`, with
`C` independent of `η`. This is the precise meaning of `n ^ (e + o(1)) * poly(log q)` with the `o(1)` and the
polynomial independent of `q`.

* `Bnd.add`, `Bnd.mul`, `Bnd.mono_exp`, `Bnd.of_le`: closure properties.
* `bnd_polylog`: `(log₂ n + 2) ^ k` is `n ^ o(1)`.
* `exists_eps_of_bnd`: a bound `Bnd e F` yields one function `ε(n) → 0` with `F n L ≤ n ^ (e + ε n) * L ^ C`.
* `repeatCost_eq`: a procedure repeated until it succeeds, each attempt costing at most `T` and succeeding with
  probability at least `p`, has expected cost at most `T / p`.
-/

namespace U05C2
open Filter Topology

/-- `F n L` is at most `n ^ (e + o(1)) * L ^ C`, with `o(1)` and `C` independent of `L`. -/
def Bnd (e : ℝ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∃ C : ℕ, ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ L : ℝ, 2 ≤ L →
    0 ≤ F n L ∧ F n L ≤ K * (n : ℝ) ^ (e + η) * L ^ C

theorem Bnd.mono_exp {e e' : ℝ} {F : ℕ → ℝ → ℝ} (h : Bnd e F) (he : e ≤ e') : Bnd e' F := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun η hη => ?_⟩
  obtain ⟨K, hK, hF⟩ := hC η hη
  refine ⟨K, hK, fun n hn L hL => ⟨(hF n hn L hL).1, (hF n hn L hL).2.trans ?_⟩⟩
  have : (n : ℝ) ^ (e + η) ≤ (n : ℝ) ^ (e' + η) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have hL' : 0 ≤ L ^ C := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hK]

theorem Bnd.of_le {e : ℝ} {F G : ℕ → ℝ → ℝ} (h : Bnd e G) (h0 : ∀ n L, 0 ≤ F n L)
    (hle : ∀ n L, 1 ≤ n → 2 ≤ L → F n L ≤ G n L) : Bnd e F := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun η hη => ?_⟩
  obtain ⟨K, hK, hG⟩ := hC η hη
  exact ⟨K, hK, fun n hn L hL => ⟨h0 n L, (hle n L hn hL).trans (hG n hn L hL).2⟩⟩

theorem Bnd.add {e : ℝ} {F G : ℕ → ℝ → ℝ} (hF : Bnd e F) (hG : Bnd e G) :
    Bnd e (fun n L => F n L + G n L) := by
  obtain ⟨C1, h1⟩ := hF
  obtain ⟨C2, h2⟩ := hG
  refine ⟨max C1 C2, fun η hη => ?_⟩
  obtain ⟨K1, hK1, a1⟩ := h1 η hη
  obtain ⟨K2, hK2, a2⟩ := h2 η hη
  refine ⟨K1 + K2, by positivity, fun n hn L hL => ?_⟩
  obtain ⟨p1, q1⟩ := a1 n hn L hL
  obtain ⟨p2, q2⟩ := a2 n hn L hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have l1 : L ^ C1 ≤ L ^ (max C1 C2) := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have l2 : L ^ C2 ≤ L ^ (max C1 C2) := pow_le_pow_right₀ hL1 (le_max_right _ _)
  have hn' : (0 : ℝ) ≤ (n : ℝ) ^ (e + η) := by positivity
  refine ⟨add_nonneg p1 p2, ?_⟩
  calc F n L + G n L ≤ K1 * (n : ℝ) ^ (e + η) * L ^ C1 + K2 * (n : ℝ) ^ (e + η) * L ^ C2 := add_le_add q1 q2
    _ ≤ K1 * (n : ℝ) ^ (e + η) * L ^ (max C1 C2) + K2 * (n : ℝ) ^ (e + η) * L ^ (max C1 C2) := by
        gcongr
    _ = _ := by ring

theorem Bnd.mul {e1 e2 : ℝ} {F G : ℕ → ℝ → ℝ} (hF : Bnd e1 F) (hG : Bnd e2 G) :
    Bnd (e1 + e2) (fun n L => F n L * G n L) := by
  obtain ⟨C1, h1⟩ := hF
  obtain ⟨C2, h2⟩ := hG
  refine ⟨C1 + C2, fun η hη => ?_⟩
  obtain ⟨K1, hK1, a1⟩ := h1 (η / 2) (by positivity)
  obtain ⟨K2, hK2, a2⟩ := h2 (η / 2) (by positivity)
  refine ⟨K1 * K2, by positivity, fun n hn L hL => ?_⟩
  obtain ⟨p1, q1⟩ := a1 n hn L hL
  obtain ⟨p2, q2⟩ := a2 n hn L hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨mul_nonneg p1 p2, ?_⟩
  calc F n L * G n L ≤ (K1 * (n : ℝ) ^ (e1 + η / 2) * L ^ C1) * (K2 * (n : ℝ) ^ (e2 + η / 2) * L ^ C2) :=
        mul_le_mul q1 q2 p2 (by positivity)
    _ = K1 * K2 * (n : ℝ) ^ (e1 + e2 + η) * L ^ (C1 + C2) := by
        rw [pow_add]
        have : (n : ℝ) ^ (e1 + e2 + η) = (n : ℝ) ^ (e1 + η / 2) * (n : ℝ) ^ (e2 + η / 2) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        rw [this]; ring

theorem Bnd.const_mul {e : ℝ} {F : ℕ → ℝ → ℝ} (c : ℝ) (hc : 0 ≤ c) (hF : Bnd e F) :
    Bnd e (fun n L => c * F n L) := by
  obtain ⟨C, h⟩ := hF
  refine ⟨C, fun η hη => ?_⟩
  obtain ⟨K, hK, a⟩ := h η hη
  exact ⟨c * K, by positivity, fun n hn L hL => ⟨mul_nonneg hc (a n hn L hL).1, by
    have := mul_le_mul_of_nonneg_left (a n hn L hL).2 hc
    linarith [this, show c * (K * (n : ℝ) ^ (e + η) * L ^ C) = c * K * (n : ℝ) ^ (e + η) * L ^ C by ring]⟩⟩

/-- The constants are bounded. -/
theorem bnd_const (c : ℝ) (hc : 0 ≤ c) : Bnd 0 (fun _ _ => c) := by
  refine ⟨0, fun η hη => ⟨c, hc, fun n hn L hL => ⟨hc, ?_⟩⟩⟩
  have : (1 : ℝ) ≤ (n : ℝ) ^ (0 + η) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
  simp only [pow_zero, mul_one]
  nlinarith

/-- A power of `L`. -/
theorem bnd_powL (k : ℕ) : Bnd 0 (fun _ L => L ^ k) := by
  refine ⟨k, fun η hη => ⟨1, zero_le_one, fun n hn L hL => ⟨by positivity, ?_⟩⟩⟩
  have : (1 : ℝ) ≤ (n : ℝ) ^ (0 + η) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ L) k]

/-- A real power of `n`. -/
theorem bnd_rpow (e : ℝ) : Bnd e (fun n _ => (n : ℝ) ^ e) := by
  refine ⟨0, fun η hη => ⟨1, zero_le_one, fun n hn L hL => ⟨by positivity, ?_⟩⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (n : ℝ) ^ e ≤ (n : ℝ) ^ (e + η) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  simpa using this

/-- `Nat.log 2 n + 2` is at most a constant times `n ^ a`. -/
theorem natlog_le_rpow {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.log 2 n : ℝ) + 2) ≤ (2 / a + 2) * (n : ℝ) ^ a := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb n 2
  have hl2 : Real.log 2 > 0.69 := by
    have := Real.log_two_gt_d9; linarith
  have h2 : Real.logb 2 n ≤ 2 * Real.log n := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have := Real.log_nonneg hn0
    nlinarith
  have h3 : Real.log n ≤ (n : ℝ) ^ a / a := Real.log_le_rpow_div (by linarith) ha
  have h4 : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow hn0 ha.le
  have h5 : (n : ℝ) ^ a / a * 2 = 2 / a * (n : ℝ) ^ a := by field_simp
  nlinarith [h5, show (0 : ℝ) ≤ 2 / a by positivity]

/-- Powers of the logarithm are `n ^ o(1)`. -/
theorem bnd_polylog (k : ℕ) : Bnd 0 (fun n _ => ((Nat.log 2 n : ℝ) + 2) ^ k) := by
  refine ⟨0, fun η hη => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun n hn L hL => ⟨by positivity, ?_⟩⟩
    have : (1 : ℝ) ≤ (n : ℝ) ^ (0 + η) := Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
    simpa using this
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    set a := η / k with ha
    have hapos : 0 < a := by positivity
    refine ⟨(2 / a + 2) ^ k, by positivity, fun n hn L hL => ⟨by positivity, ?_⟩⟩
    have h := natlog_le_rpow hapos n hn
    have h0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) + 2 := by positivity
    calc ((Nat.log 2 n : ℝ) + 2) ^ k ≤ ((2 / a + 2) * (n : ℝ) ^ a) ^ k := pow_le_pow_left₀ h0 h k
      _ = (2 / a + 2) ^ k * (n : ℝ) ^ (0 + η) := by
          have h6 : ((n : ℝ) ^ a) ^ k = (n : ℝ) ^ (0 + η) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; rw [ha]; field_simp; ring
          rw [mul_pow, h6]
      _ = _ := by simp

/-- From a bound `Bnd e F` one function `ε(n) → 0`, nonnegative, with
`F n L ≤ n ^ (e + ε n) * L ^ C` for all `n ≥ 2` and `L ≥ 2`. -/
theorem exists_eps_of_bnd {e : ℝ} {F : ℕ → ℝ → ℝ} (h : Bnd e F) :
    ∃ (C : ℕ) (ε : ℕ → ℝ), (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, 2 ≤ n → ∀ L : ℝ, 2 ≤ L → F n L ≤ (n : ℝ) ^ (e + ε n) * L ^ C := by
  obtain ⟨C, hC⟩ := h
  -- supremum over L
  let G : ℕ → ℝ := fun n => ⨆ L : Set.Ici (2 : ℝ), F n L / (L : ℝ) ^ C
  have hbdd : ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ L : ℝ, 2 ≤ L →
      F n L / L ^ C ≤ K * (n : ℝ) ^ (e + η) := by
    intro η hη
    obtain ⟨K, hK, hF⟩ := hC η hη
    refine ⟨K, hK, fun n hn L hL => ?_⟩
    have hLC : (0 : ℝ) < L ^ C := by positivity
    rw [div_le_iff₀ hLC]
    exact (hF n hn L hL).2
  have hG_le : ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → G n ≤ K * (n : ℝ) ^ (e + η) := by
    intro η hη
    obtain ⟨K, hK, hF⟩ := hbdd η hη
    exact ⟨K, hK, fun n hn => ciSup_le fun L => hF n hn L L.2⟩
  have hF_le_G : ∀ n : ℕ, 1 ≤ n → ∀ L : ℝ, 2 ≤ L → F n L ≤ G n * L ^ C := by
    intro n hn L hL
    obtain ⟨K1, hK1, hb⟩ := hbdd 1 one_pos
    have hbd : BddAbove (Set.range fun L : Set.Ici (2 : ℝ) => F n L / (L : ℝ) ^ C) :=
      ⟨K1 * (n : ℝ) ^ (e + 1), by rintro _ ⟨L', rfl⟩; exact hb n hn L' L'.2⟩
    have := le_ciSup hbd ⟨L, hL⟩
    have hLC : (0 : ℝ) < L ^ C := by positivity
    have h2 : F n L / L ^ C ≤ G n := this
    rwa [div_le_iff₀ hLC] at h2
  have hGnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ G n := fun n hn =>
    Real.iSup_nonneg fun L => div_nonneg (by obtain ⟨K, hK, hF⟩ := hC 1 one_pos; exact (hF n hn L L.2).1)
      (by have := L.2; simp only [Set.mem_Ici] at this; positivity)
  refine ⟨C, fun n => if n < 2 then 0 else max 0 (Real.log (G n / (n : ℝ) ^ e) / Real.log n), ?_, ?_, ?_⟩
  · intro n; by_cases h : n < 2 <;> simp [h]
  · rw [Metric.tendsto_atTop]
    intro ε' hε'
    set η := ε' / 3 with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨K, hK, hKb⟩ := hG_le η hηpos
    set K' := max K 1 with hK'
    have hK'1 : 1 ≤ K' := le_max_right _ _
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 ≤ N ∧ Real.log K' / η ≤ Real.log N := by
      obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (Real.log K' / η))
      refine ⟨max N 2, le_max_right _ _, ?_⟩
      have h1 : Real.log K' / η ≤ Real.log N := by
        have hNpos : 0 < (N : ℝ) := lt_trans (Real.exp_pos _) hN
        calc Real.log K' / η = Real.log (Real.exp (Real.log K' / η)) := (Real.log_exp _).symm
          _ ≤ Real.log N := Real.log_le_log (Real.exp_pos _) hN.le
      refine h1.trans (Real.log_le_log ?_ ?_)
      · exact lt_trans (Real.exp_pos _) hN
      · exact_mod_cast le_max_left _ _
    refine ⟨N, fun n hn => ?_⟩
    have hn2 : 2 ≤ n := hN.1.trans hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    simp only [Real.dist_eq, sub_zero, show ¬ n < 2 by omega, ite_false]
    have hne : (0 : ℝ) < (n : ℝ) ^ e := by positivity
    have hg : G n / (n : ℝ) ^ e ≤ K' * (n : ℝ) ^ η := by
      rw [div_le_iff₀ hne]
      have := hKb n (by omega)
      have hK2 : K * (n : ℝ) ^ (e + η) ≤ K' * (n : ℝ) ^ η * (n : ℝ) ^ e := by
        rw [Real.rpow_add hnpos]
        have : K ≤ K' := le_max_left _ _
        have h3 : 0 ≤ (n : ℝ) ^ η := by positivity
        nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg h3 hne.le)]
      linarith
    have hlogN : Real.log K' / η ≤ Real.log n :=
      hN.2.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hn))
    have hlogK : Real.log K' ≤ η * Real.log n := by
      rwa [div_le_iff₀ hηpos, mul_comm] at hlogN
    have hbound : max 0 (Real.log (G n / (n : ℝ) ^ e) / Real.log n) ≤ 2 * η := by
      refine max_le (by positivity) ?_
      rcases (div_nonneg (hGnn n (by omega)) hne.le).eq_or_lt with h0 | hpos
      · rw [← h0]; simp; positivity
      · have h1 : Real.log (G n / (n : ℝ) ^ e) ≤ Real.log (K' * (n : ℝ) ^ η) := Real.log_le_log hpos hg
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hnpos] at h1
        rw [div_le_iff₀ hlogn]
        nlinarith
    rw [abs_of_nonneg (le_max_left _ _)]
    linarith
  · intro n hn L hL
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hne : (0 : ℝ) < (n : ℝ) ^ e := by positivity
    simp only [show ¬ n < 2 by omega, ite_false]
    refine (hF_le_G n hn1 L hL).trans ?_
    have hLC : (0 : ℝ) ≤ L ^ C := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hLC
    rw [Real.rpow_add hnpos]
    rcases (div_nonneg (hGnn n hn1) hne.le).eq_or_lt with h0 | hpos
    · have : G n = 0 := by
        have := h0.symm; rw [div_eq_zero_iff] at this; exact this.resolve_right hne.ne'
      rw [this]; positivity
    · have h1 : (n : ℝ) ^ (Real.log (G n / (n : ℝ) ^ e) / Real.log n) = G n / (n : ℝ) ^ e := by
        have := Real.rpow_logb (b := n) hnpos (by exact_mod_cast (by omega : n ≠ 1)) hpos
        rwa [Real.logb] at this
      have h2 : G n / (n : ℝ) ^ e ≤ (n : ℝ) ^ (max 0 (Real.log (G n / (n : ℝ) ^ e) / Real.log n)) := by
        exact h1.symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (le_max_right _ _))
      rw [div_le_iff₀ hne] at h2
      linarith

/-! ## Repetition until success -/

/-- Expected cost of repeating an attempt until it succeeds: the number of attempts is geometric, attempt `k + 1`
happens with probability `(1 - p) ^ k * p` as the last one, and then `k + 1` attempts of cost `T` have been made. -/
noncomputable def repeatCost (p T : ℝ) : ℝ := ∑' k : ℕ, (1 - p) ^ k * p * (((k : ℝ) + 1) * T)

/-- Expected number of attempts is `1 / p`: the expected cost is exactly `T / p`. -/
theorem repeatCost_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (T : ℝ) : repeatCost p T = T / p := by
  unfold repeatCost
  set r := 1 - p with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; linarith
  have h1 : ∑' k : ℕ, (k : ℝ) * r ^ k = r / (1 - r) ^ 2 := tsum_coe_mul_geometric_of_norm_lt_one hr1
  have h2 : ∑' k : ℕ, r ^ k = (1 - r)⁻¹ := tsum_geometric_of_norm_lt_one hr1
  have s1 : Summable fun k : ℕ => (k : ℝ) * r ^ k := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr1
  have s2 : Summable fun k : ℕ => r ^ k := summable_geometric_of_norm_lt_one hr1
  have : ∀ k : ℕ, r ^ k * p * (((k : ℝ) + 1) * T) = p * T * ((k : ℝ) * r ^ k + r ^ k) := fun k => by ring
  simp_rw [this]
  rw [tsum_mul_left, Summable.tsum_add s1 s2, h1, h2]
  have h1r : 1 - r = p := by rw [hr]; ring
  rw [h1r]
  have hp : p ≠ 0 := hp0.ne'
  rw [hr]; field_simp; ring

/-- The expected cost of repeating is at most `T / p` when each attempt costs at most `T` and succeeds with
probability at least `p`. (Monotone in the success probability.) -/
theorem repeatCost_le {p p' T : ℝ} (hp : 0 < p) (hpp : p ≤ p') (hT : 0 ≤ T) :
    T / p' ≤ T / p := by
  exact div_le_div_of_nonneg_left hT hp hpp

end U05C2
