import Mathlib
import U05C2_Cost

/-!
# Asymptotic helpers

* `exists_K_rpow`: if `η(t) → 0` then `t ^ η(t) ≤ K * t ^ ε` for every `ε > 0`.
* `tparam_*`: `t = ⌈n ^ (1 / (1 + γ))⌉` satisfies `n ^ (1/(1+γ)) ≤ t ≤ 2 n ^ (1/(1+γ))` and `t ≤ n`.
* `Bnd.comp`: composition of a bound in `N` with a size function bounded by a power of `n`.
-/

namespace U05C2
open Filter Topology

/-- If `η(t) → 0`, then `t ^ η(t) ≤ K * t ^ ε` for all `t ≥ 1`. -/
theorem exists_K_rpow {η : ℕ → ℝ} (h : Tendsto η atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℕ, 1 ≤ t → (t : ℝ) ^ η t ≤ K * (t : ℝ) ^ ε := by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.1 h) ε hε
  -- for t ≥ T: η t ≤ ε
  set M : ℝ := ∑ t ∈ Finset.range T, (if 1 ≤ t then (t : ℝ) ^ η t else 0) + 1 with hM
  refine ⟨M, by
    have : 0 ≤ ∑ t ∈ Finset.range T, (if 1 ≤ t then (t : ℝ) ^ η t else 0) :=
      Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
    linarith, fun t ht => ?_⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpow : (1 : ℝ) ≤ (t : ℝ) ^ ε := Real.one_le_rpow ht1 hε.le
  by_cases hbig : T ≤ t
  · have := hT t hbig
    rw [Real.dist_eq, sub_zero] at this
    have h1 : η t ≤ ε := (le_abs_self _).trans this.le
    have h2 : (t : ℝ) ^ η t ≤ (t : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le ht1 h1
    have : 1 ≤ M := by
      have : 0 ≤ ∑ t ∈ Finset.range T, (if 1 ≤ t then (t : ℝ) ^ η t else 0) :=
        Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
      linarith
    nlinarith
  · have hbig := not_le.1 hbig
    have hmem : t ∈ Finset.range T := Finset.mem_range.2 hbig
    have h1 : (t : ℝ) ^ η t ≤ ∑ t ∈ Finset.range T, (if 1 ≤ t then (t : ℝ) ^ η t else 0) := by
      have := Finset.single_le_sum (f := fun t : ℕ => if 1 ≤ t then (t : ℝ) ^ η t else 0)
        (fun t _ => by split_ifs <;> positivity) hmem
      simpa [ht] using this
    have : (t : ℝ) ^ η t ≤ M := by rw [hM]; linarith
    have hM1 : 1 ≤ M := by
      have : 0 ≤ ∑ t ∈ Finset.range T, (if 1 ≤ t then (t : ℝ) ^ η t else 0) :=
        Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
      linarith
    nlinarith [this, hpow, hM1]

/-- The parameter `t = ⌈n ^ (1/(1+γ))⌉`. -/
noncomputable def tpar (γ : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / (1 + γ))⌉₊

theorem tpar_ge {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ^ (1 / (1 + γ)) ≤ tpar γ n :=
  Nat.le_ceil _

theorem tpar_le_two {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) :
    (tpar γ n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / (1 + γ)) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (1 + γ)) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (1 / (1 + γ)) by positivity)
  unfold tpar; linarith

theorem one_le_tpar {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ tpar γ n := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (1 + γ)) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have := tpar_ge hγ hn
  exact_mod_cast h1.trans this

theorem tpar_le_n {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) : tpar γ n ≤ n := by
  unfold tpar
  apply Nat.ceil_le.2
  calc (n : ℝ) ^ (1 / (1 + γ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by
          rw [div_le_one (by positivity)]; linarith)
    _ = n := by simp

/-- `t ^ s ≤ 2 ^ s * n ^ (s / (1 + γ))` for `s ≥ 0`. -/
theorem tpar_rpow_le {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    (tpar γ n : ℝ) ^ s ≤ 2 ^ s * (n : ℝ) ^ (s / (1 + γ)) := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / (1 + γ)) := by positivity
  calc (tpar γ n : ℝ) ^ s ≤ (2 * (n : ℝ) ^ (1 / (1 + γ))) ^ s :=
        Real.rpow_le_rpow (by positivity) (tpar_le_two hγ hn) hs
    _ = 2 ^ s * (n : ℝ) ^ (s / (1 + γ)) := by
        rw [Real.mul_rpow (by norm_num) h0, ← Real.rpow_mul (by positivity)]
        congr 2; ring

/-- A size function bounded by `n ^ (b + o(1))` (independent of `L`). -/
def SBnd (b : ℝ) (N : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → 0 ≤ N n ∧ N n ≤ K * (n : ℝ) ^ (b + η)

/-- Composition: a bound `N ^ (a + o(1))` evaluated at a size `N(n) ≤ n ^ (b + o(1))` is `n ^ (a b + o(1))`. -/
theorem Bnd.comp {a b : ℝ} {F : ℕ → ℝ → ℝ} {N : ℕ → ℕ} (hF : Bnd a F)
    (hN : SBnd b (fun n => (N n : ℝ))) (hN1 : ∀ n, 1 ≤ n → 1 ≤ N n) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Bnd (a * b) (fun n L => F (N n) L) := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨C, fun η hη => ?_⟩
  set δ := min 1 (η / (a + b + 1)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδη : δ * (a + b + 1) ≤ η := by
    have : δ ≤ η / (a + b + 1) := min_le_right _ _
    calc δ * (a + b + 1) ≤ η / (a + b + 1) * (a + b + 1) := by gcongr
      _ = η := by field_simp
  obtain ⟨K1, hK1, h1⟩ := hC δ hδpos
  obtain ⟨K2, hK2, h2⟩ := hN δ hδpos
  refine ⟨K1 * K2 ^ (a + δ), by positivity, fun n hn L hL => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨p1, q1⟩ := h1 (N n) (hN1 n hn) L hL
  obtain ⟨p2, q2⟩ := h2 n hn
  refine ⟨p1, ?_⟩
  have hLC : (0 : ℝ) ≤ L ^ C := by positivity
  have step1 : (N n : ℝ) ^ (a + δ) ≤ (K2 * (n : ℝ) ^ (b + δ)) ^ (a + δ) :=
    Real.rpow_le_rpow p2 q2 (by linarith)
  have step2 : (K2 * (n : ℝ) ^ (b + δ)) ^ (a + δ) = K2 ^ (a + δ) * (n : ℝ) ^ ((b + δ) * (a + δ)) := by
    rw [Real.mul_rpow hK2 (by positivity), ← Real.rpow_mul hnpos.le]
  have hexp : (n : ℝ) ^ ((b + δ) * (a + δ)) ≤ (n : ℝ) ^ (a * b + η) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    nlinarith [mul_nonneg hδpos.le hδpos.le]
  have hK2p : 0 ≤ K2 ^ (a + δ) := by positivity
  calc F (N n) L ≤ K1 * (N n : ℝ) ^ (a + δ) * L ^ C := q1
    _ ≤ K1 * (K2 ^ (a + δ) * (n : ℝ) ^ ((b + δ) * (a + δ))) * L ^ C := by
        rw [← step2]; gcongr
    _ ≤ K1 * (K2 ^ (a + δ) * (n : ℝ) ^ (a * b + η)) * L ^ C := by gcongr
    _ = _ := by ring

end U05C2
