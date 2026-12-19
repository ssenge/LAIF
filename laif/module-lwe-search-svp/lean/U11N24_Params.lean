import Mathlib
import U11N19_Def

/-!
# Explicit parameter choices for the closed solver instance

For a lattice dimension `n ≥ 16` and a sample count `N ≥ 1` with `N 2^{-n} ≤ 1/32` this module
chooses the failure level `f0`, and proves the arithmetic conditions `0 < f0`, `f0 ≤ 0.003`,
`H221 n N f0` and `3 f0 √N ≤ 1/32`. It also chooses the round-error level `ε0`, the iteration count
`I`, the batch count `N1` and the smoothing parameter `ε_smooth` from the required inequalities.
-/

noncomputable section

namespace U11N24

open Real

/-- Failure level: the smaller of `0.003` and `1 / (96 √N)`. -/
def f0Of (N : ℕ) : ℝ := min 0.003 (1 / (96 * Real.sqrt (N : ℝ)))

lemma f0Of_pos {N : ℕ} (hN : 1 ≤ N) : 0 < f0Of N := by
  have : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  unfold f0Of
  exact lt_min (by norm_num) (by positivity)

lemma f0Of_le_003 (N : ℕ) : f0Of N ≤ 0.003 := min_le_left _ _

lemma f0N_bound {N : ℕ} (hN : 1 ≤ N) : 3 * f0Of N * Real.sqrt (N : ℝ) ≤ 1 / 32 := by
  have hs : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have h1 : f0Of N ≤ 1 / (96 * Real.sqrt (N : ℝ)) := min_le_right _ _
  calc 3 * f0Of N * Real.sqrt (N : ℝ) ≤ 3 * (1 / (96 * Real.sqrt (N : ℝ))) * Real.sqrt (N : ℝ) := by
        gcongr
    _ = 1 / 32 := by field_simp; norm_num

/-- `0.18^n ≤ 0.0015` for `n ≥ 4`. -/
lemma pow_018_small {n : ℕ} (hn : 4 ≤ n) : (0.18 : ℝ) ^ n ≤ 0.0015 := by
  calc (0.18 : ℝ) ^ n ≤ 0.18 ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ ≤ 0.0015 := by norm_num

/-- `H221` for the chosen `f0`. -/
lemma H221_f0Of {n N : ℕ} (hn : 16 ≤ n) (hN : 1 ≤ N)
    (hNn : (N : ℝ) * ((1 : ℝ) / 2) ^ n ≤ 1 / 32) : U11N12.H221 n N (f0Of N) := by
  refine ⟨hn, ?_, hNn⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt (N : ℝ) ≤ N := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N := Real.sqrt_sq (by linarith)
  have h2 : (0.18 : ℝ) ^ n * 2 ^ n = 0.36 ^ n := by
    rw [← mul_pow]; norm_num
  have h36 : (0.36 : ℝ) ^ n ≤ 0.36 ^ 16 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hNle : (N : ℝ) ≤ 2 ^ n / 32 := by
    have : (N : ℝ) * ((1 : ℝ) / 2) ^ n * 2 ^ n ≤ 1 / 32 * 2 ^ n := by gcongr
    rw [mul_assoc, ← mul_pow] at this
    norm_num at this
    linarith
  have h18 : (0 : ℝ) < 0.18 ^ n := by positivity
  have hA : (0.18 : ℝ) ^ n ≤ 0.003 / 2 := by
    have := pow_018_small (n := n) (by omega); linarith
  have hB : (0.18 : ℝ) ^ n ≤ (1 / (96 * Real.sqrt (N : ℝ))) / 2 := by
    rw [show (1 / (96 * Real.sqrt (N : ℝ))) / 2 = 1 / (192 * Real.sqrt (N : ℝ)) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    have h6 : (0.18 : ℝ) ^ n * (192 * Real.sqrt (N : ℝ)) ≤ 0.18 ^ n * (192 * (2 ^ n / 32)) := by
      gcongr; linarith
    have h7 : (0.18 : ℝ) ^ n * (192 * (2 ^ n / 32)) = 6 * 0.36 ^ n := by rw [← h2]; ring
    have h8 : (6 : ℝ) * 0.36 ^ 16 ≤ 1 := by norm_num
    nlinarith
  unfold f0Of
  rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
  exact le_min hA hB

/-- For `0 < t ≤ 1/2` and `1 ≤ n` there is `ε ∈ (0,1)` with `(1+ε)^n - 1 = t`. -/
lemma exists_epsSm {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ U11H2.epsP ε n = t := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set x : ℝ := (1 + t) ^ (1 / (n : ℝ)) with hx
  have hxn : x ^ n = 1 + t := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    rw [one_div_mul_cancel hn0, Real.rpow_one]
  have hx1 : 1 < x := Real.one_lt_rpow (by linarith) (by positivity)
  have hx2 : x < 2 := by
    by_contra h
    push_neg at h
    have h1 : (2 : ℝ) ^ n ≤ x ^ n := pow_le_pow_left₀ (by norm_num) h n
    have h2 : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith
  refine ⟨x - 1, by linarith, by linarith, ?_⟩
  unfold U11H2.epsP
  rw [show 1 + (x - 1) = x by ring, hxn]; ring

lemma exists_pow4 (x : ℝ) : ∃ I : ℕ, x ≤ 4 ^ I := by
  obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 4)
  exact ⟨I, hI.le⟩

/-- Arithmetic conditions of the closed solver instance on the round parameters. -/
def ArithOK (n Nsmp N1 I l : ℕ) (f0 q0 ε0 ε1 B d0 : ℝ) : Prop :=
  0 < f0 ∧ f0 ≤ 0.003 ∧ 0 < ε0 ∧ ε0 ≤ 1 / 4 ∧ 2.1 * B * d0 ≤ 4 ^ I ∧
  2 * Real.log (5 / ε0) / f0 ≤ (N1 : ℝ) ∧ q0 ≤ f0 / 2 ∧ U11N12.H221 n Nsmp f0 ∧
  3 * f0 * Real.sqrt (Nsmp : ℝ) ≤ 1 / 32 ∧ 0 ≤ ε1 ∧ ε0 = ε1 / (4 * (l : ℝ))

/-- Explicit choice: `f0 = f0Of N`, `q0 = f0/2`, `ε1 = 1`, `ε0 = 1/(4 l)`, with `I`, `N1` large. -/
theorem arith_exists {n Nsmp l : ℕ} (hn : 16 ≤ n) (hN : 1 ≤ Nsmp)
    (hNn : (Nsmp : ℝ) * ((1 : ℝ) / 2) ^ n ≤ 1 / 32) (hl : 1 ≤ l) (B d0 : ℝ) :
    ∃ (N1 I : ℕ) (f0 q0 ε0 ε1 : ℝ), ArithOK n Nsmp N1 I l f0 q0 ε0 ε1 B d0 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨I, hI⟩ := exists_pow4 (2.1 * B * d0)
  set f0 := f0Of Nsmp
  set ε0 : ℝ := 1 / (4 * (l : ℝ)) with hε0
  obtain ⟨N1, hN1⟩ := exists_nat_ge (2 * Real.log (5 / ε0) / f0)
  refine ⟨N1, I, f0, f0 / 2, ε0, 1, ?_⟩
  have hf := f0Of_pos hN
  refine ⟨hf, f0Of_le_003 _, by positivity, ?_, hI, hN1, le_rfl, H221_f0Of hn hN hNn,
    f0N_bound hN, zero_le_one, by rw [hε0]⟩
  rw [hε0, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Smoothing parameter conditions. -/
def SmoothOK (n_slot N_slot m_exp : ℕ) (θ0 ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ U11H2.epsP ε n_slot ≤ 1 / 2 ∧
    U11H2.epsP ε n_slot ≤ U11N18.varpiOf N_slot θ0 /
      (100000 * (n_slot : ℝ) ^ 3 * (m_exp : ℝ) * U11G.hh N_slot)

theorem smooth_exists {n_slot N_slot m_exp : ℕ} (hn : 1 ≤ n_slot) (hN : 2 ≤ N_slot)
    (hm : 1 ≤ m_exp) {θ0 : ℝ} (hθ : 0 < θ0) : ∃ ε, SmoothOK n_slot N_slot m_exp θ0 ε := by
  have hv := U11N18.varpiOf_pos hN hθ
  have hh := U11N14.hh_pos_of_two_le hN
  have hn' : (1 : ℝ) ≤ n_slot := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m_exp := by exact_mod_cast hm
  set T : ℝ := U11N18.varpiOf N_slot θ0 / (100000 * (n_slot : ℝ) ^ 3 * (m_exp : ℝ) * U11G.hh N_slot)
  have hT : 0 < T := by positivity
  obtain ⟨ε, h0, h1, h2⟩ := exists_epsSm hn (t := min (1 / 2) T) (lt_min (by norm_num) hT)
    (min_le_left _ _)
  exact ⟨ε, h0, h1, h2 ▸ min_le_left _ _, h2 ▸ min_le_right _ _⟩

end U11N24
