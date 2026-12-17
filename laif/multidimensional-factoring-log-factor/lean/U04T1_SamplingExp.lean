import Mathlib
import MultiFactorSampling
namespace U04T1

open Finset MultiFactor

set_option linter.unusedSectionVars false

/-- Sampling step (exponential form): for `d ≥ 1680` and `N ≤ e^{d²}`, among `d⁴` independent uniform integers in
`[1, ⌊e^{21 d}⌋]` there are fewer than `d` primes not dividing `N` with probability at most
`e^{-d²}` (the number of bad sample vectors is at most `e^{-d²}` times the number of all sample
vectors). -/
theorem sampling_step_exp :
    ∀ d : ℕ, 1680 ≤ d → ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) →
      (((Fintype.piFinset fun _ : Fin (d ^ 4) => Icc 1 ⌊Real.exp (21 * (d : ℝ))⌋₊).filter
        (fun s => (univ.filter (fun i => s i ∈ primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊)).card < d)).card : ℝ)
        ≤ Real.exp (-((d : ℝ) ^ 2)) * ((⌊Real.exp (21 * (d : ℝ))⌋₊ : ℝ) ^ (d ^ 4)) := by
  intro d hd N _ hN
  have hd1 : 1 ≤ d := by omega
  have hdr : (1680 : ℝ) ≤ d := by exact_mod_cast hd
  set X := ⌊Real.exp (21 * (d : ℝ))⌋₊ with hXdef
  set P := primesUpTo N X with hP
  set m := d ^ 4 with hm
  have hxx : (35281 : ℝ) ≤ Real.exp (21 * (d : ℝ)) := by
    have := Real.add_one_le_exp (21 * (d : ℝ)); linarith
  have hXr : (22 : ℝ) ≤ X := by
    have h2 : Real.exp (21 * (d : ℝ)) - 1 < X := Nat.sub_one_lt_floor _
    linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hPsub : P ⊆ Icc 1 X := by
    intro p hp
    simp only [hP, primesUpTo, mem_filter, mem_range, Nat.lt_succ_iff] at hp
    exact mem_Icc.mpr ⟨hp.2.1.one_lt.le, hp.1⟩
  have hpX : P.card ≤ X := by
    have := Finset.card_le_card hPsub; simpa using this
  have hdm : d ≤ m := by
    rw [hm]; calc d = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hbad := bad_card_le m d X P hPsub hd1 hdm
  set k := m - d + 1 with hk
  have hkd : k + (d - 1) = m := by omega
  have hkr : (k : ℝ) = (d : ℝ) ^ 4 - d + 1 := by
    have : k + d = m + 1 := by omega
    have h2 : (k : ℝ) + d = (m : ℝ) + 1 := by exact_mod_cast this
    rw [hm] at h2; push_cast at h2; linarith
  have hchoose : ((m.choose k : ℕ) : ℝ) ≤ (m : ℝ) ^ (d - 1) := by
    have h1 : m.choose k = m.choose (d - 1) := by
      rw [← Nat.choose_symm (show d - 1 ≤ m by omega)]; congr 1; omega
    rw [h1]; exact_mod_cast Nat.choose_le_pow m (d - 1)
  have hdens := primesUpTo_card_lower d hd1 N hN
  have hdpos : (0 : ℝ) < d := by linarith
  have hq : (1 : ℝ) / (168 * d) ≤ (P.card : ℝ) / X := by
    rw [div_le_div_iff₀ (by positivity) hXpos]
    linarith
  have h1q : 0 ≤ 1 - (P.card : ℝ) / X := by
    rw [sub_nonneg, div_le_one hXpos]; exact_mod_cast hpX
  have hexpq : 1 - (P.card : ℝ) / X ≤ Real.exp (-(1 / (168 * (d : ℝ)))) := by
    have := Real.add_one_le_exp (-(1 / (168 * (d : ℝ))))
    linarith
  have hpow : (1 - (P.card : ℝ) / X) ^ k ≤ Real.exp (-(k : ℝ) / (168 * d)) := by
    calc (1 - (P.card : ℝ) / X) ^ k ≤ (Real.exp (-(1 / (168 * (d : ℝ))))) ^ k :=
          pow_le_pow_left₀ h1q hexpq k
      _ = Real.exp (-(k : ℝ) / (168 * d)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp1 : Real.exp (-(k : ℝ) / (168 * d)) ≤ Real.exp (-((d : ℝ) ^ 3 / 336)) := by
    apply Real.exp_le_exp.mpr
    have h4 : (d : ℝ) ^ 4 / 2 ≥ d - 1 := by nlinarith [pow_pos hdpos 3, pow_pos hdpos 2]
    have hk2 : (d : ℝ) ^ 4 ≤ 2 * k := by rw [hkr]; nlinarith
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pow_pos hdpos 3]
  have hm1 : (m : ℝ) ^ (d - 1) ≤ Real.exp (4 * (d : ℝ) ^ 2) := by
    have hdexp : (d : ℝ) ≤ Real.exp d := by
      have := Real.add_one_le_exp (d : ℝ); linarith
    have h4 : (m : ℝ) ≤ Real.exp (4 * d) := by
      calc (m : ℝ) = (d : ℝ) ^ 4 := by rw [hm]; push_cast; ring
        _ ≤ (Real.exp d) ^ 4 := pow_le_pow_left₀ hdpos.le hdexp 4
        _ = Real.exp (4 * d) := by rw [← Real.exp_nat_mul]; norm_num
    calc (m : ℝ) ^ (d - 1) ≤ (Real.exp (4 * d)) ^ (d - 1) :=
          pow_le_pow_left₀ (by positivity) h4 _
      _ = Real.exp ((d - 1 : ℕ) * (4 * d)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (4 * (d : ℝ) ^ 2) := by
          apply Real.exp_le_exp.mpr
          have : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
          nlinarith
  have hfinal : Real.exp (4 * (d : ℝ) ^ 2) * Real.exp (-((d : ℝ) ^ 3 / 336)) ≤
      Real.exp (-((d : ℝ) ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    nlinarith [pow_pos hdpos 2]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : Real.exp (-((d : ℝ) ^ 2)) ≤ 1 / (N : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hNpos hN
  -- assemble
  have hcast : (((X - P.card : ℕ)) : ℝ) = (X : ℝ) - P.card := by
    rw [Nat.cast_sub hpX]
  have hXm : (X : ℝ) ^ m = (X : ℝ) ^ k * (X : ℝ) ^ (d - 1) := by rw [← pow_add, hkd]
  have hmain : ((X : ℝ) - P.card) ^ k * (X : ℝ) ^ (d - 1) =
      (X : ℝ) ^ m * (1 - (P.card : ℝ) / X) ^ k := by
    have hx : (X : ℝ) - P.card = X * (1 - (P.card : ℝ) / X) := by field_simp
    rw [hXm, hx, mul_pow]; ring
  have hB : ((Fintype.piFinset fun _ : Fin m => Icc 1 X).filter
        (fun s => (univ.filter (fun i => s i ∈ P)).card < d)).card ≤
      m.choose k * ((X - P.card) ^ k * X ^ (d - 1)) := hbad
  have hB' : (((Fintype.piFinset fun _ : Fin m => Icc 1 X).filter
        (fun s => (univ.filter (fun i => s i ∈ P)).card < d)).card : ℝ) ≤
      (m.choose k : ℝ) * (((X : ℝ) - P.card) ^ k * (X : ℝ) ^ (d - 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hB
    push_cast [hcast] at this ⊢
    simpa [Nat.cast_sub hpX] using this
  rw [hmain] at hB'
  have hXm0 : (0 : ℝ) ≤ (X : ℝ) ^ m := by positivity
  calc _ ≤ (m.choose k : ℝ) * ((X : ℝ) ^ m * (1 - (P.card : ℝ) / X) ^ k) := hB'
    _ ≤ (m : ℝ) ^ (d - 1) * ((X : ℝ) ^ m * Real.exp (-((d : ℝ) ^ 3 / 336))) := by
        apply mul_le_mul hchoose _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (hpow.trans hexp1) hXm0
    _ ≤ Real.exp (4 * (d : ℝ) ^ 2) * ((X : ℝ) ^ m * Real.exp (-((d : ℝ) ^ 3 / 336))) :=
        mul_le_mul_of_nonneg_right hm1 (by positivity)
    _ = (Real.exp (4 * (d : ℝ) ^ 2) * Real.exp (-((d : ℝ) ^ 3 / 336))) * (X : ℝ) ^ m := by ring
    _ ≤ Real.exp (-((d : ℝ) ^ 2)) * (X : ℝ) ^ m := mul_le_mul_of_nonneg_right hfinal hXm0


end U04T1
