import Mathlib
import QuantumSieveRun
import U01Q3_Main
import U01Q1_Grover
import U01ZB_Grover

/-!
# The randomized cutoff search on `Fin N`

The family of Grover searches with `0, 1, ..., m - 1` rounds, `m = ⌈1 / √p⌉`, has total
three-round oracle cost at most `3 / √p` and combined acceptance probability at least `1/2`
on every marked set with at least `p N` elements. This proves `BBHTRand 3`.
-/

namespace U01ZB

open QuantumSieveRun Finset U01Q3
open scoped Matrix Classical

noncomputable section

/-- The family `{Grover with j rounds : j < m}`. -/
def groverFamily (N : ℕ) (hN : 0 < N) (m : ℕ) (hm : 0 < m) : RandSearch N 1 where
  m := m
  hm := hm
  alg := fun j => groverAlg N hN j.val

theorem groverFamily_maxQ_le (N : ℕ) (hN : 0 < N) (m : ℕ) (hm : 0 < m) :
    (groverFamily N hN m hm).maxQ ≤ m - 1 := by
  unfold RandSearch.maxQ
  refine Finset.sup_le fun j _ => ?_
  have : j.val < m := j.2
  show j.val ≤ m - 1
  omega

theorem sin_two_angle_sq {N t : ℕ} (hN : 0 < N) (ht : t < N) :
    Real.sin (2 * angle N t) ^ 2 = 4 * (t : ℝ) * ((N : ℝ) - t) / (N : ℝ) ^ 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : (t : ℝ) < N := by exact_mod_cast ht
  rw [Real.sin_two_mul, sin_angle hN ht, cos_angle hN ht]
  have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ (N : ℝ) - t by linarith)
  have h3 := Real.sq_sqrt hNr.le
  have : (2 * (Real.sqrt t / Real.sqrt N) * (Real.sqrt ((N : ℝ) - t) / Real.sqrt N)) ^ 2 =
      4 * Real.sqrt t ^ 2 * Real.sqrt ((N : ℝ) - t) ^ 2 / (Real.sqrt N ^ 2) ^ 2 := by
    field_simp
    ring
  rw [this, h1, h2, h3]

theorem sin_two_angle_pos {N t : ℕ} (hN : 0 < N) (ht0 : 0 < t) (ht : t < N) :
    0 < Real.sin (2 * angle N t) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.sin_two_mul, sin_angle hN ht, cos_angle hN ht]
  have hlt : (t : ℝ) < N := by exact_mod_cast ht
  have : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr (by exact_mod_cast ht0)
  have : (0 : ℝ) < Real.sqrt ((N : ℝ) - t) := Real.sqrt_pos.mpr (by linarith)
  have : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNr
  positivity

/-- The average acceptance over `j < m` rounds is at least `1/4` once `m sin 2θ ≥ 1`. -/
theorem family_avg_ge {N : ℕ} (hN : 0 < N) (m : ℕ) (hm : 0 < m) (f : Fin N → Prop)
    (ht0 : 0 < (Finset.univ.filter f).card) (htN : (Finset.univ.filter f).card < N)
    (hms : 1 ≤ (m : ℝ) * Real.sin (2 * angle N (Finset.univ.filter f).card)) :
    1 / 4 ≤ (groverFamily N hN m hm).avg f := by
  set t := (Finset.univ.filter f).card with ht
  set θ := angle N t with hθ
  have hpos : 0 < Real.sin (2 * θ) := sin_two_angle_pos hN ht0 htN
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  unfold RandSearch.avg
  have hsum : ∑ j : Fin (groverFamily N hN m hm).m, ((groverFamily N hN m hm).alg j).accept f =
      ∑ j ∈ Finset.range m, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2) m]
    exact Finset.sum_congr rfl fun j _ => grover_accept hN f ht0 htN j.val
  rw [hsum, U01Q1.sum_sin_sq m θ hpos.ne']
  show 1 / 4 ≤ _ / (m : ℝ)
  rw [le_div_iff₀ hmr]
  have hden : 0 < 4 * Real.sin (2 * θ) := by positivity
  have hb : Real.sin (4 * (m : ℝ) * θ) / (4 * Real.sin (2 * θ)) ≤ (m : ℝ) / 4 := by
    rw [div_le_iff₀ hden]
    nlinarith [Real.sin_le_one (4 * (m : ℝ) * θ)]
  linarith

theorem BBHTRandAt_proved (N : ℕ) (p : ℝ) (hN : 0 < N) (hp : 0 < p) (hp1 : p ≤ 1) :
    BBHTRandAt 3 N p := by
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set m := ⌈1 / Real.sqrt p⌉₊ with hmdef
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmge : 1 / Real.sqrt p ≤ (m : ℝ) := Nat.le_ceil _
  have hmlt : (m : ℝ) < 1 / Real.sqrt p + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨1, groverFamily N hN m hm, ?_, ?_⟩
  · have hq : (groverFamily N hN m hm).maxQ ≤ m - 1 := groverFamily_maxQ_le N hN m hm
    have hq' : ((groverFamily N hN m hm).maxQ : ℝ) ≤ (m : ℝ) - 1 := by
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [← this]; exact_mod_cast hq
    unfold RandSearch.cost
    push_cast
    rw [show (3 : ℝ) / Real.sqrt p = 3 * (1 / Real.sqrt p) by ring]
    linarith
  · intro f hf
    set t := (Finset.univ.filter f).card with ht
    by_cases hs : 3 / 4 ≤ (t : ℝ) / N
    · have := accept_ge_of_sample (groverFamily N hN m hm) f hs
      linarith
    · push_neg at hs
      have htpos : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) hf
      have ht0 : 0 < t := by exact_mod_cast htpos
      have htlt : (t : ℝ) < N := by
        have := (div_lt_iff₀ hNr).mp hs
        linarith
      have htN : t < N := by exact_mod_cast htlt
      apply accept_ge_of_avg
      apply family_avg_ge hN m hm f ht0 htN
      have hsq := sin_two_angle_sq hN htN
      have hpos := sin_two_angle_pos hN ht0 htN
      have hsq' : p ≤ Real.sin (2 * angle N t) ^ 2 := by
        rw [hsq, le_div_iff₀ (by positivity)]
        have hpN : p * N ≤ t := hf
        have h34 : 4 * (t : ℝ) < 3 * N := by
          have := (div_lt_iff₀ hNr).mp hs
          linarith
        nlinarith [mul_pos hp hNr]
      have hm1 : 1 ≤ (m : ℝ) ^ 2 * p := by
        have : 1 / p ≤ (m : ℝ) ^ 2 := by
          have h1 : (1 / Real.sqrt p) ^ 2 ≤ (m : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmge 2
          rwa [div_pow, one_pow, Real.sq_sqrt hp.le] at h1
        rw [div_le_iff₀ hp] at this
        linarith
      have : 1 ≤ ((m : ℝ) * Real.sin (2 * angle N t)) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (m : ℝ)]
      have hnn : 0 ≤ (m : ℝ) * Real.sin (2 * angle N t) := by positivity
      nlinarith

/-- **The randomized cutoff search holds for Grover search on `Fin N`, all `N`.** -/
theorem BBHTRand_proved (C : ℝ) (hC : 3 ≤ C) : BBHTRand C := by
  refine ⟨by linarith, fun N p hN hp hp1 => ?_⟩
  obtain ⟨a, R, hq, hacc⟩ := BBHTRandAt_proved N p hN hp hp1
  refine ⟨a, R, ?_, hacc⟩
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  calc (R.cost : ℝ) ≤ 3 / Real.sqrt p := hq
    _ ≤ C / Real.sqrt p := by gcongr

end

end U01ZB
