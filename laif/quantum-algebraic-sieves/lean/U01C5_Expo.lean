import Mathlib
import U01C5_Binom
import U01C5_GDeriv
import U01C5_Floor

/-!
From the central binomial bounds to the exponent function: the product
`4^ℓ N^N p0^p0 p1^p1 p2^p2` against `p^p j^j (N-j)^(N-j) 4^p1 6^p2` is `exp (2 p g)`.
-/

namespace U01C5

open Real

/-- Logarithmic form of the exponent identity (all quantities positive reals). -/
lemma key_identity (A0 A1 A2 : ℝ) (h0 : 0 < A0) (h1 : 0 < A1) (h2 : 0 < A2)
    (hJ : 0 < 4 * (A0 + A1 + A2) - (A1 + 2 * A2)) :
    2 * (A0 + A1 + A2) * gfun (A1 / (A0 + A1 + A2)) (A2 / (A0 + A1 + A2))
      = 2 * (4 * A0 + 3 * A1 + 2 * A2) * Real.log 2
        + 4 * (A0 + A1 + A2) * Real.log (4 * (A0 + A1 + A2))
        + A0 * Real.log A0 + A1 * Real.log A1 + A2 * Real.log A2
        - A1 * Real.log 4 - A2 * Real.log 6 - (A0 + A1 + A2) * Real.log (A0 + A1 + A2)
        - (A1 + 2 * A2) * Real.log (A1 + 2 * A2)
        - (4 * (A0 + A1 + A2) - (A1 + 2 * A2)) * Real.log (4 * (A0 + A1 + A2) - (A1 + 2 * A2)) := by
  set P := A0 + A1 + A2 with hP
  have hPpos : 0 < P := by positivity
  have hz : 1 - A1 / P - A2 / P = A0 / P := by rw [hP]; field_simp; ring
  have hv : (A1 / P + 2 * (A2 / P)) / 4 = (A1 + 2 * A2) / (4 * P) := by field_simp
  have hw : 1 - (A1 + 2 * A2) / (4 * P) = (4 * P - (A1 + 2 * A2)) / (4 * P) := by field_simp
  have hJ' : 0 < A1 + 2 * A2 := by positivity
  unfold gfun ent
  rw [hz, hv, hw]
  have l4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have e4 : Real.log (4 * P) = 2 * Real.log 2 + Real.log P := by
    rw [Real.log_mul (by norm_num) hPpos.ne', l4]
  rw [Real.log_div h1.ne' hPpos.ne', Real.log_div h2.ne' hPpos.ne', Real.log_div h0.ne' hPpos.ne',
    Real.log_div hJ'.ne' (by positivity), Real.log_div hJ.ne' (by positivity), e4, l4]
  field_simp
  ring

/-- Product form of the exponent inequality. -/
lemma prod_form (p0 p1 p2 : ℕ) (h0 : 1 ≤ p0) (h1 : 1 ≤ p1) (h2 : 1 ≤ p2)
    (hJ : p1 + 2 * p2 < 4 * (p0 + p1 + p2))
    (hg : gfun ((p1 : ℝ) / (p0 + p1 + p2)) ((p2 : ℝ) / (p0 + p1 + p2)) ≤ Real.log 5.976) :
    (4 : ℝ) ^ (4 * p0 + 3 * p1 + 2 * p2) * ((4 * (p0 + p1 + p2) : ℕ) : ℝ) ^ (4 * (p0 + p1 + p2)) *
      ((p0 : ℝ) ^ p0 * (p1 : ℝ) ^ p1 * (p2 : ℝ) ^ p2) ≤
    (5.976 : ℝ) ^ (2 * (p0 + p1 + p2)) * 4 ^ p1 * 6 ^ p2 * ((p0 + p1 + p2 : ℕ) : ℝ) ^ (p0 + p1 + p2) *
      ((p1 + 2 * p2 : ℕ) : ℝ) ^ (p1 + 2 * p2) *
      ((4 * (p0 + p1 + p2) - (p1 + 2 * p2) : ℕ) : ℝ) ^ (4 * (p0 + p1 + p2) - (p1 + 2 * p2)) := by
  have a0 : (0 : ℝ) < p0 := by exact_mod_cast h0
  have a1 : (0 : ℝ) < p1 := by exact_mod_cast h1
  have a2 : (0 : ℝ) < p2 := by exact_mod_cast h2
  have hJr : (0 : ℝ) < 4 * ((p0 : ℝ) + p1 + p2) - (p1 + 2 * p2) := by
    have : ((p1 + 2 * p2 : ℕ) : ℝ) < ((4 * (p0 + p1 + p2) : ℕ) : ℝ) := by exact_mod_cast hJ
    push_cast at this; linarith
  have key := key_identity p0 p1 p2 a0 a1 a2 hJr
  have hlog := Real.log_pos (show (1 : ℝ) < 5.976 by norm_num)
  have hPpos : (0 : ℝ) < (p0 : ℝ) + p1 + p2 := by positivity
  have hmul : 2 * ((p0 : ℝ) + p1 + p2) * gfun (p1 / (p0 + p1 + p2)) (p2 / (p0 + p1 + p2))
      ≤ 2 * ((p0 : ℝ) + p1 + p2) * Real.log 5.976 :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (by
    have : (0:ℝ) < ((4 * (p0 + p1 + p2) - (p1 + 2 * p2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hJ
    positivity)]
  have hc : (((4 * (p0 + p1 + p2) - (p1 + 2 * p2) : ℕ)) : ℝ) = 4 * ((p0 : ℝ) + p1 + p2) - (p1 + 2 * p2) := by
    rw [Nat.cast_sub hJ.le]; push_cast; ring
  have hpos : (0 : ℝ) < ((4 * (p0 + p1 + p2) - (p1 + 2 * p2) : ℕ) : ℝ) := by rw [hc]; exact hJr
  have hj : (0 : ℝ) < ((p1 + 2 * p2 : ℕ) : ℝ) := by positivity
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, ne_eq, mul_eq_zero, pow_eq_zero_iff,
    OfNat.ofNat_ne_zero, false_or, Nat.cast_eq_zero]
  rw [hc] at *
  push_cast at *
  have l4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  nlinarith [key, hmul]

/-- Abstract combination step. -/
lemma final_alg (K c J M Nn a0 a1 a2 S1 W Pw C1 C2 T p t N9 : ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hJ : 0 < J) (hM : 0 < M) (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hS1 : 0 ≤ S1) (hW : 0 ≤ W) (hPw : 0 ≤ Pw) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hT : 0 ≤ T)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hN : 0 ≤ N9)
    (h1 : c * J * M ≤ Nn) (h2 : Pw ≤ (p + 1) * (C1 * T * a0)) (h3 : T ≤ (t + 1) * (C2 * a2 * a1))
    (hE : K * Nn * (a0 * a1 * a2) ≤ S1 * W * Pw * J * M)
    (hpoly : 2 * (N9 + 1) * (p + 1) * (t + 1) ≤ 9 * p ^ 3) :
    K * (2 * (N9 + 1) * c) ≤ 9 * p ^ 3 * S1 * ((C1 * C2) * W) := by
  have hQ : 0 < J * M * (a0 * a1 * a2) := by positivity
  have hPw' : Pw ≤ (p + 1) * (t + 1) * (C1 * C2) * (a0 * a1 * a2) := by
    calc Pw ≤ (p + 1) * (C1 * T * a0) := h2
      _ ≤ (p + 1) * (C1 * ((t + 1) * (C2 * a2 * a1)) * a0) := by gcongr
      _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ hQ
  have s1 : K * (2 * (N9 + 1) * c) * (J * M * (a0 * a1 * a2))
      = 2 * (N9 + 1) * (K * (c * J * M) * (a0 * a1 * a2)) := by ring
  have s2 : 2 * (N9 + 1) * (K * (c * J * M) * (a0 * a1 * a2)) ≤ 2 * (N9 + 1) * (K * Nn * (a0 * a1 * a2)) := by
    gcongr
  have s3 : 2 * (N9 + 1) * (K * Nn * (a0 * a1 * a2)) ≤ 2 * (N9 + 1) * (S1 * W * Pw * J * M) := by
    gcongr
  have s4 : 2 * (N9 + 1) * (S1 * W * Pw * J * M)
      ≤ 2 * (N9 + 1) * (S1 * W * ((p + 1) * (t + 1) * (C1 * C2) * (a0 * a1 * a2)) * J * M) := by
    gcongr
  have s5 : 2 * (N9 + 1) * (S1 * W * ((p + 1) * (t + 1) * (C1 * C2) * (a0 * a1 * a2)) * J * M)
      = (2 * (N9 + 1) * (p + 1) * (t + 1)) * (S1 * W * (C1 * C2) * (J * M * (a0 * a1 * a2))) := by ring
  have s6 : (2 * (N9 + 1) * (p + 1) * (t + 1)) * (S1 * W * (C1 * C2) * (J * M * (a0 * a1 * a2)))
      ≤ (9 * p ^ 3) * (S1 * W * (C1 * C2) * (J * M * (a0 * a1 * a2))) := by
    gcongr
  calc K * (2 * (N9 + 1) * c) * (J * M * (a0 * a1 * a2))
      = _ := s1
    _ ≤ _ := s2
    _ ≤ _ := s3
    _ ≤ _ := s4
    _ = _ := s5
    _ ≤ _ := s6
    _ = _ := by ring

/-- The squared cost against the packing count, for the floored parameters. -/
theorem expo_main (p p1 p2 : ℕ) (hp : 1300 ≤ p)
    (hx1 : (0.1658 : ℝ) * p - 1 < p1) (hx2 : (p1 : ℝ) ≤ 0.1658 * p)
    (hy1 : (0.8216 : ℝ) * p - 1 < p2) (hy2 : (p2 : ℝ) ≤ 0.8216 * p) :
    (4 : ℝ) ^ (4 * (p - p1 - p2) + 3 * p1 + 2 * p2) *
        (2 * ((4 * p : ℕ) + 1 : ℝ) * ((4 * p).choose (p1 + 2 * p2) : ℝ)) ≤
      9 * (p : ℝ) ^ 3 * (5.976 : ℝ) ^ (2 * p) *
        (((p.choose (p1 + p2) : ℝ) * ((p1 + p2).choose p2 : ℝ)) * 4 ^ p1 * 6 ^ p2) := by
  have hpr : (1300 : ℝ) ≤ p := by exact_mod_cast hp
  have hppos : (0 : ℝ) < p := by linarith
  have hinv : 1 / (p : ℝ) ≤ 1 / 1300 := one_div_le_one_div_of_le (by norm_num) hpr
  have hsum : p1 + p2 ≤ p := by
    have : ((p1 + p2 : ℕ) : ℝ) ≤ p := by push_cast; nlinarith
    exact_mod_cast this
  obtain ⟨p0, hp0⟩ : ∃ p0, p = p0 + p1 + p2 := ⟨p - p1 - p2, by omega⟩
  have hp0' : p - p1 - p2 = p0 := by omega
  rw [hp0']
  have hp0r : (p : ℝ) = p0 + p1 + p2 := by rw [hp0]; push_cast; ring
  have h0 : 1 ≤ p0 := by
    have : (0 : ℝ) < p0 := by nlinarith
    exact_mod_cast this
  have h1 : 1 ≤ p1 := by
    have : (0 : ℝ) < p1 := by nlinarith
    exact_mod_cast this
  have h2 : 1 ≤ p2 := by
    have : (0 : ℝ) < p2 := by nlinarith
    exact_mod_cast this
  have hJ : p1 + 2 * p2 < 4 * (p0 + p1 + p2) := by omega
  -- exponent bound
  have hx1' : (0.1648 : ℝ) ≤ (p1 : ℝ) / p := by
    rw [le_div_iff₀ hppos]; nlinarith
  have hx2' : (p1 : ℝ) / p ≤ 0.1658 := by rw [div_le_iff₀ hppos]; linarith
  have hy1' : (0.8206 : ℝ) ≤ (p2 : ℝ) / p := by
    rw [le_div_iff₀ hppos]; nlinarith
  have hy2' : (p2 : ℝ) / p ≤ 0.8216 := by rw [div_le_iff₀ hppos]; linarith
  have hd1 : (0.1658 : ℝ) - (p1 : ℝ) / p ≤ 1 / p := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hppos]; nlinarith
  have hd2 : (0.8216 : ℝ) - (p2 : ℝ) / p ≤ 1 / p := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hppos]; nlinarith
  have hg : gfun ((p1 : ℝ) / (p0 + p1 + p2)) ((p2 : ℝ) / (p0 + p1 + p2)) ≤ Real.log 5.976 := by
    rw [← hp0r]
    have hfl := gfun_floor ((p1 : ℝ) / p) ((p2 : ℝ) / p) hx1' hx2' hy1' hy2'
    have := g0_bound
    nlinarith
  have hE := prod_form p0 p1 p2 h0 h1 h2 hJ hg
  -- binomial facts
  have hN : (4 * (p0 + p1 + p2) : ℕ) = 4 * p := by omega
  have hjn : p1 + 2 * p2 ≤ 4 * (p0 + p1 + p2) := hJ.le
  have F1 := choose_mul_le (4 * (p0 + p1 + p2)) (p1 + 2 * p2) hjn
  have F2 := le_succ_mul_choose (p0 + p1 + p2) (p1 + p2) (by omega)
  have F3 := le_succ_mul_choose (p1 + p2) p2 (by omega)
  have s1 : p0 + p1 + p2 - (p1 + p2) = p0 := by omega
  have s2 : p1 + p2 - p2 = p1 := by omega
  rw [s1] at F2
  rw [s2] at F3
  have F1r : ((4 * (p0 + p1 + p2)).choose (p1 + 2 * p2) : ℝ) * ((p1 + 2 * p2 : ℕ) : ℝ) ^ (p1 + 2 * p2) *
      ((4 * (p0 + p1 + p2) - (p1 + 2 * p2) : ℕ) : ℝ) ^ (4 * (p0 + p1 + p2) - (p1 + 2 * p2))
      ≤ ((4 * (p0 + p1 + p2) : ℕ) : ℝ) ^ (4 * (p0 + p1 + p2)) := by exact_mod_cast F1
  have F2r : (((p0 + p1 + p2 : ℕ) : ℝ)) ^ (p0 + p1 + p2) ≤ ((p0 + p1 + p2 : ℕ) + 1 : ℝ) *
      (((p0 + p1 + p2).choose (p1 + p2) : ℝ) * ((p1 + p2 : ℕ) : ℝ) ^ (p1 + p2) * (p0 : ℝ) ^ p0) := by
    exact_mod_cast F2
  have F3r : ((p1 + p2 : ℕ) : ℝ) ^ (p1 + p2) ≤ ((p1 + p2 : ℕ) + 1 : ℝ) *
      (((p1 + p2).choose p2 : ℝ) * (p2 : ℝ) ^ p2 * (p1 : ℝ) ^ p1) := by
    exact_mod_cast F3
  subst hp0
  have hP13 : (1300 : ℝ) ≤ ((p0 + p1 + p2 : ℕ) : ℝ) := hpr
  have htP : ((p1 + p2 : ℕ) : ℝ) ≤ ((p0 + p1 + p2 : ℕ) : ℝ) := by
    exact_mod_cast (show p1 + p2 ≤ p0 + p1 + p2 by omega)
  have htP0 : (0 : ℝ) ≤ ((p1 + p2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hN4 : ((4 * (p0 + p1 + p2) : ℕ) : ℝ) = 4 * ((p0 + p1 + p2 : ℕ) : ℝ) := by push_cast; ring
  have hpoly : 2 * (((4 * (p0 + p1 + p2) : ℕ) : ℝ) + 1) * (((p0 + p1 + p2 : ℕ) : ℝ) + 1) *
      (((p1 + p2 : ℕ) : ℝ) + 1) ≤ 9 * ((p0 + p1 + p2 : ℕ) : ℝ) ^ 3 := by
    rw [hN4]
    set P : ℝ := ((p0 + p1 + p2 : ℕ) : ℝ)
    set t : ℝ := ((p1 + p2 : ℕ) : ℝ)
    have : 2 * (4 * P + 1) * (P + 1) * (t + 1) ≤ 2 * (4 * P + 1) * (P + 1) * (P + 1) := by
      gcongr
    nlinarith [sq_nonneg P]
  have hjpos : (0 : ℝ) < ((p1 + 2 * p2 : ℕ) : ℝ) := by positivity
  have hmpos : (0 : ℝ) < ((4 * (p0 + p1 + p2) - (p1 + 2 * p2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hJ
  have fin := final_alg ((4 : ℝ) ^ (4 * p0 + 3 * p1 + 2 * p2))
    (((4 * (p0 + p1 + p2)).choose (p1 + 2 * p2) : ℕ) : ℝ)
    (((p1 + 2 * p2 : ℕ) : ℝ) ^ (p1 + 2 * p2))
    (((4 * (p0 + p1 + p2) - (p1 + 2 * p2) : ℕ) : ℝ) ^ (4 * (p0 + p1 + p2) - (p1 + 2 * p2)))
    (((4 * (p0 + p1 + p2) : ℕ) : ℝ) ^ (4 * (p0 + p1 + p2)))
    ((p0 : ℝ) ^ p0) ((p1 : ℝ) ^ p1) ((p2 : ℝ) ^ p2) ((5.976 : ℝ) ^ (2 * (p0 + p1 + p2)))
    ((4 : ℝ) ^ p1 * 6 ^ p2) (((p0 + p1 + p2 : ℕ) : ℝ) ^ (p0 + p1 + p2))
    (((p0 + p1 + p2).choose (p1 + p2) : ℕ) : ℝ) (((p1 + p2).choose p2 : ℕ) : ℝ)
    (((p1 + p2 : ℕ) : ℝ) ^ (p1 + p2)) ((p0 + p1 + p2 : ℕ) : ℝ) ((p1 + p2 : ℕ) : ℝ)
    ((4 * (p0 + p1 + p2) : ℕ) : ℝ)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by have : (0:ℝ) < p0 := by exact_mod_cast h0
        positivity)
    (by have : (0:ℝ) < p1 := by exact_mod_cast h1
        positivity)
    (by have : (0:ℝ) < p2 := by exact_mod_cast h2
        positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    F1r F2r F3r
    (by calc _ ≤ _ := hE
          _ = _ := by ring)
    hpoly
  calc _ = (4 : ℝ) ^ (4 * p0 + 3 * p1 + 2 * p2) *
        (2 * (((4 * (p0 + p1 + p2) : ℕ) : ℝ) + 1) * (((4 * (p0 + p1 + p2)).choose (p1 + 2 * p2) : ℕ) : ℝ)) := by
        push_cast; ring_nf
    _ ≤ _ := fin
    _ = _ := by push_cast; ring

end U01C5
