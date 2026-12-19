import U01Y_Layers
import U01Y_Tours

/-!
Exact amplitudes, squared-sine hit probability, and average lower bound
for amplitude amplification on a binary register.
-/

namespace U01Q1
noncomputable section
open Finset U01Y U01CM
open scoped Classical

/-- An empty marked set has hit probability zero at every iteration. -/
theorem hit_empty {b : ℕ} (j : ℕ) : hit (∅ : Finset (Bits b)) j = 0 := by
  simp [hit]

/-- Marking every bit string gives hit probability one at every iteration. -/
theorem hit_univ {b : ℕ} (j : ℕ) : hit (Finset.univ : Finset (Bits b)) j = 1 := by
  rw [hit]
  exact state_norm (Finset.univ : Finset (Bits b)) j

/-- Exact amplitudes on the marked set and its complement after j iterations. -/
theorem amplitudes_trig {b : ℕ} (M : Finset (Bits b)) (hpos : 0 < M.card)
    (hlt : M.card < 2 ^ b) (j : ℕ) :
    let θ := Real.arcsin (Real.sqrt ((M.card : ℝ) / (2 : ℝ) ^ b))
    Real.sqrt (M.card : ℝ) * (amplitudes M j).1 =
      (-1 : ℝ) ^ j * Real.sin ((2 * (j : ℝ) + 1) * θ) ∧
    Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) * (amplitudes M j).2 =
      (-1 : ℝ) ^ j * Real.cos ((2 * (j : ℝ) + 1) * θ) := by
  intro θ
  have hN_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hk_pos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr hpos
  have hk_lt : (M.card : ℝ) < (2 : ℝ) ^ b := by
    simpa using (Nat.cast_lt (α := ℝ)).mpr hlt
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ b - (M.card : ℝ) := sub_pos.mpr hk_lt
  have hs_pos : 0 < (M.card : ℝ) / (2 : ℝ) ^ b := div_pos hk_pos hN_pos
  have hs_lt : (M.card : ℝ) / (2 : ℝ) ^ b < 1 := (div_lt_one hN_pos).mpr hk_lt
  have hcompl_nat : Mᶜ.card = 2 ^ b - M.card := by
    rw [Finset.card_compl]
    simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcompl : ((Mᶜ).card : ℝ) = (2 : ℝ) ^ b - (M.card : ℝ) := by
    rw [hcompl_nat, Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_ofNat]
  have h1_sub : ((2 : ℝ) ^ b - (M.card : ℝ)) / (2 : ℝ) ^ b =
      1 - (M.card : ℝ) / (2 : ℝ) ^ b := by
    rw [sub_div, div_self hN_pos.ne']
  have hsqrt_nonneg : 0 ≤ Real.sqrt ((M.card : ℝ) / (2 : ℝ) ^ b) := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt ((M.card : ℝ) / (2 : ℝ) ^ b) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hsin : Real.sin θ = Real.sqrt ((M.card : ℝ) / (2 : ℝ) ^ b) :=
    Real.sin_arcsin (by linarith) hsqrt_lt.le
  have hcos : Real.cos θ = Real.sqrt (((2 : ℝ) ^ b - (M.card : ℝ)) / (2 : ℝ) ^ b) := by
    dsimp only [θ]
    rw [Real.cos_arcsin, Real.sq_sqrt hs_pos.le, h1_sub]
  have hcos2 : Real.cos (2 * θ) = 1 - 2 * ((M.card : ℝ) / (2 : ℝ) ^ b) := by
    rw [Real.cos_two_mul', hsin, hcos, Real.sq_sqrt hs_pos.le,
      Real.sq_sqrt (div_nonneg hu_pos.le hN_pos.le), h1_sub]
    ring
  have hsin2 : Real.sin (2 * θ) =
      2 * Real.sqrt (M.card : ℝ) * Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) / (2 : ℝ) ^ b := by
    rw [Real.sin_two_mul, hsin, hcos, Real.sqrt_div hk_pos.le, Real.sqrt_div hu_pos.le]
    calc
      2 * (Real.sqrt (M.card : ℝ) / Real.sqrt ((2 : ℝ) ^ b)) *
          (Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) / Real.sqrt ((2 : ℝ) ^ b))
        = 2 * Real.sqrt (M.card : ℝ) * Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) /
          Real.sqrt ((2 : ℝ) ^ b) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hN_pos.le]
  have hroot_b : root ^ b = 1 / Real.sqrt ((2 : ℝ) ^ b) := by
    have hnonneg : 0 ≤ root ^ b := by unfold root; positivity
    have hsq : (root ^ b) ^ 2 = 1 / (2 : ℝ) ^ b := by
      rw [← pow_mul, mul_comm b, pow_mul, root_sq, div_pow, one_pow]
    rw [← Real.sqrt_sq hnonneg, hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  induction j with
  | zero =>
    constructor
    · simp only [amplitudes, Nat.cast_zero, mul_zero, zero_add, one_mul, pow_zero]
      rw [hroot_b, mul_one_div, ← Real.sqrt_div hk_pos.le, ← hsin]
    · simp only [amplitudes, Nat.cast_zero, mul_zero, zero_add, one_mul, pow_zero]
      rw [hroot_b, mul_one_div, ← Real.sqrt_div hu_pos.le, ← hcos]
  | succ j ih =>
    have hangle : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * (j : ℝ) + 1) * θ + 2 * θ := by
      push_cast
      ring
    constructor
    · have hstep : Real.sqrt (M.card : ℝ) * (amplitudes M (j + 1)).1 =
          -(Real.cos (2 * θ) * (Real.sqrt (M.card : ℝ) * (amplitudes M j).1) +
            Real.sin (2 * θ) *
              (Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) * (amplitudes M j).2)) := by
        calc
          Real.sqrt (M.card : ℝ) * (amplitudes M (j + 1)).1
            = -(1 - 2 * ((M.card : ℝ) / (2 : ℝ) ^ b)) *
                (Real.sqrt (M.card : ℝ) * (amplitudes M j).1) -
              (2 * Real.sqrt (M.card : ℝ) * ((2 : ℝ) ^ b - (M.card : ℝ)) *
                (amplitudes M j).2) / (2 : ℝ) ^ b := by
              simp only [amplitudes, hcompl]
              ring
          _ = -(1 - 2 * ((M.card : ℝ) / (2 : ℝ) ^ b)) *
                (Real.sqrt (M.card : ℝ) * (amplitudes M j).1) -
              (2 * Real.sqrt (M.card : ℝ) *
                (Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) ^ 2) *
                (amplitudes M j).2) / (2 : ℝ) ^ b := by
              rw [Real.sq_sqrt hu_pos.le]
          _ = _ := by
              rw [hcos2, hsin2]
              ring
      rw [hstep, ih.1, ih.2, hangle, Real.sin_add, pow_succ]
      ring
    · have hstep : Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) * (amplitudes M (j + 1)).2 =
          Real.sin (2 * θ) * (Real.sqrt (M.card : ℝ) * (amplitudes M j).1) -
          Real.cos (2 * θ) *
            (Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) * (amplitudes M j).2) := by
        calc
          Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) * (amplitudes M (j + 1)).2
            = (2 * (M.card : ℝ) * Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) *
                (amplitudes M j).1) / (2 : ℝ) ^ b -
              (2 * (((2 : ℝ) ^ b - (M.card : ℝ)) / (2 : ℝ) ^ b) - 1) *
                (Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) * (amplitudes M j).2) := by
              simp only [amplitudes, hcompl]
              ring
          _ = (2 * (Real.sqrt (M.card : ℝ) ^ 2) * Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) *
                (amplitudes M j).1) / (2 : ℝ) ^ b -
              (1 - 2 * ((M.card : ℝ) / (2 : ℝ) ^ b)) *
                (Real.sqrt ((2 : ℝ) ^ b - (M.card : ℝ)) * (amplitudes M j).2) := by
              rw [Real.sq_sqrt hk_pos.le, h1_sub]
              ring
          _ = _ := by
              rw [hsin2, hcos2]
              ring
      rw [hstep, ih.1, ih.2, hangle, Real.cos_add, pow_succ]
      ring

/-- Closed form for the hit probability after j iterations. -/
theorem hit_eq_sin_sq {b : ℕ} (M : Finset (Bits b)) (hpos : 0 < M.card)
    (hlt : M.card < 2 ^ b) (j : ℕ) :
    hit M j =
      Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt ((M.card : ℝ) / (2 : ℝ) ^ b))) ^ 2 := by
  have hk_nonneg : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
  have h1 := (amplitudes_trig M hpos hlt j).1
  have hsq : (Real.sqrt (M.card : ℝ) * (amplitudes M j).1) ^ 2 =
      ((-1 : ℝ) ^ j *
        Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt ((M.card : ℝ) / (2 : ℝ) ^ b)))) ^ 2 :=
    congrArg (· ^ 2) h1
  have hneg : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  rw [hit_amplitude]
  rw [mul_pow, Real.sq_sqrt hk_nonneg, mul_pow, hneg, one_mul] at hsq
  exact hsq

/-- Closed form for the sum of squared sines at odd multiples of an angle. -/
theorem sum_sin_sq (m : ℕ) (θ : ℝ) (h : Real.sin (2 * θ) ≠ 0) :
    ∑ j ∈ Finset.range m, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 =
      (m : ℝ) / 2 - Real.sin (4 * (m : ℝ) * θ) / (4 * Real.sin (2 * θ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    have h1 : 2 * Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 =
        1 - Real.cos ((4 * (m : ℝ) + 2) * θ) := by
      have harg : (4 * (m : ℝ) + 2) * θ = 2 * ((2 * (m : ℝ) + 1) * θ) := by ring
      rw [harg, Real.cos_two_mul', Real.sin_sq]
      ring
    have h2 : 2 * Real.sin (2 * θ) * Real.cos ((4 * (m : ℝ) + 2) * θ) =
        Real.sin (4 * ((m : ℝ) + 1) * θ) - Real.sin (4 * (m : ℝ) * θ) := by
      have ha : 4 * ((m : ℝ) + 1) * θ = (4 * (m : ℝ) + 2) * θ + 2 * θ := by ring
      have hb : 4 * (m : ℝ) * θ = (4 * (m : ℝ) + 2) * θ - 2 * θ := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    have hstep : Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 =
        1 / 2 - (Real.sin (4 * ((m : ℝ) + 1) * θ) - Real.sin (4 * (m : ℝ) * θ)) /
          (4 * Real.sin (2 * θ)) := by
      rw [← h2]
      have hcos : Real.cos ((4 * (m : ℝ) + 2) * θ) =
          1 - 2 * Real.sin ((2 * (m : ℝ) + 1) * θ) ^ 2 := by linarith [h1]
      rw [hcos]
      field_simp
      ring
    rw [hstep]
    ring

/-- Averaging the hit probability over m iterations gives at least 1/4
once m² · 4 s (1 - s) ≥ 1. -/
theorem average_ge_quarter (T : Test) (m : ℕ)
    (hs0 : 0 < sample T) (hs1 : sample T < 1)
    (hm : 1 ≤ (m : ℝ) ^ 2 * (4 * sample T * (1 - sample T))) :
    1 / 4 ≤ average T m := by
  have hs_eq : sample T = (T.marks.card : ℝ) / (2 : ℝ) ^ T.b := hit_zero T.marks
  have hN_pos : (0 : ℝ) < (2 : ℝ) ^ T.b := by positivity
  have hpos : 0 < T.marks.card := by
    by_contra h
    have hz : T.marks.card = 0 := by omega
    rw [hs_eq, hz, Nat.cast_zero, zero_div] at hs0
    exact lt_irrefl 0 hs0
  have hlt : T.marks.card < 2 ^ T.b := by
    have hlt' : (T.marks.card : ℝ) < (2 : ℝ) ^ T.b := (div_lt_one hN_pos).mp (hs_eq ▸ hs1)
    exact_mod_cast hlt'
  have hm_ne : m ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, zero_pow (by norm_num), zero_mul] at hm
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
  set θ : ℝ := Real.arcsin (Real.sqrt (sample T)) with hθ_def
  have hsqrt_pos : 0 < Real.sqrt (sample T) := Real.sqrt_pos.mpr hs0
  have hsqrt_lt : Real.sqrt (sample T) < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr hsqrt_pos
  have hθ_lt : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hsqrt_lt
  have hsin2_pos : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsinθ : Real.sin θ = Real.sqrt (sample T) :=
    Real.sin_arcsin (by linarith) hsqrt_lt.le
  have hcosθ : Real.cos θ = Real.sqrt (1 - sample T) := by
    rw [hθ_def, Real.cos_arcsin, Real.sq_sqrt hs0.le]
  have hsin2_sq : Real.sin (2 * θ) ^ 2 = 4 * sample T * (1 - sample T) := by
    rw [Real.sin_two_mul, hsinθ, hcosθ]
    have h1 : Real.sqrt (sample T) ^ 2 = sample T := Real.sq_sqrt hs0.le
    have h2 : Real.sqrt (1 - sample T) ^ 2 = 1 - sample T := Real.sq_sqrt (by linarith)
    calc
      (2 * Real.sqrt (sample T) * Real.sqrt (1 - sample T)) ^ 2
        = 4 * Real.sqrt (sample T) ^ 2 * Real.sqrt (1 - sample T) ^ 2 := by ring
      _ = 4 * sample T * (1 - sample T) := by rw [h1, h2]
  have hm_sin : 1 ≤ (m : ℝ) * Real.sin (2 * θ) := by
    rw [← hsin2_sq] at hm
    by_contra hlt'
    have hlt'' : (m : ℝ) * Real.sin (2 * θ) < 1 := not_le.mp hlt'
    have hprod : 0 < (1 - (m : ℝ) * Real.sin (2 * θ)) * (1 + (m : ℝ) * Real.sin (2 * θ)) :=
      mul_pos (by linarith) (by positivity)
    nlinarith
  have hsum : ∑ j ∈ Finset.range m, hit T.marks j =
      (m : ℝ) / 2 - Real.sin (4 * (m : ℝ) * θ) / (4 * Real.sin (2 * θ)) := by
    have hcongr : ∑ j ∈ Finset.range m, hit T.marks j =
        ∑ j ∈ Finset.range m, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hit_eq_sin_sq T.marks hpos hlt j, ← hs_eq, ← hθ_def]
    rw [hcongr]
    exact sum_sin_sq m θ hsin2_pos.ne'
  have hden_pos : 0 < 4 * ((m : ℝ) * Real.sin (2 * θ)) := by positivity
  have havg : average T m =
      1 / 2 - Real.sin (4 * (m : ℝ) * θ) / (4 * ((m : ℝ) * Real.sin (2 * θ))) := by
    rw [average, hsum]
    have hm_ne' : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hs_ne' : Real.sin (2 * θ) ≠ 0 := hsin2_pos.ne'
    field_simp
  have hbound : Real.sin (4 * (m : ℝ) * θ) / (4 * ((m : ℝ) * Real.sin (2 * θ))) ≤ 1 / 4 := by
    rw [div_le_iff₀ hden_pos]
    linarith [Real.sin_le_one (4 * (m : ℝ) * θ), hm_sin]
  linarith

/-- [3, Lemma 2]. The uniform random iteration bound holds for every
search test and every parameter. -/
theorem BBHT_all (T : Test) (P : ℝ) : U01Y.BBHT T P :=
  fun hs0 hs1 hm => average_ge_quarter T (rounds P) hs0 hs1 hm

/-- [3, Lemma 2] holds at every threshold of the binary search. -/
theorem thresholdSearch_all {n v : ℕ} (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w : ℕ)
    (p : Coeff n v) : ThresholdSearch G ℓ w p :=
  fun W _ => BBHT_all (tourTest G ℓ w p W) (cycle n).P

end
end U01Q1
