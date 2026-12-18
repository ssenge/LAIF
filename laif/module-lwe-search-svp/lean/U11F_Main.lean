import Mathlib
import U11F_Arith
import U11F_Model

/-!
Nearly orthogonal vector from a slot segment that is not decodable.
Part A: a column of largest norm of `W'` is nonzero and nearly orthogonal to `S`.
Part B: if `Θ ≥ θ₀` and `‖W‖_F > Θ/(40 n^{1/2})`, the test passes.
-/

set_option maxHeartbeats 1000000
namespace U11F

/-- Part A: the arithmetic closes for `C ≥ 10^5`. -/
theorem partA {n N : ℕ} (hn : 16 ≤ n) (hN : 2 * N ≤ n)
    {ϖ h m' ε' C Θ Θ' : ℝ} (hϖ : 0 < ϖ) (hh : 1 ≤ h) (hm : 0 < m') (hε0 : 0 ≤ ε')
    (hC : 100000 ≤ C) (hε : ε' ≤ ϖ / (C * (n : ℝ) ^ 3 * m' * h))
    (heh : Real.exp h ≤ 3 * Real.sqrt n)
    (S : Submodule ℝ (Vsp n)) (W W' : Esp n N →L[ℝ] Vsp n)
    (hmom : MoMAcc (theta0 ϖ h) Θ Θ' W W') (hb : Bound5d S W m' ε' h Θ)
    (hpass : TestPasses (theta0 ϖ h) Θ' W')
    (k : Fin (n + N)) (hk : ∀ j, ‖col W' j‖ ≤ ‖col W' k‖) :
    Θ' / (50 * Real.sqrt (n + N : ℕ) * Real.sqrt n) ≤ ‖col W' k‖ ∧ 0 < ‖col W' k‖ ∧
      ∀ w ∈ S, |inner ℝ (col W' k) w| ≤ ‖col W' k‖ / (8 * n) * ‖w‖ := by
  set θ0 := theta0 ϖ h with hθ0
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : 2 * (N : ℝ) ≤ n := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : 4 ≤ Real.sqrt n := by
    rw [show (4:ℝ) = Real.sqrt 16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hnr
  have hs0 : 0 < Real.sqrt n := by linarith
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hh0 : 0 < h := by linarith
  have hθ0eq : θ0 / 2 = ϖ ^ 2 / (8 * h ^ 2) := by
    rw [hθ0, theta0]; field_simp; ring
  have hθ00 : 0 ≤ θ0 := by rw [hθ0, theta0]; positivity
  have hΘ'1 : θ0 / 2 ≤ Θ' := hpass.1
  have hΘ'0 : 0 < Θ' := by
    have : 0 < θ0 := by rw [hθ0, theta0]; positivity
    linarith
  have he2 : eps2 θ0 n ≤ Θ' / (4000 * (n:ℝ) ^ 2) := by
    unfold eps2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < (n:ℝ)^2 := by positivity
    nlinarith
  have he2' : eps2 θ0 n ≤ Θ' / 4000 := by
    refine he2.trans ?_
    have : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    exact div_le_div_of_nonneg_left hΘ'0.le (by norm_num) (by nlinarith)
  obtain ⟨hm1, hm2⟩ := hmom
  have hΘle : Θ ≤ 1.01 * Θ' := by
    have := (abs_le.mp hm1).1
    linarith
  have hΘ0 : 0 ≤ Θ := by
    have := (abs_le.mp hm1).2
    have := (abs_le.mp hm1).1
    linarith
  -- lower bound of the norm
  have hfrob : Θ' / (50 * Real.sqrt n) ≤ frob W' := hpass.2
  have hF := frob_le_col W' k hk
  have hsq : 0 < Real.sqrt ((n + N : ℕ) : ℝ) := Real.sqrt_pos.mpr (by push_cast; positivity)
  have hlow : Θ' / (50 * Real.sqrt ((n + N : ℕ) : ℝ) * Real.sqrt n) ≤ ‖col W' k‖ := by
    have h1 : Θ' / (50 * Real.sqrt n) ≤ Real.sqrt ((n + N : ℕ) : ℝ) * ‖col W' k‖ := hfrob.trans hF
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  have hpos : 0 < ‖col W' k‖ := lt_of_lt_of_le (by positivity) hlow
  refine ⟨hlow, hpos, ?_⟩
  intro w hw
  -- the product of square roots
  have hprod : Real.sqrt ((n + N : ℕ) : ℝ) * Real.sqrt n ≤ 5 / 4 * n := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    push_cast
    nlinarith
  have hL : Θ' / (500 * (n:ℝ) ^ 2) ≤ ‖col W' k‖ / (8 * n) := by
    have : Θ' / (50 * (5 / 4 * n)) ≤ ‖col W' k‖ := by
      refine le_trans ?_ hlow
      rw [show 50 * Real.sqrt ((n + N : ℕ) : ℝ) * Real.sqrt n
          = 50 * (Real.sqrt ((n + N : ℕ) : ℝ) * Real.sqrt n) by ring]
      exact div_le_div_of_nonneg_left hΘ'0.le (by positivity) (by linarith)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  -- orthogonality
  have hB := term_bound (s := Real.sqrt n) (ϖ := ϖ) (h := h) (m' := m') (ε' := ε') (C := C)
    (Θ := Θ) (Θ' := Θ') (E := Real.exp h) hs hC hh hϖ hm hε0
    (by rw [hss]; exact hε) heh (Real.exp_pos h).le hΘle hΘ0
    (by rw [← hθ0eq]; exact hΘ'1)
  have hpow : Real.sqrt n ^ 4 = (n:ℝ) ^ 2 := by rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, hss]
  rw [hpow] at hB
  have hek : ‖(EuclideanSpace.single k (1:ℝ) : Esp n N)‖ = 1 := by simp
  have h1 : |inner ℝ (col W k) w| ≤ 30 * m' * ε' * Real.exp h * Real.sqrt Θ * ‖w‖ := by
    have := hb (EuclideanSpace.single k 1) w hw
    rw [hek, mul_one] at this
    exact this
  have h2 : |inner ℝ (col (W' - W) k) w| ≤ eps2 θ0 n * ‖w‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right ((col_le_frob _ k).trans hm2) (norm_nonneg _)
  have hsplit : inner ℝ (col W' k) w = inner ℝ (col W k) w + inner ℝ (col (W' - W) k) w := by
    rw [col_sub, inner_sub_left]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hw0 := norm_nonneg w
  have hsum : 30 * m' * ε' * Real.exp h * Real.sqrt Θ + eps2 θ0 n ≤ ‖col W' k‖ / (8 * n) := by
    refine le_trans ?_ hL
    have : Θ' / (500 * (n:ℝ) ^ 2) = Θ' / (1000 * (n:ℝ) ^ 2) + Θ' / (1000 * (n:ℝ) ^ 2) := by
      field_simp; ring
    have h4 : Θ' / (4000 * (n:ℝ) ^ 2) ≤ Θ' / (1000 * (n:ℝ) ^ 2) :=
      div_le_div_of_nonneg_left hΘ'0.le (by positivity) (by nlinarith)
    linarith
  nlinarith


/-- Part B (exhaustiveness): if `Θ ≥ θ₀` and `‖W‖_F > Θ / (40 n^{1/2})`, the test passes. -/
theorem partB {n N : ℕ} (hn : 16 ≤ n) {ϖ h Θ Θ' : ℝ} (hϖ : 0 < ϖ) (hh : 1 ≤ h)
    (W W' : Esp n N →L[ℝ] Vsp n) (hmom : MoMAcc (theta0 ϖ h) Θ Θ' W W')
    (hΘ : theta0 ϖ h ≤ Θ) (hW : Θ / (40 * Real.sqrt n) < frob W) :
    TestPasses (theta0 ϖ h) Θ' W' := by
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : 4 ≤ Real.sqrt n := by
    rw [show (4:ℝ) = Real.sqrt 16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hnr
  have hs0 : 0 < Real.sqrt n := by linarith
  have hh0 : 0 < h := by linarith
  have hθ00 : 0 < theta0 ϖ h := by unfold theta0; positivity
  obtain ⟨hm1, hm2⟩ := hmom
  have he := eps2_le (n := n) hn hθ00.le
  have hab := abs_le.mp hm1
  have hx0 : 0 ≤ eps2 (theta0 ϖ h) n := by unfold eps2; positivity
  set x := eps2 (theta0 ϖ h) n with hx
  have hΘ'1 : theta0 ϖ h / 2 ≤ Θ' := by nlinarith
  refine ⟨hΘ'1, ?_⟩
  have h1 := frob_sub_le W W'
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hΘx : 8000 * (n:ℝ) ^ 2 * x ≤ Θ := by
    have : x * (8000 * (n:ℝ) ^ 2) = theta0 ϖ h := by
      rw [hx]; unfold eps2; field_simp
    linarith
  have hΘx2 : (200 * Real.sqrt n + 4) * x ≤ Θ := by
    refine le_trans ?_ hΘx
    have hp : 200 * Real.sqrt n + 4 ≤ 8000 * (n:ℝ) ^ 2 := by
      have : (16:ℝ) ≤ n := hnr
      have : Real.sqrt n ≤ n := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_right hp hx0 |> fun h => by linarith [h]
  have hΘ'le : Θ' ≤ Θ + x := by linarith
  have hfin : (Θ + x) / (50 * Real.sqrt n) ≤ Θ / (40 * Real.sqrt n) - x := by
    rw [div_sub' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc Θ' / (50 * Real.sqrt n) ≤ (Θ + x) / (50 * Real.sqrt n) :=
        div_le_div_of_nonneg_right hΘ'le (by positivity)
    _ ≤ Θ / (40 * Real.sqrt n) - x := hfin
    _ ≤ frob W - x := by linarith
    _ ≤ frob W - frob (W' - W) := by linarith
    _ ≤ frob W' := h1

/-- Main theorem for the nearly orthogonal vector of step 7. -/
theorem nearly_orthogonal_step7 {n N : ℕ} (hn : 16 ≤ n) (hN : 2 * N ≤ n)
    {ϖ h m' ε' C Θ Θ' : ℝ} (hϖ : 0 < ϖ) (hh : 1 ≤ h) (hm : 0 < m') (hε0 : 0 ≤ ε')
    (hC : 100000 ≤ C) (hε : ε' ≤ ϖ / (C * (n : ℝ) ^ 3 * m' * h))
    (heh : Real.exp h ≤ 3 * Real.sqrt n)
    (S : Submodule ℝ (Vsp n)) (W W' : Esp n N →L[ℝ] Vsp n) (dec : Prop)
    (hmom : MoMAcc (theta0 ϖ h) Θ Θ' W W') (hb : Bound5d S W m' ε' h Θ)
    (hdich : Dich (n := n) (N := N) dec (theta0 ϖ h) Θ W) (hnd : ¬ dec) :
    Θ < theta0 ϖ h ∨
      (TestPasses (theta0 ϖ h) Θ' W' ∧
        ∀ k : Fin (n + N), (∀ j, ‖col W' j‖ ≤ ‖col W' k‖) →
          Θ' / (50 * Real.sqrt (n + N : ℕ) * Real.sqrt n) ≤ ‖col W' k‖ ∧ 0 < ‖col W' k‖ ∧
            ∀ w ∈ S, |inner ℝ (col W' k) w| ≤ ‖col W' k‖ / (8 * n) * ‖w‖) := by
  by_cases hlt : Θ < theta0 ϖ h
  · exact Or.inl hlt
  · right
    have hge : theta0 ϖ h ≤ Θ := not_lt.mp hlt
    rcases hdich with hd | hd | hd
    · exact absurd hd hnd
    · exact absurd hd hlt
    · have hp := partB hn hϖ hh W W' hmom hge hd
      exact ⟨hp, fun k hk => partA hn hN hϖ hh hm hε0 hC hε heh S W W' hmom hb hp k hk⟩

end U11F
