import Mathlib
import U01C4_Num

/-!
# Claim C4, the optimal fractions of the exponent

For `β = (β0, β1, β2)` in the simplex, `x = β1 + 2 β2`, put
`G β = (3 - x) ln 2 - (1/2) (H β + (β1 + β2) ln 3 - 3 h (x/3))`
(`H` the Shannon entropy of `β`, `h` the binary entropy, natural logarithms).
Then `G β ≥ (1/2) ln (64 Phistar)`, with equality exactly at
`β = ((73 - 42 √3)/37, (60 √3 - 99)/37, (63 - 18 √3)/37)`.
-/

namespace U01C4
open Real

/-- Shannon entropy of three fractions (natural logarithm). -/
noncomputable def Hent (b0 b1 b2 : ℝ) : ℝ := negMulLog b0 + negMulLog b1 + negMulLog b2

/-- Binary entropy (natural logarithm). -/
noncomputable def hbin (y : ℝ) : ℝ := negMulLog y + negMulLog (1 - y)

/-- The exponent `G`, in natural units, of `2^L / sqrt P` per step for the fractions `β`. -/
noncomputable def Gfun (b0 b1 b2 : ℝ) : ℝ :=
  (3 - (b1 + 2 * b2)) * Real.log 2 -
    (1 / 2) * (Hent b0 b1 b2 + (b1 + b2) * Real.log 3 - 3 * hbin ((b1 + 2 * b2) / 3))

/-- The optimal fractions. -/
noncomputable def bstar0 : ℝ := (73 - 42 * √3) / 37
noncomputable def bstar1 : ℝ := (60 * √3 - 99) / 37
noncomputable def bstar2 : ℝ := (63 - 18 * √3) / 37

/-- Weights `π_i(u) = ω_i / Z` of the three classes. -/
noncomputable def piw (u : ℝ) : Fin 3 → ℝ
  | 0 => (1 / 64) / (D u / 64)
  | 1 => (3 * u / 16) / (D u / 64)
  | 2 => (3 * u ^ 2 / 4) / (D u / 64)

lemma gibbs_term {b w : ℝ} (hb : 0 ≤ b) (hw : 0 < w) :
    b - w ≤ b * Real.log b - b * Real.log w ∧
      (b * Real.log b - b * Real.log w = b - w → b = w) := by
  rcases hb.eq_or_lt with h0 | hpos
  · subst h0
    simp
    exact ⟨hw.le, fun h => h.symm⟩
  · have hr : 0 < w / b := div_pos hw hpos
    have hlog : Real.log (w / b) ≤ w / b - 1 := Real.log_le_sub_one_of_pos hr
    have e : Real.log (w / b) = Real.log w - Real.log b := Real.log_div hw.ne' hpos.ne'
    have h1 : b * (Real.log w - Real.log b) ≤ b * (w / b - 1) := mul_le_mul_of_nonneg_left (e ▸ hlog) hb
    have h2 : b * (w / b - 1) = w - b := by field_simp
    constructor
    · linarith
    · intro heq
      by_contra hne
      have hne' : w / b ≠ 1 := by
        intro h; apply hne; field_simp at h; linarith
      have hlt := Real.log_lt_sub_one_of_pos hr hne'
      have h3 : b * (Real.log w - Real.log b) < b * (w / b - 1) :=
        mul_lt_mul_of_pos_left (e ▸ hlt) hpos
      linarith

lemma hbin_eq {x : ℝ} (h0 : 0 < x) (h3 : x < 3) :
    3 * hbin (x / 3) = 3 * Real.log (1 + x / (3 - x)) - x * Real.log (x / (3 - x)) := by
  have h3x : 0 < 3 - x := by linarith
  have e1 : 1 + x / (3 - x) = 3 / (3 - x) := by field_simp; ring
  have e2 : 1 - x / 3 = (3 - x) / 3 := by ring
  unfold hbin
  simp only [Real.negMulLog, e2]
  rw [e1, Real.log_div (by norm_num) h3x.ne', Real.log_div h0.ne' h3x.ne',
    Real.log_div h0.ne' (by norm_num), Real.log_div h3x.ne' (by norm_num)]
  ring

lemma log64 : Real.log 64 = 6 * Real.log 2 := by
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num

lemma log16 : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num

lemma log4 : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

/-- Exact decomposition of `G` into a relative entropy and the logarithm of `64 Phi`. -/
theorem G_identity {b0 b1 b2 : ℝ} (hs : b0 + b1 + b2 = 1) (hx : 0 < b1 + 2 * b2)
    (hx3 : b1 + 2 * b2 < 3) :
    Gfun b0 b1 b2 =
      (1 / 2) * ((b0 * Real.log b0 - b0 * Real.log (piw ((b1 + 2 * b2) / (3 - (b1 + 2 * b2))) 0)) +
        (b1 * Real.log b1 - b1 * Real.log (piw ((b1 + 2 * b2) / (3 - (b1 + 2 * b2))) 1)) +
        (b2 * Real.log b2 - b2 * Real.log (piw ((b1 + 2 * b2) / (3 - (b1 + 2 * b2))) 2))) +
      (1 / 2) * Real.log (64 * Phi ((b1 + 2 * b2) / (3 - (b1 + 2 * b2)))) := by
  set x := b1 + 2 * b2 with hxdef
  have h3x : 0 < 3 - x := by linarith
  set u := x / (3 - x) with hu
  have hupos : 0 < u := div_pos hx h3x
  have hD : 0 < D u := D_pos hupos.le
  have hu1 : 0 < 1 + u := by linarith
  have hhb := hbin_eq hx hx3
  rw [← hu] at hhb
  have l0 : Real.log (piw u 0) = -(6 * Real.log 2) - (Real.log (D u) - 6 * Real.log 2) := by
    simp only [piw]
    rw [Real.log_div (by norm_num) (by positivity), one_div, Real.log_inv, log64,
      Real.log_div hD.ne' (by norm_num), log64]
  have l1 : Real.log (piw u 1) =
      (Real.log 3 + Real.log u - 4 * Real.log 2) - (Real.log (D u) - 6 * Real.log 2) := by
    simp only [piw]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) hupos.ne', log16,
      Real.log_div hD.ne' (by norm_num), log64]
  have l2 : Real.log (piw u 2) =
      (Real.log 3 + 2 * Real.log u - 2 * Real.log 2) - (Real.log (D u) - 6 * Real.log 2) := by
    simp only [piw]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, log4,
      Real.log_div hD.ne' (by norm_num), log64]
    push_cast; ring
  have lp : Real.log (64 * Phi u) = 6 * Real.log 2 + 3 * Real.log (1 + u) - Real.log (D u) := by
    unfold Phi
    rw [Real.log_mul (by norm_num) (by positivity), log64, Real.log_div (by positivity) hD.ne',
      Real.log_pow]
    push_cast; ring
  rw [l0, l1, l2, lp]
  unfold Gfun Hent
  simp only [Real.negMulLog]
  have hb0 : b0 = 1 - b1 - b2 := by linarith
  have h3h : hbin (x / 3) = Real.log (1 + u) - x / 3 * Real.log u := by
    have := hhb; linarith
  rw [h3h]
  rw [hb0, hxdef]
  ring

lemma Phi_pos_aux {u : ℝ} (hu : 0 < u) : 0 < Phi u := by
  unfold Phi; exact div_pos (by positivity) (D_pos hu.le)

lemma bstar_pos : 0 < bstar0 ∧ 0 < bstar1 ∧ 0 < bstar2 := by
  have h := s3_bounds
  unfold bstar0 bstar1 bstar2
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [h.1, h.2]

lemma bstar_sum : bstar0 + bstar1 + bstar2 = 1 := by
  unfold bstar0 bstar1 bstar2; ring

lemma bstar_x : bstar1 + 2 * bstar2 = (27 + 24 * √3) / 37 := by
  unfold bstar1 bstar2; ring

lemma bstar_u : (bstar1 + 2 * bstar2) / (3 - (bstar1 + 2 * bstar2)) = ustar := by
  have h := s3_bounds
  rw [bstar_x]
  have : (3 : ℝ) - (27 + 24 * √3) / 37 = (84 - 24 * √3) / 37 := by ring
  rw [this, div_div_div_cancel_right₀ (by norm_num : (37 : ℝ) ≠ 0)]
  have hpos : (84 - 24 * √3 : ℝ) ≠ 0 := by nlinarith [h.1, h.2]
  rw [div_eq_iff hpos]
  unfold ustar
  have := s3
  nlinarith [this]

lemma piw_ustar : piw ustar 0 = bstar0 ∧ piw ustar 1 = bstar1 ∧ piw ustar 2 = bstar2 := by
  have hD := D_ustar
  have hs := s3
  have hDne : (73 + 42 * √3 : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [piw]
    rw [hD]; unfold bstar0
    field_simp
    nlinarith [hs]
  · simp only [piw]
    rw [hD]; unfold bstar1 ustar
    field_simp
    nlinarith [hs]
  · simp only [piw]
    rw [hD]; unfold bstar2 ustar
    field_simp
    nlinarith [hs]

lemma piw_sum {u : ℝ} (hu : 0 < u) : piw u 0 + piw u 1 + piw u 2 = 1 := by
  have hD := D_pos hu.le
  simp only [piw]
  field_simp
  unfold D; ring

lemma piw_pos {u : ℝ} (hu : 0 < u) : 0 < piw u 0 ∧ 0 < piw u 1 ∧ 0 < piw u 2 := by
  have hD := D_pos hu.le
  simp only [piw]
  refine ⟨?_, ?_, ?_⟩ <;> positivity

/-- The minimum value `(1/2) ln (64 Phistar)` of `G` over the simplex. -/
noncomputable def Gstar : ℝ := (1 / 2) * Real.log (64 * Phistar)

theorem G_bstar : Gfun bstar0 bstar1 bstar2 = Gstar := by
  obtain ⟨p0, p1, p2⟩ := piw_ustar
  have hp := bstar_pos
  have hx : 0 < bstar1 + 2 * bstar2 := by linarith [hp.2.1, hp.2.2]
  have hx3 : bstar1 + 2 * bstar2 < 3 := by
    have := bstar_sum; linarith [hp.1]
  have := G_identity bstar_sum hx (by have := bstar_sum; linarith [hp.1, hp.2.1, hp.2.2])
  rw [bstar_u, p0, p1, p2, Phistar_eq] at this
  rw [this]; unfold Gstar; ring

theorem G_ge {b0 b1 b2 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (hs : b0 + b1 + b2 = 1) :
    Gstar ≤ Gfun b0 b1 b2 ∧
      (Gfun b0 b1 b2 = Gstar → b0 = bstar0 ∧ b1 = bstar1 ∧ b2 = bstar2) := by
  have hx3 : b1 + 2 * b2 < 3 := by linarith
  rcases (show 0 ≤ b1 + 2 * b2 by linarith).eq_or_lt with hx | hx
  · -- the boundary point
    have hb1 : b1 = 0 := by linarith
    have hb2 : b2 = 0 := by linarith
    have hb0 : b0 = 1 := by linarith
    subst hb1 hb2 hb0
    have hG : Gfun 1 0 0 = 3 * Real.log 2 := by
      unfold Gfun Hent hbin; simp
    have hlt : Gstar < 3 * Real.log 2 := by
      unfold Gstar
      have hPhi1 : Phistar < 1 := by
        have := s3_bounds.1; unfold Phistar; nlinarith
      have : Real.log (64 * Phistar) < Real.log 64 := Real.log_lt_log (by have := Phistar_pos; positivity) (by nlinarith)
      rw [log64] at this; linarith
    rw [hG]
    exact ⟨hlt.le, fun h => by linarith⟩
  · set x := b1 + 2 * b2 with hxdef
    have h3x : 0 < 3 - x := by linarith
    set u := x / (3 - x) with hu
    have hupos : 0 < u := div_pos hx h3x
    have hid := G_identity hs hx hx3
    rw [← hxdef, ← hu] at hid
    obtain ⟨q0, q1, q2⟩ := piw_pos hupos
    have g0 := gibbs_term h0 q0
    have g1 := gibbs_term h1 q1
    have g2 := gibbs_term h2 q2
    have hps := piw_sum hupos
    have hPhi : Phistar ≤ Phi u := Phi_ge hupos
    have hlog : Real.log (64 * Phistar) ≤ Real.log (64 * Phi u) :=
      Real.log_le_log (by have := Phistar_pos; positivity) (by linarith)
    constructor
    · unfold Gstar; rw [hid]; nlinarith [g0.1, g1.1, g2.1]
    · intro heq
      unfold Gstar at heq
      rw [hid] at heq
      have e1 : b0 * Real.log b0 - b0 * Real.log (piw u 0) = b0 - piw u 0 := by
        have := g0.1; nlinarith [g1.1, g2.1]
      have e2 : b1 * Real.log b1 - b1 * Real.log (piw u 1) = b1 - piw u 1 := by
        have := g1.1; nlinarith [g0.1, g2.1]
      have e3 : b2 * Real.log b2 - b2 * Real.log (piw u 2) = b2 - piw u 2 := by
        have := g2.1; nlinarith [g0.1, g1.1]
      have hlogeq : Real.log (64 * Phi u) = Real.log (64 * Phistar) := by
        nlinarith [g0.1, g1.1, g2.1]
      have hPeq : Phi u = Phistar := by
        have := Real.log_injOn_pos (Set.mem_Ioi.2 (by have := Phi_pos_aux hupos; positivity))
          (Set.mem_Ioi.2 (by have := Phistar_pos; positivity)) hlogeq
        linarith
      have hueq : u = ustar := (Phi_eq_iff hupos).1 hPeq
      have f0 := g0.2 e1
      have f1 := g1.2 e2
      have f2 := g2.2 e3
      rw [hueq] at f0 f1 f2
      obtain ⟨p0, p1, p2⟩ := piw_ustar
      exact ⟨f0.trans p0, f1.trans p1, f2.trans p2⟩

end U01C4
