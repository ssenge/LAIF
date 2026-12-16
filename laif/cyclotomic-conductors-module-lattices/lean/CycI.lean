import Mathlib
import CycA
import CycB
import CycC
import CycD
import CycE
import CycF
import CycG
import CycH
/-! # Theorem 10(c) (final step), Theorem 11(b), Theorem 3(b) rescalings

Cited primitives (hypotheses, never axioms): `ThmCc` ([1, Theorem C(c)] with the window property of
[1, Lemma 12.9] as an input) and `Cor136c` ([1, Corollary 13.6(c)]).  Proved (ours): the window property over
`F_q[x]/(f)` from the norm bound (Lemma 13(d)), the norm step, the call count of the rank-two algorithm of
Theorem 11(b) with one oracle call to the canonical filtration of Theorem 3(a), and the rescalings by `ν_c` of
Theorem 3(b).
-/
open Polynomial

namespace CycI

/-! ## A. Theorem 10(c) -/

section ThmC
variable (F : Type*) [Field F] [Fintype F]

/-- Window property replacing [1, Lemma 12.9]: for a monic divisor `g` of `f` with `f(0) ≠ 0`, of ideal norm
`|F|^{deg g} ≤ |F|^{n/2}` (so that `κ = n - deg g` satisfies `n ≤ 2 κ`), a multiple `p` of `g` of degree `< n` whose
coefficients vanish in the top window `j ≥ n - κ`, or in the bottom window `j < κ`, is zero. -/
def Lemma129Window (n : ℕ) : Prop :=
  ∀ (f g p : F[X]) (κ : ℕ), f.coeff 0 ≠ 0 → g ∣ f → g.natDegree + κ = n → g.Monic → p.degree < n → g ∣ p →
    ((Fintype.card F : ℝ) ^ g.natDegree ≤ (Fintype.card F : ℝ) ^ ((n : ℝ) / 2)) →
    n ≤ 2 * κ ∧ ((∀ j, n - κ ≤ j → p.coeff j = 0) → p = 0) ∧ ((∀ j, j < κ → p.coeff j = 0) → p = 0)

/-- Lemma 13(d) gives the window property. -/
theorem window_holds (n : ℕ) : Lemma129Window F n := by
  intro f g p κ hf0 hgf hg hgm hp hdvd hnorm
  refine ⟨?_, (CycC.lemma13d_window f g p n κ hf0 hgf hg hgm hp hdvd).1,
    (CycC.lemma13d_window f g p n κ hf0 hgf hg hgm hp hdvd).2⟩
  have hq : (1 : ℝ) < Fintype.card F := by
    have : 1 < Fintype.card F := Fintype.one_lt_card
    exact_mod_cast this
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff hq] at hnorm
  have : (g.natDegree : ℝ) ≤ n / 2 := hnorm
  have h2 : 2 * g.natDegree ≤ n := by
    have : (2 * g.natDegree : ℝ) ≤ n := by linarith
    exact_mod_cast this
  omega

/-- Without `f(0) ≠ 0` the window property fails (`f = g = p = X`, `n = 2`, `κ = 1`, over `F_2`). -/
theorem window_fails_without_f0 :
    ¬ (∀ (f g p : (ZMod 2)[X]) (κ : ℕ), g ∣ f → g.natDegree + κ = 2 → g.Monic → p.degree < 2 → g ∣ p →
      (((∀ j, j < κ → p.coeff j = 0) → p = 0))) := by
  intro h
  have := h X X X 1 dvd_rfl (by simp) monic_X (by simp) dvd_rfl
    (by intro j hj; interval_cases j; simp)
  exact X_ne_zero this

end ThmC

/-- [1, Theorem C(c)] over `R` as used in Theorem 10(c): under the coefficient hypothesis `Coef` (the coefficient
bound and (Small ratio, conductor c)) and the window property `Win` of [1, Lemma 12.9], the conclusion `Concl` of
[1, Theorem C(c)] (rounded samples recovered, except with the stated probability) holds. -/
def ThmCc (Coef Win Concl : Prop) : Prop := Coef → Win → Concl

/-- **Theorem 10(c).** With `q = |F|`, the coefficient bound `b ≤ (ν/τ)(q/n)^{1/2}`, `nd(a_s) ≤ τ b n^{1/2}`, we get
`nd(a_s) ≤ ν q^{1/2}`, `Nm(a_s) ≤ q^{n/2}`, the window property in place of [1, Lemma 12.9], and so the conclusion
of [1, Theorem C(c)]. -/
theorem thm10c_final (F : Type*) [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) {ν τ b nd : ℝ} (hν : 0 < ν)
    (hτ : 0 < τ) (hnd0 : 0 ≤ nd) (hb : b ≤ ν / τ * Real.sqrt (Fintype.card F / n)) (hnd : nd ≤ τ * b * Real.sqrt n)
    {Coef Concl : Prop} (hCoef : Coef) (hC : ThmCc Coef (Lemma129Window F n) Concl) :
    (nd ≤ ν * Real.sqrt (Fintype.card F) ∧ (nd / ν) ^ n ≤ (Fintype.card F : ℝ) ^ ((n : ℝ) / 2))
      ∧ Lemma129Window F n ∧ Concl := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hw := window_holds F n
  exact ⟨CycH.thm10c_norm hn hν hτ hq hnd0 hb hnd, hw, hC hCoef hw⟩

/-- Non-vacuity: `F = F_2`, `n = 1`, `ν = τ = b = nd = 1`. -/
theorem thm10c_final_inst :
    ((1 : ℝ) ≤ Real.sqrt 2 ∧ ((1:ℝ) / 1) ^ 1 ≤ (Fintype.card (ZMod 2) : ℝ) ^ (((1:ℕ) : ℝ) / 2)) ∧
      Lemma129Window (ZMod 2) 1 ∧ True := by
  refine ⟨?_, window_holds _ _, trivial⟩
  have hq : (0:ℝ) < (Fintype.card (ZMod 2) : ℝ) := by exact_mod_cast Fintype.card_pos
  have := thm10c_final (ZMod 2) (n := 1) (by norm_num) (ν := 1) (τ := 1) (b := 1) (nd := 1) (by norm_num)
    (by norm_num) (by norm_num) (by simp [ZMod.card])
    (by simp) (Coef := True) (Concl := True) trivial (fun _ _ => trivial)
  simpa [ZMod.card] using this.1

/-- Failing case: without the coefficient hypothesis the bound `nd ≤ ν q^{1/2}` is false
(`ν = τ = 1`, `n = 1`, `q = 1`, `b = nd = 2`). -/
theorem thm10c_norm_fails : ¬ ((2 : ℝ) ≤ 1 * Real.sqrt 1) := by simp

/-! ## B. Theorem 11(b) -/

/-- A module lattice of rank two, abstractly: the submodules, the top one `M`, rank, normalized determinant and
saturation of each submodule. -/
structure Lat2 where
  Sub : Type
  top : Sub
  rk : Sub → ℕ
  nd : Sub → ℝ
  sat : Sub → Prop

/-- `L` is a saturated rank-one submodule with `nd(L) < nd(M)`. -/
def Lat2.Cand (M : Lat2) (L : M.Sub) : Prop := M.sat L ∧ M.rk L = 1 ∧ M.nd L < M.nd M.top

/-- [1, Corollary 13.6(c)] for rank two: the canonical filtration of `M` is `0 ⊊ L ⊊ M` (`some L`), and then `L` is
the unique saturated rank-one submodule of smaller normalized determinant, or it is `0 ⊊ M` (`none`), and then
there is none (`M` is semistable). -/
def Cor136c (M : Lat2) (filt : Option M.Sub) : Prop :=
  match filt with
  | some L => M.Cand L ∧ ∀ L', M.Cand L' → L' = L
  | none => ∀ L', ¬ M.Cand L'

/-- The algorithm of Theorem 11(b): one query to the canonical filtration algorithm (Theorem 3(a), rank two),
and output of its rank-one term, or `none` as the certificate that `M` is semistable. -/
def alg11b (M : Lat2) : CycG.Prog Unit (Option M.Sub) (Option M.Sub) :=
  .query () fun f => .ret f

/-- **Theorem 11(b).** If the oracle returns the canonical filtration (and [1, Corollary 13.6(c)] holds for it), the
output `L` is the unique saturated rank-one submodule with `nd(L) < nd(M)`, and `none` certifies that there is none;
the algorithm makes one query and has no cost of its own beyond that of the oracle. -/
theorem thm11b (M : Lat2) (o : Unit → Option M.Sub × ℕ) (h : Cor136c M (o ()).1) :
    (∀ L, M.Cand L ↔ ((alg11b M).trace o).res = some L) ∧ (∀ L L', M.Cand L → M.Cand L' → L = L')
      ∧ ((alg11b M).trace o).qs.length = 1 ∧ ((alg11b M).trace o).own = 0
      ∧ ((alg11b M).trace o).osteps = (o ()).2 := by
  have hres : ((alg11b M).trace o).res = (o ()).1 := rfl
  refine ⟨?_, ?_, rfl, rfl, by simp [alg11b, CycG.Prog.trace]⟩
  · intro L
    rw [hres]
    cases hf : (o ()).1 with
    | none => rw [hf] at h; simp only [Cor136c] at h; simpa using h L
    | some L0 =>
      rw [hf] at h; simp only [Cor136c] at h
      constructor
      · intro hL; rw [h.2 L hL]
      · intro e; cases e; exact h.1
  · intro L L' hL hL'
    cases hf : (o ()).1 with
    | none => rw [hf] at h; exact absurd hL (h L)
    | some L0 => rw [hf] at h; exact (h.2 L hL).trans (h.2 L' hL').symm

/-- Non-vacuity: a lattice with a unique candidate `L = 1` (submodules `0, L, M` as `Fin 3`). -/
def latOK : Lat2 where
  Sub := Fin 3
  top := 2
  rk := ![0, 1, 2]
  nd := ![0, 1, 2]
  sat := fun _ => True

theorem cor136c_inst : Cor136c latOK (some (1 : Fin 3)) := by
  refine ⟨⟨trivial, rfl, by simp [latOK]⟩, fun L' hL' => ?_⟩
  obtain ⟨-, hr, hn⟩ := hL'
  change Fin 3 at L'
  fin_cases L' <;> simp_all [latOK]

/-- Failing case: with two candidates (`Fin 4`, ranks `0,1,1,2`) uniqueness fails, and no filtration satisfies
[1, Corollary 13.6(c)]; so the hypothesis is what gives uniqueness. -/
def latTwo : Lat2 where
  Sub := Fin 4
  top := 3
  rk := ![0, 1, 1, 2]
  nd := ![0, 1, 1, 2]
  sat := fun _ => True

theorem latTwo_not_unique : ¬ (∀ L L' : latTwo.Sub, latTwo.Cand L → latTwo.Cand L' → L = L') := by
  intro h
  have := h (1 : Fin 4) (2 : Fin 4) ⟨trivial, rfl, by simp [latTwo]⟩ ⟨trivial, rfl, by simp [latTwo]⟩
  exact (by decide : (1 : Fin 4) ≠ 2) this

theorem latTwo_no_filt : ∀ f, ¬ Cor136c latTwo f := by
  intro f hf
  cases f with
  | none => exact hf (1 : Fin 4) ⟨trivial, rfl, by simp [latTwo]⟩
  | some L =>
    have h1 := hf.2 (1 : Fin 4) ⟨trivial, rfl, by simp [latTwo]⟩
    have h2 := hf.2 (2 : Fin 4) ⟨trivial, rfl, by simp [latTwo]⟩
    exact (by decide : (1 : Fin 4) ≠ 2) (h1.trans h2.symm)

/-! ## C. Theorem 3(b): rescalings by `ν_c` -/

/-- (b) Part (b) of [1, Theorem B], `Φ_r/ν_c` in place of `Φ_r`: from [1, Corollary 13.2] with the embedding
lattice, the vectors have norm at most `Φ λ/(κ ν)` with `κ ≥ 1`, hence at most `(Φ/ν) λ`. -/
theorem thm3b_b_scale {Φ lam κ ν x : ℝ} (hν : 0 < ν) (hκ : 1 ≤ κ) (hΦ : 0 ≤ Φ) (hl : 0 ≤ lam)
    (hx : x ≤ Φ * lam / (κ * ν)) : x ≤ Φ / ν * lam := by
  refine hx.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hν]
  have : 0 ≤ Φ * lam := mul_nonneg hΦ hl
  nlinarith [mul_nonneg (mul_nonneg this (sub_nonneg.2 hκ)) hν.le]

/-- (c) Part (c) of [1, Theorem B]: if `½ κ^{-1/2} ν α ≤ ϱ` (`κ ≥ 1`, `α ≥ 0`), then `α/κ ≤ 2ϱ/ν`. -/
theorem thm3b_c_ratio {κ α ν ϱ : ℝ} (hκ : 1 ≤ κ) (hα : 0 ≤ α) (hν : 0 < ν)
    (hlo : 1 / 2 * (Real.sqrt κ)⁻¹ * ν * α ≤ ϱ) : α / κ ≤ 2 * ϱ / ν := by
  have hs : 1 ≤ Real.sqrt κ := by rw [Real.one_le_sqrt]; exact hκ
  have hk : κ = Real.sqrt κ * Real.sqrt κ := (Real.mul_self_sqrt (by linarith)).symm
  set s := Real.sqrt κ
  have hs0 : 0 < s := by linarith
  rw [div_le_div_iff₀ (by linarith) hν]
  have hϱ : 0 ≤ ϱ := le_trans (by positivity) hlo
  have h1 : α * ν ≤ 2 * ϱ * s := by
    have : 1 / 2 * s⁻¹ * ν * α * s = 1 / 2 * ν * α := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hlo hs0.le]
  have hsk : s ≤ κ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsk (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hϱ)]

/-- (c) The radius window is nonempty: `½ κ^{-1/2} ν α_{i+1} ≤ ϱ < ½ ν α_{i+1}` for `κ > 1`. -/
theorem thm3b_c_window_nonempty {κ α ν : ℝ} (hκ : 1 < κ) (hα : 0 < α) (hν : 0 < ν) :
    ∃ ϱ, 1 / 2 * (Real.sqrt κ)⁻¹ * ν * α ≤ ϱ ∧ ϱ < 1 / 2 * ν * α := by
  have hs : 1 < Real.sqrt κ := by rw [Real.lt_sqrt (by norm_num)]; simpa using hκ
  refine ⟨1 / 2 * (Real.sqrt κ)⁻¹ * ν * α, le_rfl, ?_⟩
  have : (Real.sqrt κ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have h2 : 0 < 1 / 2 * ν * α := by positivity
  calc 1 / 2 * (Real.sqrt κ)⁻¹ * ν * α = (Real.sqrt κ)⁻¹ * (1 / 2 * ν * α) := by ring
    _ < 1 * (1 / 2 * ν * α) := mul_lt_mul_of_pos_right this h2
    _ = _ := one_mul _

/-- (d) Part (d) of [1, Theorem B]: the width condition `ς ≥ ς_ε ηdet/ν` is the condition of [1] on `ν ς`:
`ς_ε ηdet ≤ ν ς`. -/
theorem thm3b_d_width {ςε ηd ν ς : ℝ} (hν : 0 < ν) (h : ς ≥ ςε * ηd / ν) : ςε * ηd ≤ ν * ς := by
  rw [ge_iff_le, div_le_iff₀ hν] at h
  linarith

/-- Failing case: without `κ ≥ 1` the conclusion of part (c) fails
(`κ = 1/4`, `α = 1`, `ν = 1`, `ϱ = 1/2 · 2 = 1`: `α/κ = 4 > 2`). -/
theorem thm3b_c_needs_kappa : ¬ ((1:ℝ) / (1/4) ≤ 2 * 1 / 1) := by norm_num

/-- Non-vacuity of (c): `κ = 4`, `α = 1`, `ν = 1`, `ϱ = 1/4`: `1/4 = α/κ ≤ 2ϱ/ν = 1/2`. -/
theorem thm3b_c_inst : (1:ℝ) / 4 ≤ 2 * (1 / 4) / 1 :=
  by have := @thm3b_c_ratio 4 1 1 (1/4) (by norm_num) (by norm_num) (by norm_num)
       (by rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)]; norm_num)
     simpa using this

end CycI

#print axioms CycI.window_holds
#print axioms CycI.window_fails_without_f0
#print axioms CycI.thm10c_final
#print axioms CycI.thm10c_final_inst
#print axioms CycI.thm10c_norm_fails
#print axioms CycI.thm11b
#print axioms CycI.cor136c_inst
#print axioms CycI.latTwo_not_unique
#print axioms CycI.latTwo_no_filt
#print axioms CycI.thm3b_b_scale
#print axioms CycI.thm3b_c_ratio
#print axioms CycI.thm3b_c_window_nonempty
#print axioms CycI.thm3b_d_width
#print axioms CycI.thm3b_c_needs_kappa
#print axioms CycI.thm3b_c_inst
