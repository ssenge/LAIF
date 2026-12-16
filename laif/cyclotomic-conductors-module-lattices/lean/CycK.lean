import Mathlib
import CycC
import CycG
import CycH
import CycI
/-! # Theorem 10(c) (final step) and Theorem 11(b) in the finite probability model

Theorem 10(c).  A random sample `ω` of a finite probability space `D` gives a monic divisor `g ω` of `f` over `F_q`
(the generator of the ideal `a_s`), with `nd(a_s) ≤ τ b n^{1/2}`, `b ≤ (ν/τ)(q/n)^{1/2}` and
`Nm(a_s) = q^{deg g} = (nd(a_s)/ν)^n`.  Proved: for every sample the norm bound `nd(a_s) ≤ ν q^{1/2}`, the bound
`2 deg g ≤ n`, and the window property of Lemma 13(d) (a multiple of `g` of degree `< n` vanishing in the top or the
bottom window is zero).  The cited result `ThmCcProb` (the recovery of the rounded samples with failure probability at
most `p`, given the coefficient bound and the window property for every sample) then gives the probability bound.

Theorem 11(b).  A random module lattice `M ω` of rank two and one query to the canonical filtration of rank two.  The
cited result is the correctness `Cor136c` of the filtration, which holds except with probability `δ` over the
oracle; proved: the output is the unique saturated rank-one submodule of smaller normalized determinant, or `none`
certifies that there is none, except with probability `δ`; the program makes one query and its cost is the cost of
the query.
-/
open Polynomial

namespace CycK

/-! ## A. Theorem 10(c), final step -/

section ThmC
variable (F : Type*) [Field F]

/-- The window property of Lemma 13(d) for `g` of degree `n - κ`: a multiple of `g` of degree `< n` whose
coefficients vanish in the top window `j ≥ n - κ`, or in the bottom window `j < κ`, is zero. -/
def WinFor (n : ℕ) (g : F[X]) (κ : ℕ) : Prop :=
  ∀ p : F[X], p.degree < n → g ∣ p →
    ((∀ j, n - κ ≤ j → p.coeff j = 0) → p = 0) ∧ ((∀ j, j < κ → p.coeff j = 0) → p = 0)

theorem winFor_of_divisor {f g : F[X]} {n κ : ℕ} (hf0 : f.coeff 0 ≠ 0) (hgf : g ∣ f)
    (hg : g.natDegree + κ = n) (hgm : g.Monic) : WinFor F n g κ :=
  fun p hp hd => CycC.lemma13d_window f g p n κ hf0 hgf hg hgm hp hd

/-- For a sample of ideal norm `q^{deg g} ≤ q^{n/2}` one has `2 deg g ≤ n`. -/
theorem two_deg_le {q : ℝ} (hq : 1 < q) {n d : ℕ} (h : q ^ d ≤ q ^ ((n : ℝ) / 2)) : 2 * d ≤ n := by
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff hq] at h
  have : (2 * d : ℝ) ≤ n := by linarith
  exact_mod_cast this

end ThmC

section Thm10c
variable {Ω : Type*} [Fintype Ω] (F : Type*) [Field F] [Fintype F]

/-- [1, Theorem C(c)] over `R` in the form used in Theorem 10(c): if the coefficient hypothesis `Coef` and the window
property `Win` (in place of [1, Lemma 12.9]) hold, then the rounded samples are recovered except with probability at
most `p`. -/
def ThmCcProb (D : CycH.Dist Ω) (Rec : Ω → Prop) (p : ℝ) (Coef Win : Prop) : Prop :=
  Coef → Win → D.pr (fun ω => ¬ Rec ω) ≤ p

/-- **Theorem 10(c), final step.**  For `q = |F|`, a monic divisor `g ω` of `f` with `f(0) ≠ 0` for every sample, the
coefficient bound `b ω ≤ (ν/τ)(q/n)^{1/2}`, `nd ω ≤ τ b ω n^{1/2}`, and `Nm(a_s) = q^{deg g ω} = (nd ω/ν)^n`, every
sample has `nd ≤ ν q^{1/2}`, `2 deg g ω ≤ n` and the window property for `g ω` with `κ = n - deg g ω`; hence
[1, Theorem C(c)] gives the failure probability bound `p`. -/
theorem thm10c_final {D : CycH.Dist Ω} {n : ℕ} (hn : 0 < n) {ν τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ)
    {b nd : Ω → ℝ} {g : Ω → F[X]} {f : F[X]} (hf0 : f.coeff 0 ≠ 0)
    (hgm : ∀ ω, (g ω).Monic) (hgf : ∀ ω, g ω ∣ f) (hnd0 : ∀ ω, 0 ≤ nd ω)
    (hb : ∀ ω, b ω ≤ ν / τ * Real.sqrt (Fintype.card F / n)) (hnd : ∀ ω, nd ω ≤ τ * b ω * Real.sqrt n)
    (hNm : ∀ ω, (Fintype.card F : ℝ) ^ (g ω).natDegree = (nd ω / ν) ^ n)
    {Rec : Ω → Prop} {p : ℝ}
    (hC : ThmCcProb D Rec p (∀ ω, b ω ≤ ν / τ * Real.sqrt (Fintype.card F / n) ∧ nd ω ≤ τ * b ω * Real.sqrt n)
      (∀ ω, 2 * (g ω).natDegree ≤ n ∧ WinFor F n (g ω) (n - (g ω).natDegree))) :
    (∀ ω, nd ω ≤ ν * Real.sqrt (Fintype.card F) ∧ 2 * (g ω).natDegree ≤ n ∧
      WinFor F n (g ω) (n - (g ω).natDegree)) ∧ D.pr (fun ω => ¬ Rec ω) ≤ p := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have key : ∀ ω, 2 * (g ω).natDegree ≤ n ∧ WinFor F n (g ω) (n - (g ω).natDegree) := by
    intro ω
    have h := (CycH.thm10c_norm hn hν hτ hq (hnd0 ω) (hb ω) (hnd ω)).2
    rw [← hNm ω] at h
    have h2 := two_deg_le hq1 h
    exact ⟨h2, winFor_of_divisor F hf0 (hgf ω) (by omega) (hgm ω)⟩
  refine ⟨fun ω => ⟨(CycH.thm10c_norm hn hν hτ hq (hnd0 ω) (hb ω) (hnd ω)).1, key ω⟩,
    hC (fun ω => ⟨hb ω, hnd ω⟩) key⟩

/-! Non-vacuity: `F = F_2`, `n = 2`, `f = X^2 + 1 = (X + 1)^2`, `g = X + 1`, `ν = τ = b = 1`, `nd = √2`. -/

theorem x_add_one_sq : (X ^ 2 + 1 : (ZMod 2)[X]) = (X + 1) * (X + 1) := by
  have h : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination (-X) * h

theorem thm10c_final_inst :
    ∃ (D : CycH.Dist Unit), (∀ ω : Unit, √2 ≤ 1 * Real.sqrt (Fintype.card (ZMod 2)) ∧
        2 * (X + 1 : (ZMod 2)[X]).natDegree ≤ 2 ∧
        WinFor (ZMod 2) 2 (X + 1) (2 - (X + 1 : (ZMod 2)[X]).natDegree)) ∧
      D.pr (fun ω => ¬ True) ≤ 0 := by
  classical
  let D : CycH.Dist Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  have hdeg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := natDegree_X_add_C 1
  have hq : (Fintype.card (ZMod 2) : ℝ) = 2 := by simp [ZMod.card]
  have hf0 : (X ^ 2 + 1 : (ZMod 2)[X]).coeff 0 ≠ 0 := by simp
  have hgf : (X + 1 : (ZMod 2)[X]) ∣ X ^ 2 + 1 := ⟨X + 1, x_add_one_sq⟩
  have hs : (0:ℝ) < √2 := by positivity
  have := thm10c_final (Ω := Unit) (ZMod 2) (D := D) (n := 2) (by norm_num) (ν := 1) (τ := 1) (by norm_num) (by norm_num)
    (b := fun _ => 1) (nd := fun _ => √2) (g := fun _ => X + 1) hf0
    (fun _ => monic_X_add_C 1) (fun _ => hgf) (fun _ => hs.le)
    (by intro ω; simp [hq]) (by intro ω; simp)
    (by intro ω; simp [hdeg, hq])
    (Rec := fun _ => True) (p := 0) (fun _ _ => by simp [CycH.Dist.pr])
  exact ⟨D, fun ω => this.1 ω, this.2⟩

/-- Failing case 1: without the cited result the probability bound is false (`Rec` never holds). -/
theorem thm10c_prob_needs_ThmCc :
    ∃ D : CycH.Dist Unit, ¬ (D.pr (fun _ => ¬ False) ≤ 0) := by
  classical
  refine ⟨⟨fun _ => 1, fun _ => zero_le_one, by simp⟩, ?_⟩
  simp [CycH.Dist.pr]

/-- Failing case 2: without the coefficient bound the norm bound fails
(`ν = τ = 1`, `n = 1`, `q = 1`, `b = nd = 2`). -/
theorem thm10c_norm_needs_coef : ¬ ((2 : ℝ) ≤ 1 * Real.sqrt 1) := CycI.thm10c_norm_fails

/-- Failing case 3: the window conclusion fails without `f(0) ≠ 0`. -/
theorem thm10c_window_needs_f0 :
    ¬ (∀ (f g p : (ZMod 2)[X]) (κ : ℕ), g ∣ f → g.natDegree + κ = 2 → g.Monic → p.degree < 2 → g ∣ p →
      (((∀ j, j < κ → p.coeff j = 0) → p = 0))) := CycI.window_fails_without_f0

end Thm10c

/-! ## B. Theorem 11(b) -/

section Thm11b
variable {Ω : Type*} [Fintype Ω]

/-- The output of one oracle answer `o` is correct for `M`: a saturated rank-one submodule `L` of smaller normalized
determinant is exactly the output `some L`, and these submodules are unique. -/
def Correct (M : CycI.Lat2) (r : Option M.Sub) : Prop :=
  (∀ L, M.Cand L ↔ r = some L) ∧ (∀ L L', M.Cand L → M.Cand L' → L = L')

theorem correct_of_cor136c (M : CycI.Lat2) (r : Option M.Sub) (h : CycI.Cor136c M r) : Correct M r := by
  refine ⟨?_, ?_⟩
  · intro L
    cases r with
    | none => simpa [CycI.Cor136c] using h L
    | some L0 =>
      simp only [CycI.Cor136c] at h
      constructor
      · intro hL; rw [h.2 L hL]
      · intro e; cases e; exact h.1
  · intro L L' hL hL'
    cases r with
    | none => exact absurd hL (h L)
    | some L0 => exact (h.2 L hL).trans (h.2 L' hL').symm

/-- **Theorem 11(b), pointwise.**  The output is `none` exactly when `M` has no saturated rank-one submodule of
smaller normalized determinant (a certificate of semistability). -/
theorem thm11b_semistable_iff (M : CycI.Lat2) (r : Option M.Sub) (h : CycI.Cor136c M r) :
    r = none ↔ ∀ L, ¬ M.Cand L := by
  have hc := correct_of_cor136c M r h
  constructor
  · intro hr L hL; have := (hc.1 L).1 hL; rw [hr] at this; exact absurd this (by simp)
  · intro hn
    cases r with
    | none => rfl
    | some L0 => exact absurd (hc.1 L0 |>.2 rfl) (hn L0)

/-- If a candidate exists, the output is `some` of the unique candidate. -/
theorem thm11b_exists (M : CycI.Lat2) (r : Option M.Sub) (h : CycI.Cor136c M r) (L : M.Sub) (hL : M.Cand L) :
    r = some L := (correct_of_cor136c M r h).1 L |>.1 hL

/-- **Theorem 11(b).**  A random lattice `M ω` of rank two; the algorithm `alg11b` makes one query to an oracle `o ω`
for the canonical filtration.  If the oracle satisfies [1, Corollary 13.6(c)] except with probability `δ`, then the
output of the algorithm is correct (the unique candidate, or the certificate `none`) except with probability `δ`. -/
theorem thm11b_prob (D : CycH.Dist Ω) (M : Ω → CycI.Lat2) (o : (ω : Ω) → Unit → Option (M ω).Sub × ℕ) {δ : ℝ}
    (h : D.pr (fun ω => ¬ CycI.Cor136c (M ω) (o ω ()).1) ≤ δ) :
    D.pr (fun ω => ¬ Correct (M ω) (((CycI.alg11b (M ω)).trace (o ω)).res)) ≤ δ := by
  refine le_trans (D.pr_mono ?_) h
  intro ω hω hc
  exact hω (correct_of_cor136c _ _ hc)

/-- **Theorem 11(b), cost.**  One query, no own steps: the cost is that of the oracle answer, for every sample. -/
theorem thm11b_cost (M : Ω → CycI.Lat2) (o : (ω : Ω) → Unit → Option (M ω).Sub × ℕ) (ω : Ω) :
    ((CycI.alg11b (M ω)).trace (o ω)).qs.length = 1 ∧ ((CycI.alg11b (M ω)).trace (o ω)).out.2 = (o ω ()).2 := by
  refine ⟨rfl, ?_⟩
  simp [CycI.alg11b, CycG.Prog.trace, CycG.Trace.out]

/-- Zero error: if the oracle is correct with probability one in the sense `δ = 0`, the output is correct with
probability one. -/
theorem thm11b_zero_error (D : CycH.Dist Ω) (M : Ω → CycI.Lat2) (o : (ω : Ω) → Unit → Option (M ω).Sub × ℕ)
    (h : D.pr (fun ω => ¬ CycI.Cor136c (M ω) (o ω ()).1) ≤ 0) :
    D.pr (fun ω => ¬ Correct (M ω) (((CycI.alg11b (M ω)).trace (o ω)).res)) ≤ 0 :=
  thm11b_prob D M o h

/-- Non-vacuity: `Ω = Unit`, the lattice `latOK` with the oracle returning its unique candidate `1`, at cost `0`. -/
theorem thm11b_inst :
    ∃ (D : CycH.Dist Unit) (o : Unit → Unit → Option (CycI.latOK).Sub × ℕ),
      D.pr (fun ω => ¬ CycI.Cor136c CycI.latOK (o ω ()).1) ≤ 0 ∧
      D.pr (fun ω => ¬ Correct CycI.latOK (((CycI.alg11b CycI.latOK).trace (o ω)).res)) ≤ 0 := by
  classical
  let D : CycH.Dist Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  refine ⟨D, fun _ _ => (some (1 : Fin 3), 0), ?_, ?_⟩
  · have := CycI.cor136c_inst
    simp [CycH.Dist.pr, this]
  · have hc : Correct CycI.latOK (some (1 : Fin 3)) := correct_of_cor136c _ _ CycI.cor136c_inst
    have h2 : Correct CycI.latOK (((CycI.alg11b CycI.latOK).trace
        (fun _ => ((some (1 : Fin 3), 0) : Option (CycI.latOK).Sub × ℕ))).res) := hc
    simp [CycH.Dist.pr, h2]

/-- Failing case: for the lattice `latTwo` with two candidates no oracle answer is correct, so the output is wrong
with probability one, and the hypothesis of `thm11b_prob` holds only with `δ ≥ 1`. -/
theorem thm11b_fails_two_candidates (D : CycH.Dist Unit) (hD : D.pr (fun _ => True) = 1)
    (o : Unit → Unit → Option (CycI.latTwo).Sub × ℕ) :
    D.pr (fun ω => ¬ Correct CycI.latTwo (((CycI.alg11b CycI.latTwo).trace (o ω)).res)) = 1 := by
  have hn : ∀ ω : Unit, ¬ Correct CycI.latTwo (((CycI.alg11b CycI.latTwo).trace (o ω)).res) := by
    intro ω hc
    exact CycI.latTwo_not_unique hc.2
  have : D.pr (fun ω => ¬ Correct CycI.latTwo (((CycI.alg11b CycI.latTwo).trace (o ω)).res)) =
      D.pr (fun _ => True) := by
    unfold CycH.Dist.pr; congr 1; ext ω; simp [hn ω]
  rw [this, hD]

end Thm11b

end CycK
