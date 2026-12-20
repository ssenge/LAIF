import Mathlib
import U11N25_Main

/-!
# Success probability at least `1/2` for `thm5a_final`

`U11N25.Chosen2` fixes `ε1 = 1`, so the guaranteed success probability `1 - ε1` of the recursion is
`0`. Here `Chosen3` is `Chosen2` with `ε1 = 1/2`; the round error level is then
`ε0 = ε1 / (4 l) = 1 / (8 l)` with `l` the round count.

* `succProb i` is the success probability of the `(l - 1)`-step recursion of an instance `i`;
* `thm5a_final_half`: for every instance with `ε1 = 1/2` the success probability is at least `1/2`
  and the output factor is at most `C n κ / α`;
* `GeomBuilder3`: the hypothesis that an instance with the choices `Chosen3` exists, and its
  consequence `nonvac3_of_geomBuilder3`.

An explicit instance of `ClosedSolverInst2` is not constructed; the experiment examples with
`N_slot = 2` are components, and for one sample (`m_exp = 1`) `SolverAdv` requires `N_slot ≥ 3`.
-/

noncomputable section

namespace U11N26

open U11N25

/-- Success probability of the `(l - 1)`-step recursion of an instance. -/
def succProb {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par} (i : ClosedSolverInst2 C1 Ce c P) : ℝ :=
  letI := i.hN
  letI := i.hS_cnt
  let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
  let l := U11N9.roundCount ct (P.q : ℝ) i.r0
  U11N9.Reach (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete i.F))
    (U11N9.clampStep (P.q : ℝ) ct) (l - 1) (max i.r0 (P.q : ℝ)) i.S0

/-- `Chosen2` with `ε1 = 1/2` in place of `ε1 = 1`; all other explicit choices are identical. -/
def Chosen3 {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par} (i : ClosedSolverInst2 C1 Ce c P) : Prop :=
  letI := i.hN
  letI := i.hS_cnt
  i.F0.f0 = U11N24.f0Of i.F0.N ∧ i.F0.q0 = i.F0.f0 / 2 ∧ i.ε1 = 1 / 2 ∧
  i.F0.N1 = U11N24.N1Of i.F0.ε0 i.F0.f0 ∧ i.F0.I = U11N24.IOf i.F0.B i.F0.d0 ∧
  i.ε_smooth = U11N24.epsSmOf i.n_slot i.N_slot i.m_exp i.F0.θ0

/-- The success probability of the conclusion of `thm5a_final` is at least `1 - ε1`, which equals
`1/2` for `ε1 = 1/2`: for `c = 2^j` with `j ≥ 5`, a parameter set satisfying the hypothesis of
Theorem 5(a), and every instance with `ε1 = 1/2`, the recursion succeeds with probability at least
`1/2` and the output factor is at most `C n κ / α`. -/
theorem thm5a_final_half
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11N18.LinearImagesAll) (hC : U11N18.Cor54aAll) (hL : U11N18.Lemma205All)
    (h32c : U11N22.Lemma32c) (hFa : U11H3.Fact23a) (hLI3 : U11H3.LinearImages)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℕ) (P : MlweC.Par), MlweC.Cond c P →
      C * Real.sqrt P.n * MlweC.kappa C P ≤ P.α * P.q → (∃ j : ℕ, 5 ≤ j ∧ c = 2 ^ j) →
      ∀ i : ClosedSolverInst2 C1 Ce c P, i.ε1 = 1 / 2 →
        1 / 2 ≤ succProb i ∧
        Real.sqrt (2 * (P.n : ℝ)) * (1 / MlweC.sw C1 (MlweC.kappa Ce P) P 1) ≤
          C * P.n * MlweC.kappa C P / P.α := by
  obtain ⟨C, hCpos, H⟩ := thm5a_final h53 hBtail hF23c hLI hC hL h32c hFa hLI3 hC1 hCe
  refine ⟨C, hCpos, fun c P hc hb hj i hi => ?_⟩
  obtain ⟨h1, h2⟩ := H c P hc hb hj i
  have h1' : 1 - i.ε1 ≤ succProb i := h1
  rw [hi] at h1'
  exact ⟨by linarith, h2⟩

/-- Hypothesis: existence of an instance with the explicit choices `Chosen3` (`ε1 = 1/2`) and `R = 2^a`. -/
def GeomBuilder3 (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) : Prop :=
  ∃ Nsmp : ℕ, 1 ≤ Nsmp ∧ (Nsmp : ℝ) * ((1 : ℝ) / 2) ^ P.n ≤ 1 / 32 ∧
    ∃ i : ClosedSolverInst2 C1 Ce c P,
      (letI := i.hN; letI := i.hS_cnt; i.F0.N = Nsmp) ∧ Chosen3 i ∧ ∃ a : ℕ, i.R = 2 ^ a

/-- From `GeomBuilder3`: an instance with `Chosen3`, `ε1 = 1/2`, `R = 2^a`, `0 < f0 ≤ 0.003`. -/
theorem nonvac3_of_geomBuilder3 {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (hG : GeomBuilder3 C1 Ce c P) :
    ∃ i : ClosedSolverInst2 C1 Ce c P, Chosen3 i ∧ i.ε1 = 1 / 2 ∧ (∃ a : ℕ, i.R = 2 ^ a) ∧
      (letI := i.hN; letI := i.hS_cnt; 0 < i.F0.f0 ∧ i.F0.f0 ≤ 0.003) := by
  obtain ⟨Nsmp, _, _, i, _, hch, ha⟩ := hG
  exact ⟨i, hch, hch.2.2.1, ha, i.hf0, i.hf0_003⟩

end U11N26

end
