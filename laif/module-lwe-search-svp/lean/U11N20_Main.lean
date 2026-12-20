import Mathlib
import U11N19_Def

/-!
# The pure-noise endpoint gap from the solver advantage

For a solver-backed slot experiment `S : SolverExp n N` with advantage `δ`, noise rate `α` and
pure-noise acceptance `a_T`, the solver advantage (acceptance at least `0.9 δ` on `[α/√2, α]^N`
and at most `δ/10` once some slot rate is at least `α √(2N)`) forces the endpoint gap

`ln((1 + 0.9 δ)/2) - ln((1 + δ/10)/2) ≤ |ln F₀(h) - ln F₀(0)|`,

because `ln F₀ μ = ln((1 + a_T(ς_μ))/2)` with slot rates `ς_μ = χ_μ √(1 + m)`, `m ≤ 1`, so that
`ς_0 ∈ [α/√2, α]^N` and the active rate at `μ = h = ln(2 √(2N))` is at least
`e^h α/√2 ≥ α √(2N)`.
-/

noncomputable section

open Real

namespace U11N20

/-- The gap guaranteed by the solver advantage:
`ln((1 + 0.9 δ)/2) - ln((1 + δ/10)/2) = ln((1 + 0.9 δ)/(1 + δ/10))`. -/
def varpiAdv {n N : ℕ} (S : U11N19.SolverExp n N) : ℝ :=
  Real.log ((1 + 0.9 * S.δ) / 2) - Real.log ((1 + S.δ / 10) / 2)

/-- Solver-advantage hypothesis of the reduction for a gap parameter `ϖ`: the solver advantage
`SolverAdv S` (Lemma 2(a), 2(b)) and the bound `ϖ ≤ ln((1 + 0.9 δ)/(1 + δ/10))` linking `ϖ` (hence
`θ₀ = (ϖ/(2h))²`, `ϖ = 2 h √θ₀ = U11N18.varpiOf N θ₀`) to the advantage `δ`. -/
def SolverAdvantage {n N : ℕ} (S : U11N19.SolverExp n N) (ϖ : ℝ) : Prop :=
  U11N19.SolverAdv S ∧ ϖ ≤ varpiAdv S

/-- The solver advantage gives the endpoint gap `varpiAdv S ≤ |lnF0 (hh N) - lnF0 0|`. -/
theorem varpiAdv_le_gap {n N : ℕ} (S : U11N19.SolverExp n N) (hA : U11N19.SolverAdv S) :
    varpiAdv S ≤ |S.E.lnF0 (U11G.hh N) - S.E.lnF0 0| := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have h2ne : Real.sqrt 2 ≠ 0 := h2.ne'
  have hα := S.hα0
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fin.pos S.activeCoord
  have hs : 0 < Real.sqrt (2 * (N : ℝ)) := Real.sqrt_pos.2 (by linarith)
  have hN1' : 1 ≤ N := Fin.pos S.activeCoord
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1'
  have hs1 : (1 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have hhnn : 0 ≤ U11G.hh N := by
    unfold U11G.hh
    exact Real.log_nonneg (by linarith)
  have hm0 := U11N19.mem_win_zero hhnn
  have hmh := U11N19.mem_win_hh hhnn
  have hq0 : 0 ≤ S.α / Real.sqrt 2 := div_nonneg hα.le h2.le
  have key : S.α / Real.sqrt 2 * Real.sqrt 2 = S.α := by field_simp
  have hsq1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      1 ≤ Real.sqrt (1 + x) ∧ Real.sqrt (1 + x) ≤ Real.sqrt 2 := by
    intro x h0 h1
    refine ⟨?_, Real.sqrt_le_sqrt (by linarith)⟩
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + x) := Real.sqrt_le_sqrt (by linarith)
  have ha0 : 0.9 * S.δ ≤ S.a_T ((S.slotData 0).rate (S.χ 0)) := by
    refine hA.1 _ fun j => ?_
    obtain ⟨hl, hu⟩ := hsq1 _ ((S.slotData 0).hm j) (S.hslotData_m_le 0 hm0 j)
    unfold U11H3.SlotData.rate
    rw [S.hχ_zero j]
    constructor
    · exact le_mul_of_one_le_right hq0 hl
    · calc S.α / Real.sqrt 2 * Real.sqrt (1 + (S.slotData 0).m j)
          ≤ S.α / Real.sqrt 2 * Real.sqrt 2 := mul_le_mul_of_nonneg_left hu hq0
        _ = S.α := key
  have hexp : Real.exp (U11G.hh N) = 2 * Real.sqrt (2 * (N : ℝ)) := by
    unfold U11G.hh
    exact Real.exp_log (mul_pos two_pos hs)
  have ha1 : S.a_T ((S.slotData (U11G.hh N)).rate (S.χ (U11G.hh N))) ≤ S.δ / 10 := by
    refine hA.2 _ ⟨S.activeCoord, ?_⟩
    obtain ⟨hl, _⟩ := hsq1 _ ((S.slotData (U11G.hh N)).hm S.activeCoord)
      (S.hslotData_m_le (U11G.hh N) hmh S.activeCoord)
    have h2le : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hq : S.α / 2 ≤ S.α / Real.sqrt 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h2le hq0]
    unfold U11H3.SlotData.rate
    rw [S.hχ_active (U11G.hh N) hmh, hexp]
    calc S.α * Real.sqrt (2 * (N : ℝ))
        = 2 * Real.sqrt (2 * (N : ℝ)) * (S.α / 2) := by ring
      _ ≤ 2 * Real.sqrt (2 * (N : ℝ)) * (S.α / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ 2 * Real.sqrt (2 * (N : ℝ)) * (S.α / Real.sqrt 2) *
            Real.sqrt (1 + (S.slotData (U11G.hh N)).m S.activeCoord) :=
          le_mul_of_one_le_right (mul_nonneg (by positivity) hq0) hl
  have e0 := S.hlnF0_eq 0 hm0
  have e1 := S.hlnF0_eq (U11G.hh N) hmh
  have hb1 := S.ha_T_bd ((S.slotData (U11G.hh N)).rate (S.χ (U11G.hh N)))
  have hδ := S.hδ0
  have l0 : Real.log ((1 + 0.9 * S.δ) / 2) ≤ S.E.lnF0 0 := by
    rw [e0]; exact Real.log_le_log (by linarith) (by linarith)
  have l1 : S.E.lnF0 (U11G.hh N) ≤ Real.log ((1 + S.δ / 10) / 2) := by
    rw [e1]; exact Real.log_le_log (by linarith [hb1.1]) (by linarith)
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  unfold varpiAdv
  linarith

/-- Open fact 1 (pure-noise endpoint gap) from the solver-advantage hypothesis: for every
`S : SolverExp n N` and `ϖ` (in particular `ϖ = U11N18.varpiOf N θ₀`),
`SolverAdvantage S ϖ` implies `GapStmt S ϖ`. -/
theorem gap_of_solverAdvantage {n N : ℕ} (S : U11N19.SolverExp n N) {ϖ : ℝ}
    (h : SolverAdvantage S ϖ) : U11N19.GapStmt S ϖ := by
  unfold U11N19.GapStmt U11N18.ExpGap
  exact h.2.trans (varpiAdv_le_gap S h.1)

/-- Parameter hypothesis tying the gap parameter `ϖ` to the solver advantage `δ`:
`ϖ ≤ ln((1 + 0.9 δ)/2) - ln((1 + δ/10)/2)`. The round parameter `θ₀` is chosen so that this holds,
where `ϖ = 2 h √θ₀ = U11N18.varpiOf N θ₀`; the choice exists by `gapParam_satisfiable`. -/
def GapParam (δ ϖ : ℝ) : Prop :=
  ϖ ≤ Real.log ((1 + 0.9 * δ) / 2) - Real.log ((1 + δ / 10) / 2)

/-- For every `δ ∈ (0, 1]` and `N ≥ 2` some `θ₀ > 0` satisfies `GapParam δ (varpiOf N θ₀)`: take
`θ₀ = (g / (2 h))²` with `g = ln((1 + 0.9 δ)/2) - ln((1 + δ/10)/2) > 0`, so `varpiOf N θ₀ = g`. -/
theorem gapParam_satisfiable {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ θ0 : ℝ, 0 < θ0 ∧ GapParam δ (U11N18.varpiOf N θ0) := by
  have hh : 0 < U11G.hh N := U11N14.hh_pos_of_two_le hN
  have hne : U11G.hh N ≠ 0 := hh.ne'
  have h2h : 0 < 2 * U11G.hh N := by linarith
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = Real.log ((1 + 0.9 * δ) / 2) - Real.log ((1 + δ / 10) / 2) :=
    ⟨_, rfl⟩
  have hg : 0 < g := by
    rw [hgdef]
    exact sub_pos.2 (Real.log_lt_log (by linarith) (by linarith))
  refine ⟨(g / (2 * U11G.hh N)) ^ 2, pow_pos (div_pos hg h2h) 2, ?_⟩
  unfold GapParam U11N18.varpiOf
  rw [Real.sqrt_sq (div_pos hg h2h).le, ← hgdef]
  exact le_of_eq (by field_simp)

/-- Open fact 1 (pure-noise endpoint gap) from the solver advantage `SolverAdv S` (Lemma 2(a), 2(b))
and the parameter relation `GapParam S.δ ϖ`: `ϖ ≤ |ln F₀(h) - ln F₀(0)|`. -/
theorem gap_of_advantage {n N : ℕ} (S : U11N19.SolverExp n N) {ϖ : ℝ}
    (hAdv : U11N19.SolverAdv S) (hP : GapParam S.δ ϖ) : U11N19.GapStmt S ϖ := by
  unfold U11N19.GapStmt U11N18.ExpGap
  exact le_trans hP (varpiAdv_le_gap S hAdv)

/-- Failing case of the parameter hypothesis: a gap parameter `ϖ` above the advantage gap
`varpiAdv S` violates `GapParam S.δ ϖ`. -/
theorem not_gapParam_of_gt {n N : ℕ} (S : U11N19.SolverExp n N) {ϖ : ℝ}
    (h : varpiAdv S < ϖ) : ¬ GapParam S.δ ϖ :=
  not_le.2 h

/-- Concrete case on the `ℤ` instance `exSolverExp u0` (`δ = 1/4`, `N = 2`): the parameter
hypothesis holds at `ϖ = varpiAdv`, some `θ₀ > 0` satisfies it, and `ϖ = varpiAdv + 1` fails it. -/
theorem nonvac_gapParam_Z (u0 : U11G.VS 16) :
    GapParam (U11N19.exSolverExp u0).δ (varpiAdv (U11N19.exSolverExp u0)) ∧
    (∃ θ0 : ℝ, 0 < θ0 ∧
      GapParam (U11N19.exSolverExp u0).δ (U11N18.varpiOf 2 θ0)) ∧
    ¬ GapParam (U11N19.exSolverExp u0).δ (varpiAdv (U11N19.exSolverExp u0) + 1) :=
  ⟨le_rfl,
    gapParam_satisfiable le_rfl (U11N19.exSolverExp u0).hδ0 (U11N19.exSolverExp u0).hδ1,
    not_gapParam_of_gt _ (by linarith)⟩

/-- Non-vacuity of the two solver-advantage clauses at `α = 1/2`, `δ = 1/4`, `N = 2`: a
`[0,1]`-valued acceptance `a` with `a ≥ 0.9 δ` on `[α/√2, α]^2` and `a ≤ δ/10` when some rate is at
least `α √(2N)` exists. -/
theorem nonvac_adv_core :
    ∃ a : (Fin 2 → ℝ) → ℝ, (∀ r, 0 ≤ a r ∧ a r ≤ 1) ∧
      (∀ r : Fin 2 → ℝ, (∀ j, (1 / 2 : ℝ) / Real.sqrt 2 ≤ r j ∧ r j ≤ 1 / 2) →
        0.9 * (1 / 4 : ℝ) ≤ a r) ∧
      (∀ r : Fin 2 → ℝ, (∃ j, (1 / 2 : ℝ) * Real.sqrt (2 * ((2 : ℕ) : ℝ)) ≤ r j) →
        a r ≤ (1 / 4 : ℝ) / 10) := by
  classical
  have h4 : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show (2 * ((2 : ℕ) : ℝ)) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨fun r => if ∃ j, (1 / 2 : ℝ) * Real.sqrt (2 * ((2 : ℕ) : ℝ)) ≤ r j then 0 else 1,
    ?_, ?_, ?_⟩
  · intro r
    dsimp only
    split_ifs <;> norm_num
  · intro r hr
    have hn : ¬ ∃ j, (1 / 2 : ℝ) * Real.sqrt (2 * ((2 : ℕ) : ℝ)) ≤ r j := by
      rintro ⟨j, hj⟩
      have := (hr j).2
      rw [h4] at hj
      linarith
    dsimp only
    rw [if_neg hn]
    norm_num
  · intro r hr
    dsimp only
    rw [if_pos hr]
    norm_num

/-- Failing case: `exSolverExp u0` has constant acceptance `a_T ≡ 1`, so it violates the solver
advantage and `SolverAdvantage (exSolverExp u0) ϖ` fails for every `ϖ`. -/
theorem failing_solverAdvantage_exSolverExp (u0 : U11G.VS 16) (ϖ : ℝ) :
    ¬ SolverAdvantage (U11N19.exSolverExp u0) ϖ :=
  fun h => (U11N19.failing_exSolverExp_gap u0 one_pos).2 h.1

end U11N20

end
