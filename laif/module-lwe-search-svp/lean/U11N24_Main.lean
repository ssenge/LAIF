import Mathlib
import U11N19_Def
import U11N24_Params

/-!
# Closing theorem for conductors `c = 2^j`

For `c = 2^j` with `φ(c) ≥ 16` (that is `c ≥ 32`) and a parameter set `P` with `P.N = φ(c)`,
the explicit round parameters `f0 = f0Of N`, `q0 = f0/2`, `ε1 = 1`, `N1 = ⌈2 ln(5/ε0)/f0⌉`,
`I` with `2.1 B d0 ≤ 4^I`, and the smoothing parameter `ε_smooth` satisfy the arithmetic conditions
of `U11N19.ClosedSolverInst`. The statement `thm5a_c_pow2` combines `MlweC.Thm5aStmt (RedSolver)`
with the existence of a closed instance with these choices, taken from the named hypothesis
`GeomBuilder` (lattice, sampler, solver-experiment family, truncation, moment and
Gram-Schmidt data), and records `8 ≤ n`, `R = 2^a`, `1 ≤ rank`.

Remaining named hypotheses: `GeomBuilder` and the classical inputs `Lemma53c`, `Fact23bTail`,
`Fact23cDGauss`, `LinearImagesAll`, `Cor54aAll`, `Lemma205All`.
-/

noncomputable section

namespace U11N24

open Real

/-- Iteration count: a value `I` with `x ≤ 4^I`. -/
def IOf (B d0 : ℝ) : ℕ := Classical.choose (exists_pow4 (2.1 * B * d0))

lemma IOf_spec (B d0 : ℝ) : 2.1 * B * d0 ≤ 4 ^ IOf B d0 :=
  Classical.choose_spec (exists_pow4 (2.1 * B * d0))

/-- Batch count `⌈2 ln(5/ε0)/f0⌉`. -/
def N1Of (ε0 f0 : ℝ) : ℕ := ⌈2 * Real.log (5 / ε0) / f0⌉₊

/-- Smoothing parameter choice. -/
def epsSmOf (n N m : ℕ) (θ0 : ℝ) : ℝ :=
  if h : 1 ≤ n ∧ 2 ≤ N ∧ 1 ≤ m ∧ 0 < θ0 then
    Classical.choose (smooth_exists h.1 h.2.1 h.2.2.1 h.2.2.2) else 1 / 2

lemma epsSmOf_spec {n N m : ℕ} {θ0 : ℝ} (h1 : 1 ≤ n) (h2 : 2 ≤ N) (h3 : 1 ≤ m) (h4 : 0 < θ0) :
    SmoothOK n N m θ0 (epsSmOf n N m θ0) := by
  unfold epsSmOf
  rw [dif_pos ⟨h1, h2, h3, h4⟩]
  exact Classical.choose_spec _

/-- The instance `i` uses the explicit parameter choices. -/
def Chosen {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par} (i : U11N19.ClosedSolverInst C1 Ce c P) : Prop :=
  letI := i.hN
  letI := i.hS_cnt
  i.F0.f0 = f0Of i.F0.N ∧ i.F0.q0 = i.F0.f0 / 2 ∧ i.ε1 = 1 ∧
  i.F0.N1 = N1Of i.F0.ε0 i.F0.f0 ∧ i.F0.I = IOf i.F0.B i.F0.d0 ∧
  i.ε_smooth = epsSmOf i.n_slot i.N_slot i.m_exp i.F0.θ0

/-- The explicit choices satisfy the arithmetic conditions. -/
theorem chosen_arith {n Nsmp l : ℕ} (hn : 16 ≤ n) (hN : 1 ≤ Nsmp)
    (hNn : (Nsmp : ℝ) * ((1 : ℝ) / 2) ^ n ≤ 1 / 32) (hl : 1 ≤ l) (B d0 : ℝ) :
    ArithOK n Nsmp (N1Of (1 / (4 * (l : ℝ))) (f0Of Nsmp)) (IOf B d0) l (f0Of Nsmp)
      (f0Of Nsmp / 2) (1 / (4 * (l : ℝ))) 1 B d0 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hf := f0Of_pos hN
  refine ⟨hf, f0Of_le_003 _, by positivity, ?_, IOf_spec B d0, Nat.le_ceil _, le_rfl,
    H221_f0Of hn hN hNn, f0N_bound hN, zero_le_one, rfl⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Hypothesis on the geometric data: for a sample count `Nsmp` with `1 ≤ Nsmp` and
`Nsmp 2^{-n} ≤ 1/32`, a closed solver instance with the explicit choices, `R = 2^a`. -/
def GeomBuilder (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) : Prop :=
  ∃ Nsmp : ℕ, 1 ≤ Nsmp ∧ (Nsmp : ℝ) * ((1 : ℝ) / 2) ^ P.n ≤ 1 / 32 ∧
    ∃ i : U11N19.ClosedSolverInst C1 Ce c P,
      (letI := i.hN; letI := i.hS_cnt; i.F0.N = Nsmp) ∧ Chosen i ∧ ∃ a : ℕ, i.R = 2 ^ a

/-- **Closing theorem** for `c = 2^j`, `j ≥ 5`. -/
theorem thm5a_c_pow2
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11N18.LinearImagesAll) (hC : U11N18.Cor54aAll) (hL : U11N18.Lemma205All)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    MlweC.Thm5aStmt (U11N19.RedSolver C1 Ce) ∧
    ∀ (j : ℕ) (P : MlweC.Par), 5 ≤ j → MlweC.Cond (2 ^ j) P → 8 ≤ P.n → 1 ≤ P.d →
      GeomBuilder C1 Ce (2 ^ j) P →
      ∃ i : U11N19.ClosedSolverInst C1 Ce (2 ^ j) P, Chosen i ∧ (∃ a : ℕ, i.R = 2 ^ a) ∧
        (letI := i.hN; letI := i.hS_cnt; 0 < i.F0.f0 ∧ i.F0.f0 ≤ 0.003) := by
  refine ⟨U11N19.thm5a_solver_of_facts h53 hBtail hF23c hLI hC hL hC1 hCe, ?_⟩
  intro j P _ _ _ _ ⟨Nsmp, hN, _, i, hiN, hch, ha⟩
  refine ⟨i, hch, ha, ?_, ?_⟩
  · exact i.hf0
  · exact i.hf0_003

/-! ## Non-vacuity and failing cases -/

/-- Parameters `c = 32`, `n = 16`, `q = 257`, `α = 1/2`, `δ = 1`, rank one. -/
def parZ : MlweC.Par := ⟨16, 1, 1, 1, 257, 1, 1 / 2, 1⟩

lemma parZ_cond : MlweC.Cond (2 ^ 5) parZ := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)]; rfl
  · simp only [MlweC.Basic, parZ, MlweC.Par.n]
    norm_num

/-- Concrete case: the arithmetic conditions hold for `n = 16`, one sample, one round. -/
theorem arith_nonvac (B d0 : ℝ) :
    ArithOK 16 1 (N1Of (1 / (4 * ((1 : ℕ) : ℝ))) (f0Of 1)) (IOf B d0) 1 (f0Of 1)
      (f0Of 1 / 2) (1 / (4 * ((1 : ℕ) : ℝ))) 1 B d0 :=
  chosen_arith (by norm_num) le_rfl (by norm_num) le_rfl B d0

/-- Failing case: `f0 = 1` violates `f0 ≤ 0.003`. -/
theorem arith_fails_f0 {n Nsmp N1 I l : ℕ} {q0 ε0 ε1 B d0 : ℝ} :
    ¬ ArithOK n Nsmp N1 I l 1 q0 ε0 ε1 B d0 := by
  intro h
  have := h.2.1
  norm_num at this

end U11N24
