import Mathlib
import CycG
import U12S_Prob

/-!
# Theorem 11(a): the algorithm as a call-counting program

Step 3 of the proof draws up to `25` samples and returns the first nonzero sample that passes the norm,
coordinate and coefficient tests.  In the model of `CycG.Prog`, one sample is one oracle query (charged
the cost of one Gaussian sample), and the `2 k n + 2` tests of one sample are charged as own steps.
The program is run against the oracle that answers the `i`-th query with the sample of the `i`-th
independent copy of the sample space.

The cited primitives are the named hypotheses of the structure `Run`: the filtration of Theorem 3(a) and
[1, Theorem 10.1], the Gaussian sampler of Theorem 3(b), the tail bound [1, Lemma A.2(b)] and the
probability of the zero vector [1, Lemma A.7].
-/

noncomputable section

open CycG CycH Classical

namespace U12S

/-! ## 1. The sampling loop -/

/-- At most `t` rounds: query the sample number `i`, pay `test` steps for the tests, return the sample if it
passes, and otherwise continue with the next sample. -/
def draws {Y : Type} (test : ℕ) (Pass : Y → Prop) : ℕ → ℕ → Prog ℕ Y (Option Y)
  | 0, _ => .ret none
  | t + 1, i => .query i fun y => .tick test (if Pass y then .ret (some y) else draws test Pass t (i + 1))

/-- Own steps, oracle steps, the returned value and the failure case of the sampling loop. -/
theorem draws_trace {Y : Type} (test : ℕ) (Pass : Y → Prop) (o : ℕ → Y × ℕ) (T : ℕ)
    (ho : ∀ i, (o i).2 = T) :
    ∀ t i, ((draws test Pass t i).trace o).own ≤ t * test ∧
      ((draws test Pass t i).trace o).osteps ≤ t * T ∧
      (∀ y, ((draws test Pass t i).trace o).res = some y →
        Pass y ∧ ∃ j, j < t ∧ y = (o (i + j)).1) ∧
      (((draws test Pass t i).trace o).res = none ↔ ∀ j, j < t → ¬ Pass (o (i + j)).1) := by
  intro t
  induction t with
  | zero =>
    intro i
    simp [draws, Prog.trace]
  | succ t ih =>
    intro i
    by_cases hp : Pass (o i).1
    · have key : (draws test Pass (t + 1) i).trace o = ⟨some (o i).1, [i], test, T⟩ := by
        simp [draws, Prog.trace, hp, ho]
      rw [key]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show test ≤ (t + 1) * test
        nlinarith [Nat.zero_le (t * test)]
      · show T ≤ (t + 1) * T
        nlinarith [Nat.zero_le (t * T)]
      · intro y hy
        have hy' : (o i).1 = y := Option.some.inj hy
        subst hy'
        exact ⟨hp, 0, Nat.succ_pos _, by simp⟩
      · constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          exact absurd hp (by simpa using h 0 (Nat.succ_pos t))
    · have key : (draws test Pass (t + 1) i).trace o =
          ⟨((draws test Pass t (i + 1)).trace o).res, i :: ((draws test Pass t (i + 1)).trace o).qs,
            ((draws test Pass t (i + 1)).trace o).own + test,
            ((draws test Pass t (i + 1)).trace o).osteps + T⟩ := by
        simp [draws, Prog.trace, hp, ho]
      obtain ⟨h1, h2, h3, h4⟩ := ih (i + 1)
      rw [key]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ((draws test Pass t (i + 1)).trace o).own + test ≤ (t + 1) * test
        nlinarith [h1]
      · show ((draws test Pass t (i + 1)).trace o).osteps + T ≤ (t + 1) * T
        nlinarith [h2]
      · intro y hy
        obtain ⟨hy1, j, hj, hyj⟩ := h3 y hy
        have e : i + 1 + j = i + (j + 1) := by omega
        rw [e] at hyj
        exact ⟨hy1, j + 1, by omega, hyj⟩
      · constructor
        · intro h j hj
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · simpa using hp
          · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            have := (h4.1 h) j' (by omega)
            have e : i + (j' + 1) = i + 1 + j' := by omega
            rw [e]
            exact this
        · intro h
          refine h4.2 fun j hj => ?_
          have := h (j + 1) (by omega)
          have e : i + (j + 1) = i + 1 + j := by omega
          rw [e] at this
          exact this

/-! ## 2. The data of one run -/

/-- The data of one run of the algorithm on the matrix `A` (the additive map `φ`): the sample space with
its law, the module sublattice predicate `St`, the normalized determinant `nd`, the first term `X` of the
filtration of the kernel, an orthonormal frame, the ideal Gaussian variable `Z` of width `ς` on `X`, the
sample `S` returned by the sampler, the widths, and the primitive step counts of the filtration, the
arithmetic, one sample and one test. -/
structure Run (c k d q : ℕ) where
  Ω : Type
  [fin : Fintype Ω]
  D : CycH.Dist Ω
  φ : RK k c.totient →+ RQ d c.totient q
  nd : AddSubgroup (RK k c.totient) → ℝ
  St : AddSubgroup (RK k c.totient) → Prop
  X : AddSubgroup (RK k c.totient)
  Fr : Frame k c.totient
  μ : ℝ
  Z : Ω → RK k c.totient
  S : Ω → RK k c.totient
  ς : ℝ
  τ : ℝ
  τ' : ℝ
  filt : ℕ
  arith : ℕ
  samp : ℕ
  test : ℕ
  C : ℕ
  β : ℕ

attribute [instance] Run.fin

namespace Run

variable {c k d q : ℕ} (R : Run c k d q)

/-- `m* = m*(C, phi(c), k + 1, P(c))` of Theorem 3. -/
def M : ℕ := CycB.mStar R.C c.totient (k + 1) (CycE.bigP c)

/-- The bound `2^{C' log² m*} beta^C'` on a step count, `beta` bounding the size of the input. -/
def bud (C' : ℕ) : ℕ := U12M.budget C' R.M R.β

/-- `lam / nu'_c` with `lam = nd(X)`. -/
def lam' : ℝ := R.nd R.X / nuPrime c

/-! ### The named hypotheses -/

/-- [1, Lemma 11.5(a)]: the normalized determinant of a sublattice of finite index in `R^k` is `nu_c` times
the `1/(kn)`-th power of the index. -/
def NdHyp : Prop := NdIndex (CycE.nu c) R.nd

/-- [1, Lemma 11.5(b)] and orthogonal sums of semistable lattices: `R^k` is semistable of normalized
determinant `nu_c`. -/
def SemistableHyp : Prop := RkSemistable (CycE.nu c) R.nd R.St

/-- Theorem 3(a) and [1, Theorem 10.1]: the kernel `M` of `y -> A y` is a module sublattice, `X` is the
first nonzero term of its canonical filtration, and both are computed within the budget. -/
def FiltrationHyp : Prop :=
  R.St R.φ.ker ∧ FirstTerm R.nd R.St R.φ.ker R.X ∧ R.filt ≤ R.bud R.C

/-- The coordinates in the orthonormal frame: `mu^2` bounds the diagonal of the inverse Gram matrix, as
in [1, Lemma 12] (Definition of `mu_c`). -/
def MuHyp : Prop := 0 ≤ R.μ ∧ ∀ j, R.Fr.G⁻¹ j j ≤ R.μ ^ 2

/-- Step 2: the numbers `ς`, `τ`, `τ'` for `lam / nu'_c`. -/
def WidthHyp : Prop := WidthSpec (k * c.totient) R.lam' R.ς R.τ R.τ'

/-- Theorem 3(b) and [1, Theorem B(d)]: for `ς >= ς_ε(r) lam/nu'_c`, `ε = 2^{-4}`, the sampler returns a
vector of `X` within statistical distance `2^{-4}` of the ideal Gaussian `Z`, at the cost `samp`. -/
def SamplerHyp : Prop :=
  sigMin (k * c.totient) * R.lam' ≤ R.ς →
    R.D.pr (fun ω => R.S ω ≠ R.Z ω) ≤ (2⁻¹ : ℝ) ^ 4 ∧ (∀ ω, R.S ω ∈ R.X) ∧ R.samp ≤ R.bud R.C

/-- [1, Lemma A.2(b)] at the center zero, for the ideal Gaussian `Z` of width `ς` in the orthonormal
coordinates. -/
def TailHyp : Prop := TailBound R.D (fun ω => R.Fr.emb (R.Z ω)) R.ς

/-- [1, Lemma A.7]: the ideal Gaussian is zero with probability at most `3/4`. -/
def ZeroHyp : Prop := R.D.pr (fun ω => R.Z ω = 0) ≤ 3 / 4

/-- Cost of the arithmetic of Step 2 and of one test (norm, one coordinate, one coefficient). -/
def PrimHyp : Prop := R.arith ≤ R.bud R.C ∧ R.test ≤ R.bud R.C

/-! ### The program -/

/-- The sampling loop of Step 3: at most `25` samples, `2 k n + 2` test steps per sample. -/
def drawProg : Prog ℕ (RK k c.totient) (Option (RK k c.totient)) :=
  draws ((2 * (k * c.totient) + 2) * R.test) (PassY R.Fr R.τ R.τ' R.μ) 25 0

/-- The algorithm: filtration and arithmetic (Steps 1 and 2), then the loop (Step 3). -/
def prog : Prog ℕ (RK k c.totient) (Option (RK k c.totient)) :=
  .tick (R.filt + R.arith) R.drawProg

/-- The `i`-th query is answered with the sample of the `i`-th independent copy, at the cost `samp`. -/
def oracle (f : Fin 25 → R.Ω) (i : ℕ) : RK k c.totient × ℕ :=
  (R.S (f ⟨i % 25, Nat.mod_lt _ (by norm_num)⟩), R.samp)

/-- One run of the algorithm. -/
def run (f : Fin 25 → R.Ω) : Trace ℕ (Option (RK k c.totient)) := R.prog.trace (R.oracle f)

theorem oracle_fin (f : Fin 25 → R.Ω) (i : Fin 25) :
    R.oracle f (0 + i.1) = (R.S (f i), R.samp) := by
  have h : (⟨(0 + i.1) % 25, Nat.mod_lt _ (by norm_num)⟩ : Fin 25) = i :=
    Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
  first
    | exact Prod.ext (congrArg (fun x => R.S (f x)) h) rfl
    | (unfold Run.oracle; rw [h])

/-- Cost, output and failure of one run. -/
theorem run_facts (f : Fin 25 → R.Ω) :
    (R.run f).out.2 ≤ R.filt + R.arith + 25 * ((2 * (k * c.totient) + 2) * R.test + R.samp) ∧
    (∀ y, (R.run f).res = some y → PassY R.Fr R.τ R.τ' R.μ y ∧ ∃ i : Fin 25, y = R.S (f i)) ∧
    ((R.run f).res = none ↔ ∀ i : Fin 25, ¬ PassY R.Fr R.τ R.τ' R.μ (R.S (f i))) := by
  have hd := draws_trace ((2 * (k * c.totient) + 2) * R.test) (PassY R.Fr R.τ R.τ' R.μ) (R.oracle f)
    R.samp (fun _ => rfl) 25 0
  obtain ⟨h1, h2, h3, h4⟩ := hd
  have hres : (R.run f).res = (R.drawProg.trace (R.oracle f)).res := rfl
  have hown : (R.run f).own = (R.drawProg.trace (R.oracle f)).own + (R.filt + R.arith) := rfl
  have hos : (R.run f).osteps = (R.drawProg.trace (R.oracle f)).osteps := rfl
  refine ⟨?_, ?_, ?_⟩
  · show (R.run f).own + (R.run f).osteps ≤ _
    rw [hown, hos]
    have h1' : (R.drawProg.trace (R.oracle f)).own ≤ 25 * ((2 * (k * c.totient) + 2) * R.test) := h1
    have h2' : (R.drawProg.trace (R.oracle f)).osteps ≤ 25 * R.samp := h2
    nlinarith [h1', h2']
  · intro y hy
    rw [hres] at hy
    obtain ⟨hp, j, hj, hyj⟩ := h3 y hy
    refine ⟨hp, ⟨(0 + j) % 25, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    exact hyj
  · rw [hres]
    refine (h4).trans ?_
    constructor
    · intro h i
      have e := oracle_fin R f i
      have := h i.1 i.2
      rw [e] at this
      exact this
    · intro h j hj
      have e : R.oracle f (0 + j) = (R.S (f ⟨j, hj⟩), R.samp) := oracle_fin R f ⟨j, hj⟩
      have := h ⟨j, hj⟩
      rw [e]
      exact this

end Run

end U12S
