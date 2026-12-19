import Mathlib
import MlweB
import MlweC
import MlweG
import U11M3_World
import U11M4_Main

/-!
# Abstract one-round system and round interfaces

Finite-space probability bookkeeping, the abstract one-round system `RoundSys` for a module
lattice `X`, and the one-round interface predicates `I_R1`, `I_R2`, `I_R3`, `I_C197`,
`I_Prop22Fl`, and `I_Prop22FlBudget`.
-/

open Real

namespace U11N9

/-! ## Finite-space probability bookkeeping -/

open Classical in
/-- Indicator of a proposition as a real number. -/
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (P : Prop) : ind P ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  unfold ind
  by_cases hP : P
  · simp [hP, h hP]
  · simp [hP]
    split_ifs <;> norm_num

lemma ind_pos {P : Prop} (h : P) : ind P = 1 := by
  unfold ind; simp [h]

lemma ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by
  unfold ind; simp [h]

lemma ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind P + ind Q := by
  unfold ind
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Probability of an event on a finite space with weights `μ`. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  ∑ ω, μ ω * ind (A ω)

lemma prob_nonneg {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → Prop) :
    0 ≤ prob μ A :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (hμ ω) (ind_nonneg _))

lemma prob_mono {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : prob μ A ≤ prob μ B :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (ind_mono (h ω)) (hμ ω))

lemma prob_le_one {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (h1 : ∑ ω, μ ω = 1) (A : Ω → Prop) : prob μ A ≤ 1 := by
  calc prob μ A ≤ ∑ ω, μ ω := Finset.sum_le_sum (fun ω _ => by
        have := ind_le_one (A ω)
        have := hμ ω
        nlinarith)
    _ = 1 := h1

lemma prob_or_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (A B : Ω → Prop) : prob μ (fun ω => A ω ∨ B ω) ≤ prob μ A + prob μ B := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (ind_or_le (A ω) (B ω)) (hμ ω)

/-! ## Abstract one-round system -/

/-- Abstract one-round system for a module lattice `X`. At each round radius `r` and input
sampler `S`, one round draws an outcome `ω` from a finite probability space `(Ω r S, μ r S)` and
returns either a decoder index `U : DecT` or a segment `g : SegT`. An admissible decoder
(`decOK U`, failure probability at most `f0`) defines a next-round sampler `nextS U` and a
final-round short-vector success probability `lastP U`; a segment `g` defines a near-orthogonal
success probability `nearP g`, and `segBad g` states that `g` is not decodable. -/
structure RoundSys {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) where
  DecT : Type
  SegT : Type
  Ω : ℝ → U11M3.Sampler X → Type
  [instFintype : ∀ r S, Fintype (Ω r S)]
  μ : ∀ r S, Ω r S → ℝ
  μ_nonneg : ∀ r S ω, 0 ≤ μ r S ω
  μ_sum : ∀ r S, ∑ ω : Ω r S, μ r S ω = 1
  result : ∀ r S, Ω r S → DecT ⊕ SegT
  nextS : DecT → U11M3.Sampler X
  decOK : DecT → Prop
  segBad : SegT → Prop
  nearP : SegT → ℝ
  nearP_nonneg : ∀ g, 0 ≤ nearP g
  nearP_le_one : ∀ g, nearP g ≤ 1
  lastP : DecT → ℝ
  lastP_nonneg : ∀ U, 0 ≤ lastP U
  lastP_le_one : ∀ U, lastP U ≤ 1

attribute [instance] RoundSys.instFintype

/-- Outcome type of one round: decoder index or segment. -/
abbrev Res {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} (sys : RoundSys X) : Type :=
  sys.DecT ⊕ sys.SegT

/-! ## Interface predicates -/

/-- First one-round guarantee (adapted to the abstract system `RoundSys X` with radius
transition `step`, minimum radius `rMin`, upper width `hi`, batch size `N`, and per-round error
`ε0`, using `U11M3.Accurate` on `[r / q, hi]`): for every radius `r ≥ rMin` and every sampler
`S` accurate on `[r / q, hi]` for `N` vectors, with probability at least `1 - ε0` the round
returns either an admissible decoder whose next sampler is accurate on `[step r / q, hi]` for
`N` vectors, or a non-decodable segment. -/
def I_R1 {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} (sys : RoundSys X)
    (step : ℝ → ℝ) (rMin hi : ℝ) (N : ℕ) (ε0 : ℝ) : Prop :=
  ∀ r : ℝ, rMin ≤ r → ∀ S : U11M3.Sampler X, U11M3.Accurate X S (r / (P.q : ℝ)) hi N →
    1 - ε0 ≤ prob (sys.μ r S) (fun ω =>
      (∃ U, sys.result r S ω = .inl U ∧ sys.decOK U ∧
        U11M3.Accurate X (sys.nextS U) (step r / (P.q : ℝ)) hi N) ∨
      (∃ g, sys.result r S ω = .inr g ∧ sys.segBad g))

/-- Second one-round guarantee (adapted to `RoundSys X`): every non-decodable segment yields a
near-orthogonal vector with probability at least `1 - ε0`. -/
def I_R2 {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} (sys : RoundSys X) (ε0 : ℝ) : Prop :=
  ∀ g : sys.SegT, sys.segBad g → 1 - ε0 ≤ sys.nearP g

/-- Third one-round guarantee (smooth case, adapted to `RoundSys X` with a smoothness predicate
`HSmooth` indexed by radius): whenever `r ≥ rMin`, `HSmooth r`, and `S` is accurate on
`[r / q, hi]` for `N` vectors, the probability of returning a segment is at most `ε0`. -/
def I_R3 {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} (sys : RoundSys X)
    (HSmooth : ℝ → Prop) (rMin hi : ℝ) (N : ℕ) (ε0 : ℝ) : Prop :=
  ∀ r : ℝ, rMin ≤ r → HSmooth r → ∀ S : U11M3.Sampler X,
    U11M3.Accurate X S (r / (P.q : ℝ)) hi N →
    prob (sys.μ r S) (fun ω => ∃ g, sys.result r S ω = .inr g) ≤ ε0

/-- Final-round short-vector guarantee (Corollary 19.7 procedure, adapted to `RoundSys X`):
every admissible decoder yields the required short linearly independent vectors with probability
at least `1 - ε0`. -/
def I_C197 {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} (sys : RoundSys X) (ε0 : ℝ) : Prop :=
  ∀ U : sys.DecT, sys.decOK U → 1 - ε0 ≤ sys.lastP U

/-- Pointwise one-round step interface (adapted to the signature of `U11M4.iterCore_pointwise`):
for every conductor `c`, parameter set `P` satisfying `MlweC.Cond c P`, instance `i`, and radius
`r ≥ q` with `1 / sw C1 (kappa Ce P) P (r / q) ≤ r / √2`, the predicate `Good` advances from `r`
to `1 / sw C1 (kappa Ce P) P (r / q)`. -/
def I_Prop22Fl.{u} {ι : ℕ → MlweC.Par → Type u}
    (Good : ∀ c P, ι c P → ℝ → Prop) (C1 Ce : ℝ) : Prop :=
  ∀ c P (i : ι c P) r, MlweC.Cond c P → (P.q : ℝ) ≤ r →
    1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)) ≤ r / Real.sqrt 2 →
    Good c P i r → Good c P i (1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)))

/-- Budgeted one-round step interface (adapted to the signature of `U11M4.iter_floor_budget`):
advances `Good` from `(r, e)` to `(1 / sw C1 (kappa Ce P) P (r / q), e + ε0 c P i)`. -/
def I_Prop22FlBudget.{u} {ι : ℕ → MlweC.Par → Type u}
    (Good : ∀ c P, ι c P → ℝ → ℝ → Prop) (ε0 : ∀ c P, ι c P → ℝ) (C1 Ce : ℝ) : Prop :=
  ∀ c P (i : ι c P) r e, MlweC.Cond c P → (P.q : ℝ) ≤ r →
    1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)) ≤ r / Real.sqrt 2 →
    Good c P i r e →
    Good c P i (1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ))) (e + ε0 c P i)

end U11N9
