import Mathlib
import U11N23_Enc
import U11N23_Rej

/-!
# Algorithm 21.11 median-of-means batch construction for a slot experiment

Constructs `U11N18.NearMoMBatches` from slot-level experiment and sampler data `SlotData`, and
proves `U11N18.NearMoMValid` and `U11N4.I_NearMoM`:

* `v1Of`, `v2Of`, `ε1Of`, `ε2Of`: variance and accuracy parameters of [1, Algorithm 21.11];
* `SlotData`: finite parameter distributions, single-experiment laws with acceptance probability at
  least `1 / 2`, conditional expectation matching `gammaOp E` and `gammaLam E`, conditional second
  moment at most `K0`, and raw sampler batches within statistical distance `1 / 16` of exact
  i.i.d. samples ([1, Definition 21.6]);
* `slotBatches`: constructs the product draw space `Ω` and the three Algorithm 21.11
  median-of-means estimators using `rejSample` and the canonical encodings `pack1`/`pack2`;
* `slotBatches_valid`: proves all eight clauses of `U11N18.NearMoMValid` (second-moment bounds,
  unbiased expectations matching `(Θ, W)` and `GmOfExp`, per-batch statistical distance at most
  `1 / 16 + 1 / 32 ≤ 1 / 8`, and batch independence under `wt`);
* `slotBatches_nearMoM`: deduces `U11N4.I_NearMoM` via `U11N18.nearMoM_of_lemma215`;
* `exactSlotData` and `trivialNearBatches`: helper constructors for exact-sampler instances and
  out-of-domain fallback batches.
-/

noncomputable section

open Finset Classical MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace U11N23

/-! ## Algorithm 21.11 variance and accuracy parameters -/

/-- Step-1 second-moment bound `v₁ = 4 (1 + e^{2 h}) K₀²`. -/
def v1Of (N : ℕ) (K0 : ℝ) : ℝ :=
  4 * (1 + Real.exp (2 * U11G.hh N)) * K0 ^ 2

lemma v1Of_pos {N : ℕ} {K0 : ℝ} (hK0 : 0 < K0) : 0 < v1Of N K0 := by
  unfold v1Of
  have h1 : 0 < 1 + Real.exp (2 * U11G.hh N) := by positivity
  positivity

/-- Step-2 second-moment bound `v₂ = 2 (h_λ² + 1) K₀`, strictly positive for `K₀ > 0` and
dominating `2 h_λ² K₀`. -/
def v2Of {n N : ℕ} (E : U11M6.Exp n N) (σplus K0 : ℝ) : ℝ :=
  2 * (U11N18.hLam E σplus ^ 2 + 1) * K0

lemma v2Of_pos {n N : ℕ} (E : U11M6.Exp n N) (σplus : ℝ) {K0 : ℝ} (hK0 : 0 < K0) :
    0 < v2Of E σplus K0 := by
  unfold v2Of
  have h1 : 0 < U11N18.hLam E σplus ^ 2 + 1 := by positivity
  positivity

lemma two_mul_hLam_sq_mul_le_v2Of {n N : ℕ} (E : U11M6.Exp n N) (σplus : ℝ) {K0 : ℝ}
    (hK0 : 0 ≤ K0) :
    2 * U11N18.hLam E σplus ^ 2 * K0 ≤ v2Of E σplus K0 := by
  unfold v2Of
  nlinarith

/-- Step-1 median-of-means accuracy parameter `ε₁ = eps2 θ₀ n / 3`. -/
def ε1Of (n : ℕ) (θ0 : ℝ) : ℝ := U11F.eps2 θ0 n / 3

lemma ε1Of_pos {n : ℕ} {θ0 : ℝ} (hn : 1 ≤ n) (hθ0 : 0 < θ0) : 0 < ε1Of n θ0 := by
  unfold ε1Of U11F.eps2
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  positivity

lemma three_mul_ε1Of_le {n : ℕ} {θ0 : ℝ} :
    3 * ε1Of n θ0 ≤ 1 * U11F.eps2 θ0 n := by
  unfold ε1Of
  linarith

/-- Step-2 median-of-means accuracy parameter `ε₂ = ϖ / (300 n²)`. -/
def ε2Of (n N : ℕ) (θ0 : ℝ) : ℝ := U11N18.varpiOf N θ0 / (300 * (n : ℝ) ^ 2)

lemma ε2Of_pos {n N : ℕ} {θ0 : ℝ} (hn : 1 ≤ n) (hN : 2 ≤ N) (hθ0 : 0 < θ0) :
    0 < ε2Of n N θ0 := by
  unfold ε2Of
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hϖ : 0 < U11N18.varpiOf N θ0 := U11N18.varpiOf_pos hN hθ0
  positivity

lemma three_mul_ε2Of_le {n N : ℕ} {θ0 : ℝ} :
    3 * ε2Of n N θ0 ≤ 1 * (U11N18.varpiOf N θ0 / (100 * (n : ℝ) ^ 2)) := by
  unfold ε2Of
  have h : 3 * (U11N18.varpiOf N θ0 / (300 * (n : ℝ) ^ 2)) =
      1 * (U11N18.varpiOf N θ0 / (100 * (n : ℝ) ^ 2)) := by ring
  exact le_of_eq h

/-! ## Raw and ideal single-copy weights and observables -/

/-- Raw single-copy sample type for Step 1: parameter index plus two independent `T1`-trial
experiment runs. -/
abbrev RawCopy1 (P1 Exp1 : Type) (T1 : ℕ) : Type :=
  P1 × (Fin T1 → Exp1) × (Fin T1 → Exp1)

/-- Exact-sample weight of one Step-1 raw copy. -/
def exactCopyWeight1 {P1 Exp1 : Type} (p1 : P1 → ℝ) (wExp1 : P1 → Exp1 → ℝ) (T1 : ℕ)
    (c : RawCopy1 P1 Exp1 T1) : ℝ :=
  p1 c.1 * (prodWeight T1 (wExp1 c.1) c.2.1 * prodWeight T1 (wExp1 c.1) c.2.2)

/-- Exact-sample i.i.d. product weight of a Step-1 raw batch of `b1` copies. -/
def exactRawWeight1 {P1 Exp1 : Type} (p1 : P1 → ℝ) (wExp1 : P1 → Exp1 → ℝ) (b1 T1 : ℕ) :
    (Fin b1 → RawCopy1 P1 Exp1 T1) → ℝ :=
  prodWeight b1 (exactCopyWeight1 p1 wExp1 T1)

/-- Ideal reference single-copy weight for Step 1: parameter `a` with two independent
accepting-conditioned experiment draws. -/
def idealCopyWeight1 {P1 Exp1 : Type} [Fintype Exp1] (p1 : P1 → ℝ) (wExp1 : P1 → Exp1 → ℝ)
    (acc1 : P1 → Exp1 → Bool) (c : P1 × Exp1 × Exp1) : ℝ :=
  p1 c.1 *
    (U11N3.fiberWeight (wExp1 c.1) (fun x => acc1 c.1 x = true) c.2.1 *
      U11N3.fiberWeight (wExp1 c.1) (fun x => acc1 c.1 x = true) c.2.2)

/-- Step-1 rejection-sampled single-copy observable in `U11M8.Euc (d1 n N)`. -/
def rejCopyFn1 {n N : ℕ} {P1 Exp1 : Type} (E : U11M6.Exp n N)
    (μ1 : P1 → ℝ) (acc1 : P1 → Exp1 → Bool)
    (Xi1 : P1 → Exp1 → U11G.ES n N →L[ℝ] U11G.ES n N) (T1 : ℕ)
    (c : RawCopy1 P1 Exp1 T1) : U11M8.Euc (d1 n N) :=
  step1Vec E (μ1 c.1)
    (rejSample T1 0 (fun t => (Xi1 c.1 (c.2.1 t), acc1 c.1 (c.2.1 t))))
    (rejSample T1 0 (fun t => (Xi1 c.1 (c.2.2 t), acc1 c.1 (c.2.2 t))))

/-- Step-1 ideal single-copy observable in `U11M8.Euc (d1 n N)`. -/
def idealCopyFn1 {n N : ℕ} {P1 Exp1 : Type} (E : U11M6.Exp n N)
    (μ1 : P1 → ℝ) (Xi1 : P1 → Exp1 → U11G.ES n N →L[ℝ] U11G.ES n N)
    (c : P1 × Exp1 × Exp1) : U11M8.Euc (d1 n N) :=
  step1Vec E (μ1 c.1) (Xi1 c.1 c.2.1) (Xi1 c.1 c.2.2)

/-- Raw single-copy sample type for Step 2: scaling-parameter index plus one `T2`-trial
experiment run. -/
abbrev RawCopy2 (P2 Exp2 : Type) (T2 : ℕ) : Type :=
  P2 × (Fin T2 → Exp2)

/-- Exact-sample weight of one Step-2 raw copy. -/
def exactCopyWeight2 {P2 Exp2 : Type} (p2 : P2 → ℝ) (wExp2 : P2 → Exp2 → ℝ) (T2 : ℕ)
    (c : RawCopy2 P2 Exp2 T2) : ℝ :=
  p2 c.1 * prodWeight T2 (wExp2 c.1) c.2

/-- Exact-sample i.i.d. product weight of a Step-2 raw batch of `b2` copies. -/
def exactRawWeight2 {P2 Exp2 : Type} (p2 : P2 → ℝ) (wExp2 : P2 → Exp2 → ℝ) (b2 T2 : ℕ) :
    (Fin b2 → RawCopy2 P2 Exp2 T2) → ℝ :=
  prodWeight b2 (exactCopyWeight2 p2 wExp2 T2)

/-- Ideal reference single-copy weight for Step 2: scaling parameter `a` with one
accepting-conditioned experiment draw. -/
def idealCopyWeight2 {P2 Exp2 : Type} [Fintype Exp2] (p2 : P2 → ℝ) (wExp2 : P2 → Exp2 → ℝ)
    (acc2 : P2 → Exp2 → Bool) (c : P2 × Exp2) : ℝ :=
  p2 c.1 * U11N3.fiberWeight (wExp2 c.1) (fun x => acc2 c.1 x = true) c.2

/-- Step-2 rejection-sampled single-copy observable in `U11M8.Euc (d2 n)`. -/
def rejCopyFn2 {n N : ℕ} {P2 Exp2 : Type} (E : U11M6.Exp n N) (σplus : ℝ) (b : Bool)
    (acc2 : P2 → Exp2 → Bool) (Xi2 : P2 → Exp2 → U11G.ES n N →L[ℝ] U11G.ES n N) (T2 : ℕ)
    (c : RawCopy2 P2 Exp2 T2) : U11M8.Euc (d2 n) :=
  step2Vec E σplus b (rejSample T2 0 (fun t => (Xi2 c.1 (c.2 t), acc2 c.1 (c.2 t))))

/-- Step-2 ideal single-copy observable in `U11M8.Euc (d2 n)`. -/
def idealCopyFn2 {n N : ℕ} {P2 Exp2 : Type} (E : U11M6.Exp n N) (σplus : ℝ) (b : Bool)
    (Xi2 : P2 → Exp2 → U11G.ES n N →L[ℝ] U11G.ES n N)
    (c : P2 × Exp2) : U11M8.Euc (d2 n) :=
  step2Vec E σplus b (Xi2 c.1 c.2)

/-! ## Normalization lemmas for raw and ideal weights -/

lemma exactCopyWeight1_nonneg {P1 Exp1 : Type} {p1 : P1 → ℝ} {wExp1 : P1 → Exp1 → ℝ} {T1 : ℕ}
    (hp1 : ∀ a, 0 ≤ p1 a) (hw1 : ∀ a x, 0 ≤ wExp1 a x) (c : RawCopy1 P1 Exp1 T1) :
    0 ≤ exactCopyWeight1 p1 wExp1 T1 c :=
  mul_nonneg (hp1 c.1)
    (mul_nonneg (prodWeight_nonneg T1 (hw1 c.1) c.2.1) (prodWeight_nonneg T1 (hw1 c.1) c.2.2))

lemma exactCopyWeight1_sum {P1 Exp1 : Type} [Fintype P1] [Fintype Exp1]
    {p1 : P1 → ℝ} {wExp1 : P1 → Exp1 → ℝ} {T1 : ℕ}
    (hp1 : ∑ a, p1 a = 1) (hw1 : ∀ a, ∑ x, wExp1 a x = 1) :
    ∑ c : RawCopy1 P1 Exp1 T1, exactCopyWeight1 p1 wExp1 T1 c = 1 := by
  unfold exactCopyWeight1
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : P1,
      ∑ p : (Fin T1 → Exp1) × (Fin T1 → Exp1),
          p1 a * (prodWeight T1 (wExp1 a) p.1 * prodWeight T1 (wExp1 a) p.2) = p1 a := by
    intro a
    rw [Fintype.sum_prod_type]
    have h1 : ∀ xs : Fin T1 → Exp1,
        ∑ ys : Fin T1 → Exp1,
            p1 a * (prodWeight T1 (wExp1 a) xs * prodWeight T1 (wExp1 a) ys) =
          p1 a * prodWeight T1 (wExp1 a) xs := by
      intro xs
      have hpull : ∀ ys : Fin T1 → Exp1,
          p1 a * (prodWeight T1 (wExp1 a) xs * prodWeight T1 (wExp1 a) ys) =
            (p1 a * prodWeight T1 (wExp1 a) xs) * prodWeight T1 (wExp1 a) ys := fun _ => by ring
      simp_rw [hpull, ← Finset.mul_sum, prodWeight_sum T1 (hw1 a), mul_one]
    simp_rw [h1, ← Finset.mul_sum, prodWeight_sum T1 (hw1 a), mul_one]
  simp_rw [hinner]
  exact hp1

lemma idealCopyWeight1_nonneg {P1 Exp1 : Type} [Fintype Exp1]
    {p1 : P1 → ℝ} {wExp1 : P1 → Exp1 → ℝ} {acc1 : P1 → Exp1 → Bool}
    (hp1 : ∀ a, 0 ≤ p1 a) (hw1 : ∀ a x, 0 ≤ wExp1 a x) (c : P1 × Exp1 × Exp1) :
    0 ≤ idealCopyWeight1 p1 wExp1 acc1 c :=
  mul_nonneg (hp1 c.1)
    (mul_nonneg (U11N3.fiberWeight_nonneg (hw1 c.1) _ c.2.1)
      (U11N3.fiberWeight_nonneg (hw1 c.1) _ c.2.2))

lemma idealCopyWeight1_sum {P1 Exp1 : Type} [Fintype P1] [Fintype Exp1]
    {p1 : P1 → ℝ} {wExp1 : P1 → Exp1 → ℝ} {acc1 : P1 → Exp1 → Bool}
    (hp1 : ∑ a, p1 a = 1) (hacc1 : ∀ a, 0 < U11Q.prob (wExp1 a) (fun x => acc1 a x = true)) :
    ∑ c : P1 × Exp1 × Exp1, idealCopyWeight1 p1 wExp1 acc1 c = 1 := by
  unfold idealCopyWeight1
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : P1,
      ∑ p : Exp1 × Exp1,
          p1 a *
            (U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) p.1 *
              U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) p.2) = p1 a := by
    intro a
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Exp1,
        ∑ y : Exp1,
            p1 a *
              (U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) x *
                U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) y) =
          p1 a * U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) x := by
      intro x
      have hpull : ∀ y : Exp1,
          p1 a *
            (U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) x *
              U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) y) =
            (p1 a * U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) x) *
              U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) y := fun _ => by ring
      simp_rw [hpull, ← Finset.mul_sum, U11N3.fiberWeight_sum (hacc1 a), mul_one]
    simp_rw [h1, ← Finset.mul_sum, U11N3.fiberWeight_sum (hacc1 a), mul_one]
  simp_rw [hinner]
  exact hp1

lemma exactCopyWeight2_nonneg {P2 Exp2 : Type} {p2 : P2 → ℝ} {wExp2 : P2 → Exp2 → ℝ} {T2 : ℕ}
    (hp2 : ∀ a, 0 ≤ p2 a) (hw2 : ∀ a x, 0 ≤ wExp2 a x) (c : RawCopy2 P2 Exp2 T2) :
    0 ≤ exactCopyWeight2 p2 wExp2 T2 c :=
  mul_nonneg (hp2 c.1) (prodWeight_nonneg T2 (hw2 c.1) c.2)

lemma exactCopyWeight2_sum {P2 Exp2 : Type} [Fintype P2] [Fintype Exp2]
    {p2 : P2 → ℝ} {wExp2 : P2 → Exp2 → ℝ} {T2 : ℕ}
    (hp2 : ∑ a, p2 a = 1) (hw2 : ∀ a, ∑ x, wExp2 a x = 1) :
    ∑ c : RawCopy2 P2 Exp2 T2, exactCopyWeight2 p2 wExp2 T2 c = 1 := by
  unfold exactCopyWeight2
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : P2, ∑ xs : Fin T2 → Exp2, p2 a * prodWeight T2 (wExp2 a) xs = p2 a := by
    intro a
    rw [← Finset.mul_sum, prodWeight_sum T2 (hw2 a), mul_one]
  simp_rw [hinner]
  exact hp2

lemma idealCopyWeight2_nonneg {P2 Exp2 : Type} [Fintype Exp2]
    {p2 : P2 → ℝ} {wExp2 : P2 → Exp2 → ℝ} {acc2 : P2 → Exp2 → Bool}
    (hp2 : ∀ a, 0 ≤ p2 a) (hw2 : ∀ a x, 0 ≤ wExp2 a x) (c : P2 × Exp2) :
    0 ≤ idealCopyWeight2 p2 wExp2 acc2 c :=
  mul_nonneg (hp2 c.1) (U11N3.fiberWeight_nonneg (hw2 c.1) _ c.2)

lemma idealCopyWeight2_sum {P2 Exp2 : Type} [Fintype P2] [Fintype Exp2]
    {p2 : P2 → ℝ} {wExp2 : P2 → Exp2 → ℝ} {acc2 : P2 → Exp2 → Bool}
    (hp2 : ∑ a, p2 a = 1) (hacc2 : ∀ a, 0 < U11Q.prob (wExp2 a) (fun x => acc2 a x = true)) :
    ∑ c : P2 × Exp2, idealCopyWeight2 p2 wExp2 acc2 c = 1 := by
  unfold idealCopyWeight2
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : P2,
      ∑ x : Exp2, p2 a * U11N3.fiberWeight (wExp2 a) (fun x => acc2 a x = true) x = p2 a := by
    intro a
    rw [← Finset.mul_sum, U11N3.fiberWeight_sum (hacc2 a), mul_one]
  simp_rw [hinner]
  exact hp2

/-! ## Linearity helpers for traces and operator compositions -/

private lemma trE_comp_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (Ei : U11G.ES n N →L[ℝ] U11G.ES n N) (c : ι → ℝ)
    (f : ι → U11G.ES n N →L[ℝ] U11G.ES n N) :
    U11G.trE (Ei ∘L ∑ a ∈ s, c a • f a) = ∑ a ∈ s, c a * U11G.trE (Ei ∘L f a) := by
  induction s using Finset.cons_induction with
  | empty =>
    unfold U11G.trE
    simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
    unfold U11G.trE at ih ⊢
    rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
      map_smul, smul_eq_mul, ih]

private lemma adjoint_comp_sum {n N : ℕ} {ι : Type*} (s : Finset ι)
    (J : U11G.VS n →L[ℝ] U11G.ES n N) (c : ι → ℝ)
    (f : ι → U11G.ES n N →L[ℝ] U11G.ES n N) :
    ContinuousLinearMap.adjoint J ∘L ∑ a ∈ s, c a • f a =
      ∑ a ∈ s, c a • (ContinuousLinearMap.adjoint J ∘L f a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_smul, ih]

/-! ## Slot-level experiment and sampler data (`SlotData`) -/

/-- Experiment and sampler data for one slot segment `(E, hD, hEGE, hKG)` at threshold `θ0`,
step-2 width `σplus`, and failure budget `ε0`:
* `K0 > 0`: uniform upper bound on the conditional Frobenius second moment `E[‖Ξ‖_F² | acc]` of
  an accepting experiment;
* Step 1 (`P1, p1, μ1, Exp1, wExp1, acc1, Xi1, Draw1, wDraw1, rawBatch1`): finite parameter law
  matching `(seg.Θ, seg.W)`, single-experiment law with acceptance probability at least `1 / 2`,
  conditional expectation `gammaOp E (μ1 a)`, conditional second moment at most `K0`, and
  independent per-batch raw draws within statistical distance `1 / 16` of exact i.i.d. samples
  ([1, Definition 21.6]);
* Step 2 (`P2, p2, l2, Exp2, wExp2, acc2, Xi2, Draw2, wDraw2, rawBatch2`): for each endpoint
  `b ∈ {false, true}`, finite scaling-parameter law matching `GmOfExp E σplus b`, single-experiment
  law with acceptance probability at least `1 / 2`, conditional expectation `gammaLam E (mu b) (l2 b a)`,
  conditional second moment at most `K0`, and independent per-batch raw draws within statistical
  distance `1 / 16` of exact i.i.d. samples. -/
structure SlotData {n N : ℕ} (E : U11M6.Exp n N)
    (hD : U11N11.I_DerivF E) (hEGE : U11N11.I_EGE E) (hKG : U11N11.I_KG E)
    (θ0 σplus ε0 : ℝ) where
  K0 : ℝ
  hK0 : 0 < K0
  P1 : Type
  [fP1 : Fintype P1]
  p1 : P1 → ℝ
  p1_nonneg : ∀ a, 0 ≤ p1 a
  p1_sum : ∑ a, p1 a = 1
  μ1 : P1 → ℝ
  hμ1 : ∀ a, μ1 a ∈ Icc 0 (U11G.hh N)
  hΘ_avg :
    ∑ a, p1 a * (U11N11.slotModel_of_experiment E hD hEGE hKG).t (μ1 a) ^ 2 =
      (U11N11.slotModel_of_experiment E hD hEGE hKG).Θ
  hW_avg :
    ∑ a, p1 a •
        (((U11N11.slotModel_of_experiment E hD hEGE hKG).t (μ1 a) * Real.exp (μ1 a)) •
          (ContinuousLinearMap.adjoint (E.Jμ (μ1 a)) ∘L U11M6.gammaOp E (μ1 a))) =
      (U11N11.slotModel_of_experiment E hD hEGE hKG).W
  Exp1 : Type
  [fExp1 : Fintype Exp1]
  wExp1 : P1 → Exp1 → ℝ
  wExp1_nonneg : ∀ a x, 0 ≤ wExp1 a x
  wExp1_sum : ∀ a, ∑ x, wExp1 a x = 1
  acc1 : P1 → Exp1 → Bool
  Xi1 : P1 → Exp1 → U11G.ES n N →L[ℝ] U11G.ES n N
  hacc1 : ∀ a, 1 / 2 ≤ U11Q.prob (wExp1 a) (fun x => acc1 a x = true)
  hmean1 : ∀ a,
    ∑ x, U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) x • Xi1 a x =
      U11M6.gammaOp E (μ1 a)
  hvar1 : ∀ a,
    ∑ x, U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) x * frobE (Xi1 a x) ^ 2 ≤ K0
  Draw1 : Type
  [fDraw1 : Fintype Draw1]
  wDraw1 : Fin (U11M8.momNumBatches (ε0 / 3)) → Draw1 → ℝ
  wDraw1_nonneg : ∀ k d, 0 ≤ wDraw1 k d
  wDraw1_sum : ∀ k, ∑ d, wDraw1 k d = 1
  rawBatch1 : Fin (U11M8.momNumBatches (ε0 / 3)) → Draw1 →
    Fin (U11M8.momBatchSize (v1Of N K0) (ε1Of n θ0)) →
    RawCopy1 P1 Exp1 (rejTrials (2 * U11M8.momBatchSize (v1Of N K0) (ε1Of n θ0)))
  hsampler1 : ∀ k
      (A : (Fin (U11M8.momBatchSize (v1Of N K0) (ε1Of n θ0)) →
        RawCopy1 P1 Exp1 (rejTrials (2 * U11M8.momBatchSize (v1Of N K0) (ε1Of n θ0)))) → Prop),
    |U11Q.prob (wDraw1 k) (fun d => A (rawBatch1 k d)) -
      U11Q.prob (exactRawWeight1 p1 wExp1
        (U11M8.momBatchSize (v1Of N K0) (ε1Of n θ0))
        (rejTrials (2 * U11M8.momBatchSize (v1Of N K0) (ε1Of n θ0)))) A| ≤ 1 / 16
  P2 : Bool → Type
  [fP2 : ∀ b, Fintype (P2 b)]
  p2 : ∀ b, P2 b → ℝ
  p2_nonneg : ∀ b a, 0 ≤ p2 b a
  p2_sum : ∀ b, ∑ a, p2 b a = 1
  l2 : ∀ b, P2 b → ℝ
  hGm_avg : ∀ b,
    ∑ a, p2 b a •
        (U11N18.hLam E σplus •
          U11N18.matLam E (U11N4.NearOrthModel.mu (N := N) b) (l2 b a)) =
      U11N18.GmOfExp E σplus b
  Exp2 : Bool → Type
  [fExp2 : ∀ b, Fintype (Exp2 b)]
  wExp2 : ∀ b, P2 b → Exp2 b → ℝ
  wExp2_nonneg : ∀ b a x, 0 ≤ wExp2 b a x
  wExp2_sum : ∀ b a, ∑ x, wExp2 b a x = 1
  acc2 : ∀ b, P2 b → Exp2 b → Bool
  Xi2 : ∀ b, P2 b → Exp2 b → U11G.ES n N →L[ℝ] U11G.ES n N
  hacc2 : ∀ b a, 1 / 2 ≤ U11Q.prob (wExp2 b a) (fun x => acc2 b a x = true)
  hmean2 : ∀ b a,
    ∑ x, U11N3.fiberWeight (wExp2 b a) (fun x => acc2 b a x = true) x • Xi2 b a x =
      U11N18.gammaLam E (U11N4.NearOrthModel.mu (N := N) b) (l2 b a)
  hvar2 : ∀ b a,
    ∑ x, U11N3.fiberWeight (wExp2 b a) (fun x => acc2 b a x = true) x * frobE (Xi2 b a x) ^ 2 ≤ K0
  Draw2 : Bool → Type
  [fDraw2 : ∀ b, Fintype (Draw2 b)]
  wDraw2 : ∀ b, Fin (U11M8.momNumBatches (ε0 / 3)) → Draw2 b → ℝ
  wDraw2_nonneg : ∀ b k d, 0 ≤ wDraw2 b k d
  wDraw2_sum : ∀ b k, ∑ d, wDraw2 b k d = 1
  rawBatch2 : ∀ b, Fin (U11M8.momNumBatches (ε0 / 3)) → Draw2 b →
    Fin (U11M8.momBatchSize (v2Of E σplus K0) (ε2Of n N θ0)) →
    RawCopy2 (P2 b) (Exp2 b) (rejTrials (U11M8.momBatchSize (v2Of E σplus K0) (ε2Of n N θ0)))
  hsampler2 : ∀ b k
      (A : (Fin (U11M8.momBatchSize (v2Of E σplus K0) (ε2Of n N θ0)) →
        RawCopy2 (P2 b) (Exp2 b)
          (rejTrials (U11M8.momBatchSize (v2Of E σplus K0) (ε2Of n N θ0)))) → Prop),
    |U11Q.prob (wDraw2 b k) (fun d => A (rawBatch2 b k d)) -
      U11Q.prob (exactRawWeight2 (p2 b) (wExp2 b)
        (U11M8.momBatchSize (v2Of E σplus K0) (ε2Of n N θ0))
        (rejTrials (U11M8.momBatchSize (v2Of E σplus K0) (ε2Of n N θ0)))) A| ≤ 1 / 16

attribute [instance] SlotData.fP1 SlotData.fExp1 SlotData.fDraw1
  SlotData.fP2 SlotData.fExp2 SlotData.fDraw2

/-! ## Product draw space and construction of `slotBatches` -/

namespace SlotData

variable {n N : ℕ} {E : U11M6.Exp n N}
  {hD : U11N11.I_DerivF E} {hEGE : U11N11.I_EGE E} {hKG : U11N11.I_KG E}
  {θ0 σplus ε0 : ℝ}

/-- Step-1 batch size `b₁ = ⌈5 v₁ / ε₁²⌉`. -/
def b1 (sd : SlotData E hD hEGE hKG θ0 σplus ε0) : ℕ :=
  U11M8.momBatchSize (v1Of N sd.K0) (ε1Of n θ0)

/-- Step-2 batch size `b₂ = ⌈5 v₂ / ε₂²⌉`. -/
def b2 (sd : SlotData E hD hEGE hKG θ0 σplus ε0) : ℕ :=
  U11M8.momBatchSize (v2Of E σplus sd.K0) (ε2Of n N θ0)

/-- Number of batches `m = ⌈32 ln(3 / ε₀)⌉`. -/
def mBatches (ε0 : ℝ) : ℕ :=
  U11M8.momNumBatches (ε0 / 3)

/-- Step-1 rejection-sampling trial count `T₁ = ⌈log₂(64 b₁)⌉`. -/
def T1 (sd : SlotData E hD hEGE hKG θ0 σplus ε0) : ℕ :=
  rejTrials (2 * sd.b1)

/-- Step-2 rejection-sampling trial count `T₂ = ⌈log₂(32 b₂)⌉`. -/
def T2 (sd : SlotData E hD hEGE hKG θ0 σplus ε0) : ℕ :=
  rejTrials sd.b2

/-- Finite product draw space carrying all independent batches of the three Algorithm 21.11
estimators together with the three ideal reference copy spaces. -/
abbrev Omega (sd : SlotData E hD hEGE hKG θ0 σplus ε0) : Type :=
  (((Fin (mBatches ε0) → sd.Draw1) × (Fin (mBatches ε0) → sd.Draw2 false)) ×
      (Fin (mBatches ε0) → sd.Draw2 true)) ×
    (((sd.P1 × sd.Exp1 × sd.Exp1) × (sd.P2 false × sd.Exp2 false)) ×
      (sd.P2 true × sd.Exp2 true))

/-- Product weight on all `m` batches of Step 1. -/
def wB1 (sd : SlotData E hD hEGE hKG θ0 σplus ε0)
    (f : Fin (mBatches ε0) → sd.Draw1) : ℝ :=
  ∏ k : Fin (mBatches ε0), sd.wDraw1 k (f k)

/-- Product weight on all `m` batches of Step 2 at endpoint `b`. -/
def wB2 (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (b : Bool)
    (f : Fin (mBatches ε0) → sd.Draw2 b) : ℝ :=
  ∏ k : Fin (mBatches ε0), sd.wDraw2 b k (f k)

/-- Ideal reference weight for Step 1. -/
def wR1 (sd : SlotData E hD hEGE hKG θ0 σplus ε0) : sd.P1 × sd.Exp1 × sd.Exp1 → ℝ :=
  idealCopyWeight1 sd.p1 sd.wExp1 sd.acc1

/-- Ideal reference weight for Step 2 at endpoint `b`. -/
def wR2 (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (b : Bool) : sd.P2 b × sd.Exp2 b → ℝ :=
  idealCopyWeight2 (sd.p2 b) (sd.wExp2 b) (sd.acc2 b)

/-- Product weight on the batch-tuple half of `Omega`. -/
def wBatchAll (sd : SlotData E hD hEGE hKG θ0 σplus ε0)
    (u : ((Fin (mBatches ε0) → sd.Draw1) × (Fin (mBatches ε0) → sd.Draw2 false)) ×
      (Fin (mBatches ε0) → sd.Draw2 true)) : ℝ :=
  (sd.wB1 u.1.1 * sd.wB2 false u.1.2) * sd.wB2 true u.2

/-- Product weight on the reference-copy half of `Omega`. -/
def wRefAll (sd : SlotData E hD hEGE hKG θ0 σplus ε0)
    (v : ((sd.P1 × sd.Exp1 × sd.Exp1) × (sd.P2 false × sd.Exp2 false)) ×
      (sd.P2 true × sd.Exp2 true)) : ℝ :=
  (sd.wR1 v.1.1 * sd.wR2 false v.1.2) * sd.wR2 true v.2

/-- Full product weight on `Omega`. -/
def wtAll (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (ω : sd.Omega) : ℝ :=
  sd.wBatchAll ω.1 * sd.wRefAll ω.2

lemma wB1_nonneg (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (f) : 0 ≤ sd.wB1 f :=
  Finset.prod_nonneg fun k _ => sd.wDraw1_nonneg k (f k)

lemma wB1_sum (sd : SlotData E hD hEGE hKG θ0 σplus ε0) :
    ∑ f : Fin (mBatches ε0) → sd.Draw1, sd.wB1 f = 1 := by
  unfold wB1
  have h := Finset.prod_univ_sum (fun _ : Fin (mBatches ε0) => (Finset.univ : Finset sd.Draw1))
    (fun k d => sd.wDraw1 k d)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_eq_one fun k _ => sd.wDraw1_sum k

lemma wB2_nonneg (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (b : Bool) (f) : 0 ≤ sd.wB2 b f :=
  Finset.prod_nonneg fun k _ => sd.wDraw2_nonneg b k (f k)

lemma wB2_sum (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (b : Bool) :
    ∑ f : Fin (mBatches ε0) → sd.Draw2 b, sd.wB2 b f = 1 := by
  unfold wB2
  have h := Finset.prod_univ_sum (fun _ : Fin (mBatches ε0) => (Finset.univ : Finset (sd.Draw2 b)))
    (fun k d => sd.wDraw2 b k d)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_eq_one fun k _ => sd.wDraw2_sum b k

lemma wR1_nonneg (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (c) : 0 ≤ sd.wR1 c :=
  idealCopyWeight1_nonneg sd.p1_nonneg sd.wExp1_nonneg c

lemma wR1_sum (sd : SlotData E hD hEGE hKG θ0 σplus ε0) :
    ∑ c, sd.wR1 c = 1 :=
  idealCopyWeight1_sum sd.p1_sum (fun a => by linarith [sd.hacc1 a])

lemma wR2_nonneg (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (b : Bool) (c) : 0 ≤ sd.wR2 b c :=
  idealCopyWeight2_nonneg (sd.p2_nonneg b) (sd.wExp2_nonneg b) c

lemma wR2_sum (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (b : Bool) :
    ∑ c, sd.wR2 b c = 1 :=
  idealCopyWeight2_sum (sd.p2_sum b) (fun a => by linarith [sd.hacc2 b a])

lemma wBatchAll_nonneg (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (u) : 0 ≤ sd.wBatchAll u :=
  mul_nonneg (mul_nonneg (sd.wB1_nonneg u.1.1) (sd.wB2_nonneg false u.1.2))
    (sd.wB2_nonneg true u.2)

lemma wBatchAll_sum (sd : SlotData E hD hEGE hKG θ0 σplus ε0) :
    ∑ u, sd.wBatchAll u = 1 := by
  unfold wBatchAll
  rw [Fintype.sum_prod_type]
  have h1 : ∑ p : (Fin (mBatches ε0) → sd.Draw1) × (Fin (mBatches ε0) → sd.Draw2 false),
      sd.wB1 p.1 * sd.wB2 false p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sd.wB2_sum false, mul_one]
    exact sd.wB1_sum
  simp_rw [← Finset.mul_sum, sd.wB2_sum true, mul_one]
  exact h1

lemma wRefAll_nonneg (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (v) : 0 ≤ sd.wRefAll v :=
  mul_nonneg (mul_nonneg (sd.wR1_nonneg v.1.1) (sd.wR2_nonneg false v.1.2))
    (sd.wR2_nonneg true v.2)

lemma wRefAll_sum (sd : SlotData E hD hEGE hKG θ0 σplus ε0) :
    ∑ v, sd.wRefAll v = 1 := by
  unfold wRefAll
  rw [Fintype.sum_prod_type]
  have h1 : ∑ p : (sd.P1 × sd.Exp1 × sd.Exp1) × (sd.P2 false × sd.Exp2 false),
      sd.wR1 p.1 * sd.wR2 false p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sd.wR2_sum false, mul_one]
    exact sd.wR1_sum
  simp_rw [← Finset.mul_sum, sd.wR2_sum true, mul_one]
  exact h1

lemma wtAll_nonneg (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (ω : sd.Omega) : 0 ≤ sd.wtAll ω :=
  mul_nonneg (sd.wBatchAll_nonneg ω.1) (sd.wRefAll_nonneg ω.2)

lemma wtAll_sum (sd : SlotData E hD hEGE hKG θ0 σplus ε0) :
    ∑ ω : sd.Omega, sd.wtAll ω = 1 := by
  unfold wtAll
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sd.wRefAll_sum, mul_one]
  exact sd.wBatchAll_sum

/-- Step-1 per-batch extraction from a single batch draw `d : sd.Draw1`. -/
def batch1Map (sd : SlotData E hD hEGE hKG θ0 σplus ε0)
    (k : Fin (mBatches ε0)) (d : sd.Draw1) : Fin sd.b1 → U11M8.Euc (d1 n N) :=
  fun j => rejCopyFn1 E sd.μ1 sd.acc1 sd.Xi1 sd.T1 (sd.rawBatch1 k d j)

/-- Step-2 per-batch extraction from a single batch draw `d : sd.Draw2 b`. -/
def batch2Map (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (b : Bool)
    (k : Fin (mBatches ε0)) (d : sd.Draw2 b) : Fin sd.b2 → U11M8.Euc (d2 n) :=
  fun j => rejCopyFn2 E σplus b (sd.acc2 b) (sd.Xi2 b) sd.T2 (sd.rawBatch2 b k d j)

/-- Step-2 batch tuple extraction from `ω : sd.Omega` at endpoint `b`. -/
def batches2Of (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (b : Bool) (ω : sd.Omega) :
    Fin (mBatches ε0) → Fin sd.b2 → U11M8.Euc (d2 n) :=
  match b with
  | false => fun k => sd.batch2Map false k (ω.1.1.2 k)
  | true => fun k => sd.batch2Map true k (ω.1.2 k)

/-- Step-2 reference copy extraction from `ω : sd.Omega` at endpoint `b`. -/
def Z2Of (sd : SlotData E hD hEGE hKG θ0 σplus ε0) (b : Bool) (ω : sd.Omega) :
    U11M8.Euc (d2 n) :=
  match b with
  | false => idealCopyFn2 E σplus false (sd.Xi2 false) ω.2.1.2
  | true => idealCopyFn2 E σplus true (sd.Xi2 true) ω.2.2

end SlotData

/-- Constructs the Algorithm 21.11 `U11N18.NearMoMBatches` from `SlotData`. -/
def slotBatches {n N : ℕ} {E : U11M6.Exp n N}
    {hD : U11N11.I_DerivF E} {hEGE : U11N11.I_EGE E} {hKG : U11N11.I_KG E}
    {θ0 σplus ε0 : ℝ} (hn : 1 ≤ n) (hN : 2 ≤ N) (hθ0 : 0 < θ0)
    (sd : SlotData E hD hEGE hKG θ0 σplus ε0) :
    U11N18.NearMoMBatches n N θ0 (U11N18.varpiOf N θ0) ε0 where
  Ω := sd.Omega
  fin := inferInstance
  wt := sd.wtAll
  wt_nonneg := sd.wtAll_nonneg
  wt_sum := sd.wtAll_sum
  d1 := d1 n N
  v1 := v1Of N sd.K0
  ε1 := ε1Of n θ0
  scale1 := 1
  hv1 := v1Of_pos sd.hK0
  hε1 := ε1Of_pos hn hθ0
  scale1_pos := one_pos
  hε1_bd := three_mul_ε1Of_le
  toΘ := toΘ
  toW := toW
  toΘ_lip := toΘ_lip
  toW_lip := toW_lip
  refW1 := sd.wtAll
  refW1_nonneg := sd.wtAll_nonneg
  refW1_sum := sd.wtAll_sum
  Z1 := fun ω => idealCopyFn1 E sd.μ1 sd.Xi1 ω.2.1.1
  batches1 := fun ω k => sd.batch1Map k (ω.1.1.1 k)
  batchLaw1 := fun k => U11N3.finLaw (sd.wDraw1 k) (sd.batch1Map k)
  batchLaw1_prob := fun k =>
    U11N3.finLaw_isProbabilityMeasure (sd.wDraw1_nonneg k) (sd.wDraw1_sum k) _
  d2 := d2 n
  v2 := v2Of E σplus sd.K0
  ε2 := ε2Of n N θ0
  scale2 := 1
  hv2 := v2Of_pos E σplus sd.hK0
  hε2 := ε2Of_pos hn hN hθ0
  scale2_pos := one_pos
  hε2_bd := three_mul_ε2Of_le
  toG := toG
  toG_lip := toG_lip
  refW2 := fun _ => sd.wtAll
  refW2_nonneg := fun _ => sd.wtAll_nonneg
  refW2_sum := fun _ => sd.wtAll_sum
  Z2 := sd.Z2Of
  batches2 := sd.batches2Of
  batchLaw2 := fun b k => U11N3.finLaw (sd.wDraw2 b k) (sd.batch2Map b k)
  batchLaw2_prob := fun b k =>
    U11N3.finLaw_isProbabilityMeasure (sd.wDraw2_nonneg b k) (sd.wDraw2_sum b k) _

/-! ## Marginals of triple product spaces -/

section Peel

variable {U A B C : Type*} [Fintype U] [Fintype A] [Fintype B] [Fintype C]

lemma sum_pair_one {wA : A → ℝ} {wB : B → ℝ} (hA : ∑ a, wA a = 1) (hB : ∑ b, wB b = 1) :
    ∑ p : A × B, wA p.1 * wB p.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hB, mul_one]
  exact hA

lemma pair_nonneg {wA : A → ℝ} {wB : B → ℝ} (hA : ∀ a, 0 ≤ wA a) (hB : ∀ b, 0 ≤ wB b)
    (p : A × B) : 0 ≤ wA p.1 * wB p.2 :=
  mul_nonneg (hA p.1) (hB p.2)

lemma triple_nonneg {wA : A → ℝ} {wB : B → ℝ} {wC : C → ℝ} (hA : ∀ a, 0 ≤ wA a)
    (hB : ∀ b, 0 ≤ wB b) (hC : ∀ c, 0 ≤ wC c) (v : (A × B) × C) :
    0 ≤ (wA v.1.1 * wB v.1.2) * wC v.2 :=
  mul_nonneg (pair_nonneg hA hB v.1) (hC v.2)

/-- Marginal of a weighted sum over `U × ((A × B) × C)` onto the `A` coordinate. -/
lemma peelR_smul_A {G : Type*} [AddCommGroup G] [Module ℝ G]
    (wU : U → ℝ) (wA : A → ℝ) (wB : B → ℝ) (wC : C → ℝ)
    (hU : ∑ u, wU u = 1) (hB : ∑ b, wB b = 1) (hC : ∑ c, wC c = 1) (f : A → G) :
    ∑ ω : U × ((A × B) × C), (wU ω.1 * ((wA ω.2.1.1 * wB ω.2.1.2) * wC ω.2.2)) • f ω.2.1.1 =
      ∑ a, wA a • f a :=
  (sum_smul_prod_snd wU (fun v : (A × B) × C => (wA v.1.1 * wB v.1.2) * wC v.2) hU
      (fun v => f v.1.1)).trans
    ((sum_smul_prod_fst (fun p : A × B => wA p.1 * wB p.2) wC hC (fun p => f p.1)).trans
      (sum_smul_prod_fst wA wB hB f))

/-- Marginal of a weighted sum over `U × ((A × B) × C)` onto the `B` coordinate. -/
lemma peelR_smul_B {G : Type*} [AddCommGroup G] [Module ℝ G]
    (wU : U → ℝ) (wA : A → ℝ) (wB : B → ℝ) (wC : C → ℝ)
    (hU : ∑ u, wU u = 1) (hA : ∑ a, wA a = 1) (hC : ∑ c, wC c = 1) (f : B → G) :
    ∑ ω : U × ((A × B) × C), (wU ω.1 * ((wA ω.2.1.1 * wB ω.2.1.2) * wC ω.2.2)) • f ω.2.1.2 =
      ∑ b, wB b • f b :=
  (sum_smul_prod_snd wU (fun v : (A × B) × C => (wA v.1.1 * wB v.1.2) * wC v.2) hU
      (fun v => f v.1.2)).trans
    ((sum_smul_prod_fst (fun p : A × B => wA p.1 * wB p.2) wC hC (fun p => f p.2)).trans
      (sum_smul_prod_snd wA wB hA f))

/-- Marginal of a weighted sum over `U × ((A × B) × C)` onto the `C` coordinate. -/
lemma peelR_smul_C {G : Type*} [AddCommGroup G] [Module ℝ G]
    (wU : U → ℝ) (wA : A → ℝ) (wB : B → ℝ) (wC : C → ℝ)
    (hU : ∑ u, wU u = 1) (hA : ∑ a, wA a = 1) (hB : ∑ b, wB b = 1) (f : C → G) :
    ∑ ω : U × ((A × B) × C), (wU ω.1 * ((wA ω.2.1.1 * wB ω.2.1.2) * wC ω.2.2)) • f ω.2.2 =
      ∑ c, wC c • f c :=
  (sum_smul_prod_snd wU (fun v : (A × B) × C => (wA v.1.1 * wB v.1.2) * wC v.2) hU
      (fun v => f v.2)).trans
    (sum_smul_prod_snd (fun p : A × B => wA p.1 * wB p.2) wC (sum_pair_one hA hB) f)

lemma peelR_mul_A (wU : U → ℝ) (wA : A → ℝ) (wB : B → ℝ) (wC : C → ℝ)
    (hU : ∑ u, wU u = 1) (hB : ∑ b, wB b = 1) (hC : ∑ c, wC c = 1) (f : A → ℝ) :
    ∑ ω : U × ((A × B) × C), (wU ω.1 * ((wA ω.2.1.1 * wB ω.2.1.2) * wC ω.2.2)) * f ω.2.1.1 =
      ∑ a, wA a * f a := by
  simpa [smul_eq_mul] using peelR_smul_A wU wA wB wC hU hB hC f

lemma peelR_mul_B (wU : U → ℝ) (wA : A → ℝ) (wB : B → ℝ) (wC : C → ℝ)
    (hU : ∑ u, wU u = 1) (hA : ∑ a, wA a = 1) (hC : ∑ c, wC c = 1) (f : B → ℝ) :
    ∑ ω : U × ((A × B) × C), (wU ω.1 * ((wA ω.2.1.1 * wB ω.2.1.2) * wC ω.2.2)) * f ω.2.1.2 =
      ∑ b, wB b * f b := by
  simpa [smul_eq_mul] using peelR_smul_B wU wA wB wC hU hA hC f

lemma peelR_mul_C (wU : U → ℝ) (wA : A → ℝ) (wB : B → ℝ) (wC : C → ℝ)
    (hU : ∑ u, wU u = 1) (hA : ∑ a, wA a = 1) (hB : ∑ b, wB b = 1) (f : C → ℝ) :
    ∑ ω : U × ((A × B) × C), (wU ω.1 * ((wA ω.2.1.1 * wB ω.2.1.2) * wC ω.2.2)) * f ω.2.2 =
      ∑ c, wC c * f c := by
  simpa [smul_eq_mul] using peelR_smul_C wU wA wB wC hU hA hB f

lemma peelR_law_A {γ : Type*} [MeasurableSpace γ]
    {wU : U → ℝ} {wA : A → ℝ} {wB : B → ℝ} {wC : C → ℝ}
    (hU : ∀ u, 0 ≤ wU u) (hA : ∀ a, 0 ≤ wA a) (hB : ∀ b, 0 ≤ wB b) (hC : ∀ c, 0 ≤ wC c)
    (sU : ∑ u, wU u = 1) (sB : ∑ b, wB b = 1) (sC : ∑ c, wC c = 1) (f : A → γ) :
    U11N3.finLaw (fun ω : U × ((A × B) × C) =>
        wU ω.1 * ((wA ω.2.1.1 * wB ω.2.1.2) * wC ω.2.2)) (fun ω => f ω.2.1.1) =
      U11N3.finLaw wA f :=
  (finLaw_prod_snd (wA := wU) (wB := fun v : (A × B) × C => (wA v.1.1 * wB v.1.2) * wC v.2)
      hU (triple_nonneg hA hB hC) sU (fun v => f v.1.1)).trans
    ((finLaw_prod_fst (wA := fun p : A × B => wA p.1 * wB p.2) (wB := wC)
        (pair_nonneg hA hB) hC sC (fun p => f p.1)).trans
      (finLaw_prod_fst (wA := wA) (wB := wB) hA hB sB f))

lemma peelR_law_B {γ : Type*} [MeasurableSpace γ]
    {wU : U → ℝ} {wA : A → ℝ} {wB : B → ℝ} {wC : C → ℝ}
    (hU : ∀ u, 0 ≤ wU u) (hA : ∀ a, 0 ≤ wA a) (hB : ∀ b, 0 ≤ wB b) (hC : ∀ c, 0 ≤ wC c)
    (sU : ∑ u, wU u = 1) (sA : ∑ a, wA a = 1) (sC : ∑ c, wC c = 1) (f : B → γ) :
    U11N3.finLaw (fun ω : U × ((A × B) × C) =>
        wU ω.1 * ((wA ω.2.1.1 * wB ω.2.1.2) * wC ω.2.2)) (fun ω => f ω.2.1.2) =
      U11N3.finLaw wB f :=
  (finLaw_prod_snd (wA := wU) (wB := fun v : (A × B) × C => (wA v.1.1 * wB v.1.2) * wC v.2)
      hU (triple_nonneg hA hB hC) sU (fun v => f v.1.2)).trans
    ((finLaw_prod_fst (wA := fun p : A × B => wA p.1 * wB p.2) (wB := wC)
        (pair_nonneg hA hB) hC sC (fun p => f p.2)).trans
      (finLaw_prod_snd (wA := wA) (wB := wB) hA hB sA f))

lemma peelR_law_C {γ : Type*} [MeasurableSpace γ]
    {wU : U → ℝ} {wA : A → ℝ} {wB : B → ℝ} {wC : C → ℝ}
    (hU : ∀ u, 0 ≤ wU u) (hA : ∀ a, 0 ≤ wA a) (hB : ∀ b, 0 ≤ wB b) (hC : ∀ c, 0 ≤ wC c)
    (sU : ∑ u, wU u = 1) (sA : ∑ a, wA a = 1) (sB : ∑ b, wB b = 1) (f : C → γ) :
    U11N3.finLaw (fun ω : U × ((A × B) × C) =>
        wU ω.1 * ((wA ω.2.1.1 * wB ω.2.1.2) * wC ω.2.2)) (fun ω => f ω.2.2) =
      U11N3.finLaw wC f :=
  (finLaw_prod_snd (wA := wU) (wB := fun v : (A × B) × C => (wA v.1.1 * wB v.1.2) * wC v.2)
      hU (triple_nonneg hA hB hC) sU (fun v => f v.2)).trans
    (finLaw_prod_snd (wA := fun p : A × B => wA p.1 * wB p.2) (wB := wC)
      (pair_nonneg hA hB) hC (sum_pair_one sA sB) f)

lemma peelL_law_X {γ : Type*} [MeasurableSpace γ] {V : Type*} [Fintype V]
    {wA : A → ℝ} {wB : B → ℝ} {wC : C → ℝ} {wV : V → ℝ}
    (hA : ∀ a, 0 ≤ wA a) (hB : ∀ b, 0 ≤ wB b) (hC : ∀ c, 0 ≤ wC c) (hV : ∀ v, 0 ≤ wV v)
    (sB : ∑ b, wB b = 1) (sC : ∑ c, wC c = 1) (sV : ∑ v, wV v = 1) (f : A → γ) :
    U11N3.finLaw (fun ω : ((A × B) × C) × V =>
        ((wA ω.1.1.1 * wB ω.1.1.2) * wC ω.1.2) * wV ω.2) (fun ω => f ω.1.1.1) =
      U11N3.finLaw wA f :=
  (finLaw_prod_fst (wA := fun u : (A × B) × C => (wA u.1.1 * wB u.1.2) * wC u.2) (wB := wV)
      (triple_nonneg hA hB hC) hV sV (fun u => f u.1.1)).trans
    ((finLaw_prod_fst (wA := fun p : A × B => wA p.1 * wB p.2) (wB := wC)
        (pair_nonneg hA hB) hC sC (fun p => f p.1)).trans
      (finLaw_prod_fst (wA := wA) (wB := wB) hA hB sB f))

lemma peelL_law_Y {γ : Type*} [MeasurableSpace γ] {V : Type*} [Fintype V]
    {wA : A → ℝ} {wB : B → ℝ} {wC : C → ℝ} {wV : V → ℝ}
    (hA : ∀ a, 0 ≤ wA a) (hB : ∀ b, 0 ≤ wB b) (hC : ∀ c, 0 ≤ wC c) (hV : ∀ v, 0 ≤ wV v)
    (sA : ∑ a, wA a = 1) (sC : ∑ c, wC c = 1) (sV : ∑ v, wV v = 1) (f : B → γ) :
    U11N3.finLaw (fun ω : ((A × B) × C) × V =>
        ((wA ω.1.1.1 * wB ω.1.1.2) * wC ω.1.2) * wV ω.2) (fun ω => f ω.1.1.2) =
      U11N3.finLaw wB f :=
  (finLaw_prod_fst (wA := fun u : (A × B) × C => (wA u.1.1 * wB u.1.2) * wC u.2) (wB := wV)
      (triple_nonneg hA hB hC) hV sV (fun u => f u.1.2)).trans
    ((finLaw_prod_fst (wA := fun p : A × B => wA p.1 * wB p.2) (wB := wC)
        (pair_nonneg hA hB) hC sC (fun p => f p.2)).trans
      (finLaw_prod_snd (wA := wA) (wB := wB) hA hB sA f))

lemma peelL_law_Z {γ : Type*} [MeasurableSpace γ] {V : Type*} [Fintype V]
    {wA : A → ℝ} {wB : B → ℝ} {wC : C → ℝ} {wV : V → ℝ}
    (hA : ∀ a, 0 ≤ wA a) (hB : ∀ b, 0 ≤ wB b) (hC : ∀ c, 0 ≤ wC c) (hV : ∀ v, 0 ≤ wV v)
    (sA : ∑ a, wA a = 1) (sB : ∑ b, wB b = 1) (sV : ∑ v, wV v = 1) (f : C → γ) :
    U11N3.finLaw (fun ω : ((A × B) × C) × V =>
        ((wA ω.1.1.1 * wB ω.1.1.2) * wC ω.1.2) * wV ω.2) (fun ω => f ω.1.2) =
      U11N3.finLaw wC f :=
  (finLaw_prod_fst (wA := fun u : (A × B) × C => (wA u.1.1 * wB u.1.2) * wC u.2) (wB := wV)
      (triple_nonneg hA hB hC) hV sV (fun u => f u.2)).trans
    (finLaw_prod_snd (wA := fun p : A × B => wA p.1 * wB p.2) (wB := wC)
      (pair_nonneg hA hB) hC (sum_pair_one sA sB) f)

end Peel

/-! ## Abstract per-batch statistical distance chain -/

/-- Sampler closeness `1 / 16`, per-copy closeness `δ`, and `b δ ≤ 1 / 32` give closeness
`1 / 8` between the batch observable of raw copies and the i.i.d. ideal batch. -/
lemma batch_dist_le {α C I D : Type*} [Fintype C] [Fintype I] [Fintype D] {b : ℕ} {δ : ℝ}
    (wC : C → ℝ) (wI : I → ℝ)
    (hC_nn : ∀ c, 0 ≤ wC c) (hC_sum : ∑ c, wC c = 1)
    (hI_nn : ∀ i, 0 ≤ wI i) (hI_sum : ∑ i, wI i = 1)
    (fC : C → α) (fI : I → α)
    (hcopy : ∀ E₀ : α → Prop,
      |U11Q.prob wC (fun c => E₀ (fC c)) - U11Q.prob wI (fun i => E₀ (fI i))| ≤ δ)
    (hb : (b : ℝ) * δ ≤ 1 / 32)
    (wD : D → ℝ) (raw : D → Fin b → C)
    (hsamp : ∀ A' : (Fin b → C) → Prop,
      |U11Q.prob wD (fun d => A' (raw d)) - U11Q.prob (prodWeight b wC) A'| ≤ 1 / 16)
    (A : Set (Fin b → α)) :
    |U11Q.prob wD (fun d => (fun j => fC (raw d j)) ∈ A) -
      U11Q.prob (prodWeight b wI) (fun y => (fun j => fI (y j)) ∈ A)| ≤ 1 / 8 := by
  have h1 : |U11Q.prob wD (fun d => (fun j => fC (raw d j)) ∈ A) -
      U11Q.prob (prodWeight b wC) (fun r => (fun j => fC (r j)) ∈ A)| ≤ 1 / 16 :=
    hsamp (fun r => (fun j => fC (r j)) ∈ A)
  have h2 : |U11Q.prob (prodWeight b wC) (fun r => (fun j => fC (r j)) ∈ A) -
      U11Q.prob (prodWeight b wI) (fun y => (fun j => fI (y j)) ∈ A)| ≤ 1 / 32 :=
    (prob_pi_const_sub_le (b := b) wC wI hC_nn hC_sum hI_nn hI_sum fC fI hcopy
      (fun z => z ∈ A)).trans hb
  have h3 := abs_sub_le (U11Q.prob wD (fun d => (fun j => fC (raw d j)) ∈ A))
    (U11Q.prob (prodWeight b wC) (fun r => (fun j => fC (r j)) ∈ A))
    (U11Q.prob (prodWeight b wI) (fun y => (fun j => fI (y j)) ∈ A))
  linarith

/-- Step-1 single-copy closeness `2 (1 / 2) ^ T₁` between the rejection-sampled copy and the
ideal copy, averaged over the parameter. -/
lemma copy1_dist_le {n N : ℕ} (E : U11M6.Exp n N) {P1 Exp1 : Type} [Fintype P1] [Fintype Exp1]
    (p1 : P1 → ℝ) (hp1_nn : ∀ a, 0 ≤ p1 a) (hp1_sum : ∑ a, p1 a = 1)
    (wExp1 : P1 → Exp1 → ℝ) (hw_nn : ∀ a x, 0 ≤ wExp1 a x) (hw_sum : ∀ a, ∑ x, wExp1 a x = 1)
    (acc1 : P1 → Exp1 → Bool)
    (hacc1 : ∀ a, 1 / 2 ≤ U11Q.prob (wExp1 a) (fun x => acc1 a x = true))
    (μ1 : P1 → ℝ) (Xi1 : P1 → Exp1 → U11G.ES n N →L[ℝ] U11G.ES n N) (T1 : ℕ)
    (E₀ : U11M8.Euc (d1 n N) → Prop) :
    |U11Q.prob (exactCopyWeight1 p1 wExp1 T1)
        (fun c => E₀ (rejCopyFn1 E μ1 acc1 Xi1 T1 c)) -
      U11Q.prob (idealCopyWeight1 p1 wExp1 acc1)
        (fun c => E₀ (idealCopyFn1 E μ1 Xi1 c))| ≤ 2 * (1 / 2 : ℝ) ^ T1 := by
  have h := prob_mixture_sub_le (Ω₁ := (Fin T1 → Exp1) × (Fin T1 → Exp1)) (Ω₂ := Exp1 × Exp1)
    p1 hp1_nn hp1_sum
    (fun a y => prodWeight T1 (wExp1 a) y.1 * prodWeight T1 (wExp1 a) y.2)
    (fun a y => U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) y.1 *
      U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) y.2)
    (fun a y => E₀ (step1Vec E (μ1 a)
      (rejSample T1 0 (fun t => (Xi1 a (y.1 t), acc1 a (y.1 t))))
      (rejSample T1 0 (fun t => (Xi1 a (y.2 t), acc1 a (y.2 t))))))
    (fun a y => E₀ (step1Vec E (μ1 a) (Xi1 a y.1) (Xi1 a y.2)))
    (fun a => rejSample_pair_prob_sub_le T1 (wExp1 a) (hw_nn a) (hw_sum a) (acc1 a) (Xi1 a) 0
      (hacc1 a) (fun p => E₀ (step1Vec E (μ1 a) p.1 p.2)))
  exact h

/-- Step-2 single-copy closeness `(1 / 2) ^ T₂` between the rejection-sampled copy and the
ideal copy, averaged over the parameter. -/
lemma copy2_dist_le {n N : ℕ} (E : U11M6.Exp n N) (σplus : ℝ) (b : Bool)
    {P2 Exp2 : Type} [Fintype P2] [Fintype Exp2]
    (p2 : P2 → ℝ) (hp2_nn : ∀ a, 0 ≤ p2 a) (hp2_sum : ∑ a, p2 a = 1)
    (wExp2 : P2 → Exp2 → ℝ) (hw_nn : ∀ a x, 0 ≤ wExp2 a x) (hw_sum : ∀ a, ∑ x, wExp2 a x = 1)
    (acc2 : P2 → Exp2 → Bool)
    (hacc2 : ∀ a, 1 / 2 ≤ U11Q.prob (wExp2 a) (fun x => acc2 a x = true))
    (Xi2 : P2 → Exp2 → U11G.ES n N →L[ℝ] U11G.ES n N) (T2 : ℕ)
    (E₀ : U11M8.Euc (d2 n) → Prop) :
    |U11Q.prob (exactCopyWeight2 p2 wExp2 T2)
        (fun c => E₀ (rejCopyFn2 E σplus b acc2 Xi2 T2 c)) -
      U11Q.prob (idealCopyWeight2 p2 wExp2 acc2)
        (fun c => E₀ (idealCopyFn2 E σplus b Xi2 c))| ≤ (1 / 2 : ℝ) ^ T2 := by
  have h := prob_mixture_sub_le (Ω₁ := Fin T2 → Exp2) (Ω₂ := Exp2) p2 hp2_nn hp2_sum
    (fun a => prodWeight T2 (wExp2 a))
    (fun a => U11N3.fiberWeight (wExp2 a) (fun x => acc2 a x = true))
    (fun a xs => E₀ (step2Vec E σplus b
      (rejSample T2 0 (fun t => (Xi2 a (xs t), acc2 a (xs t))))))
    (fun a x => E₀ (step2Vec E σplus b (Xi2 a x)))
    (fun a => rejSample_prob_sub_le T2 (wExp2 a) (hw_nn a) (hw_sum a) (acc2 a) (Xi2 a) 0
      (hacc2 a) (fun Ξ => E₀ (step2Vec E σplus b Ξ)))
  exact h

/-- Step-1 batch closeness `1 / 8` for an abstract sampler of raw copies. -/
lemma step1_dist_le {n N : ℕ} (E : U11M6.Exp n N) {P1 Exp1 Draw1 : Type}
    [Fintype P1] [Fintype Exp1] [Fintype Draw1]
    (p1 : P1 → ℝ) (hp1_nn : ∀ a, 0 ≤ p1 a) (hp1_sum : ∑ a, p1 a = 1)
    (wExp1 : P1 → Exp1 → ℝ) (hw_nn : ∀ a x, 0 ≤ wExp1 a x) (hw_sum : ∀ a, ∑ x, wExp1 a x = 1)
    (acc1 : P1 → Exp1 → Bool)
    (hacc1 : ∀ a, 1 / 2 ≤ U11Q.prob (wExp1 a) (fun x => acc1 a x = true))
    (μ1 : P1 → ℝ) (Xi1 : P1 → Exp1 → U11G.ES n N →L[ℝ] U11G.ES n N) (T1 b1 : ℕ)
    (hb : (b1 : ℝ) * (2 * (1 / 2 : ℝ) ^ T1) ≤ 1 / 32)
    (wDraw : Draw1 → ℝ) (raw : Draw1 → Fin b1 → RawCopy1 P1 Exp1 T1)
    (hsamp : ∀ A' : (Fin b1 → RawCopy1 P1 Exp1 T1) → Prop,
      |U11Q.prob wDraw (fun d => A' (raw d)) -
        U11Q.prob (exactRawWeight1 p1 wExp1 b1 T1) A'| ≤ 1 / 16)
    (A : Set (Fin b1 → U11M8.Euc (d1 n N))) :
    |U11Q.prob wDraw (fun d => (fun j => rejCopyFn1 E μ1 acc1 Xi1 T1 (raw d j)) ∈ A) -
      U11Q.prob (prodWeight b1 (idealCopyWeight1 p1 wExp1 acc1))
        (fun y => (fun j => idealCopyFn1 E μ1 Xi1 (y j)) ∈ A)| ≤ 1 / 8 :=
  batch_dist_le (δ := 2 * (1 / 2 : ℝ) ^ T1)
    (exactCopyWeight1 p1 wExp1 T1) (idealCopyWeight1 p1 wExp1 acc1)
    (exactCopyWeight1_nonneg hp1_nn hw_nn) (exactCopyWeight1_sum hp1_sum hw_sum)
    (idealCopyWeight1_nonneg hp1_nn hw_nn)
    (idealCopyWeight1_sum hp1_sum (fun a => by linarith [hacc1 a]))
    (rejCopyFn1 E μ1 acc1 Xi1 T1) (idealCopyFn1 E μ1 Xi1)
    (fun E₀ => copy1_dist_le E p1 hp1_nn hp1_sum wExp1 hw_nn hw_sum acc1 hacc1 μ1 Xi1 T1 E₀)
    hb wDraw raw hsamp A

/-- Step-2 batch closeness `1 / 8` for an abstract sampler of raw copies. -/
lemma step2_dist_le {n N : ℕ} (E : U11M6.Exp n N) (σplus : ℝ) (b : Bool)
    {P2 Exp2 Draw2 : Type} [Fintype P2] [Fintype Exp2] [Fintype Draw2]
    (p2 : P2 → ℝ) (hp2_nn : ∀ a, 0 ≤ p2 a) (hp2_sum : ∑ a, p2 a = 1)
    (wExp2 : P2 → Exp2 → ℝ) (hw_nn : ∀ a x, 0 ≤ wExp2 a x) (hw_sum : ∀ a, ∑ x, wExp2 a x = 1)
    (acc2 : P2 → Exp2 → Bool)
    (hacc2 : ∀ a, 1 / 2 ≤ U11Q.prob (wExp2 a) (fun x => acc2 a x = true))
    (Xi2 : P2 → Exp2 → U11G.ES n N →L[ℝ] U11G.ES n N) (T2 b2 : ℕ)
    (hb : (b2 : ℝ) * (1 / 2 : ℝ) ^ T2 ≤ 1 / 32)
    (wDraw : Draw2 → ℝ) (raw : Draw2 → Fin b2 → RawCopy2 P2 Exp2 T2)
    (hsamp : ∀ A' : (Fin b2 → RawCopy2 P2 Exp2 T2) → Prop,
      |U11Q.prob wDraw (fun d => A' (raw d)) -
        U11Q.prob (exactRawWeight2 p2 wExp2 b2 T2) A'| ≤ 1 / 16)
    (A : Set (Fin b2 → U11M8.Euc (d2 n))) :
    |U11Q.prob wDraw (fun d => (fun j => rejCopyFn2 E σplus b acc2 Xi2 T2 (raw d j)) ∈ A) -
      U11Q.prob (prodWeight b2 (idealCopyWeight2 p2 wExp2 acc2))
        (fun y => (fun j => idealCopyFn2 E σplus b Xi2 (y j)) ∈ A)| ≤ 1 / 8 :=
  batch_dist_le (δ := (1 / 2 : ℝ) ^ T2)
    (exactCopyWeight2 p2 wExp2 T2) (idealCopyWeight2 p2 wExp2 acc2)
    (exactCopyWeight2_nonneg hp2_nn hw_nn) (exactCopyWeight2_sum hp2_sum hw_sum)
    (idealCopyWeight2_nonneg hp2_nn hw_nn)
    (idealCopyWeight2_sum hp2_sum (fun a => by linarith [hacc2 a]))
    (rejCopyFn2 E σplus b acc2 Xi2 T2) (idealCopyFn2 E σplus b Xi2)
    (fun E₀ => copy2_dist_le E σplus b p2 hp2_nn hp2_sum wExp2 hw_nn hw_sum acc2 hacc2 Xi2 T2 E₀)
    hb wDraw raw hsamp A

/-! ## Proof of `U11N18.NearMoMValid` and `U11N4.I_NearMoM` for `slotBatches` -/

set_option maxHeartbeats 4000000 in
/-- Proves all eight statistical validity conditions (`U11N18.NearMoMValid`) for
`slotBatches hn hN hθ0 sd`: second-moment bounds `v1`, `v2`, unbiased expectations matching
`(Θ, W)` and `GmOfExp`, per-batch statistical distance at most `1 / 16 + 1 / 32 ≤ 1 / 8`, and
batch independence under `wt`. -/
theorem slotBatches_valid {n N : ℕ} {E : U11M6.Exp n N}
    {hD : U11N11.I_DerivF E} {hEGE : U11N11.I_EGE E} {hKG : U11N11.I_KG E}
    {θ0 σplus ε0 : ℝ} (hn : 1 ≤ n) (hN : 2 ≤ N) (hθ0 : 0 < θ0)
    (hJ : ∀ μ ∈ Icc 0 (U11G.hh N), ‖E.Jμ μ‖ ≤ Real.sqrt 2)
    (sd : SlotData E hD hEGE hKG θ0 σplus ε0) :
    U11N18.NearMoMValid (slotBatches hn hN hθ0 sd)
      (U11N11.slotModel_of_experiment E hD hEGE hKG).Θ
      (U11N11.slotModel_of_experiment E hD hEGE hKG).W
      (U11N18.GmOfExp E σplus) := by
  set B := slotBatches hn hN hθ0 sd
  have hh0 : 0 ≤ U11G.hh N := (U11N14.hh_pos_of_two_le hN).le
  have hJ_mu : ∀ b : Bool, ‖E.Jμ (U11N4.NearOrthModel.mu (N := N) b)‖ ≤ Real.sqrt 2 := by
    intro b; cases b
    · exact hJ 0 ⟨le_rfl, hh0⟩
    · exact hJ (U11G.hh N) ⟨hh0, le_rfl⟩
  have hwB12_nn : ∀ p : (Fin (SlotData.mBatches ε0) → sd.Draw1) ×
      (Fin (SlotData.mBatches ε0) → sd.Draw2 false),
      0 ≤ sd.wB1 p.1 * sd.wB2 false p.2 := fun p =>
    mul_nonneg (sd.wB1_nonneg p.1) (sd.wB2_nonneg false p.2)
  have hwB12_sum : ∑ p : (Fin (SlotData.mBatches ε0) → sd.Draw1) ×
      (Fin (SlotData.mBatches ε0) → sd.Draw2 false),
      sd.wB1 p.1 * sd.wB2 false p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sd.wB2_sum false, mul_one]
    exact sd.wB1_sum
  have hwR12_nn : ∀ p : (sd.P1 × sd.Exp1 × sd.Exp1) × (sd.P2 false × sd.Exp2 false),
      0 ≤ sd.wR1 p.1 * sd.wR2 false p.2 := fun p =>
    mul_nonneg (sd.wR1_nonneg p.1) (sd.wR2_nonneg false p.2)
  have hwR12_sum : ∑ p : (sd.P1 × sd.Exp1 × sd.Exp1) × (sd.P2 false × sd.Exp2 false),
      sd.wR1 p.1 * sd.wR2 false p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sd.wR2_sum false, mul_one]
    exact sd.wR1_sum
  -- Marginal peeling identities for refW1/Z1 and refW2/Z2
  have hZ1_mul : ∀ f : sd.P1 × sd.Exp1 × sd.Exp1 → ℝ,
      ∑ ω : sd.Omega, sd.wtAll ω * f ω.2.1.1 = ∑ c, sd.wR1 c * f c := fun f =>
    peelR_mul_A sd.wBatchAll sd.wR1 (sd.wR2 false) (sd.wR2 true) sd.wBatchAll_sum
      (sd.wR2_sum false) (sd.wR2_sum true) f
  have hZ1_smul : ∀ f : sd.P1 × sd.Exp1 × sd.Exp1 → U11M8.Euc (d1 n N),
      ∑ ω : sd.Omega, sd.wtAll ω • f ω.2.1.1 = ∑ c, sd.wR1 c • f c := fun f =>
    peelR_smul_A sd.wBatchAll sd.wR1 (sd.wR2 false) (sd.wR2 true) sd.wBatchAll_sum
      (sd.wR2_sum false) (sd.wR2_sum true) f
  have hZ1_law : U11N3.finLaw B.refW1 B.Z1 =
      U11N3.finLaw sd.wR1 (idealCopyFn1 E sd.μ1 sd.Xi1) := by
    change U11N3.finLaw sd.wtAll (fun ω => idealCopyFn1 E sd.μ1 sd.Xi1 ω.2.1.1) = _
    exact peelR_law_A sd.wBatchAll_nonneg sd.wR1_nonneg (sd.wR2_nonneg false)
      (sd.wR2_nonneg true) sd.wBatchAll_sum (sd.wR2_sum false) (sd.wR2_sum true)
      (idealCopyFn1 E sd.μ1 sd.Xi1)
  have hZ2_mul_false : ∀ f : sd.P2 false × sd.Exp2 false → ℝ,
      ∑ ω : sd.Omega, sd.wtAll ω * f ω.2.1.2 = ∑ c, sd.wR2 false c * f c := fun f =>
    peelR_mul_B sd.wBatchAll sd.wR1 (sd.wR2 false) (sd.wR2 true) sd.wBatchAll_sum
      sd.wR1_sum (sd.wR2_sum true) f
  have hZ2_mul_true : ∀ f : sd.P2 true × sd.Exp2 true → ℝ,
      ∑ ω : sd.Omega, sd.wtAll ω * f ω.2.2 = ∑ c, sd.wR2 true c * f c := fun f =>
    peelR_mul_C sd.wBatchAll sd.wR1 (sd.wR2 false) (sd.wR2 true) sd.wBatchAll_sum
      sd.wR1_sum (sd.wR2_sum false) f
  have hZ2_smul : ∀ b : Bool,
      ∑ ω : sd.Omega, sd.wtAll ω • sd.Z2Of b ω =
        ∑ c, sd.wR2 b c • idealCopyFn2 E σplus b (sd.Xi2 b) c := by
    intro b
    cases b with
    | false =>
      exact peelR_smul_B sd.wBatchAll sd.wR1 (sd.wR2 false) (sd.wR2 true) sd.wBatchAll_sum
        sd.wR1_sum (sd.wR2_sum true) (idealCopyFn2 E σplus false (sd.Xi2 false))
    | true =>
      exact peelR_smul_C sd.wBatchAll sd.wR1 (sd.wR2 false) (sd.wR2 true) sd.wBatchAll_sum
        sd.wR1_sum (sd.wR2_sum false) (idealCopyFn2 E σplus true (sd.Xi2 true))
  have hZ2_law : ∀ b : Bool,
      U11N3.finLaw (B.refW2 b) (B.Z2 b) =
        U11N3.finLaw (sd.wR2 b) (idealCopyFn2 E σplus b (sd.Xi2 b)) := by
    intro b
    cases b with
    | false =>
      change U11N3.finLaw sd.wtAll (fun ω => idealCopyFn2 E σplus false (sd.Xi2 false) ω.2.1.2) = _
      exact peelR_law_B sd.wBatchAll_nonneg sd.wR1_nonneg (sd.wR2_nonneg false)
        (sd.wR2_nonneg true) sd.wBatchAll_sum sd.wR1_sum (sd.wR2_sum true)
        (idealCopyFn2 E σplus false (sd.Xi2 false))
    | true =>
      change U11N3.finLaw sd.wtAll (fun ω => idealCopyFn2 E σplus true (sd.Xi2 true) ω.2.2) = _
      exact peelR_law_C sd.wBatchAll_nonneg sd.wR1_nonneg (sd.wR2_nonneg false)
        (sd.wR2_nonneg true) sd.wBatchAll_sum sd.wR1_sum (sd.wR2_sum false)
        (idealCopyFn2 E σplus true (sd.Xi2 true))
  -- Now prove the eight clauses of NearMoMValid
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Step-1 second-moment bound
    change ∑ ω : sd.Omega, sd.wtAll ω * ‖idealCopyFn1 E sd.μ1 sd.Xi1 ω.2.1.1‖ ^ 2 ≤ v1Of N sd.K0
    rw [hZ1_mul (fun c => ‖idealCopyFn1 E sd.μ1 sd.Xi1 c‖ ^ 2)]
    unfold SlotData.wR1 idealCopyWeight1 idealCopyFn1
    rw [Fintype.sum_prod_type]
    calc ∑ a : sd.P1, ∑ p : sd.Exp1 × sd.Exp1,
            (sd.p1 a *
              (U11N3.fiberWeight (sd.wExp1 a) (fun x => sd.acc1 a x = true) p.1 *
                U11N3.fiberWeight (sd.wExp1 a) (fun x => sd.acc1 a x = true) p.2)) *
              ‖step1Vec E (sd.μ1 a) (sd.Xi1 a p.1) (sd.Xi1 a p.2)‖ ^ 2
        ≤ ∑ a : sd.P1, sd.p1 a * v1Of N sd.K0 := by
          refine Finset.sum_le_sum fun a _ => ?_
          set wC := U11N3.fiberWeight (sd.wExp1 a) (fun x => sd.acc1 a x = true)
          have hwC_nn : ∀ x, 0 ≤ wC x := U11N3.fiberWeight_nonneg (sd.wExp1_nonneg a) _
          have hpt : ∀ p : sd.Exp1 × sd.Exp1,
              (sd.p1 a * (wC p.1 * wC p.2)) *
                ‖step1Vec E (sd.μ1 a) (sd.Xi1 a p.1) (sd.Xi1 a p.2)‖ ^ 2 ≤
              sd.p1 a * (4 * (1 + Real.exp (2 * U11G.hh N))) *
                ((wC p.1 * frobE (sd.Xi1 a p.1) ^ 2) * (wC p.2 * frobE (sd.Xi1 a p.2) ^ 2)) := by
            intro p
            have hle := step1Vec_norm_sq_le E (sd.hμ1 a).2 (hJ (sd.μ1 a) (sd.hμ1 a))
              (sd.Xi1 a p.1) (sd.Xi1 a p.2)
            have hnn : 0 ≤ sd.p1 a * (wC p.1 * wC p.2) :=
              mul_nonneg (sd.p1_nonneg a) (mul_nonneg (hwC_nn p.1) (hwC_nn p.2))
            calc (sd.p1 a * (wC p.1 * wC p.2)) *
                    ‖step1Vec E (sd.μ1 a) (sd.Xi1 a p.1) (sd.Xi1 a p.2)‖ ^ 2
                ≤ (sd.p1 a * (wC p.1 * wC p.2)) *
                    (4 * (1 + Real.exp (2 * U11G.hh N)) *
                      frobE (sd.Xi1 a p.1) ^ 2 * frobE (sd.Xi1 a p.2) ^ 2) :=
                  mul_le_mul_of_nonneg_left hle hnn
              _ = sd.p1 a * (4 * (1 + Real.exp (2 * U11G.hh N))) *
                    ((wC p.1 * frobE (sd.Xi1 a p.1) ^ 2) *
                      (wC p.2 * frobE (sd.Xi1 a p.2) ^ 2)) := by ring
          calc ∑ p : sd.Exp1 × sd.Exp1,
                  (sd.p1 a * (wC p.1 * wC p.2)) *
                    ‖step1Vec E (sd.μ1 a) (sd.Xi1 a p.1) (sd.Xi1 a p.2)‖ ^ 2
              ≤ ∑ p : sd.Exp1 × sd.Exp1,
                  sd.p1 a * (4 * (1 + Real.exp (2 * U11G.hh N))) *
                    ((wC p.1 * frobE (sd.Xi1 a p.1) ^ 2) *
                      (wC p.2 * frobE (sd.Xi1 a p.2) ^ 2)) :=
                Finset.sum_le_sum fun p _ => hpt p
            _ = sd.p1 a * (4 * (1 + Real.exp (2 * U11G.hh N))) *
                  ((∑ x, wC x * frobE (sd.Xi1 a x) ^ 2) *
                    (∑ y, wC y * frobE (sd.Xi1 a y) ^ 2)) := by
                rw [← Finset.mul_sum, Fintype.sum_prod_type]
                congr 1
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum] <;> rfl
            _ ≤ sd.p1 a * (4 * (1 + Real.exp (2 * U11G.hh N))) * (sd.K0 * sd.K0) := by
                have hvar_nn : 0 ≤ ∑ x, wC x * frobE (sd.Xi1 a x) ^ 2 :=
                  Finset.sum_nonneg fun x _ => mul_nonneg (hwC_nn x) (sq_nonneg _)
                have hprod_le : (∑ x, wC x * frobE (sd.Xi1 a x) ^ 2) *
                    (∑ y, wC y * frobE (sd.Xi1 a y) ^ 2) ≤ sd.K0 * sd.K0 :=
                  mul_le_mul (sd.hvar1 a) (sd.hvar1 a) hvar_nn sd.hK0.le
                have hfac_nn : 0 ≤ sd.p1 a * (4 * (1 + Real.exp (2 * U11G.hh N))) :=
                  mul_nonneg (sd.p1_nonneg a) (by positivity)
                exact mul_le_mul_of_nonneg_left hprod_le hfac_nn
            _ = sd.p1 a * v1Of N sd.K0 := by unfold v1Of; ring
      _ = v1Of N sd.K0 := by rw [← Finset.sum_mul, sd.p1_sum, one_mul]
  · -- (2a) Step-1 unbiased expectation for Θ
    change toΘ (∑ ω : sd.Omega, sd.wtAll ω • idealCopyFn1 E sd.μ1 sd.Xi1 ω.2.1.1) =
      1 * (U11N11.slotModel_of_experiment E hD hEGE hKG).Θ
    rw [hZ1_smul, toΘ_sum, one_mul]
    unfold SlotData.wR1 idealCopyWeight1 idealCopyFn1
    simp_rw [toΘ_smul, toΘ_step1Vec]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : sd.P1,
        ∑ p : sd.Exp1 × sd.Exp1,
            (sd.p1 a *
              (U11N3.fiberWeight (sd.wExp1 a) (fun x => sd.acc1 a x = true) p.1 *
                U11N3.fiberWeight (sd.wExp1 a) (fun x => sd.acc1 a x = true) p.2)) *
              (U11G.trE (E.Ei ∘L sd.Xi1 a p.1) * U11G.trE (E.Ei ∘L sd.Xi1 a p.2)) =
          sd.p1 a * (U11N11.slotModel_of_experiment E hD hEGE hKG).t (sd.μ1 a) ^ 2 := by
      intro a
      set wC := U11N3.fiberWeight (sd.wExp1 a) (fun x => sd.acc1 a x = true)
      have htr_avg : ∑ x, wC x * U11G.trE (E.Ei ∘L sd.Xi1 a x) =
          (U11N11.slotModel_of_experiment E hD hEGE hKG).t (sd.μ1 a) := by
        rw [← trE_comp_sum Finset.univ E.Ei wC (sd.Xi1 a), sd.hmean1 a]
        rfl
      rw [Fintype.sum_prod_type]
      have hfac : ∀ x : sd.Exp1,
          ∑ y : sd.Exp1,
              (sd.p1 a * (wC x * wC y)) *
                (U11G.trE (E.Ei ∘L sd.Xi1 a x) * U11G.trE (E.Ei ∘L sd.Xi1 a y)) =
            (sd.p1 a * (wC x * U11G.trE (E.Ei ∘L sd.Xi1 a x))) *
              ∑ y : sd.Exp1, wC y * U11G.trE (E.Ei ∘L sd.Xi1 a y) := fun x => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hfac, htr_avg, ← Finset.sum_mul, ← Finset.mul_sum, htr_avg]
      ring
    simp_rw [hinner]
    exact sd.hΘ_avg
  · -- (2b) Step-1 unbiased expectation for W
    change toW (∑ ω : sd.Omega, sd.wtAll ω • idealCopyFn1 E sd.μ1 sd.Xi1 ω.2.1.1) =
      (1 : ℝ) • (U11N11.slotModel_of_experiment E hD hEGE hKG).W
    rw [hZ1_smul, toW_sum, one_smul ℝ]
    unfold SlotData.wR1 idealCopyWeight1 idealCopyFn1
    simp_rw [toW_smul, toW_step1Vec]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : sd.P1,
        ∑ p : sd.Exp1 × sd.Exp1,
            (sd.p1 a *
              (U11N3.fiberWeight (sd.wExp1 a) (fun x => sd.acc1 a x = true) p.1 *
                U11N3.fiberWeight (sd.wExp1 a) (fun x => sd.acc1 a x = true) p.2)) •
              ((U11G.trE (E.Ei ∘L sd.Xi1 a p.1) * Real.exp (sd.μ1 a)) •
                (ContinuousLinearMap.adjoint (E.Jμ (sd.μ1 a)) ∘L sd.Xi1 a p.2)) =
          sd.p1 a •
            (((U11N11.slotModel_of_experiment E hD hEGE hKG).t (sd.μ1 a) * Real.exp (sd.μ1 a)) •
              (ContinuousLinearMap.adjoint (E.Jμ (sd.μ1 a)) ∘L U11M6.gammaOp E (sd.μ1 a))) := by
      intro a
      set wC := U11N3.fiberWeight (sd.wExp1 a) (fun x => sd.acc1 a x = true)
      have htr_avg : ∑ x, wC x * U11G.trE (E.Ei ∘L sd.Xi1 a x) =
          (U11N11.slotModel_of_experiment E hD hEGE hKG).t (sd.μ1 a) := by
        rw [← trE_comp_sum Finset.univ E.Ei wC (sd.Xi1 a), sd.hmean1 a]
        rfl
      have hW_avg_y :
          ∑ y : sd.Exp1, wC y • (ContinuousLinearMap.adjoint (E.Jμ (sd.μ1 a)) ∘L sd.Xi1 a y) =
            ContinuousLinearMap.adjoint (E.Jμ (sd.μ1 a)) ∘L U11M6.gammaOp E (sd.μ1 a) := by
        rw [← adjoint_comp_sum Finset.univ (E.Jμ (sd.μ1 a)) wC (sd.Xi1 a), sd.hmean1 a]
      rw [Fintype.sum_prod_type]
      have hfac : ∀ x : sd.Exp1,
          ∑ y : sd.Exp1,
              (sd.p1 a * (wC x * wC y)) •
                ((U11G.trE (E.Ei ∘L sd.Xi1 a x) * Real.exp (sd.μ1 a)) •
                  (ContinuousLinearMap.adjoint (E.Jμ (sd.μ1 a)) ∘L sd.Xi1 a y)) =
            (sd.p1 a * (wC x * U11G.trE (E.Ei ∘L sd.Xi1 a x)) * Real.exp (sd.μ1 a)) •
              ∑ y : sd.Exp1,
                wC y • (ContinuousLinearMap.adjoint (E.Jμ (sd.μ1 a)) ∘L sd.Xi1 a y) := fun x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [smul_smul, smul_smul]
        congr 1
        ring
      simp_rw [hfac, hW_avg_y]
      rw [← Finset.sum_smul]
      have hcoef :
          ∑ x : sd.Exp1, sd.p1 a * (wC x * U11G.trE (E.Ei ∘L sd.Xi1 a x)) * Real.exp (sd.μ1 a) =
            sd.p1 a * ((U11N11.slotModel_of_experiment E hD hEGE hKG).t (sd.μ1 a) *
              Real.exp (sd.μ1 a)) := by
        have hpull : ∀ x : sd.Exp1,
            sd.p1 a * (wC x * U11G.trE (E.Ei ∘L sd.Xi1 a x)) * Real.exp (sd.μ1 a) =
              (sd.p1 a * Real.exp (sd.μ1 a)) * (wC x * U11G.trE (E.Ei ∘L sd.Xi1 a x)) :=
          fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum, htr_avg]
        ring
      rw [hcoef, smul_smul]
    simp_rw [hinner]
    exact sd.hW_avg
  · -- (3) Step-1 per-batch statistical distance ≤ 1 / 8
    intro k A hA
    simp_rw [hZ1_law]
    change |(U11N3.finLaw (sd.wDraw1 k) (sd.batch1Map k)).real A -
      (Measure.pi fun _ : Fin sd.b1 =>
        U11N3.finLaw sd.wR1 (idealCopyFn1 E sd.μ1 sd.Xi1)).real A| ≤ 1 / 8
    have hpi_ideal :
        (Measure.pi fun _ : Fin sd.b1 => U11N3.finLaw sd.wR1 (idealCopyFn1 E sd.μ1 sd.Xi1)) =
          U11N3.finLaw (prodWeight sd.b1 sd.wR1)
            (fun y j => idealCopyFn1 E sd.μ1 sd.Xi1 (y j)) :=
      (U11N3.finLaw_pi_of_prod (Equiv.refl _) (prodWeight sd.b1 sd.wR1) (fun _ => sd.wR1)
        (fun _ => sd.wR1_nonneg) (fun _ => sd.wR1_sum) (fun _ => rfl)
        (fun y j => idealCopyFn1 E sd.μ1 sd.Xi1 (y j)) (fun _ => idealCopyFn1 E sd.μ1 sd.Xi1)
        (fun _ _ => rfl)).symm
    have e1 : (U11N3.finLaw (sd.wDraw1 k) (sd.batch1Map k)).real A =
        U11Q.prob (sd.wDraw1 k) (fun d => sd.batch1Map k d ∈ A) :=
      U11N3.finLaw_real_apply (sd.wDraw1_nonneg k) (sd.batch1Map k) hA
    have e2 : (U11N3.finLaw (prodWeight sd.b1 sd.wR1)
          (fun y j => idealCopyFn1 E sd.μ1 sd.Xi1 (y j))).real A =
        U11Q.prob (prodWeight sd.b1 sd.wR1)
          (fun y => (fun j => idealCopyFn1 E sd.μ1 sd.Xi1 (y j)) ∈ A) :=
      U11N3.finLaw_real_apply (prodWeight_nonneg sd.b1 sd.wR1_nonneg) _ hA
    rw [hpi_ideal, e1, e2]
    have hb : (sd.b1 : ℝ) * (2 * (1 / 2 : ℝ) ^ sd.T1) ≤ 1 / 32 := by
      have hb1_pos : 0 < sd.b1 :=
        U11N3.momBatchSize_pos (v1Of_pos sd.hK0) (ε1Of_pos hn hθ0)
      have hrej := mul_half_pow_rejTrials_le (N0 := 2 * sd.b1) (by omega)
      have hcast : (sd.b1 : ℝ) * (2 * (1 / 2 : ℝ) ^ sd.T1) =
          ((2 * sd.b1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ rejTrials (2 * sd.b1) := by
        show (sd.b1 : ℝ) * (2 * (1 / 2 : ℝ) ^ rejTrials (2 * sd.b1)) = _
        push_cast
        ring
      rw [hcast]
      exact hrej
    exact step1_dist_le E sd.p1 sd.p1_nonneg sd.p1_sum sd.wExp1 sd.wExp1_nonneg sd.wExp1_sum
      sd.acc1 sd.hacc1 sd.μ1 sd.Xi1 sd.T1 sd.b1 hb (sd.wDraw1 k) (sd.rawBatch1 k)
      (sd.hsampler1 k) A
  · -- (4) Step-1 batch independence under B.wt
    change U11N3.finLaw sd.wtAll (fun ω k => sd.batch1Map k (ω.1.1.1 k)) =
      Measure.pi (fun k => U11N3.finLaw (sd.wDraw1 k) (sd.batch1Map k))
    exact (peelL_law_X sd.wB1_nonneg (sd.wB2_nonneg false) (sd.wB2_nonneg true)
        sd.wRefAll_nonneg (sd.wB2_sum false) (sd.wB2_sum true) sd.wRefAll_sum
        (fun f k => sd.batch1Map k (f k))).trans
      (U11N3.finLaw_pi_of_prod (Equiv.refl _) sd.wB1 sd.wDraw1
        sd.wDraw1_nonneg sd.wDraw1_sum (fun _ => rfl)
        (fun f k => sd.batch1Map k (f k)) sd.batch1Map (fun _ _ => rfl))
  · -- (5) Step-2 second-moment bound
    intro b
    have hpeel :
        ∑ ω : sd.Omega, sd.wtAll ω * ‖sd.Z2Of b ω‖ ^ 2 =
          ∑ c, sd.wR2 b c * ‖idealCopyFn2 E σplus b (sd.Xi2 b) c‖ ^ 2 := by
      cases b
      · exact hZ2_mul_false (fun c => ‖idealCopyFn2 E σplus false (sd.Xi2 false) c‖ ^ 2)
      · exact hZ2_mul_true (fun c => ‖idealCopyFn2 E σplus true (sd.Xi2 true) c‖ ^ 2)
    change ∑ ω : sd.Omega, sd.wtAll ω * ‖sd.Z2Of b ω‖ ^ 2 ≤ v2Of E σplus sd.K0
    rw [hpeel]
    unfold SlotData.wR2 idealCopyWeight2 idealCopyFn2
    rw [Fintype.sum_prod_type]
    calc ∑ a : sd.P2 b, ∑ x : sd.Exp2 b,
            (sd.p2 b a * U11N3.fiberWeight (sd.wExp2 b a) (fun x => sd.acc2 b a x = true) x) *
              ‖step2Vec E σplus b (sd.Xi2 b a x)‖ ^ 2
        ≤ ∑ a : sd.P2 b, sd.p2 b a * (2 * U11N18.hLam E σplus ^ 2 * sd.K0) := by
          refine Finset.sum_le_sum fun a _ => ?_
          set wC := U11N3.fiberWeight (sd.wExp2 b a) (fun x => sd.acc2 b a x = true)
          have hwC_nn : ∀ x, 0 ≤ wC x := U11N3.fiberWeight_nonneg (sd.wExp2_nonneg b a) _
          calc ∑ x : sd.Exp2 b, (sd.p2 b a * wC x) * ‖step2Vec E σplus b (sd.Xi2 b a x)‖ ^ 2
              ≤ ∑ x : sd.Exp2 b,
                  (sd.p2 b a * (2 * U11N18.hLam E σplus ^ 2)) *
                    (wC x * frobE (sd.Xi2 b a x) ^ 2) := by
                refine Finset.sum_le_sum fun x _ => ?_
                have hle := step2Vec_norm_sq_le E σplus b (hJ_mu b) (sd.Xi2 b a x)
                have hnn : 0 ≤ sd.p2 b a * wC x := mul_nonneg (sd.p2_nonneg b a) (hwC_nn x)
                calc (sd.p2 b a * wC x) * ‖step2Vec E σplus b (sd.Xi2 b a x)‖ ^ 2
                    ≤ (sd.p2 b a * wC x) *
                        (2 * U11N18.hLam E σplus ^ 2 * frobE (sd.Xi2 b a x) ^ 2) :=
                      mul_le_mul_of_nonneg_left hle hnn
                  _ = (sd.p2 b a * (2 * U11N18.hLam E σplus ^ 2)) *
                        (wC x * frobE (sd.Xi2 b a x) ^ 2) := by ring
            _ = (sd.p2 b a * (2 * U11N18.hLam E σplus ^ 2)) *
                  ∑ x : sd.Exp2 b, wC x * frobE (sd.Xi2 b a x) ^ 2 := (Finset.mul_sum ..).symm
            _ ≤ (sd.p2 b a * (2 * U11N18.hLam E σplus ^ 2)) * sd.K0 :=
                mul_le_mul_of_nonneg_left (sd.hvar2 b a)
                  (mul_nonneg (sd.p2_nonneg b a) (by positivity))
            _ = sd.p2 b a * (2 * U11N18.hLam E σplus ^ 2 * sd.K0) := by ring
      _ = 2 * U11N18.hLam E σplus ^ 2 * sd.K0 := by rw [← Finset.sum_mul, sd.p2_sum b, one_mul]
      _ ≤ v2Of E σplus sd.K0 := two_mul_hLam_sq_mul_le_v2Of E σplus sd.hK0.le
  · -- (6) Step-2 unbiased expectation for Gm b
    intro b
    change toG (∑ ω : sd.Omega, sd.wtAll ω • sd.Z2Of b ω) = (1 : ℝ) • U11N18.GmOfExp E σplus b
    rw [hZ2_smul b, toG_sum, one_smul]
    unfold SlotData.wR2 idealCopyWeight2 idealCopyFn2
    simp_rw [toG_smul, toG_step2Vec]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : sd.P2 b,
        ∑ x : sd.Exp2 b,
            (sd.p2 b a * U11N3.fiberWeight (sd.wExp2 b a) (fun x => sd.acc2 b a x = true) x) •
              (U11N18.hLam E σplus •
                matOfOp (E.Jμ (U11N4.NearOrthModel.mu (N := N) b)) (sd.Xi2 b a x)) =
          sd.p2 b a •
            (U11N18.hLam E σplus •
              U11N18.matLam E (U11N4.NearOrthModel.mu (N := N) b) (sd.l2 b a)) := by
      intro a
      set wC := U11N3.fiberWeight (sd.wExp2 b a) (fun x => sd.acc2 b a x = true)
      have hpull : ∀ x : sd.Exp2 b,
          (sd.p2 b a * wC x) •
              (U11N18.hLam E σplus •
                matOfOp (E.Jμ (U11N4.NearOrthModel.mu (N := N) b)) (sd.Xi2 b a x)) =
            (sd.p2 b a * U11N18.hLam E σplus) •
              matOfOp (E.Jμ (U11N4.NearOrthModel.mu (N := N) b)) (wC x • sd.Xi2 b a x) := fun x => by
        rw [matOfOp_smul, smul_smul, smul_smul]
        congr 1
        ring
      simp_rw [hpull]
      rw [← Finset.smul_sum, ← matOfOp_sum, sd.hmean2 b a, matOfOp_gammaLam, smul_smul]
    simp_rw [hinner]
    exact sd.hGm_avg b
  · -- (7) Step-2 per-batch statistical distance ≤ 1 / 8
    intro b k A hA
    simp_rw [hZ2_law b]
    change |(U11N3.finLaw (sd.wDraw2 b k) (sd.batch2Map b k)).real A -
      (Measure.pi fun _ : Fin sd.b2 =>
        U11N3.finLaw (sd.wR2 b) (idealCopyFn2 E σplus b (sd.Xi2 b))).real A| ≤ 1 / 8
    have hpi_ideal :
        (Measure.pi fun _ : Fin sd.b2 =>
            U11N3.finLaw (sd.wR2 b) (idealCopyFn2 E σplus b (sd.Xi2 b))) =
          U11N3.finLaw (prodWeight sd.b2 (sd.wR2 b))
            (fun y j => idealCopyFn2 E σplus b (sd.Xi2 b) (y j)) :=
      (U11N3.finLaw_pi_of_prod (Equiv.refl _) (prodWeight sd.b2 (sd.wR2 b)) (fun _ => sd.wR2 b)
        (fun _ => sd.wR2_nonneg b) (fun _ => sd.wR2_sum b) (fun _ => rfl)
        (fun y j => idealCopyFn2 E σplus b (sd.Xi2 b) (y j))
        (fun _ => idealCopyFn2 E σplus b (sd.Xi2 b)) (fun _ _ => rfl)).symm
    have e1 : (U11N3.finLaw (sd.wDraw2 b k) (sd.batch2Map b k)).real A =
        U11Q.prob (sd.wDraw2 b k) (fun d => sd.batch2Map b k d ∈ A) :=
      U11N3.finLaw_real_apply (sd.wDraw2_nonneg b k) (sd.batch2Map b k) hA
    have e2 : (U11N3.finLaw (prodWeight sd.b2 (sd.wR2 b))
          (fun y j => idealCopyFn2 E σplus b (sd.Xi2 b) (y j))).real A =
        U11Q.prob (prodWeight sd.b2 (sd.wR2 b))
          (fun y => (fun j => idealCopyFn2 E σplus b (sd.Xi2 b) (y j)) ∈ A) :=
      U11N3.finLaw_real_apply (prodWeight_nonneg sd.b2 (sd.wR2_nonneg b)) _ hA
    rw [hpi_ideal, e1, e2]
    have hb : (sd.b2 : ℝ) * (1 / 2 : ℝ) ^ sd.T2 ≤ 1 / 32 := by
      have hb2_pos : 0 < sd.b2 :=
        U11N3.momBatchSize_pos (v2Of_pos E σplus sd.hK0) (ε2Of_pos hn hN hθ0)
      exact mul_half_pow_rejTrials_le (N0 := sd.b2) (by omega)
    exact step2_dist_le E σplus b (sd.p2 b) (sd.p2_nonneg b) (sd.p2_sum b) (sd.wExp2 b)
      (sd.wExp2_nonneg b) (sd.wExp2_sum b) (sd.acc2 b) (sd.hacc2 b) (sd.Xi2 b) sd.T2 sd.b2 hb
      (sd.wDraw2 b k) (sd.rawBatch2 b k) (sd.hsampler2 b k) A
  · -- (8) Step-2 batch independence under B.wt
    intro b
    cases b with
    | false =>
      change U11N3.finLaw sd.wtAll (fun ω k => sd.batch2Map false k (ω.1.1.2 k)) =
        Measure.pi (fun k => U11N3.finLaw (sd.wDraw2 false k) (sd.batch2Map false k))
      exact (peelL_law_Y sd.wB1_nonneg (sd.wB2_nonneg false) (sd.wB2_nonneg true)
          sd.wRefAll_nonneg sd.wB1_sum (sd.wB2_sum true) sd.wRefAll_sum
          (fun f k => sd.batch2Map false k (f k))).trans
        (U11N3.finLaw_pi_of_prod (Equiv.refl _) (sd.wB2 false) (sd.wDraw2 false)
          (sd.wDraw2_nonneg false) (sd.wDraw2_sum false) (fun _ => rfl)
          (fun f k => sd.batch2Map false k (f k)) (sd.batch2Map false) (fun _ _ => rfl))
    | true =>
      change U11N3.finLaw sd.wtAll (fun ω k => sd.batch2Map true k (ω.1.2 k)) =
        Measure.pi (fun k => U11N3.finLaw (sd.wDraw2 true k) (sd.batch2Map true k))
      exact (peelL_law_Z sd.wB1_nonneg (sd.wB2_nonneg false) (sd.wB2_nonneg true)
          sd.wRefAll_nonneg sd.wB1_sum (sd.wB2_sum false) sd.wRefAll_sum
          (fun f k => sd.batch2Map true k (f k))).trans
        (U11N3.finLaw_pi_of_prod (Equiv.refl _) (sd.wB2 true) (sd.wDraw2 true)
          (sd.wDraw2_nonneg true) (sd.wDraw2_sum true) (fun _ => rfl)
          (fun f k => sd.batch2Map true k (f k)) (sd.batch2Map true) (fun _ _ => rfl))

/-- Derives `U11N4.I_NearMoM` for `U11N18.nearOrthModelOf ... (slotBatches hn hN hθ0 sd)` from
`slotBatches_valid` and `U11N18.nearMoM_of_lemma215`. -/
theorem slotBatches_nearMoM {n N : ℕ} {E : U11M6.Exp n N}
    {hD : U11N11.I_DerivF E} {hEGE : U11N11.I_EGE E} {hKG : U11N11.I_KG E}
    {θ0 σplus ε0 : ℝ} (hn : 1 ≤ n) (hN : 2 ≤ N)
    (hθ0 : 0 < θ0) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1 / 4)
    (hJ : ∀ μ ∈ Icc 0 (U11G.hh N), ‖E.Jμ μ‖ ≤ Real.sqrt 2)
    (sd : SlotData E hD hEGE hKG θ0 σplus ε0) :
    U11N4.I_NearMoM
      (U11N18.nearOrthModelOf E hD hEGE hKG θ0 σplus ε0 (slotBatches hn hN hθ0 sd)).wt
      (U11N18.nearOrthModelOf E hD hEGE hKG θ0 σplus ε0 (slotBatches hn hN hθ0 sd)).Good
      ε0 :=
  U11N18.nearMoM_of_lemma215 hN E hD hEGE hKG hθ0 hε0 hε1
    (slotBatches hn hN hθ0 sd) (slotBatches_valid hn hN hθ0 hJ sd)

/-! ## Helper constructors: exact-sampler `SlotData` and fallback `trivialNearBatches` -/

/-- Builds a `SlotData` witness when the sampler draws exact i.i.d. raw batches (`SD = 0 ≤ 1/16`). -/
def exactSlotData {n N : ℕ} (E : U11M6.Exp n N)
    (hD : U11N11.I_DerivF E) (hEGE : U11N11.I_EGE E) (hKG : U11N11.I_KG E)
    (θ0 σplus ε0 : ℝ)
    (K0 : ℝ) (hK0 : 0 < K0)
    (P1 : Type) [Fintype P1] (p1 : P1 → ℝ) (p1_nonneg : ∀ a, 0 ≤ p1 a) (p1_sum : ∑ a, p1 a = 1)
    (μ1 : P1 → ℝ) (hμ1 : ∀ a, μ1 a ∈ Icc 0 (U11G.hh N))
    (hΘ_avg :
      ∑ a, p1 a * (U11N11.slotModel_of_experiment E hD hEGE hKG).t (μ1 a) ^ 2 =
        (U11N11.slotModel_of_experiment E hD hEGE hKG).Θ)
    (hW_avg :
      ∑ a, p1 a •
          (((U11N11.slotModel_of_experiment E hD hEGE hKG).t (μ1 a) * Real.exp (μ1 a)) •
            (ContinuousLinearMap.adjoint (E.Jμ (μ1 a)) ∘L U11M6.gammaOp E (μ1 a))) =
        (U11N11.slotModel_of_experiment E hD hEGE hKG).W)
    (Exp1 : Type) [Fintype Exp1] (wExp1 : P1 → Exp1 → ℝ)
    (wExp1_nonneg : ∀ a x, 0 ≤ wExp1 a x) (wExp1_sum : ∀ a, ∑ x, wExp1 a x = 1)
    (acc1 : P1 → Exp1 → Bool) (Xi1 : P1 → Exp1 → U11G.ES n N →L[ℝ] U11G.ES n N)
    (hacc1 : ∀ a, 1 / 2 ≤ U11Q.prob (wExp1 a) (fun x => acc1 a x = true))
    (hmean1 : ∀ a,
      ∑ x, U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) x • Xi1 a x =
        U11M6.gammaOp E (μ1 a))
    (hvar1 : ∀ a,
      ∑ x, U11N3.fiberWeight (wExp1 a) (fun x => acc1 a x = true) x * frobE (Xi1 a x) ^ 2 ≤ K0)
    (P2 : Bool → Type) [∀ b, Fintype (P2 b)] (p2 : ∀ b, P2 b → ℝ)
    (p2_nonneg : ∀ b a, 0 ≤ p2 b a) (p2_sum : ∀ b, ∑ a, p2 b a = 1)
    (l2 : ∀ b, P2 b → ℝ)
    (hGm_avg : ∀ b,
      ∑ a, p2 b a •
          (U11N18.hLam E σplus •
            U11N18.matLam E (U11N4.NearOrthModel.mu (N := N) b) (l2 b a)) =
        U11N18.GmOfExp E σplus b)
    (Exp2 : Bool → Type) [∀ b, Fintype (Exp2 b)] (wExp2 : ∀ b, P2 b → Exp2 b → ℝ)
    (wExp2_nonneg : ∀ b a x, 0 ≤ wExp2 b a x) (wExp2_sum : ∀ b a, ∑ x, wExp2 b a x = 1)
    (acc2 : ∀ b, P2 b → Exp2 b → Bool)
    (Xi2 : ∀ b, P2 b → Exp2 b → U11G.ES n N →L[ℝ] U11G.ES n N)
    (hacc2 : ∀ b a, 1 / 2 ≤ U11Q.prob (wExp2 b a) (fun x => acc2 b a x = true))
    (hmean2 : ∀ b a,
      ∑ x, U11N3.fiberWeight (wExp2 b a) (fun x => acc2 b a x = true) x • Xi2 b a x =
        U11N18.gammaLam E (U11N4.NearOrthModel.mu (N := N) b) (l2 b a))
    (hvar2 : ∀ b a,
      ∑ x, U11N3.fiberWeight (wExp2 b a) (fun x => acc2 b a x = true) x *
        frobE (Xi2 b a x) ^ 2 ≤ K0) :
    SlotData E hD hEGE hKG θ0 σplus ε0 where
  K0 := K0
  hK0 := hK0
  P1 := P1
  p1 := p1
  p1_nonneg := p1_nonneg
  p1_sum := p1_sum
  μ1 := μ1
  hμ1 := hμ1
  hΘ_avg := hΘ_avg
  hW_avg := hW_avg
  Exp1 := Exp1
  wExp1 := wExp1
  wExp1_nonneg := wExp1_nonneg
  wExp1_sum := wExp1_sum
  acc1 := acc1
  Xi1 := Xi1
  hacc1 := hacc1
  hmean1 := hmean1
  hvar1 := hvar1
  Draw1 := Fin (U11M8.momBatchSize (v1Of N K0) (ε1Of n θ0)) →
    RawCopy1 P1 Exp1 (rejTrials (2 * U11M8.momBatchSize (v1Of N K0) (ε1Of n θ0)))
  wDraw1 := fun _ => exactRawWeight1 p1 wExp1
    (U11M8.momBatchSize (v1Of N K0) (ε1Of n θ0))
    (rejTrials (2 * U11M8.momBatchSize (v1Of N K0) (ε1Of n θ0)))
  wDraw1_nonneg := fun _ =>
    prodWeight_nonneg _ (exactCopyWeight1_nonneg p1_nonneg wExp1_nonneg)
  wDraw1_sum := fun _ =>
    prodWeight_sum _ (exactCopyWeight1_sum p1_sum wExp1_sum)
  rawBatch1 := fun _ d => d
  hsampler1 := fun _ _ => by rw [sub_self, abs_zero]; norm_num
  P2 := P2
  p2 := p2
  p2_nonneg := p2_nonneg
  p2_sum := p2_sum
  l2 := l2
  hGm_avg := hGm_avg
  Exp2 := Exp2
  wExp2 := wExp2
  wExp2_nonneg := wExp2_nonneg
  wExp2_sum := wExp2_sum
  acc2 := acc2
  Xi2 := Xi2
  hacc2 := hacc2
  hmean2 := hmean2
  hvar2 := hvar2
  Draw2 := fun b => Fin (U11M8.momBatchSize (v2Of E σplus K0) (ε2Of n N θ0)) →
    RawCopy2 (P2 b) (Exp2 b) (rejTrials (U11M8.momBatchSize (v2Of E σplus K0) (ε2Of n N θ0)))
  wDraw2 := fun b _ => exactRawWeight2 (p2 b) (wExp2 b)
    (U11M8.momBatchSize (v2Of E σplus K0) (ε2Of n N θ0))
    (rejTrials (U11M8.momBatchSize (v2Of E σplus K0) (ε2Of n N θ0)))
  wDraw2_nonneg := fun b _ =>
    prodWeight_nonneg _ (exactCopyWeight2_nonneg (p2_nonneg b) (wExp2_nonneg b))
  wDraw2_sum := fun b _ =>
    prodWeight_sum _ (exactCopyWeight2_sum (p2_sum b) (wExp2_sum b))
  rawBatch2 := fun _ _ d => d
  hsampler2 := fun _ _ _ => by rw [sub_self, abs_zero]; norm_num

/-- Trivial fallback `U11N18.NearMoMBatches` on `Ω = Unit` for arbitrary `n ≥ 1`, `N ≥ 2`,
`θ0 > 0`, and `ε0`, used outside the active stage/norm domain `i < F.I ∧ tn u ≤ 1`. -/
def trivialNearBatches {n N : ℕ} {θ0 ε0 : ℝ} (hn : 1 ≤ n) (hN : 2 ≤ N) (hθ0 : 0 < θ0) :
    U11N18.NearMoMBatches n N θ0 (U11N18.varpiOf N θ0) ε0 where
  Ω := Unit
  fin := inferInstance
  wt := fun _ => 1
  wt_nonneg := fun _ => zero_le_one
  wt_sum := by simp
  d1 := d1 n N
  v1 := 1
  ε1 := ε1Of n θ0
  scale1 := 1
  hv1 := one_pos
  hε1 := ε1Of_pos hn hθ0
  scale1_pos := one_pos
  hε1_bd := three_mul_ε1Of_le
  toΘ := toΘ
  toW := toW
  toΘ_lip := toΘ_lip
  toW_lip := toW_lip
  refW1 := fun _ => 1
  refW1_nonneg := fun _ => zero_le_one
  refW1_sum := by simp
  Z1 := fun _ => 0
  batches1 := fun _ _ _ => 0
  batchLaw1 := fun _ => Measure.dirac (fun _ => 0)
  batchLaw1_prob := fun _ => inferInstance
  d2 := d2 n
  v2 := 1
  ε2 := ε2Of n N θ0
  scale2 := 1
  hv2 := one_pos
  hε2 := ε2Of_pos hn hN hθ0
  scale2_pos := one_pos
  hε2_bd := three_mul_ε2Of_le
  toG := toG
  toG_lip := toG_lip
  refW2 := fun _ _ => 1
  refW2_nonneg := fun _ _ => zero_le_one
  refW2_sum := fun _ => by simp
  Z2 := fun _ _ => 0
  batches2 := fun _ _ _ _ => 0
  batchLaw2 := fun _ _ => Measure.dirac (fun _ => 0)
  batchLaw2_prob := fun _ _ => inferInstance

end U11N23

end
