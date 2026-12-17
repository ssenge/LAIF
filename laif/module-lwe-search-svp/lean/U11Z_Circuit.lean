import MlweM

/-!
# The test on coefficient samples

For N = 2M the power basis identifies O/qO with N residues. Products use
x^N = −1. Torus coordinates have representatives in [0,1).
The solver receives the indices of the dyadic cells and an independent
uniform seed representing the distribution of its measured output.

Primitive costs are a dyadic cell read, a solver invocation with advice,
a scaled module inner product, a cosine of a scaled coefficient difference,
an average of N values and a final average with threshold comparison.
The last two stages use exact real arithmetic.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory MlweA MlweM

namespace U11Z

abbrev Key (M k q : ℕ) := Fin k → Fin (2 * M) → ZMod q
abbrev Coeff (M : ℕ) := Fin (2 * M) → ℝ
abbrev Sample (M k q : ℕ) := Key M k q × Coeff M
abbrev Cells (M k q : ℕ) := Key M k q × (Fin (2 * M) → ℤ)

variable {M k q m n : ℕ}

/-- The c-th coefficient of the module inner product in the power basis. -/
def dotCoeff (a s : Key M k q) (c : Fin (2 * M)) : ZMod q :=
  ∑ t : Fin k, ∑ i : Fin (2 * M), ∑ j : Fin (2 * M),
    if i.val + j.val = c.val then a t i * s t j
    else if i.val + j.val = c.val + 2 * M then -(a t i * s t j) else 0

def phase (a s : Key M k q) (c : Fin (2 * M)) : ℝ :=
  ((dotCoeff a s c).val : ℝ) / q

/-- A sample with error e and secret s. -/
def sample (a s : Key M k q) (e : Coeff M) : Sample M k q :=
  (a, fun c => Int.fract (phase a s c + e c))

def uniformSample (a : Key M k q) (u : Coeff M) : Sample M k q :=
  (a, fun c => Int.fract (u c))

def readCells (p : ℕ) (x : Sample M k q) : Cells M k q :=
  (x.1, fun c => ⌊(2 : ℝ) ^ p * x.2 c⌋)

/-- The output of W depends only on the m observed cells, public rows and seed. -/
structure Solver (M k q m : ℕ) where
  digits : ℕ
  run : ((Fin m → Cells M k q) × ℝ) → Key M k q
  meas : Measurable run

def guess (W : Solver M k q m) (x : Fin m → Sample M k q) (u : ℝ) : Key M k q :=
  W.run (fun i => readCells W.digits (x i), u)

/-- The residual statistic evaluated on the last n samples. -/
def statistic (α : ℝ) (g : Key M k q) (y : Fin n → Sample M k q) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, cosAvg (lOf α) (fun c => (y i).2 c - phase (y i).1 g c)

/-- The two blocks of the input have lengths m and m'' respectively. -/
def TW (W : Solver M k q m) (α δ : ℝ) (x : Fin m → Sample M k q) (u : ℝ)
    (y : Fin (mpp δ) → Sample M k q) : Prop :=
  kappa0 α / 2 ≤ statistic α (guess W x u) y

structure Costs where
  cell : ℕ
  solver : ℕ
  innerProduct : ℕ
  cosine : ℕ
  average : ℕ
  compareMean : ℕ

def testCost (C : Costs) (M m : ℕ) (δ : ℝ) : ℕ :=
  (∑ _i : Fin m, ∑ _c : Fin (2 * M), C.cell) + C.solver +
    (∑ _i : Fin (mpp δ), (C.innerProduct + (∑ _c : Fin (2 * M), C.cosine) + C.average)) +
    C.compareMean

theorem testCost_eq (C : Costs) (M m : ℕ) (δ : ℝ) :
    testCost C M m δ = m * (2 * M * C.cell) + C.solver +
      mpp δ * (C.innerProduct + 2 * M * C.cosine + C.average) + C.compareMean := by
  simp [testCost]

/-- An integral frequency makes a change of representative invisible. -/
theorem cos_fract_sub (l : ℕ) (x b : ℝ) :
    cos (2 * π * l * (Int.fract x - b)) = cos (2 * π * l * (x - b)) := by
  rw [show 2 * π * l * (Int.fract x - b) =
    2 * π * l * (x - b) - (((l : ℤ) * ⌊x⌋ : ℤ) : ℝ) * (2 * π) by
      unfold Int.fract
      push_cast
      ring]
  exact Real.cos_sub_int_mul_two_pi _ _

/-- The shift is a lift of the difference of the two predicted torus points. -/
def shift (s g a : Key M k q) (c : Fin (2 * M)) : ℝ :=
  phase a s c - phase a g c

theorem statistic_sample (α : ℝ) (s g : Key M k q) (a : Fin n → Key M k q)
    (e : Fin n → Coeff M) :
    statistic α g (fun i => sample (a i) s (e i)) =
      (1 / (n : ℝ)) * ∑ i, cosAvg (lOf α) (fun c => shift s g (a i) c + e i c) := by
  unfold statistic cosAvg
  refine congrArg (fun t : ℝ => 1 / (n : ℝ) * t) (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (fun t : ℝ => 1 / ((2 * M : ℕ) : ℝ) * t) (Finset.sum_congr rfl fun c _ => ?_)
  simp only [sample, cos_fract_sub, shift]
  rw [add_sub_right_comm]

theorem statistic_uniform (α : ℝ) (g : Key M k q) (a : Fin n → Key M k q)
    (u : Fin n → Coeff M) :
    statistic α g (fun i => uniformSample (a i) (u i)) =
      (1 / (n : ℝ)) * ∑ i, cosAvg (lOf α) (fun c => -phase (a i) g c + u i c) := by
  unfold statistic cosAvg
  refine congrArg (fun t : ℝ => 1 / (n : ℝ) * t) (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (fun t : ℝ => 1 / ((2 * M : ℕ) : ℝ) * t) (Finset.sum_congr rfl fun c _ => ?_)
  simp only [uniformSample, cos_fract_sub]
  rw [sub_eq_add_neg, add_comm (u i c)]

variable [NeZero q]

/-- Uniform measure on the full module, for secrets and public rows. -/
def keyLaw (M k q : ℕ) [NeZero q] : Measure (Key M k q) :=
  Measure.uniformOfFinset Finset.univ

instance keyLaw_prob (M k q : ℕ) [NeZero q] : IsProbabilityMeasure (keyLaw M k q) := by
  constructor
  have hc : (Fintype.card (Key M k q) : ENNReal) ≠ 0 := by positivity
  simpa [keyLaw, Measure.uniformOfFinset_apply] using ENNReal.div_self hc (by simp)

abbrev Draw (M k q : ℕ) := Key M k q × Zs M
abbrev Start (M k q m : ℕ) := Key M k q × ((Fin m → Draw M k q) × ℝ)

def rows (M k q n : ℕ) [NeZero q] : Measure (Fin n → Draw M k q) :=
  Measure.pi fun _ => (keyLaw M k q).prod (stdGaussian (Zs M))

instance rows_prob (M k q n : ℕ) [NeZero q] : IsProbabilityMeasure (rows M k q n) := by
  unfold rows
  infer_instance

def startLaw (m : ℕ) (μ : Measure (Key M k q)) : Measure (Start M k q m) :=
  μ.prod ((rows M k q m).prod unifI)

instance startLaw_prob (m : ℕ) (μ : Measure (Key M k q)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (startLaw m μ) := by
  unfold startLaw
  infer_instance

/-- Independent slot Gaussians of rates r, expressed in coefficient coordinates. -/
def block (r : Fin M → ℝ) (s : Key M k q) (z : Fin n → Draw M k q) :
    Fin n → Sample M k q :=
  fun i => sample (z i).1 s (fun c => ecoef M r (z i).2 c)

def output (W : Solver M k q m) (r : Fin M → ℝ) (w : Start M k q m) : Key M k q :=
  guess W (block r w.1 w.2.1) w.2.2

def InBox (α : ℝ) (r : Fin M → ℝ) : Prop :=
  ∀ j, α / Real.sqrt 2 ≤ r j ∧ r j ≤ α

/-- Success on m samples averaged over the uniform secret and the output randomness. -/
def Solves (W : Solver M k q m) (α δ : ℝ) : Prop :=
  ∀ r : Fin M → ℝ, InBox α r →
    δ ≤ (startLaw m (keyLaw M k q)).real {w | output W r w = w.1}

/-- Acceptance on m + m'' samples with a common secret of law μ. -/
def acceptance (W : Solver M k q m) (α δ : ℝ) (r : Fin M → ℝ)
    (μ : Measure (Key M k q)) : ℝ :=
  ((startLaw m μ).prod (rows M k q (mpp δ))).real
    {p | TW W α δ (block r p.1.1 p.1.2.1) p.1.2.2 (block r p.1.1 p.2)}

set_option maxHeartbeats 800000 in
theorem phase_meas {Ω : Type} [MeasurableSpace Ω] {a s : Ω → Key M k q}
    (ha : Measurable a) (hs : Measurable s) (c : Fin (2 * M)) :
    Measurable fun w => phase (a w) (s w) c := by
  have h : ∀ f : Key M k q → Key M k q → ℝ, Measurable fun w => f (a w) (s w) := by
    intro f
    exact (measurable_of_finite (fun p : Key M k q × Key M k q => f p.1 p.2)).comp
      (ha.prodMk hs)
  exact h (fun x y => phase x y c)

theorem guess_meas {Ω : Type} [MeasurableSpace Ω] (W : Solver M k q m)
    (x : Ω → Fin m → Sample M k q) (u : Ω → ℝ)
    (ha : ∀ i, Measurable fun w => (x w i).1)
    (hb : ∀ i c, Measurable fun w => (x w i).2 c) (hu : Measurable u) :
    Measurable fun w => guess W (x w) (u w) := by
  have h : Measurable fun w i => readCells W.digits (x w i) :=
    measurable_pi_iff.2 fun i => (ha i).prodMk (measurable_pi_iff.2 fun c =>
      ((hb i c).const_mul ((2 : ℝ) ^ W.digits)).floor)
  exact W.meas.comp (h.prodMk hu)

theorem output_meas (W : Solver M k q m) (r : Fin M → ℝ) : Measurable (output W r) := by
  have hz : ∀ i : Fin m, Measurable fun w : Start M k q m => w.2.1 i :=
    fun i => (measurable_pi_apply i).comp measurable_snd.fst
  exact guess_meas W (fun w : Start M k q m => block r w.1 w.2.1) (fun w => w.2.2)
    (fun i => (hz i).fst)
    (fun i c => ((phase_meas (hz i).fst measurable_fst c).add
      ((ecoef_meas M r c).comp (hz i).snd)).fract) measurable_snd.snd

theorem acceptance_eq (W : Solver M k q m) (α δ : ℝ) (r : Fin M → ℝ)
    (μ : Measure (Key M k q)) :
    acceptance W α δ r μ = ((startLaw m μ).prod (rows M k q (mpp δ))).real
      {p | kappa0 α / 2 ≤ (1 / (mpp δ : ℝ)) * ∑ i, cosAvg (lOf α) (fun c =>
        shift p.1.1 (output W r p.1) (p.2 i).1 c + ecoef M r (p.2 i).2 c)} := by
  unfold acceptance TW
  refine congrArg ((startLaw m μ).prod (rows M k q (mpp δ))).real (Set.ext fun p => ?_)
  exact iff_of_eq (congrArg (fun t => kappa0 α / 2 ≤ t)
    (statistic_sample (n := mpp δ) α p.1.1 (output W r p.1)
      (fun i => (p.2 i).1) (fun i c => ecoef M r (p.2 i).2 c)))

end U11Z
