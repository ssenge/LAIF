import U11Z_Uniform

/-!
# Lemma 2

The input has m solver samples and m'' independent test samples with a shared
secret. For N = 2M, every positive M is allowed. The coefficient arithmetic
uses the full residue module for any modulus q ≥ 2.

The primitive costs are a cell read, a solver invocation with advice, a scaled
module inner product, a cosine of a scaled difference, a coefficient average
and the final average with comparison. The cosine and comparison are exact.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MlweA MlweM

namespace U11Z

variable {M k q m : ℕ} [NeZero q] {α δ : ℝ}

theorem shift_meas (W : Solver M k q m) (r : Fin M → ℝ) (c : Fin (2 * M)) :
    Measurable fun p : Start M k q m × Key M k q =>
      shift p.1.1 (output W r p.1) p.2 c := by
  have hrow : Measurable fun p : Start M k q m × Key M k q => p.2 := measurable_snd
  unfold shift
  exact (phase_meas hrow measurable_fst.fst c).sub
    (phase_meas hrow ((output_meas W r).comp measurable_fst) c)

/-- The shift for a test sample depends on its public row and the first block. -/
theorem shift_draw_meas {n : ℕ} (W : Solver M k q m) (r : Fin M → ℝ)
    (i : Fin n) (c : Fin (2 * M)) :
    Measurable fun p : Start M k q m × (Fin n → Draw M k q) =>
      shift p.1.1 (output W r p.1) (p.2 i).1 c := by
  have hi : Measurable fun p : Start M k q m × (Fin n → Draw M k q) => p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have hp : Measurable fun p : Start M k q m × (Fin n → Draw M k q) =>
      (p.1, (p.2 i).1) := measurable_fst.prodMk hi.fst
  have h := (shift_meas W r c).comp hp
  exact h

set_option maxHeartbeats 800000 in
/-- Lower bound with any secret law for which the solver succeeds. -/
theorem near_test (W : Solver M k q m) (μ : Measure (Key M k q)) [IsProbabilityMeasure μ]
    (hM : 0 < M) (ha : 0 < α) (ha' : α < 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (r : Fin M → ℝ) (hr : InBox α r)
    (hs : δ ≤ (startLaw m μ).real {w | output W r w = w.1}) :
    0.9 * δ ≤ acceptance W α δ r μ := by
  rw [acceptance_eq]
  refine lemma2a_lattice (σ := Key M k q) (startLaw m μ) (keyLaw M k q) hM r ha ha' hd hd' hr
    (fun w i c y => shift w.1 (output W r w) (y i).1 c) (shift_draw_meas (n := mpp δ) W r)
    Prod.fst (output W r) (measurableSet_eq_fun (output_meas W r) measurable_fst) hs ?_
  intro w hw i c y
  change output W r w = w.1 at hw
  change shift w.1 (output W r w) (y i).1 c = 0
  rw [hw, shift, sub_self]

/-- Upper bound for each fixed secret, including guesses unrelated to the secret. -/
theorem far_test (W : Solver M k q m) (s : Key M k q)
    (hM : 0 < M) (ha : 0 < α) (ha' : α < 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (r : Fin M → ℝ) (j : Fin M) (hj : α * Real.sqrt (2 * (2 * M)) ≤ r j) :
    acceptance W α δ r (Measure.dirac s) ≤ δ / 10 := by
  rw [acceptance_eq]
  exact lemma2b_lattice (startLaw m (Measure.dirac s)) (keyLaw M k q) hM r ha ha' hd hd' j hj
    (fun w _ c a => shift w.1 (output W r w) a c) (fun _ c => shift_meas W r c)

/-- Lemma 2 for a uniform secret in the box, any fixed secret with a large
slot rate, and independent uniform samples. -/
theorem lemma2 (W : Solver M k q m) (hM : 0 < M) (_hk : 1 ≤ k) (_hm : 1 ≤ m)
    (_hq : 2 ≤ q) (ha : 0 < α) (ha' : α < 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : Solves W α δ) :
    (∀ r : Fin M → ℝ, InBox α r →
      0.9 * δ ≤ acceptance W α δ r (keyLaw M k q)) ∧
    (∀ (r : Fin M → ℝ) (s : Key M k q), (∃ j, α * Real.sqrt (2 * (2 * M)) ≤ r j) →
      acceptance W α δ r (Measure.dirac s) ≤ δ / 10) ∧
    uniformAcceptance W α δ ≤ δ / 10 ∧
    (∀ C, testCost C M m δ = m * (2 * M * C.cell) + C.solver +
      mpp δ * (C.innerProduct + 2 * M * C.cosine + C.average) + C.compareMean) := by
  refine ⟨fun r hr => near_test W (keyLaw M k q) hM ha ha' hd hd' r hr (hs r hr), ?_,
    uniform_test W hM ha ha' hd hd', fun C => testCost_eq C M m δ⟩
  rintro r s ⟨j, hj⟩
  exact far_test W s hM ha ha' hd hd' r j hj

/-- A constant guess on the four secrets for N = 2, k = m = 1 and q = 2. -/
def zeroGuess : Solver 1 1 2 1 where
  digits := 1
  run := fun _ => 0
  meas := measurable_const

theorem zeroGuess_success (μ : Measure (Key 1 1 2)) (r : Fin 1 → ℝ) :
    (startLaw 1 μ).real {w | output zeroGuess r w = w.1} = μ.real {0} := by
  have he : {w : Start 1 1 2 1 | output zeroGuess r w = w.1} =
      ({0} : Set (Key 1 1 2)) ×ˢ (Set.univ : Set ((Fin 1 → Draw 1 1 2) × ℝ)) := by
    refine Set.ext fun w => ?_
    change (0 : Key 1 1 2) = w.1 ↔ w.1 = 0 ∧ w.2 ∈ Set.univ
    exact ⟨fun h => ⟨h.symm, Set.mem_univ _⟩, fun h => h.1.symm⟩
  rw [he, startLaw, measureReal_prod_prod, probReal_univ, mul_one]

set_option maxHeartbeats 800000 in
/-- With α = 1/2 and δ = 1/4 all the hypotheses hold. For the zero
secret and rate 1/2 the upper bound without the large rate hypothesis fails. -/
theorem lemma2_nonvacuous :
    Solves zeroGuess (1 / 2) (1 / 4) ∧
    InBox (1 / 2) (fun _ : Fin 1 => 1 / 2) ∧
    0.9 * (1 / 4) ≤ acceptance zeroGuess (1 / 2) (1 / 4) (fun _ => 1 / 2) (keyLaw 1 1 2) ∧
    acceptance zeroGuess (1 / 2) (1 / 4) (fun _ => 1) (Measure.dirac 0) ≤ (1 / 4) / 10 ∧
    uniformAcceptance zeroGuess (1 / 2) (1 / 4) ≤ (1 / 4) / 10 ∧
    ¬ acceptance zeroGuess (1 / 2) (1 / 4) (fun _ => 1 / 2) (Measure.dirac 0) ≤
      (1 / 4) / 10 := by
  have hc : Fintype.card (Key 1 1 2) = 4 := by
    unfold Key
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card]
    norm_num [Fintype.card_fin]
  have hs : Solves zeroGuess (1 / 2) (1 / 4) := by
    intro r _
    rw [zeroGuess_success, measureReal_def, keyLaw,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast, hc]
    norm_num
  have hb : InBox (1 / 2) (fun _ : Fin 1 => 1 / 2) := by
    intro j
    refine ⟨?_, le_rfl⟩
    exact div_le_self (by norm_num) (Real.one_le_sqrt.mpr (by norm_num))
  have bounds := lemma2 zeroGuess (α := 1 / 2) (δ := 1 / 4) one_pos le_rfl le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs
  refine ⟨hs, hb, bounds.1 _ hb, bounds.2.1 (fun _ => 1) 0 ?_, bounds.2.2.1, ?_⟩
  · refine ⟨0, ?_⟩
    have ht : Real.sqrt (2 * (2 * ((1 : ℕ) : ℝ))) = 2 := by
      rw [show (2 * (2 * ((1 : ℕ) : ℝ))) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [ht]
    norm_num
  · have hl := near_test zeroGuess (Measure.dirac 0) one_pos (α := 1 / 2) (δ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ hb
      (by
        rw [zeroGuess_success, measureReal_def,
          Measure.dirac_apply_of_mem (Set.mem_singleton _), ENNReal.toReal_one]
        norm_num)
    exact not_le.mpr (lt_of_lt_of_le (by norm_num) hl)

end U11Z
