import Mathlib
import U04M2_Thm
import U04V1_Product

/-!
# The headline theorem without the conversion premise
-/

namespace U04V1

open Finset
open scoped Classical

/-- The headline theorem with the conversion premise replaced by the two fixed counters `12 W`
gates and `2 W` qubits, proved by the circuit conversion. -/
theorem theorem1_no34_conv
    (hGRH : MultiFactor.GRH_Dirichlet) (hCSB : MultiFactor.CharSumBound)
    (h37 : MultiFactor.Lemma37) (h38 : MultiFactor.Lemma38)
    (h316 : MultiFactor.Lemma316) (h317 : MultiFactor.Lemma317)
    (p : U04CM.Costs) (a b c : ℝ)
    (hM : U04CM.MultiplicationCost p.mul a) (hD : U04CM.DivisionCost p.div b)
    (hg : ∀ W, p.revG W = 12 * W) (hq : ∀ W, p.revQ W = 2 * W) (hc : 12 ≤ c)
    (hG : U04CM.ModularCost p c)
    (hI : U04CM.SetupCost p c) (hS : U04CM.RegevStepCost p c)
    (hF : U04CM.SamplingCost p c) :

    (∃ (d0 : ℕ) (K : ℝ), ∀ d : ℕ, d0 ≤ d → ∀ (N : ℕ) [NeZero N],
      (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) → ∀ r : ℕ, r ≤ d →
      ∀ x : (Fin d → ℕ) → Fin r → (ZMod N)ˣ,
      (1 - K * (d : ℝ) ^ (-(d : ℝ))) *
          ((Fintype.piFinset fun _ : Fin d =>
            MultiFactor.primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊).card : ℝ) ≤
        (((Fintype.piFinset fun _ : Fin d =>
            MultiFactor.primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊).filter
          (fun b => MultiFactor.HasShortBasis (d + r) (MultiFactor.InRel N d r b (x b))
            (Real.exp (42 * ((d : ℝ) + r))))).card : ℝ)) ∧
    (∀ d : ℕ, 1680 ≤ d → ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) →
      (((Fintype.piFinset fun _ : Fin (d ^ 4) => Icc 1 ⌊Real.exp (21 * (d : ℝ))⌋₊).filter
        (fun s => (univ.filter (fun i => s i ∈
          MultiFactor.primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊)).card < d)).card : ℝ)
        ≤ (1 / (N : ℝ)) * ((⌊Real.exp (21 * (d : ℝ))⌋₊ : ℝ) ^ (d ^ 4))) ∧
    (∀ d : ℕ, 1 ≤ d → Nat.size ⌊Real.exp (21 * (d : ℝ))⌋₊ ≤ 31 * d) ∧
    U04M1.Clause4 p a b c :=
  U04M2.theorem1_no34 hGRH hCSB h37 h38 h316 h317 p a b c hM hD
    (ConversionCost.mono (conversionCost_of_fixed p hg hq) hc) hG hI hS hF

/-- The headline theorem with multiplication and division counters taken from the sizes of the
cited circuits and the conversion counters fixed. -/
theorem theorem1_no34_circ (hMul : U04T1.MulCircuitCited) (hMod : U04T1.ModCircuitCited)
    (hGRH : MultiFactor.GRH_Dirichlet) (hCSB : MultiFactor.CharSumBound)
    (h37 : MultiFactor.Lemma37) (h38 : MultiFactor.Lemma38)
    (h316 : MultiFactor.Lemma316) (h317 : MultiFactor.Lemma317) :
    ∃ (p0 q0 : ℕ → ℕ) (a b : ℝ), U04CM.MultiplicationCost p0 a ∧ U04CM.DivisionCost q0 b ∧
    ∀ (p : U04CM.Costs) (c : ℝ), p.mul = p0 → p.div = q0 →
    (∀ W, p.revG W = 12 * W) → (∀ W, p.revQ W = 2 * W) → 12 ≤ c →
    U04CM.ModularCost p c → U04CM.SetupCost p c → U04CM.RegevStepCost p c →
    U04CM.SamplingCost p c →

    (∃ (d0 : ℕ) (K : ℝ), ∀ d : ℕ, d0 ≤ d → ∀ (N : ℕ) [NeZero N],
      (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) → ∀ r : ℕ, r ≤ d →
      ∀ x : (Fin d → ℕ) → Fin r → (ZMod N)ˣ,
      (1 - K * (d : ℝ) ^ (-(d : ℝ))) *
          ((Fintype.piFinset fun _ : Fin d =>
            MultiFactor.primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊).card : ℝ) ≤
        (((Fintype.piFinset fun _ : Fin d =>
            MultiFactor.primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊).filter
          (fun b => MultiFactor.HasShortBasis (d + r) (MultiFactor.InRel N d r b (x b))
            (Real.exp (42 * ((d : ℝ) + r))))).card : ℝ)) ∧
    (∀ d : ℕ, 1680 ≤ d → ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) →
      (((Fintype.piFinset fun _ : Fin (d ^ 4) => Icc 1 ⌊Real.exp (21 * (d : ℝ))⌋₊).filter
        (fun s => (univ.filter (fun i => s i ∈
          MultiFactor.primesUpTo N ⌊Real.exp (21 * (d : ℝ))⌋₊)).card < d)).card : ℝ)
        ≤ (1 / (N : ℝ)) * ((⌊Real.exp (21 * (d : ℝ))⌋₊ : ℝ) ^ (d ^ 4))) ∧
    (∀ d : ℕ, 1 ≤ d → Nat.size ⌊Real.exp (21 * (d : ℝ))⌋₊ ≤ 31 * d) ∧
    U04M1.Clause4 p a b c := by
  obtain ⟨p0, q0, a, b, M, D, -, -, hM, hD, -, -⟩ := mulDiv_costs hMul hMod
  refine ⟨p0, q0, a, b, hM, hD, fun p c h1 h2 hg hq hc hG hI hS hF => ?_⟩
  subst h1 h2
  exact theorem1_no34_conv hGRH hCSB h37 h38 h316 h317 p a b c hM hD hg hq hc hG hI hS hF

/-- Cost record with the fixed conversion counters and the linear model for the rest. -/
noncomputable def modelCosts : U04CM.Costs := { U04CM.exampleCosts with
  revG := fun W => 12 * W
  revQ := fun W => 2 * W }

/-- Non-vacuity: all cost hypotheses of `theorem1_no34_conv` hold together for `modelCosts`
with `a = b = 2`, `c = 100`. -/
theorem theorem1_no34_conv_nonvac :
    U04CM.MultiplicationCost modelCosts.mul 2 ∧ U04CM.DivisionCost modelCosts.div 2 ∧
    (∀ W, modelCosts.revG W = 12 * W) ∧ (∀ W, modelCosts.revQ W = 2 * W) ∧ (12 : ℝ) ≤ 100 ∧
    U04CM.ModularCost modelCosts 100 ∧ U04CM.SetupCost modelCosts 100 ∧
    U04CM.RegevStepCost modelCosts 100 ∧ U04CM.SamplingCost modelCosts 100 := by
  obtain ⟨hm, hd, -, hg, hi, hs, hf, -⟩ := U04CM.theorem1_nonvacuous
  exact ⟨hm, hd, fun _ => rfl, fun _ => rfl, by norm_num, hg, hi, hs, hf⟩

/-- Failing case: with the fixed counters, `ConversionCost` fails for every constant below 12. -/
theorem not_conversionCost_small (c : ℝ) (hc : c < 12) :
    ¬ U04CM.ConversionCost modelCosts c := by
  intro h
  have := (h.2 1).1
  change ((12 * 1 : ℕ) : ℝ) ≤ c * ((1 : ℕ) : ℝ) at this
  norm_num at this
  linarith

end U04V1
