import Mathlib
import U04M1_Main
import U04M2_Main

namespace U04M2

open Finset
open scoped Classical

/-- The headline theorem of the topic with Lemma 3.4 of [1] proved (`lemma34_proved`): it is
conditional only on GRH for Dirichlet L-functions, the character sum bound, the cited Lemmas 3.7,
3.8, 3.16, 3.17 and the primitive-cost statements. -/
theorem theorem1_no34
    (hGRH : MultiFactor.GRH_Dirichlet) (hCSB : MultiFactor.CharSumBound)
    (h37 : MultiFactor.Lemma37) (h38 : MultiFactor.Lemma38)
    (h316 : MultiFactor.Lemma316) (h317 : MultiFactor.Lemma317)
    (p : U04CM.Costs) (a b c : ℝ)
    (hM : U04CM.MultiplicationCost p.mul a) (hD : U04CM.DivisionCost p.div b)
    (hR : U04CM.ConversionCost p c) (hG : U04CM.ModularCost p c)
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
  U04M1.theorem1_final hGRH hCSB lemma34_proved h37 h38 h316 h317 p a b c hM hD hR hG hI hS hF

end U04M2
