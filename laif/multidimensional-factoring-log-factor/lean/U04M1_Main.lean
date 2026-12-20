import U04CM_Main
import MultiFactorFix2

/-!
Theorem 1 (factoring and discrete logarithms modulo `N ≤ 2^n` with `O(n^(3/2) log² n)` gates and
`O(n log² n)` qubits), assembled from the short-basis statement, the sampling step, the bit
length bound and the explicit cost sums. The cost clause involves the named primitive costs of the
cited sources only; no free cost functions occur.
-/

namespace U04M1

open Finset
open scoped Classical

/-- Clause 4: the full conclusion of `U04CM.theorem1`, with explicit stage sums. -/
def Clause4 (p : U04CM.Costs) (a b c : ℝ) : Prop :=
  ∀ n N k : ℕ, 4 ≤ n → 2 ≤ N → N ≤ 2 ^ n → 1 ≤ k → k ≤ 2 →
    (let d := ⌈Real.sqrt (Real.log N)⌉₊
     (U04CM.calls d k : ℝ) ≤ Real.sqrt n + 7 ∧
     (100 ≤ n → (U04CM.calls d k : ℝ) ≤ Real.sqrt n + 6) ∧
     U04CM.PerCall p a b c n N k d) ∧
    (115600 ≤ n →
     let r := ⌈Real.sqrt n⌉₊
     let d := r - k
     U04T1.Params n k d r (Nat.clog 2 d) ∧
     U04CM.calls d k = r + 4 ∧ (U04CM.calls d k : ℝ) ≤ Real.sqrt n + 6 ∧
     U04CM.PerCall p a b c n N k d)

/-- Theorem 1. Hypotheses: the five cited lemmas of the short-basis analysis, the character sum
bound with exponent `1/2`, the Dirichlet-character statement under GRH (claimed in [5], assumed
here), and the seven primitive-cost statements of the cited sources. All of these are stated for
all moduli and all sizes, as in the cited sources, so they are not instantiated here.
The conclusion has four clauses: (1) for `d ≥ d₀`, `N ≤ e^{d²}`, `r ≤ d` and any `x` depending on
the tuple of primes, all but a `K d^{-d}` fraction of prime tuples `b` have a short lattice
basis; (2) for `d ≥ 1680`, `d⁴` uniform integers up to `⌊e^{21 d}⌋` contain fewer than `d` primes
not dividing `N` with probability at most `1/N`; (3) `⌊e^{21 d}⌋` has at most `31 d` bits; (4) the
gate count is at most a constant times `n^(3/2) log² n` and the qubit count at most a constant
times `n log² n`, with explicit stage sums. -/
theorem theorem1_final
    (hGRH : MultiFactor.GRH_Dirichlet) (hCSB : MultiFactor.CharSumBound)
    (h34 : MultiFactor.Lemma34) (h37 : MultiFactor.Lemma37) (h38 : MultiFactor.Lemma38)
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
    Clause4 p a b c :=
  ⟨MultiFactor.theorem1_basis_dep hGRH hCSB
      (MultiFactor.shortBasisDep_of_cited h34 h37 h38 h316 h317),
    fun d hd N _ hN => MultiFactor.sampling_step d hd N hN,
    fun d hd => MultiFactor.bits_le d hd,
    U04CM.theorem1 p a b c hM hD hR hG hI hS hF⟩

/-- Cost clause, non-emptiness: the seven primitive-cost hypotheses hold simultaneously for the
linear-arithmetic model with `a = 2`, `b = 2`, `c = 100`. -/
theorem theorem1_final_cost_nonvac :
    U04CM.MultiplicationCost U04CM.exampleCosts.mul 2 ∧
    U04CM.DivisionCost U04CM.exampleCosts.div 2 ∧
    U04CM.ConversionCost U04CM.exampleCosts 100 ∧ U04CM.ModularCost U04CM.exampleCosts 100 ∧
    U04CM.SetupCost U04CM.exampleCosts 100 ∧ U04CM.RegevStepCost U04CM.exampleCosts 100 ∧
    U04CM.SamplingCost U04CM.exampleCosts 100 ∧
    Clause4 U04CM.exampleCosts 2 2 100 := by
  obtain ⟨hm, hd, hr, hg, hi, hs, hf, _⟩ := U04CM.theorem1_nonvacuous
  exact ⟨hm, hd, hr, hg, hi, hs, hf, U04CM.theorem1 _ 2 2 100 hm hd hr hg hi hs hf⟩

/-- Short-basis clause, non-emptiness: the side conditions of the moment hypothesis hold for
every modulus `N ≤ 54` at `d = 2`, `r = 0`, and the conclusion holds there. -/
theorem theorem1_final_clause1_nonvac (N : ℕ) [NeZero N] (hN54 : N ≤ 54) :
    let S : Finset (Fin 2 → ℕ) := {fun _ => 1}
    (2 ≤ 2 ∧ 0 ≤ 2 ∧ (N : ℝ) ≤ Real.exp (((2 : ℕ) : ℝ) ^ 2) ∧ S.Nonempty ∧
      (∀ b ∈ S, ∀ i, IsUnit ((b i : ℕ) : ZMod N)) ∧
      (∀ H : ℕ, Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ H →
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N =>
            Real.exp (10 * ((2 : ℕ) : ℝ)) ≤ (orderOf χ : ℝ)),
          Real.sqrt (MultiFactor.avgR S (fun b => ‖MultiFactor.Fchar χ H 2 b‖ ^ 2)) ≤
            ((2 : ℕ) : ℝ) ^ (-(2 * ((2 : ℕ) : ℝ))) * (H : ℝ) ^ 2)) ∧
    (S.filter (fun b => MultiFactor.HasShortBasis (2 + 0)
        (MultiFactor.InRel N 2 0 b ((fun _ => fun j => j.elim0) b))
        (Real.exp (42 * (((2 : ℕ) : ℝ) + (0 : ℕ)))))).card = S.card :=
  MultiFactor.shortBasisDep_instance N hN54

/-- Failing case for the cost clause: with oracle initialization of `n^5` gates, no constant
bounds the gate count by `C n^(3/2) log² n`, although the other six cost hypotheses hold. -/
theorem theorem1_final_needs_setup :
    U04CM.MultiplicationCost U04CM.inflated.mul 2 ∧ U04CM.DivisionCost U04CM.inflated.div 2 ∧
    U04CM.ConversionCost U04CM.inflated 100 ∧ U04CM.ModularCost U04CM.inflated 100 ∧
    U04CM.RegevStepCost U04CM.inflated 100 ∧ U04CM.SamplingCost U04CM.inflated 100 ∧
    (∀ C : ℝ, ∃ n : ℕ, 4 ≤ n ∧ ∀ d k : ℕ,
      ¬ (U04CM.gates U04CM.inflated n k d : ℝ) ≤
        C * (Real.sqrt n * n) * (Real.log n) ^ 2) :=
  U04CM.theorem1_needs_setup

/-- Failing case for the short-basis clause: without the moment bound, no constant `K` makes the
fraction bound true. -/
theorem theorem1_final_needs_moments (K : ℝ) :
    ∃ (N : ℕ) (_ : NeZero N) (d r : ℕ) (x : (Fin d → ℕ) → Fin r → (ZMod N)ˣ)
      (S : Finset (Fin d → ℕ)),
      2 ≤ d ∧ r ≤ d ∧ (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) ∧ S.Nonempty ∧
      (∀ b ∈ S, ∀ i, IsUnit ((b i : ℕ) : ZMod N)) ∧
      ¬ ((1 - K * (d : ℝ) ^ (-(d : ℝ))) * (S.card : ℝ) ≤
        ((S.filter (fun b => MultiFactor.HasShortBasis (d + r)
          (MultiFactor.InRel N d r b (x b))
          (Real.exp (42 * ((d : ℝ) + r))))).card : ℝ)) :=
  MultiFactor.shortBasisDep_needs_moments K

end U04M1
