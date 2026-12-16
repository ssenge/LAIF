import Mathlib
import U01C2_Marked
import U01C2_TestProb
import U01C2_Cost

/-!
The threshold test for Hamiltonian cycles with positive integer weights, and the binary search for
the optimum.

For every graph on `n ≥ 6` vertices with tour weights at most `w`, a field of `2^k` elements with
`2 (n + w) + n² + 2 ≤ 2^k ≤ 2 (2 (n + w) + n² + 2)`, sieve coefficients `c` with the properties of
`SieveCoeffs`, and the search of [3] (`BBHT`), there is a one-sided randomized threshold test whose
binary search outputs the optimum weight with probability at least `2/3`, never outputs a value
below the optimum, and outputs "no tour" with probability one when there is no tour.  The number of
gates is bounded by `(w + n²) (8/3)^(n/2)` times a polynomial in `n`, `log w` and the cost of one
term.
-/

open Finset
open scoped Classical

namespace U01C2

/-- The number of calls of the test in the binary search. -/
def numTests (w : ℕ) : ℕ := Nat.clog 2 (w + 1) + 2

/-- The number of repetitions in one call of the test. -/
def numReps (w : ℕ) : ℕ := Nat.clog 2 (3 * numTests w)

/-- A finite field of characteristic two with `2^k` elements and a generator of its units. -/
theorem exists_field (k : ℕ) (hk : k ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (g : Fˣ),
      Fintype.card F = 2 ^ k ∧ orderOf g = Fintype.card F - 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 k) = 2 ^ k := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 k hk
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 k)ˣ)
  refine ⟨GaloisField 2 k, inferInstance, inferInstance, inferInstance, g, hcard, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
    Fintype.card_units]

/-- Correctness of the binary search over the one-sided test built from the sieve. -/
theorem tsp_search {c₀ : ℝ} (hB : BBHT c₀) {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w : ℕ) (hw : n ≤ w)
    (hwt : ∀ e, IsTour G e → tourWt ℓ e ≤ w) (k : ℕ)
    (hk1 : 2 * (n + w) + n ^ 2 + 2 ≤ 2 ^ k)
    (v : ℕ) (c : Finset (Fin n) → ℕ → MvPolynomial (Fin v) (ZMod 2))
    (hc : SieveCoeffs G ℓ w v c) (OPT : ℕ)
    (hle : ∀ e, IsTour G e → OPT ≤ tourWt ℓ e)
    (hex : (∃ e, IsTour G e) → ∃ e, IsTour G e ∧ tourWt ℓ e = OPT) :
    ∃ p : ℤ → ℝ,
      ((¬ ∃ e, IsTour G e) → ∀ W, p W = 0) ∧
      ((∃ e, IsTour G e) →
        OneSided p (OPT : ℤ) (1 / (3 * numTests w)) ∧
        searchE p (fun x => if (OPT : ℤ) ≤ x then 1 else 0) (Nat.clog 2 (w + 1)) (-1) w = 1 ∧
        2 / 3 ≤ p w * searchE p (fun x => if x = (OPT : ℤ) then 1 else 0)
          (Nat.clog 2 (w + 1)) (-1) w) := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk1
  obtain ⟨F, fF, fiF, cpF, g, hcard, hg⟩ := exists_field k hk0
  have hcardF : 2 * (n + w) + n ^ 2 + 2 ≤ Fintype.card F := by rw [hcard]; exact hk1
  have hwN : w < Fintype.card F - 1 := by
    have : 0 ≤ n ^ 2 := Nat.zero_le _
    omega
  set q := n + k * (v + 1) with hq
  have hcardBX : Fintype.card (Finset (Fin n) × (Fin (v + 1) → F)) = Fintype.card (Fin q → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_bool, hcard, hq]
    rw [← pow_mul, ← pow_add]
  let enc := Fintype.equivOfCardEq hcardBX
  let θ₀ : ℝ := Pn n / (2 * (n + 1))
  have hθ : 0 < θ₀ := by have := Pn_pos n hn; positivity
  let Mset : ℤ → Finset (Fin q → Bool) := fun W =>
    if W < 0 then ∅ else (marked g c w (min W.toNat w)).map enc.toEmbedding
  let Bn := numTests w
  have hBn : 0 < Bn := by simp [Bn, numTests]
  refine ⟨fun W => testProb c₀ θ₀ hB (Nat.clog 2 (3 * Bn)) (Mset W), ?_, ?_⟩
  · intro hno W
    have : Mset W = ∅ := by
      simp only [Mset]
      split_ifs with h
      · rfl
      · rw [marked_empty hc g hg hwN (min W.toNat w) (by omega) (fun e he => absurd ⟨e, he⟩ hno)]
        simp
    simp [testProb, this]
  · intro htour
    obtain ⟨e, he, hweq⟩ := hex htour
    have hOw : OPT ≤ w := hweq ▸ hwt e he
    have hOS : OneSided (fun W => testProb c₀ θ₀ hB (Nat.clog 2 (3 * Bn)) (Mset W)) (OPT : ℤ)
        (1 / (3 * Bn)) := by
      apply test_oneSided hB hθ Bn hBn Mset (OPT : ℤ)
      · intro W hW
        simp only [Mset]
        split_ifs with h
        · rfl
        · rw [marked_empty hc g hg hwN (min W.toNat w) (by omega) (fun e' he' => by
            have := hle e' he'; omega)]
          simp
      · intro W hW
        have hW0 : ¬ W < 0 := by omega
        have hmin : OPT ≤ min W.toNat w := by omega
        have hfr := marked_fraction_ge hc hn g hg hwN (min W.toNat w) (by omega)
          (by omega) e he (by omega)
        have hMs : Mset W = (marked g c w (min W.toNat w)).map enc.toEmbedding := by
          simp only [Mset, if_neg hW0]
        rw [hMs, Finset.card_map]
        refine ⟨?_, ?_⟩
        · exact hfr.2.map
        · have h2q : (2 : ℝ) ^ q = 2 ^ n * (Fintype.card F : ℝ) ^ (v + 1) := by
            rw [hq, pow_add, pow_mul]
            have : (Fintype.card F : ℝ) = 2 ^ k := by rw [hcard]; norm_num
            rw [this]
          rw [h2q]; exact hfr.1
    refine ⟨hOS, ?_, ?_⟩
    · exact searchE_ge hOS _ _ _ (by exact_mod_cast hOw)
    · have h1 := search_success hOS (by positivity) w (Nat.clog 2 (w + 1))
        (by positivity) (by exact_mod_cast hOw)
        (by exact_mod_cast Nat.le_pow_clog (by norm_num) (w + 1))
      have h2 := search_error_third Bn (Nat.clog 2 (w + 1)) (by simp [Bn, numTests]) hBn
      linarith

/-- Total number of gates of the search: `numTests` calls of the test, each making at most
`numReps (τ + 2)` applications of the evaluation oracle, with `τ = 8 c₀ √(1/θ₀)` and
`θ₀ = P_n / (2 (n+1))`; one application costs `N (n₁ K + 1) 2^K E + Q` gates, `N = 2^k - 1`. -/
noncomputable def totalGates (c₀ : ℝ) (n w k E Q : ℕ) : ℝ :=
  ((numTests w : ℝ) * numReps w) *
    ((8 * c₀ * Real.sqrt (1 / (Pn n / (2 * (n + 1)))) + 2) *
      (((2 : ℝ) ^ k - 1) * (nOne n * ell n + 1) * 2 ^ ell n * E + Q))

/-- Claim C2 for Hamiltonian cycles with positive integer weights of total at most `w`: the binary
search over the sieve test returns the optimum with probability at least `2/3`, never returns less
than the optimum, returns "no tour" surely when there is no tour, and uses
`O((w + n²) (8/3)^(n/2))` gates times a polynomial in `n` and `log w`. -/
theorem tsp_claim {c₀ : ℝ} (hB : BBHT c₀) {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w : ℕ) (hw : n ≤ w)
    (hwt : ∀ e, IsTour G e → tourWt ℓ e ≤ w) (k : ℕ)
    (hk1 : 2 * (n + w) + n ^ 2 + 2 ≤ 2 ^ k) (hk2 : 2 ^ k ≤ 2 * (2 * (n + w) + n ^ 2 + 2))
    (v : ℕ) (c : Finset (Fin n) → ℕ → MvPolynomial (Fin v) (ZMod 2))
    (hc : SieveCoeffs G ℓ w v c) (OPT : ℕ)
    (hle : ∀ e, IsTour G e → OPT ≤ tourWt ℓ e)
    (hex : (∃ e, IsTour G e) → ∃ e, IsTour G e ∧ tourWt ℓ e = OPT) (E Q : ℕ) (hQ : Q ≤ E) :
    (∃ p : ℤ → ℝ,
      ((¬ ∃ e, IsTour G e) → ∀ W, p W = 0) ∧
      ((∃ e, IsTour G e) →
        OneSided p (OPT : ℤ) (1 / (3 * numTests w)) ∧
        searchE p (fun x => if (OPT : ℤ) ≤ x then 1 else 0) (Nat.clog 2 (w + 1)) (-1) w = 1 ∧
        2 / 3 ≤ p w * searchE p (fun x => if x = (OPT : ℤ) then 1 else 0)
          (Nat.clog 2 (w + 1)) (-1) w)) ∧
    totalGates c₀ n w k E Q ≤
      (numTests w : ℝ) * numReps w * E * (16 * (w + n ^ 2) * (n ^ 2 + 1)) *
        ((8 * c₀ * Real.sqrt (2 * (n + 1)) + 2) * (6 * ((n : ℝ) / 2 + 1))) *
        Real.sqrt (8 / 3) ^ n := by
  refine ⟨tsp_search hB hn G ℓ w hw hwt k hk1 v c hc OPT hle hex, ?_⟩
  have hc₀ : 0 < c₀ := hB.1
  exact cost_bound c₀ hc₀ w E Q (numTests w) (numReps w) k hn hw hk1 hk2 hQ

end U01C2
