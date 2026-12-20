import Mathlib
import U01C2_Main
import U01Q3_Main

/-!
The threshold search of the Hamiltonian cycle sieve with the randomized search family of [3].

The expected-time form of [3, Theorem 3] is replaced by the cutoff form `BBHTRandAt`: for the
search space `{0,1}^q` with `N = 2^q` points and a marked fraction at least `θ₀`, a finite family of
quantum search algorithms with total three-round oracle cost at most `C / √θ₀` accepts with
probability at least `1/2`, and accepts with probability `0` when nothing is marked.  One call of
the threshold test makes `ρ` independent repetitions; with `ρ = ⌈log₂ (3 B)⌉` the test errs with
probability at most `1 / (3 B)`.  All statements below take `BBHTRand C` (or `BBHTRandAt C (2^q) θ₀`)
in place of the expected-time hypothesis.
-/

open Finset
open scoped Classical

namespace U01ZC

open U01C2 U01Q3

/-- Acceptance probabilities of a randomized search family on the marked sets of `{0,1}^q`: values in
`[0,1]`, zero for the empty set, at least `1/2` when the marked fraction is at least `θ₀`, realised
by a family of oracle cost at most `C / √θ₀`. -/
theorem exists_acc {C θ₀ : ℝ} {q : ℕ} (hAt : BBHTRandAt C (2 ^ q) θ₀) (h0 : 0 < θ₀) :
    ∃ g : Finset (Fin q → Bool) → ℝ, (∀ M, 0 ≤ g M ∧ g M ≤ 1) ∧ g ∅ = 0 ∧
      (∀ M, θ₀ ≤ (M.card : ℝ) / 2 ^ q → 1 / 2 ≤ g M) ∧
      ∃ (a : ℕ) (R : RandSearch (2 ^ q) a), (R.cost : ℝ) ≤ C / Real.sqrt θ₀ ∧
        ∃ e : (Fin q → Bool) ≃ Fin (2 ^ q), ∀ M, g M = R.accept (fun i => e.symm i ∈ M) := by
  obtain ⟨a, R, hc, hacc⟩ := hAt
  let e : (Fin q → Bool) ≃ Fin (2 ^ q) := Fintype.equivFinOfCardEq (by simp)
  have key : ∀ (M : Finset (Fin q → Bool))
      (inst : DecidablePred fun i : Fin (2 ^ q) => e.symm i ∈ M),
      (@Finset.filter _ _ inst univ).card = M.card := fun M inst => by
    rw [show @Finset.filter _ _ inst univ = M.map e.toEmbedding from by
      ext i; simp [Finset.mem_map_equiv], Finset.card_map]
  refine ⟨fun M => R.accept (fun i => e.symm i ∈ M), fun M => ?_, ?_, fun M hM => ?_, a, R, hc, e, fun M => rfl⟩
  · have hs0 := R.sample_nonneg (fun i => e.symm i ∈ M)
    have hs1 := R.sample_le_one (fun i => e.symm i ∈ M)
    have ha0 := R.avg_nonneg (fun i => e.symm i ∈ M)
    have ha1 := R.avg_le_one (fun i => e.symm i ∈ M)
    have hy0 : 0 ≤ (1 - R.avg fun i => e.symm i ∈ M) ^ 3 := pow_nonneg (by linarith) 3
    have hy1 : (1 - R.avg fun i => e.symm i ∈ M) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    unfold RandSearch.accept
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hy0, mul_le_mul_of_nonneg_right
        (show 1 - R.sample (fun i => e.symm i ∈ M) ≤ 1 by linarith) hy0]
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hy0]
  · exact accept_none R _ (by simp)
  · apply hacc
    rw [key]
    have h2 : (0 : ℝ) < 2 ^ q := by positivity
    rw [le_div_iff₀ h2] at hM
    push_cast
    exact hM

/-- Acceptance probability of one repetition of the randomized search on the marked set `M`. -/
noncomputable def repProbR {C θ₀ : ℝ} {q : ℕ} (hAt : BBHTRandAt C (2 ^ q) θ₀) (h0 : 0 < θ₀) :
    Finset (Fin q → Bool) → ℝ :=
  Classical.choose (exists_acc hAt h0)

/-- Probability that one call of the test answers yes: `ρ` independent repetitions. -/
noncomputable def testProbR {C θ₀ : ℝ} {q : ℕ} (hAt : BBHTRandAt C (2 ^ q) θ₀) (h0 : 0 < θ₀)
    (ρ : ℕ) (M : Finset (Fin q → Bool)) : ℝ :=
  1 - (1 - repProbR hAt h0 M) ^ ρ

theorem repProbR_mem {C θ₀ : ℝ} {q : ℕ} (hAt : BBHTRandAt C (2 ^ q) θ₀) (h0 : 0 < θ₀)
    (M : Finset (Fin q → Bool)) : 0 ≤ repProbR hAt h0 M ∧ repProbR hAt h0 M ≤ 1 :=
  (Classical.choose_spec (exists_acc hAt h0)).1 M

theorem repProbR_empty {C θ₀ : ℝ} {q : ℕ} (hAt : BBHTRandAt C (2 ^ q) θ₀) (h0 : 0 < θ₀) :
    repProbR hAt h0 ∅ = 0 :=
  (Classical.choose_spec (exists_acc hAt h0)).2.1

theorem repProbR_ge {C θ₀ : ℝ} {q : ℕ} (hAt : BBHTRandAt C (2 ^ q) θ₀) (h0 : 0 < θ₀)
    (M : Finset (Fin q → Bool)) (hfrac : θ₀ ≤ (M.card : ℝ) / 2 ^ q) :
    1 / 2 ≤ repProbR hAt h0 M :=
  (Classical.choose_spec (exists_acc hAt h0)).2.2.1 M hfrac

/-- The repetitions are realised by a randomized search family of oracle cost at most `C / √θ₀`. -/
theorem repProbR_cost {C θ₀ : ℝ} {q : ℕ} (hAt : BBHTRandAt C (2 ^ q) θ₀) (h0 : 0 < θ₀) :
    ∃ (a : ℕ) (R : RandSearch (2 ^ q) a), (R.cost : ℝ) ≤ C / Real.sqrt θ₀ ∧
      ∃ e : (Fin q → Bool) ≃ Fin (2 ^ q), ∀ M, repProbR hAt h0 M = R.accept (fun i => e.symm i ∈ M) :=
  (Classical.choose_spec (exists_acc hAt h0)).2.2.2

theorem testProbR_empty {C θ₀ : ℝ} {q : ℕ} (hAt : BBHTRandAt C (2 ^ q) θ₀) (h0 : 0 < θ₀)
    (ρ : ℕ) : testProbR hAt h0 ρ ∅ = 0 := by
  simp [testProbR, repProbR_empty]

/-- Enough repetitions: `ρ = ⌈log₂ (3 B)⌉` repetitions of a test failing with probability at most
`1/2` fail with probability at most `1 / (3 B)`. -/
theorem reps_enough_half (B : ℕ) (hB : 0 < B) :
    ((1 : ℝ) / 2) ^ (Nat.clog 2 (3 * B)) ≤ 1 / (3 * B) := by
  have h1 : 3 * B ≤ 2 ^ Nat.clog 2 (3 * B) := Nat.le_pow_clog (by norm_num) _
  have h2 : ((3 * B : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 (3 * B) : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) h2

/-- The test is one-sided: never yes below the optimum, yes with probability at least `1 - δ`
at or above it. -/
theorem test_oneSided_rand {C θ₀ : ℝ} {q : ℕ} (hAt : BBHTRandAt C (2 ^ q) θ₀) (h0 : 0 < θ₀)
    (Bn : ℕ) (hBn : 0 < Bn)
    (Mset : ℤ → Finset (Fin q → Bool)) (OPT : ℤ)
    (hsound : ∀ W, W < OPT → Mset W = ∅)
    (hcomplete : ∀ W, OPT ≤ W → θ₀ ≤ (Mset W).card / 2 ^ q) :
    OneSided (fun W => testProbR hAt h0 (Nat.clog 2 (3 * Bn)) (Mset W)) OPT (1 / (3 * Bn)) := by
  refine ⟨fun W => ?_, fun W hW => ?_, fun W hW => ?_⟩
  · obtain ⟨r0, r1⟩ := repProbR_mem hAt h0 (Mset W)
    have h1 : 0 ≤ 1 - repProbR hAt h0 (Mset W) := by linarith
    have h2 : 1 - repProbR hAt h0 (Mset W) ≤ 1 := by linarith
    have a1 := pow_le_one₀ h1 h2 (n := Nat.clog 2 (3 * Bn))
    have a2 := pow_nonneg h1 (Nat.clog 2 (3 * Bn))
    unfold testProbR
    constructor <;> linarith
  · simp only [hsound W hW, testProbR_empty]
  · have h3 := repProbR_ge hAt h0 (Mset W) (hcomplete W hW)
    obtain ⟨r0, r1⟩ := repProbR_mem hAt h0 (Mset W)
    have h4 : (1 - repProbR hAt h0 (Mset W)) ^ Nat.clog 2 (3 * Bn) ≤
        (1 / 2) ^ Nat.clog 2 (3 * Bn) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h5 := reps_enough_half Bn hBn
    unfold testProbR
    linarith

/-- Correctness of the binary search over the one-sided test built from the sieve, with the
randomized search family of [3]. -/
theorem tsp_search_of_rand {C : ℝ} (hB : BBHTRand C) {n : ℕ} [NeZero n] (hn : 6 ≤ n)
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
  have hθ1 : θ₀ ≤ 1 := by
    have h1 := Pn_le_one n hn
    have h2 : (1 : ℝ) ≤ 2 * (n + 1) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact (div_le_self (Pn_pos n hn).le h2).trans h1
  have hAt : BBHTRandAt C (2 ^ q) θ₀ := hB.2 _ _ (by positivity) hθ hθ1
  let Mset : ℤ → Finset (Fin q → Bool) := fun W =>
    if W < 0 then ∅ else (marked g c w (min W.toNat w)).map enc.toEmbedding
  let Bn := numTests w
  have hBn : 0 < Bn := by simp [Bn, numTests]
  refine ⟨fun W => testProbR hAt hθ (Nat.clog 2 (3 * Bn)) (Mset W), ?_, ?_⟩
  · intro hno W
    have : Mset W = ∅ := by
      simp only [Mset]
      split_ifs with h
      · rfl
      · rw [marked_empty hc g hg hwN (min W.toNat w) (by omega) (fun e he => absurd ⟨e, he⟩ hno)]
        simp
    simp only [this, testProbR_empty]
  · intro htour
    obtain ⟨e, he, hweq⟩ := hex htour
    have hOw : OPT ≤ w := hweq ▸ hwt e he
    have hOS : OneSided (fun W => testProbR hAt hθ (Nat.clog 2 (3 * Bn)) (Mset W)) (OPT : ℤ)
        (1 / (3 * Bn)) := by
      apply test_oneSided_rand hAt hθ Bn hBn Mset (OPT : ℤ)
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
        have h2q : (2 : ℝ) ^ q = 2 ^ n * (Fintype.card F : ℝ) ^ (v + 1) := by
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

/-- Claim C2 for Hamiltonian cycles with positive integer weights of total at most `w`, with the
randomized search family of [3] of oracle cost `C / √θ₀` per repetition: the binary search over the
sieve test returns the optimum with probability at least `2/3`, never returns less than the optimum,
returns "no tour" surely when there is no tour, and uses `O((w + n²) (8/3)^(n/2))` gates times a
polynomial in `n` and `log w`.  The gate count is `totalGates` at `c₀ = C / 8`, so that one
repetition applies the evaluation oracle at most `C √(1/θ₀) + 2` times. -/
theorem tsp_claim_of_rand {C : ℝ} (hB : BBHTRand C) {n : ℕ} [NeZero n] (hn : 6 ≤ n)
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
    totalGates (C / 8) n w k E Q ≤
      (numTests w : ℝ) * numReps w * E * (16 * (w + n ^ 2) * (n ^ 2 + 1)) *
        ((C * Real.sqrt (2 * (n + 1)) + 2) * (6 * ((n : ℝ) / 2 + 1))) *
        Real.sqrt (8 / 3) ^ n := by
  refine ⟨tsp_search_of_rand hB hn G ℓ w hw hwt k hk1 v c hc OPT hle hex, ?_⟩
  have hc₀ : 0 < C / 8 := by have := hB.1; positivity
  have h := cost_bound (C / 8) hc₀ w E Q (numTests w) (numReps w) k hn hw hk1 hk2 hQ
  have h8 : 8 * (C / 8) = C := by ring
  rw [h8] at h
  unfold totalGates
  rw [h8]
  exact h

/-- Non-vacuity of the test: at `q = 2`, `θ₀ = 1/4` the hypothesis `BBHTRandAt` holds for every
`C ≥ 3/2`, and the test then answers yes with probability at least `1/2` on every marked set of at
least one point. -/
theorem testProbR_instance (C : ℝ) (hC : 3 / 2 ≤ C) :
    ∃ hAt : BBHTRandAt C (2 ^ 2) (1 / 4), ∃ h0 : (0 : ℝ) < 1 / 4,
      testProbR hAt h0 0 (∅ : Finset (Fin 2 → Bool)) = 0 ∧
      ∀ M : Finset (Fin 2 → Bool), M.Nonempty → 1 / 2 ≤ repProbR hAt h0 M := by
  have hAt : BBHTRandAt C (2 ^ 2) (1 / 4) := BBHTRandAt_four_quarter C hC
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨hAt, h0, testProbR_empty hAt h0 0, fun M hM => repProbR_ge hAt h0 M ?_⟩
  have : (1 : ℝ) ≤ M.card := by exact_mod_cast hM.card_pos
  rw [le_div_iff₀ (by norm_num)]
  linarith

end U01ZC
