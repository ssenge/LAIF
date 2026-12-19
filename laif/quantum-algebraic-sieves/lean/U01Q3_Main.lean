import Mathlib
import QuantumSieveRun

/-!
# Randomized quantum search for algebraic sieves

This module proves that the deterministic single-algorithm search hypothesis `QuantumSieveRun.BBHT C`
is false for every `C : ℝ`, introduces the randomized family formulation `RandSearch` and its
cutoff hypothesis `BBHTRand C` corresponding to [3, Lemma 2 and Theorem 3], derives the randomized
run-cost theorems `search_runs_rand`, `ham_run_cost_rand`, and `kpath_run_cost_rand`, and records
non-vacuity instances (`BBHTRandAt_one`, `BBHTRandAt_four_quarter`) and zero-query lower bounds
(`zero_query_single_bound`, `zero_query_rand_bound`, `zero_query_fails`, `not_BBHTRandAt_zero`).
-/

namespace U01Q3

open QuantumSieveRun Finset
open scoped Matrix Classical

/-! ### Basic norm and complement identities for `QSearch` -/

private theorem sum_normSq_mulVec_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∑ i, Complex.normSq ((U : Matrix ι ι ℂ).mulVec v i) = ∑ i, Complex.normSq (v i) := by
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp U.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have hc : (∑ i, (Complex.normSq ((U : Matrix ι ι ℂ).mulVec v i) : ℂ)) =
      ∑ i, (Complex.normSq (v i) : ℂ) := by
    simp_rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    change star ((U : Matrix ι ι ℂ) *ᵥ v) ⬝ᵥ ((U : Matrix ι ι ℂ) *ᵥ v) = star v ⬝ᵥ v
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
      Matrix.vecMul_one]
  have hre := congrArg Complex.re hc
  simpa [Complex.re_sum] using hre

private theorem sum_normSq_phaseOracle {N a : ℕ} (f : Fin N → Prop)
    (v : Fin N × Fin a → ℂ) :
    ∑ i, Complex.normSq (phaseOracle f v i) = ∑ i, Complex.normSq (v i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold phaseOracle
  split_ifs <;> simp

/-- Every intermediate state of a `QSearch` algorithm has unit Euclidean norm. -/
theorem QSearch_state_norm {N a : ℕ} (alg : QSearch N a) (f : Fin N → Prop) (j : ℕ) :
    ∑ i, Complex.normSq (alg.state f j i) = 1 := by
  induction j with
  | zero => exact alg.init_norm
  | succ j ih =>
    simp only [QSearch.state]
    rw [sum_normSq_mulVec_unitary, sum_normSq_phaseOracle, ih]

/-- Acceptance probability of a `QSearch` algorithm is nonnegative. -/
theorem QSearch_accept_nonneg {N a : ℕ} (alg : QSearch N a) (f : Fin N → Prop) :
    0 ≤ alg.accept f := by
  unfold QSearch.accept
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact Complex.normSq_nonneg _
  · exact le_rfl

/-- Acceptance probability of a `QSearch` algorithm is at most `1`. -/
theorem QSearch_accept_le_one {N a : ℕ} (alg : QSearch N a) (f : Fin N → Prop) :
    alg.accept f ≤ 1 := by
  unfold QSearch.accept
  calc ∑ i : Fin N × Fin a, (if f i.1 then Complex.normSq (alg.state f alg.q i) else 0)
      ≤ ∑ i : Fin N × Fin a, Complex.normSq (alg.state f alg.q i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · exact le_rfl
        · exact Complex.normSq_nonneg _
    _ = 1 := QSearch_state_norm alg f alg.q

private theorem phaseOracle_smul {N a : ℕ} (f : Fin N → Prop) (c : ℂ)
    (v : Fin N × Fin a → ℂ) :
    phaseOracle f (c • v) = c • phaseOracle f v := by
  ext i
  unfold phaseOracle
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem phaseOracle_not {N a : ℕ} (f : Fin N → Prop) (v : Fin N × Fin a → ℂ) :
    phaseOracle (fun x => ¬ f x) v = (-1 : ℂ) • phaseOracle f v := by
  ext i
  unfold phaseOracle
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : f i.1 <;> simp [h]

/-- Complementing the marked predicate negates the phase oracle at each step, multiplying the
state after `j` queries by `(-1)^j`. -/
theorem QSearch_state_not {N a : ℕ} (alg : QSearch N a) (f : Fin N → Prop) (j : ℕ) :
    alg.state (fun x => ¬ f x) j = ((-1 : ℂ) ^ j) • alg.state f j := by
  induction j with
  | zero => simp [QSearch.state]
  | succ j ih =>
    simp only [QSearch.state, ih, phaseOracle_not, phaseOracle_smul, smul_smul,
      Matrix.mulVec_smul]
    rw [pow_succ]

/-- For any `QSearch` algorithm and any predicate `f`, the acceptance probabilities on `f` and
its complement `¬ f` sum to `1`. -/
theorem QSearch_accept_add_not {N a : ℕ} (alg : QSearch N a) (f : Fin N → Prop) :
    alg.accept f + alg.accept (fun x => ¬ f x) = 1 := by
  have hnorm : ∀ i, Complex.normSq (alg.state (fun x => ¬ f x) alg.q i) =
      Complex.normSq (alg.state f alg.q i) := by
    intro i
    rw [QSearch_state_not, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
    have h1 : Complex.normSq ((-1 : ℂ) ^ alg.q) = 1 := by
      induction alg.q with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Complex.normSq_mul, ih, Complex.normSq_neg, Complex.normSq_one, mul_one]
    rw [h1, one_mul]
  unfold QSearch.accept
  simp_rw [hnorm]
  rw [← Finset.sum_add_distrib]
  have hpoint : ∀ i : Fin N × Fin a,
      (if f i.1 then Complex.normSq (alg.state f alg.q i) else 0) +
        (if ¬ f i.1 then Complex.normSq (alg.state f alg.q i) else 0) =
        Complex.normSq (alg.state f alg.q i) := by
    intro i
    by_cases h : f i.1 <;> simp [h]
  simp_rw [hpoint]
  exact QSearch_state_norm alg f alg.q


/-! ### Polynomial method and refutation of the deterministic single-algorithm clause -/

private noncomputable def indC {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Prop) : ℂ :=
  if ∀ k ∈ S, f k then 1 else 0

private noncomputable def indR {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Prop) : ℝ :=
  if ∀ k ∈ S, f k then 1 else 0

private theorem indC_empty {N : ℕ} (f : Fin N → Prop) : indC (∅ : Finset (Fin N)) f = 1 := by
  simp [indC]

private theorem indC_step {N : ℕ} (k : Fin N) (S : Finset (Fin N)) (f : Fin N → Prop) :
    (if f k then (-1 : ℂ) else 1) * indC S f = indC S f - 2 * indC (insert k S) f := by
  unfold indC
  by_cases hS : ∀ x ∈ S, f x
  · by_cases hk : f k
    · have hins : ∀ x ∈ insert k S, f x := (Finset.forall_mem_insert k S f).mpr ⟨hk, hS⟩
      rw [ite_eq_left hk, ite_eq_left hS, ite_eq_left hins]
      ring
    · have hins : ¬ ∀ x ∈ insert k S, f x :=
        fun h => hk ((Finset.forall_mem_insert k S f).mp h).1
      rw [ite_eq_right hk, ite_eq_left hS, ite_eq_right hins]
      ring
  · have hins : ¬ ∀ x ∈ insert k S, f x :=
      fun h => hS ((Finset.forall_mem_insert k S f).mp h).2
    rw [ite_eq_right hS, ite_eq_right hins]
    ring

private theorem indC_mul {N : ℕ} (S₁ S₂ : Finset (Fin N)) (f : Fin N → Prop) :
    indC S₁ f * indC S₂ f = indC (S₁ ∪ S₂) f := by
  unfold indC
  by_cases h₁ : ∀ k ∈ S₁, f k
  · by_cases h₂ : ∀ k ∈ S₂, f k
    · have hu : ∀ k ∈ S₁ ∪ S₂, f k := Finset.forall_mem_union.mpr ⟨h₁, h₂⟩
      rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left hu]
      ring
    · have hu : ¬ ∀ k ∈ S₁ ∪ S₂, f k := fun h => h₂ (Finset.forall_mem_union.mp h).2
      rw [ite_eq_right h₂, ite_eq_right hu]
      ring
  · have hu : ¬ ∀ k ∈ S₁ ∪ S₂, f k := fun h => h₁ (Finset.forall_mem_union.mp h).1
    rw [ite_eq_right h₁, ite_eq_right hu]
    ring

private theorem star_indC {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Prop) :
    star (indC S f) = indC S f := by
  unfold indC
  split_ifs <;> simp

private theorem re_mul_indC {N : ℕ} (z : ℂ) (S : Finset (Fin N)) (f : Fin N → Prop) :
    (z * indC S f).re = z.re * indR S f := by
  unfold indC indR
  split_ifs <;> simp

private theorem if_mul_indR {N : ℕ} (k : Fin N) (S : Finset (Fin N)) (f : Fin N → Prop)
    (r : ℝ) :
    (if f k then r * indR S f else 0) = r * indR (insert k S) f := by
  unfold indR
  by_cases hk : f k
  · by_cases hS : ∀ x ∈ S, f x
    · have hins : ∀ x ∈ insert k S, f x := (Finset.forall_mem_insert k S f).mpr ⟨hk, hS⟩
      rw [ite_eq_left hk, ite_eq_left hS, ite_eq_left hins]
    · have hins : ¬ ∀ x ∈ insert k S, f x :=
        fun h => hS ((Finset.forall_mem_insert k S f).mp h).2
      rw [ite_eq_left hk, ite_eq_right hS, ite_eq_right hins]
  · have hins : ¬ ∀ x ∈ insert k S, f x :=
      fun h => hk ((Finset.forall_mem_insert k S f).mp h).1
    rw [ite_eq_right hk, ite_eq_right hins]
    ring

private theorem QSearch_state_poly {N a : ℕ} (alg : QSearch N a) (j : ℕ) :
    ∃ c : (Fin N × Fin a) → Finset (Fin N) → ℂ,
      (∀ i S, j < S.card → c i S = 0) ∧
      ∀ f i, alg.state f j i = ∑ S : Finset (Fin N), c i S * indC S f := by
  induction j with
  | zero =>
    refine ⟨fun i S => if S = ∅ then alg.init i else 0, ?_, ?_⟩
    · intro i S hS
      have hne : S ≠ ∅ := by intro h; subst h; simp at hS
      simp [hne]
    · intro f i
      rw [Finset.sum_eq_single (∅ : Finset (Fin N))]
      · simp [QSearch.state, indC_empty]
      · intro S _ hS; simp [hS]
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ j ih =>
    obtain ⟨c, hdeg, heval⟩ := ih
    let c' : (Fin N × Fin a) → Finset (Fin N) → ℂ := fun l T =>
      c l T - ∑ S ∈ Finset.univ.filter (fun S => insert l.1 S = T), (2 : ℂ) * c l S
    have hc'_deg : ∀ l T, j + 1 < T.card → c' l T = 0 := by
      intro l T hT
      have h1 : c l T = 0 := hdeg l T (by omega)
      have h2 : ∑ S ∈ Finset.univ.filter (fun S => insert l.1 S = T), (2 : ℂ) * c l S = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        have hins : insert l.1 S = T := (Finset.mem_filter.mp hS).2
        have hcard : T.card ≤ S.card + 1 := by
          rw [← hins]; exact Finset.card_insert_le l.1 S
        rw [hdeg l S (by omega), mul_zero]
      simp [c', h1, h2]
    have hc'_eval : ∀ f l, phaseOracle f (alg.state f j) l =
        ∑ T : Finset (Fin N), c' l T * indC T f := by
      intro f l
      have hpo : phaseOracle f (alg.state f j) l =
          (if f l.1 then (-1 : ℂ) else 1) * alg.state f j l := by
        unfold phaseOracle; split_ifs <;> ring
      rw [hpo, heval f l, Finset.mul_sum]
      have hstep : ∀ S : Finset (Fin N),
          (if f l.1 then (-1 : ℂ) else 1) * (c l S * indC S f) =
            c l S * indC S f - (2 * c l S) * indC (insert l.1 S) f := by
        intro S
        calc (if f l.1 then (-1 : ℂ) else 1) * (c l S * indC S f)
            = c l S * ((if f l.1 then (-1 : ℂ) else 1) * indC S f) := by ring
          _ = c l S * (indC S f - 2 * indC (insert l.1 S) f) := by rw [indC_step]
          _ = c l S * indC S f - (2 * c l S) * indC (insert l.1 S) f := by ring
      simp_rw [hstep, Finset.sum_sub_distrib]
      have hfib : ∑ S : Finset (Fin N), (2 * c l S) * indC (insert l.1 S) f =
          ∑ T : Finset (Fin N),
            (∑ S ∈ Finset.univ.filter (fun S => insert l.1 S = T), 2 * c l S) * indC T f := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun S => insert l.1 S) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [(Finset.mem_filter.mp hS).2]
      rw [hfib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [c', sub_mul]
    refine ⟨fun i T =>
        ∑ l : Fin N × Fin a, (alg.U j : Matrix (Fin N × Fin a) (Fin N × Fin a) ℂ) i l * c' l T,
      ?_, ?_⟩
    · intro i T hT
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hc'_deg l T hT, mul_zero]
    · intro f i
      simp only [QSearch.state, Matrix.mulVec, dotProduct]
      simp_rw [hc'_eval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring

private theorem QSearch_accept_poly {N a : ℕ} (alg : QSearch N a) :
    ∃ w : Finset (Fin N) → ℝ,
      (∀ T, 2 * alg.q + 1 < T.card → w T = 0) ∧
      ∀ f, alg.accept f = ∑ T : Finset (Fin N), w T * indR T f := by
  obtain ⟨c, hdeg, heval⟩ := QSearch_state_poly alg alg.q
  let g : ((Fin N × Fin a) × Finset (Fin N) × Finset (Fin N)) → Finset (Fin N) :=
    fun p => insert p.1.1 (p.2.1 ∪ p.2.2)
  let coeff : ((Fin N × Fin a) × Finset (Fin N) × Finset (Fin N)) → ℝ :=
    fun p => (star (c p.1 p.2.1) * c p.1 p.2.2).re
  refine ⟨fun T => ∑ p ∈ Finset.univ.filter (fun p => g p = T), coeff p, ?_, ?_⟩
  · intro T hT
    refine Finset.sum_eq_zero fun p hp => ?_
    have hgp : insert p.1.1 (p.2.1 ∪ p.2.2) = T := (Finset.mem_filter.mp hp).2
    have hcard : T.card ≤ p.2.1.card + p.2.2.card + 1 := by
      rw [← hgp]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
    have hbig : alg.q < p.2.1.card ∨ alg.q < p.2.2.card := by omega
    rcases hbig with h1 | h2
    · simp [coeff, hdeg p.1 p.2.1 h1]
    · simp [coeff, hdeg p.1 p.2.2 h2]
  · intro f
    have hnorm : ∀ i : Fin N × Fin a,
        Complex.normSq (alg.state f alg.q i) =
          ∑ S₁ : Finset (Fin N), ∑ S₂ : Finset (Fin N),
            (star (c i S₁) * c i S₂).re * indR (S₁ ∪ S₂) f := by
      intro i
      have hc : (Complex.normSq (alg.state f alg.q i) : ℂ) =
          ∑ S₁ : Finset (Fin N), ∑ S₂ : Finset (Fin N),
            (star (c i S₁) * c i S₂) * indC (S₁ ∪ S₂) f := by
        rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, heval f i,
          star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S₂ _ => ?_
        rw [star_mul', star_indC, ← indC_mul]
        ring
      have hre := congrArg Complex.re hc
      simp only [Complex.ofReal_re, Complex.re_sum, re_mul_indC] at hre
      exact hre
    have hacc : alg.accept f =
        ∑ p : (Fin N × Fin a) × Finset (Fin N) × Finset (Fin N),
          coeff p * indR (g p) f := by
      unfold QSearch.accept
      simp_rw [hnorm]
      have h1 : ∀ i : Fin N × Fin a,
          (if f i.1 then ∑ S₁ : Finset (Fin N), ∑ S₂ : Finset (Fin N),
            (star (c i S₁) * c i S₂).re * indR (S₁ ∪ S₂) f else 0) =
          ∑ S₁ : Finset (Fin N), ∑ S₂ : Finset (Fin N),
            (star (c i S₁) * c i S₂).re * indR (insert i.1 (S₁ ∪ S₂)) f := by
        intro i
        by_cases hf : f i.1
        · simp only [hf, ite_true]
          refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
          rw [← if_mul_indR]
          simp only [hf, ite_true]
        · simp only [hf, ite_false]
          symm
          refine Finset.sum_eq_zero fun S₁ _ => Finset.sum_eq_zero fun S₂ _ => ?_
          rw [← if_mul_indR]
          simp only [hf, ite_false]
      simp_rw [h1]
      symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hacc]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := g) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]

private theorem card_powersetCard_filter_subset_mul {N : ℕ} (S : Finset (Fin N)) (t : ℕ) :
    (((Finset.univ : Finset (Fin N)).powersetCard t).filter (S ⊆ ·)).card * N.choose S.card =
      N.choose t * t.choose S.card := by
  by_cases hst : S.card ≤ t
  · rw [Finset.card_filter_powersetCard_subset S Finset.univ t (Finset.subset_univ S) hst]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Nat.mul_comm, ← Nat.choose_mul hst]
  · have hlt : t < S.card := by omega
    have hempty : ((Finset.univ : Finset (Fin N)).powersetCard t).filter (S ⊆ ·) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun A hA hSA => ?_
      have hcard : A.card = t := (Finset.mem_powersetCard.mp hA).2
      have := Finset.card_le_card hSA
      omega
    rw [hempty, Finset.card_empty, Nat.zero_mul, Nat.choose_eq_zero_of_lt hlt, Nat.mul_zero]

private noncomputable def choosePoly (s : ℕ) : Polynomial ℝ :=
  Polynomial.C ((s.factorial : ℝ)⁻¹) *
    ∏ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℝ))

private theorem prod_range_X_sub_C_natDegree_le (s : ℕ) :
    (∏ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℝ))).natDegree ≤ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ]
    exact Polynomial.natDegree_mul_le_of_le ih (Polynomial.natDegree_X_sub_C_le (s : ℝ))

private theorem choosePoly_natDegree_le (s : ℕ) : (choosePoly s).natDegree ≤ s := by
  unfold choosePoly
  exact (Polynomial.natDegree_C_mul_le ((s.factorial : ℝ)⁻¹)
    (∏ r ∈ Finset.range s, (Polynomial.X - Polynomial.C (r : ℝ)))).trans
    (prod_range_X_sub_C_natDegree_le s)

private theorem card_filter_univ_eq {N : ℕ} (f : Fin N → Prop) {inst : DecidablePred f}
    (S : Finset (Fin N)) (h : ∀ x, f x ↔ x ∈ S) :
    (@Finset.filter (Fin N) f inst Finset.univ).card = S.card := by
  congr 1
  ext x
  rw [@Finset.mem_filter (Fin N) f inst Finset.univ x]
  simp [h]

private theorem prod_range_sub_eq_descFactorial (t s : ℕ) :
    ∏ r ∈ Finset.range s, ((t : ℝ) - (r : ℝ)) = (t.descFactorial s : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases h : s ≤ t
    · rw [Nat.cast_mul, Nat.cast_sub h]
      ring
    · have hlt : t < s := by omega
      have h0 : t.descFactorial s = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [h0]

private theorem choosePoly_eval_nat (s t : ℕ) :
    (choosePoly s).eval (t : ℝ) = (t.choose s : ℝ) := by
  unfold choosePoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [prod_range_sub_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hfac : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  field_simp [hfac]

private theorem QSearch_symm_poly {N a : ℕ} (alg : QSearch N a) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 2 * alg.q + 1 ∧
      ∀ t : ℕ, t ≤ N →
        (N.choose t : ℝ) * P.eval (t : ℝ) =
          ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
            alg.accept (fun x => x ∈ A) := by
  obtain ⟨w, hdeg, heval⟩ := QSearch_accept_poly alg
  refine ⟨∑ T : Finset (Fin N),
      Polynomial.C (w T / (N.choose T.card : ℝ)) * choosePoly T.card, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun T _ => ?_
    by_cases hT : 2 * alg.q + 1 < T.card
    · simp [hdeg T hT]
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((choosePoly_natDegree_le T.card).trans (by omega))
  · intro t ht
    have hev : (∑ T : Finset (Fin N),
        Polynomial.C (w T / (N.choose T.card : ℝ)) * choosePoly T.card).eval (t : ℝ) =
        ∑ T : Finset (Fin N), (w T / (N.choose T.card : ℝ)) * (t.choose T.card : ℝ) := by
      have h1 : (Polynomial.evalRingHom (t : ℝ))
          (∑ T : Finset (Fin N), Polynomial.C (w T / (N.choose T.card : ℝ)) * choosePoly T.card) =
          ∑ T : Finset (Fin N), (Polynomial.evalRingHom (t : ℝ))
            (Polynomial.C (w T / (N.choose T.card : ℝ)) * choosePoly T.card) :=
        map_sum (Polynomial.evalRingHom (t : ℝ)) _ _
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        choosePoly_eval_nat] at h1
      exact h1
    rw [hev, Finset.mul_sum]
    calc ∑ T : Finset (Fin N),
            (N.choose t : ℝ) * ((w T / (N.choose T.card : ℝ)) * (t.choose T.card : ℝ))
        = ∑ T : Finset (Fin N),
            w T * ((((Finset.univ : Finset (Fin N)).powersetCard t).filter (T ⊆ ·)).card : ℝ) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          have hTle : T.card ≤ N := by simpa using Finset.card_le_univ T
          have hchoose : (N.choose T.card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos hTle).ne'
          have hcnt : ((((Finset.univ : Finset (Fin N)).powersetCard t).filter (T ⊆ ·)).card : ℝ) *
              (N.choose T.card : ℝ) = (N.choose t : ℝ) * (t.choose T.card : ℝ) := by
            exact_mod_cast card_powersetCard_filter_subset_mul T t
          calc (N.choose t : ℝ) * ((w T / (N.choose T.card : ℝ)) * (t.choose T.card : ℝ))
              = w T * (((N.choose t : ℝ) * (t.choose T.card : ℝ)) / (N.choose T.card : ℝ)) := by
                ring
            _ = w T * ((((Finset.univ : Finset (Fin N)).powersetCard t).filter
                  (T ⊆ ·)).card : ℝ) := by
                rw [← hcnt, mul_div_cancel_right₀ _ hchoose]
      _ = ∑ T : Finset (Fin N),
            ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
              w T * indR T (fun x => x ∈ A) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          have hfilt : ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
              w T * indR T (fun x => x ∈ A) =
              ∑ A ∈ ((Finset.univ : Finset (Fin N)).powersetCard t).filter (T ⊆ ·), w T := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun A _ => ?_
            unfold indR
            have hiff : (∀ k ∈ T, k ∈ A) ↔ T ⊆ A := Iff.rfl
            by_cases hsub : T ⊆ A <;> simp [hiff, hsub]
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
            ∑ T : Finset (Fin N), w T * indR T (fun x => x ∈ A) := Finset.sum_comm
      _ = ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
            alg.accept (fun x => x ∈ A) := by
          refine Finset.sum_congr rfl fun A _ => (heval (fun x => x ∈ A)).symm

/-- For every positive constant `C`, there is a search size `N > 0` for which no fixed single
quantum search algorithm satisfies `BBHTAt C N (1 / 4)`. -/
theorem not_BBHTAt_quarter (C : ℝ) (_hC : 0 < C) :
    ∃ N : ℕ, 0 < N ∧ ¬ BBHTAt C N (1 / 4) := by
  let qmax : ℕ := ⌈2 * C⌉₊
  let N : ℕ := 4 * (2 * qmax + 2)
  refine ⟨N, by omega, ?_⟩
  rintro ⟨a, alg, hq, hacc⟩
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hqle : alg.q ≤ qmax := by
    have h1 : (alg.q : ℝ) ≤ 2 * C := by
      rw [hsqrt] at hq
      linarith
    have h2 : 2 * C ≤ (qmax : ℝ) := Nat.le_ceil _
    exact_mod_cast h1.trans h2
  obtain ⟨P, hdeg, hsymm⟩ := QSearch_symm_poly alg
  have hP0 : P.eval 0 = 0 := by
    have h0 := hsymm 0 (Nat.zero_le N)
    simp only [Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Finset.powersetCard_zero, Finset.sum_singleton] at h0
    have hnone : alg.accept (fun x => x ∈ (∅ : Finset (Fin N))) = 0 :=
      alg.accept_of_none _ (by simp)
    exact h0.trans hnone
  have hPmid : ∀ t ∈ Finset.Icc (2 * qmax + 2) (6 * qmax + 6), P.eval (t : ℝ) = 1 / 2 := by
    intro t ht
    have hlo : 2 * qmax + 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have hhi : t ≤ 6 * qmax + 6 := (Finset.mem_Icc.mp ht).2
    have htN : t ≤ N := by omega
    have hall : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
        alg.accept (fun x => x ∈ A) = 1 / 2 := by
      intro A hA
      have hcardA : A.card = t := (Finset.mem_powersetCard.mp hA).2
      have hNcast : (N : ℝ) = 4 * ((2 * qmax + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show N = 4 * (2 * qmax + 2) from rfl)
      have ha1 : 1 / 2 ≤ alg.accept (fun x => x ∈ A) := by
        apply hacc (fun x => x ∈ A)
        rw [card_filter_univ_eq (fun x => x ∈ A) A (fun _ => Iff.rfl), hcardA]
        have hge : ((2 * qmax + 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hlo
        linarith
      have ha2 : 1 / 2 ≤ alg.accept (fun x => ¬ x ∈ A) := by
        apply hacc (fun x => ¬ x ∈ A)
        rw [card_filter_univ_eq (fun x => ¬ x ∈ A) Aᶜ (fun x => by simp)]
        have hcomp : Aᶜ.card = N - t := by
          rw [Finset.card_compl, Fintype.card_fin, hcardA]
        rw [hcomp]
        have hge : ((2 * qmax + 2 : ℕ) : ℝ) ≤ ((N - t : ℕ) : ℝ) := by
          exact_mod_cast (show 2 * qmax + 2 ≤ N - t by omega)
        linarith
      have hsum := QSearch_accept_add_not alg (fun x => x ∈ A)
      linarith
    have hst := hsymm t htN
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hst
    have hpos : (N.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htN).ne'
    exact mul_left_cancel₀ hpos hst
  let R : Polynomial ℝ := P - Polynomial.C (1 / 2 : ℝ)
  have hRdeg : R.natDegree ≤ 2 * alg.q + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_C]
    omega
  have hRzero : R = 0 := by
    by_contra hne
    let S : Finset ℝ :=
      (Finset.Icc (2 * qmax + 2) (6 * qmax + 6)).image (fun t : ℕ => (t : ℝ))
    have hsub : S ⊆ R.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp [R, hPmid t ht]
    have hScard : S.card = 4 * qmax + 5 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.cast_inj.mp h), Nat.card_Icc]
      omega
    have hle : S.card ≤ R.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' R))
    omega
  have hR0 : R.eval 0 = 0 := by rw [hRzero, Polynomial.eval_zero]
  simp only [R, Polynomial.eval_sub, Polynomial.eval_C, hP0] at hR0
  norm_num at hR0

/-- The deterministic single-algorithm hypothesis `QuantumSieveRun.BBHT C` is false for every
real constant `C`. -/
theorem BBHT_old_false (C : ℝ) : ¬ BBHT C := by
  intro hB
  obtain ⟨N, hN, hnot⟩ := not_BBHTAt_quarter C hB.1
  exact hnot (hB.2 N (1 / 4) hN (by norm_num) (by norm_num))


/-! ### Randomized search families -/

/-- A randomized quantum search algorithm over `Fin N` with workspace dimension `a`:
a nonempty finite family of `m` quantum search algorithms, evaluated as one direct uniform
sample followed by three independent uniform random draws from the family. -/
structure RandSearch (N a : ℕ) where
  m : ℕ
  hm : 0 < m
  alg : Fin m → QSearch N a

/-- Success probability of one uniform direct sample from `Fin N`. -/
noncomputable def RandSearch.sample {N a : ℕ} (_R : RandSearch N a) (f : Fin N → Prop) : ℝ :=
  ((Finset.univ.filter f).card : ℝ) / (N : ℝ)

/-- Average acceptance probability of one uniformly random round over the family. -/
noncomputable def RandSearch.avg {N a : ℕ} (R : RandSearch N a) (f : Fin N → Prop) : ℝ :=
  (∑ j : Fin R.m, (R.alg j).accept f) / (R.m : ℝ)

/-- Acceptance probability of one direct sample followed by three independent uniform random
rounds from the family. -/
noncomputable def RandSearch.accept {N a : ℕ} (R : RandSearch N a) (f : Fin N → Prop) : ℝ :=
  1 - (1 - R.sample f) * (1 - R.avg f) ^ 3

/-- Maximum number of oracle uses among the members of the family. -/
def RandSearch.maxQ {N a : ℕ} (R : RandSearch N a) : ℕ :=
  Finset.univ.sup (fun j : Fin R.m => (R.alg j).q)

/-- Total worst-case number of oracle uses across the three random rounds (the direct sample
uses no oracle calls). -/
def RandSearch.cost {N a : ℕ} (R : RandSearch N a) : ℕ :=
  3 * R.maxQ

theorem RandSearch.sample_nonneg {N a : ℕ} (R : RandSearch N a) (f : Fin N → Prop) :
    0 ≤ R.sample f := by
  unfold RandSearch.sample
  positivity

theorem RandSearch.sample_le_one {N a : ℕ} (R : RandSearch N a) (f : Fin N → Prop) :
    R.sample f ≤ 1 := by
  unfold RandSearch.sample
  by_cases hN : N = 0
  · subst hN; simp
  · rw [div_le_one (by positivity)]
    have hle : (Finset.univ.filter f).card ≤ N := by
      calc (Finset.univ.filter f).card ≤ (Finset.univ : Finset (Fin N)).card :=
            Finset.card_filter_le _ _
        _ = N := by simp
    exact_mod_cast hle

theorem RandSearch.avg_nonneg {N a : ℕ} (R : RandSearch N a) (f : Fin N → Prop) :
    0 ≤ R.avg f := by
  unfold RandSearch.avg
  exact div_nonneg (Finset.sum_nonneg fun j _ => QSearch_accept_nonneg (R.alg j) f)
    (Nat.cast_nonneg R.m)

theorem RandSearch.avg_le_one {N a : ℕ} (R : RandSearch N a) (f : Fin N → Prop) :
    R.avg f ≤ 1 := by
  unfold RandSearch.avg
  have hm : (0 : ℝ) < (R.m : ℝ) := Nat.cast_pos.mpr R.hm
  rw [div_le_one hm]
  calc ∑ j : Fin R.m, (R.alg j).accept f
      ≤ ∑ _j : Fin R.m, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => QSearch_accept_le_one (R.alg j) f
    _ = (R.m : ℝ) := by simp

/-- If the average acceptance probability of one random round is at least `1/4`, then
one direct sample and three independent random rounds accept with probability at least
`37/64 ≥ 1/2`. -/
theorem accept_ge_of_avg {N a : ℕ} (R : RandSearch N a) (f : Fin N → Prop)
    (havg : 1 / 4 ≤ R.avg f) : 1 / 2 ≤ R.accept f := by
  unfold RandSearch.accept
  have hs0 : 0 ≤ R.sample f := R.sample_nonneg f
  have ha1 : R.avg f ≤ 1 := R.avg_le_one f
  have hsub : 0 ≤ 1 - R.avg f := by linarith
  have hcube : (1 - R.avg f) ^ 3 ≤ (3 / 4 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hsub (by linarith) 3
  have hprod : (1 - R.sample f) * (1 - R.avg f) ^ 3 ≤ 1 * (3 / 4 : ℝ) ^ 3 := by
    calc (1 - R.sample f) * (1 - R.avg f) ^ 3
        ≤ 1 * (1 - R.avg f) ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hsub 3)
      _ ≤ 1 * (3 / 4 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hcube (by norm_num)
  linarith [show (1 : ℝ) * (3 / 4 : ℝ) ^ 3 = 27 / 64 by norm_num]

/-- If the direct sample succeeds with probability at least `3/4`, then the combined
randomized search accepts with probability at least `3/4`. -/
theorem accept_ge_of_sample {N a : ℕ} (R : RandSearch N a) (f : Fin N → Prop)
    (hs : 3 / 4 ≤ R.sample f) : 3 / 4 ≤ R.accept f := by
  unfold RandSearch.accept
  have hs1 : R.sample f ≤ 1 := R.sample_le_one f
  have ha0 : 0 ≤ R.avg f := R.avg_nonneg f
  have ha1 : R.avg f ≤ 1 := R.avg_le_one f
  have hsub : 0 ≤ 1 - R.avg f := by linarith
  have hcube : (1 - R.avg f) ^ 3 ≤ 1 := pow_le_one₀ hsub (by linarith)
  have hprod : (1 - R.sample f) * (1 - R.avg f) ^ 3 ≤ 1 / 4 := by
    calc (1 - R.sample f) * (1 - R.avg f) ^ 3
        ≤ (1 - R.sample f) * 1 := mul_le_mul_of_nonneg_left hcube (by linarith)
      _ ≤ 1 / 4 := by linarith
  linarith

/-- When no element is marked, the randomized search never accepts. -/
theorem accept_none {N a : ℕ} (R : RandSearch N a) (f : Fin N → Prop)
    (h : ∀ i, ¬ f i) : R.accept f = 0 := by
  have hs : R.sample f = 0 := by
    unfold RandSearch.sample
    have hf : Finset.univ.filter f = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ => h i
    simp [hf]
  have ha : R.avg f = 0 := by
    unfold RandSearch.avg
    have hsum : ∑ j : Fin R.m, (R.alg j).accept f = 0 :=
      Finset.sum_eq_zero fun j _ => (R.alg j).accept_of_none f h
    simp [hsum]
  simp [RandSearch.accept, hs, ha]

/-- Randomized search over `Fin N` with a known lower bound `p` on the marked fraction:
a finite family of quantum search algorithms with total three-round oracle cost at most
`C / √p` whose combined acceptance probability is at least `1/2` for every marked set
with at least `p N` elements. -/
def BBHTRandAt (C : ℝ) (N : ℕ) (p : ℝ) : Prop :=
  ∃ (a : ℕ) (R : RandSearch N a), (R.cost : ℝ) ≤ C / Real.sqrt p ∧
    ∀ f : Fin N → Prop, p * (N : ℝ) ≤ ((Finset.univ.filter f).card : ℝ) → 1 / 2 ≤ R.accept f

/-- Cutoff randomized search bound of [3, Lemma 2 and Theorem 3]:
for every positive search size `N` and marked-fraction lower bound `p ∈ (0, 1]`, there is
a finite family of quantum search algorithms whose three-round oracle cost is at most
`C / √p` and whose combined acceptance probability (one direct uniform sample and three
independent uniformly random rounds) is at least `1/2` for every marked set with at least
`p N` elements. By [3, Lemma 2], a uniformly random iteration count below `m ≥ 1 / sin(2 θ)`
succeeds with probability at least `1/4`, giving combined miss probability at most
`(1 - s) (3/4)^3 ≤ 27/64` and acceptance at least `37/64 ≥ 1/2`, while the direct sample
covers the dense regime `s ≥ 3/4`. -/
def BBHTRand (C : ℝ) : Prop :=
  0 < C ∧ ∀ (N : ℕ) (p : ℝ), 0 < N → 0 < p → p ≤ 1 → BBHTRandAt C N p


/-! ### Randomized run-cost theorems -/

/-- Randomized amplitude amplification over the runs. Under `BBHTRand C`, if the field has
at least twice as many elements as the degree bound, there is a randomized search family
over `(partition, field values)` with total oracle cost at most `C / √(P / 2)` that accepts
with probability at least `1/2` whenever a fraction `P` of partitions is admissible for a
solution, and accepts with probability `0` when no solution exists. -/
theorem search_runs_rand {Ω W : Type} [Fintype Ω] [Fintype W] {L M d : ℕ}
    {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (R : RunModel Ω W L M d) (C : ℝ) (hB : BBHTRand C) (P : ℝ) (hP0 : 0 < P)
    (hP1 : P ≤ 1) (hF : 2 * d ≤ Fintype.card F) [Nonempty Ω] :
    ∃ (a : ℕ) (S : RandSearch (Fintype.card (Ω × (Fin M → F))) a),
      (S.cost : ℝ) ≤ C / Real.sqrt (P / 2) ∧
      (AdmFrac R P → 1 / 2 ≤ S.accept (markFun (F := F) R)) ∧
      ((∀ w, ¬ R.Sol w) → S.accept (markFun (F := F) R) = 0) := by
  have hN : 0 < Fintype.card (Ω × (Fin M → F)) := Fintype.card_pos
  obtain ⟨a, S, hq, hacc⟩ := hB.2 _ (P / 2) hN (by positivity) (by linarith)
  refine ⟨a, S, hq, ?_, ?_⟩
  · intro hA
    apply hacc
    rw [card_markFun]
    have := marked_fraction R P hA hF
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    exact this
  · intro h
    apply accept_none
    intro i hi
    exact not_runBit_of_no_solution R h _ _ hi

/-- Randomized Hamiltonicity run cost. For every even `n ≥ 6` there is `m < n / 2`, with
`L = n / 2 + m` labels, such that under `BBHTRand C` and a characteristic-two field with
at least twice as many elements as each degree bound, there is a randomized search family
over `(partition, field values)` whose total oracle cost `c` satisfies
`c · 2^L ≤ C √2 (n + 1)^3 (8/3)^(n/2)`, accepting with probability at least `1/2` when a
solution exists and with probability `0` when none exists. -/
theorem ham_run_cost_rand {F : Type*} [Field F] [CharP F 2] [Fintype F] (C : ℝ)
    (hB : BBHTRand C) (n : ℕ) [NeZero n] (hn : 6 ≤ n) (he : Even n) (W : ℕ → Type)
    [∀ m, Fintype (W m)] (M d : ℕ → ℕ)
    (R : ∀ m, RunModel (Halves n) (W m) (n / 2 + m) (M m) (d m))
    (hF : ∀ m, 2 * d m ≤ Fintype.card F)
    (hadm : ∀ m, m < n / 2 → (∃ w, (R m).Sol w) →
      ∃ w, (R m).Sol w ∧ ∀ π, (R m).Adm π w ↔ QuantumSieveAll.arcsInside π.1 = m) :
    ∃ m, m < n / 2 ∧
      ∃ (a : ℕ) (S : RandSearch (Fintype.card (Halves n × (Fin (M m) → F))) a),
        (S.cost : ℝ) * 2 ^ (n / 2 + m) ≤
          C * Real.sqrt 2 * (((n : ℝ) + 1) ^ 3 * (8 / 3 : ℝ) ^ (n / 2)) ∧
        ((∃ w, (R m).Sol w) → 1 / 2 ≤ S.accept (markFun (F := F) (R m))) ∧
        ((∀ w, ¬ (R m).Sol w) → S.accept (markFun (F := F) (R m)) = 0) := by
  obtain ⟨m, hm, hcost⟩ := QuantumSieveAll.hamiltonicity_cost_all n hn he
  obtain ⟨hP0, hP1⟩ := QuantumSieveAll.hamP_pos_le_one n m he (by omega) hm
  have hne : Nonempty (Halves n) := by
    have : 0 < Fintype.card (Halves n) := by
      rw [card_halves]
      obtain ⟨k, hk⟩ := he
      exact Nat.choose_pos (by omega)
    exact Fintype.card_pos_iff.mp this
  have hC : 0 ≤ C := hB.1.le
  obtain ⟨a, S, hq, hacc, hnone⟩ := search_runs_rand (F := F) (R m) C hB _ hP0 hP1 (hF m)
  refine ⟨m, hm, a, S, ?_, ?_, hnone⟩
  · refine cost_step _ C _ _ _ (by positivity) hq hP0 hC (by positivity) ?_
    have hsq : (((2 : ℝ) ^ (n / 2 + m)) ^ 2) = 4 ^ (n / 2 + m) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hn2 : (((n : ℝ) + 1) ^ 3 * (8 / 3 : ℝ) ^ (n / 2)) ^ 2 =
        ((n : ℝ) + 1) ^ 6 * (8 / 3 : ℝ) ^ n := by
      obtain ⟨k, hk⟩ := he
      rw [mul_pow, ← pow_mul, ← pow_mul, show n = 2 * (n / 2) by omega]
      congr 2
      omega
    rw [hsq, hn2]
    exact hcost
  · rintro ⟨w, hw⟩
    obtain ⟨w₀, h₀, ha⟩ := hadm m hm ⟨w, hw⟩
    exact hacc (ham_adm_frac n he m hm (R m) w₀ h₀ ha)

/-- Randomized k-path run cost. For `k = 6 t`, `t ≥ 1`, and a run model with `L = 4 t`
labels satisfying the probability hypothesis [2, Lemma 7], under `BBHTRand C` there is a
randomized search family over `(partition, field values)` whose total oracle cost `c`
satisfies `c · 2^L ≤ C √3 (3 t + 1) (8/3)^(3 t)`, accepting with probability at least `1/2`
when a solution exists and with probability `0` when none exists. -/
theorem kpath_run_cost_rand {F : Type*} [Field F] [CharP F 2] [Fintype F] (C : ℝ)
    (hB : BBHTRand C) (t : ℕ) (ht : 1 ≤ t) {Ω W : Type} [Fintype Ω] [Fintype W]
    [Nonempty Ω] {M d : ℕ} (R : RunModel Ω W (4 * t) M d)
    (hF : 2 * d ≤ Fintype.card F) (hL7 : KPathLemma7 R t) :
    ∃ (a : ℕ) (S : RandSearch (Fintype.card (Ω × (Fin M → F))) a),
      (S.cost : ℝ) * 2 ^ (4 * t) ≤
        C * Real.sqrt 3 * (((3 * t : ℝ) + 1) * (8 / 3 : ℝ) ^ (3 * t)) ∧
      ((∃ w, R.Sol w) → 1 / 2 ≤ S.accept (markFun (F := F) R)) ∧
      ((∀ w, ¬ R.Sol w) → S.accept (markFun (F := F) R) = 0) := by
  have hP0 := kpathP_pos t ht
  have hC : 0 ≤ C := hB.1.le
  obtain ⟨a, S, hq, hacc, hnone⟩ :=
    search_runs_rand (F := F) R C hB _ hP0 (kpathP_le_one t) hF
  refine ⟨a, S, ?_, ?_, hnone⟩
  · have key := cost_step (S.cost : ℝ) C (kpathP t)
      (Real.sqrt (3 / 2) * (((3 * t : ℝ) + 1) * (8 / 3 : ℝ) ^ (3 * t))) ((2 : ℝ) ^ (4 * t))
      (by positivity) hq hP0 hC (by positivity) ?_
    · calc _ ≤ C * Real.sqrt 2 * (Real.sqrt (3 / 2) *
            (((3 * t : ℝ) + 1) * (8 / 3 : ℝ) ^ (3 * t))) := key
        _ = _ := by
          rw [← mul_assoc (C * Real.sqrt 2), mul_assoc C, ← Real.sqrt_mul (by norm_num)]
          norm_num
    · have hsq : (((2 : ℝ) ^ (4 * t)) ^ 2) = 4 ^ (4 * t) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hcost := QuantumSieve.kpath_cost t ht
      have hB2 : (Real.sqrt (3 / 2) * (((3 * t : ℝ) + 1) * (8 / 3 : ℝ) ^ (3 * t))) ^ 2 =
          3 / 2 * ((3 * (t : ℝ) + 1) ^ 2) * (8 / 3 : ℝ) ^ (6 * t) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, ← pow_mul]
        ring_nf
      have h1 : (0 : ℝ) < ((3 * t + 1).choose (2 * t) : ℝ) := by
        exact_mod_cast Nat.choose_pos (show 2 * t ≤ 3 * t + 1 by omega)
      have h2 : (0 : ℝ) < ((3 * t - 1).choose t : ℝ) := by
        exact_mod_cast Nat.choose_pos (show t ≤ 3 * t - 1 by omega)
      rw [hsq, hB2, kpathP, div_div_eq_mul_div, div_le_iff₀ (by push_cast; positivity)]
      have e : ((((3 * t + 1).choose (2 * t) * (3 * t - 1).choose t : ℕ) : ℝ)) =
          ((3 * t + 1).choose (2 * t) : ℝ) * ((3 * t - 1).choose t : ℝ) := by push_cast; ring
      rw [e]
      calc (4 : ℝ) ^ (4 * t) * 2 ^ (6 * t)
          ≤ _ := hcost
        _ = _ := by ring
  · rintro ⟨w, hw⟩
    exact hacc hL7


/-! ### Non-vacuity instances -/

/-- Non-vacuity of `BBHTRandAt` at `p = 1`: every element is marked, so a single zero-query
algorithm achieves acceptance `1` via the direct sample with zero oracle cost. -/
theorem BBHTRandAt_one (C : ℝ) (hC : 0 ≤ C) (N : ℕ) (hN : 0 < N) : BBHTRandAt C N 1 := by
  let alg0 : QSearch N 1 :=
    { q := 0
      init := Pi.single (⟨0, hN⟩, 0) 1
      init_norm := by
        rw [Finset.sum_eq_single (⟨0, hN⟩, 0)]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      U := fun _ => 1 }
  let R : RandSearch N 1 := ⟨1, Nat.zero_lt_one, fun _ => alg0⟩
  refine ⟨1, R, ?_, ?_⟩
  · have hmax : R.maxQ = 0 := by
      unfold RandSearch.maxQ
      apply Nat.eq_zero_of_le_zero
      refine Finset.sup_le fun j _ => le_rfl
    simp [RandSearch.cost, hmax, hC]
  · intro f hf
    have hcard : ((Finset.univ.filter f).card : ℝ) = (N : ℝ) := by
      have hle : (Finset.univ.filter f).card ≤ N := by
        calc (Finset.univ.filter f).card ≤ (Finset.univ : Finset (Fin N)).card :=
              Finset.card_filter_le _ _
          _ = N := by simp
      have hle' : ((Finset.univ.filter f).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      linarith
    have hs : R.sample f = 1 := by
      unfold RandSearch.sample
      rw [hcard, div_self (Nat.cast_ne_zero.mpr hN.ne')]
    simp only [RandSearch.accept, hs]
    norm_num

/-- Uniform initial state over `Fin 4 × Fin 1`. -/
noncomputable def init4 : Fin 4 × Fin 1 → ℂ := fun _ => (1 / 2 : ℂ)

private theorem init4_norm : ∑ i : Fin 4 × Fin 1, Complex.normSq (init4 i) = 1 := by
  simp only [init4, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_one]
  norm_num [Complex.normSq_apply]

/-- Diffusion reflection matrix `(2 / 4) J - I` on `Fin 4 × Fin 1`. -/
noncomputable def diff4Mat : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℂ :=
  fun i j => if i = j then -(1 / 2 : ℂ) else (1 / 2 : ℂ)

private theorem diff4Mat_mem_unitaryGroup :
    diff4Mat ∈ Matrix.unitaryGroup (Fin 4 × Fin 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : ∀ i j, star (diff4Mat i j) = diff4Mat i j := by
    intro i j; unfold diff4Mat; split_ifs <;> simp
  ext i k
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    hstar]
  unfold diff4Mat
  have hcard : (Finset.univ : Finset (Fin 4 × Fin 1)).card = 4 := by decide
  by_cases hik : i = k
  · subst hik
    rw [Matrix.one_apply_eq]
    have hterm : ∀ j : Fin 4 × Fin 1,
        (if i = j then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) *
          (if i = j then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) = (1 / 4 : ℂ) := by
      intro j; split_ifs <;> norm_num
    simp_rw [hterm]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  · rw [Matrix.one_apply_ne hik]
    have hdecomp : ∑ j : Fin 4 × Fin 1,
        (if i = j then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) *
          (if k = j then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) =
        ∑ j : Fin 4 × Fin 1,
          ((1 / 4 : ℂ) - (if j = i then (1 / 2 : ℂ) else 0) -
            (if j = k then (1 / 2 : ℂ) else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        have hki : k ≠ j := fun h => hik h.symm
        simp [hki, hki.symm]
        norm_num
      · by_cases hjk : j = k
        · subst hjk
          have hij : i ≠ j := fun h => hji h.symm
          simp [hij, hji]
          norm_num
        · have hij : i ≠ j := fun h => hji h.symm
          have hkj : k ≠ j := fun h => hjk h.symm
          simp [hij, hkj, hji, hjk]
          norm_num
    rw [hdecomp, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, hcard]
    simp only [nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num

/-- Unitary diffusion operator on `Fin 4 × Fin 1`. -/
noncomputable def diff4 : Matrix.unitaryGroup (Fin 4 × Fin 1) ℂ :=
  ⟨diff4Mat, diff4Mat_mem_unitaryGroup⟩

/-- Zero-query uniform sampling algorithm on `Fin 4` with workspace dimension `1`. -/
noncomputable def sample4Alg : QSearch 4 1 where
  q := 0
  init := init4
  init_norm := init4_norm
  U := fun _ => 1

/-- Single-iteration amplitude amplification algorithm on `Fin 4` with workspace dimension `1`. -/
noncomputable def grover4Alg : QSearch 4 1 where
  q := 1
  init := init4
  init_norm := init4_norm
  U := fun _ => diff4

/-- Two-member randomized search family on `Fin 4`: one zero-query direct sample and one
single-query reflection iteration. -/
noncomputable def randSearch4 : RandSearch 4 1 where
  m := 2
  hm := by norm_num
  alg := fun j => if j = 0 then sample4Alg else grover4Alg

private theorem sample4Alg_accept (f : Fin 4 → Prop) :
    sample4Alg.accept f = ((Finset.univ.filter f).card : ℝ) / 4 := by
  change ∑ i : Fin 4 × Fin 1, (if f i.1 then Complex.normSq (init4 i) else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one, init4]
  have hns : Complex.normSq (1 / 2 : ℂ) = (1 / 4 : ℝ) := by norm_num [Complex.normSq_apply]
  simp_rw [hns]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Acceptance probability of one reflection iteration on `Fin 4` as a function of the number
of marked items `t`: `t * ((3 - t) / 2)^2`. -/
theorem grover4Alg_accept (f : Fin 4 → Prop) :
    grover4Alg.accept f =
      ((Finset.univ.filter f).card : ℝ) *
        ((3 - ((Finset.univ.filter f).card : ℝ)) / 2) ^ 2 := by
  set t : ℕ := (Finset.univ.filter f).card with ht
  have hv : ∀ y : Fin 4,
      phaseOracle f init4 (y, 0) = (1 / 2 : ℂ) - if f y then 1 else 0 := by
    intro y
    unfold phaseOracle init4
    split_ifs <;> ring
  have hsumv : ∑ y : Fin 4, phaseOracle f init4 (y, 0) = (2 : ℂ) - (t : ℂ) := by
    simp_rw [hv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← ht]
    push_cast
    ring
  have hstate : ∀ x : Fin 4, f x →
      grover4Alg.state f 1 (x, 0) = (((3 - (t : ℝ)) / 2 : ℝ) : ℂ) := by
    intro x hx
    change ∑ j : Fin 4 × Fin 1, diff4Mat (x, 0) j * phaseOracle f init4 j = _
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one]
    have hterm : ∀ y : Fin 4,
        diff4Mat (x, 0) (y, 0) * phaseOracle f init4 (y, 0) =
          (1 / 2 : ℂ) * phaseOracle f init4 (y, 0) -
            if y = x then phaseOracle f init4 (y, 0) else 0 := by
      intro y
      unfold diff4Mat
      by_cases hyx : y = x
      · subst hyx
        simp
        ring
      · have hxy : (x, (0 : Fin 1)) ≠ (y, 0) := by
          intro h; exact hyx (Prod.mk.inj h).1.symm
        simp [hxy, hyx]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumv]
    have hpt : ∑ y : Fin 4, (if y = x then phaseOracle f init4 (y, 0) else 0) =
        phaseOracle f init4 (x, 0) := by
      simp
    rw [hpt, hv x]
    simp only [hx, ite_true]
    push_cast
    ring
  change ∑ i : Fin 4 × Fin 1, (if f i.1 then Complex.normSq (grover4Alg.state f 1 i) else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one]
  rw [← Finset.sum_filter]
  have hcongr : ∀ x ∈ Finset.univ.filter f,
      Complex.normSq (grover4Alg.state f 1 (x, 0)) = ((3 - (t : ℝ)) / 2) ^ 2 := by
    intro x hx
    have hfx : f x := (Finset.mem_filter.mp hx).2
    rw [hstate x hfx, Complex.normSq_ofReal, sq]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, ← ht]

/-- For `N = 4` and a single marked element, one reflection iteration accepts with
probability `1`. -/
theorem grover4_accept_singleton (f : Fin 4 → Prop)
    (hf : (Finset.univ.filter f).card = 1) : grover4Alg.accept f = 1 := by
  rw [grover4Alg_accept, hf]
  norm_num

/-- Non-vacuity of `BBHTRandAt` with a genuine reflection step: at `N = 4`, `p = 1/4`,
the two-member family `{q = 0, q = 1}` has total oracle cost `3 ≤ C / √(1/4)` for every
`C ≥ 3/2` and accepts with probability at least `1/2` for every nonempty marked set. -/
theorem BBHTRandAt_four_quarter (C : ℝ) (hC : 3 / 2 ≤ C) : BBHTRandAt C 4 (1 / 4) := by
  refine ⟨1, randSearch4, ?_, ?_⟩
  · have hmax : randSearch4.maxQ = 1 := by
      unfold RandSearch.maxQ
      apply le_antisymm
      · refine Finset.sup_le fun j _ => ?_
        fin_cases j <;> simp [randSearch4, sample4Alg, grover4Alg]
      · have h1 : (randSearch4.alg (1 : Fin 2)).q = 1 := by simp [randSearch4, grover4Alg]
        have hle : (randSearch4.alg (1 : Fin 2)).q ≤
            Finset.univ.sup (fun j : Fin randSearch4.m => (randSearch4.alg j).q) :=
          Finset.le_sup (f := fun j : Fin randSearch4.m => (randSearch4.alg j).q)
            (Finset.mem_univ (1 : Fin 2))
        omega
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [RandSearch.cost, hmax, hsqrt]
    push_cast
    linarith
  · intro f hf
    have ht_ge : 1 ≤ (Finset.univ.filter f).card := by
      have : (1 : ℝ) ≤ ((Finset.univ.filter f).card : ℝ) := by linarith
      exact_mod_cast this
    have ht_le : (Finset.univ.filter f).card ≤ 4 := by
      calc (Finset.univ.filter f).card ≤ (Finset.univ : Finset (Fin 4)).card :=
            Finset.card_filter_le _ _
        _ = 4 := by simp
    have havg : randSearch4.avg f = (sample4Alg.accept f + grover4Alg.accept f) / 2 := by
      unfold RandSearch.avg
      change (∑ j : Fin 2, (if j = 0 then sample4Alg else grover4Alg).accept f) /
        ((2 : ℕ) : ℝ) = _
      rw [Fin.sum_univ_two]
      simp
    have hcases : (Finset.univ.filter f).card = 1 ∨ (Finset.univ.filter f).card = 2 ∨
        (Finset.univ.filter f).card = 3 ∨ (Finset.univ.filter f).card = 4 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · apply accept_ge_of_avg
      rw [havg, sample4Alg_accept, grover4Alg_accept, h1]
      norm_num
    · apply accept_ge_of_avg
      rw [havg, sample4Alg_accept, grover4Alg_accept, h2]
      norm_num
    · exact (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans
        (accept_ge_of_sample randSearch4 f (by unfold RandSearch.sample; rw [h3]; norm_num))
    · exact (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans
        (accept_ge_of_sample randSearch4 f (by unfold RandSearch.sample; rw [h4]; norm_num))


/-! ### Zero-query lower bounds (failing cases) -/

private theorem sum_powersetCard_accept_zero_query {N a : ℕ} (hN : 0 < N)
    (alg : QSearch N a) (hq : alg.q = 0) (k : ℕ) :
    ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard k, alg.accept (fun x => x ∈ A) =
      (N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmul : (N : ℝ) *
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard k, alg.accept (fun x => x ∈ A) =
      (N.choose k : ℝ) * (k : ℝ) := by
    have hacc : ∀ A : Finset (Fin N),
        alg.accept (fun x => x ∈ A) =
          ∑ i : Fin N × Fin a, if i.1 ∈ A then Complex.normSq (alg.init i) else 0 := by
      intro A
      unfold QSearch.accept
      rw [hq]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 ∈ A <;> simp [QSearch.state, hi]
    simp_rw [hacc]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ i : Fin N × Fin a,
        (N : ℝ) *
          (∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
            if i.1 ∈ A then Complex.normSq (alg.init i) else 0) =
          ((N.choose k : ℝ) * (k : ℝ)) * Complex.normSq (alg.init i) := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfeq : ((Finset.univ : Finset (Fin N)).powersetCard k).filter (fun A => i.1 ∈ A) =
          ((Finset.univ : Finset (Fin N)).powersetCard k).filter ({i.1} ⊆ ·) := by
        ext A
        simp [Finset.singleton_subset_iff]
      rw [hfeq]
      have hcntNat := card_powersetCard_filter_subset_mul ({i.1} : Finset (Fin N)) k
      simp only [Finset.card_singleton, Nat.choose_one_right] at hcntNat
      have hcnt : ((((Finset.univ : Finset (Fin N)).powersetCard k).filter
            ({i.1} ⊆ ·)).card : ℝ) * (N : ℝ) = (N.choose k : ℝ) * (k : ℝ) := by
        exact_mod_cast hcntNat
      calc (N : ℝ) *
            (((((Finset.univ : Finset (Fin N)).powersetCard k).filter
              ({i.1} ⊆ ·)).card : ℝ) * Complex.normSq (alg.init i))
          = (((((Finset.univ : Finset (Fin N)).powersetCard k).filter
              ({i.1} ⊆ ·)).card : ℝ) * (N : ℝ)) * Complex.normSq (alg.init i) := by ring
        _ = ((N.choose k : ℝ) * (k : ℝ)) * Complex.normSq (alg.init i) := by rw [hcnt]
    simp_rw [hterm, ← Finset.mul_sum, alg.init_norm, mul_one]
  calc ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard k, alg.accept (fun x => x ∈ A)
      = ((N : ℝ) * ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          alg.accept (fun x => x ∈ A)) / (N : ℝ) := by rw [mul_div_cancel_left₀ _ hNne]
    _ = ((N.choose k : ℝ) * (k : ℝ)) / (N : ℝ) := by rw [hmul]
    _ = (N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) := by ring

/-- Any zero-query quantum search algorithm on `Fin N` has a marked set `f` of size
`⌈p N⌉₊` (hence at least `p N`) whose acceptance probability is at most `p + 1 / N`. -/
theorem zero_query_single_bound {N a : ℕ} (hN : 0 < N) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (alg : QSearch N a) (hq : alg.q = 0) :
    ∃ f : Fin N → Prop,
      (Finset.univ.filter f).card = ⌈p * (N : ℝ)⌉₊ ∧
      p * (N : ℝ) ≤ ((Finset.univ.filter f).card : ℝ) ∧
      alg.accept f ≤ p + 1 / (N : ℝ) := by
  set k : ℕ := ⌈p * (N : ℝ)⌉₊
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hkN : k ≤ N := Nat.ceil_le.mpr (by nlinarith)
  let S := (Finset.univ : Finset (Fin N)).powersetCard k
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkN
  have hsum := sum_powersetCard_accept_zero_query hN alg hq k
  have hex : ∃ A ∈ S, alg.accept (fun x => x ∈ A) ≤ (k : ℝ) / (N : ℝ) := by
    by_contra h
    push Not at h
    have hlt : ∑ _A ∈ S, ((k : ℝ) / (N : ℝ)) < ∑ A ∈ S, alg.accept (fun x => x ∈ A) :=
      Finset.sum_lt_sum_of_nonempty hSne h
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hScard : (S.card : ℝ) = (N.choose k : ℝ) := by
      simp [S, Finset.card_powersetCard]
    rw [hScard] at hlt
    linarith
  obtain ⟨A, hA, hacc⟩ := hex
  have hcardA : A.card = k := (Finset.mem_powersetCard.mp hA).2
  have hklt : (k : ℝ) < p * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv : (k : ℝ) / (N : ℝ) ≤ p + 1 / (N : ℝ) := by
    rw [div_le_iff₀ hNpos]
    have : (p + 1 / (N : ℝ)) * (N : ℝ) = p * (N : ℝ) + 1 := by
      field_simp [hNpos.ne']
    linarith
  refine ⟨fun x => x ∈ A, ?_, ?_, hacc.trans hdiv⟩
  · rw [card_filter_univ_eq (fun x => x ∈ A) A (fun _ => Iff.rfl), hcardA]
  · rw [card_filter_univ_eq (fun x => x ∈ A) A (fun _ => Iff.rfl), hcardA]
    exact Nat.le_ceil _

/-- Any randomized search family whose members use zero oracle queries has a marked set `f`
of size `k = ⌈p N⌉₊` (hence at least `p N`) with average round acceptance at most `k / N`
and combined acceptance at most `1 - (1 - k / N)^4`. -/
theorem zero_query_rand_bound {N a : ℕ} (hN : 0 < N) {p : ℝ} (_hp0 : 0 < p) (hp1 : p ≤ 1)
    (R : RandSearch N a) (hzero : ∀ j : Fin R.m, (R.alg j).q = 0) :
    ∃ f : Fin N → Prop,
      (Finset.univ.filter f).card = ⌈p * (N : ℝ)⌉₊ ∧
      p * (N : ℝ) ≤ ((Finset.univ.filter f).card : ℝ) ∧
      R.avg f ≤ (⌈p * (N : ℝ)⌉₊ : ℝ) / (N : ℝ) ∧
      R.accept f ≤ 1 - (1 - (⌈p * (N : ℝ)⌉₊ : ℝ) / (N : ℝ)) ^ 4 := by
  set k : ℕ := ⌈p * (N : ℝ)⌉₊
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hkN : k ≤ N := Nat.ceil_le.mpr (by nlinarith)
  let S := (Finset.univ : Finset (Fin N)).powersetCard k
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hkN
  have hsum : ∑ A ∈ S, R.avg (fun x => x ∈ A) = (N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) := by
    unfold RandSearch.avg
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ j : Fin R.m,
        ∑ A ∈ S, (R.alg j).accept (fun x => x ∈ A) = (N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) :=
      fun j => sum_powersetCard_accept_zero_query hN (R.alg j) (hzero j) k
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmne : (R.m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.hm.ne'
    exact mul_div_cancel_left₀ _ hmne
  have hex : ∃ A ∈ S, R.avg (fun x => x ∈ A) ≤ (k : ℝ) / (N : ℝ) := by
    by_contra h
    push Not at h
    have hlt : ∑ _A ∈ S, ((k : ℝ) / (N : ℝ)) < ∑ A ∈ S, R.avg (fun x => x ∈ A) :=
      Finset.sum_lt_sum_of_nonempty hSne h
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hScard : (S.card : ℝ) = (N.choose k : ℝ) := by
      simp [S, Finset.card_powersetCard]
    rw [hScard] at hlt
    linarith
  obtain ⟨A, hA, havg⟩ := hex
  have hcardA : A.card = k := (Finset.mem_powersetCard.mp hA).2
  have hsamp : R.sample (fun x => x ∈ A) = (k : ℝ) / (N : ℝ) := by
    unfold RandSearch.sample
    rw [card_filter_univ_eq (fun x => x ∈ A) A (fun _ => Iff.rfl), hcardA]
  have hkN_real : (k : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact_mod_cast hkN
  have hnonneg : 0 ≤ 1 - (k : ℝ) / (N : ℝ) := by linarith
  have hcube : (1 - (k : ℝ) / (N : ℝ)) ^ 3 ≤ (1 - R.avg (fun x => x ∈ A)) ^ 3 :=
    pow_le_pow_left₀ hnonneg (by linarith) 3
  have hprod : (1 - (k : ℝ) / (N : ℝ)) ^ 4 ≤
      (1 - R.sample (fun x => x ∈ A)) * (1 - R.avg (fun x => x ∈ A)) ^ 3 := by
    rw [hsamp]
    calc (1 - (k : ℝ) / (N : ℝ)) ^ 4
        = (1 - (k : ℝ) / (N : ℝ)) * (1 - (k : ℝ) / (N : ℝ)) ^ 3 := by ring
      _ ≤ (1 - (k : ℝ) / (N : ℝ)) * (1 - R.avg (fun x => x ∈ A)) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube hnonneg
  refine ⟨fun x => x ∈ A, ?_, ?_, havg, ?_⟩
  · rw [card_filter_univ_eq (fun x => x ∈ A) A (fun _ => Iff.rfl), hcardA]
  · rw [card_filter_univ_eq (fun x => x ∈ A) A (fun _ => Iff.rfl), hcardA]
    exact Nat.le_ceil _
  · unfold RandSearch.accept
    linarith

/-- Failing case for zero-query randomized search families: whenever `7 * ⌈p N⌉₊ ≤ N`
(for instance `N = 7` and `p = 1/7`, or `N ≥ 8` and `0 < p ≤ 1/8`), no zero-query family
achieves acceptance at least `1/2` for all marked sets of size at least `p N`. -/
theorem zero_query_fails {N a : ℕ} (hN : 0 < N) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hsmall : 7 * ⌈p * (N : ℝ)⌉₊ ≤ N) (R : RandSearch N a)
    (hzero : ∀ j : Fin R.m, (R.alg j).q = 0) :
    ∃ f : Fin N → Prop,
      p * (N : ℝ) ≤ ((Finset.univ.filter f).card : ℝ) ∧ R.accept f < 1 / 2 := by
  obtain ⟨f, _, hfcard, _, hacc⟩ := zero_query_rand_bound hN hp0 hp1 R hzero
  refine ⟨f, hfcard, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hfrac : (⌈p * (N : ℝ)⌉₊ : ℝ) / (N : ℝ) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 7)]
    have h7 : (7 : ℝ) * (⌈p * (N : ℝ)⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsmall
    linarith
  have hpow : (6 / 7 : ℝ) ^ 4 ≤ (1 - (⌈p * (N : ℝ)⌉₊ : ℝ) / (N : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hnum : (1 / 2 : ℝ) < (6 / 7 : ℝ) ^ 4 := by norm_num
  linarith

/-- No zero-cost randomized search satisfies `BBHTRandAt 0 7 (1 / 7)`. -/
theorem not_BBHTRandAt_zero : ¬ BBHTRandAt 0 7 (1 / 7) := by
  rintro ⟨a, R, hcost, hacc⟩
  have hcost0 : R.cost = 0 := by
    have h0 : (R.cost : ℝ) ≤ 0 := by simpa using hcost
    have : R.cost ≤ 0 := by exact_mod_cast h0
    omega
  have hzero : ∀ j : Fin R.m, (R.alg j).q = 0 := by
    intro j
    have hmax0 : R.maxQ = 0 := by
      unfold RandSearch.cost at hcost0
      omega
    have hle : (R.alg j).q ≤ R.maxQ :=
      Finset.le_sup (f := fun j : Fin R.m => (R.alg j).q) (Finset.mem_univ j)
    omega
  have hmul : (1 / 7 : ℝ) * ((7 : ℕ) : ℝ) = 1 := by norm_num
  have hceil : ⌈(1 / 7 : ℝ) * ((7 : ℕ) : ℝ)⌉₊ = 1 := by rw [hmul]; exact Nat.ceil_one
  obtain ⟨f, hfcard, hlt⟩ := zero_query_fails (N := 7) (p := 1 / 7) (by omega)
    (by norm_num) (by norm_num) (by rw [hceil]) R hzero
  linarith [hacc f hfcard]

end U01Q3
