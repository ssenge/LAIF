import Targets.Hyp

/-!
# T10: the threshold polynomial of the TSP test

For polynomials `c j` (`j ≥ 0`) in `N` variables over a field `F` define the threshold polynomial
`thresholdPoly c W = ∑_{j ≤ W} c j · γ ^ j` in the `N + 1` variables `(x, γ)`.  Then it is nonzero
iff some `c j` with `j ≤ W` is nonzero; if `c j = 0` for `j < w*` and `c w* ≠ 0` it is nonzero iff
`w* ≤ W`; and its total degree is at most `n + W` when every `c j` has total degree at most `n`.
This is the statement "c is nonzero exactly when a tour of weight at most W exists, of degree at
most `n + W`" with `w*` the minimal weight of an admissible tour.  Written proof:
README, paragraph "TSP with small weights" (the identity of
`QuantumSieveAll.tsp_test_identity` gives the evaluation of `thresholdPoly` at a field point).
-/

namespace Targets

open Finset

/-- `∑_{j ≤ W} c j · γ ^ j`, with `γ` the last variable. -/
noncomputable def thresholdPoly {N : ℕ} {F : Type*} [CommRing F] (c : ℕ → MvPolynomial (Fin N) F)
    (W : ℕ) : MvPolynomial (Fin (N + 1)) F :=
  ∑ j ∈ range (W + 1), MvPolynomial.rename Fin.castSucc (c j) * MvPolynomial.X (Fin.last N) ^ j


theorem fin_succ_rename_succ {N : ℕ} {F : Type*} [CommRing F] (p : MvPolynomial (Fin N) F) :
    MvPolynomial.finSuccEquiv F N (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

theorem fin_succ_threshold {N : ℕ} {F : Type*} [CommRing F] (c : ℕ → MvPolynomial (Fin N) F)
    (W : ℕ) :
    MvPolynomial.finSuccEquiv F N (MvPolynomial.rename (finRotate (N + 1)) (thresholdPoly c W)) =
      ∑ j ∈ range (W + 1), Polynomial.C (c j) * Polynomial.X ^ j := by
  unfold thresholdPoly
  simp only [map_sum, map_mul, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_rename]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (finRotate (N + 1)) ∘ Fin.castSucc = Fin.succ := by
    funext i; exact finRotate_of_lt i.isLt |>.trans (by simp [Fin.succ])
  have h2 : (finRotate (N + 1)) (Fin.last N) = 0 := finRotate_last
  rw [h1, h2, fin_succ_rename_succ, MvPolynomial.finSuccEquiv_X_zero]

theorem thresholdPoly_ne_zero_iff {N : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    (c : ℕ → MvPolynomial (Fin N) F) (W : ℕ) :
    thresholdPoly c W ≠ 0 ↔ ∃ j ≤ W, c j ≠ 0 := by
  have hz : thresholdPoly c W = 0 ↔
      MvPolynomial.finSuccEquiv F N (MvPolynomial.rename (finRotate (N + 1))
        (thresholdPoly c W)) = 0 := by
    rw [map_eq_zero_iff _ (MvPolynomial.finSuccEquiv F N).injective,
      map_eq_zero_iff _ (MvPolynomial.rename_injective _ (finRotate (N + 1)).injective)]
  rw [Ne, hz, fin_succ_threshold, Polynomial.ext_iff]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero]
  push Not
  constructor
  · rintro ⟨n, hn⟩
    by_cases hnW : n ≤ W
    · refine ⟨n, hnW, ?_⟩
      intro h0; apply hn
      rw [Finset.sum_eq_single n]
      · simp [h0]
      · intro b _ hb; simp [hb.symm]
      · intro hn'; exact absurd (Finset.mem_range.2 (by omega)) hn'
    · exfalso; apply hn
      apply Finset.sum_eq_zero
      intro b hb
      have : n ≠ b := by have := Finset.mem_range.1 hb; omega
      simp [this]
  · rintro ⟨j, hj, hcj⟩
    refine ⟨j, ?_⟩
    rw [Finset.sum_eq_single j]
    · simpa using hcj
    · intro b _ hb; simp [hb.symm]
    · intro hn'; exact absurd (Finset.mem_range.2 (by omega)) hn'

theorem thresholdPoly_ne_zero_iff_wstar {N : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    (c : ℕ → MvPolynomial (Fin N) F) (wstar W : ℕ) (h0 : ∀ j < wstar, c j = 0)
    (h1 : c wstar ≠ 0) : thresholdPoly c W ≠ 0 ↔ wstar ≤ W := by
  rw [thresholdPoly_ne_zero_iff]
  constructor
  · rintro ⟨j, hj, hcj⟩
    by_contra hlt
    exact hcj (h0 j (by omega))
  · intro h; exact ⟨wstar, h, h1⟩

theorem thresholdPoly_totalDegree {N : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    (c : ℕ → MvPolynomial (Fin N) F) (n W : ℕ) (hd : ∀ j ≤ W, (c j).totalDegree ≤ n) :
    (thresholdPoly c W).totalDegree ≤ n + W := by
  unfold thresholdPoly
  refine MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
  have hjW : j ≤ W := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have a1 := (MvPolynomial.totalDegree_rename_le Fin.castSucc (c j)).trans (hd j hjW)
  have a2 : (MvPolynomial.X (Fin.last N) ^ j : MvPolynomial (Fin (N + 1)) F).totalDegree ≤ j :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simp)
  omega

/-- Non-vacuity: over `ZMod 2` with `N = 1`, `c 0 = 0`, `c 1 = X 0`, `w* = 1`: the polynomial is
zero for `W = 0` and nonzero for `W = 1`. -/
theorem thresholdPoly_content :
    thresholdPoly (N := 1) (F := ZMod 2) (fun j => if j = 1 then MvPolynomial.X 0 else 0) 0 = 0 ∧
      thresholdPoly (N := 1) (F := ZMod 2) (fun j => if j = 1 then MvPolynomial.X 0 else 0) 1
        ≠ 0 := by
  constructor
  · rw [← not_ne_iff, thresholdPoly_ne_zero_iff]
    rintro ⟨j, hj, hc⟩
    have : j = 0 := by omega
    subst this; simp at hc
  · rw [thresholdPoly_ne_zero_iff]
    exact ⟨1, le_rfl, by simpa using MvPolynomial.X_ne_zero (R := ZMod 2) (0 : Fin 1)⟩

end Targets
