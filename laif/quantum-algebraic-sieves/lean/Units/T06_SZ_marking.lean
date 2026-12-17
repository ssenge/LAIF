import Targets.Common

/-!
# T06: fraction of marked (partition, field values) pairs

Let `Part` be a finite set of partitions, `F` a finite field, and `poly π` a polynomial in `N`
variables over `F` for each partition `π`.  If every admissible `π` has `poly π ≠ 0` of total degree
at most `d` and `2 d ≤ |F|`, the number of pairs `(π, x)` with `poly π (x) ≠ 0` is at least
`|adm| |F|^N / 2` (Schwartz-Zippel, `MvPolynomial.schwartz_zippel_totalDegree`).  With
`|adm| ≥ P |Part|` it is at least `(P/2) |Part| |F|^N`.  If every `poly π` is zero no pair is
marked.  Proof: README, section "The argument", paragraph "Runs".
-/

namespace Targets

open Finset

/-- A nonzero polynomial of total degree at most `d` over a finite field with `2 d ≤ |F|` is
nonzero at at least half of the points of `F^N`. -/
theorem sz_nonzero_half {N : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : MvPolynomial (Fin N) F) (d : ℕ) (hp : p ≠ 0) (hd : p.totalDegree ≤ d)
    (hF : 2 * d ≤ Fintype.card F) :
    (Fintype.card F : ℝ) ^ N / 2 ≤
      ((univ : Finset (Fin N → F)).filter fun x => MvPolynomial.eval x p ≠ 0).card := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have h := MvPolynomial.schwartz_zippel_totalDegree hp (univ : Finset F)
  have hpi : (Fintype.piFinset fun _ : Fin N => (univ : Finset F)) = univ := by
    ext x; simp
  rw [hpi] at h
  simp only [card_univ] at h
  have hR : ((univ.filter fun x : Fin N → F => MvPolynomial.eval x p = 0).card : ℝ) /
      ((Fintype.card F : ℝ) ^ N) ≤ (p.totalDegree : ℝ) / Fintype.card F := by
    have := (NNRat.cast_le (K := ℝ)).2 h
    simpa using this
  have hqN : (0 : ℝ) < (Fintype.card F : ℝ) ^ N := pow_pos hq N
  have hdeg : (p.totalDegree : ℝ) / Fintype.card F ≤ 1 / 2 := by
    rw [div_le_iff₀ hq]
    have : (2 * p.totalDegree : ℝ) ≤ Fintype.card F := by
      exact_mod_cast le_trans (Nat.mul_le_mul_left 2 hd) hF
    linarith
  have hZ : ((univ.filter fun x : Fin N → F => MvPolynomial.eval x p = 0).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ N / 2 := by
    have := hR.trans hdeg
    rw [div_le_iff₀ hqN] at this
    linarith
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin N → F))) (fun x => MvPolynomial.eval x p = 0)
  have hcard : (Fintype.card (Fin N → F) : ℝ) = (Fintype.card F : ℝ) ^ N := by
    simp
  have hsumR : ((univ.filter fun x : Fin N → F => MvPolynomial.eval x p = 0).card : ℝ) +
      ((univ.filter fun x : Fin N → F => MvPolynomial.eval x p ≠ 0).card : ℝ) =
        (Fintype.card F : ℝ) ^ N := by
    rw [← hcard, ← Finset.card_univ (α := Fin N → F)]
    exact_mod_cast hsum
  linarith


theorem sieve_marked_fraction {Part : Type*} [Fintype Part] [DecidableEq Part] {N : ℕ}
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (poly : Part → MvPolynomial (Fin N) F) (adm : Finset Part) (d : ℕ)
    (hnz : ∀ π ∈ adm, poly π ≠ 0 ∧ (poly π).totalDegree ≤ d) (hF : 2 * d ≤ Fintype.card F) :
    (adm.card : ℝ) * (Fintype.card F : ℝ) ^ N / 2 ≤
      ((univ : Finset (Part × (Fin N → F))).filter
        fun x => MvPolynomial.eval x.2 (poly x.1) ≠ 0).card := by
  classical
  have hcount : ((univ : Finset (Part × (Fin N → F))).filter
        fun x => MvPolynomial.eval x.2 (poly x.1) ≠ 0).card =
      ∑ π : Part, ((univ : Finset (Fin N → F)).filter
        fun y => MvPolynomial.eval y (poly π) ≠ 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.card_filter]
  rw [hcount]
  have hsub : ∑ π ∈ adm, (((univ : Finset (Fin N → F)).filter
        fun y => MvPolynomial.eval y (poly π) ≠ 0).card : ℝ) ≤
      ∑ π : Part, (((univ : Finset (Fin N → F)).filter
        fun y => MvPolynomial.eval y (poly π) ≠ 0).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hlow : ∑ π ∈ adm, (Fintype.card F : ℝ) ^ N / 2 ≤ ∑ π ∈ adm, (((univ : Finset (Fin N → F)).filter
        fun y => MvPolynomial.eval y (poly π) ≠ 0).card : ℝ) :=
    Finset.sum_le_sum fun π hπ => sz_nonzero_half (poly π) d (hnz π hπ).1 (hnz π hπ).2 hF
  rw [Finset.sum_const, nsmul_eq_mul] at hlow
  push_cast
  calc (adm.card : ℝ) * (Fintype.card F : ℝ) ^ N / 2
      = (adm.card : ℝ) * ((Fintype.card F : ℝ) ^ N / 2) := by ring
    _ ≤ _ := hlow.trans hsub

theorem sieve_marked_fraction_P {Part : Type*} [Fintype Part] [DecidableEq Part] {N : ℕ}
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (poly : Part → MvPolynomial (Fin N) F) (adm : Finset Part) (d : ℕ) (P : ℝ)
    (hP : P * (Fintype.card Part : ℝ) ≤ adm.card)
    (hnz : ∀ π ∈ adm, poly π ≠ 0 ∧ (poly π).totalDegree ≤ d) (hF : 2 * d ≤ Fintype.card F) :
    (P / 2) * ((Fintype.card Part : ℝ) * (Fintype.card F : ℝ) ^ N) ≤
      ((univ : Finset (Part × (Fin N → F))).filter
        fun x => MvPolynomial.eval x.2 (poly x.1) ≠ 0).card := by
  have h := sieve_marked_fraction poly adm d hnz hF
  have hq : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ N := by positivity
  calc (P / 2) * ((Fintype.card Part : ℝ) * (Fintype.card F : ℝ) ^ N)
      = (P * (Fintype.card Part : ℝ)) * (Fintype.card F : ℝ) ^ N / 2 := by ring
    _ ≤ (adm.card : ℝ) * (Fintype.card F : ℝ) ^ N / 2 := by
        have := mul_le_mul_of_nonneg_right hP hq
        linarith
    _ ≤ _ := h

theorem sieve_no_marked {Part : Type*} [Fintype Part] [DecidableEq Part] {N : ℕ}
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (poly : Part → MvPolynomial (Fin N) F) (h0 : ∀ π, poly π = 0) :
    ((univ : Finset (Part × (Fin N → F))).filter
        fun x => MvPolynomial.eval x.2 (poly x.1) ≠ 0) = ∅ := by
  ext x
  simp [h0]

/-- Non-vacuity: over `ZMod 2`, `Part = Unit`, `poly = X 0` (degree 1, `2 d = 2 = |F|`) the bound
`1 ≤ 1` holds and one pair is marked; the polynomial `X 0 * (X 0 + 1)` of degree 2 (so `2 d > |F|`)
is nonzero but no pair is marked. -/
theorem sieve_marked_fraction_content :
    (((univ : Finset (Unit × (Fin 1 → ZMod 2))).filter
        fun x => MvPolynomial.eval x.2 (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2))
          ≠ 0).card = 1) ∧
      ((MvPolynomial.X (0 : Fin 1) * (MvPolynomial.X 0 + 1) : MvPolynomial (Fin 1) (ZMod 2)) ≠ 0) ∧
      ((univ : Finset (Unit × (Fin 1 → ZMod 2))).filter
        fun x => MvPolynomial.eval x.2
          (MvPolynomial.X (0 : Fin 1) * (MvPolynomial.X 0 + 1) : MvPolynomial (Fin 1) (ZMod 2))
          ≠ 0).card = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_eq_one]
    refine ⟨((), fun _ => 1), ?_⟩
    ext ⟨u, x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MvPolynomial.eval_X,
      Finset.mem_singleton, Prod.mk.injEq, and_iff_right_iff_imp]
    constructor
    · intro h
      funext i
      fin_cases i
      simp only [Fin.zero_eta]
      revert h
      generalize x 0 = a
      revert a
      decide
    · intro h
      rw [h]
      decide
  · refine mul_ne_zero (MvPolynomial.X_ne_zero _) ?_
    intro h
    have := congrArg (fun q : MvPolynomial (Fin 1) (ZMod 2) => q.coeff 0) h
    simp [MvPolynomial.coeff_X', MvPolynomial.coeff_one] at this
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨u, x⟩ -
    simp only [map_mul, map_add, MvPolynomial.eval_X, map_one, not_not]
    generalize x 0 = a
    revert a
    decide

end Targets
