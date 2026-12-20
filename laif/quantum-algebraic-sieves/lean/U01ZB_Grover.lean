import Mathlib
import QuantumSieveRun
import U01Q3_Main
import U01Q1_Grover

/-!
# Grover search on `Fin N` as an explicit `QSearch`

For every `N > 0` the uniform superposition followed by `j` rounds of
(phase oracle, reflection about the uniform vector) is a `QSearch N 1`. When exactly `t`
elements are marked with `0 < t < N`, the acceptance probability after `j` rounds is
`sin ((2 j + 1) θ) ^ 2` with `sin θ = √(t / N)`.
-/

namespace U01ZB

open QuantumSieveRun Finset U01Q3
open scoped Matrix Classical

noncomputable section

/-- The reflection `2 |s⟩⟨s| - 1` about the uniform vector on `Fin N × Fin 1`. -/
def diffMat (N : ℕ) : Matrix (Fin N × Fin 1) (Fin N × Fin 1) ℂ :=
  Matrix.of fun i j => (2 / (N : ℂ)) - if i = j then 1 else 0

theorem diffMat_unitary (N : ℕ) (hN : 0 < N) : diffMat N ∈ Matrix.unitaryGroup (Fin N × Fin 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  ext i k
  simp only [Matrix.mul_apply, Matrix.star_apply, diffMat, Matrix.of_apply, Matrix.one_apply]
  have hcard : (Fintype.card (Fin N × Fin 1) : ℂ) = N := by simp
  have : ∀ j : Fin N × Fin 1, star (2 / (N : ℂ) - if j = i then 1 else 0) *
      (2 / (N : ℂ) - if j = k then 1 else 0) =
      4 / (N : ℂ) ^ 2 - (2 / N) * (if j = i then 1 else 0) - (2 / N) * (if j = k then 1 else 0)
        + (if j = i then 1 else 0) * (if j = k then 1 else 0) := by
    intro j
    have hs : star (2 / (N : ℂ) - if j = i then 1 else 0) = 2 / (N : ℂ) - if j = i then 1 else 0 := by
      split_ifs <;> simp
    rw [hs]
    field_simp
    ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.mul_sum]
  have h2 : ∑ j : Fin N × Fin 1, (if j = i then (1 : ℂ) else 0) * (if j = k then 1 else 0)
      = if i = k then 1 else 0 := by
    by_cases h : i = k
    · subst h; simp
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = i
      · have : ¬ j = k := fun hjk => h (hj ▸ hjk)
        simp [this]
      · simp [hj]
  rw [h2]
  field_simp
  ring

/-- Grover search with `j` rounds on `Fin N`, workspace of dimension `1`. -/
def groverAlg (N : ℕ) (hN : 0 < N) (j : ℕ) : QSearch N 1 where
  q := j
  init := fun _ => (1 / Real.sqrt N : ℝ)
  init_norm := by
    have hr : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [Complex.normSq_ofReal, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, mul_one, nsmul_eq_mul]
    have hs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
    rw [← sq] at *
    field_simp
    nlinarith [hr]
  U := fun _ => ⟨diffMat N, diffMat_unitary N hN⟩

/-- The two-valued vector with value `α` on marked and `β` on unmarked elements. -/
def twoVal {N : ℕ} (f : Fin N → Prop) (α β : ℝ) : Fin N × Fin 1 → ℂ :=
  fun i => if f i.1 then (α : ℂ) else (β : ℂ)


theorem step_marked (N t S K s u : ℝ) (hN : N ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0)
    (hs2 : s ^ 2 = t) (hu2 : u ^ 2 = N - t) :
    (2 / N) * (t * (-(S / s)) + (N - t) * (K / u)) + S / s =
      (S * ((N - 2 * t) / N) + K * (2 * s * u / N)) / s := by
  have hN' : N = s ^ 2 + u ^ 2 := by linarith
  subst hs2
  subst hN'
  field_simp
  ring

theorem step_unmarked (N t S K s u : ℝ) (hN : N ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0)
    (hs2 : s ^ 2 = t) (hu2 : u ^ 2 = N - t) :
    (2 / N) * (t * (-(S / s)) + (N - t) * (K / u)) - K / u =
      (K * ((N - 2 * t) / N) - S * (2 * s * u / N)) / u := by
  have hN' : N = s ^ 2 + u ^ 2 := by linarith
  subst hs2
  subst hN'
  field_simp
  ring

theorem diffMat_mulVec (N : ℕ) (v : Fin N × Fin 1 → ℂ) (i : Fin N × Fin 1) :
    (diffMat N).mulVec v i = (2 / (N : ℂ)) * ∑ j, v j - v i := by
  simp only [Matrix.mulVec, dotProduct, diffMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  simp
  rw [Finset.mul_sum]

theorem sum_twoVal {N : ℕ} (f : Fin N → Prop) (a b : ℂ) :
    ∑ i : Fin N × Fin 1, (if f i.1 then a else b) =
      ((Finset.univ.filter f).card : ℂ) * a + ((N : ℂ) - (Finset.univ.filter f).card) * b := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have h1 : (Finset.univ.filter fun x : Fin N => ¬ f x).card = N - (Finset.univ.filter f).card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp
  have hle : (Finset.univ.filter f).card ≤ N := by
    calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
      _ = N := by simp
  simp only [nsmul_eq_mul, h1, Nat.cast_sub hle]

/-- Marked-set size `t`, angle `θ` with `sin θ = √(t / N)`. -/
def angle (N t : ℕ) : ℝ := Real.arcsin (Real.sqrt ((t : ℝ) / N))

theorem sin_angle {N t : ℕ} (hN : 0 < N) (ht : t < N) :
    Real.sin (angle N t) = Real.sqrt t / Real.sqrt N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (t : ℝ) / N ≤ 1 := by rw [div_le_one hNr]; exact_mod_cast ht.le
  rw [angle, Real.sin_arcsin, Real.sqrt_div (Nat.cast_nonneg t)]
  · have : -1 ≤ Real.sqrt ((t : ℝ) / N) := by linarith [Real.sqrt_nonneg ((t : ℝ) / N)]
    exact this
  · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1

theorem cos_angle {N t : ℕ} (hN : 0 < N) (ht : t < N) :
    Real.cos (angle N t) = Real.sqrt ((N : ℝ) - t) / Real.sqrt N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlt : (t : ℝ) < N := by exact_mod_cast ht
  rw [angle, Real.cos_arcsin, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg t) hNr.le),
    ← Real.sqrt_div (by linarith)]
  congr 1
  field_simp

/-- Exact state of `j` rounds of Grover search when `0 < t < N` elements are marked. -/
theorem grover_state {N : ℕ} (hN : 0 < N) (f : Fin N → Prop)
    (ht0 : 0 < (Finset.univ.filter f).card) (htN : (Finset.univ.filter f).card < N) (j : ℕ) :
    (groverAlg N hN 0).state f j =
      twoVal f (Real.sin ((2 * (j : ℝ) + 1) * angle N (Finset.univ.filter f).card) /
          Real.sqrt (Finset.univ.filter f).card)
        (Real.cos ((2 * (j : ℝ) + 1) * angle N (Finset.univ.filter f).card) /
          Real.sqrt ((N : ℝ) - (Finset.univ.filter f).card)) := by
  set t := (Finset.univ.filter f).card with ht
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have htr : (0 : ℝ) < t := by exact_mod_cast ht0
  have hlt : (t : ℝ) < N := by exact_mod_cast htN
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr htr
  have hu : 0 < Real.sqrt ((N : ℝ) - t) := Real.sqrt_pos.mpr (by linarith)
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
  have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt htr.le
  have hu2 : Real.sqrt ((N : ℝ) - t) ^ 2 = (N : ℝ) - t := Real.sq_sqrt (by linarith)
  have hr2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNr.le
  have hsin := sin_angle hN htN
  have hcos := cos_angle hN htN
  induction j with
  | zero =>
    ext i
    simp only [QSearch.state, groverAlg, twoVal, Nat.cast_zero, mul_zero, zero_add, one_mul]
    rw [hsin, hcos]
    split_ifs <;> congr 1 <;> field_simp
  | succ j ih =>
    ext i
    have hc2 : Real.cos (2 * angle N t) = ((N : ℝ) - 2 * t) / N := by
      rw [Real.cos_two_mul', hcos, hsin, div_pow, div_pow, hr2, hu2, hs2]
      field_simp; ring
    have hs2' : Real.sin (2 * angle N t) = 2 * Real.sqrt t * Real.sqrt ((N : ℝ) - t) / N := by
      rw [Real.sin_two_mul, hsin, hcos]
      field_simp; rw [hr2]
    have hstep : (2 * ((j + 1 : ℕ) : ℝ) + 1) * angle N t =
        (2 * (j : ℝ) + 1) * angle N t + 2 * angle N t := by push_cast; ring
    have hpo : phaseOracle f ((groverAlg N hN 0).state f j) = twoVal f
        (-(Real.sin ((2 * (j : ℝ) + 1) * angle N t) / Real.sqrt t))
        (Real.cos ((2 * (j : ℝ) + 1) * angle N t) / Real.sqrt ((N : ℝ) - t)) := by
      rw [ih]
      ext i
      simp only [phaseOracle, twoVal]
      split_ifs <;> simp
    show (diffMat N).mulVec (phaseOracle f ((groverAlg N hN 0).state f j)) i = _
    rw [hpo, diffMat_mulVec]
    simp only [twoVal, sum_twoVal]
    rw [hstep, Real.sin_add, Real.cos_add, hc2, hs2']
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    by_cases hf : f i.1
    · simp only [hf, ite_true]
      rw [← ht]
      have h := congrArg Complex.ofReal (step_marked N t (Real.sin ((2 * (j : ℝ) + 1) * angle N t))
        (Real.cos ((2 * (j : ℝ) + 1) * angle N t)) _ _ hNr.ne' hs.ne' hu.ne' hs2 hu2)
      push_cast at h ⊢
      rw [sub_neg_eq_add]
      exact h
    · simp only [hf, ite_false]
      rw [← ht]
      have h := congrArg Complex.ofReal (step_unmarked N t (Real.sin ((2 * (j : ℝ) + 1) * angle N t))
        (Real.cos ((2 * (j : ℝ) + 1) * angle N t)) _ _ hNr.ne' hs.ne' hu.ne' hs2 hu2)
      push_cast at h ⊢
      exact h

theorem state_indep {N : ℕ} (hN : 0 < N) (f : Fin N → Prop) (j k : ℕ) :
    (groverAlg N hN j).state f k = (groverAlg N hN 0).state f k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [QSearch.state, groverAlg] at ih ⊢; rw [ih]

/-- Acceptance probability of `j` Grover rounds with `0 < t < N` marked elements. -/
theorem grover_accept {N : ℕ} (hN : 0 < N) (f : Fin N → Prop)
    (ht0 : 0 < (Finset.univ.filter f).card) (htN : (Finset.univ.filter f).card < N) (j : ℕ) :
    (groverAlg N hN j).accept f =
      Real.sin ((2 * (j : ℝ) + 1) * angle N (Finset.univ.filter f).card) ^ 2 := by
  have hst : (groverAlg N hN j).state f j = (groverAlg N hN 0).state f j := state_indep hN f j j
  have htr : (0 : ℝ) < (Finset.univ.filter f).card := by exact_mod_cast ht0
  have hs2 : Real.sqrt ((Finset.univ.filter f).card : ℝ) ^ 2 = (Finset.univ.filter f).card :=
    Real.sq_sqrt htr.le
  have hs : 0 < Real.sqrt ((Finset.univ.filter f).card : ℝ) := Real.sqrt_pos.mpr htr
  unfold QSearch.accept
  show ∑ i : Fin N × Fin 1, (if f i.1 then Complex.normSq ((groverAlg N hN j).state f j i) else 0) = _
  rw [hst, grover_state hN f ht0 htN j, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, twoVal]
  have : ∀ x : Fin N, (if f x then Complex.normSq
      (if f x then ((Real.sin ((2 * (j : ℝ) + 1) * angle N (Finset.univ.filter f).card) /
          Real.sqrt (Finset.univ.filter f).card : ℝ) : ℂ)
        else ((Real.cos ((2 * (j : ℝ) + 1) * angle N (Finset.univ.filter f).card) /
          Real.sqrt ((N : ℝ) - (Finset.univ.filter f).card) : ℝ) : ℂ)) else 0) =
      if f x then (Real.sin ((2 * (j : ℝ) + 1) * angle N (Finset.univ.filter f).card) /
          Real.sqrt (Finset.univ.filter f).card) ^ 2 else 0 := by
    intro x
    by_cases h : f x <;> simp only [h, ite_true, ite_false, Complex.normSq_ofReal, sq]
  simp_rw [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_pow, hs2]
  field_simp

end

end U01ZB
