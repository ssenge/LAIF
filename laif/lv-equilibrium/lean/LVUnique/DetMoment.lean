import LVUnique.Defs

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

set_option maxHeartbeats 800000

namespace DetMomentProof

variable {n : ℕ}

private abbrev law (S : ℕ) := gaussianReal 0 (1 / (S : NNReal))
private abbrev rowLaw (n S : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => law S

private lemma coord_L2 (S : ℕ) (j : Fin n) :
    MemLp (fun x : Fin n → ℝ => x j) 2 (rowLaw n S) := by
  have h : MemLp id 2 (law S) := memLp_id_gaussianReal' 2 (by simp)
  exact h.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => law S) j)

private lemma coord_mean (S : ℕ) (j : Fin n) :
    ∫ x, x j ∂rowLaw n S = 0 := by
  rw [integral_eval (μ := fun _ : Fin n => law S) (i := j), law, integral_id_gaussianReal]

private lemma coord_pair (S : ℕ) (j k : Fin n) :
    ∫ x, x j * x k ∂rowLaw n S = if j = k then 1 / (S : ℝ) else 0 := by
  by_cases hjk : j = k
  · subst k
    have h := variance_id_gaussianReal (μ := 0) (v := 1 / (S : NNReal))
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable integral_id_gaussianReal] at h
    rw [if_pos rfl]
    simp only [← sq]
    rw [integral_comp_eval (μ := fun _ : Fin n => law S) (i := j)
      (f := fun z : ℝ => z ^ 2) (by fun_prop)]
    simpa [law] using h
  · have hi : iIndepFun (fun j (x : Fin n → ℝ) => x j) (rowLaw n S) :=
      iIndepFun_pi (μ := fun _ : Fin n => law S) (X := fun _ => (id : ℝ → ℝ))
        (fun _ => measurable_id.aemeasurable)
    rw [(hi.indepFun hjk).integral_fun_mul_eq_mul_integral
      (coord_L2 S j).aestronglyMeasurable (coord_L2 S k).aestronglyMeasurable,
      coord_mean, zero_mul, if_neg hjk]

private def rowPair (K : ℝ) (c : Fin n → ℝ) (i j k : Fin n) (x : Fin n → ℝ) :=
  (Matrix.diagonal c i j - K * x j) * (Matrix.diagonal c i k - K * x k)

private lemma rowPair_integrable (S : ℕ) (K : ℝ) (c : Fin n → ℝ) (i j k : Fin n) :
    Integrable (rowPair K c i j k) (rowLaw n S) := by
  have h (l : Fin n) : MemLp (fun x : Fin n → ℝ => Matrix.diagonal c i l - K * x l)
      2 (rowLaw n S) :=
    (memLp_const (Matrix.diagonal c i l)).sub ((coord_L2 S l).const_mul K)
  exact (h j).integrable_mul (h k)

/-- Distinct columns in the same row have vanishing mixed moment. -/
private lemma rowPair_integral (S : ℕ) (K : ℝ) (c : Fin n → ℝ) (i j k : Fin n) :
    ∫ x, rowPair K c i j k x ∂rowLaw n S =
      if j = k then (if j = i then c i ^ 2 else 0) + K ^ 2 / S else 0 := by
  let b := Matrix.diagonal c i j
  let d := Matrix.diagonal c i k
  have hj := ((coord_L2 S j).integrable (by norm_num)).const_mul (d * K)
  have hk := ((coord_L2 S k).integrable (by norm_num)).const_mul (b * K)
  have hjk : Integrable (fun x : Fin n → ℝ => K ^ 2 * (x j * x k)) (rowLaw n S) :=
    ((coord_L2 S j).integrable_mul (coord_L2 S k)).const_mul _
  have he : rowPair K c i j k = fun x : Fin n → ℝ =>
      b * d - d * K * x j - b * K * x k + K ^ 2 * (x j * x k) := by
    funext x
    unfold rowPair b d
    ring
  rw [he, integral_add (((integrable_const (b * d)).sub' hj).sub' hk) hjk,
    integral_sub ((integrable_const (b * d)).sub' hj) hk,
    integral_sub (integrable_const (b * d)) hj]
  simp only [integral_const_mul, coord_mean, coord_pair, integral_const, probReal_univ,
    one_smul, mul_zero, sub_zero, b, d, Matrix.diagonal_apply]
  by_cases hjk' : j = k
  · subst k
    by_cases h : i = j
    · subst j
      simp only [eq_self, if_true]
      ring
    · simp only [eq_self, if_true, if_neg h, if_neg (Ne.symm h)]
      ring
  · simp only [if_neg hjk']
    by_cases h : i = j
    · subst j
      simp [hjk']
    · simp [h]

private def signedPair (K : ℝ) (c : Fin n → ℝ) (σ τ : Equiv.Perm (Fin n))
    (G : Fin n → Fin n → ℝ) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
    ∏ i, rowPair K c i (σ i) (τ i) (G i)

private lemma expansion (K : ℝ) (c : Fin n → ℝ) :
    (fun G : Fin n → Fin n → ℝ => (Matrix.diagonal c - K • Matrix.of G).det ^ 2) =
      fun G => ∑ σ, ∑ τ, signedPair K c σ τ G := by
  funext G
  rw [← Matrix.det_transpose, Matrix.det_apply', sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib] <;> rfl

private lemma signedPair_integrable (S : ℕ) (K : ℝ) (c : Fin n → ℝ)
    (σ τ : Equiv.Perm (Fin n)) :
    Integrable (signedPair K c σ τ) (Measure.pi fun _ : Fin n => rowLaw n S) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin n => rowLaw n S)
    (f := fun i => rowPair K c i (σ i) (τ i)) (fun i => rowPair_integrable S K c i _ _)
  exact h.const_mul (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ))

private lemma signedPair_integral (S : ℕ) (K : ℝ) (c : Fin n → ℝ)
    (σ τ : Equiv.Perm (Fin n)) :
    ∫ G, signedPair K c σ τ G ∂(Measure.pi fun _ : Fin n => rowLaw n S) =
      if τ = σ then ∏ i, ((if σ i = i then c i ^ 2 else 0) + K ^ 2 / S) else 0 := by
  unfold signedPair
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (μ := fun _ : Fin n => rowLaw n S) (fun i => rowPair K c i (σ i) (τ i))]
  simp_rw [rowPair_integral]
  by_cases h : τ = σ
  · subst τ
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
    simp
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra! hall
      exact h (Equiv.ext hall).symm
    rw [if_neg h]
    apply mul_eq_zero_of_right
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact if_neg hi

end DetMomentProof

open DetMomentProof

theorem det_sq_integrable {n S : ℕ} (K : ℝ) (c : Fin n → ℝ) :
    Integrable (fun G : Fin n → Fin n → ℝ => (Matrix.diagonal c - K • Matrix.of G).det ^ 2)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 (1 / (S : NNReal))) := by
  rw [expansion]
  exact integrable_finsetSum _ fun σ _ =>
    integrable_finsetSum _ fun τ _ => signedPair_integrable S K c σ τ

theorem det_sq_integral {n S : ℕ} (K : ℝ) (c : Fin n → ℝ) :
    ∫ G : Fin n → Fin n → ℝ, (Matrix.diagonal c - K • Matrix.of G).det ^ 2
      ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 (1 / (S : NNReal))) =
    ∑ σ : Equiv.Perm (Fin n), ∏ i, ((if σ i = i then c i ^ 2 else 0) + K ^ 2 / S) := by
  rw [expansion]
  change (∫ G, ∑ σ, ∑ τ, signedPair K c σ τ G ∂(Measure.pi fun _ : Fin n => rowLaw n S)) = _
  rw [integral_finsetSum _ (fun σ _ =>
    integrable_finsetSum _ fun τ _ => signedPair_integrable S K c σ τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun τ _ => signedPair_integrable S K c σ τ)]
  simp [signedPair_integral]

namespace DetMomentProof

open Finset

/-- A permutation fixing the complement of a set restricts to a permutation of the set. -/
private lemma count_fixed_complement {n : ℕ} (s : Finset (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i ∈ univ \ s, (if σ i = i then (1 : ℝ) else 0)) =
      (s.card.factorial : ℝ) := by
  simp only [Finset.prod_boole, Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [Finset.sum_boole]
  have h := Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun i => i ∈ s))
  rw [Fintype.card_perm, Fintype.card_coe] at h
  rw [h]
  apply congrArg (Nat.cast : ℕ → ℝ)
  symm
  apply Fintype.card_of_subtype
  intro σ
  simp

private lemma fixed_point_sum (n : ℕ) (a : ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i, ((if σ i = i then (1 : ℝ) else 0) + a)) =
      ∑ l ∈ range (n + 1), (n.descFactorial l : ℝ) * a ^ l := by
  classical
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ (univ : Finset (Fin n)).powerset,
        a ^ s.card * ∏ i ∈ univ \ s, (if σ i = i then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [show (∏ i, ((if σ i = i then (1 : ℝ) else 0) + a)) =
          ∏ i, (a + (if σ i = i then (1 : ℝ) else 0)) from
        prod_congr rfl (fun _ _ => add_comm _ _)]
      simpa only [prod_const] using
        Finset.prod_add (fun _ => a) (fun i => if σ i = i then (1 : ℝ) else 0) univ
    _ = ∑ s ∈ (univ : Finset (Fin n)).powerset, a ^ s.card * (s.card.factorial : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum, count_fixed_complement]
    _ = _ := by
      rw [Finset.sum_powerset, card_univ, Fintype.card_fin]
      refine sum_congr rfl fun l _ => ?_
      rw [Finset.sum_powersetCard l (univ : Finset (Fin n)) (fun j => a ^ j * (j.factorial : ℝ)),
        card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul]
      ring

private def growth (a x : ℝ) :=
  if 1 < a * x then x * Real.log (a * x) - x + 1 / a else 0

private lemma growth_nonneg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 ≤ growth a x := by
  unfold growth
  split
  · have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (mul_pos ha hx)) hx.le
    have e : x * (1 - (a * x)⁻¹) = x - 1 / a := by field_simp <;> ring
    rw [e] at h
    linarith
  · exact le_rfl

/-- The increment of the growth exponent dominates the logarithm of the next factor. -/
private lemma growth_step {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    a * x * Real.exp (growth a x) ≤ Real.exp (growth a (x + 1)) := by
  have hx' : 0 < x + 1 := by positivity
  by_cases h : 1 < a * x
  · have h' : 1 < a * (x + 1) := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha hx) (mul_pos ha hx'))
    rw [Real.log_div (mul_pos ha hx).ne' (mul_pos ha hx').ne'] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog hx'.le
    have e : (x + 1) * (a * x / (a * (x + 1)) - 1) = -1 := by
      field_simp
      <;> ring
    rw [e] at hm
    calc
      _ = Real.exp (Real.log (a * x) + growth a x) := by
        rw [Real.exp_add, Real.exp_log (mul_pos ha hx)]
      _ ≤ _ := by
        rw [Real.exp_le_exp, growth, growth, if_pos h, if_pos h']
        linarith
  · have e : growth a x = 0 := if_neg h
    rw [e, Real.exp_zero, mul_one]
    exact (le_of_not_gt h).trans (Real.one_le_exp (growth_nonneg ha hx'))

private lemma falling_bound {a : ℝ} (ha : 0 < a) (n l : ℕ) (hl : l ≤ n) :
    (n.descFactorial l : ℝ) * a ^ l ≤ Real.exp (growth a (n + 1)) := by
  induction n generalizing l with
  | zero =>
    have : l = 0 := by omega
    subst l
    rw [Nat.descFactorial_zero, Nat.cast_one, pow_zero, mul_one]
    exact Real.one_le_exp (growth_nonneg ha (by positivity))
  | succ n ih =>
    cases l with
    | zero =>
      rw [Nat.descFactorial_zero, Nat.cast_one, pow_zero, mul_one]
      exact Real.one_le_exp (growth_nonneg ha (by positivity))
    | succ l =>
      rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      calc
        _ = a * (n + 1) * ((n.descFactorial l : ℝ) * a ^ l) := by ring
        _ ≤ a * (n + 1) * Real.exp (growth a (n + 1)) :=
          mul_le_mul_of_nonneg_left (ih l (Nat.le_of_succ_le_succ hl)) (by positivity)
        _ ≤ _ := growth_step ha (by positivity)

private lemma growth_eq_D {K : ℝ} (hK : 0 < K) {S : ℕ} (hS : 0 < S) (n : ℕ) :
    growth (K ^ 2 / S) (n + 1) = 2 * S * D K (K ^ 2 * ((n + 1 : ℝ) / S)) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have e : K ^ 2 / S * (n + 1 : ℝ) = K ^ 2 * ((n + 1 : ℝ) / S) := by ring
  rw [growth, e, D]
  split_ifs
  · field_simp
    <;> ring
  · rw [mul_zero]

end DetMomentProof

theorem det_sq_bound {n S : ℕ} (hS : 0 < S) {K : ℝ} (hK : 0 < K) (c : Fin n → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    ∫ G : Fin n → Fin n → ℝ, (Matrix.diagonal c - K • Matrix.of G).det ^ 2
      ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 (1 / (S : NNReal))) ≤
    (n + 1) * Real.exp (2 * S * D K (K ^ 2 * ((n + 1 : ℝ) / S))) := by
  rw [det_sq_integral, ← growth_eq_D hK hS n]
  let a := K ^ 2 / (S : ℝ)
  have ha : 0 < a := by unfold a; positivity
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, ((if σ i = i then (1 : ℝ) else 0) + a) := by
      refine Finset.sum_le_sum fun σ _ => Finset.prod_le_prod₀ ?_ ?_
      · intro i _
        split <;> positivity
      · intro i _
        refine add_le_add ?_ le_rfl
        split_ifs
        · exact (sq_le_one_iff_abs_le_one _).mpr (hc i)
        · exact le_rfl
    _ = ∑ l ∈ Finset.range (n + 1), (n.descFactorial l : ℝ) * a ^ l := fixed_point_sum n a
    _ ≤ ∑ _l ∈ Finset.range (n + 1), Real.exp (growth a (n + 1)) := by
      exact Finset.sum_le_sum fun l hl => falling_bound ha n l
        (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem det_sq_integrable_nonvacuous :
    Integrable (fun G : Fin 1 → Fin 1 → ℝ =>
      (Matrix.diagonal (fun _ => (1 : ℝ)) - (1 : ℝ) • Matrix.of G).det ^ 2)
      (Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 => gaussianReal 0 1) := by
  simpa using det_sq_integrable (n := 1) (S := 1) 1 (fun _ => 1)

theorem det_sq_integral_nonvacuous :
    ∫ G : Fin 1 → Fin 1 → ℝ, (Matrix.diagonal (fun _ => (1 : ℝ)) - (1 : ℝ) • Matrix.of G).det ^ 2
      ∂(Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 => gaussianReal 0 1) = 2 := by
  have h := det_sq_integral (n := 1) (S := 1) 1 (fun _ => 1)
  rw [Fintype.sum_unique, Fintype.prod_unique, if_pos (Subsingleton.elim _ _)] at h
  norm_num at h ⊢
  exact h

theorem det_sq_bound_nonvacuous :
    ∃ (S : ℕ) (K : ℝ) (c : Fin 1 → ℝ), 0 < S ∧ 0 < K ∧ (∀ i, |c i| ≤ 1) ∧
      0 < ∫ G : Fin 1 → Fin 1 → ℝ, (Matrix.diagonal c - K • Matrix.of G).det ^ 2
        ∂(Measure.pi fun _ : Fin 1 => Measure.pi fun _ : Fin 1 => gaussianReal 0 (1 / (S : NNReal))) := by
  refine ⟨1, 1, fun _ => 1, by decide, one_pos, fun _ => by simp, ?_⟩
  rw [Nat.cast_one, div_one, det_sq_integral_nonvacuous]
  norm_num

end

end LVUnique
