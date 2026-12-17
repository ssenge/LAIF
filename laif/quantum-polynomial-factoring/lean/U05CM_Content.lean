import U05CM_Main
import U05CM_Branching

namespace U05CM
open U05C2 U05T1 Polynomial Filter Topology

noncomputable def linear : Small where
  p := 1 / 2
  attempt := fun m _ _ => m
  check := fun m _ _ => m

theorem linear_bound : SmallDegreeBound 0 linear := by
  refine ⟨le_rfl, by norm_num [linear], _, bnd_const 1 zero_le_one, ?_⟩
  intro n m t L _ _ _ _
  simp [linear]

def splitShape : ShapeOrders := fun _ _ _ => 1

theorem split_tail : ShapeTail splitShape := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro τ hτ
  apply Eventually.of_forall
  intro n q _
  have ht : 0 ≤ τ := by linarith
  have hn := Real.log_natCast_nonneg n
  have hc : 0 ≤ cutoff n τ := by unfold cutoff; positivity
  have he : ¬ cutoff n τ < Real.log (1 : ℝ) := by simpa using hc
  simp only [splitShape, Nat.cast_one, he, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
  positivity

/-- A power of a linear polynomial has one squarefree piece and no large remainder. -/
def linearTrace (n t : ℕ) (hn : 1 ≤ n) : Trace n t 1 where
  pieces := [1]
  positive := by simp
  sum_le := by simpa using hn
  fast := {
    roots := [RT.mk 1 1 [1] []]
    valid := by
      intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact Wf.mk zero_lt_one hn (by simp) (by simp) (one_dvd _) (by simp) (by simp) (by simp)
    total := by simpa [degSum, RT.degs] using hn }
  slow := ⟨[], by simp, by simp [degSum]⟩
  order_pos := zero_lt_one
  divides := by simp [RT.d]

/-- A cubic squarefree stage. The polynomial fallback still satisfies its own bound. -/
noncomputable def inflated : Prims :=
  { P0 with Csq := fun n _ => (n : ℝ) ^ 3, Cfb := fun n _ => (n : ℝ) ^ 3 }

theorem remaining_costs : Cited { inflated with Csq := P0.Csq } := by
  have h := cited_zero
  refine ⟨h.arith, h.frob, h.multi, h.ddf, h.order, h.step, h.facord, h.sqedf, 3, 0, ?_⟩
  intro n L _
  change 0 ≤ (n : ℝ) ^ 3 ∧ (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 * L ^ 0
  rw [pow_zero, mul_one]
  exact ⟨by positivity, pow_le_pow_left₀ (by positivity) (by linarith) _⟩

theorem inflated_charge {n t : ℕ} (F : Forest n t) (b : ℕ) (r L : ℝ) :
    0 ≤ charge F (node inflated n b r L) := by
  unfold charge
  apply QuantumBranching.list_map_sum_nonneg
  intro k _
  apply QuantumBranching.list_map_sum_nonneg
  intro m _
  simp only [node, inflated, P0, mul_zero, zero_add]
  positivity

theorem inflated_linear {n : ℕ} (hn : 1 ≤ n) (L : ℝ) :
    let R := linearTrace n (tpar 0 n) hn
    (n : ℝ) ^ 3 ≤ slowCost inflated linear R L ∧
    (n : ℝ) ^ 3 ≤ expected inflated linear R L := by
  let R := linearTrace n (tpar 0 n) hn
  have hc : 0 ≤ (R.pieces.map (piece linear inflated (tpar 0 n) L)).sum := by
    apply QuantumBranching.list_map_sum_nonneg
    intro m _
    unfold piece checked
    rw [repeatCost_eq (by norm_num [linear] : 0 < linear.p) (by norm_num [linear])]
    simp only [linear, inflated, P0, mul_zero, add_zero]
    positivity
  have hs : (n : ℝ) ^ 3 ≤ slowCost inflated linear R L :=
    (le_add_of_nonneg_right hc).trans (le_add_of_nonneg_right
      (inflated_charge R.slow (PolyFactor.ell n (tpar 0 n)) (repeatCost inflated.pc1 1) L))
  have hf : (n : ℝ) ^ 3 ≤ fastCost inflated R L :=
    le_add_of_nonneg_right (inflated_charge R.fast (bits n) (trials n) L)
  have hw : 0 ≤ weight inflated R := by
    unfold weight
    split_ifs
    · exact (miss_bounds (by norm_num [inflated, P0] : 1 / 2 ≤ inflated.pc1)
        (by norm_num [inflated, P0]) _ _).1
    · exact zero_le_one
  exact ⟨hs, hf.trans (le_add_of_nonneg_right (mul_nonneg hw (le_trans (by positivity) hs)))⟩

/-- The probability 1/2 and equal trial and check costs attain the factor four.
A cubic squarefree charge violates both uniform time conclusions. -/
theorem theorem1_content :
    ReductionCosts P0 ∧ SmallDegreeBound 0 linear ∧ ShapeTail splitShape ∧
    checked linear 2 2 (fieldLog 2) = 8 ∧
    TimeBounds 0 P0 linear ∧ Typical 0 P0 linear splitShape ∧
    Cited { inflated with Csq := P0.Csq } ∧
    ¬ TimeBounds 0 inflated linear ∧ ¬ Typical 0 inflated linear splitShape := by
  have h := cited_zero
  have hc : ReductionCosts P0 :=
    ⟨h.order, by norm_num [P0], h.step, h.sqedf, h.arith⟩
  have H := theorem1 le_rfl (by norm_num) P0 hc linear linear_bound splitShape split_tail
  refine ⟨hc, linear_bound, split_tail, ?_, H.1, H.2.1, remaining_costs, ?_, ?_⟩
  · rw [H.2.2.2]
    norm_num [linear]
  · rintro ⟨ε, _, C, _, hε, _, hb⟩
    obtain ⟨n, hn, hbad⟩ := cubic_exceeds (L := fieldLog 2)
      (by norm_num : (1 : ℝ) + 0 / (1 + 0) ≤ 5 / 3) hε C
    have hn1 : 1 ≤ n := by omega
    have hle := (hb n 2 hn Nat.prime_two.isPrimePow 1 (linearTrace n _ hn1)).1
    exact hbad.not_ge ((inflated_linear hn1 _).1.trans hle)
  · rintro ⟨_, η, D, hη, hb⟩
    obtain ⟨n, hn, hbad⟩ := cubic_exceeds (L := fieldLog 2) (by norm_num : (1 : ℝ) ≤ 5 / 3) hη D
    have hn1 : 1 ≤ n := by omega
    let x : Fin n → Fin 2 := fun _ => 0
    have hx : x ∉ exceptional splitShape n 2 := by
      intro hmem
      have hlt : 1 < 2 ^ bits n := one_lt_pow₀ (by norm_num) (by unfold bits; positivity)
      exact hlt.not_ge (Finset.mem_filter.mp hmem).2
    have hle := hb n 2 hn Nat.prime_two.isPrimePow x hx (linearTrace n _ hn1)
    exact hbad.not_ge ((inflated_linear hn1 _).2.trans hle)

/-- The input X^n over the binary field. -/
noncomputable def powerRun (n t G c7 : ℕ) (hn : 1 ≤ n) : Run (ZMod 2) n t G c7 where
  f := X ^ n
  hf := monic_X_pow _
  hdeg := natDegree_X_pow_le _
  gs := [Polynomial.X]
  rs := []
  hgs := by
    rw [List.prod_cons, List.prod_nil, mul_one]
    exact dvd_pow_self _ (by omega)
  hrs := by simp
  hgmon := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact ⟨monic_X, irreducible_X.ne_one⟩
  hrmon := by simp
  hbig := by
    intro p hp h
    simp only [List.prod_nil] at h
    exact (hp.not_isUnit (isUnit_of_dvd_one h)).elim
  lvsS := []
  lvsL := []
  chainS := by simp [ChainFrom]
  chainL := by simp [ChainFrom]
  monS := by simp
  monL := by simp
  depthS := by simp
  depthL := by simp

theorem inflated_power (D : DivisorData 2 0 (fun _ _ => 0)) (n0 c7 n : ℕ)
    (hn : 1 ≤ n) (L : ℝ) :
    (n : ℝ) ^ 3 ≤ algCost inflated D n0 c7 n L (powerRun n _ _ c7 hn) := by
  unfold algCost
  split_ifs
  · exact le_rfl
  · simp only [mainCost, powerRun, List.map_nil, List.map_cons, List.sum_cons, List.sum_nil,
      callCost, inflated, P0, mul_zero, add_zero]
    apply le_add_of_nonneg_right
    unfold preCost
    positivity

/-- The factorial cover realizes D(2,0). The binary inputs X^n violate the
bound for every cutoff and every vanishing exponent with a cubic charge. -/
theorem corollary2_content :
    DivisorHyp 2 0 (fun _ _ => 0) ∧ DivisorCosts P0 ∧
    DivisorTime.{0} 2 0 (fun _ _ => 0) P0 3 ∧
    Cited { inflated with Csq := P0.Csq } ∧
    ¬ DivisorTime.{0} 2 0 (fun _ _ => 0) inflated 3 := by
  refine ⟨divisorHyp_two_zero, cited_zero,
    U05CM.corollary2 (by norm_num) le_rfl P0 cited_zero divisorHyp_two_zero 3, remaining_costs, ?_⟩
  rintro ⟨D, n0, ε, C, hε, hb⟩
  obtain ⟨n, hn, hbad⟩ := cubic_exceeds (L := fieldLog (Fintype.card (ZMod 2)))
    (by norm_num : (1 : ℝ) + max 2 0 / (1 + max 2 0) ≤ 5 / 3) hε C
  have hn1 : 1 ≤ n := by omega
  have hle := (hb (ZMod 2) n hn1 (powerRun n _ _ 3 hn1)).1
  exact hbad.not_ge ((inflated_power D n0 3 n hn1 _).trans hle)

end U05CM
