import U12R_NTRU
import U12W_Example

/-!
# The lattice 3ℤ[i] ⊕ ℤ[i]

The normalized determinant of a Gaussian line is its minimum length.
The two successive quotient lengths are one and three.
-/
noncomputable section
namespace U12R.Square
open U12W U12W.Square Module Polynomial
set_option maxHeartbeats 1000000

abbrev P := level 1

def lengths (A : Submodule ℤ V) : Set ℝ := {r | ∃ x ∈ A, x ≠ 0 ∧ ‖x‖ = r}

def square : Input V := by
  classical
  exact ⟨slice 1, fun A => if A = slice 1 then Real.sqrt 3 else sInf (lengths A)⟩

theorem top_nd : square.nd square.M = Real.sqrt 3 := by simp [square]

theorem act_eq (x : V) : P.act x = Complex.I • x := by simp [P, level, action]

theorem smul_span {A : Submodule ℤ V} (ha : A.map P.act = A) {x : V} (hx : x ∈ A)
    (z : ℂ) : z • x ∈ realSpan A := by
  have hi : Complex.I • x ∈ A := by
    rw [← act_eq, ← ha]
    exact ⟨x, hx, rfl⟩
  have he : z • x = z.re • x + z.im • (Complex.I • x) := by
    conv_lhs => rw [← Complex.re_add_im z]
    have coe (r : ℝ) (v : V) : (r : ℂ) • v = r • v :=
      IsScalarTower.algebraMap_smul ℂ r v
    rw [add_smul, mul_smul, coe, coe]
  rw [he]
  exact (realSpan A).add_mem ((realSpan A).smul_mem _ (Submodule.subset_span hx))
    ((realSpan A).smul_mem _ (Submodule.subset_span hi))

def multiples (x : V) : ℂ →ₗ[ℝ] V := (LinearMap.id : ℂ →ₗ[ℝ] ℂ).smulRight x

theorem dim_multiples {x : V} (hx : x ≠ 0) : finrank ℝ (LinearMap.range (multiples x)) = 2 := by
  have hi : Function.Injective (multiples x) := smul_left_injective ℂ hx
  rw [LinearMap.finrank_range_of_inj hi, Complex.finrank_real_complex]

theorem shift_mem : shift ∈ vertical 1 := by
  refine ⟨⟨?_, ?_, by simp⟩, ?_⟩
  · exact ⟨0, by simp [shift]⟩
  · exact ⟨![1, 0], by simp [shift, coord]⟩
  · simp [shift]

theorem shift_length : ‖shift‖ = 1 := by
  have h : ‖shift‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [shift]
  nlinarith [norm_nonneg shift]

theorem shift_ne : shift ≠ 0 := norm_pos_iff.mp (by rw [shift_length]; exact one_pos)

theorem vertical_rank : rk (vertical 1) = 2 := by
  have he : realSpan (vertical 1) = LinearMap.range (multiples shift) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      have h0 : x 0 = 0 := hx.2
      refine ⟨x 1, ?_⟩
      change x 1 • shift = x
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [shift, h0]
    · rintro _ ⟨z, rfl⟩
      exact smul_span (A := vertical 1) (action_map 1 1) shift_mem z
  unfold rk
  rw [he, dim_multiples shift_ne]

theorem full_rank : rk (slice 1) = 4 := by
  let y : V := !₂[(3 : ℂ), 0]
  have hy : y ∈ slice 1 := by
    refine ⟨⟨![1, 0], ?_⟩, ⟨0, ?_⟩, by simp⟩ <;> simp [coord, y]
  have ha : (slice 1).map P.act = slice 1 := action_map 1 2
  have ht : realSpan (slice 1) = ⊤ := by
    apply top_unique
    intro x _
    have he : x = (x 0 / 3) • y + x 1 • shift := by
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [y, shift] <;> ring
    rw [he]
    exact (realSpan (slice 1)).add_mem (smul_span ha hy (x 0 / 3))
      (smul_span ha shift_mem.1 (x 1))
  unfold rk
  rw [ht, finrank_top, ← Module.finrank_mul_finrank ℝ ℂ V,
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]

theorem rank_two : RankTwo square P 4 := by
  refine ⟨full_rank, action_map 1 2, ?_⟩
  intro x _
  constructor
  · rw [act_eq, norm_smul, Complex.norm_I, one_mul]
  · change (aeval P.act (cyclotomic (2 ^ (1+1)) ℤ)) x = 0
    rw [CycA.cyclotomic_two_pow, pow_one, map_add, map_pow, aeval_X, map_one,
      pow_two, LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply,
      act_eq, act_eq, smul_smul, Complex.I_mul_I, neg_one_smul, neg_add_cancel]

theorem outside {i : ℕ} (hi : i < P.s) {x : V} (hm : x ∈ square.M)
    (hx : x ∉ P.T.F i) : P.T.ν (i+1) ≤ ‖x‖ := by
  by_contra! h
  have good : P.T.Good := filtration_good 1
  apply hx
  refine good.short_mem hi.le ?_ hm (le_refl ‖x‖)
  intro j hj hj'
  change j ≤ 2 at hj'
  have he : j = i+1 ∨ (i = 0 ∧ j = 2) := by omega
  rcases he with he | ⟨rfl, rfl⟩
  · rwa [he]
  · exact h.trans (good.increasing 1 le_rfl (by decide))

theorem min_one (A : Submodule ℤ V) (ha : A ≤ square.M) (hne : A ≠ ⊥) :
    1 ≤ square.nd A := by
  classical
  by_cases he : A = square.M
  · rw [he, top_nd, Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have he' : A ≠ slice 1 := he
  simp only [square, if_neg he']
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine le_csInf ⟨‖x‖, x, hx, hx0, rfl⟩ ?_
  rintro _ ⟨y, hy, hy0, rfl⟩
  exact outside (i := 0) (by decide) (ha hy)
    (by change y ∉ (⊥ : Submodule ℤ V); simpa using hy0)

theorem vertical_nd : square.nd (vertical 1) = 1 := by
  classical
  have hn : vertical 1 ≠ ⊥ := by
    intro h
    have hh := shift_mem
    rw [h, Submodule.mem_bot] at hh
    exact shift_ne hh
  have he : vertical 1 ≠ slice 1 := by
    intro h
    have := vertical_rank
    rw [h, full_rank] at this
    omega
  refine le_antisymm ?_ (min_one _ (fun _ hx => hx.1) hn)
  simp only [square, if_neg he]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, _, _, rfl⟩
    exact norm_nonneg _
  · exact ⟨shift, shift_mem, shift_ne, shift_length⟩

theorem square_profile : Profile square P 4 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun A ha hne => min_one A ha.1 hne⟩
  · intro i hi
    change i ≤ 2 at hi
    interval_cases i
    · exact (rk_bot (H := V)).symm
    · exact vertical_rank.symm
    · exact full_rank.symm
  · intro i hi
    change i < 2 at hi
    interval_cases i <;> decide
  · intro i hi _ _
    change i ≤ 2 at hi
    interval_cases i <;> decide
  · intro i hi hj
    change i ≤ 2 at hj
    interval_cases i
    · change (0 : ℝ) < 1 ∧ 0 < square.nd (vertical 1) ∧ 1 = square.nd (vertical 1) ^ 2
      rw [vertical_nd]; norm_num
    · change (0 : ℝ) < 3 ∧ 0 < square.nd square.M ∧ 9 = square.nd square.M ^ 4
      rw [top_nd, show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
  · intro i hi hj
    change 1 ≤ i at hi
    change i < 2 at hj
    have he : i = 1 := by omega
    subst i
    change (9 : ℝ) = 1 * 3 ^ (4 - 2 : ℕ)
    norm_num

theorem square_bound : LineBound square P 4 := by
  classical
  intro i hi A ha hout
  have hn := line_ne square P (by decide : 3 ≤ 4) ha
  change i < 2 at hi
  interval_cases i
  · exact min_one A ha.1.1 hn
  have hr : rk A = 2 := ha.2
  have he : A ≠ slice 1 := by
    intro h
    rw [h, full_rank] at hr
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  simp only [square, if_neg he]
  refine le_csInf ⟨‖x‖, x, hx, hx0, rfl⟩ ?_
  rintro _ ⟨y, hy, hy0, rfl⟩
  apply outside (i := 1) (by decide) (ha.1.1 hy)
  intro hyv
  have leA : LinearMap.range (multiples y) ≤ realSpan A := by
    rintro _ ⟨z, rfl⟩
    exact smul_span ha.1.2.1 hy z
  have eqA := Submodule.eq_of_le_of_finrank_eq leA ((dim_multiples hy0).trans hr.symm)
  apply hout
  intro z hz
  have hmem : z ∈ realSpan A := Submodule.subset_span hz
  rw [← eqA] at hmem
  obtain ⟨w, hw⟩ := hmem
  have hz0 : z 0 = 0 := by
    have hy' : y ∈ vertical 1 := hyv
    rw [← hw]
    change (w • y) 0 = 0
    simp [hy'.2]
  exact ⟨ha.1.1 hz, hz0⟩

/-- At conductor four the chain has two pieces, the answer is the
vertical Gaussian line, and the total charge is two. -/
theorem theorem11b_nonvacuous :
    3 ≤ (4 : ℕ) ∧ RankTwo square P 4 ∧ N1 exampleRun ∧ N2 exampleRun ∧
    E1 exampleRun ∧ E23 exampleRun ∧ Profile square P 4 ∧ LineBound square P 4 ∧
    Correct square P 4 ledger ∧ (run P ledger).res = some (vertical 1) ∧
    (run P ledger).out.2 = 2 := by
  exact ⟨by decide, rank_two, squareN1, unique_terms, additive, quotient_bound,
    square_profile, square_bound, theorem11b square exampleRun ledger (by decide)
      rank_two squareN1 unique_terms additive quotient_bound square_profile square_bound,
    rfl, rfl⟩

end U12R.Square
