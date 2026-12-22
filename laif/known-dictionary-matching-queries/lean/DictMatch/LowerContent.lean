import DictMatch.Lower

/-!
# Concrete instance `m = 3`, `k = 1`, `n = 3` (non-vacuity of Proposition 2)

The dictionary is `{102, 120}`, the hard family has the four texts `1 u` with `u ∈ {0,2}^2`,
and a two-query unitary algorithm decides occurrence exactly on the family.
-/

namespace DictMatch

open Matrix

/-- The dictionary `D_1` for `m = 3`. -/
theorem dict_3_1 : dict 3 1 = {![1, 0, 2], ![1, 2, 0]} := by decide

/-- The hard family for `m = n = 3`. -/
theorem hard_3_3 :
    hardFamily 3 3 = {![1, 0, 0], ![1, 0, 2], ![1, 2, 0], ![1, 2, 2]} := by decide

theorem dict_3_1_card : (dict 3 1).card = Nat.choose 2 1 := dict_card (by norm_num) 1

/-- Occurrence equals `OR ∘ EXACT_1` on the hard family, by computation. -/
theorem equiv_3_3 : ∀ z, occFn 3 1 3 (embed 3 3 z) = orExact 3 1 3 z := by decide

/-- A text outside the hard family: the block reading says `EXACT_1` holds, but no pattern occurs. -/
theorem outside_family :
    ![0, 2, 0] ∉ hardFamily 3 3 ∧ occFn 3 1 3 ![0, 2, 0] = false ∧
      decide ((Finset.univ.filter fun i : Fin 2 => (![0, 2, 0] : Fin 3 → ZMod 3) i.succ = 2).card = 1)
        = true := by
  refine ⟨by rw [hard_3_3]; decide, by decide, by decide⟩

/-- A wrong dictionary (weight `k + 1 = 2` instead of `1`): the equivalence fails. -/
theorem wrong_dict : ∃ z, occFnD (dict 3 2) 3 (embed 3 3 z) ≠ orExact 3 1 3 z := by decide

/-! ### A two-query unitary algorithm -/

abbrev I3 := Idx 3 Unit

/-- The register shift `(j, a, w) ↦ (j - 1, a, w)`. -/
def shiftE : I3 ≃ I3 := (Equiv.subRight (1 : Fin 3)).prodCongr (Equiv.refl _)

/-- The permutation matrix of `shiftE`; it moves the position register from `1` to `2`. -/
def U1m : Matrix I3 I3 ℂ := (1 : Matrix I3 I3 ℂ).submatrix shiftE id

theorem U1m_unitary : U1m ∈ unitaryGroup I3 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have : star U1m * U1m = ((1 : Matrix I3 I3 ℂ)ᴴ * 1).submatrix id id := by
    rw [← Matrix.submatrix_mul_equiv (1 : Matrix I3 I3 ℂ)ᴴ 1 id shiftE id]
    simp [U1m, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
  rw [this]; simp

noncomputable def algU : ℕ → unitaryGroup I3 ℂ := fun t => if t = 1 then ⟨U1m, U1m_unitary⟩ else 1

/-- Start in `|1, 0⟩`, query, shift the position register, query, accept iff the letter register
holds `2` (that is `x_1 + x_2 = 2`). -/
noncomputable def alg3 : QAlg 3 Unit where
  U := algU
  init := Pi.single (1, 0, ()) 1
  init_norm := by simp [Pi.single_apply]
  acc := Finset.univ.filter fun p => p.2.1 = 2

theorem state_alg3 (x : Fin 3 → ZMod 3) :
    alg3.state x 2 = fun q => if q = ((2 : Fin 3), x 2 + x 1, ()) then 1 else 0 := by
  funext q
  have h0 : ((algU 0 : unitaryGroup I3 ℂ) : Matrix I3 I3 ℂ) = 1 := by simp [algU]
  have h2 : ((algU 2 : unitaryGroup I3 ℂ) : Matrix I3 I3 ℂ) = 1 := by simp [algU]
  have h1 : ((algU 1 : unitaryGroup I3 ℂ) : Matrix I3 I3 ℂ) = U1m := by simp [algU]
  have hU1 : ∀ ψ : Vec 3 Unit, U1m *ᵥ ψ = ψ ∘ shiftE := by
    intro ψ
    have := Matrix.submatrix_mulVec_equiv (1 : Matrix I3 I3 ℂ) ψ shiftE (Equiv.refl _)
    simpa [U1m] using this
  simp only [QAlg.state, alg3, h0, h2, h1, Matrix.one_mulVec, hU1]
  simp only [oracle, Function.comp, shiftE, Equiv.prodCongr_apply, Equiv.subRight_apply,
    Prod.map, Equiv.refl_apply, Pi.single_apply, Prod.mk.injEq]
  obtain ⟨j, a, w⟩ := q
  fin_cases j <;> simp [Fin.ext_iff, sub_sub, sub_eq_zero]

theorem accProb_alg3 (x : Fin 3 → ZMod 3) :
    alg3.accProb x 2 = if x 2 + x 1 = 2 then 1 else 0 := by
  unfold QAlg.accProb
  rw [state_alg3]
  have : ∀ q : Idx 3 Unit, Complex.normSq (if q = ((2 : Fin 3), x 2 + x 1, ()) then (1 : ℂ) else 0)
      = if q = ((2 : Fin 3), x 2 + x 1, ()) then 1 else 0 := by
    intro q; split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_ite_eq' alg3.acc]
  simp [alg3]

/-- On the hard family, occurrence is `x_1 + x_2 = 2`. -/
theorem occ_iff_sum : ∀ z, occFn 3 1 3 (embed 3 3 z) = true ↔
    embed 3 3 z 2 + embed 3 3 z 1 = 2 := by decide

/-- The two-query algorithm computes occurrence of `D_1` on the hard family with error `0`,
hence with error `1/3`. -/
theorem alg3_computes : Computes alg3 2 (hardFamily 3 3) (occFn 3 1 3) (1 / 3) := by
  intro x hx
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx
  have h := occ_iff_sum z
  rw [accProb_alg3]
  constructor
  · intro ht
    have := h.1 ht
    rw [if_pos this]; norm_num
  · intro hf
    have : ¬ embed 3 3 z 2 + embed 3 3 z 1 = 2 := fun h' => by
      have := h.2 h'; rw [hf] at this; exact absurd this (by decide)
    rw [if_neg this]; norm_num

/-- The hypotheses of the main theorem are satisfiable by this instance, and the conclusion is the
number `√(1/2)/36 ≤ 2 ≤ n`. -/
theorem instance_consistent (hA : AdversaryLowerBound) (hE : ExactAdversary) (hC : Composition)
    (hO : OrAdversary) : Real.sqrt (((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 6) / 36 ≤ ((2 : ℕ) : ℝ) :=
  prop2_lower_bound hA hE hC hO (m := 3) (n := 3) (k := 1) (by norm_num) (by norm_num)
    (by norm_num) alg3 2 alg3_computes

theorem instance_number : Real.sqrt (((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 6) / 36 ≤ 3 := by
  have : Real.sqrt (((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / 6) ≤ 1 := by
    rw [Real.sqrt_le_one]; norm_num
  linarith

end DictMatch
