import Mathlib
import CycH
import U12S_Arith

/-!
# Theorem 11(a): coordinates, tests and the probability that a sample passes

An orthonormal frame of `K_R^k` is given by the matrices `V i` (`n x kn`): row `j` of `V i` holds the
coordinates, in a fixed orthonormal basis of `K_R^k`, of the `j`-th power basis element of the `i`-th
copy of `R`.  Their Gram matrices are the Gram matrix `G` of the power basis, and different copies are
orthogonal.  The coefficient `y i j` is the inner product of `y` with the dual vector
`u = (G^{-1} V i)_j`, of squared length `(G^{-1})_{jj}`.

The tail bound [1, Lemma A.2(b)] at the center zero, for the identity operator and for the rank one
operators `y -> <v, y> v`, is the named hypothesis `TailBound`.
-/

noncomputable section

open Finset Matrix CycH Real

namespace U12S

variable {k n : ℕ}

/-- A frame: orthonormal coordinates of `K_R^k` adapted to the power basis. -/
structure Frame (k n : ℕ) where
  V : Fin k → Matrix (Fin n) (Fin (k * n)) ℝ
  G : Matrix (Fin n) (Fin n) ℝ
  gram : ∀ i, V i * (V i)ᵀ = G
  orth : ∀ i i', i ≠ i' → V i * (V i')ᵀ = 0
  inv : IsUnit G.det

/-- The coordinates of a lattice vector in the orthonormal basis. -/
def Frame.emb (Fr : Frame k n) (y : RK k n) : Fin (k * n) → ℝ :=
  fun m => ∑ i, ∑ j, (y i j : ℝ) * Fr.V i j m

/-- The dual vector of the `j`-th power basis element of the `i`-th copy. -/
def Frame.dual (Fr : Frame k n) (i : Fin k) (j : Fin n) : Fin (k * n) → ℝ :=
  (Fr.G⁻¹ * Fr.V i) j

theorem Frame.dual_V (Fr : Frame k n) (i i' : Fin k) (j j' : Fin n) :
    Fr.dual i j ⬝ᵥ Fr.V i' j' = if i = i' ∧ j = j' then 1 else 0 := by
  have h1 : (Fr.G⁻¹ * Fr.V i) * (Fr.V i')ᵀ = if i = i' then 1 else 0 := by
    rw [Matrix.mul_assoc]
    by_cases h : i = i'
    · subst h
      rw [if_pos rfl, Fr.gram, Matrix.nonsing_inv_mul _ Fr.inv]
    · rw [Fr.orth i i' h, Matrix.mul_zero, if_neg h]
  have h2 : Fr.dual i j ⬝ᵥ Fr.V i' j' = ((Fr.G⁻¹ * Fr.V i) * (Fr.V i')ᵀ) j j' := by
    first
      | rfl
      | simp [Frame.dual, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  rw [h2, h1]
  by_cases h : i = i'
  · simp [h, Matrix.one_apply]
  · simp [h]

/-- The `j`-th coefficient of the `i`-th copy is the inner product with the dual vector. -/
theorem Frame.dual_dot (Fr : Frame k n) (y : RK k n) (i : Fin k) (j : Fin n) :
    Fr.dual i j ⬝ᵥ Fr.emb y = (y i j : ℝ) := by
  have hs : Fr.dual i j ⬝ᵥ Fr.emb y =
      ∑ i', ∑ j', (y i' j' : ℝ) * (Fr.dual i j ⬝ᵥ Fr.V i' j') := by
    simp only [Frame.emb, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hs]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Frame.dual_V]
    · intro j' _ hj'
      simp [Frame.dual_V, Ne.symm hj']
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    apply Finset.sum_eq_zero
    intro j' _
    simp [Frame.dual_V, Ne.symm hi']
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The squared length of the dual vector is `(G^{-1})_{jj}`. -/
theorem Frame.dual_dot_self (Fr : Frame k n) (i : Fin k) (j : Fin n) :
    Fr.dual i j ⬝ᵥ Fr.dual i j = Fr.G⁻¹ j j := by
  have h := (CycH.dual_coeff (Fr.V i) (by rw [Fr.gram i]; exact Fr.inv) (fun _ => 0) j).2
  rw [Fr.gram i] at h
  exact h

theorem dotSelf_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ v ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.sum_nonneg fun m _ => mul_self_nonneg _

variable {Ω : Type*} [Fintype Ω]

/-- [1, Lemma A.2(b)] at the center `0`, for `y` with the law of the discrete Gaussian of width `s`:
for the identity operator, `Pr[ <y,y> >= (s^2/2π) (√N + √(2x))^2 ] <= e^(-x)`, and for the operator
`y -> <v,y> v` (trace and norm `<v,v>`), `Pr[ <v,y>^2 >= (s^2/2π) <v,v> (1 + √(2x))^2 ] <= e^(-x)`. -/
def TailBound {N : ℕ} (D : CycH.Dist Ω) (y : Ω → Fin N → ℝ) (s : ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x →
    D.pr (fun ω => s ^ 2 / (2 * π) * (Real.sqrt N + Real.sqrt (2 * x)) ^ 2 ≤ y ω ⬝ᵥ y ω) ≤
      Real.exp (-x)) ∧
  (∀ (v : Fin N → ℝ) (x : ℝ), v ≠ 0 → 0 ≤ x →
    D.pr (fun ω => s ^ 2 / (2 * π) * (v ⬝ᵥ v) * (1 + Real.sqrt (2 * x)) ^ 2 ≤ (v ⬝ᵥ y ω) ^ 2) ≤
      Real.exp (-x))

/-- The tests of Step 3: nonzero, norm at most `τ`, every coordinate in the orthonormal basis at most
`τ'`, every coefficient at most `μ τ'` in absolute value (squares are compared). -/
def PassY (Fr : Frame k n) (τ τ' μ : ℝ) (y : RK k n) : Prop :=
  y ≠ 0 ∧ Fr.emb y ⬝ᵥ Fr.emb y ≤ τ ^ 2 ∧ (∀ m, (Fr.emb y m) ^ 2 ≤ τ' ^ 2) ∧
    ∀ i j, ((y i j : ℤ) : ℝ) ^ 2 ≤ (μ * τ') ^ 2

/-- The `2 k n` failing events of the coordinate and coefficient tests. -/
def FailEv (Fr : Frame k n) (Z : Ω → RK k n) (τ' μ : ℝ) :
    Fin (k * n) ⊕ (Fin k × Fin n) → Ω → Prop
  | Sum.inl m, ω => τ' ^ 2 < (Fr.emb (Z ω) m) ^ 2
  | Sum.inr p, ω => (μ * τ') ^ 2 < ((Z ω p.1 p.2 : ℤ) : ℝ) ^ 2

theorem scaled_le {ς c τ' : ℝ} (hc : c * ς ^ 2 ≤ 2 * π * τ' ^ 2) :
    ς ^ 2 / (2 * π) * c ≤ τ' ^ 2 := by
  have h2pi : 0 < 2 * π := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h2pi]
  nlinarith [hc]

/-- Step 4, the norm: `Pr[ ‖y‖ > τ ] <= e^(-5)`. -/
theorem norm_prob (Fr : Frame k n) (D : CycH.Dist Ω) (Z : Ω → RK k n) {ς τ : ℝ}
    (hT : TailBound D (fun ω => Fr.emb (Z ω)) ς)
    (hn : (Real.sqrt ((k * n : ℕ) : ℝ) + Real.sqrt (2 * 5)) ^ 2 * ς ^ 2 ≤ 2 * π * τ ^ 2) :
    D.pr (fun ω => τ ^ 2 < Fr.emb (Z ω) ⬝ᵥ Fr.emb (Z ω)) ≤ Real.exp (-5) := by
  have hp := hT.1 5 (by norm_num)
  refine le_trans (D.pr_mono fun ω hω => ?_) hp
  have hω' : τ ^ 2 < Fr.emb (Z ω) ⬝ᵥ Fr.emb (Z ω) := hω
  have := scaled_le hn
  show ς ^ 2 / (2 * π) * (Real.sqrt ((k * n : ℕ) : ℝ) + Real.sqrt (2 * 5)) ^ 2 ≤
    Fr.emb (Z ω) ⬝ᵥ Fr.emb (Z ω)
  linarith

/-- Step 4, one coordinate or coefficient: probability at most `1 / (16 r)`, `r = k n`. -/
theorem coord_prob (Fr : Frame k n) (D : CycH.Dist Ω) (Z : Ω → RK k n) {ς τ' μ : ℝ}
    (hr : 0 < k * n) (hT : TailBound D (fun ω => Fr.emb (Z ω)) ς)
    (hμ : ∀ j, Fr.G⁻¹ j j ≤ μ ^ 2)
    (hc : (1 + Real.sqrt (2 * Real.log (16 * ((k * n : ℕ) : ℝ)))) ^ 2 * ς ^ 2 ≤ 2 * π * τ' ^ 2)
    (t : Fin (k * n) ⊕ (Fin k × Fin n)) :
    D.pr (FailEv Fr Z τ' μ t) ≤ (16 * ((k * n : ℕ) : ℝ))⁻¹ := by
  have hr1 : (1 : ℝ) ≤ ((k * n : ℕ) : ℝ) := by exact_mod_cast hr
  have hx0 : 0 ≤ Real.log (16 * ((k * n : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
  have hexp : Real.exp (-Real.log (16 * ((k * n : ℕ) : ℝ))) = (16 * ((k * n : ℕ) : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by linarith)]
  have hsc := scaled_le hc
  rcases t with m | ⟨i, j⟩
  · have hv : (Pi.single m (1 : ℝ) : Fin (k * n) → ℝ) ≠ 0 := by
      intro h
      have := congrFun h m
      simp at this
    have hp := hT.2 (Pi.single m (1 : ℝ)) _ hv hx0
    rw [hexp] at hp
    refine le_trans (D.pr_mono fun ω hω => ?_) hp
    have hω' : τ' ^ 2 < (Fr.emb (Z ω) m) ^ 2 := hω
    have h1 : (Pi.single m (1 : ℝ) : Fin (k * n) → ℝ) ⬝ᵥ Pi.single m 1 = 1 := by simp
    have h2 : ∀ w : Fin (k * n) → ℝ, (Pi.single m (1 : ℝ) : Fin (k * n) → ℝ) ⬝ᵥ w = w m := by
      intro w
      simp
    show ς ^ 2 / (2 * π) * ((Pi.single m (1 : ℝ) : Fin (k * n) → ℝ) ⬝ᵥ Pi.single m 1) *
      (1 + Real.sqrt (2 * Real.log (16 * ((k * n : ℕ) : ℝ)))) ^ 2 ≤
      ((Pi.single m (1 : ℝ) : Fin (k * n) → ℝ) ⬝ᵥ Fr.emb (Z ω)) ^ 2
    rw [h1, h2, mul_one]
    linarith
  · by_cases hv0 : Fr.dual i j = 0
    · refine le_trans (D.pr_mono (F := fun _ => False) fun ω hω => ?_) ?_
      · exfalso
        have hω' : (μ * τ') ^ 2 < ((Z ω i j : ℤ) : ℝ) ^ 2 := hω
        have h := Fr.dual_dot (Z ω) i j
        rw [hv0, zero_dotProduct] at h
        rw [← h] at hω'
        nlinarith [sq_nonneg (μ * τ')]
      · rw [CycH.pr_false D]
        positivity
    · have hvv : Fr.dual i j ⬝ᵥ Fr.dual i j = Fr.G⁻¹ j j := Fr.dual_dot_self i j
      have hvv0 : 0 ≤ Fr.dual i j ⬝ᵥ Fr.dual i j := dotSelf_nonneg _
      have hp := hT.2 (Fr.dual i j) _ hv0 hx0
      rw [hexp] at hp
      refine le_trans (D.pr_mono fun ω hω => ?_) hp
      have hω' : (μ * τ') ^ 2 < ((Z ω i j : ℤ) : ℝ) ^ 2 := hω
      have hd := Fr.dual_dot (Z ω) i j
      show ς ^ 2 / (2 * π) * (Fr.dual i j ⬝ᵥ Fr.dual i j) *
        (1 + Real.sqrt (2 * Real.log (16 * ((k * n : ℕ) : ℝ)))) ^ 2 ≤
        (Fr.dual i j ⬝ᵥ Fr.emb (Z ω)) ^ 2
      rw [hd]
      calc ς ^ 2 / (2 * π) * (Fr.dual i j ⬝ᵥ Fr.dual i j) *
            (1 + Real.sqrt (2 * Real.log (16 * ((k * n : ℕ) : ℝ)))) ^ 2
          = (ς ^ 2 / (2 * π) * (1 + Real.sqrt (2 * Real.log (16 * ((k * n : ℕ) : ℝ)))) ^ 2) *
            (Fr.dual i j ⬝ᵥ Fr.dual i j) := by ring
        _ ≤ τ' ^ 2 * (Fr.dual i j ⬝ᵥ Fr.dual i j) := mul_le_mul_of_nonneg_right hsc hvv0
        _ ≤ τ' ^ 2 * μ ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            rw [hvv]
            exact hμ j
        _ = (μ * τ') ^ 2 := by ring
        _ ≤ ((Z ω i j : ℤ) : ℝ) ^ 2 := hω'.le

/-- Step 4: some of the `2 k n` coordinate and coefficient tests fails with probability at most `1/8`. -/
theorem fail_prob (Fr : Frame k n) (D : CycH.Dist Ω) (Z : Ω → RK k n) {ς τ' μ : ℝ}
    (hr : 0 < k * n) (hT : TailBound D (fun ω => Fr.emb (Z ω)) ς)
    (hμ : ∀ j, Fr.G⁻¹ j j ≤ μ ^ 2)
    (hc : (1 + Real.sqrt (2 * Real.log (16 * ((k * n : ℕ) : ℝ)))) ^ 2 * ς ^ 2 ≤ 2 * π * τ' ^ 2) :
    D.pr (fun ω => ∃ t, FailEv Fr Z τ' μ t ω) ≤ 1 / 8 := by
  have hr1 : (1 : ℝ) ≤ ((k * n : ℕ) : ℝ) := by exact_mod_cast hr
  have hcard : (Fintype.card (Fin (k * n) ⊕ (Fin k × Fin n)) : ℝ) = 2 * ((k * n : ℕ) : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  refine (D.pr_exists_le (FailEv Fr Z τ' μ)).trans ?_
  calc ∑ t, D.pr (FailEv Fr Z τ' μ t)
      ≤ ∑ _t : Fin (k * n) ⊕ (Fin k × Fin n), (16 * ((k * n : ℕ) : ℝ))⁻¹ :=
        Finset.sum_le_sum fun t _ => coord_prob Fr D Z hr hT hμ hc t
    _ = (Fintype.card (Fin (k * n) ⊕ (Fin k × Fin n)) : ℝ) * (16 * ((k * n : ℕ) : ℝ))⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 1 / 8 := by
        rw [hcard]
        have : ((k * n : ℕ) : ℝ) ≠ 0 := ne_of_gt (by linarith)
        field_simp <;> ring

/-- Step 4: a sample `S` within statistical distance `2^(-4)` of `Z` (with `Z = 0` of probability at most
`3/4`) passes all tests with probability above `0.055`. -/
theorem pass_prob (Fr : Frame k n) (D : CycH.Dist Ω) (Z S : Ω → RK k n) {ς τ τ' μ : ℝ}
    (hr : 0 < k * n) (hT : TailBound D (fun ω => Fr.emb (Z ω)) ς)
    (hμ : ∀ j, Fr.G⁻¹ j j ≤ μ ^ 2)
    (hn : (Real.sqrt ((k * n : ℕ) : ℝ) + Real.sqrt (2 * 5)) ^ 2 * ς ^ 2 ≤ 2 * π * τ ^ 2)
    (hc : (1 + Real.sqrt (2 * Real.log (16 * ((k * n : ℕ) : ℝ)))) ^ 2 * ς ^ 2 ≤ 2 * π * τ' ^ 2)
    (hzero : D.pr (fun ω => Z ω = 0) ≤ 3 / 4)
    (hS : D.pr (fun ω => S ω ≠ Z ω) ≤ (2⁻¹ : ℝ) ^ 4) :
    (0.055 : ℝ) < D.pr (fun ω => PassY Fr τ τ' μ (S ω)) := by
  have h2 := norm_prob Fr D Z hT hn
  have h3 := fail_prob Fr D Z hr hT hμ hc
  have h := CycH.thm11a_pass D (fun ω => Z ω = 0)
    (fun ω => τ ^ 2 < Fr.emb (Z ω) ⬝ᵥ Fr.emb (Z ω)) (fun ω => ∃ t, FailEv Fr Z τ' μ t ω)
    (fun ω => S ω ≠ Z ω) hzero h2 h3 hS
  refine lt_of_lt_of_le h (D.pr_mono fun ω hω => ?_)
  have hω' : ¬ (Z ω = 0 ∨ τ ^ 2 < Fr.emb (Z ω) ⬝ᵥ Fr.emb (Z ω) ∨ (∃ t, FailEv Fr Z τ' μ t ω) ∨
      S ω ≠ Z ω) := hω
  push_neg at hω'
  obtain ⟨hz, hnorm, hfail, hSZ⟩ := hω'
  show PassY Fr τ τ' μ (S ω)
  rw [hSZ]
  refine ⟨hz, hnorm, fun m => ?_, fun i j => ?_⟩
  · have := hfail (Sum.inl m)
    simpa [FailEv] using this
  · have := hfail (Sum.inr (i, j))
    simpa [FailEv] using this

end U12S
