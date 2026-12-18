import Mathlib
import U12Q2_Defs

/-!
# DilateReduce for module lattices: Gram-Schmidt and lattice lemmas used by the run
-/

open Finset InnerProductSpace Submodule

namespace U12Q2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma gs_inner_lt (B : ℕ → E) {i k : ℕ} (h : i < k) : inner ℝ (gramSchmidt ℝ B k) (B i) = 0 := by
  have hm : B i ∈ span ℝ (gramSchmidt ℝ B '' Set.Iic i) := mem_span_gramSchmidt ℝ B le_rfl
  refine Submodule.span_induction (p := fun x _ => inner ℝ (gramSchmidt ℝ B k) x = 0) ?_ ?_ ?_ ?_ hm
  · rintro x ⟨j, hj, rfl⟩
    exact gramSchmidt_orthogonal ℝ B (by have := Set.mem_Iic.1 hj; omega)
  · simp
  · intro x y _ _ hx hy; rw [inner_add_right, hx, hy]; simp
  · intro a x _ hx; rw [inner_smul_right, hx]; simp

lemma gs_inner_self (B : ℕ → E) (k : ℕ) :
    inner ℝ (gramSchmidt ℝ B k) (B k) = ‖gramSchmidt ℝ B k‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ B k]
  rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
  have : ∑ i ∈ Iio k, inner ℝ (gramSchmidt ℝ B k)
      ((inner ℝ (gramSchmidt ℝ B i) (B k) / (‖gramSchmidt ℝ B i‖ : ℝ) ^ 2) • gramSchmidt ℝ B i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ B (Finset.mem_Iio.1 hi).ne']
    simp
  simpa using this

lemma gsn_pos {B : ℕ → E} {r : ℕ} (h : IsBasis B r) {i : ℕ} (hi : i < r) : 0 < gsn B i := by
  unfold gsn
  have hne : gramSchmidt ℝ B i ≠ 0 := by
    intro h0
    have hm : B i ∈ span ℝ (B '' Set.Iio i) := by
      have := gramSchmidt_def' ℝ B i
      rw [h0, zero_add] at this
      rw [this]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [Submodule.starProjection_singleton]
      refine Submodule.smul_mem _ _ ?_
      have := gramSchmidt_mem_span ℝ B (j := j) le_rfl
      exact span_mono (Set.image_mono (fun x hx => by
        have := Set.mem_Iic.1 hx; have := Finset.mem_Iio.1 hj; exact Set.mem_Iio.2 (by omega))) this
    have hli : LinearIndepOn ℝ B (Set.Iio r) := h
    refine hli.notMem_span (Set.mem_Iio.2 hi) (span_mono (Set.image_mono ?_) hm)
    intro x hx
    have := Set.mem_Iio.1 hx
    exact ⟨Set.mem_Iio.2 (by omega), by simp; omega⟩
  exact norm_pos_iff.2 hne

lemma detB_pos {B : ℕ → E} {r : ℕ} (h : IsBasis B r) : 0 < detB B r :=
  Finset.prod_pos fun i hi => gsn_pos h (Finset.mem_range.1 hi)


lemma lat_succ (B : ℕ → E) (k : ℕ) : lat B (k + 1) = lat B k ⊔ span ℤ {B k} := by
  unfold lat
  have : Set.Iio (k + 1) = insert k (Set.Iio k) := by
    ext x; simp [Set.mem_Iio]
  rw [this, Set.image_insert_eq, span_insert, sup_comm]

lemma mem_lat_succ {B : ℕ → E} {k : ℕ} {x : E} (hx : x ∈ lat B (k + 1)) :
    ∃ y ∈ lat B k, ∃ z : ℤ, x = y + z • B k := by
  rw [lat_succ, Submodule.mem_sup] at hx
  obtain ⟨y, hy, t, ht, rfl⟩ := hx
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 ht
  exact ⟨y, hy, z, rfl⟩

lemma lat_mono {B : ℕ → E} {j k : ℕ} (h : j ≤ k) : lat B j ≤ lat B k := by
  unfold lat
  exact span_mono (Set.image_mono (fun x hx => Set.mem_Iio.2 (lt_of_lt_of_le (Set.mem_Iio.1 hx) h)))

lemma B_mem_lat {B : ℕ → E} {i k : ℕ} (h : i < k) : B i ∈ lat B k :=
  subset_span ⟨i, Set.mem_Iio.2 h, rfl⟩

lemma lat_zero (B : ℕ → E) : lat B 0 = ⊥ := by
  unfold lat; simp

lemma inner_gs_lat {B : ℕ → E} {k : ℕ} {y : E} (hy : y ∈ lat B k) :
    inner ℝ (gramSchmidt ℝ B k) y = 0 := by
  refine Submodule.span_induction (p := fun x _ => inner ℝ (gramSchmidt ℝ B k) x = 0) ?_ ?_ ?_ ?_ hy
  · rintro x ⟨i, hi, rfl⟩
    exact gs_inner_lt B (Set.mem_Iio.1 hi)
  · simp
  · intro x y _ _ hx hy; rw [inner_add_right, hx, hy]; simp
  · intro a x _ hx
    rw [show a • x = (a : ℝ) • x from (Int.cast_smul_eq_zsmul ℝ a x).symm, inner_smul_right, hx]; simp

/-- The dual vector of the last basis vector. -/
noncomputable def dualVec (B : ℕ → E) (k : ℕ) : E := (‖gramSchmidt ℝ B k‖ ^ 2)⁻¹ • gramSchmidt ℝ B k

lemma dualVec_inner {B : ℕ → E} {k : ℕ} (h : IsBasis B (k + 1)) {x : E} (hx : x ∈ lat B (k + 1)) :
    ∃ z : ℤ, inner ℝ (dualVec B k) x = (z : ℝ) ∧ ∃ y ∈ lat B k, x = y + z • B k := by
  obtain ⟨y, hy, z, rfl⟩ := mem_lat_succ hx
  refine ⟨z, ?_, y, hy, rfl⟩
  have hpos : 0 < ‖gramSchmidt ℝ B k‖ := by
    have := gsn_pos h (Nat.lt_succ_self k); simpa [gsn] using this
  unfold dualVec
  rw [inner_add_right, inner_smul_left, inner_smul_left, inner_gs_lat hy,
    show (z • B k) = (z : ℝ) • B k from (Int.cast_smul_eq_zsmul ℝ z (B k)).symm, inner_smul_right,
    gs_inner_self]
  simp only [conj_trivial, mul_zero, zero_add]
  field_simp

lemma dualVec_norm {B : ℕ → E} {k : ℕ} (h : IsBasis B (k + 1)) : ‖dualVec B k‖ = 1 / gsn B k := by
  have hpos : 0 < ‖gramSchmidt ℝ B k‖ := by
    have := gsn_pos h (Nat.lt_succ_self k); simpa [gsn] using this
  unfold dualVec gsn
  rw [norm_smul, norm_inv, norm_pow, norm_norm]
  field_simp

lemma dualVec_isDual {B : ℕ → E} {k : ℕ} (h : IsBasis B (k + 1)) : IsDual (lat B (k + 1)) (dualVec B k) := by
  refine ⟨?_, fun x hx => (dualVec_inner h hx).imp fun z hz => hz.1⟩
  unfold dualVec
  refine Submodule.smul_mem _ _ ?_
  unfold lat
  rw [Submodule.span_span_of_tower]
  have := gramSchmidt_mem_span ℝ B (j := k) (i := k) le_rfl
  refine span_mono (Set.image_mono ?_) this
  intro x hx; exact Set.mem_Iio.2 (Nat.lt_succ_of_le (Set.mem_Iic.1 hx))

/-- If `Λ ⊆ lat B (k+1)` is orthogonal to the dual vector of the last basis vector, then `Λ ⊆ lat B k`. -/
lemma le_lat_of_orth {B : ℕ → E} {k : ℕ} (h : IsBasis B (k + 1)) {Λ : Submodule ℤ E} (hΛ : Λ ≤ lat B (k + 1))
    (horth : ∀ x ∈ Λ, inner ℝ (dualVec B k) x = (0 : ℝ)) : Λ ≤ lat B k := by
  intro x hx
  obtain ⟨z, hz, y, hy, hxy⟩ := dualVec_inner h (hΛ hx)
  have h0 := horth x hx
  have hz0 : z = 0 := by rw [h0] at hz; exact_mod_cast hz.symm
  rw [hxy, hz0]; simpa using hy

lemma rk_lat {B : ℕ → E} {r : ℕ} (h : IsBasis B r) : rk (lat B r) = r := by
  unfold rk lat
  rw [Submodule.span_span_of_tower]
  have hli : LinearIndependent ℝ (fun i : Set.Iio r => B i) := h
  have := finrank_span_eq_card hli
  rw [Set.image_eq_range]
  simpa using this

end U12Q2
