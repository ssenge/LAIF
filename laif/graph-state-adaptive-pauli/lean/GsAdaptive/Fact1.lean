import Mathlib

/-!
# A principal-minor fact for symmetric matrices

Over a field `K`, for a finite index type `ι`:

* `rows_linearIndependent`: if the principal submatrix `M[B, B]` is invertible, the rows of `M`
  indexed by `B` are linearly independent.
* `row_eq_vecMul`: if moreover `#B = rank M`, every row of `M` is the combination
  `(M[i, B] M[B, B]⁻¹) M[B, :]` of the rows indexed by `B`.
* `entry_eq`: the same identity entrywise, `M i j = ∑ b, (M[i, B] M[B, B]⁻¹) b * M b j`.
* `exists_principal_isUnit`: a symmetric matrix has a set `B` with `#B = rank M` and `M[B, B]`
  invertible.
* `exists_principal_isUnit_content`: the rank can be positive and smaller than the size.
-/

namespace GsAdaptive

open Matrix Submodule Module

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The principal submatrix `M[B, B]`. -/
abbrev psub (M : Matrix ι ι K) (B : Finset ι) : Matrix B B K := M.submatrix (↑) (↑)

/-- The rows `M[B, :]`. -/
abbrev rsub (M : Matrix ι ι K) (B : Finset ι) : Matrix B ι K := M.submatrix (↑) id

theorem rows_linearIndependent (M : Matrix ι ι K) (B : Finset ι) (hU : IsUnit (psub M B)) :
    LinearIndependent K (rsub M B).row := by
  have h := (linearIndependent_row_iff_isUnit (A := psub M B)).2 hU
  let f : (ι → K) →ₗ[K] (B → K) := LinearMap.funLeft K K ((↑) : B → ι)
  apply LinearIndependent.of_comp f
  convert h using 1
  funext b b'
  rfl

theorem row_eq_vecMul (M : Matrix ι ι K) (B : Finset ι) (hB : M.rank = B.card)
    (hU : IsUnit (psub M B)) (i : ι) :
    M i = ((fun b : B => M i b) ᵥ* (psub M B)⁻¹) ᵥ* rsub M B := by
  have hli := rows_linearIndependent M B hU
  have hle : span K (Set.range (rsub M B).row) ≤ span K (Set.range M.row) := by
    apply span_mono; rintro _ ⟨b, rfl⟩; exact ⟨b, rfl⟩
  have hfin : finrank K (span K (Set.range (rsub M B).row)) =
      finrank K (span K (Set.range M.row)) := by
    rw [finrank_span_eq_card hli, ← rank_eq_finrank_span_row, hB, Fintype.card_coe]
  have heq := eq_of_le_of_finrank_eq hle hfin
  have hmem : M.row i ∈ span K (Set.range (rsub M B).row) := by
    rw [heq]; exact subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun K).1 hmem
  have hrow : M i = c ᵥ* rsub M B := by
    change M.row i = _
    rw [← hc]; ext j; simp [vecMul, dotProduct, Finset.sum_apply, mul_comm]
  have hcB : (fun b : B => M i b) = c ᵥ* psub M B := by
    ext b; rw [hrow]; simp [vecMul, dotProduct]
  have hinv : psub M B * (psub M B)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hU)
  have hc' : c = (fun b : B => M i b) ᵥ* (psub M B)⁻¹ := by
    rw [hcB, vecMul_vecMul, hinv, vecMul_one]
  rw [hc'] at hrow
  exact hrow

theorem entry_eq (M : Matrix ι ι K) (B : Finset ι) (hB : M.rank = B.card)
    (hU : IsUnit (psub M B)) (i j : ι) :
    M i j = ∑ b : B, ((fun b : B => M i b) ᵥ* (psub M B)⁻¹) b * M b j := by
  have := congrFun (row_eq_vecMul M B hB hU i) j
  rw [this]; simp [vecMul, dotProduct]

theorem exists_principal_isUnit (M : Matrix ι ι K) (hM : M.IsSymm) :
    ∃ B : Finset ι, B.card = M.rank ∧ IsUnit (psub M B) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (K := K) M.row
  classical
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let B : Finset ι := Finset.univ.image a
  have hBa : ∀ b : B, ∃ k, a k = b := fun b => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 b.2; exact ⟨k, hk⟩
  let e : κ ≃ B := Equiv.ofBijective (fun k => ⟨a k, Finset.mem_image_of_mem a (Finset.mem_univ k)⟩)
    ⟨fun x y h => ha (congrArg Subtype.val h), fun b => by
      obtain ⟨k, hk⟩ := hBa b; exact ⟨k, Subtype.ext hk⟩⟩
  have hrange : Set.range (rsub M B).row = Set.range (M.row ∘ a) := by
    ext v; constructor
    · rintro ⟨b, rfl⟩; obtain ⟨k, hk⟩ := hBa b; exact ⟨k, by simp only [Function.comp]; rw [hk]; rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨e k, rfl⟩
  have hliB : LinearIndependent K (rsub M B).row := by
    have : (rsub M B).row = (M.row ∘ a) ∘ e.symm := by
      ext b j; simp only [Function.comp, rsub, submatrix_apply, row_apply, id]
      congr 2; exact (congrArg Subtype.val (e.apply_symm_apply b)).symm
    rw [this]; exact hli.comp _ e.symm.injective
  have hcard : B.card = M.rank := by
    rw [rank_eq_finrank_span_row, ← hspan, ← hrange, finrank_span_eq_card hliB, Fintype.card_coe]
  refine ⟨B, hcard, ?_⟩
  -- every row is a combination of the rows indexed by `B`
  have hallmem : ∀ i, M.row i ∈ span K (Set.range (rsub M B).row) := fun i => by
    rw [hrange, hspan]; exact subset_span ⟨i, rfl⟩
  choose C hC using fun i => (mem_span_range_iff_exists_fun K).1 (hallmem i)
  have hMC : ∀ i j, M i j = ∑ b : B, C i b * M b j := fun i j => by
    have := congrFun (hC i) j; simp [Finset.sum_apply] at this; rw [← this, Finset.univ_eq_attach]
  rw [← linearIndependent_row_iff_isUnit, Fintype.linearIndependent_iff]
  intro g hg b0
  have hg' : ∀ b' : B, ∑ b : B, g b * M b b' = 0 := fun b' => by
    have := congrFun hg b'; simpa [Finset.sum_apply] using this
  have hsym : ∀ x y, M x y = M y x := fun x y => by
    have := congrFun (congrFun hM y) x; simpa [transpose_apply] using this
  have hzero : ∑ b : B, g b • (rsub M B).row b = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rsub, submatrix_apply, row_apply, id,
      Pi.zero_apply]
    calc ∑ b : B, g b * M b j = ∑ b : B, g b * ∑ b' : B, C j b' * M b' b := by
          refine Finset.sum_congr rfl fun b _ => ?_; rw [hsym, hMC]
      _ = ∑ b' : B, C j b' * ∑ b : B, g b * M b b' := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hsym (b' : ι) b]; ring
      _ = 0 := by simp only [hg', mul_zero, Finset.sum_const_zero]
  exact (Fintype.linearIndependent_iff.1 hliB) g hzero b0

/-- Content: the all-ones `2 × 2` matrix over `ZMod 2` has rank `1 < 2`, and the fact picks a
single invertible diagonal entry. -/
theorem exists_principal_isUnit_content :
    ∃ B : Finset (Fin 2), B.card = 1 ∧ IsUnit (psub (Matrix.of fun _ _ => (1 : ZMod 2)) B) := by
  refine ⟨{0}, rfl, ?_⟩
  rw [isUnit_iff_isUnit_det]
  have : (psub (Matrix.of fun _ _ => (1 : ZMod 2)) ({0} : Finset (Fin 2))).det = 1 := by
    rw [det_unique]; rfl
  rw [this]; exact isUnit_one

end GsAdaptive
