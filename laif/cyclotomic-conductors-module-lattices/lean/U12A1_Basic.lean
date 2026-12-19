import U12A1_Defs

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Basic lemmas on determinants, normalized determinants and Gaussian masses
-/

namespace U12A1

open CycA Module Matrix

theorem det_real_cast {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ) :
    (Matrix.of fun i j => ((M i j : ℚ) : ℝ)).det = ((M.det : ℚ) : ℝ) := by
  have := (Rat.castHom ℝ).map_det M
  have h2 : (Matrix.of fun i j => ((M i j : ℚ) : ℝ)) = M.map (Rat.castHom ℝ) := rfl
  rw [h2]
  simpa using this.symm

theorem ndmin_le_nd_of (L : EucLat) (W : Submodule ℤ L.Λ) (hW : W ≠ ⊥) : ndmin L ≤ nd L W :=
  ndmin_le_nd L W hW

theorem ndmin_le_nd_top (L : EucLat) : ndmin L ≤ nd L ⊤ := by
  by_cases h : (⊤ : Submodule ℤ L.Λ) = ⊥
  · have h0 : ndmin L = 0 := by
      unfold ndmin
      haveI : IsEmpty {W : Submodule ℤ L.Λ // W ≠ ⊥} :=
        ⟨fun ⟨W, hW⟩ => hW (le_bot_iff.mp (h ▸ le_top))⟩
      simp
    rw [h0]; exact (nd_pos L _).le
  · exact ndmin_le_nd L ⊤ h

theorem rho_nonneg_arg (L : EucLat) (x : L.Λ) : (0 : ℝ) ≤ ((L.B x x : ℚ) : ℝ) :=
  Rat.cast_nonneg.mpr (B_self_nonneg L x)

/-- (Index) a sublattice of full rank has a determinant at least that of the lattice. -/
theorem detSq_le_of_le (L : EucLat) {W W' : Submodule ℤ L.Λ} (h : W ≤ W')
    (hr : rkL L W = rkL L W') : detSq L W' ≤ detSq L W := by
  set r := Module.finrank ℤ W' with hrdef
  have hrW : Module.finrank ℤ W = r := hr
  let b' : Basis (Fin r) ℤ W' := Module.finBasis ℤ W'
  let b : Basis (Fin r) ℤ W := (Module.finBasis ℤ W).reindex (finCongr hrW)
  let v : Fin r → W' := fun i => ⟨(b i : L.Λ), h (b i).2⟩
  let P : Matrix (Fin r) (Fin r) ℤ := b'.toMatrix v
  have hv_eq : ∀ i, (b i : L.Λ) = ∑ k, P k i • (b' k : L.Λ) := by
    intro i
    have hrepr := congrArg (fun y : W' => (y : L.Λ)) (b'.sum_repr (v i))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hrepr
    simp only [P, Module.Basis.toMatrix_apply]
    exact hrepr.symm
  have hG : gramB L W b =
      (P.map (Int.castRingHom ℚ))ᵀ * gramB L W' b' * (P.map (Int.castRingHom ℚ)) := by
    ext i j
    simp only [gramB, gramMat, Matrix.of_apply]
    rw [hv_eq i, hv_eq j]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, eq_intCast,
      zsmul_eq_mul, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hdet : (gramB L W b).det = ((P.det : ℤ) : ℚ) ^ 2 * (gramB L W' b').det := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hP : (P.map (Int.castRingHom ℚ)).det = (P.det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) P).symm
    rw [hP]
    ring
  have hW : detSq L W = |((gramB L W b).det : ℝ)| := by
    rw [detSq_eq L W b]
    congr 1
    exact det_real_cast (gramB L W b)
  have hW' : detSq L W' = |((gramB L W' b').det : ℝ)| := by
    rw [detSq_eq L W' b']
    congr 1
    exact det_real_cast (gramB L W' b')
  have hq : detSq L W = ((P.det : ℤ) : ℝ) ^ 2 * detSq L W' := by
    rw [hW, hW', hdet, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
  have hpos := detSq_pos L W
  have hpos' := detSq_pos L W'
  have hne : P.det ≠ 0 := by
    intro h0
    rw [h0] at hq
    simp at hq
    linarith
  have h1 : (1 : ℝ) ≤ ((P.det : ℤ) : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ P.det ^ 2 := by
      have := Int.one_le_abs hne
      nlinarith [sq_abs P.det]
    exact_mod_cast this
  rw [hq]
  nlinarith

/-- The rank of a primitive sublattice is smaller than the rank of a larger sublattice. -/
theorem rkL_lt_of_prim_lt (L : EucLat) {V W : Submodule ℤ L.Λ} (hV : IsPrim V) (hlt : V < W) :
    rkL L V < rkL L W := by
  have hle : V ≤ W := hlt.le
  have hmono : rkL L V ≤ rkL L W := Submodule.finrank_mono hle
  refine lt_of_le_of_ne hmono fun heq => ?_
  obtain ⟨w, hwW, hwV⟩ : ∃ w ∈ W, w ∉ V := by
    by_contra hc
    exact absurd (fun x hx => by_contra (fun hx' => hc ⟨x, hx, hx'⟩) : W ≤ V) (not_le_of_gt hlt)
  set V' : Submodule ℤ W := V.comap W.subtype with hV'
  have hV'rk : Module.finrank ℤ V' = rkL L V :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hq := Submodule.finrank_quotient_add_finrank V'
  have hzero : Module.finrank ℤ (W ⧸ V') = 0 := by
    have : Module.finrank ℤ W = rkL L W := rfl
    omega
  obtain ⟨a, ha0, ha⟩ := Module.finrank_eq_zero_iff.mp hzero (Submodule.Quotient.mk ⟨w, hwW⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha
  have haw : a • w ∈ V := ha
  apply hwV
  apply hV w
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
  rcases Int.natAbs_eq a with h | h
  · rw [← natCast_zsmul, ← h]; exact haw
  · rw [← natCast_zsmul]
    have : ((a.natAbs : ℕ) : ℤ) = -a := by omega
    rw [this, neg_smul]
    exact V.neg_mem haw

end U12A1
