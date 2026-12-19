import Mathlib
import U12A4_Row

/-!
# Uniform images of a uniform matrix, and uniform coefficient windows

For `s ∈ R^d`, the image of a uniform matrix `A` over `R / qR` under `A ↦ A s` is uniform on
`(a_s / qR)^m`.  If `q` is prime and `Nm(a_s) ≤ q^{n/2}`, the coefficients of the rows of `A s`
at a window of positions entirely in the lower half or entirely in the upper half are uniform on
`F_q`, jointly independent.
-/

open Ideal NumberField RingOfIntegers MeasureTheory U12L13 U12L19

set_option linter.unusedSectionVars false

namespace U12A4

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {c} ℚ K] (q : ℕ) [NeZero q] (d m : ℕ)

open Classical in
/-- The pushforward of the uniform matrix measure under `A ↦ A s` is the uniform measure on
`(a_s / qR)^m`, a subset of `(R / qR)^m`. -/
theorem As_uniform {d : ℕ} (s : Fin d → 𝓞 K) :
    (μA K q d m).map (fun A => A.mulVec (fun i => Ideal.Quotient.mk (qI K q) (s i))) =
      Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin m =>
        ((Ma K q (axI K q s) : Ideal (Rq K q)) : Set (Rq K q)).toFinset) := by
  have := finite_Rq K q
  refine Measure.ext_of_singleton (fun v => ?_)
  rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete),
    Measure.uniformOfFinset_apply_singleton]
  have hpre : (fun A : Matrix (Fin m) (Fin d) (Rq K q) =>
      A.mulVec (fun i => Ideal.Quotient.mk (qI K q) (s i))) ⁻¹' {v} =
      {A | A.mulVec (fun i => Ideal.Quotient.mk (qI K q) (s i)) = v} := rfl
  rw [hpre, μA_event, ← Ma_axI]
  have hcard : (Fintype.piFinset fun _ : Fin m =>
        ((Ma K q (axI K q s) : Ideal (Rq K q)) : Set (Rq K q)).toFinset).card =
      Nat.card (Ma K q (axI K q s)) ^ m := by
    rw [Fintype.card_piFinset]
    simp [Set.toFinset_card, Nat.card_eq_fintype_card]
  have hmem : (v ∈ Fintype.piFinset fun _ : Fin m =>
        ((Ma K q (axI K q s) : Ideal (Rq K q)) : Set (Rq K q)).toFinset) ↔
      ∀ j, v j ∈ Ma K q (axI K q s) := by
    simp [Fintype.mem_piFinset]
  simp only [hmem, hcard]
  split_ifs <;> simp [ENNReal.inv_pow]

open Classical in
lemma card_window_fibre [Fact q.Prime] (a : Ideal (𝓞 K)) (W : Finset (Fin (pbZ c K).dim))
    (t : W → ZMod q) :
    (Finset.univ.filter (fun x : Rq K q => x ∈ Ma K q a ∧ (fun w : W => cfS c K q x w) = t)).card =
      Nat.card {x : Ma K q a // piW c K q a W x = t} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      left_inv := fun p => rfl
      right_inv := fun x => rfl }

open Classical in
/-- Uniform windows: if `q` is prime and `Nm(a_s) ≤ q^{n/2}`, the coefficients of the rows of `A s`
at a window `W` of positions in one half are uniform and independent. -/
theorem window_uniform [Fact q.Prime] {d : ℕ} (s : Fin d → 𝓞 K) (hs : s ≠ 0)
    (hN : ((Ideal.absNorm (axI K q s) : ℕ) : ℝ) ≤ (q : ℝ) ^ ((Nat.totient c : ℝ) / 2))
    (W : Finset (Fin (pbZ c K).dim))
    (hW : (∀ j ∈ W, 2 * (j : ℕ) < Nat.totient c) ∨ (∀ j ∈ W, Nat.totient c ≤ 2 * (j : ℕ))) :
    (μA K q d m).map (fun A j (w : W) =>
        cfS c K q ((A.mulVec (fun i => Ideal.Quotient.mk (qI K q) (s i))) j) w) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin m → W → ZMod q)) := by
  have hqa := (axI_dvd K q s).2
  have h13 := lemma13d c K q (axI K q s) hqa hN W hW
  set a := axI K q s with ha
  have := finite_Rq K q
  have hmap : (fun A : Matrix (Fin m) (Fin d) (Rq K q) => fun j (w : W) =>
        cfS c K q ((A.mulVec (fun i => Ideal.Quotient.mk (qI K q) (s i))) j) w) =
      (fun v : Fin m → Rq K q => fun j (w : W) => cfS c K q (v j) w) ∘
        (fun A : Matrix (Fin m) (Fin d) (Rq K q) =>
          A.mulVec (fun i => Ideal.Quotient.mk (qI K q) (s i))) := rfl
  rw [hmap, ← Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete),
    As_uniform K q m s]
  refine Measure.ext_of_singleton (fun t => ?_)
  rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete),
    Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply_singleton]
  set M := Nat.card (Ma K q a) with hM
  set Tj : Fin m → Finset (Rq K q) := fun j => Finset.univ.filter
    (fun x : Rq K q => x ∈ Ma K q a ∧ (fun w : W => cfS c K q x w) = t j) with hTj
  have hset : (Finset.filter (fun v => v ∈ (fun v : Fin m → Rq K q => fun j (w : W) =>
        cfS c K q (v j) w) ⁻¹' {t}) (Fintype.piFinset fun _ : Fin m =>
        ((Ma K q a : Ideal (Rq K q)) : Set (Rq K q)).toFinset)) = Fintype.piFinset Tj := by
    ext v
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Set.mem_toFinset, SetLike.mem_coe,
      Set.mem_preimage, Set.mem_singleton_iff, hTj, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ j
      exact ⟨h1 j, congr_fun h2 j⟩
    · intro h
      exact ⟨fun j => (h j).1, funext fun j => (h j).2⟩
  have hS : (Fintype.piFinset fun _ : Fin m =>
        ((Ma K q a : Ideal (Rq K q)) : Set (Rq K q)).toFinset).card = M ^ m := by
    rw [Fintype.card_piFinset]
    simp [Set.toFinset_card, Nat.card_eq_fintype_card, hM]
  have hF : ∀ j, (Tj j).card * q ^ W.card = M := fun j => by
    rw [hTj]
    simp only
    rw [card_window_fibre c K q a W (t j)]
    exact h13.2 (t j)
  have hprod : (Fintype.piFinset Tj).card * (q ^ W.card) ^ m = M ^ m := by
    rw [Fintype.card_piFinset]
    have : ∏ j : Fin m, ((Tj j).card * q ^ W.card) = ∏ _j : Fin m, M :=
      Finset.prod_congr rfl (fun j _ => hF j)
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at this
  rw [hset, hS, if_pos (Finset.mem_univ t), Finset.card_univ]
  have hcardW : Fintype.card (Fin m → W → ZMod q) = (q ^ W.card) ^ m := by
    simp [Fintype.card_fun, ZMod.card, pow_mul]
  rw [hcardW]
  have hMpos : 0 < M := Nat.card_pos
  have hQ : 0 < q ^ W.card := pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) _
  have hprod' : ((Fintype.piFinset Tj).card : ENNReal) * ((q ^ W.card : ℕ) : ENNReal) ^ m =
      (M : ENNReal) ^ m := by exact_mod_cast hprod
  have hMm : (M : ENNReal) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hMpos.ne')
  have hP0 : ((Fintype.piFinset Tj).card : ENNReal) ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod'; exact hMm hprod'.symm
  have hPt : ((Fintype.piFinset Tj).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Nat.cast_pow, ← hprod', div_eq_mul_inv, ENNReal.mul_inv (Or.inl hP0) (Or.inl hPt),
    ← mul_assoc, ENNReal.mul_inv_cancel hP0 hPt, one_mul, ← Nat.cast_pow]

end U12A4
