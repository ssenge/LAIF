import Mathlib
import U12A4_Defs

/-!
# Row probabilities for a uniform matrix over `R / qR`

For `x ∈ R^d`, the rows of a uniform matrix are independent uniform elements of `R_q^d`; the map
`r ↦ r · x` from `R_q^d` to `R_q` has image `(a_x) / qR` with `a_x = (x_1, ..., x_d) + qR`, and all
its nonempty fibres have the same size.  Hence the probability that `A x ≡ y` modulo `q` is
`(Nm(a_x) / q^n)^m` when every `y_j ∈ a_x`, and `0` otherwise.
-/

open Ideal NumberField RingOfIntegers MeasureTheory U12L13 U12L19

set_option linter.unusedSectionVars false

namespace U12A4

section Fibres
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

lemma fibre_card_ker (f : G →+ H) (v : H) (hv : v ∈ f.range) :
    Nat.card {r : G // f r = v} = Nat.card f.ker := by
  obtain ⟨g, rfl⟩ := hv
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1 - g, by simp [AddMonoidHom.mem_ker, x.2]⟩
      invFun := fun x => ⟨x.1 + g, by simp [AddMonoidHom.mem_ker.1 x.2]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp }

lemma card_ker_mul_range [Finite G] (f : G →+ H) :
    Nat.card f.ker * Nat.card f.range = Nat.card G := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have h2 : Nat.card (G ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [h1, h2]; ring

open Classical in
/-- The fibre of a homomorphism over `v` has `|G| / |range|` elements if `v` is in the range and
none otherwise. -/
lemma card_fibre_mul [Finite G] (f : G →+ H) (v : H) :
    Nat.card {r : G // f r = v} * Nat.card f.range = if v ∈ f.range then Nat.card G else 0 := by
  split_ifs with h
  · rw [fibre_card_ker f v h, card_ker_mul_range]
  · have : IsEmpty {r : G // f r = v} := ⟨fun x => h ⟨x.1, x.2⟩⟩
    simp

end Fibres

section Rows
variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {c} ℚ K] (q : ℕ) [NeZero q] (d m : ℕ)

noncomputable section

/-- The dot product with a fixed vector, as an additive map `R_q^d → R_q`. -/
def rowHom (xb : Fin d → Rq K q) : (Fin d → Rq K q) →+ Rq K q where
  toFun r := r ⬝ᵥ xb
  map_zero' := zero_dotProduct _
  map_add' r s := add_dotProduct _ _ _

lemma mem_range_rowHom (xb : Fin d → Rq K q) (v : Rq K q) :
    v ∈ (rowHom K q d xb).range ↔ v ∈ Ideal.span (Set.range xb) := by
  rw [AddMonoidHom.mem_range, Ideal.mem_span_range_iff_exists_fun]
  rfl

lemma card_range_rowHom (xb : Fin d → Rq K q) :
    Nat.card (rowHom K q d xb).range = Nat.card (Ideal.span (Set.range xb)) :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun v => mem_range_rowHom K q d xb v))

lemma card_event (xb : Fin d → Rq K q) (v : Fin m → Rq K q) :
    Nat.card {A : Matrix (Fin m) (Fin d) (Rq K q) // A.mulVec xb = v} =
      ∏ i, Nat.card {r : Fin d → Rq K q // rowHom K q d xb r = v i} := by
  have e : {A : Matrix (Fin m) (Fin d) (Rq K q) // A.mulVec xb = v} ≃
      ∀ i, {r : Fin d → Rq K q // rowHom K q d xb r = v i} :=
    (Equiv.subtypeEquivRight (fun A => by
      rw [funext_iff]; rfl)).trans
      (Equiv.subtypePiEquivPi (p := fun i r => rowHom K q d xb r = v i))
  rw [Nat.card_congr e, Nat.card_pi]

lemma μA_apply (S : Set (Matrix (Fin m) (Fin d) (Rq K q))) :
    μA K q d m S = (Nat.card S : ENNReal) /
      (Nat.card (Matrix (Fin m) (Fin d) (Rq K q)) : ENNReal) := by
  classical
  unfold μA
  rw [Measure.uniformOfFinset_apply]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma card_matrix : Nat.card (Matrix (Fin m) (Fin d) (Rq K q)) =
    (Nat.card (Fin d → Rq K q)) ^ m := by
  have : Nat.card (Matrix (Fin m) (Fin d) (Rq K q)) = Nat.card (Fin m → Fin d → Rq K q) := rfl
  rw [this, Nat.card_pi]
  simp


open Classical in
/-- Probability that a uniform matrix sends `xb` to `v`: the rows are independent, each hits a given
point of the image ideal with probability one over its size. -/
theorem μA_event (xb : Fin d → Rq K q) (v : Fin m → Rq K q) :
    μA K q d m {A | A.mulVec xb = v} =
      if ∀ j, v j ∈ Ideal.span (Set.range xb)
      then ((Nat.card (Ideal.span (Set.range xb)) : ENNReal)⁻¹) ^ m else 0 := by
  have := finite_Rq K q
  set g := rowHom K q d xb with hg
  set r := Nat.card g.range with hr
  set N := Nat.card (Fin d → Rq K q) with hN
  have hr0 : 0 < r := Nat.card_pos
  have hN0 : 0 < N := Nat.card_pos
  have hS : Nat.card {A : Matrix (Fin m) (Fin d) (Rq K q) // A.mulVec xb = v} =
      ∏ i, Nat.card {r : Fin d → Rq K q // g r = v i} := card_event K q d m xb v
  have hfib1 : ∀ i, v i ∈ g.range → Nat.card {r : Fin d → Rq K q // g r = v i} * r = N := by
    intro i h
    have := card_fibre_mul g (v i)
    rwa [if_pos h] at this
  have hfib0 : ∀ i, v i ∉ g.range → Nat.card {r : Fin d → Rq K q // g r = v i} * r = 0 := by
    intro i h
    have := card_fibre_mul g (v i)
    rwa [if_neg h] at this
  have hset : {A : Matrix (Fin m) (Fin d) (Rq K q) | A.mulVec xb = v} =
      {A | A.mulVec xb = v} := rfl
  rw [μA_apply, card_matrix]
  have hcardS : Nat.card ↥{A : Matrix (Fin m) (Fin d) (Rq K q) | A.mulVec xb = v} =
      ∏ i, Nat.card {r : Fin d → Rq K q // g r = v i} := hS
  rw [hcardS]
  simp only [← mem_range_rowHom K q d xb, ← card_range_rowHom K q d xb, ← hg, ← hr]
  split_ifs with hall
  · have h1 : (∏ i, Nat.card {r : Fin d → Rq K q // g r = v i}) * r ^ m = N ^ m := by
      have : ∏ i : Fin m, (Nat.card {r : Fin d → Rq K q // g r = v i} * r) = ∏ _i : Fin m, N := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        exact hfib1 i (hall i)
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at this
    set S := ∏ i, Nat.card {r : Fin d → Rq K q // g r = v i} with hSdef
    have h1' : (S : ENNReal) * (r : ENNReal) ^ m = (N : ENNReal) ^ m := by exact_mod_cast h1
    have hNm : (N : ENNReal) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN0.ne')
    have hS0 : (S : ENNReal) ≠ 0 := by
      intro h; rw [h, zero_mul] at h1'; exact hNm h1'.symm
    have hSt : (S : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hRm : (r : ENNReal) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr0.ne')
    have hRt : (r : ENNReal) ^ m ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    rw [Nat.cast_pow, ← h1', div_eq_mul_inv, ENNReal.mul_inv (Or.inl hS0) (Or.inl hSt), ← mul_assoc,
      ENNReal.mul_inv_cancel hS0 hSt, one_mul, ENNReal.inv_pow]
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have : Nat.card {r : Fin d → Rq K q // g r = v j} = 0 := by
      have h := hfib0 j hj
      exact (Nat.mul_eq_zero.1 h).resolve_right hr0.ne'
    rw [Finset.prod_eq_zero (Finset.mem_univ j) this]
    simp


lemma card_Ma_mul (a : Ideal (𝓞 K)) (hqa : qI K q ≤ a) :
    Nat.card (Ma K q a) * Ideal.absNorm a = q ^ Nat.totient c := by
  have := finite_Rq K q
  have h1 : Nat.card (Rq K q) = Nat.card ((Rq K q) ⧸ Ma K q a) * Nat.card (Ma K q a) :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (Ma K q a).toAddSubgroup
  have h2 : Nat.card ((Rq K q) ⧸ Ma K q a) = Ideal.absNorm a := by
    rw [← card_quot_eq_absNorm]
    exact Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE hqa).toEquiv
  rw [card_Rq c K q, h2] at h1
  rw [h1]; ring

lemma Ma_axI {d : ℕ} (x : Fin d → 𝓞 K) :
    Ma K q (axI K q x) = Ideal.span (Set.range fun i => Ideal.Quotient.mk (qI K q) (x i)) := by
  unfold Ma axI
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_quotient_self, sup_bot_eq, ← Set.range_comp]
  rfl

/-- `a_x` divides `q R`, equivalently contains it. -/
theorem axI_dvd {d : ℕ} (x : Fin d → 𝓞 K) : axI K q x ∣ qI K q ∧ qI K q ≤ axI K q x :=
  ⟨Ideal.dvd_iff_le.2 le_sup_right, le_sup_right⟩


lemma inv_card_Ma {d : ℕ} (x : Fin d → 𝓞 K) :
    ((Nat.card (Ma K q (axI K q x)) : ENNReal)⁻¹) =
      ENNReal.ofReal ((Ideal.absNorm (axI K q x) : ℝ) / (q : ℝ) ^ Nat.totient c) := by
  have hqa := (axI_dvd K q x).2
  have h := card_Ma_mul c K q (axI K q x) hqa
  have hpos : 0 < Nat.card (Ma K q (axI K q x)) := Nat.card_pos
  have hN : 0 < Ideal.absNorm (axI K q x) := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0, mul_zero] at h; exact (pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) _).ne' h.symm)
  have hr : (Ideal.absNorm (axI K q x) : ℝ) / (q : ℝ) ^ Nat.totient c =
      ((Nat.card (Ma K q (axI K q x)) : ℝ))⁻¹ := by
    have h' : ((Nat.card (Ma K q (axI K q x)) : ℝ)) * (Ideal.absNorm (axI K q x) : ℝ) =
        (q : ℝ) ^ Nat.totient c := by exact_mod_cast h
    rw [← h']
    field_simp
  rw [hr, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hpos), ENNReal.ofReal_natCast]

open Classical in
/-- The probability that `A x ≡ y` modulo `q` for a uniform matrix `A` over `R / qR`: it is
`(Nm(a_x) / q^n)^m` if all `y_j ∈ a_x`, and `0` otherwise. -/
theorem prob_row {d m : ℕ} (x : Fin d → 𝓞 K) (y : Fin m → 𝓞 K) :
    μA K q d m {A | A.mulVec (fun i => Ideal.Quotient.mk (qI K q) (x i)) =
        fun j => Ideal.Quotient.mk (qI K q) (y j)} =
      if (∀ j, y j ∈ axI K q x) then
        ENNReal.ofReal (((Ideal.absNorm (axI K q x) : ℝ) / (q : ℝ) ^ Nat.totient c) ^ m)
      else 0 := by
  classical
  have hqa := (axI_dvd K q x).2
  rw [μA_event, ← Ma_axI]
  have hmem : ∀ j, (Ideal.Quotient.mk (qI K q) (y j) ∈ Ma K q (axI K q x)) ↔ y j ∈ axI K q x :=
    fun j => mk_mem_Ma K q _ hqa _
  simp only [hmem]
  split_ifs with h
  · rw [ENNReal.ofReal_pow (by positivity), ← inv_card_Ma c K q x]
  · rfl

end

end Rows

end U12A4
