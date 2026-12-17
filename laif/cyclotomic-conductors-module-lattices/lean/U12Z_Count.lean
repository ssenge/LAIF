import U12Z_Norm
import U12L13_ProbB

/-!
# Counting differences and fibres

A nonzero secret difference determines a linear map on one row. The index of
its image is the norm of the inverse image ideal in the ring of integers.
-/

open Targets U12L12

namespace U12Z

noncomputable section

set_option maxHeartbeats 800000

variable (c : ℕ) [NeZero c] (q : ℕ)

/-- Elements of the power basis box of radius 2B. -/
abbrev Box (B : ℕ) := {x : Rc c // CoefBound c (2 * B) x}

def encode (B : ℕ) (x : Box c B) :
    Fin c.totient → ↥(Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ))) :=
  fun i => ⟨coef c x.val i, Finset.mem_Icc.mpr (abs_le.mp (by simpa using x.property i))⟩

lemma encode_injective (B : ℕ) : Function.Injective (encode c B) := by
  intro x y h
  exact Subtype.ext (coef_ext c fun i => congrArg Subtype.val (congrFun h i))

instance boxFinite (B : ℕ) : Finite (Box c B) :=
  Finite.of_injective _ (encode_injective c B)

lemma card_box (B : ℕ) : Nat.card (Box c B) ≤ (4 * B + 1) ^ c.totient := by
  refine (Nat.card_le_card_of_injective _ (encode_injective c B)).trans ?_
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_finsetCard, Int.card_Icc]
  have h : (2 * (B : ℤ) + 1 - -(2 * (B : ℤ))).toNat = 4 * B + 1 := by omega
  rw [h]

/-- The nonzero secret differences. -/
abbrev Secrets (d B : ℕ) :=
  {x : Fin d → Box c B // ∃ j, (x j).val ≠ 0}

/-- The pairs of differences indexing the equations Ax = y. -/
abbrev Pairs (d m Bs Be : ℕ) :=
  Secrets c d Bs × (Fin m → Box c Be)

lemma card_pairs (d m Bs Be : ℕ) :
    Nat.card (Pairs c d m Bs Be) ≤
      (4 * Bs + 1) ^ (d * c.totient) * (4 * Be + 1) ^ (m * c.totient) := by
  rw [Nat.card_prod]
  apply Nat.mul_le_mul
  · have h : Nat.card (Secrets c d Bs) ≤ Nat.card (Fin d → Box c Bs) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [Nat.card_fun, Nat.card_fin] at h
    rw [Nat.mul_comm d, pow_mul]
    exact h.trans (Nat.pow_le_pow_left (card_box c Bs) _)
  · rw [Nat.card_fun, Nat.card_fin, Nat.mul_comm m, pow_mul]
    exact Nat.pow_le_pow_left (card_box c Be) _

/-- The dot product of a row with an integral vector reduced modulo q. -/
def rowMap {d : ℕ} (x : Fin d → Rc c) :
    (Fin d → Rq c q) →ₗ[Rq c q] Rq c q where
  toFun a := ∑ j, a j * Ideal.Quotient.mk (qI c q) (x j)
  map_add' a b := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The quotient cardinality holds for every positive modulus. -/
lemma card_residues : Nat.card (Rq c q) = q ^ c.totient := by
  change Nat.card (Rc c ⧸ qI c q) = _
  rw [U12L13.card_quot_eq_absNorm, qI, Ideal.absNorm_span_singleton, Algebra.norm_natCast,
    Module.finrank_eq_card_basis (pbasis c), Fintype.card_fin]
  simp

/-- The index formula for an ideal of the residue ring. -/
lemma index_image [Finite (Rq c q)] (J : Ideal (Rq c q)) :
    Nat.card J * Ideal.absNorm (Ideal.comap (Ideal.Quotient.mk (qI c q)) J) =
      q ^ c.totient := by
  let I := Ideal.comap (Ideal.Quotient.mk (qI c q)) J
  have hI : qI c q ≤ I := by
    intro x hx
    change Ideal.Quotient.mk (qI c q) x ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact J.zero_mem
  have hmap : I.map (Ideal.Quotient.mk (qI c q)) = J :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J
  have he : Nat.card (Rq c q ⧸ J) = Ideal.absNorm I := by
    rw [← U12L13.card_quot_eq_absNorm, ← hmap]
    exact Nat.card_congr (DoubleQuot.quotQuotEquivQuotOfLE hI).toEquiv
  have h : Nat.card (Rq c q) = Nat.card (Rq c q ⧸ J) * Nat.card J :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup J.toAddSubgroup
  rw [card_residues, he, mul_comm] at h
  exact h.symm

/-- The reciprocal image size bounds the probability of any given row value. -/
lemma row_fibre [Finite (Rq c q)] {d : ℕ} (x : Fin d → Rc c) (y : Rq c q) :
    prob (Fin d → Rq c q) (fun a => rowMap c q x a = y) ≤
      1 / (Nat.card (LinearMap.range (rowMap c q x)) : ℝ) := by
  let f := rowMap c q x
  let S := fun z : LinearMap.range f => z.val = y
  have h := prob_surj_hom f.rangeRestrict.toAddMonoidHom f.surjective_rangeRestrict S
  refine h.le.trans ?_
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : Nat.card {z // S z} ≤ 1 := by
    letI := Fintype.ofFinite {z // S z}
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff]
    intro a b
    have ha : a.val.val = y := a.property
    have hb : b.val.val = y := b.property
    exact Subtype.ext (Subtype.ext (ha.trans hb.symm))
  exact_mod_cast hcard

/-- A fixed equation for one row, with the index bounded by a nonzero coordinate. -/
lemma row_bound [Finite (Rq c q)] (hq : 0 < q) {d B : ℕ} (x : Secrets c d B)
    (y : Rq c q) :
    prob (Fin d → Rq c q) (fun a => rowMap c q (fun j => (x.val j).val) a = y) ≤
      (2 * (B : ℝ) * tauC c * Real.sqrt c.totient / (CycC.nu c * q)) ^ c.totient := by
  let v := fun j => (x.val j).val
  let J : Ideal (Rq c q) := LinearMap.range (rowMap c q v)
  let I := Ideal.comap (Ideal.Quotient.mk (qI c q)) J
  obtain ⟨j, hj⟩ := x.property
  have hm : v j ∈ I := by
    change Ideal.Quotient.mk (qI c q) (v j) ∈ LinearMap.range (rowMap c q v)
    refine ⟨Pi.single j 1, ?_⟩
    simp [rowMap, Pi.single_apply, ite_mul]
  have hi := small_norm c I (v j) hj hm B (x.val j).property
  have hν := CycC.nu_pos c (discrFormula c)
  have hν1 := CycC.nu_le_one c (discrFormula c)
  have hτ : 0 ≤ tauC c := Real.sqrt_nonneg _
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hJ : 0 < (Nat.card J : ℝ) := by exact_mod_cast (Nat.card_pos (α := ↥J))
  have hind : (Nat.card J : ℝ) * (Ideal.absNorm I : ℝ) = (q : ℝ) ^ c.totient := by
    exact_mod_cast index_image c q J
  let T := 2 * (B : ℝ) * tauC c * Real.sqrt c.totient
  have hT : 0 ≤ T := by unfold T; positivity
  calc
    _ ≤ 1 / (Nat.card J : ℝ) := row_fibre c q v y
    _ = (Ideal.absNorm I : ℝ) / (q : ℝ) ^ c.totient := by
      rw [div_eq_div_iff hJ.ne' (by positivity), one_mul, mul_comm (Ideal.absNorm I : ℝ)]
      exact hind.symm
    _ ≤ (T / CycC.nu c) ^ c.totient / (q : ℝ) ^ c.totient := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine hi.trans (pow_le_pow_left₀ hT ?_ _)
      exact (le_div_iff₀ hν).mpr (mul_le_of_le_one_right hT hν1)
    _ = _ := CycC.lemma14_ratio T _ _ _ hν hq'

/-- The event for a single pair of difference vectors. -/
def equation {d m Bs Be : ℕ} (p : Pairs c d m Bs Be)
    (A : Matrix (Fin m) (Fin d) (Rq c q)) : Prop :=
  ∀ i, rowMap c q (fun j => (p.1.val j).val) (A i) =
    Ideal.Quotient.mk (qI c q) (p.2 i).val

lemma equation_bound [Finite (Rq c q)] (hq : 0 < q) {d m Bs Be : ℕ} (p : Pairs c d m Bs Be) :
    prob (Matrix (Fin m) (Fin d) (Rq c q)) (equation c q p) ≤
      (2 * (Bs : ℝ) * tauC c * Real.sqrt c.totient / (CycC.nu c * q)) ^ (m * c.totient) := by
  let P := fun (i : Fin m) (a : Fin d → Rq c q) =>
    rowMap c q (fun j => (p.1.val j).val) a = Ideal.Quotient.mk (qI c q) (p.2 i).val
  change prob (Fin m → Fin d → Rq c q) (fun A => ∀ i, P i (A i)) ≤ _
  rw [prob_pi (fun _ : Fin m => Fin d → Rq c q) P]
  calc
    _ ≤ ∏ _i : Fin m,
        (2 * (Bs : ℝ) * tauC c * Real.sqrt c.totient / (CycC.nu c * q)) ^ c.totient := by
      refine Finset.prod_le_prod₀ (fun i _ => by unfold prob; positivity) ?_
      intro i _
      exact row_bound c q hq p.1 (Ideal.Quotient.mk (qI c q) (p.2 i).val)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
        Nat.mul_comm c.totient m]

end
end U12Z
