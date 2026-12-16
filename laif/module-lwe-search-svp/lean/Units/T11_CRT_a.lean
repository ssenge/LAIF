import Mathlib
import Targets.CycDefs
/-!
# Unit T11_CRT_a: splitting of a prime `q ≡ 1 mod c` in `Z[ζ_c]`

Statement: for a prime `q ≡ 1 mod c`, `c ≥ 3`, the ideal `qR` is the product of `N = φ(c)`
distinct prime ideals `P_u`, `u ∈ (Z/cZ)^*`, each of norm `q`; the Galois automorphism
`τ_t: ζ_c ↦ ζ_c^t` maps `P_u` to `P_{t u}`; so the Galois group acts simply transitively.
-/
open MlweTargets NumberField

noncomputable section
namespace MlweTargets

section Aux
variable (c : ℕ) [NeZero c]

lemma zetaK_prim : IsPrimitiveRoot (zetaK c) c := IsCyclotomicExtension.zeta_spec c ℚ (K c)

/-- `ζ_c` as an element of the ring of integers. -/
def zetaR : R c := (zetaK_prim c).toInteger

lemma coe_zetaR : ((zetaR c : R c) : K c) = zetaK c := rfl

lemma zetaR_prim : IsPrimitiveRoot (zetaR c) c := (zetaK_prim c).toInteger_isPrimitiveRoot

lemma ringHom_ext_zeta {S : Type*} [Ring S] (f g : R c →+* S)
    (h : f (zetaR c) = g (zetaR c)) : f = g := by
  have hpb := (zetaK_prim c).integralPowerBasis_gen
  have : f.toIntAlgHom = g.toIntAlgHom := by
    apply (zetaK_prim c).integralPowerBasis.algHom_ext
    rw [hpb]; exact h
  ext x
  exact DFunLike.congr_fun this x

lemma exists_rho (q : ℕ) [Fact q.Prime] (ω : ZMod q) (hω : IsPrimitiveRoot ω c) :
    ∃ ρ : R c →+* ZMod q, ρ (zetaR c) = ω := by
  have hpb := (zetaK_prim c).integralPowerBasis_gen
  have hmin : minpoly ℤ (zetaK_prim c).integralPowerBasis.gen = Polynomial.cyclotomic c ℤ := by
    rw [hpb]
    have h1 : minpoly ℤ (zetaR c) = minpoly ℤ (zetaK c) :=
      (minpoly.algebraMap_eq (A := ℤ) (B := R c) (B' := K c) Subtype.val_injective (zetaR c)).symm
    change minpoly ℤ (zetaR c) = _
    rw [h1]
    exact (Polynomial.cyclotomic_eq_minpoly (zetaK_prim c) (NeZero.pos c)).symm
  have hy : Polynomial.aeval ω (minpoly ℤ (zetaK_prim c).integralPowerBasis.gen) = 0 := by
    rw [hmin, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have := Polynomial.map_cyclotomic c (algebraMap ℤ (ZMod q))
    rw [this]
    exact hω.isRoot_cyclotomic (NeZero.pos c)
  refine ⟨((zetaK_prim c).integralPowerBasis.lift ω hy : R c →ₐ[ℤ] ZMod q).toRingHom, ?_⟩
  have := (zetaK_prim c).integralPowerBasis.lift_gen ω hy
  rw [hpb] at this
  exact this

end Aux

section Fam

lemma exists_primRoot_zmod (c q : ℕ) [NeZero c] [Fact q.Prime] (hc : c ∣ q - 1) :
    ∃ ω : ZMod q, IsPrimitiveRoot ω c := by
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := ZMod.card_units q
  have hd : c ∣ Fintype.card (ZMod q)ˣ := hcard ▸ hc
  have h1 := IsCyclic.card_orderOf_eq_totient hd
  have hpos : 0 < (Finset.univ.filter fun a : (ZMod q)ˣ => orderOf a = c).card := by
    rw [h1]; exact Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne c))
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
  have hu' : orderOf u = c := (Finset.mem_filter.1 hu).2
  refine ⟨(u : ZMod q), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff, ← hu']
  exact IsPrimitiveRoot.orderOf u

variable {c q : ℕ} [NeZero c]

/-- The `c`-th root of unity attached to the unit `u`: `ω^(u⁻¹)`. -/
def omegaU (ω : ZMod q) (u : (ZMod c)ˣ) : ZMod q := ω ^ (((u⁻¹ : (ZMod c)ˣ) : ZMod c)).val

lemma omegaU_prim {ω : ZMod q} (hω : IsPrimitiveRoot ω c) (u : (ZMod c)ˣ) :
    IsPrimitiveRoot (omegaU ω u) c :=
  hω.pow_of_coprime _ (ZMod.val_coe_unit_coprime u⁻¹)

lemma omegaU_inj {ω : ZMod q} (hω : IsPrimitiveRoot ω c) {u v : (ZMod c)ˣ}
    (h : omegaU ω u = omegaU ω v) : u = v := by
  have h1 := hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h
  have h2 : ((u⁻¹ : (ZMod c)ˣ) : ZMod c) = ((v⁻¹ : (ZMod c)ˣ) : ZMod c) :=
    ZMod.val_injective c h1
  exact inv_injective (Units.ext h2)

lemma omegaU_mul_pow {ω : ZMod q} (hω : IsPrimitiveRoot ω c) (t u : (ZMod c)ˣ) :
    omegaU ω (t * u) ^ (t : ZMod c).val = omegaU ω u := by
  unfold omegaU
  rw [← pow_mul]
  refine pow_eq_pow_of_modEq ?_ hω.pow_eq_one
  refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
  have : (((t * u)⁻¹ * t : (ZMod c)ˣ) : ZMod c) = ((u⁻¹ : (ZMod c)ˣ) : ZMod c) := by
    rw [mul_inv_rev, inv_mul_cancel_right]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  rw [← this]; push_cast; rfl

variable [Fact q.Prime]

/-- The residue map `ρ_u : R → F_q` sending `ζ_c` to `ω^(u⁻¹)`. -/
def rhoU {ω : ZMod q} (hω : IsPrimitiveRoot ω c) (u : (ZMod c)ˣ) : R c →+* ZMod q :=
  (exists_rho c q (omegaU ω u) (omegaU_prim hω u)).choose

lemma rhoU_zeta {ω : ZMod q} (hω : IsPrimitiveRoot ω c) (u : (ZMod c)ˣ) :
    rhoU hω u (zetaR c) = omegaU ω u :=
  (exists_rho c q (omegaU ω u) (omegaU_prim hω u)).choose_spec

lemma rhoU_surj {ω : ZMod q} (hω : IsPrimitiveRoot ω c) (u : (ZMod c)ˣ) :
    Function.Surjective (rhoU hω u) := ZMod.ringHom_surjective _

lemma rhoU_galois {ω : ZMod q} (hω : IsPrimitiveRoot ω c) (t : (ZMod c)ˣ) (τ : K c ≃ₐ[ℚ] K c)
    (hτ : GalAct c t τ) (u : (ZMod c)ˣ) (x y : R c) (h : τ (y : K c) = (x : K c)) :
    rhoU hω (t * u) x = rhoU hω u y := by
  let e := NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv
  have hey : e y = x := Subtype.ext h
  have hez : e (zetaR c) = zetaR c ^ (t : ZMod c).val := by
    apply Subtype.ext
    exact hτ
  have hcomp : (rhoU hω (t * u)).comp e.toRingHom = rhoU hω u := by
    apply ringHom_ext_zeta
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hez, map_pow, rhoU_zeta, rhoU_zeta, omegaU_mul_pow hω]
  rw [← hey]
  exact DFunLike.congr_fun hcomp y

end Fam

section Split

lemma eq_of_le_of_absNorm_eq (c : ℕ) [NeZero c]
    {I J : Ideal (R c)} (h : I ≤ J) (hn : Ideal.absNorm I = Ideal.absNorm J) (hJ : J ≠ ⊥) :
    I = J := by
  have hJ0 : Ideal.absNorm J ≠ 0 := fun h0 => hJ (Ideal.absNorm_eq_zero_iff.1 h0)
  have h1 := AddSubgroup.relIndex_mul_index (H := I.toAddSubgroup) (K := J.toAddSubgroup) h
  rw [← Ideal.absNorm_eq_index, ← Ideal.absNorm_eq_index, hn] at h1
  have h2 : I.toAddSubgroup.relIndex J.toAddSubgroup = 1 := by
    have : I.toAddSubgroup.relIndex J.toAddSubgroup * Ideal.absNorm J = 1 * Ideal.absNorm J := by
      rw [one_mul]; exact h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hJ0) this
  have h3 := (AddSubgroup.relIndex_eq_one).1 h2
  exact le_antisymm h h3

variable {c q : ℕ} [NeZero c] [Fact q.Prime]

lemma isSplit_of_primRoot {ω : ZMod q} (hω : IsPrimitiveRoot ω c) :
    IsSplit c q (fun u => RingHom.ker (rhoU hω u)) := by
  have hmax : ∀ u, (RingHom.ker (rhoU hω u)).IsMaximal :=
    fun u => RingHom.ker_isMaximal_of_surjective _ (rhoU_surj hω u)
  have hq_mem : ∀ u, (q : R c) ∈ RingHom.ker (rhoU hω u) := by
    intro u; rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  have hinj : Function.Injective (fun u => RingHom.ker (rhoU hω u)) := by
    intro u v huv
    have huv' : RingHom.ker (rhoU hω u) = RingHom.ker (rhoU hω v) := huv
    have key : rhoU hω u = rhoU hω v := by
      ext x
      · exact (by
          have hx : ∀ x : R c, rhoU hω u x = rhoU hω v x := by
            intro x
            set a := rhoU hω u x with ha
            have hmem : x - ((a.val : ℕ) : R c) ∈ RingHom.ker (rhoU hω u) := by
              rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, ha, sub_self]
            rw [huv', RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
              at hmem
            exact hmem.symm
          exact hx x)
    have := congrArg (fun f => f (zetaR c)) key
    simp only [rhoU_zeta] at this
    exact omegaU_inj hω this
  have hcard : ∀ u, Nat.card (R c ⧸ RingHom.ker (rhoU hω u)) = q := by
    intro u
    have e := (RingHom.quotientKerEquivOfSurjective (rhoU_surj hω u)).toEquiv
    rw [Nat.card_congr e, Nat.card_zmod]
  have hprime : ∀ u, (RingHom.ker (rhoU hω u)).IsPrime := fun u => (hmax u).isPrime
  have hcop : Set.Pairwise (↑(Finset.univ : Finset (ZMod c)ˣ))
      (fun i j => IsCoprime (RingHom.ker (rhoU hω i)) (RingHom.ker (rhoU hω j))) := by
    intro i _ j _ hij
    exact Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne (hmax i) (hmax j) (fun h => hij (hinj h)))
  have hprodinf : ∏ u, RingHom.ker (rhoU hω u) = ⨅ u, RingHom.ker (rhoU hω u) := by
    have := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := (Finset.univ : Finset (ZMod c)ˣ))
      (J := fun u => RingHom.ker (rhoU hω u)) hcop
    simpa using this
  have hle : Ideal.span {(q : R c)} ≤ ∏ u, RingHom.ker (rhoU hω u) := by
    rw [hprodinf]
    exact le_iInf fun u => (Ideal.span_singleton_le_iff_mem _).2 (hq_mem u)
  have hnorm : Ideal.absNorm (Ideal.span {(q : R c)}) = Ideal.absNorm (∏ u, RingHom.ker (rhoU hω u)) := by
    rw [Ideal.absNorm_span_natCast, map_prod]
    have hP : ∀ u, Ideal.absNorm (RingHom.ker (rhoU hω u)) = q := by
      intro u
      rw [Ideal.absNorm_of_ne_bot, Submodule.cardQuot_apply, hcard u]
      intro hb
      have := hq_mem u
      rw [hb] at this
      have h0 : (q : R c) = 0 := this
      exact (Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero) h0
    simp only [hP, Finset.prod_const, Finset.card_univ]
    congr 1
    rw [ZMod.card_units_eq_totient]
    have hr : Module.finrank ℤ (R c) = Module.finrank ℚ (K c) :=
      NumberField.RingOfIntegers.rank (K c)
    rw [hr, IsCyclotomicExtension.Rat.finrank c (K c)]
  have hne : (∏ u, RingHom.ker (rhoU hω u)) ≠ ⊥ := by
    intro hb
    rw [hb] at hle
    have h0 := Ideal.span_singleton_le_iff_mem _ |>.1 hle
    have h1 : (q : R c) = 0 := by simpa using h0
    exact (Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero) h1
  refine ⟨hprime, hinj, eq_of_le_of_absNorm_eq c hle hnorm hne, hcard, ?_⟩
  intro t τ hτ u x y hxy
  have := rhoU_galois hω t τ hτ u x y hxy
  show rhoU hω u y = 0 ↔ rhoU hω (t * u) x = 0
  rw [this]

end Split

theorem split_exists (c q : ℕ) [NeZero c] (hc : 3 ≤ c) (hq : q.Prime) (hqc : q ≡ 1 [MOD c]) :
    ∃ P : (ZMod c)ˣ → Ideal (R c), IsSplit c q P := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hdvd : c ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_le).1 hqc.symm
  obtain ⟨ω, hω⟩ := exists_primRoot_zmod c q hdvd
  exact ⟨_, isSplit_of_primRoot hω⟩

lemma exists_galAct (c : ℕ) [NeZero c] (t : (ZMod c)ˣ) : ∃ τ : K c ≃ₐ[ℚ] K c, GalAct c t τ := by
  have hirr : Irreducible (Polynomial.cyclotomic c ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos c)
  exact ⟨(IsCyclotomicExtension.autEquivPow (K c) hirr).symm t,
    IsCyclotomicExtension.autEquivPow_symm_apply_zeta (K c) hirr t⟩

/-- Simple transitivity: two families with the property agree up to relabelling by a unit. -/
theorem split_unique (c q : ℕ) [NeZero c] (hc : 3 ≤ c) (hq : q.Prime) (hqc : q ≡ 1 [MOD c])
    (P P' : (ZMod c)ˣ → Ideal (R c)) (h : IsSplit c q P) (h' : IsSplit c q P') :
    ∃ v : (ZMod c)ˣ, ∀ u, P' u = P (v * u) := by
  have hq0 : (q : R c) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have hq' : (q : R c) ∈ P' 1 := by
    have h1 : (q : R c) ∈ Ideal.span {(q : R c)} := Ideal.subset_span rfl
    rw [h'.2.2.1] at h1
    exact (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ (1 : (ZMod c)ˣ)))) h1
  have hle : ∏ u, P u ≤ P' 1 := by
    rw [← h.2.2.1]; exact (Ideal.span_singleton_le_iff_mem _).2 hq'
  obtain ⟨v, -, hv⟩ := (Ideal.IsPrime.prod_le (h'.1 1)).1 hle
  have hPv : P v ≠ ⊥ := by
    intro hb
    have : ∏ u, P u = 0 := Finset.prod_eq_zero (Finset.mem_univ v) hb
    rw [← h.2.2.1] at this
    exact hq0 (by simpa using this)
  have hmax : (P v).IsMaximal := Ideal.IsPrime.isMaximal (h.1 v) hPv
  have hEq : P v = P' 1 := hmax.eq_of_le (h'.1 1).ne_top hv
  refine ⟨v, fun u => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_galAct c u
  ext x
  let e := NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv
  let y : R c := e.symm x
  have hxy : τ (y : K c) = (x : K c) := by
    have := congrArg (fun z : R c => (z : K c)) (e.apply_symm_apply x)
    exact this
  have h1 := h'.2.2.2.2 u τ hτ 1 x y hxy
  have h2 := h.2.2.2.2 u τ hτ v x y hxy
  rw [mul_one] at h1
  rw [← h1, ← hEq, h2, mul_comm]

/-- Non-vacuity: `q = 7`, `c = 3` (`N = 2`, two primes of norm `7`); the condition `q ≡ 1 mod c`
is needed: for `q = 5`, `c = 3` no such family exists. -/
theorem split_nonvac :
    (∃ P : (ZMod 3)ˣ → Ideal (R 3), IsSplit 3 7 P) ∧ ¬ ∃ P : (ZMod 3)ˣ → Ideal (R 3), IsSplit 3 5 P := by
  refine ⟨split_exists 3 7 le_rfl (by norm_num) (by decide), ?_⟩
  rintro ⟨P, hP⟩
  have h5 : (5 : R 3) ∈ P 1 := by
    have h1 : ((5 : ℕ) : R 3) ∈ Ideal.span {((5 : ℕ) : R 3)} := Ideal.subset_span rfl
    rw [hP.2.2.1] at h1
    have := (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ (1 : (ZMod 3)ˣ)))) h1
    simpa using this
  have hne : P 1 ≠ ⊥ := by
    intro hb
    rw [hb] at h5
    have : (5 : R 3) = 0 := h5
    have h6 : ((5 : ℕ) : R 3) = 0 := by simpa using this
    exact (Nat.cast_ne_zero.2 (by norm_num : (5 : ℕ) ≠ 0)) h6
  haveI : (P 1).IsPrime := hP.1 1
  haveI : (P 1).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hne
  letI : Field (R 3 ⧸ P 1) := Ideal.Quotient.field (P 1)
  have hcard : Nat.card (R 3 ⧸ P 1) = 5 := hP.2.2.2.1 1
  haveI : Finite (R 3 ⧸ P 1) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  letI : Fintype (R 3 ⧸ P 1) := Fintype.ofFinite _
  have hfc : Fintype.card (R 3 ⧸ P 1) = 5 := by rw [← Nat.card_eq_fintype_card, hcard]
  set z : R 3 ⧸ P 1 := Ideal.Quotient.mk (P 1) (zetaR 3) with hz
  have hz3 : z ^ 3 = 1 := by
    rw [hz, ← map_pow, (zetaR_prim 3).pow_eq_one, map_one]
  have hsum : 1 + z + z ^ 2 = 0 := by
    have := (zetaR_prim 3).geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, zero_add, pow_one] at this
    have h2 := congrArg (Ideal.Quotient.mk (P 1)) this
    simpa [hz, map_add, map_pow] using h2
  have hz5 : z ^ 5 = z := by
    have := FiniteField.pow_card z
    rwa [hfc] at this
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0] at hz3; norm_num at hz3
  have hz2 : z ^ 2 = z := by
    have : z ^ 5 = z ^ 3 * z ^ 2 := by ring
    rw [hz3, one_mul] at this
    rw [← this, hz5]
  have hz1 : z = 1 := by
    have : z * z = z * 1 := by rw [mul_one, ← pow_two, hz2]
    exact mul_left_cancel₀ hz0 this
  rw [hz1] at hsum
  have h3 : (3 : R 3 ⧸ P 1) = 0 := by rw [hz1] at hz2; linear_combination hsum
  have h5' : (5 : R 3 ⧸ P 1) = 0 := (Ideal.Quotient.eq_zero_iff_mem).2 h5
  have : (1 : R 3 ⧸ P 1) = 2 * 3 - 5 := by norm_num
  rw [h3, h5'] at this
  simp at this

end MlweTargets
