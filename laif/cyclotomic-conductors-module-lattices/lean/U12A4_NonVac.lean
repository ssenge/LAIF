import Mathlib
import U12A4_Window
import U12A4_Expect

/-!
# Non-vacuity for the uniform matrix statements

Instances in `K = ℚ(ζ_3)` (`c = 3`, `n = 2`, `R = ℤ[ζ_3]`) with `d = m = 1`, and failing cases
showing that the case distinction in `prob_row`, the image ideal in `As_uniform` and the norm bound
in `window_uniform` matter.
-/

open Ideal NumberField RingOfIntegers MeasureTheory U12L13 U12L19 U12A4

set_option linter.unusedSectionVars false

namespace U12A4

/-- The cyclotomic field `ℚ(ζ_3)`. -/
abbrev K3 : Type := CyclotomicField 3 ℚ

instance instCycK3 : IsCyclotomicExtension {3} ℚ K3 := CyclotomicField.isCyclotomicExtension 3 ℚ

section Three

/-- A primitive cube root of unity in `ℚ(ζ_3)`. -/
noncomputable def z3 : K3 := IsCyclotomicExtension.zeta 3 ℚ K3

lemma z3_prim : IsPrimitiveRoot z3 3 := IsCyclotomicExtension.zeta_spec 3 ℚ K3

lemma z3_pow3 : z3 ^ 3 = 1 := z3_prim.pow_eq_one

lemma z3_sum : 1 + z3 + z3 ^ 2 = 0 := by
  have h := z3_prim.geom_sum_eq_zero (by norm_num : 1 < 3)
  simpa [Finset.sum_range_succ] using h

lemma cj_z3 : cj 3 K3 z3 = z3 ^ 2 := by
  rw [cj_root 3 K3 z3_pow3]
  have : z3 * z3 ^ 2 = 1 := by rw [← pow_succ']; exact z3_pow3
  exact (eq_inv_of_mul_eq_one_right this).symm

lemma finrank_K3 : Module.finrank ℚ K3 = 2 := by
  rw [IsCyclotomicExtension.finrank K3 (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 3))]
  rw [Nat.totient_prime (by norm_num)]

/-- The squared norm of `a + b ζ_3` is `a² - a b + b²`. -/
lemma form_ab (a b : ℤ) :
    form 3 K3 ((a : K3) + b * z3) ((a : K3) + b * z3) = (a : ℚ) ^ 2 - a * b + b ^ 2 := by
  unfold form
  have h1 : cj 3 K3 ((a : K3) + b * z3) = (a : K3) + b * z3 ^ 2 := by
    rw [map_add, map_mul, cj_z3]; simp
  rw [h1]
  have h2 : ((a : K3) + b * z3) * ((a : K3) + b * z3 ^ 2) =
      algebraMap ℚ K3 ((a : ℚ) ^ 2 - a * b + b ^ 2) := by
    have : z3 ^ 2 = -1 - z3 := by linear_combination z3_sum
    have h3 : z3 ^ 3 = 1 := z3_pow3
    simp only [map_add, map_sub, map_pow, map_mul, map_intCast]
    linear_combination (b : K3) ^ 2 * h3 + (a * b : K3) * z3_sum
  rw [h2, Algebra.trace_algebraMap, finrank_K3]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, one_div]
  ring

/-- The generator `ζ_3` as an algebraic integer. -/
noncomputable def z3I : 𝓞 K3 := z3_prim.toInteger

lemma coe_z3I : ((z3I : 𝓞 K3) : K3) = z3 := z3_prim.coe_toInteger

/-- Every integer of `ℚ(ζ_3)` has the form `a + b ζ_3` with `a, b ∈ ℤ`. -/
lemma exists_ab (x : 𝓞 K3) : ∃ a b : ℤ, (x : K3) = (a : K3) + b * z3 := by
  have hx : x ∈ Algebra.adjoin ℤ {z3I} := by
    have h := (pbZ 3 K3).adjoin_gen_eq_top
    rw [pbZ_gen] at h
    rw [show z3I = (IsCyclotomicExtension.zeta_spec 3 ℚ K3).toInteger from rfl, h]
    trivial
  have hz2 : z3 ^ 2 = -1 - z3 := by linear_combination z3_sum
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    exact ⟨0, 1, by simp [hy, coe_z3I]⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add y w _ _ hy hw =>
    obtain ⟨a, b, hab⟩ := hy
    obtain ⟨a', b', hab'⟩ := hw
    exact ⟨a + a', b + b', by simp [hab, hab']; ring⟩
  | mul y w _ _ hy hw =>
    obtain ⟨a, b, hab⟩ := hy
    obtain ⟨a', b', hab'⟩ := hw
    refine ⟨a * a' - b * b', a * b' + a' * b - b * b', ?_⟩
    rw [show ((y * w : 𝓞 K3) : K3) = (y : K3) * (w : K3) from rfl, hab, hab']
    push_cast
    linear_combination ((b : K3) * b') * hz2

/-- The Gaussian mass of the whole ring of integers is finite. -/
lemma massIdeal_top_ne_top (l : ℝ) (hl : 0 < l) : massIdeal 3 K3 ⊤ l ≠ ⊤ := by
  choose a b hab using exists_ab
  set f : 𝓞 K3 → ℝ := fun x => Real.exp (-Real.pi * (form 3 K3 (x : K3) (x : K3) : ℝ) / l ^ 2)
    with hf
  have hnorm : ∀ x, (a x : ℝ) ^ 2 / 2 + (b x : ℝ) ^ 2 / 2 ≤ (form 3 K3 (x : K3) (x : K3) : ℝ) := by
    intro x
    have h := form_ab (a x) (b x)
    rw [← hab x] at h
    have : (form 3 K3 (x : K3) (x : K3) : ℝ) = (a x : ℝ) ^ 2 - a x * b x + (b x : ℝ) ^ 2 := by
      exact_mod_cast h
    rw [this]
    nlinarith [sq_nonneg ((a x : ℝ) - b x)]
  set T : ℝ := 1 / (2 * l ^ 2) with hT
  have hTpos : 0 < T := by positivity
  have hg1 : Summable (fun n : ℤ => Real.exp (-Real.pi * (T * (n : ℝ) ^ 2))) := by
    have := summable_pow_mul_jacobiTheta₂_term_bound 0 hTpos 0
    simpa using this
  have hg : Summable (fun p : ℤ × ℤ =>
      Real.exp (-Real.pi * (T * (p.1 : ℝ) ^ 2)) * Real.exp (-Real.pi * (T * (p.2 : ℝ) ^ 2))) :=
    Summable.mul_of_nonneg hg1 hg1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hinj : Function.Injective (fun x : 𝓞 K3 => (a x, b x)) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    have h : ((x : 𝓞 K3) : K3) = ((y : 𝓞 K3) : K3) := by rw [hab x, hab y, hxy.1, hxy.2]
    exact RingOfIntegers.coe_injective h
  have hsum : Summable f := by
    refine Summable.of_nonneg_of_le (fun x => (Real.exp_pos _).le) (fun x => ?_)
      (hg.comp_injective hinj)
    simp only [Function.comp, hf]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 := hnorm x
    have h2 : 0 < Real.pi / l ^ 2 := by positivity
    have : -Real.pi * (T * (a x : ℝ) ^ 2) + -Real.pi * (T * (b x : ℝ) ^ 2) =
        -(Real.pi / l ^ 2) * ((a x : ℝ) ^ 2 / 2 + (b x : ℝ) ^ 2 / 2) := by
      rw [hT]; field_simp; ring
    rw [this]
    have h3 : -Real.pi * (form 3 K3 (x : K3) (x : K3) : ℝ) / l ^ 2 =
        -(Real.pi / l ^ 2) * (form 3 K3 (x : K3) (x : K3) : ℝ) := by ring
    rw [h3]
    exact mul_le_mul_of_nonpos_left h1 (by linarith)
  have hmass : massIdeal 3 K3 ⊤ l = ∑' x : 𝓞 K3, ENNReal.ofReal (f x) := by
    unfold massIdeal
    have := tsum_subtype ((⊤ : Ideal (𝓞 K3)) : Set (𝓞 K3))
      (fun x : 𝓞 K3 => ENNReal.ofReal (f x))
    refine this.trans ?_
    simp
  rw [hmass, ← ENNReal.ofReal_tsum_of_nonneg (fun x => (Real.exp_pos _).le) hsum]
  exact ENNReal.ofReal_ne_top

end Three

section Inst
variable (q : ℕ) [NeZero q]

lemma totient_three : Nat.totient 3 = 2 := by
  rw [Nat.totient_prime (by norm_num)]

/-- The vector `(1)` generates the unit ideal together with `qR`. -/
lemma axI_one : axI K3 q (fun _ : Fin 1 => (1 : 𝓞 K3)) = ⊤ := by
  unfold axI
  rw [Set.range_const, Ideal.span_singleton_one, top_sup_eq]

/-- Instance of `prob_row`: for `x = 1`, `a_x = R` and every residue `y` has probability
`1 / q^2`. -/
theorem prob_row_inst (y : Fin 1 → 𝓞 K3) :
    μA K3 q 1 1 {A | A.mulVec (fun i => Ideal.Quotient.mk (qI K3 q) ((fun _ : Fin 1 => (1 : 𝓞 K3)) i)) =
        fun j => Ideal.Quotient.mk (qI K3 q) (y j)} = ENNReal.ofReal (1 / (q : ℝ) ^ 2) := by
  rw [prob_row 3 K3 q (fun _ : Fin 1 => (1 : 𝓞 K3)) y, axI_one, if_pos (fun j => Submodule.mem_top),
    Ideal.absNorm_top, totient_three]
  simp

lemma card_vec_Rq : Fintype.card (Fin 1 → Rq K3 q) = q ^ 2 := by
  have h := card_Rq 3 K3 q
  rw [totient_three, Nat.card_eq_fintype_card] at h
  simp [h]

/-- Instance of `prob_row`: the probabilities over all `q^2` residues sum to `1`. -/
theorem prob_row_inst_sum :
    ∑ v : Fin 1 → Rq K3 q, μA K3 q 1 1
      {A | A.mulVec (fun i => Ideal.Quotient.mk (qI K3 q) ((fun _ : Fin 1 => (1 : 𝓞 K3)) i)) = v} = 1 := by
  have h : ∀ v : Fin 1 → Rq K3 q, μA K3 q 1 1
      {A | A.mulVec (fun i => Ideal.Quotient.mk (qI K3 q) ((fun _ : Fin 1 => (1 : 𝓞 K3)) i)) = v} =
      ENNReal.ofReal (1 / (q : ℝ) ^ 2) := by
    intro v
    obtain ⟨y, hy⟩ : ∃ y : Fin 1 → 𝓞 K3, (fun j => Ideal.Quotient.mk (qI K3 q) (y j)) = v :=
      ⟨fun j => (Ideal.Quotient.mk_surjective (v j)).choose,
        funext fun j => (Ideal.Quotient.mk_surjective (v j)).choose_spec⟩
    rw [← hy]
    exact prob_row_inst q y
  rw [Finset.sum_congr rfl (fun v _ => h v), Finset.sum_const, Finset.card_univ, card_vec_Rq,
    nsmul_eq_mul]
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [show ((q ^ 2 : ℕ) : ENNReal) = ENNReal.ofReal ((q : ℝ) ^ 2) by
    rw [ENNReal.ofReal_pow hq.le, ENNReal.ofReal_natCast]; push_cast; rfl,
    ← ENNReal.ofReal_mul (by positivity)]
  rw [mul_one_div_cancel (by positivity)]
  simp

open Classical in
/-- Instance of `As_uniform`: for `s = 1` the image of `A ↦ A s` is uniform on all of `(R / qR)^m`. -/
theorem As_uniform_inst :
    (μA K3 q 1 1).map (fun A => A.mulVec
        (fun i => Ideal.Quotient.mk (qI K3 q) ((fun _ : Fin 1 => (1 : 𝓞 K3)) i))) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin 1 → Rq K3 q)) := by
  rw [As_uniform K3 q 1 (fun _ : Fin 1 => (1 : 𝓞 K3)), axI_one]
  have : (Fintype.piFinset fun _ : Fin 1 =>
      ((Ma K3 q (⊤ : Ideal (𝓞 K3)) : Ideal (Rq K3 q)) : Set (Rq K3 q)).toFinset) = Finset.univ := by
    ext v
    simp [Ma, Ideal.map_top]
  rw [this]

end Inst

section Failing

lemma three_eq : (3 : 𝓞 K3) = (z3I - 1) * (z3I ^ 2 - 1) := by
  apply RingOfIntegers.coe_injective
  have hz : algebraMap (𝓞 K3) K3 z3I = z3 := coe_z3I
  show algebraMap (𝓞 K3) K3 3 = algebraMap (𝓞 K3) K3 ((z3I - 1) * (z3I ^ 2 - 1))
  rw [map_mul, map_sub, map_sub, map_pow, map_one, map_ofNat, hz]
  linear_combination z3_sum - z3_pow3

lemma axI_z3 : axI K3 3 (fun _ : Fin 1 => z3I - 1) = Ideal.span {z3I - 1} := by
  unfold axI
  rw [Set.range_const]
  refine sup_eq_left.2 ?_
  rw [qI, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact ⟨_, by rw [Nat.cast_ofNat]; exact three_eq⟩

lemma absNorm_axI_z3 : Ideal.absNorm (axI K3 3 (fun _ : Fin 1 => z3I - 1)) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [axI_z3, Ideal.absNorm_span_singleton]
  have h := z3_prim.norm_toInteger_sub_one_of_prime_ne_two' (by norm_num : 3 ≠ 2)
  have h' : Algebra.norm ℤ (z3I - 1) = 3 := by
    unfold z3I
    exact_mod_cast h
  rw [h']; rfl

lemma one_not_mem_axI_z3 : (1 : 𝓞 K3) ∉ axI K3 3 (fun _ : Fin 1 => z3I - 1) := by
  intro h
  have h1 : axI K3 3 (fun _ : Fin 1 => z3I - 1) = ⊤ := (Ideal.eq_top_iff_one _).2 h
  have h2 := absNorm_axI_z3
  rw [h1, Ideal.absNorm_top] at h2
  omega

/-- Failing case of `prob_row`: at `q = 3`, `x = ζ - 1` and `y = 1 ∉ a_x`, the probability is `0`. -/
theorem prob_row_fail :
    μA K3 3 1 1 {A | A.mulVec (fun i => Ideal.Quotient.mk (qI K3 3) ((fun _ : Fin 1 => z3I - 1) i)) =
        fun j => Ideal.Quotient.mk (qI K3 3) ((fun _ : Fin 1 => (1 : 𝓞 K3)) j)} = 0 := by
  rw [prob_row 3 K3 3 (fun _ : Fin 1 => z3I - 1) (fun _ : Fin 1 => (1 : 𝓞 K3)), if_neg]
  intro h
  exact one_not_mem_axI_z3 (h 0)

open Classical in
/-- Failing case of `As_uniform`: with the image ideal replaced by the whole ring the pushforward
is not uniform. -/
theorem As_uniform_fail :
    (μA K3 3 1 1).map (fun A => A.mulVec
        (fun i => Ideal.Quotient.mk (qI K3 3) ((fun _ : Fin 1 => z3I - 1) i))) ≠
      Measure.uniformOfFinset (Finset.univ : Finset (Fin 1 → Rq K3 3)) := by
  intro h
  have h1 := congrArg (fun μ : Measure (Fin 1 → Rq K3 3) =>
    μ ({fun _ => Ideal.Quotient.mk (qI K3 3) (1 : 𝓞 K3)} : Set (Fin 1 → Rq K3 3))) h
  simp only at h1
  rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete),
    Measure.uniformOfFinset_apply_singleton] at h1
  have h2 := prob_row_fail
  have h3 : (fun A : Matrix (Fin 1) (Fin 1) (Rq K3 3) => A.mulVec
        (fun i => Ideal.Quotient.mk (qI K3 3) ((fun _ : Fin 1 => z3I - 1) i))) ⁻¹'
      ({fun _ => Ideal.Quotient.mk (qI K3 3) (1 : 𝓞 K3)} : Set (Fin 1 → Rq K3 3)) = {A | A.mulVec
        (fun i => Ideal.Quotient.mk (qI K3 3) ((fun _ : Fin 1 => z3I - 1) i)) =
        fun j => Ideal.Quotient.mk (qI K3 3) ((fun _ : Fin 1 => (1 : 𝓞 K3)) j)} := rfl
  rw [h3, h2, if_pos (Finset.mem_univ (fun _ : Fin 1 => Ideal.Quotient.mk (qI K3 3) (1 : 𝓞 K3)))] at h1
  have h4 : (((Finset.univ : Finset (Fin 1 → Rq K3 3)).card : ℕ) : ENNReal)⁻¹ = 0 := h1.symm
  rw [ENNReal.inv_eq_zero] at h4
  exact ENNReal.natCast_ne_top _ h4

end Failing

section Expect

/-- The Gaussian mass of a sub-ideal is at most that of the whole ring. -/
lemma massIdeal_le_top (a : Ideal (𝓞 K3)) (l : ℝ) : massIdeal 3 K3 a l ≤ massIdeal 3 K3 ⊤ l := by
  rw [← tsum_gx, ← tsum_gx]
  refine ENNReal.tsum_le_tsum (fun x => ?_)
  exact Set.indicator_le_indicator_of_subset (fun y _ => Submodule.mem_top) (fun _ => bot_le) x

/-- Instance of `expect_le` (`d = m = 1`): the right-hand side is finite and at least the term of
`a = R`, and bounds the expectation. -/
theorem expect_le_inst (q : ℕ) [NeZero q] (hq : 0 < q) (ω2 lam : ℝ) (hω : 0 < ω2) (hlam : 0 < lam) :
    (∫⁻ A, massA 3 K3 q A ω2 lam ∂(μA K3 q 1 1) ≤
      ∑ a ∈ divs (qI K3 q), ENNReal.ofReal (((Ideal.absNorm a : ℝ) / (q : ℝ) ^ Nat.totient 3) ^ 1) *
        (massIdeal 3 K3 a (lam / Real.sqrt ω2)) ^ 1 * (massIdeal 3 K3 a lam) ^ 1) ∧
    (∑ a ∈ divs (qI K3 q), ENNReal.ofReal (((Ideal.absNorm a : ℝ) / (q : ℝ) ^ Nat.totient 3) ^ 1) *
        (massIdeal 3 K3 a (lam / Real.sqrt ω2)) ^ 1 * (massIdeal 3 K3 a lam) ^ 1) ≠ ⊤ ∧
    ENNReal.ofReal (((Ideal.absNorm (⊤ : Ideal (𝓞 K3)) : ℝ) / (q : ℝ) ^ Nat.totient 3) ^ 1) *
        (massIdeal 3 K3 ⊤ (lam / Real.sqrt ω2)) ^ 1 * (massIdeal 3 K3 ⊤ lam) ^ 1 ≤
      ∑ a ∈ divs (qI K3 q), ENNReal.ofReal (((Ideal.absNorm a : ℝ) / (q : ℝ) ^ Nat.totient 3) ^ 1) *
        (massIdeal 3 K3 a (lam / Real.sqrt ω2)) ^ 1 * (massIdeal 3 K3 a lam) ^ 1 := by
  have hl1 : 0 < lam / Real.sqrt ω2 := div_pos hlam (Real.sqrt_pos.2 hω)
  have hf1 := massIdeal_top_ne_top (lam / Real.sqrt ω2) hl1
  have hf2 := massIdeal_top_ne_top lam hlam
  have htop : (⊤ : Ideal (𝓞 K3)) ∈ divs (qI K3 q) :=
    (mem_divs_iff (qI_ne_bot K3 (NeZero.ne q))).2 (Ideal.dvd_iff_le.2 le_top)
  refine ⟨expect_le 3 K3 q 1 1 hq ω2 lam hω hlam, ?_, Finset.single_le_sum
    (f := fun a => ENNReal.ofReal (((Ideal.absNorm a : ℝ) / (q : ℝ) ^ Nat.totient 3) ^ 1) *
        (massIdeal 3 K3 a (lam / Real.sqrt ω2)) ^ 1 * (massIdeal 3 K3 a lam) ^ 1)
    (fun _ _ => bot_le) htop⟩
  refine ENNReal.sum_ne_top.2 (fun a _ => ?_)
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_
  · exact ENNReal.pow_ne_top (ne_top_of_le_ne_top hf1 (massIdeal_le_top a _))
  · exact ENNReal.pow_ne_top (ne_top_of_le_ne_top hf2 (massIdeal_le_top a _))

/-- Failing case of `expect_le`: at width `lam = 0` the mass of the whole ring is infinite. -/
lemma massIdeal_top_zero : massIdeal 3 K3 ⊤ 0 = ⊤ := by
  have hinf : Infinite (↥(⊤ : Ideal (𝓞 K3))) :=
    Infinite.of_injective (fun n : ℤ => (⟨(n : 𝓞 K3), Submodule.mem_top⟩ : (⊤ : Ideal (𝓞 K3))))
      (fun a b h => Int.cast_injective (congrArg Subtype.val h))
  unfold massIdeal
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, Real.exp_zero,
    ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- Failing case of `expect_le`: for `lam = 0` the right-hand side is infinite, so finiteness of the
right-hand side needs `0 < lam`. -/
theorem expect_rhs_top_fail (q : ℕ) [NeZero q] (hq : 0 < q) (ω2 : ℝ) :
    ∑ a ∈ divs (qI K3 q), ENNReal.ofReal (((Ideal.absNorm a : ℝ) / (q : ℝ) ^ Nat.totient 3) ^ 1) *
        (massIdeal 3 K3 a (0 / Real.sqrt ω2)) ^ 1 * (massIdeal 3 K3 a 0) ^ 1 = ⊤ := by
  have htop : (⊤ : Ideal (𝓞 K3)) ∈ divs (qI K3 q) :=
    (mem_divs_iff (qI_ne_bot K3 (NeZero.ne q))).2 (Ideal.dvd_iff_le.2 le_top)
  refine top_le_iff.1 ?_
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun a => ENNReal.ofReal (((Ideal.absNorm a : ℝ) / (q : ℝ) ^ Nat.totient 3) ^ 1) *
        (massIdeal 3 K3 a (0 / Real.sqrt ω2)) ^ 1 * (massIdeal 3 K3 a 0) ^ 1)
    (fun _ _ => bot_le) htop)
  rw [zero_div, massIdeal_top_zero, Ideal.absNorm_top, totient_three]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h0 : ENNReal.ofReal ((((1 : ℕ) : ℝ) / (q : ℝ) ^ 2) ^ 1) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    simp only [Nat.cast_one, pow_one]
    positivity
  simp only [pow_one] at h0 ⊢
  rw [ENNReal.mul_top h0, ENNReal.top_mul_top]

end Expect

section Win

/-- The window consisting of the position `0`. -/
def W0 : Finset (Fin (pbZ 3 K3).dim) :=
  {⟨0, by rw [pbZ_dim, totient_three]; norm_num⟩}

/-- Instance of `window_uniform` (`q = 2`, `s = 1`, window `{0}`): the hypotheses hold and the
conclusion is the uniform measure on `Fin 1 → W0 → ZMod 2`. -/
theorem window_uniform_inst :
    (μA K3 2 1 1).map (fun A j (w : W0) =>
        cfS 3 K3 2 ((A.mulVec (fun i => Ideal.Quotient.mk (qI K3 2)
          ((fun _ : Fin 1 => (1 : 𝓞 K3)) i))) j) w) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin 1 → W0 → ZMod 2)) := by
  refine window_uniform 3 K3 2 1 (fun _ : Fin 1 => (1 : 𝓞 K3))
    (fun h => one_ne_zero (congr_fun h 0)) ?_ W0 (Or.inl ?_)
  · rw [axI_one, Ideal.absNorm_top, totient_three]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  · intro j hj
    simp only [W0, Finset.mem_singleton] at hj
    rw [hj, totient_three]
    norm_num

lemma axI_two : axI K3 2 (fun _ : Fin 1 => (2 : 𝓞 K3)) = qI K3 2 := by
  unfold axI
  rw [Set.range_const, qI, Nat.cast_ofNat, sup_idem]

lemma absNorm_qI_two : Ideal.absNorm (qI K3 2) = 4 := by
  have h := card_Rq 3 K3 2
  rw [totient_three] at h
  rw [Rq, card_quot_eq_absNorm] at h
  rw [h]; norm_num

/-- Failing case of `window_uniform`: for `s = 2` and `q = 2` the norm bound fails. -/
theorem window_hN_fails :
    ¬ ((Ideal.absNorm (axI K3 2 (fun _ : Fin 1 => (2 : 𝓞 K3))) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((Nat.totient 3 : ℝ) / 2) := by
  rw [axI_two, absNorm_qI_two, totient_three]
  have : (2 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = 2 := by norm_num
  rw [this]
  norm_num

/-- Failing case of `window_uniform`: without the norm bound the conclusion fails (`s = 2`,
`q = 2`: the image of `A ↦ A s` is zero, so the coefficients are not uniform). -/
theorem window_fail :
    (μA K3 2 1 1).map (fun A j (w : W0) =>
        cfS 3 K3 2 ((A.mulVec (fun i => Ideal.Quotient.mk (qI K3 2)
          ((fun _ : Fin 1 => (2 : 𝓞 K3)) i))) j) w) ≠
      Measure.uniformOfFinset (Finset.univ : Finset (Fin 1 → W0 → ZMod 2)) := by
  classical
  intro h
  have h1 := congrArg (fun μ : Measure (Fin 1 → W0 → ZMod 2) =>
    μ ({fun _ _ => (1 : ZMod 2)} : Set (Fin 1 → W0 → ZMod 2))) h
  simp only at h1
  rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete),
    Measure.uniformOfFinset_apply_singleton] at h1
  have hmk : Ideal.Quotient.mk (qI K3 2) (2 : 𝓞 K3) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have : ((2 : ℕ) : 𝓞 K3) ∈ qI K3 2 := Ideal.mem_span_singleton_self _
    simpa using this
  have hvec : (fun i : Fin 1 => Ideal.Quotient.mk (qI K3 2) ((fun _ : Fin 1 => (2 : 𝓞 K3)) i)) = 0 :=
    funext (fun i => hmk)
  have hpre : (fun A : Matrix (Fin 1) (Fin 1) (Rq K3 2) => fun j (w : W0) =>
        cfS 3 K3 2 ((A.mulVec (fun i => Ideal.Quotient.mk (qI K3 2)
          ((fun _ : Fin 1 => (2 : 𝓞 K3)) i))) j) w) ⁻¹'
      ({fun _ _ => (1 : ZMod 2)} : Set (Fin 1 → W0 → ZMod 2)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro A hA
    have hA' := congr_fun (congr_fun hA 0) ⟨⟨0, by rw [pbZ_dim, totient_three]; norm_num⟩,
      Finset.mem_singleton_self _⟩
    simp only [hvec, Matrix.mulVec_zero, Pi.zero_apply, map_zero] at hA'
    exact absurd hA' (by decide)
  rw [hpre, measure_empty,
    if_pos (Finset.mem_univ (fun _ _ => (1 : ZMod 2)))] at h1
  have h4 : (((Finset.univ : Finset (Fin 1 → W0 → ZMod 2)).card : ℕ) : ENNReal)⁻¹ = 0 := h1.symm
  rw [ENNReal.inv_eq_zero] at h4
  exact ENNReal.natCast_ne_top _ h4

end Win

end U12A4
