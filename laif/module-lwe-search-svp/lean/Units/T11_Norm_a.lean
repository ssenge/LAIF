import Mathlib
import Targets.CycDefs
/-!
# Unit T11_Norm_a: the canonical norm on `R`, and the Galois action

Statement, for `c ≥ 3`, `N = φ(c)`, `‖y‖² = (1/N) Σ_σ |σ(y)|²`: (a) `‖w‖ ≥ 1` for `w ∈ R \ {0}`
(`‖w‖² ≥ |N_{K/Q}(w)|^{2/N} ≥ 1` by the arithmetic-geometric mean inequality); (b) at most
`(2t+1)^N` elements of `R` have norm at most `t` (balls of radius `1/2` around points of `R` are
disjoint, by (a)); (c) every Galois automorphism is an isometry that maps `R` and `R^⋆` onto
themselves.
-/
open MlweTargets NumberField

namespace MlweTargets

section Packing
open MeasureTheory Metric

theorem packing_bound {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] (F : Finset ι) (p : ι → W) (t : ℝ) (ht : 0 ≤ t)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → 1 ≤ dist (p i) (p j))
    (hb : ∀ i ∈ F, ‖p i‖ ≤ t) :
    (F.card : ℝ) ≤ (2 * t + 1) ^ Module.finrank ℝ W := by
  classical
  let _ : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  let μ : Measure W := Measure.addHaar
  set d := Module.finrank ℝ W with hd
  have hpos : 0 < μ (ball (0 : W) 1) := Metric.measure_ball_pos μ 0 one_pos
  have hfin : μ (ball (0 : W) 1) < ⊤ := measure_ball_lt_top
  have hdisj : (F : Set ι).PairwiseDisjoint (fun i => ball (p i) (1 / 2)) := by
    intro i hi j hj hij
    apply Metric.ball_disjoint_ball
    have := hsep i hi j hj hij
    linarith
  have hsub : (⋃ i ∈ F, ball (p i) (1 / 2)) ⊆ ball (0 : W) (t + 1 / 2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    rw [mem_ball, dist_zero_right]
    have := hb i hi
    have h2 : ‖x‖ ≤ ‖x - p i‖ + ‖p i‖ := by simpa using norm_add_le (x - p i) (p i)
    rw [mem_ball, dist_eq_norm] at hx
    linarith
  have hmeas := measure_biUnion_finset (μ := μ) hdisj (fun i _ => measurableSet_ball)
  have h1 : μ (⋃ i ∈ F, ball (p i) (1 / 2)) ≤ μ (ball (0 : W) (t + 1 / 2)) := measure_mono hsub
  rw [hmeas] at h1
  simp only [Measure.addHaar_ball μ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Measure.addHaar_ball μ _ (by positivity : (0 : ℝ) ≤ t + 1 / 2)] at h1
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h2 : (F.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ d) ≤
      ENNReal.ofReal ((t + 1 / 2) ^ d) := by
    have h3 : ((F.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ d)) * μ (ball (0 : W) 1) ≤
        ENNReal.ofReal ((t + 1 / 2) ^ d) * μ (ball (0 : W) 1) := by
      rw [mul_assoc]; exact h1
    exact (ENNReal.mul_le_mul_iff_left hpos.ne' hfin.ne).1 h3
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h4 : (2 * t + 1) ^ d = 2 ^ d * (t + 1 / 2) ^ d := by
    rw [← mul_pow]; ring_nf
  rw [h4]
  calc (F.card : ℝ) = 2 ^ d * ((F.card : ℝ) * (1 / 2 : ℝ) ^ d) := by
        rw [one_div, inv_pow]; field_simp
    _ ≤ 2 ^ d * (t + 1 / 2) ^ d := by gcongr

end Packing

theorem card_emb (c : ℕ) [NeZero c] : (Fintype.card (K c →+* ℂ) : ℝ) = ((Nat.totient c : ℕ) : ℝ) := by
  rw [NumberField.Embeddings.card, IsCyclotomicExtension.finrank (K c)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos c))]

theorem totient_pos' (c : ℕ) [NeZero c] : (0 : ℝ) < ((Nat.totient c : ℕ) : ℝ) := by
  exact_mod_cast Nat.totient_pos.mpr (NeZero.pos c)

theorem prod_norm_emb (c : ℕ) [NeZero c] (w : K c) :
    ∏ σ : K c →+* ℂ, ‖σ w‖ = ((|Algebra.norm ℚ w| : ℚ) : ℝ) := by
  have h := congr(‖$(Algebra.norm_eq_prod_embeddings ℚ ℂ w)‖)
  rw [norm_prod] at h
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom (K c) ℂ) (fun f => ‖f w‖)
      (fun φ => ‖φ w‖) fun _ => by simp [RingHom.equivRatAlgHom_apply]] at h
  rw [← h]
  simp

theorem canNormSq_ge_one' (c : ℕ) [NeZero c] (w : R c) (hw : w ≠ 0) :
    1 ≤ canNormSq c (w : K c) := by
  classical
  set N : ℝ := ((Nat.totient c : ℕ) : ℝ) with hN
  have hNpos : 0 < N := totient_pos' c
  have hcard : (Fintype.card (K c →+* ℂ) : ℝ) = N := card_emb c
  have hnorm : (1 : ℝ) ≤ |(Algebra.norm ℚ (w : K c) : ℚ)| := by
    have h0 : Algebra.norm ℤ w ≠ 0 := by
      rw [Ne, Algebra.norm_eq_zero_iff]; exact hw
    have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ w| := Int.one_le_abs h0
    have h2 : ((Algebra.norm ℤ w : ℤ) : ℚ) = Algebra.norm ℚ (w : K c) := Algebra.coe_norm_int w
    have : (1 : ℝ) ≤ |((Algebra.norm ℤ w : ℤ) : ℝ)| := by exact_mod_cast h1
    rw [← h2]; push_cast; exact this
  have hpos : (0 : ℝ) < ∑ _σ : K c →+* ℂ, (1 : ℝ) := by
    simp [hcard, hNpos]
  have amgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (K c →+* ℂ))
    (fun _ => (1 : ℝ)) (fun σ => ‖σ (w : K c)‖ ^ 2) (fun _ _ => zero_le_one) hpos
    (fun _ _ => by positivity)
  have hs : ∑ _σ : K c →+* ℂ, (1 : ℝ) = N := by simp [hcard]
  simp only [hs, one_mul] at amgm
  have hprod : ∏ σ : K c →+* ℂ, ((‖σ (w : K c)‖ ^ 2 : ℝ) ^ (1 : ℝ)) = |(Algebra.norm ℚ (w : K c) : ℚ)| ^ 2 := by
    simp only [Real.rpow_one]
    rw [Finset.prod_pow, prod_norm_emb]
  simp only [hprod] at amgm
  have hge : (1 : ℝ) ≤ (|(Algebra.norm ℚ (w : K c) : ℚ)| ^ 2) ^ N⁻¹ := by
    apply Real.one_le_rpow _ (inv_nonneg.mpr hNpos.le)
    nlinarith
  unfold canNormSq
  rw [one_div, inv_mul_eq_div]
  exact hge.trans amgm


theorem canNormSq_galois (c : ℕ) [NeZero c] (τ : K c ≃ₐ[ℚ] K c) (y : K c) :
    canNormSq c (τ y) = canNormSq c y := by
  unfold canNormSq
  congr 1
  let e : (K c →+* ℂ) ≃ (K c →+* ℂ) :=
    { toFun := fun σ => σ.comp (τ : K c ≃ₐ[ℚ] K c).toRingEquiv.toRingHom
      invFun := fun σ => σ.comp (τ.symm : K c ≃ₐ[ℚ] K c).toRingEquiv.toRingHom
      left_inv := fun σ => by ext x; simp
      right_inv := fun σ => by ext x; simp }
  exact Equiv.sum_comp e (fun σ => ‖σ y‖ ^ 2)

theorem galois_isometry' (c : ℕ) [NeZero c] (τ : K c ≃ₐ[ℚ] K c) :
    (∀ y : K c, canNormSq c (τ y) = canNormSq c y) ∧
    (∀ x : R c, ∃ x' : R c, (x' : K c) = τ (x : K c)) ∧
    (∀ y ∈ dualStar c, τ y ∈ dualStar c) := by
  refine ⟨canNormSq_galois c τ, ?_, ?_⟩
  · intro x
    exact ⟨⟨τ (x : K c), x.2.map (τ : K c →ₐ[ℚ] K c)⟩, rfl⟩
  · intro y hy x
    obtain ⟨x', hx'⟩ : ∃ x' : R c, (x' : K c) = τ.symm (x : K c) :=
      ⟨⟨τ.symm (x : K c), x.2.map (τ.symm : K c →ₐ[ℚ] K c)⟩, rfl⟩
    obtain ⟨z, hz⟩ := hy x'
    refine ⟨z, ?_⟩
    have : (x : K c) * τ y = τ ((x' : K c) * y) := by rw [map_mul, hx']; simp
    rw [this, Algebra.trace_eq_of_algEquiv]
    exact hz

/-- The canonical embedding of `K` into `C^N` (Euclidean norm). -/
def embVecHom (c : ℕ) [NeZero c] : K c →+ PiLp 2 (fun _ : K c →+* ℂ => ℂ) where
  toFun y := WithLp.toLp 2 (fun σ => σ y)
  map_zero' := by ext σ; simp
  map_add' := fun x y => by ext σ; simp

theorem embVecHom_norm_sq (c : ℕ) [NeZero c] (y : K c) :
    ‖embVecHom c y‖ ^ 2 = ((Nat.totient c : ℕ) : ℝ) * canNormSq c y := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold canNormSq
  have := totient_pos' c
  field_simp
  rfl

theorem smul_eq_cast_mul (c : ℕ) [NeZero c] (q : ℚ) (y : K c) : q • y = (q : K c) * y :=
  Rat.smul_def q y

theorem embVecHom_ratsmul (c : ℕ) [NeZero c] (q : ℚ) (y : K c) :
    embVecHom c (q • y) = (q : ℝ) • embVecHom c y := by
  ext σ
  simp [embVecHom]
  rw [smul_eq_cast_mul, map_mul, map_ratCast]

theorem embVecHom_mem (c : ℕ) [NeZero c] (y : K c) :
    embVecHom c y ∈ Submodule.span ℝ
      (Set.range fun i => embVecHom c (Module.finBasis ℚ (K c) i)) := by
  have hy := (Module.finBasis ℚ (K c)).sum_repr y
  rw [← hy, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : embVecHom c (((Module.finBasis ℚ (K c)).repr y i) • Module.finBasis ℚ (K c) i) =
      (((Module.finBasis ℚ (K c)).repr y i : ℚ) : ℝ) • embVecHom c (Module.finBasis ℚ (K c) i) :=
    embVecHom_ratsmul c _ _
  erw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem card_ball_le' (c : ℕ) [NeZero c] (t : ℝ) (ht : 0 ≤ t) :
    {w : R c | canNormSq c (w : K c) ≤ t ^ 2}.Finite ∧
      ((Set.ncard {w : R c | canNormSq c (w : K c) ≤ t ^ 2} : ℕ) : ℝ) ≤
        (2 * t + 1) ^ Nat.totient c := by
  classical
  set N : ℝ := ((Nat.totient c : ℕ) : ℝ) with hN
  have hNpos : 0 < N := totient_pos' c
  let W : Submodule ℝ (PiLp 2 (fun _ : K c →+* ℂ => ℂ)) :=
    Submodule.span ℝ (Set.range fun i => embVecHom c (Module.finBasis ℚ (K c) i))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hdim : Module.finrank ℝ W ≤ Nat.totient c := by
    have := finrank_range_le_card (R := ℝ)
      (fun i => embVecHom c (Module.finBasis ℚ (K c) i))
    have hf := IsCyclotomicExtension.finrank (K c)
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos c))
    rw [Fintype.card_fin] at this
    simp only [Set.finrank] at this
    have h3 : Module.finrank ℝ W ≤ Module.finrank ℚ (K c) := this
    omega
  let p : K c → W := fun y =>
    ⟨(Real.sqrt N)⁻¹ • embVecHom c y, W.smul_mem _ (embVecHom_mem c y)⟩
  have hp : ∀ y, ‖p y‖ ^ 2 = canNormSq c y := by
    intro y
    show ‖(Real.sqrt N)⁻¹ • embVecHom c y‖ ^ 2 = _
    rw [norm_smul, mul_pow, embVecHom_norm_sq, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hNpos.le]
    field_simp
    rfl
  have hsub : ∀ x y, p (x - y) = p x - p y := by
    intro x y
    apply Subtype.ext
    simp [p, smul_sub]
  have hnorm_nn : ∀ y, 0 ≤ canNormSq c y := fun y => by rw [← hp]; positivity
  have key : ∀ F : Finset (R c), (∀ w ∈ F, canNormSq c (w : K c) ≤ t ^ 2) →
      (F.card : ℝ) ≤ (2 * t + 1) ^ Nat.totient c := by
    intro F hF
    have : Nontrivial W := by
      refine ⟨p 1, 0, fun h => ?_⟩
      have h1 : 1 ≤ canNormSq c (1 : K c) := by
        simpa using canNormSq_ge_one' c (1 : R c) one_ne_zero
      have h2 := hp (1 : K c)
      rw [h] at h2
      simp at h2
      linarith
    refine (packing_bound F (fun w : R c => p (w : K c)) t ht ?_ ?_).trans ?_
    · intro i _ j _ hij
      have h1 := canNormSq_ge_one' c (i - j) (sub_ne_zero.mpr hij)
      rw [dist_eq_norm, ← hsub]
      have h2 := hp (((i - j : R c)) : K c)
      push_cast at h1 h2 ⊢
      have := norm_nonneg (p ((i : K c) - j))
      by_contra hcon
      push Not at hcon
      have := pow_lt_one₀ this hcon two_ne_zero
      linarith
    · intro i hi
      have h1 := hF i hi
      have h2 := hp (i : K c)
      have := norm_nonneg (p (i : K c))
      by_contra hcon
      push Not at hcon
      nlinarith
    · exact pow_le_pow_right₀ (by linarith) hdim
  have hfin : {w : R c | canNormSq c (w : K c) ≤ t ^ 2}.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌈(2 * t + 1) ^ Nat.totient c⌉₊ + 1)
    have := key F (fun w hw => hFS hw)
    rw [hFc] at this
    push_cast at this
    have h2 := Nat.le_ceil ((2 * t + 1) ^ Nat.totient c)
    linarith
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact key _ (fun w hw => by simpa using hw)

theorem canNormSq_one (c : ℕ) [NeZero c] : canNormSq c (1 : K c) = 1 := by
  have hN := totient_pos' c
  unfold canNormSq
  simp only [map_one, norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, card_emb]
  field_simp

theorem canNormSq_ge_one (c : ℕ) [NeZero c] (hc : 3 ≤ c) (w : R c) (hw : w ≠ 0) :
    1 ≤ canNormSq c (w : K c) :=
  canNormSq_ge_one' c w hw

theorem card_ball_le (c : ℕ) [NeZero c] (hc : 3 ≤ c) (t : ℝ) (ht : 0 ≤ t) :
    {w : R c | canNormSq c (w : K c) ≤ t ^ 2}.Finite ∧
      ((Set.ncard {w : R c | canNormSq c (w : K c) ≤ t ^ 2} : ℕ) : ℝ) ≤ (2 * t + 1) ^ Nat.totient c :=
  card_ball_le' c t ht

theorem galois_isometry (c : ℕ) [NeZero c] (τ : K c ≃ₐ[ℚ] K c) :
    (∀ y : K c, canNormSq c (τ y) = canNormSq c y) ∧
    (∀ x : R c, ∃ x' : R c, (x' : K c) = τ (x : K c)) ∧
    (∀ y ∈ dualStar c, τ y ∈ dualStar c) :=
  galois_isometry' c τ

/-- Non-vacuity: for `c = 4` the element `1` has norm `1`, `0` has norm `0 < 1`, and the ball
count for `t = 0` is exactly `1 = (2·0+1)^2`. -/
theorem norm_nonvac :
    canNormSq 4 (1 : K 4) = 1 ∧ canNormSq 4 (0 : K 4) < 1 ∧
      Set.ncard {w : R 4 | canNormSq 4 (w : K 4) ≤ 0 ^ 2} = 1 := by
  refine ⟨canNormSq_one 4, ?_, ?_⟩
  · unfold canNormSq
    simp
  · have : {w : R 4 | canNormSq 4 (w : K 4) ≤ 0 ^ 2} = {0} := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra hw
        have := canNormSq_ge_one 4 (by norm_num) w hw
        norm_num at h
        linarith
      · rintro rfl
        simp [canNormSq]
    rw [this]
    simp

end MlweTargets
