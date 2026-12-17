import NtruLimits
import U06R_Main
import U06X_Generic

namespace U06X
open MeasureTheory ProbabilityTheory Filter Topology NtruThreshold
open scoped NNReal ENNReal

/-- Squared Euclidean norm of two coefficient vectors. -/
noncomputable def pairSq {n : ℕ} (f g : Fin n → ℝ) : ℝ :=
  (∑ k, f k ^ 2) + ∑ k, g k ^ 2

/-- The geometric mean is bounded by the squared coefficient norm. -/
lemma GM_le_pairSq {n : ℕ} (hn : 2 ≤ n) (he : Even n) (f g : Fin n → ℝ) :
    GM n f g ≤ pairSq f g := by
  obtain ⟨m, rfl⟩ := he
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum (u : Fin (m + m) → ℝ) :
      ∑ j : Fin m, ‖emb (m + m) (Fin.castAdd m j) u‖ ^ 2 =
        (m : ℝ) * ∑ k, u k ^ 2 := by
    have h := embedding_parseval (m + m) hn ⟨m, rfl⟩ u u
    rw [show (m + m) / 2 = m by omega,
      show ((m + m : ℕ) : ℝ) / 2 = m by push_cast; ring] at h
    simp only [emb_sq, Fin.coe_castAdd]
    simpa only [pow_two] using h
  let X := fun j : Fin m => embNormSq (m + m) (Fin.castAdd m j) f g
  have hX : ∀ j ∈ Finset.univ, 0 ≤ X j := by
    intro j _
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmean : ∑ j, X j = (m : ℝ) * pairSq f g := by
    simp only [X, embNormSq, Finset.sum_add_distrib, hsum, pairSq, mul_add]
  have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin m => (1 : ℝ)) X
    (fun _ _ => zero_le_one) (by simpa using hmR) hX
  have hp : 0 ≤ ∏ j, X j := Finset.prod_nonneg hX
  have hexp : 1 / ((m + m : ℕ) : ℝ) = ((m : ℝ)⁻¹) / 2 := by
    push_cast
    field_simp
    <;> ring
  unfold GM
  rw [Nm_eq, hexp]
  change ((∏ j, X j) ^ 2) ^ ((m : ℝ)⁻¹ / 2) ≤ _
  rw [← Real.rpow_natCast_mul hp, show ((2 : ℕ) : ℝ) * ((m : ℝ)⁻¹ / 2) = (m : ℝ)⁻¹ by
    push_cast; ring]
  simpa only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hmean, mul_div_cancel_left₀ _ hmR.ne'] using ham

/-- A coefficient norm below `√q` implies `GM < q`. -/
lemma GM_lt_of_norm_lt {n : ℕ} (hn : 2 ≤ n) (he : Even n) (f g : Fin n → ℝ)
    {q : ℝ} (h : Real.sqrt (pairSq f g) < Real.sqrt q) : GM n f g < q := by
  have hp : 0 ≤ pairSq f g :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (GM_le_pairSq hn he f g).trans_lt ((Real.sqrt_lt_sqrt_iff hp).mp h)

section Finite
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (n : ℕ) (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
  (F G : Fin n → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
  (hind : iIndepFun (Sum.elim F G) P)
  (hlaw : ∀ a, P.map (Sum.elim F G a) = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n))))

include hn hpow hc hq hF hG hind hlaw

/-- All embedding factors in the product for the geometric mean are positive almost surely. -/
lemma gm_pos_ae : ∀ᵐ ω ∂P, 0 < GM n (fun k => F k ω) (fun k => G k ω) := by
  obtain ⟨k, hk⟩ := hpow
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, pow_zero] at hk
    omega
  have hev : Even n := hk.symm ▸ (Nat.even_pow.mpr ⟨even_two, hk0⟩ : Even (2 ^ k))
  obtain ⟨m, rfl⟩ := hev
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let v := Real.toNNReal (c ^ 2 * q / (2 * ((m + m : ℕ) : ℝ)))
  have hvR : (0 : ℝ) < v := by
    unfold v
    rw [Real.coe_toNNReal _ (by positivity)]
    positivity
  have hv : 0 < v := by exact_mod_cast hvR
  have hmeas : ∀ a, Measurable (Sum.elim F G a) := by
    rintro (a | a)
    · exact hF a
    · exact hG a
  obtain ⟨Y, hY, _, hmap, heq⟩ :=
    gamma_family P m hm (Sum.elim F G) v hv hmeas hind hlaw
  have hpos : ∀ᵐ ω ∂P, ∀ j, 0 < Y j ω := by
    rw [ae_all_iff]
    intro j
    have h := gamma2_ae_pos
    rw [← hmap j] at h
    exact (ae_map_iff (hY j).aemeasurable measurableSet_Ioi).mp h
  filter_upwards [hpos] with ω hω
  unfold GM
  rw [Nm_eq]
  apply Real.rpow_pos_of_pos
  apply pow_pos
  apply Finset.prod_pos
  intro j _
  rw [Xj_eq]
  have heval : Sum.elim (fun k => F k ω) (fun k => G k ω) =
      fun a => Sum.elim F G a ω := by
    funext a
    cases a <;> rfl
  simp only [heval]
  rw [heq ω j]
  exact mul_pos (mul_pos (by norm_num) (mul_pos hvR hmR)) (hω j)

/-- Theorem 1(a). The logarithmic deviation bound and the almost sure description
of the strict geometric mean event. -/
theorem theorem_one_a (hΓ : GammaLogMoments) (ε : ℝ) (hε : 0 < ε) :
    (P {ω | ε ≤ |Real.log (GM n (fun k => F k ω) (fun k => G k ω) / q) -
      Real.log (c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2)|}).toReal
      ≤ (Real.pi ^ 2 / 3 - 2) / (n * ε ^ 2) ∧
    (∀ᵐ ω ∂P, GM n (fun k => F k ω) (fun k => G k ω) < q ↔
      Real.log (GM n (fun k => F k ω) (fun k => G k ω) / q) < 0) := by
  refine ⟨ntru_density_threshold hΓ P n hn hpow c q hc hq F G hF hG hind hlaw ε hε, ?_⟩
  filter_upwards [gm_pos_ae P n hn hpow c q hc hq F G hF hG hind hlaw] with ω hω
  rw [Real.log_neg_iff (div_pos hω hq), div_lt_one hq]

end Finite

section Sequences
variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
  [∀ i, IsProbabilityMeasure (P i)] {n : ℕ → ℕ} {c : ℝ} {q : ℕ → ℝ}
  {F G : ∀ i, Fin (n i) → Ω i → ℝ}

/-- The two families together form a vector of length `2n` with the same squared norm. -/
lemma vector_model (H : KeySeqHyp P n c q F G) (i : ℕ) :
    ∃ V : Fin (2 * n i) → Ω i → ℝ, U06R.GaussKey (P i) (n i) c (q i) V ∧
      ∀ ω, U06R.normSq V ω = pairSq (fun k => F i k ω) (fun k => G i k ω) := by
  let e : Fin (2 * n i) ≃ (Fin (n i) ⊕ Fin (n i)) :=
    Fintype.equivOfCardEq (by simp [two_mul])
  let X := Sum.elim (F i) (G i)
  have hm : ∀ a, Measurable (X a) := by
    rintro (a | a)
    · exact H.measF i a
    · exact H.measG i a
  refine ⟨fun j => X (e j), ⟨fun j => hm (e j),
    iIndepFun.precomp e.injective (H.indep i), fun j => H.law i (e j)⟩, ?_⟩
  intro ω
  unfold U06R.normSq
  calc
    _ = ∑ a, X a ω ^ 2 :=
      Fintype.sum_equiv e (fun j => X (e j) ω ^ 2) (fun a => X a ω ^ 2) (fun _ => rfl)
    _ = _ := by simp [Fintype.sum_sum_type, X, pairSq]

/-- The normalized squared norm and norm converge in probability on varying spaces. -/
lemma norm_limits (H : KeySeqHyp P n c q F G) (hn : Tendsto n atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (P i {ω | ε ≤
      |pairSq (fun k => F i k ω) (fun k => G i k ω) / q i - c ^ 2|}).toReal) atTop (𝓝 0) ∧
    Tendsto (fun i => (P i {ω | ε ≤
      |Real.sqrt (pairSq (fun k => F i k ω) (fun k => G i k ω)) / Real.sqrt (q i) - c|}).toReal)
      atTop (𝓝 0) := by
  have hn1 : ∀ i, 1 ≤ n i := fun i => le_trans (by decide : 1 ≤ 2) (H.two_le i)
  constructor
  · refine tail_tendsto_zero hn (show 0 ≤ c ^ 4 by positivity) hε ?_
    intro i
    obtain ⟨V, hV, heq⟩ := vector_model P H i
    simpa only [heq] using U06R.norm_sq_concentration (hn1 i) H.c_pos (H.q_pos i) hV hε
  · refine tail_tendsto_zero hn (sq_nonneg c) hε ?_
    intro i
    obtain ⟨V, hV, heq⟩ := vector_model P H i
    simpa only [heq] using U06R.norm_concentration (hn1 i) H.c_pos (H.q_pos i) hV hε

/-- The ratio `GM/q` converges in probability to `c² exp(1 - γ)/2`. -/
lemma gm_ratio_limit (hΓ : GammaLogMoments) (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (P i {ω | ε ≤
      |GM (n i) (fun k => F i k ω) (fun k => G i k ω) / q i -
        c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2|}).toReal) atTop (𝓝 0) := by
  have hc := H.c_pos
  have hexp : Real.exp (centre c) = c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2 := by
    unfold centre
    exact Real.exp_log (by positivity)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := centre c)) ε hε
  simp only [Real.dist_eq, hexp] at hcont
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) ?_
    (ntru_log_gm_tendsto P hΓ H hn δ hδ)
  intro i
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hp := gm_pos_ae (P i) (n i) (H.two_le i) (H.pow i) c (q i) hc (H.q_pos i)
    (F i) (G i) (H.measF i) (H.measG i) (H.indep i) (H.law i)
  filter_upwards [hp] with ω hω
  intro hbad
  change δ ≤ |Real.log (GM (n i) (fun k => F i k ω) (fun k => G i k ω) / q i) - centre c|
  refine le_of_not_gt fun hsmall => ?_
  have h := hcont hsmall
  rw [Real.exp_log (div_pos hω (H.q_pos i))] at h
  exact (not_lt_of_ge hbad) h

/-- Theorem 1(b). The degree tends to infinity through powers of two.
The modulus and probability space may vary with the index. -/
theorem theorem_one_b (hΓ : GammaLogMoments) (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) :
    (c < cStar → Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 1)) ∧
    (cStar < c → Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 0)) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => (P i (badSet n c q F G ε i)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun i => (P i {ω | ε ≤
        |GM (n i) (fun k => F i k ω) (fun k => G i k ω) / q i -
          c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2|}).toReal) atTop (𝓝 0) ∧
      Tendsto (fun i => (P i {ω | ε ≤
        |pairSq (fun k => F i k ω) (fun k => G i k ω) / q i - c ^ 2|}).toReal) atTop (𝓝 0) ∧
      Tendsto (fun i => (P i {ω | ε ≤
        |Real.sqrt (pairSq (fun k => F i k ω) (fun k => G i k ω)) / Real.sqrt (q i) - c|}).toReal)
        atTop (𝓝 0) := by
  exact ⟨ntru_limit_one P hΓ H hn, ntru_limit_zero P hΓ H hn, fun ε hε =>
    ⟨ntru_log_gm_tendsto P hΓ H hn ε hε, gm_ratio_limit P hΓ H hn ε hε,
      norm_limits P H hn ε hε⟩⟩

/-- For `1 < c < cStar`, the geometric mean condition and the strict norm bounds
`√q < ‖(f,g)‖ < cStar √q` hold together with probability tending to one. -/
lemma beyond_norm_bound (hΓ : GammaLogMoments) (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) (hc : 1 < c) (hs : c < cStar) :
    Tendsto (fun i => (P i).real (goodSet n q F G i ∩
      {ω | Real.sqrt (pairSq (fun k => F i k ω) (fun k => G i k ω)) / Real.sqrt (q i)
        ∈ Set.Ioo 1 cStar})) atTop (𝓝 1) := by
  let d := min (c - 1) (cStar - c)
  have hd : 0 < d := lt_min (sub_pos.mpr hc) (sub_pos.mpr hs)
  let R (i : ℕ) (ω : Ω i) :=
    Real.sqrt (pairSq (fun k => F i k ω) (fun k => G i k ω)) / Real.sqrt (q i)
  let A (i : ℕ) := goodSet n q F G i ∩ {ω | R i ω ∈ Set.Ioo 1 cStar}
  let B (i : ℕ) := {ω | d ≤ |R i ω - c|}
  have hgood : Tendsto (fun i => (P i).real (goodSet n q F G i)) atTop (𝓝 1) :=
    ntru_limit_one P hΓ H hn hs
  have hbad : Tendsto (fun i => (P i).real (B i)) atTop (𝓝 0) :=
    (norm_limits P H hn d hd).2
  have hlo := hgood.sub hbad
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hgood ?_
    (fun i => measureReal_mono Set.inter_subset_left)
  intro i
  have hcover : goodSet n q F G i ⊆ A i ∪ B i := by
    intro ω hω
    rcases le_or_gt d |R i ω - c| with h | h
    · exact Or.inr h
    · obtain ⟨hl, hu⟩ := abs_lt.mp h
      have h₂ : d ≤ c - 1 := min_le_left _ _
      have h₃ : d ≤ cStar - c := min_le_right _ _
      exact Or.inl ⟨hω, show R i ω ∈ Set.Ioo 1 cStar from ⟨by linarith, by linarith⟩⟩
  exact sub_le_iff_le_add.mpr
    ((measureReal_mono (μ := P i) hcover).trans (measureReal_union_le _ _))

end Sequences

/-- For degree two and `c = 4, q = ε = 1`, independent Gaussian coordinates satisfy the
bound. Independent constant coordinates on the same space violate it. -/
lemma theorem_one_a_nonvacuous (hΓ : GammaLogMoments) :
    ∃ (P : Measure (Fin 2 ⊕ Fin 2 → ℝ))
      (F G : Fin 2 → (Fin 2 ⊕ Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      (∀ k, Measurable (F k)) ∧ (∀ k, Measurable (G k)) ∧
      iIndepFun (Sum.elim F G) P ∧
      (∀ a, P.map (Sum.elim F G a) =
        gaussianReal 0 (Real.toNNReal ((4 : ℝ) ^ 2 * 1 / (2 * ((2 : ℕ) : ℝ))))) ∧
      (P {ω | 1 ≤ |Real.log (GM 2 (fun k => F k ω) (fun k => G k ω) / 1) - centre 4|}).toReal
        ≤ (Real.pi ^ 2 / 3 - 2) / (((2 : ℕ) : ℝ) * 1 ^ 2) ∧
      ∃ U V : Fin 2 → (Fin 2 ⊕ Fin 2 → ℝ) → ℝ,
        (∀ k, Measurable (U k)) ∧ (∀ k, Measurable (V k)) ∧ iIndepFun (Sum.elim U V) P ∧
        (Real.pi ^ 2 / 3 - 2) / (((2 : ℕ) : ℝ) * 1 ^ 2) <
          (P {ω | 1 ≤ |Real.log (GM 2 (fun k => U k ω) (fun k => V k ω) / 1) - centre 4|}).toReal := by
  obtain ⟨P, hP, hF, hG, hind, hlaw⟩ := ntru_hyp_satisfiable 2 4 1
  letI : IsProbabilityMeasure P := hP
  let U := fun (k : Fin 2) (_ : Fin 2 ⊕ Fin 2 → ℝ) => if k = 0 then (1 : ℝ) else 0
  let V := fun (_ : Fin 2) (_ : Fin 2 ⊕ Fin 2 → ℝ) => (0 : ℝ)
  refine ⟨P, (fun k ω => ω (Sum.inl k)), (fun k ω => ω (Sum.inr k)),
    hP, hF, hG, hind, hlaw, ?_, U, V, fun _ => measurable_const, fun _ => measurable_const, ?_, ?_⟩
  · exact (theorem_one_a P 2 le_rfl ⟨1, by norm_num⟩ 4 1 (by norm_num) one_pos
      _ _ hF hG hind hlaw hΓ 1 one_pos).1
  · have h := hind.comp (fun a (_ : ℝ) => Sum.elim U V a (fun _ => 0))
      (fun _ => measurable_const)
    convert h using 1
    funext a ω
    cases a <;> rfl
  · have hcentre : 1 ≤ centre 4 := by
      unfold centre
      rw [Real.le_log_iff_exp_le (by positivity)]
      have he : 1 < Real.exp (1 - Real.eulerMascheroniConstant) :=
        Real.one_lt_exp_iff.mpr (by linarith [Real.eulerMascheroniConstant_lt_two_thirds])
      linarith [Real.exp_one_lt_d9]
    have hset : {ω | 1 ≤ |Real.log (GM 2 (fun k => U k ω) (fun k => V k ω) / 1) - centre 4|} =
        Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      have hgm : GM 2 (fun k => U k ω) (fun k => V k ω) = 1 := by
        simp [GM, Nm, embNormSq, emb, U, V, Fin.prod_univ_two, Fin.sum_univ_two]
      simp only [Set.mem_setOf_eq, hgm, div_one, Real.log_one, zero_sub, abs_neg]
      exact hcentre.trans (le_abs_self _)
    rw [hset, measure_univ, ENNReal.toReal_one]
    exact (ntru_bound_content 2 le_rfl 1 one_pos).2

/-- At `q = 1` the widths `1` and `2` give opposite limits along `nᵢ = 2^(i+1)`.
Each width violates the conclusion for the other side of the threshold. -/
lemma theorem_one_b_nonvacuous (hΓ : GammaLogMoments) :
    let n : ℕ → ℕ := fun i => 2 ^ (i + 1)
    let q := fun _ : ℕ => (1 : ℝ)
    let F := fun (i : ℕ) (k : Fin (n i)) (ω : OmegaSeq i) => ω (Sum.inl k)
    let G := fun (i : ℕ) (k : Fin (n i)) (ω : OmegaSeq i) => ω (Sum.inr k)
    let p := fun (P : ∀ i, Measure (OmegaSeq i)) (i : ℕ) => (P i (goodSet n q F G i)).toReal
    ∃ P Q : ∀ i, Measure (OmegaSeq i),
      (∀ i, IsProbabilityMeasure (P i)) ∧ (∀ i, IsProbabilityMeasure (Q i)) ∧
      KeySeqHyp P n 1 q F G ∧ KeySeqHyp Q n 2 q F G ∧ Tendsto n atTop atTop ∧
      1 < cStar ∧ cStar < 2 ∧
      Tendsto (p P) atTop (𝓝 1) ∧ ¬ Tendsto (p P) atTop (𝓝 0) ∧
      Tendsto (p Q) atTop (𝓝 0) ∧ ¬ Tendsto (p Q) atTop (𝓝 1) := by
  obtain ⟨P, hP, HP, hn⟩ := keyseq_exists 1 1 one_pos one_pos
  obtain ⟨Q, hQ, HQ, _⟩ := keyseq_exists 2 1 (by norm_num) one_pos
  haveI := hP
  haveI := hQ
  have h₁ := (theorem_one_b P hΓ HP hn).1 one_lt_cStar
  have h₀ := (theorem_one_b Q hΓ HQ hn).2.1 cStar_lt_two
  exact ⟨P, Q, hP, hQ, HP, HQ, hn, one_lt_cStar, cStar_lt_two,
    h₁, fun hz => one_ne_zero (tendsto_nhds_unique h₁ hz),
    h₀, fun ho => zero_ne_one (tendsto_nhds_unique h₀ ho)⟩

end U06X
