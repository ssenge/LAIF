import U11H3_Var
import U11H3_Slot

/-!
# Fourth moment bound and the second moments of the matrix `Ξ`

The vector `g = (z/σ, e/χ) ∈ V × ℝ^N` of a sample of the experiment has the law
`gaussLaw`: a discrete Gaussian of width `1` on a lattice of `V` times the Gaussian of width
`1` on `ℝ^N`. The classical moment bound for Gaussian masses (`Fact23c`) says
`E ‖g‖⁴ ≤ 0.235 (n+N)²`. For independent samples `g_1, …, g_m`, the matrix
`Ξ = 2π ∑_i (g_i g_iᵀ - E g_i g_iᵀ)` has `E ‖Ξ‖_F² ≤ 4π² m · 0.235 (n+N)²` and
`E (tr Ξ)² ≤ 4π² m · 0.235 (n+N)²`; conditioned on an event of probability at least `1/2`
both are at most `38 m (n+N)²`.
-/

open MeasureTheory ProbabilityTheory ENNReal Real
open scoped ENNReal

namespace U11H3

variable {n N : ℕ}

/-- The discrete Gaussian of width `1` on the lattice with basis `bY`. -/
noncomputable def discGauss (bY : Fin n → Vn n) : Measure (Vn n) :=
  (∑' z : Fin n → ℤ, rhoE 1 (latPt bY z))⁻¹ •
    Measure.sum (fun z : Fin n → ℤ => rhoE 1 (latPt bY z) • Measure.dirac (latPt bY z))

/-- The Gaussian of width `1` on `ℝ^N`, with density `exp(-π ‖t‖²)`. -/
noncomputable def contGauss (N : ℕ) : Measure (Rn N) :=
  volume.withDensity (fun t => ENNReal.ofReal (Real.exp (-π * ‖t‖ ^ 2)))

/-- The law of `g = (z/σ, e/χ)`: lattice Gaussian times continuous Gaussian. -/
noncomputable def gaussLaw (bY : Fin n → Vn n) (N : ℕ) : Measure (Vn n × Rn N) :=
  (discGauss bY).prod (contGauss N)

/-- The squared norm of `g` in `E = V ⊕ ℝ^N`. -/
noncomputable def sqn (g : Vn n × Rn N) : ℝ := ‖g.1‖ ^ 2 + ‖g.2‖ ^ 2

/-- **Moment bound** for Gaussian masses ([1, Fact 2.3(c)], in the form
`E ‖g‖⁴ ≤ 0.235 r²` with `r = n + N` the dimension of the space `V ⊕ ℝ^N`): for the Gaussian
law of `g` on a lattice of `V` times `ℝ^N`, `E ‖g‖⁴ ≤ 0.235 (n+N)²`. -/
def Fact23c : Prop :=
  ∀ (n N : ℕ) (bY : Fin n → Vn n), LinearIndependent ℝ bY →
    ∫⁻ g, ENNReal.ofReal (sqn g ^ 2) ∂(gaussLaw bY N) ≤ ENNReal.ofReal (0.235 * ((n : ℝ) + N) ^ 2)

/-- Coordinates of `g` in `E`. -/
noncomputable def crd (g : Vn n × Rn N) : Fin n ⊕ Fin N → ℝ :=
  Sum.elim (fun i => g.1 i) (fun j => g.2 j)

theorem sum_crd_sq (g : Vn n × Rn N) : ∑ a, crd g a ^ 2 = sqn g := by
  rw [Fintype.sum_sum_type, sqn, norm_sq_Rn, norm_sq_Rn]
  simp [crd]

theorem crd_sq_le (g : Vn n × Rn N) (a : Fin n ⊕ Fin N) : crd g a ^ 2 ≤ sqn g := by
  rw [← sum_crd_sq]
  exact Finset.single_le_sum (f := fun a => crd g a ^ 2) (fun a _ => sq_nonneg _)
    (Finset.mem_univ a)

theorem sum_crd_prod_sq (g : Vn n × Rn N) :
    ∑ a, ∑ b, (crd g a * crd g b) ^ 2 = sqn g ^ 2 := by
  rw [← sum_crd_sq, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem sqn_nonneg (g : Vn n × Rn N) : 0 ≤ sqn g := by
  unfold sqn; positivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The entries of `Ξ = 2π ∑_i (g_i g_iᵀ - E g_i g_iᵀ)`. -/
noncomputable def Xi {m : ℕ} (μ : Measure Ω) (g : Fin m → Ω → Vn n × Rn N)
    (a b : Fin n ⊕ Fin N) (ω : Ω) : ℝ :=
  2 * π * (∑ i, crd (g i ω) a * crd (g i ω) b -
    ∑ i, ∫ ω', crd (g i ω') a * crd (g i ω') b ∂μ)

/-- The squared Frobenius norm of `Ξ`. -/
noncomputable def frobSq {m : ℕ} (μ : Measure Ω) (g : Fin m → Ω → Vn n × Rn N) (ω : Ω) : ℝ :=
  ∑ a, ∑ b, Xi μ g a b ω ^ 2

/-- The trace of `Ξ`. -/
noncomputable def trXi {m : ℕ} (μ : Measure Ω) (g : Fin m → Ω → Vn n × Rn N) (ω : Ω) : ℝ :=
  ∑ a, Xi μ g a a ω


theorem measurable_sqn : Measurable (sqn : Vn n × Rn N → ℝ) := by
  unfold sqn; fun_prop

theorem measurable_crd (a : Fin n ⊕ Fin N) : Measurable (fun x : Vn n × Rn N => crd x a) := by
  rcases a with i | j <;> simp only [crd, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- The fourth moment bound transfers to any random vector with the law `gaussLaw`. -/
theorem moment_of_law (hF : Fact23c) {bY : Fin n → Vn n} (hY : LinearIndependent ℝ bY)
    {G : Ω → Vn n × Rn N} (hG : Measurable G) (hlaw : μ.map G = gaussLaw bY N) :
    Integrable (fun ω => sqn (G ω) ^ 2) μ ∧
      ∫ ω, sqn (G ω) ^ 2 ∂μ ≤ 0.235 * ((n : ℝ) + N) ^ 2 := by
  have hmeas : Measurable fun x : Vn n × Rn N => sqn x ^ 2 := measurable_sqn.pow_const 2
  have h1 : ∫⁻ ω, ENNReal.ofReal (sqn (G ω) ^ 2) ∂μ ≤ ENNReal.ofReal (0.235 * ((n : ℝ) + N) ^ 2) := by
    have := lintegral_map (μ := μ) (f := fun x : Vn n × Rn N => ENNReal.ofReal (sqn x ^ 2))
      (ENNReal.measurable_ofReal.comp hmeas) hG
    rw [← this, hlaw]
    exact hF n N bY hY
  have hint : Integrable (fun ω => sqn (G ω) ^ 2) μ := by
    refine ⟨(hmeas.comp hG).aestronglyMeasurable, ?_⟩
    have : ∀ ω, ‖sqn (G ω) ^ 2‖ₑ = ENNReal.ofReal (sqn (G ω) ^ 2) := fun ω =>
      Real.enorm_eq_ofReal (sq_nonneg _)
    unfold HasFiniteIntegral
    simp_rw [this]
    exact lt_of_le_of_lt h1 ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    (hmeas.comp hG).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1


section Second

variable {m : ℕ} {g : Fin m → Ω → Vn n × Rn N} {C : ℝ}

/-- `sqn ∘ g_i` is square integrable (from the fourth moment). -/
theorem memLp_sqn (hg : ∀ i, Measurable (g i))
    (hmom : ∀ i, Integrable (fun ω => sqn (g i ω) ^ 2) μ) (i : Fin m) :
    MemLp (fun ω => sqn (g i ω)) 2 μ :=
  (memLp_two_iff_integrable_sq (measurable_sqn.comp (hg i)).aestronglyMeasurable).2 (hmom i)

/-- The entries `crd a * crd b` of `g_i g_iᵀ` are square integrable. -/
theorem memLp_entry (hg : ∀ i, Measurable (g i))
    (hmom : ∀ i, Integrable (fun ω => sqn (g i ω) ^ 2) μ) (i : Fin m)
    (a b : Fin n ⊕ Fin N) :
    MemLp (fun ω => crd (g i ω) a * crd (g i ω) b) 2 μ := by
  have hm : Measurable fun ω => crd (g i ω) a * crd (g i ω) b :=
    ((measurable_crd a).comp (hg i)).mul ((measurable_crd b).comp (hg i))
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine Integrable.mono' (hmom i) (hm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  have h1 := crd_sq_le (g i ω) a
  have h2 := crd_sq_le (g i ω) b
  calc crd (g i ω) a ^ 2 * crd (g i ω) b ^ 2 ≤ sqn (g i ω) * sqn (g i ω) :=
        mul_le_mul h1 h2 (sq_nonneg _) (sqn_nonneg _)
    _ = sqn (g i ω) ^ 2 := by ring

theorem iIndep_entry (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g μ) (a b : Fin n ⊕ Fin N) :
    iIndepFun (fun i ω => crd (g i ω) a * crd (g i ω) b) μ :=
  hind.comp (fun _ x => crd x a * crd x b)
    (fun _ => (measurable_crd a).mul (measurable_crd b))

/-- Mean square of one entry of `Ξ`. -/
theorem entry_sq_le (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g μ)
    (hmom : ∀ i, Integrable (fun ω => sqn (g i ω) ^ 2) μ) (a b : Fin n ⊕ Fin N) :
    ∫ ω, Xi μ g a b ω ^ 2 ∂μ ≤
      4 * π ^ 2 * ∑ i, ∫ ω, (crd (g i ω) a * crd (g i ω) b) ^ 2 ∂μ := by
  have := sum_centered_sq_le (μ := μ) (fun i ω => crd (g i ω) a * crd (g i ω) b)
    (memLp_entry hg hmom · a b) (iIndep_entry hg hind a b)
  have e : ∀ ω, Xi μ g a b ω ^ 2 = 4 * π ^ 2 *
      (∑ i, crd (g i ω) a * crd (g i ω) b -
        ∑ i, ∫ ω', crd (g i ω') a * crd (g i ω') b ∂μ) ^ 2 := by
    intro ω; unfold Xi; ring
  simp_rw [e]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem memLp_Xi (hg : ∀ i, Measurable (g i))
    (hmom : ∀ i, Integrable (fun ω => sqn (g i ω) ^ 2) μ) (a b : Fin n ⊕ Fin N) :
    MemLp (fun ω => Xi μ g a b ω) 2 μ := by
  have h1 : MemLp (fun ω => ∑ i, crd (g i ω) a * crd (g i ω) b) 2 μ :=
    memLp_finsetSum (s := Finset.univ) (f := fun i ω => crd (g i ω) a * crd (g i ω) b)
      (fun i _ => memLp_entry hg hmom i a b)
  have h2 := h1.sub (memLp_const (∑ i, ∫ ω', crd (g i ω') a * crd (g i ω') b ∂μ))
  exact h2.const_mul (2 * π)

/-- **Part (d), Frobenius norm.** -/
theorem frob_moment (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g μ)
    (hmom : ∀ i, Integrable (fun ω => sqn (g i ω) ^ 2) μ)
    (hC : ∀ i, ∫ ω, sqn (g i ω) ^ 2 ∂μ ≤ C) :
    Integrable (fun ω => frobSq μ g ω) μ ∧
    ∫ ω, frobSq μ g ω ∂μ ≤ 4 * π ^ 2 * m * C := by
  have hI : ∀ a b, Integrable (fun ω => Xi μ g a b ω ^ 2) μ :=
    fun a b => (memLp_Xi hg hmom a b).integrable_sq
  have hE : ∀ i a b, Integrable (fun ω => (crd (g i ω) a * crd (g i ω) b) ^ 2) μ :=
    fun i a b => (memLp_entry hg hmom i a b).integrable_sq
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a b, ?_⟩
  unfold frobSq
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a b]
  simp_rw [integral_finsetSum _ fun b _ => hI _ b]
  calc ∑ a, ∑ b, ∫ ω, Xi μ g a b ω ^ 2 ∂μ
      ≤ ∑ a, ∑ b, 4 * π ^ 2 * ∑ i, ∫ ω, (crd (g i ω) a * crd (g i ω) b) ^ 2 ∂μ :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => entry_sq_le hg hind hmom a b
    _ = 4 * π ^ 2 * ∑ i, ∫ ω, sqn (g i ω) ^ 2 ∂μ := by
        have key : ∀ i, ∑ a, ∑ b, ∫ ω, (crd (g i ω) a * crd (g i ω) b) ^ 2 ∂μ =
            ∫ ω, sqn (g i ω) ^ 2 ∂μ := by
          intro i
          have : ∀ ω, sqn (g i ω) ^ 2 = ∑ a, ∑ b, (crd (g i ω) a * crd (g i ω) b) ^ 2 :=
            fun ω => (sum_crd_prod_sq _).symm
          simp_rw [this]
          rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hE i a b]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_finsetSum _ fun b _ => hE i a b]
        simp_rw [← Finset.mul_sum]
        congr 1
        have h : ∀ a, ∑ b, ∑ i, ∫ ω, (crd (g i ω) a * crd (g i ω) b) ^ 2 ∂μ =
            ∑ i, ∑ b, ∫ ω, (crd (g i ω) a * crd (g i ω) b) ^ 2 ∂μ := fun a => Finset.sum_comm
        simp_rw [h]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => key i
    _ ≤ 4 * π ^ 2 * m * C := by
        have : ∑ i, ∫ ω, sqn (g i ω) ^ 2 ∂μ ≤ m * C := by
          calc ∑ i, ∫ ω, sqn (g i ω) ^ 2 ∂μ ≤ ∑ _i : Fin m, C := Finset.sum_le_sum fun i _ => hC i
            _ = m * C := by simp
        calc 4 * π ^ 2 * ∑ i, ∫ ω, sqn (g i ω) ^ 2 ∂μ ≤ 4 * π ^ 2 * (m * C) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 4 * π ^ 2 * m * C := by ring

/-- The trace of `Ξ` in terms of the squared norms. -/
theorem trXi_eq (hg : ∀ i, Measurable (g i))
    (hmom : ∀ i, Integrable (fun ω => sqn (g i ω) ^ 2) μ) (ω : Ω) :
    trXi μ g ω = 2 * π * (∑ i, sqn (g i ω) - ∑ i, ∫ ω', sqn (g i ω') ∂μ) := by
  have hint : ∀ i a, Integrable (fun ω => crd (g i ω) a * crd (g i ω) a) μ :=
    fun i a => (memLp_entry hg hmom i a a).integrable (by norm_num)
  have e1 : ∀ i, ∫ ω', sqn (g i ω') ∂μ = ∑ a, ∫ ω', crd (g i ω') a * crd (g i ω') a ∂μ := by
    intro i
    have : ∀ ω', sqn (g i ω') = ∑ a, crd (g i ω') a * crd (g i ω') a := fun ω' => by
      rw [← sum_crd_sq]; exact Finset.sum_congr rfl fun a _ => sq _
    simp_rw [this]
    exact integral_finsetSum _ fun a _ => hint i a
  unfold trXi Xi
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sum_crd_sq]; exact Finset.sum_congr rfl fun a _ => (sq _).symm
  · simp_rw [e1]
    exact Finset.sum_comm

/-- **Part (d), trace.** -/
theorem trace_moment (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g μ)
    (hmom : ∀ i, Integrable (fun ω => sqn (g i ω) ^ 2) μ)
    (hC : ∀ i, ∫ ω, sqn (g i ω) ^ 2 ∂μ ≤ C) :
    Integrable (fun ω => trXi μ g ω ^ 2) μ ∧
    ∫ ω, trXi μ g ω ^ 2 ∂μ ≤ 4 * π ^ 2 * m * C := by
  have hml := memLp_sqn hg hmom
  have hq := sum_centered_sq_le (μ := μ) (fun i ω => sqn (g i ω)) hml
    (hind.comp (fun _ x => sqn x) fun _ => measurable_sqn)
  have e : ∀ ω, trXi μ g ω ^ 2 = 4 * π ^ 2 *
      (∑ i, sqn (g i ω) - ∑ i, ∫ ω', sqn (g i ω') ∂μ) ^ 2 := by
    intro ω; rw [trXi_eq hg hmom]; ring
  have hmem : MemLp (fun ω => ∑ i, sqn (g i ω) - ∑ i, ∫ ω', sqn (g i ω') ∂μ) 2 μ :=
    (memLp_finsetSum (s := Finset.univ) (f := fun i ω => sqn (g i ω))
      (fun i _ => hml i)).sub (memLp_const _)
  simp_rw [e]
  refine ⟨(hmem.integrable_sq).const_mul _, ?_⟩
  rw [integral_const_mul]
  calc 4 * π ^ 2 * ∫ ω, (∑ i, sqn (g i ω) - ∑ i, ∫ ω', sqn (g i ω') ∂μ) ^ 2 ∂μ
      ≤ 4 * π ^ 2 * ∑ i, ∫ ω, sqn (g i ω) ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ 4 * π ^ 2 * (m * C) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ i, ∫ ω, sqn (g i ω) ^ 2 ∂μ ≤ ∑ _i : Fin m, C := Finset.sum_le_sum fun i _ => hC i
          _ = m * C := by simp
    _ = 4 * π ^ 2 * m * C := by ring

end Second


/-- `4 π² · 0.235 ≤ 19`: the constant of the computation. -/
theorem const_le : 4 * π ^ 2 * 0.235 ≤ (19 : ℝ) := by
  have := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

/-- **Moments of `Ξ`** (Prop 20.9(d), slot version). For independent `g_i` with the law
`gaussLaw` on a lattice of `V` times `ℝ^N`, `E ‖Ξ‖_F²` and `E (tr Ξ)²` are at most
`19 m (n+N)²`, and conditioned on an event `A` of probability at least `1/2` they are at most
`K₀ = 38 m (n+N)²`. -/
theorem moments_d (hF : Fact23c) {bY : Fin n → Vn n} (hY : LinearIndependent ℝ bY)
    {m : ℕ} {g : Fin m → Ω → Vn n × Rn N} (hg : ∀ i, Measurable (g i))
    (hind : iIndepFun g μ) (hlaw : ∀ i, μ.map (g i) = gaussLaw bY N)
    {A : Set Ω} (hA : MeasurableSet A) (hμA : 1 / 2 ≤ (μ A).toReal) :
    (∫ ω, frobSq μ g ω ∂μ ≤ 19 * m * ((n : ℝ) + N) ^ 2 ∧
      ∫ ω, trXi μ g ω ^ 2 ∂μ ≤ 19 * m * ((n : ℝ) + N) ^ 2) ∧
    ((μ A).toReal⁻¹ * ∫ ω in A, frobSq μ g ω ∂μ ≤ 38 * m * ((n : ℝ) + N) ^ 2 ∧
      (μ A).toReal⁻¹ * ∫ ω in A, trXi μ g ω ^ 2 ∂μ ≤ 38 * m * ((n : ℝ) + N) ^ 2) := by
  have hm := fun i => moment_of_law hF hY (hg i) (hlaw i)
  have hmom := fun i => (hm i).1
  have hC := fun i => (hm i).2
  obtain ⟨hfi, hf⟩ := frob_moment hg hind hmom hC
  obtain ⟨hti, ht⟩ := trace_moment hg hind hmom hC
  have hd : 0 ≤ ((n : ℝ) + N) ^ 2 := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hK : 4 * π ^ 2 * m * (0.235 * ((n : ℝ) + N) ^ 2) ≤ 19 * m * ((n : ℝ) + N) ^ 2 := by
    have := mul_le_mul_of_nonneg_right const_le (mul_nonneg hm0 hd)
    nlinarith
  have hf' : ∫ ω, frobSq μ g ω ∂μ ≤ 19 * m * ((n : ℝ) + N) ^ 2 := hf.trans hK
  have ht' : ∫ ω, trXi μ g ω ^ 2 ∂μ ≤ 19 * m * ((n : ℝ) + N) ^ 2 := ht.trans hK
  have hpos : 0 < (μ A).toReal := lt_of_lt_of_le (by norm_num) hμA
  have hinv : (μ A).toReal⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos (by norm_num)]; linarith
  have hfn : 0 ≤ ∫ ω, frobSq μ g ω ∂μ :=
    integral_nonneg fun ω => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have htn : 0 ≤ ∫ ω, trXi μ g ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hfa : ∫ ω in A, frobSq μ g ω ∂μ ≤ ∫ ω, frobSq μ g ω ∂μ :=
    setIntegral_le_integral hfi (Filter.Eventually.of_forall fun ω =>
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
  have hta : ∫ ω in A, trXi μ g ω ^ 2 ∂μ ≤ ∫ ω, trXi μ g ω ^ 2 ∂μ :=
    setIntegral_le_integral hti (Filter.Eventually.of_forall fun ω => sq_nonneg _)
  have hfa0 : 0 ≤ ∫ ω in A, frobSq μ g ω ∂μ :=
    setIntegral_nonneg hA fun ω _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hta0 : 0 ≤ ∫ ω in A, trXi μ g ω ^ 2 ∂μ := setIntegral_nonneg hA fun ω _ => sq_nonneg _
  refine ⟨⟨hf', ht'⟩, ⟨?_, ?_⟩⟩
  · calc (μ A).toReal⁻¹ * ∫ ω in A, frobSq μ g ω ∂μ ≤ 2 * ∫ ω in A, frobSq μ g ω ∂μ :=
          mul_le_mul_of_nonneg_right hinv hfa0
      _ ≤ 2 * (19 * m * ((n : ℝ) + N) ^ 2) := by linarith
      _ = 38 * m * ((n : ℝ) + N) ^ 2 := by ring
  · calc (μ A).toReal⁻¹ * ∫ ω in A, trXi μ g ω ^ 2 ∂μ ≤ 2 * ∫ ω in A, trXi μ g ω ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right hinv hta0
      _ ≤ 2 * (19 * m * ((n : ℝ) + N) ^ 2) := by linarith
      _ = 38 * m * ((n : ℝ) + N) ^ 2 := by ring

end U11H3
