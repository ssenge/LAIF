import Mathlib
import U11N19_Def
import U11AD_Lattice

/-!
# Operator norm of `J_μ`, smoothness monotonicity, and `SmoothSubStmt`

Proves the operator-norm bound `‖S.E.Jμ μ‖ ≤ √2` on the slot segment `μ ∈ [0, hh N]` for every
`S : U11N19.SolverExp n N` from `S.slotData`, `S.hslotData_ip`, and `S.hslotData_m_le`, together with monotonicity of
`U11H2.SmoothAt` in the scale parameter, the dual-mass criterion (Lemma 3.2(e)), and reductions of
`U11N19.SmoothSubStmt` to smoothness of `S.X_smooth` at the lower sampler width `S.σ_lo / 2` or
to a basis bound via Lemma 3.2(c) and Fact 2.3(e).

## Assuming

* `U11N12.Fact23e`: Fact 2.3(e) discrete Gaussian sampling above the orthogonalized basis
  threshold;
* `Lemma32c`: Lemma 3.2(c) together with Fact 2.3(d)(iii), giving `s`-smoothness of a lattice
  with basis `b` when `√(ln(2.001 / ε) / π) * ‖b̃_i‖ ≤ s`.
-/

noncomputable section

open Finset Classical MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace U11N22

/-! ## Classical named hypothesis: Lemma 3.2(c) with Fact 2.3(d)(iii) -/

/-- Lemma 3.2(c) combined with Fact 2.3(d)(iii) of [1]: "A lattice with a basis B is s-smooth if
s ≥ η_ε(ℤ) ‖B̃‖", where "η_ε(ℤ) ≤ √(ln(2.001 / ε) / π) for 0 < ε ≤ 1/12". -/
def Lemma32c : Prop :=
  ∀ {n r : ℕ} (b : Fin r → U11G.VS n) (_hb : LinearIndependent ℝ b) {ε s B1 : ℝ},
    0 < ε → ε ≤ 1 / 12 → 0 ≤ B1 →
    (∀ i : Fin r, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ B1) →
    Real.sqrt (Real.log (2.001 / ε) / Real.pi) * B1 ≤ s →
    U11H2.SmoothAt ε s (Submodule.span ℤ (Set.range b))

/-! ## Unconditional operator-norm bound `‖S.E.Jμ μ‖ ≤ √2` -/

/-- When every squared slot norm `D.m j` of `D : U11H3.SlotData n N` is at most `1`, the adjoint
map `D.T` is non-expansive: `‖D.T t‖ ≤ ‖t‖`. -/
theorem slotData_T_norm_le {n N : ℕ} (D : U11H3.SlotData n N)
    (hm : ∀ j : Fin N, D.m j ≤ 1) (t : U11H3.Rn N) :
    ‖D.T t‖ ≤ ‖t‖ := by
  have hsq : ‖D.T t‖ ^ 2 ≤ ‖t‖ ^ 2 := by
    have h1 : ‖D.T t‖ ^ 2 = ∑ j : Fin N, D.m j * t j ^ 2 := by
      have h0 := D.hadj (D.T t) t
      rw [real_inner_self_eq_norm_sq] at h0
      rw [← h0, EuclideanSpace.inner_eq_star_dotProduct]
      simp [D.hslot, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, U11H3.norm_sq_Rn]
    refine Finset.sum_le_sum fun j _ => ?_
    have htj : 0 ≤ t j ^ 2 := sq_nonneg (t j)
    nlinarith [hm j]
  exact le_of_sq_le_sq hsq (norm_nonneg t)

/-- When every squared slot norm `D.m j` of `D : U11H3.SlotData n N` is at most `1`, the slot
inner-product map `D.ip` is non-expansive: `‖D.ip w‖ ≤ ‖w‖`. -/
theorem slotData_ip_norm_le {n N : ℕ} (D : U11H3.SlotData n N)
    (hm : ∀ j : Fin N, D.m j ≤ 1) (w : U11H3.Vn n) :
    ‖D.ip w‖ ≤ ‖w‖ := by
  have hsq : ‖D.ip w‖ ^ 2 ≤ ‖w‖ * ‖D.ip w‖ := by
    calc ‖D.ip w‖ ^ 2 = inner ℝ (D.ip w) (D.ip w) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ w (D.T (D.ip w)) := D.hadj w (D.ip w)
      _ ≤ |inner ℝ w (D.T (D.ip w))| := le_abs_self _
      _ ≤ ‖w‖ * ‖D.T (D.ip w)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * ‖D.ip w‖ :=
          mul_le_mul_of_nonneg_left (slotData_T_norm_le D hm (D.ip w)) (norm_nonneg w)
  by_cases h0 : ‖D.ip w‖ = 0
  · rw [h0]; exact norm_nonneg w
  · have hpos : 0 < ‖D.ip w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Operator-norm bound on `S.E.Jμ μ` for every `S : U11N19.SolverExp n N` and every `μ` in the
slot segment `[0, hh N]`: `‖S.E.Jμ μ‖ ≤ √2`. -/
theorem Jμ_norm_le_sqrt_two {n N : ℕ} (S : U11N19.SolverExp n N) (μ : ℝ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) (U11G.hh N)) :
    ‖S.E.Jμ μ‖ ≤ Real.sqrt 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun w => ?_
  have hip : ‖S.E.ipm (S.E.ubar μ) w‖ ≤ ‖w‖ := by
    rw [← S.hslotData_ip μ hμ w]
    exact slotData_ip_norm_le (S.slotData μ) (S.hslotData_m_le μ hμ) w
  have hsq : ‖S.E.Jμ μ w‖ ^ 2 ≤ (Real.sqrt 2 * ‖w‖) ^ 2 := by
    have hJ : ‖S.E.Jμ μ w‖ ^ 2 = ‖w‖ ^ 2 + ‖S.E.ipm (S.E.ubar μ) w‖ ^ 2 := by
      change ‖U11M6.toES n N (w, -(S.E.ipm (S.E.ubar μ) w))‖ ^ 2 = _
      rw [U11M6.norm_toES_sq, norm_neg]
    rw [hJ, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hhip : ‖S.E.ipm (S.E.ubar μ) w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hip 2
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg w))

/-- Restriction of `Jμ_norm_le_sqrt_two` to the slot segment `[0, hh N]`. -/
theorem Jμ_norm_le_on_Icc {n N : ℕ} (S : U11N19.SolverExp n N) :
    ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N), ‖S.E.Jμ μ‖ ≤ Real.sqrt 2 :=
  fun μ hμ => Jμ_norm_le_sqrt_two S μ hμ

/-! ## Monotonicity and dual-mass criterion for `U11H2.SmoothAt` -/

/-- Scale monotonicity of `U11H2.SmoothAt`: if `L` is `s₁`-smooth with `0 < s₁ ≤ s₂`, then `L` is
`s₂`-smooth at the same level `ε`. -/
theorem smoothAt_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε s₁ s₂ : ℝ} {L : Submodule ℤ E}
    (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) (hsm : U11H2.SmoothAt ε s₁ L) :
    U11H2.SmoothAt ε s₂ L := by
  intro W hW
  refine le_trans ?_ (hsm W hW)
  unfold U11H2.rho
  refine ENNReal.tsum_le_tsum fun y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs
  have hdiv₁ : -π * ‖(y : E)‖ ^ 2 / (1 / s₁) ^ 2 = -π * ‖(y : E)‖ ^ 2 * s₁ ^ 2 := by
    field_simp [hs₁.ne']
  have hdiv₂ : -π * ‖(y : E)‖ ^ 2 / (1 / s₂) ^ 2 = -π * ‖(y : E)‖ ^ 2 * s₂ ^ 2 := by
    field_simp [hs₂.ne']
  rw [hdiv₁, hdiv₂]
  have hsq : s₁ ^ 2 ≤ s₂ ^ 2 := by nlinarith
  have hnn : 0 ≤ π * ‖(y : E)‖ ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg _)
  nlinarith

/-- Dual-mass criterion for `U11H2.SmoothAt` (first part of Lemma 3.2(e) of [1]): if
`ρ_{1/s}(L^*) ≤ 1 + ε` with `0 ≤ ε`, then `L` is `s`-smooth at level `ε`. -/
theorem smoothAt_of_dual_mass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε s : ℝ} {L : Submodule ℤ E} (hε : 0 ≤ ε)
    (hrho : U11H2.rho (1 / s) (U11H2.dualIn L) ≤ ENNReal.ofReal (1 + ε)) :
    U11H2.SmoothAt ε s L := by
  intro W hW
  by_cases hbot : W = ⊥
  · subst hbot
    have hrk : U11H2.rk (⊥ : Submodule ℤ E) = 0 := by unfold U11H2.rk; simp
    rw [hrk, pow_zero, ENNReal.ofReal_one]
    unfold U11H2.rho
    have h0 : (0 : E) ∈ ((⊥ : Submodule ℤ E) : Set E) := Submodule.zero_mem _
    rw [tsum_eq_single (⟨0, h0⟩ : {y : E // y ∈ ((⊥ : Submodule ℤ E) : Set E)})]
    · simp
    · intro y hy
      exact absurd (Subtype.ext ((Submodule.mem_bot ℤ).1 y.2)) hy
  · obtain ⟨x, hxW, hx0⟩ : ∃ x ∈ W, x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hbot (eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℤ).2 (h x hx))
    have hrk_pos : 1 ≤ U11H2.rk W := by
      have hle : Submodule.span ℝ ({x} : Set E) ≤ Submodule.span ℝ (W : Set E) :=
        Submodule.span_mono (Set.singleton_subset_iff.2 hxW)
      calc 1 = Module.finrank ℝ (Submodule.span ℝ ({x} : Set E)) :=
            (finrank_span_singleton (K := ℝ) hx0).symm
        _ ≤ U11H2.rk W := Submodule.finrank_mono hle
    have hsub : U11H2.rho (1 / s) (W : Set E) ≤ U11H2.rho (1 / s) (U11H2.dualIn L) := by
      unfold U11H2.rho
      let f : {y : E // y ∈ (W : Set E)} → {y : E // y ∈ U11H2.dualIn L} :=
        fun y => ⟨y.1, hW y.2⟩
      have hf : Function.Injective f := fun a b hab => by
        have h := congrArg Subtype.val hab
        exact Subtype.ext h
      exact ENNReal.tsum_comp_le_tsum_of_injective hf
        (fun y : {y : E // y ∈ U11H2.dualIn L} =>
          ENNReal.ofReal (Real.exp (-π * ‖(y : E)‖ ^ 2 / (1 / s) ^ 2)))
    have hpow : 1 + ε ≤ (1 + ε) ^ U11H2.rk W := by
      calc 1 + ε = (1 + ε) ^ 1 := (pow_one _).symm
        _ ≤ (1 + ε) ^ U11H2.rk W := pow_le_pow_right₀ (by linarith) hrk_pos
    exact (hsub.trans hrho).trans (ENNReal.ofReal_le_ofReal hpow)

/-- Basis form of Lemma 3.2(e): if `U11H3.Smooth ε b s` holds with `0 ≤ ε`, then
`U11H2.SmoothAt ε s (U11AD.latOf b)` holds. -/
theorem smoothAt_of_h3_smooth {ι : Type} [Fintype ι] {r : ℕ}
    (b : Fin r → U11H3.EuI ι) {ε s : ℝ} (hε : 0 ≤ ε)
    (hsm : U11H3.Smooth ε b s) :
    U11H2.SmoothAt ε s (U11AD.latOf b) := by
  refine smoothAt_of_dual_mass hε ?_
  rw [U11AD.dualIn_eq_dualSet, U11AD.rho_dual_eq]
  calc 1 + U11H3.dualMass b s ≤ 1 + ENNReal.ofReal ε := add_le_add le_rfl hsm
    _ = ENNReal.ofReal (1 + ε) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hε]

/-! ## Named hypotheses for `SmoothSubStmt` and reductions -/

/-- Sample-count alignment between a solver experiment `S` and an external sample count `m_exp`. -/
def SampleCountEq {n N : ℕ} (S : U11N19.SolverExp n N) (m_exp : ℕ) : Prop :=
  S.E.m = m_exp

/-- Smoothness of the filtration sublattice `S.X_smooth` at half the lower width `S.σ_lo / 2` of
the sampler window of `S`. -/
def SmoothWindowAt {n N : ℕ} (S : U11N19.SolverExp n N) (ε_smooth : ℝ) : Prop :=
  U11H2.SmoothAt ε_smooth (S.σ_lo / 2) S.X_smooth

/-- Proves `U11N19.SmoothSubStmt S m_exp ε_smooth` from `SampleCountEq S m_exp` and
`SmoothWindowAt S ε_smooth`: `‖S.E.Jμ μ‖ ≤ √2` is discharged unconditionally via
`Jμ_norm_le_on_Icc`, and `(S.E.σ0 / 2)`-smoothness of `S.X_smooth` follows from `S.hσ_lo`,
`S.hσ_range.1`, and `smoothAt_mono`. -/
theorem smoothSubStmt_of_smoothWindow {n N : ℕ} (S : U11N19.SolverExp n N)
    {m_exp : ℕ} {ε_smooth : ℝ}
    (hm : SampleCountEq S m_exp) (hsw : SmoothWindowAt S ε_smooth) :
    U11N19.SmoothSubStmt S m_exp ε_smooth := by
  refine ⟨hm, Jμ_norm_le_on_Icc S, S.X_smooth, S.hX_smooth_le, S.hspanX_eq, ?_⟩
  exact smoothAt_mono (half_pos S.hσ_lo) (by linarith [S.hσ_range.1]) hsw

/-- Orthogonalized-basis smoothness data for `S.X_smooth` at the lower sampler width `S.σ_lo / 2`:
`S.X_smooth` has a linearly independent basis `b` with orthogonalized norms bounded by `B1` and
`√(ln(2.001 / ε_smooth) / π) * B1 ≤ S.σ_lo / 2`. -/
def BasisSmoothWindow {n N : ℕ} (S : U11N19.SolverExp n N) (ε_smooth B1 : ℝ) : Prop :=
  0 ≤ B1 ∧
  ∃ (r : ℕ) (b : Fin r → U11G.VS n),
    LinearIndependent ℝ b ∧
    S.X_smooth = Submodule.span ℤ (Set.range b) ∧
    (∀ i : Fin r, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ B1) ∧
    Real.sqrt (Real.log (2.001 / ε_smooth) / Real.pi) * B1 ≤ S.σ_lo / 2

/-- Derives `SmoothWindowAt S ε_smooth` and `U11N19.SmoothSubStmt S m_exp ε_smooth` from
`Lemma32c`, `SampleCountEq S m_exp`, and `BasisSmoothWindow S ε_smooth B1`. -/
theorem smoothSubStmt_of_basis {n N : ℕ} (h32c : Lemma32c)
    (S : U11N19.SolverExp n N) {m_exp : ℕ} {ε_smooth B1 : ℝ}
    (hε0 : 0 < ε_smooth) (hε12 : ε_smooth ≤ 1 / 12)
    (hm : SampleCountEq S m_exp) (hb : BasisSmoothWindow S ε_smooth B1) :
    SmoothWindowAt S ε_smooth ∧ U11N19.SmoothSubStmt S m_exp ε_smooth := by
  obtain ⟨hB1, r, b, hli, hXeq, hgs, hth⟩ := hb
  have hsw : SmoothWindowAt S ε_smooth := by
    unfold SmoothWindowAt
    rw [hXeq]
    exact h32c b hli hε0 hε12 hB1 hgs hth
  exact ⟨hsw, smoothSubStmt_of_smoothWindow S hm hsw⟩

/-- Combines `U11N12.Fact23e` (existence of an accurate discrete Gaussian sampler above the
orthogonalized basis threshold for a module lattice `X`) with `Lemma32c` and `BasisSmoothWindow`
to produce both an accurate sampler `U11M3.Accurate X samp` on `[lo, S.σ_hi]` and
`U11N19.SmoothSubStmt S m_exp ε_smooth`. -/
theorem accurate_and_smoothSub_of_fact23e
    (h23e : U11N12.Fact23e) (h32c : Lemma32c)
    {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    {n N : ℕ} (S : U11N19.SolverExp n N)
    {m_exp : ℕ} {ε_smooth B1 B_mod : ℝ}
    (hε0 : 0 < ε_smooth) (hε12 : ε_smooth ≤ 1 / 12)
    (hgs_mod : ∀ i : Fin X.r, ‖InnerProductSpace.gramSchmidt ℝ X.b i‖ ≤ B_mod)
    (hm : SampleCountEq S m_exp) (hb : BasisSmoothWindow S ε_smooth B1) :
    (∃ samp : U11M3.Sampler X, ∀ (N_calls : ℕ),
      U11M3.Accurate X samp
        (B_mod * Real.sqrt (Real.log (2 * (X.r : ℝ) + 4) / Real.pi) / (P.q : ℝ))
        S.σ_hi N_calls) ∧
    U11N19.SmoothSubStmt S m_exp ε_smooth := by
  obtain ⟨samp, hsamp⟩ := h23e P X B_mod hgs_mod
  exact ⟨⟨samp, fun N_calls => hsamp S.σ_hi N_calls⟩,
    (smoothSubStmt_of_basis h32c S hε0 hε12 hm hb).2⟩

end U11N22

end
