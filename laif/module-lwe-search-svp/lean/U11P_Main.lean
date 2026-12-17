import U11P_Alg
import U11L2_World

/-!
# Theorem 7 for periodized Gaussian noise
-/

open Real MlweC MlweE MlweH MlweI

namespace U11P

/-- At multiplier one the coordinate embedding is the canonical change of modulus. -/
lemma embed_one_bijective (q : ℕ) : Function.Bijective (U11T7.embed q 1) := by
  have he : ⇑(U11T7.embed q 1) = ⇑(ZMod.ringEquivCongr (Nat.mul_one q).symm) := by
    funext x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [U11T7.embed_cast, ZMod.ringEquivCongr_intCast, Nat.cast_one]
    exact mul_one (z : ZMod (q * 1))
  rw [he]
  exact (ZMod.ringEquivCongr (Nat.mul_one q).symm).bijective

/-- At multiplier one the uniform translate of the product law is exactly uniform. -/
lemma Pnu_one (c q : ℕ) (α : ℝ) :
    Pnu (algP 1 one_pos c q).ι ((algP 1 one_pos c q).ν α) =
      fun _ => (Fintype.card (algP 1 one_pos c q).T : ℝ)⁻¹ := by
  have hι : Function.Bijective (algP 1 one_pos c q).ι :=
    (embed_one_bijective (pr q)).comp_left (α := Ufam c)
  exact U11L2.Pnu_uniform _ hι _ ((algP 1 one_pos c q).hν1 α)

/-- The smoothing hypothesis holds at multiplier one for every output predicate. -/
theorem smooth_one (OutW : ℕ → ℕ → ℝ → ℝ → Prop) : Smooth8 (dataP 1 one_pos OutW) := by
  intro c N k m q α δ _ _ _ _ _ hm _ _ hδ _ _
  show tv (Pnu (algP 1 one_pos c q).ι ((algP 1 one_pos c q).ν α))
    (fun _ => (Fintype.card (algP 1 one_pos c q).T : ℝ)⁻¹) ≤ _
  rw [Pnu_one]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [tv, sub_self, abs_zero, Finset.sum_const_zero, zero_div]
  positivity

/-- Theorem 7 for the periodized product law under the world hypotheses and the
single sample smoothing bound of Lemma 8. -/
theorem theorem7_periodized (Lr : ℕ) (hL : 0 < Lr) (OutW : ℕ → ℕ → ℝ → ℝ → Prop)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce)
    (hW : (dataP Lr hL OutW).toW.WorldOK) (hP : (dataP Lr hL OutW).toW.PinskerAll)
    (hK : (dataP Lr hL OutW).toW.GaussKL) (hm : (dataP Lr hL OutW).toW.OutMonoW)
    (hI : (dataP Lr hL OutW).toW.InitOut) (h22 : (dataP Lr hL OutW).toW.Prop22 Ce)
    (hS : Smooth8 (dataP Lr hL OutW)) :

    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ ∀ C : ℝ, 2 * C₆ ≤ C →
      ∀ (c N d k m q : ℕ), 3 ≤ c → N = Nat.totient c → 1 ≤ d → d ≤ k → 1 ≤ m → q.Prime →
        Nat.ModEq c q 1 → ∀ (α δ ε κ ℓ : ℝ), 0 < α → α < 1 → 0 < δ → δ ≤ 1 → 1 ≤ ℓ →
        ε = ((N * d : ℕ) * (MlweD.M8 m N k q δ : ℕ) * log (2 / α)) ^ (-C) →
        κ = sqrt (log (1 / ε) + log ℓ) →
        C * sqrt (N * d : ℕ) * κ * (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤ α * q →
        (dataP Lr hL OutW).toW.Dist c k q α m δ →
        OutW c d ε (C * (N * d : ℕ) * κ / α * (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^
          ((1 : ℝ) / 4)) ∧
        (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤
          4 * N * (m * k * q * log (16 * N * k * q)) ^ ((1 : ℝ) / 4) / sqrt δ :=
  MlweI.theorem7_model (dataP Lr hL OutW) hC1 hCe hW hP hK hm hI h22 hS

/-- At multiplier one with `Ce = 1`, nonnegative factors give
`WorldOK`, `OutMonoW`, `InitOut`, `Prop22` and `Smooth8`. The two divergence
hypotheses `PinskerAll` and `GaussKL` are separate. -/
theorem theorem7_periodized_nonvacuous :
    let X := dataP 1 one_pos (fun _ _ _ f => 0 ≤ f)
    X.toW.WorldOK ∧ X.toW.OutMonoW ∧ X.toW.InitOut ∧ X.toW.Prop22 1 ∧ Smooth8 X := by
  let X := dataP 1 one_pos (fun _ _ _ f => 0 ≤ f)
  refine ⟨?_, ?_, ?_, ?_, smooth_one _⟩
  · intro c P _
    exact ⟨toW_DS_isLaw X c P.k P.q P.m (sphPar P).α, toW_DS_isLaw X c P.k P.q P.m P.α,
      toW_DS_pos X c P.k P.q P.m P.α, one_pos⟩
  · intro c d ε₁ ε₂ f₁ f₂ _ hf h
    exact le_trans h hf
  · intro c d ε
    exact ⟨1, one_pos, zero_le_one⟩
  · intro c P _ s _ _ _ r sw _ hsw _ _
    exact (one_div_pos.mpr hsw).le

/-- Without positive advantage, the parameters `c = 3`, `q = 7`, `d = k = m = 1`,
`α = 1/2`, `ℓ = 1`, `δ = ε = κ = 0` satisfy the rate condition for every positive
`C`. The constant zero test attains the advantage and the numerical conclusion fails. -/
theorem theorem7_fails_at_zero_advantage (C : ℝ) (hC : 0 < C)
    (OutW : ℕ → ℕ → ℝ → ℝ → Prop) :
    (2 : ℕ) = Nat.totient 3 ∧ Nat.Prime 7 ∧ Nat.ModEq 3 7 1 ∧
    (0 : ℝ) = ((2 * 1 : ℕ) * (MlweD.M8 1 2 1 7 0 : ℕ) * log (2 / (1 / 2))) ^ (-C) ∧
    (0 : ℝ) = sqrt (log (1 / 0) + log 1) ∧
    C * sqrt (2 * 1 : ℕ) * 0 * (((MlweD.M8 1 2 1 7 0 : ℕ) + 1) * (2 : ℕ)) ^
      ((1 : ℝ) / 4) ≤ (1 / 2) * 7 ∧
    (dataP 1 one_pos OutW).toW.Dist 3 1 7 (1 / 2) 1 0 ∧
    ¬ ((((MlweD.M8 1 2 1 7 0 : ℕ) + 1) * (2 : ℕ)) ^ ((1 : ℝ) / 4) ≤
      4 * (2 : ℝ) * (1 * 1 * 7 * log (16 * 2 * 1 * 7)) ^ ((1 : ℝ) / 4) / sqrt 0) := by
  have hM : MlweD.M8 1 2 1 7 0 = 0 := by simp [MlweD.M8, MlweD.T8]
  refine ⟨?_, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.totient_prime Nat.prime_three]
  · simp [hM, Real.zero_rpow (neg_ne_zero.mpr hC.ne')]
  · simp
  · norm_num
  · exact ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, trivial, abs_nonneg _⟩
  · rw [Real.sqrt_zero, div_zero, not_le]
    positivity

end U11P
