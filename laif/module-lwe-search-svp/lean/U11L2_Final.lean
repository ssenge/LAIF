import Mathlib
import U11L2_World
import U11L2_CRT
/-!
# Assembly: search to decision for the cyclotomic torus

Theorem 7 (search Module-LWE to decision Module-LWE with the factor `(M_1 N)^{1/4}`) in the world
`dataT p O` whose torus, map `x ↦ x / q` and Gaussian product noise come from the cyclotomic
algebra (`U11L2_Torus`), with the residue assembly of `U11L2_CRT`.  The cited hypotheses are the
world laws, Pinsker's inequality, the divergence formula, monotonicity of the output predicate,
the initial output, the one-round step, and the smoothing estimate `Smooth8` (proved at
precision `0` in `U11L2_World`).
-/
open Real MlweC MlweE MlweH MlweI MlweD

namespace U11L2

/-- **Theorem 7 in the cyclotomic torus world.** -/
theorem theorem7_torus (p : ℕ) (O : ℕ → ℕ → ℝ → ℝ → Prop) {C1 Ce : ℝ} (hC1 : 0 < C1)
    (hCe : 0 < Ce) (hW : (dataT p O).toW.WorldOK)
    (hP : (dataT p O).toW.PinskerAll) (hK : (dataT p O).toW.GaussKL)
    (hm : (dataT p O).toW.OutMonoW) (hI : (dataT p O).toW.InitOut)
    (h22 : (dataT p O).toW.Prop22 Ce) (hS : Smooth8 (dataT p O)) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ ∀ C : ℝ, 2 * C₆ ≤ C →
      ∀ (c N d k m q : ℕ), 3 ≤ c → N = Nat.totient c → 1 ≤ d → d ≤ k → 1 ≤ m → q.Prime →
        Nat.ModEq c q 1 → ∀ (α δ ε κ ℓ : ℝ), 0 < α → α < 1 → 0 < δ → δ ≤ 1 → 1 ≤ ℓ →
        ε = ((N * d : ℕ) * (M8 m N k q δ : ℕ) * log (2 / α)) ^ (-C) →
        κ = sqrt (log (1 / ε) + log ℓ) →
        C * sqrt (N * d : ℕ) * κ * (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤ α * q →
        (dataT p O).toW.Dist c k q α m δ →
        (dataT p O).toW.OutW c d ε (C * (N * d : ℕ) * κ / α * (((M8 m N k q δ : ℕ) + 1) * N) ^
          ((1 : ℝ) / 4)) ∧
        (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤
          4 * N * (m * k * q * log (16 * N * k * q)) ^ ((1 : ℝ) / 4) / sqrt δ :=
  theorem7_model (dataT p O) hC1 hCe hW hP hK hm hI h22 hS

/-- **Non-vacuity at precision `0`**: given Pinsker's inequality on finite spaces, the hypotheses
of `theorem7_torus` other than the divergence formula `GaussKL` hold together for the output predicate `0 ≤ f`, and for every rate `α ≠ 0`
and every `m ≥ 1` a distinguisher with positive advantage exists. -/
theorem torus_hyps_satisfiable (hPins : ∀ (Ω : Type) [Fintype Ω], Pinsker Ω) :
    ∃ Ce : ℝ, 0 < Ce ∧ (dataT 0 (fun _ _ _ f => 0 ≤ f)).toW.WorldOK ∧
      (dataT 0 (fun _ _ _ f => 0 ≤ f)).toW.PinskerAll ∧
      (dataT 0 (fun _ _ _ f => 0 ≤ f)).toW.OutMonoW ∧ (dataT 0 (fun _ _ _ f => 0 ≤ f)).toW.InitOut ∧
      (dataT 0 (fun _ _ _ f => 0 ≤ f)).toW.Prop22 Ce ∧ Smooth8 (dataT 0 (fun _ _ _ f => 0 ≤ f)) ∧
      ∀ (c k q m : ℕ) (α : ℝ), α ≠ 0 → 1 ≤ m →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (dataT 0 (fun _ _ _ f => 0 ≤ f)).toW.Dist c k q α m δ := by
  refine ⟨1, one_pos, ?_, fun c k q m => hPins _, ?_, ?_, ?_, ?_, ?_⟩
  · intro c P _
    exact ⟨toW_DS_isLaw (dataT 0 _) c P.k P.q P.m _, toW_DS_isLaw (dataT 0 _) c P.k P.q P.m _,
      toW_DS_pos (dataT 0 _) c P.k P.q P.m _, one_pos⟩
  · intro c d ε₁ ε₂ f₁ f₂ _ hf h
    exact le_trans h hf
  · intro c d ε
    exact ⟨1, one_pos, zero_le_one⟩
  · intro c P _ s _ _ _ r sw _ hsw _ _
    exact (one_div_pos.2 hsw).le
  · exact smooth_zero _
  · intro c k q m α hα hm
    exact dist_zero _ c k q m hα hm

end U11L2
