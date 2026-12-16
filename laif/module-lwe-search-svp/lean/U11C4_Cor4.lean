import Mathlib
import U11C4_Lattice
/-! Corollary 4 (spherical noise) for the lattices `ℤ^d`, with the concrete output predicate.

`Cor6Spec` states the reduction from a spherical-noise solver (Corollaries 4 and 6): for
`δ`-solvers for `MLWE_{k,m,q,α}` with `α q ≥ C n^{1/2} κ (m₁N)^{1/4} δ^{-1/2}`, `m₁ = m + ln(2/δ)`,
independent lattice vectors within the factor `(C n κ/α)(m₁N)^{1/4} δ^{-1/2}` of the smoothing
parameter `η_ε` exist, `ε = (δ/(n m ln(2/α)))^C`.  Here the output predicate is the concrete
`OutL` of the lattice `ℤ^d` (independent vectors of `ℤ^d` of norm at most `f η_ε(ℤ^d)`), and the
one-round statement is the restricted `Prop22Fl`, which is proved in `U11C4_Lattice`.  What remains
cited: the well-formedness of the laws, Pinsker's inequality and the Gaussian divergence formula.

* `cor4_lattice`      `Cor6Spec` for the lattice world, from `WorldOK`, `PinskerAll`, `GaussKL`.
* `cor4_pow_two`      the case of Corollary 4: conductor `2^{a+1}`, `N = 2^a`.
* `cor4_content`      non-vacuity: the hypotheses hold in a world with solvers, and the
                      conclusion is a nontrivial statement about `ℤ^d`. -/
open Real MlweC MlweE MlweH MlweJ

namespace U11C4

/-- **Corollary 4 (and 6) in the concrete lattice world**: with `C₁ = 1`, `C_e = 10` the one-round
step is proved, monotonicity of `η_ε` and the initial output are proved from the definition of
the smoothing parameter, and only `WorldOK`, `PinskerAll`, `GaussKL` are assumed. -/
theorem cor4_lattice (W : SWorld) (hW : (D0.world W).WorldOK) (hP : (D0.world W).PinskerAll)
    (hK : (D0.world W).GaussKL) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ MlweD.Cor6Spec (D0.world W).iface C₆ :=
  cor6Spec_worldFl one_pos (by norm_num : (0 : ℝ) < 10) hW hP hK (outMono D0 W) (initOut' D0 W)
    (prop22Fl_lattice W)

/-- The case of Corollary 4: conductor `2·2^a`, `N = 2^a` (the ring `ℤ[x]/(x^N+1)`). -/
theorem cor4_pow_two (W : SWorld) (hW : (D0.world W).WorldOK) (hP : (D0.world W).PinskerAll)
    (hK : (D0.world W).GaussKL) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ ∀ (a d k m q : ℕ) (α δ ε κ ℓ : ℝ), 1 ≤ a → 1 ≤ d → d ≤ k → 1 ≤ m → 2 ≤ q →
      0 < α → α < 1 → 0 < δ → δ ≤ 1 → 1 ≤ ℓ →
      ε = (δ / ((2 ^ a * d : ℕ) * m * log (2 / α))) ^ C₆ → κ = sqrt (log (1 / ε) + log ℓ) →
      C₆ * sqrt (2 ^ a * d : ℕ) * κ * ((m + log (2 / δ)) * ((2 ^ a : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) / sqrt δ ≤ α * q →
      (D0.world W).Solv (2 * 2 ^ a) k q α m δ →
      OutL (lat (D0.b (2 * 2 ^ a) d)) d ε
        (C₆ * (2 ^ a * d : ℕ) * κ / α * ((m + log (2 / δ)) * ((2 ^ a : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) / sqrt δ) := by
  obtain ⟨C₆, h1, H⟩ := cor4_lattice W hW hP hK
  refine ⟨C₆, h1, ?_⟩
  intro a d k m q α δ ε κ ℓ ha hd hdk hm hq hα0 hα1 hδ0 hδ1 hℓ hε hκ hcond hs
  obtain ⟨h3, hφ⟩ := conductor_of_pow_two ha
  have := H (2 * 2 ^ a) (2 ^ a) d k m q α δ ε κ ℓ h3 hφ.symm hd hdk hm hq hα0 hα1 hδ0 hδ1 hℓ
    (by simpa using hε) hκ (by simpa using hcond) hs
  exact this

/-- **Non-vacuity.**  All hypotheses of `cor4_lattice` hold in a world with admissible solvers of
every advantage `δ ≤ 1` (so the premise `Solv` is satisfiable), and the output predicate cannot
be met with factor `0`, so the conclusion is a statement about independent vectors of `ℤ^d`. -/
theorem cor4_content :
    ∃ W : SWorld, (D0.world W).WorldOK ∧ (D0.world W).PinskerAll ∧ (D0.world W).GaussKL ∧
      (∀ c k q m α δ, δ ≤ 1 → (D0.world W).Solv c k q α m δ) ∧
      (∃ C₆ : ℝ, 1 ≤ C₆ ∧ MlweD.Cor6Spec (D0.world W).iface C₆) ∧
      (∀ d ε, 1 ≤ d → ¬ OutL (lat (D0.b 3 d)) d ε 0) := by
  refine ⟨MlweI.mkW (fun _ _ _ _ => True), MlweI.mkW_worldOK _, MlweI.mkW_pinsker _,
    MlweI.mkW_gaussKL _, fun c k q m α δ h => MlweI.mkW_solv _ c k q m α δ h, ?_, ?_⟩
  · exact cor4_lattice _ (MlweI.mkW_worldOK _) (MlweI.mkW_pinsker _) (MlweI.mkW_gaussKL _)
  · intro d ε hd
    exact outL_zero_false _ hd ε

/-- The one-round hypothesis `Prop22` of the unrestricted form is not needed: in the lattice
world it is a consequence of `Prop22Fl` only through the restricted radii, and `Prop22Fl` is
implied by `Prop22` in every world. -/
theorem prop22Fl_weaker {W : SWorld} {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce)
    (h : W.Prop22 Ce) : Prop22Fl W C1 Ce := prop22Fl_of_prop22 hC1 hCe h

/-- Without the initial output the conclusion fails: with output predicate `False` the
restricted one-round statement holds trivially, `InitOut` fails, and `Cor6Spec` fails for every
constant. -/
theorem cor4_fails_without_initOut :
    Prop22Fl (MlweI.mkW (fun _ _ _ _ => False)) 1 10 ∧
    ¬ (MlweI.mkW (fun _ _ _ _ => False)).InitOut ∧
    ∀ C₆ : ℝ, 0 ≤ C₆ → ¬ MlweD.Cor6Spec (MlweI.mkW (fun _ _ _ _ => False)).iface C₆ := by
  obtain ⟨-, -, -, -, h22, hi, hc⟩ := MlweI.cor6_fails_without_InitOut
  exact ⟨prop22Fl_of_prop22 one_pos (by norm_num) (h22 10), hi, hc⟩

end U11C4
