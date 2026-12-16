import Mathlib
import MlweJ
import U11C6_Torus
/-!
# Corollary 6 for module lattices over cyclotomic number fields

The solver world is built from the cyclotomic data: residue field `ZMod q`, slot group `(ZMod c)ˣ`,
torus and discrete Gaussian noise in canonical coordinates (`algNF`), with the output predicate
given by the smoothing parameter of an actual lattice (`MlweJ.LatData`).  Corollary 6 holds in this
world with only the cited hypotheses: Pinsker's inequality, the Gaussian divergence bound for the
noise law, and the one-round step of [1, Proposition 22.2].  The world laws are proved, as are the
monotonicity of the smoothing parameter and the existence of an initial output.
-/
open Real MlweC MlweE MlweH MlweI MlweJ

namespace U11C6

/-- The solver world of the cyclotomic data with the lattice output predicate. -/
noncomputable def worldNF (D : LatData) : SWorld := (dataNF D.OutW).toW

/-- The laws of the world are probability laws with positive search density. -/
theorem worldNF_ok (D : LatData) : (worldNF D).WorldOK := by
  intro c P _
  exact ⟨toW_DS_isLaw (dataNF D.OutW) c P.k P.q P.m _, toW_DS_isLaw (dataNF D.OutW) c P.k P.q P.m _,
    toW_DS_pos (dataNF D.OutW) c P.k P.q P.m _, one_pos⟩

/-- **Corollary 6** (spherical noise, conductor `c`) for module lattices over `Z[ζ_c]`: with the
constant `C₆`, a `δ`-solver for search Module-LWE (secret and noise in the slots of the canonical
embedding modulo `q`, Gaussian noise law `nuNF`) yields `d` independent vectors of the lattice of
norm at most `(C₆ n κ/α)(m₁ N)^{1/4} δ^{-1/2}` times the smoothing parameter `η_ε`, for
`ε = (δ/(n m ln(2/α)))^{C₆}` and `κ = (ln(1/ε) + ln ℓ)^{1/2}`, when
`α q ≥ C₆ n^{1/2} κ (m₁ N)^{1/4} δ^{-1/2}` and `m₁ = m + ln(2/δ)`.  The cited hypotheses are
Pinsker's inequality, the Gaussian divergence bound `GaussKL` for the noise law and the one-round
step `Prop22` of [1, Proposition 22.2]. -/
theorem cor6_number_field (D : LatData) {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce)
    (hP : (worldNF D).PinskerAll) (hK : (worldNF D).GaussKL) (h22 : (worldNF D).Prop22 Ce) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ MlweD.Cor6Spec (worldNF D).iface C₆ :=
  cor6Spec_lattice D (dataNF D.OutW).toW hC1 hCe (worldNF_ok D) hP hK h22

end U11C6
