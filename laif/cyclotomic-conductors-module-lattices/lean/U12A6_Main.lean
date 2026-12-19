import U12A6_Hyp
import U12A6_Emb
import U12A6_Dec
import U12A6_Cor
import U12A6_Glue4
import U12A6_NonVac

/-!
# One-query decoder over `ℤ[ζ_c]` (`J = 1`) and conductor `4 ∣ c` decoding

Summary module collecting the definitions and main theorems of `U12A6`:
* `embLat`, `zProj`, `ringLat`, `nd_ringLat_top`, `embMod`: embedding lattice over `R = 𝓞 K`,
  scaled quotient lattice `P = R` with `nd P = w ν_c`, and module-lattice structure of rank
  `k + 1` ([1, Definition 11.9, Lemma 11.10]).
* `DecOut`, `decode1`: explicit one-query decoder for `J = 1`, `h = 0` ([1, Construction 11.13]).
* `lemma115_zeta_stable`, `prop118_ineq`, `decode1_correct`, `decoderSpec_form`: module-lattice
  consequences ([1, Lemma 11.5, Proposition 11.8 (11.3), Theorem 11.14] for `J = 1`) proved over
  `R = ℤ[ζ_c]` from the Euclidean-lattice filtration hypotheses `Cor112a/b/c/p` and
  `L105Img/Idx/Add`.
* `Thm1114aSpec`, `decode4`, `decode_4dvd`, `decode_4dvd_J1`: decoding for conductors
  `c = 2^a * m'` (`2 ≤ a`, `m'` odd) via `CycA.lemma1` and [1, Theorem 11.14 (a)] on ring degree
  `2^(a - 1)`.
* `decode1_nonvac`, `decode1_fail_radius`, `decode1_fail_irrational`, `decode4_nonvac`,
  `decode4_fail_radius`: concrete non-vacuity instances and failing cases.
-/

namespace U12A6

end U12A6
