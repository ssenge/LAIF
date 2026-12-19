import U12A10_Decode
import U12A10_Final
import U12A10_NonVac

/-!
# Explicit one-query decoder for cyclotomic module lattices

Collects the main definitions and theorems of `U12A10`:

* `explicitDec`, `decoder_clauses_of_decode1`, `cor112_A6_of_A1`, `l105Img_of_A1`
  (`U12A10_Decode`): explicit one-query decoder on `Λ_A^ω` over `R = 𝓞 K` from `U12A6.decode1`
  and verification of `U12A8.DecoderClauses` from `U12A6.decode1_correct`.
* `theorem10a_explicit`, `theorem10c_explicit`, `thm1011Args_explicit_p`, `theorem18_explicit`
  (`U12A10_Final`): Theorems 10(a), 10(c), and 18 stated directly for `explicitDec`.
* `explicitDec_c3_q5_nonvac`, `theorem10a_explicit_nonvac`, `theorem10c_explicit_nonvac`,
  `theorem18_explicit_nonvac`, `failing_noncanon_chain`, `failing_noncanon_decode1`
  (`U12A10_NonVac`): concrete non-vacuity instances and failing cases when the canonical
  filtration hypothesis is omitted.
-/

namespace U12A10

end U12A10
