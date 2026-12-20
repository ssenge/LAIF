import Mathlib
import U04M2_Main
import MultiFactorFix1

namespace U04M2

open MultiFactor

/-- The short-basis statement of [1], now conditional only on the cited Lemmas 3.7, 3.8, 3.16
and 3.17, since Lemma 3.4 is proved in `lemma34_proved`. -/
theorem shortBasisDep_of_cited34 (h37 : Lemma37) (h38 : Lemma38) (h316 : Lemma316)
    (h317 : Lemma317) : ShortBasisFromMomentsDep :=
  shortBasisDep_of_cited lemma34_proved h37 h38 h316 h317

end U04M2
