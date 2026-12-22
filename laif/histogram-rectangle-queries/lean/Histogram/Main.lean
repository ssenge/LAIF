import Histogram.Upper
import Histogram.Lower
import Histogram.ExactCost
import Histogram.FewCost
import Histogram.Content

/-!
# Main results and their axioms

* Corollary 2: `Histogram.cor2` (module `Upper`).
* Theorem 4: `Histogram.thm4` (module `Upper`).
* Theorem 1: `Histogram.thm1` (module `ExactCost`, program in `Exact`).
* Theorem 3: `Histogram.thm3` (module `FewCost`, program in `Few`, Lemma 3 in `Valleys`).
* Lower bound: `Histogram.lower_bound` (module `Lower`).
* Non-vacuity: `cor2_content`, `thm4_content`, `thm1_content`, `thm3_content`, `lower_content_holds`, `lower_content_wrong`.
-/

#print axioms Histogram.cor2
#print axioms Histogram.thm4
#print axioms Histogram.thm1
#print axioms Histogram.thm3
#print axioms Histogram.lower_bound
#print axioms Histogram.cor2_content
#print axioms Histogram.thm4_content
#print axioms Histogram.thm1_content
#print axioms Histogram.thm3_content
#print axioms Histogram.lower_content_holds
#print axioms Histogram.lower_content_wrong
