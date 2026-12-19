import Mathlib
import U12A4_Row
import U12A4_Expect
import U12A4_Window
import U12A4_NonVac

/-!
# Main statements

The main statements about a uniform matrix over `R / qR`:

* `axI_dvd`: the ideal `a_x = (x_1, ..., x_d) + qR` divides `qR` and contains it;
* `prob_row`: the probability that `A x ≡ y` modulo `q` is `(Nm(a_x) / q^n)^m` if every `y_j ∈ a_x`,
  and `0` otherwise;
* `expect_le`: the expected Gaussian mass of the pairs `(x, y)` with `A x ≡ y` modulo `q` is at most
  a sum over the divisors `a` of `qR`;
* `As_uniform`: the image of a uniform matrix under `A ↦ A s` is uniform on `(a_s / qR)^m`;
* `window_uniform`: the coefficients of `A s` on a window in one half of the positions are uniform
  on `F_q` and independent, when `q` is prime and `Nm(a_s) ≤ q^{n/2}`.
-/

namespace U12A4

alias main_axI_dvd := axI_dvd
alias main_prob_row := prob_row
alias main_expect_le := expect_le
alias main_As_uniform := As_uniform
alias main_window_uniform := window_uniform

end U12A4
