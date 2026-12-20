import Mathlib
import U09W1_Sieve
/-! # Main results: discrete operation counts of the nested search

* `U09W1.costD_nonneg`: the discrete cost of a well-formed program is nonnegative.
* `U09W1.costD_le_exp`: for a search family with the cost bound `GroverD` (and the lower bound `GroverPos`),
  the discrete cost is at most `2^((cost exponent + eps) d)` for all large `d`.
* `U09W1.sieve_discrete`: the nested search program of an achievable strategy runs in `2^((t + eps) d)`
  operations.
* Non-vacuity: `nonvac_one_level`, `nonvac_two_level`, `sieve_discrete_instance`.
* Failing cases: `lin_exponent_fails` (search without square root), `no_lower_bound_counterexample`
  (necessity of the lower bound on searches). -/
namespace U09W1
end U09W1
