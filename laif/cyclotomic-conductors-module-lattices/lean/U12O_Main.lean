import Mathlib
import CycA
import U12L22_Main
import U12O_Ring
import U12O_Form
import U12O_Pairing
import U12O_Nonvac

/-!
# The overlattice pairing for power-of-two cyclotomic module lattices

Main results in namespace `U12O`:
* `constCoeffO_mul_conjO`, `constCoeffQ_mul_conjQ`, `mem_range_fR_iff_constCoeff`: unimodularity
  of `O = Z[x]/(x^N + 1)` (`c = 2^a`, `a >= 2`, `N = 2^(a-1)`) for the coefficient inner product
  `(u, v) |-> constCoeff (u * conj v)`.
* `constCoeffQ_formO`, `formO_zeta_left`, `formO_smul_left`, `formO_zeta_right`, `formO_smul_right`,
  `formO_symm`, `mem_dualLat_iff_formO_mem_range`: properties of the `O_Q`-valued sesquilinear form
  `formO a M z w = sum_{j < N} BQ M z (zeta^j w) x^j` and its integrality on `Lambda x X*`.
* `overlattice_pairing`: main theorem combining parts (1) and (2) for `Y = q^(-1)Lambda` and the
  inverse `aMapQ : Y/Lambda -> O_q^k` of the bijection `Psi` of Lemma 22(b).
* `pair_wellDefined`: part (3), invariance and secret-shift properties of the associated pair
  `(aMapQ [z], formO a M z x + e mod Z^N)`.
* `overlattice_pairing_nonvac` and `overlattice_pairing_fails_nondual`: concrete non-vacuity and
  non-dual failing case at `c = 4`, `k = 1`, `q = 3`, `Lambda = Z^2`.
-/

open Polynomial Finset U12L22

namespace U12O

noncomputable section

variable {L : CycA.EucLat} {a k : ℕ}

/-- **Overlattice pairing.**

Convention: for `c = 2^a` (`a >= 2`), `N = 2^(a-1) = phi(c)`, `O = Z[x]/(x^N + 1) = Rc (2^a)`,
and `O_q = O/qO = Rq (2^a) q`, we use the left-`O`-linear, right-conjugate-`O`-linear form
`formO a M z w = sum_{j < N} BQ M z (zeta^j w) x^j` (whose constant coefficient is `BQ M z w`,
and whose conjugate is `sum_{j < N} BQ M (zeta^j z) w x^j`). On `O_q^k` we use the `O_q`-bilinear
dot product `dotRq u v = sum_i u_i * v_i`.

Let `q >= 2`, let `b` be a `Z`-basis of `Lambda`, let `g : Fin k -> L.Lambda` satisfy
`IsCoprime (Dmat M b g).det (q : Z)`, and let `aMapQ : Y/Lambda -> O_q^k` be the inverse of `Psi`
composed with `thetaR^(-1) : q^(-1)O/O -> O_q`. Then:
1. For every `w in X* = dualLat ha M`, the map `z |-> formO a M z w mod O` descends to the
   `O`-linear map `pairingMod ha M q w : Y/Lambda -> q^(-1)O/O`, vanishing on `Lambda`.
2. For every `w in X*`, there is a unique `s in O_q^k` (namely `secretMap ha M q g w`, with
   coordinates `formO a M g_i w mod qO`) satisfying
   `pairingMod ha M q w z = thetaR (dotRq (aMapQ z) s)` for all `z in Y/Lambda`.
   Moreover, `w |-> secretMap ha M q g w` is additive on `X*`. -/
theorem overlattice_pairing (ha : 2 ≤ a) (M : CycA.ModLat L (2 ^ a) k)
    (b : Module.Basis (Fin k × Fin (Nat.totient (2 ^ a))) ℤ L.Λ)
    (q : ℕ) [NeZero q] (_hq : 2 ≤ q) (g : Fin k → L.Λ)
    (hg : IsCoprime (Dmat M b g).det (q : ℤ)) :
    -- (1) well-definedness on `Y/Lambda` (zero on `Lambda`), `O`-linearity, values in `q^(-1)O/O`
    (∀ (w : dualLat ha M),
      (∀ z : qinvSub (locQ M) q,
        pairingMod ha M q w (Submodule.Quotient.mk z) =
          Submodule.Quotient.mk (pairing0 ha M q w z)) ∧
      (∀ x : RMod M,
        pairingMod ha M q w (Submodule.Quotient.mk (locQSub M q x)) = 0) ∧
      (∀ (r : Rc (2 ^ a)) (z : QinvQuot (locQ M) q),
        pairingMod ha M q w (r • z) = r • pairingMod ha M q w z)) ∧
    -- (2) existence and uniqueness of `s(w) in O_q^k` with the congruence, and additivity in `w`
    (∀ (w : dualLat ha M),
      ∃! s : Fin k → Rq (2 ^ a) q,
        ∀ z : QinvQuot (locQ M) q,
          pairingMod ha M q w z =
            thetaR (c := 2 ^ a) q (NeZero.ne q) (dotRq (aMapQ M b q g hg z) s)) ∧
    (∀ (w : dualLat ha M) (z : QinvQuot (locQ M) q),
      pairingMod ha M q w z =
        thetaR (c := 2 ^ a) q (NeZero.ne q)
          (dotRq (aMapQ M b q g hg z) (secretMap ha M q g w))) ∧
    (∀ (w₁ w₂ : dualLat ha M),
      secretMap ha M q g (w₁ + w₂) = secretMap ha M q g w₁ + secretMap ha M q g w₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    exact ⟨fun z => pairingMod_mk ha M q w z,
      fun x => pairingMod_locQSub ha M q w x,
      fun r z => map_smul (pairingMod ha M q w) r z⟩
  · intro w
    exact ⟨secretMap ha M q g w,
      fun z => pairingMod_eq_thetaR_dotRq ha M b q g hg w z,
      fun s' hs' => secretMap_unique ha M b q g hg w s' hs'⟩
  · intro w z
    exact pairingMod_eq_thetaR_dotRq ha M b q g hg w z
  · intro w₁ w₂
    exact secretMap_add ha M q g w₁ w₂

end

end U12O
