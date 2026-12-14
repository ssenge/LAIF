import Mathlib
import SmallErrorSearch.Christoffel

/-!
# Theorems 1 and 4: search with small error and the approximate degree of OR

Inputs `x ∈ {0,1}^N` are written as the sets `S` of marked items, and `ind S` is the vector `x`.

* `symQ`, `symQ_eval`, `symQ_natDegree`: symmetrization. For a polynomial `p` of total degree at most
  `D` in `N` variables, `symQ p` is a univariate polynomial of degree at most `D` with
  `C(N,k) (symQ p)(k) = ∑_{|S| = k} p(S)` for every `k`, so its value at `k` is the average of `p` over the
  inputs of weight `k`.
* `PolynomialMethod N T ε`: the amplitudes of the final state of a `T`-query algorithm are polynomials of
  degree at most `T` in the input bits, the state is a unit vector, and the failure probability is at most
  `ε` on every input with at least one marked item. This is the polynomial method, taken as a hypothesis.
* `univariate_of_polynomialMethod`: it yields a real polynomial `r` of degree at most `T + 1` with
  `r(0) = 1` and `|r(k)| ≤ √ε` for `k = 1, …, N` (multiplication by `1 - x_i`, symmetrization, the
  Cauchy-Schwarz inequality and a real part).
* `theorem1`, `theorem1_log`, `theorem1_asymp`: Theorem 1, `1/ε ≤ N (P_{T+2} - 1) < N exp((T+2)^2/(N-T-1))`,
  the form `(T+2)^2 > (N-T-1) ln(1/(Nε))`, and the explicit bound
  `(T+2)^2 ≥ N L (1 - √(L/N)) (1 - ln N / L)` with `L = ln(1/ε)`, for `ln N ≤ L ≤ N`.
* `theorem4`: Theorem 4. The least error `orError N D` of a real polynomial of degree at most `D < N`
  approximating OR on `{0,1}^N` equals `1/(1 + e^G)` with `G = ln gridMax N D`, the logarithm of the largest
  value at `0` of a polynomial of degree at most `D` bounded by `1` on `{1, …, N}`, and
  `½ ln K_D ≤ ln(1/ε_D - 1) ≤ ½ ln(N K_D)`. The lower bound uses the kernel polynomial `kerW N D`, whose
  values on the grid are the weights `wt N D k`.
* Non-vacuity: `polynomialMethod_satisfiable`, `theorem1_satisfiable`, `theorem1_asymp_satisfiable`,
  `polynomialMethod_content`, `theorem4_content`.
-/

open Finset Real
open scoped Polynomial

namespace SmallErrorSearch

/-! ## Inputs as sets of marked items -/

/-- The input vector `x ∈ {0,1}^N` with `x_i = 1` exactly for `i ∈ S`. -/
def ind {R : Type*} [Zero R] [One R] {N : ℕ} (S : Finset (Fin N)) : Fin N → R :=
  fun i => if i ∈ S then 1 else 0

lemma prod_ind {R : Type*} [CommSemiring R] {N : ℕ} (S : Finset (Fin N)) (m : Fin N →₀ ℕ) :
    ∏ i ∈ m.support, (ind S i : R) ^ m i = if m.support ⊆ S then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun i hi => by simp [ind, h hi]
  · obtain ⟨i, hi, hiS⟩ := not_subset.mp h
    refine prod_eq_zero hi ?_
    simp only [ind, if_neg hiS]
    exact zero_pow (Finsupp.mem_support_iff.mp hi)

/-- The number of `k`-sets containing a fixed set `A`. -/
lemma card_supersets {N : ℕ} (A : Finset (Fin N)) {k : ℕ} (hk : A.card ≤ k) :
    ((powersetCard k (univ : Finset (Fin N))).filter (A ⊆ ·)).card =
      (N - A.card).choose (k - A.card) := by
  rw [filter_powersetCard_subset A univ k (subset_univ A) hk, card_image_of_injOn, card_powersetCard,
    card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
  intro x hx y hy hxy
  have hx' := (mem_powersetCard.mp (mem_coe.mp hx)).1
  have hy' := (mem_powersetCard.mp (mem_coe.mp hy)).1
  have dx : Disjoint x A := disjoint_of_subset_left hx' disjoint_sdiff_self_left
  have dy : Disjoint y A := disjoint_of_subset_left hy' disjoint_sdiff_self_left
  have h : (x ∪ A) \ A = (y ∪ A) \ A := congrArg (· \ A) hxy
  rwa [union_sdiff_cancel_right dx, union_sdiff_cancel_right dy] at h

lemma sum_ind_subset {R : Type*} [Field R] [CharZero R] {N : ℕ} (A : Finset (Fin N)) (k : ℕ) :
    (∑ S ∈ powersetCard k (univ : Finset (Fin N)), (if A ⊆ S then (1 : R) else 0)) *
      (N.choose A.card : R) = (N.choose k : R) * (k.choose A.card : R) := by
  rw [sum_boole]
  by_cases hk : A.card ≤ k
  · have h := Nat.choose_mul (n := N) (k := k) hk
    rw [card_supersets A hk]
    exact_mod_cast (h.trans (mul_comm _ _)).symm
  · have h0 : (powersetCard k (univ : Finset (Fin N))).filter (fun S => A ⊆ S) = ∅ := by
      refine filter_eq_empty_iff.mpr fun S hS hAS => hk ?_
      have := card_le_card hAS
      rwa [(mem_powersetCard.mp hS).2] at this
    rw [h0, Nat.choose_eq_zero_of_lt (not_le.mp hk)]
    simp

/-! ## Symmetrization -/

/-- The symmetrization of `p`: its value at `k` is the average of `p` over the inputs with `k` marked
items. -/
noncomputable def symQ {R : Type*} [Field R] {N : ℕ} (p : MvPolynomial (Fin N) R) : R[X] :=
  ∑ m ∈ p.support, Polynomial.C (p.coeff m / ((N.choose m.support.card : R) *
    (m.support.card.factorial : R))) * descPochhammer R m.support.card

theorem symQ_eval {R : Type*} [Field R] [CharZero R] {N : ℕ} (p : MvPolynomial (Fin N) R) (k : ℕ) :
    (N.choose k : R) * (symQ p).eval (k : R) =
      ∑ S ∈ powersetCard k (univ : Finset (Fin N)), MvPolynomial.eval (ind S) p := by
  simp_rw [MvPolynomial.eval_eq, prod_ind]
  rw [sum_comm, symQ, Polynomial.eval_finsetSum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have ha : m.support.card ≤ N := by simpa using card_le_univ m.support
  have hc : (N.choose m.support.card : R) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
  have hf : (m.support.card.factorial : R) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hs := sum_ind_subset (R := R) m.support k
  rw [← mul_sum, Polynomial.eval_C_mul, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, eq_div_of_mul_eq hc hs]
  push_cast
  field_simp

theorem symQ_natDegree {R : Type*} [Field R] {N D : ℕ} {p : MvPolynomial (Fin N) R}
    (hp : p.totalDegree ≤ D) : (symQ p).natDegree ≤ D := by
  rw [symQ]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  refine le_trans ?_ ((MvPolynomial.le_totalDegree hm).trans hp)
  rw [Finsupp.sum, card_eq_sum_ones]
  exact sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

lemma symQ_eval_zero {R : Type*} [Field R] [CharZero R] {N : ℕ} (p : MvPolynomial (Fin N) R) :
    (symQ p).eval 0 = MvPolynomial.eval (ind ∅) p := by
  have h := symQ_eval p 0
  simpa [powersetCard_zero] using h

/-! ## Theorem 1 -/

/-- Polynomial method (Quantum lower bounds by polynomials, J. ACM 48 (2001), Lemma 4.1): after `T`
queries the final state is `∑_{i,w} α_{i,w}(x) |i, w⟩`, where every amplitude `α_{i,w}` is a complex
polynomial of degree at most `T` in the input bits `x_1, …, x_N`; for the phase oracle the same induction
applies, since `O_β = I + (e^{iβ} - 1) diag(x)` is affine in `x`. The state is a unit vector for every
input, and the output `i` fails when `x_i = 0`. The statement below is this conclusion for an algorithm
that fails with probability at most `ε` on every input with at least one marked item, with workspace
basis `Fin M`. -/
def PolynomialMethod (N T : ℕ) (ε : ℝ) : Prop :=
  ∃ (M : ℕ) (α : Fin N → Fin M → MvPolynomial (Fin N) ℂ),
    (∀ i w, (α i w).totalDegree ≤ T) ∧
    (∀ S : Finset (Fin N), ∑ i, ∑ w, ‖MvPolynomial.eval (ind S) (α i w)‖ ^ 2 = 1) ∧
    ∀ S : Finset (Fin N), S.Nonempty →
      ∑ i ∈ univ.filter (fun i => i ∉ S), ∑ w, ‖MvPolynomial.eval (ind S) (α i w)‖ ^ 2 ≤ ε

/-- The real part of a complex polynomial, coefficientwise. -/
noncomputable def reP (q : ℂ[X]) : ℝ[X] :=
  ∑ n ∈ range (q.natDegree + 1), Polynomial.C (q.coeff n).re * Polynomial.X ^ n

lemma reP_natDegree (q : ℂ[X]) : (reP q).natDegree ≤ q.natDegree :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hn))

lemma reP_eval (q : ℂ[X]) (x : ℝ) : (reP q).eval x = (q.eval (x : ℂ)).re := by
  rw [reP, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Polynomial.eval_C_mul, Polynomial.eval_X_pow, ← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-- The amplitudes `(1 - x_i) α_{i,w}` of the failing part of the final state. -/
noncomputable def betaPoly {N M : ℕ} (α : Fin N → Fin M → MvPolynomial (Fin N) ℂ) (y : Fin N × Fin M) :
    MvPolynomial (Fin N) ℂ :=
  (1 - MvPolynomial.X y.1) * α y.1 y.2

/-- From the polynomial method to a univariate real polynomial: degree at most `T + 1`, value `1` at `0`,
and at most `√ε` in absolute value on `{1, …, N}`. -/
theorem univariate_of_polynomialMethod {N T : ℕ} {ε : ℝ} (h : PolynomialMethod N T ε) :
    ∃ r : ℝ[X], r.natDegree ≤ T + 1 ∧ r.eval 0 = 1 ∧
      ∀ k ∈ Icc 1 N, |r.eval (k : ℝ)| ≤ √ε := by
  obtain ⟨M, α, hdeg, hnorm, hfail⟩ := h
  have hβdeg : ∀ y, (betaPoly α y).totalDegree ≤ T + 1 := by
    intro y
    have h1 : (1 - MvPolynomial.X y.1 : MvPolynomial (Fin N) ℂ).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_one]; omega
      · rw [MvPolynomial.totalDegree_X]
    calc (betaPoly α y).totalDegree
        ≤ (1 - MvPolynomial.X y.1 : MvPolynomial (Fin N) ℂ).totalDegree + (α y.1 y.2).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + T := add_le_add h1 (hdeg _ _)
      _ = T + 1 := by omega
  have hβnorm : ∀ (S : Finset (Fin N)) (y : Fin N × Fin M),
      ‖MvPolynomial.eval (ind S) (betaPoly α y)‖ ^ 2 =
        if y.1 ∈ S then 0 else ‖MvPolynomial.eval (ind S) (α y.1 y.2)‖ ^ 2 := by
    intro S y
    by_cases hy : y.1 ∈ S
    · simp [betaPoly, ind, hy]
    · simp [betaPoly, ind, hy]
  have hβsum : ∀ S : Finset (Fin N), ∑ y, ‖MvPolynomial.eval (ind S) (betaPoly α y)‖ ^ 2 =
      ∑ i ∈ univ.filter (fun i => i ∉ S), ∑ w, ‖MvPolynomial.eval (ind S) (α i w)‖ ^ 2 := by
    intro S
    rw [Fintype.sum_prod_type, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [hβnorm]
    by_cases hi : i ∈ S <;> simp [hi]
  have hu : ∑ y, ‖(symQ (betaPoly α y)).eval 0‖ ^ 2 = 1 := by
    have h0 := hβsum ∅
    have hf : univ.filter (fun i : Fin N => i ∉ (∅ : Finset (Fin N))) = univ := by ext i; simp
    rw [hf, hnorm ∅] at h0
    simp_rw [symQ_eval_zero]
    exact h0
  have hr_eval : ∀ x : ℝ, (∑ y, reP (Polynomial.C ((starRingEnd ℂ) ((symQ (betaPoly α y)).eval 0)) *
      symQ (betaPoly α y))).eval x = ∑ y, ((starRingEnd ℂ) ((symQ (betaPoly α y)).eval 0) *
        (symQ (betaPoly α y)).eval (x : ℂ)).re := by
    intro x
    simp only [Polynomial.eval_finsetSum, reP_eval, Polynomial.eval_C_mul]
  refine ⟨∑ y, reP (Polynomial.C ((starRingEnd ℂ) ((symQ (betaPoly α y)).eval 0)) *
      symQ (betaPoly α y)), ?_, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
    exact (reP_natDegree _).trans ((Polynomial.natDegree_C_mul_le _ _).trans (symQ_natDegree (hβdeg y)))
  · rw [hr_eval]
    refine (sum_congr rfl fun y _ => ?_).trans hu
    rw [Complex.ofReal_zero, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro k hk
    obtain ⟨hk1, hkN⟩ := mem_Icc.mp hk
    have hcpos : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hkN
    have hcard : ((powersetCard k (univ : Finset (Fin N))).card : ℝ) = N.choose k := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    have hb : ∀ y, ‖(symQ (betaPoly α y)).eval (k : ℂ)‖ ^ 2 ≤
        (∑ S ∈ powersetCard k (univ : Finset (Fin N)),
          ‖MvPolynomial.eval (ind S) (betaPoly α y)‖ ^ 2) / N.choose k := by
      intro y
      have he := symQ_eval (betaPoly α y) k
      have hc0 : (N.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkN).ne'
      have hbk : (symQ (betaPoly α y)).eval (k : ℂ) =
          (∑ S ∈ powersetCard k (univ : Finset (Fin N)), MvPolynomial.eval (ind S) (betaPoly α y)) /
            N.choose k := by
        rw [← he, mul_div_cancel_left₀ _ hc0]
      have h1 : ‖∑ S ∈ powersetCard k (univ : Finset (Fin N)),
            MvPolynomial.eval (ind S) (betaPoly α y)‖ ^ 2 ≤
          N.choose k * ∑ S ∈ powersetCard k (univ : Finset (Fin N)),
            ‖MvPolynomial.eval (ind S) (betaPoly α y)‖ ^ 2 := by
        calc _ ≤ (∑ S ∈ powersetCard k (univ : Finset (Fin N)),
              ‖MvPolynomial.eval (ind S) (betaPoly α y)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ _ := by
              rw [← hcard]
              exact sq_sum_le_card_mul_sum_sq (s := powersetCard k (univ : Finset (Fin N)))
                (f := fun S => ‖MvPolynomial.eval (ind S) (betaPoly α y)‖)
      rw [hbk, norm_div, Complex.norm_natCast, div_pow, div_le_div_iff₀ (pow_pos hcpos 2) hcpos]
      calc _ ≤ ((N.choose k : ℝ) * ∑ S ∈ powersetCard k (univ : Finset (Fin N)),
            ‖MvPolynomial.eval (ind S) (betaPoly α y)‖ ^ 2) * (N.choose k : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hcpos.le
        _ = _ := by ring
    have hsumb : ∑ y, ‖(symQ (betaPoly α y)).eval (k : ℂ)‖ ^ 2 ≤ ε := by
      calc ∑ y, ‖(symQ (betaPoly α y)).eval (k : ℂ)‖ ^ 2
          ≤ ∑ y, (∑ S ∈ powersetCard k (univ : Finset (Fin N)),
              ‖MvPolynomial.eval (ind S) (betaPoly α y)‖ ^ 2) / N.choose k :=
            sum_le_sum fun y _ => hb y
        _ = (∑ S ∈ powersetCard k (univ : Finset (Fin N)),
              ∑ y, ‖MvPolynomial.eval (ind S) (betaPoly α y)‖ ^ 2) / N.choose k := by
            rw [← sum_div, sum_comm]
        _ ≤ (∑ S ∈ powersetCard k (univ : Finset (Fin N)), ε) / N.choose k := by
            gcongr with S hS
            rw [hβsum S]
            refine hfail S (card_pos.mp ?_)
            rw [(mem_powersetCard.mp hS).2]
            omega
        _ = ε := by rw [sum_const, nsmul_eq_mul, hcard, mul_div_cancel_left₀ _ hcpos.ne']
    rw [hr_eval]
    simp only [Complex.ofReal_natCast]
    apply Real.abs_le_sqrt
    have habs : |∑ y, ((starRingEnd ℂ) ((symQ (betaPoly α y)).eval 0) *
        (symQ (betaPoly α y)).eval (k : ℂ)).re| ≤
          ∑ y, ‖(symQ (betaPoly α y)).eval 0‖ * ‖(symQ (betaPoly α y)).eval (k : ℂ)‖ := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_conj]
    calc (∑ y, ((starRingEnd ℂ) ((symQ (betaPoly α y)).eval 0) *
          (symQ (betaPoly α y)).eval (k : ℂ)).re) ^ 2
        = |∑ y, ((starRingEnd ℂ) ((symQ (betaPoly α y)).eval 0) *
          (symQ (betaPoly α y)).eval (k : ℂ)).re| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ y, ‖(symQ (betaPoly α y)).eval 0‖ * ‖(symQ (betaPoly α y)).eval (k : ℂ)‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (∑ y, ‖(symQ (betaPoly α y)).eval 0‖ ^ 2) *
            ∑ y, ‖(symQ (betaPoly α y)).eval (k : ℂ)‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
      _ = ∑ y, ‖(symQ (betaPoly α y)).eval (k : ℂ)‖ ^ 2 := by rw [hu, one_mul]
      _ ≤ ε := hsumb

/-- **Theorem 1.** If `T ≤ N - 2` and a `T`-query algorithm, with the standard or the phase oracle,
fails with probability at most `ε` on every input with at least one marked item, then
`1/ε ≤ N K_{T+1} = N (P_{T+2} - 1) < N exp((T+2)^2/(N-T-1))`; here `P N (T+1)` is `P_{T+2}`. -/
theorem theorem1 {N T : ℕ} (hT : T + 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (h : PolynomialMethod N T ε) :
    1 / ε ≤ N * (P N (T + 1) - 1) ∧
      1 / ε < N * exp (((T : ℝ) + 2) ^ 2 / ((N : ℝ) - T - 1)) := by
  obtain ⟨r, hr, h0, hk⟩ := univariate_of_polynomialMethod h
  obtain ⟨h1, h2⟩ := search_lower_bound_uncond (by omega : T + 1 < N) hr h0 hε hk
  refine ⟨h1, ?_⟩
  have e1 : (((T + 1 : ℕ) : ℝ) + 1) = (T : ℝ) + 2 := by push_cast; ring
  have e2 : ((N : ℝ) - ((T + 1 : ℕ) : ℝ)) = (N : ℝ) - T - 1 := by push_cast; ring
  rwa [e1, e2] at h2

/-- **Theorem 1**, logarithmic form: `(T+2)^2 > (N-T-1) ln(1/(Nε))`. -/
theorem theorem1_log {N T : ℕ} (hT : T + 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (h : PolynomialMethod N T ε) :
    ((N : ℝ) - T - 1) * log (1 / (N * ε)) < ((T : ℝ) + 2) ^ 2 := by
  have h2 := (theorem1 hT hε h).2
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hy : (0 : ℝ) < (N : ℝ) - T - 1 := by
    have : ((T : ℝ) + 2) ≤ N := by exact_mod_cast hT
    linarith
  have e : 1 / ((N : ℝ) * ε) = 1 / ε / N := by rw [div_div, mul_comm ε]
  have h3 : 1 / ((N : ℝ) * ε) < exp (((T : ℝ) + 2) ^ 2 / ((N : ℝ) - T - 1)) := by
    rw [e, div_lt_iff₀ hN, mul_comm]
    exact h2
  have h4 := (Real.log_lt_iff_lt_exp (one_div_pos.mpr (mul_pos hN hε))).mpr h3
  rw [lt_div_iff₀ hy] at h4
  linarith

/-- **Theorem 1**, explicit leading term: with `L = ln(1/ε)` and `ln N ≤ L ≤ N`,
`(T+2)^2 ≥ N L (1 - √(L/N)) (1 - ln N / L)`. Hence `T ≥ (1 - o(1)) √(N L)` when `L/ln N → ∞` and
`L/N → 0`. -/
theorem theorem1_asymp {N T : ℕ} (hT : T + 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (h : PolynomialMethod N T ε)
    (hL1 : log N ≤ log (1 / ε)) (hL2 : log (1 / ε) ≤ N) :
    N * log (1 / ε) * ((1 - √(log (1 / ε) / N)) * (1 - log N / log (1 / ε))) ≤
      ((T : ℝ) + 2) ^ 2 := by
  have h3 := theorem1_log hT hε h
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hnpos : (0 : ℝ) < N := by linarith
  have hlogn : 0 < log (N : ℝ) := Real.log_pos (by linarith)
  have hLpos : 0 < log (1 / ε) := lt_of_lt_of_le hlogn hL1
  have hx0 : (0 : ℝ) ≤ (T : ℝ) + 2 := by positivity
  have hlog : log (1 / ((N : ℝ) * ε)) = log (1 / ε) - log N := by
    rw [show 1 / ((N : ℝ) * ε) = (1 / ε) / N by rw [div_div, mul_comm ε],
      Real.log_div (one_div_pos.mpr hε).ne' hnpos.ne']
  rw [hlog, show ((N : ℝ) - T - 1) = N + 1 - ((T : ℝ) + 2) by ring] at h3
  have ha0 : 0 ≤ √(log (1 / ε) / N) := Real.sqrt_nonneg _
  have ha1 : √(log (1 / ε) / N) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hnpos).mpr hL2)
  have hb0 : 0 ≤ log N / log (1 / ε) := div_nonneg hlogn.le hLpos.le
  have hb1 : log N / log (1 / ε) ≤ 1 := (div_le_one hLpos).mpr hL1
  have hLb : log (1 / ε) * (1 - log N / log (1 / ε)) = log (1 / ε) - log N := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hLpos.ne']
  have hsq : √(N * log (1 / ε)) = N * √(log (1 / ε) / N) := by
    have e : (N : ℝ) * log (1 / ε) = (N : ℝ) ^ 2 * (log (1 / ε) / N) := by
      rw [eq_comm, ← mul_div_assoc, div_eq_iff hnpos.ne']; ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnpos.le]
  by_cases hcase : (N : ℝ) * log (1 / ε) ≤ ((T : ℝ) + 2) ^ 2
  · have hab : (1 - √(log (1 / ε) / N)) * (1 - log N / log (1 / ε)) ≤ 1 := by nlinarith
    calc (N : ℝ) * log (1 / ε) * ((1 - √(log (1 / ε) / N)) * (1 - log N / log (1 / ε)))
        ≤ (N : ℝ) * log (1 / ε) * 1 := mul_le_mul_of_nonneg_left hab (mul_pos hnpos hLpos).le
      _ ≤ _ := by linarith
  · push Not at hcase
    have hxlt : (T : ℝ) + 2 < N * √(log (1 / ε) / N) := by
      rw [← hsq]; exact (Real.lt_sqrt hx0).mpr hcase
    have h4 : (N : ℝ) * (1 - √(log (1 / ε) / N)) ≤ N + 1 - ((T : ℝ) + 2) := by linarith
    calc (N : ℝ) * log (1 / ε) * ((1 - √(log (1 / ε) / N)) * (1 - log N / log (1 / ε)))
        = ((N : ℝ) * (1 - √(log (1 / ε) / N))) * (log (1 / ε) * (1 - log N / log (1 / ε))) := by
          ring
      _ ≤ (N + 1 - ((T : ℝ) + 2)) * (log (1 / ε) * (1 - log N / log (1 / ε))) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg hLpos.le (by linarith))
      _ = (N + 1 - ((T : ℝ) + 2)) * (log (1 / ε) - log N) := by rw [hLb]
      _ ≤ _ := h3.le

/-! ### Non-vacuity of Theorem 1 -/

/-- The hypothesis `PolynomialMethod` holds for `N = 2`, `T = 0`, `ε = 1/2`: the algorithm that outputs a
uniformly random index, with constant amplitudes `1/√2`. -/
theorem polynomialMethod_satisfiable : PolynomialMethod 2 0 (1 / 2) := by
  have hn : ‖((√(1 / 2) : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  refine ⟨1, fun _ _ => MvPolynomial.C ((√(1 / 2) : ℝ) : ℂ),
    fun _ _ => (MvPolynomial.totalDegree_C _).le, fun S => ?_, fun S hS => ?_⟩
  · simp only [MvPolynomial.eval_C, hn, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  · simp only [MvPolynomial.eval_C, hn, sum_const, nsmul_eq_mul, card_univ,
      Fintype.card_fin, Nat.cast_one, one_mul]
    obtain ⟨j, hj⟩ := hS
    have hsub : univ.filter (fun i => i ∉ S) ⊆ univ.erase j := fun i hi =>
      mem_erase.mpr ⟨fun h => (mem_filter.mp hi).2 (by rw [h]; exact hj), mem_univ _⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc
    have hc2 : (univ.filter (fun i : Fin 2 => i ∉ S)).card ≤ 1 := by omega
    have hc' : ((univ.filter (fun i : Fin 2 => i ∉ S)).card : ℝ) ≤ 1 := by exact_mod_cast hc2
    nlinarith

/-- The hypotheses of `theorem1` and `theorem1_log` hold together. -/
theorem theorem1_satisfiable : ∃ (N T : ℕ) (ε : ℝ), T + 2 ≤ N ∧ 0 < ε ∧ PolynomialMethod N T ε :=
  ⟨2, 0, 1 / 2, le_rfl, by norm_num, polynomialMethod_satisfiable⟩

/-- The hypotheses of `theorem1_asymp` hold together, for `N = 2`, `T = 0`, `ε = 1/2`. -/
theorem theorem1_asymp_satisfiable :
    PolynomialMethod 2 0 (1 / 2) ∧ log ((2 : ℕ) : ℝ) ≤ log (1 / (1 / 2 : ℝ)) ∧
      log (1 / (1 / 2 : ℝ)) ≤ ((2 : ℕ) : ℝ) := by
  refine ⟨polynomialMethod_satisfiable, by norm_num, ?_⟩
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [one_div_one_div]
  push_cast
  linarith

/-- The conclusion of `theorem1` has content: no algorithm with one query for `N = 8` fails with
probability at most `1/100`. -/
theorem polynomialMethod_content : ¬ PolynomialMethod 8 1 (1 / 100) := fun h => by
  have h1 := (theorem1 (N := 8) (T := 1) (by norm_num) (by norm_num) h).1
  exact search_lower_bound_content.2 (by simpa using h1)

/-! ## Theorem 4 -/

/-- `p` approximates OR on `{0,1}^N` with error at most `ε`. -/
def OrApprox (N D : ℕ) (ε : ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin N) ℝ, p.totalDegree ≤ D ∧
    ∀ S : Finset (Fin N), |MvPolynomial.eval (ind S) p - (if S = ∅ then 0 else 1)| ≤ ε

/-- The least error `ε_D` of a real polynomial of degree at most `D` approximating OR on `{0,1}^N`. -/
noncomputable def orError (N D : ℕ) : ℝ := sInf {ε | OrApprox N D ε}

/-- `m = q(0)` for a real polynomial `q` of degree at most `D` with `|q(k)| ≤ 1` for `k = 1, …, N`. -/
def GridFeasible (N D : ℕ) (m : ℝ) : Prop :=
  ∃ q : ℝ[X], q.natDegree ≤ D ∧ q.eval 0 = m ∧ ∀ k ∈ Icc 1 N, |q.eval (k : ℝ)| ≤ 1

/-- `e^G = max {q(0) : deg q ≤ D, |q(k)| ≤ 1 for k = 1, …, N}`. -/
noncomputable def gridMax (N D : ℕ) : ℝ := sSup {m | GridFeasible N D m}

/-- The polynomial `q(x_1 + ⋯ + x_N)` in `N` variables. -/
noncomputable def liftSym (N : ℕ) (q : ℝ[X]) : MvPolynomial (Fin N) ℝ :=
  ∑ n ∈ range (q.natDegree + 1), MvPolynomial.C (q.coeff n) * (∑ i, MvPolynomial.X i) ^ n

lemma liftSym_eval {N : ℕ} (q : ℝ[X]) (S : Finset (Fin N)) :
    MvPolynomial.eval (ind S) (liftSym N q) = q.eval (S.card : ℝ) := by
  have hs : ∑ i : Fin N, (ind S i : ℝ) = S.card := by
    simp only [ind]
    rw [sum_ite_mem_eq, sum_const, nsmul_eq_mul, mul_one]
  rw [liftSym, map_sum, Polynomial.eval_eq_sum_range]
  refine sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow, map_sum, MvPolynomial.eval_C]
  simp only [MvPolynomial.eval_X]
  rw [hs]

lemma liftSym_totalDegree {N : ℕ} (q : ℝ[X]) : (liftSym N q).totalDegree ≤ q.natDegree := by
  rw [liftSym]
  have h1 : (∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ => (MvPolynomial.totalDegree_X i).le)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn => ?_)
  calc (MvPolynomial.C (q.coeff n) * (∑ i : Fin N, MvPolynomial.X i) ^ n).totalDegree
      ≤ (MvPolynomial.C (q.coeff n) : MvPolynomial (Fin N) ℝ).totalDegree +
          ((∑ i : Fin N, MvPolynomial.X i) ^ n).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + n * 1 := add_le_add (MvPolynomial.totalDegree_C _).le
          ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h1))
    _ ≤ q.natDegree := by have := mem_range.mp hn; omega

/-- Symmetrization of an approximation of OR. -/
lemma grid_of_orApprox {N : ℕ} {ε : ℝ} {p : MvPolynomial (Fin N) ℝ}
    (hε : ∀ S : Finset (Fin N), |MvPolynomial.eval (ind S) p - (if S = ∅ then 0 else 1)| ≤ ε) :
    |(symQ p).eval 0| ≤ ε ∧ ∀ k ∈ Icc 1 N, |(symQ p).eval (k : ℝ) - 1| ≤ ε := by
  refine ⟨?_, fun k hk => ?_⟩
  · have := hε ∅
    rwa [if_pos rfl, sub_zero, ← symQ_eval_zero] at this
  · obtain ⟨hk1, hkN⟩ := mem_Icc.mp hk
    have hcpos : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hkN
    have hcard : ((powersetCard k (univ : Finset (Fin N))).card : ℝ) = N.choose k := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    have he := symQ_eval p k
    have h1 : (N.choose k : ℝ) * ((symQ p).eval (k : ℝ) - 1) =
        ∑ S ∈ powersetCard k (univ : Finset (Fin N)), (MvPolynomial.eval (ind S) p - 1) := by
      rw [mul_sub, he, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, mul_one]
    have h2 : |∑ S ∈ powersetCard k (univ : Finset (Fin N)), (MvPolynomial.eval (ind S) p - 1)| ≤
        N.choose k * ε := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← hcard, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun S hS => ?_
      have hS0 : S ≠ ∅ := by
        intro h0
        rw [h0] at hS
        have := (mem_powersetCard.mp hS).2
        simp at this
        omega
      have := hε S
      rwa [if_neg hS0] at this
    rw [← h1, abs_mul, abs_of_pos hcpos] at h2
    exact le_of_mul_le_mul_left h2 hcpos

/-! ### The kernel polynomial -/

lemma iter_fwdDiff_zero (t : ℕ) : (fwdDiff (1 : ℝ))^[t] (0 : ℝ → ℝ) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp [fwdDiff]

lemma fwdDiff_iter_F_zero {N d j : ℕ} (hj : d < j) : (fwdDiff (1 : ℝ))^[j] (F N d) = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + (d + 1) := ⟨j - (d + 1), by omega⟩
  rw [Function.iterate_add_apply, fwdDiff_F, iter_fwdDiff_zero]

/-- The Newton series of `F N d` at `0`: a polynomial of degree at most `d` that agrees with `F N d` at
every natural number. -/
noncomputable def kerPoly (N d : ℕ) : ℝ[X] :=
  ∑ j ∈ range (d + 1),
    Polynomial.C ((fwdDiff (1 : ℝ))^[j] (F N d) 0 / j.factorial) * descPochhammer ℝ j

lemma kerPoly_natDegree (N d : ℕ) : (kerPoly N d).natDegree ≤ d := by
  rw [kerPoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  exact Nat.lt_succ_iff.mp (mem_range.mp hj)

lemma kerPoly_eval (N d n : ℕ) : (kerPoly N d).eval (n : ℝ) = F N d n := by
  have hN := shift_eq_sum_fwdDiff_iter (h := (1 : ℝ)) (F N d) n 0
  rw [zero_add, nsmul_eq_mul, mul_one] at hN
  rw [hN, kerPoly, Polynomial.eval_finsetSum]
  have key : ∀ j, (Polynomial.C ((fwdDiff (1 : ℝ))^[j] (F N d) 0 / j.factorial) *
      descPochhammer ℝ j).eval (n : ℝ) = (n.choose j : ℝ) * (fwdDiff (1 : ℝ))^[j] (F N d) 0 := by
    intro j
    rw [Polynomial.eval_C_mul, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    have : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    push_cast
    field_simp <;> ring
  simp_rw [key, nsmul_eq_mul]
  have e1 : ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (fwdDiff (1 : ℝ))^[j] (F N d) 0 =
      ∑ j ∈ range (n + d + 1), (n.choose j : ℝ) * (fwdDiff (1 : ℝ))^[j] (F N d) 0 := by
    refine sum_subset (range_subset_range.mpr (by omega)) fun j _ hj => ?_
    rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega)]
    simp
  have e2 : ∑ j ∈ range (d + 1), (n.choose j : ℝ) * (fwdDiff (1 : ℝ))^[j] (F N d) 0 =
      ∑ j ∈ range (n + d + 1), (n.choose j : ℝ) * (fwdDiff (1 : ℝ))^[j] (F N d) 0 := by
    refine sum_subset (range_subset_range.mpr (by omega)) fun j _ hj => ?_
    rw [fwdDiff_iter_F_zero (by simp at hj; omega)]
    simp
  rw [e1, e2]

/-- The kernel polynomial `K_d(x, 0)`: its values on `{1, …, N}` are the reproducing weights `wt N d k`. -/
noncomputable def kerW (N d : ℕ) : ℝ[X] := Polynomial.C (-1 / Hf N d 0) * kerPoly N d

lemma kerW_natDegree (N d : ℕ) : (kerW N d).natDegree ≤ d :=
  (Polynomial.natDegree_C_mul_le _ _).trans (kerPoly_natDegree N d)

lemma kerW_eval (N d n : ℕ) : (kerW N d).eval (n : ℝ) = wt N d n := by
  rw [kerW, Polynomial.eval_C_mul, kerPoly_eval, wt]
  ring

/-- The weights reproduce `q(0)` for every polynomial of degree at most `d`. -/
lemma wt_reproduce {N d : ℕ} (hd : d < N) {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    q.eval 0 = ∑ k ∈ Icc 1 N, wt N d k * q.eval (k : ℝ) := by
  have he : ∀ x : ℝ, q.eval x = ∑ m ∈ range (d + 1), q.coeff m * x ^ m := fun x =>
    Polynomial.eval_eq_sum_range' (by omega) x
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  simp_rw [he, mul_sum]
  rw [sum_comm]
  have hm : ∀ m ∈ range (d + 1), ∑ k ∈ Icc 1 N, wt N d k * (q.coeff m * (k : ℝ) ^ m)
      = q.coeff m * (if m = 0 then 1 else 0) := by
    intro m hm
    rw [← wt_moment hd (Nat.lt_succ_iff.mp (mem_range.mp hm)), mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl hm]
  simp

lemma K_pos {N d : ℕ} (hd : d < N) : 0 < K N d := by
  unfold K
  refine sum_pos (fun j hj => ?_) ⟨0, by simp⟩
  have hj' : j + 1 ≤ N := by have := mem_range.mp hj; omega
  rw [phi0sq_eq]
  have h1 := den_pos hj'
  have h2 : 0 < num N j := by
    unfold num
    exact prod_pos fun i _ => by positivity
  exact div_pos (mul_pos (by positivity) h2) h1

lemma kerW_eval_zero {N d : ℕ} (hd : d < N) : (kerW N d).eval 0 = K N d := by
  rw [wt_reproduce hd (kerW_natDegree N d), ← wt_sq_sum hd]
  exact sum_congr rfl fun k _ => by rw [kerW_eval, sq]

/-- The kernel polynomial divided by `√K_d` takes the value `√K_d` at `0` and is bounded by `1` on the
grid. -/
theorem kernel_feasible {N d : ℕ} (hd : d < N) : GridFeasible N d (√(K N d)) := by
  have hK := K_pos hd
  have hs : 0 < √(K N d) := Real.sqrt_pos.mpr hK
  refine ⟨Polynomial.C (1 / √(K N d)) * kerW N d,
    (Polynomial.natDegree_C_mul_le _ _).trans (kerW_natDegree N d), ?_, fun k hk => ?_⟩
  · rw [Polynomial.eval_C_mul, kerW_eval_zero hd, one_div_mul_eq_div, Real.div_sqrt]
  · rw [Polynomial.eval_C_mul, kerW_eval, abs_mul, abs_of_pos (one_div_pos.mpr hs),
      one_div_mul_eq_div, div_le_one hs]
    apply Real.abs_le_sqrt
    rw [← wt_sq_sum hd]
    exact single_le_sum (f := fun k => wt N d k ^ 2) (fun i _ => sq_nonneg _) hk

/-! ### The extremal value `e^G` -/

lemma grid_le {N D : ℕ} (hD : D < N) {m : ℝ} (hm : GridFeasible N D m) : m ≤ √(N * K N D) := by
  obtain ⟨q, hq, h0, hk⟩ := hm
  have h := eval_zero_sq_le (christoffel hD) hq hk
  rw [h0, one_pow, mul_one] at h
  exact (le_abs_self m).trans (Real.abs_le_sqrt h)

lemma grid_bdd {N D : ℕ} (hD : D < N) : BddAbove {m | GridFeasible N D m} :=
  ⟨_, fun _ hm => grid_le hD hm⟩

lemma grid_nonempty {N D : ℕ} (hD : D < N) : {m | GridFeasible N D m}.Nonempty :=
  ⟨_, kernel_feasible hD⟩

/-- `√K_D ≤ e^G` and `e^{2G} ≤ N K_D`. -/
theorem gridMax_bounds {N D : ℕ} (hD : D < N) :
    √(K N D) ≤ gridMax N D ∧ gridMax N D ^ 2 ≤ N * K N D := by
  have h1 : √(K N D) ≤ gridMax N D := le_csSup (grid_bdd hD) (kernel_feasible hD)
  have h2 : gridMax N D ≤ √(N * K N D) := csSup_le (grid_nonempty hD) fun m hm => grid_le hD hm
  refine ⟨h1, ?_⟩
  have h0 : 0 ≤ gridMax N D := (Real.sqrt_nonneg _).trans h1
  calc gridMax N D ^ 2 ≤ √(N * K N D) ^ 2 := pow_le_pow_left₀ h0 h2 2
    _ = N * K N D := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (K_pos hD).le)

/-- Every error of an approximation of OR is at least `1/(1 + e^G)`. -/
lemma orApprox_lower {N D : ℕ} (hD : D < N) {ε : ℝ} (h : OrApprox N D ε) :
    1 / (1 + gridMax N D) ≤ ε := by
  obtain ⟨p, hp, hε⟩ := h
  obtain ⟨h0, hk⟩ := grid_of_orApprox hε
  have hM := (gridMax_bounds hD).1
  have hM0 : 0 ≤ gridMax N D := (Real.sqrt_nonneg _).trans hM
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans h0
  have hdeg1 : (1 - symQ p).natDegree ≤ D :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (symQ_natDegree hp))
  rcases le_or_gt 1 ε with h1 | h1
  · calc 1 / (1 + gridMax N D) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      _ ≤ ε := h1
  rcases hε0.lt_or_eq with hpos | hzero
  · have hfeas : GridFeasible N D ((1 - (symQ p).eval 0) / ε) := by
      refine ⟨Polynomial.C (1 / ε) * (1 - symQ p),
        (Polynomial.natDegree_C_mul_le _ _).trans hdeg1, ?_, fun k hk' => ?_⟩
      · rw [Polynomial.eval_C_mul, Polynomial.eval_sub, Polynomial.eval_one, one_div_mul_eq_div]
      · rw [Polynomial.eval_C_mul, Polynomial.eval_sub, Polynomial.eval_one, abs_mul,
          abs_of_pos (one_div_pos.mpr hpos), one_div_mul_eq_div, div_le_one hpos, abs_sub_comm]
        exact hk k hk'
    have hle : (1 - (symQ p).eval 0) / ε ≤ gridMax N D := le_csSup (grid_bdd hD) hfeas
    have hq0 : (symQ p).eval 0 ≤ ε := (le_abs_self _).trans h0
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hpos] at hle
    nlinarith
  · exfalso
    subst hzero
    have h0' : 1 - 0 ≤ (1 - symQ p).eval 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_one]
      have := (le_abs_self _).trans h0
      linarith
    have hk' : ∀ k ∈ Icc 1 N, |(1 - symQ p).eval (k : ℝ)| ≤ 0 := by
      intro k hk''
      rw [Polynomial.eval_sub, Polynomial.eval_one, abs_sub_comm]
      exact hk k hk''
    have := or_degree_lower_uncond hD hdeg1 (by norm_num) h0' hk'
    norm_num at this

/-- Every `q(0) = m ≥ 0` of a feasible `q` gives an approximation of OR with error `1/(1 + m)`. -/
lemma orApprox_upper {N D : ℕ} {m : ℝ} (hm : GridFeasible N D m) (hm0 : 0 ≤ m) :
    OrApprox N D (1 / (1 + m)) := by
  obtain ⟨Q, hQ, hQ0, hQk⟩ := hm
  have hpos : 0 < 1 + m := by linarith
  have hqdeg : (1 - Polynomial.C (1 / (1 + m)) * Q).natDegree ≤ D :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans hQ))
  refine ⟨liftSym N (1 - Polynomial.C (1 / (1 + m)) * Q), (liftSym_totalDegree _).trans hqdeg,
    fun S => ?_⟩
  rw [liftSym_eval, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C_mul]
  split_ifs with hS
  · rw [hS, card_empty, Nat.cast_zero, hQ0, sub_zero]
    have hne : 1 + m ≠ 0 := hpos.ne'
    have e : 1 - 1 / (1 + m) * m = 1 / (1 + m) := by
      rw [div_mul_eq_mul_div, one_mul, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
      ring
    rw [e, abs_of_pos (one_div_pos.mpr hpos)]
  · have hk : S.card ∈ Icc 1 N := mem_Icc.mpr
      ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr hS), by simpa using card_le_univ S⟩
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hpos)]
    calc 1 / (1 + m) * |Q.eval (S.card : ℝ)| ≤ 1 / (1 + m) * 1 :=
          mul_le_mul_of_nonneg_left (hQk _ hk) (one_div_pos.mpr hpos).le
      _ = 1 / (1 + m) := mul_one _

/-- `ε_D = 1/(1 + e^G)`. -/
theorem orError_eq {N D : ℕ} (hD : D < N) : orError N D = 1 / (1 + gridMax N D) := by
  have hM := (gridMax_bounds hD).1
  have hK := K_pos hD
  have hMpos : 0 < gridMax N D := (Real.sqrt_pos.mpr hK).trans_le hM
  have hne : {ε | OrApprox N D ε}.Nonempty :=
    ⟨_, orApprox_upper (kernel_feasible hD) (Real.sqrt_nonneg _)⟩
  have hlow : ∀ ε ∈ {ε | OrApprox N D ε}, 1 / (1 + gridMax N D) ≤ ε :=
    fun ε h => orApprox_lower hD h
  have hbdd : BddBelow {ε | OrApprox N D ε} := ⟨_, hlow⟩
  refine le_antisymm ?_ (le_csInf hne hlow)
  by_contra hlt
  push Not at hlt
  have hspos : 0 < orError N D := lt_of_le_of_lt (one_div_pos.mpr (by linarith)).le hlt
  have hc : 1 / orError N D - 1 < gridMax N D := by
    have h1 : 1 / orError N D < 1 + gridMax N D := by
      rw [div_lt_iff₀ hspos]
      rw [div_lt_iff₀ (by linarith)] at hlt
      linarith
    linarith
  obtain ⟨m, hm, hcm⟩ := exists_lt_of_lt_csSup (grid_nonempty hD) (max_lt hc hMpos)
  have hm0 : 0 < m := lt_of_le_of_lt (le_max_right _ _) hcm
  have hcm' : 1 / orError N D - 1 < m := lt_of_le_of_lt (le_max_left _ _) hcm
  have h1 : orError N D ≤ 1 / (1 + m) := csInf_le hbdd (orApprox_upper hm hm0.le)
  rw [le_div_iff₀ (by linarith)] at h1
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hspos] at hcm'
  linarith

/-- **Theorem 4.** For `D < N`, `ε_D = 1/(1 + e^G)` with `G = ln gridMax N D`, and
`½ ln K_D ≤ ln(1/ε_D - 1) ≤ ½ ln(N K_D)`. -/
theorem theorem4 {N D : ℕ} (hD : D < N) :
    orError N D = 1 / (1 + exp (log (gridMax N D))) ∧
      1 / 2 * log (K N D) ≤ log (1 / orError N D - 1) ∧
      log (1 / orError N D - 1) ≤ 1 / 2 * log (N * K N D) := by
  obtain ⟨h1, h2⟩ := gridMax_bounds hD
  have hK := K_pos hD
  have hMpos : 0 < gridMax N D := (Real.sqrt_pos.mpr hK).trans_le h1
  have he := orError_eq hD
  have hinv : 1 / orError N D - 1 = gridMax N D := by rw [he, one_div_one_div]; ring
  refine ⟨by rw [exp_log hMpos, he], ?_, ?_⟩
  · rw [hinv]
    calc 1 / 2 * log (K N D) = log (√(K N D)) := by rw [Real.log_sqrt hK.le]; ring
      _ ≤ log (gridMax N D) := Real.log_le_log (Real.sqrt_pos.mpr hK) h1
  · rw [hinv]
    calc log (gridMax N D) = 1 / 2 * log (gridMax N D ^ 2) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 1 / 2 * log (N * K N D) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (pow_pos hMpos 2) h2) (by norm_num)

/-- The conclusion of `theorem4` has content: for `N = 8` and `D = 2` it gives `1/5 < ε_2 < 1/2`. -/
theorem theorem4_content : 1 / 5 < orError 8 2 ∧ orError 8 2 < 1 / 2 := by
  obtain ⟨h1, h2⟩ := gridMax_bounds (N := 8) (D := 2) (by norm_num)
  rw [K_8_2] at h1 h2
  norm_num at h2
  have hM1 : 1 < gridMax 8 2 :=
    lt_of_lt_of_le ((Real.lt_sqrt (by norm_num)).mpr (by norm_num)) h1
  have hM4 : gridMax 8 2 < 4 := by nlinarith
  rw [orError_eq (N := 8) (D := 2) (by norm_num)]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

end SmallErrorSearch
