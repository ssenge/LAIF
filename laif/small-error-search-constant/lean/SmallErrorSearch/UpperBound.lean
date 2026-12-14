import Mathlib
import SmallErrorSearch.UBCheb
import SmallErrorSearch.UBReplace
import SmallErrorSearch.UBRiemann

/-!
# Upper bound for search with small error (Theorem 2)

For `k` marked items among `N`, a phase-oracle algorithm of generalized amplitude-amplification iterates acts
on the plane spanned by the normalized marked and unmarked superpositions. The uniform state is
`s = (√(k/N), √(1 - k/N))`, the phase query is `O_β = diag(e^{iβ}, 1)`, and the phase about `s` is
`e^{iαP} = I + (e^{iα} - 1)|s⟩⟨s|`. The failure probability is the squared modulus of the unmarked
coordinate of the final state (`failProb`).

The polynomial is assembled from elementary pieces, with no potential theory:

* `J` normalized Chebyshev factors `T_m(1 - 2(x - w_j)/(N - w_j))/T_m((N + w_j)/(N - w_j))`,
  `w_j = L j²/(4J²)` for `j < J`, all of degree `m = ⌈(1 + 3/J)√(NL)/J⌉`. On `[max_j w_j, N]` their product
  is at most `2^J exp(-m√(L/N)(J - 1)/2)` (`UBCheb.factor_bound`).
* Their zeros are at least as dense as the integers on `[1, L/4]` (`count_condition`, from `UBCheb.count_ge`
  and the Riemann sum `UBRiemann.quarter_disk_sum`).
* The `r` smallest zeros are replaced by the integers `1, …, r` (`UBReplace.exists_r`). The new polynomial
  vanishes at `1, …, r`, is at most `1` in absolute value on `[0, r]` (`UBReplace.block_le_one`), and is at
  most the Chebyshev product in absolute value on `[r, N]` (`UBReplace.ratio_le`). Its degree is `Jm`.

Results:

* `poly_exists`: for `J ≥ 3`, `J⁴ ≤ L ≤ N` there is `b(x) = ∏_{z ∈ Z} (1 - x/z)` with positive zeros,
  `deg b ≤ (1 + 3/J)√(NL) + J`, `(1 - x/N) b(x)² ≤ 1` on `[0, N]` and `(1 - k/N) b(k)² ≤ e^{-L}` for
  `k = 1, …, N`.
* `upper_bound`: assuming `QSVTRealization N`, for `81 ≤ L ≤ N` there is a phase sequence of length at most
  `√(NL)(1 + 5 L^{-1/4})` with failure probability at most `e^{-L}` for every `k = 1, …, N`.
* `upper_bound_log`: the same with length at most `√(NL)(1 + 5/√(ln N))` for `N ≥ 8104` and
  `(ln N)² ≤ L ≤ N/(8 (ln N)⁴)`.
* Non-vacuity: `qsvtRealization_nil` (the hypothesis holds for the constant polynomial),
  `failProb_nil` and `failProb_nil_gt` (no phases fail the bound), `poly_exists_content` (the polynomial is
  not constant), `upper_bound_log_admissible` (the parameter range of `upper_bound_log` is nonempty).
-/

open Finset Real

namespace SmallErrorSearch.UB

/-! ## The two-dimensional model -/

/-- The uniform superposition in the basis (marked, unmarked) of the invariant plane. -/
noncomputable def sVec (N k : ℕ) : Fin 2 → ℂ :=
  ![((√((k : ℝ) / N) : ℝ) : ℂ), ((√(1 - (k : ℝ) / N) : ℝ) : ℂ)]

/-- One iterate: the phase query `O_β = I + (e^{iβ} - 1)Π`, then `e^{iαP} = I + (e^{iα} - 1)|s⟩⟨s|`,
for `p = (α, β)`. -/
noncomputable def iter (N k : ℕ) (p : ℝ × ℝ) (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  let φ : Fin 2 → ℂ := ![Complex.exp (p.2 * Complex.I) * ψ 0, ψ 1]
  φ + ((Complex.exp (p.1 * Complex.I) - 1) * (sVec N k 0 * φ 0 + sVec N k 1 * φ 1)) • sVec N k

/-- The state after the phase sequence `ph`, applied to the uniform superposition. -/
noncomputable def finalState (N k : ℕ) (ph : List (ℝ × ℝ)) : Fin 2 → ℂ :=
  ph.foldr (iter N k) (sVec N k)

/-- The failure probability: the squared modulus of the unmarked coordinate. -/
noncomputable def failProb (N k : ℕ) (ph : List (ℝ × ℝ)) : ℝ :=
  Complex.normSq (finalState N k ph 1)

/-- `b_Z(x) = ∏_{z ∈ Z} (1 - x/z)`, the real polynomial with value `1` at `0` and zeros `Z`. -/
noncomputable def bZ (Z : Multiset ℝ) (x : ℝ) : ℝ := (Z.map fun z => 1 - x / z).prod

lemma bZ_eq_eval (Z : Multiset ℝ) (x : ℝ) :
    bZ Z x = ((Z.map fun z => (1 - Polynomial.C z⁻¹ * Polynomial.X : Polynomial ℝ)).prod).eval x := by
  unfold bZ
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp [div_eq_inv_mul]

/-- Quantum singular value transformation for search [3, Theorems 3 and 17] (arXiv:1806.01838): alternating phases about the uniform superposition and phase
queries realize, on the plane of marked and unmarked superpositions with singular value `√(k/N)`, the
failure probability `(1 - k/N) b(k)²` for every real polynomial `b` of degree `m` with `b(0) = 1`, all zeros
real and positive, and `(1 - x/N) b(x)² ≤ 1` on `[0, N]`, with `m` phase queries. Theorem 3 of the source
characterizes the realizable pairs of polynomials, the positive real zeros of `b` give the complementary
polynomial of the right parity, and Theorem 17 turns the signal processing sequence into alternating phases
about two projectors. The statement is taken with `≤` in place of the equality of the source. -/
def QSVTRealization (N : ℕ) : Prop :=
  ∀ Z : Multiset ℝ, (∀ z ∈ Z, 0 < z) →
    (∀ x : ℝ, 0 ≤ x → x ≤ N → (1 - x / N) * bZ Z x ^ 2 ≤ 1) →
    ∃ ph : List (ℝ × ℝ), ph.length = Multiset.card Z ∧
      ∀ k ∈ Icc 1 N, failProb N k ph ≤ (1 - (k : ℝ) / N) * bZ Z k ^ 2

/-! ## Elementary lemmas -/

lemma card_filter_prod {s t : Finset ℕ} (p : ℕ × ℕ → Prop) [DecidablePred p] :
    #((s ×ˢ t).filter p) = ∑ a ∈ s, #(t.filter (fun b => p (a, b))) := by
  rw [card_filter, sum_product]
  simp only [card_filter]

lemma sum_range_cast (J : ℕ) : ∑ j ∈ range J, (j : ℝ) = J * (J - 1) / 2 := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; push_cast; ring

/-! ## The polynomial -/

lemma j4_ge {J : ℝ} (hJ : 3 ≤ J) : 81 ≤ J ^ 4 := by
  have h9 : 9 ≤ J ^ 2 := by nlinarith
  nlinarith [h9]

/-- The left ends `w_j = L j²/(4J²)` of the Chebyshev factors. -/
noncomputable def wj (L : ℝ) (J j : ℕ) : ℝ := L * (j : ℝ) ^ 2 / (4 * (J : ℝ) ^ 2)

/-- The density condition: at every integer `1 ≤ i ≤ L/4` at least `i` zeros of the Chebyshev factors lie in
`(0, i]`. -/
theorem count_condition {N : ℕ} {L : ℝ} {J m : ℕ} (hJ : 3 ≤ J) (hJL : (J : ℝ) ^ 4 ≤ L)
    (hLN : L ≤ N) (hm : (1 + 3 / (J : ℝ)) * √(N * L) / J ≤ m) (i : ℕ) (hi1 : 1 ≤ i)
    (hiL : (i : ℝ) ≤ L / 4) :
    i ≤ #((range J ×ˢ range m).filter (fun a => cz N (wj L J a.1) m a.2 ≤ i)) := by
  have hJ0 : (3 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJpos : (0 : ℝ) < J := by linarith
  have hL81 : (81 : ℝ) ≤ L := le_trans (j4_ge hJ0) hJL
  have hLpos : 0 < L := by linarith
  have hN : (0 : ℝ) < N := by linarith
  set t : ℝ := (i : ℝ) with ht
  have ht1 : 1 ≤ t := by rw [ht]; exact_mod_cast hi1
  have ht0 : 0 ≤ t := by linarith
  set s := √t with hs
  have hs2 : s ^ 2 = t := sq_sqrt ht0
  have hs1 : 1 ≤ s := by rw [hs]; rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt ht1
  set q := √L / J with hq
  have hsqL : (J : ℝ) ^ 2 ≤ √L := by
    rw [show (J : ℝ) ^ 2 = √((J : ℝ) ^ 4) by
      rw [show (J : ℝ) ^ 4 = ((J : ℝ) ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]]
    exact sqrt_le_sqrt hJL
  have hqJ : (J : ℝ) ≤ q := by rw [hq, le_div_iff₀ hJpos]; nlinarith
  have hq3 : 3 ≤ q := le_trans hJ0 hqJ
  have hqpos : 0 < q := by linarith
  have hNL : 0 < √(N * L) := sqrt_pos.mpr (by positivity)
  have hmJ : (1 + 3 / (J : ℝ)) * √(N * L) ≤ m * J := by
    have := mul_le_mul_of_nonneg_right hm hJpos.le
    rwa [div_mul_cancel₀ _ hJpos.ne'] at this
  have hm0 : √(N * L) / J ≤ m := by
    refine le_trans ?_ hm
    apply div_le_div_of_nonneg_right _ hJpos.le
    have : 0 ≤ 3 / (J : ℝ) * √(N * L) := by positivity
    linarith
  -- decomposition over the factors
  have hdec := card_filter_prod (s := range J) (t := range m)
    (fun a : ℕ × ℕ => cz N (wj L J a.1) m a.2 ≤ t)
  rw [hdec]
  set cnt : ℕ → ℕ := fun j => #((range m).filter (fun k => cz N (wj L J j) m k ≤ t)) with hcnt
  -- the per-factor bound
  set Y : ℕ → ℝ := fun j => 2 * m / π * √((t - wj L J j) / N) with hY
  have hwj0 : ∀ j, 0 ≤ wj L J j := fun j => by unfold wj; positivity
  have hYle : ∀ j, Y j ≤ m := by
    intro j
    simp only [hY]
    have h1 : √((t - wj L J j) / N) ≤ 1 := by
      rw [show (1 : ℝ) = √1 by simp]
      apply sqrt_le_sqrt
      rw [div_le_one hN]
      linarith [hwj0 j]
    have hpi : 2 ≤ π := by linarith [pi_gt_three]
    have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc 2 * m / π * √((t - wj L J j) / N) ≤ 2 * m / π * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ m := by rw [mul_one, div_le_iff₀ pi_pos]; nlinarith
  have hper : ∀ j, Y j - (if wj L J j ≤ t then 1 / 2 else 0) ≤ (cnt j : ℝ) := by
    intro j
    by_cases hwt : wj L J j ≤ t
    · rw [if_pos hwt]
      exact count_ge hN (hwj0 j) hwt (hYle j)
    · rw [if_neg hwt]
      push_neg at hwt
      have : Y j = 0 := by
        simp only [hY]
        rw [sqrt_eq_zero'.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le), mul_zero]
      rw [this]
      simp
  by_cases hreg : s ≤ q / π
  · -- small `t`: the factor `j = 0` alone
    have h0 : (0 : ℕ) ∈ range J := mem_range.mpr (by omega)
    have hsingle : cnt 0 ≤ ∑ j ∈ range J, cnt j := single_le_sum (fun j _ => Nat.zero_le _) h0
    have hY0 : 2 * t ≤ Y 0 := by
      simp only [hY]
      have hw : wj L J 0 = 0 := by simp [wj]
      rw [hw, sub_zero]
      have e : √(t / N) * √(N * L) = s * √L := by
        rw [← sqrt_mul (div_nonneg ht0 hN.le), hs, ← sqrt_mul ht0]
        congr 1
        field_simp
      have h1 : 2 * m / π * √(t / N) ≥ 2 / π * (√(N * L) / J) * √(t / N) := by
        have : 2 / π * (√(N * L) / J) ≤ 2 * m / π := by
          calc 2 / π * (√(N * L) / J) ≤ 2 / π * m := mul_le_mul_of_nonneg_left hm0 (by positivity)
            _ = 2 * m / π := by ring
        have := mul_le_mul_of_nonneg_right this (sqrt_nonneg (t / N))
        linarith
      have h2 : 2 / π * (√(N * L) / J) * √(t / N) = 2 / π * s * q := by
        rw [hq]
        first | (field_simp; done) | (field_simp; rw [mul_comm (√(N * L)), e]; done) | (field_simp; rw [mul_comm (√(N * L)), e]; ring)
      have h3 : 2 * t ≤ 2 / π * s * q := by
        have : π * s ≤ q := by rwa [le_div_iff₀ pi_pos, mul_comm] at hreg
        rw [← hs2]
        have : 2 / π * s * q ≥ 2 / π * s * (π * s) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        have e2 : 2 / π * s * (π * s) = 2 * s ^ 2 := by field_simp
        linarith
      linarith
    have := hper 0
    have hind : (if wj L J 0 ≤ t then (1 : ℝ) / 2 else 0) ≤ 1 / 2 := by split_ifs <;> norm_num
    have hc0 : t ≤ (cnt 0 : ℝ) := by linarith
    have : (cnt 0 : ℝ) ≤ ∑ j ∈ range J, (cnt j : ℝ) := by exact_mod_cast hsingle
    have : t ≤ ∑ j ∈ range J, (cnt j : ℝ) := by linarith
    rw [ht] at this
    exact_mod_cast this
  · -- large `t`: all factors, with the Riemann sum
    push_neg at hreg
    set τ := 2 * s / √L with hτ
    have hsL : 0 < √L := sqrt_pos.mpr hLpos
    have hτ0 : 0 ≤ τ := by positivity
    have hτ2 : τ ^ 2 = 4 * t / L := by
      rw [hτ, div_pow, mul_pow, hs2, sq_sqrt hLpos.le]; ring
    have hτ1 : τ ≤ 1 := by
      rw [hτ, div_le_one hsL]
      have : (2 * s) ^ 2 ≤ √L ^ 2 := by
        rw [mul_pow, hs2, sq_sqrt hLpos.le]; linarith
      nlinarith [sqrt_nonneg L]
    -- sum of the main terms
    set c := √(L / (4 * N)) with hc
    have hYj : ∀ j, Y j = 2 * m / π * c * √(τ ^ 2 - ((j : ℝ) / J) ^ 2) := by
      intro j
      simp only [hY]
      rw [mul_assoc (2 * m / π), hc, ← sqrt_mul (by positivity)]
      congr 2
      rw [hτ2]
      unfold wj
      first | (field_simp; ring) | field_simp
    have hsumY : (1 + 3 / (J : ℝ)) * t ≤ ∑ j ∈ range J, Y j := by
      simp_rw [hYj]
      rw [← mul_sum]
      have hR := quarter_disk_sum (by omega : 1 ≤ J) hτ0 hτ1
      have hcNL : √(N * L) * c = L / 2 := by
        rw [hc, ← sqrt_mul (by positivity)]
        rw [show (N : ℝ) * L * (L / (4 * N)) = (L / 2) ^ 2 by field_simp; ring]
        exact sqrt_sq (by positivity)
      have hpos : 0 ≤ 2 * m / π * c := by positivity
      have := mul_le_mul_of_nonneg_left hR hpos
      have e : 2 * m / π * c * (J * π * τ ^ 2 / 4) = (m * J) * c * (2 * t / L) := by
        rw [hτ2]; first | (field_simp; ring) | field_simp
      rw [e] at this
      have h2 : (1 + 3 / (J : ℝ)) * t ≤ (m * J) * c * (2 * t / L) := by
        have h3 : (1 + 3 / (J : ℝ)) * √(N * L) * c * (2 * t / L) ≤ (m * J) * c * (2 * t / L) := by
          have : 0 ≤ c * (2 * t / L) := by positivity
          nlinarith
        have h4 : (1 + 3 / (J : ℝ)) * √(N * L) * c * (2 * t / L) = (1 + 3 / (J : ℝ)) * t := by
          rw [mul_assoc ((1 + 3 / (J : ℝ))), hcNL]; field_simp
        linarith
      linarith
    -- the number of active factors
    have hact : (#((range J).filter (fun j => wj L J j ≤ t)) : ℝ) ≤ 2 * s / q + 1 := by
      have hsub : (range J).filter (fun j => wj L J j ≤ t) ⊆ range (⌊τ * J⌋₊ + 1) := by
        intro j hj
        rw [mem_filter] at hj
        rw [mem_range, Nat.lt_succ_iff]
        apply Nat.le_floor
        have h1 : (j : ℝ) ^ 2 ≤ (τ * J) ^ 2 := by
          have := hj.2
          unfold wj at this
          rw [div_le_iff₀ (by positivity)] at this
          rw [mul_pow, hτ2, div_mul_eq_mul_div, le_div_iff₀ hLpos]
          linarith
        have := sqrt_le_sqrt h1
        rwa [sqrt_sq (Nat.cast_nonneg j), sqrt_sq (by positivity)] at this
      have := card_le_card hsub
      rw [card_range] at this
      have h2 : (⌊τ * J⌋₊ : ℝ) ≤ τ * J := Nat.floor_le (by positivity)
      have h3 : τ * J = 2 * s / q := by rw [hτ, hq]; field_simp
      have : (#((range J).filter (fun j => wj L J j ≤ t)) : ℝ) ≤ ⌊τ * J⌋₊ + 1 := by
        exact_mod_cast this
      linarith
    have hsumind : ∑ j ∈ range J, (if wj L J j ≤ t then (1 : ℝ) / 2 else 0) =
        (#((range J).filter (fun j => wj L J j ≤ t)) : ℝ) / 2 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    have hsum : ∑ j ∈ range J, Y j - ∑ j ∈ range J, (if wj L J j ≤ t then (1 : ℝ) / 2 else 0) ≤
        ∑ j ∈ range J, (cnt j : ℝ) := by
      rw [← sum_sub_distrib]
      exact sum_le_sum fun j _ => hper j
    -- final inequality `(3/J) t ≥ s/q + 1/2`
    have hfin : s / q + 1 / 2 ≤ 3 / J * t := by
      have hpis : q ≤ π * s := by rw [div_lt_iff₀ pi_pos] at hreg; linarith
      have hJs : (J : ℝ) ≤ π * s := le_trans hqJ hpis
      have hA : 3 * s / π ≤ 3 / J * t := by
        rw [div_le_iff₀ pi_pos]
        have e : 3 / (J : ℝ) * t * π = 3 * s * (π * s) / J := by rw [← hs2]; ring
        rw [e, le_div_iff₀ hJpos]
        have := mul_le_mul_of_nonneg_left hJs (by positivity : (0 : ℝ) ≤ 3 * s)
        linarith
      have hpi : π < 63 / 20 := lt_of_lt_of_eq pi_lt_d2 (by norm_num)
      have h5 : (60 : ℝ) / 63 ≤ 3 / π := by rw [le_div_iff₀ pi_pos]; linarith
      have h7 : s * (60 / 63) ≤ s * (3 / π) := mul_le_mul_of_nonneg_left h5 (by positivity)
      have h6 : 3 * s / π = s * (3 / π) := by ring
      have h4 : s / q ≤ s / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hq3
      linarith
    have : t ≤ ∑ j ∈ range J, (cnt j : ℝ) := by
      rw [hsumind] at hsum
      have e1 : (1 + 3 / (J : ℝ)) * t = t + 3 / J * t := by ring
      have e2 : 2 * s / q = 2 * (s / q) := by ring
      linarith
    rw [ht] at this
    exact_mod_cast this


/-- The zeros of the Chebyshev factors, indexed by `(j, k)` with `j < J`, `k < m`. -/
noncomputable def zf (N : ℕ) (L : ℝ) (J m : ℕ) (a : ℕ × ℕ) : ℝ := cz N (wj L J a.1) m a.2

/-- The polynomial lemma behind Theorem 2. -/
theorem poly_exists {N : ℕ} {L : ℝ} {J : ℕ} (hJ : 3 ≤ J) (hJL : (J : ℝ) ^ 4 ≤ L) (hLN : L ≤ N) :
    ∃ Z : Multiset ℝ, (∀ z ∈ Z, 0 < z) ∧
      (Multiset.card Z : ℝ) ≤ (1 + 3 / J) * √(N * L) + J ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ N → (1 - x / N) * bZ Z x ^ 2 ≤ 1) ∧
      (∀ k ∈ Icc 1 N, (1 - (k : ℝ) / N) * bZ Z k ^ 2 ≤ exp (-L)) := by
  have hJ0 : (3 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJpos : (0 : ℝ) < J := by linarith
  have hL81 : (81 : ℝ) ≤ L := le_trans (j4_ge hJ0) hJL
  have hLpos : 0 < L := by linarith
  have hN : (0 : ℝ) < N := by linarith
  have hNL : 0 < √(N * L) := sqrt_pos.mpr (by positivity)
  set m : ℕ := ⌈(1 + 3 / (J : ℝ)) * √(N * L) / J⌉₊ with hmdef
  have hm : (1 + 3 / (J : ℝ)) * √(N * L) / J ≤ m := Nat.le_ceil _
  have hmlt : (m : ℝ) < (1 + 3 / (J : ℝ)) * √(N * L) / J + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    exact Nat.cast_pos.mp this
  have hwj0 : ∀ j, 0 ≤ wj L J j := fun j => by unfold wj; positivity
  have hwjA : ∀ j ∈ range J, wj L J j ≤ L / 4 - 1 := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ J := by exact_mod_cast mem_range.mp hj
    have hj2 : (j : ℝ) ^ 2 ≤ ((J : ℝ) - 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg j) (by linarith) 2
    have hJ2 : (9 : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
    have h45 : (45 : ℝ) ≤ (J : ℝ) ^ 2 * (2 * J - 1) := by nlinarith
    have hL4 : 4 * (J : ℝ) ^ 2 ≤ L * (2 * J - 1) := by
      have a1 : (J : ℝ) ^ 4 * (2 * J - 1) ≤ L * (2 * J - 1) :=
        mul_le_mul_of_nonneg_right hJL (by linarith)
      have a2 : 4 * (J : ℝ) ^ 2 ≤ (J : ℝ) ^ 4 * (2 * J - 1) := by
        have e : (J : ℝ) ^ 4 * (2 * J - 1) = (J : ℝ) ^ 2 * ((J : ℝ) ^ 2 * (2 * J - 1)) := by ring
        rw [e]
        nlinarith
      linarith
    have hLj : L * (j : ℝ) ^ 2 ≤ L * ((J : ℝ) - 1) ^ 2 := mul_le_mul_of_nonneg_left hj2 hLpos.le
    unfold wj
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set A := ⌊L / 4⌋₊ with hA
  have hAle : (A : ℝ) ≤ L / 4 := Nat.floor_le (by positivity)
  have hAge : L / 4 - 1 < A := Nat.sub_one_lt_floor _
  have hcount : ∀ i : ℕ, 1 ≤ i → i ≤ A →
      i ≤ #((range J ×ˢ range m).filter (fun a => zf N L J m a ≤ i)) := by
    intro i hi1 hiA
    have : (i : ℝ) ≤ L / 4 := le_trans (by exact_mod_cast hiA) hAle
    exact count_condition hJ hJL hLN hm i hi1 this
  have hzpos : ∀ a ∈ range J ×ˢ range m, 0 < zf N L J m a := by
    intro a ha
    rw [mem_product] at ha
    have hwN : wj L J a.1 < N := by linarith [hwjA a.1 ha.1]
    exact cz_pos (hwj0 _) hwN (mem_range.mp ha.2)
  obtain ⟨r, hAr, hcr, hall⟩ := exists_r (range J ×ˢ range m) (zf N L J m) hzpos A hcount
  have hAr' : (A : ℝ) ≤ r := by exact_mod_cast hAr
  let Z : Multiset ℝ := (range r).val.map (fun i : ℕ => (i : ℝ) + 1) +
    ((range J ×ˢ range m).filter (fun a => ¬ zf N L J m a ≤ r)).val.map (zf N L J m)
  have hbZ : ∀ x, bZ Z x = (∏ i ∈ range r, (1 - x / ((i : ℝ) + 1))) *
      ∏ a ∈ (range J ×ˢ range m).filter (fun a => ¬ zf N L J m a ≤ r), (1 - x / zf N L J m a) := by
    intro x
    simp only [bZ, Z, Multiset.map_add, Multiset.prod_add, Multiset.map_map]
    rfl
  have hZpos : ∀ x ∈ Z, 0 < x := by
    intro x hx
    simp only [Z, Multiset.mem_add, Multiset.mem_map, Finset.mem_val] at hx
    rcases hx with ⟨i, _, rfl⟩ | ⟨a, ha, rfl⟩
    · positivity
    · exact hzpos a (mem_filter.mp ha).1
  -- the Chebyshev product on `[r, N]`
  have hFl : ∀ x : ℝ, (r : ℝ) ≤ x → x ≤ N →
      ∏ a ∈ range J ×ˢ range m, |1 - x / zf N L J m a| ≤
        2 ^ J * exp (-(m * √(L / N) * (J - 1) / 2)) := by
    intro x hrx hxN
    rw [prod_product]
    calc ∏ j ∈ range J, ∏ k ∈ range m, |1 - x / zf N L J m (j, k)|
        ≤ ∏ j ∈ range J, (2 * exp (-(2 * √(wj L J j / N) * m))) := by
          apply prod_le_prod₀ (fun j _ => prod_nonneg fun k _ => abs_nonneg _)
          intro j hj
          have hwx : wj L J j ≤ x := by linarith [hwjA j hj]
          exact factor_bound (N := N) (w := wj L J j) (hwj0 j) (by linarith [hwjA j hj]) hm1 hwx hxN
      _ = 2 ^ J * exp (-(m * √(L / N) * (J - 1) / 2)) := by
          rw [prod_mul_distrib, prod_const, card_range, ← exp_sum]
          congr 2
          have hsq : ∀ j : ℕ, √(wj L J j / N) = √(L / N) * ((j : ℝ) / (2 * J)) := by
            intro j
            rw [show wj L J j / N = (L / N) * ((j : ℝ) / (2 * J)) ^ 2 by
              unfold wj; first | (field_simp; ring) | field_simp]
            rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
          simp_rw [hsq]
          have e : ∑ j ∈ range J, -(2 * (√(L / N) * ((j : ℝ) / (2 * J))) * m) =
              -(√(L / N) * m / J) * ∑ j ∈ range J, (j : ℝ) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro j _
            ring
          rw [e, sum_range_cast]
          first | (field_simp; ring) | field_simp
  have hG : L + 2 * J ≤ m * √(L / N) * (J - 1) := by
    have e1 : √(N * L) * √(L / N) = L := by
      rw [← sqrt_mul (by positivity)]
      rw [show (N : ℝ) * L * (L / N) = L ^ 2 by first | (field_simp; ring) | field_simp]
      exact sqrt_sq hLpos.le
    have h1 : (1 + 3 / (J : ℝ)) * L / J ≤ m * √(L / N) := by
      have := mul_le_mul_of_nonneg_right hm (sqrt_nonneg (L / N))
      calc (1 + 3 / (J : ℝ)) * L / J = (1 + 3 / (J : ℝ)) * (√(N * L) * √(L / N)) / J := by rw [e1]
        _ = (1 + 3 / (J : ℝ)) * √(N * L) / J * √(L / N) := by ring
        _ ≤ m * √(L / N) := this
    have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ J - 1)
    have key : (1 + 3 / (J : ℝ)) * L / J * (J - 1) - (L + 2 * J) =
        (L * (2 * J - 3) - 2 * J ^ 3) / J ^ 2 := by
      first | (field_simp; ring) | field_simp
    have hnum : 0 ≤ L * (2 * J - 3) - 2 * J ^ 3 := by
      have a1 : (J : ℝ) ^ 4 * (2 * J - 3) ≤ L * (2 * J - 3) :=
        mul_le_mul_of_nonneg_right hJL (by linarith)
      have e : (J : ℝ) ^ 4 * (2 * J - 3) - 2 * J ^ 3 = J ^ 3 * ((2 * J + 1) * (J - 2)) := by ring
      have : 0 ≤ (J : ℝ) ^ 3 * ((2 * J + 1) * (J - 2)) := by
        apply mul_nonneg (by positivity)
        apply mul_nonneg <;> linarith
      linarith
    have := div_nonneg hnum (by positivity : (0 : ℝ) ≤ J ^ 2)
    linarith
  have hFl2 : ∀ x : ℝ, (r : ℝ) ≤ x → x ≤ N →
      (∏ a ∈ range J ×ˢ range m, |1 - x / zf N L J m a|) ^ 2 ≤ exp (-L) := by
    intro x hrx hxN
    have hb := hFl x hrx hxN
    have h0 : 0 ≤ ∏ a ∈ range J ×ˢ range m, |1 - x / zf N L J m a| :=
      prod_nonneg fun _ _ => abs_nonneg _
    have e : (2 : ℝ) ^ J = exp (J * log 2) := by rw [exp_nat_mul, exp_log two_pos]
    have hl2 : (J : ℝ) * log 2 ≤ J := by
      have := log_two_lt_d9
      nlinarith
    calc (∏ a ∈ range J ×ˢ range m, |1 - x / zf N L J m a|) ^ 2
        ≤ (2 ^ J * exp (-(m * √(L / N) * (J - 1) / 2))) ^ 2 := pow_le_pow_left₀ h0 hb 2
      _ = exp ((J * log 2 + -(m * √(L / N) * (J - 1) / 2)) +
            (J * log 2 + -(m * √(L / N) * (J - 1) / 2))) := by
          rw [e, ← exp_add, sq, ← exp_add]
      _ ≤ exp (-L) := by
          apply exp_le_exp.mpr
          linarith
  -- bounds on `b`
  have hb_large : ∀ x : ℝ, (r : ℝ) ≤ x →
      |bZ Z x| ≤ ∏ a ∈ range J ×ˢ range m, |1 - x / zf N L J m a| := by
    intro x hrx
    rw [hbZ, abs_mul, abs_prod, abs_prod,
      ← prod_filter_mul_prod_filter_not (range J ×ˢ range m) (fun a => zf N L J m a ≤ r)]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => abs_nonneg _)
    apply ratio_le (zf N L J m) r ((range J ×ˢ range m).filter (fun a => zf N L J m a ≤ r))
      (fun a ha => hzpos a (mem_filter.mp ha).1) hcr _ x hrx
    intro i hi1 hir
    rw [filter_filter]
    have : (range J ×ˢ range m).filter (fun a => zf N L J m a ≤ r ∧ zf N L J m a ≤ i) =
        (range J ×ˢ range m).filter (fun a => zf N L J m a ≤ i) := by
      apply filter_congr
      intro a _
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨le_trans h (by exact_mod_cast hir), h⟩
    rw [this]
    exact hall i hi1 hir
  have hb_small : ∀ x : ℝ, 0 ≤ x → x ≤ r → |bZ Z x| ≤ 1 := by
    intro x hx0 hxr
    rw [hbZ, abs_mul, abs_prod, abs_prod]
    have h1 := block_le_one r hx0 hxr
    have h2 : ∏ a ∈ (range J ×ˢ range m).filter (fun a => ¬ zf N L J m a ≤ r),
        |1 - x / zf N L J m a| ≤ 1 := by
      apply prod_le_one₀ (fun _ _ => abs_nonneg _)
      intro a ha
      rw [mem_filter] at ha
      have hza : (r : ℝ) < zf N L J m a := not_le.mp ha.2
      have hzp := hzpos a ha.1
      have hq1 : x / zf N L J m a ≤ 1 := by rw [div_le_one hzp]; linarith
      have hq0 : 0 ≤ x / zf N L J m a := div_nonneg hx0 hzp.le
      rw [abs_le]
      constructor <;> linarith
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- conclusions
  refine ⟨Z, hZpos, ?_, ?_, ?_⟩
  · have hc : Multiset.card Z = J * m := by
      have h1 := card_filter_add_card_filter_not (s := range J ×ˢ range m)
        (fun a => zf N L J m a ≤ (r : ℝ))
      rw [hcr, card_product, card_range, card_range] at h1
      simp only [Z, Multiset.card_add, Multiset.card_map, Finset.card_val, card_range]
      exact h1
    rw [hc]
    push_cast
    have := mul_le_mul_of_nonneg_left hmlt.le hJpos.le
    calc (J : ℝ) * m ≤ J * ((1 + 3 / (J : ℝ)) * √(N * L) / J + 1) := this
      _ = (1 + 3 / J) * √(N * L) + J := by
          rw [mul_add, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hJpos.ne']
  · intro x hx0 hxN
    have h1x : 1 - x / N ≤ 1 := by
      have : 0 ≤ x / N := by positivity
      linarith
    have hb2 : bZ Z x ^ 2 ≤ 1 := by
      rcases le_total x r with hxr | hrx
      · rw [← sq_abs]
        calc |bZ Z x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb_small x hx0 hxr) 2
          _ = 1 := one_pow 2
      · have h2 : bZ Z x ^ 2 ≤ (∏ a ∈ range J ×ˢ range m, |1 - x / zf N L J m a|) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb_large x hrx) 2
        have h3 : exp (-L) ≤ 1 := by
          rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
        linarith [hFl2 x hrx hxN]
    calc (1 - x / N) * bZ Z x ^ 2 ≤ 1 * 1 := mul_le_mul h1x hb2 (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro k hk
    rw [mem_Icc] at hk
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk.2
    have h1k' : 1 - (k : ℝ) / N ≤ 1 := by
      have : 0 ≤ (k : ℝ) / N := by positivity
      linarith
    by_cases hkr : k ≤ r
    · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hzero : bZ Z k = 0 := by
        rw [hbZ]
        apply mul_eq_zero_of_left
        apply prod_eq_zero (mem_range.mpr (show k - 1 < r by omega))
        have : ((k - 1 : ℕ) : ℝ) + 1 = k := by rw [Nat.cast_sub hk.1]; push_cast; ring
        rw [this, div_self hk0, sub_self]
      rw [hzero, zero_pow two_ne_zero, mul_zero]
      exact (exp_pos _).le
    · push_neg at hkr
      have hrk : (r : ℝ) ≤ k := by exact_mod_cast hkr.le
      have hb2 : bZ Z k ^ 2 ≤ (∏ a ∈ range J ×ˢ range m, |1 - (k : ℝ) / zf N L J m a|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb_large k hrk) 2
      calc (1 - (k : ℝ) / N) * bZ Z k ^ 2 ≤ 1 * bZ Z k ^ 2 :=
            mul_le_mul_of_nonneg_right h1k' (sq_nonneg _)
        _ ≤ exp (-L) := by rw [one_mul]; exact le_trans hb2 (hFl2 k hrk hkN)

/-! ## Theorem 2 -/

/-- Theorem 2 with a free parameter `J`. -/
theorem upper_bound_J {N : ℕ} (hQ : QSVTRealization N) {L : ℝ} {J : ℕ} (hJ : 3 ≤ J)
    (hJL : (J : ℝ) ^ 4 ≤ L) (hLN : L ≤ N) :
    ∃ ph : List (ℝ × ℝ), (ph.length : ℝ) ≤ (1 + 3 / J) * √(N * L) + J ∧
      ∀ k ∈ Icc 1 N, failProb N k ph ≤ exp (-L) := by
  obtain ⟨Z, hZ, hcard, hsup, hfail⟩ := poly_exists hJ hJL hLN
  obtain ⟨ph, hlen, hph⟩ := hQ Z hZ hsup
  exact ⟨ph, by rw [hlen]; exact hcard, fun k hk => le_trans (hph k hk) (hfail k hk)⟩

/-- Theorem 2: for `81 ≤ L ≤ N` a phase sequence of length at most `√(NL)(1 + 5 L^{-1/4})` fails with
probability at most `e^{-L}` for every number `k ≥ 1` of marked items. -/
theorem upper_bound {N : ℕ} (hQ : QSVTRealization N) {L : ℝ} (hL : 81 ≤ L) (hLN : L ≤ N) :
    ∃ ph : List (ℝ × ℝ), (ph.length : ℝ) ≤ √(N * L) * (1 + 5 / √(√L)) ∧
      ∀ k ∈ Icc 1 N, failProb N k ph ≤ exp (-L) := by
  set u := √(√L) with hu
  have hL0 : 0 ≤ L := by linarith
  have hu0 : 0 ≤ u := sqrt_nonneg _
  have hu2 : u ^ 2 = √L := sq_sqrt (sqrt_nonneg L)
  have hu4 : u ^ 4 = L := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, sq_sqrt hL0]
  have hu3 : 3 ≤ u := by
    by_contra h
    push_neg at h
    have h9 : u ^ 2 < 9 := by nlinarith
    have : u ^ 4 < 81 := by nlinarith [sq_nonneg (u ^ 2)]
    linarith
  set J := ⌊u⌋₊ with hJdef
  have hJu : (J : ℝ) ≤ u := Nat.floor_le hu0
  have hJu' : u < J + 1 := Nat.lt_floor_add_one u
  have hJ3 : 3 ≤ J := Nat.le_floor (by exact_mod_cast hu3)
  have hJ0 : (3 : ℝ) ≤ J := by exact_mod_cast hJ3
  have hJL : (J : ℝ) ^ 4 ≤ L := by rw [← hu4]; exact pow_le_pow_left₀ (Nat.cast_nonneg J) hJu 4
  obtain ⟨ph, hlen, hph⟩ := upper_bound_J hQ hJ3 hJL hLN
  refine ⟨ph, le_trans hlen ?_, hph⟩
  have hupos : 0 < u := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNL : 0 ≤ √(N * L) := sqrt_nonneg _
  have h1 : 3 / (J : ℝ) ≤ 4 / u := by
    rw [div_le_div_iff₀ (by linarith) hupos]; linarith
  have h2 : (J : ℝ) ≤ √(N * L) / u := by
    rw [le_div_iff₀ hupos]
    have hJu2 : (J : ℝ) * u ≤ u ^ 2 := by nlinarith
    have : √L ≤ √(N * L) := sqrt_le_sqrt (by nlinarith)
    linarith
  have h3 := mul_le_mul_of_nonneg_right h1 hNL
  calc (1 + 3 / (J : ℝ)) * √(N * L) + J ≤ (1 + 4 / u) * √(N * L) + √(N * L) / u := by linarith
    _ = √(N * L) * (1 + 5 / u) := by first | (field_simp; ring) | field_simp

/-- Theorem 2 in the range `(ln N)² ≤ L ≤ N/(8 (ln N)⁴)`, `N ≥ 8104`, with length at most
`√(NL)(1 + 5/√(ln N))`. -/
theorem upper_bound_log {N : ℕ} (hQ : QSVTRealization N) (hN : 8104 ≤ N) {L : ℝ}
    (hL1 : log N ^ 2 ≤ L) (hL2 : L ≤ N / (8 * log N ^ 4)) :
    ∃ ph : List (ℝ × ℝ), (ph.length : ℝ) ≤ √(N * L) * (1 + 5 / √(log N)) ∧
      ∀ k ∈ Icc 1 N, failProb N k ph ≤ exp (-L) := by
  have hN' : (8104 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog9 : 9 ≤ log N := by
    rw [le_log_iff_exp_le (by linarith)]
    have h := exp_one_lt_d9
    have e : exp 9 = exp 1 ^ 9 := by rw [← exp_nat_mul]; norm_num
    rw [e]
    have h1 : exp 1 ^ 9 ≤ (2.7182818286 : ℝ) ^ 9 := pow_le_pow_left₀ (exp_pos 1).le h.le 9
    have h2 : (2.7182818286 : ℝ) ^ 9 ≤ 8104 := by norm_num
    linarith
  have hL81 : 81 ≤ L := by nlinarith
  have hLN : L ≤ N := by
    have h1 : 1 ≤ 8 * log N ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hlog9 4]
    calc L ≤ N / (8 * log N ^ 4) := hL2
      _ ≤ N := div_le_self (by positivity) h1
  obtain ⟨ph, hlen, hph⟩ := upper_bound hQ hL81 hLN
  refine ⟨ph, le_trans hlen ?_, hph⟩
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have h1 : √(log N) ≤ √(√L) := by
    apply sqrt_le_sqrt
    have : log N = √(log N ^ 2) := by rw [sqrt_sq (by linarith)]
    rw [this]
    exact sqrt_le_sqrt hL1
  have h2 : 0 < √(log N) := sqrt_pos.mpr (by linarith)
  have : 5 / √(√L) ≤ 5 / √(log N) := div_le_div_of_nonneg_left (by norm_num) h2 h1
  linarith

/-! ## Non-vacuity -/

lemma failProb_nil {N k : ℕ} (hk : k ≤ N) (hN : 0 < N) : failProb N k [] = 1 - (k : ℝ) / N := by
  have hs : finalState N k [] 1 = ((√(1 - (k : ℝ) / N) : ℝ) : ℂ) := by
    simp [finalState, sVec]
  have h : 0 ≤ 1 - (k : ℝ) / N := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hN)]
    exact_mod_cast hk
  rw [failProb, hs, Complex.normSq_ofReal, mul_self_sqrt h]

/-- The hypothesis `QSVTRealization N` holds for the constant polynomial `b = 1` with no phases. -/
theorem qsvtRealization_nil {N : ℕ} (hN : 0 < N) :
    ∃ ph : List (ℝ × ℝ), ph.length = Multiset.card (0 : Multiset ℝ) ∧
      ∀ k ∈ Icc 1 N, failProb N k ph ≤ (1 - (k : ℝ) / N) * bZ 0 k ^ 2 :=
  ⟨[], rfl, fun k hk => by rw [failProb_nil (mem_Icc.mp hk).2 hN]; simp [bZ]⟩

/-- With no phases the failure probability at `k = 1` exceeds `e^{-L}` for `L ≥ 1`. -/
theorem failProb_nil_gt {N : ℕ} (hN : 2 ≤ N) {L : ℝ} (hL : 1 ≤ L) : exp (-L) < failProb N 1 [] := by
  rw [failProb_nil (by omega) (by omega)]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 / (N : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN'
  have h2 : exp (-L) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
  have h3 : exp (-1) < 1 / 2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt two_pos (by linarith [exp_one_gt_d9])
  push_cast
  linarith

/-- The polynomial of `poly_exists` is not constant: a constant `b = 1` violates the failure bound. -/
theorem poly_exists_content {N : ℕ} (hN : 2 ≤ N) {L : ℝ} (hL : 1 ≤ L) {Z : Multiset ℝ}
    (hfail : ∀ k ∈ Icc 1 N, (1 - (k : ℝ) / N) * bZ Z k ^ 2 ≤ exp (-L)) : Z ≠ 0 := by
  intro hZ
  have h1 := hfail 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [hZ] at h1
  have h := failProb_nil_gt hN hL
  rw [failProb_nil (by omega) (by omega)] at h
  simp only [bZ, Multiset.map_zero, Multiset.prod_zero, one_pow, mul_one] at h1
  linarith

/-- The parameter range of `upper_bound_log` is nonempty: `N = 10^10`, `L = 1000`. -/
theorem upper_bound_log_admissible :
    ∃ (N : ℕ) (L : ℝ), 8104 ≤ N ∧ log N ^ 2 ≤ L ∧ L ≤ N / (8 * log N ^ 4) := by
  refine ⟨10 ^ 10, 1000, by norm_num, ?_⟩
  have hX : (((10 ^ 10 : ℕ) : ℝ)) = (10 : ℝ) ^ 10 := by norm_num
  rw [hX]
  have hpos : 0 < log ((10 : ℝ) ^ 10) := log_pos (by norm_num)
  have hle : log ((10 : ℝ) ^ 10) ≤ 24 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have e : exp 24 = exp 1 ^ 24 := by rw [← exp_nat_mul]; norm_num
    rw [e]
    have h := exp_one_gt_d9
    have h1 : (2.7182818283 : ℝ) ^ 24 ≤ exp 1 ^ 24 := pow_le_pow_left₀ (by norm_num) h.le 24
    have h2 : (10 : ℝ) ^ 10 ≤ (2.7182818283 : ℝ) ^ 24 := by norm_num
    exact le_trans h2 h1
  have h4 : log ((10 : ℝ) ^ 10) ^ 4 ≤ 24 ^ 4 := pow_le_pow_left₀ hpos.le hle 4
  norm_num at h4
  constructor
  · nlinarith
  · rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hpos 4))]
    norm_num
    linarith

/-- The parameter range of `upper_bound` is nonempty. -/
theorem upper_bound_admissible : (81 : ℝ) ≤ 81 ∧ (81 : ℝ) ≤ ((81 : ℕ) : ℝ) := by norm_num

end SmallErrorSearch.UB
