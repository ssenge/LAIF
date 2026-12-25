import Mathlib

/-!
# The one-long-job family for the smoothness multiple of MRC_R

For `R > 2`, `n > R` jobs and a long job of size `L > 1` followed by `n - 1` unit jobs, the total completion time
of the algorithm Maximal Robust Commitment on this instance is `costF R n L = (n-1) T + L + n - 1` with
`T = R n (n-1) / (2 (n-R))` (derived by hand from Algorithm 1 and checked by exact simulation; the run itself is
the model statement of this file and is not formalized). `optF` is the optimum and `etaF` the inversion error.

Results proved here (pure algebra over the reals):
* `identity`: `cost - c opt - K* eta = - K* T - (K* (n-1) + c - 1) (L - L0)` with `K* = (R - c)/(R - 2)`;
* `ratio_at_L0`: at `L = L0 = T - (n-1)`, `(cost - c opt)/eta = K* (R-2) n / ((R-2) n + R)`;
* `exists_violation`: for every `K < K*` some instance has `cost > c opt + K eta`.
-/

namespace MrcSmoothness

noncomputable section

/-- `T = R n (n-1) / (2 (n-R))`, the time at which all unit jobs complete. -/
def Tt (R n : ℝ) : ℝ := R * n * (n - 1) / (2 * (n - R))

/-- `L0 = T - (n-1)`, the boundary of the regime. -/
def L0 (R n : ℝ) : ℝ := Tt R n - (n - 1)

/-- Closed form of the total completion time of the run on `(L, 1, ..., 1)`. -/
def costF (R n L : ℝ) : ℝ := (n - 1) * Tt R n + L + n - 1

/-- Optimum: unit jobs first, then the long job. -/
def optF (n L : ℝ) : ℝ := n * (n - 1) / 2 + (n - 1) + L

/-- Inversion error: all `n - 1` pairs `(long job, unit job)` are inverted. -/
def etaF (n L : ℝ) : ℝ := (n - 1) * (L - 1)

/-- `K* = (R - c)/(R - 2)`. -/
def Kstar (R c : ℝ) : ℝ := (R - c) / (R - 2)

theorem identity {R c n L : ℝ} (hR : 2 < R) (hn : R < n) :
    costF R n L - c * optF n L - Kstar R c * etaF n L
      = - Kstar R c * Tt R n - (Kstar R c * (n - 1) + c - 1) * (L - L0 R n) := by
  have h1 : R - 2 ≠ 0 := by linarith
  have h2 : n - R ≠ 0 := by linarith
  unfold costF optF etaF Kstar L0 Tt
  field_simp
  ring

theorem ratio_at_L0 {R c n : ℝ} (hR : 2 < R) (hn : R < n) (hc : c ≠ R) :
    (costF R n (L0 R n) - c * optF n (L0 R n)) / etaF n (L0 R n)
      = Kstar R c * ((R - 2) * n) / ((R - 2) * n + R) := by
  have h1 : R - 2 ≠ 0 := by linarith
  have h2 : n - R ≠ 0 := by linarith
  have h3 : n - 1 ≠ 0 := by linarith
  have h4 : (R - 2) * n + R ≠ 0 := by nlinarith
  have h5 : etaF n (L0 R n) ≠ 0 := by
    unfold etaF L0 Tt
    have : (R * n * (n - 1) / (2 * (n - R)) - (n - 1) - 1) = n * ((R - 2) * n + R) / (2 * (n - R)) := by
      field_simp
      ring
    rw [this]
    have hnpos : 0 < n := by linarith
    have : 0 < n * ((R - 2) * n + R) / (2 * (n - R)) := by
      apply div_pos
      · apply mul_pos hnpos; nlinarith
      · linarith
    exact mul_ne_zero h3 this.ne'
  rw [div_eq_div_iff h5 h4]
  unfold costF optF etaF Kstar L0 Tt
  field_simp
  ring

/-- Violation for every real `n` that is large enough. -/
theorem violation_aux {R c K N : ℝ} (hR : 2 < R) (hK : K < Kstar R c) (hN1 : R + 1 ≤ N)
    (hN2 : K * R / ((Kstar R c - K) * (R - 2)) + 1 ≤ N) :
    R < N ∧ 1 < L0 R N ∧ c * optF N (L0 R N) + K * etaF N (L0 R N) < costF R N (L0 R N) := by
  have hKR : 0 < Kstar R c - K := by linarith
  have hR2 : 0 < R - 2 := by linarith
  have hnR : R < N := by linarith
  refine ⟨hnR, ?_, ?_⟩
  · have hnpos : 0 < N := by linarith
    unfold L0 Tt
    have h2 : N - R ≠ 0 := by linarith
    have : R * N * (N - 1) / (2 * (N - R)) - (N - 1) - 1 = N * ((R - 2) * N + R) / (2 * (N - R)) := by
      field_simp
      ring
    have hpos : 0 < N * ((R - 2) * N + R) / (2 * (N - R)) := by
      apply div_pos
      · apply mul_pos hnpos; nlinarith
      · linarith
    linarith
  · have hNgt : K * R / ((Kstar R c - K) * (R - 2)) < N := by linarith
    have hden : 0 < (Kstar R c - K) * (R - 2) := mul_pos hKR hR2
    have hKN : K * R < N * ((Kstar R c - K) * (R - 2)) := by
      rw [div_lt_iff₀ hden] at hNgt
      linarith
    have h1 := identity (c := c) (L := L0 R N) hR hnR
    have h2 : L0 R N - L0 R N = 0 := sub_self _
    rw [h2, mul_zero, sub_zero] at h1
    have hT : Tt R N = R * N * (N - 1) / (2 * (N - R)) := rfl
    have hη : etaF N (L0 R N) = (N - 1) * (N * ((R - 2) * N + R) / (2 * (N - R))) := by
      unfold etaF L0 Tt
      have h2' : N - R ≠ 0 := by linarith
      have : R * N * (N - 1) / (2 * (N - R)) - (N - 1) - 1 = N * ((R - 2) * N + R) / (2 * (N - R)) := by
        field_simp
        ring
      rw [this]
    have hpos : 0 < (Kstar R c - K) * etaF N (L0 R N) - Kstar R c * Tt R N := by
      rw [hη, hT]
      have hN0 : 0 < N := by linarith
      have hN1' : 0 < N - 1 := by linarith
      have hD : 0 < 2 * (N - R) := by linarith
      have key : (Kstar R c - K) * ((N - 1) * (N * ((R - 2) * N + R) / (2 * (N - R))))
            - Kstar R c * (R * N * (N - 1) / (2 * (N - R)))
          = (N * (N - 1) / (2 * (N - R))) * ((Kstar R c - K) * ((R - 2) * N) - K * R) := by
        have h2' : N - R ≠ 0 := by linarith
        field_simp
        ring
      rw [key]
      apply mul_pos
      · positivity
      · nlinarith
    linarith

/-- Every multiple `K < K*` fails for some instance of the family (real parameter `n`). -/
theorem exists_violation {R c K : ℝ} (hR : 2 < R) (hK : K < Kstar R c) :
    ∃ n : ℝ, R < n ∧ 1 < L0 R n ∧
      c * optF n (L0 R n) + K * etaF n (L0 R n) < costF R n (L0 R n) :=
  ⟨max (R + 1) (K * R / ((Kstar R c - K) * (R - 2)) + 1),
    violation_aux hR hK (le_max_left _ _) (le_max_right _ _)⟩

/-- The same with a natural number of jobs `m`. -/
theorem exists_violation_nat {R c K : ℝ} (hR : 2 < R) (hK : K < Kstar R c) :
    ∃ m : ℕ, R < (m : ℝ) ∧ 1 < L0 R m ∧
      c * optF m (L0 R m) + K * etaF m (L0 R m) < costF R m (L0 R m) := by
  set N : ℝ := max (R + 1) (K * R / ((Kstar R c - K) * (R - 2)) + 1) with hN
  refine ⟨⌈N⌉₊, ?_⟩
  exact violation_aux hR hK ((le_max_left _ _).trans (Nat.le_ceil N))
    ((le_max_right _ _).trans (Nat.le_ceil N))

/-- At `K = K*` the bound holds exactly on the family for `L ≥ L0` (so the threshold `K*` of
`exists_violation` is sharp for the family). -/
theorem holds_at_Kstar {R c n L : ℝ} (hR : 2 < R) (hn : R < n) (hc1 : 1 ≤ c) (hcR : c < R)
    (hL : L0 R n ≤ L) :
    costF R n L ≤ c * optF n L + Kstar R c * etaF n L := by
  have hK : 0 < Kstar R c := div_pos (by linarith) (by linarith)
  have hT : 0 < Tt R n := by
    unfold Tt
    apply div_pos
    · have : 0 < n := by linarith
      have : 0 < n - 1 := by linarith
      positivity
    · linarith
  have h1 := identity (c := c) (L := L) hR hn
  have h2 : 0 ≤ (Kstar R c * (n - 1) + c - 1) * (L - L0 R n) :=
    mul_nonneg (by nlinarith) (by linarith)
  have h3 := mul_pos hK hT
  linarith

/-- Non-vacuity: the family exists (`R = 3`, `n = 10`, an `L` above `L0`) and has a positive inversion error. -/
theorem family_nonvacuous : ∃ R n L : ℝ, 2 < R ∧ R < n ∧ L0 R n < L ∧ 0 < etaF n L := by
  refine ⟨3, 10, L0 3 10 + 1, by norm_num, by norm_num, by linarith, ?_⟩
  unfold etaF L0 Tt
  norm_num

end

end MrcSmoothness
