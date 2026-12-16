import U02C2_Small

/-!
# Corollary 2 of the collision-listing row

Upper bound `Õ(N^(2/3) K^(1/3))` for `K`-promised functions with `1 ≤ K ≤ N^(2/5)`, from the promise version of
Theorem 1 taken as a named statement, and the lower bound `Ω(N^(2/3) K^(1/3))` on the number of queries, from
the cited lower bound for disjoint collisions of a random function, taken as a named statement.
-/

namespace U02C2

open Finset CollListMain

/-! ### Upper bound -/

/-- A listing algorithm for functions `[N] → [M]` with an expected running time on every input. -/
structure ListAlg (N M : ℕ) where
  law : (Fin N → Fin M) → PMF (Out N)
  time : (Fin N → Fin M) → ℝ

/-- Theorem 1 of the collision-listing paper (promise version), used as a named statement: one algorithm for
all `N`, `M`, not given the number of collisions, lists all classes of every function whose classes all have
two elements, correctly with probability at least `2/3`, in expected time at most
`C (log N)^a (N^(2/3) (1 + k)^(1/3) + N^(1/2) k^(3/4))` where `k` is the number of colliding pairs. -/
def PromiseTheorem1 : Prop :=
  ∃ (alg : ∀ N M : ℕ, ListAlg N M) (C : ℝ) (a : ℕ), 0 < C ∧
    ∀ (N M : ℕ) [NeZero M] (f : Fin N → Fin M), 2 ≤ N → (∀ c ∈ classes f, c.card = 2) →
      (2:ℝ)/3 ≤ ((alg N M).law f (classes f)).toReal ∧
      (alg N M).time f ≤ C * Real.log N ^ a *
        ((N:ℝ) ^ ((2:ℝ)/3) * (1 + (Z f : ℝ)) ^ ((1:ℝ)/3) + Real.sqrt N * (Z f : ℝ) ^ ((3:ℝ)/4))

/-- Corollary 2, upper bound. -/
def Cor2Upper : Prop :=
  ∃ (alg : ∀ N M : ℕ, ListAlg N M) (C : ℝ) (a : ℕ), 0 < C ∧
    ∀ (N M K : ℕ) [NeZero M] (f : Fin N → Fin M), 2 ≤ N → 1 ≤ K → (K:ℝ) ≤ (N:ℝ) ^ ((2:ℝ)/5) →
      Promised K f →
      (2:ℝ)/3 ≤ ((alg N M).law f (classes f)).toReal ∧
      (alg N M).time f ≤ C * Real.log N ^ a * ((N:ℝ) ^ ((2:ℝ)/3) * (K:ℝ) ^ ((1:ℝ)/3))

theorem cor2_upper_of (h : PromiseTheorem1) : Cor2Upper := by
  obtain ⟨alg, C, a, hC, H⟩ := h
  refine ⟨alg, 4 * C, a, by positivity, ?_⟩
  intro N M K _ f hN hK hKN hP
  obtain ⟨hc, ht⟩ := H N M f hN hP.1
  refine ⟨hc, ?_⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hZK : (Z f : ℝ) ≤ K := by exact_mod_cast hP.2
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hpos : 0 ≤ C * Real.log N ^ a := by positivity
  have hsum := cor2_stage_sum hN1 hKr hKN
  have e1 : (1 + (Z f : ℝ)) ^ ((1:ℝ)/3) ≤ ((K:ℝ) + 1) ^ ((1:ℝ)/3) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have e2 : (Z f : ℝ) ^ ((3:ℝ)/4) ≤ ((K:ℝ) + 1) ^ ((3:ℝ)/4) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hN23 : (0:ℝ) ≤ (N:ℝ) ^ ((2:ℝ)/3) := by positivity
  have hsq : (0:ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hF : (N:ℝ) ^ ((2:ℝ)/3) * (1 + (Z f : ℝ)) ^ ((1:ℝ)/3) + Real.sqrt N * (Z f : ℝ) ^ ((3:ℝ)/4) ≤
      4 * ((N:ℝ) ^ ((2:ℝ)/3) * (K:ℝ) ^ ((1:ℝ)/3)) := by
    nlinarith [mul_le_mul_of_nonneg_left e1 hN23, mul_le_mul_of_nonneg_left e2 hsq]
  calc (alg N M).time f ≤ _ := ht
    _ ≤ C * Real.log N ^ a * (4 * ((N:ℝ) ^ ((2:ℝ)/3) * (K:ℝ) ^ ((1:ℝ)/3))) :=
        mul_le_mul_of_nonneg_left hF hpos
    _ = _ := by ring

/-! ### Lower bound -/

theorem K_le_N_of {N K : ℕ} (hN : 1 ≤ N) (h : K ^ 5 ≤ N ^ 2) : K ≤ N := by
  by_contra hc
  push_neg at hc
  have h1 : N ^ 5 < K ^ 5 := Nat.pow_lt_pow_left hc (by norm_num)
  have h2 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right hN (by norm_num)
  omega

/-- Corollary 2, lower bound: there is a constant `c₁ > 0`, depending only on the constant of the cited statement,
such that every algorithm of the query model that lists every `K`-promised function correctly with probability
at least `2/3` makes at least `c₁ N^(2/3) K^(1/3)` queries, for `N ≥ 2`, `1 ≤ K ≤ N^(2/5)`,
`M = ⌈N²/K⌉`. -/
def Cor2Lower (Adm : AlgModel) : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (N M K T : ℕ) [NeZero M] (law : (Fin N → Fin M) → PMF (Out N)),
    2 ≤ N → 1 ≤ K → (K:ℝ) ≤ (N:ℝ) ^ ((2:ℝ)/5) → M = ⌈(N:ℝ) ^ 2 / K⌉₊ → Adm N M T law →
    (∀ f, Promised K f → (2:ℝ)/3 ≤ (law f (classes f)).toReal) →
    c₁ * ((N:ℝ) ^ ((2:ℝ)/3) * (K:ℝ) ^ ((1:ℝ)/3)) ≤ T

theorem cor2_lower_of {Adm : AlgModel} (hzero : ZeroQuery Adm) {c₀ : ℝ} (hLZ : LiuZhandry Adm c₀) :
    Cor2Lower Adm := by
  refine ⟨min (c₀ / 16) (1 / 10000), lt_min (by have := hLZ.1; positivity) (by norm_num), ?_⟩
  intro N M K T _ law hN hK hKN hM hA hcorr
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- integer forms of the parameter relations
  have hK5 : K ^ 5 ≤ N ^ 2 := by
    have h1 : (K:ℝ) ^ 5 ≤ ((N:ℝ) ^ ((2:ℝ)/5)) ^ 5 := pow_le_pow_left₀ hKr.le hKN 5
    have h2 : ((N:ℝ) ^ ((2:ℝ)/5)) ^ 5 = (N:ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    exact_mod_cast h1.trans h2.le
  have hM1 : N ^ 2 ≤ M * K := by
    have : (N:ℝ) ^ 2 / K ≤ M := by rw [hM]; exact Nat.le_ceil _
    rw [div_le_iff₀ hKr] at this
    exact_mod_cast this
  have hM2 : M * K < N ^ 2 + K := by
    have : (M:ℝ) < (N:ℝ) ^ 2 / K + 1 := by rw [hM]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (M:ℝ) * K < (N:ℝ) ^ 2 + K := by
      calc (M:ℝ) * K < ((N:ℝ) ^ 2 / K + 1) * K := by gcongr
        _ = (N:ℝ) ^ 2 + K := by field_simp
    exact_mod_cast h2
  have hKN' : K ≤ N := K_le_N_of (by omega) hK5
  have hNM : N ≤ M := by
    have h3 : N * N ≤ M * N := by
      calc N * N = N ^ 2 := by ring
        _ ≤ M * K := hM1
        _ ≤ M * N := Nat.mul_le_mul_left _ hKN'
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hX : 0 ≤ (N:ℝ) ^ ((2:ℝ)/3) * (K:ℝ) ^ ((1:ℝ)/3) := by positivity
  by_cases hbig : 100000 ≤ N
  · have hreg : Reg N M K := ⟨hbig, hK, hK5, hM1, hM2⟩
    have := lower_large hLZ hreg law hA hcorr
    calc min (c₀ / 16) (1 / 10000) * _ ≤ c₀ / 16 * _ := mul_le_mul_of_nonneg_right (min_le_left _ _) hX
      _ ≤ T := this
  · push_neg at hbig
    have hT1 := one_query hzero hN hNM hK law hA hcorr
    have hT1r : (1:ℝ) ≤ T := by exact_mod_cast hT1
    -- N^(2/3) K^(1/3) ≤ N^(4/5) ≤ 10^4
    have hK3 : (K:ℝ) ^ ((1:ℝ)/3) ≤ ((N:ℝ) ^ ((2:ℝ)/5)) ^ ((1:ℝ)/3) :=
      Real.rpow_le_rpow hKr.le hKN (by norm_num)
    have hK3' : ((N:ℝ) ^ ((2:ℝ)/5)) ^ ((1:ℝ)/3) = (N:ℝ) ^ ((2:ℝ)/15) := by
      rw [← Real.rpow_mul hN0.le]; norm_num
    have hX1 : (N:ℝ) ^ ((2:ℝ)/3) * (K:ℝ) ^ ((1:ℝ)/3) ≤ (N:ℝ) ^ ((4:ℝ)/5) := by
      calc _ ≤ (N:ℝ) ^ ((2:ℝ)/3) * (N:ℝ) ^ ((2:ℝ)/15) := by
            rw [← hK3']; exact mul_le_mul_of_nonneg_left hK3 (by positivity)
        _ = _ := by rw [← Real.rpow_add hN0]; norm_num
    have hN5 : (N:ℝ) ≤ 100000 := by exact_mod_cast hbig.le
    have hX2 : (N:ℝ) ^ ((4:ℝ)/5) ≤ 10000 := by
      calc (N:ℝ) ^ ((4:ℝ)/5) ≤ (100000:ℝ) ^ ((4:ℝ)/5) :=
            Real.rpow_le_rpow hN0.le hN5 (by norm_num)
        _ = 10000 := by
            have : (100000:ℝ) = (10:ℝ) ^ (5:ℝ) := by norm_num
            rw [this, ← Real.rpow_mul (by norm_num)]
            norm_num
    calc min (c₀ / 16) (1 / 10000) * _ ≤ 1 / 10000 * _ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hX
      _ ≤ 1 / 10000 * 10000 := by
          apply mul_le_mul_of_nonneg_left (hX1.trans hX2) (by norm_num)
      _ = 1 := by norm_num
      _ ≤ T := hT1r

/-- Corollary 2 of the collision-listing paper: the upper bound from the promise version of Theorem 1 and the lower
bound from the cited bound for disjoint collisions, in the query model `Adm`. -/
theorem corollary2 (hT1 : PromiseTheorem1) {Adm : AlgModel} (hzero : ZeroQuery Adm) {c₀ : ℝ}
    (hLZ : LiuZhandry Adm c₀) : Cor2Upper ∧ Cor2Lower Adm :=
  ⟨cor2_upper_of hT1, cor2_lower_of hzero hLZ⟩

end U02C2
