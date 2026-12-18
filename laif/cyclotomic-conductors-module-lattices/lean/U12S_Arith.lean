import Mathlib
import CycB
import CycE
import CycG
import U12M_Cost

/-!
# Theorem 11(a): arithmetic of the proof

The module `R^k` is written in the coordinates of the power basis: `k` vectors of `n = phi(c)` integer
coefficients, and `R_q^d` by the coefficients modulo `q`.  A matrix `A` over `R_q` gives an additive map
`y -> A y` from `R^k` to `R_q^d`; the statements below hold for every additive map.

Proved here:
* the kernel of an additive map to `R_q^d` has index between `1` and `q^(d n)`;
* with the determinant of a sublattice of finite index equal to the index times that of `R^k`, the
  normalized determinant of the kernel is at most `nu q^(d/k)`;
* the first nonzero term `X` of the canonical filtration of the kernel has `nu <= nd(X) <= nu q^(d/k)`;
* the numbers `varsigma`, `tau`, `tau'` of the width step exist, with `lambda / nu'` in place of `lambda`;
* the arithmetic of the cost bound: `kn <= m*^2` and the sum of the primitive costs stays below
  `2^{C' log^2 m*} beta^{C'}`.
-/

noncomputable section

open Real

namespace U12S

/-- `R^k` in the coordinates of the power basis. -/
abbrev RK (k n : ℕ) : Type := Fin k → Fin n → ℤ

/-- `R_q^d` in the coordinates of the power basis. -/
abbrev RQ (d n q : ℕ) : Type := Fin d → Fin n → ZMod q

/-! ## 1. The kernel has index at most `q^(d n)` -/

theorem kernel_index {k n d q : ℕ} [NeZero q] (φ : RK k n →+ RQ d n q) :
    0 < φ.ker.index ∧ φ.ker.index ≤ q ^ (d * n) := by
  have h1 : φ.ker.index = Nat.card φ.range := by
    first
      | exact AddSubgroup.index_ker φ
      | exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  have h3 : Nat.card (RQ d n q) = q ^ (d * n) := by
    have : Fintype.card (RQ d n q) = (q ^ n) ^ d := by
      simp [RQ, Fintype.card_fun, ZMod.card]
    rw [Nat.card_eq_fintype_card, this]
    ring
  have h2 : Nat.card φ.range ≤ Nat.card (RQ d n q) :=
    Nat.card_le_card_of_injective (fun x : φ.range => (x : RQ d n q)) Subtype.val_injective
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact Nat.card_pos
  · rw [h1]
    exact h2.trans h3.le

/-- `nu * idx^(1/(k n)) <= nu * q^(d/k)` when `idx <= q^(d n)`. -/
theorem nd_ker_le {k n d q idx : ℕ} (hk : 0 < k) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    (hidx : idx ≤ q ^ (d * n)) :
    ν * (idx : ℝ) ^ ((1 : ℝ) / (k * n)) ≤ ν * (q : ℝ) ^ ((d : ℝ) / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (idx : ℝ) ≤ (q : ℝ) ^ (d * n) := by exact_mod_cast hidx
  have h2 : (idx : ℝ) ^ ((1 : ℝ) / (k * n)) ≤ ((q : ℝ) ^ (d * n)) ^ ((1 : ℝ) / (k * n)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
  have h3 : ((q : ℝ) ^ (d * n)) ^ ((1 : ℝ) / (k * n)) = (q : ℝ) ^ ((d : ℝ) / k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    field_simp <;> ring
  exact mul_le_mul_of_nonneg_left (h2.trans h3.le) hν.le

/-! ## 2. The interval for `lambda = nd(X)` -/

variable {k n : ℕ}

/-- The determinant of a sublattice of finite index is the index times the determinant of `R^k`, whose
normalized determinant is `nu`: `nd(L) = nu * [R^k : L]^(1/(k n))`. -/
def NdIndex (ν : ℝ) (nd : AddSubgroup (RK k n) → ℝ) : Prop :=
  ∀ L : AddSubgroup (RK k n), L.index ≠ 0 → nd L = ν * (L.index : ℝ) ^ ((1 : ℝ) / (k * n))

/-- `R^k` is semistable of normalized determinant `nu`: every nonzero module sublattice `L` (predicate
`St`) has `nd(L) >= nu`.  It is an orthogonal sum of rank one module lattices, which are semistable. -/
def RkSemistable (ν : ℝ) (nd : AddSubgroup (RK k n) → ℝ) (St : AddSubgroup (RK k n) → Prop) : Prop :=
  ∀ L : AddSubgroup (RK k n), St L → L ≠ ⊥ → ν ≤ nd L

/-- `X` is the first nonzero term of the canonical filtration of `M`: a nonzero module sublattice of `M`
of least normalized determinant. -/
def FirstTerm (nd : AddSubgroup (RK k n) → ℝ) (St : AddSubgroup (RK k n) → Prop)
    (M X : AddSubgroup (RK k n)) : Prop :=
  X ≤ M ∧ St X ∧ X ≠ ⊥ ∧ ∀ L : AddSubgroup (RK k n), St L → L ≤ M → L ≠ ⊥ → nd X ≤ nd L

theorem lambda_interval {d q : ℕ} [NeZero q] (hk : 0 < k) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    {nd : AddSubgroup (RK k n) → ℝ} {St : AddSubgroup (RK k n) → Prop}
    (φ : RK k n →+ RQ d n q) (hI : NdIndex ν nd) (hS : RkSemistable ν nd St) (hM : St φ.ker)
    {X : AddSubgroup (RK k n)} (hX : FirstTerm nd St φ.ker X) :
    ν ≤ nd X ∧ nd X ≤ ν * (q : ℝ) ^ ((d : ℝ) / k) := by
  obtain ⟨hpos, hle⟩ := kernel_index φ
  obtain ⟨hXM, hXs, hX0, hmin⟩ := hX
  have hM0 : φ.ker ≠ ⊥ := by
    intro h
    rw [h] at hXM
    exact hX0 (le_bot_iff.mp hXM)
  refine ⟨hS X hXs hX0, ?_⟩
  calc nd X ≤ nd φ.ker := hmin _ hM le_rfl hM0
    _ = ν * (φ.ker.index : ℝ) ^ ((1 : ℝ) / (k * n)) := hI _ hpos.ne'
    _ ≤ ν * (q : ℝ) ^ ((d : ℝ) / k) := nd_ker_le hk hn hν hle

/-! ## 3. The ratio `nu_c / nu'_c` -/

/-- `nu'_c = 1` if `4 | c` (that is `c = 2^a m'` with `a >= 2`), and `nu'_c = nu_c` otherwise. -/
def nuPrime (c : ℕ) : ℝ := if 4 ∣ c then 1 else CycE.nu c

theorem nuPrime_pos (c : ℕ) : 0 < nuPrime c := by
  unfold nuPrime
  split_ifs
  · exact one_pos
  · exact CycE.nu_pos c

theorem ratio_le_one (c : ℕ) : CycE.nu c / nuPrime c ≤ 1 := by
  unfold nuPrime
  split_ifs
  · simpa using CycE.nu_le_one c
  · exact le_of_eq (div_self (CycE.nu_pos c).ne')

/-! ## 4. The widths of Step 2 -/

/-- `Φ_r = (√r + 7)^2 / (2π)`. -/
def PhiR (r : ℕ) : ℝ := (Real.sqrt r + 7) ^ 2 / (2 * π)

/-- `Φ^∞_r = (√r + 7) (ln 16 r)^(1/2) / π`. -/
def PhiInf (r : ℕ) : ℝ := (Real.sqrt r + 7) * Real.sqrt (Real.log (16 * r)) / π

/-- `ς_ε(r)` for `ε = 2^(-4)`, so that `2/ε = 32`: `(√r + (14 ln 32)^(1/2)) / (2π)^(1/2)`. -/
def sigMin (r : ℕ) : ℝ := (Real.sqrt r + Real.sqrt (14 * Real.log 32)) / Real.sqrt (2 * π)

/-- The numbers of Step 2 for `r = k n`, with `lam` in place of `λ`: the width `ς` is at least
`ς_ε(r) lam`, the bound `τ` for the norm and `τ'` for coordinates satisfy the two tail inequalities of
the tail bound at `x = 5` and `x = ln 16 r`, and are at most `Φ_r lam` and `Φ^∞_r lam`. -/
structure WidthSpec (r : ℕ) (lam ς τ τ' : ℝ) : Prop where
  pos : 0 < ς ∧ 0 < τ ∧ 0 < τ'
  samp_lo : sigMin r * lam ≤ ς
  norm_ok : (Real.sqrt r + Real.sqrt (2 * 5)) ^ 2 * ς ^ 2 ≤ 2 * π * τ ^ 2
  coord_ok : (1 + Real.sqrt (2 * Real.log (16 * r))) ^ 2 * ς ^ 2 ≤ 2 * π * τ' ^ 2
  tau_le : τ ≤ PhiR r * lam
  tau'_le : τ' ≤ PhiInf r * lam

theorem log32 : Real.log 32 = 5 * Real.log 2 := by
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
  norm_num

theorem log_ge (r : ℕ) (hr : 2 ≤ r) : (3.4 : ℝ) ≤ Real.log (16 * r) := by
  have h1 : Real.log 32 ≤ Real.log (16 * r) := by
    apply Real.log_le_log (by norm_num)
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have := Real.log_two_gt_d9
  rw [log32] at h1
  linarith

theorem sqrt_le_seven {x : ℝ} (hx : x ≤ 49) : Real.sqrt x ≤ 7 := by
  calc Real.sqrt x ≤ Real.sqrt (7 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 7 := Real.sqrt_sq (by norm_num)

theorem c1_le_seven : Real.sqrt (14 * Real.log 32) ≤ 7 := by
  apply sqrt_le_seven
  rw [log32]
  linarith [Real.log_two_lt_d9]

theorem one_add_sqrt_le {x : ℝ} (hx : 3.4 ≤ x) : (1 + Real.sqrt (2 * x)) ^ 2 ≤ 4 * x := by
  have hx0 : 0 ≤ 2 * x := by linarith
  have hu2 : Real.sqrt (2 * x) ^ 2 = 2 * x := Real.sq_sqrt hx0
  have hu0 : 0 ≤ Real.sqrt (2 * x) := Real.sqrt_nonneg _
  generalize Real.sqrt (2 * x) = u at hu2 hu0 ⊢
  have hu26 : (2.6 : ℝ) ≤ u := by
    by_contra h
    push_neg at h
    nlinarith [mul_pos (sub_pos.2 h) (by linarith : (0 : ℝ) < 2.6 + u)]
  nlinarith [mul_nonneg (sub_nonneg.2 hu26) hu0]

theorem alg_A {s a p t lam : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hp : 0 < p) (ht : 0 < t) (hl : 0 < lam) :
    0 < (s + 7) * lam / a ∧ 0 < (s + 7) ^ 2 / (2 * p) * lam ∧ 0 < (s + 7) * t / p * lam := by
  refine ⟨?_, ?_, ?_⟩ <;> positivity

theorem alg_B {s a lam c1 : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hl : 0 < lam) (hc1 : c1 ≤ 7) :
    (s + c1) / a * lam ≤ (s + 7) * lam / a := by
  rw [div_mul_eq_mul_div]
  gcongr

theorem alg_C {s a p lam c : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (hl : 0 < lam) (ha2 : a ^ 2 = 2 * p)
    (hc0 : 0 ≤ c) (hc7 : c ≤ 7) :
    (s + c) ^ 2 * ((s + 7) * lam / a) ^ 2 ≤ 2 * p * ((s + 7) ^ 2 / (2 * p) * lam) ^ 2 := by
  have e1 : ((s + 7) * lam / a) ^ 2 = (s + 7) ^ 2 * lam ^ 2 / (2 * p) := by
    rw [div_pow, mul_pow, ha2]
  have e2 : 2 * p * ((s + 7) ^ 2 / (2 * p) * lam) ^ 2 = (s + 7) ^ 4 * lam ^ 2 / (2 * p) := by
    field_simp <;> ring
  have h1 : (s + c) ^ 2 ≤ (s + 7) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc7) (by linarith : 0 ≤ 2 * s + 7 + c)]
  have key : (s + c) ^ 2 * ((s + 7) ^ 2 * lam ^ 2) ≤ (s + 7) ^ 4 * lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (s + 7) ^ 2 * lam ^ 2)]
  have h3 := mul_le_mul_of_nonneg_right key (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * p))
  rw [e1, e2]
  simp only [div_eq_mul_inv]
  nlinarith [h3]

theorem alg_D {s a p x t lam : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (hl : 0 < lam) (ha2 : a ^ 2 = 2 * p)
    (hx : 3.4 ≤ x) (ht2 : t ^ 2 = x) :
    (1 + Real.sqrt (2 * x)) ^ 2 * ((s + 7) * lam / a) ^ 2 ≤ 2 * p * ((s + 7) * t / p * lam) ^ 2 := by
  have e1 : ((s + 7) * lam / a) ^ 2 = (s + 7) ^ 2 * lam ^ 2 / (2 * p) := by
    rw [div_pow, mul_pow, ha2]
  have e2 : 2 * p * ((s + 7) * t / p * lam) ^ 2 = 4 * x * ((s + 7) ^ 2 * lam ^ 2) / (2 * p) := by
    rw [← ht2]
    field_simp <;> ring
  have key := one_add_sqrt_le hx
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (s + 7) ^ 2 * lam ^ 2))
    (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * p))
  rw [e1, e2]
  simp only [div_eq_mul_inv]
  nlinarith [h3]

/-- Step 2 of the proof: numbers `ς, τ, τ'` with the properties of `WidthSpec` exist for every
`r >= 2` and `lam > 0`. -/
theorem widths_exist (r : ℕ) (hr : 2 ≤ r) {lam : ℝ} (hl : 0 < lam) :
    ∃ ς τ τ' : ℝ, WidthSpec r lam ς τ τ' := by
  have hpi : 0 < π := Real.pi_pos
  have h2pi : 0 < 2 * π := by positivity
  have ha0 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 h2pi
  have ha2 : Real.sqrt (2 * π) ^ 2 = 2 * π := Real.sq_sqrt h2pi.le
  have hx34 := log_ge r hr
  have hx0 : 0 < Real.log (16 * r) := by linarith
  have hsx : 0 < Real.sqrt (Real.log (16 * r)) := Real.sqrt_pos.2 hx0
  have hs0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have h107 : Real.sqrt (2 * 5) ≤ 7 := sqrt_le_seven (by norm_num)
  refine ⟨(Real.sqrt r + 7) * lam / Real.sqrt (2 * π), PhiR r * lam, PhiInf r * lam, ?_, ?_, ?_, ?_,
    le_rfl, le_rfl⟩
  · unfold PhiR PhiInf
    exact alg_A hs0 ha0 hpi hsx hl
  · unfold sigMin
    exact alg_B hs0 ha0 hl c1_le_seven
  · unfold PhiR
    exact alg_C hs0 hpi hl ha2 (Real.sqrt_nonneg _) h107
  · unfold PhiInf
    exact alg_D hs0 hpi hl ha2 hx34 (Real.sq_sqrt hx0.le)

/-- From `a^2 <= b^2` and `0 <= b`: `|a| <= b`. -/
theorem abs_le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b := by
  by_contra hlt
  push_neg at hlt
  nlinarith [abs_nonneg a, sq_abs a, mul_pos (sub_pos.2 hlt) (by linarith [abs_nonneg a] : 0 < |a| + b)]

/-! ## 5. The cost arithmetic -/

/-- `k n <= m*^2` for `m* = mStar C n K r`, when `K + r >= 2` and `n >= 2`. -/
theorem kn_le_sq (C n K r : ℕ) (hC : 1 ≤ C) (hn : 2 ≤ n) (hKr : 2 ≤ K + r) :
    K * n ≤ CycB.mStar C n K r ^ 2 := by
  have hM0 : (0 : ℝ) < CycB.mStar C n K r := by
    exact_mod_cast CycB.mStar_pos C n K r (by omega)
  have hl : 1 ≤ Real.log (2 * n) := by
    have h4 : (4 : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : 4 ≤ 2 * n)
    have : Real.log 4 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) h4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have hge := CycB.log_mStar_ge C n K r (by omega)
  have h1 : 2 * (K : ℝ) ≤ Real.log (CycB.mStar C n K r) := by
    refine le_trans ?_ hge
    have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have hKr' : (2 : ℝ) ≤ K + r := by exact_mod_cast hKr
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have e1 : 2 * (K : ℝ) ≤ ((K : ℝ) + r) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K + r) (by linarith : (0 : ℝ) ≤ K + r - 2)]
    have e2 : ((K : ℝ) + r) ^ 2 ≤ C * ((K : ℝ) + r) ^ 2 := by
      nlinarith [sq_nonneg ((K : ℝ) + r)]
    have e3 : C * ((K : ℝ) + r) ^ 2 ≤ C * ((K : ℝ) + r) ^ 2 * Real.log (2 * n) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) (sq_nonneg ((K : ℝ) + r))]
    linarith
  have h2 : 2 * (K : ℝ) ≤ (CycB.mStar C n K r : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hM0]
  have hK2 : 2 * K ≤ CycB.mStar C n K r := by exact_mod_cast h2
  have hn2 : 2 * n ≤ CycB.mStar C n K r :=
    CycB.two_n_le_mStar C n K r (by omega) hC (by omega)
  have := Nat.mul_le_mul hK2 hn2
  nlinarith [this]

/-- For the filtration algorithm of Theorem 3: rank `k + 1`, ring degree `phi(c)`, `r = P(c)`. -/
theorem kn_le_sq_thm3 (C c k : ℕ) (hC : 1 ≤ C) (hc : 3 ≤ c) :
    k * c.totient ≤ CycB.mStar C c.totient (k + 1) (CycE.bigP c) ^ 2 := by
  have hP := CycE.bigP_ge_two (by omega : 2 ≤ c)
  have h := kn_le_sq C c.totient (k + 1) (CycE.bigP c) hC (CycG.two_le_totient c hc) (by omega)
  exact (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans h

/-- The total of the primitive costs (filtration, arithmetic, `25` samples with `2 kn + 2` tests each)
is at most `2^{(C+9) log^2 m*} beta^(C+9)` when each primitive is at most `2^{C log^2 m*} beta^C`. -/
theorem budget_total {C M β kn filt arith samp test : ℕ} (hβ : 1 ≤ β) (hM : 1 ≤ M)
    (hkn : kn ≤ M ^ 2) (h1 : filt ≤ U12M.budget C M β) (h2 : arith ≤ U12M.budget C M β)
    (h3 : samp ≤ U12M.budget C M β) (h4 : test ≤ U12M.budget C M β) :
    filt + arith + 25 * ((2 * kn + 2) * test + samp) ≤ U12M.budget (C + 9) M β := by
  have hd : 1 ≤ U12M.digits M := Nat.succ_pos _
  have hd2 : U12M.digits M ≤ U12M.digits M ^ 2 := by nlinarith
  have hMlt : M ≤ 2 ^ U12M.digits M := (Nat.lt_pow_succ_log_self (by decide) M).le
  have hM2 : M ^ 2 ≤ 2 ^ (2 * U12M.digits M ^ 2) := by
    calc M ^ 2 ≤ (2 ^ U12M.digits M) ^ 2 := Nat.pow_le_pow_left hMlt 2
      _ = 2 ^ (2 * U12M.digits M) := by ring
      _ ≤ 2 ^ (2 * U12M.digits M ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h127 : 127 ≤ 2 ^ (7 * U12M.digits M ^ 2) := by
    calc 127 ≤ 2 ^ 7 := by norm_num
      _ ≤ 2 ^ (7 * U12M.digits M ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hB : filt + arith + 25 * ((2 * kn + 2) * test + samp) ≤
      U12M.budget C M β * (77 + 50 * kn) := by
    calc filt + arith + 25 * ((2 * kn + 2) * test + samp)
        ≤ U12M.budget C M β + U12M.budget C M β +
          25 * ((2 * kn + 2) * U12M.budget C M β + U12M.budget C M β) := by gcongr
      _ = U12M.budget C M β * (77 + 50 * kn) := by ring
  have hM1 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
  have hc : 77 + 50 * kn ≤ 127 * M ^ 2 := by nlinarith
  calc filt + arith + 25 * ((2 * kn + 2) * test + samp)
      ≤ U12M.budget C M β * (77 + 50 * kn) := hB
    _ ≤ U12M.budget C M β * (127 * M ^ 2) := Nat.mul_le_mul_left _ hc
    _ ≤ U12M.budget C M β * (2 ^ (7 * U12M.digits M ^ 2) * 2 ^ (2 * U12M.digits M ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h127 hM2)
    _ = 2 ^ ((C + 9) * U12M.digits M ^ 2) * β ^ C := by
        unfold U12M.budget
        ring
    _ ≤ 2 ^ ((C + 9) * U12M.digits M ^ 2) * β ^ (C + 9) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ = U12M.budget (C + 9) M β := rfl

end U12S
