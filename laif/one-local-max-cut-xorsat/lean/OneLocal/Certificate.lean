import Mathlib
import OneLocal.CertData

/-!
# Rational certificate: depth-one QAOA beats every classical one-local rule for Max-q-XORSAT, `5 ≤ q ≤ 40`

With `φ(t) = exp(-t²/2)/√(2π)` and `Φ(t) = 1/2 + (1/√(2π)) ∫₀ᵗ exp(-x²/2) dx`, the classical one-local value is at most
`√(q/2) · sup_t |2Φ(t) - 1|^(q-1) · 2φ(t)` (in the large-degree limit), and depth-one QAOA reaches
`√(2/q) · g · Im (cos 2β + i e^{-2g²} sin 2β)^q`. The main theorem `certificate` shows, for every `5 ≤ q ≤ 40`,
explicit angles `g, β` whose QAOA value exceeds the classical bound at every threshold `t`.

The proof reduces the statement to a finite check over rationals (`data_ok`, evaluated by the kernel) through
alternating Taylor bounds for `exp(-y)`, an integrated version of them for `∫₀ᵗ exp(-x²/2)`, monotonicity on cells
covering `[0, 3]`, a tail bound for `t ≥ 3`, and the symmetry `Φ(-t) = 1 - Φ(t)`.
-/

namespace OneLocal.Cert

open Real Finset

/-! ## The rational checker -/

/-- Truncated Taylor sum `∑_{k ≤ n} (-y)^k / k!` of `exp (-y)`. -/
def expT (y : ℚ) (n : ℕ) : ℚ :=
  (List.range (n + 1)).foldl (fun (acc : ℚ) (k : ℕ) => acc + (-y) ^ k / (k.factorial : ℚ)) 0

/-- Truncated series `∑_{k ≤ n} (-1)^k t^(2k+1) / (2^k k! (2k+1))` of `∫₀ᵗ exp (-x²/2)`. -/
def erfT (t : ℚ) (n : ℕ) : ℚ :=
  (List.range (n + 1)).foldl (fun (acc : ℚ) (k : ℕ) =>
    acc + (-1) ^ k * t ^ (2 * k + 1) / ((2 : ℚ) ^ k * (k.factorial : ℚ) * (2 * (k : ℚ) + 1))) 0

/-- A rational lower bound for `√(2π)`. -/
def sLow : ℚ := 2506628 / 1000000

/-- Upward rounding to a multiple of `2^-40`. -/
def rnd (x : ℚ) : ℚ := (⌈x * 2 ^ 40⌉ : ℤ) / 2 ^ 40

/-- Upper bound for `φ(a)`. -/
def phiU (a : ℚ) : ℚ := rnd (expT (a ^ 2 / 2) 32 / sLow)

/-- Upper bound for `Φ(b)`, `b ≥ 0`. -/
def PhiU (b : ℚ) : ℚ := rnd (1 / 2 + erfT b 32 / sLow)

/-- Upper bound for the classical profile on the cell `[a, b]`. -/
def cellUB (q : ℕ) (a b : ℚ) : ℚ := (2 * PhiU b - 1) ^ (q - 1) * (2 * phiU a)

/-- Consecutive cells all bounded by `B`, the last endpoint being `3`. -/
def cellsOK (q : ℕ) (B : ℚ) : List ℚ → Bool
  | a :: b :: rest => decide (a < b) && decide (cellUB q a b ≤ B) && cellsOK q B (b :: rest)
  | [a] => decide (a = 3)
  | [] => false

/-- Signed term of `Im (c + i w s)^q`, with `w` replaced by `wL` or `wU` according to the sign. -/
def imTerm (q k : ℕ) (c s wL wU : ℚ) : ℚ :=
  if k % 2 = 1 then
    (if k % 4 = 1 then (q.choose k : ℚ) * c ^ (q - k) * s ^ k * wL ^ k
     else -((q.choose k : ℚ) * c ^ (q - k) * s ^ k * wU ^ k))
  else 0

/-- Lower bound for `Im (c + i w s)^q` when `0 < wL ≤ w ≤ wU` and `c, s ≥ 0`. -/
def imL (q : ℕ) (c s wL wU : ℚ) : ℚ :=
  (List.range (q + 1)).foldl (fun (acc : ℚ) (k : ℕ) => acc + imTerm q k c s wL wU) 0

/-- The QAOA side: explicit angles and the comparison `q² B² < 4 g² I²`. -/
def qaoaOK (q : ℕ) (g u B : ℚ) : Bool :=
  decide (0 < (1 - u ^ 2) / (1 + u ^ 2)) && decide (0 < 2 * u / (1 + u ^ 2)) &&
    decide (0 < expT (2 * g ^ 2) 21) && decide (0 < g) && decide (0 ≤ B) &&
    decide (0 < imL q ((1 - u ^ 2) / (1 + u ^ 2)) (2 * u / (1 + u ^ 2))
      (expT (2 * g ^ 2) 21) (expT (2 * g ^ 2) 20)) &&
    decide ((q : ℚ) ^ 2 * B ^ 2 < 4 * g ^ 2 * (imL q ((1 - u ^ 2) / (1 + u ^ 2)) (2 * u / (1 + u ^ 2))
      (expT (2 * g ^ 2) 21) (expT (2 * g ^ 2) 20)) ^ 2)

/-- Scaled data of one entry. -/
def ptsQ (pts : List ℕ) : List ℚ := pts.map (fun i => (i : ℚ) / 512)

/-- Check of one entry of `certData`. -/
def entryOK : ℕ × ℕ × ℕ × ℕ × List ℕ → Bool
  | (q, g, u, B, pts) =>
      decide ((ptsQ pts).head? = some 0) && cellsOK q ((B : ℚ) / 2 ^ 20) (ptsQ pts) &&
        decide (2 * phiU 3 ≤ (B : ℚ) / 2 ^ 20) && qaoaOK q ((g : ℚ) / 1000) ((u : ℚ) / 10000) ((B : ℚ) / 2 ^ 20)

set_option maxRecDepth 1000000 in
/-- The finite check, evaluated by the kernel. -/
theorem data_ok : certData.all entryOK = true := by decide +kernel

/-- Every `5 ≤ q ≤ 40` has an entry. -/
theorem data_covers : (List.range' 5 36).all (fun q => certData.any (fun e => e.1 = q)) = true := by
  decide +kernel

/-! ## From folds to sums -/

lemma foldl_add_eq {β : Type*} [AddCommMonoid β] (f : ℕ → β) (a : β) (n : ℕ) :
    (List.range n).foldl (fun acc k => acc + f k) a = a + ∑ k ∈ range n, f k := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp [Finset.sum_range_succ, add_assoc]

lemma expT_eq (y : ℚ) (n : ℕ) : expT y n = ∑ k ∈ range (n + 1), (-y) ^ k / (k.factorial : ℚ) := by
  rw [expT, foldl_add_eq (fun k => (-y) ^ k / (k.factorial : ℚ))]; simp

lemma expT_cast (y : ℚ) (n : ℕ) :
    (expT y n : ℝ) = ∑ k ∈ range (n + 1), (-(y : ℝ)) ^ k / (k.factorial : ℝ) := by
  rw [expT_eq]; push_cast; rfl

lemma erfT_cast (t : ℚ) (n : ℕ) : (erfT t n : ℝ) =
    ∑ k ∈ range (n + 1), (-1) ^ k * (t : ℝ) ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * (k : ℝ) + 1)) := by
  rw [erfT, foldl_add_eq (fun k => (-1) ^ k * t ^ (2 * k + 1) / ((2 : ℚ) ^ k * (k.factorial : ℚ) * (2 * (k : ℚ) + 1)))]
  push_cast; simp

lemma imL_cast (q : ℕ) (c s wL wU : ℚ) :
    (imL q c s wL wU : ℝ) = ∑ k ∈ range (q + 1), (imTerm q k c s wL wU : ℝ) := by
  rw [imL, foldl_add_eq (fun k => imTerm q k c s wL wU)]; push_cast; simp

lemma le_rnd (x : ℚ) : x ≤ rnd x := by
  unfold rnd
  have h := Int.le_ceil (x * 2 ^ 40)
  rw [le_div_iff₀ (by positivity)]; exact_mod_cast h

/-! ## Alternating Taylor bounds for `exp (-y)` -/

/-- Partial sum minus `exp (-y)`. -/
noncomputable def Dn (n : ℕ) (y : ℝ) : ℝ := (∑ k ∈ range (n + 1), (-y) ^ k / (k.factorial : ℝ)) - exp (-y)

lemma hasDerivAt_partial (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ k ∈ range (n + 2), (-y) ^ k / (k.factorial : ℝ))
      (-(∑ k ∈ range (n + 1), (-y) ^ k / (k.factorial : ℝ))) y := by
  have h : ∀ k ∈ range (n + 2), HasDerivAt (fun y : ℝ => (-y) ^ k / (k.factorial : ℝ))
      ((k : ℝ) * (-y) ^ (k - 1) * (-1) / (k.factorial : ℝ)) y := by
    intro k _
    exact ((hasDerivAt_neg y).pow k).div_const _
  have hs := HasDerivAt.sum h
  convert hs using 1
  · ext y; simp
  · rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.factorial_succ]; push_cast
    field_simp

lemma hasDerivAt_Dn (n : ℕ) (y : ℝ) : HasDerivAt (Dn (n + 1)) (-(Dn n y)) y := by
  have h1 := hasDerivAt_partial n y
  have h2 : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-y)) y := by
    simpa using (hasDerivAt_neg y).exp
  have := h1.sub h2
  unfold Dn
  convert this using 1; ring

lemma Dn_zero_pt (n : ℕ) : Dn n 0 = 0 := by
  unfold Dn
  rw [Finset.sum_range_succ']
  simp

lemma alt_sign (n : ℕ) : ∀ y : ℝ, 0 ≤ y → 0 ≤ (-1) ^ n * Dn n y := by
  induction n with
  | zero =>
    intro y hy
    simp only [pow_zero, one_mul, Dn, zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    have : exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  | succ n ih =>
    intro y hy
    have hmono : MonotoneOn (fun y => (-1) ^ (n + 1) * Dn (n + 1) y) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (fun z _ => ((hasDerivAt_Dn n z).const_mul _).continuousAt.continuousWithinAt)
      · exact (fun z _ => ((hasDerivAt_Dn n z).const_mul _).differentiableAt.differentiableWithinAt)
      · intro z hz
        rw [interior_Ici] at hz
        rw [((hasDerivAt_Dn n z).const_mul _).deriv]
        have := ih z (le_of_lt hz)
        calc 0 ≤ (-1) ^ n * Dn n z := this
          _ = (-1) ^ (n + 1) * -Dn n z := by ring
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    simpa [Dn_zero_pt] using h0

/-- Even truncation: `exp (-y) ≤ ∑_{k ≤ 2m} (-y)^k/k!` for `y ≥ 0`. -/
lemma exp_neg_le_even (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    exp (-y) ≤ ∑ k ∈ range (2 * m + 1), (-y) ^ k / (k.factorial : ℝ) := by
  have := alt_sign (2 * m) y hy
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at this
  unfold Dn at this; linarith

/-- Odd truncation: `∑_{k ≤ 2m+1} (-y)^k/k! ≤ exp (-y)` for `y ≥ 0`. -/
lemma le_exp_neg_odd (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ k ∈ range (2 * m + 2), (-y) ^ k / (k.factorial : ℝ) ≤ exp (-y) := by
  have := alt_sign (2 * m + 1) y hy
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at this
  unfold Dn at this; linarith

/-! ## The Gaussian density and distribution function -/

/-- `∫₀ᵗ exp (-x²/2) dx`. -/
noncomputable def Ig (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, exp (-(x ^ 2 / 2))

/-- Standard normal density. -/
noncomputable def phi (t : ℝ) : ℝ := exp (-(t ^ 2 / 2)) / √(2 * π)

/-- Standard normal distribution function, `Φ(t) = 1/2 + (1/√(2π)) ∫₀ᵗ exp(-x²/2)`. -/
noncomputable def Phi (t : ℝ) : ℝ := 1 / 2 + Ig t / √(2 * π)

/-- The classical profile `|2Φ(t) - 1|^(q-1) · 2φ(t)`. -/
noncomputable def prof (q : ℕ) (t : ℝ) : ℝ := |2 * Phi t - 1| ^ (q - 1) * (2 * phi t)

lemma cont_g : Continuous (fun x : ℝ => exp (-(x ^ 2 / 2))) := by fun_prop

lemma sqrt2pi_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)

lemma sLow_pos : (0 : ℝ) < ((sLow : ℚ) : ℝ) := by norm_num [sLow]

lemma sLow_le : ((sLow : ℚ) : ℝ) ≤ √(2 * π) := by
  have h := Real.pi_gt_d6
  rw [show ((sLow : ℚ) : ℝ) = √(((sLow : ℚ) : ℝ) ^ 2) from (Real.sqrt_sq sLow_pos.le).symm]
  apply Real.sqrt_le_sqrt
  norm_num [sLow]; linarith

lemma Ig_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Ig t :=
  intervalIntegral.integral_nonneg ht (fun x _ => (exp_pos _).le)

lemma Ig_mono {s t : ℝ} (h : s ≤ t) : Ig s ≤ Ig t := by
  have hsub : Ig t - Ig s = ∫ x in s..t, exp (-(x ^ 2 / 2)) :=
    intervalIntegral.integral_interval_sub_left (cont_g.intervalIntegrable _ _) (cont_g.intervalIntegrable _ _)
  have : 0 ≤ ∫ x in s..t, exp (-(x ^ 2 / 2)) := intervalIntegral.integral_nonneg h (fun x _ => (exp_pos _).le)
  linarith

lemma Ig_le_half {t : ℝ} (ht : 0 ≤ t) : Ig t ≤ √(2 * π) / 2 := by
  have hf : (fun x : ℝ => exp (-(x ^ 2 / 2))) = fun x => exp (-(1 / 2) * x ^ 2) := by
    funext x; congr 1; ring
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => exp (-(x ^ 2 / 2))) (Set.Ioi 0) := by
    rw [hf]; exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  unfold Ig
  rw [intervalIntegral.integral_of_le ht]
  calc (∫ x in Set.Ioc 0 t, exp (-(x ^ 2 / 2)))
      ≤ ∫ x in Set.Ioi 0, exp (-(x ^ 2 / 2)) :=
        MeasureTheory.setIntegral_mono_set hint (MeasureTheory.ae_of_all _ (fun x => (exp_pos _).le))
          Set.Ioc_subset_Ioi_self.eventuallyLE
    _ = √(2 * π) / 2 := by
        rw [hf, integral_gaussian_Ioi]; congr 2; field_simp

lemma Ig_neg (t : ℝ) : Ig (-t) = -Ig t := by
  unfold Ig
  have h1 : (∫ x in (0 : ℝ)..-t, exp (-(x ^ 2 / 2))) = ∫ x in (0 : ℝ)..-t, exp (-((-x) ^ 2 / 2)) := by
    simp [neg_sq]
  rw [h1, intervalIntegral.integral_comp_neg (fun x => exp (-(x ^ 2 / 2)))]
  simp only [neg_neg, neg_zero]
  rw [intervalIntegral.integral_symm]

lemma Ig_le_erfT (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Ig t ≤ ∑ k ∈ range (2 * m + 1), (-1) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * (2 * (k : ℝ) + 1)) := by
  unfold Ig
  have hcont : Continuous (fun x : ℝ => ∑ k ∈ range (2 * m + 1), (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ)) := by
    fun_prop
  calc (∫ x in (0 : ℝ)..t, exp (-(x ^ 2 / 2)))
      ≤ ∫ x in (0 : ℝ)..t, ∑ k ∈ range (2 * m + 1), (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ) :=
        intervalIntegral.integral_mono_on ht (cont_g.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
          (fun x _ => exp_neg_le_even m (by positivity))
    _ = ∑ k ∈ range (2 * m + 1), ∫ x in (0 : ℝ)..t, (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ) :=
        intervalIntegral.integral_finsetSum (fun k _ => (by fun_prop : Continuous
          (fun x : ℝ => (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ))).intervalIntegrable _ _)
    _ = _ := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hfun : (fun x : ℝ => (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ)) =
            fun x => ((-1 / 2) ^ k / (k.factorial : ℝ)) * x ^ (2 * k) := by
          funext x
          rw [show -(x ^ 2 / 2) = (-1 / 2) * x ^ 2 by ring, mul_pow, ← pow_mul]; ring
        rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
        have hk : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
        rw [div_pow]
        simp only [ne_eq, add_eq_zero, one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero]
        push_cast
        field_simp

lemma Ig_le_erfT_cast {b : ℚ} (hb : 0 ≤ b) : Ig b ≤ (erfT b 32 : ℝ) := by
  rw [erfT_cast]; exact Ig_le_erfT 16 (by exact_mod_cast hb)

lemma phi_le_phiU (a : ℚ) : phi a ≤ (phiU a : ℝ) := by
  have he : exp (-(((a : ℝ)) ^ 2 / 2)) ≤ (expT (a ^ 2 / 2) 32 : ℝ) := by
    rw [expT_cast]; push_cast; exact exp_neg_le_even 16 (by positivity)
  have hpos : (0 : ℝ) ≤ (expT (a ^ 2 / 2) 32 : ℝ) := le_trans (exp_pos _).le he
  have hr : ((expT (a ^ 2 / 2) 32 / sLow : ℚ) : ℝ) ≤ (phiU a : ℝ) := by
    unfold phiU; exact_mod_cast le_rnd _
  calc phi a = exp (-(((a : ℝ)) ^ 2 / 2)) / √(2 * π) := rfl
    _ ≤ (expT (a ^ 2 / 2) 32 : ℝ) / √(2 * π) := div_le_div_of_nonneg_right he sqrt2pi_pos.le
    _ ≤ (expT (a ^ 2 / 2) 32 : ℝ) / ((sLow : ℚ) : ℝ) := div_le_div_of_nonneg_left hpos sLow_pos sLow_le
    _ = ((expT (a ^ 2 / 2) 32 / sLow : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ (phiU a : ℝ) := hr

lemma Phi_le_PhiU {b : ℚ} (hb : 0 ≤ b) : Phi b ≤ (PhiU b : ℝ) := by
  have he := Ig_le_erfT_cast hb
  have h0 : 0 ≤ Ig b := Ig_nonneg (by exact_mod_cast hb)
  have hpos : (0 : ℝ) ≤ (erfT b 32 : ℝ) := le_trans h0 he
  have hr : ((1 / 2 + erfT b 32 / sLow : ℚ) : ℝ) ≤ (PhiU b : ℝ) := by
    unfold PhiU; exact_mod_cast le_rnd _
  calc Phi b = 1 / 2 + Ig b / √(2 * π) := rfl
    _ ≤ 1 / 2 + (erfT b 32 : ℝ) / √(2 * π) := by gcongr
    _ ≤ 1 / 2 + (erfT b 32 : ℝ) / ((sLow : ℚ) : ℝ) := by
        gcongr 1 / 2 + ?_; exact div_le_div_of_nonneg_left hpos sLow_pos sLow_le
    _ = ((1 / 2 + erfT b 32 / sLow : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ (PhiU b : ℝ) := hr

lemma phi_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : phi t ≤ phi s := by
  unfold phi
  apply div_le_div_of_nonneg_right _ sqrt2pi_pos.le
  apply exp_le_exp.mpr
  have : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  linarith

lemma phi_pos (t : ℝ) : 0 < phi t := div_pos (exp_pos _) sqrt2pi_pos

lemma Phi_mono {s t : ℝ} (h : s ≤ t) : Phi s ≤ Phi t := by
  unfold Phi; gcongr; exact Ig_mono h

lemma twoPhi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 2 * Phi t - 1 := by
  unfold Phi
  have := div_nonneg (Ig_nonneg ht) sqrt2pi_pos.le
  linarith

lemma twoPhi_le_one {t : ℝ} (ht : 0 ≤ t) : 2 * Phi t - 1 ≤ 1 := by
  unfold Phi
  have h := Ig_le_half ht
  have : Ig t / √(2 * π) ≤ 1 / 2 := by
    rw [div_le_iff₀ sqrt2pi_pos]; linarith
  linarith

lemma prof_neg (q : ℕ) (t : ℝ) : prof q (-t) = prof q t := by
  unfold prof Phi phi
  rw [Ig_neg, neg_sq]
  congr 2
  rw [← abs_neg]; congr 1; ring

lemma prof_cell (q : ℕ) {a b : ℚ} {t : ℝ} (ha : 0 ≤ a) (hat : (a : ℝ) ≤ t) (htb : t ≤ b) :
    prof q t ≤ (cellUB q a b : ℝ) := by
  have ht : 0 ≤ t := le_trans (by exact_mod_cast ha) hat
  have hb : (0 : ℚ) ≤ b := by exact_mod_cast le_trans ht htb
  have h0 := twoPhi_nonneg ht
  have h1 : 2 * Phi t - 1 ≤ 2 * (PhiU b : ℝ) - 1 := by
    have := le_trans (Phi_mono htb) (Phi_le_PhiU hb); linarith
  have h2 : 2 * phi t ≤ 2 * (phiU a : ℝ) := by
    have := le_trans (phi_anti (by exact_mod_cast ha) hat) (phi_le_phiU a); linarith
  unfold prof cellUB
  rw [abs_of_nonneg h0]
  push_cast
  exact mul_le_mul (pow_le_pow_left₀ h0 h1 _) h2 (by linarith [phi_pos t]) (pow_nonneg (le_trans h0 h1) _)

lemma cells_sound (q : ℕ) (B : ℚ) : ∀ (l : List ℚ) (a : ℚ), cellsOK q B (a :: l) = true → 0 ≤ a →
    ∀ t : ℝ, (a : ℝ) ≤ t → t < 3 → prof q t ≤ (B : ℝ) := by
  intro l
  induction l with
  | nil =>
    intro a h ha t hat ht3
    simp only [cellsOK, decide_eq_true_eq] at h
    subst h; push_cast at hat; linarith
  | cons b rest ih =>
    intro a h ha t hat ht3
    simp only [cellsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hcell⟩, hrest⟩ := h
    by_cases htb : t ≤ b
    · exact le_trans (prof_cell q ha hat htb) (by exact_mod_cast hcell)
    · exact ih b hrest (le_of_lt (lt_of_le_of_lt ha hab)) t (le_of_lt (not_le.mp htb)) ht3

lemma prof_tail (q : ℕ) {t : ℝ} (ht : 3 ≤ t) : prof q t ≤ 2 * (phiU 3 : ℝ) := by
  have ht0 : 0 ≤ t := by linarith
  unfold prof
  rw [abs_of_nonneg (twoPhi_nonneg ht0)]
  have hp : (2 * Phi t - 1) ^ (q - 1) ≤ 1 := pow_le_one₀ (twoPhi_nonneg ht0) (twoPhi_le_one ht0)
  have hphi : phi t ≤ (phiU 3 : ℝ) := by
    have := phi_anti (by norm_num) ht; have h3 := phi_le_phiU 3; push_cast at h3; linarith
  have hphipos := phi_pos t
  calc (2 * Phi t - 1) ^ (q - 1) * (2 * phi t) ≤ 1 * (2 * phi t) :=
        mul_le_mul_of_nonneg_right hp (by linarith)
    _ ≤ 2 * (phiU 3 : ℝ) := by linarith

/-- Classical side: from a passing entry, the profile is bounded by `B` at every threshold. -/
lemma prof_le (q : ℕ) (B : ℚ) (pts : List ℚ) (h0 : pts.head? = some 0) (hc : cellsOK q B pts = true)
    (htail : 2 * phiU 3 ≤ B) (t : ℝ) : prof q t ≤ (B : ℝ) := by
  obtain ⟨l, rfl⟩ : ∃ l, pts = 0 :: l := by
    cases pts with
    | nil => simp at h0
    | cons a l => simp at h0; exact ⟨l, by rw [h0]⟩
  have key : ∀ s : ℝ, 0 ≤ s → prof q s ≤ (B : ℝ) := by
    intro s hs
    by_cases h3 : s < 3
    · exact cells_sound q B l 0 hc le_rfl s (by simpa using hs) h3
    · have := prof_tail q (not_lt.mp h3)
      have hB : (2 * (phiU 3 : ℝ)) ≤ (B : ℝ) := by exact_mod_cast htail
      linarith
  rcases le_total 0 t with ht | ht
  · exact key t ht
  · rw [← neg_neg t, prof_neg]; exact key (-t) (by linarith)

/-! ## The QAOA side -/

/-- Depth-one QAOA value for Max-q-XORSAT in the large-degree limit at angles `g, β`. -/
noncomputable def qaoaVal (q : ℕ) (g β : ℝ) : ℝ :=
  √(2 / q) * g * ((((cos (2 * β) : ℝ) : ℂ) + Complex.I * ((exp (-(2 * g ^ 2)) * sin (2 * β) : ℝ) : ℂ)) ^ q).im

lemma I_pow_im (k : ℕ) :
    (Complex.I ^ k).im = if k % 2 = 1 then (if k % 4 = 1 then 1 else -1) else 0 := by
  have hred : Complex.I ^ k = Complex.I ^ (k % 4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have h2 : k % 2 = k % 4 % 2 := (Nat.mod_mod_of_dvd k (by norm_num : 2 ∣ 4)).symm
  rw [hred, h2]
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
    rw [h] <;> norm_num [pow_succ]

lemma im_expand (c v : ℝ) (q : ℕ) :
    ((((c : ℝ) : ℂ) + Complex.I * ((v : ℝ) : ℂ)) ^ q).im =
      ∑ k ∈ range (q + 1), (q.choose k : ℝ) * c ^ (q - k) * v ^ k * (Complex.I ^ k).im := by
  rw [add_comm, add_pow, Complex.im_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Complex.I * (v : ℂ)) ^ k * (c : ℂ) ^ (q - k) * (q.choose k : ℂ) =
      (((q.choose k : ℝ) * c ^ (q - k) * v ^ k : ℝ) : ℂ) * Complex.I ^ k by push_cast; ring]
  rw [Complex.im_ofReal_mul]

lemma term_le (q k : ℕ) (c s wL wU : ℚ) (w : ℝ) (hc : (0 : ℝ) ≤ c) (hs : (0 : ℝ) ≤ s) (hwL : (0 : ℝ) ≤ wL)
    (h1 : (wL : ℝ) ≤ w) (h2 : w ≤ (wU : ℝ)) :
    (imTerm q k c s wL wU : ℝ) ≤ (q.choose k : ℝ) * (c : ℝ) ^ (q - k) * (w * s) ^ k * (Complex.I ^ k).im := by
  have hw : 0 ≤ w := le_trans hwL h1
  have hA : (0 : ℝ) ≤ (q.choose k : ℝ) * (c : ℝ) ^ (q - k) * (s : ℝ) ^ k := by positivity
  unfold imTerm
  rw [I_pow_im]
  split_ifs with ha hb
  · push_cast
    have hp : (wL : ℝ) ^ k ≤ w ^ k := pow_le_pow_left₀ hwL h1 k
    calc (q.choose k : ℝ) * (c : ℝ) ^ (q - k) * (s : ℝ) ^ k * (wL : ℝ) ^ k
        = ((q.choose k : ℝ) * (c : ℝ) ^ (q - k) * (s : ℝ) ^ k) * (wL : ℝ) ^ k := by ring
      _ ≤ ((q.choose k : ℝ) * (c : ℝ) ^ (q - k) * (s : ℝ) ^ k) * w ^ k := mul_le_mul_of_nonneg_left hp hA
      _ = _ := by rw [mul_pow]; ring
  · push_cast
    have hp : w ^ k ≤ (wU : ℝ) ^ k := pow_le_pow_left₀ hw h2 k
    calc -((q.choose k : ℝ) * (c : ℝ) ^ (q - k) * (s : ℝ) ^ k * (wU : ℝ) ^ k)
        = -(((q.choose k : ℝ) * (c : ℝ) ^ (q - k) * (s : ℝ) ^ k) * (wU : ℝ) ^ k) := by ring
      _ ≤ -(((q.choose k : ℝ) * (c : ℝ) ^ (q - k) * (s : ℝ) ^ k) * w ^ k) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hp hA)
      _ = _ := by rw [mul_pow]; ring
  · push_cast; simp

lemma cos_two_arctan (u : ℝ) : cos (2 * arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
  have h : 0 < 1 + u ^ 2 := by positivity
  rw [cos_two_mul, cos_arctan, div_pow, one_pow, Real.sq_sqrt h.le]
  field_simp; ring

lemma sin_two_arctan (u : ℝ) : sin (2 * arctan u) = 2 * u / (1 + u ^ 2) := by
  have h : 0 < 1 + u ^ 2 := by positivity
  rw [sin_two_mul, sin_arctan, cos_arctan,
    show 2 * (u / √(1 + u ^ 2)) * (1 / √(1 + u ^ 2)) = 2 * u / (√(1 + u ^ 2) * √(1 + u ^ 2)) by ring,
    Real.mul_self_sqrt h.le]

lemma w_bounds (g : ℚ) :
    (expT (2 * g ^ 2) 21 : ℝ) ≤ exp (-(2 * (g : ℝ) ^ 2)) ∧ exp (-(2 * (g : ℝ) ^ 2)) ≤ (expT (2 * g ^ 2) 20 : ℝ) := by
  constructor
  · rw [expT_cast]; push_cast; exact le_exp_neg_odd 10 (by positivity)
  · rw [expT_cast]; push_cast; exact exp_neg_le_even 10 (by positivity)

/-- QAOA side: from a passing check, explicit angles beat `√(q/2) · B`. -/
lemma qaoa_beats (q : ℕ) (hq : 0 < q) (g u B : ℚ) (h : qaoaOK q g u B = true) :
    √((q : ℝ) / 2) * (B : ℝ) < qaoaVal q g (arctan u) := by
  simp only [qaoaOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hc, hs⟩, hwL⟩, hg⟩, hB⟩, hI⟩, hcmp⟩ := h
  set c : ℚ := (1 - u ^ 2) / (1 + u ^ 2) with hcdef
  set s : ℚ := 2 * u / (1 + u ^ 2) with hsdef
  set wL : ℚ := expT (2 * g ^ 2) 21
  set wU : ℚ := expT (2 * g ^ 2) 20
  set IL : ℚ := imL q c s wL wU
  have hcR : cos (2 * arctan (u : ℝ)) = (c : ℝ) := by rw [cos_two_arctan, hcdef]; push_cast; ring
  have hsR : sin (2 * arctan (u : ℝ)) = (s : ℝ) := by rw [sin_two_arctan, hsdef]; push_cast; ring
  obtain ⟨hw1, hw2⟩ := w_bounds g
  set w : ℝ := exp (-(2 * (g : ℝ) ^ 2))
  have hIm : (IL : ℝ) ≤ ((((cos (2 * arctan (u : ℝ)) : ℝ) : ℂ) +
      Complex.I * ((w * sin (2 * arctan (u : ℝ)) : ℝ) : ℂ)) ^ q).im := by
    rw [im_expand, hcR, hsR, imL_cast]
    exact Finset.sum_le_sum (fun k _ => term_le q k c s wL wU w (by exact_mod_cast hc.le)
      (by exact_mod_cast hs.le) (by exact_mod_cast hwL.le) hw1 hw2)
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hILR : (0 : ℝ) < IL := by exact_mod_cast hI
  have hBR : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcmpR : (q : ℝ) ^ 2 * (B : ℝ) ^ 2 < 4 * (g : ℝ) ^ 2 * (IL : ℝ) ^ 2 := by exact_mod_cast hcmp
  have hval : √(2 / (q : ℝ)) * g * (IL : ℝ) ≤ qaoaVal q g (arctan u) := by
    unfold qaoaVal
    exact mul_le_mul_of_nonneg_left hIm (by positivity)
  refine lt_of_lt_of_le ?_ hval
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have e1 : (q : ℝ) / 2 * (B : ℝ) ^ 2 = ((q : ℝ) ^ 2 * (B : ℝ) ^ 2) / (2 * q) := by field_simp
  have e2 : 2 / (q : ℝ) * (g : ℝ) ^ 2 * (IL : ℝ) ^ 2 = (4 * (g : ℝ) ^ 2 * (IL : ℝ) ^ 2) / (2 * q) := by
    field_simp; ring
  rw [e1, e2]
  exact div_lt_div_of_pos_right hcmpR (by positivity)

/-! ## Main theorem -/

/-- **Certificate.** For every `5 ≤ q ≤ 40` there are angles `g, β` at which the depth-one QAOA value for
Max-q-XORSAT exceeds `√(q/2) · |2Φ(t) - 1|^(q-1) · 2φ(t)` for every threshold `t`, hence exceeds
`√(q/2) · K_q` with `K_q = sup_t |2Φ(t) - 1|^(q-1) · 2φ(t)`. -/
theorem certificate (q : ℕ) (h5 : 5 ≤ q) (h40 : q ≤ 40) :
    ∃ g β : ℝ, ∀ t : ℝ, √((q : ℝ) / 2) * prof q t < qaoaVal q g β := by
  have hcov := data_covers
  rw [List.all_eq_true] at hcov
  have hmem : q ∈ List.range' 5 36 := by rw [List.mem_range'_1]; omega
  have hany := hcov q hmem
  rw [List.any_eq_true] at hany
  obtain ⟨⟨q', gN, uN, BN, pts⟩, hin, hq'⟩ := hany
  simp only [decide_eq_true_eq] at hq'
  subst hq'
  have hok := (List.all_eq_true.mp data_ok) _ hin
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h0, hcells⟩, htail⟩, hq⟩ := hok
  refine ⟨((gN : ℚ) / 1000 : ℚ), arctan (((uN : ℚ) / 10000 : ℚ) : ℝ), fun t => ?_⟩
  have hp := prof_le q' ((BN : ℚ) / 2 ^ 20) (ptsQ pts) h0 hcells htail t
  have hb := qaoa_beats q' (by omega) _ _ _ hq
  calc √((q' : ℝ) / 2) * prof q' t ≤ √((q' : ℝ) / 2) * (((BN : ℚ) / 2 ^ 20 : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
    _ < _ := hb

/-! ## Content -/

lemma Ig_pos {t : ℝ} (ht : 0 < t) : 0 < Ig t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (cont_g.intervalIntegrable _ _) (fun x _ => exp_pos _) ht

lemma prof_pos (q : ℕ) {t : ℝ} (ht : 0 < t) : 0 < prof q t := by
  unfold prof
  have h : 0 < 2 * Phi t - 1 := by
    unfold Phi; have := div_pos (Ig_pos ht) sqrt2pi_pos; linarith
  rw [abs_of_pos h]
  exact mul_pos (pow_pos h _) (by linarith [phi_pos t])

/-- Non-vacuity: the comparison in `certificate` is a real constraint, since it fails at `g = 0`. -/
theorem certificate_fails_at_zero (q : ℕ) (hq : 0 < q) (β : ℝ) :
    ¬ ∀ t : ℝ, √((q : ℝ) / 2) * prof q t < qaoaVal q 0 β := by
  intro h
  have h1 := h 1
  have hz : qaoaVal q 0 β = 0 := by simp [qaoaVal]
  rw [hz] at h1
  have : 0 < √((q : ℝ) / 2) * prof q 1 :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (prof_pos q one_pos)
  linarith

end OneLocal.Cert
