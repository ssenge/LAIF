import Mathlib
import CycF
import U12L23_Lattice
import U12Q1_Real
import U12Q1_Gram
import U12Q1_Round
import U12Q1_Run
/-! Numerical part of the dilation-and-reduce procedure for module lattices:
one dilation, the product of dilations, and the counting of dilations. -/

namespace U12Q1
open Matrix Finset

/-! ### Named inputs from the lattice reduction literature (scalar form) -/

/-- Quotient bound. For a primitive sublattice `Λ` of a lattice `M` with a reduced basis whose
Gram-Schmidt norms are at most `Bt`: `det M ≤ det Λ · Bt^m` where `m = rk M - rk Λ`
(Lemma 2.2: `det (M/Λ) ≤ ‖B̃‖^{rk M - rk Λ}` for primitive sublattices). -/
def Lemma22Quotient (detM detΛ Bt : ℝ) (m : ℕ) : Prop := detM ≤ detΛ * Bt ^ m

/-- Lower bound for the determinant of a lattice `L₁ ⊇ L(s)` all of whose successive minima beyond
the rank `r₀` of `L(s)` exceed `s = η d`: `det L₁ ≥ det L(s) · (d/√n)^{rk L₁ - r₀}`
(Lemma 3.7(b): lower bound for the determinant through the smoothing parameter, scalar form). -/
def Lemma37bLower (detL1 detLs d : ℝ) (n m : ℕ) : Prop := detLs * (d / Real.sqrt n) ^ m ≤ detL1

/-! ### Symmetric idempotent of a basis -/

lemma proj_sym_idem {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (hB : (Bᵀ * B).PosDef) :
    (B * (Bᵀ * B)⁻¹ * Bᵀ)ᵀ = B * (Bᵀ * B)⁻¹ * Bᵀ ∧
      (B * (Bᵀ * B)⁻¹ * Bᵀ) * (B * (Bᵀ * B)⁻¹ * Bᵀ) = B * (Bᵀ * B)⁻¹ * Bᵀ := by
  obtain ⟨Q, R, hQ, -, -, -, hP⟩ := U12L23.exists_frame B hB
  rw [← hP]
  refine ⟨by simp [transpose_mul], ?_⟩
  calc Q * Qᵀ * (Q * Qᵀ) = Q * (Qᵀ * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * Qᵀ := by rw [hQ, Matrix.mul_one]

/-! ### One dilation (Part (b) and Part (c), the first two assertions) -/

/-- **One dilation.** Let `ζ` be an orthogonal matrix with `ζ^c = 1`, `B` a basis of a lattice with
`ζ B = B T`, `a₀` a vector of its span, and `a'` the rounded vector of `a₀`. If `W` is a
`ζ`-invariant set of vectors and `|⟨a', w⟩| ≤ (0.15/n) ‖a'‖ ‖w‖` on `W`, then the dilation along `a'`
multiplies the squared norms of the vectors of `W` by at most `1 + 0.07/n²`, and the covolume of the
lattice by at least `1.97`. -/
theorem dilation_step {n k c : ℕ} (hn : 2 ≤ n) {ζ : Matrix (Fin n) (Fin n) ℝ}
    (hζ : ζᵀ * ζ = 1) (hpow : ζ ^ c = 1) (hc : 0 < c)
    (B : Matrix (Fin n) (Fin k) ℝ) (hB : (Bᵀ * B).PosDef) (T : Matrix (Fin k) (Fin k) ℝ)
    (hT : ζ * B = B * T) (a₀ : Fin n → ℝ) (m : ℝ) (hm : 0 < m) (hle : ∀ i, |a₀ i| ≤ m)
    (hex : ∃ i, |a₀ i| = m) (hPa : (B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ a₀ = a₀)
    (W : Set (Fin n → ℝ)) (hW : ∀ w ∈ W, ζ *ᵥ w ∈ W)
    (hNO : ∀ w ∈ W, (roundVec a₀ m (roundP n) ⬝ᵥ w) ^ 2 ≤
      (0.15 / (n : ℝ)) ^ 2 * CycF.nsq (roundVec a₀ m (roundP n)) * CycF.nsq w) :
    (∀ w ∈ W, CycF.nsq (CycF.Dil c ζ (roundVec a₀ m (roundP n)) *ᵥ w) ≤
        (1 + 0.07 / (n : ℝ) ^ 2) * CycF.nsq w) ∧
      1.97 * Real.sqrt (det (Bᵀ * B)) ≤
        Real.sqrt (det ((CycF.Dil c ζ (roundVec a₀ m (roundP n)) * B)ᵀ *
          (CycF.Dil c ζ (roundVec a₀ m (roundP n)) * B))) := by
  set a' := roundVec a₀ m (roundP n) with ha'
  obtain ⟨hs, hi⟩ := proj_sym_idem B hB
  obtain ⟨hρ, hpos⟩ := rounded_projection_bound hn _ hs hi a₀ m hm hle hex hPa
  have hne : a' ≠ 0 := by
    intro h; have h' : roundVec a₀ m (roundP n) = 0 := h
    rw [h'] at hpos; simp [CycF.nsq] at hpos
  have hl23 := (CycF.lemma23 (c := c) hζ hpow hc hne).2.2.2.2
  refine ⟨fun w hw => ?_, ?_⟩
  · have h1 := hl23 W (0.15 / n) hW hNO w hw
    have h2 := one_add_three_theta_sq_le n (by omega)
    have h3 : 0 ≤ CycF.nsq w := by unfold CycF.nsq; exact dot_self_nonneg' w
    nlinarith
  · have hcov := U12L23.lemma23_covolume hζ hpow hc hne B hB T hT
    have hq : (79 / 80) ^ 2 ≤ CycF.nsq ((B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ a') / CycF.nsq a' := by
      rw [le_div_iff₀ hpos]; linarith
    have h197 : (1.97 : ℝ) ≤ 1 + CycF.nsq ((B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ a') / CycF.nsq a' := by
      have := det_factor_ge; linarith
    have hs0 : 0 ≤ Real.sqrt (det (Bᵀ * B)) := Real.sqrt_nonneg _
    nlinarith

/-! ### The product of dilations (Part (b)) -/

/-- The product of the first `k` dilations along `a 0, a 1, ...`. -/
noncomputable def Aseq {n : ℕ} (c : ℕ) (ζ : Matrix (Fin n) (Fin n) ℝ) (a : ℕ → Fin n → ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 => CycF.Dil c ζ (a k) * Aseq c ζ a k

lemma Aseq_comm {n c : ℕ} {ζ : Matrix (Fin n) (Fin n) ℝ} (hζ : ζᵀ * ζ = 1) (hpow : ζ ^ c = 1)
    (hc : 0 < c) {a : ℕ → Fin n → ℝ} (ha : ∀ k, a k ≠ 0) :
    ∀ k, ζ * Aseq c ζ a k = Aseq c ζ a k * ζ
  | 0 => by simp [Aseq]
  | k + 1 => by
    have h1 := (CycF.lemma23 (c := c) hζ hpow hc (ha k)).1
    have h2 := Aseq_comm hζ hpow hc ha k
    simp only [Aseq]
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]

/-- **Product of dilations.** If at each step `k < J` the vector `a k` is nearly orthogonal, with
constant `θ`, to the image of the invariant set `W₀` under the previous dilations, then
`‖A_k y‖² ≤ (1 + 3θ²)^k ‖y‖²` for `y ∈ W₀` and `k ≤ J`. -/
theorem dil_product {n c : ℕ} {ζ : Matrix (Fin n) (Fin n) ℝ} (hζ : ζᵀ * ζ = 1) (hpow : ζ ^ c = 1)
    (hc : 0 < c) {a : ℕ → Fin n → ℝ} (ha : ∀ k, a k ≠ 0) (W₀ : Set (Fin n → ℝ))
    (hW₀ : ∀ w ∈ W₀, ζ *ᵥ w ∈ W₀) (θ : ℝ) (J : ℕ)
    (hNO : ∀ k < J, ∀ y ∈ W₀, (a k ⬝ᵥ (Aseq c ζ a k *ᵥ y)) ^ 2 ≤
      θ ^ 2 * CycF.nsq (a k) * CycF.nsq (Aseq c ζ a k *ᵥ y)) :
    ∀ k ≤ J, ∀ y ∈ W₀, CycF.nsq (Aseq c ζ a k *ᵥ y) ≤ (1 + 3 * θ ^ 2) ^ k * CycF.nsq y := by
  intro k
  induction k with
  | zero => intro _ y _; simp [Aseq]
  | succ k ih =>
    intro hk y hy
    have hkJ : k < J := hk
    have ih' := ih hkJ.le y hy
    set W : Set (Fin n → ℝ) := {z | ∃ y ∈ W₀, z = Aseq c ζ a k *ᵥ y} with hWdef
    have hWinv : ∀ w ∈ W, ζ *ᵥ w ∈ W := by
      rintro w ⟨y', hy', rfl⟩
      refine ⟨ζ *ᵥ y', hW₀ y' hy', ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Aseq_comm hζ hpow hc ha k]
    have hWno : ∀ w ∈ W, (a k ⬝ᵥ w) ^ 2 ≤ θ ^ 2 * CycF.nsq (a k) * CycF.nsq w := by
      rintro w ⟨y', hy', rfl⟩
      exact hNO k hkJ y' hy'
    have hl := (CycF.lemma23 (c := c) hζ hpow hc (ha k)).2.2.2.2 W θ hWinv hWno
      (Aseq c ζ a k *ᵥ y) ⟨y, hy, rfl⟩
    have e : Aseq c ζ a (k + 1) *ᵥ y = CycF.Dil c ζ (a k) *ᵥ (Aseq c ζ a k *ᵥ y) := by
      simp only [Aseq]; rw [Matrix.mulVec_mulVec]
    rw [e]
    have h3 : (0 : ℝ) ≤ 1 + 3 * θ ^ 2 := by positivity
    calc _ ≤ (1 + 3 * θ ^ 2) * CycF.nsq (Aseq c ζ a k *ᵥ y) := hl
      _ ≤ (1 + 3 * θ ^ 2) * ((1 + 3 * θ ^ 2) ^ k * CycF.nsq y) := mul_le_mul_of_nonneg_left ih' h3
      _ = _ := by ring

/-- **Product bound with the constants of the procedure.** With `θ = 0.15/n` and `J ≤ 3 n²`
dilations, for `y ∈ W₀`:
`‖A y‖² ≤ (1 + 0.07/n²)^J ‖y‖² ≤ e^{0.21} ‖y‖² ≤ 1.44 ‖y‖²`, and `‖A y‖ ≤ 1.2 ‖y‖`
(indeed `e^{0.21} < 1.2337`, so `‖A y‖ ≤ 1.1107 ‖y‖`). -/
theorem dil_product_n {n c : ℕ} (hn : 1 ≤ n) {ζ : Matrix (Fin n) (Fin n) ℝ} (hζ : ζᵀ * ζ = 1)
    (hpow : ζ ^ c = 1) (hc : 0 < c) {a : ℕ → Fin n → ℝ} (ha : ∀ k, a k ≠ 0)
    (W₀ : Set (Fin n → ℝ)) (hW₀ : ∀ w ∈ W₀, ζ *ᵥ w ∈ W₀) (J : ℕ) (hJ : J ≤ 3 * n ^ 2)
    (hNO : ∀ k < J, ∀ y ∈ W₀, (a k ⬝ᵥ (Aseq c ζ a k *ᵥ y)) ^ 2 ≤
      (0.15 / (n : ℝ)) ^ 2 * CycF.nsq (a k) * CycF.nsq (Aseq c ζ a k *ᵥ y)) :
    ∀ y ∈ W₀, CycF.nsq (Aseq c ζ a J *ᵥ y) ≤ (1 + 0.07 / (n : ℝ) ^ 2) ^ J * CycF.nsq y ∧
      (1 + 0.07 / (n : ℝ) ^ 2) ^ J * CycF.nsq y ≤ Real.exp 0.21 * CycF.nsq y ∧
      Real.exp 0.21 * CycF.nsq y ≤ 1.44 * CycF.nsq y ∧
      Real.sqrt (CycF.nsq (Aseq c ζ a J *ᵥ y)) ≤ 1.2 * Real.sqrt (CycF.nsq y) := by
  intro y hy
  have hp := dil_product hζ hpow hc ha W₀ hW₀ (0.15 / n) J hNO J le_rfl y hy
  have h0 : 0 ≤ CycF.nsq y := by unfold CycF.nsq; exact dot_self_nonneg' y
  have hq := one_add_three_theta_sq_le n hn
  have hb : (0 : ℝ) ≤ 1 + 3 * (0.15 / (n : ℝ)) ^ 2 := by positivity
  have h1 : (1 + 3 * (0.15 / (n : ℝ)) ^ 2) ^ J ≤ (1 + 0.07 / (n : ℝ) ^ 2) ^ J :=
    pow_le_pow_left₀ hb hq J
  have h2 := pow_le_exp n J hn hJ
  have h3 := exp_021_le
  have hA : CycF.nsq (Aseq c ζ a J *ᵥ y) ≤ (1 + 0.07 / (n : ℝ) ^ 2) ^ J * CycF.nsq y :=
    hp.trans (mul_le_mul_of_nonneg_right h1 h0)
  refine ⟨hA, mul_le_mul_of_nonneg_right h2 h0, mul_le_mul_of_nonneg_right h3 h0, ?_⟩
  have hB : CycF.nsq (Aseq c ζ a J *ᵥ y) ≤ (1.2 : ℝ) ^ 2 * CycF.nsq y := by
    have := mul_le_mul_of_nonneg_right (pow_le_144 n J hn hJ) h0
    exact hA.trans this
  calc Real.sqrt (CycF.nsq (Aseq c ζ a J *ᵥ y)) ≤ Real.sqrt ((1.2 : ℝ) ^ 2 * CycF.nsq y) :=
        Real.sqrt_le_sqrt hB
    _ = 1.2 * Real.sqrt (CycF.nsq y) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- **Determinant of the image of `L(s)`.** If the product `A` of the dilations satisfies
`‖A y‖² ≤ 1.44 ‖y‖²` on the span of a basis `B₀` of `L(s)` (rank `r₀`), then
`det (A L(s)) ≤ 1.2^{r₀} det L(s)`. -/
theorem lambda0_det_le {n r₀ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin r₀) ℝ)
    (hB₀ : (B₀ᵀ * B₀).PosDef)
    (h : ∀ x : Fin r₀ → ℝ, CycF.nsq (A *ᵥ (B₀ *ᵥ x)) ≤ (1.2 : ℝ) ^ 2 * CycF.nsq (B₀ *ᵥ x)) :
    Real.sqrt (det ((A * B₀)ᵀ * (A * B₀))) ≤ (1.2 : ℝ) ^ r₀ * Real.sqrt (det (B₀ᵀ * B₀)) := by
  have hg := gram_det_le A B₀ hB₀ ((1.2 : ℝ) ^ 2) h
  have hnn : 0 ≤ det (B₀ᵀ * B₀) := hB₀.det_pos.le
  calc Real.sqrt (det ((A * B₀)ᵀ * (A * B₀)))
      ≤ Real.sqrt (((1.2 : ℝ) ^ 2) ^ r₀ * det (B₀ᵀ * B₀)) := Real.sqrt_le_sqrt hg
    _ = (1.2 : ℝ) ^ r₀ * Real.sqrt (det (B₀ᵀ * B₀)) := by
        rw [Real.sqrt_mul (by positivity), ← pow_mul, mul_comm 2 r₀, pow_mul,
          Real.sqrt_sq (by positivity)]

/-! ### Counting the dilations (Part (c)) -/

/-- **Counting.** In a run with events `evs` (dilations of factor at least `1.97`, cuts of factor at
most `(2 h d)^k` for the rank `k` removed), with `rk L₁ = n₁`, `r₀ = rk L(s)`, if
`det A L(s) ≤ 1.2^{r₀} det L(s)`, the quotient bound holds for the final lattice `M` and the
determinant lower bound holds for `L₁`, then the number `J` of dilations satisfies `J ≤ 2 n²`, so
at most `2 n² + 1 ≤ 3 n²` answers can be of the nearly orthogonal kind. -/
theorem run_count {n n₁ r₀ : ℕ} (hn : 2 ≤ n) (hr : r₀ ≤ n₁) (hn₁ : n₁ ≤ n) {d : ℝ} (hd : 0 < d)
    {D₁ DLs DΛ : ℝ} (hD₁ : 0 < D₁) (hLs : 0 < DLs) (hΛn : 0 ≤ DΛ) (evs : List Ev)
    (hgood : Good (2 * hC n * d) evs) (hl : nCut evs ≤ n₁ - r₀)
    (hΛ0 : DΛ ≤ 1.2 ^ r₀ * DLs)
    (hL22 : Lemma22Quotient (detAfter D₁ evs) DΛ (hC n * d) (n₁ - nCut evs - r₀))
    (hL37 : Lemma37bLower D₁ DLs d n (n₁ - r₀)) :
    nDil evs ≤ 2 * n ^ 2 ∧ 2 * n ^ 2 + 1 ≤ 3 * n ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hh := hC_pos n
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hB : 0 < 2 * hC n * d := by positivity
  have hM := detAfter_pos _ evs D₁ hD₁ hgood
  have hΛ : 0 < DΛ := by
    rcases hΛn.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hL22
      unfold Lemma22Quotient at this
      rw [← h, zero_mul] at this
      linarith
  have A1 := log_det_run _ evs D₁ hD₁ hgood
  have A4 := logCuts_le _ hB evs hgood
  have hl2 : Real.log (2 * hC n * d) = Real.log 2 + Real.log (hC n) + Real.log d := by
    rw [Real.log_mul (by positivity) hd.ne', Real.log_mul (by norm_num) hh.ne']
  have hl3 : Real.log (hC n * d) = Real.log (hC n) + Real.log d := Real.log_mul hh.ne' hd.ne'
  have hl4 : Real.log (2 * hC n * Real.sqrt n) = Real.log 2 + Real.log (hC n) + (1 / 2) * Real.log n := by
    rw [Real.log_mul (by positivity) hsq.ne', Real.log_mul (by norm_num) hh.ne',
      Real.log_sqrt hn0.le]; ring
  have hl5 : Real.log (d / Real.sqrt n) = Real.log d - (1 / 2) * Real.log n := by
    rw [Real.log_div hd.ne' hsq.ne', Real.log_sqrt hn0.le]; ring
  -- A2
  have A2 : Real.log (detAfter D₁ evs) ≤ Real.log DLs + r₀ * Real.log 1.2 +
      (n₁ - nCut evs - r₀ : ℕ) * (Real.log (hC n) + Real.log d) := by
    have h1 : Real.log (detAfter D₁ evs) ≤ Real.log (DΛ * (hC n * d) ^ (n₁ - nCut evs - r₀)) :=
      Real.log_le_log hM hL22
    rw [Real.log_mul hΛ.ne' (by positivity), Real.log_pow, hl3] at h1
    have h2 : Real.log DΛ ≤ Real.log (1.2 ^ r₀ * DLs) := Real.log_le_log hΛ hΛ0
    rw [Real.log_mul (by positivity) hLs.ne', Real.log_pow] at h2
    linarith
  -- A3
  have A3 : Real.log DLs + (n₁ - r₀ : ℕ) * (Real.log d - (1 / 2) * Real.log n) ≤ Real.log D₁ := by
    have h1 : Real.log (DLs * (d / Real.sqrt n) ^ (n₁ - r₀)) ≤ Real.log D₁ :=
      Real.log_le_log (by positivity) hL37
    rw [Real.log_mul hLs.ne' (by positivity), Real.log_pow, hl5] at h1
    exact h1
  rw [hl2] at A4
  have hJ : (nDil evs : ℝ) * Real.log 1.97 ≤
      r₀ * Real.log 1.2 + ((n₁ : ℝ) - r₀) * Real.log (2 * hC n * Real.sqrt n) := by
    set l := nCut evs with hldef
    have hm : n₁ - l - r₀ + l + r₀ = n₁ := by omega
    have hsum : ((n₁ - l - r₀ : ℕ) : ℝ) + l + r₀ = n₁ := by exact_mod_cast hm
    have hsum2 : ((n₁ - r₀ : ℕ) : ℝ) = ((n₁ - l - r₀ : ℕ) : ℝ) + l := by
      have : n₁ - r₀ = (n₁ - l - r₀) + l := by omega
      exact_mod_cast this
    have hl0 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlr : (l : ℝ) ≤ ((n₁ - r₀ : ℕ) : ℝ) := by exact_mod_cast hl
    have hmn : (0 : ℝ) ≤ ((n₁ - l - r₀ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hl4, ← hsum]
    rw [hsum2] at A3
    nlinarith [mul_nonneg hmn hl0]
  exact ⟨(count_bound n n₁ r₀ (nDil evs) hn hr hn₁ hJ).1, (count_bound n n₁ r₀ (nDil evs) hn hr hn₁ hJ).2.2⟩

/-- **Numerical part of the dilation-and-reduce procedure for module lattices**
(parts (b) and (c) of the proof of the module version of the properties of the procedure).

* (i) One dilation along the rounded vector of `a₀` (precision `p = ⌈log₂ (40 n^{3/2})⌉`) multiplies
  the squared norms of vectors of an invariant set, on which `a'` is nearly orthogonal with constant
  `0.15/n`, by at most `1 + 0.07/n²`, and the covolume of the lattice `B` by at least `1.97`.
* (ii) After `J ≤ 3 n²` dilations, `‖A y‖² ≤ (1 + 0.07/n²)^J ‖y‖² ≤ e^{0.21} ‖y‖² ≤ 1.44 ‖y‖²` on the
  invariant set, hence `‖A y‖ ≤ 1.2 ‖y‖`, and `det (A L(s)) ≤ 1.2^{r₀} det L(s)`.
* (iii) With the quotient bound and the determinant lower bound as named inputs, the number of
  dilations is at most `2 n²`, so at most `2 n² + 1 ≤ 3 n²` answers of the nearly orthogonal kind. -/
theorem dilate_reduce_numerics {n c k r₀ n₁ : ℕ} (hn : 2 ≤ n) {ζ : Matrix (Fin n) (Fin n) ℝ}
    (hζ : ζᵀ * ζ = 1) (hpow : ζ ^ c = 1) (hc : 0 < c)
    -- data and hypotheses of (i)
    (B : Matrix (Fin n) (Fin k) ℝ) (hB : (Bᵀ * B).PosDef) (T : Matrix (Fin k) (Fin k) ℝ)
    (hT : ζ * B = B * T) (a₀ : Fin n → ℝ) (m : ℝ) (hm : 0 < m) (hle : ∀ i, |a₀ i| ≤ m)
    (hex : ∃ i, |a₀ i| = m) (hPa : (B * (Bᵀ * B)⁻¹ * Bᵀ) *ᵥ a₀ = a₀)
    (W : Set (Fin n → ℝ)) (hW : ∀ w ∈ W, ζ *ᵥ w ∈ W)
    (hNO : ∀ w ∈ W, (roundVec a₀ m (roundP n) ⬝ᵥ w) ^ 2 ≤
      (0.15 / (n : ℝ)) ^ 2 * CycF.nsq (roundVec a₀ m (roundP n)) * CycF.nsq w)
    -- data and hypotheses of (ii)
    (a : ℕ → Fin n → ℝ) (ha : ∀ j, a j ≠ 0) (W₀ : Set (Fin n → ℝ))
    (hW₀ : ∀ w ∈ W₀, ζ *ᵥ w ∈ W₀) (J : ℕ) (hJ : J ≤ 3 * n ^ 2)
    (hNO₀ : ∀ j < J, ∀ y ∈ W₀, (a j ⬝ᵥ (Aseq c ζ a j *ᵥ y)) ^ 2 ≤
      (0.15 / (n : ℝ)) ^ 2 * CycF.nsq (a j) * CycF.nsq (Aseq c ζ a j *ᵥ y))
    (B₀ : Matrix (Fin n) (Fin r₀) ℝ) (hB₀ : (B₀ᵀ * B₀).PosDef) (hspan : ∀ x, B₀ *ᵥ x ∈ W₀)
    -- data and hypotheses of (iii)
    {d : ℝ} (hd : 0 < d) {D₁ : ℝ} (hD₁ : 0 < D₁) (evs : List Ev)
    (hgood : Good (2 * hC n * d) evs) (hr : r₀ ≤ n₁) (hn₁ : n₁ ≤ n) (hl : nCut evs ≤ n₁ - r₀)
    (hL22 : Lemma22Quotient (detAfter D₁ evs)
      (Real.sqrt (det ((Aseq c ζ a J * B₀)ᵀ * (Aseq c ζ a J * B₀)))) (hC n * d)
      (n₁ - nCut evs - r₀))
    (hL37 : Lemma37bLower D₁ (Real.sqrt (det (B₀ᵀ * B₀))) d n (n₁ - r₀)) :
    ((∀ w ∈ W, CycF.nsq (CycF.Dil c ζ (roundVec a₀ m (roundP n)) *ᵥ w) ≤
        (1 + 0.07 / (n : ℝ) ^ 2) * CycF.nsq w) ∧
      1.97 * Real.sqrt (det (Bᵀ * B)) ≤
        Real.sqrt (det ((CycF.Dil c ζ (roundVec a₀ m (roundP n)) * B)ᵀ *
          (CycF.Dil c ζ (roundVec a₀ m (roundP n)) * B)))) ∧
    ((∀ y ∈ W₀, CycF.nsq (Aseq c ζ a J *ᵥ y) ≤ (1 + 0.07 / (n : ℝ) ^ 2) ^ J * CycF.nsq y ∧
        (1 + 0.07 / (n : ℝ) ^ 2) ^ J * CycF.nsq y ≤ Real.exp 0.21 * CycF.nsq y ∧
        Real.exp 0.21 * CycF.nsq y ≤ 1.44 * CycF.nsq y ∧
        Real.sqrt (CycF.nsq (Aseq c ζ a J *ᵥ y)) ≤ 1.2 * Real.sqrt (CycF.nsq y)) ∧
      Real.sqrt (det ((Aseq c ζ a J * B₀)ᵀ * (Aseq c ζ a J * B₀))) ≤
        (1.2 : ℝ) ^ r₀ * Real.sqrt (det (B₀ᵀ * B₀))) ∧
    (nDil evs ≤ 2 * n ^ 2 ∧ 2 * n ^ 2 + 1 ≤ 3 * n ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  have h1 := dilation_step hn hζ hpow hc B hB T hT a₀ m hm hle hex hPa W hW hNO
  have h2 := dil_product_n hn1 hζ hpow hc ha W₀ hW₀ J hJ hNO₀
  have h3 : Real.sqrt (det ((Aseq c ζ a J * B₀)ᵀ * (Aseq c ζ a J * B₀))) ≤
      (1.2 : ℝ) ^ r₀ * Real.sqrt (det (B₀ᵀ * B₀)) := by
    apply lambda0_det_le _ B₀ hB₀
    intro x
    obtain ⟨-, -, hh, -⟩ := h2 (B₀ *ᵥ x) (hspan x)
    obtain ⟨hh0, hh1, -, -⟩ := h2 (B₀ *ᵥ x) (hspan x)
    have := hh0.trans (hh1.trans hh)
    norm_num at this ⊢
    linarith
  have hLs : 0 < Real.sqrt (det (B₀ᵀ * B₀)) := Real.sqrt_pos.2 hB₀.det_pos
  have h4 := run_count hn hr hn₁ hd hD₁ hLs (Real.sqrt_nonneg _) evs hgood hl h3 hL22 hL37
  exact ⟨h1, ⟨h2, h3⟩, h4⟩

end U12Q1
