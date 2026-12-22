import NcConv.Sym
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# Isotropic data in every dimension: symmetry of the predictor and convergence

Stop-gradient flow (`C = A`) with `Σ = ρ I`, on the time interval `[0, ∞)`. Norms are Frobenius norms.

* `bounded_iso`: for every symmetric `Σyx`, every solution is bounded.
* `sym_decay_full`: for every symmetric `Σyx`, `‖B - Bᵀ‖ ≤ (‖B₀ - B₀ᵀ‖ + c t) e^{-λ t}`.
* `S_flow`: for `Σyx = τ I` and `S = (B + Bᵀ)/2`, `S' = -(λ S - τ S² + ρ S³) + g` with `‖g‖ ≤ C (1 + t) e^{-λ t}`.
* `converges_iso`: for `τ > 0` and `τ² ≠ 4 ρ λ`, every solution converges to an equilibrium `(A*, B*)` with `B*`
  positive semidefinite, eigenvalues among `0` and the roots of `ρ b² - τ b + λ`, and `A* A*ᵀ = B* B*`.

The convergence of `S` follows from the energy `tr f(S)`, `f' (b) = λ b - τ b² + ρ b³`: every zero `z` of `f'` is
simple, so `|f(s) - f(z)| ≤ C f'(s)²` near `z`, which gives exponential decay of the energy to its limit.
-/

set_option linter.unusedSectionVars false

open Matrix Filter Topology Set
open scoped Matrix.Norms.Frobenius

namespace NcConv

variable {n m l p : Type*} [Fintype n] [Fintype m] [Fintype l] [Fintype p]

/-! ## Norm facts -/

lemma norm_sq_trace (M : Matrix n m ℝ) : ‖M‖ ^ 2 = trace (Mᵀ * M) := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt h0]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, trace, diag, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  simp only [sq]

lemma norm_sq_sum (M : Matrix n m ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [norm_sq_trace]
  simp only [trace, diag, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  simp only [sq]

lemma abs_entry_le (M : Matrix n m ℝ) (i : n) (j : m) : |M i j| ≤ ‖M‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_sum]
  exact le_trans (Finset.single_le_sum (f := fun j => M i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma norm_le_sum_abs (M : Matrix n m ℝ) : ‖M‖ ≤ ∑ i, ∑ j, |M i j| := by
  have h0 : 0 ≤ ∑ i, ∑ j, |M i j| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_of_sq_le_sq ?_ h0
  rw [norm_sq_sum, sq (∑ i, ∑ j, |M i j|), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← sq_abs, sq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact le_trans (Finset.single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

lemma abs_trace_le (X Y : Matrix n m ℝ) : |trace (Xᵀ * Y)| ≤ ‖X‖ * ‖Y‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_sum, norm_sq_sum]
  have e : trace (Xᵀ * Y) = ∑ q : n × m, X q.1 q.2 * Y q.1 q.2 := by
    simp only [trace, diag, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [e]
  simpa [Fintype.sum_prod_type] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q : n × m => X q.1 q.2) (fun q => Y q.1 q.2)

lemma norm_smul_le' (c : ℝ) (M : Matrix n m ℝ) : ‖c • M‖ = |c| * ‖M‖ := by
  rw [norm_smul, Real.norm_eq_abs]

lemma norm_mul3 (X : Matrix n m ℝ) (Y : Matrix m l ℝ) (Z : Matrix l p ℝ) : ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
  (frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _))

lemma norm_mul_le_of {X : Matrix n m ℝ} {Y : Matrix m l ℝ} {a b : ℝ} (hX : ‖X‖ ≤ a) (hY : ‖Y‖ ≤ b) :
    ‖X * Y‖ ≤ a * b :=
  (frobenius_norm_mul _ _).trans
    (mul_le_mul hX hY (norm_nonneg _) ((norm_nonneg _).trans hX))

/-! ## Calculus on `[0, ∞)` -/

/-- Entrywise derivative on `[0, ∞)` of a matrix-valued curve. -/
def HasFwd (X : ℝ → Matrix m l ℝ) (X' : Matrix m l ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivWithinAt (fun s => X s i j) (X' i j) (Ici 0) t

lemma HasFwd.congr_deriv {X : ℝ → Matrix m l ℝ} {A B : Matrix m l ℝ} {t : ℝ} (h : HasFwd X A t) (e : A = B) :
    HasFwd X B t := e ▸ h

lemma HasFwd.add {X Y : ℝ → Matrix m l ℝ} {X' Y' : Matrix m l ℝ} {t : ℝ} (hX : HasFwd X X' t)
    (hY : HasFwd Y Y' t) : HasFwd (fun s => X s + Y s) (X' + Y') t := fun i j => by
  simpa using (hX i j).fun_add (hY i j)

lemma HasFwd.sub {X Y : ℝ → Matrix m l ℝ} {X' Y' : Matrix m l ℝ} {t : ℝ} (hX : HasFwd X X' t)
    (hY : HasFwd Y Y' t) : HasFwd (fun s => X s - Y s) (X' - Y') t := fun i j => by
  simpa using (hX i j).fun_sub (hY i j)

lemma HasFwd.const_smul {X : ℝ → Matrix m l ℝ} {X' : Matrix m l ℝ} {t : ℝ} (hX : HasFwd X X' t) (c : ℝ) :
    HasFwd (fun s => c • X s) (c • X') t := fun i j => by
  simpa using (hX i j).const_mul c

lemma HasFwd.fun_smul {X : ℝ → Matrix m l ℝ} {X' : Matrix m l ℝ} {c : ℝ → ℝ} {c' t : ℝ}
    (hc : HasDerivAt c c' t) (hX : HasFwd X X' t) : HasFwd (fun s => c s • X s) (c' • X t + c t • X') t :=
  fun i j => by
    have h := hc.hasDerivWithinAt.fun_mul (hX i j)
    simpa using h

lemma HasFwd.mul {X : ℝ → Matrix m l ℝ} {Y : ℝ → Matrix l p ℝ} {X' : Matrix m l ℝ} {Y' : Matrix l p ℝ} {t : ℝ}
    (hX : HasFwd X X' t) (hY : HasFwd Y Y' t) : HasFwd (fun s => X s * Y s) (X' * Y t + X t * Y') t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun r _ => (hX i r).fun_mul (hY r j)

lemma HasFwd.transpose {X : ℝ → Matrix m l ℝ} {X' : Matrix m l ℝ} {t : ℝ} (h : HasFwd X X' t) :
    HasFwd (fun s => (X s)ᵀ) X'ᵀ t := fun i j => by
  simpa only [transpose_apply] using h j i

lemma HasFwd.trace {X : ℝ → Matrix n n ℝ} {X' : Matrix n n ℝ} {t : ℝ} (h : HasFwd X X' t) :
    HasDerivWithinAt (fun s => trace (X s)) (trace X') (Ici 0) t := by
  simp only [Matrix.trace, diag]
  exact HasDerivWithinAt.fun_sum fun i _ => h i i

lemma fwd_antitone {f f' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t, a ≤ t → t ≤ b → HasDerivWithinAt f (f' t) (Ici 0) t)
    (h' : ∀ t, a < t → t < b → f' t ≤ 0) : f b ≤ f a := by
  have : AntitoneOn f (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b) ?_ ?_ ?_
    · intro t ht
      exact (hf t ht.1 ht.2).continuousWithinAt.mono fun s hs => ha.trans hs.1
    · intro t ht
      rw [interior_Icc] at ht ⊢
      exact (hf t ht.1.le ht.2.le).mono fun s hs => ha.trans hs.1.le
    · intro t ht
      rw [interior_Icc] at ht
      exact h' t ht.1 ht.2
  exact this (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

/-- A function that does not increase above the level `M` stays below `max (f 0) M`. -/
lemma fwd_le_max {f f' : ℝ → ℝ} {M : ℝ} (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    (h' : ∀ t, 0 ≤ t → M < f t → f' t ≤ 0) {t : ℝ} (ht : 0 ≤ t) : f t ≤ max (f 0) M := by
  by_contra hc
  rw [not_le] at hc
  set C := max (f 0) M
  set T := Icc 0 t ∩ f ⁻¹' Iic C
  have hcont : ContinuousOn f (Icc 0 t) := fun s hs =>
    (hf s hs.1).continuousWithinAt.mono fun u hu => hu.1
  have hTc : IsClosed T := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hTne : T.Nonempty := ⟨0, left_mem_Icc.2 ht, le_max_left (f 0) M⟩
  have hTb : BddAbove T := ⟨t, fun s hs => hs.1.2⟩
  have hs := hTc.csSup_mem hTne hTb
  set s := sSup T
  have h1 : f t ≤ f s := by
    refine fwd_antitone (f' := f') hs.1.1 hs.1.2 (fun u hu _ => hf u (hs.1.1.trans hu)) fun u hu hut => ?_
    refine h' u (hs.1.1.trans hu.le) ?_
    have : u ∉ T := fun h => (le_csSup hTb h).not_gt hu
    have : ¬ f u ≤ C := fun h => this ⟨⟨hs.1.1.trans hu.le, hut.le⟩, h⟩
    exact lt_of_le_of_lt (le_max_right _ _) (not_le.1 this)
  exact absurd (h1.trans hs.2) (not_le.2 hc)

/-- Increments from a bound on the derivative. -/
lemma fwd_incr {x x' : ℝ → ℝ} {a b K : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : ∀ t, a ≤ t → HasDerivWithinAt x (x' t) (Ici 0) t) (hK : ∀ t, a ≤ t → |x' t| ≤ K) :
    |x b - x a| ≤ K * (b - a) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := x) (f' := x') (s := Ici a) (C := K)
    (fun t ht => (hx t ht).mono (Ici_subset_Ici.2 ha)) (fun t ht => by simpa using hK t ht) (convex_Ici a)
    (self_mem_Ici) (mem_Ici.2 hab)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] using h

lemma exp_hasDerivAt (c t : ℝ) : HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp

lemma tendsto_exp_neg {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    Tendsto (fun t => c * Real.exp (-ν * t)) atTop (𝓝 0) := by
  have : Tendsto (fun t => Real.exp (-ν * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hν)
  simpa using this.const_mul c

/-- A curve with geometrically small oscillation on unit intervals converges exponentially. -/
lemma exp_conv {x : ℝ → ℝ} {ν C T : ℝ} (hν : 0 < ν)
    (h : ∀ t, T ≤ t → ∀ s, t ≤ s → s ≤ t + 1 → |x s - x t| ≤ C * Real.exp (-ν * t)) :
    ∃ L C', ∀ t, T ≤ t → |x t - L| ≤ C' * Real.exp (-ν * t) := by
  set r := Real.exp (-ν)
  have hr : r < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hν)
  set u : ℕ → ℝ := fun k => x (T + k)
  have he : ∀ k : ℕ, Real.exp (-ν * (T + k)) = Real.exp (-ν * T) * r ^ k := fun k => by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hu : ∀ k, dist (u k) (u (k + 1)) ≤ (C * Real.exp (-ν * T)) * r ^ k := fun k => by
    have := h (T + k) (le_add_of_nonneg_right k.cast_nonneg) (T + (k + 1 : ℕ))
      (by push_cast; linarith) (by push_cast; linarith)
    rw [he] at this
    rw [dist_comm, Real.dist_eq, mul_assoc]
    exact this
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr hu)
  have hC : 0 ≤ C := by
    have := h T le_rfl T le_rfl (by linarith)
    simp only [sub_self, abs_zero] at this
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine ⟨L, (C + C / (1 - r)) * Real.exp ν, fun t ht => ?_⟩
  set k := ⌊t - T⌋₊
  have hk1 : (k : ℝ) ≤ t - T := Nat.floor_le (sub_nonneg.2 ht)
  have hk2 : t - T < k + 1 := Nat.lt_floor_add_one _
  have a1 := h (T + k) (le_add_of_nonneg_right k.cast_nonneg) t (by linarith) (by linarith)
  have a2 := dist_le_of_le_geometric_of_tendsto r _ hr hu hL k
  rw [Real.dist_eq] at a2
  have a3 : C * Real.exp (-ν * T) * r ^ k / (1 - r) = C / (1 - r) * Real.exp (-ν * (T + k)) := by
    rw [he]; ring
  rw [a3] at a2
  have a4 : Real.exp (-ν * (T + k)) ≤ Real.exp ν * Real.exp (-ν * t) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have a5 : 0 ≤ C + C / (1 - r) := add_nonneg hC (div_nonneg hC (sub_nonneg.2 hr.le))
  calc |x t - L| ≤ |x t - x (T + k)| + |x (T + k) - L| := abs_sub_le _ _ _
    _ ≤ C * Real.exp (-ν * (T + k)) + C / (1 - r) * Real.exp (-ν * (T + k)) := add_le_add a1 a2
    _ = (C + C / (1 - r)) * Real.exp (-ν * (T + k)) := by ring
    _ ≤ (C + C / (1 - r)) * (Real.exp ν * Real.exp (-ν * t)) := mul_le_mul_of_nonneg_left a4 a5
    _ = (C + C / (1 - r)) * Real.exp ν * Real.exp (-ν * t) := by ring

/-! ## Solutions on `[0, ∞)` -/

variable [DecidableEq m]

/-- A solution of the stop-gradient flow on `[0, ∞)` with `Σ = ρ I` and `Σyx = Sy`. -/
def IsSolFwd (lam rho : ℝ) (Sy : Matrix m m ℝ) (A : ℝ → Matrix n m ℝ) (B : ℝ → Matrix n n ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasFwd A (fieldA lam (rho • 1) Sy (A t) (B t) (A t)) t ∧
    HasFwd B (fieldB lam (rho • 1) Sy (A t) (B t) (A t)) t

variable {lam rho tau : ℝ} {Sy : Matrix m m ℝ} {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix n n ℝ}

lemma fieldA_iso (A : Matrix n m ℝ) (B : Matrix n n ℝ) :
    fieldA lam (rho • 1) Sy A B A = -(rho • (Bᵀ * B * A) - Bᵀ * (A * Sy) + lam • A) := by
  simp only [fieldA, resid, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_assoc]

lemma fieldB_iso (A : Matrix n m ℝ) (B : Matrix n n ℝ) :
    fieldB lam (rho • 1) (tau • 1) A B A
      = -(rho • (B * (A * Aᵀ)) - tau • (A * Aᵀ) + lam • B) := by
  simp only [fieldB, resid, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The gap law on `[0, ∞)`. -/
lemma gap_fwd (h : IsSolFwd lam rho Sy A B) {t : ℝ} (ht : 0 ≤ t) :
    gap (A t) (B t) = Real.exp (-2 * lam * t) • gap (A 0) (B 0) := by
  have hX : ∀ s, 0 ≤ s → HasFwd (fun s => Real.exp (2 * lam * s) • gap (A s) (B s)) 0 s := by
    intro s hs
    obtain ⟨hA, hB⟩ := h s hs
    have hg : HasFwd (fun s => gap (A s) (B s)) ((-2 * lam) • gap (A s) (B s)) s := by
      refine ((hB.transpose.mul hB).sub (hA.mul hA.transpose)).congr_deriv ?_
      rw [← gap_field lam (A s) (B s) (resid (rho • 1) Sy (A s) (B s) (A s))]
      simp only [fieldA, fieldB]
    refine (HasFwd.fun_smul (exp_hasDerivAt (2 * lam) s) hg).congr_deriv ?_
    rw [smul_smul, ← add_smul, show 2 * lam * Real.exp (2 * lam * s) + Real.exp (2 * lam * s) * (-2 * lam) = 0 by
      ring, zero_smul]
  have hc : Real.exp (2 * lam * t) • gap (A t) (B t) = gap (A 0) (B 0) := by
    ext i j
    have h1 : ∀ u, (0:ℝ) ≤ u → u ≤ t → HasDerivWithinAt
        (fun s => (Real.exp (2 * lam * s) • gap (A s) (B s)) i j) 0 (Ici 0) u := fun u hu _ => by
      simpa using hX u hu i j
    have a := fwd_antitone (f' := fun _ => (0:ℝ)) le_rfl ht h1 (fun _ _ _ => le_rfl)
    have b := fwd_antitone (f := fun s => -(Real.exp (2 * lam * s) • gap (A s) (B s)) i j)
      (f' := fun _ => (0:ℝ)) le_rfl ht (fun u hu hu' => by simpa using (h1 u hu hu').fun_neg)
      (fun _ _ _ => le_rfl)
    have := le_antisymm a (neg_le_neg_iff.1 b)
    simpa using this
  rw [← hc, smul_smul, ← Real.exp_add]
  simp

lemma norm_gap_le (hlam : 0 ≤ lam) (h : IsSolFwd lam rho Sy A B) {t : ℝ} (ht : 0 ≤ t) :
    ‖gap (A t) (B t)‖ = Real.exp (-2 * lam * t) * ‖gap (A 0) (B 0)‖ ∧
      ‖gap (A t) (B t)‖ ≤ ‖gap (A 0) (B 0)‖ := by
  have e : ‖gap (A t) (B t)‖ = Real.exp (-2 * lam * t) * ‖gap (A 0) (B 0)‖ := by
    rw [gap_fwd h ht, norm_smul_le', abs_of_pos (Real.exp_pos _)]
  refine ⟨e, e ▸ mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)⟩
  nlinarith

/-! ## Boundedness -/

/-- **Boundedness.** Every solution on `[0, ∞)` is bounded. -/
theorem bounded_iso (hlam : 0 < lam) (hrho : 0 < rho) (h : IsSolFwd lam rho Sy A B) :
    ∃ C, ∀ t, 0 ≤ t → ‖A t‖ ≤ C ∧ ‖B t‖ ≤ C := by
  classical
  set f : ℝ → ℝ := fun t => trace (A t * (A t)ᵀ)
  set d := |trace (gap (A 0) (B 0))|
  set δ := ‖gap (A 0) (B 0)‖
  set σ := ‖Sy‖
  set K : ℝ := Fintype.card n + 1
  set M : ℝ := 1 + d + 2 * K * δ + 8 * σ ^ 2 * K ^ 4 / rho ^ 2
  have hf0 : ∀ t, f t = ‖A t‖ ^ 2 := fun t => by
    rw [norm_sq_trace]; exact trace_mul_comm _ _
  have hfn : ∀ t, 0 ≤ f t := fun t => by rw [hf0]; positivity
  have hBsq : ∀ t, 0 ≤ t → ‖B t‖ ^ 2 ≤ f t + d := by
    intro t ht
    have e : ‖B t‖ ^ 2 = f t + trace (gap (A t) (B t)) := by
      rw [norm_sq_trace]; simp only [f, gap, trace_sub]; ring
    have : trace (gap (A t) (B t)) ≤ d := by
      rw [gap_fwd h ht, trace_smul, smul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le) ?_
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith))
    linarith
  set f' : ℝ → ℝ := fun t =>
    2 * trace (fieldA lam (rho • 1) Sy (A t) (B t) (A t) * (A t)ᵀ)
  have hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t := by
    intro t ht
    have hA := (h t ht).1
    refine (hA.mul hA.transpose).trace.congr_deriv ?_
    simp only [f']
    rw [trace_add, two_mul]
    congr 1
    rw [← trace_transpose, transpose_mul, transpose_transpose]
  have hf' : ∀ t, 0 ≤ t → M < f t → f' t ≤ 0 := by
    intro t ht hM
    set P := A t * (A t)ᵀ
    have hPt : Pᵀ = P := by simp [P]
    have hDP : gap (A t) (B t) = (B t)ᵀ * B t - P := rfl
    have e : trace (fieldA lam (rho • 1) Sy (A t) (B t) (A t) * (A t)ᵀ)
        = -rho * trace (Pᵀ * P) - rho * trace ((gap (A t) (B t))ᵀ * P)
          + trace ((B t)ᵀ * (A t * Sy * (A t)ᵀ)) - lam * f t := by
      have hDt : (gap (A t) (B t))ᵀ = gap (A t) (B t) := by simp [gap]
      rw [hDt, hPt, fieldA_iso, hDP]
      simp only [f, P, Matrix.neg_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, trace_neg, trace_add,
        trace_sub, trace_smul, smul_eq_mul, Matrix.mul_assoc]
      ring
    set q := ‖P‖
    have h1 : trace (Pᵀ * P) = q ^ 2 := (norm_sq_trace P).symm
    have h2 : -trace ((gap (A t) (B t))ᵀ * P) ≤ δ * q :=
      (neg_le_abs _).trans ((abs_trace_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_gap_le hlam.le h ht).2 (norm_nonneg _)))
    have h3 : trace ((B t)ᵀ * (A t * Sy * (A t)ᵀ)) ≤ ‖B t‖ * (σ * f t) := by
      refine (le_abs_self _).trans ((abs_trace_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
      refine (norm_mul3 _ _ _).trans (le_of_eq ?_)
      rw [frobenius_norm_transpose, hf0]; ring
    have h4 : f t ≤ K * q := by
      have h5 : f t ≤ ‖(1 : Matrix n n ℝ)‖ * q := by
        have := (le_abs_self _).trans (abs_trace_le (1 : Matrix n n ℝ) P)
        simpa [f, P] using this
      have h6 : ‖(1 : Matrix n n ℝ)‖ ≤ K := by
        have : ‖(1 : Matrix n n ℝ)‖ ^ 2 = Fintype.card n := by
          rw [norm_sq_trace]; simp
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [this]; simp only [K]
        have : (0:ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
        nlinarith
      exact h5.trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
    have hK : 0 < K := by positivity
    have hd0 : 0 ≤ d := abs_nonneg _
    have hδ0 : 0 ≤ δ := norm_nonneg _
    have hσ0 : 0 ≤ σ := norm_nonneg _
    have hM1 : 0 ≤ 8 * σ ^ 2 * K ^ 4 / rho ^ 2 := by positivity
    have hKδ : 0 ≤ 2 * K * δ := by positivity
    have hfd : d ≤ f t := by simp only [M] at hM; linarith
    have hf1 : 1 ≤ f t := by simp only [M] at hM; linarith
    have hfδ : 2 * K * δ ≤ f t := by simp only [M] at hM; linarith
    have hfσ : 8 * σ ^ 2 * K ^ 4 ≤ f t * rho ^ 2 := by
      rw [← div_le_iff₀ (by positivity)]; simp only [M] at hM; linarith
    set b := ‖B t‖
    have hb0 : 0 ≤ b := norm_nonneg _
    have hb : b ^ 2 ≤ 2 * f t := by have := hBsq t ht; linarith
    have key : σ * K * b ≤ rho * f t / (2 * K) := by
      refine le_of_sq_le_sq ?_ (div_nonneg (mul_nonneg hrho.le (hfn t)) (by positivity))
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h7 : (σ * K * b) ^ 2 * (2 * K) ^ 2 = 4 * σ ^ 2 * K ^ 4 * b ^ 2 := by ring
      rw [h7]
      have h8 : 4 * σ ^ 2 * K ^ 4 * b ^ 2 ≤ 4 * σ ^ 2 * K ^ 4 * (2 * f t) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      have h9 : 8 * σ ^ 2 * K ^ 4 * f t ≤ f t * rho ^ 2 * f t := mul_le_mul_of_nonneg_right hfσ (hfn t)
      nlinarith
    have hq : f t / K ≤ q := by rw [div_le_iff₀ hK]; linarith [h4]
    have hδf : δ ≤ f t / (2 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hfinal : rho * δ + σ * K * b ≤ rho * q := by
      have h10 : rho * δ ≤ rho * (f t / (2 * K)) := mul_le_mul_of_nonneg_left hδf hrho.le
      have h11 : rho * (f t / K) ≤ rho * q := mul_le_mul_of_nonneg_left hq hrho.le
      have h12 : rho * (f t / (2 * K)) + rho * f t / (2 * K) = rho * (f t / K) := by
        field_simp; ring
      linarith
    have h13 : b * (σ * f t) ≤ σ * K * b * q := by
      have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hb0 hσ0)
      nlinarith
    have h14 : (rho * δ + σ * K * b) * q ≤ rho * q * q :=
      mul_le_mul_of_nonneg_right hfinal (norm_nonneg _)
    have h15 : rho * -trace ((gap (A t) (B t))ᵀ * P) ≤ rho * (δ * q) := mul_le_mul_of_nonneg_left h2 hrho.le
    have h16 : 0 ≤ lam * f t := mul_nonneg hlam.le (hfn t)
    have : trace (fieldA lam (rho • 1) Sy (A t) (B t) (A t) * (A t)ᵀ) ≤ 0 := by
      rw [e, h1]; nlinarith
    simp only [f']; linarith
  set C0 := max (f 0) M
  have hbd : ∀ t, 0 ≤ t → f t ≤ C0 := fun t ht => fwd_le_max hf hf' ht
  refine ⟨Real.sqrt (C0 + d), fun t ht => ⟨?_, ?_⟩⟩
  · refine Real.le_sqrt_of_sq_le ?_
    have := hbd t ht
    have : 0 ≤ d := abs_nonneg _
    rw [← hf0]; linarith
  · refine Real.le_sqrt_of_sq_le ?_
    have := hbd t ht
    have := hBsq t ht
    linarith

/-! ## Symmetry of the predictor -/

/-- **Symmetry of the predictor, off the balanced set.** -/
theorem sym_decay_full (hlam : 0 < lam) (hrho : 0 < rho) (hSy : Syᵀ = Sy) (h : IsSolFwd lam rho Sy A B) :
    ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → ‖B t - (B t)ᵀ‖ ≤ (‖B 0 - (B 0)ᵀ‖ + c * t) * Real.exp (-lam * t) := by
  obtain ⟨Cb, hCb⟩ := bounded_iso hlam hrho h
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0 le_rfl).1
  set δ := ‖gap (A 0) (B 0)‖
  have hδ0 : 0 ≤ δ := norm_nonneg _
  set c := 4 * rho * Cb * δ
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c / 2, by positivity, fun t ht => ?_⟩
  set K : ℝ → Matrix n n ℝ := fun s => B s - (B s)ᵀ
  set u : ℝ → ℝ := fun s => trace ((K s)ᵀ * K s)
  have hu : ∀ s, u s = ‖K s‖ ^ 2 := fun s => (norm_sq_trace _).symm
  set w : ℝ → ℝ := fun s => Real.exp (2 * lam * s) * u s
  have hwn : ∀ s, 0 ≤ w s := fun s => by simp only [w, hu]; positivity
  set v : ℝ → ℝ := fun s => -2 * rho * trace ((K s)ᵀ * (B s * (A s * (A s)ᵀ) - A s * (A s)ᵀ * (B s)ᵀ))
  have hw : ∀ s, 0 ≤ s → HasDerivWithinAt w (Real.exp (2 * lam * s) * v s) (Ici 0) s := by
    intro s hs
    obtain ⟨_, hB⟩ := h s hs
    have hK := hB.sub hB.transpose
    have hd := (hK.transpose.mul hK).trace
    have hu' : HasDerivWithinAt u (-2 * lam * u s + v s) (Ici 0) s := by
      refine hd.congr_deriv ?_
      have e2 : trace ((fieldB lam (rho • 1) Sy (A s) (B s) (A s)
            - (fieldB lam (rho • 1) Sy (A s) (B s) (A s))ᵀ)ᵀ * K s)
          = trace ((K s)ᵀ * (fieldB lam (rho • 1) Sy (A s) (B s) (A s)
            - (fieldB lam (rho • 1) Sy (A s) (B s) (A s))ᵀ)) := by
        rw [← trace_transpose, transpose_mul, transpose_transpose]
      rw [trace_add, e2, skew_field lam rho Sy hSy]
      simp only [u, v, K, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul]
      ring
    refine ((exp_hasDerivAt (2 * lam) s).hasDerivWithinAt.fun_mul hu').congr_deriv ?_
    ring
  have hv : ∀ s, 0 ≤ s → Real.exp (2 * lam * s) * v s ≤ c * Real.sqrt (w s) := by
    intro s hs
    set D := gap (A s) (B s)
    have hDt : Dᵀ = D := by simp [D, gap]
    have hP : A s * (A s)ᵀ = (B s)ᵀ * B s - D := by simp only [D, gap]; abel
    have e : B s * (A s * (A s)ᵀ) - A s * (A s)ᵀ * (B s)ᵀ
        = (B s * ((B s)ᵀ * B s) - (B s)ᵀ * B s * (B s)ᵀ) - (B s * D - D * (B s)ᵀ) := by
      rw [hP, Matrix.mul_sub, Matrix.sub_mul]; abel
    have hpair : 0 ≤ trace ((K s)ᵀ * (B s * ((B s)ᵀ * B s) - (B s)ᵀ * B s * (B s)ᵀ)) := pair_nonneg (B s)
    have hX : ‖B s * D - D * (B s)ᵀ‖ ≤ 2 * Cb * (Real.exp (-2 * lam * s) * δ) := by
      have hD := (norm_gap_le hlam.le h hs).1
      refine (norm_sub_le _ _).trans ?_
      have a := norm_mul_le_of (hCb s hs).2 hD.le
      have b := norm_mul_le_of (X := D) (Y := (B s)ᵀ) hD.le
        ((frobenius_norm_transpose _).le.trans (hCb s hs).2)
      linarith
    have h1 : v s ≤ 2 * rho * (‖K s‖ * (2 * Cb * (Real.exp (-2 * lam * s) * δ))) := by
      have h2 : trace ((K s)ᵀ * (B s * D - D * (B s)ᵀ)) ≤ ‖K s‖ * (2 * Cb * (Real.exp (-2 * lam * s) * δ)) :=
        (le_abs_self _).trans ((abs_trace_le _ _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _)))
      have h3 := mul_nonneg hrho.le hpair
      have h4 := mul_le_mul_of_nonneg_left h2 hrho.le
      simp only [v]
      rw [e, Matrix.mul_sub, trace_sub]
      nlinarith
    have hsq : Real.sqrt (w s) = Real.exp (lam * s) * ‖K s‖ := by
      have : w s = (Real.exp (lam * s) * ‖K s‖) ^ 2 := by
        simp only [w, hu, mul_pow, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      rw [this, Real.sqrt_sq (by positivity)]
    have hee : Real.exp (2 * lam * s) * Real.exp (-2 * lam * s) = 1 := by
      rw [← Real.exp_add, show 2 * lam * s + -2 * lam * s = 0 by ring, Real.exp_zero]
    have h5 : Real.exp (2 * lam * s) * v s ≤ c * ‖K s‖ := by
      refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
      simp only [c]
      linear_combination (4 * rho * ‖K s‖ * Cb * δ) * hee
    rw [hsq]
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ hc0)
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hlam.le hs))
  have hbound : ∀ ε > 0, Real.sqrt (w t + ε) ≤ Real.sqrt (w 0 + ε) + c / 2 * t := by
    intro ε hε
    have hpos : ∀ s, 0 < w s + ε := fun s => by have := hwn s; linarith
    have := fwd_antitone (f := fun s => Real.sqrt (w s + ε) - c / 2 * s)
      (f' := fun s => Real.exp (2 * lam * s) * v s / (2 * Real.sqrt (w s + ε)) - c / 2) le_rfl ht
      (fun s hs _ => by
        have := (((hw s hs).add_const ε).sqrt (hpos s).ne').fun_sub
          ((hasDerivAt_id s).const_mul (c / 2)).hasDerivWithinAt
        simpa using this)
      (fun s hs _ => by
        have hr : 0 < Real.sqrt (w s + ε) := Real.sqrt_pos.2 (hpos s)
        have h6 : c * Real.sqrt (w s) ≤ c * Real.sqrt (w s + ε) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hc0
        rw [sub_nonpos, div_le_iff₀ (by positivity)]
        have := (hv s hs.le).trans h6
        linarith)
    simp only [mul_zero, sub_zero] at this
    linarith
  have hlim : Real.sqrt (w t) ≤ Real.sqrt (w 0) + c / 2 * t := by
    have h1 : Tendsto (fun ε => Real.sqrt (w t + ε)) (𝓝[>] 0) (𝓝 (Real.sqrt (w t))) := by
      have : Continuous fun ε => Real.sqrt (w t + ε) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε => Real.sqrt (w 0 + ε) + c / 2 * t) (𝓝[>] 0) (𝓝 (Real.sqrt (w 0) + c / 2 * t)) := by
      have : Continuous fun ε => Real.sqrt (w 0 + ε) + c / 2 * t := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall hbound)
  have hsq : ∀ s, Real.sqrt (w s) = Real.exp (lam * s) * ‖K s‖ := fun s => by
    have : w s = (Real.exp (lam * s) * ‖K s‖) ^ 2 := by
      simp only [w, hu, mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [hsq, hsq, mul_zero, Real.exp_zero, one_mul] at hlim
  have h7 := mul_le_mul_of_nonneg_right hlim (Real.exp_pos (-lam * t)).le
  have h8 : Real.exp (lam * t) * ‖K t‖ * Real.exp (-lam * t) = ‖K t‖ := by
    have : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
      rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero]
    linear_combination ‖K t‖ * this
  rw [h8] at h7
  exact h7

/-! ## The symmetric part -/

/-- The symmetric part of the predictor. -/
noncomputable def sym (B : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (B + Bᵀ)

/-- The polynomial `f'(S) = λ S - τ S² + ρ S³`. -/
def fpM (lam rho tau : ℝ) (S : Matrix n n ℝ) : Matrix n n ℝ := lam • S - tau • (S * S) + rho • (S * S * S)

/-- **Flow of the symmetric part.** `S' = -f'(S) + g` with `‖g(t)‖ ≤ C (1 + t) e^{-λ t}`. -/
theorem S_flow (hlam : 0 < lam) (hrho : 0 < rho) (h : IsSolFwd lam rho (tau • 1) A B) :
    ∃ (g : ℝ → Matrix n n ℝ) (C : ℝ), ∀ t, 0 ≤ t →
      HasFwd (fun s => sym (B s)) (-fpM lam rho tau (sym (B t)) + g t) t ∧
      ‖g t‖ ≤ C * (1 + t) * Real.exp (-lam * t) := by
  obtain ⟨Cb, hCb⟩ := bounded_iso hlam hrho h
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0 le_rfl).1
  obtain ⟨c, hc0, hc⟩ := sym_decay_full hlam hrho (Sy := tau • 1) (by simp) h
  set k0 := ‖B 0 - (B 0)ᵀ‖
  have hk0 : 0 ≤ k0 := norm_nonneg _
  set δ := ‖gap (A 0) (B 0)‖
  have hδ0 : 0 ≤ δ := norm_nonneg _
  set c1 := |tau| * (3 * Cb) + rho / 2 * (4 * Cb * (3 * Cb) + 2 * Cb ^ 2)
  set c2 := |tau| + rho / 2 * (4 * Cb)
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  set g : ℝ → Matrix n n ℝ := fun t =>
    (1 / 2 : ℝ) • (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t)
      + (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t))ᵀ) + fpM lam rho tau (sym (B t))
  refine ⟨g, c1 * (k0 + c) + c2 * δ, fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨_, hB⟩ := h t ht
    refine ((hB.add hB.transpose).const_smul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [g]; abel
  set S := sym (B t)
  set H : Matrix n n ℝ := (1 / 2 : ℝ) • (B t - (B t)ᵀ)
  set D := gap (A t) (B t)
  set E := S * H - H * S - H * H - D
  have hSt : Sᵀ = S := by simp only [S, sym, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hB1 : B t = S + H := by simp only [S, H, sym]; module
  have hB2 : (B t)ᵀ = S - H := by simp only [S, H, sym]; module
  have hP : A t * (A t)ᵀ = S * S + E := by
    have : A t * (A t)ᵀ = (B t)ᵀ * B t - D := by simp only [D, gap]; abel
    rw [this, hB2, hB1]
    simp only [E, Matrix.sub_mul, Matrix.mul_add]
    abel
  have hg : g t = tau • E - (rho / 2) • (S * E + H * (S * S) + H * E + E * S - S * S * H - E * H) := by
    have e1 : (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t))ᵀ
        = -(rho • ((S * S + E) * (S - H)) - tau • (S * S + E) + lam • (S - H)) := by
      rw [fieldB_iso]
      have hPt : (A t * (A t)ᵀ)ᵀ = A t * (A t)ᵀ := by rw [transpose_mul, transpose_transpose]
      rw [transpose_neg, transpose_add, transpose_sub, transpose_smul, transpose_smul, transpose_smul,
        transpose_mul (B t), hPt, hP, hB2]
    have e2 : fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t)
        = -(rho • ((S + H) * (S * S + E)) - tau • (S * S + E) + lam • (S + H)) := by
      rw [fieldB_iso, hP, hB1]
    show (1 / 2 : ℝ) • (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t)
      + (fieldB lam (rho • 1) (tau • 1) (A t) (B t) (A t))ᵀ) + fpM lam rho tau S = _
    rw [e1, e2]
    simp only [fpM, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    module
  have hSn : ‖S‖ ≤ Cb := by
    have := (hCb t ht).2
    have h2 := norm_add_le (B t) (B t)ᵀ
    rw [frobenius_norm_transpose] at h2
    simp only [S, sym, norm_smul_le']
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith
  have hHn : ‖H‖ ≤ Cb := by
    have := (hCb t ht).2
    have h2 := norm_sub_le (B t) (B t)ᵀ
    rw [frobenius_norm_transpose] at h2
    simp only [H, norm_smul_le']
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith
  have hHd : ‖H‖ ≤ (k0 + c) * ((1 + t) * Real.exp (-lam * t)) := by
    have h1 := hc t ht
    have h2 : k0 + c * t ≤ (k0 + c) * (1 + t) := by nlinarith [mul_nonneg hk0 ht]
    have h3 : ‖H‖ ≤ ‖B t - (B t)ᵀ‖ := by
      simp only [H, norm_smul_le']
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      linarith [norm_nonneg (B t - (B t)ᵀ)]
    rw [← mul_assoc]
    exact h3.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le))
  have hDd : ‖D‖ ≤ δ * ((1 + t) * Real.exp (-lam * t)) := by
    rw [(norm_gap_le hlam.le h ht).1, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hδ0
    have h1 : Real.exp (-2 * lam * t) ≤ Real.exp (-lam * t) := Real.exp_le_exp.2 (by nlinarith)
    exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
  have hEn : ‖E‖ ≤ 3 * Cb * ‖H‖ + ‖D‖ := by
    have a := norm_mul_le_of hSn (le_refl ‖H‖)
    have b := norm_mul_le_of (le_refl ‖H‖) hSn
    have d := norm_mul_le_of hHn (le_refl ‖H‖)
    have t1 := norm_sub_le (S * H - H * S - H * H) D
    have t2 := norm_sub_le (S * H - H * S) (H * H)
    have t3 := norm_sub_le (S * H) (H * S)
    have : ‖H‖ * Cb = Cb * ‖H‖ := mul_comm _ _
    simp only [E]; linarith
  have hRn : ‖S * E + H * (S * S) + H * E + E * S - S * S * H - E * H‖
      ≤ 4 * Cb * ‖E‖ + 2 * Cb ^ 2 * ‖H‖ := by
    have a := norm_mul_le_of hSn (le_refl ‖E‖)
    have b := norm_mul_le_of (le_refl ‖H‖) (norm_mul_le_of hSn hSn)
    have d := norm_mul_le_of hHn (le_refl ‖E‖)
    have e := norm_mul_le_of (le_refl ‖E‖) hSn
    have f := norm_mul_le_of (norm_mul_le_of hSn hSn) (le_refl ‖H‖)
    have k := norm_mul_le_of (le_refl ‖E‖) hHn
    have t1 := norm_sub_le (S * E + H * (S * S) + H * E + E * S - S * S * H) (E * H)
    have t2 := norm_sub_le (S * E + H * (S * S) + H * E + E * S) (S * S * H)
    have t3 := norm_add_le (S * E + H * (S * S) + H * E) (E * S)
    have t4 := norm_add_le (S * E + H * (S * S)) (H * E)
    have t5 := norm_add_le (S * E) (H * (S * S))
    nlinarith
  have hgn : ‖g t‖ ≤ c1 * ‖H‖ + c2 * ‖D‖ := by
    rw [hg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul_le', norm_smul_le', abs_of_pos (by positivity : 0 < rho / 2)]
    have h1 := mul_le_mul_of_nonneg_left hEn (abs_nonneg tau)
    have h2 : 4 * Cb * ‖E‖ ≤ 4 * Cb * (3 * Cb * ‖H‖ + ‖D‖) := mul_le_mul_of_nonneg_left hEn (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (hRn.trans (add_le_add h2 le_rfl)) (by positivity : 0 ≤ rho / 2)
    simp only [c1, c2]
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hHd hc1
  have h2 := mul_le_mul_of_nonneg_left hDd hc2
  calc ‖g t‖ ≤ c1 * ‖H‖ + c2 * ‖D‖ := hgn
    _ ≤ c1 * ((k0 + c) * ((1 + t) * Real.exp (-lam * t))) + c2 * (δ * ((1 + t) * Real.exp (-lam * t))) :=
      add_le_add h1 h2
    _ = (c1 * (k0 + c) + c2 * δ) * (1 + t) * Real.exp (-lam * t) := by ring

/-! ## Scalar facts on `f(b) = λ b²/2 - τ b³/3 + ρ b⁴/4` -/

/-- The derivative `f'(b) = λ b - τ b² + ρ b³`. -/
def fp (lam rho tau s : ℝ) : ℝ := lam * s - tau * s ^ 2 + rho * s ^ 3

/-- The potential `f`. -/
noncomputable def fP (lam rho tau s : ℝ) : ℝ := lam / 2 * s ^ 2 - tau / 3 * s ^ 3 + rho / 4 * s ^ 4

/-- The smaller root `r₁`. -/
noncomputable def root1 (lam rho tau : ℝ) : ℝ := (tau - Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho)

/-- The larger root `r₂`. -/
noncomputable def root2 (lam rho tau : ℝ) : ℝ := (tau + Real.sqrt (tau ^ 2 - 4 * rho * lam)) / (2 * rho)

lemma fp_factor (hrho : 0 < rho) (hD : 0 ≤ tau ^ 2 - 4 * rho * lam) (s : ℝ) :
    fp lam rho tau s = rho * (s * (s - root1 lam rho tau) * (s - root2 lam rho tau)) := by
  have h := Real.sq_sqrt hD
  have hr := hrho.ne'
  simp only [fp, root1, root2]
  have e : lam = (tau ^ 2 - Real.sqrt (tau ^ 2 - 4 * rho * lam) ^ 2) / (4 * rho) := by
    rw [h]; field_simp; ring
  generalize Real.sqrt (tau ^ 2 - 4 * rho * lam) = w at e ⊢
  rw [e]; field_simp; ring

lemma crit_finite (hrho : 0 < rho) :
    ∃ Z : Finset ℝ, (∀ z ∈ Z, fp lam rho tau z = 0) ∧
      ∀ δ > 0, ∃ η > 0, ∀ s, |fp lam rho tau s| < η → ∃ z ∈ Z, |s - z| < δ := by
  classical
  by_cases hD : 0 ≤ tau ^ 2 - 4 * rho * lam
  · refine ⟨{0, root1 lam rho tau, root2 lam rho tau}, ?_, fun δ hδ => ⟨rho * δ ^ 3, by positivity, ?_⟩⟩
    · intro z hz
      rw [fp_factor hrho hD]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp
    · intro s hs
      by_contra hc
      have h0 : δ ≤ |s - 0| := not_lt.1 fun hh => hc ⟨0, by simp, hh⟩
      have h1 : δ ≤ |s - root1 lam rho tau| := not_lt.1 fun hh => hc ⟨_, by simp, hh⟩
      have h2 : δ ≤ |s - root2 lam rho tau| := not_lt.1 fun hh => hc ⟨_, by simp, hh⟩
      rw [sub_zero] at h0
      rw [fp_factor hrho hD, abs_mul, abs_of_pos hrho, abs_mul, abs_mul] at hs
      have : δ ^ 3 ≤ |s| * |s - root1 lam rho tau| * |s - root2 lam rho tau| := by
        rw [pow_succ, sq]
        exact mul_le_mul (mul_le_mul h0 h1 hδ.le (abs_nonneg _)) h2 hδ.le (by positivity)
      exact (mul_le_mul_of_nonneg_left this hrho.le).not_gt hs
  · rw [not_le] at hD
    set e := (4 * rho * lam - tau ^ 2) / (4 * rho)
    have he : 0 < e := div_pos (by linarith) (by positivity)
    refine ⟨{0}, by simp [fp], fun δ hδ => ⟨δ * e, mul_pos hδ he, fun s hs => ⟨0, by simp, ?_⟩⟩⟩
    have hq : e ≤ lam - tau * s + rho * s ^ 2 := by
      have : lam - tau * s + rho * s ^ 2 - e = (2 * rho * s - tau) ^ 2 / (4 * rho) := by
        simp only [e]; field_simp; ring
      have : 0 ≤ (2 * rho * s - tau) ^ 2 / (4 * rho) := by positivity
      linarith
    have hf : fp lam rho tau s = s * (lam - tau * s + rho * s ^ 2) := by simp only [fp]; ring
    rw [hf, abs_mul, abs_of_pos (he.trans_le hq)] at hs
    rw [sub_zero]
    exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans_lt hs) he.le

lemma curv_ne (hlam : 0 < lam) (hrho : 0 < rho) (hD : tau ^ 2 - 4 * rho * lam ≠ 0) {z : ℝ}
    (hz : fp lam rho tau z = 0) : lam - 2 * tau * z + 3 * rho * z ^ 2 ≠ 0 := by
  intro h
  by_cases h0 : z = 0
  · rw [h0] at h; simp at h; exact hlam.ne' h
  have hq : rho * z ^ 2 - tau * z + lam = 0 := by
    have : z * (rho * z ^ 2 - tau * z + lam) = 0 := by rw [← hz]; simp only [fp]; ring
    exact (mul_eq_zero.1 this).resolve_left h0
  have h1 : tau * z = 2 * lam := by linear_combination h - 3 * hq
  have h2 : rho * z ^ 2 = lam := by linear_combination hq + h1
  apply hD
  have h3 : z ^ 2 * (tau ^ 2 - 4 * rho * lam) = 0 := by
    linear_combination (tau * z + 2 * lam) * h1 - 4 * lam * h2
  exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ h0)

/-- Near a zero `z` of `f'`, `|f(s) - f(z)| ≤ C f'(s)²`. -/
lemma pl_local (hlam : 0 < lam) (hrho : 0 < rho) (hD : tau ^ 2 - 4 * rho * lam ≠ 0) {z : ℝ}
    (hz : fp lam rho tau z = 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ s in 𝓝 z, |fP lam rho tau s - fP lam rho tau z| ≤ C * fp lam rho tau s ^ 2 := by
  set a := lam - 2 * tau * z + 3 * rho * z ^ 2
  have ha : 0 < |a| := abs_pos.2 (curv_ne hlam hrho hD hz)
  set u : ℝ → ℝ := fun s => a + (3 * rho * z - tau) * (s - z) + rho * (s - z) ^ 2
  set v : ℝ → ℝ := fun s => a / 2 + (rho * z - tau / 3) * (s - z) + rho / 4 * (s - z) ^ 2
  have hu : Continuous u := by fun_prop
  have hv : Continuous v := by fun_prop
  have hz' : lam * z - tau * z ^ 2 + rho * z ^ 3 = 0 := hz
  have e1 : ∀ s, fp lam rho tau s = (s - z) * u s := fun s => by
    simp only [fp, u, a]; linear_combination hz'
  have e2 : ∀ s, fP lam rho tau s - fP lam rho tau z = (s - z) ^ 2 * v s := fun s => by
    simp only [fP, v, a]; linear_combination (s - z) * hz'
  have h1 : ∀ᶠ s in 𝓝 z, |a| / 2 < |u s| := by
    refine (hu.abs.tendsto z).eventually (lt_mem_nhds ?_)
    simp [u]; exact abs_ne_zero.1 ha.ne'
  have h2 : ∀ᶠ s in 𝓝 z, |v s| < |a| := by
    refine (hv.abs.tendsto z).eventually (gt_mem_nhds ?_)
    have : v z = a / 2 := by simp [v]
    rw [this, abs_div, abs_two]; linarith
  refine ⟨4 / |a|, by positivity, ?_⟩
  filter_upwards [h1, h2] with s hs1 hs2
  rw [e2, e1, abs_mul, abs_pow, sq_abs, mul_pow]
  have h3 : (|a| / 2) ^ 2 ≤ u s ^ 2 := by
    rw [← sq_abs (u s)]; exact pow_le_pow_left₀ (by positivity) hs1.le 2
  have h4 : |a| ≤ 4 / |a| * u s ^ 2 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 / |a|))
    field_simp; ring
  calc (s - z) ^ 2 * |v s| ≤ (s - z) ^ 2 * (4 / |a| * u s ^ 2) :=
        mul_le_mul_of_nonneg_left (hs2.le.trans h4) (sq_nonneg _)
    _ = 4 / |a| * ((s - z) ^ 2 * u s ^ 2) := by ring

/-! ## Spectral reduction -/

variable [DecidableEq n]

lemma symm_diag {S : Matrix n n ℝ} (hS : Sᵀ = S) :
    ∃ (U : Matrix n n ℝ) (d : n → ℝ), Uᵀ * U = 1 ∧ S = U * diagonal d * Uᵀ := by
  have h : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hS
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · conv_lhs => rw [h.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Function.comp_def]

lemma conj_mul {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (a b : n → ℝ) :
    (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ) = U * diagonal (fun i => a i * b i) * Uᵀ := by
  rw [← diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

lemma conj_trace {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (a : n → ℝ) :
    trace (U * diagonal a * Uᵀ) = ∑ i, a i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]

/-- The energy `tr f(S)`. -/
noncomputable def FM (lam rho tau : ℝ) (S : Matrix n n ℝ) : ℝ :=
  lam / 2 * trace (S * S) - tau / 3 * trace (S * S * S) + rho / 4 * trace (S * S * S * S)

lemma spectral_reduce {S : Matrix n n ℝ} (hS : Sᵀ = S) :
    ∃ d : n → ℝ, FM lam rho tau S = ∑ i, fP lam rho tau (d i) ∧
      ‖fpM lam rho tau S‖ ^ 2 = ∑ i, fp lam rho tau (d i) ^ 2 := by
  obtain ⟨U, d, hU, e⟩ := symm_diag hS
  refine ⟨d, ?_, ?_⟩
  · simp only [FM, e, conj_mul hU, conj_trace hU, fP, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h1 : fpM lam rho tau S = U * diagonal (fun i => fp lam rho tau (d i)) * Uᵀ := by
      have h2 : diagonal (fun i => fp lam rho tau (d i))
          = lam • diagonal d - tau • diagonal (fun i => d i * d i)
            + rho • diagonal (fun i => d i * d i * d i) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [fp]; ring
        · simp [diagonal_apply_ne _ hij]
      simp only [fpM, e, conj_mul hU]
      rw [h2]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    have h3 : (U * diagonal (fun i => fp lam rho tau (d i)) * Uᵀ)ᵀ
        = U * diagonal (fun i => fp lam rho tau (d i)) * Uᵀ := by
      simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [norm_sq_trace, h1, h3, conj_mul hU, conj_trace hU]
    simp only [sq]

lemma fpM_transpose {S : Matrix n n ℝ} (hS : Sᵀ = S) : (fpM lam rho tau S)ᵀ = fpM lam rho tau S := by
  simp only [fpM, transpose_add, transpose_sub, transpose_smul, transpose_mul, hS, Matrix.mul_assoc]

lemma FM_deriv {S : ℝ → Matrix n n ℝ} {S' : Matrix n n ℝ} {t : ℝ} (h : HasFwd S S' t) :
    HasDerivWithinAt (fun s => FM lam rho tau (S s)) (trace (fpM lam rho tau (S t) * S')) (Ici 0) t := by
  have h2 := h.mul h
  have h3 := h2.mul h
  have h4 := h3.mul h
  refine (((h2.trace.const_mul (lam / 2)).fun_sub (h3.trace.const_mul (tau / 3))).fun_add
    (h4.trace.const_mul (rho / 4))).congr_deriv ?_
  generalize S t = X
  have a : trace (S' * X) = trace (X * S') := trace_mul_comm _ _
  have b : trace (S' * X * X) = trace (X * X * S') := by rw [Matrix.mul_assoc, trace_mul_comm]
  have c : trace (X * S' * X) = trace (X * X * S') := by rw [trace_mul_comm, ← Matrix.mul_assoc]
  have d : trace (S' * X * X * X) = trace (X * X * X * S') := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  have e : trace (X * S' * X * X) = trace (X * X * X * S') := by
    rw [Matrix.mul_assoc (X * S'), trace_mul_comm, ← Matrix.mul_assoc]
  have f : trace (X * X * S' * X) = trace (X * X * X * S') := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [fpM, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, trace_add, trace_sub, trace_smul,
    smul_eq_mul, a, b, c, d, e, f]
  ring

lemma norm_fpM_le {S : Matrix n n ℝ} {C : ℝ} (hS : ‖S‖ ≤ C) :
    ‖fpM lam rho tau S‖ ≤ |lam| * C + |tau| * (C * C) + |rho| * (C * C * C) := by
  have h2 := norm_mul_le_of hS hS
  have h3 := norm_mul_le_of h2 hS
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul_le']; exact mul_le_mul_of_nonneg_left hS (abs_nonneg _)
  · rw [norm_smul_le']; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · rw [norm_smul_le']; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

/-! ## Convergence of the symmetric part -/

/-- A curve with `S' = -f'(S) + g`, bounded and with exponentially small `g`, converges exponentially to a zero
of `f'`, provided all zeros are simple. -/
lemma sym_converges (hlam : 0 < lam) (hrho : 0 < rho) (hD : tau ^ 2 - 4 * rho * lam ≠ 0)
    {S g : ℝ → Matrix n n ℝ} {Cs c μ : ℝ} (hμ : 0 < μ) (hsym : ∀ t, (S t)ᵀ = S t)
    (hb : ∀ t, 0 ≤ t → ‖S t‖ ≤ Cs)
    (hS : ∀ t, 0 ≤ t → HasFwd S (-fpM lam rho tau (S t) + g t) t)
    (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ c * Real.exp (-μ * t)) :
    ∃ (L : Matrix n n ℝ) (ν C : ℝ), 0 < ν ∧ ν ≤ μ / 2 ∧ Lᵀ = L ∧ fpM lam rho tau L = 0 ∧
      ∀ t, 0 ≤ t → ‖S t - L‖ ≤ C * Real.exp (-ν * t) := by
  classical
  have hCs : 0 ≤ Cs := (norm_nonneg _).trans (hb 0 le_rfl)
  have hc : 0 ≤ c := by
    have := (norm_nonneg _).trans (hg 0 le_rfl)
    simpa using this
  set q : ℝ → ℝ := fun t => ‖fpM lam rho tau (S t)‖ ^ 2
  have hqn : ∀ t, 0 ≤ q t := fun t => sq_nonneg _
  set H0 := c ^ 2 / (4 * μ)
  have hH0 : 0 ≤ H0 := by positivity
  set H : ℝ → ℝ := fun t => H0 * Real.exp (-(2 * μ) * t)
  have hHn : ∀ t, 0 ≤ H t := fun t => by positivity
  have hHlim : Tendsto H atTop (𝓝 0) := tendsto_exp_neg (by positivity) H0
  set E : ℝ → ℝ := fun t => FM lam rho tau (S t) + H t
  set E' : ℝ → ℝ := fun t =>
    trace (fpM lam rho tau (S t) * (-fpM lam rho tau (S t) + g t)) + H0 * (-(2 * μ) * Real.exp (-(2 * μ) * t))
  have hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (E' t) (Ici 0) t := fun t ht =>
    (FM_deriv (hS t ht)).fun_add ((exp_hasDerivAt (-(2 * μ)) t).hasDerivWithinAt.const_mul H0)
  have hE' : ∀ t, 0 ≤ t → E' t ≤ -q t / 2 := by
    intro t ht
    have h1 : trace (fpM lam rho tau (S t) * (-fpM lam rho tau (S t) + g t))
        = -q t + trace ((fpM lam rho tau (S t))ᵀ * g t) := by
      simp only [q]
      rw [norm_sq_trace, fpM_transpose (hsym t), Matrix.mul_add, Matrix.mul_neg, trace_add, trace_neg]
    have h2 : trace ((fpM lam rho tau (S t))ᵀ * g t) ≤ q t / 2 + ‖g t‖ ^ 2 / 2 := by
      refine (le_abs_self _).trans ((abs_trace_le _ _).trans ?_)
      simp only [q]
      nlinarith [sq_nonneg (‖fpM lam rho tau (S t)‖ - ‖g t‖)]
    have h3 : ‖g t‖ ^ 2 ≤ c ^ 2 * Real.exp (-(2 * μ) * t) := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hg t ht) 2
      rw [mul_pow, ← Real.exp_nat_mul] at this
      refine this.trans (le_of_eq ?_)
      congr 2; push_cast; ring
    have h4 : H0 * (-(2 * μ) * Real.exp (-(2 * μ) * t)) = -(c ^ 2 * Real.exp (-(2 * μ) * t) / 2) := by
      simp only [H0]; field_simp; ring
    simp only [E', h1, h4]; linarith
  have hEanti : ∀ s t, 0 ≤ s → s ≤ t → E t ≤ E s := fun s t hs hst =>
    fwd_antitone hs hst (fun u hu _ => hE u (hs.trans hu)) fun u hu _ =>
      (hE' u (hs.trans hu.le)).trans (by have := hqn u; linarith)
  -- the energy converges
  have hFb : ∀ t, 0 ≤ t → -(|lam / 2| * (Cs * Cs) + |tau / 3| * (Cs * Cs * Cs)
      + |rho / 4| * (Cs * Cs * Cs * Cs)) ≤ E t := by
    intro t ht
    have h1 : ‖(S t)ᵀ‖ ≤ Cs := by rw [frobenius_norm_transpose]; exact hb t ht
    have tb : ∀ X : Matrix n n ℝ, ∀ a : ℝ, ‖X‖ ≤ a → |trace (S t * X)| ≤ Cs * a := fun X a hX => by
      have := abs_trace_le (S t)ᵀ X
      rw [transpose_transpose] at this
      exact this.trans (mul_le_mul h1 hX (norm_nonneg _) hCs)
    have a := tb _ _ (hb t ht)
    have b := tb _ _ (norm_mul_le_of (hb t ht) (hb t ht))
    have d := tb _ _ (norm_mul_le_of (norm_mul_le_of (hb t ht) (hb t ht)) (hb t ht))
    have key : ∀ (k x y : ℝ), |x| ≤ y → -(|k| * y) ≤ k * x ∧ k * x ≤ |k| * y := fun k x y h => by
      have : |k * x| ≤ |k| * y := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
      exact abs_le.1 this
    have k1 := (key (lam / 2) _ _ a).1
    have k2 := (key (tau / 3) _ _ b).2
    have k3 := (key (rho / 4) _ _ d).1
    have e1 : Cs * (Cs * Cs) = Cs * Cs * Cs := by ring
    have e2 : Cs * (Cs * Cs * Cs) = Cs * Cs * Cs * Cs := by ring
    rw [e1] at k2
    rw [e2] at k3
    have := hHn t
    simp only [← Matrix.mul_assoc] at k2 k3
    simp only [E, FM]
    linarith
  set E0 : ℝ → ℝ := fun t => E (max t 0)
  have hE0anti : Antitone E0 := fun s t hst =>
    hEanti _ _ (le_max_right _ _) (max_le_max_right _ hst)
  have hE0b : BddBelow (range E0) := ⟨_, by
    rintro _ ⟨t, rfl⟩; exact hFb _ (le_max_right _ _)⟩
  set Fi := ⨅ t, E0 t
  have hElim : Tendsto E atTop (𝓝 Fi) := by
    refine (tendsto_atTop_ciInf hE0anti hE0b).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [E0, max_eq_left ht]
  have hEge : ∀ t, 0 ≤ t → Fi ≤ E t := fun t ht => by
    have := ciInf_le hE0b t
    simpa only [E0, max_eq_left ht] using this
  -- `q` is Lipschitz, hence tends to zero
  set G := |lam| * Cs + |tau| * (Cs * Cs) + |rho| * (Cs * Cs * Cs)
  set V := G + c
  set W := |lam| * V + |tau| * (V * Cs + Cs * V) + |rho| * ((V * Cs + Cs * V) * Cs + Cs * Cs * V)
  set Lq := 2 * G * W
  have hG : 0 ≤ G := by positivity
  have hV : 0 ≤ V := add_nonneg hG hc
  have hW : 0 ≤ W := by positivity
  have hLq : 0 ≤ Lq := by positivity
  have hqd : ∀ t, 0 ≤ t → ∃ q', HasDerivWithinAt q q' (Ici 0) t ∧ |q'| ≤ Lq := by
    intro t ht
    set X := S t
    set Y := -fpM lam rho tau (S t) + g t
    have hX : ‖X‖ ≤ Cs := hb t ht
    have hY : ‖Y‖ ≤ V := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg]; exact norm_fpM_le (hb t ht)
      · exact (hg t ht).trans (mul_le_of_le_one_right hc (Real.exp_le_one_iff.2 (by nlinarith)))
    have h1 := hS t ht
    have h2 := h1.mul h1
    have h3 := h2.mul h1
    have hp : HasFwd (fun s => fpM lam rho tau (S s))
        (lam • Y - tau • (Y * X + X * Y) + rho • ((Y * X + X * Y) * X + X * X * Y)) t :=
      ((h1.const_smul lam).sub (h2.const_smul tau)).add (h3.const_smul rho)
    set Z := lam • Y - tau • (Y * X + X * Y) + rho • ((Y * X + X * Y) * X + X * X * Y)
    have hZ : ‖Z‖ ≤ W := by
      have a := norm_mul_le_of hY hX
      have b := norm_mul_le_of hX hY
      have s1 : ‖Y * X + X * Y‖ ≤ V * Cs + Cs * V := (norm_add_le _ _).trans (add_le_add a b)
      have s2 := norm_mul_le_of s1 hX
      have s3 := norm_mul_le_of (norm_mul_le_of hX hX) hY
      have s4 : ‖(Y * X + X * Y) * X + X * X * Y‖ ≤ (V * Cs + Cs * V) * Cs + Cs * Cs * V :=
        (norm_add_le _ _).trans (add_le_add s2 s3)
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_smul_le']; exact mul_le_mul_of_nonneg_left hY (abs_nonneg _)
      · rw [norm_smul_le']; exact mul_le_mul_of_nonneg_left s1 (abs_nonneg _)
      · rw [norm_smul_le']; exact mul_le_mul_of_nonneg_left s4 (abs_nonneg _)
    have hq := (hp.transpose.mul hp).trace
    have hq' : HasDerivWithinAt q (trace (Zᵀ * fpM lam rho tau X + (fpM lam rho tau X)ᵀ * Z)) (Ici 0) t := by
      have e : q = fun s => trace ((fpM lam rho tau (S s))ᵀ * fpM lam rho tau (S s)) :=
        funext fun s => norm_sq_trace _
      rw [e]; exact hq
    refine ⟨_, hq', ?_⟩
    have hN : ‖fpM lam rho tau X‖ ≤ G := norm_fpM_le hX
    rw [trace_add]
    refine (abs_add_le _ _).trans ?_
    have a := (abs_trace_le Z (fpM lam rho tau X)).trans (mul_le_mul hZ hN (norm_nonneg _) hW)
    have b := (abs_trace_le (fpM lam rho tau X) Z).trans (mul_le_mul hN hZ (norm_nonneg _) hG)
    simp only [Lq]; linarith
  have hqlim : Tendsto q atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ := ε / (2 * (Lq + 1))
    have hδ : 0 < δ := by positivity
    have hLδ : Lq * δ ≤ ε / 2 := by
      have : (Lq + 1) * δ = ε / 2 := by simp only [δ]; field_simp
      nlinarith
    have hev : ∀ᶠ t in atTop, E t < Fi + ε * δ / 4 :=
      hElim.eventually (gt_mem_nhds (by have := mul_pos hε hδ; linarith))
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
    refine ⟨max T 0, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hqn t)]
    by_contra hcon
    rw [not_lt] at hcon
    choose q' hq' hq'b using hqd
    have hlow : ∀ s, t ≤ s → s ≤ t + δ → ε / 2 ≤ q s := by
      intro s hts hsδ
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := q)
        (f' := fun u => if h : 0 ≤ u then q' u h else 0) (s := Ici (0:ℝ)) (C := Lq)
        (fun u hu => by simp only [dif_pos (mem_Ici.1 hu)]; exact hq' u hu)
        (fun u hu => by simp only [dif_pos (mem_Ici.1 hu), Real.norm_eq_abs]; exact hq'b u hu)
        (convex_Ici 0) (mem_Ici.2 ht0) (mem_Ici.2 (ht0.trans hts))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hts)] at h1
      have h2 : Lq * (s - t) ≤ Lq * δ := mul_le_mul_of_nonneg_left (by linarith) hLq
      have h3 := (abs_le.1 h1).1
      linarith
    have hdrop : E (t + δ) + ε / 4 * (t + δ) ≤ E t + ε / 4 * t := by
      refine fwd_antitone (f := fun s => E s + ε / 4 * s) (f' := fun s => E' s + ε / 4) ht0 (by linarith)
        (fun u hu _ => ?_) fun u hu hu' => ?_
      · have := (hE u (ht0.trans hu)).fun_add ((hasDerivAt_id u).const_mul (ε / 4)).hasDerivWithinAt
        simpa using this
      · have := hE' u (ht0.trans hu.le)
        have := hlow u hu.le hu'.le
        linarith
    have h5 := hT t ((le_max_left _ _).trans ht)
    have h6 := hEge (t + δ) (by linarith)
    linarith
  -- the energy differs from a critical level by at most `C q`
  obtain ⟨Z, hZ0, hZ⟩ := crit_finite (lam := lam) (tau := tau) hrho
  have hpl : ∃ Cp δ0 : ℝ, 0 ≤ Cp ∧ 0 < δ0 ∧ ∀ z ∈ Z, ∀ s, |s - z| < δ0 →
      |fP lam rho tau s - fP lam rho tau z| ≤ Cp * fp lam rho tau s ^ 2 := by
    have h1 : ∀ z, ∃ C, 0 ≤ C ∧ (z ∈ Z →
        ∀ᶠ s in 𝓝 z, |fP lam rho tau s - fP lam rho tau z| ≤ C * fp lam rho tau s ^ 2) := by
      intro z
      by_cases hz : z ∈ Z
      · obtain ⟨C, hC, h⟩ := pl_local hlam hrho hD (hZ0 z hz)
        exact ⟨C, hC, fun _ => h⟩
      · exact ⟨0, le_rfl, fun h => absurd h hz⟩
    choose C hC hCe using h1
    have h2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ Z, ∀ s, |s - z| < δ →
        |fP lam rho tau s - fP lam rho tau z| ≤ C z * fp lam rho tau s ^ 2 := by
      rw [eventually_all_finset]
      intro z hz
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hCe z hz)
      filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ s hs
      exact h (by rw [Real.dist_eq]; exact hs.trans hδ.2)
    obtain ⟨δ0, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    refine ⟨∑ z ∈ Z, C z, δ0, Finset.sum_nonneg fun z _ => hC z, h4, fun z hz s hs => ?_⟩
    exact (h3 z hz s hs).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun z _ => hC z) hz) (sq_nonneg _))
  obtain ⟨Cp, δ0, hCp, hδ0, hpl⟩ := hpl
  obtain ⟨η, hη, hnear⟩ := hZ δ0 hδ0
  choose d hdF hdq using fun t => spectral_reduce (lam := lam) (rho := rho) (tau := tau) (hsym t)
  set N : ℝ := (Fintype.card n : ℝ)
  set C' := N * Cp + 1
  have hC' : 0 < C' := by positivity
  set levels : Finset ℝ := (Fintype.piFinset fun _ : n => Z).image fun z => ∑ i, fP lam rho tau (z i)
  have hlev : ∀ᶠ t in atTop, ∃ v ∈ levels, |FM lam rho tau (S t) - v| ≤ C' * q t := by
    filter_upwards [hqlim.eventually (gt_mem_nhds (show (0:ℝ) < η ^ 2 by positivity))] with t ht
    have h1 : ∀ i, ∃ z ∈ Z, |d t i - z| < δ0 := by
      intro i
      refine hnear _ (abs_lt_of_sq_lt_sq (lt_of_le_of_lt ?_ ht) hη.le)
      simp only [q]
      rw [hdq t]
      exact Finset.single_le_sum (f := fun i => fp lam rho tau (d t i) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    choose z hz hzd using h1
    refine ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 hz), ?_⟩
    rw [hdF t, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ i ∈ Finset.univ, |fP lam rho tau (d t i) - fP lam rho tau (z i)| ≤ Cp * q t := by
      intro i _
      refine (hpl _ (hz i) _ (hzd i)).trans (mul_le_mul_of_nonneg_left ?_ hCp)
      simp only [q]
      rw [hdq t]
      exact Finset.single_le_sum (f := fun i => fp lam rho tau (d t i) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := hqn t
    simp only [C', N]
    nlinarith
  have hFlim : Tendsto (fun t => FM lam rho tau (S t)) atTop (𝓝 Fi) := by
    have := hElim.sub hHlim
    rw [sub_zero] at this
    exact this.congr fun t => by simp only [E]; ring
  have hgap : ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ v ∈ levels, |v - Fi| < γ → v = Fi := by
    rw [eventually_all_finset]
    intro v _
    by_cases hv : v = Fi
    · exact Eventually.of_forall fun _ _ => hv
    · have : 0 < |v - Fi| := abs_pos.2 (sub_ne_zero.2 hv)
      filter_upwards [Ioo_mem_nhdsGT this] with γ hγ h
      exact absurd (h.trans hγ.2) (lt_irrefl _)
  obtain ⟨γ, hγ1, hγ0⟩ := (hgap.and self_mem_nhdsWithin).exists
  have hlevel : ∀ᶠ t in atTop, E t - Fi ≤ C' * q t + H t := by
    have h1 : ∀ᶠ t in atTop, |FM lam rho tau (S t) - Fi| < γ / 2 := by
      have := Metric.tendsto_nhds.1 hFlim (γ / 2) (half_pos hγ0)
      simpa only [Real.dist_eq] using this
    have h2 : ∀ᶠ t in atTop, C' * q t < γ / 2 := by
      have := hqlim.const_mul C'
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds (half_pos hγ0))
    filter_upwards [hlev, h1, h2] with t ⟨v, hv, hvF⟩ h3 h4
    have h5 : v = Fi := by
      refine hγ1 v hv (lt_of_le_of_lt (abs_sub_le _ (FM lam rho tau (S t)) _) ?_)
      rw [abs_sub_comm v]; linarith
    rw [h5] at hvF
    have := (abs_le.1 hvF).2
    simp only [E]; linarith
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 hlevel
  set T := max T0 0
  have hT0' : 0 ≤ T := le_max_right _ _
  -- exponential decay of the energy
  set κ := min μ (1 / (2 * C'))
  have hκ : 0 < κ := lt_min hμ (by positivity)
  have hκμ : κ ≤ μ := min_le_left _ _
  set e : ℝ → ℝ := fun t => E t - Fi
  have hen : ∀ t, 0 ≤ t → 0 ≤ e t := fun t ht => sub_nonneg.2 (hEge t ht)
  have hdecay : ∀ t, T ≤ t → E' t ≤ -κ * e t + κ * H t := by
    intro t ht
    have ht0 := hT0'.trans ht
    have h1 := hT0 t ((le_max_left _ _).trans ht)
    have h2 := hE' t ht0
    have h3 : κ * (e t - H t) ≤ q t / 2 := by
      rcases le_total (e t - H t) 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos hκ.le h
        have := hqn t
        linarith
      · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) h).trans ?_
        have h4 : e t - H t ≤ C' * q t := by simp only [e]; linarith
        refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
        field_simp
    linarith
  set K := e T * Real.exp (κ * T) + κ * H0 / μ * Real.exp (-μ * T)
  have hK : 0 ≤ K := by
    have := hen T hT0'
    positivity
  have heK : ∀ t, T ≤ t → e t ≤ K * Real.exp (-κ * t) := by
    intro t ht
    have h1 : e t * Real.exp (κ * t) + κ * H0 / μ * Real.exp (-μ * t) ≤ K := by
      refine fwd_antitone (f := fun s => e s * Real.exp (κ * s) + κ * H0 / μ * Real.exp (-μ * s))
        (f' := fun s => E' s * Real.exp (κ * s) + e s * (κ * Real.exp (κ * s))
          + κ * H0 / μ * (-μ * Real.exp (-μ * s))) hT0' ht (fun u hu _ => ?_) fun u hu _ => ?_
      · exact (((hE u (hT0'.trans hu)).sub_const Fi).fun_mul (exp_hasDerivAt κ u).hasDerivWithinAt).fun_add
          ((exp_hasDerivAt (-μ) u).hasDerivWithinAt.const_mul _)
      · have h2 := mul_le_mul_of_nonneg_right (hdecay u hu.le) (Real.exp_pos (κ * u)).le
        have h3 : H u * Real.exp (κ * u) ≤ H0 * Real.exp (-μ * u) := by
          simp only [H]
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hH0
          have := mul_le_mul_of_nonneg_right hκμ (hT0'.trans hu.le)
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hκ.le
        have h5 : κ * H0 / μ * (-μ * Real.exp (-μ * u)) = -(κ * (H0 * Real.exp (-μ * u))) := by
          field_simp
        rw [h5]
        linear_combination h2 + h4
    have h6 : e t * Real.exp (κ * t) ≤ K := by
      have : 0 ≤ κ * H0 / μ * Real.exp (-μ * t) := by positivity
      linarith
    have h7 : Real.exp (κ * t) * Real.exp (-κ * t) = 1 := by
      rw [← Real.exp_add, show κ * t + -κ * t = 0 by ring, Real.exp_zero]
    have h8 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-κ * t)).le
    rwa [mul_assoc, h7, mul_one] at h8
  -- oscillation of the entries on unit intervals
  set ν := κ / 2
  have hν : 0 < ν := half_pos hκ
  have hνμ : ν ≤ μ / 2 := by simp only [ν]; linarith
  have hosc : ∀ i j, ∀ t, T ≤ t → ∀ s, t ≤ s → s ≤ t + 1 →
      |S s i j - S t i j| ≤ (K + 1 / 2 + c / μ) * Real.exp (-ν * t) := by
    intro i j t ht s hts hs1
    have ht0 := hT0'.trans ht
    set δ := Real.exp (-ν * t)
    have hδ : 0 < δ := Real.exp_pos _
    have main : ∀ σ : ℝ, |σ| = 1 → σ * S s i j - σ * S t i j ≤ (K + 1 / 2 + c / μ) * δ := by
      intro σ hσ
      have h1 : σ * S s i j + e s / δ - δ / 2 * s + c / μ * Real.exp (-μ * s)
          ≤ σ * S t i j + e t / δ - δ / 2 * t + c / μ * Real.exp (-μ * t) := by
        refine fwd_antitone (f := fun u => σ * S u i j + e u / δ - δ / 2 * u + c / μ * Real.exp (-μ * u))
          (f' := fun u => σ * (-fpM lam rho tau (S u) + g u) i j + E' u / δ - δ / 2
            + c / μ * (-μ * Real.exp (-μ * u))) ht0 hts (fun u hu _ => ?_) fun u hu _ => ?_
        · have hu0 := ht0.trans hu
          have := ((((hS u hu0 i j).const_mul σ).fun_add (((hE u hu0).sub_const Fi).div_const δ)).fun_sub
            ((hasDerivAt_id u).const_mul (δ / 2)).hasDerivWithinAt).fun_add
            ((exp_hasDerivAt (-μ) u).hasDerivWithinAt.const_mul (c / μ))
          simpa using this
        · have hu0 := ht0.trans hu.le
          have h2 : σ * (-fpM lam rho tau (S u) + g u) i j
              ≤ ‖fpM lam rho tau (S u)‖ + c * Real.exp (-μ * u) := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, hσ, one_mul, Matrix.add_apply, Matrix.neg_apply]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_neg]; exact abs_entry_le _ _ _
            · exact (abs_entry_le _ _ _).trans (hg u hu0)
          have h3 : E' u / δ ≤ -q u / 2 / δ := div_le_div_of_nonneg_right (hE' u hu0) hδ.le
          have h4 : ‖fpM lam rho tau (S u)‖ + -q u / 2 / δ - δ / 2 ≤ 0 := by
            have h5 : ‖fpM lam rho tau (S u)‖ + -q u / 2 / δ - δ / 2
                = -((‖fpM lam rho tau (S u)‖ - δ) ^ 2 / (2 * δ)) := by
              simp only [q]; field_simp; ring
            rw [h5, neg_nonpos]; positivity
          have h6 : c / μ * (-μ * Real.exp (-μ * u)) = -(c * Real.exp (-μ * u)) := by field_simp
          rw [h6]; linarith
      have h7 : e t / δ ≤ K * δ := by
        rw [div_le_iff₀ hδ]
        refine (heK t ht).trans (le_of_eq ?_)
        rw [mul_assoc]
        simp only [δ, ν]
        rw [← Real.exp_add]
        congr 2; ring
      have h8 : 0 ≤ e s / δ := div_nonneg (hen s (ht0.trans hts)) hδ.le
      have h9 : δ / 2 * s - δ / 2 * t ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_left (show s - t ≤ 1 by linarith) (half_pos hδ).le
        linarith
      have h10 : c / μ * Real.exp (-μ * t) ≤ c / μ * δ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (div_nonneg hc hμ.le)
        have := mul_le_mul_of_nonneg_right (show ν ≤ μ by linarith) ht0
        linarith
      have h11 : 0 ≤ c / μ * Real.exp (-μ * s) := by
        have := div_nonneg hc hμ.le
        positivity
      linear_combination h1 + h7 + h8 + h9 + h10 + h11
    rw [abs_le]
    have a := main 1 (by simp)
    have b := main (-1) (by simp)
    constructor <;> linarith
  -- the limit
  have hent : ∀ i j, ∃ L C', ∀ t, T ≤ t → |S t i j - L| ≤ C' * Real.exp (-ν * t) :=
    fun i j => exp_conv hν (hosc i j)
  choose L Cl hL using hent
  set Lm : Matrix n n ℝ := Matrix.of L
  have hlimS : Tendsto S atTop (𝓝 Lm) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_exp_neg hν (Cl i j))
    filter_upwards [eventually_ge_atTop T] with t ht
    exact hL i j t ht
  have hsymL : Lmᵀ = Lm := by
    have h1 : Tendsto (fun t => (S t)ᵀ) atTop (𝓝 Lmᵀ) :=
      (continuous_id.matrix_transpose.tendsto _).comp hlimS
    rw [funext hsym] at h1
    exact tendsto_nhds_unique h1 hlimS
  have hfpL : fpM lam rho tau Lm = 0 := by
    have hcont : Continuous fun X : Matrix n n ℝ => ‖fpM lam rho tau X‖ ^ 2 := by
      unfold fpM; fun_prop
    have h1 := (hcont.tendsto _).comp hlimS
    have h2 := tendsto_nhds_unique h1 hqlim
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  -- the bound on all of `[0, ∞)`
  set C1 := ∑ i, ∑ j, max (Cl i j) 0
  set C2 := (Cs + ‖Lm‖) * Real.exp (ν * T)
  have hC1 : 0 ≤ C1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hC2 : 0 ≤ C2 := by positivity
  refine ⟨Lm, ν, C1 + C2, hν, hνμ, hsymL, hfpL, fun t ht => ?_⟩
  have hexp := Real.exp_pos (-ν * t)
  rcases le_total T t with h | h
  · refine (norm_le_sum_abs _).trans ?_
    have h1 : ∑ i, ∑ j, |(S t - Lm) i j| ≤ C1 * Real.exp (-ν * t) := by
      simp only [C1, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact (hL i j t h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp.le)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC2) hexp.le)
  · have h1 : ‖S t - Lm‖ ≤ Cs + ‖Lm‖ := (norm_sub_le _ _).trans (add_le_add (hb t ht) le_rfl)
    have h2 : Cs + ‖Lm‖ ≤ C2 * Real.exp (-ν * t) := by
      simp only [C2]
      rw [mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
      have := mul_le_mul_of_nonneg_left h hν.le
      linarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC1) hexp.le))

/-! ## Convergence of the flow -/

lemma tendsto_of_norm_le {X : ℝ → Matrix m l ℝ} {L : Matrix m l ℝ} {ν C : ℝ} (hν : 0 < ν)
    (h : ∀ t, 0 ≤ t → ‖X t - L‖ ≤ C * Real.exp (-ν * t)) : Tendsto X atTop (𝓝 L) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_exp_neg hν C)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (abs_entry_le (X t - L) i j).trans (h t ht)

set_option maxHeartbeats 1000000 in
/-- **Convergence.** Every solution of the isotropic flow converges to an equilibrium `(A*, B*)` with `B*`
positive semidefinite, eigenvalues among `0`, `r₁`, `r₂` (only `0` if `τ² < 4 ρ λ`), and `A* A*ᵀ = B* B*`. -/
theorem converges_iso (hlam : 0 < lam) (hrho : 0 < rho) (htau : 0 < tau) (hD : tau ^ 2 - 4 * rho * lam ≠ 0)
    (h : IsSolFwd lam rho (tau • 1) A B) :
    ∃ (As : Matrix n m ℝ) (Bs : Matrix n n ℝ),
      Tendsto A atTop (𝓝 As) ∧ Tendsto B atTop (𝓝 Bs) ∧
      fieldA lam (rho • 1) (tau • 1) As Bs As = 0 ∧ fieldB lam (rho • 1) (tau • 1) As Bs As = 0 ∧
      Bs.PosSemidef ∧
      (∀ (μ : ℝ) (v : n → ℝ), v ≠ 0 → Bs *ᵥ v = μ • v →
        μ = 0 ∨ (0 < tau ^ 2 - 4 * rho * lam ∧ (μ = root1 lam rho tau ∨ μ = root2 lam rho tau))) ∧
      As * Asᵀ = Bs * Bs := by
  obtain ⟨Cb, hCb⟩ := bounded_iso hlam hrho h
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0 le_rfl).1
  obtain ⟨g, Cg, hg⟩ := S_flow hlam hrho h
  obtain ⟨ck, hck0, hck⟩ := sym_decay_full hlam hrho (Sy := tau • 1) (by simp) h
  set μ := lam / 2
  have hμ : 0 < μ := half_pos hlam
  have hlin : ∀ t, 0 ≤ t → (1 + t) * Real.exp (-lam * t) ≤ (1 + 1 / μ) * Real.exp (-μ * t) := by
    intro t ht
    have h1 : 1 + t ≤ (1 + 1 / μ) * Real.exp (μ * t) := by
      have h2 := Real.add_one_le_exp (μ * t)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + 1 / μ by positivity)
      have h4 : (1 + 1 / μ) * (μ * t + 1) = 1 + t + (μ * t + 1 / μ) := by field_simp; ring
      have : 0 ≤ μ * t + 1 / μ := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]
    congr 2; simp only [μ]; ring
  have hsymm : ∀ t, (sym (B t))ᵀ = sym (B t) := fun t => by
    simp only [sym, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hSb : ∀ t, 0 ≤ t → ‖sym (B t)‖ ≤ Cb := fun t ht => by
    have := (hCb t ht).2
    have h2 := norm_add_le (B t) (B t)ᵀ
    rw [frobenius_norm_transpose] at h2
    simp only [sym, norm_smul_le']
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith
  have hgb : ∀ t, 0 ≤ t → ‖g t‖ ≤ (|Cg| * (1 + 1 / μ)) * Real.exp (-μ * t) := by
    intro t ht
    refine (hg t ht).2.trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul (le_abs_self _) (hlin t ht) ?_ (abs_nonneg _)
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  obtain ⟨Bs, ν, CS, hν, hνμ, hBt, hfpB, hSB⟩ :=
    sym_converges hlam hrho hD hμ hsymm hSb (fun t ht => (hg t ht).1) hgb
  -- the predictor converges
  set k0 := ‖B 0 - (B 0)ᵀ‖
  have hk0 : 0 ≤ k0 := norm_nonneg _
  set CB := CS + (k0 + ck) * (1 + 1 / μ)
  have hBB : ∀ t, 0 ≤ t → ‖B t - Bs‖ ≤ CB * Real.exp (-ν * t) := by
    intro t ht
    have e : B t - Bs = (sym (B t) - Bs) + (1 / 2 : ℝ) • (B t - (B t)ᵀ) := by simp only [sym]; module
    have h1 : ‖(1 / 2 : ℝ) • (B t - (B t)ᵀ)‖ ≤ (k0 + ck) * (1 + 1 / μ) * Real.exp (-ν * t) := by
      have h2 : ‖(1 / 2 : ℝ) • (B t - (B t)ᵀ)‖ ≤ ‖B t - (B t)ᵀ‖ := by
        rw [norm_smul_le', abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
        linarith [norm_nonneg (B t - (B t)ᵀ)]
      have h3 : k0 + ck * t ≤ (k0 + ck) * (1 + t) := by nlinarith [mul_nonneg hk0 ht]
      have h4 : Real.exp (-μ * t) ≤ Real.exp (-ν * t) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right (show ν ≤ μ by linarith) ht
        linarith
      have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-lam * t)).le
      have h6 := mul_le_mul_of_nonneg_left ((hlin t ht).trans
        (mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + 1 / μ by positivity)))
        (show 0 ≤ k0 + ck by linarith)
      refine h2.trans ((hck t ht).trans (h5.trans ?_))
      rw [mul_assoc, mul_assoc]; exact h6
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (hSB t ht) h1).trans (le_of_eq ?_))
    simp only [CB]; ring
  have hlimB : Tendsto B atTop (𝓝 Bs) := tendsto_of_norm_le hν hBB
  have hCB : 0 ≤ CB := by
    have := (norm_nonneg _).trans (hBB 0 le_rfl)
    simpa using this
  -- the projector onto the range of the limit
  set Pi : Matrix n n ℝ := (tau / lam) • Bs - (rho / lam) • (Bs * Bs)
  set Q : Matrix n n ℝ := 1 - Pi
  set Ms : Matrix n n ℝ := -(rho • (Bs * Bs) - tau • Bs + lam • 1)
  have hMs : Ms = (-lam) • Q := by
    have h1 : lam • Pi = tau • Bs - rho • (Bs * Bs) := by
      simp only [Pi, smul_sub, smul_smul]
      rw [mul_div_cancel₀ _ hlam.ne', mul_div_cancel₀ _ hlam.ne']
    simp only [Ms, Q, neg_smul, smul_sub, h1]
    abel
  have hPQ : Pi * Q = 0 := by
    have h1 : Pi * Q = (1 / lam ^ 2 : ℝ) • ((tau • 1 - rho • Bs) * fpM lam rho tau Bs) := by
      simp only [Pi, Q, fpM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, smul_sub, smul_add, smul_smul]
      match_scalars <;> field_simp <;> ring
    rw [h1, hfpB, Matrix.mul_zero, smul_zero]
  have hQQ : Q * Q = Q := by
    have h1 : Q * Q = Q - Pi * Q := by
      conv_lhs => arg 1; rw [show Q = 1 - Pi from rfl]
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [h1, hPQ, sub_zero]
  have hPMs : Pi * Ms = 0 := by rw [hMs, Matrix.mul_smul, hPQ, smul_zero]
  have hQMs : Q * Ms = (-lam) • Q := by rw [hMs, Matrix.mul_smul, hQQ]
  set F : ℝ → Matrix n n ℝ := fun t => -(rho • ((B t)ᵀ * B t) - tau • (B t)ᵀ + lam • 1) - Ms
  have hA' : ∀ t, fieldA lam (rho • 1) (tau • 1) (A t) (B t) (A t) = Ms * A t + F t * A t := by
    intro t
    have h1 : Ms * A t + F t * A t = (Ms + F t) * A t := (Matrix.add_mul _ _ _).symm
    have h2 : Ms + F t = -(rho • ((B t)ᵀ * B t) - tau • (B t)ᵀ + lam • 1) := by simp only [F]; abel
    rw [h1, h2, fieldA_iso]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  set CF := |rho| * (Cb * CB + CB * ‖Bs‖) + |tau| * CB
  have hF : ∀ t, 0 ≤ t → ‖F t‖ ≤ CF * Real.exp (-ν * t) := by
    intro t ht
    have e : F t = -(rho • ((B t)ᵀ * (B t - Bs) + (B t - Bs)ᵀ * Bs) - tau • (B t - Bs)ᵀ) := by
      simp only [F, Ms, transpose_sub, hBt, Matrix.mul_sub, Matrix.sub_mul]
      module
    have h1 : ‖(B t)ᵀ‖ ≤ Cb := by rw [frobenius_norm_transpose]; exact (hCb t ht).2
    have h2 : ‖(B t - Bs)ᵀ‖ ≤ CB * Real.exp (-ν * t) := by rw [frobenius_norm_transpose]; exact hBB t ht
    have a := norm_mul_le_of h1 (hBB t ht)
    have b := norm_mul_le_of h2 (le_refl ‖Bs‖)
    have s := (norm_add_le ((B t)ᵀ * (B t - Bs)) ((B t - Bs)ᵀ * Bs)).trans (add_le_add a b)
    rw [e, norm_neg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul_le', norm_smul_le']
    refine (add_le_add (mul_le_mul_of_nonneg_left s (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))).trans (le_of_eq ?_)
    simp only [CF]; ring
  have hCF : 0 ≤ CF := by positivity
  have hFA : ∀ (R : Matrix n n ℝ) (t : ℝ), 0 ≤ t → ‖R * (F t * A t)‖ ≤ ‖R‖ * (CF * Cb) * Real.exp (-ν * t) := by
    intro R t ht
    refine (norm_mul_le_of (le_refl _) (norm_mul_le_of (hF t ht) (hCb t ht).1)).trans (le_of_eq ?_)
    ring
  have hRA : ∀ (R : Matrix n n ℝ) (t : ℝ), 0 ≤ t →
      HasFwd (fun s => R * A s) (R * Ms * A t + R * (F t * A t)) t := by
    intro R t ht
    have h0 : HasFwd (fun _ : ℝ => R) 0 t := fun i j => by
      simpa using hasDerivWithinAt_const t (Ici (0:ℝ)) (R i j)
    refine (h0.mul (h t ht).1).congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, hA', Matrix.mul_add, Matrix.mul_assoc]
  -- the range component converges
  have hP : ∀ i j, ∃ L C', ∀ t, 0 ≤ t → |(Pi * A t) i j - L| ≤ C' * Real.exp (-ν * t) := by
    intro i j
    refine exp_conv (x := fun t => (Pi * A t) i j) (C := ‖Pi‖ * (CF * Cb)) hν fun t ht s hts hs1 => ?_
    have h1 : ∀ u, t ≤ u → HasDerivWithinAt (fun s => (Pi * A s) i j) ((Pi * (F u * A u)) i j) (Ici 0) u := by
      intro u hu
      have := hRA Pi u (ht.trans hu) i j
      rwa [hPMs, Matrix.zero_mul, zero_add] at this
    have h2 : ∀ u, t ≤ u → |(Pi * (F u * A u)) i j| ≤ ‖Pi‖ * (CF * Cb) * Real.exp (-ν * t) := by
      intro u hu
      refine (abs_entry_le _ _ _).trans ((hFA Pi u (ht.trans hu)).trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have := mul_le_mul_of_nonneg_left hu hν.le
      linarith
    refine (fwd_incr ht hts h1 h2).trans ?_
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.exp_pos _).le) (by linarith)
  -- the kernel component tends to zero
  have hQ : ∀ i j, Tendsto (fun t => (Q * A t) i j) atTop (𝓝 0) := by
    intro i j
    have hνl : ν < lam := by simp only [μ] at hνμ; linarith
    set b := lam - ν
    have hb : 0 < b := sub_pos.2 hνl
    set Cq := ‖Q‖ * (CF * Cb)
    have hCq : 0 ≤ Cq := by positivity
    set y : ℝ → ℝ := fun t => (Q * A t) i j
    set err : ℝ → ℝ := fun t => (Q * (F t * A t)) i j
    have hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (-lam * y t + err t) (Ici 0) t := by
      intro t ht
      have := hRA Q t ht i j
      rw [hQMs, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
      exact this
    have main : ∀ σ : ℝ, |σ| = 1 → ∀ t, 0 ≤ t →
        σ * y t ≤ (σ * y 0) * Real.exp (-lam * t) + Cq / b * Real.exp (-ν * t) := by
      intro σ hσ t ht
      have h1 : σ * y t * Real.exp (lam * t) - Cq / b * Real.exp (b * t) ≤ σ * y 0 - Cq / b := by
        have := fwd_antitone (f := fun s => σ * y s * Real.exp (lam * s) - Cq / b * Real.exp (b * s))
          (f' := fun s => σ * (-lam * y s + err s) * Real.exp (lam * s)
            + σ * y s * (lam * Real.exp (lam * s)) - Cq / b * (b * Real.exp (b * s))) le_rfl ht
          (fun u hu _ => (((hy u hu).const_mul σ).fun_mul (exp_hasDerivAt lam u).hasDerivWithinAt).fun_sub
            ((exp_hasDerivAt b u).hasDerivWithinAt.const_mul _)) (fun u hu _ => by
            have h2 : σ * err u ≤ Cq * Real.exp (-ν * u) := by
              refine (le_abs_self _).trans ?_
              rw [abs_mul, hσ, one_mul]
              exact (abs_entry_le _ _ _).trans (hFA Q u hu.le)
            have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (lam * u)).le
            have h4 : Real.exp (-ν * u) * Real.exp (lam * u) = Real.exp (b * u) := by
              rw [← Real.exp_add]; congr 1; simp only [b]; ring
            rw [mul_assoc Cq, h4] at h3
            have h5 : Cq / b * (b * Real.exp (b * u)) = Cq * Real.exp (b * u) := by field_simp
            rw [h5]
            linear_combination h3)
        simpa using this
      have h6 : σ * y t * Real.exp (lam * t) ≤ σ * y 0 + Cq / b * Real.exp (b * t) := by
        have := div_nonneg hCq hb.le
        linarith
      have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-lam * t)).le
      have h8 : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
        rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero]
      have h9 : Real.exp (b * t) * Real.exp (-lam * t) = Real.exp (-ν * t) := by
        rw [← Real.exp_add]; congr 1; simp only [b]; ring
      rw [mul_assoc, h8, mul_one, add_mul, mul_assoc (Cq / b), h9] at h7
      exact h7
    have hup : ∀ σ : ℝ, Tendsto (fun t => (σ * y 0) * Real.exp (-lam * t) + Cq / b * Real.exp (-ν * t))
        atTop (𝓝 0) := fun σ => by
      simpa using (tendsto_exp_neg hlam (σ * y 0)).add (tendsto_exp_neg hν (Cq / b))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t => -((-1 * y 0) * Real.exp (-lam * t)
      + Cq / b * Real.exp (-ν * t))) (h := fun t => (1 * y 0) * Real.exp (-lam * t)
      + Cq / b * Real.exp (-ν * t)) (by simpa using (hup (-1)).neg) (hup 1) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have := main (-1) (by simp) t ht
      linarith
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have := main 1 (by simp) t ht
      simpa using this
  choose L Cl hL using hP
  set As : Matrix n m ℝ := Matrix.of L
  have hlimP : Tendsto (fun t => Pi * A t) atTop (𝓝 As) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_exp_neg hν (Cl i j))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact hL i j t ht
  have hlimQ : Tendsto (fun t => Q * A t) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hQ i j
  have hlimA : Tendsto A atTop (𝓝 As) := by
    have := hlimP.add hlimQ
    rw [add_zero] at this
    refine this.congr fun t => ?_
    simp only [Q, Matrix.sub_mul, Matrix.one_mul]; abel
  have hQAs : Q * As = 0 := by
    have hc : Continuous fun X : Matrix n m ℝ => Q * X := continuous_const.matrix_mul continuous_id
    exact tendsto_nhds_unique ((hc.tendsto _).comp hlimA) hlimQ
  -- the balance gap vanishes in the limit
  have hbal : As * Asᵀ = Bs * Bs := by
    have hc : Continuous fun X : Matrix n m ℝ × Matrix n n ℝ => gap X.1 X.2 := by
      unfold gap
      exact (continuous_snd.matrix_transpose.matrix_mul continuous_snd).sub
        (continuous_fst.matrix_mul continuous_fst.matrix_transpose)
    have h1 : Tendsto (fun t => gap (A t) (B t)) atTop (𝓝 (gap As Bs)) :=
      (hc.tendsto (As, Bs)).comp (hlimA.prodMk_nhds hlimB)
    have h2 : Tendsto (fun t => gap (A t) (B t)) atTop (𝓝 0) := by
      refine tendsto_of_norm_le (ν := 2 * lam) (C := ‖gap (A 0) (B 0)‖) (by positivity) fun t ht => ?_
      rw [sub_zero, (norm_gap_le hlam.le h ht).1, mul_comm]
      exact le_of_eq (by ring_nf)
    have h3 := tendsto_nhds_unique h1 h2
    rw [gap, sub_eq_zero, hBt] at h3
    exact h3.symm
  -- equilibrium
  have hfA : fieldA lam (rho • 1) (tau • 1) As Bs As = 0 := by
    have h1 : fieldA lam (rho • 1) (tau • 1) As Bs As = Ms * As := by
      rw [fieldA_iso, hBt]
      simp only [Ms, Matrix.neg_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
    rw [h1, hMs, Matrix.smul_mul, hQAs, smul_zero]
  have hfB : fieldB lam (rho • 1) (tau • 1) As Bs As = 0 := by
    have h1 : fieldB lam (rho • 1) (tau • 1) As Bs As = -fpM lam rho tau Bs := by
      rw [fieldB_iso, hbal]
      simp only [fpM, Matrix.mul_assoc]
      module
    rw [h1, hfpB, neg_zero]
  -- spectrum
  have heig : ∀ (μ : ℝ) (v : n → ℝ), v ≠ 0 → Bs *ᵥ v = μ • v → fp lam rho tau μ = 0 := by
    intro μ v hv hμv
    have h1 : fpM lam rho tau Bs *ᵥ v = fp lam rho tau μ • v := by
      simp only [fpM, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, hμv, mulVec_smul, smul_smul, fp]
      module
    rw [hfpB, zero_mulVec] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_right hv
  have hcases : ∀ μ, fp lam rho tau μ = 0 →
      μ = 0 ∨ (0 < tau ^ 2 - 4 * rho * lam ∧ (μ = root1 lam rho tau ∨ μ = root2 lam rho tau)) := by
    intro μ hμ0
    by_cases h0 : μ = 0
    · exact Or.inl h0
    have hq : rho * μ ^ 2 - tau * μ + lam = 0 := by
      have : μ * (rho * μ ^ 2 - tau * μ + lam) = 0 := by rw [← hμ0]; simp only [fp]; ring
      exact (mul_eq_zero.1 this).resolve_left h0
    have hD0 : 0 ≤ tau ^ 2 - 4 * rho * lam := by
      have : tau ^ 2 - 4 * rho * lam = (2 * rho * μ - tau) ^ 2 := by linear_combination -4 * rho * hq
      rw [this]; positivity
    refine Or.inr ⟨lt_of_le_of_ne hD0 hD.symm, ?_⟩
    rw [fp_factor hrho hD0] at hμ0
    have h1 := (mul_eq_zero.1 hμ0).resolve_left hrho.ne'
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h0))
    · exact Or.inr (sub_eq_zero.1 h2)
  have hpsd : Bs.PosSemidef := by
    have hH : Bs.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hBt
    refine hH.posSemidef_iff_eigenvalues_nonneg.2 fun i => ?_
    have hv : (hH.eigenvectorBasis i : n → ℝ) ≠ 0 := by
      intro h0
      have h1 := hH.eigenvectorBasis.orthonormal.ne_zero i
      exact h1 (by ext j; exact congrFun h0 j)
    have h2 := hcases _ (heig _ _ hv (hH.mulVec_eigenvectorBasis i))
    have hr1 : 0 ≤ tau ^ 2 - 4 * rho * lam → 0 ≤ root1 lam rho tau := fun hD0 => by
      refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
      rw [Real.sqrt_le_left htau.le]
      nlinarith [mul_pos hrho hlam]
    have hr2 : 0 ≤ root2 lam rho tau := div_nonneg (add_nonneg htau.le (Real.sqrt_nonneg _)) (by positivity)
    rcases h2 with h2 | ⟨hD0, h2 | h2⟩
    · simp [h2]
    · show (0:ℝ) ≤ hH.eigenvalues i
      rw [h2]; exact hr1 hD0.le
    · show (0:ℝ) ≤ hH.eigenvalues i
      rw [h2]; exact hr2
  exact ⟨As, Bs, hlimA, hlimB, hfA, hfB, hpsd, fun μ v hv e => hcases μ (heig μ v hv e), hbal⟩

/-- The encoder converges, and `A* A*ᵀ` is the limit of `B B`. -/
theorem A_converges (hlam : 0 < lam) (hrho : 0 < rho) (htau : 0 < tau) (hD : tau ^ 2 - 4 * rho * lam ≠ 0)
    (h : IsSolFwd lam rho (tau • 1) A B) :
    ∃ As : Matrix n m ℝ, Tendsto A atTop (𝓝 As) ∧ Tendsto (fun t => B t * B t) atTop (𝓝 (As * Asᵀ)) := by
  obtain ⟨As, Bs, hA, hB, _, _, _, _, e⟩ := converges_iso hlam hrho htau hD h
  refine ⟨As, hA, e ▸ ?_⟩
  have hc : Continuous fun X : Matrix n n ℝ => X * X := continuous_id.matrix_mul continuous_id
  exact (hc.tendsto _).comp hB

/-! ## Non-vacuity -/

lemma fwd_const (X : Matrix m l ℝ) (t : ℝ) : HasFwd (fun _ => X) 0 t := fun i j => by
  simpa using hasDerivWithinAt_const t (Ici (0:ℝ)) (X i j)

/-- A solution off the balanced set with a non-symmetric predictor: `A = 0`, `B(t) = e^{-t} J` with the rotation
`J`. Here `B(0) - B(0)ᵀ ≠ 0` and `Bᵀ B ≠ A Aᵀ`; all hypotheses of `bounded_iso`, `sym_decay_full`, `S_flow`
and `converges_iso` (`λ = 1`, `ρ = 1`, `τ = 3`, `τ² - 4 ρ λ = 5`) hold. -/
theorem iso_nonvacuous_skew :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsSolFwd 1 1 ((3 : ℝ) • 1) A B ∧ B 0 - (B 0)ᵀ ≠ 0 ∧ gap (A 0) (B 0) ≠ 0 := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  refine ⟨fun _ => 0, fun t => Real.exp (-1 * t) • J, fun t _ => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (fwd_const (0 : Matrix (Fin 2) (Fin 2) ℝ) t).congr_deriv ?_
    simp [fieldA, resid]
  · refine (HasFwd.fun_smul (exp_hasDerivAt (-1) t) (fwd_const J t)).congr_deriv ?_
    simp [fieldB, resid]
  · intro hK
    have := congrFun (congrFun hK 1) 0
    simp [J] at this
  · intro hK
    have := congrFun (congrFun hK 0) 0
    simp [gap, J, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- A solution whose limit is not zero: the constant pair `A = B = 2 I` for `λ = 2`, `ρ = 1`, `τ = 3`
(`τ² - 4 ρ λ = 1`, `r₂ = 2`). So the limit in `converges_iso` need not vanish. -/
theorem iso_nonvacuous_nonzero :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (B : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsSolFwd 2 1 ((3 : ℝ) • 1) A B ∧ ¬ Tendsto B atTop (𝓝 0) := by
  refine ⟨fun _ => (2:ℝ) • 1, fun _ => (2:ℝ) • 1, fun t _ => ⟨?_, ?_⟩, fun h => ?_⟩
  · refine (fwd_const _ t).congr_deriv ?_
    rw [fieldA_iso]
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    module
  · refine (fwd_const _ t).congr_deriv ?_
    rw [fieldB_iso]
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    module
  · have h1 := tendsto_nhds_unique h (tendsto_const_nhds (x := ((2:ℝ) • 1 : Matrix (Fin 2) (Fin 2) ℝ)))
    have := congrFun (congrFun h1 0) 0
    simp at this

end NcConv
