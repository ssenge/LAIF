import Mathlib
import U12S_Main

/-!
# Theorem 11(a): non-vacuity

For every conductor `c >= 3` there is a run with `k = 2`, `d = 1`, `q = 2` in which all hypotheses of
`theorem11a` hold together: the zero matrix, `X = R^k`, a one point sample space, and an orthonormal
frame scaled so that the ideal Gaussian vector is shorter than the tail thresholds.  With the hypothesis
on the probability of the zero vector dropped (the ideal Gaussian is zero), every sample fails and the
failure probability is `1`.
-/

noncomputable section

open Finset Matrix CycH Real

namespace U12S

/-! ## 1. Small lemmas -/

/-- An event that holds nowhere has probability at most any nonnegative number. -/
theorem pr_le_of_false {Ω : Type} [Fintype Ω] (D : CycH.Dist Ω) {E : Ω → Prop} (h : ∀ ω, ¬ E ω) {r : ℝ}
    (hr : 0 ≤ r) : D.pr E ≤ r := by
  have h1 : D.pr E ≤ D.pr (fun _ => False) := D.pr_mono fun ω hω => h ω hω
  rw [CycH.pr_false D] at h1
  linarith

theorem sq_le_dot {N : ℕ} (v : Fin N → ℝ) (a : Fin N) : v a * v a ≤ v ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.single_le_sum (f := fun m => v m * v m) (fun m _ => mul_self_nonneg _)
    (Finset.mem_univ a)

theorem sum_ite_mul {N : ℕ} (s : ℝ) (a b : Fin N) :
    ∑ m : Fin N, (if m = a then s else 0) * (if m = b then s else 0) =
      if a = b then s * s else 0 := by
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single a]
    · simp
    · intro m _ hm
      simp [hm]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : m = a
    · subst hm
      simp [h]
    · simp [hm]

theorem sI_lt {ς : ℝ} (hς : 0 < ς) : (ς / 8) * (ς / 8) < ς ^ 2 / (2 * π) := by
  have hpi : 0 < π := Real.pi_pos
  have h4 := Real.pi_le_four
  have h2pi : 0 < 2 * π := by positivity
  first
    | rw [lt_div_iff₀ h2pi]
    | rw [lt_div_iff h2pi]
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg ς), pow_pos hς 2]

theorem sne {ς : ℝ} (hς : 0 < ς) : ς / 8 ≠ 0 := (div_pos hς (by norm_num)).ne'

/-! ## 2. The tail bound for a short constant vector -/

/-- `z` is short: its coordinate vector has squared length at most `t`, and so do its inner products
with every vector, relative to the squared length of that vector. -/
def Small {n : ℕ} (Fr : Frame 2 n) (z : RK 2 n) (t : ℝ) : Prop :=
  Fr.emb z ⬝ᵥ Fr.emb z ≤ t ∧ ∀ v : Fin (2 * n) → ℝ, (v ⬝ᵥ Fr.emb z) ^ 2 ≤ t * (v ⬝ᵥ v)

theorem tail_of_small {N : ℕ} {Ω : Type} [Fintype Ω] (D : CycH.Dist Ω) (y : Ω → Fin N → ℝ) (ς t : ℝ)
    (hN : 1 ≤ N) (ht : t < ς ^ 2 / (2 * π))
    (hy : ∀ ω, y ω ⬝ᵥ y ω ≤ t ∧ ∀ v : Fin N → ℝ, (v ⬝ᵥ y ω) ^ 2 ≤ t * (v ⬝ᵥ v)) :
    TailBound D y ς := by
  refine ⟨fun x hx => ?_, fun v x hv hx => ?_⟩
  · refine pr_le_of_false D (fun ω hω => ?_) (Real.exp_pos _).le
    have hω' : ς ^ 2 / (2 * π) * (Real.sqrt N + Real.sqrt (2 * x)) ^ 2 ≤ y ω ⬝ᵥ y ω := hω
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hs1 : 1 ≤ Real.sqrt N :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hN'
    have h1 : (1 : ℝ) ≤ (Real.sqrt N + Real.sqrt (2 * x)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * x)]
    have ht0 : 0 ≤ t := (dotSelf_nonneg _).trans (hy ω).1
    have hB : 0 < ς ^ 2 / (2 * π) := lt_of_le_of_lt ht0 ht
    have h3 := mul_le_mul_of_nonneg_left h1 hB.le
    linarith [(hy ω).1]
  · refine pr_le_of_false D (fun ω hω => ?_) (Real.exp_pos _).le
    have hω' : ς ^ 2 / (2 * π) * (v ⬝ᵥ v) * (1 + Real.sqrt (2 * x)) ^ 2 ≤ (v ⬝ᵥ y ω) ^ 2 := hω
    have hvv : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne (dotSelf_nonneg v) (fun h => hv (dotProduct_self_eq_zero.1 h.symm))
    have h1 : (1 : ℝ) ≤ (1 + Real.sqrt (2 * x)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * x)]
    have ht0 : 0 ≤ t := (dotSelf_nonneg _).trans (hy ω).1
    have hBpos : 0 < ς ^ 2 / (2 * π) := lt_of_le_of_lt ht0 ht
    have h2 := (hy ω).2 v
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_pos hBpos hvv).le
    have h4 := mul_lt_mul_of_pos_right ht hvv
    linarith

/-! ## 3. The frame and the vectors -/

theorem V_mul_VT {n : ℕ} (s : ℝ) (i i' : Fin 2) (j j' : Fin n) :
    ((Matrix.of fun (j : Fin n) (m : Fin (2 * n)) => if m = finProdFinEquiv (i, j) then s else 0) *
      (Matrix.of fun (j : Fin n) (m : Fin (2 * n)) =>
        if m = finProdFinEquiv (i', j) then s else 0)ᵀ) j j' =
      if i = i' ∧ j = j' then s * s else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.transpose_apply]
  rw [sum_ite_mul]
  simp

/-- The frame with `V i` the matrix with entries `s` at the places `(j, (i, j))`, and Gram matrix `s^2`
times the identity. -/
def frameI (n : ℕ) (s : ℝ) (hs : s ≠ 0) : Frame 2 n where
  V i := Matrix.of fun j m => if m = finProdFinEquiv (i, j) then s else 0
  G := Matrix.diagonal fun _ => s * s
  gram := fun i => Matrix.ext fun j j' => by
    refine (V_mul_VT s i i j j').trans ?_
    simp [Matrix.diagonal_apply]
  orth := fun i i' hne => Matrix.ext fun j j' => by
    refine (V_mul_VT s i i' j j').trans ?_
    simp [hne]
  inv := isUnit_iff_ne_zero.2 (by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => mul_ne_zero hs hs)

theorem frameI_inv_diag {n : ℕ} (s : ℝ) (hs : s ≠ 0) (j : Fin n) :
    (frameI n s hs).G⁻¹ j j = (s * s)⁻¹ := by
  have h : (Matrix.diagonal fun _ : Fin n => s * s) *
      Matrix.diagonal (fun _ : Fin n => (s * s)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext _
    exact mul_inv_cancel₀ (mul_ne_zero hs hs)
  have h2 : (frameI n s hs).G⁻¹ = Matrix.diagonal (fun _ : Fin n => (s * s)⁻¹) :=
    Matrix.inv_eq_right_inv h
  rw [h2]
  simp

/-- The coordinate vector with a single `1`, at the place `(0, j0)`. -/
def zI (n : ℕ) (j0 : Fin n) : RK 2 n := fun i j => if i = 0 ∧ j = j0 then 1 else 0

theorem zI_ne {n : ℕ} (j0 : Fin n) : zI n j0 ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) j0
  simp [zI] at this

theorem emb_zI {n : ℕ} (s : ℝ) (hs : s ≠ 0) (j0 : Fin n) (m : Fin (2 * n)) :
    (frameI n s hs).emb (zI n j0) m = if m = finProdFinEquiv (0, j0) then s else 0 := by
  unfold Frame.emb
  rw [Finset.sum_eq_single (0 : Fin 2)]
  · rw [Finset.sum_eq_single j0]
    · simp [zI, frameI]
    · intro j _ hj
      simp [zI, hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    simp [zI, hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem emb_zero {k n : ℕ} (Fr : Frame k n) : Fr.emb 0 = 0 := by
  funext m
  simp [Frame.emb]

theorem small_zI {n : ℕ} (s : ℝ) (hs : s ≠ 0) (j0 : Fin n) :
    Small (frameI n s hs) (zI n j0) (s * s) := by
  have he : (frameI n s hs).emb (zI n j0) =
      fun m => if m = finProdFinEquiv (0, j0) then s else 0 := funext (emb_zI s hs j0)
  refine ⟨?_, fun v => ?_⟩
  · rw [he]
    simp only [dotProduct]
    rw [sum_ite_mul]
    simp
  · rw [he]
    have hd : v ⬝ᵥ (fun m => if m = finProdFinEquiv (0, j0) then s else 0) =
        v (finProdFinEquiv (0, j0)) * s := by
      simp [dotProduct]
    rw [hd]
    have := mul_le_mul_of_nonneg_left (sq_le_dot v (finProdFinEquiv (0, j0))) (mul_self_nonneg s)
    nlinarith [this]

theorem small_zero {n : ℕ} (s : ℝ) (hs : s ≠ 0) :
    Small (frameI n s hs) 0 (s * s) := by
  rw [Small, emb_zero]
  refine ⟨?_, fun v => ?_⟩
  · rw [dotProduct_zero]
    exact mul_self_nonneg s
  · have := mul_nonneg (mul_self_nonneg s) (dotSelf_nonneg v)
    rw [dotProduct_zero]
    nlinarith [this]

/-! ## 4. The normalized determinant -/

/-- `nd L = nu * [R^k : L]^(1/(kn))` for sublattices of finite index, `nu` otherwise. -/
def ndI {k n : ℕ} (ν : ℝ) : AddSubgroup (RK k n) → ℝ :=
  fun L => if L.index = 0 then ν else ν * (L.index : ℝ) ^ ((1 : ℝ) / (k * n))

theorem ndI_index {k n : ℕ} (ν : ℝ) : NdIndex ν (ndI (k := k) (n := n) ν) := by
  intro L hL
  simp only [ndI]
  rw [if_neg hL]

theorem ndI_semistable {k n : ℕ} {ν : ℝ} (hν : 0 < ν) (St : AddSubgroup (RK k n) → Prop) :
    RkSemistable ν (ndI ν) St := by
  intro L _ _
  simp only [ndI]
  split_ifs with h
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ (L.index : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have h2 : (1 : ℝ) ≤ (L.index : ℝ) ^ ((1 : ℝ) / (k * n)) :=
      Real.one_le_rpow h1 (by positivity)
    exact le_mul_of_one_le_right hν.le h2

theorem ndI_top {k n : ℕ} (ν : ℝ) : ndI (k := k) (n := n) ν ⊤ = ν := by
  simp [ndI, AddSubgroup.index_top]

/-! ## 5. The run -/

/-- The place `(0, 0)`. -/
def j0 (c : ℕ) (hc : 3 ≤ c) : Fin c.totient :=
  ⟨0, by have := CycG.two_le_totient c hc; omega⟩

/-- The run for the zero matrix, `X = R^k`, one sample point, the constant vector `z` and the frame
scaled by `ς / 8`. -/
def runI (c : ℕ) (ς τ τ' : ℝ) (hς : 0 < ς) (z : RK 2 c.totient) : Run c 2 1 2 where
  Ω := Fin 1
  D := Dist.uniform (Fin 1)
  φ := 0
  nd := ndI (CycE.nu c)
  St := fun _ => True
  X := ⊤
  Fr := frameI c.totient (ς / 8) (sne hς)
  μ := (ς / 8)⁻¹
  Z := fun _ => z
  S := fun _ => z
  ς := ς
  τ := τ
  τ' := τ'
  filt := 0
  arith := 0
  samp := 0
  test := 0
  C := 1
  β := 1

section hyps

variable (c : ℕ) (ς τ τ' : ℝ) (hς : 0 < ς) (z : RK 2 c.totient)

theorem runI_nd : (runI c ς τ τ' hς z).NdHyp := ndI_index _

theorem runI_sem : (runI c ς τ τ' hς z).SemistableHyp := ndI_semistable (CycE.nu_pos c) _

theorem runI_filt (hc : 3 ≤ c) : (runI c ς τ τ' hς z).FiltrationHyp := by
  refine ⟨trivial, ⟨?_, trivial, ?_, ?_⟩, Nat.zero_le _⟩
  · intro x _
    exact AddMonoidHom.mem_ker.2 rfl
  · intro h
    have hmem : zI c.totient (j0 c hc) ∈ (⊥ : AddSubgroup (RK 2 c.totient)) := by
      have h' : (⊤ : AddSubgroup (RK 2 c.totient)) = ⊥ := h
      rw [← h']
      exact AddSubgroup.mem_top _
    exact zI_ne _ (AddSubgroup.mem_bot.1 hmem)
  · intro L _ _ hL0
    show ndI (CycE.nu c) (⊤ : AddSubgroup (RK 2 c.totient)) ≤ ndI (CycE.nu c) L
    rw [ndI_top]
    exact ndI_semistable (CycE.nu_pos c) (fun _ => True) L trivial hL0

theorem runI_mu : (runI c ς τ τ' hς z).MuHyp := by
  refine ⟨inv_nonneg.2 (by positivity), fun j => ?_⟩
  show (frameI c.totient (ς / 8) (sne hς)).G⁻¹ j j ≤ ((ς / 8)⁻¹) ^ 2
  rw [frameI_inv_diag]
  exact le_of_eq (by rw [mul_inv, sq])

theorem runI_samp : (runI c ς τ τ' hς z).SamplerHyp := by
  intro _
  refine ⟨?_, fun _ => AddSubgroup.mem_top _, Nat.zero_le _⟩
  apply pr_le_of_false
  · intro ω hω
    exact hω rfl
  · norm_num

theorem runI_prim : (runI c ς τ τ' hς z).PrimHyp := ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem runI_zero (hz : z ≠ 0) : (runI c ς τ τ' hς z).ZeroHyp := by
  apply pr_le_of_false
  · intro ω hω
    exact hz hω
  · norm_num

theorem runI_tail (hc : 3 ≤ c)
    (hz : Small (frameI c.totient (ς / 8) (sne hς)) z ((ς / 8) * (ς / 8))) :
    (runI c ς τ τ' hς z).TailHyp := by
  have htot := CycG.two_le_totient c hc
  exact tail_of_small _ _ ς ((ς / 8) * (ς / 8)) (by omega) (sI_lt hς) (fun _ => hz)

end hyps

/-! ## 6. Non-vacuity and failure without the bound on the zero vector -/

theorem all_none_of_zero {c k d q : ℕ} (R : Run c k d q) (hS : ∀ ω, R.S ω = 0)
    (f : Fin 25 → R.Ω) : (R.run f).res = none := by
  refine ((R.run_facts f).2.2).2 (fun i hp => ?_)
  obtain ⟨h0, -⟩ := hp
  exact h0 (hS _)

theorem fails_of_all_none {c k d q : ℕ} (R : Run c k d q)
    (hall : ∀ f : Fin 25 → R.Ω, (R.run f).res = none) :
    ¬ ((R.D.pi 25).pr (fun f => (R.run f).res = none) < 1 / 4) := by
  intro hlt
  have h2 := (R.D.pi 25).pr_true
  have h3 := (R.D.pi 25).pr_mono (E := fun _ => True) (F := fun f => (R.run f).res = none)
    (fun f _ => hall f)
  linarith

/-- **Non-vacuity of Theorem 11(a).**  For every `c >= 3`, a run with `k = 2`, `d = 1`, `q = 2` satisfies
all the hypotheses of `theorem11a` together. -/
theorem theorem11a_nonvacuous (c : ℕ) (hc : 3 ≤ c) :
    ∃ R : Run c 2 1 2, 1 ≤ R.C ∧ 1 ≤ R.β ∧ R.NdHyp ∧ R.SemistableHyp ∧ R.FiltrationHyp ∧
      R.MuHyp ∧ R.WidthHyp ∧ R.SamplerHyp ∧ R.TailHyp ∧ R.ZeroHyp ∧ R.PrimHyp := by
  have htot : 2 ≤ c.totient := CycG.two_le_totient c hc
  have hν : 0 < CycE.nu c := CycE.nu_pos c
  have hlam : 0 < ndI (k := 2) (n := c.totient) (CycE.nu c) ⊤ / nuPrime c := by
    rw [ndI_top]
    exact div_pos hν (nuPrime_pos c)
  obtain ⟨ς, τ, τ', hW⟩ := widths_exist (2 * c.totient) (by omega) hlam
  have hς : 0 < ς := hW.pos.1
  have z0 : zI c.totient (j0 c hc) ≠ 0 := zI_ne _
  exact ⟨runI c ς τ τ' hς (zI c.totient (j0 c hc)), le_rfl, le_rfl, runI_nd c ς τ τ' hς _,
    runI_sem c ς τ τ' hς _, runI_filt c ς τ τ' hς _ hc, runI_mu c ς τ τ' hς _, hW,
    runI_samp c ς τ τ' hς _,
    runI_tail c ς τ τ' hς _ hc (small_zI (ς / 8) (sne hς) (j0 c hc)),
    runI_zero c ς τ τ' hς _ z0, runI_prim c ς τ τ' hς _⟩

/-- Without the hypothesis that the ideal Gaussian is zero with probability at most `3/4` (here it is zero
always) the conclusion fails: every sample is rejected and the failure probability is `1`. -/
theorem theorem11a_fails_without_zero (c : ℕ) (hc : 3 ≤ c) :
    ∃ R : Run c 2 1 2, 1 ≤ R.C ∧ 1 ≤ R.β ∧ R.NdHyp ∧ R.SemistableHyp ∧ R.FiltrationHyp ∧
      R.MuHyp ∧ R.WidthHyp ∧ R.SamplerHyp ∧ R.TailHyp ∧ R.PrimHyp ∧
      ¬ ((R.D.pi 25).pr (fun f => (R.run f).res = none) < 1 / 4) := by
  have htot : 2 ≤ c.totient := CycG.two_le_totient c hc
  have hν : 0 < CycE.nu c := CycE.nu_pos c
  have hlam : 0 < ndI (k := 2) (n := c.totient) (CycE.nu c) ⊤ / nuPrime c := by
    rw [ndI_top]
    exact div_pos hν (nuPrime_pos c)
  obtain ⟨ς, τ, τ', hW⟩ := widths_exist (2 * c.totient) (by omega) hlam
  have hς : 0 < ς := hW.pos.1
  refine ⟨runI c ς τ τ' hς 0, le_rfl, le_rfl, runI_nd c ς τ τ' hς _, runI_sem c ς τ τ' hς _,
    runI_filt c ς τ τ' hς _ hc, runI_mu c ς τ τ' hς _, hW, runI_samp c ς τ τ' hς _,
    runI_tail c ς τ τ' hς _ hc (small_zero (ς / 8) (sne hς)), runI_prim c ς τ τ' hς _, ?_⟩
  exact fails_of_all_none _ (all_none_of_zero _ (fun _ => rfl))

end U12S
