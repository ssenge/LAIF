import U02W2_Model

/-!
# Padding with extra oracle calls

An algorithm making `T` oracle calls can be turned into one making `T + d` calls with the same output law.
The register space is enlarged by an ancilla `[N] × [M]`. The first `d` calls act on an input register
holding the state `|x₀⟩ ⊗ (uniform over [M])`, which every oracle leaves fixed. Then the data is swapped
into the input register and the original algorithm runs, with the ancilla untouched.
-/

namespace U02W2

open Finset Matrix U02C2

section pad
variable {N M W : ℕ}

/-- Workspace decomposition `[W (N M)] ≃ [W] × ([N] × [M])`. -/
def eW (N M W : ℕ) : Fin (W * (N * M)) ≃ Fin W × (Fin N × Fin M) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- Register space of the padded algorithm as data times ancilla. -/
def ee (N M W : ℕ) : St N M (W * (N * M)) ≃ St N M W × (Fin N × Fin M) where
  toFun b := ((b.1, b.2.1, (eW N M W b.2.2).1), (eW N M W b.2.2).2)
  invFun p := (p.1.1, p.1.2.1, (eW N M W).symm (p.1.2.2, p.2))
  left_inv b := by obtain ⟨x, y, w⟩ := b; simp
  right_inv p := by obtain ⟨⟨x, y, z⟩, a⟩ := p; simp

theorem ee_apply (b : St N M (W * (N * M))) :
    ee N M W b = ((b.1, b.2.1, (eW N M W b.2.2).1), (eW N M W b.2.2).2) := rfl

theorem ee_symm_apply (p : St N M W × (Fin N × Fin M)) :
    (ee N M W).symm p = (p.1.1, p.1.2.1, (eW N M W).symm (p.1.2.2, p.2)) := rfl

/-- Ancilla amplitudes: the basis state `x₀` in the input register, uniform in the output register. -/
noncomputable def anc (M : ℕ) {N : ℕ} (x0 : Fin N) (p : Fin N × Fin M) : ℂ :=
  if p.1 = x0 then (((1 : ℝ) / Real.sqrt M : ℝ) : ℂ) else 0

/-- The vector `v ⊗ anc`. -/
noncomputable def embed (x0 : Fin N) (v : St N M W → ℂ) : St N M (W * (N * M)) → ℂ :=
  fun b => v ((ee N M W) b).1 * anc M x0 ((ee N M W) b).2

/-- The matrix `U ⊗ 1`. -/
def tilde (U : Matrix (St N M W) (St N M W) ℂ) :
    Matrix (St N M (W * (N * M))) (St N M (W * (N * M))) ℂ :=
  Matrix.of fun b c => U ((ee N M W) b).1 ((ee N M W) c).1 *
    (if ((ee N M W) b).2 = ((ee N M W) c).2 then 1 else 0)

/-- Swap of the data register `(x, y, z)` with the ancilla `(a₁, a₂)`: `(x, y)` and `a` are exchanged. -/
def swapP (N M W : ℕ) : Equiv.Perm (St N M (W * (N * M))) where
  toFun b := (ee N M W).symm
    ((((ee N M W) b).2.1, ((ee N M W) b).2.2, ((ee N M W) b).1.2.2),
      (((ee N M W) b).1.1, ((ee N M W) b).1.2.1))
  invFun b := (ee N M W).symm
    ((((ee N M W) b).2.1, ((ee N M W) b).2.2, ((ee N M W) b).1.2.2),
      (((ee N M W) b).1.1, ((ee N M W) b).1.2.1))
  left_inv b := by simp
  right_inv b := by simp

/-- Permutation matrix: column `c` goes to row `σ c`. -/
def pm {B : Type*} [Fintype B] [DecidableEq B] (σ : Equiv.Perm B) : Matrix B B ℂ :=
  Matrix.of fun b c => if σ c = b then 1 else 0

theorem pm_mulVec {B : Type*} [Fintype B] [DecidableEq B] (σ : Equiv.Perm B) (v : B → ℂ) (b : B) :
    (pm σ).mulVec v b = v (σ.symm b) := by
  simp [Matrix.mulVec, dotProduct, pm, Equiv.apply_eq_iff_eq_symm_apply]

theorem pm_unitary {B : Type*} [Fintype B] [DecidableEq B] (σ : Equiv.Perm B) :
    pm σ ∈ Matrix.unitaryGroup B ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b d
  simp only [Matrix.mul_apply, Matrix.star_apply, pm, Matrix.of_apply, Matrix.one_apply]
  have key : ∀ c : B, (if σ c = b then (1 : ℂ) else 0) * star (if σ c = d then (1 : ℂ) else 0)
      = if c = σ.symm b ∧ b = d then 1 else 0 := by
    intro c
    by_cases h1 : σ c = b <;> by_cases h2 : σ c = d <;> simp [h1, h2, Equiv.apply_eq_iff_eq_symm_apply] <;>
      aesop
  simp only [key]
  by_cases h : b = d <;> simp [h]

theorem sum_embed (g : St N M W → ℝ) (h : Fin N × Fin M → ℝ) :
    ∑ b : St N M (W * (N * M)), g ((ee N M W) b).1 * h ((ee N M W) b).2 =
      (∑ b, g b) * (∑ a, h a) := by
  rw [← Equiv.sum_comp (ee N M W).symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem tilde_mulVec (x0 : Fin N) (U : Matrix (St N M W) (St N M W) ℂ) (v : St N M W → ℂ) :
    (tilde U).mulVec (embed x0 v) = embed x0 (U.mulVec v) := by
  ext b
  simp only [Matrix.mulVec, dotProduct, tilde, embed, Matrix.of_apply]
  rw [← Equiv.sum_comp (ee N M W).symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring
theorem tilde_unitary {U : Matrix (St N M W) (St N M W) ℂ} (hU : U ∈ Matrix.unitaryGroup (St N M W) ℂ) :
    tilde U ∈ Matrix.unitaryGroup (St N M (W * (N * M))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext b d
  have hU' : ∑ c, U ((ee N M W) b).1 c * star (U ((ee N M W) d).1 c) =
      if ((ee N M W) b).1 = ((ee N M W) d).1 then 1 else 0 := by
    have := congrFun (congrFun hU ((ee N M W) b).1) ((ee N M W) d).1
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  simp only [Matrix.mul_apply, Matrix.star_apply, tilde, Matrix.of_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp (ee N M W).symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  by_cases hb2 : ((ee N M W) b).2 = ((ee N M W) d).2
  · have h1 : ∀ c : St N M W, ∑ a : Fin N × Fin M,
        U ((ee N M W) b).1 c * (if ((ee N M W) b).2 = a then 1 else 0) *
          star (U ((ee N M W) d).1 c * (if ((ee N M W) d).2 = a then 1 else 0)) =
        U ((ee N M W) b).1 c * star (U ((ee N M W) d).1 c) := by
      intro c
      rw [Finset.sum_eq_single ((ee N M W) d).2]
      · simp [hb2]
      · intro a _ ha
        have : ¬ ((ee N M W) d).2 = a := fun h => ha h.symm
        simp [this]
      · simp
    simp only [h1]
    rw [hU']
    have : b = d ↔ ((ee N M W) b).1 = ((ee N M W) d).1 := by
      constructor
      · intro h; rw [h]
      · intro h
        exact (ee N M W).injective (Prod.ext h hb2)
    simp only [this]
  · have h1 : ∀ c : St N M W, ∑ a : Fin N × Fin M,
        U ((ee N M W) b).1 c * (if ((ee N M W) b).2 = a then 1 else 0) *
          star (U ((ee N M W) d).1 c * (if ((ee N M W) d).2 = a then 1 else 0)) = 0 := by
      intro c
      apply Finset.sum_eq_zero
      intro a _
      by_cases h2 : ((ee N M W) b).2 = a
      · have : ¬ ((ee N M W) d).2 = a := fun h => hb2 (h2.trans h.symm)
        simp [this]
      · simp [h2]
    simp only [h1, Finset.sum_const_zero]
    have : ¬ b = d := fun h => hb2 (by rw [h])
    simp [this]

theorem oracle_embed [NeZero M] (f : Fin N → Fin M) (x0 : Fin N) (v : St N M W → ℂ) :
    (oracleMat (W * (N * M)) f).mulVec (embed x0 v) = embed x0 ((oracleMat W f).mulVec v) := by
  ext b
  have h : (ee N M W) (tau f b) = (tau f ((ee N M W) b).1, ((ee N M W) b).2) := by
    simp [tau, ee_apply]
  rw [oracleMat_mulVec]
  simp only [embed, oracleMat_mulVec, h]

theorem norm_sq_anc [NeZero M] (x0 : Fin N) :
    ∑ a : Fin N × Fin M, ‖anc M x0 a‖ ^ 2 = 1 := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h1 : ∀ a : Fin N × Fin M, ‖anc M x0 a‖ ^ 2 = if a.1 = x0 then 1 / (M : ℝ) else 0 := by
    intro a
    unfold anc
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hM.le]; simp
    · simp
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp

theorem sum_norm_embed [NeZero M] (x0 : Fin N) (v : St N M W → ℂ) :
    ∑ b, ‖embed x0 v b‖ ^ 2 = ∑ b, ‖v b‖ ^ 2 := by
  have := sum_embed (N := N) (M := M) (W := W) (fun b => ‖v b‖ ^ 2) (fun a => ‖anc M x0 a‖ ^ 2)
  rw [norm_sq_anc, mul_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [embed, mul_pow]

theorem sum_ite_embed [NeZero M] (x0 : Fin N) (dec : St N M W → Out N) (o : Out N)
    (v : St N M W → ℂ) :
    ∑ b, (if dec ((ee N M W) b).1 = o then ‖embed x0 v b‖ ^ 2 else 0) =
      ∑ b, (if dec b = o then ‖v b‖ ^ 2 else 0) := by
  have := sum_embed (N := N) (M := M) (W := W) (fun b => if dec b = o then ‖v b‖ ^ 2 else 0)
    (fun a => ‖anc M x0 a‖ ^ 2)
  rw [norm_sq_anc, mul_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : dec ((ee N M W) b).1 = o <;> simp [embed, norm_mul, mul_pow, h]

/-- Initial vector of the padded algorithm. -/
noncomputable def padInit (x0 : Fin N) (init : St N M W → ℂ) : St N M (W * (N * M)) → ℂ :=
  (pm (swapP N M W)).mulVec (embed x0 init)

theorem swap_padInit (x0 : Fin N) (init : St N M W → ℂ) :
    (pm (swapP N M W)).mulVec (padInit x0 init) = embed x0 init := by
  ext b
  rw [pm_mulVec]
  unfold padInit
  rw [pm_mulVec]
  have : (swapP N M W).symm ((swapP N M W).symm b) = b := by
    show swapP N M W (swapP N M W b) = b
    exact (swapP N M W).symm_apply_apply b
  rw [this]

theorem oracle_padInit [NeZero M] (f : Fin N → Fin M) (x0 : Fin N) (init : St N M W → ℂ) :
    (oracleMat (W * (N * M)) f).mulVec (padInit x0 init) = padInit x0 init := by
  ext b
  rw [oracleMat_mulVec]
  unfold padInit
  rw [pm_mulVec, pm_mulVec]
  show embed x0 init (swapP N M W (tau f b)) = embed x0 init (swapP N M W b)
  simp [swapP, embed, tau, anc, ee_apply, ee_symm_apply]

/-- Unitaries of the padded algorithm: identities during the first `d` calls, then the data swap
followed by the first original unitary, then the original unitaries tensored with the identity. -/
noncomputable def padU (V : ℕ → Matrix (St N M W) (St N M W) ℂ) (d : ℕ) :
    ℕ → Matrix (St N M (W * (N * M))) (St N M (W * (N * M))) ℂ :=
  fun k => if k < d then 1 else if k = d then tilde (V 0) * pm (swapP N M W) else tilde (V (k - d))

theorem pad_run [NeZero M] (f : Fin N → Fin M) (x0 : Fin N) (V : ℕ → Matrix (St N M W) (St N M W) ℂ)
    (init : St N M W → ℂ) (d : ℕ) :
    ∀ j, run (oracleMat (W * (N * M)) f) (padU V d) (padInit x0 init) (d + j) =
      embed x0 (run (oracleMat W f) V init j) := by
  have phase1 : ∀ k, k < d → run (oracleMat (W * (N * M)) f) (padU V d) (padInit x0 init) k =
      padInit x0 init := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [run, padU, hk]
    | succ k ih =>
      intro hk
      simp only [run]
      rw [ih (by omega), oracle_padInit]
      simp [padU, hk]
  have hd : run (oracleMat (W * (N * M)) f) (padU V d) (padInit x0 init) d =
      embed x0 (V 0 |>.mulVec init) := by
    have hcore : (tilde (V 0) * pm (swapP N M W)).mulVec (padInit x0 init) =
        embed x0 ((V 0).mulVec init) := by
      rw [← Matrix.mulVec_mulVec, swap_padInit, tilde_mulVec]
    cases d with
    | zero => simpa [run, padU] using hcore
    | succ d' =>
      simp only [run]
      rw [phase1 d' (by omega), oracle_padInit]
      simpa [padU] using hcore
  intro j
  induction j with
  | zero => simpa [run] using hd
  | succ j ih =>
    have e1 : d + (j + 1) = (d + j) + 1 := by omega
    rw [e1]
    simp only [run]
    rw [ih, oracle_embed]
    have : padU V d (d + j + 1) = tilde (V (j + 1)) := by
      have h1 : ¬ d + j + 1 < d := by omega
      have h2 : ¬ d + j + 1 = d := by omega
      have h3 : d + j + 1 - d = j + 1 := by omega
      simp only [padU, h1, h2, h3, if_false]
    rw [this, tilde_mulVec]

end pad

theorem extU_unitary {N M W T : ℕ} {U : Fin (T + 1) → Matrix (St N M W) (St N M W) ℂ}
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup (St N M W) ℂ) (k : ℕ) :
    extU U k ∈ Matrix.unitaryGroup (St N M W) ℂ := by
  unfold extU
  split_ifs with h
  · exact hU _
  · exact one_mem _

/-- More oracle calls never hurt: an algorithm with `T` calls is also one with `T' ≥ T` calls
(extra calls are applied to an ancilla state fixed by every oracle). -/
theorem quantAdm_mono {N M T T' : ℕ} {law : (Fin N → Fin M) → PMF (Out N)}
    (h : QuantAdm N M T law) (hT : T ≤ T') : QuantAdm N M T' law := by
  obtain ⟨W, init, U, dec, hU, hnorm, hlaw⟩ := h
  have hne : ∃ b, init b ≠ 0 := by
    by_contra hc
    push_neg at hc
    simp [hc] at hnorm
  obtain ⟨b0, -⟩ := hne
  haveI : NeZero M := ⟨by have := b0.2.1.2; omega⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hT
  refine ⟨W * (N * M), padInit b0.1 init, fun k : Fin (T + d + 1) => padU (extU U) d k,
    fun b => dec ((ee N M W) b).1, ?_, ?_, ?_⟩
  · intro t
    show padU (extU U) d (t : ℕ) ∈ _
    unfold padU
    split_ifs
    · exact one_mem _
    · exact Submonoid.mul_mem _ (tilde_unitary (extU_unitary hU _)) (pm_unitary _)
    · exact tilde_unitary (extU_unitary hU _)
  · unfold padInit
    have : ∑ b, ‖(pm (swapP N M W)).mulVec (embed b0.1 init) b‖ ^ 2 =
        ∑ b, ‖embed b0.1 init b‖ ^ 2 := by
      simp only [pm_mulVec]
      exact Equiv.sum_comp (swapP N M W).symm (fun b => ‖embed b0.1 init b‖ ^ 2)
    rw [this, sum_norm_embed, hnorm]
  · intro f o
    rw [hlaw f o]
    have hrun : finalState (T := T + d) (padInit b0.1 init) (fun k : Fin (T + d + 1) => padU (extU U) d k) f =
        embed b0.1 (finalState init U f) := by
      unfold finalState
      have hc := run_congr (O := oracleMat (W * (N * M)) f)
        (U := extU (fun k : Fin (T + d + 1) => padU (extU U) d k)) (U' := padU (extU U) d)
        (init := padInit b0.1 init) (T + d) (by
          intro k hk
          unfold extU
          rw [dif_pos (by omega)])
      rw [hc, add_comm T d]
      exact pad_run f b0.1 (extU U) init d T
    rw [hrun]
    congr 1
    exact (sum_ite_embed b0.1 dec o _).symm

end U02W2
