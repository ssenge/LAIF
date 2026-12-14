import WhiteboxPAC.QCircuit

/-!
# Multi-class realizable learning with a state-preparation unitary: the lower bound

Labels lie in a finite type `Λ`, the learner gets a unitary whose action on the start basis element is
`Σ_x √D(x) |x, c(x)⟩`, and it may apply this unitary and its inverse, also controlled (`QCircuit`). A realizable
`(ε, δ)`-learner for a class `C` outputs, with probability at least `1 - δ`, a hypothesis `h` with
`D(h ≠ c) ≤ ε`, for every target in `C`, every distribution and every admissible oracle.

`multiclass_lower_bound`: if `C` Natarajan-shatters a set `S` with `|S| ≥ 2`, every such learner makes at least
`κ (|S| - 1)/√ε` calls, assuming the lower bound of [1, Theorem 6.3] for binary classes in the form
`CubeLowerBound κ ε₀ δ₀`. The proof turns a multi-class learner into a binary learner for all functions on `S`
with the same number of calls.

[1] W. Salmon, S. Strelchuk, T. Gur, Provable advantage in quantum PAC learning, arXiv:2309.10887.
-/

namespace WhiteboxLB

open Matrix QCircuit
open scoped Kronecker

section Setting

variable {Y Λ : Type} [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]

/-- The amplitudes `Σ_y √D(y) |y, c(y)⟩`. -/
noncomputable def stateOf (D : Y → ℝ) (c : Y → Λ) : Y × Λ → ℂ :=
  fun p => if p.2 = c p.1 then (Real.sqrt (D p.1) : ℂ) else 0

/-- A probability distribution on `Y`. -/
def IsDist (D : Y → ℝ) : Prop := (∀ y, 0 ≤ D y) ∧ ∑ y, D y = 1

open Classical in
/-- The error `D(h ≠ c)`. -/
noncomputable def err (D : Y → ℝ) (h c : Y → Λ) : ℝ := ∑ y, if h y ≠ c y then D y else 0

/-- `L` is a realizable `(ε, δ)`-learner for `C`: for every target in `C`, every distribution and every
admissible oracle (on any finite ancilla), the output has error at most `ε` with probability at least `1 - δ`. -/
def Learns {W : Type} [Fintype W] [DecidableEq W] (L : Learner (Y × Λ) W (Y → Λ)) (a0 : Y × Λ)
    (C : Set (Y → Λ)) (ε δ : ℝ) : Prop :=
  ∀ c ∈ C, ∀ D : Y → ℝ, IsDist D → ∀ (N : Type) [Fintype N] [DecidableEq N] (n0 : N)
    (U : Matrix ((Y × Λ) × N) ((Y × Λ) × N) ℂ),
    Admissible a0 (stateOf D c) n0 U → 1 - δ ≤ succ L a0 n0 U (fun h => err D h c ≤ ε)

end Setting

/-- The lower bound of [1, Theorem 6.3] (with Lemma 6.2 there) for the class of all binary functions on a finite
domain `Y`, which has VC dimension `|Y|`: for `ε ≤ ε₀` and `δ ≤ δ₀`, a realizable `(ε, δ)`-learner makes at least
`κ (|Y| - 1)/√ε` calls. -/
def CubeLowerBound (κ ε₀ δ₀ : ℝ) : Prop :=
  ∀ (Y W : Type) [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] (a0 : Y × Bool)
    (L : Learner (Y × Bool) W (Y → Bool)) (ε δ : ℝ), 0 < ε → ε ≤ ε₀ → 0 ≤ δ → δ ≤ δ₀ →
    2 ≤ Fintype.card Y → Learns L a0 Set.univ ε δ →
    κ * ((Fintype.card Y : ℝ) - 1) / Real.sqrt ε ≤ calls L.steps

/-- `C` Natarajan-shatters `S` with witnesses `f₀`, `f₁`. -/
def NShatters {X Λ : Type} (C : Set (X → Λ)) (S : Finset X) (f₀ f₁ : X → Λ) : Prop :=
  (∀ x ∈ S, f₀ x ≠ f₁ x) ∧ ∀ b : X → Bool, ∃ c ∈ C, ∀ x ∈ S, c x = if b x then f₁ x else f₀ x

section Reduction

variable {X Λ W : Type} [Fintype X] [DecidableEq X] [Fintype Λ] [DecidableEq Λ] [Fintype W] [DecidableEq W]
variable (S : Finset X) (f₀ f₁ : X → Λ) (a0 : X × Λ) (y0 : S)

/-- The label `f_β(x)`. -/
def fb (β : Bool) (x : X) : Λ := if β then f₁ x else f₀ x

/-- Before the permutation: the multi-class register at its start, the binary register at `a`. -/
def gsrc (a : S × Bool) : (X × Λ) × (S × Bool) := (a0, a)

/-- After the permutation: the multi-class register at `(x, f_β(x))`, the binary register at its start. -/
def gtgt (a : S × Bool) : (X × Λ) × (S × Bool) := ((a.1.1, fb f₀ f₁ a.2 a.1.1), (y0, false))

theorem gsrc_inj : Function.Injective (gsrc S a0) := fun a b h => by
  simpa [gsrc] using congrArg Prod.snd h

theorem gtgt_inj (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) : Function.Injective (gtgt S f₀ f₁ y0) := by
  rintro ⟨y, β⟩ ⟨y', β'⟩ h
  simp only [gtgt, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  have hy : y = y' := Subtype.ext h1
  subst hy
  have := hf y.1 y.2
  cases β <;> cases β' <;> simp_all [fb, Ne.symm this]

open Classical in
/-- A permutation of `(X × Λ) × (S × Bool)` with `σ (gsrc a) = gtgt a`. -/
noncomputable def σ (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) : Equiv.Perm ((X × Λ) × (S × Bool)) :=
  Equiv.extendSubtype (p := (· ∈ Set.range (gsrc S a0))) (q := (· ∈ Set.range (gtgt S f₀ f₁ y0)))
    ((Equiv.ofInjective _ (gsrc_inj S a0)).symm.trans (Equiv.ofInjective _ (gtgt_inj S f₀ f₁ y0 hf)))

theorem σ_gsrc (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) (a : S × Bool) :
    σ S f₀ f₁ a0 y0 hf (gsrc S a0 a) = gtgt S f₀ f₁ y0 a := by
  classical
  unfold σ
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨a, rfl⟩]
  simp [Equiv.ofInjective_symm_apply]

/-- The permutation matrix of `σ`. -/
noncomputable def P (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) : Matrix ((X × Λ) × (S × Bool)) ((X × Λ) × (S × Bool)) ℂ :=
  (1 : Matrix _ _ ℂ).submatrix (σ S f₀ f₁ a0 y0 hf).symm (Equiv.refl _)

theorem P_apply (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) (i j) :
    P S f₀ f₁ a0 y0 hf i j = if (σ S f₀ f₁ a0 y0 hf).symm i = j then 1 else 0 := by
  simp [P, Matrix.one_apply]

theorem P_mem_unitary (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) :
    P S f₀ f₁ a0 y0 hf ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, P, conjTranspose_submatrix, conjTranspose_one,
    submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv]

/-- Transport between the binary layout `S × Bool` (oracle) ⊗ `(X × Λ) × W` (workspace) and the multi-class
layout `(X × Λ) × (S × Bool)` ⊗ `W`. -/
def e0 : (S × Bool) × ((X × Λ) × W) ≃ ((X × Λ) × (S × Bool)) × W where
  toFun i := ((i.2.1, i.1), i.2.2)
  invFun j := (j.1.2, (j.1.1, j.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- A fixed step of the binary learner that applies `M` to the multi-class and binary registers where `c`
holds. -/
def ctrlB (c : W → Bool) (M : Matrix ((X × Λ) × (S × Bool)) ((X × Λ) × (S × Bool)) ℂ) :
    Matrix ((S × Bool) × ((X × Λ) × W)) ((S × Bool) × ((X × Λ) × W)) ℂ :=
  (lift M c).submatrix (e0 S) (e0 S)

theorem ctrlB_mem_unitary (c : W → Bool) {M : Matrix ((X × Λ) × (S × Bool)) ((X × Λ) × (S × Bool)) ℂ}
    (hM : M ∈ Matrix.unitaryGroup _ ℂ) : ctrlB S c M ∈ Matrix.unitaryGroup _ ℂ :=
  submatrix_mem_unitary (lift_mem_unitary hM c) (e0 S)

/-- The steps of the binary learner that simulate one step of the multi-class learner. -/
noncomputable def translate (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) :
    Step (X × Λ) W → List (Step (S × Bool) ((X × Λ) × W))
  | .fixed V => [.fixed ⟨(1 : Matrix (S × Bool) (S × Bool) ℂ) ⊗ₖ V.1,
      Matrix.kronecker_mem_unitary (one_mem _) V.2⟩]
  | .call false c => [.call false (c ∘ Prod.snd),
      .fixed ⟨ctrlB S c (P S f₀ f₁ a0 y0 hf), ctrlB_mem_unitary S c (P_mem_unitary S f₀ f₁ a0 y0 hf)⟩]
  | .call true c => [.fixed ⟨ctrlB S c (P S f₀ f₁ a0 y0 hf)ᴴ, ctrlB_mem_unitary S c (by
        have := Unitary.star_mem (P_mem_unitary S f₀ f₁ a0 y0 hf)
        simpa [star_eq_conjTranspose] using this)⟩,
      .call true (c ∘ Prod.snd)]

theorem calls_translate (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) (l : List (Step (X × Λ) W)) :
    calls (l.flatMap (translate S f₀ f₁ a0 y0 hf)) = calls l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.flatMap_cons, calls_append, ih]
    rcases s with V | ⟨_ | _, c⟩ <;> simp [translate, calls] <;> omega

/-- The binary learner. -/
noncomputable def binLearner (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) (L : Learner (X × Λ) W (X → Λ)) :
    Learner (S × Bool) ((X × Λ) × W) (S → Bool) where
  steps := L.steps.flatMap (translate S f₀ f₁ a0 y0 hf)
  w0 := (a0, L.w0)
  out i := fun y => decide (L.out (i.2.1, i.2.2) y.1 = f₁ y.1)

/-! ### The simulated oracle -/

variable {N : Type} [Fintype N] [DecidableEq N]

/-- A matrix on the multi-class and binary registers, as the identity on the ancilla `N`. -/
def extN (M : Matrix ((X × Λ) × (S × Bool)) ((X × Λ) × (S × Bool)) ℂ) :
    Matrix ((X × Λ) × ((S × Bool) × N)) ((X × Λ) × ((S × Bool) × N)) ℂ :=
  fun i j => if i.2.2 = j.2.2 then M (i.1, i.2.1) (j.1, j.2.1) else 0

theorem extN_conjTranspose (M : Matrix ((X × Λ) × (S × Bool)) ((X × Λ) × (S × Bool)) ℂ) :
    (extN S (N := N) M)ᴴ = extN S Mᴴ := by
  ext i j
  simp only [extN, conjTranspose_apply]
  by_cases h : j.2.2 = i.2.2
  · simp [h]
  · simp [h, Ne.symm h]

theorem extN_mem_unitary {M : Matrix ((X × Λ) × (S × Bool)) ((X × Λ) × (S × Bool)) ℂ}
    (hM : M ∈ Matrix.unitaryGroup _ ℂ) : extN S (N := N) M ∈ Matrix.unitaryGroup _ ℂ := by
  let f : ((X × Λ) × ((S × Bool) × N)) ≃ (((X × Λ) × (S × Bool)) × N) :=
    { toFun := fun i => ((i.1, i.2.1), i.2.2), invFun := fun j => (j.1.1, (j.1.2, j.2)),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h : extN S (N := N) M = (M ⊗ₖ (1 : Matrix N N ℂ)).submatrix f f := by
    ext ⟨m, a, n⟩ ⟨m', a', n'⟩
    by_cases hn : n = n' <;> simp [extN, f, Matrix.one_apply, hn]
  rw [h]
  exact submatrix_mem_unitary (Matrix.kronecker_mem_unitary hM (one_mem _)) f

/-- The simulated multi-class oracle: the binary oracle on the binary register, then the permutation. -/
noncomputable def Usim (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) (Ub : Matrix ((S × Bool) × N) ((S × Bool) × N) ℂ) :
    Matrix ((X × Λ) × ((S × Bool) × N)) ((X × Λ) × ((S × Bool) × N)) ℂ :=
  extN S (P S f₀ f₁ a0 y0 hf) * ((1 : Matrix (X × Λ) (X × Λ) ℂ) ⊗ₖ Ub)

/-- Transport of run states. -/
def e : ((S × Bool) × N) × ((X × Λ) × W) ≃ ((X × Λ) × ((S × Bool) × N)) × W where
  toFun i := ((i.2.1, i.1), i.2.2)
  invFun j := (j.1.2, (j.1.1, j.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem transport {M : Matrix (((X × Λ) × ((S × Bool) × N)) × W) (((X × Λ) × ((S × Bool) × N)) × W) ℂ}
    (v : ((X × Λ) × ((S × Bool) × N)) × W → ℂ) :
    M.submatrix (e S) (e S) *ᵥ (v ∘ e S) = (M *ᵥ v) ∘ e S := by
  rw [submatrix_mulVec_equiv]
  congr 2

theorem fixed_conj (V : Matrix ((X × Λ) × W) ((X × Λ) × W) ℂ) :
    QCircuit.ext N ((1 : Matrix (S × Bool) (S × Bool) ℂ) ⊗ₖ V) =
      (QCircuit.ext ((S × Bool) × N) V).submatrix (e S) (e S) := by
  ext ⟨⟨a, n⟩, m, w⟩ ⟨⟨a', n'⟩, m', w'⟩
  by_cases ha : a = a' <;> by_cases hn : n = n' <;> simp [QCircuit.ext, e, Matrix.one_apply, ha, hn]

theorem call_conj (M : Matrix ((S × Bool) × N) ((S × Bool) × N) ℂ) (c : W → Bool) :
    lift M (c ∘ Prod.snd) = (lift ((1 : Matrix (X × Λ) (X × Λ) ℂ) ⊗ₖ M) c).submatrix (e S) (e S) := by
  ext ⟨⟨a, n⟩, m, w⟩ ⟨⟨a', n'⟩, m', w'⟩
  by_cases hm : m = m' <;> by_cases hw : w = w' <;> by_cases hc : c w <;>
    simp [lift, e, Matrix.one_apply, hm, hw, hc, Prod.ext_iff] <;> tauto

theorem perm_conj (M : Matrix ((X × Λ) × (S × Bool)) ((X × Λ) × (S × Bool)) ℂ) (c : W → Bool) :
    QCircuit.ext N (ctrlB S c M) = (lift (extN S (N := N) M) c).submatrix (e S) (e S) := by
  ext ⟨⟨a, n⟩, m, w⟩ ⟨⟨a', n'⟩, m', w'⟩
  by_cases hn : n = n' <;> by_cases hw : w = w' <;> by_cases hc : c w <;>
    simp [QCircuit.ext, ctrlB, lift, extN, e, e0, Matrix.one_apply, hn, hw, hc, Prod.ext_iff] <;> tauto

theorem step_sim (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) (Ub : Matrix ((S × Bool) × N) ((S × Bool) × N) ℂ)
    (s : Step (X × Λ) W) (v : ((X × Λ) × ((S × Bool) × N)) × W → ℂ) :
    evolve Ub (translate S f₀ f₁ a0 y0 hf s) (v ∘ e S) = (stepMat (Usim S f₀ f₁ a0 y0 hf Ub) s *ᵥ v) ∘ e S := by
  rcases s with V | ⟨_ | _, c⟩
  · simp only [translate, evolve, stepMat]
    rw [fixed_conj, transport]
  · simp only [translate, evolve, stepMat]
    rw [call_conj S Ub c, transport, perm_conj, transport, Usim, lift_mul, ← Matrix.mulVec_mulVec]
  · simp only [translate, evolve, stepMat]
    rw [perm_conj, transport, call_conj S Ubᴴ c, transport, Usim, Matrix.conjTranspose_mul, lift_mul,
      ← Matrix.mulVec_mulVec, extN_conjTranspose, Matrix.conjTranspose_kronecker, conjTranspose_one]

theorem run_sim (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) (Ub : Matrix ((S × Bool) × N) ((S × Bool) × N) ℂ)
    (l : List (Step (X × Λ) W)) (v : ((X × Λ) × ((S × Bool) × N)) × W → ℂ) :
    evolve Ub (l.flatMap (translate S f₀ f₁ a0 y0 hf)) (v ∘ e S) =
      (evolve (Usim S f₀ f₁ a0 y0 hf Ub) l v) ∘ e S := by
  induction l generalizing v with
  | nil => rfl
  | cons s l ih => rw [List.flatMap_cons, evolve_append, step_sim, ih]; rfl

/-! ### The simulated oracle is admissible -/

/-- The pushed-forward distribution on `X`. -/
noncomputable def push (Db : S → ℝ) (x : X) : ℝ := if h : x ∈ S then Db ⟨x, h⟩ else 0

theorem sum_push (F : X → ℝ) (hF : ∀ x, x ∉ S → F x = 0) : ∑ x, F x = ∑ y : S, F y := by
  rw [Finset.sum_coe_sort S F]
  exact (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hF x hx).symm

theorem push_isDist {Db : S → ℝ} (h : IsDist Db) : IsDist (push S Db) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold push; split_ifs <;> simp [h.1]
  · rw [sum_push S _ fun x hx => by simp [push, hx]]
    simpa [push] using h.2

/-- The amplitude identity behind admissibility of the simulated oracle. -/
theorem key (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) (Db : S → ℝ) (b : S → Bool) (cb : X → Λ)
    (hcb : ∀ y : S, cb y = fb f₀ f₁ (b y) y) (m : X × Λ) (a : S × Bool) :
    (if ((σ S f₀ f₁ a0 y0 hf).symm (m, a)).1 = a0 then stateOf Db b ((σ S f₀ f₁ a0 y0 hf).symm (m, a)).2
      else 0) = if a = (y0, false) then stateOf (push S Db) cb m else 0 := by
  set z := (σ S f₀ f₁ a0 y0 hf).symm (m, a) with hz
  have hmz : (m, a) = σ S f₀ f₁ a0 y0 hf z := by rw [hz, Equiv.apply_symm_apply]
  by_cases h1 : z.1 = a0
  · have hzs : z = gsrc S a0 z.2 := Prod.ext h1 rfl
    rw [hzs, σ_gsrc] at hmz
    rw [if_pos h1]
    generalize z.2 = q at hmz ⊢
    obtain ⟨y, β⟩ := q
    simp only [gtgt, Prod.mk.injEq] at hmz
    obtain ⟨rfl, rfl⟩ := hmz
    have hne := hf y.1 y.2
    cases β <;> cases hb : b y <;> simp [stateOf, push, hcb, fb, hb, hne, Ne.symm hne]
  · rw [if_neg h1]
    symm
    rw [ite_eq_right_iff]
    intro ha
    unfold stateOf push
    by_cases hc : m.2 = cb m.1
    · by_cases hS : m.1 ∈ S
      · exfalso
        have : (m, a) = gtgt S f₀ f₁ y0 (⟨m.1, hS⟩, b ⟨m.1, hS⟩) := by
          simp [gtgt, ha, Prod.ext_iff, hc, hcb ⟨m.1, hS⟩]
        rw [← σ_gsrc S f₀ f₁ a0 y0 hf] at this
        have hz' : z = gsrc S a0 (⟨m.1, hS⟩, b ⟨m.1, hS⟩) := by
          rw [hz, this, Equiv.symm_apply_apply]
        exact h1 (by rw [hz']; rfl)
      · simp [hc, hS]
    · simp [hc]

theorem Usim_admissible (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) (Db : S → ℝ) (b : S → Bool) (cb : X → Λ)
    (hcb : ∀ y : S, cb y = fb f₀ f₁ (b y) y) (n0 : N) (Ub : Matrix ((S × Bool) × N) ((S × Bool) × N) ℂ)
    (hUb : Admissible (y0, false) (stateOf Db b) n0 Ub) :
    Admissible a0 (stateOf (push S Db) cb) ((y0, false), n0) (Usim S f₀ f₁ a0 y0 hf Ub) := by
  refine ⟨mul_mem (extN_mem_unitary S (P_mem_unitary S f₀ f₁ a0 y0 hf))
    (Matrix.kronecker_mem_unitary (one_mem _) hUb.1), ?_⟩
  rintro m ⟨a, n⟩
  set z := (σ S f₀ f₁ a0 y0 hf).symm (m, a)
  rw [Usim, Matrix.mul_apply, Finset.sum_eq_single (z.1, (z.2, n))]
  · simp only [extN, P_apply, if_true, kroneckerMap_apply, Matrix.one_apply, hUb.2, z]
    have := key S f₀ f₁ a0 y0 hf Db b cb hcb m a
    by_cases hn : n = n0
    · by_cases ha : a = (y0, false)
      · simp_all
      · simp_all
    · simp [hn]
  · rintro ⟨m', a', n'⟩ _ hj
    simp only [extN, P_apply]
    split_ifs with h1 h2 <;> simp_all [z, Prod.ext_iff]
  · simp

/-! ### The reduction -/

theorem binLearner_learns (hf : ∀ x ∈ S, f₀ x ≠ f₁ x) {C : Set (X → Λ)} (hC : NShatters C S f₀ f₁)
    (L : Learner (X × Λ) W (X → Λ)) {ε δ : ℝ} (hL : Learns L a0 C ε δ) :
    Learns (binLearner S f₀ f₁ a0 y0 hf L) (y0, false) Set.univ ε δ := by
  classical
  intro b _ Db hDb N _ _ n0 Ub hUb
  obtain ⟨cb, hcbC, hcb'⟩ := hC.2 (fun x => if h : x ∈ S then b ⟨x, h⟩ else false)
  have hcb : ∀ y : S, cb y = fb f₀ f₁ (b y) y := fun y => by
    rw [hcb' y y.2, dif_pos y.2]; simp [fb]
  have hsucc := hL cb hcbC (push S Db) (push_isDist S hDb) ((S × Bool) × N) ((y0, false), n0) _
    (Usim_admissible S f₀ f₁ a0 y0 hf Db b cb hcb n0 Ub hUb)
  have hinit : (Pi.single (((y0, false), n0), (a0, L.w0)) 1 : ((S × Bool) × N) × ((X × Λ) × W) → ℂ) =
      (Pi.single ((a0, ((y0, false), n0)), L.w0) 1) ∘ e S := by
    funext i
    simp only [Function.comp_apply, Pi.single_apply]
    congr 1
    exact propext ⟨fun h => by rw [h]; rfl, fun h => (e S).injective (by rw [h]; rfl)⟩
  unfold succ at hsucc ⊢
  rw [← prob_comp_equiv _ (e S), ← run_sim, ← hinit] at hsucc
  refine hsucc.trans (prob_mono _ ?_)
  · rintro ⟨⟨a, n⟩, m, w⟩ hi
    simp only [Set.mem_preimage, Set.mem_setOf_eq, e, Equiv.coe_fn_mk] at hi ⊢
    refine le_trans ?_ hi
    unfold err
    rw [sum_push S _ fun x hx => by simp [push, hx]]
    refine Finset.sum_le_sum fun y _ => ?_
    have hy : push S Db y = Db y := by simp [push, y.2]
    rw [hy]
    simp only [binLearner]
    by_cases h1 : decide (L.out (m, w) y = f₁ y) = b y
    · simp only [ne_eq, h1, not_true_eq_false, if_false]
      split_ifs <;> simp [hDb.1 y]
    · have hne := hf y.1 y.2
      have this : L.out (m, w) y ≠ cb y := by
        rw [hcb]
        cases hb : b y
        · have h' : L.out (m, w) ↑y = f₁ ↑y := by simpa [hb] using h1
          simpa [fb, h'] using Ne.symm hne
        · have h' : L.out (m, w) ↑y ≠ f₁ ↑y := by simpa [hb] using h1
          simpa [fb] using h'
      simp [h1, this]

/-- **Theorem 6.** If `C` Natarajan-shatters `S` with `|S| ≥ 2`, every realizable `(ε, δ)`-learner for `C` with
`ε ≤ ε₀` and `δ ≤ δ₀` makes at least `κ (|S| - 1)/√ε` calls, given the binary lower bound of [1]. -/
theorem multiclass_lower_bound {κ ε₀ δ₀ : ℝ} (hLB : CubeLowerBound κ ε₀ δ₀) {C : Set (X → Λ)}
    (hC : NShatters C S f₀ f₁) (h2 : 2 ≤ S.card) (L : Learner (X × Λ) W (X → Λ)) {ε δ : ℝ}
    (hε : 0 < ε) (hε₀ : ε ≤ ε₀) (hδ : 0 ≤ δ) (hδ₀ : δ ≤ δ₀) (hL : Learns L a0 C ε δ) :
    κ * ((S.card : ℝ) - 1) / Real.sqrt ε ≤ calls L.steps := by
  obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have h := hLB S ((X × Λ) × W) (⟨x, hx⟩, false) (binLearner S f₀ f₁ a0 ⟨x, hx⟩ hC.1 L) ε δ hε hε₀ hδ hδ₀
    (by simpa using h2) (binLearner_learns S f₀ f₁ a0 ⟨x, hx⟩ hC.1 hC L hL)
  simpa [binLearner, calls_translate] using h

end Reduction

end WhiteboxLB
