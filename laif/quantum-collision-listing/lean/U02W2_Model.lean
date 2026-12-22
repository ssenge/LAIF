import U02C2_Model

/-!
# The standard quantum query model

A quantum query algorithm with `T` queries on a function `f : [N] → [M]` works on the basis
`(x, y, z) ∈ [N] × [M] × [W]` (input register, output register, workspace). It starts in a unit vector `init`,
applies the unitary `U_0`, then alternates the oracle `O_f : (x, y, z) ↦ (x, y + f x, z)` and the unitaries
`U_1, ..., U_T`, and decodes a final basis measurement into an output with a function `dec`.
-/

namespace U02W2

open Finset Matrix U02C2

/-! ### Generic evolution -/

section generic
variable {B : Type*} [Fintype B]

/-- State after `k` oracle calls: `s_0 = U_0 init`, `s_{k+1} = U_{k+1} (O s_k)`. -/
def run (O : Matrix B B ℂ) (U : ℕ → Matrix B B ℂ) (init : B → ℂ) : ℕ → (B → ℂ)
  | 0 => (U 0).mulVec init
  | k + 1 => (U (k + 1)).mulVec (O.mulVec (run O U init k))

theorem run_congr {O : Matrix B B ℂ} {U U' : ℕ → Matrix B B ℂ} {init : B → ℂ} :
    ∀ n, (∀ k ≤ n, U k = U' k) → run O U init n = run O U' init n
  | 0, h => by simp only [run]; rw [h 0 le_rfl]
  | n + 1, h => by
    simp only [run]
    rw [h (n + 1) le_rfl, run_congr n (fun k hk => h k (by omega))]

end generic

/-! ### The oracle -/

/-- Basis of the register space. -/
abbrev St (N M W : ℕ) := Fin N × Fin M × Fin W

/-- The oracle `O_f` as a matrix: column `(x, y, z)` is sent to row `(x, y + f x, z)`. -/
def oracleMat {N M : ℕ} (W : ℕ) (f : Fin N → Fin M) : Matrix (St N M W) (St N M W) ℂ :=
  Matrix.of fun b c => if b.1 = c.1 ∧ b.2.1 = c.2.1 + f c.1 ∧ b.2.2 = c.2.2 then 1 else 0

/-- The inverse basis map of the oracle: `(x, y, z) ↦ (x, y - f x, z)`. -/
def tau {N M W : ℕ} [NeZero M] (f : Fin N → Fin M) (b : St N M W) : St N M W :=
  (b.1, b.2.1 - f b.1, b.2.2)

section
variable {N M W : ℕ} [NeZero M] (f : Fin N → Fin M)

theorem oracleMat_apply (b c : St N M W) :
    oracleMat W f b c = if c = tau f b then 1 else 0 := by
  unfold oracleMat tau
  simp only [Matrix.of_apply]
  have : (b.1 = c.1 ∧ b.2.1 = c.2.1 + f c.1 ∧ b.2.2 = c.2.2) ↔ c = (b.1, b.2.1 - f b.1, b.2.2) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine Prod.ext h1.symm (Prod.ext ?_ h3.symm)
      show c.2.1 = b.2.1 - f b.1
      rw [h2, ← h1]; simp
    · intro h
      subst h
      refine ⟨rfl, ?_, rfl⟩
      simp
  simp only [this]

theorem tau_injective : Function.Injective (tau (W := W) f) := by
  intro b c h
  unfold tau at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine Prod.ext h1 (Prod.ext ?_ h3)
  rw [h1] at h2
  exact sub_left_inj.1 h2

theorem oracleMat_mulVec (v : St N M W → ℂ) (b : St N M W) :
    (oracleMat W f).mulVec v b = v (tau f b) := by
  simp [Matrix.mulVec, dotProduct, oracleMat_apply]

/-- The oracle is unitary. -/
theorem oracleMat_unitary : oracleMat W f ∈ Matrix.unitaryGroup (St N M W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b b'
  simp only [Matrix.mul_apply, Matrix.star_apply, oracleMat_apply, Matrix.one_apply]
  have key : ∀ c : St N M W, (if c = tau f b then (1 : ℂ) else 0) *
      star (if c = tau f b' then (1 : ℂ) else 0) = if c = tau f b ∧ c = tau f b' then 1 else 0 := by
    intro c
    by_cases h1 : c = tau f b <;> by_cases h2 : c = tau f b' <;> simp [h1, h2]
  simp only [key]
  by_cases hb : b = b'
  · subst hb; simp
  · have : ¬ tau f b = tau f b' := fun h => hb (tau_injective f h)
    simp [hb, this]

end

/-! ### The model -/

/-- The unitary at step `k`, extended by the identity beyond the last index. -/
def extU {N M W T : ℕ} (U : Fin (T + 1) → Matrix (St N M W) (St N M W) ℂ) :
    ℕ → Matrix (St N M W) (St N M W) ℂ :=
  fun k => if h : k < T + 1 then U ⟨k, h⟩ else 1

/-- Final state `U_T O_f U_{T-1} ... O_f U_0 init` after exactly `T` oracle calls. -/
def finalState {N M W T : ℕ} (init : St N M W → ℂ)
    (U : Fin (T + 1) → Matrix (St N M W) (St N M W) ℂ) (f : Fin N → Fin M) : St N M W → ℂ :=
  run (oracleMat W f) (extU U) init T

/-- The standard quantum query model: `law` is the output law of an algorithm that calls the oracle
`O_f` exactly `T` times, with register space `[N] × [M] × [W]`, unit initial vector `init`, unitaries
`U_0, ..., U_T`, and a decoding `dec` of the measured basis state into an output. -/
def QuantAdm : U02C2.AlgModel := fun N M T law =>
  ∃ (W : ℕ) (init : St N M W → ℂ) (U : Fin (T + 1) → Matrix (St N M W) (St N M W) ℂ)
    (dec : St N M W → U02C2.Out N),
    (∀ t, U t ∈ Matrix.unitaryGroup (St N M W) ℂ) ∧ (∑ b, ‖init b‖ ^ 2 = 1) ∧
    ∀ (f : Fin N → Fin M) (o : U02C2.Out N),
      law f o = ENNReal.ofReal (∑ b, if dec b = o then ‖finalState init U f b‖ ^ 2 else 0)

/-- With no queries the law does not depend on the oracle. -/
theorem quantAdm_zeroQuery : U02C2.ZeroQuery QuantAdm := by
  intro N M law hA f g
  obtain ⟨W, init, U, dec, -, -, hlaw⟩ := hA
  ext o
  rw [hlaw f o, hlaw g o]
  rfl

end U02W2
