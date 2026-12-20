import Mathlib
import U03M3_Comp
import U03M3_Eq
import U03M3_Math

/-!
# Register programs

A register file is a vector of `W` registers of `wid p` bits. A step multiplies two registers modulo `p` into a third.
Programs of such steps, followed by equality tests combined by conjunction and negation, are computed by classical
circuits of size linear in a given bound `B` for one modular multiplication.
-/

namespace U03M3
open Targets
open scoped Classical

/-- `F` is computed with at most `K * B` qubits and at most `K * B` gates. -/
def LC (B K : ℕ) {ι κ : Type*} [Fintype ι] [Fintype κ] (F : (ι → Bool) → (κ → Bool)) : Prop :=
  Cap F (K * B) (K * B)

section Closure
variable {B : ℕ} {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

theorem LC.mono {K : ℕ} {F : (ι → Bool) → (κ → Bool)} (h : LC B K F) (K' : ℕ) (hK : K ≤ K') : LC B K' F :=
  Cap.mono h (Nat.mul_le_mul_right _ hK) (Nat.mul_le_mul_right _ hK)

theorem LC.congr {K : ℕ} {F G : (ι → Bool) → (κ → Bool)} (h : LC B K F) (hFG : F = G) : LC B K G :=
  hFG ▸ h

theorem LC.comp {K1 K2 : ℕ} {F : (ι → Bool) → (κ → Bool)} {G : (κ → Bool) → (μ → Bool)} (hF : LC B K1 F)
    (hG : LC B K2 G) (M : ℕ) (h : Fintype.card ι + Fintype.card κ + Fintype.card μ ≤ M * B) :
    LC B (M + 2 * K1 + K2) (G ∘ F) :=
  (Cap.comp hF hG).mono (by unfold LC at *; nlinarith) (by nlinarith)

theorem LC.pair {K1 K2 : ℕ} {F : (ι → Bool) → (κ → Bool)} {G : (ι → Bool) → (μ → Bool)} (hF : LC B K1 F)
    (hG : LC B K2 G) (M : ℕ) (h : Fintype.card ι + Fintype.card κ + Fintype.card μ ≤ M * B) :
    LC B (M + K1 + K2) (fun v => Sum.elim (F v) (G v)) :=
  (Cap.pair hF hG).mono (by nlinarith) (by nlinarith)

theorem LC.wire (φ : κ → ι) (M : ℕ) (h : Fintype.card ι + Fintype.card κ ≤ M * B) :
    LC B (2 * M) (fun v => v ∘ φ) :=
  (Cap.wire φ).mono (by nlinarith) (by nlinarith)

theorem LC.wireN (φ : κ → ι) (s : κ → Bool) (M : ℕ) (h : Fintype.card ι + Fintype.card κ ≤ M * B) :
    LC B (2 * M) (fun v k => xor (v (φ k)) (s k)) :=
  (Cap.wireN φ s).mono (by nlinarith) (by nlinarith)

theorem LC.const (c : κ → Bool) (M : ℕ) (h : Fintype.card ι + Fintype.card κ ≤ M * B) :
    LC B M (fun (_ : ι → Bool) => c) :=
  (Cap.const c).mono (by nlinarith) (by nlinarith)

theorem LC.pre {ι' : Type*} [Fintype ι'] (φ : ι → ι') {K1 : ℕ} {F : (ι → Bool) → (κ → Bool)} (hF : LC B K1 F)
    (M : ℕ) (h : Fintype.card ι' + Fintype.card ι + Fintype.card κ + (Fintype.card ι' + Fintype.card ι) ≤ M * B)
    (h2 : 4 * Fintype.card ι ≤ M * B) : LC B (M + K1) (fun v : ι' → Bool => F (v ∘ φ)) :=
  (Cap.pre φ hF).mono (by nlinarith) (by nlinarith)

end Closure

/-! ### Register files -/

/-- A register file: `W` registers of `ℓ` bits. -/
abbrev Ctx (W ℓ : ℕ) := Fin W × Fin ℓ → Bool

/-- The `a`-th register. -/
def reg {W ℓ : ℕ} (v : Ctx W ℓ) (a : Fin W) : Fin ℓ → Bool := fun k => v (a, k)

/-- Replace the register `t`. -/
def setReg {W ℓ : ℕ} (v : Ctx W ℓ) (t : Fin W) (x : Fin ℓ → Bool) : Ctx W ℓ :=
  fun uk => if uk.1 = t then x uk.2 else v uk

@[simp] theorem reg_setReg_self {W ℓ : ℕ} (v : Ctx W ℓ) (t : Fin W) (x : Fin ℓ → Bool) :
    reg (setReg v t x) t = x := by
  funext k; simp [reg, setReg]

@[simp] theorem reg_setReg_ne {W ℓ : ℕ} (v : Ctx W ℓ) {t a : Fin W} (h : t ≠ a) (x : Fin ℓ → Bool) :
    reg (setReg v t x) a = reg v a := by
  funext k; simp [reg, setReg, h.symm]

section Machine
variable (p : ℕ) [Fact p.Prime] (W : ℕ)

/-- The modular multiplication as a function of two registers. -/
def mulFn : ((Fin (wid p) ⊕ Fin (wid p)) → Bool) → (Fin (wid p) → Bool) :=
  fun v => mulC p (v ∘ Sum.inl) (v ∘ Sum.inr)

/-- One step: register `s.1` receives the product of registers `s.2.1` and `s.2.2`. -/
def stepF (s : Fin W × Fin W × Fin W) (v : Ctx W (wid p)) : Ctx W (wid p) :=
  setReg v s.1 (mulC p (reg v s.2.1) (reg v s.2.2))

/-- Run a program. -/
def runF : List (Fin W × Fin W × Fin W) → Ctx W (wid p) → Ctx W (wid p)
  | [], v => v
  | s :: prog, v => runF prog (stepF p W s v)

variable {p W}

theorem card_ctx (B : ℕ) (hℓ : wid p ≤ B) : Fintype.card (Fin W × Fin (wid p)) ≤ W * B := by
  simp only [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul_left W hℓ

/-- Size constant of one step. -/
def stepK (W K : ℕ) : ℕ := 2 * W + (2 * W + 8 + K + (W + 2)) * (W + 1)

theorem LC.step {B K : ℕ} (hM : LC B K (mulFn p)) (hℓ : wid p ≤ B) (s : Fin W × Fin W × Fin W) :
    LC B (stepK W K) (stepF p W s) := by
  have hW : W * wid p ≤ W * B := Nat.mul_le_mul_left W hℓ
  have hM' : Cap (mulFn p) (K * B) (K * B) := hM
  have hmul : Cap (fun v : Ctx W (wid p) => mulC p (reg v s.2.1) (reg v s.2.2)) ((2 * W + 8 + K) * B)
      ((2 * W + 8 + K) * B) := by
    refine ((Cap.pre (Sum.elim (fun k => (s.2.1, k)) (fun k => (s.2.2, k))) hM').mono ?_ ?_).congr ?_
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; nlinarith
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; nlinarith
    · funext v; rfl
  have hcopy : ∀ u : Fin W, Cap (fun v : Ctx W (wid p) => v ∘ (fun k : Fin (wid p) => (u, k)))
      ((W + 2) * B) ((W + 2) * B) := fun u =>
    (Cap.wire (fun k : Fin (wid p) => (u, k))).mono
      (by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith)
      (by simp only [Fintype.card_fin]; nlinarith)
  have hF : ∀ u : Fin W, Cap (fun (v : Ctx W (wid p)) (k : Fin (wid p)) =>
      if u = s.1 then mulC p (reg v s.2.1) (reg v s.2.2) k else v (u, k)) ((2 * W + 8 + K + (W + 2)) * B)
      ((2 * W + 8 + K + (W + 2)) * B) := by
    intro u
    by_cases hu : u = s.1
    · exact (hmul.mono (by nlinarith) (by nlinarith)).congr (by funext v k; simp [hu])
    · exact ((hcopy u).mono (by nlinarith) (by nlinarith)).congr (by funext v k; simp [hu])
  have := Cap.par hF
  refine (this.congr ?_).mono ?_ ?_
  · funext v x; simp [stepF, setReg]
  · simp only [Fintype.card_prod, Fintype.card_fin, stepK]
    nlinarith [Nat.zero_le (W * W * B), Nat.zero_le (W * K * B), Nat.zero_le (W * B), Nat.zero_le (K * B), hW]
  · simp only [Fintype.card_fin, stepK]
    nlinarith [Nat.zero_le (W * W * B), Nat.zero_le (W * K * B), Nat.zero_le (W * B), Nat.zero_le (K * B), hW]

/-- Size constant of a program of length `m`. -/
def runK (W K : ℕ) : ℕ → ℕ
  | 0 => 2 * W
  | m + 1 => 3 * W + 2 * stepK W K + runK W K m

theorem LC.run {B K : ℕ} (hM : LC B K (mulFn p)) (hℓ : wid p ≤ B) (prog : List (Fin W × Fin W × Fin W)) :
    LC B (runK W K prog.length) (runF p W prog) := by
  induction prog with
  | nil =>
    refine ((Cap.wire (ι := Fin W × Fin (wid p)) id).mono ?_ ?_).congr ?_
    · have := card_ctx (W := W) B hℓ; simp only [Fintype.card_prod, Fintype.card_fin, List.length_nil, runK] at this ⊢; nlinarith
    · have := card_ctx (W := W) B hℓ; simp only [Fintype.card_prod, Fintype.card_fin, List.length_nil, runK] at this ⊢; nlinarith
    · funext v; rfl
  | cons s prog ih =>
    have := LC.comp (LC.step hM hℓ s) ih (3 * W) (by
      have := card_ctx (W := W) B hℓ; nlinarith)
    exact (show runF p W (s :: prog) = runF p W prog ∘ stepF p W s from rfl) ▸ this

end Machine

/-- Initial register file: each register copies bits of the input or holds a constant. -/
def initF {ι : Type*} (W ℓ : ℕ) (src : Fin W → (Fin ℓ → ι) ⊕ (Fin ℓ → Bool)) (v : ι → Bool) : Ctx W ℓ :=
  fun uk => match src uk.1 with
    | .inl φ => v (φ uk.2)
    | .inr c => c uk.2

/-- Size constant of the initial register file. -/
def initK (M W : ℕ) : ℕ := M + W + (M + 2) + (M + 2) * W

theorem LC.init {B ℓ W : ℕ} {ι : Type*} [Fintype ι] (M : ℕ) (hι : Fintype.card ι ≤ M * B) (hℓ : ℓ ≤ B)
    (src : Fin W → (Fin ℓ → ι) ⊕ (Fin ℓ → Bool)) : LC B (initK M W) (initF W ℓ src) := by
  have hF : ∀ u : Fin W, Cap (fun (v : ι → Bool) (k : Fin ℓ) => match src u with
      | .inl φ => v (φ k)
      | .inr c => c k) ((M + 2) * B) ((M + 2) * B) := by
    intro u
    rcases h : src u with φ | c
    · exact ((Cap.wire φ).mono (by simp only [Fintype.card_fin]; nlinarith)
        (by simp only [Fintype.card_fin]; nlinarith)).congr (by funext v k; simp [Function.comp])
    · exact ((Cap.const (ι := ι) c).mono (by simp only [Fintype.card_fin]; nlinarith)
        (by simp only [Fintype.card_fin]; nlinarith)).congr (by funext v k; simp)
  have := Cap.par hF
  refine (this.congr ?_).mono ?_ ?_
  · funext v x; simp only [initF]; rcases hx : src x.1 with φ | c <;> simp [hx]
  · simp only [Fintype.card_fin, initK]
    nlinarith [Nat.zero_le (W * B), Nat.zero_le (M * W * B), Nat.mul_le_mul_left W hℓ]
  · simp only [Fintype.card_fin, initK]
    nlinarith [Nat.zero_le (W * B), Nat.zero_le (M * W * B), Nat.mul_le_mul_left W hℓ]

/-! ### Formulas on equality tests -/

/-- Conjunctions and negations of equality tests between registers. -/
inductive Fm (W : ℕ)
  | eqa (a b : Fin W)
  | neg (f : Fm W)
  | and (f g : Fm W)

/-- Value of a formula on a register file. -/
def Fm.eval {W ℓ : ℕ} : Fm W → Ctx W ℓ → Bool
  | .eqa a b, v => decide (reg v a = reg v b)
  | .neg f, v => !f.eval v
  | .and f g, v => f.eval v && g.eval v

/-- Size constant of a formula. -/
def fmK (W : ℕ) : Fm W → ℕ
  | .eqa _ _ => 2 * W + 8 + 8
  | .neg f => (W + 2) + 2 * fmK W f + 4
  | .and f g => (W + 3) + 2 * ((W + 2) + fmK W f + fmK W g) + 3

theorem LC.fm {B W ℓ : ℕ} (hB : 1 ≤ B) (hℓ : ℓ ≤ B) (f : Fm W) :
    LC B (fmK W f) (fun (v : Ctx W ℓ) (_ : Unit) => f.eval v) := by
  have hE : LC B 8 (eqF ℓ) := (Cap.eq ℓ).mono (by nlinarith) (by nlinarith)
  have hA : LC B 3 (fun (v : Unit ⊕ Unit → Bool) (_ : Unit) => v (Sum.inl ()) && v (Sum.inr ())) :=
    Cap.and2.mono (by nlinarith) (by nlinarith)
  have hN : LC B 4 (fun (v : Unit → Bool) (u : Unit) => xor (v (id u)) true) :=
    LC.wireN id (fun _ => true) 2 (by simp; nlinarith)
  have hW : Fintype.card (Fin W × Fin ℓ) ≤ W * B := by
    simp only [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul_left W hℓ
  induction f with
  | eqa a b =>
    refine (LC.pre (Sum.elim (fun k => (a, k)) (fun k => (b, k))) hE (2 * W + 8) ?_ ?_).congr ?_
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      nlinarith [Nat.mul_le_mul_left W hℓ]
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      nlinarith [Nat.zero_le (W * B)]
    · funext v u; rfl
  | neg f ih =>
    refine (LC.comp ih hN (W + 2) ?_).congr ?_
    · simp only [Fintype.card_unit]; nlinarith
    · funext v u; simp [Fm.eval, Function.comp]
  | and f g ihf ihg =>
    refine (LC.comp (LC.pair ihf ihg (W + 2) ?_) hA (W + 3) ?_).congr ?_
    · simp only [Fintype.card_unit]; nlinarith
    · simp only [Fintype.card_unit, Fintype.card_sum]; nlinarith
    · funext v u; simp [Fm.eval, Function.comp]

end U03M3
