import Mathlib
import UnitriHSPMain
import Targets.QModel

/-!
# Permutation gates and controlled rotation blocks

Lemmas on circuits made of X, CNOT and Toffoli gates (they act on amplitude vectors by
precomposition with a bit map) and on the block "compute a control, rotate, uncompute".
-/

namespace Targets
open scoped Classical

section Perm
variable {n : ℕ}

/-- Bit map of the permutation instructions (identity on the others). -/
def Instr.permP : Instr n 0 0 → Bits n → Bits n
  | .x i, b => Function.update b i (!b i)
  | .cnot i j, b => Function.update b j (xor (b j) (b i))
  | .ccx i j k, b => Function.update b k (xor (b k) (b i && b j))
  | _, b => b

/-- Instructions acting as bit maps. -/
def Instr.IsPermP : Instr n 0 0 → Prop
  | .x _ => True
  | .cnot _ _ => True
  | .ccx _ _ _ => True
  | _ => False

/-- The instruction does not touch the qubit `t`. -/
def Instr.AvoidP (t : Fin n) : Instr n 0 0 → Prop
  | .x i => i ≠ t
  | .cnot i j => i ≠ t ∧ j ≠ t
  | .ccx i j k => i ≠ t ∧ j ≠ t ∧ k ≠ t
  | _ => True

theorem apply_perm (O : Bits 0 → Bits 0) {g : Instr n 0 0} (hg : g.IsPermP) (ψ : Bits n → ℂ) :
    g.apply O ψ = fun b => ψ (g.permP b) := by
  cases g <;> simp_all [Instr.IsPermP, Instr.apply, Instr.permP]

/-- Bit map of a list of permutation instructions. -/
def permAct (L : List (Instr n 0 0)) (b : Bits n) : Bits n := L.foldr (fun g acc => g.permP acc) b

theorem run_consP (O : Bits 0 → Bits 0) (g : Instr n 0 0) (L : List (Instr n 0 0)) (ψ : Bits n → ℂ) :
    run O (g :: L) ψ = run O L (g.apply O ψ) := rfl

theorem run_append (O : Bits 0 → Bits 0) (L M : List (Instr n 0 0)) (ψ : Bits n → ℂ) :
    run O (L ++ M) ψ = run O M (run O L ψ) := by
  simp [run, List.foldl_append]

theorem run_permP (O : Bits 0 → Bits 0) : ∀ (L : List (Instr n 0 0)), (∀ g ∈ L, g.IsPermP) →
    ∀ ψ : Bits n → ℂ, run O L ψ = fun b => ψ (permAct L b)
  | [], _, ψ => rfl
  | g :: L, h, ψ => by
      rw [run_consP, run_permP O L (fun g' hg => h g' (List.mem_cons_of_mem _ hg)),
        apply_perm O (h g (by simp))]
      rfl

theorem perm_update {g : Instr n 0 0} {t : Fin n} (hA : g.AvoidP t) (b : Bits n) (v : Bool) :
    g.permP (Function.update b t v) = Function.update (g.permP b) t v := by
  cases g <;> simp only [Instr.AvoidP, Instr.permP] at hA ⊢
  all_goals first | rfl | (funext q; simp only [Function.update_apply]; split_ifs <;> simp_all)

theorem perm_apply_t {g : Instr n 0 0} {t : Fin n} (hA : g.AvoidP t) (b : Bits n) :
    g.permP b t = b t := by
  cases g <;> simp only [Instr.AvoidP, Instr.permP] at hA ⊢
  all_goals first | rfl | (simp only [Function.update_apply]; split_ifs <;> simp_all)

theorem permAct_update {t : Fin n} : ∀ {L : List (Instr n 0 0)}, (∀ g ∈ L, g.AvoidP t) →
    ∀ (b : Bits n) (v : Bool), permAct L (Function.update b t v) = Function.update (permAct L b) t v
  | [], _, b, v => rfl
  | g :: L, h, b, v => by
      have h1 := permAct_update (fun g' hg => h g' (List.mem_cons_of_mem _ hg)) b v
      show g.permP (permAct L (Function.update b t v)) = Function.update (g.permP (permAct L b)) t v
      rw [h1, perm_update (h g (by simp))]

theorem permAct_t {t : Fin n} : ∀ {L : List (Instr n 0 0)}, (∀ g ∈ L, g.AvoidP t) →
    ∀ (b : Bits n), permAct L b t = b t
  | [], _, b => rfl
  | g :: L, h, b => by
      show g.permP (permAct L b) t = b t
      rw [perm_apply_t (h g (by simp)), permAct_t (fun g' hg => h g' (List.mem_cons_of_mem _ hg))]

theorem perm_perm {g : Instr n 0 0} (hp : g.IsPermP) (hw : g.WF) (b : Bits n) :
    g.permP (g.permP b) = b := by
  cases g <;> simp only [Instr.IsPermP, Instr.WF, Instr.permP] at hp hw ⊢
  · funext q; simp only [Function.update_apply]; split_ifs <;> simp_all
  · funext q; simp only [Function.update_apply]; split_ifs <;> simp_all
  · obtain ⟨h1, h2, h3⟩ := hw
    funext q; simp only [Function.update_apply]; split_ifs <;> simp_all
  all_goals first | exact hp.elim | skip

theorem permAct_append (L M : List (Instr n 0 0)) (b : Bits n) :
    permAct (L ++ M) b = permAct L (permAct M b) := by
  simp [permAct, List.foldr_append]

theorem permAct_append_reverse : ∀ (L : List (Instr n 0 0)), (∀ g ∈ L, g.IsPermP ∧ g.WF) →
    ∀ b : Bits n, permAct (L ++ L.reverse) b = b
  | [], _, b => rfl
  | g :: L, h, b => by
      have h' : ∀ g' ∈ L, g'.IsPermP ∧ g'.WF := fun g' hg => h g' (List.mem_cons_of_mem _ hg)
      have ih := permAct_append_reverse L h'
      have e : (g :: L) ++ (g :: L).reverse = g :: ((L ++ L.reverse) ++ [g]) := by simp
      rw [e]
      show g.permP (permAct ((L ++ L.reverse) ++ [g]) b) = b
      have e2 : permAct ((L ++ L.reverse) ++ [g]) b = permAct (L ++ L.reverse) (g.permP b) := by
        simp [permAct, List.foldr_append]
      rw [e2, ih (g.permP b)]
      exact perm_perm (h g (by simp)).1 (h g (by simp)).2 b

/-- The rotation applied by a rotation instruction on its target qubit. -/
noncomputable def rot (t : Fin n) (θ : ℝ) (ψ : Bits n → ℂ) : Bits n → ℂ := fun b =>
  if b t then (-(Real.sin θ : ℝ) : ℂ) * ψ (Function.update b t false) +
      (Real.cos θ : ℂ) * ψ (Function.update b t true)
  else (Real.cos θ : ℂ) * ψ (Function.update b t false) +
      (Real.sin θ : ℂ) * ψ (Function.update b t true)

theorem cry_apply (O : Bits 0 → Bits 0) (c t : Fin n) (θ : ℝ) (ψ : Bits n → ℂ) :
    (Instr.cry c t θ : Instr n 0 0).apply O ψ = fun b => if b c then rot t θ ψ b else ψ b := rfl

/-- A controlled rotation sandwiched between a bit map and its inverse. -/
theorem block_run (O : Bits 0 → Bits 0) {L M : List (Instr n 0 0)} {c t : Fin n} (θ : ℝ)
    (hL : ∀ g ∈ L, g.IsPermP ∧ g.AvoidP t) (hM : ∀ g ∈ M, g.IsPermP ∧ g.AvoidP t)
    (hLM : ∀ b, permAct L (permAct M b) = b) (ψ : Bits n → ℂ) :
    run O (L ++ Instr.cry c t θ :: M) ψ = fun b => if permAct M b c then rot t θ ψ b else ψ b := by
  rw [run_append, run_consP, run_permP O L (fun g hg => (hL g hg).1)]
  rw [run_permP O M (fun g hg => (hM g hg).1)]
  funext b
  rw [cry_apply]
  have key : ∀ v, ψ (permAct L (Function.update (permAct M b) t v)) = ψ (Function.update b t v) := by
    intro v
    rw [permAct_update (fun g hg => (hL g hg).2), hLM]
  have hbt : permAct M b t = b t := permAct_t (fun g hg => (hM g hg).2) b
  simp only [rot, key, hbt, hLM]

end Perm
end Targets
