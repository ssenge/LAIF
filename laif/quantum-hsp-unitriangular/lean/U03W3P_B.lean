import Mathlib
import UnitriHSPMain
import Targets.QModel
import U03W3P_A

/-!
# Control ladders

Qubit layout on `2 * w + 1` qubits: data qubits `0 .. w-1`, ladder qubits `w .. 2w`.
The ladder qubit `w` holds the constant one. A block computes, with Toffoli gates, whether the
first `k` data qubits spell a prescribed prefix, rotates a data qubit under that control and uncomputes.
-/

namespace Targets
open scoped Classical

variable (w : ℕ)

/-- Qubit number `j` (reduced modulo the number of qubits). -/
def dq (j : ℕ) : Fin (2 * w + 1) := ⟨j % (2 * w + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem dq_val {j : ℕ} (h : j < 2 * w + 1) : (dq w j).val = j := Nat.mod_eq_of_lt h

theorem dq_ne {j j' : ℕ} (h : j < 2 * w + 1) (h' : j' < 2 * w + 1) (hne : j ≠ j') :
    dq w j ≠ dq w j' := by
  intro e
  have := congrArg Fin.val e
  rw [dq_val w h, dq_val w h'] at this
  exact hne this

theorem dq_inj {j j' : ℕ} (h : j < 2 * w + 1) (h' : j' < 2 * w + 1) (e : dq w j = dq w j') :
    j = j' := by
  by_contra hne
  exact dq_ne w h h' hne e

/-- Instructions flipping qubit `j` when the literal `v` is false. -/
def xs (j : ℕ) (v : Bool) : List (Instr (2 * w + 1) 0 0) :=
  if v then [] else [Instr.x (dq w j)]

/-- One ladder step: the ladder qubit `i + 1` receives the conjunction of the ladder qubit `i`
with the equality of data qubit `i` and the literal. -/
def step (v : Bits w) (i : ℕ) : List (Instr (2 * w + 1) 0 0) :=
  xs w i (getBit v i) ++ [Instr.ccx (dq w (w + i)) (dq w i) (dq w (w + i + 1))] ++ xs w i (getBit v i)

/-- The ladder over the first `k` data qubits. -/
def ladder (v : Bits w) : ℕ → List (Instr (2 * w + 1) 0 0)
  | 0 => []
  | k + 1 => ladder v k ++ step w v k

/-- Controlled rotation of data qubit `k`, controlled by the prefix `v` on the data qubits below. -/
def blk (v : Bits w) (k : ℕ) (θ : ℝ) : List (Instr (2 * w + 1) 0 0) :=
  ladder w v k ++ Instr.cry (dq w (w + k)) (dq w k) θ :: (ladder w v k).reverse

/-- The ladder qubits hold the constant one and zeros. -/
def Zc (b : Bits (2 * w + 1)) : Prop := ∀ i, i ≤ w → b (dq w (w + i)) = decide (i = 0)

theorem step_reverse (v : Bits w) (i : ℕ) : (step w v i).reverse = step w v i := by
  unfold step xs
  split <;> simp

theorem permAct_step (v : Bits w) {i : ℕ} (hi : i < w) (b : Bits (2 * w + 1)) :
    permAct (step w v i) b = Function.update b (dq w (w + i + 1))
      (xor (b (dq w (w + i + 1))) (b (dq w (w + i)) && (b (dq w i) == getBit v i))) := by
  have h1 : dq w (w + i + 1) ≠ dq w (w + i) := dq_ne w (by omega) (by omega) (by omega)
  have h2 : dq w (w + i + 1) ≠ dq w i := dq_ne w (by omega) (by omega) (by omega)
  have h3 : dq w (w + i) ≠ dq w i := dq_ne w (by omega) (by omega) (by omega)
  unfold step xs
  cases hg : getBit v i <;> simp [permAct, Instr.permP]
  all_goals (funext q; simp only [Function.update_apply]; split_ifs <;> simp_all)

theorem step_gates (v : Bits w) {i K : ℕ} (hi : i < K) (hK : K < w) :
    ∀ g ∈ step w v i, g.IsPermP ∧ g.WF ∧ g.AvoidP (dq w K) := by
  intro g hg
  have e1 : dq w i ≠ dq w K := dq_ne w (by omega) (by omega) (by omega)
  have e2 : dq w (w + i) ≠ dq w K := dq_ne w (by omega) (by omega) (by omega)
  have e3 : dq w (w + i + 1) ≠ dq w K := dq_ne w (by omega) (by omega) (by omega)
  have h1 : dq w (w + i) ≠ dq w i := dq_ne w (by omega) (by omega) (by omega)
  have h2 : dq w (w + i) ≠ dq w (w + i + 1) := dq_ne w (by omega) (by omega) (by omega)
  have h3 : dq w i ≠ dq w (w + i + 1) := dq_ne w (by omega) (by omega) (by omega)
  have key : g = Instr.x (dq w i) ∨ g = Instr.ccx (dq w (w + i)) (dq w i) (dq w (w + i + 1)) := by
    unfold step xs at hg
    cases getBit v i <;> simp at hg <;> tauto
  rcases key with rfl | rfl
  · simp [Instr.IsPermP, Instr.WF, Instr.AvoidP, e1]
  · simp [Instr.IsPermP, Instr.WF, Instr.AvoidP, e2, e1, e3, h1, h2, h3]

theorem ladder_gates (v : Bits w) {K : ℕ} (hK : K < w) :
    ∀ k, k ≤ K → ∀ g ∈ ladder w v k, g.IsPermP ∧ g.WF ∧ g.AvoidP (dq w K)
  | 0, _ => by simp [ladder]
  | k + 1, hk => by
    intro g hg
    simp only [ladder, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ladder_gates v hK k (by omega) g hg
    · exact step_gates w v (by omega) hK g hg

theorem ladder_reverse_succ (v : Bits w) (k : ℕ) :
    (ladder w v (k + 1)).reverse = step w v k ++ (ladder w v k).reverse := by
  simp [ladder, List.reverse_append, step_reverse]

/-- Value of the ladder qubits and the data qubits after the ladder is run on a state with zero ladder. -/
theorem ladder_fwd (v : Bits w) (b : Bits (2 * w + 1)) (hb : Zc w b) :
    ∀ k, k ≤ w →
      (∀ j, j < w → permAct (ladder w v k).reverse b (dq w j) = b (dq w j)) ∧
      (∀ i, i ≤ w → permAct (ladder w v k).reverse b (dq w (w + i)) =
        if i ≤ k then decide (∀ j, j < i → b (dq w j) = getBit v j) else b (dq w (w + i)))
  | 0, _ => by
    refine ⟨fun j _ => rfl, fun i hi => ?_⟩
    by_cases h : i ≤ 0
    · have : i = 0 := by omega
      subst this
      have h0 := hb 0 (Nat.zero_le _)
      simp at h0
      simp [ladder, permAct, h0]
    · simp [ladder, permAct, h]
  | k + 1, hk => by
    obtain ⟨ih1, ih2⟩ := ladder_fwd v b hb k (by omega)
    rw [ladder_reverse_succ]
    have hs : ∀ c : Bits (2 * w + 1), permAct (step w v k ++ (ladder w v k).reverse) c =
        permAct (step w v k) (permAct (ladder w v k).reverse c) := by
      intro c; simp [permAct, List.foldr_append]
    simp only [hs, permAct_step w v (show k < w by omega)]
    have hz : b (dq w (w + (k + 1))) = false := by
      have := hb (k + 1) hk
      simpa using this
    have e1 : permAct (ladder w v k).reverse b (dq w (w + k + 1)) = false := by
      have := ih2 (k + 1) hk
      rw [show w + k + 1 = w + (k + 1) by omega, this]
      simp [hz]
    have e2 := ih2 k (by omega)
    have e3 := ih1 k (by omega)
    simp only [le_refl, ite_true] at e2
    constructor
    · intro j hj
      have : dq w j ≠ dq w (w + k + 1) := dq_ne w (by omega) (by omega) (by omega)
      rw [Function.update_of_ne this, ih1 j hj]
    · intro i hi
      by_cases hik : i = k + 1
      · subst hik
        rw [show w + (k + 1) = w + k + 1 by omega, Function.update_self, e1, e2, e3]
        simp only [le_refl, ite_true]
        have : (∀ j, j < k + 1 → b (dq w j) = getBit v j) ↔
            ((∀ j, j < k → b (dq w j) = getBit v j) ∧ b (dq w k) = getBit v k) := by
          constructor
          · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
          · rintro ⟨h1, h2⟩ j hj
            by_cases hjk : j = k
            · subst hjk; exact h2
            · exact h1 j (by omega)
        rw [show decide (∀ j, j < k + 1 → b (dq w j) = getBit v j) =
          (decide (∀ j, j < k → b (dq w j) = getBit v j) && decide (b (dq w k) = getBit v k)) from by
            rw [← Bool.decide_and]; exact decide_eq_decide.mpr this]
        cases decide (∀ j, j < k → b (dq w j) = getBit v j) <;>
          by_cases hB : b (dq w k) = getBit v k <;> simp [hB]
      · have : dq w (w + i) ≠ dq w (w + k + 1) := dq_ne w (by omega) (by omega) (by omega)
        rw [Function.update_of_ne this, ih2 i hi]
        by_cases h1 : i ≤ k
        · simp [h1, show i ≤ k + 1 by omega]
        · have : ¬ i ≤ k + 1 := by omega
          simp [h1, this]

theorem Zc_update {k : ℕ} (hk : k < w) (b : Bits (2 * w + 1)) (c : Bool) :
    Zc w (Function.update b (dq w k) c) ↔ Zc w b := by
  unfold Zc
  refine forall_congr' fun i => ?_
  refine imp_congr_right fun hi => ?_
  have : dq w (w + i) ≠ dq w k := dq_ne w (by omega) (by omega) (by omega)
  rw [Function.update_of_ne this]

/-- The first `k` data qubits spell the prefix `v`. -/
def Mt (k : ℕ) (v : Bits w) (b : Bits (2 * w + 1)) : Prop :=
  ∀ j, j < k → b (dq w j) = getBit v j

theorem blk_run (O : Bits 0 → Bits 0) (v : Bits w) {k : ℕ} (hk : k < w) (θ : ℝ)
    (ψ : Bits (2 * w + 1) → ℂ) (hψ : ∀ b, ¬ Zc w b → ψ b = 0) :
    run O (blk w v k θ) ψ = fun b =>
      if Zc w b ∧ Mt w k v b then rot (dq w k) θ ψ b else ψ b := by
  unfold blk
  have hL := ladder_gates w v hk k le_rfl
  have hM : ∀ g ∈ (ladder w v k).reverse, g.IsPermP ∧ g.AvoidP (dq w k) := by
    intro g hg
    have := hL g (List.mem_reverse.mp hg)
    exact ⟨this.1, this.2.2⟩
  rw [block_run O θ (fun g hg => ⟨(hL g hg).1, (hL g hg).2.2⟩) hM
    (fun b => by
      rw [← permAct_append]
      exact permAct_append_reverse _ (fun g hg => ⟨(hL g hg).1, (hL g hg).2.1⟩) b)]
  funext b
  by_cases hz : Zc w b
  · obtain ⟨_, h2⟩ := ladder_fwd w v b hz k hk.le
    rw [h2 k hk.le]
    simp [hz, Mt]
  · have h0 : ψ b = 0 := hψ b hz
    have h1 : rot (dq w k) θ ψ b = 0 := by
      have a1 : ψ (Function.update b (dq w k) false) = 0 :=
        hψ _ (fun h => hz ((Zc_update w hk b false).mp h))
      have a2 : ψ (Function.update b (dq w k) true) = 0 :=
        hψ _ (fun h => hz ((Zc_update w hk b true).mp h))
      unfold rot
      split_ifs <;> simp [a1, a2]
    simp [hz, h0, h1]

end Targets
