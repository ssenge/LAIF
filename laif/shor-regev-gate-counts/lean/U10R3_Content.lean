import Mathlib
import U10R0_Iface

/-!
# Content of the circuit statement for multiplication

The notion `ComputesFn n mulFn C` is not trivial: a circuit without gates does not compute the
product of two one-bit numbers, and a machine without steps does not multiply.  The hypothesis
`Mult567` itself is not instantiated here: the cited multiplier is not constructed.
-/

namespace U10R3
open U10T1 U10R

/-- Input bits: bit `0` is `a`, bit `n` is `b`, all others are `false`. -/
def two (n : ℕ) (a b : Bool) : ℕ → Bool := fun k => if k = 0 then a else if k = n then b else false

lemma natOf_two_first (n : ℕ) (hn : 1 ≤ n) (a b : Bool) :
    natOf (two n a b) 0 n = if a then 1 else 0 := by
  unfold natOf
  rw [Finset.sum_eq_single 0]
  · simp [two]
  · intro k hk hk0
    have := Finset.mem_range.1 hk
    have h1 : two n a b k = false := by
      unfold two; rw [if_neg hk0, if_neg (by omega)]
    simp [h1]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma natOf_two_second (n : ℕ) (hn : 1 ≤ n) (a b : Bool) :
    natOf (two n a b) n n = if b then 1 else 0 := by
  unfold natOf
  rw [Finset.sum_eq_single 0]
  · simp [two, show n ≠ 0 by omega]
  · intro k hk hk0
    have := Finset.mem_range.1 hk
    have h1 : two n a b (n + k) = false := by
      unfold two; rw [if_neg (by omega), if_neg (by omega)]
    simp [h1]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma mulFn_two (n : ℕ) (hn : 1 ≤ n) (a b : Bool) : mulFn n (two n a b) 0 = (a && b) := by
  unfold mulFn
  rw [natOf_two_first n hn, natOf_two_second n hn]
  cases a <;> cases b <;> simp

/-- A circuit without gates does not multiply two one-bit numbers. -/
theorem no_zero_circuit (C : Circuit (2 * 1)) (hs : C.size = 0) (hw : C.WF) :
    ¬ ComputesFn 1 mulFn C := by
  rintro ⟨hlen, hev⟩
  have hg : C.gates = [] := List.length_eq_zero_iff.1 hs
  have hout : ∀ o ∈ C.outs, o < 2 := by
    intro o ho; have := hw.2 o ho; simpa [hg] using this
  obtain ⟨o, os, hos⟩ : ∃ o os, C.outs = o :: os := by
    cases h : C.outs with
    | nil => simp [h] at hlen
    | cons o os => exact ⟨o, os, rfl⟩
  have ho2 : o < 2 := hout o (by simp [hos])
  have key : ∀ a b : Bool, (two 1 a b) o = (a && b) := by
    intro a b
    have := congrArg List.head? (hev (two 1 a b))
    simp [Circuit.eval, hos, hg, wires, mulFn_two 1 le_rfl a b, List.range_succ] at this
    interval_cases o <;> simpa using this
  have h1 := key true false
  have h2 := key false true
  interval_cases o <;> simp [two] at h1 h2


/-- After zero steps, output cell `0` is a function of at most one input bit. -/
lemma init_out_dep {d : ℕ} {Q Γ : Type} (T : Template d Q Γ) (n : ℕ) :
    ∃ (ψ : Bool → Bool) (k0 : ℕ), ∀ x : ℕ → Bool,
      T.dec ((runCfg T n x 0).tape (T.outLoc n 0).1 (T.outLoc n 0).2) = ψ (x k0) := by
  by_cases h : ∃ k, k < 2 * n ∧ T.inLoc n k = (T.outLoc n 0)
  · refine ⟨fun b => T.dec (T.enc b), Classical.choose h, fun x => ?_⟩
    simp only [runCfg, Function.iterate_zero, id, Template.init]
    rw [dif_pos (by simpa [Prod.mk.eta] using h)]
  · refine ⟨fun _ => T.dec T.blank, 0, fun x => ?_⟩
    simp only [runCfg, Function.iterate_zero, id, Template.init]
    rw [dif_neg (by simpa [Prod.mk.eta] using h)]


/-- A machine with no steps does not multiply. -/
theorem no_zero_step_machine : ¬ OblMachine mulFn (fun _ => 0) := by
  rintro ⟨d, Q, Γ, _, _, _, _, T, C, N, h⟩
  obtain ⟨τ, hτ, -, hc⟩ := h (max N 1) (le_max_left _ _)
  have hτ0 : τ = 0 := by
    have : (τ : ℝ) ≤ 0 := by simpa using hτ
    exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
  subst hτ0
  set n := max N 1 with hn
  have hn1 : 1 ≤ n := le_max_right _ _
  obtain ⟨ψ, k0, hψ⟩ := init_out_dep T n
  have hk : ∀ x, ψ (x k0) = mulFn n x 0 := fun x => by
    rw [← hψ x]; exact hc x 0 (by omega)
  have e11 := hk (two n true true)
  have e10 := hk (two n true false)
  have e01 := hk (two n false true)
  rw [mulFn_two n hn1] at e11 e10 e01
  have hn0 : n ≠ 0 := by omega
  by_cases h0 : k0 = 0
  · have a : two n true true k0 = true := by simp [two, h0]
    have b : two n true false k0 = true := by simp [two, h0]
    rw [a] at e11; rw [b] at e10
    have := e11.symm.trans e10
    simp at this
  · by_cases hn' : k0 = n
    · have a : two n true true k0 = true := by rw [hn']; simp [two, hn0]
      have b : two n false true k0 = true := by rw [hn']; simp [two, hn0]
      rw [a] at e11; rw [b] at e01
      have := e11.symm.trans e01
      simp at this
    · have a : two n true true k0 = false := by simp [two, h0, hn']
      have b : two n true false k0 = false := by simp [two, h0, hn']
      rw [a] at e11; rw [b] at e10
      have := e11.symm.trans e10
      simp at this

/-- The circuit statement for multiplication has content. -/
theorem t1circ_content :
    (∀ C : Circuit (2 * 1), C.size = 0 → C.WF → ¬ ComputesFn 1 mulFn C) ∧
      ¬ OblMachine mulFn (fun _ => 0) :=
  ⟨fun C hs hw => no_zero_circuit C hs hw, no_zero_step_machine⟩

end U10R3
