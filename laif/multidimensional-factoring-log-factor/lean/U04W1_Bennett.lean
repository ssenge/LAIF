import Mathlib
import U04W1_Sem
import U04W1_Conv

/-!
# Compute, copy, uncompute

A Boolean circuit with `W` wires is converted to a reversible circuit on `i + o + W` wires that
xors the circuit value into the output register and returns the ancillas to zero.
-/

namespace U04W1

open U04T1 U04T1.Circ

/-- The copy phase: xor the output cells into the register cells `i, ..., i + o - 1`. -/
def copyProg (i o : ℕ) (outs : Fin o → ℕ) : List AG :=
  vecProg o (fun j => [AG.cnot (outs j) (i + j)])

/-- Compute, copy, uncompute. -/
def bennettProg {i o : ℕ} (C : Circ i o) : List AG :=
  prog C (fun k => k.val) (i + o) ++ copyProg i o (outp C (fun k => k.val) (i + o)) ++
    (prog C (fun k => k.val) (i + o)).reverse

theorem copyProg_length (i o : ℕ) (outs : Fin o → ℕ) : (copyProg i o outs).length ≤ o := by
  have := length_vecProg o 1 (fun j => [AG.cnot (outs j) (i + j)]) (fun j => by simp)
  unfold copyProg; omega

theorem bennettProg_length {i o : ℕ} (C : Circ i o) :
    (bennettProg C).length ≤ 9 * C.wires := by
  have h1 := prog_length C (fun k : Fin i => k.val) (i + o)
  have h2 := copyProg_length i o (outp C (fun k : Fin i => k.val) (i + o))
  have h3 := out_le_wires C
  unfold bennettProg
  simp only [List.length_append, List.length_reverse]
  omega

theorem copyProg_gates {i o n : ℕ} (outs : Fin o → ℕ) (hge : ∀ j, i + o ≤ outs j)
    (hlt : ∀ j, outs j < n) (hn : i + o ≤ n) :
    ∀ g ∈ copyProg i o outs, g.valid ∧ ∀ a ∈ g.addrs, a < n := by
  intro g hg
  obtain ⟨j, hj⟩ := mem_vecProg hg
  simp only [List.mem_singleton] at hj
  subst hj
  have := hge j
  have := hlt j
  have := j.2
  refine ⟨by simp [AG.valid]; omega, fun a ha => ?_⟩
  simp [AG.addrs] at ha
  omega

/-- Semantics of the three phases on the unbounded memory. -/
theorem bennettProg_run {i o : ℕ} (C : Circ i o) (x : Fin i → Bool) (mem0 : Mem)
    (hx : ∀ k : Fin i, mem0 k = x k)
    (hz : ∀ n, i + o ≤ n → mem0 n = false) :
    runA (bennettProg C) mem0 = fun m =>
      if i ≤ m ∧ m < i + o then
        xor (mem0 m) (if h : m - i < o then C.eval x ⟨m - i, h⟩ else false)
      else mem0 m := by
  have hinj : Function.Injective (fun k : Fin i => k.val) := fun a b h => Fin.ext h
  have hlt : ∀ k : Fin i, (fun k : Fin i => k.val) k < i + o := fun k => by
    have := k.2; simp only; omega
  have hz1 : ∀ n, i + o ≤ n → n < i + o + C.wires → mem0 n = false := fun n h _ => hz n h
  obtain ⟨hA, hB⟩ := prog_sem C (fun k : Fin i => k.val) (i + o) hinj hlt mem0 hz1
  set s1 := runA (prog C (fun k : Fin i => k.val) (i + o)) mem0 with hs1
  set outs := outp C (fun k : Fin i => k.val) (i + o) with houts
  have hge : ∀ j, i + o ≤ outs j := fun j => (outp_range _ _ _ j).1
  have hxs : (fun k : Fin i => mem0 k.val) = x := funext hx
  have hB' : ∀ j, s1 (outs j) = C.eval x j := fun j => by rw [hB j, hxs]
  -- copy phase
  obtain ⟨hC1, hC2⟩ := vecProg_spec o i (fun j => [AG.cnot (outs j) (i + j)])
    (fun j s => s (outs j))
    (fun j => XorInto.cnot (by have := hge j; omega))
    (fun j s s' h => by rw [h _ (Or.inr (Or.inl (hge j)))]) s1
  have hC1c : ∀ m, (m < i ∨ i + o ≤ m) → runA (copyProg i o outs) s1 m = s1 m := hC1
  have hC2c : ∀ j : Fin o, runA (copyProg i o outs) s1 (i + j) = xor (s1 (i + j)) (s1 (outs j)) :=
    hC2
  set s2 := runA (copyProg i o outs) s1 with hs2
  have hs2' : s2 = fun m => if i ≤ m ∧ m < i + o then
      xor (mem0 m) (if h : m - i < o then C.eval x ⟨m - i, h⟩ else false) else s1 m := by
    funext m
    by_cases hm : i ≤ m ∧ m < i + o
    · have hj : m - i < o := by omega
      have := hC2c ⟨m - i, hj⟩
      have e : i + (m - i) = m := by omega
      simp only [e] at this
      rw [if_pos hm, dif_pos hj]
      rw [this, hB']
      rw [hA m (Or.inl (by omega))]
    · rw [if_neg hm]
      exact hC1c m (by omega)
  -- uncompute phase
  have hgates := prog_gates C (fun k : Fin i => k.val) (i + o) hinj hlt
  have hfr := runA_frame (fun m => i ≤ m ∧ m < i + o)
    (fun m => xor (mem0 m) (if h : m - i < o then C.eval x ⟨m - i, h⟩ else false))
    (prog C (fun k : Fin i => k.val) (i + o)).reverse
    (fun g hg a ha => by
      rw [List.mem_reverse] at hg
      obtain ⟨_, h2⟩ := hgates g hg
      rcases h2 a ha with ⟨k, hk⟩ | h
      · have hk' : (k : ℕ) = a := hk
        have := k.2; omega
      · omega) s1
  have hrev : runA (prog C (fun k : Fin i => k.val) (i + o)).reverse s1 = mem0 :=
    runA_reverse _ (fun g hg => (hgates g hg).1) mem0
  unfold bennettProg
  rw [runA_append, runA_append]
  show runA _ (runA (copyProg i o outs) s1) = _
  rw [← hs2, hs2']
  rw [hfr, hrev]

end U04W1
