import Mathlib
import U04W1_Prog

/-!
# Correctness of the compute phase

Started on a memory that is zero on the block, the program leaves the memory unchanged outside
the block and puts the circuit value on the output cells.
-/

namespace U04W1

open U04T1 U04T1.Circ

theorem prog_sem {i o : ℕ} (C : Circ i o) (ins : Fin i → ℕ) (b : ℕ)
    (hinj : Function.Injective ins) (hlt : ∀ k, ins k < b) (s : Mem)
    (hz : ∀ n, b ≤ n → n < b + C.wires → s n = false) :
    (∀ n, (n < b ∨ b + C.wires ≤ n) → runA (prog C ins b) s n = s n) ∧
    ∀ j, runA (prog C ins b) s (outp C ins b j) = C.eval (fun k => s (ins k)) j := by
  induction C generalizing b s with
  | wire f =>
    simp only [prog, outp, wires, eval]
    obtain ⟨hA, hB⟩ := vecProg_spec _ b (fun j => [AG.cnot (ins (f j)) (b + j)])
      (fun j s => s (ins (f j)))
      (fun j => XorInto.cnot (by have := hlt (f j); omega))
      (fun j s s' h => by rw [h _ (Or.inl (hlt _))]) s
    refine ⟨hA, fun j => ?_⟩
    rw [hB j, hz (b + j) (by omega) (by simp [wires])]
    simp
  | gate2 f =>
    simp only [prog, outp, wires, eval]
    have hx := gate2prog_xor f (p := ins 0) (q := ins 1) (t := b)
      (by have := hlt 0; omega) (by have := hlt 1; omega) s
    refine ⟨fun n hn => ?_, fun j => ?_⟩
    · rw [hx]; have : n ≠ b := by omega
      simp [this]
    · have h0 := hz b le_rfl (by simp [wires])
      rw [hx]; simp [h0]
  | gates1 f =>
    simp only [prog, outp, wires, eval]
    obtain ⟨hA, hB⟩ := vecProg_spec _ b (fun j => unaryprog (f j) (ins j) (b + j))
      (fun j s => f j (s (ins j)))
      (fun j => unaryprog_xor _ (by have := hlt j; omega))
      (fun j s s' h => by rw [h _ (Or.inl (hlt _))]) s
    refine ⟨hA, fun j => ?_⟩
    rw [hB j, hz (b + j) (by omega) (by simp [wires])]
    simp
  | consts v =>
    simp only [prog, outp, wires, eval]
    obtain ⟨hA, hB⟩ := vecProg_spec _ b (fun j => optL (v j) [AG.x (b + j)])
      (fun j _ => v j && true)
      (fun j => XorInto.opt (v j) (XorInto.x (b + j)))
      (fun j s s' h => rfl) s
    refine ⟨hA, fun j => ?_⟩
    rw [hB j, hz (b + j) (by omega) (by simp [wires])]
    simp
  | comp C D ihC ihD =>
    simp only [prog, outp, wires, eval] at *
    rw [runA_append]
    have hz1 : ∀ n, b ≤ n → n < b + C.wires → s n = false :=
      fun n h1 h2 => hz n h1 (by omega)
    obtain ⟨hC1, hC2⟩ := ihC ins b hinj hlt s hz1
    set s1 := runA (prog C ins b) s with hs1
    have hl : ∀ k, outp C ins b k < b + C.wires := fun k => (outp_range C ins b k).2
    have hz2 : ∀ n, b + C.wires ≤ n → n < b + C.wires + D.wires → s1 n = false :=
      fun n h1 h2 => by rw [hC1 n (Or.inr h1)]; exact hz n (by omega) (by omega)
    obtain ⟨hD1, hD2⟩ := ihD (outp C ins b) (b + C.wires) (outp_inj C ins b) hl s1 hz2
    refine ⟨fun n hn => ?_, fun j => ?_⟩
    · rw [hD1 n (by omega), hC1 n (by omega)]
    · rw [hD2 j]
      congr 1
      funext k
      exact hC2 k
  | par C D ihC ihD =>
    simp only [prog, outp, wires, eval] at *
    rw [runA_append]
    have hinjC : Function.Injective (fun j => ins (Fin.castAdd _ j)) :=
      fun j k h => Fin.castAdd_injective _ _ (hinj h)
    have hinjD : Function.Injective (fun j => ins (Fin.natAdd _ j)) :=
      fun j k h => Fin.natAdd_injective _ _ (hinj h)
    have hz1 : ∀ n, b ≤ n → n < b + C.wires → s n = false :=
      fun n h1 h2 => hz n h1 (by omega)
    obtain ⟨hC1, hC2⟩ := ihC (fun j => ins (Fin.castAdd _ j)) b hinjC (fun k => hlt _) s hz1
    set s1 := runA (prog C (fun j => ins (Fin.castAdd _ j)) b) s with hs1
    have hz2 : ∀ n, b + C.wires ≤ n → n < b + C.wires + D.wires → s1 n = false :=
      fun n h1 h2 => by rw [hC1 n (Or.inr h1)]; exact hz n (by omega) (by omega)
    have hltD : ∀ k, ins (Fin.natAdd _ k) < b + C.wires :=
      fun k => by have := hlt (Fin.natAdd _ k); omega
    obtain ⟨hD1, hD2⟩ := ihD (fun j => ins (Fin.natAdd _ j)) (b + C.wires) hinjD hltD s1 hz2
    refine ⟨fun n hn => ?_, fun j => ?_⟩
    · rw [hD1 n (by omega), hC1 n (by omega)]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]
        have hr := outp_range C (fun j => ins (Fin.castAdd _ j)) b j
        rw [hD1 _ (by omega), hC2 j]
      · simp only [Fin.append_right]
        rw [hD2 j]
        congr 1
        funext k
        rw [hC1 _ (Or.inl (hlt _))]

end U04W1
