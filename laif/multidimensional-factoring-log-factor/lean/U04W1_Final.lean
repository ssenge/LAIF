import Mathlib
import U04W1_Bennett

/-!
# Boolean circuits to reversible circuits with clean ancillas
-/

namespace U04W1

open U04T1 U04T1.Circ

/-- A circuit with `W` wires gives a reversible circuit on `i + o + a` wires, `a ≤ W`, with at most
`12 W` gates, that keeps the input, xors the value into the output register and returns the
ancillas to zero. -/
theorem bennett {i o : ℕ} (C : U04T1.Circ i o) :
    ∃ (a : ℕ) (R : RCirc (i + o + a)), a ≤ C.wires ∧ R.size ≤ 12 * C.wires ∧
      ∀ (x : Fin i → Bool) (y : Fin o → Bool),
        R.run (Fin.append (Fin.append x y) (fun _ => false)) =
          Fin.append (Fin.append x (fun j => xor (y j) (C.eval x j))) (fun _ => false) := by
  refine ⟨C.wires, toR (i + o + C.wires) (bennettProg C), le_rfl, ?_, ?_⟩
  · have := length_toR (i + o + C.wires) (bennettProg C)
    have := bennettProg_length C
    show (toR _ _).length ≤ _
    omega
  · intro x y
    set a := C.wires with ha
    set s0 : Fin (i + o + a) → Bool := Fin.append (Fin.append x y) (fun _ => false) with hs0
    have hinj : Function.Injective (fun k : Fin i => k.val) := fun a b h => Fin.ext h
    have hlt : ∀ k : Fin i, (fun k : Fin i => k.val) k < i + o := fun k => by
      have := k.2; simp only; omega
    have hgates := prog_gates C (fun k : Fin i => k.val) (i + o) hinj hlt
    have hmem : ∀ g ∈ bennettProg C, g.valid ∧ ∀ a' ∈ g.addrs, a' < i + o + a := by
      intro g hg
      unfold bennettProg at hg
      simp only [List.mem_append, List.mem_reverse] at hg
      have hc := copyProg_gates (n := i + o + a) (outp C (fun k : Fin i => k.val) (i + o))
        (fun j => (outp_range _ _ _ j).1) (fun j => (outp_range _ _ _ j).2) (by omega)
      rcases hg with (hg | hg) | hg
      · obtain ⟨h1, h2⟩ := hgates g hg
        refine ⟨h1, fun a' ha' => ?_⟩
        rcases h2 a' ha' with ⟨k, hk⟩ | h
        · have hk' : (k : ℕ) = a' := hk
          have := k.2; omega
        · omega
      · exact hc g hg
      · obtain ⟨h1, h2⟩ := hgates g hg
        refine ⟨h1, fun a' ha' => ?_⟩
        rcases h2 a' ha' with ⟨k, hk⟩ | h
        · have hk' : (k : ℕ) = a' := hk
          have := k.2; omega
        · omega
    have hrun := toR_run (i + o + a) (bennettProg C) hmem s0
    have ext_val : ∀ (k : Fin (i + o + a)), ext s0 k.val = s0 k := fun k => by simp [ext, k.2]
    have hx : ∀ k : Fin i, ext s0 k.val = x k := fun k => by
      have := ext_val (Fin.castAdd a (Fin.castAdd o k))
      simpa [hs0] using this
    have hy : ∀ j : Fin o, ext s0 (i + j.val) = y j := fun j => by
      have := ext_val (Fin.castAdd a (Fin.natAdd i j))
      simpa [hs0] using this
    have hz : ∀ n, i + o ≤ n → ext s0 n = false := fun n hn => by
      obtain ⟨z, rfl⟩ : ∃ z, n = i + o + z := ⟨n - (i + o), by omega⟩
      by_cases hza : z < a
      · have h2 : s0 (Fin.natAdd (i + o) ⟨z, hza⟩) = false := by rw [hs0, Fin.append_right]
        rw [show (i + o + z) = (Fin.natAdd (i + o) ⟨z, hza⟩).val from rfl]
        exact (ext_val _).trans h2
      · unfold ext; rw [dif_neg (by omega)]
    have key := bennettProg_run C x (ext s0) hx hz
    rw [key] at hrun
    have hmain : ∀ k : Fin (i + o + a),
        RCirc.run (toR (i + o + a) (bennettProg C)) s0 k =
          if i ≤ k.val ∧ k.val < i + o then
            xor (ext s0 k.val) (if h : k.val - i < o then C.eval x ⟨k.val - i, h⟩ else false)
          else ext s0 k.val := fun k => by
      have hk : ext (RCirc.run (toR (i + o + a) (bennettProg C)) s0) k.val =
          RCirc.run (toR (i + o + a) (bennettProg C)) s0 k := by simp [ext, k.2]
      rw [← hk, hrun]
    funext k
    refine Fin.addCases (fun k1 => ?_) (fun z => ?_) k
    · refine Fin.addCases (fun k2 => ?_) (fun j => ?_) k1
      · have h1 := hmain (Fin.castAdd a (Fin.castAdd o k2))
        have : ¬ (i ≤ k2.val ∧ k2.val < i + o) := by have := k2.2; omega
        simp only [Fin.val_castAdd, this, if_false] at h1
        rw [h1, hx k2]
        simp [hs0]
      · have h1 := hmain (Fin.castAdd a (Fin.natAdd i j))
        have hj := j.2
        have : i ≤ i + j.val ∧ i + j.val < i + o := by omega
        simp only [Fin.val_castAdd, Fin.val_natAdd, this, if_true] at h1
        rw [h1, hy j]
        simp [Nat.add_sub_cancel_left, hj]
    · have h1 := hmain (Fin.natAdd (i + o) z)
      have : ¬ (i ≤ i + o + z.val ∧ i + o + z.val < i + o) := by omega
      simp only [Fin.val_natAdd, this, if_false] at h1
      rw [h1, hz _ (by omega)]
      simp

/-- Circuit-level form of the conversion cost: size at most `12 (W + i + o)`, at most `W` ancillas
(so at most `2 (W + i + o)` wires in all). -/
theorem conversion_exists : ∃ c : ℝ, 0 ≤ c ∧ ∀ (i o : ℕ) (C : U04T1.Circ i o),
    ∃ (a : ℕ) (R : RCirc (i + o + a)), a ≤ C.wires ∧
      (R.size : ℝ) ≤ c * (C.wires + i + o) ∧
      ∀ (x : Fin i → Bool) (y : Fin o → Bool),
        R.run (Fin.append (Fin.append x y) (fun _ => false)) =
          Fin.append (Fin.append x (fun j => xor (y j) (C.eval x j))) (fun _ => false) := by
  refine ⟨12, by norm_num, fun i o C => ?_⟩
  obtain ⟨a, R, ha, hR, hs⟩ := bennett C
  refine ⟨a, R, ha, ?_, hs⟩
  have : (R.size : ℝ) ≤ 12 * (C.wires : ℝ) := by exact_mod_cast hR
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ o := Nat.cast_nonneg _
  nlinarith

/-- Qubit count: `i + o + a ≤ 2 (W + i + o)`. -/
theorem qubits_le {i o : ℕ} (C : U04T1.Circ i o) {a : ℕ} (ha : a ≤ C.wires) :
    i + o + a ≤ 2 * (C.wires + i + o) := by omega

end U04W1
