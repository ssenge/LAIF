import U10R6_Main

/-!
# Non-vacuity of the specification

The empty gate list realises the multiplication by `1` modulo `5`, and fails for the multiplication by `2`.
-/

namespace U10R6

open U10C3a

/-- Multiplication by `1` modulo `5` on a register of three qubits is realised by the empty list. -/
example (m p : ℕ) : MultSpec 5 1 3 m p 0 [] := by
  intro w _ hw
  have h : (1 ^ (if w p then 1 else 0) * num w m 3) % 5 = num w m 3 := by
    rw [one_pow, one_mul]; exact Nat.mod_eq_of_lt hw
  rw [h, setNum_num]; rfl

/-- The empty list does not realise the multiplication by `2` modulo `5`: for `p < m`, control set
and `y = 1`, the register would have to change. -/
example (m p : ℕ) (hp : p < m) : ¬ MultSpec 5 2 3 m p 0 [] := by
  intro H
  set w : ℕ → Bool := Function.update (setNum (fun _ => false) m 3 1) p true with hw
  have hwp : w p = true := by simp [hw]
  have hwm : w m = true := by
    simp only [hw, Function.update_apply]
    rw [if_neg (by omega)]
    simp [setNum]
  have hnum : num w m 3 = 1 := by
    have : num w m 3 = num (setNum (fun _ => false) m 3 1) m 3 :=
      num_congr fun k h1 h2 => by simp only [hw, Function.update_apply]; rw [if_neg (by omega)]
    rw [this, num_setNum]; norm_num
  have h := H w (fun k h1 h2 => by omega) (by rw [hnum]; norm_num)
  have h2 := congrFun h m
  simp only [fwd, List.foldl_nil] at h2
  rw [hwp, hnum] at h2
  simp [setNum, hwm] at h2

end U10R6
