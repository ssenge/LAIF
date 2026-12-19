import Mathlib
import U10T1_Circuit

/-!
# A circuit computing the disjunction of its inputs

The circuit on `m` inputs has `m + 1` gates: a constant `false`, then a running disjunction.
-/

namespace U10R2
open U10T1

/-- Gates of the disjunction circuit on `m` inputs. -/
def orGates (m : ℕ) : List Gate :=
  Gate.const false :: (List.range m).map (fun j => Gate.bin (fun a b => a || b) (m + j) j)

/-- The disjunction circuit on `m` inputs. -/
def orC (m : ℕ) : Circuit m := ⟨orGates m, [2 * m]⟩

lemma orGates_length (m : ℕ) : (orGates m).length = m + 1 := by simp [orGates]

lemma orC_size (m : ℕ) : (orC m).size = m + 1 := orGates_length m

lemma orC_outs_length (m : ℕ) : (orC m).outs.length = 1 := rfl

lemma orC_WF (m : ℕ) : (orC m).WF := by
  refine ⟨?_, ?_⟩
  · intro i hi s hs
    simp only [orC, orGates] at hi hs ⊢
    cases i with
    | zero => simp [Gate.srcs] at hs
    | succ j =>
      have hj : j < m := by simpa using hi
      simp [Gate.srcs, hj] at hs
      omega
  · intro o ho
    simp only [orC, List.mem_singleton] at ho
    subst ho
    simp [orC, orGates_length]; omega

lemma orC_eval (m : ℕ) (bs : List Bool) (hbs : bs.length = m) :
    (orC m).eval bs = [bs.any id] := by
  have key : ∀ j, j ≤ m → (wires bs ((orGates m).take (j + 1))).length = m + j + 1 ∧
      (wires bs ((orGates m).take (j + 1))).getD (m + j) false = (bs.take j).any id := by
    intro j
    induction j with
    | zero =>
      intro _
      have h : (orGates m).take 1 = [Gate.const false] := by simp [orGates]
      rw [h]
      simp [wires, Gate.eval, hbs, List.getD_eq_getElem?_getD]
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hjm : j < m := by omega
      have hg : (orGates m).take (j + 2) = (orGates m).take (j + 1) ++
          [Gate.bin (fun a b => a || b) (m + j) j] := by
        rw [List.take_succ]
        have : (orGates m)[j + 1]? = some (Gate.bin (fun a b => a || b) (m + j) j) := by
          simp [orGates, hjm]
        rw [this]; rfl
      rw [hg, wires_concat]
      have hlt : j < bs.length := by omega
      have e1 : (wires bs ((orGates m).take (j + 1))).getD j false = bs.getD j false :=
        wires_getD_lt _ _ (by omega)
      refine ⟨by simp [ih1]; omega, ?_⟩
      have : (wires bs ((orGates m).take (j + 1)) ++
          [(Gate.bin (fun a b => a || b) (m + j) j).eval
            (wires bs ((orGates m).take (j + 1)))]).getD (m + (j + 1)) false =
          (Gate.bin (fun a b => a || b) (m + j) j).eval (wires bs ((orGates m).take (j + 1))) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, ih1]
        rw [show m + (j + 1) - (m + j + 1) = 0 by omega]; simp
      rw [this]
      simp only [Gate.eval, ih2, e1]
      rw [List.take_succ, List.any_append]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have h := (key m le_rfl).2
  have hfull : (orGates m).take (m + 1) = orGates m := by
    rw [List.take_of_length_le]; rw [orGates_length]
  rw [hfull] at h
  simp only [orC, Circuit.eval, List.map_singleton]
  rw [show 2 * m = m + m by omega, h, List.take_of_length_le (by omega)]

end U10R2
