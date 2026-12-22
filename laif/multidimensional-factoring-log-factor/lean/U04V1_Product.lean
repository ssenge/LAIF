import Mathlib
import U04W1_Product
import U04CM_Product
import U04V1_Conv

/-!
# Product leg and multiplication and division counters from circuits
-/

namespace U04V1

open U04W1 U04T1

/-- The reversible product circuit of the Boolean product circuit `P` uses `2^l + w 2^l + a`
wires with `a ≤ P.wires`, hence at most `q W` wires and `g W` gates with
`W = P.wires + 2^l + w 2^l`, for any counters realizing the conversion. -/
theorem product_realized {g q : ℕ → ℕ} (h : RealizesConversion g q) (w l : ℕ)
    (P : Circ (2 ^ l) (w * 2 ^ l)) :
    ∃ (a : ℕ) (R : RCirc (2 ^ l + w * 2 ^ l + a)),
      2 ^ l + w * 2 ^ l + a ≤ q (P.wires + 2 ^ l + w * 2 ^ l) ∧
      R.size ≤ g (P.wires + 2 ^ l + w * 2 ^ l) ∧
      ∀ t y, R.run (Fin.append (Fin.append t y) (fun _ => false)) =
        Fin.append (Fin.append t (fun j => xor (y j) (P.eval t j))) (fun _ => false) :=
  h _ _ P

/-- The same for the product circuit of the cited multiplication and division circuits, with the
wire count equal to the `wires` quantity of the cost record. -/
theorem product_realized_wires {g q : ℕ → ℕ} (h : RealizesConversion g q)
    (hMul : MulCircuitCited) (hMod : ModCircuitCited) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (w l N : ℕ) (A : ℕ → ℕ), 2 ≤ w → (∀ j, A j < 2 ^ w) →
      0 < N → N < 2 ^ (w * 2 ^ l) →
      ∃ (P : Circ (2 ^ l) (w * 2 ^ l)) (a : ℕ) (R : RCirc (2 ^ l + w * 2 ^ l + a)),
        (P.size : ℝ) ≤ c * (w * 2 ^ l) * (l + 1) * Real.logb 2 (w * 2 ^ l : ℕ) ∧
        (∀ t : Fin (2 ^ l) → Bool,
          bitsToNat (P.eval t) = (∏ j : Fin (2 ^ l), (if t j then A j else 1)) % N) ∧
        2 ^ l + w * 2 ^ l + a ≤ q (P.wires + 2 ^ l + w * 2 ^ l) ∧
        R.size ≤ g (P.wires + 2 ^ l + w * 2 ^ l) ∧
        ∀ (t : Fin (2 ^ l) → Bool) (y : Fin (w * 2 ^ l) → Bool),
          R.run (Fin.append (Fin.append t y) (fun _ => false)) =
            Fin.append (Fin.append t (fun j => xor (y j) (P.eval t j))) (fun _ => false) := by
  obtain ⟨c, hc, hp⟩ := product_circuit hMul hMod
  refine ⟨c, hc, fun w l N A hw hA hN hNl => ?_⟩
  obtain ⟨P, hsize, hval⟩ := hp w l N A hw hA hN hNl
  obtain ⟨a, R, h1, h2, h3⟩ := product_realized h w l P
  exact ⟨P, a, R, hsize, hval, h1, h2, h3⟩

/-- For the product circuit `prodMod` of circuit families `M`, `D`, the cost record argument
`W` is exactly the wire count of the Boolean circuit plus inputs and outputs: the quantity
`U04CM.wires` at width `w 2^l` equals `size + 2^l + w 2^l`. -/
theorem product_wires_eq (M : (x : ℕ) → Circ (x + x) (x + x)) (D : (x : ℕ) → Circ (x + x) x)
    (w l N : ℕ) (a : ℕ → ℕ) :
    U04CM.wires (fun x => (M x).size) (fun x => (D x).size) w l (w * 2 ^ l) =
      (prodMod M D w l N a).size + 2 ^ l + w * 2 ^ l :=
  U04CM.wires_eq_size M D w l N a

/-- The multiplication and division circuits chosen from the cited families give
`MultiplicationCost` and `DivisionCost` for their sizes, with the correctness clauses. -/
theorem mulDiv_costs (hMul : MulCircuitCited) (hMod : ModCircuitCited) :
    ∃ (p0 : ℕ → ℕ) (q0 : ℕ → ℕ) (a b : ℝ) (M : (x : ℕ) → Circ (x + x) (x + x))
      (D : (x : ℕ) → Circ (x + x) x),
      (∀ x, p0 x = (M x).size) ∧ (∀ x, q0 x = (D x).size) ∧
      U04CM.MultiplicationCost p0 a ∧ U04CM.DivisionCost q0 b ∧
      (∀ x : ℕ, 2 ≤ x → ∀ u v : Fin x → Bool,
        bitsToNat ((M x).eval (Fin.append u v)) = bitsToNat u * bitsToNat v) ∧
      (∀ x : ℕ, 2 ≤ x → ∀ u v : Fin x → Bool, 0 < bitsToNat v →
        bitsToNat ((D x).eval (Fin.append u v)) = bitsToNat u % bitsToNat v) := by
  obtain ⟨c1, hc1, h1⟩ := hMul
  obtain ⟨c2, hc2, h2⟩ := hMod
  have h1' : ∀ x : ℕ, ∃ C : Circ (x + x) (x + x), 2 ≤ x →
      ((C.size : ℝ) ≤ c1 * x * Real.logb 2 x ∧
      ∀ a b : Fin x → Bool, bitsToNat (C.eval (Fin.append a b)) = bitsToNat a * bitsToNat b) := by
    intro x
    by_cases hx : 2 ≤ x
    · obtain ⟨C, hC⟩ := h1 x hx; exact ⟨C, fun _ => hC⟩
    · exact ⟨Circ.gates1 (fun _ _ => false), fun h => absurd h hx⟩
  have h2' : ∀ x : ℕ, ∃ C : Circ (x + x) x, 2 ≤ x →
      ((C.size : ℝ) ≤ c2 * x * Real.logb 2 x ∧
      ∀ a b : Fin x → Bool, 0 < bitsToNat b →
        bitsToNat (C.eval (Fin.append a b)) = bitsToNat a % bitsToNat b) := by
    intro x
    by_cases hx : 2 ≤ x
    · obtain ⟨C, hC⟩ := h2 x hx; exact ⟨C, fun _ => hC⟩
    · exact ⟨Circ.wire (fun j : Fin x => Fin.castAdd x j), fun h => absurd h hx⟩
  choose M hM using h1'
  choose D hD using h2'
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have conv : ∀ (c : ℝ) (x : ℕ) (s : ℕ), (s : ℝ) ≤ c * x * Real.logb 2 x →
      (s : ℝ) ≤ c / Real.log 2 * x * Real.log x := by
    intro c x s h
    rw [Real.logb] at h
    calc (s : ℝ) ≤ c * x * (Real.log x / Real.log 2) := h
      _ = c / Real.log 2 * x * Real.log x := by ring
  refine ⟨fun x => (M x).size, fun x => (D x).size, c1 / Real.log 2, c2 / Real.log 2, M, D,
    fun _ => rfl, fun _ => rfl, ⟨div_nonneg hc1 hl.le, fun x hx => conv c1 x _ (hM x hx).1⟩,
    ⟨div_nonneg hc2 hl.le, fun x hx => conv c2 x _ (hD x hx).1⟩,
    fun x hx => (hM x hx).2, fun x hx => (hD x hx).2⟩

end U04V1
