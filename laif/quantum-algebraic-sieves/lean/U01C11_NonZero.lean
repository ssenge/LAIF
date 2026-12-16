import U01C11_Place

/-!
# The non-zero test circuit

The circuit `nzCirc r` on `r` input wires has `2 r` gates: `r` negations, `r - 1` conjunctions in a
chain and one final negation. Its single output is `1` exactly when some input bit is `1`.
-/

namespace U01C11

theorem run_lt (gs : List BGate) (k : ℕ) (w : ℕ → Bool) (j : ℕ) (hj : j < k) :
    run gs k w j = w j := by
  induction gs generalizing k w with
  | nil => rfl
  | cons g gs ih =>
    simp only [run]
    rw [ih (k + 1) _ (by omega), Function.update_of_ne (by omega)]

/-- The value of wire `k + i` is the value of gate `i` on the final valuation. -/
theorem run_wire (gs : List BGate) (k : ℕ) (w : ℕ → Bool) (hwf : WF gs k) (i : ℕ)
    (hi : i < gs.length) : run gs k w (k + i) = (gs[i]).val (run gs k w) := by
  induction gs generalizing k w i with
  | nil => simp at hi
  | cons g gs ih =>
    obtain ⟨hg, hwf'⟩ := hwf
    cases i with
    | zero =>
      simp only [run, Nat.add_zero, List.getElem_cons_zero]
      rw [run_lt gs (k + 1) _ k (by omega), Function.update_self]
      -- gate reads only wires below k
      have hrd : ∀ w1 w2 : ℕ → Bool, (∀ j, j < k → w1 j = w2 j) → g.val w1 = g.val w2 := by
        intro w1 w2 h
        cases g with
        | and p q => simp only [BGate.Below] at hg; simp [BGate.val, h p hg.1, h q hg.2]
        | xor p q => simp only [BGate.Below] at hg; simp [BGate.val, h p hg.1, h q hg.2]
        | not p => simp only [BGate.Below] at hg; simp [BGate.val, h p hg]
      apply hrd
      intro j hj
      rw [run_lt gs (k + 1) _ j (by omega), Function.update_of_ne (by omega)]
    | succ i =>
      simp only [run, List.getElem_cons_succ]
      have := ih (k + 1) (Function.update w k (g.val w)) hwf' i (by simpa using hi)
      rw [show k + (i + 1) = k + 1 + i by omega, this]

/-- The `i`-th gate of the non-zero test: `r` negations, then `r - 1` chained conjunctions, then
a final negation. -/
def nzG (r i : ℕ) : BGate :=
  if i < r then BGate.not i
  else if i < 2 * r - 1 then BGate.and (if i - r = 0 then r else 2 * r + (i - r) - 1) (i + 1)
  else BGate.not (3 * r - 2)

/-- Gate list of the non-zero test. -/
def nzGates (r : ℕ) : List BGate := (List.range (2 * r)).map (nzG r)

theorem nzGates_length (r : ℕ) : (nzGates r).length = 2 * r := by simp [nzGates]

theorem nzGates_getElem (r i : ℕ) (hi : i < (nzGates r).length) : (nzGates r)[i] = nzG r i := by
  simp [nzGates]

theorem nzGates_wf (r : ℕ) (hr : 1 ≤ r) : WF (nzGates r) r := by
  have key : ∀ (gs : List BGate) (k : ℕ), (∀ i (h : i < gs.length), (gs[i]).Below (k + i)) →
      WF gs k := by
    intro gs
    induction gs with
    | nil => intros; trivial
    | cons g gs ih =>
      intro k h
      refine ⟨by have := h 0 (by simp); exact this, ih (k + 1) (fun i hi => ?_)⟩
      have := h (i + 1) (by simp; omega)
      simpa [show k + (i + 1) = k + 1 + i by omega] using this
  apply key
  intro i hi
  rw [nzGates_getElem r i hi]
  have hl := nzGates_length r
  unfold nzG
  split_ifs with h1 h2 h3 <;> simp only [BGate.Below] <;> omega

/-- The non-zero test as a circuit on `r` inputs. -/
def nzCirc (r : ℕ) (hr : 1 ≤ r) : BCircuit where
  u := r
  gates := nzGates r
  outs := [3 * r - 1]
  wf := nzGates_wf r hr
  outs_lt := by
    intro o ho
    simp at ho
    rw [ho, nzGates_length r]; omega

theorem nzCirc_size (r : ℕ) (hr : 1 ≤ r) : (nzCirc r hr).size = 2 * r := nzGates_length r

theorem nzCirc_width (r : ℕ) (hr : 1 ≤ r) : (nzCirc r hr).width = 1 := rfl

/-- The non-zero test is correct. -/
theorem nzCirc_eval (r : ℕ) (hr : 1 ≤ r) (x : ℕ → Bool) :
    (nzCirc r hr).eval x = [decide (∃ j, j < r ∧ x j = true)] := by
  set x0 : ℕ → Bool := fun j => if j < r then x j else false with hx0
  set W := run (nzGates r) r x0 with hW
  have hwf := nzGates_wf r hr
  have hlen := nzGates_length r
  have hin : ∀ j, j < r → W j = x j := by
    intro j hj; rw [hW, run_lt _ _ _ _ hj]; simp [hx0, hj]
  have hneg : ∀ k, k < r → W (r + k) = !(x k) := by
    intro k hk
    rw [hW, run_wire _ _ _ hwf k (by omega), nzGates_getElem r k (by omega)]
    simp only [nzG, hk, if_true, BGate.val]
    rw [← hW, hin k hk]
  have hacc : ∀ k, k < r →
      W (if k = 0 then r else 2 * r + k - 1) = decide (∀ i, i ≤ k → x i = false) := by
    intro k
    induction k with
    | zero => intro hk; simpa using hneg 0 hk
    | succ k ih =>
      intro hk
      simp only [Nat.succ_ne_zero, if_false]
      rw [show 2 * r + (k + 1) - 1 = r + (r + k) by omega, hW,
        run_wire _ _ _ hwf (r + k) (by omega), nzGates_getElem r (r + k) (by omega)]
      have h1 : ¬ (r + k < r) := by omega
      have h2 : r + k < 2 * r - 1 := by omega
      simp only [nzG, h1, h2, if_false, if_true, BGate.val, Nat.add_sub_cancel_left]
      rw [← hW, ih (by omega), show W (r + k + 1) = !(x (k + 1)) from hneg (k + 1) hk]
      have : (∀ i, i ≤ k + 1 → x i = false) ↔ (∀ i, i ≤ k → x i = false) ∧ x (k + 1) = false :=
        ⟨fun h => ⟨fun i hi => h i (by omega), h _ le_rfl⟩, fun ⟨h1, h2⟩ i hi => by
          rcases Nat.lt_or_eq_of_le hi with h | h
          · exact h1 i (by omega)
          · rw [h]; exact h2⟩
      cases hx : x (k + 1) <;> simp [this, hx]
  have hout : W (3 * r - 1) = !(decide (∀ i, i ≤ r - 1 → x i = false)) := by
    have := run_wire (nzGates r) r x0 hwf (2 * r - 1) (by omega)
    rw [show r + (2 * r - 1) = 3 * r - 1 by omega] at this
    rw [hW, this, nzGates_getElem r _ (by omega)]
    have h1 : ¬ (2 * r - 1 < r) := by omega
    have h2 : ¬ (2 * r - 1 < 2 * r - 1) := by omega
    simp only [nzG, h1, h2, if_false, BGate.val]
    rw [← hW]
    have := hacc (r - 1) (by omega)
    by_cases h : r - 1 = 0
    · have hr1 : r = 1 := by omega
      subst hr1; simpa using this
    · rw [if_neg h, show 2 * r + (r - 1) - 1 = 3 * r - 2 by omega] at this
      rw [this]
  show [W (3 * r - 1)] = _
  rw [hout]
  congr 1
  by_cases h : ∃ j, j < r ∧ x j = true
  · obtain ⟨j, hj, hxj⟩ := h
    have : ¬ (∀ i, i ≤ r - 1 → x i = false) := fun hh => by
      have := hh j (by omega); simp [hxj] at this
    simp [this, hj, hxj]; exact ⟨j, hj, hxj⟩
  · push_neg at h
    have : (∀ i, i ≤ r - 1 → x i = false) := fun i hi => by simpa using h i (by omega)
    have hn : ¬ ∃ j, j < r ∧ x j = true := fun ⟨j, hj, hxj⟩ => h j hj hxj
    simp [hn]; exact this

end U01C11
