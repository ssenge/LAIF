import U01C11_Reversible

/-!
# Placing a reversible circuit on a larger register

A circuit with local wires `0, ..., m-1` (inputs and targets) followed by its ancillas is placed on
the global register by mapping local wire `j < m` to `base + j` and the ancilla `m + i` to
`pool + i`. Gates act only on the wires they mention, so the placed circuit acts as the original
one on the image of the placement and as the identity elsewhere.
-/

namespace U01C11

/-- Rename the wires of a reversible gate. -/
def RGate.map (σ : ℕ → ℕ) : RGate → RGate
  | .x t => .x (σ t)
  | .cnot c t => .cnot (σ c) (σ t)
  | .ccnot c₁ c₂ t => .ccnot (σ c₁) (σ c₂) (σ t)

theorem RGate.apply_map_comp (σ : ℕ → ℕ) (hσ : Function.Injective σ) (g : RGate) (S : ℕ → Bool) :
    (g.map σ).apply S ∘ σ = g.apply (S ∘ σ) := by
  cases g <;> simp [RGate.map, RGate.apply, Function.update_comp_eq_of_injective _ hσ]

theorem RGate.apply_map_off (σ : ℕ → ℕ) (g : RGate) (S : ℕ → Bool) (i : ℕ)
    (hi : ∀ j, σ j ≠ i) : (g.map σ).apply S i = S i := by
  cases g <;> simp [RGate.map, RGate.apply, Function.update_of_ne (hi _).symm]

theorem applyList_map_comp (σ : ℕ → ℕ) (hσ : Function.Injective σ) (gs : List RGate)
    (S : ℕ → Bool) :
    applyList (gs.map (RGate.map σ)) S ∘ σ = applyList gs (S ∘ σ) := by
  induction gs generalizing S with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, applyList]
    rw [ih, RGate.apply_map_comp σ hσ]

theorem applyList_map_off (σ : ℕ → ℕ) (gs : List RGate) (S : ℕ → Bool) (i : ℕ)
    (hi : ∀ j, σ j ≠ i) : applyList (gs.map (RGate.map σ)) S i = S i := by
  induction gs generalizing S with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, applyList]
    rw [ih, RGate.apply_map_off σ g S i hi]

/-- The placement: local wire `j < m` goes to `base + j`, local ancilla `m + i` to `pool + i`. -/
def placeσ (base m pool : ℕ) (j : ℕ) : ℕ := if j < m then base + j else pool + (j - m)

theorem placeσ_inj (base m pool : ℕ) (h : base + m ≤ pool) : Function.Injective (placeσ base m pool) := by
  intro a b hab
  unfold placeσ at hab
  split_ifs at hab <;> omega

theorem BCircuit.eval_congr (C : BCircuit) (x x' : ℕ → Bool) (h : ∀ j, j < C.u → x j = x' j) :
    C.eval x = C.eval x' := by
  unfold BCircuit.eval
  congr 2
  funext j
  by_cases hj : j < C.u
  · simp [hj, h j hj]
  · simp [hj]

/-- A placed copy of `R_C` xors the circuit value onto the global target block. -/
theorem BCircuit.rev_placed (C : BCircuit) (base pool : ℕ) (S : ℕ → Bool)
    (hpool : base + C.u + C.width ≤ pool) (hanc : ∀ i, i < C.size → S (pool + i) = false) :
    applyList (C.rev.map (RGate.map (placeσ base (C.u + C.width) pool))) S =
      xorT (fun i => base + C.u ≤ i ∧ i < base + C.u + C.width)
        (fun i => (C.eval (fun j => S (base + j))).getD (i - (base + C.u)) false) S := by
  set σ := placeσ base (C.u + C.width) pool with hσdef
  have hinj : Function.Injective σ := placeσ_inj _ _ _ (by omega)
  have hcomp := congrFun (applyList_map_comp σ hinj C.rev S)
  have hrc := BCircuit.rev_correct C (S ∘ σ) (fun i hi => by
    have : σ (C.u + C.width + i) = pool + i := by simp [hσdef, placeσ]
    simpa [Function.comp, this] using hanc i hi)
  funext i
  by_cases hi : ∃ j, σ j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [show applyList _ S (σ j) = (applyList _ S ∘ σ) j from rfl, hcomp j, hrc]
    simp only [xorT, Function.comp]
    have hev : C.eval (S ∘ σ) = C.eval (fun j => S (base + j)) :=
      BCircuit.eval_congr _ _ _ (fun j hj => by simp [Function.comp, hσdef, placeσ, show j < C.u + C.width by omega])
    rw [hev]
    by_cases hj : C.u ≤ j ∧ j < C.u + C.width
    · have hjm : j < C.u + C.width := hj.2
      have h1 : base + C.u ≤ σ j ∧ σ j < base + C.u + C.width := by
        simp only [hσdef, placeσ, hjm, if_true]; omega
      have h2 : σ j - (base + C.u) = j - C.u := by simp only [hσdef, placeσ, hjm, if_true]; omega
      simp [hj, h1, h2]
    · have h1 : ¬ (base + C.u ≤ σ j ∧ σ j < base + C.u + C.width) := by
        simp only [hσdef, placeσ]; split_ifs <;> omega
      simp [hj, h1]
  · push_neg at hi
    rw [applyList_map_off σ _ S i hi]
    have : ¬ (base + C.u ≤ i ∧ i < base + C.u + C.width) := by
      intro h
      apply hi (C.u + (i - (base + C.u)))
      simp only [hσdef, placeσ]
      split_ifs <;> omega
    simp [xorT, this]


/-- Placement with the register sizes given as parameters. -/
theorem BCircuit.rev_placed' (C : BCircuit) (u w base pool : ℕ) (hu : C.u = u) (hw : C.width = w)
    (S : ℕ → Bool) (hpool : base + u + w ≤ pool) (hanc : ∀ i, i < C.size → S (pool + i) = false) :
    applyList (C.rev.map (RGate.map (placeσ base (u + w) pool))) S =
      xorT (fun i => base + u ≤ i ∧ i < base + u + w)
        (fun i => (C.eval (fun j => S (base + j))).getD (i - (base + u)) false) S := by
  subst hu hw
  exact C.rev_placed base pool S hpool hanc

end U01C11
