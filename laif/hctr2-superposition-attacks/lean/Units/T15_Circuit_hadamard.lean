import Mathlib
import Targets.Circuit

/-!
# The layer of Hadamard gates is the Walsh-Hadamard transform

Running the layer of single-qubit Hadamard gates on the `D` input qubits maps the
state `ψ` to `(y, z) ↦ 2^{-D/2} Σ_x (-1)^{x·y} ψ(x, z)`; the layer does not change the output
register.
-/

open SimonHCTR.Simon Targets.Circuit

namespace Targets

variable {D m : ℕ}

/-- The sign `(-1)^u` for `u` in `ZMod 2`. -/
def sg (u : ZMod 2) : ℂ := if u = 0 then 1 else -1

theorem sg_add (u v : ZMod 2) : sg (u + v) = sg u * sg v := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [sg, h11, h10]

theorem chi_cast (x y : Vec D) : ((chi x y : ℝ) : ℂ) = sg (x ⬝ᵥ y) := by
  unfold chi sg; split_ifs <;> simp

/-- The partial inner product over the coordinates in the list `l`. -/
def eS (l : List (Fin D)) (x y : Vec D) : ZMod 2 := (l.map fun i => x i * y i).sum

theorem eS_cons (a : Fin D) (l : List (Fin D)) (x y : Vec D) :
    eS (a :: l) x y = x a * y a + eS l x y := by
  simp [eS]

theorem eS_update (a : Fin D) (l : List (Fin D)) (h : a ∉ l) (x y : Vec D) (b : ZMod 2) :
    eS l (Function.update x a b) y = eS l x y := by
  unfold eS
  congr 1
  apply List.map_congr_left
  intro i hi
  have : i ≠ a := fun e => h (e ▸ hi)
  simp [Function.update_of_ne this]

theorem eS_finRange (x y : Vec D) : eS (List.finRange D) x y = x ⬝ᵥ y := by
  simp [eS, dotProduct, ← List.sum_toFinset _ (List.nodup_finRange D), List.toFinset_finRange]

theorem sum_update (a : Fin D) (y : Vec D) (b : ZMod 2) (h : Vec D → ℂ) :
    ∑ x : Vec D, (if x a = y a then h (Function.update x a b) else 0) =
      ∑ x : Vec D, if x a = b then h x else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => Function.update x a b) (fun x => Function.update x a (y a))
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp_all


/-- The layer of Hadamard gates on the qubits in the list `l`. -/
def lay (l : List (Fin D)) (m : ℕ) : Circ D m := l.map Gate.had

theorem lay_cons (a : Fin D) (l : List (Fin D)) (ψ : St D m) :
    run (lay (a :: l) m) ψ = run (lay l m) (hadOp a ψ) := rfl

theorem run_lay (l : List (Fin D)) (hl : l.Nodup) (ψ : St D m) (y : Vec D) (z : Vec m) :
    run (lay l m) ψ (y, z) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ l.length *
      ∑ x : Vec D, if ∀ i, i ∉ l → x i = y i then sg (eS l x y) * ψ (x, z) else 0 := by
  induction l generalizing ψ with
  | nil =>
    simp [lay, run, eS, sg, ← funext_iff]
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    rw [lay_cons, ih hl']
    set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hc
    set h : Vec D → ℂ := fun w =>
      if ∀ i, i ∉ a :: l → w i = y i then sg (eS l w y) * ψ (w, z) else 0 with hh
    have hA : ∀ (x : Vec D) (b : ZMod 2), (∀ i, i ∉ l → x i = y i) ↔
        (x a = y a ∧ ∀ i, i ∉ a :: l → Function.update x a b i = y i) := by
      intro x b
      constructor
      · intro H
        refine ⟨H a ha, fun i hi => ?_⟩
        have hia : i ≠ a := fun e => hi (e ▸ List.mem_cons_self)
        rw [Function.update_of_ne hia]
        exact H i (fun e => hi (List.mem_cons_of_mem _ e))
      · rintro ⟨H1, H2⟩ i hi
        by_cases hia : i = a
        · subst hia; exact H1
        · have := H2 i (by simp [hia, hi])
          rwa [Function.update_of_ne hia] at this
    have hpt : ∀ x : Vec D,
        (if ∀ i, i ∉ l → x i = y i then sg (eS l x y) * hadOp a ψ (x, z) else 0) =
        c * ((if x a = y a then h (Function.update x a 0) else 0) +
          sg (y a) * (if x a = y a then h (Function.update x a 1) else 0)) := by
      intro x
      by_cases H : ∀ i, i ∉ l → x i = y i
      · have H1 := (hA x 0).1 H
        have H2 := (hA x 1).1 H
        simp only [if_pos H, if_pos H1.1, hh, if_pos H1.2, if_pos H2.2, hadOp, eS_update a l ha]
        have hxa : x a = y a := H1.1
        have : (if (x, z).1 a = 0 then (1 : ℂ) else -1) = sg (y a) := by
          simp [sg, hxa]
        simp only [this]
        have e0 : (Function.update x a 0, z).1 = Function.update x a 0 := rfl
        ring
      · have n0 : ¬ (x a = y a ∧ ∀ i, i ∉ a :: l → Function.update x a 0 i = y i) :=
          fun h' => H ((hA x 0).2 h')
        have n1 : ¬ (x a = y a ∧ ∀ i, i ∉ a :: l → Function.update x a 1 i = y i) :=
          fun h' => H ((hA x 1).2 h')
        have h0 : (if x a = y a then h (Function.update x a 0) else 0) = 0 := by
          by_cases hx : x a = y a
          · simp only [if_pos hx, hh]
            rw [if_neg]; intro hh'; exact n0 ⟨hx, hh'⟩
          · simp [hx]
        have h1 : (if x a = y a then h (Function.update x a 1) else 0) = 0 := by
          by_cases hx : x a = y a
          · simp only [if_pos hx, hh]
            rw [if_neg]; intro hh'; exact n1 ⟨hx, hh'⟩
          · simp [hx]
        rw [if_neg H, h0, h1]; simp
    have hrhs : ∀ x : Vec D,
        (if ∀ i, i ∉ a :: l → x i = y i then sg (eS (a :: l) x y) * ψ (x, z) else 0) =
        (if x a = 0 then h x else 0) + sg (y a) * (if x a = 1 then h x else 0) := by
      intro x
      rcases zmod2_cases (x a) with e | e
      · have h10 : (0 : ZMod 2) ≠ 1 := by decide
        simp only [e, if_true, if_neg h10, mul_zero, add_zero, hh, eS_cons]
        by_cases H : ∀ i, i ∉ a :: l → x i = y i
        · simp [H, sg_add, sg]
        · simp [H]
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [e, if_true, if_neg h10, zero_add, hh, eS_cons]
        by_cases H : ∀ i, i ∉ a :: l → x i = y i
        · simp only [if_pos H, sg_add]
          have : sg (1 * y a) = sg (y a) := by rw [one_mul]
          rw [this]; ring
        · simp only [if_neg H, mul_zero]
    rw [List.length_cons, pow_succ]
    simp_rw [hpt, hrhs]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_update a y 0 h, sum_update a y 1 h, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring


theorem run_hadLayer (ψ : St D m) (y : Vec D) (z : Vec m) :
    run (hadLayer D m) ψ (y, z) =
      (((Real.sqrt 2 : ℝ) : ℂ) ^ D)⁻¹ * ∑ x : Vec D, ((chi x y : ℝ) : ℂ) * ψ (x, z) := by
  have h := run_lay (List.finRange D) (List.nodup_finRange D) ψ y z
  have e : hadLayer D m = lay (List.finRange D) m := rfl
  rw [e, h, List.length_finRange, inv_pow]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_pos (fun i hi => absurd (List.mem_finRange i) hi), eS_finRange, chi_cast]

/-- Non-vacuity and failure: for `D = 1` the layer maps `|0⟩` to the uniform state, and an
extra phase would change the result (the sign `chi` is needed): the amplitude at `y = 1` of
`|0⟩` is `+2^{-1/2}`, and of `|1⟩` it is `-2^{-1/2}`. -/
theorem run_hadLayer_content :
    (run (hadLayer 1 0) (ket0) (0, 0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
      run (hadLayer 1 0) (ket0) (1, 0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ∧
    run (hadLayer 1 0) (fun p => if p.1 = 1 then 1 else 0) (1, 0) = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have hsum : ∀ f : Vec 1 → ℂ, ∑ x : Vec 1, f x = f 0 + f 1 := by
    intro f
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod 2)).symm]
    show ∑ b : ZMod 2, f (fun _ => b) = _
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide, Finset.sum_pair (by decide)]
    rfl
  have c0 : ∀ x : Vec 1, ((chi x 0 : ℝ) : ℂ) = 1 := by
    intro x; simp [chi]
  have c1 : ((chi (0 : Vec 1) 1 : ℝ) : ℂ) = 1 := by simp [chi]
  have c2 : ((chi (1 : Vec 1) 1 : ℝ) : ℂ) = -1 := by
    simp only [chi]
    have : ((1 : Vec 1) ⬝ᵥ 1 : ZMod 2) = 1 := by decide
    rw [this]; simp only [if_neg (by decide : (1 : ZMod 2) ≠ 0)]; simp
  have hs : (((Real.sqrt 2 : ℝ) : ℂ) ^ 1)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rw [pow_one]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [run_hadLayer, hsum, hs]; simp [c0, ket0]
  · rw [run_hadLayer, hsum, hs]; simp [ket0, c1, c2]
  · rw [run_hadLayer, hsum, hs]; simp [c1, c2]

end Targets
