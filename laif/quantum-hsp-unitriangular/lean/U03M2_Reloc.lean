import Mathlib
import Targets.QModel
import Units.T12_Circ
import Units.T12_Subst
import U03M2_Lin

/-!
# Relocating a circuit along an injective map of qubit positions

An instruction on `n` qubits is moved along an injective map `e : Fin n → Fin N`. The moved circuit acts
on the qubits in the range of `e` as the original one and leaves the other qubits untouched.
-/

namespace U03M2
open Targets
open scoped Classical

variable {n m l N : ℕ}

/-- Move an instruction along a map of qubit positions. -/
def mapI (e : Fin n → Fin N) : Instr n m l → Instr N m l
  | .x i => .x (e i)
  | .h i => .h (e i)
  | .t i => .t (e i)
  | .cnot i j => .cnot (e i) (e j)
  | .ccx i j k => .ccx (e i) (e j) (e k)
  | .ry i θ => .ry (e i) θ
  | .cry c i θ => .cry (e c) (e i) θ
  | .query inp out => .query (fun a => e (inp a)) (fun j => e (out j))

theorem mapI_wf (e : Fin n → Fin N) (he : Function.Injective e) (i : Instr n m l) (h : i.WF) :
    (mapI e i).WF := by
  cases i with
  | x _ => trivial
  | h _ => trivial
  | t _ => trivial
  | cnot i j => exact fun h' => h (he h')
  | ccx i j q => exact ⟨fun h' => h.1 (he h'), fun h' => h.2.1 (he h'), fun h' => h.2.2 (he h')⟩
  | ry _ _ => trivial
  | cry c i _ => exact fun h' => h (he h')
  | query inp out =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨fun a b hab => h1 (he hab), fun a b hab => h2 (he hab), fun a j h' => h3 a j (he h')⟩

theorem mapI_isQuery (e : Fin n → Fin N) (i : Instr n m l) : (mapI e i).isQuery = i.isQuery := by
  cases i <;> rfl

/-- The state on `N` qubits that is `ψ` on the qubits in the range of `e` and the basis state `c` outside. -/
noncomputable def tens (e : Fin n → Fin N) (c : Bits N) (ψ : Bits n → ℂ) : Bits N → ℂ :=
  fun c' => if (∀ q, q ∉ Set.range e → c' q = c q) then ψ (fun a => c' (e a)) else 0

theorem tens_update (e : Fin n → Fin N) (he : Function.Injective e) (c : Bits N) (ψ : Bits n → ℂ)
    (c' : Bits N) (i : Fin n) (v : Bool) :
    tens e c ψ (Function.update c' (e i) v) = tens e c (fun d => ψ (Function.update d i v)) c' := by
  have h1 : (∀ q, q ∉ Set.range e → Function.update c' (e i) v q = c q) ↔
      (∀ q, q ∉ Set.range e → c' q = c q) := by
    refine forall_congr' fun q => imp_congr_right fun hq => ?_
    rw [Function.update_of_ne (fun h => hq ⟨i, h.symm⟩)]
  have h2 : (fun a => Function.update c' (e i) v (e a)) = Function.update (fun a => c' (e a)) i v := by
    exact Function.update_comp_eq_of_injective c' he i v
  simp only [tens]
  by_cases h : ∀ q, q ∉ Set.range e → c' q = c q
  · rw [if_pos (h1.mpr h), if_pos h, h2]
  · rw [if_neg (mt h1.mp h), if_neg h]

theorem tens_xor (e : Fin n → Fin N) (he : Function.Injective e) (c : Bits N) (ψ : Bits n → ℂ)
    (c' : Bits N) (out : Fin l → Fin n) (v : Bits l) :
    tens e c ψ (xorInto (fun j => e (out j)) v c') = tens e c (fun d => ψ (xorInto out v d)) c' := by
  have h1 : (∀ q, q ∉ Set.range e → xorInto (fun j => e (out j)) v c' q = c q) ↔
      (∀ q, q ∉ Set.range e → c' q = c q) := by
    refine forall_congr' fun q => imp_congr_right fun hq => ?_
    rw [xorInto_of_not _ _ _ _ (fun j h => hq ⟨out j, h⟩)]
  have h2 : (fun a => xorInto (fun j => e (out j)) v c' (e a)) = xorInto out v (fun a => c' (e a)) := by
    funext a
    simp only [xorInto]
    congr 2
    apply propext
    constructor
    · rintro ⟨j, hj, hv⟩; exact ⟨j, he hj, hv⟩
    · rintro ⟨j, hj, hv⟩; exact ⟨j, by rw [hj], hv⟩
  simp only [tens]
  by_cases h : ∀ q, q ∉ Set.range e → c' q = c q
  · rw [if_pos (h1.mpr h), if_pos h, h2]
  · rw [if_neg (mt h1.mp h), if_neg h]

theorem tens_pos (e : Fin n → Fin N) (c : Bits N) (ψ : Bits n → ℂ) (c' : Bits N)
    (h : ∀ q, q ∉ Set.range e → c' q = c q) : tens e c ψ c' = ψ (fun a => c' (e a)) := by
  unfold tens; rw [if_pos h]

theorem tens_neg (e : Fin n → Fin N) (c : Bits N) (ψ : Bits n → ℂ) (c' : Bits N)
    (h : ¬ ∀ q, q ∉ Set.range e → c' q = c q) : tens e c ψ c' = 0 := by
  unfold tens; rw [if_neg h]

theorem apply_mapI (e : Fin n → Fin N) (he : Function.Injective e) (O : Bits m → Bits l)
    (i : Instr n m l) (c : Bits N) (ψ : Bits n → ℂ) :
    (mapI e i).apply O (tens e c ψ) = tens e c (i.apply O ψ) := by
  funext c'
  by_cases hc : ∀ q, q ∉ Set.range e → c' q = c q
  · cases i with
    | query inp out =>
      simp only [mapI, Instr.apply, tens_xor e he, tens_pos e c _ c' hc]
    | _ =>
      simp only [mapI, Instr.apply, tens_update e he, tens_pos e c _ c' hc]
  · cases i with
    | query inp out =>
      simp only [mapI, Instr.apply, tens_xor e he, tens_neg e c _ c' hc]
    | _ =>
      simp only [mapI, Instr.apply, tens_update e he, tens_neg e c _ c' hc]
      try simp

theorem run_map (e : Fin n → Fin N) (he : Function.Injective e) (O : Bits m → Bits l) (c : Bits N) :
    ∀ (R : Circ n m l) (ψ : Bits n → ℂ),
      run O (R.map (mapI e)) (tens e c ψ) = tens e c (run O R ψ)
  | [], ψ => rfl
  | i :: R, ψ => by
      show run O (R.map (mapI e)) ((mapI e i).apply O (tens e c ψ)) = _
      rw [apply_mapI e he, run_map e he O c R]
      rfl

theorem tens_basis (e : Fin n → Fin N) (c : Bits N) :
    tens e c (basis (fun a => c (e a))) = basis c := by
  funext c'
  simp only [tens, basis]
  by_cases h : c' = c
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h
      funext q
      by_cases hq : q ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hq; exact congrFun h2 a
      · exact h1 q hq
    · rfl
    · rfl

/-- The relocated circuit on a basis state. -/
theorem run_map_basis (e : Fin n → Fin N) (he : Function.Injective e) (O : Bits m → Bits l) (c : Bits N)
    (R : Circ n m l) :
    run O (R.map (mapI e)) (basis c) = tens e c (run O R (basis (fun a => c (e a)))) := by
  rw [← run_map e he O c R, tens_basis]

end U03M2
