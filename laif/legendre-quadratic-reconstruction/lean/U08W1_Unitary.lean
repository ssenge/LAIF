import U08W1_QModel

/-!
# Unitarity of the gate set

Every well-formed instruction preserves the Hermitian inner product `∑ b, conj (φ b) * ψ b` of amplitude
vectors; hence a run of a well-formed circuit preserves the inner product and the squared norm.
-/

namespace U08W1
open scoped Classical

variable {n m l : ℕ}

/-- Hermitian inner product of amplitude vectors. -/
noncomputable def ip (φ ψ : Bits n → ℂ) : ℂ := ∑ b, star (φ b) * ψ b

lemma ip_comp_bij (f : Bits n → Bits n) (hf : Function.Bijective f) (φ ψ : Bits n → ℂ) :
    ip (fun b => φ (f b)) (fun b => ψ (f b)) = ip φ ψ := by
  unfold ip
  exact Fintype.sum_bijective f hf _ _ (fun _ => rfl)

lemma ip_comp_invol (f : Bits n → Bits n) (hf : ∀ b, f (f b) = b) (φ ψ : Bits n → ℂ) :
    ip (fun b => φ (f b)) (fun b => ψ (f b)) = ip φ ψ :=
  ip_comp_bij f (Function.Involutive.bijective hf) φ ψ

/-- A one-qubit gate on qubit `i` with matrix `M b` (independent of the value of qubit `i`). -/
noncomputable def gate1 (i : Fin n) (M : Bits n → Bool → Bool → ℂ) (ψ : Bits n → ℂ) : Bits n → ℂ :=
  fun b => ∑ c : Bool, M b (b i) c * ψ (Function.update b i c)

lemma sum_split (i : Fin n) (F : Bits n → ℂ) :
    ∑ b, F b = ∑ a : Bool, ∑ r : {j // j ≠ i} → Bool,
      F ((Equiv.piSplitAt i (fun _ => Bool)).symm (a, r)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.piSplitAt i (fun _ => Bool)).symm _ _ (fun _ => rfl)).symm

lemma split_apply (i : Fin n) (a : Bool) (r : {j // j ≠ i} → Bool) :
    (Equiv.piSplitAt i (fun _ => Bool)).symm (a, r) i = a := by
  simp [Equiv.piSplitAt_symm_apply]

lemma split_update (i : Fin n) (a c : Bool) (r : {j // j ≠ i} → Bool) :
    Function.update ((Equiv.piSplitAt i (fun _ => Bool)).symm (a, r)) i c =
      (Equiv.piSplitAt i (fun _ => Bool)).symm (c, r) := by
  funext j
  by_cases h : j = i
  · subst h; simp [Equiv.piSplitAt_symm_apply]
  · simp [Equiv.piSplitAt_symm_apply, h]

lemma ip_gate1 (i : Fin n) (M : Bits n → Bool → Bool → ℂ)
    (hM : ∀ b a, M (Function.update b i a) = M b)
    (hU : ∀ b c c', ∑ a : Bool, star (M b a c) * M b a c' = if c = c' then 1 else 0)
    (φ ψ : Bits n → ℂ) : ip (gate1 i M φ) (gate1 i M ψ) = ip φ ψ := by
  unfold ip gate1
  rw [sum_split i, sum_split i (fun b => star (φ b) * ψ b)]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a r => star (φ ((Equiv.piSplitAt i fun _ => Bool).symm (a, r))) * _)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hMs : ∀ a, M ((Equiv.piSplitAt i (fun _ => Bool)).symm (a, r)) =
      M ((Equiv.piSplitAt i (fun _ => Bool)).symm (false, r)) := by
    intro a
    rw [← split_update i false a r, hM]
  have hsi : ∀ a, (Equiv.piSplitAt i (fun _ => Bool)).symm (a, r) i = a := fun a => split_apply i a r
  have hsu : ∀ a c, Function.update ((Equiv.piSplitAt i (fun _ => Bool)).symm (a, r)) i c =
      (Equiv.piSplitAt i (fun _ => Bool)).symm (c, r) := fun a c => split_update i a c r
  simp only [hsi, hsu, hMs]
  simp only [Fintype.sum_bool, star_add, star_mul', add_mul, mul_add]
  have key := hU ((Equiv.piSplitAt i (fun _ => Bool)).symm (false, r))
  generalize (Equiv.piSplitAt i (fun _ => Bool)).symm (false, r) = A at key ⊢
  generalize (Equiv.piSplitAt i (fun _ => Bool)).symm (true, r) = B
  have h00 := key false false
  have h01 := key false true
  have h10 := key true false
  have h11 := key true true
  simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, if_true, if_false] at h00 h01 h10 h11
  linear_combination (star (φ A) * ψ A) * h00 + (star (φ A) * ψ B) * h01
    + (star (φ B) * ψ A) * h10 + (star (φ B) * ψ B) * h11

lemma star_real (x : ℝ) : star ((x : ℝ) : ℂ) = (x : ℂ) := Complex.conj_ofReal x

/-- Matrix of a real rotation with sine `S` and cosine `K`. -/
def rotM (S K : ℝ) : Bool → Bool → ℂ
  | false, false => (K : ℂ)
  | false, true => (S : ℂ)
  | true, false => (-S : ℝ)
  | true, true => (K : ℂ)

lemma rotM_unitary (S K : ℝ) (h : S ^ 2 + K ^ 2 = 1) (c c' : Bool) :
    ∑ a : Bool, star (rotM S K a c) * rotM S K a c' = if c = c' then 1 else 0 := by
  have h' : (S : ℂ) ^ 2 + (K : ℂ) ^ 2 = 1 := by exact_mod_cast h
  cases c <;> cases c' <;> simp only [Fintype.sum_bool, rotM, star_real, Complex.ofReal_neg, star_neg] <;>
    simp <;> first | ring1 | linear_combination h'

/-- Matrix of a Hadamard-type gate with entry `s`. -/
def hadP (s : ℝ) : Bool → Bool → ℂ
  | false, false => (s : ℂ)
  | false, true => (s : ℂ)
  | true, false => (s : ℂ)
  | true, true => (-s : ℝ)

lemma hadP_unitary (s : ℝ) (h : s * s = 1 / 2) (c c' : Bool) :
    ∑ a : Bool, star (hadP s a c) * hadP s a c' = if c = c' then 1 else 0 := by
  have h' : (s : ℂ) * (s : ℂ) = 1 / 2 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) h
    simpa using this
  cases c <;> cases c' <;> simp only [Fintype.sum_bool, hadP, star_real, Complex.ofReal_neg, star_neg] <;>
    simp <;> first | ring1 | linear_combination 2 * h'

/-- Matrix of the phase gate `T` with phase `e`. -/
def phM (e : ℂ) : Bool → Bool → ℂ
  | false, false => 1
  | false, true => 0
  | true, false => 0
  | true, true => e

lemma phM_unitary (e : ℂ) (h : (starRingEnd ℂ) e * e = 1) (c c' : Bool) :
    ∑ a : Bool, star (phM e a c) * phM e a c' = if c = c' then 1 else 0 := by
  cases c <;> cases c' <;> simp [Fintype.sum_bool, phM, h]

lemma tphase_unit (x : ℝ) : (starRingEnd ℂ) (Complex.exp (Complex.I * (x : ℂ))) *
    Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp

section instr
variable (O : Bits m → Bits l)

lemma apply_h (i : Fin n) (ψ : Bits n → ℂ) :
    Instr.apply O (Instr.h i) ψ = gate1 i (fun _ => hadP ((Real.sqrt 2)⁻¹)) ψ := by
  funext b
  cases hb : b i <;> simp [Instr.apply, gate1, Fintype.sum_bool, hadP, hb] <;> ring

lemma apply_t (i : Fin n) (ψ : Bits n → ℂ) :
    Instr.apply O (Instr.t i) ψ =
      gate1 i (fun _ => phM (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) ψ := by
  funext b
  have h : Function.update b i (b i) = b := Function.update_eq_self i b
  cases hb : b i <;> simp [Instr.apply, gate1, Fintype.sum_bool, phM, hb] <;> simpa [hb] using (congrArg ψ h).symm

lemma apply_ry (i : Fin n) (θ : ℝ) (ψ : Bits n → ℂ) :
    Instr.apply O (Instr.ry i θ) ψ = gate1 i (fun _ => rotM (Real.sin θ) (Real.cos θ)) ψ := by
  funext b
  cases hb : b i <;> simp [Instr.apply, gate1, Fintype.sum_bool, rotM, hb] <;> ring

lemma apply_cry (c i : Fin n) (hci : c ≠ i) (θ : ℝ) (ψ : Bits n → ℂ) :
    Instr.apply O (Instr.cry c i θ) ψ =
      gate1 i (fun b => if b c then rotM (Real.sin θ) (Real.cos θ) else phM 1) ψ := by
  funext b
  have h : Function.update b i (b i) = b := Function.update_eq_self i b
  cases hc : b c <;> cases hb : b i <;> simp [Instr.apply, gate1, Fintype.sum_bool, rotM, phM, hb, hc] <;>
    first | ring1 | simpa [hb] using (congrArg ψ h).symm
end instr

lemma update_same_self {i : Fin n} {b : Bits n} (a : Bool) :
    Function.update (Function.update b i a) i (!a) = Function.update b i (!a) := by
  simp

/-- Every well-formed instruction preserves the inner product. -/
theorem ip_apply (O : Bits m → Bits l) (I : Instr n m l) (hI : I.WF) (φ ψ : Bits n → ℂ) :
    ip (I.apply O φ) (I.apply O ψ) = ip φ ψ := by
  cases I with
  | x i =>
    simp only [Instr.apply]
    refine ip_comp_invol (fun b => Function.update b i (!b i)) (fun b => ?_) φ ψ
    funext q
    by_cases h : q = i <;> simp [h]
  | h i =>
    rw [apply_h, apply_h]
    exact ip_gate1 i _ (fun _ _ => rfl)
      (fun _ c c' => hadP_unitary _ (by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num) c c') φ ψ
  | t i =>
    rw [apply_t, apply_t]
    exact ip_gate1 i _ (fun _ _ => rfl) (fun _ c c' => phM_unitary _ (tphase_unit _) c c') φ ψ
  | cnot i j =>
    simp only [Instr.WF] at hI
    simp only [Instr.apply]
    refine ip_comp_invol (fun b => Function.update b j (xor (b j) (b i))) (fun b => ?_) φ ψ
    funext q
    by_cases h : q = j
    · subst h; simp [Function.update_of_ne hI]
    · simp [h]
  | ccx i j k =>
    simp only [Instr.WF] at hI
    obtain ⟨hij, hik, hjk⟩ := hI
    simp only [Instr.apply]
    refine ip_comp_invol (fun b => Function.update b k (xor (b k) (b i && b j))) (fun b => ?_) φ ψ
    funext q
    by_cases h : q = k
    · subst h; simp [Function.update_of_ne hik, Function.update_of_ne hjk]
    · simp [h]
  | ry i θ =>
    rw [apply_ry, apply_ry]
    exact ip_gate1 i _ (fun _ _ => rfl)
      (fun _ c c' => rotM_unitary _ _ (Real.sin_sq_add_cos_sq θ) c c') φ ψ
  | cry c i θ =>
    simp only [Instr.WF] at hI
    rw [apply_cry O c i hI, apply_cry O c i hI]
    refine ip_gate1 i _ (fun b a => ?_) (fun b c₁ c₂ => ?_) φ ψ
    · funext b'; simp [Function.update_of_ne hI]
    · by_cases hb : b c
      · simp only [hb, if_true]; exact rotM_unitary _ _ (Real.sin_sq_add_cos_sq θ) c₁ c₂
      · simp only [hb]; exact phM_unitary _ (by simp) c₁ c₂
  | query inp out =>
    simp only [Instr.WF] at hI
    obtain ⟨-, -, hd⟩ := hI
    simp only [Instr.apply]
    refine ip_comp_invol (fun b => xorInto out (O (fun a => b (inp a))) b) (fun b => ?_) φ ψ
    have h1 : (fun a => xorInto out (O (fun a => b (inp a))) b (inp a)) = fun a => b (inp a) := by
      funext a
      simp only [xorInto]
      have : ¬ ∃ j, out j = inp a ∧ O (fun a => b (inp a)) j = true := fun ⟨j, hj, _⟩ => hd a j hj.symm
      simp [this]
    funext q
    show xorInto out (O fun a => xorInto out (O fun a => b (inp a)) b (inp a))
      (xorInto out (O fun a => b (inp a)) b) q = b q
    rw [h1]
    simp [xorInto]

/-- A run of a well-formed circuit preserves the Hermitian inner product. -/
theorem inner_run (O : Bits m → Bits l) (C : Circ n m l) (hwf : ∀ i ∈ C, i.WF) (φ ψ : Bits n → ℂ) :
    ip (run O C φ) (run O C ψ) = ip φ ψ := by
  induction C generalizing φ ψ with
  | nil => rfl
  | cons I C ih =>
    unfold run at *
    simp only [List.foldl_cons]
    rw [ih (fun i hi => hwf i (List.mem_cons_of_mem _ hi)), ip_apply O I (hwf I (List.mem_cons_self))]

/-- A run of a well-formed circuit preserves the squared norm. -/
theorem normSq_run (O : Bits m → Bits l) (C : Circ n m l) (hwf : ∀ i ∈ C, i.WF) (ψ : Bits n → ℂ) :
    normSq (run O C ψ) = normSq ψ := by
  have h := inner_run O C hwf ψ ψ
  have key : ∀ φ : Bits n → ℂ, ip φ φ = ((normSq φ : ℝ) : ℂ) := by
    intro φ
    unfold ip normSq
    push_cast
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Complex.star_def, Complex.conj_mul']
  rw [key, key] at h
  exact_mod_cast h

end U08W1
