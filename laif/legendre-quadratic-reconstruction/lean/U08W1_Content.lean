import U08W1_Main

/-!
# Non-vacuity and failing cases

* `normSq_run` holds for the circuit `[h 0]` and fails for the ill-formed circuit `[cnot 0 0]`.
* The empty circuit family does not decode: its success probabilities, summed over the hidden shifts,
  are at most `1`, so for `p ≥ 3` some shift is decoded with probability `< 1/2`.
* `KuperbergCircAt 1 2` holds, with `N = 1`, `n = 1`, the circuit `[]` for the label `0` and `[h 0]`
  for the label `1`.
-/

namespace U08W1
open scoped Classical

variable {n : ℕ}

/-- Summation over the placements of a vector `f` on the qubits `inp`. -/
lemma sum_supp {N : ℕ} {inp : Fin N → Fin n} (hinj : Function.Injective inp) (f : (Fin N → Bool) → ℝ) :
    ∑ c : Bits n, (if ∀ q, (∀ i, inp i ≠ q) → c q = false then f (fun i => c (inp i)) else 0) =
      ∑ b, f b := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun c _ => fun i => c (inp i)) (fun b _ => ext inp b) ?_ ?_ ?_ ?_ ?_
  · intro c _; exact Finset.mem_univ _
  · intro b _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ext_supp inp b
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    funext q
    by_cases hq : ∃ i, inp i = q
    · obtain ⟨i, rfl⟩ := hq; exact ext_inp hinj _ i
    · have hq' : ∀ i, inp i ≠ q := fun i hi => hq ⟨i, hi⟩
      rw [ext_supp inp _ q hq', hc q hq']
  · intro b _; funext i; exact ext_inp hinj b i
  · intro c _; rfl

lemma coset_sq {p : ℕ} [NeZero p] (t k : ZMod p) (b : Bool) : ‖LegG.coset t k b‖ ^ 2 = 1 / 2 := by
  cases b <;> simp [LegG.coset, LegG.psi_norm, norm_mul, mul_pow]

lemma encodes_card_le {p : ℕ} [NeZero p] {k : ℕ} (w : Bits k) :
    ∑ t : ZMod p, (if Encodes w t then (1 : ℝ) else 0) ≤ 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun t : ZMod p => Encodes w t)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    exact ZMod.val_injective p ((ha' : natOfBits w = a.val).symm.trans (hb' : natOfBits w = b.val))
  exact_mod_cast this

/-- The empty circuit family: for `N = 1` the success probabilities summed over the hidden shifts are at
most `1`. -/
theorem empty_family_sum_le {p : ℕ} [NeZero p] {inp : Fin 1 → Fin n} (hinj : Function.Injective inp)
    (out : Fin (Nat.clog 2 p) → Fin n) :
    ∑ t : ZMod p, circSuccess p 1 n (fun _ => []) inp out t ≤ 1 := by
  have key : ∀ t : ZMod p, circSuccess p 1 n (fun _ => []) inp out t =
      ∑ c : Bits n, if Encodes (fun j => c (out j)) t then
        (if ∀ q, (∀ i, inp i ≠ q) → c q = false then (1 / 2 : ℝ) else 0) else 0 := by
    intro t
    unfold circSuccess
    have h1 : ∀ k : Fin 1 → ZMod p, ∑ w : Bits (Nat.clog 2 p),
        (if Encodes w t then outProbFrom noOracle [] out w (embed inp (LegG.tensorVec t k)) else 0) =
        ∑ c : Bits n, if Encodes (fun j => c (out j)) t then
          (if ∀ q, (∀ i, inp i ≠ q) → c q = false then (1 / 2 : ℝ) else 0) else 0 := by
      intro k
      rw [sum_enc_outProbFrom]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases he : Encodes (fun j => c (out j)) t
      · simp only [he, if_true]
        show ‖embed inp (LegG.tensorVec t k) c‖ ^ 2 = _
        simp only [embed]
        split_ifs
        · rw [LegG.tensorVec_one, coset_sq]
        · simp
      · simp [he]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
    push_cast
    field_simp
  simp only [key]
  rw [Finset.sum_comm]
  have h2 : ∀ c : Bits n, ∑ t : ZMod p, (if Encodes (fun j => c (out j)) t then
      (if ∀ q, (∀ i, inp i ≠ q) → c q = false then (1 / 2 : ℝ) else 0) else 0) ≤
      (if ∀ q, (∀ i, inp i ≠ q) → c q = false then (1 / 2 : ℝ) else 0) := by
    intro c
    by_cases hs : ∀ q, (∀ i, inp i ≠ q) → c q = false
    · simp only [if_pos hs]
      have := encodes_card_le (p := p) (fun j => c (out j))
      calc _ = (1 / 2 : ℝ) * ∑ t : ZMod p, (if Encodes (fun j => c (out j)) t then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => ?_); split_ifs <;> simp
        _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left this (by norm_num)
        _ = _ := by ring
    · simp only [if_neg hs, ite_self, Finset.sum_const_zero, le_refl]
  calc _ ≤ ∑ c : Bits n, (if ∀ q, (∀ i, inp i ≠ q) → c q = false then (1 / 2 : ℝ) else 0) :=
        Finset.sum_le_sum (fun c _ => h2 c)
    _ = ∑ b : Fin 1 → Bool, (1 / 2 : ℝ) := sum_supp (f := fun _ => 1 / 2) hinj
    _ = 1 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun]

/-- For `p ≥ 3` the empty circuit family on one coset qubit does not decode every shift with
probability `1/2`. -/
theorem empty_family_fails {p : ℕ} [NeZero p] (hp : 3 ≤ p) {inp : Fin 1 → Fin n}
    (hinj : Function.Injective inp) (out : Fin (Nat.clog 2 p) → Fin n) :
    ¬ ∀ t : ZMod p, 1 / 2 ≤ circSuccess p 1 n (fun _ => []) inp out t := by
  intro h
  have h1 := empty_family_sum_le hinj out
  have h2 : ∑ _t : ZMod p, (1 / 2 : ℝ) ≤ ∑ t : ZMod p, circSuccess p 1 n (fun _ => []) inp out t :=
    Finset.sum_le_sum (fun t _ => h t)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h2
  have : (3 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

/-- The failing case at `p = 5`, `N = 1`: the empty circuit family, on any register, has average success
at most `1/5` over the hidden shifts, hence misses `1/2` for some shift. -/
theorem empty_family_five {inp : Fin 1 → Fin n} (hinj : Function.Injective inp)
    (out : Fin (Nat.clog 2 5) → Fin n) :
    (∑ t : ZMod 5, circSuccess 5 1 n (fun _ => []) inp out t) / 5 ≤ 1 / 5 ∧
    ¬ ∀ t : ZMod 5, 1 / 2 ≤ circSuccess 5 1 n (fun _ => []) inp out t :=
  ⟨by have := empty_family_sum_le hinj out; linarith, empty_family_fails (by norm_num) hinj out⟩

/-! ### An instance of `KuperbergCircAt` at `p = 2` -/

lemma psi_one_two : (LegG.psi (1 : ZMod 2) : ℂ) = -1 := by
  rw [LegG.psi, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have : ((1 : ZMod 2).val : ℂ) = 1 := by simp [ZMod.val_one]
  rw [this]
  have h2 : (2 * (Real.pi : ℂ) * Complex.I * 1 / ((2 : ℕ) : ℂ)) = Real.pi * Complex.I := by
    push_cast; field_simp
  rw [h2, Complex.exp_pi_mul_I]

lemma clog_two_two : Nat.clog 2 2 = 1 := by decide

/-- The two circuits at `p = 2`: nothing for the label `0`, a Hadamard gate for the label `1`. -/
def twoCirc : (Fin 1 → ZMod 2) → Circ 1 0 0 := fun k => if k 0 = 0 then [] else [Instr.h 0]

/-- The data qubit sits on the only qubit. -/
def twoInp : Fin 1 → Fin 1 := fun _ => 0

/-- The measured register is the only qubit. -/
def twoOut : Fin (Nat.clog 2 2) → Fin 1 := fun _ => 0

lemma twoInp_inj : Function.Injective twoInp := fun a b _ => Subsingleton.elim a b

lemma twoOut_inj : Function.Injective twoOut := by
  intro a b _
  have : Subsingleton (Fin (Nat.clog 2 2)) := by rw [clog_two_two]; infer_instance
  exact Subsingleton.elim a b

lemma twoCirc_wf : ∀ k, ∀ i ∈ twoCirc k, i.WF := by
  intro k i hi
  unfold twoCirc at hi
  split_ifs at hi
  · simp at hi
  · simp at hi; subst hi; trivial

lemma sum_bits1 (F : Bits 1 → ℝ) : ∑ c : Bits 1, F c = F (fun _ => false) + F (fun _ => true) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) F (fun b => F (fun _ => b))
    (fun c => by congr; funext i; simp [Equiv.funUnique, Subsingleton.elim i 0])]
  simp [Fintype.sum_bool, add_comm]

lemma natOfBits_two (c : Bits 1) : natOfBits (fun j : Fin (Nat.clog 2 2) => c (twoOut j)) =
    if c 0 then 1 else 0 := by
  unfold natOfBits
  have h0 : 0 < Nat.clog 2 2 := by rw [clog_two_two]; exact Nat.one_pos
  rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin (Nat.clog 2 2))]
  · simp [twoOut]
  · intro i _ hi
    exfalso; apply hi
    have h1 := i.2
    have h2 : Nat.clog 2 2 = 1 := clog_two_two
    exact Fin.ext (by simp only; omega)
  · simp

lemma encodes_two (c : Bits 1) (t : ZMod 2) :
    Encodes (fun j : Fin (Nat.clog 2 2) => c (twoOut j)) t ↔ (c 0 = true ↔ t = 1) := by
  unfold Encodes
  rw [natOfBits_two]
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  have : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases this t with rfl | rfl <;> cases h : c 0 <;> simp [hv0, hv1, h01, h]

/-- The success of the circuit for the label `k` and the shift `t`: `1/2` for the label `0`, `1` for the
label `1`. -/
lemma two_label_success (k : Fin 1 → ZMod 2) (t : ZMod 2) :
    ∑ c : Bits 1, (if Encodes (fun j : Fin (Nat.clog 2 2) => c (twoOut j)) t then
      ‖run noOracle (twoCirc k) (embed twoInp (LegG.tensorVec t k)) c‖ ^ 2 else 0) =
    if k 0 = 0 then 1 / 2 else 1 := by
  rw [sum_bits1]
  have hs : ∀ q : Fin 1, (∀ i, twoInp i ≠ q) → ∀ c : Bits 1, c q = false := by
    intro q hq; exact absurd (Subsingleton.elim (twoInp 0) q) (hq 0)
  have hemb : ∀ (v : (Fin 1 → Bool) → ℂ) (c : Bits 1), embed twoInp v c = v c := by
    intro v c
    unfold embed
    rw [if_pos (fun q hq => absurd (Subsingleton.elim (twoInp 0) q) (hq 0))]
    congr 1; funext i; simp [twoInp, Subsingleton.elim i 0]
  by_cases hk : k 0 = 0
  · simp only [twoCirc, hk, if_true]
    show _ = _
    simp only [run, List.foldl_nil, hemb, LegG.tensorVec_one, coset_sq, hk, if_true]
    have e0 : Encodes (fun _ : Fin (Nat.clog 2 2) => false) t ↔ ((fun _ : Fin 1 => false) 0 = true ↔ t = 1) :=
      encodes_two (fun _ => false) t
    have e1 : Encodes (fun _ : Fin (Nat.clog 2 2) => true) t ↔ ((fun _ : Fin 1 => true) 0 = true ↔ t = 1) :=
      encodes_two (fun _ => true) t
    simp only [e0, e1]
    have : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
    rcases this t with rfl | rfl <;> simp [h01] <;> norm_num
  · simp only [twoCirc, hk, if_false]
    simp only [run, List.foldl_cons, List.foldl_nil, Instr.apply, hemb, LegG.tensorVec_one]
    have e0 : Encodes (fun _ : Fin (Nat.clog 2 2) => false) t ↔ ((fun _ : Fin 1 => false) 0 = true ↔ t = 1) :=
      encodes_two (fun _ => false) t
    have e1 : Encodes (fun _ : Fin (Nat.clog 2 2) => true) t ↔ ((fun _ : Fin 1 => true) 0 = true ↔ t = 1) :=
      encodes_two (fun _ => true) t
    have hk1 : k 0 = 1 := by
      have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact (this (k 0)).resolve_left hk
    rw [hk1]
    simp only [e0, e1]
    have hn : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ = 2 / Real.sqrt 2 := by
      have : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((2 / Real.sqrt 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have s0 : 0 < Real.sqrt 2 := by positivity
    have fin : |Real.sqrt 2|⁻¹ * (2 / Real.sqrt 2) = 1 := by
      rw [abs_of_pos s0]; field_simp; linarith
    have : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
    rcases this t with rfl | rfl <;> simp [LegG.coset, psi_one_two, h01]
    · left; rw [hn]; exact fin
    · left; rw [hn]; exact fin

lemma sum_labels_two (F : (Fin 1 → ZMod 2) → ℝ) :
    ∑ k : Fin 1 → ZMod 2, F k = F (fun _ => 0) + F (fun _ => 1) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) F (fun a => F (fun _ => a))
    (fun c => by congr; funext i; simp [Equiv.funUnique, Subsingleton.elim i 0])]
  have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [this, Finset.sum_pair (by decide)]

/-- The average success of the circuit family at `p = 2` is `3/4` for both shifts. -/
theorem twoCirc_success (t : ZMod 2) : circSuccess 2 1 1 twoCirc twoInp twoOut t = 3 / 4 := by
  unfold circSuccess
  have h1 : ∀ k : Fin 1 → ZMod 2, ∑ w : Bits (Nat.clog 2 2),
      (if Encodes w t then outProbFrom noOracle (twoCirc k) twoOut w (embed twoInp (LegG.tensorVec t k)) else 0) =
      if k 0 = 0 then 1 / 2 else 1 := by
    intro k
    rw [sum_enc_outProbFrom]
    exact two_label_success k t
  simp only [h1]
  rw [sum_labels_two]
  simp
  norm_num

lemma two_bound : (2 : ℝ) ^ ((1 : ℝ) * Real.sqrt (Real.logb 2 ((2 : ℕ) : ℝ))) = 2 := by
  simp [Real.logb_self_eq_one]

/-- Non-vacuity of `KuperbergCircAt`: at `p = 2` with `C = 1`, one coset qubit (`N = 1`) on a register of
one qubit, the circuit `[]` for the label `0` and the Hadamard circuit `[h 0]` for the label `1`;
every shift is decoded with average probability `3/4`. -/
theorem kuperbergCircAt_two : KuperbergCircAt 1 2 := by
  refine ⟨1, 1, twoCirc, twoInp, twoOut, ?_, ?_, twoInp_inj, twoOut_inj, twoCirc_wf, ?_, ?_⟩
  · rw [two_bound]; norm_num
  · rw [two_bound]; norm_num
  · intro k
    rw [two_bound]
    unfold twoCirc
    split_ifs <;> simp
  · intro t
    rw [twoCirc_success]; norm_num

/-- The decoder obtained from the circuit family at `p = 2`. -/
theorem decoderOfCirc_two :
    ∃ (N n : ℕ) (circ : (Fin N → ZMod 2) → Circ n 0 0) (inp : Fin N → Fin n)
      (out : Fin (Nat.clog 2 2) → Fin n),
      (∀ k, ∀ i ∈ circ k, i.WF) ∧ Function.Injective inp ∧
      ∃ D : LegG.Decoder 2 N, (N : ℝ) ≤ (2 : ℝ) ^ (1 * Real.sqrt (Real.logb 2 (2 : ℕ))) ∧
        ∀ t, circSuccess 2 N n circ inp out t ≤ LegG.dihedralSuccess D t ∧
          (t ≠ 0 → circSuccess 2 N n circ inp out t = LegG.dihedralSuccess D t) :=
  decoderOfCirc kuperbergCircAt_two

/-! ### The norm statement -/

/-- `normSq_run` for the circuit `[h 0]` on the state `|0⟩` of one qubit. -/
theorem normSq_run_h :
    normSq (run noOracle ([Instr.h 0] : Circ 1 0 0) (basis (fun _ => false))) = normSq (basis (fun _ => false : Bits 1)) := by
  apply normSq_run
  intro i hi
  simp at hi
  subst hi
  trivial

/-- Without well-formedness the conclusion of `normSq_run` fails: the instruction `cnot 0 0` maps the
state `|0⟩` of one qubit to a vector of squared norm `2`. -/
theorem normSq_run_fails :
    normSq (run noOracle ([Instr.cnot 0 0] : Circ 1 0 0) (basis (fun _ => false))) ≠
      normSq (basis (fun _ => false : Bits 1)) := by
  have h1 : normSq (basis (fun _ => false : Bits 1)) = 1 := by
    unfold normSq
    rw [sum_bits1]
    simp [basis, funext_iff]
  have h2 : normSq (run noOracle ([Instr.cnot 0 0] : Circ 1 0 0) (basis (fun _ => false))) = 2 := by
    unfold normSq
    rw [sum_bits1]
    simp [run, Instr.apply, basis, funext_iff]
    norm_num
  rw [h1, h2]; norm_num

/-- The cost hypotheses of `theorem2_time_circ` hold together (price tables of polynomial cost, unit
oracle and field prices); the remaining hypothesis `KuperbergCircDHSP` is a named hypothesis whose
per-prime clause is realised at `p = 2` by `kuperbergCircAt_two`. -/
theorem theorem2_time_circ_side_hyps :
    U08T1.RootFindingCost U08T1.polyCosts ∧ U08T1.FourierCost U08T1.polyCosts ∧
    U08T1.PhaseCost U08T1.polyCosts ∧ U08CM.FieldCost U08CM.unitPrice 1 0 ∧
    U08CM.OracleCost U08CM.unitPrice 1 0 ∧ KuperbergCircAt 1 2 := by
  obtain ⟨hr, hf, hp⟩ := U08T1.polyCosts_hyps
  exact ⟨hr, hf, hp, by intro L; simp [U08CM.unitPrice], by intro L; simp [U08CM.unitPrice],
    kuperbergCircAt_two⟩

end U08W1
