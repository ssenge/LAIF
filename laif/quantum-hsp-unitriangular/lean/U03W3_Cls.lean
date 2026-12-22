import Mathlib
import Targets.QModel
import Targets.Hyp
import U03M3_Main
import U03W3_Group
import Units.T04_Codec

/-!
# Classical building blocks of the search stage

Closure lemmas for reversible classical circuits with clean ancillas: fixing part of the input to a
constant, a multiplexer that outputs a string of ones when a control bit is zero, and the disjunction
of a family of bits. Each is computed with size linear in the number of registers involved.
-/

namespace U03W3
open Targets UnitriHSP U03M3
open scoped Classical

section Closure
variable {κ0 ι κ : Type*} [Fintype κ0] [Fintype ι] [Fintype κ]

/-- Fixing a part of the input to a constant. -/
theorem Cap_fix {F : (κ0 ⊕ ι → Bool) → (κ → Bool)} {n L : ℕ} (hF : Cap F n L) (c : κ0 → Bool) :
    Cap (fun v : ι → Bool => F (Sum.elim c v))
      (n + 8 * (Fintype.card ι + Fintype.card κ0 + Fintype.card κ))
      (L + 2 * Fintype.card κ0 + 4 * Fintype.card ι) := by
  have h1 : Cap (fun (_ : ι → Bool) => c) (Fintype.card ι + Fintype.card κ0) (Fintype.card κ0) := Cap.const c
  have h2 : Cap (fun v : ι → Bool => v ∘ (id : ι → ι)) (Fintype.card ι + Fintype.card ι)
      (2 * Fintype.card ι) := Cap.wire id
  have h3 := Cap.pair h1 h2
  have h4 := Cap.comp h3 hF
  refine (h4.congr ?_).mono ?_ ?_
  · funext v; simp [Function.comp]
  · simp only [Fintype.card_sum]; omega
  · omega

end Closure

/-- Multiplexer: output the string `t` if the control bit is set and a string of ones otherwise. -/
theorem Cap_mux (k : ℕ) :
    Cap (fun (v : Unit ⊕ Fin k → Bool) (j : Fin k) => v (Sum.inr j) || !v (Sum.inl ()))
      (1 + k + k) (3 * k) := by
  have := Cap.blocks (ι := Unit ⊕ Fin k) (κ := Fin k)
    (F := fun (v : Unit ⊕ Fin k → Bool) (j : Fin k) => v (Sum.inr j) || !v (Sum.inl ())) 3
    (fun inp out j => [CG.x (out j), CG.cnot (inp (Sum.inl ())) (out j),
      CG.ccx (inp (Sum.inl ())) (inp (Sum.inr j)) (out j)])
    (fun _ _ _ => by simp)
    (fun inp out hi ho hd j g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · simp [CG.WF]
      · exact hd _ _
      · refine ⟨fun h => ?_, hd _ _, hd _ _⟩
        have := hi h; simp at this)
    (fun inp out hi ho hd j b => by
      have h1 : inp (Sum.inl ()) ≠ out j := hd _ _
      have h2 : inp (Sum.inr j) ≠ out j := hd _ _
      simp only [effC, CG.eff, List.foldl_cons, List.foldl_nil]
      funext q
      by_cases hq : q = out j
      · subst hq
        simp [Function.update_of_ne h1, Function.update_of_ne h2]
        cases b (inp (Sum.inl ())) <;> cases b (inp (Sum.inr j)) <;> cases b (out j) <;> simp
      · simp [Function.update_of_ne hq])
  simpa using this

/-- Size parameter of the classical circuits. -/
def Bq (p l : ℕ) : ℕ := wid p ^ 2 + wid p + l + 1

theorem W_le_Bq (p l : ℕ) : wid p ≤ Bq p l := by unfold Bq; omega
theorem Wsq_le_Bq (p l : ℕ) : wid p ^ 2 ≤ Bq p l := by unfold Bq; omega
theorem l_le_Bq (p l : ℕ) : l ≤ Bq p l := by unfold Bq; omega
theorem one_le_Bq (p l : ℕ) : 1 ≤ Bq p l := by unfold Bq; omega

section Fns
variable (p : ℕ) [Fact p.Prime]

/-- Re-encoding after reduction of the limbs of a bit string. -/
noncomputable def nrmF (z : Bits (6 * wid p)) : Bits (6 * wid p) := encodeU (decodeU p (getBit z))

/-- The string `z` is the encoding of a group element. -/
noncomputable def validF (z : Bits (6 * wid p)) : Unit → Bool := fun _ => decide (nrmF p z = z)

/-- The lookup of the twisted oracle: the twist of a valid string, and a string of ones otherwise. -/
noncomputable def oraF (v : Fin (wid p + 6 * wid p) → Bool) : Fin (6 * wid p) → Bool :=
  fun j => encodeU (twist (natOfBits (fun j => v (Fin.castAdd _ j)) : ZMod p)
      (decodeU p (getBit (fun j => v (Fin.natAdd _ j))))) j || !(nrmF p (fun j => v (Fin.natAdd _ j)) = (fun j => v (Fin.natAdd _ j)) : Bool)

theorem twist_one (g : U4 p) : twist (1 : ZMod p) g = g := by
  simp [twist]

theorem natOfBits_onesB (hp : 5 ≤ p) : ((natOfBits (onesB p) : ℕ) : ZMod p) = 1 := lmb_onesB p hp

/-- Sizes of the normaliser, validity test and lookup circuits. -/
def Nn (c p : ℕ) : ℕ := (twC c + 600) * (wid p ^ 2 + 1)

theorem Cap_nrm {c : ℕ} (hc : MulModCirc c) (hp : 5 ≤ p) :
    Cap (ι := Fin (6 * wid p)) (κ := Fin (6 * wid p)) (nrmF p) (Nn c p) (Nn c p) := by
  have h0 := twFn_cap hc p hp
  have h1 := Cap.reindex (finSumFinEquiv.symm : Fin (wid p + 6 * wid p) ≃ Fin (wid p) ⊕ Fin (6 * wid p))
    (Equiv.refl (Fin (6 * wid p))) h0
  have h2 := Cap_fix h1 (onesB p)
  have hl := wid_le_sq p
  refine (h2.congr ?_).mono ?_ ?_
  · funext v
    simp only [Function.comp_apply, Equiv.refl_symm, Equiv.refl_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr]
    rw [natOfBits_onesB p hp, twist_one]
    rfl
  · simp only [Fintype.card_sum, Fintype.card_fin, Nn]; nlinarith
  · simp only [Fintype.card_sum, Fintype.card_fin, Nn]; nlinarith

/-- Size of the validity test. -/
def Nv (c p : ℕ) : ℕ := (2 * twC c + 2000) * (wid p ^ 2 + 1)

theorem Cap_valid {c : ℕ} (hc : MulModCirc c) (hp : 5 ≤ p) :
    Cap (ι := Fin (6 * wid p)) (κ := Unit) (validF p) (Nv c p) (Nv c p) := by
  have h1 := Cap_nrm p hc hp
  have h2 : Cap (fun v : Fin (6 * wid p) → Bool => v ∘ (id : Fin (6 * wid p) → Fin (6 * wid p)))
      (6 * wid p + 6 * wid p) (2 * (6 * wid p)) := by
    simpa using Cap.wire (ι := Fin (6 * wid p)) (κ := Fin (6 * wid p)) id
  have h3 := Cap.pair h1 h2
  have h4 := Cap.comp h3 (Cap.eq (6 * wid p))
  have hl := wid_le_sq p
  refine (h4.congr ?_).mono ?_ ?_
  · funext v u
    simp only [Function.comp_apply, eqF, validF, Sum.elim_comp_inl, Sum.elim_comp_inr, Function.comp_id]
    exact decide_eq_decide.mpr Iff.rfl
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Nn, Nv]; nlinarith
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Nn, Nv]; nlinarith

/-- Size of the lookup circuit. -/
def No (c p : ℕ) : ℕ := (8 * twC c + 20000) * (wid p ^ 2 + 1)

theorem Cap_ora {c : ℕ} (hc : MulModCirc c) (hp : 5 ≤ p) :
    Cap (ι := Fin (wid p + 6 * wid p)) (κ := Fin (6 * wid p)) (oraF p) (No c p) (No c p) := by
  have h1 := Cap.pre (Fin.natAdd (wid p) : Fin (6 * wid p) → Fin (wid p + 6 * wid p)) (Cap_valid p hc hp)
  have h2 := twFn_cap hc p hp
  have h3 := Cap.pair h1 h2
  have h4 := Cap.comp h3 (Cap_mux (6 * wid p))
  have hl := wid_le_sq p
  refine (h4.congr ?_).mono ?_ ?_
  · funext v j
    simp only [Function.comp_apply, oraF, validF]
    rfl
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Nv, No]; nlinarith [Nat.zero_le (twC c)]
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Nv, No]; nlinarith [Nat.zero_le (twC c)]

end Fns


section Sem
variable {p : ℕ} [Fact p.Prime]

theorem wid_pos' (hp : 5 ≤ p) : 1 ≤ wid p := wid_pos p hp

theorem ones_not_enc (hp : 5 ≤ p) (x : U4 p) : encodeU x ≠ fun _ => true := by
  intro h
  have hW := wid_pos' (p := p) hp
  have hb : ∀ k : ℕ, k < wid p → ((coords x).getD 0 0).val.testBit k = true := by
    intro k hk
    have := congrFun h ⟨k, by omega⟩
    have e1 : k / wid p = 0 := Nat.div_eq_of_lt hk
    have e2 : k % wid p = k := Nat.mod_eq_of_lt hk
    simpa [encodeU, e1, e2] using this
  have h1 : ((coords x).getD 0 0).val < p := ZMod.val_lt _
  have h2 : p < 2 ^ wid p := Nat.lt_size_self p
  have h3 : ((coords x).getD 0 0).val < 2 ^ wid p := val_lt_two_pow_wid p _
  generalize ((coords x).getD 0 0).val = v at hb h1 h3
  have hv : v = 2 ^ wid p - 1 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hk : k < wid p
    · simp [hk, hb k hk]
    · have h4 : 2 ^ wid p ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp [hk, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h3 h4)]
  omega

theorem nrmF_enc (x : U4 p) : nrmF p (encodeU x) = encodeU x := by
  unfold nrmF; rw [decodeU_encodeU]

theorem valid_iff (z : Bits (6 * wid p)) : nrmF p z = z ↔ ∃ x, encodeU x = z := by
  constructor
  · intro h; exact ⟨decodeU p (getBit z), h⟩
  · rintro ⟨x, rfl⟩; exact nrmF_enc x


/-- The lookup function of the substitution, with the ratio register and the string register. -/
noncomputable def Fo (p : ℕ) [Fact p.Prime] (ρ : Bits (wid p)) (z : Bits (6 * wid p)) : Bits (6 * wid p) :=
  oraF p (Fin.append ρ z)

theorem Fo_eq (ρ : Bits (wid p)) (z : Bits (6 * wid p)) :
    Fo p ρ z = fun j => encodeU (twist (natOfBits ρ : ZMod p) (decodeU p (getBit z))) j ||
      !(decide (nrmF p z = z)) := by
  unfold Fo oraF
  simp only [Fin.append_left, Fin.append_right]

theorem bitOracle_ones (hp : 5 ≤ p) {l : ℕ} (f : U4 p → Bits l) :
    bitOracle f (fun _ => true) = fun _ => false := by
  unfold bitOracle
  rw [dif_neg]
  rintro ⟨g, hg⟩
  exact ones_not_enc hp g hg

/-- The substituted oracle at a valid ratio is exactly the oracle of the twisted function. -/
theorem bitOracle_Fo (hp : 5 ≤ p) {l : ℕ} (f' : U4 p → Bits l) (r : (ZMod p)ˣ) (z : Bits (6 * wid p)) :
    bitOracle f' (Fo p (toBitsZ p (r : ZMod p)) z) = bitOracle (twOr f' r) z := by
  by_cases hv : ∃ x, encodeU x = z
  · obtain ⟨x, rfl⟩ := hv
    have h1 : nrmF p (encodeU x) = encodeU x := nrmF_enc x
    rw [Fo_eq]
    simp only [h1, decide_true, Bool.not_true, Bool.or_false]
    have h2 : ((natOfBits (toBitsZ p (r : ZMod p)) : ℕ) : ZMod p) = (r : ZMod p) := lmb_toBitsZ _
    rw [h2, decodeU_encodeU, bitOracle_encodeU, bitOracle_encodeU, twist_eq_sigma]
    rfl
  · have h1 : ¬ nrmF p z = z := fun h => hv ((valid_iff z).mp h)
    rw [Fo_eq]
    have : (fun j => encodeU (twist (natOfBits (toBitsZ p (r : ZMod p)) : ZMod p)
        (decodeU p (getBit z))) j || !(decide (nrmF p z = z))) = fun _ => true := by
      funext j; simp [h1]
    rw [this, bitOracle_ones hp]
    unfold bitOracle
    rw [dif_neg hv]


end Sem

section Flag
variable (p : ℕ) [Fact p.Prime] (l : ℕ)

/-- Inputs of the flag function: the ratio, six generator strings and seven label strings. -/
abbrev FIn (p l : ℕ) [Fact p.Prime] := Fin (wid p) ⊕ ((Fin 6 × Fin (6 * wid p)) ⊕ (Fin 7 × Fin l))

variable {p l}

def ratBits (v : FIn p l → Bool) : Bits (wid p) := fun j => v (Sum.inl j)
def genBits (v : FIn p l → Bool) (i : Fin 6) : Bits (6 * wid p) := fun j => v (Sum.inr (Sum.inl (i, j)))
def labBits (v : FIn p l → Bool) (k : Fin 7) : Bits l := fun j => v (Sum.inr (Sum.inr (k, j)))

/-- One term of the flag: acceptance of generator `i` and equality of the labels. -/
noncomputable def termF (known : U4 p) (i : Fin 6) (v : FIn p l → Bool) : Unit → Bool := fun _ =>
  acceptBit p (ratBits v) (genBits v i) (encodeU known) && decide (labBits v 0 = labBits v i.succ)

/-- The flag: some generator is accepted with equal labels. -/
noncomputable def flagF (known : U4 p) (v : FIn p l → Bool) : Unit → Bool := fun _ =>
  decide (∃ i : Fin 6, termF known i v () = true)

/-- Fixing the right part of the input to a constant. -/
theorem Cap_fixR {κ0 ι κ : Type*} [Fintype κ0] [Fintype ι] [Fintype κ] {F : (ι ⊕ κ0 → Bool) → (κ → Bool)}
    {n L : ℕ} (hF : Cap F n L) (c : κ0 → Bool) :
    Cap (fun v : ι → Bool => F (Sum.elim v c))
      (n + 8 * (Fintype.card ι + Fintype.card κ0 + Fintype.card κ))
      (L + 2 * Fintype.card κ0 + 4 * Fintype.card ι) := by
  have h1 : Cap (fun (_ : ι → Bool) => c) (Fintype.card ι + Fintype.card κ0) (Fintype.card κ0) := Cap.const c
  have h2 : Cap (fun v : ι → Bool => v ∘ (id : ι → ι)) (Fintype.card ι + Fintype.card ι)
      (2 * Fintype.card ι) := Cap.wire id
  have h3 := Cap.pair h2 h1
  have h4 := Cap.comp h3 hF
  refine (h4.congr ?_).mono ?_ ?_
  · funext v; simp [Function.comp]
  · simp only [Fintype.card_sum]; omega
  · omega

/-- Disjunction of six bits. -/
theorem Cap_or6 :
    Cap (fun (t : Fin 6 → Bool) (_ : Unit) => decide (∃ i, t i = true)) (200) (200) := by
  have h2 : Cap (fun v : Fin 6 → Bool => v ∘ (id : Fin 6 → Fin 6)) (12) (12) := by
    simpa using Cap.wire (ι := Fin 6) (κ := Fin 6) id
  have h1 : Cap (fun (_ : Fin 6 → Bool) => (fun _ : Fin 6 => false)) (12) (6) := by
    simpa using Cap.const (ι := Fin 6) (κ := Fin 6) (fun _ => false)
  have h3 := Cap.pair h2 h1
  have h4 := Cap.comp h3 (Cap.eq 6)
  have h5 : Cap (fun (v : Unit → Bool) (u : Unit) => xor (v (id u)) true) 2 2 := by
    simpa using Cap.wireN (ι := Unit) (κ := Unit) id (fun _ => true)
  have h6 := Cap.comp h4 h5
  refine (h6.congr ?_).mono ?_ ?_
  · funext t u
    simp only [Function.comp_apply, eqF, Sum.elim_comp_inl, Sum.elim_comp_inr, Function.comp_id, id]
    by_cases h : ∃ i, t i = true
    · have : ¬ t = fun _ => false := by
        rintro rfl; obtain ⟨i, hi⟩ := h; simp at hi
      simp [h, this]
    · have : t = fun _ => false := by
        funext i; by_contra hne; exact h ⟨i, by simpa using hne⟩
      simp [h, this]
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  · norm_num


/-- Size of one term of the flag. -/
def Nt (c p l : ℕ) : ℕ := (16 * KAC * (c + 1) + 10000) * Bq p l

theorem Cap_acc_fixed {c : ℕ} (hc : MulModCirc c) (hp : 5 ≤ p) (known : U4 p) :
    Cap (fun (v : Fin (wid p) ⊕ (Fin 6 × Fin (wid p)) → Bool) =>
        accFn p (Sum.elim v (fun kj => encodeU known (finProdFinEquiv kj))))
      (KAC * (c * wid p ^ 2 + c + wid p + 1) + 8 * (7 * wid p + 6 * wid p + 1))
      (KAC * (c * wid p ^ 2 + c + wid p + 1) + 2 * (6 * wid p) + 4 * (7 * wid p)) := by
  have h := Cap_fixR (accFn_lc p hc hp : Cap (accFn p) _ _) (fun kj : Fin 6 × Fin (wid p) =>
    encodeU known (finProdFinEquiv kj))
  refine h.mono ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; nlinarith
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; nlinarith


/-- Reading the accepting inputs from the flag inputs. -/
def phiAcc (i : Fin 6) : Fin (wid p) ⊕ (Fin 6 × Fin (wid p)) → FIn p l :=
  Sum.elim (fun j => Sum.inl j) (fun kj => Sum.inr (Sum.inl (i, finProdFinEquiv kj)))

/-- Reading the two labels to compare. -/
def psiEq (i : Fin 6) : Fin l ⊕ Fin l → FIn p l :=
  Sum.elim (fun j => Sum.inr (Sum.inr (0, j))) (fun j => Sum.inr (Sum.inr (i.succ, j)))

theorem Cap_term {c : ℕ} (hc : MulModCirc c) (hp : 5 ≤ p) (known : U4 p) (i : Fin 6) :
    Cap (termF (l := l) known i) (Nt c p l) (Nt c p l) := by
  have h1 := Cap.pre (phiAcc (p := p) (l := l) i) (Cap_acc_fixed hc hp known)
  have h2 := Cap.pre (psiEq (p := p) (l := l) i) (Cap.eq l)
  have h3 := Cap.pair h1 h2
  have h4 := Cap.comp h3 Cap.and2
  have hl := wid_le_sq p
  refine (h4.congr ?_).mono ?_ ?_
  · funext v u
    simp only [Function.comp_apply, termF, Sum.elim_inl, Sum.elim_inr]
    rw [accFn_eq p hp]
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, phiAcc, Equiv.apply_symm_apply, eqF]
    unfold ratBits genBits labBits psiEq
    congr 1
  · unfold Nt Bq
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.zero_le (KAC * c * wid p ^ 2), Nat.zero_le (KAC * c), Nat.zero_le (KAC * wid p ^ 2), Nat.zero_le (KAC * wid p), Nat.zero_le (KAC * l), Nat.zero_le (KAC * c * wid p), Nat.zero_le (KAC * c * l), Nat.zero_le KAC]
  · unfold Nt Bq
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.zero_le (KAC * c * wid p ^ 2), Nat.zero_le (KAC * c), Nat.zero_le (KAC * wid p ^ 2), Nat.zero_le (KAC * wid p), Nat.zero_le (KAC * l), Nat.zero_le (KAC * c * wid p), Nat.zero_le (KAC * c * l), Nat.zero_le KAC]


/-- Size of the flag circuit. -/
def Nf (c p l : ℕ) : ℕ := (200 * KAC * (c + 1) + 200000) * Bq p l

theorem Cap_flag {c : ℕ} (hc : MulModCirc c) (hp : 5 ≤ p) (known : U4 p) :
    Cap (flagF (l := l) known) (Nf c p l) (Nf c p l) := by
  have h1 := Cap.par (S := Fin 6) (κ0 := Unit) (F := fun (i : Fin 6) => termF (l := l) known i)
    (fun i => Cap_term hc hp known i)
  have h2 := Cap.reindex (Equiv.prodUnique (Fin 6) Unit).symm (Equiv.refl Unit) Cap_or6
  have h3 := Cap.comp h1 h2
  have hl := wid_le_sq p
  refine (h3.congr ?_).mono ?_ ?_
  · funext v u
    simp only [Function.comp_apply, flagF, Equiv.refl_symm, Equiv.refl_apply]
    simp
    rfl
  · unfold Nf Nt Bq
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.zero_le (KAC * c * wid p ^ 2), Nat.zero_le (KAC * c), Nat.zero_le (KAC * wid p ^ 2), Nat.zero_le (KAC * wid p), Nat.zero_le (KAC * l), Nat.zero_le (KAC * c * wid p), Nat.zero_le (KAC * c * l), Nat.zero_le KAC]
  · unfold Nf Nt Bq
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.zero_le (KAC * c * wid p ^ 2), Nat.zero_le (KAC * c), Nat.zero_le (KAC * wid p ^ 2), Nat.zero_le (KAC * wid p), Nat.zero_le (KAC * l), Nat.zero_le (KAC * c * wid p), Nat.zero_le (KAC * c * l), Nat.zero_le KAC]

end Flag




end U03W3
