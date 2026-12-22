import Mathlib
import Targets.QModel
import Targets.Hyp
import U03W3_Group
import U03W3_Norm
import U03W3_Cls
import U03W3_Tail
import U03W3_Block

/-!
# Evaluation of the flag event

For the ratio register holding the residue `r`, the event that the tail sets the flag for the output string `w` of the
solver is exactly the acceptance of the six generators read from `w` at the ratio `r`.
-/

namespace U03W3
open Targets UnitriHSP U03M3 U03M2
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem encodeU_one : encodeU (1 : U4 p) = fun _ => false := by
  funext i
  have h : coords (1 : U4 p) = [0, 0, 0, 0, 0, 0] := rfl
  rw [encodeU, h]
  have : ∀ k : ℕ, ([0, 0, 0, 0, 0, 0] : List (ZMod p)).getD k 0 = 0 := by
    intro k
    rcases k with _ | _ | _ | _ | _ | _ | k <;> simp
  rw [this]
  simp

theorem cand_one (r : (ZMod p)ˣ) : cand r (1 : U4 p) = 1 := by
  have h1 : (1 : U4 p).b1 = 0 := rfl
  have h2 : (1 : U4 p).z = 0 := rfl
  have h3 : (1 : U4 p).c2 = 0 := rfl
  have h4 : (1 : U4 p).b2 = 0 := rfl
  have h5 : (1 : U4 p).c1 = 0 := rfl
  have h6 : (1 : U4 p).a = 0 := rfl
  apply U4.ext <;> simp only [cand, sigma, h1, h2, h3, h4, h5, h6, zero_div]

theorem decodeU_congr (x y : ℕ → Bool) (h : ∀ q < 6 * wid p, x q = y q) : decodeU p x = decodeU p y := by
  unfold decodeU
  have hc : ∀ j : ℕ, j < 6 → ((∑ i : Fin (wid p), if x (j * wid p + i) then 2 ^ (i : ℕ) else 0 : ℕ) : ZMod p) =
      ((∑ i : Fin (wid p), if y (j * wid p + i) then 2 ^ (i : ℕ) else 0 : ℕ) : ZMod p) := by
    intro j hj
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : j * wid p + i < 6 * wid p := by
      have := i.2
      nlinarith
    rw [h _ this]
  show (⟨_, _, _, _, _, _⟩ : U4 p) = ⟨_, _, _, _, _, _⟩
  congr 1
  · exact hc 0 (by norm_num)
  · exact hc 1 (by norm_num)
  · exact hc 2 (by norm_num)
  · exact hc 3 (by norm_num)
  · exact hc 4 (by norm_num)
  · exact hc 5 (by norm_num)

theorem gensOf_eq (w : Bits (6 * (6 * wid p))) (i : Fin 6) :
    gensOf p w i = decodeU p (getBit (blkOf w i)) := by
  unfold gensOf
  apply decodeU_congr
  intro q hq
  have hi := i.2
  have h1 : (i : ℕ) * (6 * wid p) + q < 6 * (6 * wid p) := by nlinarith
  simp only [getBit, hq, h1, dite_true, blkOf]
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv]
  ring


theorem flagB_iff (hp : 5 ≤ p) {l : ℕ} (known : U4 p) (f' : U4 p → Bits l) (r : (ZMod p)ˣ)
    (w : Bits (6 * (6 * wid p))) :
    flagB known (fun z => bitOracle f' (Fo p (toBitsZ p (r : ZMod p)) z)) (toBitsZ p (r : ZMod p)) w = true ↔
      accept f' known r (gensOf p w) := by
  have hO : (fun z => bitOracle f' (Fo p (toBitsZ p (r : ZMod p)) z)) = bitOracle (twOr f' r) :=
    funext (bitOracle_Fo hp f' r)
  rw [hO]
  unfold flagB accept
  rw [decide_eq_true_iff]
  refine exists_congr fun i => ?_
  have hg := gensOf_eq w i
  have h1 : acceptBit p (toBitsZ p (r : ZMod p)) (blkOf w i) (encodeU known) =
      acceptBit p (toBitsZ p (r : ZMod p)) (encodeU (gensOf p w i)) (encodeU known) := by
    unfold acceptBit
    simp only [decodeU_encodeU, hg]
  have h2 : acceptBit p (toBitsZ p (r : ZMod p)) (encodeU (gensOf p w i)) (encodeU known) = true ↔
      inF (r : ZMod p) (cand r (gensOf p w i)) ∧ ¬ inKnown known (cand r (gensOf p w i)) :=
    acceptBit_iff r (gensOf p w i) known
  have h3 : bitOracle (twOr f' r) (fun _ => false) = f' 1 := by
    rw [← encodeU_one (p := p), bitOracle_encodeU]
    show f' (cand r 1) = f' 1
    rw [cand_one]
  have h4 : bitOracle (twOr f' r) (nrmF p (blkOf w i)) = f' (cand r (gensOf p w i)) := by
    unfold nrmF
    rw [← hg, bitOracle_encodeU]
    rfl
  rw [h1, h2, h3, h4]
  tauto


theorem natOfBits_succ {w : ℕ} (σ : Bits (w + 1)) :
    natOfBits σ = natOfBits (fun i : Fin w => σ i.castSucc) + (if σ (Fin.last w) then 2 ^ w else 0) := by
  unfold natOfBits
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_last]

theorem natOfBits_lt : ∀ (w : ℕ) (σ : Bits w), natOfBits σ < 2 ^ w
  | 0, σ => by simp [natOfBits]
  | w + 1, σ => by
    rw [natOfBits_succ]
    have := natOfBits_lt w (fun i : Fin w => σ i.castSucc)
    rw [pow_succ]
    split_ifs <;> omega

theorem natOfBits_inj : ∀ (w : ℕ) (σ τ : Bits w), natOfBits σ = natOfBits τ → σ = τ
  | 0, σ, τ, _ => funext fun i => i.elim0
  | w + 1, σ, τ, h => by
    rw [natOfBits_succ, natOfBits_succ] at h
    have h1 := natOfBits_lt w (fun i : Fin w => σ i.castSucc)
    have h2 := natOfBits_lt w (fun i : Fin w => τ i.castSucc)
    have hl : σ (Fin.last w) = τ (Fin.last w) := by
      by_cases a : σ (Fin.last w) = true <;> by_cases b : τ (Fin.last w) = true <;> simp [a, b] at h ⊢ <;> omega
    rw [hl] at h
    have h3 : natOfBits (fun i : Fin w => σ i.castSucc) = natOfBits (fun i : Fin w => τ i.castSucc) := by
      split_ifs at h <;> omega
    have := natOfBits_inj w _ _ h3
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hl
    · exact congrFun this j

theorem natOfBits_toBitsZ (z : ZMod p) : natOfBits (toBitsZ p z) = z.val := by
  have h := natOfBits_toBitsNat (wid p) z.val
  rw [Nat.mod_eq_of_lt (val_lt_two_pow_wid p z)] at h
  exact h

theorem validR_toBitsZ (r : (ZMod p)ˣ) : ValidR p (toBitsZ p (r : ZMod p)) := by
  unfold ValidR
  rw [natOfBits_toBitsZ]
  refine ⟨?_, ZMod.val_lt _⟩
  have : (r : ZMod p) ≠ 0 := r.ne_zero
  have := (ZMod.val_ne_zero (r : ZMod p)).mpr this
  omega

theorem valid_exists {σ : Bits (wid p)} (h : ValidR p σ) :
    ∃ r : (ZMod p)ˣ, σ = toBitsZ p (r : ZMod p) := by
  have hn : ((natOfBits σ : ℕ) : ZMod p).val = natOfBits σ := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h.2]
  have hne : ((natOfBits σ : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, ZMod.val_zero] at hn
    have := h.1
    omega
  refine ⟨Units.mk0 _ hne, ?_⟩
  apply natOfBits_inj
  rw [natOfBits_toBitsZ]
  simp [hn]

end U03W3
