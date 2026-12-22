import Mathlib
import Targets.QModel
import Targets.Hyp
import U03W3_Group
import U03W3_Norm
import U03W3_Cls
import U03W3_Tail
import U03W3_Block
import U03W3_Eval

/-!
# The search-stage circuit with exact good-mass formulas

Given a solver circuit for the subgroup `F_(1,1)` and a residual instance, the search circuit prepares the uniform superposition
over the nonzero ratios `r`, runs the solver on the oracle twisted by `r`, and sets a flag when one of the six output generators
is accepted. The mass of the flag together with the ratio register is zero for every ratio when the residual subgroup lies in the
known cyclic group; otherwise it is zero for every ratio except the marked direction, where it lies between `9 / (10 (p - 1))` and
`1 / (p - 1)`.
-/

namespace U03W3
open Targets UnitriHSP U03M3 U03M2
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem goodMass_nil {n m l k : ℕ} (O : Bits m → Bits l) (fl : Fin n) (res : Fin k → Fin n) (σ : Bits k) :
    goodMass O ([] : Circ n m l) fl res σ = 0 := by
  unfold goodMass
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b = fun _ => false
  · subst hb
    simp
  · have : run O ([] : Circ n m l) (basis (fun _ => false)) b = 0 := by
      simp [run, basis, hb]
    simp [this]

/-- The probability that a generator list is accepted at the ratio `r`. -/
noncomputable def accMass {l nC : ℕ} (C : Circ nC (6 * wid p) l) (out : Fin (6 * (6 * wid p)) → Fin nC)
    (known : U4 p) (f' : U4 p → Bits l) (r : (ZMod p)ˣ) : ℝ :=
  ∑ w : Bits (6 * (6 * wid p)),
    (if accept f' known r (gensOf p w) then outProb (bitOracle (twOr f' r)) C out w else 0)

theorem outProb_nonneg {n m l k : ℕ} (O : Bits m → Bits l) (C : Circ n m l) (out : Fin k → Fin n) (w : Bits k) :
    0 ≤ outProb O C out w := by
  unfold outProb
  exact Finset.sum_nonneg fun b _ => by split_ifs <;> positivity

theorem accMass_le_one {l nC : ℕ} (C : Circ nC (6 * wid p) l) (hC : ∀ i ∈ C, i.WF)
    (out : Fin (6 * (6 * wid p)) → Fin nC) (known : U4 p) (f' : U4 p → Bits l) (r : (ZMod p)ˣ) :
    accMass C out known f' r ≤ 1 := by
  unfold accMass
  calc _ ≤ ∑ w : Bits (6 * (6 * wid p)), outProb (bitOracle (twOr f' r)) C out w :=
        Finset.sum_le_sum fun w _ => by
          split_ifs
          · exact le_rfl
          · exact outProb_nonneg _ _ _ _
    _ = 1 := sum_outProb _ C hC out

theorem accMass_nonneg {l nC : ℕ} (C : Circ nC (6 * wid p) l)
    (out : Fin (6 * (6 * wid p)) → Fin nC) (known : U4 p) (f' : U4 p → Bits l) (r : (ZMod p)ˣ) :
    0 ≤ accMass C out known f' r :=
  Finset.sum_nonneg fun w _ => by split_ifs <;> first | exact outProb_nonneg _ _ _ _ | exact le_rfl

theorem accMass_ge {l nC : ℕ} (C : Circ nC (6 * wid p) l)
    (out : Fin (6 * (6 * wid p)) → Fin nC) (known : U4 p) (f' : U4 p → Bits l) {T : Subgroup (U4 p)}
    (hf : Hides f' T) (hs : Std known) {r0 : (ZMod p)ˣ} (hd : Direction T (Subgroup.zpowers known) r0)
    (hprob : 9 / 10 ≤ probSub (bitOracle (twOr f' r0)) C out (hiddenAt T r0)) :
    9 / 10 ≤ accMass C out known f' r0 := by
  refine hprob.trans ?_
  unfold probSub accMass
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h : decodeGens p w = hiddenAt T r0
  · have hacc : accept f' known r0 (gensOf p w) :=
      accept_of_gen hf hs hd (gensOf p w) (by rw [← decodeGens_eq]; exact h)
    rw [if_pos h, if_pos hacc]
  · rw [if_neg h]
    split_ifs
    · exact outProb_nonneg _ _ _ _
    · exact le_rfl


/-- The main statement: the search circuit and its exact good-mass formulas, for a residual instance whose
input and output registers of the residual circuit are injective and disjoint. -/
theorem searchA {c0 c : ℕ} (hc : MulModCirc c0) (hp : 5 ≤ p) {l : ℕ}
    (hS : SolverCirc p c l (Fsub ((1 : ZMod p), (1 : ZMod p)))) (ro : Residual p l)
    (hR : SmallCirc c p l ro.R) (hD : ro.D.length ≤ Budget c p l)
    (hrin : Function.Injective ro.rin) (hrout : Function.Injective ro.rout)
    (hrd : ∀ a j, ro.rin a ≠ ro.rout j) :
    ∃ (n : ℕ) (A : Circ n (6 * wid p) l) (fl : Fin n) (res : Fin (wid p) → Fin n),
      (∀ i ∈ A, i.WF) ∧ Function.Injective res ∧
      n ≤ 2 * Budget c p l + (2 * wid p + 1) + Kt c0 * Bq p l + No c0 p ∧
      (∃ c₁ : ℕ, A.length ≤ c₁ * wid p ^ 2 + c₁ + (Budget c p l + Kt c0 * Bq p l +
          (Budget c p l + 7) * (2 * No c0 p + Budget c p l))) ∧
      queries A ≤ (Budget c p l + 7) * queries ro.R ∧
      ∀ (f : U4 p → Bits l) (H : Subgroup (U4 p)), ValidOut c f H (RedOut.search ro) →
        ∃ (f' : U4 p → Bits l) (T : Subgroup (U4 p)),
          Computes (bitOracle f) ro.R ro.rin ro.rout (bitOracle f') ∧ Hides f' T ∧
          Remaining T (Subgroup.zpowers ro.known) ∧ Subgroup.closure (ro.dec '' (T : Set (U4 p))) = H ∧
          (T ≤ Subgroup.zpowers ro.known → ∀ σ, goodMass (bitOracle f) A fl res σ = 0) ∧
          (¬ T ≤ Subgroup.zpowers ro.known → ∃ r : (ZMod p)ˣ,
            Direction T (Subgroup.zpowers ro.known) r ∧
            (∀ σ, σ ≠ toBitsZ p (r : ZMod p) → goodMass (bitOracle f) A fl res σ = 0) ∧
            9 / (10 * ((p : ℝ) - 1)) ≤ goodMass (bitOracle f) A fl res (toBitsZ p (r : ZMod p)) ∧
            goodMass (bitOracle f) A fl res (toBitsZ p (r : ZMod p)) ≤ 1 / ((p : ℝ) - 1)) := by
  classical
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  by_cases hstd : Std ro.known
  · obtain ⟨nC, C, out, hsm, hout, hgu⟩ := solver_guarantee hS
    obtain ⟨n, A, fl, res, hAwf, hres, hn, ⟨c₁, hlen⟩, hq, hsem⟩ :=
      search_block hc hp C hsm.2.2.2 out hout ro.known ro.R hR.2.2.2 ro.rin ro.rout hrin hrout hrd
    refine ⟨n, A, fl, res, hAwf, hres, ?_, ⟨c₁, ?_⟩, ?_, ?_⟩
    · have h1 := hsm.1
      have h2 := hR.1
      omega
    · have h1 : C.length ≤ Budget c p l := hsm.2.1
      have h2 : ro.R.length ≤ Budget c p l := hR.2.1
      have h3 : queries C ≤ Budget c p l := hsm.2.2.1
      have h4 : (queries C + 7) * (2 * No c0 p + ro.R.length) ≤
          (Budget c p l + 7) * (2 * No c0 p + Budget c p l) :=
        Nat.mul_le_mul (by omega) (by omega)
      linarith
    · rw [hq]
      exact Nat.mul_le_mul_right _ (by have := hsm.2.2.1; omega)
    · intro f H hv
      obtain ⟨-, -, -, f', hcomp, -, T, hf, hrem, hcl⟩ := hv
      refine ⟨f', T, hcomp, hf, hrem, hcl, ?_⟩
      have key := hsem f f' hcomp
      have hunit : ∀ r : (ZMod p)ˣ, goodMass (bitOracle f) A fl res (toBitsZ p (r : ZMod p)) =
          1 / ((p : ℝ) - 1) * accMass C out ro.known f' r := by
        intro r
        rw [key, wt, if_pos (validR_toBitsZ r)]
        congr 1
        unfold accMass
        refine Finset.sum_congr rfl fun w _ => ?_
        have hO : (fun z => bitOracle f' (Fo p (toBitsZ p (r : ZMod p)) z)) = bitOracle (twOr f' r) :=
          funext (bitOracle_Fo hp f' r)
        have hfb := flagB_iff hp ro.known f' r w
        rw [hO] at hfb ⊢
        by_cases ha : accept f' ro.known r (gensOf p w)
        · rw [if_pos (hfb.mpr ha), if_pos ha]
        · rw [if_neg (fun h => ha (hfb.mp h)), if_neg ha]
      have hinv : ∀ σ, ¬ ValidR p σ → goodMass (bitOracle f) A fl res σ = 0 := by
        intro σ hσ
        rw [key, wt, if_neg hσ, zero_mul]
      refine ⟨fun hle σ => ?_, fun hnle => ?_⟩
      · by_cases hv : ValidR p σ
        · obtain ⟨r, rfl⟩ := valid_exists hv
          rw [hunit]
          have : accMass C out ro.known f' r = 0 := by
            unfold accMass
            refine Finset.sum_eq_zero fun w _ => ?_
            rw [if_neg (not_accept_of_le hf hstd hle r (gensOf p w))]
          rw [this, mul_zero]
        · exact hinv σ hv
      · rcases residual_cases hp hrem with hle | ⟨r0, hd⟩
        · exact absurd hle hnle
        · refine ⟨r0, hd, fun σ hσ => ?_, ?_, ?_⟩
          · by_cases hv : ValidR p σ
            · obtain ⟨r, rfl⟩ := valid_exists hv
              rw [hunit]
              have hr : r ≠ r0 := fun h => hσ (by rw [h])
              have : accMass C out ro.known f' r = 0 := by
                unfold accMass
                refine Finset.sum_eq_zero fun w _ => ?_
                rw [if_neg (fun hacc => hr (accept_eq_dir hf hstd hd r _ hacc))]
              rw [this, mul_zero]
            · exact hinv σ hv
          · rw [hunit]
            have hge := accMass_ge C out ro.known f' hf hstd hd (hgu f' T r0 hf)
            rw [show 9 / (10 * ((p : ℝ) - 1)) = 1 / ((p : ℝ) - 1) * (9 / 10) by field_simp]
            exact mul_le_mul_of_nonneg_left hge (by positivity)
          · rw [hunit]
            have hle1 := accMass_le_one C hsm.2.2.2 out ro.known f' r0
            calc 1 / ((p : ℝ) - 1) * accMass C out ro.known f' r0 ≤ 1 / ((p : ℝ) - 1) * 1 :=
                  mul_le_mul_of_nonneg_left hle1 (by positivity)
              _ = 1 / ((p : ℝ) - 1) := mul_one _
  · refine ⟨wid p + 1, [], Fin.last (wid p), Fin.castSucc, by simp, fun a b h => Fin.castSucc_injective _ h,
      ?_, ⟨0, by simp⟩, ?_, ?_⟩
    · omega
    · simp [queries]
    · intro f H hv
      obtain ⟨-, -, -, f', hcomp, -, T, hf, hrem, hcl⟩ := hv
      have hT := eq_known_of_not_std hstd hrem
      refine ⟨f', T, hcomp, hf, hrem, hcl, fun _ σ => goodMass_nil _ _ _ _, fun hnle => absurd hT.le hnle⟩

end U03W3
