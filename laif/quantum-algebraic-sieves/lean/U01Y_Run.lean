import U01Y_Search
import QuantumSieveRun

/-!
Lean: cost model with named primitive costs.
The primitives are summand computation and reversal, field addition,
zero testing, partition decoding, reflection and register widths.
-/

namespace U01Y
noncomputable section
open Finset U01CM
open scoped Classical

def Promise (T : Test) (P : ℝ) (sol : Prop) : Prop :=
  (¬ sol → T.marks = ∅) ∧ (sol → P / 4 ≤ sample T)

theorem direct_promise (sol : Prop) : Promise (direct sol) 1 sol := by
  constructor
  · exact direct_empty
  · intro hy
    have h : sample (direct sol) = 1 := by simp [sample, hit_zero, direct, hy, Bits]
    rw [h]; norm_num

theorem fiber_density {I A : Type*} [Fintype I] [Fintype A] [Nonempty A] [DecidableEq I] [DecidableEq A]
    (D S : Finset I) (M : Finset (I × A)) (hD : D.Nonempty) (hm : M ⊆ D ×ˢ univ)
    {P : ℝ} (hp : 0 ≤ P) (hs : P * D.card ≤ S.card)
    (hf : ∀ i ∈ S, Fintype.card A ≤ 2 * (univ.filter fun a => (i,a) ∈ M).card) :
    P / 4 ≤ sample (pack (D ×ˢ univ) M) := by
  have hc := U01C2.marked_fraction M S hf
  have hc' : (S.card : ℝ) * Fintype.card A ≤ 2 * M.card := by exact_mod_cast hc
  apply pack_density _ _ (card_pos.mpr (hD.product univ_nonempty)) hm hp
  rw [card_product, card_univ, Nat.cast_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans hc'

section Circuit
open U01C11

def clean (D : RunData) (x : Bits D.b) (y : Bool) (i : ℕ) :=
  if h : i < D.b then x ⟨i,h⟩ else if i = D.b + D.ρ + D.r then y else false

def circuitMarks (D : RunData) := univ.filter fun x : Bits D.b => D.fval (clean D x false)

/-- The reversible oracle on the negative eigenstate of bit flip. -/
theorem kickback (D : RunData) (sdec : ℕ) (hd : D.Dec.size ≤ sdec)
    (ht : ∀ m, (D.T m).size ≤ D.st) (v : Vec D.b) (x : Bits D.b) (y : Bool) :
    let S := applyList D.oracle (clean D x y)
    S = clean D x (Bool.xor y (D.fval (clean D x false))) ∧
    v x * H (S (D.b + D.ρ + D.r)) true = phase (circuitMarks D) v x * H y true := by
  have he : D.fval (clean D x y) = D.fval (clean D x false) :=
    fval_congr D _ _ (fun j hj => by simp [clean, hj])
  have hs : applyList D.oracle (clean D x y) =
      clean D x (Bool.xor y (D.fval (clean D x false))) := by
    rw [D.oracle_correct (max (max sdec D.st) (2 * D.r))
      (hd.trans (by omega)) (fun m => (ht m).trans (by omega)) (by omega) (clean D x y)
      (by intros; unfold clean RunData.pool0; split_ifs <;> first | rfl | omega)
      (by intros; unfold clean; split_ifs <;> first | rfl | omega)
      (by intros; unfold clean; split_ifs <;> first | rfl | omega), he]
    funext j
    unfold xorT clean
    split_ifs <;> first | rfl | omega
  refine ⟨hs, ?_⟩
  rw [hs]
  have h : ¬ D.b + D.ρ + D.r < D.b := by omega
  have htgt (z : Bool) : clean D x z (D.b + D.ρ + D.r) = z := by simp [clean, h]
  simp only [htgt, phase, circuitMarks, mem_filter, mem_univ, true_and]
  generalize D.fval (clean D x false) = z
  cases z <;> cases y <;> simp [H]

end Circuit

section Runs
open QuantumSieveRun
variable {Ω W : Type} [Fintype Ω] [Fintype W] {L M d : ℕ}

def runs (F : Type*) [Field F] [Fintype F] (R : RunModel Ω W L M d) : Test :=
  pack univ (QuantumSieveRun.marked (F := F) R)

theorem run_promise [Nonempty Ω] (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (R : RunModel Ω W L M d) (P : ℝ) (hp : 0 < P)
    (hadm : (∃ w, R.Sol w) → AdmFrac R P) (hf : 2 * d ≤ Fintype.card F) :
    Promise (runs F R) P (∃ w, R.Sol w) := by
  constructor
  · intro hn
    rw [runs, QuantumSieveRun.marked_eq_empty (F := F) R (fun w hw => hn ⟨w, hw⟩)]
    exact pack_empty _
  · intro hy
    refine pack_density univ (QuantumSieveRun.marked (F := F) R)
      (card_pos.mpr univ_nonempty) (subset_univ _) hp.le ?_
    have h := QuantumSieveRun.marked_fraction R P (hadm hy) hf
    rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    linarith

end Runs

/-- K independent trials and a single reversible run. -/
theorem C11 {c : Parts} {B : ℕ} (h : Costs c B) (T : Test) (sol : Prop)
    (L : ℕ) (P δ : ℝ) (hp : 0 < P) (hu : P ≤ 1) (hδ : 0 < δ)
    (hr : Promise T P sol) (hb : U01Y.BBHT T P) :
    let K := ⌈Real.logb 2 (2 / δ)⌉₊
    (¬ sol → accept T P K = 0) ∧ (sol → 1 - δ / 2 ≤ accept T P K) ∧
    queries P K ≤ calls (allowance c) P K ∧
    Single (run (allowance c) L 1) B L 1 ∧
    Fits (search (allowance c) L 1 P K) B K P (2 ^ L / Real.sqrt P) := by
  intro K
  obtain ⟨hs, ha, hc⟩ := costs_spec h
  obtain ⟨he, hrest⟩ := U01CM.C11 hs ha hc L P δ hp hu hδ
  have ht := decide_test T P K sol hp hu hb hr.1 hr.2
  exact ⟨ht.2.1, fun hy => (sub_le_sub_left he 1).trans (ht.2.2 hy),
    query_bound c P K hp hu, hrest⟩

end
end U01Y
