import Mathlib
import U10R0_Iface
import U10R2_Or
import U10T1_Init

/-!
# Cells, output steps and size count for unrolling an oblivious machine

The cell set consists of the cells visited by the heads in steps `0..τ` on the input that is `false`
everywhere, together with the output cells.  The output step `k` reads the registers of the output
cell `k` that carry a symbol decoded as `true` and writes their disjunction into the output
register `k`.
-/

namespace U10R2
open U10T1 U10R

section
variable {d : ℕ} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]

/-- The cells visited by the heads in steps `0..τ` on the all-false input. -/
noncomputable def visited (T : Template d Q Γ) (n τ : ℕ) : Finset (Fin d × ℤ) :=
  (Finset.range (τ + 1)).biUnion fun t =>
    Finset.univ.image fun i => (i, (runCfg T n (fun _ => false) t).head i)

/-- The visited cells together with the output cells. -/
noncomputable def cellsOf (T : Template d Q Γ) (n τ : ℕ) : Finset (Fin d × ℤ) :=
  visited T n τ ∪ (Finset.range (2 * n)).image (T.outLoc n)

lemma cellsOf_card (T : Template d Q Γ) (n τ : ℕ) :
    (cellsOf T n τ).card ≤ d * (τ + 1) + 2 * n := by
  unfold cellsOf
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · unfold visited
    refine Finset.card_biUnion_le.trans ?_
    have : ∀ t ∈ Finset.range (τ + 1),
        (Finset.univ.image fun i : Fin d => (i, (runCfg T n (fun _ => false) t).head i)).card ≤ d :=
      fun t _ => (Finset.card_image_le).trans (by simp)
    refine (Finset.sum_le_sum this).trans ?_
    simp [mul_comm]
  · exact Finset.card_image_le.trans (by simp)

lemma head_mem_cellsOf (T : Template d Q Γ) (n τ : ℕ) (hobl : Oblivious T n τ) (x : ℕ → Bool)
    (t : ℕ) (ht : t ≤ τ) (i : Fin d) : (i, (runCfg T n x t).head i) ∈ cellsOf T n τ := by
  unfold cellsOf visited
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by omega), ?_⟩)
  rw [hobl x (fun _ => false) t ht]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma outLoc_mem_cellsOf (T : Template d Q Γ) (n τ k : ℕ) (hk : k < 2 * n) :
    T.outLoc n k ∈ cellsOf T n τ :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)

/-- The registers read by the output step `k`. -/
noncomputable def outIn (T : Template d Q Γ) (n k : ℕ) : List (Reg d Q Γ) :=
  ((Finset.univ.toList.filter (fun a : Γ => T.dec a = true)).map
    fun a => Reg.cell (T.outLoc n k).1 (T.outLoc n k).2 a)

/-- Output step `k`: the disjunction of the registers of the output cell `k` that decode to `true`. -/
noncomputable def outStep (T : Template d Q Γ) (n k : ℕ) : Step (Reg d Q Γ) where
  Ωi := outIn T n k
  Ωo := [Reg.out k]
  C := orC (outIn T n k).length
  hwf := orC_WF _
  hout := by simp [orC]

/-- All output steps. -/
noncomputable def outSteps (T : Template d Q Γ) (n : ℕ) : List (Step (Reg d Q Γ)) :=
  (List.range (2 * n)).map (outStep T n)

lemma outStep_size (T : Template d Q Γ) (n k : ℕ) :
    (outStep T n k).C.size ≤ Fintype.card Γ + 1 := by
  show (orC (outIn T n k).length).size ≤ _
  rw [orC_size]
  have : (outIn T n k).length ≤ Fintype.card Γ := by
    unfold outIn
    rw [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    simp
  omega

lemma outSteps_size (T : Template d Q Γ) (n : ℕ) :
    progSize (outSteps T n) ≤ 2 * n * (Fintype.card Γ + 1) := by
  unfold progSize outSteps
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ (Fintype.card Γ + 1) ?_).trans ?_
  · intro y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    exact outStep_size T n k
  · simp

lemma outStep_sem_ne (T : Template d Q Γ) (n k : ℕ) (V : Reg d Q Γ → Bool) {r : Reg d Q Γ}
    (hr : r ≠ Reg.out k) : (outStep T n k).sem V r = V r := by
  unfold Step.sem
  rw [if_neg]
  show ¬ r ∈ [Reg.out k]
  simpa using hr

lemma outStep_sem_self (T : Template d Q Γ) (n k : ℕ) (V : Reg d Q Γ → Bool) :
    (outStep T n k).sem V (Reg.out k) = ((outIn T n k).map V).any id := by
  unfold Step.sem
  rw [if_pos (by simp [outStep])]
  show ((orC (outIn T n k).length).eval ((outIn T n k).map V)).getD
    ([Reg.out k].idxOf (Reg.out k)) false = _
  rw [orC_eval _ _ (by simp)]
  simp

lemma progSem_cons (s : Step (Reg d Q Γ)) (P : List (Step (Reg d Q Γ))) (V : Reg d Q Γ → Bool) :
    progSem (s :: P) V = progSem P (s.sem V) := rfl

lemma progSem_append (P R : List (Step (Reg d Q Γ))) (V : Reg d Q Γ → Bool) :
    progSem (P ++ R) V = progSem R (progSem P V) := by
  simp [progSem, List.foldl_append]

lemma outs_other (T : Template d Q Γ) (n : ℕ) (ks : List ℕ) (V : Reg d Q Γ → Bool)
    {r : Reg d Q Γ} (hr : ∀ k ∈ ks, r ≠ Reg.out k) :
    progSem (ks.map (outStep T n)) V r = V r := by
  induction ks generalizing V with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, progSem_cons, ih _ (fun k' hk' => hr k' (List.mem_cons_of_mem _ hk'))]
    exact outStep_sem_ne T n k V (hr k (List.mem_cons_self))

lemma outs_value (T : Template d Q Γ) (n : ℕ) (ks : List ℕ) (hks : ks.Nodup)
    (V : Reg d Q Γ → Bool) {k : ℕ} (hk : k ∈ ks) :
    progSem (ks.map (outStep T n)) V (Reg.out k) = ((outIn T n k).map V).any id := by
  induction ks generalizing V with
  | nil => simp at hk
  | cons k0 ks ih =>
    rw [List.nodup_cons] at hks
    rw [List.map_cons, progSem_cons]
    by_cases h0 : k = k0
    · subst h0
      rw [outs_other T n ks _ (fun k' hk' e => hks.1 (by cases e; exact hk')),
        outStep_sem_self]
    · have hk' : k ∈ ks := by simpa [h0] using hk
      rw [ih hks.2 _ hk']
      congr 1
      apply List.map_congr_left
      intro r hr
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
      exact outStep_sem_ne T n k0 V (by simp)

lemma outIn_any (T : Template d Q Γ) (n k : ℕ) (V : Reg d Q Γ → Bool) (c : Cfg d Q Γ)
    (x : ℕ → Bool)
    (hV : ∀ a, V (Reg.cell (T.outLoc n k).1 (T.outLoc n k).2 a) =
      encCfg c x (Reg.cell (T.outLoc n k).1 (T.outLoc n k).2 a)) :
    ((outIn T n k).map V).any id = T.dec (c.tape (T.outLoc n k).1 (T.outLoc n k).2) := by
  unfold outIn
  rw [Bool.eq_iff_iff]
  simp only [List.map_map, List.any_eq_true, List.mem_map, List.mem_filter, Finset.mem_toList,
    Finset.mem_univ, true_and, Function.comp, id]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, hb⟩
    rw [hV a] at hb
    simp [encCfg] at hb
    rw [hb]; simpa using ha
  · intro h
    refine ⟨_, ⟨c.tape (T.outLoc n k).1 (T.outLoc n k).2, by simpa using h, rfl⟩, ?_⟩
    rw [hV]; simp [encCfg]

lemma liveRegs_length (Cells : Finset (Fin d × ℤ)) :
    (liveRegs (Q := Q) (Γ := Γ) Cells).length = Cells.card * (Fintype.card Γ + 1) + Fintype.card Q := by
  unfold liveRegs
  rw [List.length_append, List.length_flatMap]
  simp only [List.length_cons, List.length_map, Finset.length_toList, Finset.card_univ]
  simp [List.sum_const_nat, Finset.length_toList]

end

/-- The polynomial inequality behind the size bound. -/
lemma size_arith (q g d τ n : ℕ) (hq : 1 ≤ q) (hg : 1 ≤ g) :
    3 * (((d * (τ + 1) + 2 * n) * (g + 1) + q) + stepConst q g d * τ + 2 * n * (g + 1) + 2 * n)
      + 2 * n ≤ unrollConst q g d * (τ + n + 1) := by
  unfold stepConst unrollConst
  set a := q + d * g with ha
  set E := 2 ^ a with hE
  have hE1 : 1 ≤ E := Nat.one_le_two_pow
  set A := (a + 2) * (d + 1) * (g + 1) with hA
  have hA1 : a ≤ A := by
    have : 1 ≤ (d + 1) * (g + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc a ≤ (a + 2) * 1 := by omega
      _ ≤ (a + 2) * ((d + 1) * (g + 1)) := Nat.mul_le_mul_left _ this
      _ = A := by rw [hA]; ring
  have hA2 : d * (g + 1) ≤ A := by
    have : 1 ≤ a + 2 := by omega
    calc d * (g + 1) ≤ (d + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 1 * ((d + 1) * (g + 1)) := by ring
      _ ≤ (a + 2) * ((d + 1) * (g + 1)) := Nat.mul_le_mul_right _ this
      _ = A := by rw [hA]; ring
  have hA3 : g + 1 ≤ A := by
    calc g + 1 = 1 * 1 * (g + 1) := by ring
      _ ≤ (a + 2) * (d + 1) * (g + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have hA4 : q ≤ A := le_trans (by omega) hA1
  have hAE : A ≤ A * E := Nat.le_mul_of_pos_right _ hE1
  have hU : 1000 * A * E = 1000 * (A * E) := by ring
  have c1 : 3 * (d * (g + 1)) + 15 * (a * E) ≤ 1000 * A * E := by
    have : a * E ≤ A * E := Nat.mul_le_mul_right _ hA1
    nlinarith
  have c2 : 12 * (g + 1) + 8 ≤ 1000 * A * E := by nlinarith
  have c3 : 3 * (d * (g + 1)) + 3 * q ≤ 1000 * A * E := by nlinarith
  have e1 := Nat.mul_le_mul_right τ c1
  have e2 := Nat.mul_le_mul_right n c2
  have hU' : 1000 * (a + 2) * (d + 1) * (g + 1) * E = 1000 * A * E := by rw [hA]; ring
  have key : 3 * (((d * (τ + 1) + 2 * n) * (g + 1) + q) + 5 * a * E * τ + 2 * n * (g + 1) + 2 * n)
      + 2 * n = (3 * (d * (g + 1)) + 15 * (a * E)) * τ + (12 * (g + 1) + 8) * n +
        (3 * (d * (g + 1)) + 3 * q) := by ring
  rw [hU', key]
  nlinarith

end U10R2
