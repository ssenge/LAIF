import PermBarrier.Construct

/-!
# Two students for which every permutation leaves many mismatched pairs
-/

namespace PermBarrier

variable {m M : ℕ}

lemma same_type_card_le {h : ℕ} (hh : 0 < h) (hc0 : 0 + h ≤ M) (hch : h + h ≤ M)
    (σ : Equiv.Perm (Fin m)) :
    (Finset.univ.filter fun i : Fin m =>
      tyg M m 0 h hh hc0 i = tyg M m h h hh hch (σ i)).card ≤ M := by
  classical
  set tA := tyg M m 0 h hh hc0 with htA
  set tB := tyg M m h h hh hch with htB
  set S := Finset.univ.filter fun i : Fin m => tA i = tB (σ i) with hS
  have hfib := Finset.card_eq_sum_card_fiberwise (f := tA) (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  calc ∑ j ∈ (Finset.univ : Finset (Fin M)), (S.filter fun i => tA i = j).card
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin M)), 1 := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.card_le_one.mpr
        intro a ha b hb
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        by_cases hj : h ≤ j.1
        · have := fib_tyg_le_one_zero (m := m) hh hc0 j hj
          unfold fib at this
          exact Finset.card_le_one.mp this a (by simpa [htA] using ha.2) b (by simpa [htA] using hb.2)
        · have hj' : j.1 < h := not_le.mp hj
          have := fib_tyg_le_one_h (m := m) hh hch j hj'
          unfold fib at this
          have h1 := Finset.card_le_one.mp this (σ a)
            (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ha.1.symm.trans ha.2)
            (σ b) (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb.1.symm.trans hb.2)
          exact σ.injective h1
    _ = M := by simp

lemma exists_students (hM : 2 ≤ M) (hm : 2 * M ≤ m) :
    ∃ (A B : Student m M) (K : ℕ), 0 < K ∧ K * M ≤ 6 * (m - M) ∧ (∀ i, 1 / (K : ℝ) ≤ A.r i) ∧
      (∀ i, 1 / (K : ℝ) ≤ B.r i) ∧
      ∀ σ : Equiv.Perm (Fin m), m - M ≤ (Finset.univ.filter fun i => A.ty i ≠ B.ty (σ i)).card := by
  classical
  set h := M / 2 with hhdef
  have hh : 0 < h := by omega
  have hc0 : 0 + h ≤ M := by omega
  have hch : h + h ≤ M := by omega
  have hmM : M ≤ m := by omega
  have sA := tyg_surj (m := m) hh hc0 hmM
  have sB := tyg_surj (m := m) hh hch hmM
  set K := (m - M) / h + 2 with hK
  refine ⟨studentOfTy _ sA, studentOfTy _ sB, K, Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_add_left _ _), ?_, ?_, ?_, ?_⟩
  · have h1 : (m - M) / h * h ≤ m - M := Nat.div_mul_le_self _ _
    have h2 : K * h ≤ 2 * (m - M) := by
      have : K * h = (m - M) / h * h + 2 * h := by rw [hK]; ring
      omega
    have h3 : M ≤ 3 * h := by omega
    calc K * M ≤ K * (3 * h) := Nat.mul_le_mul_left _ h3
      _ = 3 * (K * h) := by ring
      _ ≤ 3 * (2 * (m - M)) := Nat.mul_le_mul_left _ h2
      _ = 6 * (m - M) := by ring
  · exact fun i => studentOfTy_r_ge sA (fun j => fib_tyg_le hh hc0 j) i
  · exact fun i => studentOfTy_r_ge sB (fun j => fib_tyg_le hh hch j) i
  · intro σ
    have hs := same_type_card_le (m := m) hh hc0 hch σ
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i => tyg M m 0 h hh hc0 i = tyg M m h h hh hch (σ i))
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change m - M ≤ (Finset.univ.filter fun i => ¬ (tyg M m 0 h hh hc0 i = tyg M m h h hh hch (σ i))).card
    omega

end PermBarrier
