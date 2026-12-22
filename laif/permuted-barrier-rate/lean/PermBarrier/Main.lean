import PermBarrier.Defs
import PermBarrier.Bounds
import PermBarrier.Zero
import PermBarrier.Large

/-!
# The barrier after permutation is the square of an assignment cost, up to constants
-/

open MeasureTheory

namespace PermBarrier

theorem sphereLaw_isProbability {d : ℕ} (hd : 1 ≤ d) : IsProbabilityMeasure (sphereLaw d) :=
  sphereLaw_isProbability' hd

/-- The students are global minima: their loss is zero, and the loss is never negative. -/
theorem loss_student {d m M : ℕ} (h : M ≤ d) (A : Student m M) : loss h (A.weights h) = 0 := by
  unfold loss
  simp [net_student h A]
theorem loss_nonneg {d m M : ℕ} (h : M ≤ d) (W : Fin m → EuclideanSpace ℝ (Fin d)) : 0 ≤ loss h W := by
  unfold loss
  exact mul_nonneg (by norm_num) (integral_nonneg (fun x => sq_nonneg _))

/-- **Theorem 1**, for any two students and every permutation. -/
theorem barrier_bounds {d m M : ℕ} (hM : 2 ≤ M) (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) :
    cost A B σ ^ 2 / (1000 * d) ≤ barrier h A B σ ∧ barrier h A B σ ≤ cost A B σ ^ 2 / d := by
  haveI : NeZero d := ⟨by omega⟩
  have hb : barrier h A B σ = ⨆ t : Set.Icc (0 : ℝ) 1, loss h (pathW h A B σ (t : ℝ)) := rfl
  have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 => loss h (pathW h A B σ (t : ℝ))) :=
    ⟨cost A B σ ^ 2 / d, by rintro _ ⟨t, rfl⟩; exact loss_path_le h A B σ t.2⟩
  haveI : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  refine ⟨?_, ?_⟩
  · rw [hb]
    exact le_trans (loss_half_ge h A B σ)
      (le_ciSup_of_le hbdd ⟨1 / 2, by norm_num, by norm_num⟩ le_rfl)
  · rw [hb]
    exact ciSup_le (fun t => loss_path_le h A B σ t.2)

/-- The lower bound on the cost by counting: `t (n - N_t)`, with `n` mismatched pairs and `N_t` neurons of mass below `t`. -/
theorem cost_lower {m M : ℕ} (A B : Student m M) (σ : Equiv.Perm (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    t * (((Finset.univ.filter fun i => A.ty i ≠ B.ty (σ i)).card : ℝ) - (Finset.univ.filter fun i => A.r i < t).card
      - (Finset.univ.filter fun i => B.r i < t).card) ≤ cost A B σ := by
  classical
  set Mis := Finset.univ.filter fun i => A.ty i ≠ B.ty (σ i) with hMis
  set NA := Finset.univ.filter fun i : Fin m => A.r i < t with hNA
  set NB := Finset.univ.filter fun i : Fin m => B.r i < t with hNB
  set NB' := Finset.univ.filter fun i : Fin m => B.r (σ i) < t with hNB'
  set G := Mis.filter fun i => ¬ A.r i < t ∧ ¬ B.r (σ i) < t with hG
  have hcard : NB'.card = NB.card :=
    Finset.card_equiv σ (by intro i; simp [hNB', hNB])
  have hsub : Mis ⊆ G ∪ NA ∪ NB' := by
    intro i hi
    by_cases h1 : A.r i < t
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hNA, h1]))
    · by_cases h2 : B.r (σ i) < t
      · exact Finset.mem_union_right _ (by simp [hNB', h2])
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp only [hG, Finset.mem_filter]; exact ⟨hi, h1, h2⟩))
  have h2 : Mis.card ≤ G.card + NA.card + NB.card := by
    calc Mis.card ≤ (G ∪ NA ∪ NB').card := Finset.card_le_card hsub
      _ ≤ (G ∪ NA).card + NB'.card := Finset.card_union_le _ _
      _ ≤ G.card + NA.card + NB'.card := by
          have := Finset.card_union_le G NA; omega
      _ = G.card + NA.card + NB.card := by rw [hcard]
  have h2' : (Mis.card : ℝ) - NA.card - NB.card ≤ G.card := by
    have : (Mis.card : ℝ) ≤ G.card + NA.card + NB.card := by exact_mod_cast h2
    linarith
  have hnn : ∀ i, 0 ≤ (if A.ty i = B.ty (σ i) then (0:ℝ) else min (A.r i) (B.r (σ i))) := by
    intro i; split_ifs
    · exact le_rfl
    · exact le_min (A.nonneg i) (B.nonneg _)
  have h1 : t * G.card ≤ cost A B σ := by
    unfold cost
    calc t * G.card = ∑ i ∈ G, t := by simp [mul_comm]
      _ ≤ ∑ i ∈ G, (if A.ty i = B.ty (σ i) then (0:ℝ) else min (A.r i) (B.r (σ i))) := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [hG, hMis, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [if_neg hi.1]
          exact le_min (not_lt.mp hi.2.1) (not_lt.mp hi.2.2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnn i)
  calc t * ((Mis.card : ℝ) - NA.card - NB.card) ≤ t * G.card := mul_le_mul_of_nonneg_left h2' ht
    _ ≤ _ := h1

/-- **Theorem 3.** At every width `m ≥ 2 M` some pair of students keeps a barrier that is a constant fraction of the loss
of the zero network, for every permutation. -/
theorem exists_large_barrier {d m M : ℕ} (hM : 2 ≤ M) (h : M ≤ d) (hm : 2 * M ≤ m) :
    ∃ A B : Student m M, ∀ σ : Equiv.Perm (Fin m),
      loss h (fun _ : Fin m => 0) / 100000 ≤ barrier h A B σ := by
  classical
  haveI : NeZero d := ⟨by omega⟩
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨A, B, K, hK, hKM, hAr, hBr, hcount⟩ := exists_students hM hm
  refine ⟨A, B, fun σ => ?_⟩
  have hKp : (0:ℝ) < K := by exact_mod_cast hK
  have hc := cost_lower A B σ (t := 1 / (K:ℝ)) (by positivity)
  have hNA : (Finset.univ.filter fun i => A.r i < 1 / (K:ℝ)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro i _; exact not_lt.mpr (hAr i)
  have hNB : (Finset.univ.filter fun i => B.r i < 1 / (K:ℝ)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro i _; exact not_lt.mpr (hBr i)
  rw [hNA, hNB] at hc
  have hn : ((m - M : ℕ) : ℝ) ≤ ((Finset.univ.filter fun i => A.ty i ≠ B.ty (σ i)).card : ℝ) := by
    exact_mod_cast hcount σ
  have hmM : M ≤ m := by omega
  have hq : ((m - M : ℕ) : ℝ) = (m:ℝ) - M := by push_cast [Nat.cast_sub hmM]; ring
  have hKM' : (K:ℝ) * M ≤ 6 * ((m:ℝ) - M) := by
    have : ((K * M : ℕ) : ℝ) ≤ ((6 * (m - M) : ℕ) : ℝ) := by exact_mod_cast hKM
    push_cast [Nat.cast_sub hmM] at this
    linarith
  have hcost : (M:ℝ) ≤ 6 * cost A B σ := by
    have h1 : 1 / (K:ℝ) * ((m:ℝ) - M) ≤ cost A B σ := by
      refine le_trans ?_ hc
      simp only [Nat.cast_zero, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h1' : (m:ℝ) - M ≤ K * cost A B σ := by
      have := mul_le_mul_of_nonneg_left h1 hKp.le
      have e : (K:ℝ) * (1 / (K:ℝ) * ((m:ℝ) - M)) = (m:ℝ) - M := by field_simp
      linarith
    have h3 : (K:ℝ) * M ≤ K * (6 * cost A B σ) := by nlinarith
    exact le_of_mul_le_mul_left h3 hKp
  have hcnn : 0 ≤ (M:ℝ) / 6 := by positivity
  have hlow := (barrier_bounds hM h A B σ).1
  have hz := loss_zero_le (m := m) h
  have hsq : ((M:ℝ) / 6) ^ 2 ≤ cost A B σ ^ 2 :=
    pow_le_pow_left₀ hcnn (by linarith) 2
  have hM0 : (0:ℝ) ≤ (M:ℝ) ^ 2 := by positivity
  calc loss h (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) / 100000
      ≤ ((M:ℝ) ^ 2 / (2 * d)) / 100000 := by gcongr
    _ ≤ cost A B σ ^ 2 / (1000 * d) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (M:ℝ) ^ 2 ≤ 36 * cost A B σ ^ 2 := by nlinarith
        nlinarith [mul_nonneg hM0 hd.le, mul_nonneg (sq_nonneg (cost A B σ)) hd.le]
    _ ≤ barrier h A B σ := hlow

/-- The loss of the zero network is positive, so the bound above has content. -/
theorem loss_zero_pos {d m M : ℕ} (hM : 2 ≤ M) (h : M ≤ d) : 0 < loss h (fun _ : Fin m => (0 : EuclideanSpace ℝ (Fin d))) := by
  haveI : NeZero d := ⟨by omega⟩
  exact loss_zero_pos' hM h

end PermBarrier
