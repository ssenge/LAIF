import CutQuery.Hybrid

/-!
# Lower bounds for simple graphs with restricted query labels

**Theorem 12** (README Section 12). On the graphs `A(U)` of the simple-graph family with zero bits above the
diagonal, write the query label `(x, z)` with phase `θ = 2z/N`. Let `s(x)` be the number of `ℓ` with
`Y_ℓ Q_ℓ ≠ 0` and `B(x, z) = ‖θ‖ √s(x)`, where `‖θ‖` is the distance to the nearest integer. If an algorithm
computes the minimum degree with error at most `1/3` on these graphs and every label of its query register has
`B(x, z) ≤ B`, then `√L ≤ 10 π T B` for `L` the number of diagonal bits.
-/

open Finset

namespace CutQuery

section Restricted

variable {k L : ℕ} (hL : 3 * L ≤ k + 3)

/-- The number of `ℓ` with `Y_ℓ Q_ℓ ≠ 0` on the vertex set `x`. -/
noncomputable def splitCount (x : Fin (k + 3) → Bool) : ℕ :=
  open Classical in (univ.filter fun ℓ : Fin L => Yv hL x ℓ * Qv hL x ℓ ≠ 0).card

/-- The distance from `2 z / N` to the nearest integer. -/
noncomputable def phaseDist (N : ℕ) (z : ℤ) : ℝ := |(2 * z / N : ℝ) - round (2 * z / N : ℝ)|

/-- `B(x, z) = ‖2z/N‖ √s(x)`. -/
noncomputable def labelB (N : ℕ) (x : Fin (k + 3) → Bool) (z : ℤ) : ℝ :=
  phaseDist N z * Real.sqrt (splitCount hL x)

/-- The graph on the diagonal bits `h`, with zero bits above the diagonal. -/
def diagGraph (h : Fin L → Bool) : Weights (k + 3) := tri hL (mkU h fun _ => false)

theorem cut_diagGraph (h : Fin L → Bool) (x : Fin (k + 3) → Bool) :
    cut (diagGraph hL h) x = cut (base k L) x + ∑ ℓ, bitZ (h ℓ) * (2 * (Yv hL x ℓ * Qv hL x ℓ)) := by
  unfold diagGraph
  rw [cut_tri]
  congr 1
  refine sum_congr rfl fun ℓ _ => ?_
  rw [sum_eq_single ℓ]
  · rw [cut_gad]
    simp [coef, mkU, Yv, Qv]
  · intro m _ hm
    have : coef (mkU h fun _ => false) ℓ m = 0 := by
      simp [coef, mkU, hm.symm, bitZ]
    rw [this, zero_mul]
  · simp

theorem cut_diag_sub (j : Fin L) (x : Fin (k + 3) → Bool) :
    cut (diagGraph hL fun _ => true) x - cut (diagGraph hL (Function.update (fun _ => true) j false)) x
      = 2 * (Yv hL x j * Qv hL x j) := by
  rw [cut_diagGraph, cut_diagGraph, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  rw [sum_eq_single j]
  · simp [bitZ]
  · intro ℓ _ hℓ
    simp [Function.update_of_ne hℓ]
  · simp

theorem norm_exp_sub_one_le (θ : ℝ) (m : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((m * θ : ℝ) : ℂ)) - 1‖ ≤ 2 * Real.pi * (|m| * |θ - round θ|) := by
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((m * θ : ℝ) : ℂ))
      = Complex.exp (Complex.I * ((2 * Real.pi * (m * (θ - round θ)) : ℝ) : ℂ)) := by
    have : (2 * Real.pi * Complex.I * ((m * θ : ℝ) : ℂ))
        = Complex.I * ((2 * Real.pi * (m * (θ - round θ)) : ℝ) : ℂ) + ((m * round θ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2), abs_of_pos Real.pi_pos]
  push_cast
  exact le_rfl

theorem abs_Yv_le (x : Fin (k + 3) → Bool) (ℓ : Fin L) : |Yv hL x ℓ| ≤ 1 := by
  unfold Yv bitZ
  split_ifs <;> simp

theorem abs_Qv_le (x : Fin (k + 3) → Bool) (ℓ : Fin L) : |Qv hL x ℓ| ≤ 1 := by
  unfold Qv bitZ
  split_ifs <;> simp

theorem abs_YQ_le (x : Fin (k + 3) → Bool) (ℓ : Fin L) : |Yv hL x ℓ * Qv hL x ℓ| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ (abs_Yv_le hL x ℓ) (abs_nonneg _) (abs_Qv_le hL x ℓ)

variable {T : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

theorem phase_diff_le (q : QAlg (k + 3) T S) (N : ℕ) [NeZero N] (j : Fin L) (s : S) :
    ‖q.phase N (diagGraph hL fun _ => true) s
        - q.phase N (diagGraph hL (Function.update (fun _ => true) j false)) s‖
      ≤ 2 * Real.pi * (phaseDist N (q.z s) * |((Yv hL (q.x s) j * Qv hL (q.x s) j : ℤ) : ℝ)|) := by
  set m : ℤ := Yv hL (q.x s) j * Qv hL (q.x s) j with hm
  have hc := cut_diag_sub hL j (q.x s)
  rw [← hm] at hc
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hphase : q.phase N (diagGraph hL fun _ => true) s
      = q.phase N (diagGraph hL (Function.update (fun _ => true) j false)) s
        * Complex.exp (2 * Real.pi * Complex.I * ((m * (2 * (q.z s : ℝ) / N) : ℝ) : ℂ)) := by
    unfold QAlg.phase
    rw [← Complex.exp_add]
    congr 1
    have : cut (diagGraph hL fun _ => true) (q.x s)
        = cut (diagGraph hL (Function.update (fun _ => true) j false)) (q.x s) + 2 * m := by linarith
    rw [this]
    push_cast
    field_simp
  rw [hphase]
  set ph := q.phase N (diagGraph hL (Function.update (fun _ => true) j false)) s
  have hr : ph * Complex.exp (2 * Real.pi * Complex.I * ((m * (2 * (q.z s : ℝ) / N) : ℝ) : ℂ)) - ph
      = ph * (Complex.exp (2 * Real.pi * Complex.I * ((m * (2 * (q.z s : ℝ) / N) : ℝ) : ℂ)) - 1) := by ring
  rw [hr, norm_mul, q.norm_phase, one_mul]
  have := norm_exp_sub_one_le (2 * (q.z s : ℝ) / N) m
  unfold phaseDist
  refine this.trans (le_of_eq ?_)
  push_cast
  ring

theorem sum_sq_YQ_le (N : ℕ) (x : Fin (k + 3) → Bool) (z : ℤ) :
    ∑ j : Fin L, (2 * Real.pi * (phaseDist N z * |((Yv hL x j * Qv hL x j : ℤ) : ℝ)|)) ^ 2
      ≤ (2 * Real.pi * labelB hL N x z) ^ 2 := by
  classical
  have h1 : ∀ j : Fin L, (2 * Real.pi * (phaseDist N z * |((Yv hL x j * Qv hL x j : ℤ) : ℝ)|)) ^ 2
      ≤ (2 * Real.pi * phaseDist N z) ^ 2 * (if Yv hL x j * Qv hL x j ≠ 0 then 1 else 0) := by
    intro j
    by_cases h0 : Yv hL x j * Qv hL x j = 0
    · simp [h0]
    · have : |((Yv hL x j * Qv hL x j : ℤ) : ℝ)| ≤ 1 := by
        have := abs_YQ_le hL x j
        exact_mod_cast this
      simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
      have hd : 0 ≤ phaseDist N z := abs_nonneg _
      have h2 : phaseDist N z * |((Yv hL x j * Qv hL x j : ℤ) : ℝ)| ≤ phaseDist N z := by
        calc _ ≤ phaseDist N z * 1 := mul_le_mul_of_nonneg_left this hd
          _ = _ := mul_one _
      have h3 : 0 ≤ phaseDist N z * |((Yv hL x j * Qv hL x j : ℤ) : ℝ)| := by positivity
      have h4 : 0 ≤ 2 * Real.pi := by positivity
      exact pow_le_pow_left₀ (mul_nonneg h4 h3) (mul_le_mul_of_nonneg_left h2 h4) 2
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [← mul_sum, sum_boole]
  unfold labelB splitCount
  rw [mul_pow (2 * Real.pi) (phaseDist N z * _), mul_pow (phaseDist N z), Real.sq_sqrt (Nat.cast_nonneg _)]
  refine le_of_eq ?_
  ring

theorem sum_gap_sq_le (q : QAlg (k + 3) T S) (N : ℕ) [NeZero N] (B : ℝ)
    (hB : ∀ s, labelB hL N (q.x s) (q.z s) ≤ B) (t : ℕ) (ht : t ≤ T) :
    ∑ j : Fin L, (q.gap N (diagGraph hL fun _ => true)
        (diagGraph hL (Function.update (fun _ => true) j false)) t) ^ 2 ≤ (2 * Real.pi * B) ^ 2 := by
  set ψ := q.state N (diagGraph hL fun _ => true) t ht with hψ
  have hnorm : ∑ s, Complex.normSq (ψ s) = 1 := q.sum_normSq_state N _ t ht
  have hgap : ∀ j : Fin L, (q.gap N (diagGraph hL fun _ => true)
        (diagGraph hL (Function.update (fun _ => true) j false)) t) ^ 2
      ≤ ∑ s, Complex.normSq (ψ s)
          * (2 * Real.pi * (phaseDist N (q.z s) * |((Yv hL (q.x s) j * Qv hL (q.x s) j : ℤ) : ℝ)|)) ^ 2 := by
    intro j
    simp only [QAlg.gap, ht, ↓reduceDIte]
    rw [nrm_sq]
    refine sum_le_sum fun s _ => ?_
    rw [Complex.normSq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (phase_diff_le hL q N j s) 2
  refine (sum_le_sum fun j _ => hgap j).trans ?_
  rw [sum_comm]
  have h2 : ∀ s, ∑ j : Fin L, Complex.normSq (ψ s)
      * (2 * Real.pi * (phaseDist N (q.z s) * |((Yv hL (q.x s) j * Qv hL (q.x s) j : ℤ) : ℝ)|)) ^ 2
      ≤ Complex.normSq (ψ s) * (2 * Real.pi * B) ^ 2 := by
    intro s
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_sq_YQ_le hL N (q.x s) (q.z s)).trans ?_) (Complex.normSq_nonneg _)
    have hb0 : 0 ≤ labelB hL N (q.x s) (q.z s) := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have h4 : 0 ≤ 2 * Real.pi := by positivity
    exact pow_le_pow_left₀ (mul_nonneg h4 hb0) (mul_le_mul_of_nonneg_left (hB s) h4) 2
  refine (sum_le_sum fun s _ => h2 s).trans ?_
  rw [← sum_mul, hnorm, one_mul]

/-- **Theorem 12** (README Section 12). If an algorithm computes the minimum degree with error at most `1/3` on
every graph with diagonal bits `h` and zero bits above the diagonal, and every label `(x, z)` of its query register
satisfies `B(x, z) ≤ B`, then `√L ≤ 10 π T B`, where `L` is the number of diagonal bits. -/
theorem restricted_bound [NeZero (k + 3)] {N : ℕ} (hN : 0 < N) (q : QAlg (k + 3) T S) (hL2 : 2 ≤ L) (B : ℝ)
    (hB : ∀ s, labelB hL N (q.x s) (q.z s) ≤ B)
    (herr : ∀ h : Fin L → Bool, q.errAt N (diagGraph hL h) (minDegree (diagGraph hL h)) ≤ 1 / 3) :
    Real.sqrt L ≤ 10 * Real.pi * T * B := by
  haveI : NeZero N := ⟨hN.ne'⟩
  set A1 : Weights (k + 3) := diagGraph hL fun _ => true with hA1
  set Aj : Fin L → Weights (k + 3) := fun j => diagGraph hL (Function.update (fun _ => true) j false) with hAj
  set d : ℤ := (L : ℤ) - 1 with hd
  have hm1 : minDegree A1 = (L : ℤ) + 1 := minDegree_high hL _ (fun ℓ => by simp [mkU]) hL2
  have hmj : ∀ j, minDegree (Aj j) = d := fun j => minDegree_low hL _ j (by simp [mkU]) hL2
  have hacc1 : q.acc N A1 d ≤ 1 / 3 := by
    have h1 := herr fun _ => true
    rw [← hA1, hm1] at h1
    exact (q.acc_le_errAt N A1 (d := d) (d' := (L : ℤ) + 1) (by omega)).trans h1
  have haccj : ∀ j, 2 / 3 ≤ q.acc N (Aj j) d := by
    intro j
    have h1 := herr (Function.update (fun _ => true) j false)
    have h2 : minDegree (diagGraph hL (Function.update (fun _ => true) j false)) = d := hmj j
    rw [h2] at h1
    have := q.acc_add_errAt N (Aj j) d
    simp only [hAj] at this ⊢
    linarith
  let P : (S → ℂ) → S → ℂ := fun v s => if q.out s = d then v s else 0
  have hacc : ∀ A : Weights (k + 3), q.acc N A d = nrm (P (q.state N A T le_rfl)) ^ 2 := by
    intro A
    rw [nrm_sq]
    unfold QAlg.acc
    refine sum_congr rfl fun s _ => ?_
    simp only [P]
    split_ifs <;> simp
  have hn1 : nrm (P (q.state N A1 T le_rfl)) ≤ 3 / 5 := by
    have h := hacc A1
    have h0 := nrm_nonneg (P (q.state N A1 T le_rfl))
    nlinarith
  have hnj : ∀ j, 4 / 5 ≤ nrm (P (q.state N (Aj j) T le_rfl)) := by
    intro j
    have h := hacc (Aj j)
    have h0 := nrm_nonneg (P (q.state N (Aj j) T le_rfl))
    have h2 := haccj j
    nlinarith
  have hsep : ∀ j, 1 / 5 ≤ nrm (fun s => q.state N A1 T le_rfl s - q.state N (Aj j) T le_rfl s) := by
    intro j
    have htri : P (q.state N (Aj j) T le_rfl)
        = fun s => P (q.state N A1 T le_rfl) s
            + P (fun s => q.state N (Aj j) T le_rfl s - q.state N A1 T le_rfl s) s := by
      funext s
      simp only [P]
      split_ifs <;> ring
    have h1 : nrm (P (q.state N (Aj j) T le_rfl)) ≤ nrm (P (q.state N A1 T le_rfl))
        + nrm (P (fun s => q.state N (Aj j) T le_rfl s - q.state N A1 T le_rfl s)) := by
      rw [htri]
      exact nrm_add_le _ _
    have h2 : nrm (P (fun s => q.state N (Aj j) T le_rfl s - q.state N A1 T le_rfl s))
        ≤ nrm (fun s => q.state N A1 T le_rfl s - q.state N (Aj j) T le_rfl s) := by
      refine nrm_mono fun s => ?_
      simp only [P]
      rw [norm_sub_rev]
      split_ifs <;> simp
    have := hnj j
    linarith
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (hB q.init)
  have hstep : ∀ t ∈ range T, ∑ j : Fin L, q.gap N A1 (Aj j) t ≤ Real.sqrt L * (2 * Real.pi * B) := by
    intro t ht
    have htT : t ≤ T := (mem_range.mp ht).le
    have hsq := sum_gap_sq_le hL q N B hB t htT
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin L))) (f := fun j => q.gap N A1 (Aj j) t)
    simp only [card_univ, Fintype.card_fin] at hcs
    have h0 : 0 ≤ ∑ j : Fin L, q.gap N A1 (Aj j) t := by
      refine sum_nonneg fun j _ => ?_
      simp only [QAlg.gap, htT, ↓reduceDIte]
      exact nrm_nonneg _
    have h1 : (∑ j : Fin L, q.gap N A1 (Aj j) t) ^ 2 ≤ (Real.sqrt L * (2 * Real.pi * B)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      refine hcs.trans ?_
      exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp h1
  have hsum : (L : ℝ) / 5 ≤ T * (Real.sqrt L * (2 * Real.pi * B)) := by
    calc (L : ℝ) / 5 = ∑ _j : Fin L, (1 / 5 : ℝ) := by simp; ring
      _ ≤ ∑ j : Fin L, ∑ t ∈ range T, q.gap N A1 (Aj j) t :=
          sum_le_sum fun j _ => (hsep j).trans (q.state_diff_le N A1 (Aj j) T le_rfl)
      _ = ∑ t ∈ range T, ∑ j : Fin L, q.gap N A1 (Aj j) t := sum_comm
      _ ≤ ∑ _t ∈ range T, Real.sqrt L * (2 * Real.pi * B) := sum_le_sum hstep
      _ = T * (Real.sqrt L * (2 * Real.pi * B)) := by simp
  have hLpos : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < L))
  have hsum' : Real.sqrt L * Real.sqrt L / 5 ≤ T * (Real.sqrt L * (2 * Real.pi * B)) := by
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have h5 : Real.sqrt L / 5 ≤ T * (2 * Real.pi * B) := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hLpos]
  nlinarith

theorem phaseDist_le_half (N : ℕ) (z : ℤ) : phaseDist N z ≤ 1 / 2 := abs_sub_round _

theorem splitCount_le_true (x : Fin (k + 3) → Bool) :
    splitCount hL x ≤ (univ.filter fun w => x w = true).card := by
  classical
  unfold splitCount
  let f : Fin L → Fin (k + 3) := fun ℓ => if x (vV hL ℓ) = true then vV hL ℓ else vA hL ℓ
  have hinj : Function.Injective f := by
    intro a b hab
    have hv : ∀ ℓ m : Fin L, vV hL ℓ ≠ vA hL m := vV_ne_vA hL
    simp only [f] at hab
    split_ifs at hab with h1 h2 h2
    · exact vV_inj hL hab
    · exact absurd hab (hv a b)
    · exact absurd hab.symm (hv b a)
    · have := congrArg Fin.val hab
      simp only [vA] at this
      exact Fin.ext (by omega)
  refine (card_le_card_of_injOn f (t := univ.filter fun w => x w = true) ?_ hinj.injOn).trans le_rfl
  intro ℓ hℓ
  simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hℓ ⊢
  simp only [f]
  unfold Yv Qv bitZ at hℓ
  by_cases h1 : x (vV hL ℓ) = true
  · simp [h1]
  · have h1' : x (vV hL ℓ) = false := by simpa using h1
    simp only [h1', if_neg (by simp : ¬ (false = true))]
    cases ha : x (vA hL ℓ)
    · simp [h1', ha] at hℓ
    · rfl

theorem splitCount_le_false (x : Fin (k + 3) → Bool) :
    splitCount hL x ≤ (univ.filter fun w => x w = false).card := by
  classical
  unfold splitCount
  let f : Fin L → Fin (k + 3) := fun ℓ => if x (vV hL ℓ) = true then vA hL ℓ else vV hL ℓ
  have hinj : Function.Injective f := by
    intro a b hab
    have hv : ∀ ℓ m : Fin L, vV hL ℓ ≠ vA hL m := vV_ne_vA hL
    simp only [f] at hab
    split_ifs at hab with h1 h2 h2
    · have := congrArg Fin.val hab
      simp only [vA] at this
      exact Fin.ext (by omega)
    · exact absurd hab.symm (hv b a)
    · exact absurd hab (hv a b)
    · exact vV_inj hL hab
  refine (card_le_card_of_injOn f (t := univ.filter fun w => x w = false) ?_ hinj.injOn).trans le_rfl
  intro ℓ hℓ
  simp only [coe_filter, mem_filter, mem_univ, true_and] at hℓ ⊢
  simp only [f, Set.mem_setOf_eq]
  unfold Yv Qv bitZ at hℓ
  by_cases h1 : x (vV hL ℓ) = true
  · simp only [h1, ite_true]
    cases ha : x (vA hL ℓ)
    · rfl
    · simp [h1, ha] at hℓ
  · have h1' : x (vV hL ℓ) = false := by simpa using h1
    simp [h1']

theorem splitCount_le_card (x : Fin (k + 3) → Bool) : splitCount hL x ≤ L := by
  classical
  unfold splitCount
  exact (card_le_univ _).trans (by simp)

theorem sqrt_n_le (hLd : L = (k + 3) / 3) (hn : 6 ≤ k + 3) : Real.sqrt ((k + 3 : ℕ) : ℝ) ≤ 2 * Real.sqrt L := by
  have hnL : ((k + 3 : ℕ) : ℝ) ≤ 4 * L := by
    have : k + 3 ≤ 4 * L := by omega
    exact_mod_cast this
  calc Real.sqrt ((k + 3 : ℕ) : ℝ) ≤ Real.sqrt (4 * L) := Real.sqrt_le_sqrt hnL
    _ = 2 * Real.sqrt L := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Theorem 12 in terms of `n = k + 3` vertices**: `√n ≤ 20 π T B`. -/
theorem restricted_bound_n [NeZero (k + 3)] {N : ℕ} (hN : 0 < N) (q : QAlg (k + 3) T S) (hLd : L = (k + 3) / 3)
    (hn : 6 ≤ k + 3) (B : ℝ) (hB : ∀ s, labelB hL N (q.x s) (q.z s) ≤ B)
    (herr : ∀ h : Fin L → Bool, q.errAt N (diagGraph hL h) (minDegree (diagGraph hL h)) ≤ 1 / 3) :
    Real.sqrt (k + 3 : ℕ) ≤ 20 * Real.pi * T * B := by
  have hL2 : 2 ≤ L := by omega
  have h1 := restricted_bound hL hN q hL2 B hB herr
  have h2 := sqrt_n_le hLd hn
  nlinarith

/-- **Theorem 12, query sets of at most `s₀` vertices or complements of such**: `√n ≤ 10 π T √s₀`, that is
`T = Ω(√(n / s₀))`. -/
theorem restricted_small_sets [NeZero (k + 3)] {N : ℕ} (hN : 0 < N) (q : QAlg (k + 3) T S) (hLd : L = (k + 3) / 3)
    (hn : 6 ≤ k + 3) (s₀ : ℕ)
    (hset : ∀ s, (univ.filter fun w => q.x s w = true).card ≤ s₀ ∨ (univ.filter fun w => q.x s w = false).card ≤ s₀)
    (herr : ∀ h : Fin L → Bool, q.errAt N (diagGraph hL h) (minDegree (diagGraph hL h)) ≤ 1 / 3) :
    Real.sqrt (k + 3 : ℕ) ≤ 10 * Real.pi * T * Real.sqrt s₀ := by
  have hB : ∀ s, labelB hL N (q.x s) (q.z s) ≤ Real.sqrt s₀ / 2 := by
    intro s
    unfold labelB
    have hs : splitCount hL (q.x s) ≤ s₀ := by
      rcases hset s with h | h
      · exact (splitCount_le_true hL _).trans h
      · exact (splitCount_le_false hL _).trans h
    calc phaseDist N (q.z s) * Real.sqrt (splitCount hL (q.x s))
        ≤ (1 / 2) * Real.sqrt s₀ :=
          mul_le_mul (phaseDist_le_half _ _) (Real.sqrt_le_sqrt (by exact_mod_cast hs)) (Real.sqrt_nonneg _)
            (by norm_num)
      _ = _ := by ring
  have := restricted_bound_n hL hN q hLd hn _ hB herr
  linarith

/-- **Theorem 12, small phases**: if every query phase has `‖2z/N‖ ≤ ε`, then `1 ≤ 10 π T ε`, that is
`T = Ω(1 / ε)`. -/
theorem restricted_small_phase [NeZero (k + 3)] {N : ℕ} (hN : 0 < N) (q : QAlg (k + 3) T S) (hLd : L = (k + 3) / 3)
    (hn : 6 ≤ k + 3) (ε : ℝ) (hε : ∀ s, phaseDist N (q.z s) ≤ ε)
    (herr : ∀ h : Fin L → Bool, q.errAt N (diagGraph hL h) (minDegree (diagGraph hL h)) ≤ 1 / 3) :
    1 ≤ 10 * Real.pi * T * ε := by
  have hL2 : 2 ≤ L := by omega
  have hB : ∀ s, labelB hL N (q.x s) (q.z s) ≤ ε * Real.sqrt L := by
    intro s
    unfold labelB
    exact mul_le_mul (hε s) (Real.sqrt_le_sqrt (by exact_mod_cast splitCount_le_card hL _))
      (Real.sqrt_nonneg _) ((abs_nonneg _).trans (hε s))
  have h1 := restricted_bound hL hN q hL2 _ hB herr
  have hLpos : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < L))
  have : Real.sqrt L * 1 ≤ Real.sqrt L * (10 * Real.pi * T * ε) := by nlinarith
  exact le_of_mul_le_mul_left this hLpos

end Restricted


end CutQuery
