import Mathlib

/-!
# Covariance of two double-sum statistics of one batch

For a batch of `N` independent pairs `(X_j, X'_j)` with common law `P` and bounded symmetric kernels `H`, `H'`
that are degenerate under the two marginals of `P`, the statistics `(1/N) Σ_{j,k} H(X_j, X_k)` and
`(1/N) Σ_{j,k} H'(X'_j, X'_k)` have covariance
`2 (1 - 1/N) E[H(X, Y) H'(X', Y')] + Cov(H(X, X), H'(X', X')) / N`.

* `integral_doubleSum`: the mean of one statistic.
* `cov_doubleSum`: the covariance.
* `var_doubleSum`: the variance of one statistic for an i.i.d. batch.
* `doubleSum_content`, `doubleSum_needs_degenerate`: an instance with variance `1`, and a kernel that is not
  degenerate for which the formula fails.
-/

open MeasureTheory ProbabilityTheory

namespace SigregVar

/-- `T_H(x) = (1/N) Σ_{j,k} H(x_j, x_k)`, all ordered pairs including `j = k`. -/
noncomputable def doubleSum {E : Type*} {N : ℕ} (H : E → E → ℝ) (x : Fin N → E) : ℝ :=
  (1 / (N : ℝ)) * ∑ j, ∑ k, H (x j) (x k)

/-- A bounded measurable real function is integrable under a finite measure. -/
lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ] {f : α → ℝ}
    (hf : Measurable f) (B : ℝ) (h : ∀ a, |f a| ≤ B) : Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using h a)

section Batch

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Measure (E × E)} [IsProbabilityMeasure P] {N : ℕ} {Z : Fin N → Ω → E × E}

/-- Expectation of a function of two different members of the batch. -/
lemma integral_pair (hZ : ∀ j, Measurable (Z j)) (hind : iIndepFun Z μ) (hlaw : ∀ j, μ.map (Z j) = P)
    {j k : Fin N} (hjk : j ≠ k) {F : E × E → E × E → ℝ} (hF : Measurable (Function.uncurry F)) (B : ℝ)
    (hB : ∀ z w, |F z w| ≤ B) :
    ∫ ω, F (Z j ω) (Z k ω) ∂μ = ∫ z, ∫ w, F z w ∂P ∂P := by
  have hmap : μ.map (fun ω => (Z j ω, Z k ω)) = P.prod P := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hZ j).aemeasurable (hZ k).aemeasurable).1
      (hind.indepFun hjk), hlaw j, hlaw k]
  have h1 : ∫ p, Function.uncurry F p ∂(μ.map (fun ω => (Z j ω, Z k ω))) = ∫ ω, F (Z j ω) (Z k ω) ∂μ :=
    integral_map ((hZ j).prodMk (hZ k)).aemeasurable hF.aestronglyMeasurable
  rw [← h1, hmap]
  exact integral_prod _ (integrable_of_abs_le hF B fun p => hB p.1 p.2)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
/-- Expectation of a function of one member of the batch. -/
lemma integral_one (hZ : ∀ j, Measurable (Z j)) (hlaw : ∀ j, μ.map (Z j) = P) (j : Fin N)
    {f : E × E → ℝ} (hf : Measurable f) : ∫ ω, f (Z j ω) ∂μ = ∫ z, f z ∂P := by
  rw [← hlaw j, integral_map (hZ j).aemeasurable hf.aestronglyMeasurable]

/-- A member of the batch whose index occurs nowhere else can be integrated out. -/
lemma integral_free (hZ : ∀ j, Measurable (Z j)) (hind : iIndepFun Z μ) (hlaw : ∀ j, μ.map (Z j) = P)
    (a : Fin N) (S : Finset (Fin N)) (ha : a ∉ S) {F : (S → E × E) → E × E → ℝ}
    (hF : Measurable (Function.uncurry F)) (B : ℝ) (hB : ∀ v z, |F v z| ≤ B)
    (h0 : ∀ v, ∫ z, F v z ∂P = 0) :
    ∫ ω, F (fun i => Z i ω) (Z a ω) ∂μ = 0 := by
  have hW : Measurable (fun ω (i : S) => Z i ω) := measurable_pi_iff.2 fun i => hZ i
  have hi : IndepFun (fun ω (i : S) => Z i ω) (Z a) μ := by
    have h := hind.indepFun_finset S {a} (Finset.disjoint_singleton_right.2 ha) hZ
    exact h.comp (φ := id) (ψ := fun v : (({a} : Finset (Fin N)) → E × E) => v ⟨a, Finset.mem_singleton_self a⟩)
      measurable_id (measurable_pi_apply _)
  have hmap : μ.map (fun ω => ((fun i : S => Z i ω), Z a ω))
      = (μ.map (fun ω (i : S) => Z i ω)).prod P := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable (hZ a).aemeasurable).1 hi, hlaw a]
  have h1 : ∫ p, Function.uncurry F p ∂(μ.map (fun ω => ((fun i : S => Z i ω), Z a ω)))
      = ∫ ω, F (fun i => Z i ω) (Z a ω) ∂μ :=
    integral_map (hW.prodMk (hZ a)).aemeasurable hF.aestronglyMeasurable
  rw [← h1, hmap, integral_prod _ (integrable_of_abs_le hF B fun p => hB p.1 p.2)]
  simp [h0]

end Batch

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Measure (E × E)} [IsProbabilityMeasure P]

/-- The mean of the statistic of one slice. -/
theorem integral_doubleSum {N : ℕ} (hN : 0 < N) {Z : Fin N → Ω → E × E} (hZ : ∀ j, Measurable (Z j))
    (hind : iIndepFun Z μ) (hlaw : ∀ j, μ.map (Z j) = P) {H : E → E → ℝ}
    (hH : Measurable (Function.uncurry H)) (hb : ∃ B, ∀ x y, |H x y| ≤ B)
    (hdeg : ∀ x, ∫ z, H x z.1 ∂P = 0) :
    ∫ ω, doubleSum H (fun j => (Z j ω).1) ∂μ = ∫ z, H z.1 z.1 ∂P := by
  obtain ⟨B, hB⟩ := hb
  have hm : ∀ j k : Fin N, Measurable fun ω => H (Z j ω).1 (Z k ω).1 := fun j k =>
    hH.comp ((hZ j).fst.prodMk (hZ k).fst)
  have hi : ∀ j k : Fin N, Integrable (fun ω => H (Z j ω).1 (Z k ω).1) μ := fun j k =>
    integrable_of_abs_le (hm j k) B fun ω => hB _ _
  have hterm : ∀ j k : Fin N, ∫ ω, H (Z j ω).1 (Z k ω).1 ∂μ
      = if j = k then ∫ z, H z.1 z.1 ∂P else 0 := by
    intro j k
    split_ifs with h
    · subst h
      exact integral_one hZ hlaw j (f := fun z => H z.1 z.1) (hH.comp (measurable_fst.prodMk measurable_fst))
    · rw [integral_pair hZ hind hlaw h (F := fun z w => H z.1 w.1)
        (hH.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
        B (fun _ _ => hB _ _)]
      simp [hdeg]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold doubleSum
  rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
  simp_rw [integral_finsetSum _ fun k _ => hi _ k, hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The covariance of the statistics of the two slices of one batch. -/
theorem cov_doubleSum {N : ℕ} (hN : 0 < N) {Z : Fin N → Ω → E × E} (hZ : ∀ j, Measurable (Z j))
    (hind : iIndepFun Z μ) (hlaw : ∀ j, μ.map (Z j) = P) {H H' : E → E → ℝ}
    (hH : Measurable (Function.uncurry H)) (hH' : Measurable (Function.uncurry H'))
    (hb : ∃ B, ∀ x y, |H x y| ≤ B) (hb' : ∃ B, ∀ x y, |H' x y| ≤ B)
    (hs : ∀ x y, H x y = H y x) (hs' : ∀ x y, H' x y = H' y x)
    (hdeg : ∀ x, ∫ z, H x z.1 ∂P = 0) (hdeg' : ∀ x, ∫ z, H' x z.2 ∂P = 0) :
    cov[fun ω => doubleSum H (fun j => (Z j ω).1), fun ω => doubleSum H' (fun j => (Z j ω).2); μ] =
      2 * (1 - 1 / (N : ℝ)) * ∫ z, ∫ w, H z.1 w.1 * H' z.2 w.2 ∂P ∂P +
        cov[fun z => H z.1 z.1, fun z => H' z.2 z.2; P] / N := by
  have hmean := integral_doubleSum hN hZ hind hlaw hH hb hdeg
  have hmean' : ∫ ω, doubleSum H' (fun j => (Z j ω).2) ∂μ = ∫ z, H' z.2 z.2 ∂P := by
    have hsw : ∀ j, Measurable fun ω => (Z j ω).swap := fun j => measurable_swap.comp (hZ j)
    have h := integral_doubleSum (μ := μ) (P := P.map Prod.swap) hN hsw
      (hind.comp (fun _ => Prod.swap) fun _ => measurable_swap)
      (fun j => by rw [← hlaw j, Measure.map_map measurable_swap (hZ j)]; rfl) hH' hb' (fun x => by
        rw [integral_map measurable_swap.aemeasurable
          (show Measurable (fun z : E × E => H' x z.1) from
            hH'.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable]
        exact hdeg' x)
    rw [integral_map measurable_swap.aemeasurable
      (show Measurable (fun z : E × E => H' z.1 z.1) from
        hH'.comp (measurable_fst.prodMk measurable_fst)).aestronglyMeasurable] at h
    exact h
  obtain ⟨B, hB⟩ := hb
  obtain ⟨B', hB'⟩ := hb'
  have hBB : ∀ a b c d, |H a b * H' c d| ≤ B * B' := fun a b c d => by
    rw [abs_mul]
    exact mul_le_mul (hB _ _) (hB' _ _) (abs_nonneg _) ((abs_nonneg _).trans (hB a b))
  have hm : ∀ j k : Fin N, Measurable fun ω => H (Z j ω).1 (Z k ω).1 := fun j k =>
    hH.comp ((hZ j).fst.prodMk (hZ k).fst)
  have hm' : ∀ j k : Fin N, Measurable fun ω => H' (Z j ω).2 (Z k ω).2 := fun j k =>
    hH'.comp ((hZ j).snd.prodMk (hZ k).snd)
  have hi : ∀ j k l m : Fin N,
      Integrable (fun ω => H (Z j ω).1 (Z k ω).1 * H' (Z l ω).2 (Z m ω).2) μ := fun j k l m =>
    integrable_of_abs_le ((hm j k).mul (hm' l m)) (B * B') fun ω => hBB _ _ _ _
  have hd : Measurable fun z : E × E => H z.1 z.1 := hH.comp (measurable_fst.prodMk measurable_fst)
  have hd' : Measurable fun z : E × E => H' z.2 z.2 := hH'.comp (measurable_snd.prodMk measurable_snd)
  set α := ∫ z, H z.1 z.1 * H' z.2 z.2 ∂P with hα
  set m1 := ∫ z, H z.1 z.1 ∂P with hm1
  set m2 := ∫ z, H' z.2 z.2 ∂P with hm2
  set I := ∫ z, ∫ w, H z.1 w.1 * H' z.2 w.2 ∂P ∂P with hI
  -- an index of the first kernel occurring once
  have free1 : ∀ a k l m : Fin N, a ≠ k → a ≠ l → a ≠ m →
      ∫ ω, H (Z a ω).1 (Z k ω).1 * H' (Z l ω).2 (Z m ω).2 ∂μ = 0 := by
    intro a k l m hak hal ham
    have hk : k ∈ ({k, l, m} : Finset (Fin N)) := by simp
    have hl : l ∈ ({k, l, m} : Finset (Fin N)) := by simp
    have hm3 : m ∈ ({k, l, m} : Finset (Fin N)) := by simp
    refine integral_free hZ hind hlaw a {k, l, m} (by simp [hak, hal, ham])
      (F := fun v z => H z.1 (v ⟨k, hk⟩).1 * H' (v ⟨l, hl⟩).2 (v ⟨m, hm3⟩).2) ?_ (B * B')
      (fun _ _ => hBB _ _ _ _) (fun v => ?_)
    · have e : ∀ i (h : i ∈ ({k, l, m} : Finset (Fin N))),
          Measurable fun p : (({k, l, m} : Finset (Fin N)) → E × E) × (E × E) => p.1 ⟨i, h⟩ :=
        fun i h => (measurable_pi_apply _).comp measurable_fst
      exact (hH.comp (measurable_snd.fst.prodMk (e k hk).fst)).mul
        (hH'.comp ((e l hl).snd.prodMk (e m hm3).snd))
    · rw [integral_mul_const]
      simp_rw [hs _ (v ⟨k, hk⟩).1]
      rw [hdeg, zero_mul]
  -- an index of the second kernel occurring once
  have free2 : ∀ j k a m : Fin N, a ≠ j → a ≠ k → a ≠ m →
      ∫ ω, H (Z j ω).1 (Z k ω).1 * H' (Z a ω).2 (Z m ω).2 ∂μ = 0 := by
    intro j k a m haj hak ham
    have hj : j ∈ ({j, k, m} : Finset (Fin N)) := by simp
    have hk : k ∈ ({j, k, m} : Finset (Fin N)) := by simp
    have hm3 : m ∈ ({j, k, m} : Finset (Fin N)) := by simp
    refine integral_free hZ hind hlaw a {j, k, m} (by simp [haj, hak, ham])
      (F := fun v z => H (v ⟨j, hj⟩).1 (v ⟨k, hk⟩).1 * H' z.2 (v ⟨m, hm3⟩).2) ?_ (B * B')
      (fun _ _ => hBB _ _ _ _) (fun v => ?_)
    · have e : ∀ i (h : i ∈ ({j, k, m} : Finset (Fin N))),
          Measurable fun p : (({j, k, m} : Finset (Fin N)) → E × E) × (E × E) => p.1 ⟨i, h⟩ :=
        fun i h => (measurable_pi_apply _).comp measurable_fst
      exact (hH.comp ((e j hj).fst.prodMk (e k hk).fst)).mul
        (hH'.comp (measurable_snd.snd.prodMk (e m hm3).snd))
    · rw [integral_const_mul]
      simp_rw [hs' _ (v ⟨m, hm3⟩).2]
      rw [hdeg', mul_zero]
  have hterm : ∀ j k l m : Fin N, ∫ ω, H (Z j ω).1 (Z k ω).1 * H' (Z l ω).2 (Z m ω).2 ∂μ =
      if j = k then (if l = m then (if j = l then α else m1 * m2) else 0)
      else (if l = m then 0 else (if l = j ∧ m = k then I else 0) + (if l = k ∧ m = j then I else 0)) := by
    intro j k l m
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl]
      by_cases hlm : l = m
      · subst hlm
        rw [ite_eq_left rfl]
        by_cases hjl : j = l
        · subst hjl
          rw [ite_eq_left rfl]
          exact integral_one hZ hlaw j (f := fun z => H z.1 z.1 * H' z.2 z.2) (hd.mul hd')
        · rw [ite_eq_right hjl, integral_pair hZ hind hlaw hjl (F := fun z w => H z.1 z.1 * H' w.2 w.2)
            ((hd.comp measurable_fst).mul (hd'.comp measurable_snd)) (B * B') (fun _ _ => hBB _ _ _ _)]
          simp_rw [integral_const_mul]
          rw [integral_mul_const]
      · rw [ite_eq_right hlm]
        by_cases h : l = j
        · have hmj : m ≠ j := fun e => hlm (h.trans e.symm)
          simp_rw [hs' (Z l _).2]
          exact free2 j j m l hmj hmj (Ne.symm hlm)
        · exact free2 j j l m h h hlm
    · rw [ite_eq_right hjk]
      by_cases hlm : l = m
      · subst hlm
        rw [ite_eq_left rfl]
        by_cases h : j = l
        · have hkl : k ≠ l := fun e => hjk (h.trans e.symm)
          simp_rw [hs (Z j _).1]
          exact free1 k j l l (Ne.symm hjk) hkl hkl
        · exact free1 j k l l hjk h h
      · rw [ite_eq_right hlm]
        have hpair : ∫ ω, H (Z j ω).1 (Z k ω).1 * H' (Z j ω).2 (Z k ω).2 ∂μ = I :=
          integral_pair hZ hind hlaw hjk (F := fun z w => H z.1 w.1 * H' z.2 w.2)
            ((hH.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
              (hH'.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))
            (B * B') (fun _ _ => hBB _ _ _ _)
        by_cases h1 : l = j ∧ m = k
        · obtain ⟨rfl, rfl⟩ := h1
          rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h => hjk h.1), add_zero]
          exact hpair
        by_cases h2 : l = k ∧ m = j
        · obtain ⟨rfl, rfl⟩ := h2
          rw [ite_eq_right h1, ite_eq_left ⟨rfl, rfl⟩, zero_add]
          simp_rw [hs' (Z l _).2]
          exact hpair
        rw [ite_eq_right h1, ite_eq_right h2, add_zero]
        by_cases hj : j ≠ l ∧ j ≠ m
        · exact free1 j k l m hjk hj.1 hj.2
        have hk : k ≠ l ∧ k ≠ m := by
          constructor
          · intro e
            apply hj
            constructor
            · exact fun e' => hjk (e'.trans e.symm)
            · exact fun e' => h2 ⟨e.symm, e'.symm⟩
          · intro e
            apply hj
            constructor
            · exact fun e' => h1 ⟨e'.symm, e.symm⟩
            · exact fun e' => hjk (e'.trans e.symm)
        simp_rw [hs (Z j _).1]
        exact free1 k j l m (Ne.symm hjk) hk.1 hk.2
  have hsum : ∀ j k : Fin N, (∑ l, ∑ m, ∫ ω, H (Z j ω).1 (Z k ω).1 * H' (Z l ω).2 (Z m ω).2 ∂μ)
      = if j = k then (N : ℝ) * (m1 * m2) + (α - m1 * m2) else 2 * I := by
    intro j k
    simp_rw [hterm]
    split_ifs with hjk
    · simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have : ∀ l, (if j = l then α else m1 * m2) = m1 * m2 + if j = l then α - m1 * m2 else 0 := by
        intro l; split_ifs <;> ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · have : ∀ l m : Fin N, (if l = m then (0 : ℝ) else
            (if l = j ∧ m = k then I else 0) + (if l = k ∧ m = j then I else 0))
          = (if l = j then (if m = k then I else 0) else 0) + (if l = k then (if m = j then I else 0) else 0) := by
        intro l m
        by_cases hlm : l = m
        · subst hlm
          have h1 : ¬ (l = j ∧ l = k) := fun h => hjk (h.1.symm.trans h.2)
          rw [ite_eq_left rfl, ← ite_and, ← ite_and, ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.2, h.1⟩), add_zero]
        · rw [ite_eq_right hlm, ite_and, ite_and]
      simp only [this, Finset.sum_add_distrib]
      rw [Finset.sum_comm, Finset.sum_comm (f := fun l m : Fin N => if l = k then (if m = j then I else 0) else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hprod : ∫ ω, doubleSum H (fun j => (Z j ω).1) * doubleSum H' (fun j => (Z j ω).2) ∂μ
      = m1 * m2 + (α - m1 * m2) / N + 2 * (1 - 1 / (N : ℝ)) * I := by
    have e : ∀ ω, doubleSum H (fun j => (Z j ω).1) * doubleSum H' (fun j => (Z j ω).2)
        = (1 / (N : ℝ)) ^ 2 * ∑ j, ∑ k, ∑ l, ∑ m, H (Z j ω).1 (Z k ω).1 * H' (Z l ω).2 (Z m ω).2 := by
      intro ω
      unfold doubleSum
      rw [mul_mul_mul_comm, ← sq]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
    simp_rw [e]
    rw [integral_const_mul]
    have h4 : ∫ ω, ∑ j, ∑ k, ∑ l, ∑ m, H (Z j ω).1 (Z k ω).1 * H' (Z l ω).2 (Z m ω).2 ∂μ
        = ∑ j, ∑ k, ∑ l, ∑ m, ∫ ω, H (Z j ω).1 (Z k ω).1 * H' (Z l ω).2 (Z m ω).2 ∂μ := by
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        integrable_finsetSum _ fun m _ => hi j k l m]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        integrable_finsetSum _ fun m _ => hi j k l m]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => hi j k l m]
      exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun m _ => hi j k l m
    rw [h4]
    simp_rw [hsum]
    have : ∀ j k : Fin N, (if j = k then (N : ℝ) * (m1 * m2) + (α - m1 * m2) else 2 * I)
        = 2 * I + if j = k then (N : ℝ) * (m1 * m2) + (α - m1 * m2) - 2 * I else 0 := by
      intro j k; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hL : ∀ (K : E → E → ℝ) (C : ℝ), Measurable (Function.uncurry K) → (∀ x y, |K x y| ≤ C) →
      ∀ (Y : Fin N → Ω → E), (∀ j, Measurable (Y j)) → MemLp (fun ω => doubleSum K (fun j => Y j ω)) 2 μ := by
    intro K C hK hC Y hY
    unfold doubleSum
    refine MemLp.const_mul ?_ _
    refine memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun k _ => ?_
    exact MemLp.of_bound (hK.comp ((hY j).prodMk (hY k))).aestronglyMeasurable C
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _ _)
  have hLd : MemLp (fun z : E × E => H z.1 z.1) 2 P :=
    MemLp.of_bound hd.aestronglyMeasurable B (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB _ _)
  have hLd' : MemLp (fun z : E × E => H' z.2 z.2) 2 P :=
    MemLp.of_bound hd'.aestronglyMeasurable B' (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB' _ _)
  have hc : cov[fun z => H z.1 z.1, fun z => H' z.2 z.2; P] = α - m1 * m2 := by
    rw [covariance_eq_sub hLd hLd']
    rfl
  rw [covariance_eq_sub (hL H B hH hB _ fun j => (hZ j).fst) (hL H' B' hH' hB' _ fun j => (hZ j).snd), hc]
  simp only [Pi.mul_apply]
  rw [hprod, hmean, hmean']
  ring

/-- The variance of the statistic for an i.i.d. batch. -/
theorem var_doubleSum {N : ℕ} (hN : 0 < N) {ν : Measure E} [IsProbabilityMeasure ν] {X : Fin N → Ω → E}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) (hlaw : ∀ j, μ.map (X j) = ν) {H : E → E → ℝ}
    (hH : Measurable (Function.uncurry H)) (hb : ∃ B, ∀ x y, |H x y| ≤ B) (hs : ∀ x y, H x y = H y x)
    (hdeg : ∀ x, ∫ y, H x y ∂ν = 0) :
    Var[fun ω => doubleSum H (fun j => X j ω); μ] =
      2 * (1 - 1 / (N : ℝ)) * ∫ x, ∫ y, H x y ^ 2 ∂ν ∂ν + Var[fun x => H x x; ν] / N := by
  have hdg : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  have hdH : Measurable fun x => H x x := hH.comp hdg
  have hm1 : ∀ x, Measurable fun z : E × E => H x z.1 := fun x =>
    hH.comp (measurable_const.prodMk measurable_fst)
  have hm2 : ∀ x, Measurable fun z : E × E => H x z.2 := fun x =>
    hH.comp (measurable_const.prodMk measurable_snd)
  have h := cov_doubleSum (μ := μ) (P := ν.map fun x => (x, x)) hN (Z := fun j ω => (X j ω, X j ω))
    (fun j => hdg.comp (hX j)) (hind.comp (fun _ x => (x, x)) fun _ => hdg)
    (fun j => by rw [← hlaw j, Measure.map_map hdg (hX j)]; rfl) hH hH hb hb hs hs
    (fun x => by rw [integral_map hdg.aemeasurable (hm1 x).aestronglyMeasurable]; exact hdeg x)
    (fun x => by rw [integral_map hdg.aemeasurable (hm2 x).aestronglyMeasurable]; exact hdeg x)
  have hTm : Measurable fun ω => doubleSum H (fun j => X j ω) := by
    unfold doubleSum
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ =>
      hH.comp ((hX j).prodMk (hX k)))
  rw [← covariance_self hTm.aemeasurable, h]
  have hI : ∫ z, ∫ w, H z.1 w.1 * H z.2 w.2 ∂(ν.map fun x => (x, x)) ∂(ν.map fun x => (x, x))
      = ∫ x, ∫ y, H x y ^ 2 ∂ν ∂ν := by
    have hF : Measurable fun p : (E × E) × (E × E) => H p.1.1 p.2.1 * H p.1.2 p.2.2 :=
      (hH.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
        (hH.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
    have hin : StronglyMeasurable fun z : E × E =>
        ∫ w, H z.1 w.1 * H z.2 w.2 ∂(ν.map fun x => (x, x)) :=
      hF.stronglyMeasurable.integral_prod_right'
    rw [integral_map hdg.aemeasurable hin.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [integral_map hdg.aemeasurable
      (show Measurable (fun w : E × E => H x w.1 * H x w.2) from (hm1 x).mul (hm2 x)).aestronglyMeasurable]
    simp_rw [sq]
  have hC : cov[fun z => H z.1 z.1, fun z => H z.2 z.2; ν.map fun x => (x, x)] = Var[fun x => H x x; ν] := by
    rw [covariance_map_fun (X := fun z : E × E => H z.1 z.1) (Y := fun z : E × E => H z.2 z.2) (hdH.comp measurable_fst).aestronglyMeasurable
      (hdH.comp measurable_snd).aestronglyMeasurable hdg.aemeasurable]
    exact covariance_self hdH.aemeasurable
  rw [hI, hC]

/-! ### Non-vacuity -/

/-- Truncation to `[-1, 1]`. -/
noncomputable def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- The fair law on `{-1, 1}`. -/
noncomputable def signLaw : Measure ℝ := (2⁻¹ : ENNReal) • (Measure.dirac (-1) + Measure.dirac 1)

instance : IsProbabilityMeasure signLaw := by
  constructor
  simp only [signLaw, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

lemma integral_signLaw (f : ℝ → ℝ) : ∫ x, f x ∂signLaw = (f (-1) + f 1) / 2 := by
  have h : ∀ a : ℝ, Integrable f (Measure.dirac a) := fun a => integrable_dirac (by simp)
  rw [signLaw, integral_smul_measure, integral_add_measure (h _) (h _), integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

lemma measurable_clip : Measurable clip := measurable_const.max (measurable_const.min measurable_id)

lemma abs_clip_le (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

@[simp] lemma clip_one : clip 1 = 1 := by norm_num [clip]

@[simp] lemma clip_neg_one : clip (-1) = -1 := by norm_num [clip]

lemma iIndepFun_signs : iIndepFun (fun (j : Fin 2) (ω : Fin 2 → ℝ) => ω j) (Measure.pi fun _ => signLaw) :=
  iIndepFun_pi (μ := fun _ : Fin 2 => signLaw) (X := fun _ x => x) fun _ => aemeasurable_id

lemma law_signs (j : Fin 2) : (Measure.pi fun _ : Fin 2 => signLaw).map (fun ω => ω j) = signLaw :=
  (measurePreserving_eval (fun _ : Fin 2 => signLaw) j).map_eq

/-- All hypotheses of `var_doubleSum` hold for two independent fair signs and the truncated kernel `x y`, and the
variance equals `1`. -/
theorem doubleSum_content :
    let H : ℝ → ℝ → ℝ := fun x y => clip x * clip y
    let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ => signLaw
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j ω => ω j
    (∀ j, Measurable (X j)) ∧ iIndepFun X μ ∧ (∀ j, μ.map (X j) = signLaw) ∧
      Measurable (Function.uncurry H) ∧ (∃ B, ∀ x y, |H x y| ≤ B) ∧ (∀ x y, H x y = H y x) ∧
      (∀ x, ∫ y, H x y ∂signLaw = 0) ∧ Var[fun ω => doubleSum H (fun j => X j ω); μ] = 1 := by
  intro H μ X
  have h1 : ∀ j, Measurable (X j) := fun j => measurable_pi_apply j
  have h2 : iIndepFun X μ := iIndepFun_signs
  have h3 : ∀ j, μ.map (X j) = signLaw := law_signs
  have h4 : Measurable (Function.uncurry H) :=
    (measurable_clip.comp measurable_fst).mul (measurable_clip.comp measurable_snd)
  have h5 : ∃ B, ∀ x y, |H x y| ≤ B := ⟨1, fun x y => by
    simp only [H, abs_mul]
    exact (mul_le_mul (abs_clip_le x) (abs_clip_le y) (abs_nonneg _) zero_le_one).trans (one_mul 1).le⟩
  have h6 : ∀ x y, H x y = H y x := fun x y => mul_comm _ _
  have h7 : ∀ x, ∫ y, H x y ∂signLaw = 0 := fun x => by
    rw [integral_signLaw]; simp [H]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rw [var_doubleSum two_pos h1 h2 h3 h4 h5 h6 h7]
  have hv : Var[fun x => H x x; signLaw] = 0 := by
    rw [variance_eq_integral (show Measurable (fun x => H x x) from
      measurable_clip.mul measurable_clip).aemeasurable]
    simp [integral_signLaw, H]
  rw [hv]
  simp only [integral_signLaw, H, clip_one, clip_neg_one]
  norm_num

/-- Degeneracy is needed: for the truncated kernel `x + y`, which is bounded and symmetric but not degenerate,
the left side of `var_doubleSum` equals `8` and the right side equals `4`. -/
theorem doubleSum_needs_degenerate :
    let H : ℝ → ℝ → ℝ := fun x y => clip x + clip y
    Var[fun ω : Fin 2 → ℝ => doubleSum H (fun j => ω j); Measure.pi fun _ => signLaw] = 8 ∧
      2 * (1 - 1 / ((2 : ℕ) : ℝ)) * ∫ x, ∫ y, H x y ^ 2 ∂signLaw ∂signLaw
        + Var[fun x => H x x; signLaw] / ((2 : ℕ) : ℝ) = 4 := by
  intro H
  have hvc : Var[clip; signLaw] = 1 := by
    rw [variance_eq_integral measurable_clip.aemeasurable]
    simp [integral_signLaw]
  constructor
  · have e : (fun ω : Fin 2 → ℝ => doubleSum H (fun j => ω j))
        = fun ω => 2 * (clip (ω 0) + clip (ω 1)) := by
      funext ω
      simp only [doubleSum, H, Fin.sum_univ_two, Nat.cast_ofNat]
      ring
    have hL : ∀ j : Fin 2, MemLp (fun ω : Fin 2 → ℝ => clip (ω j)) 2 (Measure.pi fun _ => signLaw) :=
      fun j => MemLp.of_bound (measurable_clip.comp (measurable_pi_apply j)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_clip_le _)
    have hv : ∀ j : Fin 2, Var[fun ω : Fin 2 → ℝ => clip (ω j); Measure.pi fun _ => signLaw] = 1 := by
      intro j
      rw [← hvc]
      conv_rhs => rw [← law_signs j]
      exact (variance_map measurable_clip.aemeasurable (measurable_pi_apply j).aemeasurable).symm
    have hi : IndepFun (fun ω : Fin 2 → ℝ => clip (ω 0)) (fun ω => clip (ω 1))
        (Measure.pi fun _ => signLaw) :=
      (iIndepFun_signs.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp measurable_clip measurable_clip
    rw [e, variance_const_mul, hi.variance_fun_add (hL 0) (hL 1), hv, hv]
    norm_num
  · have hv : Var[fun x => H x x; signLaw] = 4 := by
      have : (fun x => H x x) = fun x => 2 * clip x := by
        funext x; simp only [H]; ring
      rw [this, variance_const_mul, hvc]
      norm_num
    rw [hv]
    simp only [integral_signLaw, H, clip_one, clip_neg_one]
    norm_num

end SigregVar
