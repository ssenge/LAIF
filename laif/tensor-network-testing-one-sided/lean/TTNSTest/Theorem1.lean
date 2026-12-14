import TTNSTest.Words

/-!
# Theorem 1: the one-sided lower bound

The hard instance of [1, Section 4] puts on every edge the letter law
`p = (1 - δ, δ/(d - 1), ..., δ/(d - 1))` on `d` letters, `δ = 4ε²/m`. A word of `N` letters is
drawn with weight `∏ i, p (x i)`, and `edgeAcc N r d δ` is the weight of the words with no strictly
decreasing subsequence of length `r + 1`.

* `edge_rej_le`: the rejected words have weight at most `C(N, r) δ^r / r!` (the edge lemma).
* `theorem1_edge`: under `N ≤ m^(1 - 1/r) r² / (8 e² ε²)`, `edgeAcc N r d (4ε²/m) ^ m ≥ 3/4`.
* `HardInstanceAcc` (hypothesis, [1, Lemma 4.2 and Eq. (19)]): every one-sided test with `N`
  copies accepts the hard instance with probability at least `edgeAcc N r d δ ^ m`.
* `theorem1`: under this hypothesis every such test accepts with probability at least `3/4`.
* Non-vacuity: `hardInstanceAcc_sat` (the hypothesis is satisfiable), `theorem1_content` (the
  acceptance `edgeAcc` can be below `3/4`, so the condition on `N` matters).
-/

namespace TTNSTest

open Finset

/-- Letter law of the hard instance on `d` letters, as a function on `ℕ`. -/
noncomputable def hardP (d : ℕ) (δ : ℝ) (b : ℕ) : ℝ :=
  if b = 0 then 1 - δ else if b < d then δ / (d - 1) else 0

variable {d : ℕ} {δ : ℝ}

theorem hardP_nonneg (hd : 2 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (b : ℕ) : 0 ≤ hardP d δ b := by
  have hd1 : (0 : ℝ) ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold hardP
  split_ifs
  · linarith
  · exact div_nonneg hδ0 hd1
  · exact le_refl _

theorem hardP_succ (k : ℕ) (i : ℕ) (hi : i < k) : hardP (k + 1) δ (i + 1) = δ / k := by
  unfold hardP
  rw [if_neg (by omega), if_pos (by omega)]
  push_cast; ring_nf

theorem hardP_sum (hd : 2 ≤ d) : ∑ a : Fin d, hardP d δ a = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  rw [Fin.sum_univ_succ]
  have h : ∀ i : Fin k, hardP (k + 1) δ ((i.succ : Fin (k + 1)) : ℕ) = δ / k := fun i => by
    rw [Fin.val_succ]; exact hardP_succ k i i.2
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.val_zero]
  unfold hardP
  rw [if_pos rfl]
  field_simp
  ring

theorem tail_sum (hd : 2 ≤ d) : S (qt (hardP d δ)) d = δ := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  unfold S
  rw [sum_range_succ']
  have h : ∀ i ∈ range k, qt (hardP (k + 1) δ) (i + 1) = δ / k := fun i hi => by
    unfold qt; rw [if_neg (by omega)]; exact hardP_succ k i (mem_range.1 hi)
  rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]
  unfold qt
  rw [if_pos rfl]
  field_simp
  ring

theorem qt_nonneg (hd : 2 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (b : ℕ) : 0 ≤ qt (hardP d δ) b := by
  unfold qt; split_ifs
  · exact le_refl _
  · exact hardP_nonneg hd hδ0 hδ1 b

open Classical in
/-- Edge lemma: rejected words have weight at most `C(N, r) δ^r / r!`. -/
theorem edge_rej_le (hd : 2 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (N r : ℕ) :
    ∑ x : Fin N → Fin d, (if Rej r x then ∏ i, hardP d δ (x i) else 0)
      ≤ (N.choose r : ℝ) * δ ^ r / r.factorial := by
  refine (word_bound _ (hardP_nonneg hd hδ0 hδ1) (hardP_sum hd) N r).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have := T_le (qt_nonneg hd hδ0 hδ1) r d
  rwa [tail_sum hd] at this

open Classical in
/-- Weight of the words accepted by the rank test at one edge. -/
noncomputable def edgeAcc (N r d : ℕ) (δ : ℝ) : ℝ :=
  ∑ x : Fin N → Fin d, if Rej r x then 0 else ∏ i, hardP d δ (x i)

open Classical in
theorem edgeAcc_eq (hd : 2 ≤ d) (N r : ℕ) :
    edgeAcc N r d δ = 1 - ∑ x : Fin N → Fin d, (if Rej r x then ∏ i, hardP d δ (x i) else 0) := by
  have htot : ∑ x : Fin N → Fin d, ∏ i, hardP d δ (x i) = 1 := by
    have := Fintype.prod_sum (fun (_ : Fin N) (a : Fin d) => hardP d δ a)
    rw [← this]
    simp [hardP_sum hd]
  unfold edgeAcc
  rw [← htot, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

/-- Theorem 1 on the classical side: the accepted words at each of the `m` edges, raised to the
power `m`, have weight at least `3/4`. -/
theorem theorem1_edge {m r N : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hr : 2 ≤ r) (hε : 0 < ε)
    (hε6 : ε ^ 2 ≤ 1 / 6) (hd : 2 ≤ d)
    (hN : (N : ℝ) ≤ (m : ℝ) ^ (1 - (r : ℝ)⁻¹) * r ^ 2 / (8 * Real.exp 1 ^ 2 * ε ^ 2)) :
    3 / 4 ≤ edgeAcc N r d (4 * ε ^ 2 / m) ^ m := by
  classical
  set δ : ℝ := 4 * ε ^ 2 / m with hδdef
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one hmpos]; linarith
  set R := ∑ x : Fin N → Fin d, (if Rej r x then ∏ i, hardP d δ (x i) else 0)
  have hR0 : 0 ≤ R := sum_nonneg fun x _ => by
    split_ifs
    · exact prod_nonneg fun i _ => hardP_nonneg hd hδ0 hδ1 _
    · exact le_refl _
  have hRq : R ≤ 1 / (4 * m) := (edge_rej_le hd hδ0 hδ1 N r).trans (edge_q_le hm hr hε hN)
  have hR2 : R ≤ 2 := by
    have : 1 / (4 * (m : ℝ)) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -R) m
  have hmR : (m : ℝ) * R ≤ 1 / 4 := by
    calc (m : ℝ) * R ≤ m * (1 / (4 * m)) := mul_le_mul_of_nonneg_left hRq hmpos.le
      _ = 1 / 4 := by field_simp
  rw [edgeAcc_eq hd]
  calc (3 : ℝ) / 4 ≤ 1 + m * (-R) := by linarith
    _ ≤ (1 + -R) ^ m := hb
    _ = (1 - R) ^ m := by ring_nf

/-- Hypothesis ([1, Lemma 4.2 and Eq. (19)], reference [1] of the README, arXiv:2410.21417): every one-sided test of `TTNS(G, r)` with `N` copies accepts
the hard instance with `m` edges, `d` letters per edge and tail weight `δ` with probability
`acc ≥ edgeAcc N r d δ ^ m`. -/
def HardInstanceAcc (N r d m : ℕ) (δ : ℝ) (acc : ℝ) : Prop := edgeAcc N r d δ ^ m ≤ acc

/-- Theorem 1: under `HardInstanceAcc`, every one-sided test with
`N ≤ m^(1 - 1/r) r² / (8 e² ε²)` copies accepts the hard instance with probability at least
`3/4`. -/
theorem theorem1 {m r N : ℕ} {ε acc : ℝ} (hm : 1 ≤ m) (hr : 2 ≤ r) (hε : 0 < ε)
    (hε6 : ε ^ 2 ≤ 1 / 6) (hd : 2 ≤ d)
    (hN : (N : ℝ) ≤ (m : ℝ) ^ (1 - (r : ℝ)⁻¹) * r ^ 2 / (8 * Real.exp 1 ^ 2 * ε ^ 2))
    (hacc : HardInstanceAcc N r d m (4 * ε ^ 2 / m) acc) : 3 / 4 ≤ acc :=
  (theorem1_edge hm hr hε hε6 hd hN).trans hacc

/-- Non-vacuity: `HardInstanceAcc` holds with `acc = edgeAcc ^ m`. -/
theorem hardInstanceAcc_sat (N r d m : ℕ) (δ : ℝ) :
    HardInstanceAcc N r d m δ (edgeAcc N r d δ ^ m) := le_refl _

open Classical in
/-- Content: the conclusion `3/4 ≤ edgeAcc ^ m` can fail. For `N = 2`, `r = 1`, `d = 2`,
`δ = 1/2` the word `(1, 0)` has weight `1/4` and is rejected, so with `m = 2` edges
`edgeAcc ^ 2 ≤ 9/16 < 3/4`. -/
theorem theorem1_content : edgeAcc 2 1 2 (1 / 2) ^ 2 < 3 / 4 := by
  have hrej : Rej 1 (![1, 0] : Fin 2 → Fin 2) := rej_example
  have hw : ∏ i, hardP 2 (1 / 2) ((![1, 0] : Fin 2 → Fin 2) i) = 1 / 4 := by
    simp [Fin.prod_univ_two, hardP] <;> norm_num
  have hle := single_le_sum (f := fun x : Fin 2 → Fin 2 =>
        if Rej 1 x then ∏ i, hardP 2 (1 / 2) (x i) else 0)
      (fun x _ => by
        split_ifs
        · exact prod_nonneg fun i _ => hardP_nonneg (le_refl 2) (by norm_num) (by norm_num) _
        · exact le_refl _) (mem_univ (![1, 0] : Fin 2 → Fin 2))
  simp only [if_pos hrej, hw] at hle
  have h0 : 0 ≤ edgeAcc 2 1 2 (1 / 2) := by
    unfold edgeAcc
    refine sum_nonneg fun x _ => ?_
    split_ifs
    · exact le_refl _
    · exact prod_nonneg fun i _ => hardP_nonneg (le_refl 2) (by norm_num) (by norm_num) _
  rw [edgeAcc_eq (le_refl 2)] at h0 ⊢
  nlinarith

end TTNSTest
