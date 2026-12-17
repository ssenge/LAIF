import Mathlib
import U04T1_Count
namespace U04T1

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

/-- The characters that are trivial on all of `c_1, ..., c_s`. -/
noncomputable def perp {N : ℕ} {s : ℕ} (c : Fin s → (ZMod N)ˣ) : Finset (DirichletCharacter ℂ N) :=
  Finset.univ.filter fun χ => ∀ i, χ ((c i : (ZMod N)ˣ) : ZMod N) = 1

lemma one_mem_perp {N : ℕ} {s : ℕ} (c : Fin s → (ZMod N)ˣ) : (1 : DirichletCharacter ℂ N) ∈ perp c := by
  simp [perp]

lemma perp_card_pos {N : ℕ} {s : ℕ} (c : Fin s → (ZMod N)ˣ) : 0 < (perp c).card :=
  Finset.card_pos.mpr ⟨_, one_mem_perp c⟩

/-- On `⊥`, the character sum is the full cube count. -/
lemma FU_perp {N : ℕ} {s : ℕ} (c : Fin s → (ZMod N)ˣ) (H : ℕ) {χ : DirichletCharacter ℂ N}
    (hχ : χ ∈ perp c) : FU χ H c = ((2 * H + 1 : ℕ) : ℂ) ^ s := by
  unfold FU
  have : ∀ i, ∑ h ∈ Icc (-(H : ℤ)) H, (χ ((c i : (ZMod N)ˣ) : ZMod N)) ^ h = ((2 * H + 1 : ℕ) : ℂ) := by
    intro i
    have h1 := (Finset.mem_filter.mp hχ).2 i
    rw [h1]
    simp only [one_zpow, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have : (↑H + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
    rw [this]
  simp_rw [this]
  simp

/-- A nontrivial root of unity of order dividing `o` has a geometric sum over `[-H,H]` of norm `≤ o`. -/
lemma geom_bound (z : ℂ) (o H : ℕ) (hz : z ^ o = 1) (hz1 : z ≠ 1) (ho : 0 < o) :
    ‖∑ h ∈ Icc (-(H : ℤ)) H, z ^ h‖ ≤ o := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, zero_pow ho.ne'] at hz; exact zero_ne_one hz
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz ho.ne'
  have hIcc : Icc (-(H : ℤ)) H = (range (2 * H + 1)).image (fun j : ℕ => (j : ℤ) - H) := by
    ext x; simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro h; exact ⟨(x + H).toNat, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hIcc, Finset.sum_image (fun a _ b _ h => by simpa using h)]
  have e : ∀ j : ℕ, z ^ ((j : ℤ) - H) = z ^ (-(H : ℤ)) * z ^ j := by
    intro j
    rw [sub_eq_add_neg, add_comm, zpow_add₀ hz0]; simp
  simp_rw [e]
  rw [← Finset.mul_sum, norm_mul, norm_zpow, hn, one_zpow, one_mul]
  set m := 2 * H + 1
  have hsum : ∑ j ∈ range m, z ^ j = ∑ j ∈ range (m % o), z ^ j := by
    have h1 : (z - 1) * ∑ j ∈ range m, z ^ j = z ^ m - 1 := mul_geom_sum z m
    have h2 : (z - 1) * ∑ j ∈ range (m % o), z ^ j = z ^ (m % o) - 1 := mul_geom_sum z _
    have h3 : z ^ m = z ^ (m % o) := pow_eq_pow_mod m hz
    have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    apply mul_left_cancel₀ hne
    rw [h1, h2, h3]
  rw [hsum]
  calc ‖∑ j ∈ range (m % o), z ^ j‖ ≤ ∑ j ∈ range (m % o), ‖z ^ j‖ := norm_sum_le _ _
    _ = (m % o : ℕ) := by simp [norm_pow, hn]
    _ ≤ o := by exact_mod_cast (Nat.mod_lt m ho).le

/-- Complex numbers that are roots of unity of order `< T`. -/
noncomputable def Rset (T : ℕ) : Finset ℂ :=
  (range T).biUnion fun o => Polynomial.nthRootsFinset o (1 : ℂ)

lemma Rset_card (T : ℕ) : (Rset T).card ≤ T * T := by
  unfold Rset
  calc _ ≤ ∑ o ∈ range T, (Polynomial.nthRootsFinset o (1 : ℂ)).card := Finset.card_biUnion_le
    _ ≤ ∑ o ∈ range T, T := by
        refine Finset.sum_le_sum fun o ho => ?_
        have h1 : (Polynomial.nthRootsFinset o (1 : ℂ)).card ≤ o := by
          rw [Polynomial.nthRootsFinset_def]
          exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
        have := mem_range.mp ho
        omega
    _ = T * T := by simp [mul_comm]

lemma one_mem_Rset {T : ℕ} (hT : 2 ≤ T) : (1 : ℂ) ∈ Rset T := by
  unfold Rset
  rw [mem_biUnion]
  exact ⟨1, mem_range.mpr (by omega), by
    rw [Polynomial.mem_nthRootsFinset (by norm_num)]; simp⟩

lemma mem_Rset {T o : ℕ} {z : ℂ} (ho : 0 < o) (hoT : o < T) (hz : z ^ o = 1) : z ∈ Rset T := by
  unfold Rset
  rw [mem_biUnion]
  exact ⟨o, mem_range.mpr hoT, by rw [Polynomial.mem_nthRootsFinset ho]; exact hz⟩

/-- The values `χ(c_i)`. -/
noncomputable def tvec {N s : ℕ} (c : Fin s → (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) : Fin s → ℂ :=
  fun i => χ ((c i : (ZMod N)ˣ) : ZMod N)

lemma fiber_card_le {N s : ℕ} [NeZero N] (c : Fin s → (ZMod N)ˣ) (y : Fin s → ℂ) :
    (Finset.univ.filter fun χ : DirichletCharacter ℂ N => tvec c χ = y).card ≤ (perp c).card := by
  rcases (Finset.univ.filter fun χ : DirichletCharacter ℂ N => tvec c χ = y).eq_empty_or_nonempty
    with h | ⟨χ0, hχ0⟩
  · rw [h]; simp
  have h0 : ∀ i, χ0 ((c i : (ZMod N)ˣ) : ZMod N) = y i := fun i => by
    have := (Finset.mem_filter.mp hχ0).2
    exact congrFun this i
  apply Finset.card_le_card_of_injOn (fun χ => χ * χ0⁻¹)
  · intro χ hχ
    have := (Finset.mem_filter.mp (Finset.mem_coe.mp hχ)).2
    simp only [Finset.mem_coe, perp, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    have h1 : χ ((c i : (ZMod N)ˣ) : ZMod N) = y i := congrFun this i
    rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv', h0 i, h1]
    have : y i ≠ 0 := by
      rw [← h0 i]
      have := MultiFactor.norm_chi_eq_one χ0 (Units.isUnit (c i))
      intro h; rw [h] at this; simp at this
    exact mul_inv_cancel₀ this
  · intro a _ b _ h
    exact mul_right_cancel h

/-- Weight of one coordinate. -/
noncomputable def wt (H T : ℕ) (z : ℂ) : ℝ := (if z = 1 then ((2 * H + 1 : ℕ) : ℝ) else 0) + T

lemma FU_norm_le {N s : ℕ} [NeZero N] (c : Fin s → (ZMod N)ˣ) (H T : ℕ) {χ : DirichletCharacter ℂ N}
    (hχ : orderOf χ < T) : ‖FU χ H c‖ ≤ ∏ i, (if tvec c χ i = 1 then ((2 * H + 1 : ℕ) : ℝ) else T) := by
  unfold FU
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  by_cases h1 : tvec c χ i = 1
  · rw [if_pos h1]
    have : χ ((c i : (ZMod N)ˣ) : ZMod N) = 1 := h1
    rw [this]
    simp only [one_zpow, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have : (↑H + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
    rw [this]; exact (Complex.norm_natCast _).le
  · rw [if_neg h1]
    have hpos : 0 < orderOf χ := orderOf_pos χ
    have hz : (χ ((c i : (ZMod N)ˣ) : ZMod N)) ^ (orderOf χ) = 1 := by
      rw [← MulChar.pow_apply_coe χ (orderOf χ) (c i), pow_orderOf_eq_one]; simp
    refine (geom_bound _ _ H hz h1 hpos).trans ?_
    exact_mod_cast hχ.le

/-- The `B` part of the character sum: characters not trivial on `c` of order `< T`. -/
theorem Bpart {N s : ℕ} [NeZero N] (c : Fin s → (ZMod N)ˣ) (H T : ℕ) (hT : 2 ≤ T) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ ∉ perp c ∧ orderOf χ < T),
        ‖FU χ H c‖ ≤
      (perp c).card * (((2 * H + 1 : ℕ) + (T : ℝ) ^ 3) ^ s - ((2 * H + 1 : ℕ) : ℝ) ^ s) := by
  set Bset := Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ ∉ perp c ∧ orderOf χ < T)
    with hB
  set P : Finset (Fin s → ℂ) := Fintype.piFinset (fun _ => Rset T) with hP
  set one : Fin s → ℂ := fun _ => 1 with hone
  set W : (Fin s → ℂ) → ℝ := fun y => ∏ i, (if y i = 1 then ((2 * H + 1 : ℕ) : ℝ) else T) with hW
  have hmaps : ∀ χ ∈ Bset, tvec c χ ∈ P.erase one := by
    intro χ hχ
    simp only [hB, mem_filter, mem_univ, true_and] at hχ
    rw [mem_erase]
    refine ⟨?_, ?_⟩
    · intro h
      apply hχ.1
      simp only [perp, mem_filter, mem_univ, true_and]
      intro i
      exact congrFun h i
    · rw [hP, Fintype.mem_piFinset]
      intro i
      have hpos : 0 < orderOf χ := orderOf_pos χ
      refine mem_Rset hpos hχ.2 ?_
      show (χ ((c i : (ZMod N)ˣ) : ZMod N)) ^ (orderOf χ) = 1
      rw [← MulChar.pow_apply_coe χ (orderOf χ) (c i), pow_orderOf_eq_one]; simp
  have step1 : ∑ χ ∈ Bset, ‖FU χ H c‖ ≤ ∑ χ ∈ Bset, W (tvec c χ) :=
    Finset.sum_le_sum fun χ hχ => by
      simp only [hB, mem_filter, mem_univ, true_and] at hχ
      exact FU_norm_le c H T hχ.2
  have step2 : ∀ y ∈ P.erase one,
      ∑ χ ∈ Bset.filter (fun χ => tvec c χ = y), W (tvec c χ) ≤ (perp c).card * W y := by
    intro y hy
    have hWnn : 0 ≤ W y := Finset.prod_nonneg fun i _ => by split_ifs <;> positivity
    calc ∑ χ ∈ Bset.filter (fun χ => tvec c χ = y), W (tvec c χ)
        = (Bset.filter (fun χ => tvec c χ = y)).card * W y := by
          rw [Finset.sum_congr rfl (fun χ hχ => by rw [(Finset.mem_filter.mp hχ).2]),
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ (perp c).card * W y := by
          apply mul_le_mul_of_nonneg_right _ hWnn
          exact_mod_cast (Finset.card_le_card (fun χ hχ => by
            simp only [mem_filter, mem_univ, true_and] at hχ ⊢; exact hχ.2)).trans
              (fiber_card_le c y)
  have hone1 : one ∈ P := by
    rw [hP, Fintype.mem_piFinset]; exact fun _ => one_mem_Rset hT
  have hsplit : ∑ y ∈ P.erase one, W y = ∑ y ∈ P, W y - W one := by
    rw [Finset.sum_erase_eq_sub hone1]
  have hWone : W one = ((2 * H + 1 : ℕ) : ℝ) ^ s := by simp [hW, hone]
  have hprod : ∑ y ∈ P, W y = (∑ z ∈ Rset T, (if z = 1 then ((2 * H + 1 : ℕ) : ℝ) else T)) ^ s := by
    have := Finset.prod_univ_sum (fun _ : Fin s => Rset T)
      (fun _ z => (if z = 1 then ((2 * H + 1 : ℕ) : ℝ) else (T : ℝ)))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [this]
  have hRsum : ∑ z ∈ Rset T, (if z = 1 then ((2 * H + 1 : ℕ) : ℝ) else (T : ℝ)) ≤
      ((2 * H + 1 : ℕ) : ℝ) + (T : ℝ) ^ 3 := by
    have h1 : ∀ z ∈ Rset T, (if z = 1 then ((2 * H + 1 : ℕ) : ℝ) else (T : ℝ)) ≤
        (if z = 1 then ((2 * H + 1 : ℕ) : ℝ) else 0) + T := by
      intro z _; split_ifs <;> simp
    calc _ ≤ ∑ z ∈ Rset T, ((if z = 1 then ((2 * H + 1 : ℕ) : ℝ) else 0) + T) :=
          Finset.sum_le_sum h1
      _ = ((2 * H + 1 : ℕ) : ℝ) + (Rset T).card * T := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          simp [one_mem_Rset hT]
      _ ≤ _ := by
          have : ((Rset T).card : ℝ) ≤ (T : ℝ) * T := by exact_mod_cast Rset_card T
          nlinarith [(Nat.cast_nonneg T : (0:ℝ) ≤ T)]
  have hbase : (0 : ℝ) ≤ ∑ z ∈ Rset T, (if z = 1 then ((2 * H + 1 : ℕ) : ℝ) else (T : ℝ)) :=
    Finset.sum_nonneg fun z _ => by split_ifs <;> positivity
  calc ∑ χ ∈ Bset, ‖FU χ H c‖ ≤ ∑ χ ∈ Bset, W (tvec c χ) := step1
    _ = ∑ y ∈ P.erase one, ∑ χ ∈ Bset.filter (fun χ => tvec c χ = y), W (tvec c χ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ y ∈ P.erase one, (perp c).card * W y := Finset.sum_le_sum step2
    _ = (perp c).card * ∑ y ∈ P.erase one, W y := (Finset.mul_sum _ _ _).symm
    _ ≤ (perp c).card * (((2 * H + 1 : ℕ) + (T : ℝ) ^ 3) ^ s - ((2 * H + 1 : ℕ) : ℝ) ^ s) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [hsplit, hprod, hWone]
        have := pow_le_pow_left₀ hbase hRsum s
        linarith

end U04T1
