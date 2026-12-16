import Mathlib

/-!
# The marked fraction of the search space

The search space is `Fin K × A` (a partition index `s₁ < K` reduced modulo `M`, and a field value
`a ∈ A`). If a fixed fraction `P` of the `M` partitions is admissible and each admissible
partition has at least half of the values `a` marked, then at least a fraction `P / 4` of the whole
space is marked, provided `K ≥ M`.
-/

namespace U01C11

theorem fiber_card_ge {K M : ℕ} (hM : 0 < M) (π : Fin M) :
    K / M ≤ (Finset.univ.filter (fun s : Fin K => s.val % M = π.val)).card := by
  classical
  have hlt : ∀ q : Fin (K / M), π.val + q.val * M < K := by
    intro q
    have h1 : (q.val + 1) * M ≤ K / M * M := Nat.mul_le_mul_right _ q.2
    have h2 : K / M * M ≤ K := Nat.div_mul_le_self K M
    have := π.2
    nlinarith
  have key : (Finset.univ : Finset (Fin (K / M))).card ≤
      (Finset.univ.filter (fun s : Fin K => s.val % M = π.val)).card := by
    apply Finset.card_le_card_of_injOn (fun q => (⟨π.val + q.val * M, hlt q⟩ : Fin K))
    · intro q _
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt π.2
    · intro q _ q' _ h
      have : π.val + q.val * M = π.val + q'.val * M := congrArg Fin.val h
      have : q.val = q'.val := Nat.eq_of_mul_eq_mul_right hM (by omega)
      exact Fin.ext this
  simpa using key

/-- At least a fraction `P / 4` of `Fin K × A` is marked. -/
theorem marked_fraction {K M : ℕ} (hM : 0 < M) (hK : M ≤ K) {A : Type*} [Fintype A]
    [DecidableEq A] (f : Fin M → A → Bool) (P : ℝ) (hP : 0 ≤ P) (Adm : Finset (Fin M))
    (hAdm : P * M ≤ Adm.card)
    (hf : ∀ π ∈ Adm, Fintype.card A ≤ 2 * (Finset.univ.filter (fun a => f π a = true)).card) :
    P * (K * Fintype.card A) ≤
      4 * ((Finset.univ : Finset (Fin K × A)).filter
        (fun p => f ⟨p.1.val % M, Nat.mod_lt _ hM⟩ p.2 = true)).card := by
  classical
  set g : Fin M → ℕ := fun π => (Finset.univ.filter (fun a => f π a = true)).card with hg
  set c : Fin K → Fin M := fun s => ⟨s.val % M, Nat.mod_lt _ hM⟩ with hc
  have ht : ((Finset.univ : Finset (Fin K × A)).filter (fun p => f (c p.1) p.2 = true)).card =
      ∑ s : Fin K, g (c s) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [hg]; simp only [Finset.card_filter]
  have hfib : ∑ s : Fin K, g (c s) =
      ∑ π : Fin M, (Finset.univ.filter (fun s : Fin K => c s = π)).card * g π := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin K)) c (fun s => g (c s))]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.1 hs).2]), Finset.sum_const,
      smul_eq_mul]
  have hq : ∀ π : Fin M, K / M ≤ (Finset.univ.filter (fun s : Fin K => c s = π)).card := by
    intro π
    have := fiber_card_ge (K := K) hM π
    refine this.trans (le_of_eq ?_)
    congr 1
  have hKM : 1 ≤ K / M := (Nat.one_le_div_iff hM).2 hK
  have hlow : ∑ π ∈ Adm, (K / M) * g π ≤ ∑ s : Fin K, g (c s) := by
    rw [hfib]
    calc ∑ π ∈ Adm, (K / M) * g π ≤ ∑ π ∈ Adm, (Finset.univ.filter (fun s : Fin K => c s = π)).card * g π :=
          Finset.sum_le_sum (fun π _ => Nat.mul_le_mul_right _ (hq π))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h2 : ∑ π ∈ Adm, (K / M) * Fintype.card A ≤ 2 * ∑ π ∈ Adm, (K / M) * g π := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun π hπ => ?_)
    have := hf π hπ
    nlinarith
  rw [Finset.sum_const, smul_eq_mul] at h2
  rw [ht]
  -- real arithmetic
  have hKq : K ≤ 2 * (K / M) * M := by
    have h1 : K = M * (K / M) + K % M := (Nat.div_add_mod K M).symm
    have h2 : K % M < M := Nat.mod_lt _ hM
    nlinarith
  have hKr : (K : ℝ) ≤ 2 * ((K / M : ℕ) : ℝ) * M := by exact_mod_cast hKq
  have h2r : (Adm.card : ℝ) * (((K / M : ℕ) : ℝ) * Fintype.card A) ≤
      2 * ((∑ s : Fin K, g (c s) : ℕ) : ℝ) := by
    have : Adm.card * ((K / M) * Fintype.card A) ≤ 2 * ∑ s : Fin K, g (c s) := by
      calc _ ≤ 2 * ∑ π ∈ Adm, (K / M) * g π := h2
        _ ≤ _ := Nat.mul_le_mul_left _ hlow
    exact_mod_cast this
  have hq0 : (0 : ℝ) ≤ ((K / M : ℕ) : ℝ) * Fintype.card A := by positivity
  calc P * (K * Fintype.card A) ≤ P * ((2 * ((K / M : ℕ) : ℝ) * M) * Fintype.card A) := by
        apply mul_le_mul_of_nonneg_left _ hP
        exact mul_le_mul_of_nonneg_right hKr (Nat.cast_nonneg _)
    _ = 2 * (((K / M : ℕ) : ℝ) * Fintype.card A) * (P * M) := by ring
    _ ≤ 2 * (((K / M : ℕ) : ℝ) * Fintype.card A) * Adm.card :=
        mul_le_mul_of_nonneg_left hAdm (by positivity)
    _ ≤ 4 * ((∑ s : Fin K, g (c s) : ℕ) : ℝ) := by nlinarith

end U01C11
