import U07P8_Prop8
import U07Z_Main

/-!
# Collision probabilities for the cascade

The maximum is over the complement of the kernel of the quotient map.
The shift with leading block one and zero rest belongs to this complement.
For distinct polynomial hash points the last rest block alone makes the
second quotient coordinate surjective.
-/

namespace U07P
open Finset SimonHCTR SimonHCTR.Simon HctrE HctrG
open scoped Classical

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K] {l : ℕ}

section Maximum
variable (k₁ k₂ : HCTR2Key K l)

theorem one_shift_outside : ((1 : K), (0 : Fin l → K)) ∉ SC k₁ k₂ := by
  intro h
  obtain ⟨δ, _, he⟩ := (mem_SC k₁ k₂).mp h
  have hd : (0 : Fin l → K) = δ := congrArg Prod.snd he
  have ha : (1 : K) = k₁.lam δ := congrArg Prod.fst he
  rw [← hd, map_zero] at ha
  exact one_ne_zero ha

/-- The maximum of the uniform collision probabilities outside the period subgroup. -/
noncomputable def epsilon : ℝ :=
  (univ.filter (fun t => t ∉ SC k₁ k₂)).sup'
    (Finset.filter_nonempty_iff.mpr ⟨(1, 0), mem_univ _, one_shift_outside k₁ k₂⟩)
    (HctrC.collProb (HctrC.gC k₁ k₂))

theorem epsilon_le_iff (b : ℝ) :
    epsilon k₁ k₂ ≤ b ↔
      ∀ t, t ∉ SC k₁ k₂ → HctrC.collProb (HctrC.gC k₁ k₂) t ≤ b := by
  unfold epsilon
  refine (Finset.sup'_le_iff _ _).trans ?_
  simp only [mem_filter, mem_univ, true_and]

/-- The same maximum bounds collisions in any additive bit representation. -/
theorem epsilon_bits {D : ℕ} (e : (K × (Fin l → K)) ≃+ Vec D) (b : ℝ) :
    epsilon k₁ k₂ ≤ b ↔
      ∀ t, t ∉ bitSub e (SC k₁ k₂) → pcoll (bitFn e (HctrC.gC k₁ k₂)) t ≤ b := by
  rw [epsilon_le_iff]
  refine ⟨U07Z.bit_coll e _ _ b, ?_⟩
  intro h t ht
  rw [← pcoll_bitFn e]
  apply h
  rwa [mem_bitSub, e.symm_apply_apply]

/-- The three alternatives for a collision of the actual cascade at a message. -/
theorem collision_cases [NeZero l]
    (h₁ : Function.Injective k₁.E) (h₂ : Function.Injective k₂.E)
    (hX₁ : ∀ s, k₁.X s 0 = k₁.E (s + 1)) (hX₂ : ∀ s, k₂.X s 0 = k₂.E (s + 1))
    (M a : K) (N δ : Fin l → K)
    (hc : HctrC.gC k₁ k₂ ((M, N) + (a, δ)) = HctrC.gC k₁ k₂ (M, N)) :
    let y := M + k₁.H N
    let z := k₁.lam N + k₂.lam N
    let u := a + k₁.lam δ
    let w := k₁.lam δ + k₂.lam δ
    let m := chctrMid k₁ k₂ y z
    let σ := k₂.Sval m + 1
    let γ := chctrGamma k₁ k₂ y u
    let d := k₁.X (k₁.Sval y) 0 + k₁.X (k₁.Sval (y + u)) 0
    (u = 0 ∧ k₂.E m + k₂.E (m + w) = w) ∨
    (u ≠ 0 ∧ k₁.Sval y = k₁.Sval (y + u) ∧ k₁.E y + k₁.E (y + u) = u) ∨
    (u ≠ 0 ∧ γ ≠ 0 ∧ d ≠ 0 ∧ k₂.E σ + k₂.E (σ + γ) = d) := by
  have he : chctrPhi k₁ k₂ (M + k₁.H N + (a + k₁.lam δ))
      (k₁.lam N + k₂.lam N + (k₁.lam δ + k₂.lam δ)) =
      chctrPhi k₁ k₂ (M + k₁.H N) (k₁.lam N + k₂.lam N) := by
    change chctrEnc k₁ k₂ (M + a) (N + δ) + (M + a, N + δ) =
      chctrEnc k₁ k₂ M N + (M, N) at hc
    rw [chctr_g_eq, chctr_g_eq, HCTR2Key.H_add, map_add k₁.lam, map_add k₂.lam] at hc
    rw [add_add_add_comm M a, add_add_add_comm (k₁.lam N) (k₁.lam δ)] at hc
    exact hc
  dsimp only
  rcases chctr_collision_cases k₁ k₂ h₁ h₂ hX₁ hX₂ _ _ _ _ he with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h.1, ?_, h.2⟩)
    unfold HCTR2Key.Sval
    have hd := h.2
    char2_lc hd
  · exact Or.inr (Or.inr h)

end Maximum

/-- Proposition 8 for any positive rest length and any binary field of order 2^n.
The quotient collision count sums the first differential over exceptional rows
and uses at most Φ(E₂) preimages for each of the Δ(E₂) solutions elsewhere. -/
theorem prop8_bound [NeZero l] {n : ℕ} (hcard : Fintype.card K = 2 ^ n)
    {w₁ w₂ : K} (hw : w₁ ≠ w₂) (k₁ k₂ : HCTR2Key K l)
    (hl₁ : k₁.lam = lamPoly l w₁) (hl₂ : k₂.lam = lamPoly l w₂)
    (h₁ : Function.Injective k₁.E) (h₂ : Function.Injective k₂.E)
    (hX₁ : ∀ s, k₁.X s 0 = k₁.E (s + 1)) (hX₂ : ∀ s, k₂.X s 0 = k₂.E (s + 1)) :
    epsilon k₁ k₂ ≤
      ((HctrC.deltaMax k₁.E : ℝ) + HctrC.phiMax k₂.E * HctrC.deltaMax k₂.E) / 2 ^ n := by
  have hs : Function.Surjective (k₁.lam + k₂.lam) := by
    rw [hl₁, hl₂]
    intro z
    have hl := NeZero.ne l
    let i : Fin l := ⟨l - 1, by omega⟩
    have hi : l - i.val = 1 := by dsimp [i]; omega
    refine ⟨Pi.single i (z / (w₁ + w₂)), ?_⟩
    rw [AddMonoidHom.add_apply, lamPoly_single, lamPoly_single, hi, pow_one, pow_one,
      ← mul_add, div_mul_cancel₀ _ (SimonHCTR.add_ne_zero_of_ne hw)]
  rw [epsilon_le_iff]
  rintro ⟨a, δ⟩ ht
  have hu : a + k₁.lam δ ≠ 0 ∨ (k₁.lam + k₂.lam) δ ≠ 0 := by
    by_contra h
    push Not at h
    apply ht
    rw [SC, AddMonoidHom.mem_ker]
    exact Prod.ext h.1 h.2
  have hc : (Fintype.card K : ℝ) = 2 ^ n := by exact_mod_cast hcard
  rw [← hc]
  exact HctrC.prop8_prob k₁ k₂ h₁ h₂ hX₁ hX₂ hs a δ hu

/-- Independent uniform permutations have equal hash points with probability 1/|K|. -/
theorem coincidence_count {f : K → K} (hf : Function.Injective f) :
    (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => WConc f p.1 p.2)).card *
      Fintype.card K = Fintype.card (Equiv.Perm K × Equiv.Perm K) := by
  have he : (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => WConc f p.1 p.2)).card =
      ∑ p : Equiv.Perm K, (univ.filter (fun q : Equiv.Perm K => q 0 = p 0)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [WConc, hf.eq_iff, eq_comm]
  rw [he, Finset.sum_mul, Fintype.card_prod,
    Finset.sum_congr rfl (fun (p : Equiv.Perm K) _ => HctrG.card_fiber_mul (p 0))]
  simp

end U07P
