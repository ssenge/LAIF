import U05CM_Main
import U05CM_Generic
import U05M1_Moments

/-!
From counting moments of a statistic to the sparseness of its exceptional set.
-/

namespace U05M1
open Filter

/-- The exceptional fraction is small once the logarithm is large. -/
theorem ratio_le {L δ : ℝ} (hδ : 0 < δ) (h4 : 4 ≤ L) (hd : 32 / δ ≤ L) :
    (L ^ 3 + 1) / (L ^ 2 / 2 - 1) ^ 2 ≤ δ := by
  have hL0 : 0 < L := by linarith
  have hlam : L ^ 2 / 4 ≤ L ^ 2 / 2 - 1 := by nlinarith
  have hlam0 : 0 < L ^ 2 / 4 := by positivity
  have h1 : (L ^ 2 / 4) ^ 2 ≤ (L ^ 2 / 2 - 1) ^ 2 := pow_le_pow_left₀ hlam0.le hlam 2
  have h2 : L ^ 3 + 1 ≤ 2 * L ^ 3 := by nlinarith [pow_pos hL0 3, sq_nonneg L]
  have h3 : 32 ≤ δ * L := by
    rw [div_le_iff₀ hδ] at hd; linarith
  have hpos : 0 < (L ^ 2 / 4) ^ 2 := by positivity
  rw [div_le_iff₀ (by nlinarith)]
  calc L ^ 3 + 1 ≤ 2 * L ^ 3 := h2
    _ ≤ δ * (L ^ 2 / 4) ^ 2 := by
        have : δ * (L ^ 2 / 4) ^ 2 = (δ * L) * L ^ 3 / 16 := by ring
        rw [this]
        nlinarith [pow_pos hL0 3]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hδ.le

/-- Moment hypotheses on a statistic dominating the logarithm of the shape
order imply that the exceptional set is sparse. -/
theorem sparse_of_moments
    (s : U05CM.ShapeOrders)
    (N : ∀ n q : ℕ, ℕ → (Fin n → Fin q) → ℕ)
    (mu : ℕ → ℕ → ℕ → ℝ)
    (hdom : ∀ n q (x : Fin n → Fin q), 0 < s n q x →
        Real.log (s n q x) ≤ ∑ d ∈ Finset.Icc 1 n, Real.log d * (N n q d x : ℝ))
    (hmu : ∀ n q d, IsPrimePow q → 1 ≤ d → d ≤ n → 0 ≤ mu n q d ∧ mu n q d ≤ 1 / (d : ℝ))
    (h1 : ∀ n q d, IsPrimePow q → 1 ≤ d → d ≤ n →
        ∑ x : Fin n → Fin q, (N n q d x : ℝ) = mu n q d * (q : ℝ) ^ n)
    (h2 : ∀ n q d d', IsPrimePow q → 1 ≤ d → d ≤ n → 1 ≤ d' → d' ≤ n → d ≠ d' →
        ∑ x : Fin n → Fin q, (N n q d x : ℝ) * N n q d' x ≤ mu n q d * mu n q d' * (q : ℝ) ^ n)
    (h3 : ∀ n q d, IsPrimePow q → 1 ≤ d → d ≤ n →
        ∑ x : Fin n → Fin q, (N n q d x : ℝ) * N n q d x ≤ (mu n q d ^ 2 + mu n q d) * (q : ℝ) ^ n) :
    U05CM.Sparse s := by
  intro δ hδ
  have hT : ∀ᶠ n : ℕ in atTop, max 4 (32 / δ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hT, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro q hq
  have h4 : 4 ≤ Real.log n := le_trans (le_max_left _ _) hn
  have hd : 32 / δ ≤ Real.log n := le_trans (le_max_right _ _) hn
  obtain ⟨hA, hV⟩ := variance_bound n q hq.pos (N n q) (mu n q)
    (fun d a b => hmu n q d hq a b) (fun d a b => h1 n q d hq a b)
    (fun d d' a b a' b' hne => h2 n q d d' hq a b a' b' hne)
    (fun d a b => h3 n q d hq a b)
  set L := Real.log n with hL
  set m : ℝ := ∑ d ∈ Finset.Icc 1 n, Real.log d * mu n q d with hm
  set Y : (Fin n → Fin q) → ℝ := fun x => ∑ d ∈ Finset.Icc 1 n, Real.log d * (N n q d x : ℝ) with hY
  have hQ0 : 0 < (q : ℝ) ^ n := by have := hq.pos; positivity
  have hm1 : m ≤ L ^ 2 / 2 + 1 := hA.trans (harm1_le n)
  have hv : ∑ x, (Y x - m) ^ 2 ≤ (L ^ 3 + 1) * (q : ℝ) ^ n :=
    hV.trans (mul_le_mul_of_nonneg_right (harm2_le n) hQ0.le)
  have hlam : 0 < L ^ 2 / 2 - 1 := by nlinarith
  have hsub : U05CM.exceptional s n q ⊆
      Finset.univ.filter (fun x => L ^ 2 / 2 - 1 ≤ Y x - m) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hpos : 0 < s n q x :=
      lt_of_lt_of_le (by positivity) hx'
    have hdx := hdom n q x hpos
    have hth : L ^ 2 < Real.log (s n q x) :=
      U05CM.log_square_threshold hn1 (by unfold U05CM.bits at hx'; exact hx')
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have : Real.log (s n q x) ≤ Y x := hdx
    linarith
  have hc := count_tail_le Y m ((L ^ 3 + 1) * (q : ℝ) ^ n) _ hlam hv
  have hr := ratio_le hδ h4 hd
  calc ((U05CM.exceptional s n q).card : ℝ)
      ≤ ((Finset.univ.filter (fun x => L ^ 2 / 2 - 1 ≤ Y x - m)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ (L ^ 3 + 1) * (q : ℝ) ^ n / (L ^ 2 / 2 - 1) ^ 2 := hc
    _ = (L ^ 3 + 1) / (L ^ 2 / 2 - 1) ^ 2 * (q : ℝ) ^ n := by ring
    _ ≤ δ * (q : ℝ) ^ n := mul_le_mul_of_nonneg_right hr hQ0.le


section Wrapper
open Topology U05C2 U05CM

/-- The main time-bound statement with the tail hypothesis on the shape
replaced by the counting moment hypotheses. -/
theorem theorem1_of_moments {γ : ℝ} (hγ : 0 ≤ γ) (_hhalf : γ ≤ 1 / 2)
    (P : Prims) (hc : ReductionCosts P) (A : Small) (ha : SmallDegreeBound γ A)
    (s : ShapeOrders)
    (N : ∀ n q : ℕ, ℕ → (Fin n → Fin q) → ℕ)
    (mu : ℕ → ℕ → ℕ → ℝ)
    (hdom : ∀ n q (x : Fin n → Fin q), 0 < s n q x →
        Real.log (s n q x) ≤ ∑ d ∈ Finset.Icc 1 n, Real.log d * (N n q d x : ℝ))
    (hmu : ∀ n q d, IsPrimePow q → 1 ≤ d → d ≤ n → 0 ≤ mu n q d ∧ mu n q d ≤ 1 / (d : ℝ))
    (h1 : ∀ n q d, IsPrimePow q → 1 ≤ d → d ≤ n →
        ∑ x : Fin n → Fin q, (N n q d x : ℝ) = mu n q d * (q : ℝ) ^ n)
    (h2 : ∀ n q d d', IsPrimePow q → 1 ≤ d → d ≤ n → 1 ≤ d' → d' ≤ n → d ≠ d' →
        ∑ x : Fin n → Fin q, (N n q d x : ℝ) * N n q d' x ≤ mu n q d * mu n q d' * (q : ℝ) ^ n)
    (h3 : ∀ n q d, IsPrimePow q → 1 ≤ d → d ≤ n →
        ∑ x : Fin n → Fin q, (N n q d x : ℝ) * N n q d x ≤ (mu n q d ^ 2 + mu n q d) * (q : ℝ) ^ n) :
    TimeBounds γ P A ∧ Typical γ P A s ∧
    (∀ n M (R : Trace n (tpar γ n) M), 2 ≤ n →
      ∀ k (a : U05T1.RT), a ∈ U05T1.levelAt k R.slow.roots → a.d < 2 ^ PolyFactor.ell n (tpar γ n)) ∧
    (∀ m t L, checked A m t L = (A.attempt m t L + A.check m t L) / A.p) := by
  have ht := time_bounds hc hγ ha
  refine ⟨ht, ⟨sparse_of_moments s N mu hdom hmu h1 h2 h3, ?_⟩, ?_, ?_⟩
  · obtain ⟨_, η, _, D, _, hη, hb⟩ := ht
    refine ⟨η, D, hη, ?_⟩
    intro n q hn hq x hx R
    apply (hb n q hn hq _ R).2.2
    exact lt_of_not_ge (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · intro n M R hn k a h
    exact slow_precision R.slow (one_le_tpar hγ (by omega)) k a h
  · intro m t L
    exact repeatCost_eq (by linarith [ha.1] : 0 < A.p) ha.2.1 _

/-- Instance: the hypotheses of `sparse_of_moments` hold together for the
constant shape `1`, the zero statistic and zero means. -/
theorem sparse_of_moments_nonvac : U05CM.Sparse (fun _ _ _ => 1) := by
  refine sparse_of_moments (fun _ _ _ => 1) (fun _ _ _ _ => 0) (fun _ _ _ => 0)
    ?_ ?_ ?_ ?_ ?_
  · intro n q x _
    simp
  · intro n q d _ h1 h2
    refine ⟨le_rfl, ?_⟩
    positivity
  · intro n q d _ _ _
    simp
  · intro n q d d' _ _ _ _ _ _
    simp
  · intro n q d _ _ _
    simp

/-- The constant shape of size `2 ^ bits n` is not sparse: every point is exceptional. -/
theorem not_sparse_const : ¬ U05CM.Sparse (fun n _ _ => 2 ^ U05CM.bits n) := by
  intro h
  have h' := h (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := (h'.and (eventually_ge_atTop 0)).exists
  have hq : IsPrimePow 2 := (Nat.prime_two).isPrimePow
  have h2 := hn.1 2 hq
  have hall : U05CM.exceptional (fun n _ _ => 2 ^ U05CM.bits n) n 2 = Finset.univ := by
    unfold U05CM.exceptional
    exact Finset.filter_true_of_mem (fun x _ => le_rfl)
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
  have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  push_cast at h2
  linarith

/-- The constant shape cannot satisfy the domination hypothesis for the zero statistic. -/
theorem const_violates_hdom :
    ¬ (∀ n q (x : Fin n → Fin q),
        0 < (fun (n : ℕ) (_ : ℕ) (_ : Fin n → Fin q) => 2 ^ U05CM.bits n) n q x →
        Real.log (((fun (n : ℕ) (_ : ℕ) (_ : Fin n → Fin q) => 2 ^ U05CM.bits n) n q x : ℕ) : ℝ) ≤
          ∑ d ∈ Finset.Icc 1 n, Real.log d * (((fun (_ : ℕ) (_ : ℕ) (_ : ℕ) (_ : Fin n → Fin q) => 0) n q d x : ℕ) : ℝ)) := by
  intro h
  have := h 1 2 (fun _ => 0) (by positivity)
  simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero] at this
  have hb : 1 < (((2 ^ U05CM.bits 1 : ℕ)) : ℝ) := by
    norm_num [U05CM.bits]
  have := Real.log_pos hb
  simp only [] at *
  linarith

end Wrapper

end U05M1
