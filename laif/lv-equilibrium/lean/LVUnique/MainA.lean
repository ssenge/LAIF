import LVUnique.FirstMoment

/-!
# The exponent away from its zero, and binomial coefficients

The exponent of the first moment has a tilt with a uniformly negative value outside every neighbourhood of its only zero. Binomial
coefficients are bounded by the entropy.
-/

namespace LVUnique

open Set Filter
open scoped Topology
open private Phi_deriv Phi_pos Phi_mono Phi_neg from LVUnique.Exponent

noncomputable section

namespace GapProof

lemma L_pos' {θ : ℝ} (hθ : θ < 1 / 2) (u : ℝ) : 0 < L θ u := by
  rw [L_closed hθ]
  have : 0 < √(1 - 2 * θ) := Real.sqrt_pos.mpr (by linarith)
  exact mul_pos (mul_pos (inv_pos.mpr this) (Real.exp_pos _)) (Phi_pos _)

lemma L_cont {θ : ℝ} (hθ : θ < 1 / 2) : Continuous (L θ) := by
  have h : L θ = fun u => (√(1 - 2 * θ))⁻¹ * Real.exp (-(u ^ 2 / 2) * (1 - 1 / (1 - 2 * θ))) *
      Phi (u / √(1 - 2 * θ)) := funext fun u => L_closed hθ u
  rw [h]
  exact (by fun_prop : Continuous fun u : ℝ => (√(1 - 2 * θ))⁻¹ *
    Real.exp (-(u ^ 2 / 2) * (1 - 1 / (1 - 2 * θ)))).mul (MomentProof.Phi_cont.comp (by fun_prop))

lemma D_cont (K : ℝ) : Continuous (D K) := by
  have h : D K = fun β => (max 1 β * Real.log (max 1 β) - max 1 β + 1) / (2 * K ^ 2) := by
    funext β
    unfold D
    split_ifs with hb
    · rw [max_eq_right hb.le]
    · rw [max_eq_left (not_lt.mp hb)]
      simp
  rw [h]
  have hm : Continuous fun β : ℝ => max 1 β := continuous_const.max continuous_id
  exact (((hm.mul (hm.log fun β => (zero_lt_one.trans_le (le_max_left 1 β)).ne')).sub hm).add
    continuous_const).div_const _

lemma T_cont (K : ℝ) {θ : ℝ} (hθ : θ < 1 / 2) : Continuous fun p : ℝ × ℝ => T K θ p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℝ => Real.log (Phi (-p.1)) :=
    (MomentProof.Phi_cont.comp continuous_fst.neg).log fun p => (Phi_pos _).ne'
  have h2 : Continuous fun p : ℝ × ℝ => Real.log (L θ p.1) :=
    ((L_cont hθ).comp continuous_fst).log fun p => (L_pos' hθ _).ne'
  have h3 : Continuous fun p : ℝ × ℝ => D K (K ^ 2 * p.2) :=
    (D_cont K).comp (continuous_const.mul continuous_snd)
  unfold T
  exact ((((Real.binEntropy_continuous.comp continuous_snd).add
    ((continuous_const.sub continuous_snd).mul h1)).add (continuous_snd.mul h2)).sub continuous_const).add h3

/-- A term of the binomial expansion of `(p + q) ^ S = 1` is at most one. -/
lemma binomial_term {S k : ℕ} (hk : k ≤ S) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    (S.choose k : ℝ) * (p ^ k * q ^ (S - k)) ≤ 1 := by
  have h1 := Finset.single_le_sum (f := fun m => p ^ m * q ^ (S - m) * (S.choose m : ℝ))
    (fun m _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [← add_pow, h, one_pow] at h1
  linarith

lemma Phi_binomial {S k : ℕ} (hk : k ≤ S) (u : ℝ) :
    (S.choose k : ℝ) * (Phi u ^ k * Phi (-u) ^ (S - k)) ≤ 1 :=
  binomial_term hk (Phi_pos u).le (Phi_pos (-u)).le (by rw [Phi_neg]; ring)

end GapProof

open GapProof

/-- Away from its zero, on a bounded range of `u`, the exponent of the first moment has a tilt with a uniformly negative value. -/
theorem exponent_gap {K u₀ r : ℝ} (hK : 0 < K) (hK2 : K < √2) (hu₀ : 0 ≤ u₀) (hF : F u₀ = 1 / K ^ 2) (hr : 0 < r) (U : ℝ) :
    ∃ η > 0, ∀ u ∈ Icc 0 U, ∀ α ∈ Icc (0 : ℝ) 1, (r ≤ |u - u₀| ∨ r ≤ |α - Phi u₀|) →
      ∃ θ ∈ Icc (-(1 / 2) : ℝ) (1 / 4), T K θ u α ≤ -η := by
  let s : Set (ℝ × ℝ) := (Icc 0 U ×ˢ Icc 0 1) ∩ {p | r ≤ |p.1 - u₀| ∨ r ≤ |p.2 - Phi u₀|}
  have hc : IsClosed {p : ℝ × ℝ | r ≤ |p.1 - u₀| ∨ r ≤ |p.2 - Phi u₀|} :=
    (isClosed_le continuous_const (continuous_fst.sub continuous_const).abs).union
      (isClosed_le continuous_const (continuous_snd.sub continuous_const).abs)
  have hs : IsCompact s := (isCompact_Icc.prod isCompact_Icc).inter_right hc
  have key : ∃ η > 0, ∀ p ∈ s, ∃ θ ∈ Icc (-(1 / 2) : ℝ) (1 / 4), T K θ p.1 p.2 ≤ -η := by
    refine hs.induction_on (p := fun t => ∃ η > 0, ∀ p ∈ t, ∃ θ ∈ Icc (-(1 / 2) : ℝ) (1 / 4), T K θ p.1 p.2 ≤ -η)
      ⟨1, one_pos, fun p hp => hp.elim⟩ ?_ ?_ ?_
    · rintro t t' ht ⟨η, hη, h⟩
      exact ⟨η, hη, fun p hp => h p (ht hp)⟩
    · rintro t t' ⟨η, hη, h⟩ ⟨η', hη', h'⟩
      refine ⟨min η η', lt_min hη hη', fun p hp => ?_⟩
      rcases hp with hp | hp
      · obtain ⟨θ, hθ, hT⟩ := h p hp
        exact ⟨θ, hθ, hT.trans (neg_le_neg (min_le_left _ _))⟩
      · obtain ⟨θ, hθ, hT⟩ := h' p hp
        exact ⟨θ, hθ, hT.trans (neg_le_neg (min_le_right _ _))⟩
    · rintro p ⟨⟨hu, hα⟩, hp⟩
      have hne : ¬ (p.2 = Phi p.1 ∧ F p.1 = 1 / K ^ 2) := by
        rintro ⟨h1, h2⟩
        have h3 : p.1 = u₀ := (F_root hK hK2).unique ⟨hu.1, h2⟩ ⟨hu₀, hF⟩
        rw [h3] at h1
        rcases hp with hp | hp
        · rw [h3, sub_self, abs_zero] at hp
          exact hr.not_ge hp
        · rw [h1, sub_self, abs_zero] at hp
          exact hr.not_ge hp
      obtain ⟨θ, hθ, hT⟩ := exponent_neg hK hK2 hu.1 hα hne
      have hlt : T K θ p.1 p.2 < T K θ p.1 p.2 / 2 := by linarith
      refine ⟨{q | T K θ q.1 q.2 < T K θ p.1 p.2 / 2}, mem_nhdsWithin_of_mem_nhds
        ((T_cont K (by linarith [hθ.2])).continuousAt.eventually_lt continuousAt_const hlt),
        -(T K θ p.1 p.2 / 2), by linarith, fun q hq => ⟨θ, hθ, ?_⟩⟩
      rw [neg_neg]
      exact le_of_lt hq
  obtain ⟨η, hη, h⟩ := key
  exact ⟨η, hη, fun u hu α hα hp => h (u, α) ⟨⟨hu, hα⟩, hp⟩⟩

/-- A binomial coefficient is at most the exponential of the entropy. -/
theorem choose_exp {S k : ℕ} (hk : k ≤ S) : (S.choose k : ℝ) ≤ Real.exp (S * Real.binEntropy (k / S)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  rcases hk.eq_or_lt with rfl | hlt
  · have : (k : ℝ) ≠ 0 := by positivity
    simp [div_self this]
  have hS : (0 : ℝ) < S := by exact_mod_cast hk0.trans hlt
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  let a : ℝ := k / S
  have ha : 0 < a := div_pos hk' hS
  have hb : 0 < 1 - a := sub_pos.mpr ((div_lt_one hS).mpr (by exact_mod_cast hlt))
  have h1 := binomial_term hk ha.le hb.le (add_sub_cancel a 1)
  have hka : (S : ℝ) * a = k := mul_div_cancel₀ _ hS.ne'
  have hsk : ((S - k : ℕ) : ℝ) = S * (1 - a) := by rw [Nat.cast_sub hk, mul_sub, mul_one, hka]
  have h2 : a ^ k * (1 - a) ^ (S - k) = Real.exp (-(S * Real.binEntropy a)) := by
    rw [← Real.exp_log (pow_pos ha k), ← Real.exp_log (pow_pos hb (S - k)), ← Real.exp_add, Real.log_pow, Real.log_pow,
      hsk, ← hka]
    congr 1
    simp only [Real.binEntropy, Real.log_inv]
    ring
  rw [h2, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h1
  exact h1

end

end LVUnique
