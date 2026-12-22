import Expectiminimax.Reduction

/-!
# Theorem 1: the lower bound for estimating the root value

Every quantum query algorithm whose estimate of the root value has root mean square error at most `ε` on all
inputs with leaf values in `[0, 1]`, on a tree of depth `2m` with branching `d ≥ 2`, uses at least
`d^{m/2} / (128 · 2^a · ε)` queries, where `a` is the least integer with `d^{-a} ≤ 4ε`, for all
`d^{-m}/4 ≤ ε ≤ 1/8`.
-/

namespace Expectiminimax

open Finset
open Classical

theorem treeKinds_cons (b : Bool) (σ : List Bool) :
    treeKinds (b :: σ) = Kind.chance :: (if b then Kind.max else Kind.min) :: treeKinds σ := by
  simp [treeKinds]

/-- Closed forms for the layers `chance, deterministic, ...`, with chance parameters `ps`. -/
theorem hard_forms (d : ℕ) (hd : 1 ≤ d) :
    ∀ (σ : List Bool) (ps : List (ℕ × ℕ)), ps.length = σ.length →
      (∀ p ∈ ps, 1 ≤ p.2 ∧ p.1 + p.2 ≤ d) →
      ValidKP d (treeKinds σ) ps ∧
      advProd d (treeKinds σ) ps
        = Real.sqrt d ^ σ.length * (ps.map (fun p => layerAdv d (Layer.ew p.1 p.2))).prod ∧
      gapOf d (treeKinds σ) ps = (ps.map fun p => (p.2 : ℝ) / d).prod
  | [], ps, hl, _ => by
    have : ps = [] := List.length_eq_zero_iff.1 (by simpa using hl)
    subst this
    simp [treeKinds, ValidKP, advProd, gapOf]
  | b :: σ, [], hl, _ => by simp at hl
  | b :: σ, p :: ps, hl, hp => by
    have hl' : ps.length = σ.length := by simpa using hl
    have hp' : ∀ q ∈ ps, 1 ≤ q.2 ∧ q.1 + q.2 ≤ d := fun q hq => hp q (by simp [hq])
    obtain ⟨h1, h2, h3⟩ := hard_forms d hd σ ps hl' hp'
    have hpp := hp p (by simp)
    have hdet : ∀ k : Kind, k = (if b then Kind.max else Kind.min) → ValidLayer d (layerFor k ps) := by
      intro k hk; subst hk; cases b <;> simpa [layerFor, ValidLayer] using hd
    rw [treeKinds_cons]
    refine ⟨⟨hpp, hdet _ rfl, ?_⟩, ?_, ?_⟩
    · cases b <;> simpa [restPs] using h1
    · cases b
      · simp only [advProd, layerFor, restPs, List.headD_cons, List.tail_cons, Bool.false_eq_true, if_false, layerAdv, List.length_cons, List.map_cons,
          List.prod_cons] at h2 ⊢
        rw [h2]; ring
      · simp only [advProd, layerFor, restPs, List.headD_cons, List.tail_cons, if_true, layerAdv, List.length_cons, List.map_cons,
          List.prod_cons] at h2 ⊢
        rw [h2]; ring
    · cases b
      · simp only [gapOf, layerFor, restPs, List.headD_cons, List.tail_cons, Bool.false_eq_true, if_false, List.map_cons, List.prod_cons] at h3 ⊢
        rw [one_mul, h3]
      · simp only [gapOf, layerFor, restPs, List.headD_cons, List.tail_cons, if_true, List.map_cons, List.prod_cons] at h3 ⊢
        rw [one_mul, h3]


/-- The chance parameters of the hard instance: one layer with `Δ = Δ₁`, then `a - 1` layers with `Δ = 1`,
then layers with all children equal; `t = ⌊(d - Δ)/2⌋` throughout. -/
def hardPs (d m a Δ1 : ℕ) : List (ℕ × ℕ) :=
  ((d - Δ1) / 2, Δ1) :: (List.replicate (a - 1) ((d - 1) / 2, 1) ++ List.replicate (m - a) (0, d))

/-- The exact-weight bound with `t = ⌊(d - Δ)/2⌋` is at least `d / (2Δ)`. -/
theorem ew_lb (d Δ : ℕ) (hΔ : 1 ≤ Δ) (hd : Δ ≤ d) :
    (d : ℝ) / (2 * Δ) ≤ layerAdv d (Layer.ew ((d - Δ) / 2) Δ) := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h := ew_product d Δ hΔ hd
  have ht : (d - Δ) / 2 ≤ d := by omega
  simp only [layerAdv]
  rw [show (d : ℝ) / (2 * Δ) = ((d : ℝ) / 2) / Δ by field_simp]
  apply div_le_div_of_nonneg_right _ hΔr.le
  apply Real.le_sqrt_of_sq_le
  have h' : (d : ℝ) ^ 2 ≤ 4 * (((d : ℝ) - (((d - Δ) / 2 : ℕ) : ℝ)) * ((((d - Δ) / 2 : ℕ) : ℝ) + Δ)) := by
    have := (by exact_mod_cast h : ((d ^ 2 : ℕ) : ℝ) ≤ ((4 * ((d - (d - Δ) / 2) * ((d - Δ) / 2 + Δ)) : ℕ) : ℝ))
    push_cast [Nat.cast_sub ht] at this ⊢
    linarith
  nlinarith

theorem ew_one (d : ℕ) (hd : 1 ≤ d) : layerAdv d (Layer.ew 0 d) = 1 := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [layerAdv, Nat.cast_zero, sub_zero, zero_add]
  rw [Real.sqrt_mul_self this.le, div_self this.ne']

/-- **Theorem 1** (lower bound). A quantum query algorithm with `T` queries whose estimate of the root value
of a tree with branching `d ≥ 2` and depth `2m` (chance root, deterministic last layer above the leaves, each
deterministic layer a maximum or a minimum as given by `σ`) has root mean square error at most `ε` on all inputs
with leaf values in `[0, 1]`, where `d^{-m}/4 ≤ ε ≤ 1/8` and `a` is the least integer with `d^{-a} ≤ 4ε`,
satisfies `T ≥ d^{m/2} / (128 · 2^a · ε)`. The composition lemma [2, Lemma 6] and the adversary lower bound
[3, Thm. 1.1], [5] are the hypotheses `hcomp` and `hLB`. -/
theorem lower_bound (hcomp : CompositionLemma) (hLB : AdversaryLowerBound)
    (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) (σ : List Bool) (hσ : σ.length = m) (ε : ℝ)
    (hε1 : ((d : ℝ) ^ m)⁻¹ / 4 ≤ ε) (hε2 : ε ≤ 1 / 8) (a : ℕ)
    (ha : IsLeast {a : ℕ | 1 ≤ 4 * ε * (d : ℝ) ^ a} a)
    {W A : Type} [Fintype W] [Fintype A]
    (alg : QAlg (Idx d (treeKinds σ)) (Set.Icc (0 : ℝ) 1) W A)
    (out : St (Idx d (treeKinds σ)) W A → ℝ) (T : ℕ)
    (hrmse : RMSEle alg out T (fun x => treeVal d (treeKinds σ) (fun p => (x p : ℝ))) ε) :
    Real.sqrt d ^ m / (128 * 2 ^ a * ε) ≤ (T : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hdpos : 0 < d := by omega
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdr0 : (0 : ℝ) < d := by linarith
  have hεpos : 0 < ε := by
    have : 0 < ((d : ℝ) ^ m)⁻¹ / 4 := by positivity
    linarith
  -- facts on a
  have hm_mem : m ∈ {a : ℕ | 1 ≤ 4 * ε * (d : ℝ) ^ a} := by
    show 1 ≤ 4 * ε * (d : ℝ) ^ m
    have h4 : ((d : ℝ) ^ m)⁻¹ ≤ 4 * ε := by linarith
    have hp : (0 : ℝ) < (d : ℝ) ^ m := by positivity
    rw [inv_le_iff_one_le_mul₀ hp] at h4
    linarith
  have ha1 : 1 ≤ 4 * ε * (d : ℝ) ^ a := ha.1
  have ham : a ≤ m := ha.2 hm_mem
  have ha0 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ha1; linarith
    · exact h
  have ha2 : 4 * ε * (d : ℝ) ^ a < d := by
    have hnot : a - 1 ∉ {a : ℕ | 1 ≤ 4 * ε * (d : ℝ) ^ a} := fun hmem => by
      have := ha.2 hmem; omega
    have : 4 * ε * (d : ℝ) ^ (a - 1) < 1 := by simpa using hnot
    have e : (d : ℝ) ^ a = (d : ℝ) ^ (a - 1) * d := by rw [← pow_succ]; congr 1; omega
    rw [e]; nlinarith
  -- the parameter Δ₁
  set Δ1 : ℕ := ⌈4 * ε * (d : ℝ) ^ a⌉₊ with hΔ1
  have hpa : (0 : ℝ) < (d : ℝ) ^ a := by positivity
  have hΔ1ge : 1 ≤ Δ1 := by
    rw [hΔ1]; exact Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hΔ1le : Δ1 ≤ d := by
    rw [hΔ1]; exact Nat.ceil_le.2 ha2.le
  have hΔlow : 4 * ε ≤ (Δ1 : ℝ) / (d : ℝ) ^ a := by
    rw [le_div_iff₀ hpa]; exact Nat.le_ceil _
  have hΔhigh : (Δ1 : ℝ) / (d : ℝ) ^ a ≤ 8 * ε := by
    rw [div_le_iff₀ hpa]
    have : (Δ1 : ℝ) < 4 * ε * (d : ℝ) ^ a + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  -- the instance
  set ps := hardPs d m a Δ1 with hps
  have hlen : ps.length = σ.length := by
    simp [hps, hardPs, hσ]; omega
  have hpsvalid : ∀ p ∈ ps, 1 ≤ p.2 ∧ p.1 + p.2 ≤ d := by
    intro p hp
    simp only [hps, hardPs, List.mem_cons, List.mem_append, List.mem_replicate] at hp
    rcases hp with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨hΔ1ge, by omega⟩
    · exact ⟨le_rfl, by omega⟩
    · exact ⟨hd1, by omega⟩
  obtain ⟨hvalid, hadvp, hgapp⟩ := hard_forms d hd1 σ ps hlen hpsvalid
  -- the gap
  have hgap_eq : gapOf d (treeKinds σ) ps = (Δ1 : ℝ) / (d : ℝ) ^ a := by
    rw [hgapp]
    simp only [hps, hardPs, List.map_cons, List.map_append, List.map_replicate, List.prod_cons,
      List.prod_append, List.prod_replicate]
    have e1 : ((1 : ℕ) : ℝ) / d = (d : ℝ)⁻¹ := by simp
    have e2 : ((d : ℕ) : ℝ) / d = 1 := div_self hdr0.ne'
    simp only [e1, e2, one_pow, mul_one]
    have : (d : ℝ) ^ a = d * (d : ℝ) ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, inv_pow]; field_simp
  -- the adversary bound
  have hadv := adv_Fpf hcomp d (treeKinds σ) ps hvalid
  have hadvpos := advProd_pos d (treeKinds σ) ps hvalid
  have hadv_lb : Real.sqrt d ^ m * ((d : ℝ) / (2 * Δ1) * ((d : ℝ) / 2) ^ (a - 1))
      ≤ advProd d (treeKinds σ) ps := by
    rw [hadvp, hσ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [hps, hardPs, List.map_cons, List.map_append, List.map_replicate, List.prod_cons,
      List.prod_append, List.prod_replicate]
    have hone : (layerAdv d (Layer.ew 0 d)) = 1 := ew_one d hd1
    simp only [hone, one_pow, mul_one]
    have h1 := ew_lb d Δ1 hΔ1ge hΔ1le
    have h2 := ew_lb d 1 le_rfl (by omega)
    simp only [Nat.cast_one, mul_one] at h2
    have h2' : ((d : ℝ) / 2) ^ (a - 1) ≤ (layerAdv d (Layer.ew ((d - 1) / 2) 1)) ^ (a - 1) :=
      pow_le_pow_left₀ (by positivity) h2 _
    exact mul_le_mul h1 h2' (by positivity) (by
      have := layerAdv_pos (d := d) (l := Layer.ew ((d - Δ1) / 2) Δ1) ⟨hΔ1ge, by omega⟩
      exact this.le)
  have hred := reduction hLB d hdpos (treeKinds σ) ps hvalid alg out T ε hεpos hrmse
    (by rw [hgap_eq]; exact hΔlow) _ hadvpos hadv
  -- arithmetic
  have hΔ1r : (0 : ℝ) < Δ1 := by exact_mod_cast hΔ1ge
  have e3 : (d : ℝ) / (2 * Δ1) * ((d : ℝ) / 2) ^ (a - 1) = (d : ℝ) ^ a / (2 ^ a * Δ1) := by
    have : (d : ℝ) ^ a = d * (d : ℝ) ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    have h2 : (2 : ℝ) ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, h2, div_pow]; field_simp
  have hsq : 0 < Real.sqrt d ^ m := by positivity
  have hkey : 1 / (8 * ε) ≤ (d : ℝ) ^ a / Δ1 := by
    rw [div_le_div_iff₀ (by positivity) hΔ1r]
    have := (div_le_iff₀ hpa).1 hΔhigh
    linarith
  calc Real.sqrt d ^ m / (128 * 2 ^ a * ε)
      = (Real.sqrt d ^ m * (1 / (8 * ε)) / 2 ^ a) / 16 := by field_simp; ring
    _ ≤ (Real.sqrt d ^ m * ((d : ℝ) ^ a / Δ1) / 2 ^ a) / 16 := by
        gcongr
    _ = (Real.sqrt d ^ m * ((d : ℝ) / (2 * Δ1) * ((d : ℝ) / 2) ^ (a - 1))) / 16 := by
        rw [e3]; field_simp
    _ ≤ advProd d (treeKinds σ) ps / 16 := by gcongr
    _ ≤ T := by linarith

end Expectiminimax
