import Mathlib
import QueryModel
import Colouring.Basic
import Colouring.Algorithm

namespace Colouring

open QueryModel Finset
open scoped ENNReal Classical

variable {n : ℕ}

/-- The colouring of the conflict graph from the exact conflict sets is a proper colouring with colours
`< Δ + 1` when the lists admit a proper list colouring. -/
theorem colourH_proper (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) (Δ : ℕ)
    (hsub : ∀ v, L v ⊆ range (Δ + 1))
    (hcol : ∃ χ : Fin n → ℕ, (∀ v, χ v ∈ L v) ∧ ∀ u v, G.Adj u v → χ u ≠ χ v) :
    IsProperColouring G (Δ + 1) (colourH L (confNbr G L)) := by
  obtain ⟨χ, hχ, hχp⟩ := hcol
  have h : ∃ χ : Fin n → ℕ, (∀ v, χ v ∈ L v) ∧ ∀ v, ∀ u ∈ confNbr G L v, χ u ≠ χ v := by
    refine ⟨χ, hχ, fun v u hu => ?_⟩
    simp only [confNbr, mem_filter, mem_univ, true_and] at hu
    exact (hχp v u hu.1).symm
  have hc : colourH L (confNbr G L) = h.choose := by simp [colourH, h]
  have hspec := h.choose_spec
  rw [hc]
  refine ⟨fun v => ?_, ?_⟩
  · exact mem_range.mp (hsub v (hspec.1 v))
  · intro u v huv
    refine proper_of_conflict G.Adj L h.choose hspec.1 (fun u v huv hne => ?_) u v huv
    have hv : v ∈ confNbr G L u := by
      simp only [confNbr, mem_filter, mem_univ, true_and]
      exact ⟨huv, by rwa [inter_comm]⟩
    exact (hspec.2 u v hv).symm

/-- `Meet a b`: the lists `a`, `b` of samples share a colour. -/
def Meet {ℓ D : ℕ} (a b : Fin ℓ → Fin (D + 1)) : Prop := ∃ i j, a i = b j

theorem inter_nonempty_iff {ℓ D : ℕ} (a b : Fin ℓ → Fin (D + 1)) :
    ((univ.image (fun i => ((a i : Fin (D + 1)) : ℕ))) ∩
      (univ.image (fun i => ((b i : Fin (D + 1)) : ℕ)))).Nonempty ↔ Meet a b := by
  constructor
  · rintro ⟨x, hx⟩
    simp only [mem_inter, mem_image, mem_univ, true_and] at hx
    obtain ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩ := hx
    exact ⟨i, j, Fin.ext hj.symm⟩
  · rintro ⟨i, j, h⟩
    exact ⟨(a i : ℕ), by simp only [mem_inter, mem_image, mem_univ, true_and]; exact ⟨⟨i, rfl⟩, ⟨j, by rw [h]⟩⟩⟩

/-- The fibre of the evaluation at a coordinate has `card (ι → α) / card α` elements. -/
theorem card_fibre {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (i : ι) (x : α) :
    (univ.filter (fun ω : ι → α => ω i = x)).card * Fintype.card α = Fintype.card (ι → α) := by
  have e := Equiv.piSplitAt i (fun _ : ι => α)
  have h1 : Fintype.card (ι → α) = Fintype.card α * Fintype.card ({j // j ≠ i} → α) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have h2 : (univ.filter (fun ω : ι → α => ω i = x)).card = Fintype.card ({j // j ≠ i} → α) := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ω => fun j => ω.1 j.1
        invFun := fun f => ⟨Function.update (fun j => if h : j = i then x else f ⟨j, h⟩) i x, by simp⟩
        left_inv := by
          intro ω
          apply Subtype.ext
          funext j
          by_cases hj : j = i
          · subst hj; simp [ω.2]
          · simp [Function.update_of_ne hj, hj]
        right_inv := by
          intro f
          funext j
          have hj := j.2
          simp [Function.update_of_ne hj, hj] }
  rw [h1, h2, mul_comm]

/-- Two independent uniform lists meet with probability at most `ℓ² / (D + 1)`, for a fixed list `b`. -/
theorem meet_card {ℓ D : ℕ} (b : Fin ℓ → Fin (D + 1)) :
    (univ.filter (fun a : Fin ℓ → Fin (D + 1) => Meet a b)).card * (D + 1) ≤
      ℓ ^ 2 * Fintype.card (Fin ℓ → Fin (D + 1)) := by
  have hsub : univ.filter (fun a : Fin ℓ → Fin (D + 1) => Meet a b) ⊆
      (univ ×ˢ univ : Finset (Fin ℓ × Fin ℓ)).biUnion
        (fun p => univ.filter (fun a : Fin ℓ → Fin (D + 1) => a p.1 = b p.2)) := by
    intro a ha
    rw [mem_filter] at ha
    obtain ⟨_, i, j, h⟩ := ha
    simp only [mem_biUnion, mem_product, mem_univ, and_self, true_and, mem_filter]
    exact ⟨(i, j), h⟩
  have hk : ∀ p : Fin ℓ × Fin ℓ,
      (univ.filter (fun a : Fin ℓ → Fin (D + 1) => a p.1 = b p.2)).card * (D + 1) =
        Fintype.card (Fin ℓ → Fin (D + 1)) := fun p => by
    have h := card_fibre p.1 (b p.2)
    rw [Fintype.card_fin] at h
    convert h using 3
    ext x; simp
  calc (univ.filter (fun a : Fin ℓ → Fin (D + 1) => Meet a b)).card * (D + 1)
      ≤ (∑ p : Fin ℓ × Fin ℓ,
          (univ.filter (fun a : Fin ℓ → Fin (D + 1) => a p.1 = b p.2)).card) * (D + 1) := by
        gcongr
        exact (card_le_card hsub).trans card_biUnion_le
    _ = ∑ p : Fin ℓ × Fin ℓ,
          (univ.filter (fun a : Fin ℓ → Fin (D + 1) => a p.1 = b p.2)).card * (D + 1) := by
        rw [Finset.sum_mul]
    _ = ℓ ^ 2 * Fintype.card (Fin ℓ → Fin (D + 1)) := by
        rw [Finset.sum_congr rfl (fun p _ => hk p), Finset.sum_const, card_univ, Fintype.card_prod,
          Fintype.card_fin, smul_eq_mul, sq]

/-- Counting over a product, split at one coordinate. -/
theorem card_split {α : Type} [Fintype α] (v : Fin n) (E : (Fin n → α) → Prop) :
    (univ.filter E).card = ∑ b : α, (univ.filter (fun ω' : {u // u ≠ v} → α =>
      E ((Equiv.piSplitAt v (fun _ : Fin n => α)).symm (b, ω')))).card := by
  have e := Equiv.piSplitAt v (fun _ : Fin n => α)
  rw [Finset.card_equiv (Equiv.piSplitAt v (fun _ : Fin n => α))
    (t := univ.filter (fun p : α × ({u // u ≠ v} → α) =>
      E ((Equiv.piSplitAt v (fun _ : Fin n => α)).symm p))) (by intro ω; simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply])]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]

theorem card_sub_eq (v : Fin n) (g : Fin n → Prop) :
    (univ.filter (fun i : {u // u ≠ v} => g i.1)).card =
      (univ.filter (fun u : Fin n => u ≠ v ∧ g u)).card := by
  refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi; simpa using ⟨i.2, by simpa using hi⟩
  · intro i _ j _ h; exact Subtype.ext h
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    exact ⟨⟨u, hu.1⟩, by simpa using hu.2, rfl⟩

theorem split_symm_ne {α : Type} (v : Fin n) (b : α) (ω' : {u // u ≠ v} → α) (i : {u // u ≠ v}) :
    (Equiv.piSplitAt v (fun _ : Fin n => α)).symm (b, ω') i.1 = ω' i := by
  simp [Equiv.piSplitAt, i.2]

theorem split_symm_self {α : Type} (v : Fin n) (b : α) (ω' : {u // u ≠ v} → α) :
    (Equiv.piSplitAt v (fun _ : Fin n => α)).symm (b, ω') v = b := by
  simp [Equiv.piSplitAt]

/-- **Tail count.** The number of families of lists for which the number of vertices `u ≠ v` with `P u` whose
list meets the list of `v` is at least `μ + λ` is at most `exp (-λ² / (2 (μ + λ/3)))` times the number of all
families. -/
theorem tail_count (hCh : ChernoffUpper) {ℓ D : ℕ} (v : Fin n) (P : Fin n → Prop) (μ lam : ℝ)
    (hlam : 0 < lam)
    (hμ : ((univ.filter (fun u : Fin n => u ≠ v ∧ P u)).card : ℝ) * ℓ ^ 2 / (D + 1) ≤ μ) :
    ((univ.filter (fun ω : Fin n → Fin ℓ → Fin (D + 1) =>
        μ + lam ≤ ((univ.filter (fun u : Fin n => u ≠ v ∧ P u ∧ Meet (ω u) (ω v))).card : ℝ))).card : ℝ)
      ≤ Fintype.card (Fin n → Fin ℓ → Fin (D + 1)) * Real.exp (-(lam ^ 2) / (2 * (μ + lam / 3))) := by
  set A := Fin ℓ → Fin (D + 1) with hA
  have hAne : (0 : ℝ) < Fintype.card A := by
    have : 0 < Fintype.card A := Fintype.card_pos
    exact_mod_cast this
  have hsplit := card_split (α := A) v (fun ω : Fin n → A =>
    μ + lam ≤ ((univ.filter (fun u : Fin n => u ≠ v ∧ P u ∧ Meet (ω u) (ω v))).card : ℝ))
  rw [hsplit]
  have hcardΩ : Fintype.card (Fin n → A) = Fintype.card A * Fintype.card ({u // u ≠ v} → A) := by
    rw [Fintype.card_congr (Equiv.piSplitAt v (fun _ : Fin n => A)), Fintype.card_prod]
  rw [hcardΩ]
  push_cast
  have hb : ∀ b : A,
      ((univ.filter (fun ω' : {u // u ≠ v} → A =>
        μ + lam ≤ ((univ.filter (fun u : Fin n => u ≠ v ∧ P u ∧
          Meet ((Equiv.piSplitAt v (fun _ : Fin n => A)).symm (b, ω') u)
            ((Equiv.piSplitAt v (fun _ : Fin n => A)).symm (b, ω') v))).card : ℝ))).card : ℝ) ≤
        (Fintype.card ({u // u ≠ v} → A) : ℝ) * Real.exp (-(lam ^ 2) / (2 * (μ + lam / 3))) := by
    intro b
    have hsum : (∑ i : {u // u ≠ v}, ((univ.filter (fun a : A => P i.1 ∧ Meet a b)).card : ℝ) /
        Fintype.card A) ≤ μ := by
      refine le_trans ?_ hμ
      calc (∑ i : {u // u ≠ v}, ((univ.filter (fun a : A => P i.1 ∧ Meet a b)).card : ℝ) /
            Fintype.card A)
          ≤ ∑ i : {u // u ≠ v}, (if P i.1 then (ℓ : ℝ) ^ 2 / (D + 1) else 0) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hP : P i.1
            · simp only [hP, true_and, if_true]
              rw [div_le_div_iff₀ hAne (by positivity)]
              have := meet_card b
              have h2 : ((univ.filter (fun a : A => Meet a b)).card : ℝ) * (D + 1) ≤
                  (ℓ : ℝ) ^ 2 * Fintype.card A := by exact_mod_cast this
              linarith
            · simp [hP]
        _ = ((univ.filter (fun u : Fin n => u ≠ v ∧ P u)).card : ℝ) * ℓ ^ 2 / (D + 1) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← card_sub_eq v P]
            ring
    have h := hCh {u // u ≠ v} A (fun i a => P i.1 ∧ Meet a b) μ lam hlam (by convert hsum)
    have hcf : Fintype.card ({u // u ≠ v} → A) = Fintype.card A ^ Fintype.card {u // u ≠ v} :=
      Fintype.card_fun
    rw [hcf]; push_cast
    rw [div_le_iff₀ (by positivity)] at h
    rw [mul_comm]
    refine le_trans (le_of_eq ?_) h
    congr 2
    ext ω'
    simp only [mem_filter, mem_univ, true_and]
    have hc : (univ.filter (fun u : Fin n => u ≠ v ∧ P u ∧ Meet
        ((Equiv.piSplitAt v (fun _ : Fin n => A)).symm (b, ω') u)
        ((Equiv.piSplitAt v (fun _ : Fin n => A)).symm (b, ω') v))).card =
        (univ.filter (fun i : {u // u ≠ v} => P i.1 ∧ Meet (ω' i) b)).card := by
      refine Finset.card_bij (fun u hu => (⟨u, (mem_filter.1 hu).2.1⟩ : {u // u ≠ v})) ?_ ?_ ?_
      · intro u hu
        obtain ⟨hne, hP, hM⟩ := (mem_filter.1 hu).2
        have h2 : (Equiv.piSplitAt v (fun _ : Fin n => A)).symm (b, ω') u = ω' ⟨u, hne⟩ :=
          split_symm_ne v b ω' ⟨u, hne⟩
        rw [h2, split_symm_self v b ω'] at hM
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hP, hM⟩
      · intro u _ w _ h
        exact congrArg Subtype.val h
      · intro i hi
        have hi' := (mem_filter.1 hi).2
        refine ⟨i.1, ?_, rfl⟩
        have h2 : (Equiv.piSplitAt v (fun _ : Fin n => A)).symm (b, ω') i.1 = ω' i :=
          split_symm_ne v b ω' i
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨i.2, hi'.1, ?_⟩
        rw [h2, split_symm_self v b ω']
        exact hi'.2
    rw [hc]
    convert Iff.rfl
  calc (∑ b : A, ((univ.filter (fun ω' : {u // u ≠ v} → A => μ + lam ≤ ((univ.filter (fun u : Fin n =>
        u ≠ v ∧ P u ∧ Meet ((Equiv.piSplitAt v (fun _ : Fin n => A)).symm (b, ω') u)
          ((Equiv.piSplitAt v (fun _ : Fin n => A)).symm (b, ω') v))).card : ℝ))).card : ℝ))
      ≤ ∑ b : A, (Fintype.card ({u // u ≠ v} → A) : ℝ) *
          Real.exp (-(lam ^ 2) / (2 * (μ + lam / 3))) := Finset.sum_le_sum fun b _ => hb b
    _ = _ := by rw [Finset.sum_const, card_univ, nsmul_eq_mul]; ring

/-- The tail bound is below `n⁻⁴` for `λ = μ + 11 ln n`. -/
theorem exp_tail_le (N : ℝ) (hN : 1 < N) (μ : ℝ) (hμ : 0 ≤ μ) :
    Real.exp (-((μ + 11 * Real.log N) ^ 2) / (2 * (μ + (μ + 11 * Real.log N) / 3))) ≤ 1 / N ^ 4 := by
  have hlog : 0 < Real.log N := Real.log_pos hN
  set lam := μ + 11 * Real.log N with hlam
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hden : 0 < 2 * (μ + lam / 3) := by positivity
  have h1 : 4 * Real.log N ≤ lam ^ 2 / (2 * (μ + lam / 3)) := by
    rw [le_div_iff₀ hden]
    have : μ = lam - 11 * Real.log N := by rw [hlam]; ring
    rw [this]
    nlinarith [sq_nonneg (lam - (16 / 3) * Real.log N), sq_nonneg (Real.log N)]
  have h2 : Real.exp (-(lam ^ 2) / (2 * (μ + lam / 3))) ≤ Real.exp (-(4 * Real.log N)) := by
    apply Real.exp_le_exp.2
    rw [neg_div]
    exact neg_le_neg h1
  refine h2.trans (le_of_eq ?_)
  rw [Real.exp_neg, show (4 : ℝ) * Real.log N = ((4 : ℕ) : ℝ) * Real.log N by norm_num,
    Real.exp_nat_mul, Real.exp_log (by linarith)]
  simp

/-- A probability bound from a count, for the uniform law on a finite type. -/
theorem unif_outer_le {α : Type} [Fintype α] [Nonempty α] (S : Set α) (x : ℝ)
    (hx : ((univ.filter (fun a => a ∈ S)).card : ℝ) ≤ x * Fintype.card α) :
    (unifPMF α).toOuterMeasure S ≤ ENNReal.ofReal x := by
  have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have h1 : ∀ a : α, S.indicator (unifPMF α) a = if a ∈ S then ((Fintype.card α : ℝ≥0∞))⁻¹ else 0 := by
    intro a
    simp [Set.indicator, unifPMF]
  simp_rw [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : ((univ.filter (fun a => a ∈ S)).card : ℝ≥0∞) * ((Fintype.card α : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal (((univ.filter (fun a => a ∈ S)).card : ℝ) / Fintype.card α) := by
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      div_eq_mul_inv]
  rw [this]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hpos]
  exact hx

theorem tail_T (hCh : ChernoffUpper) (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) {ℓ D : ℕ}
    (hD : ∀ v, deg G v ≤ D) (v : Fin n) :
    ((univ.filter (fun ω : Fin n → Fin ℓ → Fin (D + 1) =>
      2 * (ℓ : ℝ) ^ 2 + 11 * Real.log n ≤
        ((univ.filter (fun u : Fin n => u ≠ v ∧ G.Adj v u ∧ Meet (ω u) (ω v))).card : ℝ))).card : ℝ) ≤
      Fintype.card (Fin n → Fin ℓ → Fin (D + 1)) * (1 / (n : ℝ) ^ 4) := by
  have hN : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos hN
  have hμ : ((univ.filter (fun u : Fin n => u ≠ v ∧ G.Adj v u)).card : ℝ) * ℓ ^ 2 / (D + 1) ≤
      (ℓ : ℝ) ^ 2 := by
    have h1 : (univ.filter (fun u : Fin n => u ≠ v ∧ G.Adj v u)).card ≤ D := by
      refine le_trans (card_le_card ?_) (hD v)
      intro u hu
      simp only [mem_filter, mem_univ, true_and, deg] at hu ⊢
      exact hu.2
    have h2 : ((univ.filter (fun u : Fin n => u ≠ v ∧ G.Adj v u)).card : ℝ) ≤ D := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (ℓ : ℝ)]
  have h := tail_count hCh (ℓ := ℓ) (D := D) v (G.Adj v) ((ℓ : ℝ) ^ 2) ((ℓ : ℝ) ^ 2 + 11 * Real.log n)
    (by positivity) hμ
  have e1 : (ℓ : ℝ) ^ 2 + ((ℓ : ℝ) ^ 2 + 11 * Real.log n) = 2 * (ℓ : ℝ) ^ 2 + 11 * Real.log n := by ring
  rw [e1] at h
  refine h.trans ?_
  gcongr
  exact exp_tail_le n hN _ (by positivity)

theorem tail_M (hCh : ChernoffUpper) (hn : 2 ≤ n) {ℓ D : ℕ} (v : Fin n) :
    ((univ.filter (fun ω : Fin n → Fin ℓ → Fin (D + 1) =>
      2 * (ℓ : ℝ) ^ 2 * n / (D + 1) + 11 * Real.log n ≤
        ((univ.filter (fun u : Fin n => u ≠ v ∧ (Meet (ω u) (ω v)))).card : ℝ))).card : ℝ) ≤
      Fintype.card (Fin n → Fin ℓ → Fin (D + 1)) * (1 / (n : ℝ) ^ 4) := by
  have hN : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos hN
  have hμ : ((univ.filter (fun u : Fin n => u ≠ v ∧ True)).card : ℝ) * ℓ ^ 2 / (D + 1) ≤
      (ℓ : ℝ) ^ 2 * n / (D + 1) := by
    have h1 : (univ.filter (fun u : Fin n => u ≠ v ∧ True)).card ≤ n := by
      simpa using card_le_univ (univ.filter (fun u : Fin n => u ≠ v ∧ True))
    have h2 : ((univ.filter (fun u : Fin n => u ≠ v ∧ True)).card : ℝ) ≤ n := by exact_mod_cast h1
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [sq_nonneg (ℓ : ℝ)]
  have h := tail_count hCh (ℓ := ℓ) (D := D) v (fun _ => True) ((ℓ : ℝ) ^ 2 * n / (D + 1))
    ((ℓ : ℝ) ^ 2 * n / (D + 1) + 11 * Real.log n) (by positivity) (by convert hμ)
  have e1 : (ℓ : ℝ) ^ 2 * n / (D + 1) + ((ℓ : ℝ) ^ 2 * n / (D + 1) + 11 * Real.log n) =
      2 * (ℓ : ℝ) ^ 2 * n / (D + 1) + 11 * Real.log n := by ring
  rw [e1] at h
  simp only [true_and] at h
  refine h.trans ?_
  gcongr
  exact exp_tail_le n hN _ (by positivity)

/-- The sizes `t_v ≤ T` and `|C_v| ≤ M` hold for every vertex. -/
def SizesOK (G : SimpleGraph (Fin n)) (c Δ : ℕ) (L : Fin n → Finset ℕ) : Prop :=
  ∀ v, ((confNbr G L v).card : ℝ) ≤ tBound c n ∧ ((candSet L v).card : ℝ) ≤ mBound c n Δ

theorem confNbr_eq (G : SimpleGraph (Fin n)) {ℓ D : ℕ} (ω : Fin n → Fin ℓ → Fin (D + 1)) (v : Fin n) :
    confNbr G (listsOf ω) v =
      univ.filter (fun u : Fin n => u ≠ v ∧ G.Adj v u ∧ Meet (ω u) (ω v)) := by
  ext u
  simp only [confNbr, listsOf, mem_filter, mem_univ, true_and, inter_nonempty_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(G.ne_of_adj h1).symm, h1, h2⟩
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩

theorem candSet_eq {ℓ D : ℕ} (ω : Fin n → Fin ℓ → Fin (D + 1)) (v : Fin n) :
    candSet (listsOf ω) v = univ.filter (fun u : Fin n => u ≠ v ∧ Meet (ω u) (ω v)) := by
  ext u
  simp only [candSet, listsOf, mem_filter, mem_univ, true_and, inter_nonempty_iff]

theorem bad_card (hCh : ChernoffUpper) (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (c D : ℕ)
    (hD : ∀ v, deg G v ≤ D) :
    ((univ.filter (fun ω : Fin n → Fin (lcard c n) → Fin (D + 1) =>
      ¬ SizesOK G c D (listsOf ω))).card : ℝ) ≤
      (2 / (n : ℝ) ^ 3) * Fintype.card (Fin n → Fin (lcard c n) → Fin (D + 1)) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set Ω := Fin n → Fin (lcard c n) → Fin (D + 1) with hΩ
  have hsub : univ.filter (fun ω : Ω => ¬ SizesOK G c D (listsOf ω)) ⊆
      (univ : Finset (Fin n)).biUnion (fun v =>
        univ.filter (fun ω : Ω => tBound c n ≤
          ((univ.filter (fun u : Fin n => u ≠ v ∧ G.Adj v u ∧ Meet (ω u) (ω v))).card : ℝ)) ∪
        univ.filter (fun ω : Ω => mBound c n D ≤
          ((univ.filter (fun u : Fin n => u ≠ v ∧ Meet (ω u) (ω v))).card : ℝ))) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, SizesOK, not_forall, not_and_or, not_le] at hω
    obtain ⟨v, hv⟩ := hω
    simp only [mem_biUnion, mem_univ, true_and, mem_union, mem_filter]
    refine ⟨v, ?_⟩
    rcases hv with hv | hv
    · left; rw [confNbr_eq] at hv; exact hv.le
    · right; rw [candSet_eq] at hv; exact hv.le
  calc ((univ.filter (fun ω : Ω => ¬ SizesOK G c D (listsOf ω))).card : ℝ)
      ≤ ((∑ v : Fin n, ((univ.filter (fun ω : Ω => tBound c n ≤
          ((univ.filter (fun u : Fin n => u ≠ v ∧ G.Adj v u ∧ Meet (ω u) (ω v))).card : ℝ))) ∪
        univ.filter (fun ω : Ω => mBound c n D ≤
          ((univ.filter (fun u : Fin n => u ≠ v ∧ Meet (ω u) (ω v))).card : ℝ))).card : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ v : Fin n, (Fintype.card Ω * (1 / (n : ℝ) ^ 4) + Fintype.card Ω * (1 / (n : ℝ) ^ 4)) := by
        push_cast
        refine Finset.sum_le_sum fun v _ => ?_
        refine le_trans (Nat.cast_le.2 (card_union_le _ _)) ?_
        push_cast
        exact add_le_add (tail_T hCh G hn hD v) (tail_M hCh hn v)
    _ = (2 / (n : ℝ) ^ 3) * Fintype.card Ω := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring

theorem le_maxDeg (G : SimpleGraph (Fin n)) (v : Fin n) : deg G v ≤ maxDeg G :=
  Finset.le_sup (f := deg G) (mem_univ v)

theorem confNbr_card_le (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) (v : Fin n) :
    (confNbr G L v).card ≤ deg G v := by
  refine card_le_card ?_
  intro u hu
  simp only [confNbr, mem_filter, mem_univ, true_and] at hu
  simp [deg, hu.1]

theorem listLaw_sizes (hCh : ChernoffUpper) (c : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    (listLaw n c (maxDeg G)).toOuterMeasure {L | ¬ SizesOK G c (maxDeg G) L} ≤
      ENNReal.ofReal (2 / (n : ℝ) ^ 3) := by
  have hN : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos hN
  unfold listLaw
  split_ifs with h
  · have hS : SizesOK G c (maxDeg G) (fun _ => range (maxDeg G + 1)) := by
      intro v
      have hl : (maxDeg G + 1 : ℝ) ≤ lcard c n := by exact_mod_cast h
      have hl1 : (1 : ℝ) ≤ lcard c n := by linarith [(Nat.cast_nonneg (maxDeg G) : (0:ℝ) ≤ _)]
      constructor
      · have h1 : ((confNbr G (fun _ => range (maxDeg G + 1)) v).card : ℝ) ≤ maxDeg G := by
          exact_mod_cast (confNbr_card_le G _ v).trans (le_maxDeg G v)
        unfold tBound
        nlinarith [sq_nonneg ((lcard c n : ℝ) - 1)]
      · have h1 : ((candSet (fun _ => range (maxDeg G + 1)) v).card : ℝ) ≤ n := by
          exact_mod_cast (card_le_univ _).trans (by simp)
        unfold mBound
        have h2 : (1 : ℝ) ≤ (lcard c n : ℝ) ^ 2 / (maxDeg G + 1) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have h3 : 2 * (lcard c n : ℝ) ^ 2 * n / (maxDeg G + 1) =
            2 * n * ((lcard c n : ℝ) ^ 2 / (maxDeg G + 1)) := by ring
        rw [h3]
        nlinarith
    rw [PMF.toOuterMeasure_pure_apply]
    have : (fun _ : Fin n => range (maxDeg G + 1)) ∉ {L | ¬ SizesOK G c (maxDeg G) L} := by
      simpa using hS
    simp [this]
  · rw [PMF.toOuterMeasure_map_apply]
    apply unif_outer_le
    have := bad_card hCh G hn c (maxDeg G) (le_maxDeg G)
    convert this using 3
    ext a; simp

/-- The lists lie in the palette. -/
theorem listLaw_palette (c n Δ : ℕ) :
    (listLaw n c Δ).toOuterMeasure {L | ¬ ∀ v, L v ⊆ range (Δ + 1)} = 0 := by
  unfold listLaw
  split_ifs with h
  · rw [PMF.toOuterMeasure_pure_apply]
    simp
  · rw [PMF.toOuterMeasure_map_apply]
    have : (listsOf ⁻¹' {L : Fin n → Finset ℕ | ¬ ∀ v, L v ⊆ range (Δ + 1)} :
        Set (Fin n → Fin (lcard c n) → Fin (Δ + 1))) = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro v x hx
      simp only [listsOf, mem_image, mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx
      exact mem_range.2 (ω v i).2
    rw [this]
    simp

/-- The lists are good: in the palette, a list colouring exists, and the sizes are small. -/
def ListGood (G : SimpleGraph (Fin n)) (c : ℕ) (L : Fin n → Finset ℕ) : Prop :=
  (∀ v, L v ⊆ range (maxDeg G + 1)) ∧
  (∃ χ : Fin n → ℕ, (∀ v, χ v ∈ L v) ∧ ∀ u v, G.Adj u v → χ u ≠ χ v) ∧
  SizesOK G c (maxDeg G) L

/-- **Failure of the lists**: the lists are good except with probability `1/n + 2/n³`. -/
theorem listLaw_bad (hCh : ChernoffUpper) (n0 c : ℕ) (hPS : PaletteSparsification c n0)
    (hn : 2 ≤ n) (hn0 : n0 ≤ n) (G : SimpleGraph (Fin n)) :
    (listLaw n c (maxDeg G)).toOuterMeasure {L | ¬ ListGood G c L} ≤
      ENNReal.ofReal (1 / n) + ENNReal.ofReal (2 / (n : ℝ) ^ 3) := by
  have hsub : {L : Fin n → Finset ℕ | ¬ ListGood G c L} ⊆
      ({L | ¬ ∀ v, L v ⊆ range (maxDeg G + 1)} ∪
        {L | ¬ ∃ χ : Fin n → ℕ, (∀ v, χ v ∈ L v) ∧ ∀ u v, G.Adj u v → χ u ≠ χ v}) ∪
        {L | ¬ SizesOK G c (maxDeg G) L} := by
    intro L hL
    have hL : ¬ ((∀ v, L v ⊆ range (maxDeg G + 1)) ∧
        (∃ χ : Fin n → ℕ, (∀ v, χ v ∈ L v) ∧ ∀ u v, G.Adj u v → χ u ≠ χ v) ∧
        SizesOK G c (maxDeg G) L) := hL
    rw [not_and_or, not_and_or] at hL
    rcases hL with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  calc _ ≤ _ := MeasureTheory.measure_mono hsub
    _ ≤ _ := MeasureTheory.measure_union_le _ _
    _ ≤ _ := add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
    _ ≤ 0 + ENNReal.ofReal (1 / n) + ENNReal.ofReal (2 / (n : ℝ) ^ 3) :=
        add_le_add (add_le_add (le_of_eq (listLaw_palette c n _)) (hPS n hn0 G))
          (listLaw_sizes hCh c hn G)
    _ = _ := by rw [zero_add]

end Colouring
