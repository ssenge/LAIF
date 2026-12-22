import Expectiminimax.Layers

/-!
# The hard instance: adversary bound and two-valuedness

The composition of the layer functions has `Adv±` at least the product of the layer bounds, and the tree
with Boolean leaves in the domain of the composition takes the two values `ℓ < h`, according to the value
of the composition.
-/

namespace Expectiminimax

open Finset
open Classical

/-- A layer is admissible when its parameters make sense. -/
def ValidLayer (d : ℕ) : Layer → Prop
  | Layer.orL => 1 ≤ d
  | Layer.andL => 1 ≤ d
  | Layer.ew t Δ => 1 ≤ Δ ∧ t + Δ ≤ d

/-- The adversary bound of a layer function. -/
noncomputable def layerAdv (d : ℕ) : Layer → ℝ
  | Layer.orL => Real.sqrt d
  | Layer.andL => Real.sqrt d
  | Layer.ew t Δ => Real.sqrt (((d : ℝ) - t) * (t + Δ)) / Δ

theorem layerAdv_pos {d : ℕ} {l : Layer} (h : ValidLayer d l) : 0 < layerAdv d l := by
  cases l with
  | orL => exact Real.sqrt_pos.2 (by exact_mod_cast h)
  | andL => exact Real.sqrt_pos.2 (by exact_mod_cast h)
  | ew t Δ =>
    obtain ⟨h1, h2⟩ := h
    have : (0 : ℝ) < Δ := by exact_mod_cast h1
    have h3 : (t : ℝ) + Δ ≤ d := by exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact div_pos (Real.sqrt_pos.2 (by nlinarith)) this

theorem adv_layerPF (d : ℕ) (l : Layer) (h : ValidLayer d l) :
    AdvAtLeast (layerPF d l) (layerAdv d l) := by
  cases l with
  | orL =>
    have := adv_layer d (layerPF d Layer.orL) 0 1 le_rfl (by have : 1 ≤ d := h; omega)
      (fun x hx => ⟨by simp [layerPF], by
        have : ∀ i, x i ≠ true := by
          intro i hi
          have : i ∈ (univ.filter fun i => x i = true) := by simp [hi]
          have h0 : (univ.filter fun i => x i = true).card = 0 := hx
          rw [Finset.card_eq_zero] at h0; simp [h0] at this
        simpa [layerPF] using this⟩)
      (fun y hy => ⟨by simp [layerPF], by
        have h1 : (univ.filter fun i => y i = true).card = 0 + 1 := hy
        obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (by simpa using h1)
        have : i ∈ (univ.filter fun i => y i = true) := by rw [hi]; simp
        simp only [mem_filter, mem_univ, true_and] at this
        simp [layerPF]; exact ⟨i, this⟩⟩)
    simpa [layerAdv] using this
  | andL =>
    have hd : 1 ≤ d := h
    have := adv_layer d (layerPF d Layer.andL) (d - 1) 1 le_rfl (by omega)
      (fun x hx => ⟨by simp [layerPF], by
        have h1 : (univ.filter fun i => x i = true).card = d - 1 := hx
        have : ¬ ∀ i, x i = true := by
          intro hall
          have : (univ.filter fun i => x i = true) = univ := by ext i; simp [hall i]
          rw [this] at h1; simp at h1; omega
        simpa [layerPF] using this⟩)
      (fun y hy => ⟨by simp [layerPF], by
        have h1 : (univ.filter fun i => y i = true).card = d - 1 + 1 := hy
        have : ∀ i, y i = true := by
          intro i
          have hfull : (univ.filter fun i => y i = true) = univ :=
            Finset.eq_univ_of_card _ (by simp; omega)
          have : i ∈ (univ.filter fun i => y i = true) := by rw [hfull]; simp
          simpa using this
        simpa [layerPF] using this⟩)
    have e : ((d : ℝ) - ((d - 1 : ℕ) : ℝ)) * (((d - 1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) = d := by
      have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; simp
      rw [this]; push_cast; ring
    rw [e] at this
    simpa [layerAdv] using this
  | ew t Δ =>
    obtain ⟨h1, h2⟩ := h
    have := adv_layer d (layerPF d (Layer.ew t Δ)) t Δ h1 h2
      (fun x hx => ⟨by simp [layerPF, hx], by simp [layerPF, hx]; omega⟩)
      (fun y hy => ⟨by simp [layerPF, hy], by simp [layerPF, hy]⟩)
    simpa [layerAdv] using this

theorem adv_idPF : AdvAtLeast idPF 1 := by
  have := adv_of_relation idPF {fun _ => false} {fun _ => true} (fun x y => x = (fun _ => false) ∧ y = (fun _ => true))
    (by intro x _; simp [idPF]) (by intro x _; simp [idPF])
    (by intro x hx; simp at hx; subst hx; simp [idPF]) (by intro y hy; simp at hy; subst hy; simp [idPF])
    (by intro x y h; simp [h.1, h.2]) 1 1 1 1 one_pos one_pos one_pos one_pos (by simp)
    (by intro x hx; simp at hx; subst hx; simp [Finset.filter_singleton])
    (by intro y hy; simp at hy; subst hy; simp [Finset.filter_singleton])
    (by intro x hx i; simp at hx; subst hx; simp [Finset.filter_filter]; exact Finset.card_le_one.2 (by intro a ha b hb; simp_all))
    (by intro y hy i; simp at hy; subst hy; simp [Finset.filter_filter]; exact Finset.card_le_one.2 (by intro a ha b hb; simp_all))
  simpa using this


/-- Admissibility of the parameters for the layers `ks`. -/
def ValidKP (d : ℕ) : List Kind → List (ℕ × ℕ) → Prop
  | [], _ => True
  | k :: r, ps => ValidLayer d (layerFor k ps) ∧ ValidKP d r (restPs k ps)

/-- The product of the layer bounds. -/
noncomputable def advProd (d : ℕ) : List Kind → List (ℕ × ℕ) → ℝ
  | [], _ => 1
  | k :: r, ps => layerAdv d (layerFor k ps) * advProd d r (restPs k ps)

theorem advProd_pos (d : ℕ) : ∀ (ks : List Kind) (ps : List (ℕ × ℕ)), ValidKP d ks ps → 0 < advProd d ks ps
  | [], _, _ => by simp [advProd]
  | k :: r, ps, hv => by
    simp only [advProd]
    exact mul_pos (layerAdv_pos hv.1) (advProd_pos d r _ hv.2)

/-- Adversary bound of a composition of layers: the product of the layer bounds, by the composition lemma
[2, Lemma 6] applied once per layer. -/
theorem adv_Fpf (hcomp : CompositionLemma) (d : ℕ) :
    ∀ (ks : List Kind) (ps : List (ℕ × ℕ)), ValidKP d ks ps → AdvAtLeast (Fpf d ks ps) (advProd d ks ps)
  | [], ps, _ => by
    show AdvAtLeast idPF 1
    exact adv_idPF
  | k :: r, ps, hv => by
    have hr := adv_Fpf hcomp d r (restPs k ps) hv.2
    have := hcomp d (Idx d r) (layerPF d (layerFor k ps)) (Fpf d r (restPs k ps)) _ _
      (layerAdv_pos hv.1) (advProd_pos d r _ hv.2) (adv_layerPF d _ hv.1) hr
    exact this

/-! ### Two-valuedness -/

/-- The effect of a layer on the pair of the two values. -/
noncomputable def stepPair (d : ℕ) : Layer → ℝ × ℝ → ℝ × ℝ
  | Layer.orL, p => p
  | Layer.andL, p => p
  | Layer.ew t Δ, p => (p.1 + (p.2 - p.1) * t / d, p.1 + (p.2 - p.1) * (t + Δ) / d)

/-- The low and high value of the root: start from `(0, 1)` at the leaves and apply the layers from the
bottom. -/
noncomputable def lohi (d : ℕ) : List Kind → List (ℕ × ℕ) → ℝ × ℝ
  | [], _ => (0, 1)
  | k :: r, ps => stepPair d (layerFor k ps) (lohi d r (restPs k ps))

/-- The gap between the two root values. -/
noncomputable def gapOf (d : ℕ) : List Kind → List (ℕ × ℕ) → ℝ
  | [], _ => 1
  | k :: r, ps =>
      (match layerFor k ps with
        | Layer.ew _ Δ => (Δ : ℝ) / d
        | _ => 1) * gapOf d r (restPs k ps)

theorem lohi_gap (d : ℕ) (hd : 0 < d) :
    ∀ (ks : List Kind) (ps : List (ℕ × ℕ)), (lohi d ks ps).2 - (lohi d ks ps).1 = gapOf d ks ps
  | [], _ => by simp [lohi, gapOf]
  | k :: r, ps => by
    have h := lohi_gap d hd r (restPs k ps)
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    cases k <;> simp only [lohi, gapOf, layerFor, restPs, stepPair] at h ⊢
    · rw [← h]; field_simp; ring
    · rw [one_mul]; exact h
    · rw [one_mul]; exact h

theorem gapOf_pos (d : ℕ) (hd : 0 < d) :
    ∀ (ks : List Kind) (ps : List (ℕ × ℕ)), ValidKP d ks ps → 0 < gapOf d ks ps
  | [], _, _ => by simp [gapOf]
  | k :: r, ps, hv => by
    have h := gapOf_pos d hd r (restPs k ps) hv.2
    have hv1 := hv.1
    cases k <;> simp only [gapOf, layerFor, restPs, ValidLayer] at h hv1 ⊢
    · have : (0 : ℝ) < ((ps.headD (0, 0)).2 : ℝ) := by exact_mod_cast hv1.1
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    · rw [one_mul]; exact h
    · rw [one_mul]; exact h

theorem ciSup_two {d : ℕ} (hd : 0 < d) (c : Fin d → ℝ) (b : Fin d → Bool) (l h : ℝ) (hlh : l < h)
    (hc : ∀ i, c i = if b i = true then h else l) :
    (⨆ i, c i) = if ∃ i, b i = true then h else l := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  split_ifs with hex
  · obtain ⟨i, hi⟩ := hex
    apply le_antisymm
    · refine ciSup_le (fun j => ?_)
      rw [hc j]; split_ifs <;> linarith
    · calc h = c i := by rw [hc i, if_pos hi]
        _ ≤ ⨆ i, c i := le_ciSup (Set.finite_range c).bddAbove i
  · push_neg at hex
    have : c = fun _ => l := by
      funext i; rw [hc i, if_neg (by simpa using hex i)]
    rw [this]; exact ciSup_const

theorem ciInf_two {d : ℕ} (hd : 0 < d) (c : Fin d → ℝ) (b : Fin d → Bool) (l h : ℝ) (hlh : l < h)
    (hc : ∀ i, c i = if b i = true then h else l) :
    (⨅ i, c i) = if ∀ i, b i = true then h else l := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  split_ifs with hall
  · have : c = fun _ => h := by
      funext i; rw [hc i, if_pos (hall i)]
    rw [this]; exact ciInf_const
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    apply le_antisymm
    · calc ⨅ i, c i ≤ c i := ciInf_le (Set.finite_range c).bddBelow i
        _ = l := by rw [hc i, if_neg (by simpa using hi)]
    · refine le_ciInf (fun j => ?_)
      rw [hc j]; split_ifs <;> linarith

theorem mean_two' {d : ℕ} (hd : 0 < d) (c : Fin d → ℝ) (b : Fin d → Bool) (l h : ℝ)
    (hc : ∀ i, c i = if b i = true then h else l) :
    (∑ i, c i) / d = l + (h - l) * (wt b : ℝ) / d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have : ∑ i, c i = d * l + (h - l) * (wt b : ℝ) := by
    have e : ∀ i, c i = l + (h - l) * (if b i = true then 1 else 0) := by
      intro i; rw [hc i]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [wt]
  rw [this]; field_simp

theorem lohi_lt (d : ℕ) (hd : 0 < d) (ks : List Kind) (ps : List (ℕ × ℕ)) (hv : ValidKP d ks ps) :
    (lohi d ks ps).1 < (lohi d ks ps).2 := by
  have := lohi_gap d hd ks ps
  have := gapOf_pos d hd ks ps hv
  linarith

/-- On the domain of the composition, the tree with leaf values `0` and `1` has the root value `h` if the
composition is `true` and `ℓ` if it is `false`. -/
theorem treeVal_hard (d : ℕ) (hd : 0 < d) :
    ∀ (ks : List Kind) (ps : List (ℕ × ℕ)), ValidKP d ks ps → ∀ x : Idx d ks → Bool,
      x ∈ (Fpf d ks ps).dom →
      treeVal d ks (fun p => if x p = true then (1 : ℝ) else 0)
        = if (Fpf d ks ps).f x = true then (lohi d ks ps).2 else (lohi d ks ps).1
  | [], _, _, x, _ => by
    by_cases h : x () = true <;> simp [treeVal, Fpf, idPF, lohi, h]
  | k :: r, ps, hv, x, hx => by
    have hlt := lohi_lt d hd r (restPs k ps) hv.2
    have hx' := (Finset.mem_filter.1 hx).2
    obtain ⟨hxall, hxF⟩ := hx'
    set b : Fin d → Bool := fun i => (Fpf d r (restPs k ps)).f (fun j => x (i, j)) with hb
    have IH : ∀ i, treeVal d r (fun p => if x (i, p) = true then (1 : ℝ) else 0)
        = if b i = true then (lohi d r (restPs k ps)).2 else (lohi d r (restPs k ps)).1 :=
      fun i => treeVal_hard d hd r (restPs k ps) hv.2 (fun j => x (i, j)) (hxall i)
    have hFf : (Fpf d (k :: r) ps).f x = (layerPF d (layerFor k ps)).f b := rfl
    cases k with
    | max =>
      simp only [treeVal]
      rw [ciSup_two hd _ b _ _ hlt IH, hFf]
      simp [layerPF, lohi, layerFor, stepPair]
    | min =>
      simp only [treeVal]
      rw [ciInf_two hd _ b _ _ hlt IH, hFf]
      simp [layerPF, lohi, layerFor, stepPair]
    | chance =>
      have h1 : 1 ≤ (ps.headD (0, 0)).2 := (hv.1 : 1 ≤ (ps.headD (0, 0)).2 ∧ _).1
      have hs : lohi d (Kind.chance :: r) ps = stepPair d
          (Layer.ew (ps.headD (0, 0)).1 (ps.headD (0, 0)).2) (lohi d r (restPs Kind.chance ps)) := rfl
      have hxF' : b ∈ (layerPF d (Layer.ew (ps.headD (0, 0)).1 (ps.headD (0, 0)).2)).dom := hxF
      have hFf' : (Fpf d (Kind.chance :: r) ps).f x
          = (layerPF d (Layer.ew (ps.headD (0, 0)).1 (ps.headD (0, 0)).2)).f b := rfl
      simp only [treeVal]
      rw [mean_two' hd _ b _ _ IH, hFf', hs]
      generalize ps.headD (0, 0) = pr at h1 hxF' ⊢
      obtain ⟨t, Δ⟩ := pr
      simp only at h1
      have hdom : wt b = t ∨ wt b = t + Δ := by
        have := (Finset.mem_filter.1 hxF').2
        simpa [layerPF] using this
      rcases hdom with h | h
      · have hne : ¬ (wt b = t + Δ) := by omega
        have h2 : Δ ≠ 0 := by omega
        simp [layerPF, stepPair, h, h2]
      · simp [layerPF, stepPair, h]

end Expectiminimax
