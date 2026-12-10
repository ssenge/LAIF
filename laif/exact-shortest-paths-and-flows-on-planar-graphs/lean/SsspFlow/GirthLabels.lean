import SsspFlow.LabelHypothesis

/-!
# The minimum weight directed cycle from distance labels

For an arc `(u, v)`, a closed walk through it has weight at least `ℓ(u, v) + d(v, u)`, and the
minimum of these values over all arcs is the weight of a lightest closed walk with at least one arc.
Every node `u` decodes `d(v, u)` within a factor `1 + 1/e` from its own label and the label of its
neighbour `v`. The minimum of `ℓ(u, v)` plus these estimates lies between the minimum and `1 + 1/e`
times the minimum.
-/

open scoped ENNReal
open Cslib.Congest

namespace SsspFlow.Congest

section Girth

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The point source at `v`: offset `0` at `v` and `∞` elsewhere. -/
noncomputable def ptSrc (v : V) : V → ℝ≥0∞ := fun a => if a = v then 0 else ⊤

omit [Fintype V] in
theorem dsrc_ptSrc (adj : V → V → Prop) (w : V → V → ℝ≥0∞) (v u : V) :
    dsrc adj w (ptSrc v) u = dist adj w Set.univ v u := by
  unfold dsrc ptSrc
  apply le_antisymm
  · exact (iInf_le _ v).trans (by simp)
  · refine le_iInf fun a => ?_
    by_cases h : a = v
    · subst h; simp
    · simp [h]

/-- The minimum over arcs `(u, v)` of `ℓ(u, v) + d(v, u)`: the weight of a lightest closed walk with at
least one arc. -/
noncomputable def girth (N : Net V) (ℓ : V → V → ℕ) : ℝ≥0∞ :=
  ⨅ (u : V) (v : V) (_ : N.G.Adj u v), (ℓ u v : ℝ≥0∞) + dist N.G.Adj (lenOf ℓ) Set.univ v u

/-- The estimate that the nodes compute: the minimum over arcs `(u, v)` of `ℓ(u, v)` plus the
value decoded at `u` from the labels of `v` and `u`. -/
noncomputable def girthEst {N : Net V} {ℓ : V → V → ℕ} {e h s w : ℕ} {out : V → LabelOut V}
    (W : LabelWitness N ℓ e h s w out) : ℝ≥0∞ :=
  ⨅ (u : V) (v : V) (_ : N.G.Adj u v),
    (ℓ u v : ℝ≥0∞) + W.H.queryC₂ (ptSrc v) (toH out) (fromH out) u

/-- **Girth from labels.** With correct labels of accuracy `1/e`, the estimate lies between the
minimum and `1 + 1/e` times the minimum. -/
theorem girthEst_bounds {N : Net V} {ℓ : V → V → ℕ} {e h s w : ℕ} {out : V → LabelOut V}
    (W : LabelWitness N ℓ e h s w out) (he : 1 ≤ e) :
    girth N ℓ ≤ girthEst W ∧ girthEst W ≤ (1 + (e : ℝ≥0∞)⁻¹) * girth N ℓ := by
  have hq : ∀ v u, dist N.G.Adj (lenOf ℓ) Set.univ v u ≤
      W.H.queryC₂ (ptSrc v) (toH out) (fromH out) u ∧
      W.H.queryC₂ (ptSrc v) (toH out) (fromH out) u ≤
        (1 + (e : ℝ≥0∞)⁻¹) * dist N.G.Adj (lenOf ℓ) Set.univ v u := by
    intro v u
    have := W.query_bound he (ptSrc v) u
    rwa [dsrc_ptSrc] at this
  constructor
  · refine le_iInf fun u => le_iInf fun v => le_iInf fun huv => ?_
    exact (iInf_le_of_le u (iInf_le_of_le v (iInf_le _ huv))).trans (add_le_add le_rfl (hq v u).1)
  · have he' : (e : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
    have h0 : (1 + (e : ℝ≥0∞)⁻¹) ≠ 0 := by simp
    have ht : (1 + (e : ℝ≥0∞)⁻¹) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.2 he'⟩
    simp only [girth, ENNReal.mul_iInf_of_ne h0 ht]
    refine le_iInf fun u => le_iInf fun v => le_iInf fun huv => ?_
    refine (iInf_le_of_le u (iInf_le_of_le v (iInf_le _ huv))).trans ?_
    calc (ℓ u v : ℝ≥0∞) + W.H.queryC₂ (ptSrc v) (toH out) (fromH out) u
        ≤ (ℓ u v : ℝ≥0∞) + (1 + (e : ℝ≥0∞)⁻¹) * dist N.G.Adj (lenOf ℓ) Set.univ v u :=
          add_le_add le_rfl (hq v u).2
      _ ≤ (1 + (e : ℝ≥0∞)⁻¹) * ((ℓ u v : ℝ≥0∞) + dist N.G.Adj (lenOf ℓ) Set.univ v u) := by
          rw [mul_add]
          gcongr
          exact le_mul_of_one_le_left (by simp) le_self_add

/-- On a network where every arc has length at least `1`, the minimum is at least `1`. -/
theorem one_le_girth (N : Net V) (ℓ : V → V → ℕ) (hℓ : ∀ u v, N.G.Adj u v → 1 ≤ ℓ u v) :
    1 ≤ girth N ℓ := by
  refine le_iInf fun u => le_iInf fun v => le_iInf fun huv => ?_
  exact le_add_right (by exact_mod_cast hℓ u v huv)

/-- An arc and its reverse bound the minimum from above. -/
theorem girth_le_arc (N : Net V) (ℓ : V → V → ℕ) {u v : V} (huv : N.G.Adj u v) :
    girth N ℓ ≤ (ℓ u v : ℝ≥0∞) + ℓ v u := by
  have h1 : girth N ℓ ≤ (ℓ u v : ℝ≥0∞) + dist N.G.Adj (lenOf ℓ) Set.univ v u :=
    iInf_le_of_le u (iInf_le_of_le v
      (iInf_le (fun _ : N.G.Adj u v => (ℓ u v : ℝ≥0∞) + dist N.G.Adj (lenOf ℓ) Set.univ v u) huv))
  have h2 : dist N.G.Adj (lenOf ℓ) Set.univ v u ≤ (ℓ v u : ℝ≥0∞) := by
    refine (iInf₂_le (Walk.cons huv.symm (Walk.nil u)) (by simp)).trans ?_
    simp [lenOf]
  exact h1.trans (add_le_add le_rfl h2)

/-- Content check: on the triangle with unit lengths, correct labels exist, and the minimum is
neither `0` nor `∞` (it lies in `[1, 2]`). -/
theorem girthLabels_nonvacuous :
    (∃ out, LabelsOK triNet (fun _ _ => 1) 1 0 3 2 out) ∧
    1 ≤ girth triNet (fun _ _ => 1) ∧ girth triNet (fun _ _ => 1) ≤ 2 := by
  refine ⟨?_, one_le_girth _ _ (fun _ _ _ => le_rfl), ?_⟩
  · refine labelsOK_oneBag triNet (W := 1) 1 (by simp) ?_ (fun _ _ _ => ⟨le_rfl, le_rfl⟩) (by norm_num)
    intro a b
    obtain ⟨p, hp⟩ := triNet_diam a b
    exact ⟨p, hp.trans (by norm_num)⟩
  · have h := girth_le_arc triNet (fun _ _ => 1) (u := 0) (v := 1) (by decide)
    refine h.trans ?_
    norm_num

end Girth

end SsspFlow.Congest
