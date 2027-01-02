import SsspFlow.ExactWhole

/-!
# Portal corners on the dual path

The same dual path contains every portal corner and gives the portal bounds for all admissible
costs. On the triangle, the face of the first dart of the path has a portal corner.
-/

set_option autoImplicit false

open scoped ENNReal

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

/-- Every portal corner occurs on the path used for the portal bounds. -/
theorem portalBounds_path_mem {Cr Cl cl : ℕ} (hC : RealizationBox Cr) (hL : DistanceLabelBox Cl cl)
    (hF : FaceIdBox) (hA : AggBox) (K : ℕ) (hK : 4 ≤ K) :
    ∃ C c : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (FlagIn n) σ (C * (logN n + 1) ^ c)) (U : ℕ)
        (out : Fin n → σ → Fin n → Fin n → ℝ≥0∞), 1 ≤ U ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → 1 ≤ R.L → R.L ≤ D →
          ∃ (Q : SPath (dualNet N e)) (x y : (dualNet N e).G.Dart × Bool),
            Q.i = 0 ∧ Q.m ≤ 8 * D + 6 ∧ x.1.fst = Q.s Q.m ∧ y.1.fst = Q.s 0 ∧ x.2 = true ∧ y.2 = true ∧
              (∀ z, R.Corner z → ∃ j, j ≤ Q.m ∧ Q.s j = idx N e corner z) ∧
            ∀ g : V → V → ℕ, (∀ u w, ¬ N.G.Adj u w → g u w = 0) → 18 * n * N.capM g + 1 ≤ (n + 2) ^ K →
            ∀ (v : Fin n) (z z' : N.G.Dart), R.Corner z → R.Corner z' →
              36 * R.plane.least (N.costZ g) (N.toRot.dual.tail z) (N.toRot.dual.tail z') ≤
                  5 * (portalB n U (out v (A.run (dualNet N e).G
                    (flagIn (dualNet N e) (R.scaled g e) Q.r Q.sp (some (x, y)))
                    (C * (logN n + 1) ^ c * (8 * D + 6) * 12) v) (idx N e corner z) (idx N e corner z')) : ℤ) ∧
                (portalB n U (out v (A.run (dualNet N e).G
                    (flagIn (dualNet N e) (R.scaled g e) Q.r Q.sp (some (x, y)))
                    (C * (logN n + 1) ^ c * (8 * D + 6) * 12) v) (idx N e corner z) (idx N e corner z')) : ℤ) ≤
                  9 * R.plane.least (N.costZ g) (N.toRot.dual.tail z) (N.toRot.dual.tail z') := by
  obtain ⟨C, c, hPV⟩ := pathValues_of_boxes hC hL hF hA K
  refine ⟨C, c, fun n D hD => ?_⟩
  have h12 : 12 ≤ (n + 2) ^ K :=
    calc 12 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
      _ ≤ (n + 2) ^ K := Nat.pow_le_pow_left (by omega) K
  obtain ⟨σ, A, U, out, hU, hval⟩ := hPV n 12 (8 * D + 6) (by norm_num) h12 (by omega)
  refine ⟨σ, A, U, out, hU, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL1 hLD
  obtain ⟨Q, hi, hm, -, hmem⟩ := R.exists_spath hL1 e
  have hdiam' : (dualNet N e).DiamLE (8 * D + 6) := diamLE_mono (dualNet_diam hdiam) (by omega)
  have hne : idx N e corner (R.a 0) ≠ idx N e m1 (R.a 0) := fun h => by
    have := e.injective h
    simp at this
  have hadj : ∀ a, ∃ c, (dualNet N e).G.Adj a c := fun a => by
    by_cases h : a = idx N e corner (R.a 0)
    · exact exists_adj_of_diam _ hdiam' (h ▸ hne)
    · exact exists_adj_of_diam _ hdiam' h
  obtain ⟨cx, hx⟩ := hadj (Q.s Q.m)
  obtain ⟨cy, hy⟩ := hadj (Q.s 0)
  have hcor : ∀ z, R.Corner z → ∃ j, j ≤ Q.m ∧ Q.s j = idx N e corner z := by
    rintro z ⟨k, hk, rfl | rfl⟩
    exacts [(hmem k hk).1, (hmem k hk).2]
  refine ⟨Q, (⟨(Q.s Q.m, cx), hx⟩, true), (⟨(Q.s 0, cy), hy⟩, true), hi, by omega, rfl, rfl, rfl, rfl,
    hcor, fun g hg hB v z z' hz hz' => ?_⟩
  obtain ⟨j, hj, hjz⟩ := hcor z hz
  obtain ⟨j', hj', hjz'⟩ := hcor z' hz'
  have h := hval (dualNet N e) (R.scaled g e) Q (⟨(Q.s Q.m, cx), hx⟩, true) (⟨(Q.s 0, cy), hy⟩, true)
    (dualNet_planar hpl hiso hdiam hcon) hdiam' (R.lensIn_scaled hg e hB) (by omega) rfl rfl rfl rfl v j j' hj hj'
  rw [hjz, hjz'] at h
  exact R.portal_bounds hL1 g e hU hz hz' h.1 h.2

/-- The path through the three vertices of the triangle has a portal corner. -/
lemma portalBounds_path_mem_nonvacuous : ∃ z : triNet.G.Dart, triPath.Corner z := by
  obtain ⟨_, _, _, _, _, _, hmem, _⟩ := triPath_passes
  obtain ⟨z, hz, _⟩ := triPath.portal_corner hmem
  exact ⟨z, hz⟩

end SsspFlow.Congest

