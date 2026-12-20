import U05Z_Build

/-!
# The recursion tree is well formed

For every state `(s, degs)` with `0 < s <= n`, nonempty degrees all greater than `t` and total at most `n`,
the tree of `build` is well formed (`U05T1.Wf`), for every amount of fuel. The leaves of the tree list the
degrees of the root once each.
-/

namespace U05Z.Rec
open PolyFactor U05T1

/-- The conditions on a state of the recursion. -/
def Inv (n t s : ℕ) (degs : List ℕ) : Prop :=
  0 < s ∧ s ≤ n ∧ degs ≠ [] ∧ (∀ x ∈ degs, t < x) ∧ degs.sum ≤ n

theorem Inv.pos {n t s : ℕ} {degs : List ℕ} (h : Inv n t s degs) : ∀ x ∈ degs, 0 < x :=
  fun x hx => (Nat.zero_le t).trans_lt (h.2.2.2.1 x hx)

theorem build_wf (n t : ℕ) : ∀ (f s : ℕ) (degs : List ℕ), Inv n t s degs → Wf n t (build n f s degs)
  | 0, s, degs, h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [build]
    exact Wf.mk h1 h2 h3 h4 (pord_dvd_lcmList s degs) (by simp) (by simp) (by simp)
  | f + 1, s, degs, h => by
    have hI := h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hpos := hI.pos
    have leaf : Wf n t (RT.mk (pord s degs) s degs []) :=
      Wf.mk h1 h2 h3 h4 (pord_dvd_lcmList s degs) (by simp) (by simp) (by simp)
    by_cases hd : pord s degs ≤ 1
    · simp only [build, if_pos hd]; exact leaf
    by_cases hok : ∀ c ∈ classes (restSet s degs).length (restSet s degs), 2 * s ≤ c.1 ∧ c.1 ≤ n
    swap
    · simp only [build, if_neg hd, if_neg hok]; exact leaf
    have hbuild : build n (f + 1) s degs =
        RT.mk (pord s degs) s degs
          ((if dropSet s degs = [] then [] else [build n f s (dropSet s degs)]) ++
            (classes (restSet s degs).length (restSet s degs)).map fun c => build n f c.1 c.2) := by
      simp only [build, if_neg hd, if_pos hok]
    rw [hbuild]
    have hP := dropSet_perm s degs
    have hcov := classes_cover (restSet s degs).length (restSet s degs) le_rfl
    have hAsub : ∀ x ∈ dropSet s degs, x ∈ degs := fun x hx => (List.mem_filter.1 hx).1
    have hBsub : ∀ x ∈ restSet s degs, x ∈ degs := fun x hx => (List.mem_filter.1 hx).1
    have hsumAB : (dropSet s degs).sum + (restSet s degs).sum = degs.sum := by
      rw [← List.sum_append]; exact hP.sum_eq
    have hBflat : (((classes (restSet s degs).length (restSet s degs)).map Prod.snd).flatten).sum =
        (restSet s degs).sum := hcov.sum_eq
    refine Wf.mk h1 h2 h3 h4 (pord_dvd_lcmList s degs) ?_ ?_ ?_
    · -- the degrees of the children
      have e : (((if dropSet s degs = [] then [] else [build n f s (dropSet s degs)]) ++
            (classes (restSet s degs).length (restSet s degs)).map fun c => build n f c.1 c.2).map
              RT.degs).flatten =
          dropSet s degs ++ ((classes (restSet s degs).length (restSet s degs)).map Prod.snd).flatten := by
        rw [List.map_append, List.flatten_append]
        congr 1
        · by_cases hA : dropSet s degs = []
          · simp [hA]
          · simp [hA, build_degs]
        · simp [List.map_map, Function.comp_def, build_degs]
      rw [e]
      exact (List.Perm.append_left _ hcov |>.trans hP).subperm
    · -- the edges
      intro K hK
      rcases List.mem_append.1 hK with hK | hK
      · by_cases hA : dropSet s degs = []
        · simp [hA] at hK
        · simp only [hA, ite_false, List.mem_singleton] at hK
          subst hK
          rw [build_d, build_s]
          refine ⟨by omega, pord_dvd_of_sublist hAsub, Or.inl ⟨rfl, ?_⟩⟩
          intro p hp
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hpd : p ∣ pord s degs := Nat.dvd_of_mem_primeFactors hp
          have hd0 : pord s degs ≠ 0 := (pord_pos hpos).ne'
          have hfp : 0 < (pord s degs).factorization p := hpp.factorization_pos_of_dvd hd0 hpd
          have hle : (pord s (dropSet s degs)).factorization p ≤ (pord s degs).factorization p - 1 := by
            refine lcmList_factorization_le (fun y hy => ?_) (fun y hy => ?_)
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
              exact ord_pos (hpos x (hAsub x hx))
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
              have hx' := (List.mem_filter.1 hx).2
              have := of_decide_eq_true hx' p hp
              omega
          omega
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hK
        obtain ⟨hc1, hc2, hc3⟩ := classes_spec _ _ c hc
        rw [build_d, build_s]
        have hone : pord c.1 c.2 = 1 :=
          pord_eq_one_of_dvd (fun y hy => hpos y (hBsub y (hc3 y hy).1)) (fun y hy => (hc3 y hy).2)
        exact ⟨by omega, by rw [hone]; exact one_dvd _, Or.inr (hok c hc).1⟩
    · -- the children are well formed
      intro K hK
      rcases List.mem_append.1 hK with hK | hK
      · by_cases hA : dropSet s degs = []
        · simp [hA] at hK
        · simp only [hA, ite_false, List.mem_singleton] at hK
          subst hK
          refine build_wf n t f s _ ⟨h1, h2, hA, fun x hx => h4 x (hAsub x hx), ?_⟩
          omega
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hK
        obtain ⟨hc1, hc2, hc3⟩ := classes_spec _ _ c hc
        have hcm : c.2.sum ≤ (restSet s degs).sum := by
          rw [← hBflat, List.sum_flatten]
          exact List.le_sum_of_mem (List.mem_map.2 ⟨c.2, List.mem_map.2 ⟨c, hc, rfl⟩, rfl⟩)
        refine build_wf n t f c.1 c.2 ⟨by have := (hok c hc).1; omega, (hok c hc).2, hc2,
          fun y hy => h4 y (hBsub y (hc3 y hy).1), ?_⟩
        omega

end U05Z.Rec
