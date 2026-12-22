import LPType.Upper
import Mathlib

/-!
# Two geometric LP-type problems

The smallest enclosing ball of finitely many points in `ℝ^d` has combinatorial dimension at most
`d + 1`. A feasible linear program with `d` variables in a box, with the lexicographically smallest
solution as value, has combinatorial dimension at most `d`.
-/

open Finset

namespace LPType

/-! ## Smallest enclosing ball -/

section Ball

variable {d k : ℕ} (pt : Fin k → EuclideanSpace ℝ (Fin d))

/-- The points of `F` lie in the closed ball with centre `c` and radius `r`. -/
def Encl (F : Finset (Fin k)) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Prop :=
  ∀ i ∈ F, dist (pt i) c ≤ r

theorem exists_min_ball {F : Finset (Fin k)} (hF : F.Nonempty) :
    ∃ c r, Encl pt F c r ∧ ∀ c' r', Encl pt F c' r' → r ≤ r' := by
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun c => F.sup' hF fun i => dist (pt i) c with hg
  have hcont : Continuous g :=
    Continuous.finset_sup'_apply hF fun i _ => continuous_const.dist continuous_id
  obtain ⟨i0, hi0⟩ := hF
  have hlim : Filter.Tendsto g (Filter.cocompact _) Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun c => ?_) (tendsto_dist_left_cocompact_atTop (pt i0))
    exact le_sup' (fun i => dist (pt i) c) hi0
  obtain ⟨c, hc⟩ := hcont.exists_forall_le hlim
  exact ⟨c, g c, fun i hi => le_sup' (fun i => dist (pt i) c) hi,
    fun c' r' h => (hc c').trans (sup'_le _ _ h)⟩

open scoped Classical in
/-- The smallest radius of a ball enclosing the points of `F`, and `⊥` for no points. -/
noncomputable def radius (F : Finset (Fin k)) : WithBot ℝ :=
  if h : F.Nonempty then ((exists_min_ball pt h).choose_spec.choose : ℝ) else ⊥

theorem radius_spec {F : Finset (Fin k)} (hF : F.Nonempty) :
    ∃ r : ℝ, radius pt F = r ∧ (∃ c, Encl pt F c r) ∧ ∀ c' r', Encl pt F c' r' → r ≤ r' := by
  have h := (exists_min_ball pt hF).choose_spec.choose_spec
  exact ⟨_, dif_pos hF, ⟨_, h.1⟩, h.2⟩

/-- The smallest enclosing ball is unique. -/
theorem center_unique {F : Finset (Fin k)} (hF : F.Nonempty) {c c' : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (h : Encl pt F c r) (h' : Encl pt F c' r)
    (hmin : ∀ c'' r'', Encl pt F c'' r'' → r ≤ r'') : c = c' := by
  by_contra hne
  have hr : 0 ≤ r := by
    obtain ⟨i, hi⟩ := hF
    exact dist_nonneg.trans (h i hi)
  have hD : 0 < ‖c - c'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set m : EuclideanSpace ℝ (Fin d) := (2 : ℝ)⁻¹ • (c + c') with hm
  set q := r ^ 2 - ‖c - c'‖ ^ 2 / 4 with hq
  have hb : ∀ i ∈ F, dist (pt i) m ^ 2 ≤ q := by
    intro i hi
    have p := parallelogram_law_with_norm ℝ (pt i - c) (pt i - c')
    have e1 : (pt i - c) + (pt i - c') = (2 : ℝ) • (pt i - m) := by
      rw [hm]; module
    have e2 : (pt i - c) - (pt i - c') = -(c - c') := by abel
    rw [e1, e2, norm_neg, norm_smul, Real.norm_ofNat] at p
    have a1 := h i hi
    have a2 := h' i hi
    rw [dist_eq_norm] at a1 a2 ⊢
    have b1 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    have b2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
    rw [hq]
    nlinarith
  obtain ⟨i, hi⟩ := hF
  have hq0 : 0 ≤ q := (sq_nonneg _).trans (hb i hi)
  have : r ≤ √q := hmin m _ fun j hj => Real.le_sqrt_of_sq_le (hb j hj)
  have h2 := pow_le_pow_left₀ hr this 2
  rw [Real.sq_sqrt hq0, hq] at h2
  have := pow_pos hD 2
  linarith

theorem radius_mono {F G : Finset (Fin k)} (h : F ⊆ G) : radius pt F ≤ radius pt G := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp [radius]
  · obtain ⟨r, e, -, hmin⟩ := radius_spec pt hF
    obtain ⟨r', e', ⟨c, hc⟩, -⟩ := radius_spec pt (hF.mono h)
    rw [e, e', WithBot.coe_le_coe]
    exact hmin c r' fun i hi => hc i (h hi)

/-- **The smallest enclosing ball as an LP-type problem.** -/
noncomputable def ballProblem : Problem (Fin k) (WithBot ℝ) where
  f := radius pt
  mono := radius_mono pt
  locality := by
    intro F G h hFG hval hlt
    refine lt_of_le_of_ne (radius_mono pt (subset_insert h F)) fun heq => ?_
    rcases F.eq_empty_or_nonempty with rfl | hF
    · obtain ⟨r, e, -⟩ := radius_spec pt (insert_nonempty h (∅ : Finset (Fin k)))
      rw [e] at heq
      simp [radius] at heq
    have hG := hF.mono hFG
    obtain ⟨r, e, -, hmin⟩ := radius_spec pt hF
    obtain ⟨rG, eG, ⟨cG, hcG⟩, -⟩ := radius_spec pt hG
    obtain ⟨r', e', ⟨c', hc'⟩, -⟩ := radius_spec pt (insert_nonempty h F)
    have h1 : rG = r := by
      rw [e, eG, WithBot.coe_inj] at hval; exact hval.symm
    have h2 : r' = r := by
      rw [e, e', WithBot.coe_inj] at heq; exact heq.symm
    subst h1 h2
    have hcc : c' = cG := center_unique pt hF (fun i hi => hc' i (mem_insert_of_mem hi))
      (fun i hi => hcG i (hFG hi)) hmin
    have hall : Encl pt (insert h G) cG r' := by
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · rw [← hcc]; exact hc' _ (mem_insert_self _ _)
      · exact hcG i hi
    obtain ⟨r2, e2, -, hmin2⟩ := radius_spec pt (insert_nonempty h G)
    have := hmin2 _ _ hall
    rw [eG, e2, WithBot.coe_lt_coe] at hlt
    linarith

/-- Some `d + 1` of the points already need the full radius. -/
theorem exists_small_subset {B : Finset (Fin k)} (hB : B.Nonempty) :
    ∃ B' ⊆ B, #B' ≤ d + 1 ∧ radius pt B' = radius pt B := by
  by_cases hc : #B ≤ d + 1
  · exact ⟨B, Subset.rfl, hc, rfl⟩
  by_contra hno
  push Not at hno
  set 𝒮 := B.powerset.filter fun B' => B'.Nonempty ∧ #B' ≤ d + 1 with h𝒮
  obtain ⟨i0, hi0⟩ := hB
  have h𝒮ne : 𝒮.Nonempty := ⟨{i0}, by
    simp [h𝒮, hi0]⟩
  obtain ⟨M, hM, hmax⟩ := 𝒮.exists_max_image (radius pt) h𝒮ne
  rw [h𝒮, mem_filter, mem_powerset] at hM
  obtain ⟨hMB, hMne, hMc⟩ := hM
  have hlt : radius pt M < radius pt B :=
    lt_of_le_of_ne (radius_mono pt hMB) (hno M hMB hMc)
  obtain ⟨rM, eM, -, -⟩ := radius_spec pt hMne
  obtain ⟨rB, eB, -, hminB⟩ := radius_spec pt ⟨i0, hi0⟩
  have hrr : rM < rB := by rwa [eM, eB, WithBot.coe_lt_coe] at hlt
  have hhelly : (⋂ i ∈ B, Metric.closedBall (pt i) rM).Nonempty := by
    refine Convex.helly_theorem' (𝕜 := ℝ) (fun i _ => convex_closedBall _ _) fun I hI hcard => ?_
    rw [finrank_euclideanSpace_fin] at hcard
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · simp
    have hI𝒮 : I ∈ 𝒮 := by
      rw [h𝒮, mem_filter, mem_powerset]; exact ⟨hI, hIne, hcard⟩
    obtain ⟨rI, eI, ⟨c, hcI⟩, -⟩ := radius_spec pt hIne
    have h1 := hmax I hI𝒮
    rw [eI, eM, WithBot.coe_le_coe] at h1
    refine ⟨c, Set.mem_iInter₂.2 fun i hi => ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact (hcI i hi).trans h1
  obtain ⟨c, hc'⟩ := hhelly
  have := hminB c rM fun i hi => by
    rw [dist_comm]; exact Metric.mem_closedBall.1 (Set.mem_iInter₂.1 hc' i hi)
  linarith

/-- **The combinatorial dimension of the smallest enclosing ball is at most `d + 1`.** -/
theorem ballProblem_combDim : (ballProblem pt).combDim ≤ d + 1 := by
  refine Problem.combDim_le fun B S hB => ?_
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨B', hsub, hcard, hval⟩ := exists_small_subset pt hne
  rcases eq_or_ssubset_of_subset hsub with rfl | hss
  · exact hcard
  · exact absurd hval (hB.2.2 B' hss)

end Ball

/-! ## Linear programming -/

/-- A nonempty compact set of vectors has a lexicographically smallest element. -/
theorem exists_lex_min : ∀ (d : ℕ) (K : Set (Fin d → ℝ)), IsCompact K → K.Nonempty →
    ∃ y ∈ K, ∀ z ∈ K, toLex y ≤ toLex z := by
  intro d
  induction d with
  | zero =>
    intro K _ ⟨y, hy⟩
    exact ⟨y, hy, fun z _ => le_of_eq (congrArg toLex (funext fun i => i.elim0))⟩
  | succ d ih =>
    intro K hK hne
    obtain ⟨y0, hy0, hmin⟩ := hK.exists_isMinOn hne (continuous_apply (0 : Fin (d + 1))).continuousOn
    set K0 := K ∩ {z | z 0 = y0 0} with hK0
    have hK0c : IsCompact K0 := hK.inter_right (isClosed_eq (continuous_apply 0) continuous_const)
    have htail : Continuous fun z : Fin (d + 1) → ℝ => Fin.tail z :=
      continuous_pi fun i => continuous_apply i.succ
    obtain ⟨t, ⟨y, hy, rfl⟩, ht⟩ := ih _ (hK0c.image htail) (Set.Nonempty.image _ ⟨y0, hy0, rfl⟩)
    refine ⟨y, hy.1, fun z hz => ?_⟩
    have hy0' : y 0 = y0 0 := hy.2
    have hle : y0 0 ≤ z 0 := isMinOn_iff.1 hmin z hz
    rcases hle.lt_or_eq with h | h
    · refine le_of_lt ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), ?_⟩
      change y 0 < z 0
      rw [hy0']; exact h
    · have hz0 : z ∈ K0 := ⟨hz, h.symm⟩
      rcases (ht _ ⟨z, hz0, rfl⟩).lt_or_eq with hlt | heq
      · obtain ⟨i, hi, hlt⟩ := hlt
        refine le_of_lt ⟨i.succ, fun j hj => ?_, hlt⟩
        change y j = z j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rw [hy0', h]
        · exact hi j' (Fin.succ_lt_succ_iff.1 hj)
      · refine le_of_eq (congrArg toLex (funext fun j => ?_))
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rw [hy0', h]
        · exact congrFun (toLex.injective heq) j'

section LinProg

variable {d k : ℕ} (a : Fin k → Fin d → ℝ) (b : Fin k → ℝ) (M : ℝ)

/-- The box `[-M, M]^d`. -/
def box (d : ℕ) (M : ℝ) : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Icc (-M) M

/-- The half space of row `c`. -/
def row (c : Fin k) : Set (Fin d → ℝ) := {y | ∑ j, a c j * y j ≤ b c}

/-- The points of the box satisfying the rows of `F`. -/
def feas (F : Finset (Fin k)) : Set (Fin d → ℝ) := box d M ∩ ⋂ c ∈ F, row a b c

theorem mem_feas {F : Finset (Fin k)} {y : Fin d → ℝ} :
    y ∈ feas a b M F ↔ y ∈ box d M ∧ ∀ c ∈ F, y ∈ row a b c := by
  simp [feas]

theorem feas_anti {F G : Finset (Fin k)} (h : F ⊆ G) : feas a b M G ⊆ feas a b M F := fun y hy => by
  rw [mem_feas] at hy ⊢
  exact ⟨hy.1, fun c hc => hy.2 c (h hc)⟩

theorem feas_compact (F : Finset (Fin k)) : IsCompact (feas a b M F) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right (isClosed_biInter fun c _ => ?_)
  exact isClosed_le (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
    continuous_const

open scoped Classical in
/-- The lexicographically smallest feasible point, and `⊤` if there is none. -/
noncomputable def lpValue (F : Finset (Fin k)) : WithTop (Lex (Fin d → ℝ)) :=
  if h : (feas a b M F).Nonempty then
    (toLex (exists_lex_min d _ (feas_compact a b M F) h).choose : Lex (Fin d → ℝ))
  else ⊤

theorem lpValue_of_nonempty {F : Finset (Fin k)} (h : (feas a b M F).Nonempty) :
    ∃ y ∈ feas a b M F, lpValue a b M F = (toLex y : Lex (Fin d → ℝ)) ∧
      ∀ z ∈ feas a b M F, toLex y ≤ toLex z := by
  have hs := (exists_lex_min d _ (feas_compact a b M F) h).choose_spec
  exact ⟨_, hs.1, dif_pos h, hs.2⟩

theorem lpValue_eq {F : Finset (Fin k)} {y : Fin d → ℝ} (hy : y ∈ feas a b M F)
    (hmin : ∀ z ∈ feas a b M F, toLex y ≤ toLex z) :
    lpValue a b M F = (toLex y : Lex (Fin d → ℝ)) := by
  obtain ⟨y', hy', e, hmin'⟩ := lpValue_of_nonempty a b M ⟨y, hy⟩
  rw [e, le_antisymm (hmin' y hy) (hmin y' hy')]

theorem lpValue_mono {F G : Finset (Fin k)} (h : F ⊆ G) : lpValue a b M F ≤ lpValue a b M G := by
  by_cases hG : (feas a b M G).Nonempty
  · obtain ⟨y, hy, e, -⟩ := lpValue_of_nonempty a b M hG
    obtain ⟨y', -, e', hmin⟩ := lpValue_of_nonempty a b M (hG.mono (feas_anti a b M h))
    rw [e, e', WithTop.coe_le_coe]
    exact hmin y (feas_anti a b M h hy)
  · simp [lpValue, hG]

/-- **A linear program in a box as an LP-type problem.** -/
noncomputable def lpProblem : Problem (Fin k) (WithTop (Lex (Fin d → ℝ))) where
  f := lpValue a b M
  mono := lpValue_mono a b M
  locality := by
    intro F G h hFG hval hlt
    refine lt_of_le_of_ne (lpValue_mono a b M (subset_insert h F)) fun heq => ?_
    have hG : (feas a b M G).Nonempty := by
      by_contra hG
      have : lpValue a b M G = ⊤ := dif_neg hG
      rw [this] at hlt
      exact not_top_lt hlt
    obtain ⟨y, hy, e, -⟩ := lpValue_of_nonempty a b M hG
    have hF : (feas a b M F).Nonempty := hG.mono (feas_anti a b M hFG)
    obtain ⟨y1, hy1, e1, hmin1⟩ := lpValue_of_nonempty a b M hF
    have h1 : y1 = y := by
      rw [e, e1, WithTop.coe_inj] at hval; exact toLex.injective hval
    have hFh : (feas a b M (insert h F)).Nonempty := by
      by_contra hc
      have : lpValue a b M (insert h F) = ⊤ := dif_neg hc
      rw [this, e1] at heq
      exact WithTop.coe_ne_top heq
    obtain ⟨y2, hy2, e2, -⟩ := lpValue_of_nonempty a b M hFh
    have h2 : y2 = y := by
      rw [e1, e2, WithTop.coe_inj] at heq; exact (toLex.injective heq).symm.trans h1
    have hyGh : y ∈ feas a b M (insert h G) := by
      rw [mem_feas] at hy hy2 ⊢
      refine ⟨hy.1, fun c hc => ?_⟩
      rcases mem_insert.1 hc with rfl | hc
      · rw [← h2]; exact hy2.2 _ (mem_insert_self _ _)
      · exact hy.2 c hc
    obtain ⟨y3, -, e3, hmin3⟩ := lpValue_of_nonempty a b M ⟨y, hyGh⟩
    rw [e, e3, WithTop.coe_lt_coe] at hlt
    exact absurd (hlt.trans_le (hmin3 y hyGh)) (lt_irrefl _)

/-- The points lexicographically below a point form a convex set. -/
theorem convex_lex_lt (y : Fin d → ℝ) : Convex ℝ {z : Fin d → ℝ | toLex z < toLex y} := by
  intro z1 h1 z2 h2 s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs'
  · simp only [zero_add] at hst
    simpa [hst] using h2
  rcases ht.eq_or_lt with rfl | ht'
  · simp only [add_zero] at hst
    simpa [hst] using h1
  obtain ⟨i1, a1, b1⟩ := h1
  obtain ⟨i2, a2, b2⟩ := h2
  change ∀ j < i1, z1 j = y j at a1
  change z1 i1 < y i1 at b1
  change ∀ j < i2, z2 j = y j at a2
  change z2 i2 < y i2 at b2
  have le1 : ∀ j ≤ min i1 i2, z1 j ≤ y j := fun j hj => by
    rcases (hj.trans (min_le_left _ _)).lt_or_eq with h | rfl
    · exact (a1 j h).le
    · exact b1.le
  have le2 : ∀ j ≤ min i1 i2, z2 j ≤ y j := fun j hj => by
    rcases (hj.trans (min_le_right _ _)).lt_or_eq with h | rfl
    · exact (a2 j h).le
    · exact b2.le
  have esum : ∀ j, s * y j + t * y j = y j := fun j => by rw [← add_mul, hst, one_mul]
  refine ⟨min i1 i2, fun j hj => ?_, ?_⟩
  · change s * z1 j + t * z2 j = y j
    rw [a1 j (lt_of_lt_of_le hj (min_le_left _ _)), a2 j (lt_of_lt_of_le hj (min_le_right _ _)),
      esum]
  · change s * z1 (min i1 i2) + t * z2 (min i1 i2) < y (min i1 i2)
    have m1 := mul_le_mul_of_nonneg_left (le1 _ le_rfl) hs
    have m2 := mul_le_mul_of_nonneg_left (le2 _ le_rfl) ht
    have := esum (min i1 i2)
    rcases le_total i1 i2 with h | h
    · rw [min_eq_left h] at m1 m2 this ⊢
      have := mul_lt_mul_of_pos_left b1 hs'
      linarith
    · rw [min_eq_right h] at m1 m2 this ⊢
      have := mul_lt_mul_of_pos_left b2 ht'
      linarith

theorem convex_box : Convex ℝ (box d M) := convex_pi fun _ _ => convex_Icc _ _

theorem convex_row (c : Fin k) : Convex ℝ (row a b c) := by
  refine convex_halfSpace_le (𝕜 := ℝ) (f := fun y : Fin d → ℝ => ∑ j, a c j * y j) ?_ (b c)
  refine ⟨fun u v => ?_, fun s u => ?_⟩
  · simp [mul_add, sum_add_distrib]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring

/-- In a feasible program, `d` rows of a set already determine its value. -/
theorem exists_small_rows {B : Finset (Fin k)} (hB : (feas a b M B).Nonempty) :
    ∃ B' ⊆ B, #B' ≤ d ∧ lpValue a b M B' = lpValue a b M B := by
  obtain ⟨y, hy, e, hmin⟩ := lpValue_of_nonempty a b M hB
  set C : Option (Fin k) → Set (Fin d → ℝ) := fun o =>
    match o with
    | none => box d M ∩ {z | toLex z < toLex y}
    | some c => box d M ∩ row a b c with hC
  have hex : ∃ I ⊆ insert none (B.map Function.Embedding.some),
      #I ≤ d + 1 ∧ ¬ (⋂ o ∈ I, C o).Nonempty := by
    by_contra hno
    push Not at hno
    have h := Convex.helly_theorem' (𝕜 := ℝ) (F := C) (s := insert none (B.map Function.Embedding.some))
      (fun o _ => by
        cases o with
        | none => exact (convex_box M).inter (convex_lex_lt y)
        | some c => exact (convex_box M).inter (convex_row a b c))
      (fun I hI hc => hno I hI (by rwa [Module.finrank_fin_fun] at hc))
    obtain ⟨z, hz⟩ := h
    rw [Set.mem_iInter₂] at hz
    have h0 := hz none (mem_insert_self _ _)
    have hzB : z ∈ feas a b M B := by
      rw [mem_feas]
      refine ⟨h0.1, fun c hc => ?_⟩
      exact (hz (some c) (mem_insert_of_mem (mem_map_of_mem _ hc))).2
    exact absurd (lt_of_le_of_lt (hmin z hzB) h0.2) (lt_irrefl _)
  obtain ⟨I, hI, hcard, hemp⟩ := hex
  set B' := B.filter fun c => some c ∈ I with hB'
  have hsome : ∀ o ∈ I, o ≠ none → ∃ c ∈ B', o = some c := by
    intro o ho hne
    rcases mem_insert.1 (hI ho) with rfl | h
    · exact absurd rfl hne
    obtain ⟨c, hc, rfl⟩ := mem_map.1 h
    exact ⟨c, mem_filter.2 ⟨hc, ho⟩, rfl⟩
  have hnone : none ∈ I := by
    by_contra hn
    refine hemp ⟨y, Set.mem_iInter₂.2 fun o ho => ?_⟩
    obtain ⟨c, hc, rfl⟩ := hsome o ho (fun h => hn (h ▸ ho))
    rw [mem_feas] at hy
    exact ⟨hy.1, hy.2 c (mem_filter.1 hc).1⟩
  have hcard' : #B' ≤ d := by
    have h1 : B'.map Function.Embedding.some ⊆ I.erase none := by
      intro o ho
      obtain ⟨c, hc, rfl⟩ := mem_map.1 ho
      exact mem_erase.2 ⟨by simp, (mem_filter.1 hc).2⟩
    have h2 := card_le_card h1
    rw [card_map, card_erase_of_mem hnone] at h2
    omega
  refine ⟨B', filter_subset _ _, hcard', ?_⟩
  rw [e]
  refine lpValue_eq a b M (feas_anti a b M (filter_subset _ _) hy) fun z hz => ?_
  by_contra hlt
  rw [not_le] at hlt
  rw [mem_feas] at hz
  refine hemp ⟨z, Set.mem_iInter₂.2 fun o ho => ?_⟩
  rcases eq_or_ne o none with rfl | hne
  · exact ⟨hz.1, hlt⟩
  · obtain ⟨c, hc, rfl⟩ := hsome o ho hne
    exact ⟨hz.1, hz.2 c hc⟩

/-- **The combinatorial dimension of a feasible linear program is at most `d`**, for the program
whose rows are read from an input. -/
theorem lp_pull_combDim {n : ℕ} (x : Fin n → Fin k)
    (hfeas : (feas a b M (univ.image x)).Nonempty) :
    (pull (lpProblem a b M) x).combDim ≤ d := by
  refine Problem.combDim_le fun B S hB => ?_
  have hBf : (feas a b M (B.image x)).Nonempty :=
    hfeas.mono (feas_anti a b M (image_subset_image (subset_univ _)))
  obtain ⟨C, hsub, hcard, hval⟩ := exists_small_rows a b M hBf
  have hex : ∃ B' ⊆ B, B'.image x = C ∧ #B' ≤ #C := by
    have h : ∀ c : C, ∃ j ∈ B, x j = c.1 := fun c => mem_image.1 (hsub c.2)
    choose g hg using h
    refine ⟨C.attach.image g, fun j hj => ?_, ?_, card_image_le.trans card_attach.le⟩
    · obtain ⟨c, -, rfl⟩ := mem_image.1 hj
      exact (hg c).1
    · ext c
      constructor
      · intro hc
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hc
        obtain ⟨c', -, rfl⟩ := mem_image.1 hj
        rw [(hg c').2]; exact c'.2
      · intro hc
        exact mem_image.2 ⟨g ⟨c, hc⟩, mem_image_of_mem _ (mem_attach _ _), (hg ⟨c, hc⟩).2⟩
  obtain ⟨B', hB'sub, himg, hc'⟩ := hex
  rcases eq_or_ssubset_of_subset hB'sub with rfl | hss
  · exact hc'.trans hcard
  · refine absurd ?_ (hB.2.2 B' hss)
    change lpValue a b M (B'.image x) = lpValue a b M (B.image x)
    rw [himg]; exact hval

end LinProg

end LPType
