import SmallCut.Upper

/-!
# Content of the upper bounds

* The hypotheses of the main theorems can hold together: every finite graph has neighbour lists and answer laws
  meeting `Oracle c` for every `c ≥ 1`; the max-flow min-cut theorem and the certificate theorem of [11] hold on
  two vertices, where they are proved here.
* The conclusions fail for wrong algorithms on the graph with one edge.
-/

open Classical
open scoped ENNReal

namespace SmallCut

open QueryModel QueryModel.Prog

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## An instance of the hypotheses -/

/-- The neighbour lists of `G`. -/
noncomputable def nbrs (G : SimpleGraph V) (v : V) : List V := (Finset.univ.filter (G.Adj v)).toList

theorem nbrs_lists (G : SimpleGraph V) : Lists G (nbrs G) :=
  ⟨fun _ => Finset.nodup_toList _, fun v w => by simp [nbrs]⟩

/-- A marked entry, if there is one. -/
noncomputable def pick (arr : V → List V) (X : Finset (V × ℕ)) (P : V → V → Bool) (ℓ : ℕ) :
    Option (V × ℕ × V) × ℕ :=
  if h : ℓ ≠ 0 ∧ (marked arr X P).Nonempty then
    let p := Classical.choose h.2
    (((arr p.1)[p.2]?).map fun w => (p.1, p.2, w), 1)
  else (none, 0)

/-- Answers without error. -/
noncomputable def ideal (arr : V → List V) : (q : Qr V) → PMF (Rs q)
  | .deg v => PMF.pure (show Rs (.deg v) from (arr v).length)
  | .entry v i => PMF.pure (show Rs (.entry v i) from (arr v)[i]?)
  | .find X P ℓ => PMF.pure (show Rs (.find X P ℓ) from pick arr X P ℓ)
  | .charge t => PMF.pure (show Rs (.charge t) from ())

theorem pick_spec (arr : V → List V) (X : Finset (V × ℕ)) (P : V → V → Bool) (ℓ : ℕ)
    (h : ℓ ≠ 0 ∧ (marked arr X P).Nonempty) :
    ∃ u i w, pick arr X P ℓ = (some (u, i, w), 1) ∧ (u, i) ∈ X ∧ (arr u)[i]? = some w ∧
      P u w = true := by
  unfold pick
  rw [dif_pos h]
  obtain ⟨h1, w, h2, h3⟩ := Finset.mem_filter.1 (Classical.choose_spec h.2)
  refine ⟨(Classical.choose h.2).1, (Classical.choose h.2).2, w, ?_, h1, h2, h3⟩
  dsimp only
  rw [h2]
  rfl

theorem ideal_oracle (arr : V → List V) (c : ℕ) (hc : 1 ≤ c) : Oracle c arr (ideal arr) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun X P ℓ => ?_⟩
  have hpure : ideal arr (.find X P ℓ)
      = PMF.pure (show Rs (.find X P ℓ : Qr V) from pick arr X P ℓ) := rfl
  have hsupp : ∀ r ∈ (ideal arr (.find X P ℓ)).support,
      (show Option (V × ℕ × V) × ℕ from r) = pick arr X P ℓ := by
    intro r hr
    rw [hpure, PMF.support_pure, Set.mem_singleton_iff] at hr
    exact hr
  have hnone : ¬ (ℓ ≠ 0 ∧ (marked arr X P).Nonempty) → pick arr X P ℓ = (none, 0) :=
    fun h => by unfold pick; rw [dif_neg h]
  refine ⟨fun r hr => ?_, fun r hr u i w he => ?_, fun hm => ?_, fun hm => ?_⟩
  · change (show Option (V × ℕ × V) × ℕ from r).2 ≤ _
    rw [hsupp r hr]
    by_cases h : ℓ ≠ 0 ∧ (marked arr X P).Nonempty
    · obtain ⟨u, i, w, e, hX, -⟩ := pick_spec arr X P ℓ h
      rw [e]
      have h1 : 0 < csqrt X.card := by
        unfold csqrt
        rw [Nat.ceil_pos, Real.sqrt_pos, Nat.cast_pos]
        exact Finset.card_pos.2 ⟨_, hX⟩
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) h1.ne') h.1)
    · rw [hnone h]; exact Nat.zero_le _
  · change (show Option (V × ℕ × V) × ℕ from r).1 = _ at he
    rw [hsupp r hr] at he
    by_cases h : ℓ ≠ 0 ∧ (marked arr X P).Nonempty
    · obtain ⟨u', i', w', e, hX, h2, h3⟩ := pick_spec arr X P ℓ h
      rw [e] at he
      cases he
      exact ⟨hX, h2, h3⟩
    · rw [hnone h] at he; cases he
  · change (PMF.pure (pick arr X P ℓ)).toOuterMeasure
      {r : Option (V × ℕ × V) × ℕ | r.1 = none} ≤ _
    by_cases hl : ℓ = 0
    · subst hl
      rw [pow_zero, PMF.toOuterMeasure_pure_apply]
      split_ifs <;> simp
    · obtain ⟨u, i, w, e, -⟩ := pick_spec arr X P ℓ ⟨hl, hm⟩
      rw [PMF.toOuterMeasure_pure_apply, if_neg]
      · exact zero_le
      · change (pick arr X P ℓ).1 ≠ none
        rw [e]; simp
  · have e : ∑' r : Option (V × ℕ × V) × ℕ,
        (PMF.pure (pick arr X P ℓ)) r * (r.2 : ℝ≥0∞) = ((pick arr X P ℓ).2 : ℝ≥0∞) :=
      tsum_pure_mul _ _
    change ∑' r : Option (V × ℕ × V) × ℕ, (PMF.pure (pick arr X P ℓ)) r * (r.2 : ℝ≥0∞) ≤ _
    rw [e]
    by_cases h : ℓ ≠ 0 ∧ (marked arr X P).Nonempty
    · obtain ⟨u, i, w, e', -⟩ := pick_spec arr X P ℓ h
      rw [e', Nat.cast_one, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (1 : ℝ) ≤ Real.sqrt (X.card / (marked arr X P).card) := by
        rw [Real.one_le_sqrt, one_le_div (by exact_mod_cast Finset.card_pos.2 hm)]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hc) h1
    · rw [hnone h]; simp

/-- **The hypotheses on the answers can be met** for every graph. -/
theorem oracle_exists (G : SimpleGraph V) (c : ℕ) (hc : 1 ≤ c) :
    ∃ arr ans, Lists G arr ∧ Oracle c arr ans :=
  ⟨nbrs G, ideal (nbrs G), nbrs_lists G, ideal_oracle _ c hc⟩

/-! ## The graph with one edge -/

/-- A program that answers `a` without a query fails a property that `a` does not have. -/
theorem pure_fails {α : Type} (ans : (q : Qr V) → PMF (Rs q)) (a : α) (good : α × ℕ → Prop)
    (h : ¬ good (a, 0)) (δ : ℝ≥0∞) (hδ : δ < 1) :
    ¬ (eval ans qc (Prog.pure a : Prog (Qr V) Rs α)).toOuterMeasure {x | ¬ good x} ≤ δ := by
  rw [eval, PMF.toOuterMeasure_pure_apply, if_pos (by exact h)]
  exact not_le.2 hδ

theorem inv_lt_one' (a : ℕ) (ha : 1 < a) : (a : ℝ≥0∞)⁻¹ < 1 :=
  ENNReal.inv_lt_one.2 (by exact_mod_cast ha)

theorem four_lt : (4 : ℝ≥0∞)⁻¹ < 1 := by exact_mod_cast inv_lt_one' 4 (by norm_num)

theorem three_lt : (3 : ℝ≥0∞)⁻¹ < 1 := by exact_mod_cast inv_lt_one' 3 (by norm_num)

theorem adj01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by
  rw [SimpleGraph.top_adj]; decide

/-- Theorem 1 and Theorem 4: empty forests are not maximal spanning forests of the edge. -/
theorem empty_not_forests : ¬ Forests (⊤ : SimpleGraph (Fin 2)) (fun _ => ⊥) 1 := by
  intro h
  have := (h.forest 0 (by norm_num)).max 0 1 adj01 (by simp [Un])
  rw [SimpleGraph.reachable_bot] at this
  exact absurd this (by decide)

theorem theorem1_wrong (ans : (q : Qr (Fin 2)) → PMF (Rs q)) :
    ¬ (eval ans qc (Prog.pure (some (1, fun _ => ⊥)) :
        Prog (Qr (Fin 2)) Rs (Option (ℕ × (ℕ → SimpleGraph (Fin 2)))))).toOuterMeasure
      {x | ¬ ∃ out, x.1 = some out ∧ Forests (⊤ : SimpleGraph (Fin 2)) out.2 1 ∧
        Cert ⊤ (Un out.2 1) 1} ≤ 4⁻¹ := by
  refine pure_fails ans _ (fun (x : Option (ℕ × (ℕ → SimpleGraph (Fin 2))) × ℕ) =>
    ∃ out, x.1 = some out ∧ Forests (⊤ : SimpleGraph (Fin 2)) out.2 1 ∧ Cert ⊤ (Un out.2 1) 1) ?_ _ four_lt
  rintro ⟨out, e, h, -⟩
  cases e
  exact empty_not_forests h

theorem theorem4_wrong (ans : (q : Qr (Fin 2)) → PMF (Rs q)) :
    ¬ (eval ans qc (Prog.pure (some (scan0 (Fin 2))) :
        Prog (Qr (Fin 2)) Rs (Option (ScanSt (Fin 2))))).toOuterMeasure
      {x | ¬ ∃ st, x.1 = some st ∧ ScanGood (⊤ : SimpleGraph (Fin 2)) 1 st ∧ Forests ⊤ st.Fs 1 ∧
        Cert ⊤ (Un st.Fs 1) 1} ≤ 3⁻¹ := by
  refine pure_fails ans _ (fun x => ∃ st, x.1 = some st ∧ ScanGood (⊤ : SimpleGraph (Fin 2)) 1 st ∧
    Forests ⊤ st.Fs 1 ∧ Cert ⊤ (Un st.Fs 1) 1) ?_ _ three_lt
  rintro ⟨st, e, -, h, -⟩
  cases e
  exact empty_not_forests h

theorem cut_pos {𝒮 : Finset (Finset (Fin 2))} (h : 𝒮.Nonempty)
    (hS : ∀ S ∈ 𝒮, S.Nonempty ∧ Sᶜ.Nonempty) : cutVal 𝒮 (⊤ : SimpleGraph (Fin 2)) ≠ 0 := by
  obtain ⟨h1, h2⟩ := bestCut_spec h (⊤ : SimpleGraph (Fin 2))
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hS _ h1
  rw [Finset.mem_compl] at hb
  rw [← h2]
  refine (Finset.card_pos.2 ⟨(a, b), mem_cross.2 ⟨ha, hb, ?_⟩⟩).ne'
  change a ≠ b
  intro e
  exact hb (by rw [← e]; exact ha)

theorem lam_edge : lam (⊤ : SimpleGraph (Fin 2)) ≠ 0 := by
  refine cut_pos (lam_cuts (by simp) ⊤).1 fun S hS => by
    convert (Finset.mem_filter.1 hS).2

theorem lamST_edge : lamST 0 1 (⊤ : SimpleGraph (Fin 2)) ≠ 0 := by
  refine cut_pos (lamST_cuts (by decide) ⊤).1 fun S hS => ?_
  obtain ⟨-, h0, h1⟩ := Finset.mem_filter.1 hS
  exact ⟨⟨0, h0⟩, 1, Finset.mem_compl.2 h1⟩

theorem theorem2_wrong (ans : (q : Qr (Fin 2)) → PMF (Rs q)) (c : ℕ) :
    ¬ (eval ans qc (Prog.pure (some (0, ∅)) :
        Prog (Qr (Fin 2)) Rs (Option (ℕ × Finset (Fin 2))))).toOuterMeasure
      {x | ¬ ∃ S, x.1 = some (lam (⊤ : SimpleGraph (Fin 2)), S) ∧ S ∈ cutsAll (Fin 2) ∧
        cutSize ⊤ S = lam (⊤ : SimpleGraph (Fin 2)) ∧
        (x.2 : ℝ) ≤ certB c (Fintype.card (Fin 2)) (lam (⊤ : SimpleGraph (Fin 2)) + 1)} ≤ 4⁻¹ := by
  refine pure_fails ans _ (fun x => ∃ S, x.1 = some (lam (⊤ : SimpleGraph (Fin 2)), S) ∧
    S ∈ cutsAll (Fin 2) ∧ cutSize ⊤ S = lam (⊤ : SimpleGraph (Fin 2)) ∧
    (x.2 : ℝ) ≤ certB c (Fintype.card (Fin 2)) (lam (⊤ : SimpleGraph (Fin 2)) + 1)) ?_ _ four_lt
  rintro ⟨S, e, -⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  exact lam_edge e.1.symm

theorem st_wrong (ans : (q : Qr (Fin 2)) → PMF (Rs q)) (B : ℝ) (δ : ℝ≥0∞) (hδ : δ < 1) :
    ¬ (eval ans qc (Prog.pure (some (0, ∅, 0)) :
        Prog (Qr (Fin 2)) Rs (Option (ℕ × Finset (Fin 2) × (Fin 2 → Fin 2 → ℤ))))).toOuterMeasure
      {x | ¬ ∃ out, x.1 = some out ∧ STGood (⊤ : SimpleGraph (Fin 2)) 0 1 out ∧ (x.2 : ℝ) ≤ B} ≤ δ := by
  refine pure_fails ans _ (fun x => ∃ out, x.1 = some out ∧
    STGood (⊤ : SimpleGraph (Fin 2)) 0 1 out ∧ (x.2 : ℝ) ≤ B) ?_ _ hδ
  rintro ⟨out, e, h, -⟩
  cases e
  exact lamST_edge h.1.symm

/-- The max-flow min-cut theorem holds on two vertices. -/
theorem maxFlowMinCut_two : MaxFlowMinCut (Fin 2) := by
  intro G s t hst
  have htwo : ∀ x : Fin 2, x = s ∨ x = t := by
    intro x; revert hst; revert x s t; decide
  obtain ⟨b1, b2⟩ := bestCut_spec (lamST_cuts hst G).1 G
  have hle : lamST s t G ≤ cutSize G {s} :=
    cutVal_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, by simp [hst.symm]⟩) G
  have hsum : ∀ g : Fin 2 → ℤ, ∑ u, g u = g s + g t := by
    intro g
    have : (Finset.univ : Finset (Fin 2)) = {s, t} := by
      ext x; simpa using htwo x
    rw [this, Finset.sum_pair hst]
  have hcross : cross G.Adj {s} = if G.Adj s t then {(s, t)} else ∅ := by
    ext ⟨a, b⟩
    rw [mem_cross]
    split_ifs with h
    · simp only [Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hb, -⟩
        exact ⟨rfl, (htwo b).resolve_left hb⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, hst.symm, h⟩
    · simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hb, hab⟩
      rw [(htwo b).resolve_left hb] at hab
      exact h hab
  by_cases h : G.Adj s t
  · have hval : lamST s t G = 1 := by
      have h1 : cutSize G {s} = 1 := by unfold cutSize; rw [hcross, if_pos h]; rfl
      have h2 := (Finset.mem_filter.1 b1).2
      have h3 : 0 < cutSize G (bestCut (cutsST s t) G) :=
        Finset.card_pos.2 ⟨(s, t), mem_cross.2 ⟨h2.1, h2.2, h⟩⟩
      unfold lamST at hle ⊢; omega
    refine ⟨fun a b => if a = s ∧ b = t then 1 else if a = t ∧ b = s then -1 else 0,
      ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro u v
      rcases htwo u with rfl | rfl <;> rcases htwo v with rfl | rfl <;> simp [hst, hst.symm]
    · intro u v
      split_ifs <;> simp
    · intro u v huv
      split_ifs with h1 h2
      · exact absurd (h1.1 ▸ h1.2 ▸ h) huv
      · exact absurd (h2.1 ▸ h2.2 ▸ h.symm) huv
      · rfl
    · intro v h1 h2
      exact absurd (htwo v) (by simp [h1, h2])
    · rw [hval]
      unfold flowValue
      rw [hsum]; simp [hst]
  · have hval : lamST s t G = 0 := by
      have h1 : cutSize G {s} = 0 := by unfold cutSize; rw [hcross, if_neg h]; rfl
      omega
    exact ⟨0, ⟨by simp, by simp, by simp, by simp⟩, by rw [hval]; simp [flowValue]⟩

/-! ## Scan-first forests and vertex connectivity on two vertices -/

theorem kappa_bot : kappa (⊥ : SimpleGraph (Fin 2)) = 0 := by
  refine Nat.le_zero.1 (Nat.sInf_le ⟨∅, rfl, Or.inl ⟨⟨0, by simp⟩, ⟨1, by simp⟩, fun h => ?_⟩⟩)
  have e : (⊥ : SimpleGraph (Fin 2)).comap (Subtype.val : {v // v ∉ (∅ : Finset (Fin 2))} → Fin 2) = ⊥ := by
    ext; simp
  rw [e, SimpleGraph.reachable_bot] at h
  exact absurd (congrArg Subtype.val h) (by decide)

theorem kappa_edge : kappa (⊤ : SimpleGraph (Fin 2)) ≠ 0 := by
  intro h
  have hne : {k | ∃ X : Finset (Fin 2), X.card = k ∧ Sep (⊤ : SimpleGraph (Fin 2)) X}.Nonempty :=
    ⟨_, _, rfl, sep_univ _⟩
  obtain ⟨X, hX, hs⟩ := Nat.sInf_mem hne
  change X.card = kappa (⊤ : SimpleGraph (Fin 2)) at hX
  rw [h, Finset.card_eq_zero] at hX
  subst hX
  rcases hs with ⟨a, b, hab⟩ | h1
  · apply hab
    by_cases e : a = b
    · rw [e]
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.comap_adj, SimpleGraph.top_adj]
      exact fun x => e (Subtype.ext x)
  · simp at h1

theorem graph_two (G : SimpleGraph (Fin 2)) : G = ⊥ ∨ G = ⊤ := by
  by_cases h : G.Adj 0 1
  · right
    ext a b
    rw [SimpleGraph.top_adj]
    refine ⟨fun x => x.ne, fun hab => ?_⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact h | exact h.symm
  · left
    ext a b
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hab
    fin_cases a <;> fin_cases b <;> first | exact hab.ne rfl | exact h hab | exact h hab.symm

/-- The certificate theorem of [11] holds on two vertices. -/
theorem ckt_two : CKT (Fin 2) := by
  intro G F k hF hk
  have hlt := kappa_lt G
  rw [Fintype.card_fin] at hlt
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact Nat.zero_le _
  have hk1 : k = 1 := by omega
  subst hk1
  rcases graph_two G with rfl | rfl
  · rw [kappa_bot] at hk; omega
  have h0 := hF 0 (by norm_num)
  have e0 : (⊤ : SimpleGraph (Fin 2)) \ Un F 0 = ⊤ := by simp [Un]
  rw [e0] at h0
  obtain ⟨pos, hinj, -, hadj⟩ := h0
  have h01 : (F 0).Adj 0 1 := by
    refine (hadj 0 1).2 ⟨adj01, ?_⟩
    have key : ∀ a b : Fin 2, a ≠ b → ∀ u, (⊤ : SimpleGraph (Fin 2)).Adj u b → ¬ pos u < pos a := by
      intro a b hab u hu
      have : u = a := by
        have h2 := hu.ne
        revert hab h2; revert a b u; decide
      rw [this]; omega
    have hne : pos 0 ≠ pos 1 := fun e => absurd (hinj e) (by decide)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨h, key 0 1 (by decide)⟩
    · exact Or.inr ⟨h, key 1 0 (by decide)⟩
  have hF0 : F 0 = ⊤ := by
    rcases graph_two (F 0) with h | h
    · rw [h] at h01; exact h01.elim
    · exact h
  have : Un F 1 = ⊤ := by simp [Un, hF0]
  rwa [this]

theorem lemma5_wrong : ¬ ScanFirst (⊤ : SimpleGraph (Fin 2)) ⊥ := by
  rintro ⟨pos, hinj, -, hadj⟩
  have key : ∀ a b : Fin 2, a ≠ b → ∀ u, (⊤ : SimpleGraph (Fin 2)).Adj u b → ¬ pos u < pos a := by
    intro a b hab u hu
    have : u = a := by
      have h2 := hu.ne
      revert hab h2; revert a b u; decide
    rw [this]; omega
  have hne : pos 0 ≠ pos 1 := fun e => absurd (hinj e) (by decide)
  refine (hadj 0 1).2 ⟨adj01, ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨h, key 0 1 (by decide)⟩
  · exact Or.inr ⟨h, key 1 0 (by decide)⟩

theorem cor6_decide_wrong (ans : (q : Qr (Fin 2)) → PMF (Rs q)) :
    ¬ (eval ans qc (Prog.pure (some false) : Prog (Qr (Fin 2)) Rs (Option Bool))).toOuterMeasure
      {x | x.1 ≠ some (decide (1 ≤ kappa (⊤ : SimpleGraph (Fin 2))))} ≤ 3⁻¹ := by
  refine pure_fails ans _ (fun x => x.1 = some (decide (1 ≤ kappa (⊤ : SimpleGraph (Fin 2))))) ?_ _
    three_lt
  have : 1 ≤ kappa (⊤ : SimpleGraph (Fin 2)) := Nat.pos_of_ne_zero kappa_edge
  simp [this]

theorem cor6_value_wrong (ans : (q : Qr (Fin 2)) → PMF (Rs q)) (B : ℝ) :
    ¬ (eval ans qc (Prog.pure (some 0) : Prog (Qr (Fin 2)) Rs (Option ℕ))).toOuterMeasure
      {x | ¬ (x.1 = some (kappa (⊤ : SimpleGraph (Fin 2))) ∧ (x.2 : ℝ) ≤ B)} ≤ 3⁻¹ := by
  refine pure_fails ans _ (fun x => x.1 = some (kappa (⊤ : SimpleGraph (Fin 2))) ∧ (x.2 : ℝ) ≤ B) ?_ _
    three_lt
  rintro ⟨e, -⟩
  exact kappa_edge (Option.some.inj e).symm

theorem kconn_wrong (ans : (q : Qr (Fin 2)) → PMF (Rs q)) :
    ¬ (eval ans qc (Prog.pure (some false) : Prog (Qr (Fin 2)) Rs (Option Bool))).toOuterMeasure
      {x | x.1 ≠ some (decide (1 ≤ lam (⊤ : SimpleGraph (Fin 2))))} ≤ 4⁻¹ := by
  refine pure_fails ans _ (fun x => x.1 = some (decide (1 ≤ lam (⊤ : SimpleGraph (Fin 2))))) ?_ _
    four_lt
  have : 1 ≤ lam (⊤ : SimpleGraph (Fin 2)) := Nat.pos_of_ne_zero lam_edge
  simp [this]

end SmallCut
