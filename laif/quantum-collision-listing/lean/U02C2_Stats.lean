import U02C2_Count

/-!
# Collision statistics of a uniform function

For a uniform function `f : Fin N → Fin M` the numbers of colliding pairs `Z`, of triples with a common value
`T3`, and of pairs and triples of colliding pairs, with exact first and second moments.
-/

namespace U02C2

open Finset

section
variable {N M : ℕ} [NeZero M]

/-- `f` is constant on `e`. -/
def coll (f : Fin N → Fin M) (e : Finset (Fin N)) : Prop := ∀ x ∈ e, ∀ y ∈ e, f x = f y

open Classical in
/-- Number of colliding pairs. -/
noncomputable def Z (f : Fin N → Fin M) : ℕ :=
  (((univ : Finset (Fin N)).powersetCard 2).filter (coll f)).card

open Classical in
/-- Number of triples of points with a common value. -/
noncomputable def T3 (f : Fin N → Fin M) : ℕ :=
  (((univ : Finset (Fin N)).powersetCard 3).filter (coll f)).card

open Classical in
/-- Number of unordered pairs of distinct colliding pairs. -/
noncomputable def D2 (f : Fin N → Fin M) : ℕ :=
  (@Finset.filter _ (fun σ => ∀ e ∈ σ, coll f e) (Classical.decPred _)
    (((univ : Finset (Fin N)).powersetCard 2).powersetCard 2)).card

open Classical in
/-- Number of unordered triples of pairwise disjoint colliding pairs. -/
noncomputable def D3 (f : Fin N → Fin M) : ℕ :=
  (@Finset.filter _ (fun σ => (∀ e ∈ σ, coll f e) ∧ ∀ e ∈ σ, ∀ e' ∈ σ, e ≠ e' → Disjoint e e')
    (Classical.decPred _) (((univ : Finset (Fin N)).powersetCard 2).powersetCard 3)).card

theorem coll_pair (a b : Fin N) (f : Fin N → Fin M) : coll f {a, b} ↔ f a = f b := by
  constructor
  · intro h; exact h a (by simp) b (by simp)
  · intro h x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | rfl | exact h | exact h.symm

theorem coll_triple (a b c : Fin N) (f : Fin N → Fin M) :
    coll f {a, b, c} ↔ f b = f a ∧ f c = f a := by
  constructor
  · intro h; exact ⟨h b (by simp) a (by simp), h c (by simp) a (by simp)⟩
  · rintro ⟨h1, h2⟩ x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp [h1, h2]

theorem Pr_coll2 (e : Finset (Fin N)) (he : e.card = 2) :
    Pr (fun f : Fin N → Fin M => coll f e) = 1 / (M:ℝ) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he
  exact (Pr_congr (fun f => coll_pair a b f)).trans (Pr_pair a b hab)

theorem Pr_coll3 (t : Finset (Fin N)) (ht : t.card = 3) :
    Pr (fun f : Fin N → Fin M => coll f t) = 1 / (M:ℝ)^2 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht
  exact (Pr_congr (fun f => coll_triple a b c f)).trans (Pr_star a b c hab hac hbc)

theorem Pr_coll22 (e e' : Finset (Fin N)) (he : e.card = 2) (he' : e'.card = 2) (hne : e ≠ e') :
    Pr (fun f : Fin N → Fin M => coll f e ∧ coll f e') = 1 / (M:ℝ)^2 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.1 he'
  have hne' : ¬ (a = c ∧ b = d) := fun ⟨h1, h2⟩ => hne (by rw [h1, h2])
  have hne'' : ¬ (a = d ∧ b = c) := fun ⟨h1, h2⟩ => hne (by rw [h1, h2, Finset.pair_comm])
  refine (Pr_congr (B := fun f : Fin N → Fin M => f a = f b ∧ f c = f d) fun f => by
    rw [coll_pair, coll_pair]).trans ?_
  by_cases h1 : a = c
  · subst h1
    have hbd : b ≠ d := fun h => hne' ⟨rfl, h⟩
    refine (Pr_congr (B := fun f : Fin N → Fin M => f b = f a ∧ f d = f a) fun f => ?_).trans
      (Pr_star a b d hab hcd hbd)
    constructor <;> rintro ⟨h, h'⟩ <;>
      first | exact ⟨h.symm, h'.symm⟩ | exact ⟨h.symm, h'⟩ | exact ⟨h, h'⟩ | exact ⟨h, h'.symm⟩
  by_cases h2 : a = d
  · subst h2
    have hbc : b ≠ c := fun h => hne'' ⟨rfl, h⟩
    refine (Pr_congr (B := fun f : Fin N → Fin M => f b = f a ∧ f c = f a) fun f => ?_).trans
      (Pr_star a b c hab (Ne.symm hcd) hbc)
    constructor <;> rintro ⟨h, h'⟩ <;>
      first | exact ⟨h.symm, h'.symm⟩ | exact ⟨h.symm, h'⟩ | exact ⟨h, h'⟩ | exact ⟨h, h'.symm⟩
  by_cases h3 : b = c
  · subst h3
    have had : a ≠ d := fun h => hne'' ⟨h, rfl⟩
    refine (Pr_congr (B := fun f : Fin N → Fin M => f a = f b ∧ f d = f b) fun f => ?_).trans
      (Pr_star b a d (Ne.symm hab) hcd had)
    constructor <;> rintro ⟨h, h'⟩ <;>
      first | exact ⟨h.symm, h'.symm⟩ | exact ⟨h.symm, h'⟩ | exact ⟨h, h'⟩ | exact ⟨h, h'.symm⟩
  by_cases h4 : b = d
  · subst h4
    have hac : a ≠ c := h1
    refine (Pr_congr (B := fun f : Fin N → Fin M => f a = f b ∧ f c = f b) fun f => ?_).trans
      (Pr_star b a c (Ne.symm hab) (Ne.symm hcd) hac)
    constructor <;> rintro ⟨h, h'⟩ <;>
      first | exact ⟨h.symm, h'.symm⟩ | exact ⟨h.symm, h'⟩ | exact ⟨h, h'⟩ | exact ⟨h, h'.symm⟩
  exact Pr_disj a b c d hab h1 h2 h3 h4 hcd


theorem ne_of_disj {x y : Fin N} {s t : Finset (Fin N)} (h : Disjoint s t) (hx : x ∈ s) (hy : y ∈ t) :
    x ≠ y := fun e => Finset.disjoint_left.1 h hx (e ▸ hy)

theorem Pr_coll222 (e1 e2 e3 : Finset (Fin N)) (h1 : e1.card = 2) (h2 : e2.card = 2)
    (h3 : e3.card = 2) (d12 : Disjoint e1 e2) (d13 : Disjoint e1 e3) (d23 : Disjoint e2 e3) :
    Pr (fun f : Fin N → Fin M => coll f e1 ∧ coll f e2 ∧ coll f e3) = 1 / (M:ℝ)^3 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h1
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.1 h2
  obtain ⟨e, g, heg, rfl⟩ := Finset.card_eq_two.1 h3
  refine (Pr_congr (B := fun f : Fin N → Fin M => f a = f b ∧ f c = f d ∧ f e = f g) fun f => by
    rw [coll_pair, coll_pair, coll_pair]).trans ?_
  exact Pr_disj3 a b c d e g hab
    (ne_of_disj d12 (by simp) (by simp)) (ne_of_disj d12 (by simp) (by simp))
    (ne_of_disj d13 (by simp) (by simp)) (ne_of_disj d13 (by simp) (by simp))
    (ne_of_disj d12 (by simp) (by simp)) (ne_of_disj d12 (by simp) (by simp))
    (ne_of_disj d13 (by simp) (by simp)) (ne_of_disj d13 (by simp) (by simp)) hcd
    (ne_of_disj d23 (by simp) (by simp)) (ne_of_disj d23 (by simp) (by simp))
    (ne_of_disj d23 (by simp) (by simp)) (ne_of_disj d23 (by simp) (by simp)) heg

open Classical in
theorem E_card_filter {ι Ω : Type*} [Fintype Ω] [Nonempty Ω] (s : Finset ι) (p : ι → Ω → Prop) :
    E (fun ω => (((s.filter (fun i => p i ω)).card : ℕ) : ℝ)) = ∑ i ∈ s, Pr (p i) := by
  unfold Pr
  rw [← E_sum]
  congr 1; funext ω
  rw [Finset.card_filter]; push_cast; rfl

theorem card_pairs : (((univ : Finset (Fin N)).powersetCard 2).card) = N.choose 2 := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem E_Z : E (fun f : Fin N → Fin M => (Z f : ℝ)) = (N.choose 2 : ℝ) / M := by
  unfold Z
  rw [E_card_filter]
  rw [Finset.sum_congr rfl (fun e he => Pr_coll2 e (Finset.mem_powersetCard.1 he).2)]
  rw [Finset.sum_const, card_pairs, nsmul_eq_mul]
  ring

theorem E_T3 : E (fun f : Fin N → Fin M => (T3 f : ℝ)) = (N.choose 3 : ℝ) / (M:ℝ)^2 := by
  unfold T3
  rw [E_card_filter]
  rw [Finset.sum_congr rfl (fun e he => Pr_coll3 e (Finset.mem_powersetCard.1 he).2)]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring


open Classical in
theorem Z_eq_sum (f : Fin N → Fin M) :
    (Z f : ℝ) = ∑ e ∈ (univ : Finset (Fin N)).powersetCard 2, (if coll f e then (1:ℝ) else 0) := by
  classical
  unfold Z
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  congr

theorem E_ite {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Ω → Prop) [DecidablePred A] :
    E (fun ω => if A ω then (1:ℝ) else 0) = Pr A := by
  unfold Pr
  congr 1; funext ω
  by_cases h : A ω <;> simp [h]

theorem E_Z_sq : E (fun f : Fin N → Fin M => (Z f : ℝ)^2) ≤
    (N.choose 2 : ℝ) / M + ((N.choose 2 : ℝ) / M)^2 := by
  classical
  set P := (univ : Finset (Fin N)).powersetCard 2 with hP
  have hC : (P.card : ℝ) = N.choose 2 := by rw [hP, card_pairs]
  have hMpos : (0:ℝ) < M := card_fin_pos
  have h1 : E (fun f : Fin N → Fin M => (Z f : ℝ)^2) =
      ∑ e ∈ P, ∑ e' ∈ P, Pr (fun f : Fin N → Fin M => coll f e ∧ coll f e') := by
    have : (fun f : Fin N → Fin M => (Z f : ℝ)^2) = fun f => ∑ e ∈ P, ∑ e' ∈ P,
        (if coll f e ∧ coll f e' then (1:ℝ) else 0) := by
      funext f
      rw [sq, Z_eq_sum f, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
      by_cases h : coll f e <;> by_cases h' : coll f e' <;> simp [h, h']
    rw [this, E_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [E_sum]
    exact Finset.sum_congr rfl fun e' _ => E_ite _
  have h2 : ∀ e ∈ P, ∀ e' ∈ P, Pr (fun f : Fin N → Fin M => coll f e ∧ coll f e') ≤
      (if e = e' then 1 / (M:ℝ) else 0) + 1 / (M:ℝ)^2 := by
    intro e he e' he'
    have c1 := (Finset.mem_powersetCard.1 he).2
    have c2 := (Finset.mem_powersetCard.1 he').2
    by_cases h : e = e'
    · subst h
      rw [Pr_congr (B := fun f : Fin N → Fin M => coll f e) (fun f => and_self_iff), Pr_coll2 e c1]
      simp only [if_true]; have : (0:ℝ) ≤ 1 / (M:ℝ)^2 := by positivity
      linarith
    · rw [Pr_coll22 e e' c1 c2 h, if_neg h, zero_add]
  rw [h1]
  refine (Finset.sum_le_sum fun e he => Finset.sum_le_sum fun e' he' => h2 e he e' he').trans ?_
  have h3 : ∀ e ∈ P, ∑ e' ∈ P, ((if e = e' then 1 / (M:ℝ) else 0) + 1 / (M:ℝ)^2) =
      1 / (M:ℝ) + (P.card : ℝ) / (M:ℝ)^2 := by
    intro e he
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos he, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, hC]
  field_simp
  ring_nf
  exact le_refl _


theorem Pr_false {Ω : Type*} [Fintype Ω] [Nonempty Ω] : Pr (fun _ : Ω => False) = 0 := by
  have := E_const (Ω := Ω) 0
  simpa [Pr] using this

theorem E_D2 : E (fun f : Fin N → Fin M => (D2 f : ℝ)) =
    (((N.choose 2).choose 2 : ℕ) : ℝ) / (M:ℝ)^2 := by
  classical
  unfold D2
  rw [E_card_filter]
  have h : ∀ σ ∈ ((univ : Finset (Fin N)).powersetCard 2).powersetCard 2,
      Pr (fun f : Fin N → Fin M => ∀ e ∈ σ, coll f e) = 1 / (M:ℝ)^2 := by
    intro σ hσ
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.1 hσ
    obtain ⟨e, e', hne, rfl⟩ := Finset.card_eq_two.1 hc
    have he := (Finset.mem_powersetCard.1 (hsub (by simp : e ∈ ({e, e'} : Finset _)))).2
    have he' := (Finset.mem_powersetCard.1 (hsub (by simp : e' ∈ ({e, e'} : Finset _)))).2
    rw [Pr_congr (B := fun f : Fin N → Fin M => coll f e ∧ coll f e') (fun f => by simp)]
    exact Pr_coll22 e e' he he' hne
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_powersetCard, card_pairs, nsmul_eq_mul]
  ring

theorem E_D3_le : E (fun f : Fin N → Fin M => (D3 f : ℝ)) ≤
    (((N.choose 2).choose 3 : ℕ) : ℝ) / (M:ℝ)^3 := by
  classical
  unfold D3
  rw [E_card_filter]
  have h : ∀ σ ∈ ((univ : Finset (Fin N)).powersetCard 2).powersetCard 3,
      Pr (fun f : Fin N → Fin M => (∀ e ∈ σ, coll f e) ∧
        ∀ e ∈ σ, ∀ e' ∈ σ, e ≠ e' → Disjoint e e') ≤ 1 / (M:ℝ)^3 := by
    intro σ hσ
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.1 hσ
    obtain ⟨e1, e2, e3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.1 hc
    have c1 := (Finset.mem_powersetCard.1 (hsub (by simp : e1 ∈ ({e1, e2, e3} : Finset _)))).2
    have c2 := (Finset.mem_powersetCard.1 (hsub (by simp : e2 ∈ ({e1, e2, e3} : Finset _)))).2
    have c3 := (Finset.mem_powersetCard.1 (hsub (by simp : e3 ∈ ({e1, e2, e3} : Finset _)))).2
    by_cases hPD : ∀ e ∈ ({e1, e2, e3} : Finset (Finset (Fin N))), ∀ e' ∈ ({e1, e2, e3} : Finset (Finset (Fin N))),
        e ≠ e' → Disjoint e e'
    · have d12 := hPD e1 (by simp) e2 (by simp) h12
      have d13 := hPD e1 (by simp) e3 (by simp) h13
      have d23 := hPD e2 (by simp) e3 (by simp) h23
      rw [Pr_congr (B := fun f : Fin N → Fin M => coll f e1 ∧ coll f e2 ∧ coll f e3)
        (fun f => (and_iff_left hPD).trans (by simp)), Pr_coll222 e1 e2 e3 c1 c2 c3 d12 d13 d23]
    · rw [Pr_congr (B := fun _ : Fin N → Fin M => False) (fun f => ⟨fun h => absurd h.2 hPD, fun h => h.elim⟩), Pr_false]
      positivity
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, card_pairs, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-! ### Deterministic facts -/

theorem coll_mono {f : Fin N → Fin M} {s t : Finset (Fin N)} (h : s ⊆ t) (ht : coll f t) : coll f s :=
  fun x hx y hy => ht x (h hx) y (h hy)

theorem coll_union {f : Fin N → Fin M} {e e' : Finset (Fin N)} (h : (e ∩ e').Nonempty)
    (he : coll f e) (he' : coll f e') : coll f (e ∪ e') := by
  obtain ⟨z, hz⟩ := h
  rw [Finset.mem_inter] at hz
  have key : ∀ x ∈ e ∪ e', f x = f z := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact he x hx z hz.1
    · exact he' x hx z hz.2
  intro x hx y hy
  exact (key x hx).trans (key y hy).symm

theorem disjoint_of_T3 {f : Fin N → Fin M} (hT : T3 f = 0) {e e' : Finset (Fin N)}
    (he : coll f e) (he' : coll f e') (c : e.card = 2) (c' : e'.card = 2) (hne : e ≠ e') :
    Disjoint e e' := by
  classical
  by_contra hd
  have hint := Finset.not_disjoint_iff_nonempty_inter.1 hd
  have hu := coll_union hint he he'
  have h3 : 3 ≤ (e ∪ e').card := by
    by_contra hlt
    have hle : (e ∪ e').card ≤ e.card := by omega
    have h1 : e = e ∪ e' := Finset.eq_of_subset_of_card_le Finset.subset_union_left hle
    have hle' : (e ∪ e').card ≤ e'.card := by omega
    have h2 : e' = e ∪ e' := Finset.eq_of_subset_of_card_le Finset.subset_union_right hle'
    exact hne (h1.trans h2.symm)
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h3
  have hmem : t ∈ ((univ : Finset (Fin N)).powersetCard 3).filter (coll f) := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, htc⟩, coll_mono hts hu⟩
  have : 0 < T3 f := Finset.card_pos.2 ⟨t, hmem⟩
  omega

theorem mem_filter_classical {ι : Type*} {s : Finset ι} {p : ι → Prop} {a : ι} :
    a ∈ @Finset.filter _ p (Classical.decPred _) s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter _ p (Classical.decPred _) s a

theorem D2_pos {f : Fin N → Fin M} (h : 2 ≤ Z f) : 1 ≤ D2 f := by
  classical
  unfold Z at h
  obtain ⟨σ, hσ, hc⟩ := Finset.exists_subset_card_eq h
  unfold D2
  refine Finset.card_pos.2 ⟨σ, ?_⟩
  rw [mem_filter_classical]
  exact ⟨Finset.mem_powersetCard.2 ⟨fun e he => (Finset.mem_filter.1 (hσ he)).1, hc⟩,
    fun e he => (Finset.mem_filter.1 (hσ he)).2⟩

theorem D3_pos {f : Fin N → Fin M} (hT : T3 f = 0) (h : 3 ≤ Z f) : 1 ≤ D3 f := by
  classical
  unfold Z at h
  obtain ⟨σ, hσ, hc⟩ := Finset.exists_subset_card_eq h
  unfold D3
  refine Finset.card_pos.2 ⟨σ, ?_⟩
  rw [mem_filter_classical]
  refine ⟨Finset.mem_powersetCard.2 ⟨fun e he => (Finset.mem_filter.1 (hσ he)).1, hc⟩,
    fun e he => (Finset.mem_filter.1 (hσ he)).2, ?_⟩
  intro e he e' he' hne
  exact disjoint_of_T3 hT (Finset.mem_filter.1 (hσ he)).2 (Finset.mem_filter.1 (hσ he')).2
    (Finset.mem_powersetCard.1 (Finset.mem_filter.1 (hσ he)).1).2
    (Finset.mem_powersetCard.1 (Finset.mem_filter.1 (hσ he')).1).2 hne

end

end U02C2
