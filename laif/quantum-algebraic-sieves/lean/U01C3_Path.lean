import Mathlib
import U01C3_Cancel

open Finset

namespace U01C3

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Two injective walks with the same starting vertex and the same edge set coincide. -/
theorem path_eq_of_edges {w w' : Fin k → V} (hw : Function.Injective w)
    (hw' : Function.Injective w') (h0 : ∀ i : Fin k, i.val = 0 → w i = w' i)
    (hE : ∀ i ∈ Steps k, ∃ j ∈ Steps k, edge w' j = edge w i) : w = w' := by
  funext i
  induction' hi : i.val using Nat.strong_induction_on with n ih generalizing i
  rcases Nat.eq_zero_or_pos n with h | h
  · exact h0 i (by omega)
  · have hm : n - 1 + 1 < k := by have := i.2; omega
    set m : Fin k := ⟨n - 1, by omega⟩ with hmdef
    have hms : m ∈ Steps k := by simp [Steps, hm, m]
    have hnx : nx m = i := by rw [nx_val hm]; ext; simp [m]; omega
    have ihm : w m = w' m := ih (n - 1) (by omega) m rfl
    obtain ⟨j, hj, hje⟩ := hE m hms
    have hjn := steps_iff.1 hj
    simp only [edge, hnx] at hje
    rw [nx_val hjn] at hje
    have hje' : s(w' j, w' ⟨j.val + 1, hjn⟩) = s(w' m, w i) := by rw [hje, ihm]
    have hmem : w' m ∈ s(w' j, w' ⟨j.val + 1, hjn⟩) := by
      rw [hje']; exact Sym2.mem_mk_left _ _
    have hmi : (⟨m.val + 1, hm⟩ : Fin k) = i := Fin.ext (by simp [m]; omega)
    rcases Sym2.mem_iff.1 hmem with h1 | h1
    · have hjm : j = m := hw' h1.symm
      subst hjm
      have := Sym2.congr_right.1 hje'
      rw [hmi] at this
      exact this.symm
    · have hjm : (⟨j.val + 1, hjn⟩ : Fin k) = m := hw' h1.symm
      rw [hjm, Sym2.eq_swap (a := w' j)] at hje'
      have e3 := Sym2.congr_right.1 hje'
      have hjv : j.val + 1 = n - 1 := by have := congrArg Fin.val hjm; simpa [m] using this
      have hjl : w' j = w j := (ih j.val (by omega) j rfl).symm
      have : w j = w i := by rw [← hjl]; exact e3
      have := congrArg Fin.val (hw this)
      omega


theorem mu_inl (V1 : Finset V) (w : Fin k → V) (f g : Fin k → ℕ) (e : Sym2 V) :
    mu V1 w f g (Sum.inl e) = ((Steps k).filter (fun i => edge w i = e)).card := by
  simp [mu, Finsupp.single_apply, Finsupp.finsetSum_apply]

theorem mu_y (V1 : Finset V) (w : Fin k → V) (f g : Fin k → ℕ) (v : V) (j : ℕ) :
    mu V1 w f g (Sum.inr (Sum.inl (v, j))) =
      ((Aset V1 w).filter (fun i => w i = v ∧ f i = j)).card := by
  simp [mu, Finsupp.single_apply, Finsupp.finsetSum_apply]

theorem mu_z (V1 : Finset V) (w : Fin k → V) (f g : Fin k → ℕ) (e : Sym2 V) (j : ℕ) :
    mu V1 w f g (Sum.inr (Sum.inr (e, j))) =
      ((Bset V1 w).filter (fun i => edge w i = e ∧ g i = j)).card := by
  simp [mu, Finsupp.single_apply, Finsupp.finsetSum_apply]


theorem edge_inj_path {w : Fin k → V} (hw : Function.Injective w) {i i' : Fin k}
    (hi : i ∈ Steps k) (hi' : i' ∈ Steps k) (h : edge w i = edge w i') : i = i' := by
  have a1 := steps_iff.1 hi
  have a2 := steps_iff.1 hi'
  simp only [edge, nx_val a1, nx_val a2] at h
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hw h1
  · have e1 := congrArg Fin.val (hw h1)
    have e2 := congrArg Fin.val (hw h2)
    simp at e1 e2
    omega

theorem path_term_unique {G : SimpleGraph V} {s : V} {V1 : Finset V} {k1 l2 : ℕ}
    {t t' : Tm V k} (ht : Valid G s V1 k k1 l2 t) (ht' : Valid G s V1 k k1 l2 t')
    (hi : Function.Injective t.1) (hi' : Function.Injective t'.1)
    (h : mu V1 t.1 t.2.1 t.2.2 = mu V1 t'.1 t'.2.1 t'.2.2) : t = t' := by
  have kx : ∀ e, ((Steps k).filter (fun i => edge t.1 i = e)).card
      = ((Steps k).filter (fun i => edge t'.1 i = e)).card := by
    intro e
    rw [← mu_inl V1 t.1 t.2.1 t.2.2 e, ← mu_inl V1 t'.1 t'.2.1 t'.2.2 e, h]
  have hw : t.1 = t'.1 := by
    apply path_eq_of_edges hi hi'
    · intro i hi0; rw [ht.1.1 i hi0, ht'.1.1 i hi0]
    · intro i hiS
      have hpos : 0 < ((Steps k).filter (fun j => edge t.1 j = edge t.1 i)).card :=
        Finset.card_pos.2 ⟨i, by simp [hiS]⟩
      rw [kx] at hpos
      obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
      simp only [mem_filter] at hj
      exact ⟨j, hj.1, hj.2⟩
  have hA : Aset V1 t.1 = Aset V1 t'.1 := by rw [hw]
  have hB : Bset V1 t.1 = Bset V1 t'.1 := by rw [hw]
  have hf : t.2.1 = t'.2.1 := by
    funext i
    by_cases hiA : i ∈ Aset V1 t.1
    · have ky : ∀ v j, ((Aset V1 t.1).filter (fun a => t.1 a = v ∧ t.2.1 a = j)).card
          = ((Aset V1 t'.1).filter (fun a => t'.1 a = v ∧ t'.2.1 a = j)).card := by
        intro v j
        rw [← mu_y V1 t.1 t.2.1 t.2.2 v j, ← mu_y V1 t'.1 t'.2.1 t'.2.2 v j, h]
      have hpos : 0 < ((Aset V1 t.1).filter (fun a => t.1 a = t.1 i ∧ t.2.1 a = t.2.1 i)).card :=
        Finset.card_pos.2 ⟨i, by simp [hiA]⟩
      rw [ky] at hpos
      obtain ⟨i', hi'm⟩ := Finset.card_pos.1 hpos
      simp only [mem_filter] at hi'm
      obtain ⟨-, h1, h2⟩ := hi'm
      rw [← hw] at h1
      have := hi h1
      subst this
      exact h2.symm
    · rw [ht.2.2.2.2.1.2.1 i hiA, ht'.2.2.2.2.1.2.1 i (hA ▸ hiA)]
  have hg : t.2.2 = t'.2.2 := by
    funext i
    by_cases hiB : i ∈ Bset V1 t.1
    · have ky : ∀ e j, ((Bset V1 t.1).filter (fun a => edge t.1 a = e ∧ t.2.2 a = j)).card
          = ((Bset V1 t'.1).filter (fun a => edge t'.1 a = e ∧ t'.2.2 a = j)).card := by
        intro e j
        rw [← mu_z V1 t.1 t.2.1 t.2.2 e j, ← mu_z V1 t'.1 t'.2.1 t'.2.2 e j, h]
      have hpos : 0 < ((Bset V1 t.1).filter
          (fun a => edge t.1 a = edge t.1 i ∧ t.2.2 a = t.2.2 i)).card :=
        Finset.card_pos.2 ⟨i, by simp [hiB]⟩
      rw [ky] at hpos
      obtain ⟨i', hi'm⟩ := Finset.card_pos.1 hpos
      simp only [mem_filter] at hi'm
      obtain ⟨hmB, h1, h2⟩ := hi'm
      rw [← hw] at h1 hmB
      have hS' := (Finset.mem_filter.1 hmB).1
      have hS := (Finset.mem_filter.1 hiB).1
      have := edge_inj_path hi hS' hS h1
      subst this
      exact h2.symm
    · rw [ht.2.2.2.2.2.2.1 i hiB, ht'.2.2.2.2.2.2.1 i (hB ▸ hiB)]
  exact Prod.ext hw (Prod.ext hf hg)


/-- An admissible `k`-path from `s`: `k1` vertices in `V1`, `l2` steps inside `V2`. -/
def AdmPath (G : SimpleGraph V) (s : V) (V1 : Finset V) (k k1 l2 : ℕ) : Prop :=
  ∃ w : Fin k → V, Function.Injective w ∧ IsWalk G s w ∧ (Aset V1 w).card = k1 ∧
    (Bset V1 w).card = l2

theorem exists_normInj (S : Finset (Fin k)) (m : ℕ) (hS : S.card = m) :
    ∃ f : Fin k → ℕ, NormInj S m f := by
  let e : S ≃ Fin m := S.equivFinOfCardEq hS
  refine ⟨fun i => if h : i ∈ S then ((e ⟨i, h⟩ : Fin m) : ℕ) else m, ?_, ?_, ?_⟩
  · intro i hi; simp [hi]
  · intro i hi; simp [hi]
  · intro a ha b hb hab
    simp only [Finset.mem_coe] at ha hb
    simp only [ha, hb, dif_pos] at hab
    have := e.injective (Fin.ext hab)
    simpa using this

theorem ffree_of_inj (V1 : Finset V) {w : Fin k → V} (hw : Function.Injective w) : FFree V1 w := by
  intro i hi hni h
  have h1 := steps_iff.1 hi
  have h2 := steps_iff.1 hni
  have := congrArg Fin.val (hw h.1)
  rw [nx_val' h2, nx_val' h1] at this
  omega

theorem pathTerm_exists {G : SimpleGraph V} {s : V} {V1 : Finset V} {k1 l2 : ℕ}
    (h : AdmPath G s V1 k k1 l2) :
    ∃ t ∈ terms G s V1 k k1 l2, Function.Injective t.1 := by
  obtain ⟨w, hw, hW, hA, hB⟩ := h
  obtain ⟨f, hf⟩ := exists_normInj (Aset V1 w) k1 hA
  obtain ⟨g, hg⟩ := exists_normInj (Bset V1 w) l2 hB
  exact ⟨(w, f, g), mem_terms_iff.2 ⟨hW, ffree_of_inj V1 hw, hA, hB, hf, hg⟩, hw⟩

theorem Rpoly_eq_path (F : Type*) [Field F] [CharP F 2] (G : SimpleGraph V) (s : V)
    (V1 : Finset V) (k k1 l2 : ℕ) :
    Rpoly F G s V1 k k1 l2 = ∑ t ∈ (terms G s V1 k k1 l2).filter (fun t => Function.Injective t.1),
      MvPolynomial.monomial (mu V1 t.1 t.2.1 t.2.2) (1 : F) := by
  unfold Rpoly
  rw [← Finset.sum_filter_add_sum_filter_not (terms G s V1 k k1 l2)
    (fun t => Function.Injective t.1)]
  rw [nonpath_sum_zero F G s V1 k k1 l2, add_zero]

/-- If there is no admissible path, `R = 0`. -/
theorem Rpoly_eq_zero (F : Type*) [Field F] [CharP F 2] (G : SimpleGraph V) (s : V)
    (V1 : Finset V) (k k1 l2 : ℕ) (h : ¬ AdmPath G s V1 k k1 l2) :
    Rpoly F G s V1 k k1 l2 = 0 := by
  rw [Rpoly_eq_path]
  apply Finset.sum_eq_zero
  intro t ht
  exfalso
  obtain ⟨htt, hinj⟩ := Finset.mem_filter.1 ht
  have hv := mem_terms_iff.1 htt
  exact h ⟨t.1, hinj, hv.1, hv.2.2.1, hv.2.2.2.1⟩

/-- If there is an admissible path, `R ≠ 0`. -/
theorem Rpoly_ne_zero (F : Type*) [Field F] [CharP F 2] (G : SimpleGraph V) (s : V)
    (V1 : Finset V) (k k1 l2 : ℕ) (h : AdmPath G s V1 k k1 l2) :
    Rpoly F G s V1 k k1 l2 ≠ 0 := by
  obtain ⟨t0, ht0, hinj0⟩ := pathTerm_exists h
  rw [Rpoly_eq_path]
  intro hzero
  have hc := congrArg (fun p : MvPolynomial (Var V) F => p.coeff (mu V1 t0.1 t0.2.1 t0.2.2)) hzero
  rw [MvPolynomial.coeff_sum] at hc
  have h0 : (0 : MvPolynomial (Var V) F).coeff (mu V1 t0.1 t0.2.1 t0.2.2) = 0 := by simp
  rw [h0] at hc
  have : ∑ t ∈ (terms G s V1 k k1 l2).filter (fun t => Function.Injective t.1),
      ((MvPolynomial.monomial (mu V1 t.1 t.2.1 t.2.2) (1 : F)).coeff
        (mu V1 t0.1 t0.2.1 t0.2.2)) = 1 := by
    rw [Finset.sum_eq_single t0]
    · simp [MvPolynomial.coeff_monomial]
    · intro t ht hne
      obtain ⟨htt, hinj⟩ := Finset.mem_filter.1 ht
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      exact hne (path_term_unique (mem_terms_iff.1 htt) (mem_terms_iff.1 ht0) hinj hinj0 heq)
    · intro hn
      exact absurd (Finset.mem_filter.2 ⟨ht0, hinj0⟩) hn
  rw [this] at hc
  exact one_ne_zero hc


theorem mu_degree (V1 : Finset V) (w : Fin k → V) (f g : Fin k → ℕ) :
    (mu V1 w f g).degree = (Steps k).card + (Aset V1 w).card + (Bset V1 w).card := by
  unfold mu
  simp [map_add, map_sum, Finsupp.degree_single]

theorem card_Steps_le (k : ℕ) : (Steps k).card ≤ k - 1 := by
  have : (Steps k).card ≤ (Finset.range (k - 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin k => i.val)
    · intro i hi; simp only [Finset.mem_coe, Steps, mem_filter] at hi; simp; omega
    · intro a _ b _ h; exact Fin.ext h
  simpa using this

/-- The total degree of `R` is at most `k - 1 + k1 + l2`. -/
theorem totalDegree_Rpoly_le (F : Type*) [Field F] (G : SimpleGraph V) (s : V)
    (V1 : Finset V) (k k1 l2 : ℕ) :
    (Rpoly F G s V1 k k1 l2).totalDegree ≤ k - 1 + k1 + l2 := by
  unfold Rpoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht => ?_)
  have hv := mem_terms_iff.1 ht
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have := mu_degree V1 t.1 t.2.1 t.2.2
  have h2 : ((mu V1 t.1 t.2.1 t.2.2).sum fun _ => id) = (mu V1 t.1 t.2.1 t.2.2).degree := rfl
  rw [h2, this, hv.2.2.1, hv.2.2.2.1]
  have := card_Steps_le k
  omega

end U01C3
