import Mathlib
namespace U04T1

open Finset

set_option linter.unusedSectionVars false

/-- Indices of the samples that lie in `P`. -/
def kept (P : Finset ℕ) {K : ℕ} (σ : Fin K → ℕ) : Finset (Fin K) := univ.filter fun t => σ t ∈ P

/-- Indices of the first `d` kept samples, in increasing order. -/
def firstIdx (P : Finset ℕ) {K : ℕ} (d : ℕ) (σ : Fin K → ℕ) : List (Fin K) :=
  ((kept P σ).sort (· ≤ ·)).take d

/-- The tuple of the first `d` kept samples. -/
def bOf (P : Finset ℕ) {K : ℕ} (d : ℕ) (σ : Fin K → ℕ) : Fin d → ℕ :=
  fun j => ((firstIdx P d σ).map σ).getD j 0

lemma firstIdx_length {P : Finset ℕ} {K d : ℕ} {σ : Fin K → ℕ} (h : d ≤ (kept P σ).card) :
    (firstIdx P d σ).length = d := by
  unfold firstIdx
  rw [List.length_take, Finset.length_sort]; omega

lemma firstIdx_nodup (P : Finset ℕ) {K : ℕ} (d : ℕ) (σ : Fin K → ℕ) : (firstIdx P d σ).Nodup :=
  (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)

lemma firstIdx_mem {P : Finset ℕ} {K d : ℕ} {σ : Fin K → ℕ} {t : Fin K}
    (h : t ∈ firstIdx P d σ) : σ t ∈ P := by
  unfold firstIdx at h
  have := List.mem_of_mem_take h
  rw [Finset.mem_sort] at this
  simpa [kept] using this

lemma firstIdx_congr {P : Finset ℕ} {K d : ℕ} {σ σ' : Fin K → ℕ} (h : kept P σ = kept P σ') :
    firstIdx P d σ = firstIdx P d σ' := by
  unfold firstIdx; rw [h]

/-- Replace the first `d` kept samples by the values `g`. -/
def rep (P : Finset ℕ) {K : ℕ} (d : ℕ) (g : Fin d → ℕ) (σ : Fin K → ℕ) : Fin K → ℕ :=
  fun t => if h : (firstIdx P d σ).idxOf t < d then g ⟨_, h⟩ else σ t

lemma rep_of_lt {P : Finset ℕ} {K d : ℕ} {g : Fin d → ℕ} {σ : Fin K → ℕ} {t : Fin K}
    (ht : (firstIdx P d σ).idxOf t < d) : rep P d g σ t = g ⟨_, ht⟩ := dif_pos ht

lemma rep_of_ge {P : Finset ℕ} {K d : ℕ} {g : Fin d → ℕ} {σ : Fin K → ℕ} {t : Fin K}
    (ht : ¬ (firstIdx P d σ).idxOf t < d) : rep P d g σ t = σ t := dif_neg ht

lemma rep_kept {P : Finset ℕ} {K d : ℕ} {g : Fin d → ℕ} (hg : ∀ j, g j ∈ P) {σ : Fin K → ℕ}
    (h : d ≤ (kept P σ).card) : kept P (rep P d g σ) = kept P σ := by
  ext t
  simp only [kept, mem_filter, mem_univ, true_and]
  by_cases ht : (firstIdx P d σ).idxOf t < d
  · rw [rep_of_lt ht]
    have hlen := firstIdx_length h
    have : t ∈ firstIdx P d σ := by
      rw [← List.idxOf_lt_length_iff, hlen]; exact ht
    exact ⟨fun _ => firstIdx_mem this, fun _ => hg _⟩
  · rw [rep_of_ge ht]

lemma firstIdx_rep {P : Finset ℕ} {K d : ℕ} {g : Fin d → ℕ} (hg : ∀ j, g j ∈ P) {σ : Fin K → ℕ}
    (h : d ≤ (kept P σ).card) : firstIdx P d (rep P d g σ) = firstIdx P d σ :=
  firstIdx_congr (rep_kept hg h)

lemma bOf_getElem {P : Finset ℕ} {K d : ℕ} {σ : Fin K → ℕ} (τ : List (Fin K))
    (hτ : firstIdx P d σ = τ) (j : Fin d) (hj : (j : ℕ) < τ.length) : bOf P d σ j = σ (τ[(j : ℕ)]'hj) := by
  unfold bOf
  rw [hτ, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

lemma bOf_rep {P : Finset ℕ} {K d : ℕ} {g : Fin d → ℕ} (hg : ∀ j, g j ∈ P) {σ : Fin K → ℕ}
    (h : d ≤ (kept P σ).card) : bOf P d (rep P d g σ) = g := by
  funext j
  have hlen := firstIdx_length h
  have hjl : (j : ℕ) < (firstIdx P d σ).length := by rw [hlen]; exact j.2
  rw [bOf_getElem (firstIdx P d σ) (firstIdx_rep hg h) j hjl]
  have hnd := firstIdx_nodup P d σ
  have hidx : (firstIdx P d σ).idxOf ((firstIdx P d σ)[(j : ℕ)]'hjl) = j := hnd.idxOf_getElem j hjl
  have hlt : (firstIdx P d σ).idxOf ((firstIdx P d σ)[(j : ℕ)]'hjl) < d := by rw [hidx]; exact j.2
  rw [rep_of_lt hlt]
  congr 1; ext; exact hidx

lemma rep_rep {P : Finset ℕ} {K d : ℕ} {g g' : Fin d → ℕ} (hg' : ∀ j, g' j ∈ P)
    {σ : Fin K → ℕ} (h : d ≤ (kept P σ).card) (hb : bOf P d σ = g) :
    rep P d g (rep P d g' σ) = σ := by
  funext t
  have hlen := firstIdx_length h
  have hF := firstIdx_rep hg' h
  by_cases ht : (firstIdx P d σ).idxOf t < d
  · have ht' : (firstIdx P d (rep P d g' σ)).idxOf t < d := by rw [hF]; exact ht
    rw [rep_of_lt ht']
    have hjl : (firstIdx P d σ).idxOf t < (firstIdx P d σ).length := by rw [hlen]; exact ht
    have := congrFun hb ⟨_, ht⟩
    rw [bOf_getElem (firstIdx P d σ) rfl _ hjl] at this
    have e : (firstIdx P d σ)[(firstIdx P d σ).idxOf t]'hjl = t := List.getElem_idxOf hjl
    dsimp only at this
    rw [e] at this
    have hfin : (⟨(firstIdx P d (rep P d g' σ)).idxOf t, ht'⟩ : Fin d) =
        ⟨(firstIdx P d σ).idxOf t, ht⟩ := by
      ext; simp only [hF]
    rw [hfin]; exact this.symm
  · have ht' : ¬ (firstIdx P d (rep P d g' σ)).idxOf t < d := by rw [hF]; exact ht
    rw [rep_of_ge ht', rep_of_ge ht]

/-- The sample space. -/
def Omega (K M : ℕ) : Finset (Fin K → ℕ) := Fintype.piFinset fun _ => Icc 1 M

/-- Samples that keep at least `d` values in `P` and whose first `d` kept values are `g`. -/
def Ag (P : Finset ℕ) (K M d : ℕ) (g : Fin d → ℕ) : Finset (Fin K → ℕ) :=
  (Omega K M).filter fun σ => d ≤ (kept P σ).card ∧ bOf P d σ = g

/-- The law of the first `d` kept samples is uniform on `P^d`. -/
theorem Ag_card_eq {P : Finset ℕ} {K M d : ℕ} (hP : P ⊆ Icc 1 M) {g g' : Fin d → ℕ}
    (hg : ∀ j, g j ∈ P) (hg' : ∀ j, g' j ∈ P) : (Ag P K M d g).card = (Ag P K M d g').card := by
  apply Finset.card_bij' (fun σ _ => rep P d g' σ) (fun σ _ => rep P d g σ)
  · intro σ hσ
    simp only [Ag, mem_filter] at hσ ⊢
    obtain ⟨hΩ, hk, hb⟩ := hσ
    refine ⟨?_, by rw [rep_kept hg' hk]; exact hk, bOf_rep hg' hk⟩
    simp only [Omega, Fintype.mem_piFinset] at hΩ ⊢
    intro t
    by_cases hh : (firstIdx P d σ).idxOf t < d
    · rw [rep_of_lt hh]; exact hP (hg' _)
    · rw [rep_of_ge hh]; exact hΩ t
  · intro σ hσ
    simp only [Ag, mem_filter] at hσ ⊢
    obtain ⟨hΩ, hk, hb⟩ := hσ
    refine ⟨?_, by rw [rep_kept hg hk]; exact hk, bOf_rep hg hk⟩
    simp only [Omega, Fintype.mem_piFinset] at hΩ ⊢
    intro t
    by_cases hh : (firstIdx P d σ).idxOf t < d
    · rw [rep_of_lt hh]; exact hP (hg _)
    · rw [rep_of_ge hh]; exact hΩ t
  · intro σ hσ
    simp only [Ag, mem_filter] at hσ
    exact rep_rep hg' hσ.2.1 hσ.2.2
  · intro σ hσ
    simp only [Ag, mem_filter] at hσ
    exact rep_rep hg hσ.2.1 hσ.2.2

/-- Conditional on at least `d` kept samples, the tuple `b` of the first `d` kept samples is uniform on
`P^d`: for every set `G` of tuples of elements of `P`,
`#{σ : kept ≥ d, b ∈ G} · |P|^d = |G| · #{σ : kept ≥ d}`. -/
theorem sampling_law {P : Finset ℕ} {K M d : ℕ} (hP : P ⊆ Icc 1 M)
    (G : Finset (Fin d → ℕ)) (hG : G ⊆ Fintype.piFinset fun _ : Fin d => P) :
    (((Omega K M).filter fun σ => d ≤ (kept P σ).card ∧ bOf P d σ ∈ G).card) * P.card ^ d =
      G.card * (((Omega K M).filter fun σ => d ≤ (kept P σ).card).card) := by
  have hall : ∀ σ ∈ (Omega K M).filter (fun σ => d ≤ (kept P σ).card),
      bOf P d σ ∈ Fintype.piFinset fun _ : Fin d => P := by
    intro σ hσ
    simp only [mem_filter] at hσ
    rw [Fintype.mem_piFinset]
    intro j
    rw [bOf_getElem (firstIdx P d σ) rfl j (by rw [firstIdx_length hσ.2]; exact j.2)]
    exact firstIdx_mem (List.getElem_mem _)
  have hfib : ∀ H : Finset (Fin d → ℕ), H ⊆ Fintype.piFinset (fun _ : Fin d => P) →
      ((Omega K M).filter fun σ => d ≤ (kept P σ).card ∧ bOf P d σ ∈ H).card =
        ∑ g ∈ H, (Ag P K M d g).card := by
    intro H hH
    have : (Omega K M).filter (fun σ => d ≤ (kept P σ).card ∧ bOf P d σ ∈ H) =
        H.biUnion (fun g => Ag P K M d g) := by
      ext σ
      simp only [mem_filter, mem_biUnion, Ag]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨_, h3, h1, h2, rfl⟩
      · rintro ⟨g, hg, h1, h2, h3⟩; exact ⟨h1, h2, h3 ▸ hg⟩
    rw [this, Finset.card_biUnion]
    intro g _ g' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [Ag, mem_filter] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)
  rcases (Fintype.piFinset fun _ : Fin d => P).eq_empty_or_nonempty with he | ⟨g0, hg0⟩
  · have : G = ∅ := Finset.subset_empty.mp (he ▸ hG)
    subst this
    simp
  have hg0' : ∀ j, g0 j ∈ P := Fintype.mem_piFinset.mp hg0
  have hconst : ∀ g ∈ Fintype.piFinset (fun _ : Fin d => P), (Ag P K M d g).card = (Ag P K M d g0).card :=
    fun g hg => Ag_card_eq hP (Fintype.mem_piFinset.mp hg) hg0'
  have hA : ((Omega K M).filter fun σ => d ≤ (kept P σ).card).card =
      (P.card ^ d) * (Ag P K M d g0).card := by
    have := hfib (Fintype.piFinset fun _ : Fin d => P) subset_rfl
    have e : ((Omega K M).filter fun σ => d ≤ (kept P σ).card ∧
        bOf P d σ ∈ Fintype.piFinset fun _ : Fin d => P) =
        ((Omega K M).filter fun σ => d ≤ (kept P σ).card) := by
      ext σ; simp only [mem_filter]
      constructor
      · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨a, b, hall σ (by simp [mem_filter, a, b])⟩
    rw [e] at this
    rw [this, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Fintype.card_piFinset]
    simp
  rw [hfib G hG, hA, Finset.sum_congr rfl (fun g hg => hconst g (hG hg)), Finset.sum_const, smul_eq_mul]
  ring

end U04T1
