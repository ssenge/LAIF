import CollList.Subsets
import CollList.Counting

/-!
# Lemma 2: the marked fraction of a random subset

`D` is a finite set, `f : D → β` a value map, an `r`-subset is marked when two of its elements have the same value.
If `L'` classes have at least two elements in `D`, then the fraction of marked `r`-subsets is at least
`min{1, L' q}/2` with `q = r(r-1)/(|D|(|D|-1))`.
-/

namespace CollList

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A set is marked when two of its distinct elements have the same value. -/
def Marked (f : α → β) (S : Finset α) : Prop := ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f x = f y

/-- The number of marked `r`-subsets of `D`. -/
noncomputable def markedCount (D : Finset α) (f : α → β) (r : ℕ) : ℕ := by
  classical exact ((D.powersetCard r).filter (Marked f)).card

/-- The probability `q` that a fixed pair lies in a uniformly random `r`-subset of a `P`-set. -/
noncomputable def pairProb (P r : ℕ) : ℝ := (r : ℝ) * (r - 1) / ((P : ℝ) * (P - 1))

theorem choose_mul_two (P r : ℕ) (hr : 2 ≤ r) (hP : r ≤ P) :
    (P.choose r : ℝ) * (r * (r - 1)) = P * (P - 1) * ((P - 2).choose (r - 2)) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 2 := ⟨P - 2, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq (n + 1) (s + 1)
  have h2 := Nat.add_one_mul_choose_eq n s
  have h1' : (((n + 1 + 1) * (n + 1).choose (s + 1) : ℕ) : ℝ) = (((n + 1 + 1).choose (s + 1 + 1) * (s + 1 + 1) : ℕ) : ℝ) := by
    rw [h1]
  have h2' : (((n + 1) * n.choose s : ℕ) : ℝ) = (((n + 1).choose (s + 1) * (s + 1) : ℕ) : ℝ) := by
    rw [h2]
  push_cast at h1' h2'
  simp only [Nat.add_sub_cancel, show n + 2 - 2 = n by omega, show s + 2 - 2 = s by omega]
  push_cast
  have : ((n + 2 : ℕ) : ℝ) = n + 1 + 1 := by push_cast; ring
  have e1 : (n + 2).choose (s + 2) = (n + 1 + 1).choose (s + 1 + 1) := rfl
  rw [e1]
  nlinarith [h1', h2']


theorem pair_count {D p : Finset α} (hp : p ⊆ D) (hc : p.card = 2) {r : ℕ} (hr : 2 ≤ r) :
    ((D.powersetCard r).filter (fun S => p ⊆ S)).card = (D.card - 2).choose (r - 2) := by
  rw [card_superset_subsets hp (by omega), hc]

theorem four_count {D A : Finset α} (hp : A ⊆ D) (hc : A.card = 4) {r : ℕ} (hr : 4 ≤ r) :
    ((D.powersetCard r).filter (fun S => A ⊆ S)).card = (D.card - 4).choose (r - 4) := by
  rw [card_superset_subsets hp (by omega), hc]

theorem four_count_lt {D A : Finset α} (hc : 4 ≤ A.card) {r : ℕ} (hr : r < 4) :
    ((D.powersetCard r).filter (fun S => A ⊆ S)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hAS
  have := Finset.card_le_card hAS
  rw [(Finset.mem_powersetCard.1 hS).2] at this
  omega

theorem choose_total_pos {P r : ℕ} (hP : r ≤ P) : 0 < (P.choose r : ℝ) := by
  exact_mod_cast Nat.choose_pos hP

theorem two_pairs_bound (P r : ℕ) (hr : 4 ≤ r) (hP : r ≤ P) :
    ((P - 4).choose (r - 4) : ℝ) * P.choose r ≤ (((P - 2).choose (r - 2) : ℕ) : ℝ) ^ 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 4 := ⟨r - 4, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 4 := ⟨P - 4, by omega⟩
  have h1 := choose_mul_two (n + 4) (s + 4) (by omega) hP
  have h2 := choose_mul_two (n + 2) (s + 2) (by omega) (by omega)
  simp only [show n + 4 - 2 = n + 2 by omega, show s + 4 - 2 = s + 2 by omega,
    show n + 2 - 2 = n by omega, show s + 2 - 2 = s by omega, show n + 4 - 4 = n by omega,
    show s + 4 - 4 = s by omega] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  set T : ℝ := (((n + 4).choose (s + 4) : ℕ) : ℝ) with hT
  set a : ℝ := (((n + 2).choose (s + 2) : ℕ) : ℝ) with ha
  set b : ℝ := ((n.choose s : ℕ) : ℝ) with hb
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hsn : (s : ℝ) ≤ n := by exact_mod_cast (by omega : s ≤ n)
  have e1 : T * (((s : ℝ) + 4) * (s + 3)) = ((n : ℝ) + 4) * (n + 3) * a := by linear_combination h1
  have e2 : a * (((s : ℝ) + 2) * (s + 1)) = ((n : ℝ) + 2) * (n + 1) * b := by linear_combination h2
  have hUv : ((n : ℝ) + 4) * (n + 3) * ((s + 2) * (s + 1)) ≤ ((n : ℝ) + 2) * (n + 1) * ((s + 4) * (s + 3)) := by
    have c1 : ((s : ℝ) + 2) * (n + 4) ≤ (s + 4) * (n + 2) := by nlinarith
    have c2 : ((s : ℝ) + 1) * (n + 3) ≤ (s + 3) * (n + 1) := by nlinarith
    calc ((n : ℝ) + 4) * (n + 3) * ((s + 2) * (s + 1)) = ((s + 2) * (n + 4)) * ((s + 1) * (n + 3)) := by ring
      _ ≤ ((s + 4) * (n + 2)) * ((s + 3) * (n + 1)) :=
          mul_le_mul c1 c2 (by positivity) (by positivity)
      _ = _ := by ring
  have hVu : 0 < ((n : ℝ) + 2) * (n + 1) * ((s + 4) * (s + 3)) := by positivity
  have : (b * T) * (((n : ℝ) + 2) * (n + 1) * ((s + 4) * (s + 3))) ≤ a ^ 2 * (((n : ℝ) + 2) * (n + 1) * ((s + 4) * (s + 3))) := by
    calc (b * T) * (((n : ℝ) + 2) * (n + 1) * ((s + 4) * (s + 3)))
        = (((n : ℝ) + 2) * (n + 1) * b) * (T * (((s : ℝ) + 4) * (s + 3))) := by ring
      _ = (a * (((s : ℝ) + 2) * (s + 1))) * (((n : ℝ) + 4) * (n + 3) * a) := by rw [← e2, e1]
      _ = a ^ 2 * (((n : ℝ) + 4) * (n + 3) * ((s + 2) * (s + 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hUv (sq_nonneg a)
  exact le_of_mul_le_mul_right this hVu


/-- The number of `r`-subsets of `D` containing some pair of a family. -/
noncomputable def hitCount (D : Finset α) (pairs : Finset (Finset α)) (r : ℕ) : ℕ := by
  classical exact ((D.powersetCard r).filter (fun S => ∃ p ∈ pairs, p ⊆ S)).card

theorem pair_total_eq {P r : ℕ} (hr : 2 ≤ r) (hP : r ≤ P) :
    (((P - 2).choose (r - 2) : ℕ) : ℝ) / (P.choose r : ℝ) = pairProb P r := by
  have hT := choose_total_pos hP
  have h := choose_mul_two P r hr hP
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hr.trans hP
  have hPP : 0 < (P : ℝ) * (P - 1) := by nlinarith
  unfold pairProb
  rw [div_eq_div_iff hT.ne' hPP.ne']
  linarith [h]


/-- Second moment of the number of family pairs inside a random `r`-subset (counting form). -/
theorem second_moment_pairs {D : Finset α} {pairs : Finset (Finset α)}
    (hsub : ∀ p ∈ pairs, p ⊆ D ∧ p.card = 2)
    (hdisj : (pairs : Set (Finset α)).PairwiseDisjoint id) {r : ℕ} (h2 : 2 ≤ r) (hrP : r ≤ D.card)
    (hL : 1 ≤ pairs.card) :
    min 1 ((pairs.card : ℝ) * pairProb D.card r) / 2 ≤ (hitCount D pairs r : ℝ) / (D.card.choose r : ℝ) := by
  classical
  set P := D.card with hPdef
  set L := pairs.card with hLdef
  set T : ℝ := (P.choose r : ℝ) with hTdef
  set a : ℕ := (P - 2).choose (r - 2) with hadef
  have hT : 0 < T := choose_total_pos hrP
  have hq : (a : ℝ) / T = pairProb P r := pair_total_eq h2 hrP
  have ha_pos : 0 < (a : ℝ) := by
    have : 0 < a := Nat.choose_pos (by omega)
    exact_mod_cast this
  obtain ⟨Ssets, hS⟩ : ∃ Ssets, Ssets = D.powersetCard r := ⟨_, rfl⟩
  let ind : Finset α → Finset α → ℕ := fun p S => if p ⊆ S then 1 else 0
  let X : Finset α → ℕ := fun S => ∑ p ∈ pairs, ind p S
  -- counts
  have hc1 : ∀ p ∈ pairs, ∑ S ∈ Ssets, ind p S = a := by
    intro p hp
    have h := pair_count (hsub p hp).1 (hsub p hp).2 h2
    calc ∑ S ∈ Ssets, ind p S = ((D.powersetCard r).filter (fun S => p ⊆ S)).card := by
          rw [hS, Finset.card_filter]
      _ = a := h
  have hsumX : ∑ S ∈ Ssets, X S = L * a := by
    simp only [X]
    rw [Finset.sum_comm, Finset.sum_congr rfl hc1]
    simp [hLdef]
  -- pair counts
  let c : Finset α → Finset α → ℕ := fun p p' => ∑ S ∈ Ssets, ind p S * ind p' S
  have hcdiag : ∀ p ∈ pairs, c p p = a := by
    intro p hp
    have := hc1 p hp
    simp only [c, ← this]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [ind]; split_ifs <;> simp
  have hcoff : ∀ p ∈ pairs, ∀ p' ∈ pairs, p ≠ p' → (c p p' : ℝ) * T ≤ (a : ℝ) ^ 2 := by
    intro p hp p' hp' hne
    have hd : Disjoint p p' := hdisj hp hp' hne
    have hcard : (p ∪ p').card = 4 := by
      rw [Finset.card_union_of_disjoint hd, (hsub p hp).2, (hsub p' hp').2]
    have hsubU : p ∪ p' ⊆ D := Finset.union_subset (hsub p hp).1 (hsub p' hp').1
    have hceq : c p p' = ((Ssets).filter (fun S => p ∪ p' ⊆ S)).card := by
      simp only [c, ind, Finset.card_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h1 : p ⊆ S <;> by_cases h2' : p' ⊆ S <;> simp [h1, h2', Finset.union_subset_iff]
    rw [hceq]
    by_cases hr4 : 4 ≤ r
    · rw [hS, four_count hsubU hcard hr4]
      exact two_pairs_bound P r hr4 hrP
    · rw [hS, four_count_lt (by omega) (by omega)]
      simp
  -- second moment of X
  have hsumX2 : ((∑ S ∈ Ssets, X S ^ 2 : ℕ) : ℝ) ≤ L * a + L * (L - 1) * ((a : ℝ) ^ 2 / T) := by
    have e : ∑ S ∈ Ssets, X S ^ 2 = ∑ p ∈ pairs, ∑ p' ∈ pairs, c p p' := by
      simp only [X, c, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    rw [e]
    push_cast
    have hterm : ∀ p ∈ pairs, ∀ p' ∈ pairs, (c p p' : ℝ) ≤ (if p = p' then (a : ℝ) - (a : ℝ) ^ 2 / T else 0) + (a : ℝ) ^ 2 / T := by
      intro p hp p' hp'
      by_cases hpp : p = p'
      · subst hpp; rw [if_pos rfl, hcdiag p hp]; push_cast; linarith
      · rw [if_neg hpp, zero_add, le_div_iff₀ hT]; exact hcoff p hp p' hp' hpp
    calc ∑ p ∈ pairs, ∑ p' ∈ pairs, (c p p' : ℝ)
        ≤ ∑ p ∈ pairs, ∑ p' ∈ pairs, ((if p = p' then (a : ℝ) - (a : ℝ) ^ 2 / T else 0) + (a : ℝ) ^ 2 / T) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun p' hp' => hterm p hp p' hp'
      _ = L * a + L * (L - 1) * ((a : ℝ) ^ 2 / T) := by
          simp [Finset.sum_add_distrib, Finset.sum_ite_eq, hLdef]
          ring
  -- Cauchy-Schwarz
  obtain ⟨W, hW⟩ : ∃ W : Finset (Finset α), W = Ssets.filter (fun S => ∃ p ∈ pairs, p ⊆ S) := ⟨_, rfl⟩
  have hWcard : (W.card : ℝ) = hitCount D pairs r := by
    rw [hW, hS]; unfold hitCount; congr
  have hXzero : ∀ S ∈ Ssets, S ∉ W → X S = 0 := by
    intro S hS' hSW
    simp only [hW, Finset.mem_filter, not_and, not_exists] at hSW
    simp only [X]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := hSW hS' p hp
    simp [ind, this]
  have hsumW : ∑ S ∈ W, X S = L * a := by
    rw [← hsumX]
    refine Finset.sum_subset (by rw [hW]; exact Finset.filter_subset _ _) fun S hS' hSW => hXzero S hS' hSW
  have hsumW2 : ∑ S ∈ W, X S ^ 2 = ∑ S ∈ Ssets, X S ^ 2 := by
    refine Finset.sum_subset (by rw [hW]; exact Finset.filter_subset _ _) fun S hS' hSW => ?_
    rw [hXzero S hS' hSW]; simp
  have hCS : ((L * a : ℕ) : ℝ) ^ 2 ≤ (W.card : ℝ) * ((∑ S ∈ Ssets, X S ^ 2 : ℕ) : ℝ) := by
    have := sq_sum_le_card_mul_sum_sq (s := W) (f := fun S => (X S : ℝ))
    rw [← hsumW] at *
    rw [← hsumW2]
    push_cast at this ⊢
    exact this
  -- conclude
  set w : ℝ := (hitCount D pairs r : ℝ) / T with hw
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hqd : (a : ℝ) = pairProb P r * T := by rw [← hq]; field_simp
  set q := pairProb P r with hqdef
  have hq0 : 0 < q := by rw [← hq]; positivity
  have hW0 : (W.card : ℝ) = w * T := by rw [hWcard, hw]; field_simp
  have key : (L : ℝ) * q ≤ w * (1 + L * q) := by
    have h1 := hCS
    have h2' := hsumX2
    rw [hW0] at h1
    push_cast at h1 h2'
    rw [hqd] at h1 h2'
    have hT2 : 0 < T := hT
    -- (L q T)^2 <= w T * (L q T + L (L-1) q^2 T) , divide by L q T^2
    have h3 : ((L : ℝ) * (q * T)) ^ 2 ≤ w * T * ((L : ℝ) * (q * T) + L * (L - 1) * ((q * T) ^ 2 / T)) := by
      refine h1.trans ?_
      exact mul_le_mul_of_nonneg_left h2' (by positivity)
    have h4 : ((L : ℝ) * (q * T)) ^ 2 ≤ w * T ^ 2 * ((L : ℝ) * q * (1 + (L - 1) * q)) := by
      have : w * T * ((L : ℝ) * (q * T) + L * (L - 1) * ((q * T) ^ 2 / T)) = w * T ^ 2 * ((L : ℝ) * q * (1 + (L - 1) * q)) := by
        field_simp
      rwa [this] at h3
    have h5 : (L : ℝ) * q * ((L : ℝ) * q * T ^ 2) ≤ (L * q) * (w * T ^ 2 * (1 + (L - 1) * q)) := by nlinarith [h4]
    have h6 := le_of_mul_le_mul_left h5 (mul_pos (by linarith) hq0)
    have h7 : (L : ℝ) * q ≤ w * (1 + (L - 1) * q) := by
      have hT2' : 0 < T ^ 2 := by positivity
      exact le_of_mul_le_mul_right (by linarith [h6, show w * T ^ 2 * (1 + ((L : ℝ) - 1) * q) = (w * (1 + ((L : ℝ) - 1) * q)) * T ^ 2 by ring]) hT2'
    nlinarith [h7, mul_nonneg (show 0 ≤ w from div_nonneg (Nat.cast_nonneg _) hT.le) hq0.le]
  have hx : 0 ≤ (L : ℝ) * q := by positivity
  calc min 1 ((L : ℝ) * q) / 2 ≤ (L * q) / (1 + L * q) := second_moment hx
    _ ≤ w := by rw [div_le_iff₀ (by linarith)]; linarith


/-- The values with at least two preimages in `D`. -/
def classes (D : Finset α) (f : α → β) : Finset β :=
  (D.image f).filter (fun u => 2 ≤ (D.filter (fun x => f x = u)).card)

/-- **Lemma 2.** If `L'` classes have at least two elements in `D`, the fraction of marked `r`-subsets is at
least `min{1, L' q}/2` where `q = r(r-1)/(|D|(|D|-1))`. -/
theorem lemma2 {D : Finset α} {f : α → β} {r : ℕ} (h2 : 2 ≤ r) (hrP : r ≤ D.card)
    (hL : 1 ≤ (classes D f).card) :
    min 1 (((classes D f).card : ℝ) * pairProb D.card r) / 2 ≤
      (markedCount D f r : ℝ) / (D.card.choose r : ℝ) := by
  classical
  have hex : ∀ u ∈ classes D f, ∃ p : Finset α, p ⊆ D.filter (fun x => f x = u) ∧ p.card = 2 := by
    intro u hu
    have : 2 ≤ (D.filter (fun x => f x = u)).card := (Finset.mem_filter.1 hu).2
    exact Finset.exists_subset_card_eq this
  choose! g hg1 hg2 using hex
  have hval : ∀ u ∈ classes D f, ∀ x ∈ g u, x ∈ D ∧ f x = u := fun u hu x hx => by
    simpa using hg1 u hu hx
  have hinj : Set.InjOn g (classes D f : Set β) := by
    intro u hu u' hu' h
    have hne : (g u).Nonempty := Finset.card_pos.1 (by rw [hg2 u hu]; norm_num)
    obtain ⟨x, hx⟩ := hne
    have h1 := (hval u hu x hx).2
    have h2' := (hval u' hu' x (h ▸ hx)).2
    rw [← h1, h2']
  have hdisj : ((classes D f).image g : Set (Finset α)).PairwiseDisjoint id := by
    intro p hp p' hp' hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp hp'
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨u', hu', rfl⟩ := hp'
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    apply hne
    simp only [id] at hx hx' ⊢
    have : u = u' := (hval u hu x hx).2.symm.trans (hval u' hu' x hx').2
    rw [this]
  have hcard := Finset.card_image_of_injOn hinj
  have := second_moment_pairs (D := D) (pairs := (classes D f).image g) ?_ hdisj h2 hrP (by rw [hcard]; exact hL)
  · rw [hcard] at this
    refine this.trans ?_
    gcongr
    unfold hitCount markedCount
    refine Nat.cast_le.2 (Finset.card_le_card ?_)
    intro S hS
    simp only [Finset.mem_filter] at hS ⊢
    obtain ⟨hS1, p, hp, hpS⟩ := hS
    refine ⟨hS1, ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨x, y, hxy, hgx⟩ := Finset.card_eq_two.1 (hg2 u hu)
    refine ⟨x, hpS (by rw [hgx]; simp), y, hpS (by rw [hgx]; simp), hxy, ?_⟩
    rw [(hval u hu x (by rw [hgx]; simp)).2, (hval u hu y (by rw [hgx]; simp)).2]
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨fun x hx => (hval u hu x hx).1, hg2 u hu⟩

end CollList
