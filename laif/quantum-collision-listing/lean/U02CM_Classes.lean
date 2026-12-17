import U02CM_Primitives

/-!
The classes partition the repeated inputs. Deletions and renewed setups
are charged to the removed inputs. The last Grover call has no solution.
-/
noncomputable section
namespace U02CM
open Finset Real CollList CollListMain U02T1

variable {N M : ℕ} (f : Fin N → Fin M)

def pairs : ℝ := pairCount univ f
def count : ℝ := (classes univ f).card
def size (u : Fin M) : ℕ := (cls univ f u).card
def mass : ℝ := ∑ u ∈ classes univ f, (size f u : ℝ)
def roots (promise : Bool) : ℝ :=
  if promise then 0 else ∑ u ∈ classes univ f, √(size f u : ℝ)

def target (fresh promise : Bool) : ℝ :=
  if fresh then BB N (count f) (roots f promise) else BA N (pairs f) (roots f promise)

theorem pairs_eq [NeZero M] : pairs f = (U02C2.Z f : ℝ) := by
  classical
  let A := (univ : Finset (Fin N)).image f
  let P := fun u => (cls univ f u).powersetCard 2
  have hd : (A : Set (Fin M)).PairwiseDisjoint P := by
    intro u _ v _ hne
    refine Finset.disjoint_left.mpr ?_
    intro e hu hv
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    have h1 := (mem_filter.mp (hs hx)).2
    have h2 := (mem_filter.mp ((mem_powersetCard.mp hv).1 hx)).2
    exact hne (h1.symm.trans h2)
  have he : A.biUnion P = ((univ : Finset (Fin N)).powersetCard 2).filter (U02C2.coll f) := by
    ext e
    rw [mem_biUnion, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨u, _, hu⟩
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
      exact ⟨⟨subset_univ _, hc⟩, fun x hx y hy =>
        (mem_filter.mp (hs hx)).2.trans (mem_filter.mp (hs hy)).2.symm⟩
    · rintro ⟨⟨_, hc⟩, hf⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      exact ⟨f x, mem_image_of_mem _ (mem_univ x), mem_powersetCard.mpr
        ⟨fun y hy => mem_filter.mpr ⟨mem_univ _, hf y hy x hx⟩, hc⟩⟩
  unfold pairs pairCount U02C2.Z
  rw [← he, card_biUnion hd]
  simp only [P, card_powersetCard, Nat.cast_sum, A]

theorem mass_le : mass f ≤ N := by
  have h := Finset.card_eq_sum_card_image f (univ : Finset (Fin N))
  rw [card_univ, Fintype.card_fin] at h
  have he : (N : ℝ) = ∑ u ∈ univ.image f, (size f u : ℝ) := by
    unfold size cls
    exact_mod_cast h
  exact (sum_le_sum_of_subset_of_nonneg (Targets.classes_subset_image univ f)
    (f := fun u => (size f u : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)).trans he.ge

theorem size_le (u : Fin M) : (size f u : ℝ) ≤ N := by
  have h : size f u ≤ N := by simpa [size] using Finset.card_le_univ (cls univ f u)
  exact_mod_cast h

theorem pairs_promise (hp : Targets.AllPairs f) :
    pairs f = count f ∧ mass f = 2 * count f := by
  have hs : ∀ u ∈ classes univ f, size f u = 2 :=
    fun u hu => le_antisymm (hp u) (Targets.mem_classes_iff.mp hu).2
  constructor
  · have he : pairs f = ∑ u ∈ classes univ f, ((size f u).choose 2 : ℝ) := by
      unfold pairs pairCount
      symm
      refine Finset.sum_subset (Targets.classes_subset_image univ f) ?_
      intro u hu hnot
      have hlt : size f u < 2 := lt_of_not_ge fun h =>
        hnot (Targets.mem_classes_iff.mpr ⟨hu, h⟩)
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [he]
    calc
      _ = ∑ _u ∈ classes univ f, (1 : ℝ) := sum_congr rfl fun u hu => by simp [hs u hu]
      _ = count f := by simp [count]
  · calc
      _ = ∑ _u ∈ classes univ f, (2 : ℝ) := sum_congr rfl fun u hu => by simp [hs u hu]
      _ = 2 * count f := by simp [count, mul_comm]

theorem roots_nonneg (b : Bool) : 0 ≤ roots f b := by
  unfold roots
  split_ifs
  · exact le_rfl
  · exact sum_nonneg fun _ _ => sqrt_nonneg _

theorem target_parts (b p : Bool) (hn : 1 ≤ N) :
    1 ≤ target f b p ∧ √(N : ℝ) * roots f p ≤ target f b p := by
  have hk : 0 ≤ pairs f := pairCount_nonneg _ _
  have hl : 0 ≤ count f := Nat.cast_nonneg _
  have hs := roots_nonneg f p
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hn2 := Real.one_le_rpow hn' (by norm_num : (0 : ℝ) ≤ 2/3)
  unfold target BB BA
  split_ifs
  · have h := one_le_mul_of_one_le_of_one_le hn2
      (Real.one_le_rpow (by linarith : 1 ≤ 1 + count f) (by norm_num : (0 : ℝ) ≤ 2/3))
    exact ⟨h.trans (le_add_of_nonneg_right (by positivity)), le_add_of_nonneg_left (by positivity)⟩
  · have h := one_le_mul_of_one_le_of_one_le hn2
      (Real.one_le_rpow (by linarith : 1 ≤ 1 + pairs f) (by norm_num : (0 : ℝ) ≤ 1/3))
    exact ⟨(h.trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity)), le_add_of_nonneg_left (by positivity)⟩

theorem mass_bound (b p : Bool) (hn : 1 ≤ N) (hp : p = true → Targets.AllPairs f) :
    mass f ≤ 4 * target f b p := by
  have ht := target_parts f b p hn
  cases p with
  | false =>
    have h : mass f ≤ √(N : ℝ) * roots f false := by
      simp only [mass, roots, Bool.false_eq_true, if_false, mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact mul_le_mul_of_nonneg_right (size_le f u) (by positivity)
    linarith [ht.1, ht.2]
  | true =>
    obtain ⟨he, hm⟩ := pairs_promise f (hp rfl)
    have hk : 0 ≤ pairs f := pairCount_nonneg _ _
    have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
    have hN : (0 : ℝ) < N := by linarith
    have hkn : pairs f ≤ N := by linarith [mass_le f]
    have hka : pairs f ≤ BA N (pairs f) 0 := by
      by_cases h : pairs f < 1
      · have ht' := (target_parts f false true hn).1
        exact h.le.trans ht'
      have h1 : 1 ≤ pairs f := le_of_not_gt h
      have h2 : (pairs f) ^ ((1 : ℝ)/4) ≤ √(N : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_le_rpow hk hkn (by norm_num : (0 : ℝ) ≤ 1/4)).trans
          (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num))
      have h3 := mul_le_mul_of_nonneg_right h2
        (by positivity : 0 ≤ pairs f ^ ((3 : ℝ)/4))
      rw [← Real.rpow_add (by linarith : 0 < pairs f),
        show (1 : ℝ)/4 + 3/4 = 1 by norm_num, Real.rpow_one] at h3
      unfold BA
      exact (h3.trans (le_add_of_nonneg_left (by positivity))).trans
        (le_add_of_nonneg_right (by positivity))
    have hb := promise_min hN hk (hkn.trans (by nlinarith : (N : ℝ) ≤ (N : ℝ)^2))
    rw [← he] at hm
    cases b
    · change mass f ≤ 4 * BA N (pairs f) 0
      linarith
    · change mass f ≤ 4 * BB N (count f) 0
      rw [← he]
      linarith

/-- At most c minus two unknown elements, then the empty schedule. -/
def recovery (p : Bool) : ℝ :=
  if p then 0 else
    ∑ u ∈ classes univ f,
      ((∑ i ∈ range (size f u - 2), trials (max 2 (√((N : ℝ) / ((i : ℝ) + 1))))) +
        trials (√(N : ℝ)))

theorem recovery_bound (p : Bool) : recovery f p ≤ 160 * (√(N : ℝ) * roots f p) := by
  cases p with
  | true => simp [recovery, roots]
  | false =>
    simp only [recovery, roots, Bool.false_eq_true, if_false, ← mul_assoc, mul_sum]
    refine sum_le_sum fun u hu => ?_
    have hc : 2 ≤ size f u := (Targets.mem_classes_iff.mp hu).2
    have ht : ((size f u - 2 : ℕ) : ℝ) ≤ size f u := by exact_mod_cast Nat.sub_le _ _
    have h1 : (1 : ℝ) ≤ size f u := by exact_mod_cast (by omega : 1 ≤ size f u)
    have h := findall_cost (a := 1) (J := 0) (Nat.cast_nonneg N) (by norm_num)
      le_rfl h1 ht (ht.trans (size_le f u))
    rw [Real.sqrt_mul (Nat.cast_nonneg N)] at h
    have hs : ∀ i : ℕ, trials (max 2 (√((N : ℝ) / ((i : ℝ) + 1)))) ≤
        34 * max 2 (√((N : ℝ) / ((i : ℝ) + 1))) := by
      intro i
      have hz : (0 : ℝ) ≤ max 2 (√((N : ℝ) / ((i : ℝ) + 1))) := by positivity
      linarith only [trials_le hz, hz]
    have hsum := sum_le_sum (s := range (size f u - 2)) (fun i _ => hs i)
    rw [← mul_sum] at hsum
    linarith only [hsum, h, trials_le (sqrt_nonneg (N : ℝ)),
      show 0 ≤ √(N : ℝ) * √(size f u : ℝ) by positivity]

end U02CM
