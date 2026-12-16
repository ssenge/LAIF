import Targets.Defs

/-!
# T12: moments of the number of colliding pairs of a random function

For `f : Fin N → Fin M` uniform, the indicators of the events `f a = f b` for pairs `a < b` are pairwise
independent, each with probability `1/M`. So the number `Z` of colliding pairs has mean `μ = C(N,2)/M` and
variance at most `μ`, and the expected number of triples `a < b < c` of equal value is `C(N,3)/M^2 <= N^3/M^2`.
-/

namespace Targets

open Finset

section Counting

variable {N M : ℕ}

/-- Functions agreeing with a given function on a set of `k` positions. -/
lemma card_fix (T : Finset (Fin N)) (g : Fin N → Fin M) :
    (univ.filter fun f : Fin N → Fin M => ∀ x ∈ T, f x = g x).card = M ^ (N - T.card) := by
  classical
  have h : (univ.filter fun f : Fin N → Fin M => ∀ x ∈ T, f x = g x) =
      Fintype.piFinset (fun x => if x ∈ T then {g x} else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf x
      by_cases hx : x ∈ T <;> simp [hx, hf]
    · intro hf x hx
      have := hf x
      simpa [hx] using this
  rw [h, Fintype.card_piFinset]
  have : ∀ x : Fin N, (if x ∈ T then ({g x} : Finset (Fin M)) else univ).card =
      if x ∈ T then 1 else M := by
    intro x; by_cases hx : x ∈ T <;> simp [hx]
  simp only [this]
  rw [Finset.prod_ite]
  simp [Finset.filter_not, Finset.card_sdiff]

lemma card_two_le {a b : Fin N} (h : a ≠ b) : 2 ≤ N := by
  have := Finset.card_le_univ ({a, b} : Finset (Fin N))
  simpa [Finset.card_pair h] using this

lemma card_le_of_nodup4 {a b c d : Fin N} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
    (h6 : c ≠ d) : 4 ≤ N := by
  have := Finset.card_le_univ ({a, b, c, d} : Finset (Fin N))
  have hc : ({a, b, c, d} : Finset (Fin N)).card = 4 := by
    simp [Finset.card_insert_of_notMem, *]
  simpa [hc] using this

lemma card_le_of_nodup3 {a b c : Fin N} (h1 : a ≠ b) (h2 : a ≠ c) (h4 : b ≠ c) : 3 ≤ N := by
  have := Finset.card_le_univ ({a, b, c} : Finset (Fin N))
  have hc : ({a, b, c} : Finset (Fin N)).card = 3 := by
    simp [Finset.card_insert_of_notMem, *]
  simpa [hc] using this

/-- Pair collision count: `#{f | f a = f b} * M = M^N`. -/
lemma count2 {a b : Fin N} (h : a ≠ b) :
    ((univ.filter fun f : Fin N → Fin M => f a = f b).card : ℝ) * M = (M : ℝ) ^ N := by
  classical
  have hN := card_two_le h
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin N → Fin M => f a) (t := univ)
    (fun _ _ => mem_univ _)]
  have : ∀ v : Fin M, (({f : Fin N → Fin M | f a = f b} : Finset _).filter fun f => f a = v) =
      univ.filter fun f : Fin N → Fin M => ∀ x ∈ ({a, b} : Finset (Fin N)), f x = (fun _ => v) x := by
    intro v; ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩ x hx; rcases hx with rfl | rfl <;> simp_all
    · intro hf; have h1 := hf a (Or.inl rfl); have h2 := hf b (Or.inr rfl); simp_all
  simp only [this, card_fix, Finset.card_pair h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have key : M * M ^ (N - 2) * M = M ^ N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    simp [pow_add, pow_succ]; ring
  simp only [smul_eq_mul]
  exact_mod_cast key

/-- Triple collision count: `#{f | f x = f y ∧ f y = f z} * M^2 = M^N`. -/
lemma count3 {x y z : Fin N} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    ((univ.filter fun f : Fin N → Fin M => f x = f y ∧ f y = f z).card : ℝ) * (M : ℝ) ^ 2 = (M : ℝ) ^ N := by
  classical
  have hN := card_le_of_nodup3 h1 h2 h3
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin N → Fin M => f x) (t := univ)
    (fun _ _ => mem_univ _)]
  have : ∀ v : Fin M, (({f : Fin N → Fin M | f x = f y ∧ f y = f z} : Finset _).filter fun f => f x = v) =
      univ.filter fun f : Fin N → Fin M => ∀ w ∈ ({x, y, z} : Finset (Fin N)), f w = (fun _ => v) w := by
    intro v; ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨e1, e2⟩, e3⟩ w hw; rcases hw with rfl | rfl | rfl <;> simp_all
    · intro hf; have e1 := hf x (Or.inl rfl); have e2 := hf y (Or.inr (Or.inl rfl))
      have e3 := hf z (Or.inr (Or.inr rfl)); simp_all
  have hc : ({x, y, z} : Finset (Fin N)).card = 3 := by simp [Finset.card_insert_of_notMem, *]
  simp only [this, card_fix, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have key : M * M ^ (N - 3) * M ^ 2 = M ^ N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    simp [pow_add, pow_succ]; ring
  simp only [smul_eq_mul]
  exact_mod_cast key

/-- Two disjoint pairs collide: `#{f | f a = f b ∧ f c = f d} * M^2 = M^N`. -/
lemma count4 {a b c d : Fin N} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d)
    (h6 : c ≠ d) :
    ((univ.filter fun f : Fin N → Fin M => f a = f b ∧ f c = f d).card : ℝ) * (M : ℝ) ^ 2 = (M : ℝ) ^ N := by
  classical
  have hN := card_le_of_nodup4 h1 h2 h3 h4 h5 h6
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin N → Fin M => (f a, f c)) (t := univ)
    (fun _ _ => mem_univ _)]
  have : ∀ vw : Fin M × Fin M,
      (({f : Fin N → Fin M | f a = f b ∧ f c = f d} : Finset _).filter fun f => (f a, f c) = vw) =
      univ.filter fun f : Fin N → Fin M => ∀ w ∈ ({a, b, c, d} : Finset (Fin N)),
        f w = (fun w => if w = a ∨ w = b then vw.1 else vw.2) w := by
    intro vw; obtain ⟨v, w⟩ := vw
    ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨e1, e2⟩, e3, e4⟩ t ht
      grind
    · intro hf
      have e1 := hf a (by simp); have e2 := hf b (by simp); have e3 := hf c (by simp)
      have e4 := hf d (by simp)
      grind
  have hc : ({a, b, c, d} : Finset (Fin N)).card = 4 := by simp [Finset.card_insert_of_notMem, *]
  simp only [this, card_fix, hc, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have key : M * M * M ^ (N - 4) * M ^ 2 = M ^ N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    simp [pow_add, pow_succ]; ring
  simp only [smul_eq_mul]
  exact_mod_cast key

end Counting

section Moments

variable {N M : ℕ}

/-- The set of pairs `a < b`. -/
def pairSet (N : ℕ) : Finset (Fin N × Fin N) := univ.filter fun p => p.1 < p.2

/-- The set of triples `a < b < c`. -/
def tripleSet (N : ℕ) : Finset (Fin N × Fin N × Fin N) :=
  univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

lemma card_pairSet : (pairSet N).card = N.choose 2 := by
  unfold pairSet
  simpa using (Fintype.card_product_filter_lt (α := Fin N))

lemma mem_iff_orderEmb (s : Finset (Fin N)) (h : s.card = 3) (x : Fin N) :
    x ∈ s ↔ x = s.orderEmbOfFin h 0 ∨ x = s.orderEmbOfFin h 1 ∨ x = s.orderEmbOfFin h 2 := by
  constructor
  · intro hx
    have : x ∈ Set.range (s.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := this
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem _ _ _

lemma card_tripleSet : (tripleSet N).card = N.choose 3 := by
  classical
  have h3 : N.choose 3 = (Finset.powersetCard 3 (univ : Finset (Fin N))).card := by
    simp [Finset.card_powersetCard]
  rw [h3]
  symm
  refine Finset.card_bij
    (fun s hs => ((s.orderEmbOfFin (Finset.mem_powersetCard.1 hs).2 0),
      (s.orderEmbOfFin (Finset.mem_powersetCard.1 hs).2 1),
      (s.orderEmbOfFin (Finset.mem_powersetCard.1 hs).2 2))) ?_ ?_ ?_
  · intro s hs
    simp only [tripleSet, mem_filter, mem_univ, true_and]
    have hm := (s.orderEmbOfFin (Finset.mem_powersetCard.1 hs).2).strictMono
    exact ⟨hm (by decide), hm (by decide)⟩
  · intro s hs t ht hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨e0, e1, e2⟩ := hst
    ext x
    rw [mem_iff_orderEmb s (Finset.mem_powersetCard.1 hs).2, mem_iff_orderEmb t (Finset.mem_powersetCard.1 ht).2,
      e0, e1, e2]
  · rintro ⟨a, b, c⟩ ht
    simp only [tripleSet, mem_filter, mem_univ, true_and] at ht
    obtain ⟨hab, hbc⟩ := ht
    have hcard : ({a, b, c} : Finset (Fin N)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hab.ne, (hab.trans hbc).ne⟩
    refine ⟨{a, b, c}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩, ?_⟩
    have hmono : StrictMono (![a, b, c] : Fin 3 → Fin N) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i; fin_cases i <;> simpa using ‹_›
    have hu := Finset.orderEmbOfFin_unique hcard (f := ![a, b, c]) (by
      intro x; fin_cases x <;> simp) hmono
    have e0 := congrFun hu 0
    have e1 := congrFun hu 1
    have e2 := congrFun hu 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at e0 e1 e2
    simp only [Prod.mk.injEq]
    exact ⟨e0.symm, e1.symm, e2.symm⟩

/-- Number of functions with `f a = f b`, as a real sum of indicators. -/
lemma sum_ind1 (hM : 0 < M) {a b : Fin N} (h : a ≠ b) :
    ∑ f : Fin N → Fin M, (if f a = f b then (1 : ℝ) else 0) = (M : ℝ) ^ N / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Finset.sum_boole, eq_div_iff hMr.ne']
  exact count2 h

lemma pair_ne {p : Fin N × Fin N} (hp : p ∈ pairSet N) : p.1 ≠ p.2 := by
  simp only [pairSet, mem_filter, mem_univ, true_and] at hp; exact hp.ne

lemma ind_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Two different pairs collide together with probability `1/M^2`. -/
lemma count_cross {a b c d : Fin N} (hab : a < b) (hcd : c < d) (hne : ¬ (a = c ∧ b = d)) :
    ((univ.filter fun f : Fin N → Fin M => f a = f b ∧ f c = f d).card : ℝ) * (M : ℝ) ^ 2 =
      (M : ℝ) ^ N := by
  classical
  have hab' : a ≠ b := hab.ne
  have hcd' : c ≠ d := hcd.ne
  by_cases e1 : a = c
  · subst e1
    have hbd : b ≠ d := fun h => hne ⟨rfl, h⟩
    have := count3 (M := M) (x := b) (y := a) (z := d) hab'.symm hbd hcd'
    rw [Finset.filter_congr (q := fun f : Fin N → Fin M => f b = f a ∧ f a = f d) (fun f _ => by grind)]
    exact this
  by_cases e2 : a = d
  · subst e2
    have := count3 (M := M) (x := c) (y := a) (z := b) hcd'  (by grind) hab'
    rw [Finset.filter_congr (q := fun f : Fin N → Fin M => f c = f a ∧ f a = f b) (fun f _ => by grind)]
    exact this
  by_cases e3 : b = c
  · subst e3
    have := count3 (M := M) (x := a) (y := b) (z := d) hab' (by grind) hcd'
    exact this
  by_cases e4 : b = d
  · subst e4
    have := count3 (M := M) (x := a) (y := b) (z := c) hab' e1 (Ne.symm (by grind))
    rw [Finset.filter_congr (q := fun f : Fin N → Fin M => f a = f b ∧ f b = f c) (fun f _ => by grind)]
    exact this
  exact count4 hab' e1 e2 e3 e4 hcd'

/-- Cross moments of two pair indicators. -/
lemma sum_ind2 (hM : 0 < M) {p q : Fin N × Fin N} (hp : p ∈ pairSet N) (hq : q ∈ pairSet N) :
    ∑ f : Fin N → Fin M, (if f p.1 = f p.2 then (1 : ℝ) else 0) * (if f q.1 = f q.2 then (1 : ℝ) else 0) =
      if p = q then (M : ℝ) ^ N / M else (M : ℝ) ^ N / (M : ℝ) ^ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have hab : a < b := by simpa [pairSet] using hp
  have hcd : c < d := by simpa [pairSet] using hq
  simp_rw [ind_mul]
  rw [Finset.sum_boole]
  by_cases hpq : (a, b) = (c, d)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
    simp only [↓reduceIte, and_self]
    rw [eq_div_iff hMr.ne']
    exact count2 hab.ne
  · simp only [hpq, ↓reduceIte]
    rw [eq_div_iff (by positivity)]
    exact count_cross hab hcd (fun h => hpq (by rw [h.1, h.2]))

lemma collPairs_eq (f : Fin N → Fin M) :
    (collPairs f : ℝ) = ∑ p ∈ pairSet N, if f p.1 = f p.2 then (1 : ℝ) else 0 := by
  unfold collPairs pairSet
  rw [Finset.natCast_card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h1 : p.1 < p.2 <;> by_cases h2 : f p.1 = f p.2 <;> simp [h1, h2]

lemma collTriples_eq (f : Fin N → Fin M) :
    (collTriples f : ℝ) = ∑ t ∈ tripleSet N, if f t.1 = f t.2.1 ∧ f t.2.1 = f t.2.2 then (1 : ℝ) else 0 := by
  unfold collTriples tripleSet
  rw [Finset.natCast_card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h1 : p.1 < p.2.1 ∧ p.2.1 < p.2.2 <;> by_cases h2 : f p.1 = f p.2.1 ∧ f p.2.1 = f p.2.2 <;> simp [h1, h2]

lemma card_fun_sum (c : ℝ) : ∑ _f : Fin N → Fin M, c = (M : ℝ) ^ N * c := by
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma sum_collPairs (hM : 0 < M) :
    ∑ f : Fin N → Fin M, (collPairs f : ℝ) = (N.choose 2 : ℝ) * ((M : ℝ) ^ N / M) := by
  simp_rw [collPairs_eq]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun p hp => sum_ind1 hM (pair_ne hp)]
  simp [card_pairSet]

lemma sum_collPairs_sq (hM : 0 < M) :
    ∑ f : Fin N → Fin M, (collPairs f : ℝ) ^ 2 =
      (N.choose 2 : ℝ) ^ 2 * ((M : ℝ) ^ N / (M : ℝ) ^ 2) + (N.choose 2 : ℝ) * ((M : ℝ) ^ N / M)
        - (N.choose 2 : ℝ) * ((M : ℝ) ^ N / (M : ℝ) ^ 2) := by
  simp_rw [collPairs_eq, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun p hp =>
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun q hq => sum_ind2 hM hp hq))]
  have hx : ∀ p ∈ pairSet N, ∑ q ∈ pairSet N, (if p = q then (M : ℝ) ^ N / M else (M : ℝ) ^ N / (M : ℝ) ^ 2) =
      (N.choose 2 : ℝ) * ((M : ℝ) ^ N / (M : ℝ) ^ 2) + ((M : ℝ) ^ N / M - (M : ℝ) ^ N / (M : ℝ) ^ 2) := by
    intro p hp
    have : ∀ q : Fin N × Fin N, (if p = q then (M : ℝ) ^ N / M else (M : ℝ) ^ N / (M : ℝ) ^ 2) =
        (M : ℝ) ^ N / (M : ℝ) ^ 2 + (if p = q then (M : ℝ) ^ N / M - (M : ℝ) ^ N / (M : ℝ) ^ 2 else 0) := by
      intro q; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq, hp, ↓reduceIte, card_pairSet,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl hx]
  simp [card_pairSet]
  ring

lemma sum_collTriples (hM : 0 < M) :
    ∑ f : Fin N → Fin M, (collTriples f : ℝ) = (N.choose 3 : ℝ) * ((M : ℝ) ^ N / (M : ℝ) ^ 2) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  simp_rw [collTriples_eq]
  rw [Finset.sum_comm]
  have : ∀ t ∈ tripleSet N, ∑ f : Fin N → Fin M,
      (if f t.1 = f t.2.1 ∧ f t.2.1 = f t.2.2 then (1 : ℝ) else 0) = (M : ℝ) ^ N / (M : ℝ) ^ 2 := by
    intro t ht
    simp only [tripleSet, mem_filter, mem_univ, true_and] at ht
    obtain ⟨h1, h2⟩ := ht
    rw [Finset.sum_boole, eq_div_iff (by positivity)]
    exact count3 h1.ne (h1.trans h2).ne h2.ne
  rw [Finset.sum_congr rfl this]
  simp [card_tripleSet]

lemma sum_sub_sq (A : ℝ) :
    ∑ f : Fin N → Fin M, ((collPairs f : ℝ) - A) ^ 2 =
      ∑ f : Fin N → Fin M, (collPairs f : ℝ) ^ 2 - 2 * A * ∑ f : Fin N → Fin M, (collPairs f : ℝ) +
        (M : ℝ) ^ N * A ^ 2 := by
  have : ∀ f : Fin N → Fin M, ((collPairs f : ℝ) - A) ^ 2 =
      (collPairs f : ℝ) ^ 2 - (2 * A) * (collPairs f : ℝ) + A ^ 2 := fun f => by ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, card_fun_sum]

theorem collPairs_mean (N M : ℕ) (hM : 0 < M) :
    expFun N M (fun f => (collPairs f : ℝ)) = (N.choose 2 : ℝ) / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold expFun
  rw [sum_collPairs hM]
  field_simp

theorem collPairs_sq_mean (N M : ℕ) (hM : 0 < M) :
    expFun N M (fun f => (collPairs f : ℝ) ^ 2) =
      (N.choose 2 : ℝ) / M + ((N.choose 2 : ℝ) ^ 2 - (N.choose 2 : ℝ)) / (M : ℝ) ^ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold expFun
  rw [sum_collPairs_sq hM]
  field_simp
  ring

theorem collPairs_var (N M : ℕ) (hM : 0 < M) :
    expFun N M (fun f => ((collPairs f : ℝ) - (N.choose 2 : ℝ) / M) ^ 2) ≤ (N.choose 2 : ℝ) / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hc : (0 : ℝ) < (M : ℝ) ^ N := by positivity
  unfold expFun
  rw [div_le_iff₀ hc, sum_sub_sq _, sum_collPairs hM, sum_collPairs_sq hM]
  have hA : (0 : ℝ) ≤ (N.choose 2 : ℝ) := Nat.cast_nonneg _
  have hpos : 0 ≤ (M : ℝ) ^ N * (N.choose 2 : ℝ) / (M : ℝ) ^ 2 := by positivity
  have hval : (N.choose 2 : ℝ) ^ 2 * ((M : ℝ) ^ N / (M : ℝ) ^ 2) + (N.choose 2 : ℝ) * ((M : ℝ) ^ N / M)
        - (N.choose 2 : ℝ) * ((M : ℝ) ^ N / (M : ℝ) ^ 2) -
        2 * ((N.choose 2 : ℝ) / M) * ((N.choose 2 : ℝ) * ((M : ℝ) ^ N / M)) +
        (M : ℝ) ^ N * ((N.choose 2 : ℝ) / M) ^ 2 =
      (N.choose 2 : ℝ) / M * (M : ℝ) ^ N - (M : ℝ) ^ N * (N.choose 2 : ℝ) / (M : ℝ) ^ 2 := by
    field_simp
    ring
  rw [hval]
  linarith

theorem collTriples_mean (N M : ℕ) (hM : 0 < M) :
    expFun N M (fun f => (collTriples f : ℝ)) = (N.choose 3 : ℝ) / (M : ℝ) ^ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold expFun
  rw [sum_collTriples hM]
  field_simp

theorem collTriples_mean_le (N M : ℕ) (hM : 0 < M) :
    expFun N M (fun f => (collTriples f : ℝ)) ≤ (N : ℝ) ^ 3 / (M : ℝ) ^ 2 := by
  rw [collTriples_mean N M hM]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have : (N.choose 3 : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast Nat.choose_le_pow N 3
  gcongr

/-- Non-vacuity: `N = 3`, `M = 2` gives mean `3/2` and `E[triples] = 1/4`. -/
theorem moments_content : expFun 3 2 (fun f => (collPairs f : ℝ)) = 3 / 2 ∧
    expFun 3 2 (fun f => (collTriples f : ℝ)) = 1 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [collPairs_mean 3 2 (by norm_num)]; norm_num [Nat.choose]
  · rw [collTriples_mean 3 2 (by norm_num)]; norm_num [Nat.choose]

/-- Failing case: the second moment exceeds the square of the mean, so the variance is positive (`N = M = 2`). -/
theorem moments_needs_variance : ¬ expFun 2 2 (fun f => (collPairs f : ℝ) ^ 2) ≤ (((2:ℕ).choose 2 : ℝ) / 2) ^ 2 := by
  rw [collPairs_sq_mean 2 2 (by norm_num)]
  norm_num [Nat.choose]

end Moments

end Targets
