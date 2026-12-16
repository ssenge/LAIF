import Mathlib
import SimonHCTR.Tail

/-! Lemma 6: tails of Delta, Phi and the cross differential for uniform permutations of `GF(2)^n`.

Source: Lemma 6 (tails of the differential, the fixed-point profile and the cross differential
for uniform permutations), section 4 of the public summary.

DEPENDENCIES USED: none. Only `SimonHCTR.Tail` (numerical tail bounds) is imported.

STATEMENTS (counts over all `(2^n)!` permutations, `V = GF(2)^n = Fin n → ZMod 2`):
* `HctrA.delta_tail`: `1 ≤ m`, `4 m ≤ 2^n` imply
    `#{π | 2m ≤ Delta π} * m! ≤ 2^(2n) * (2^n)!`.
* `HctrA.phi_tail`: same hypotheses imply `#{π | m ≤ Phi π} * m! ≤ 2^(n+m) * (2^n)!`.
* `HctrA.cross_tail`: same hypotheses imply
    `#{(π, π') | m ≤ Cross π π'} * m! ≤ 2^(2n+m) * ((2^n)!)^2`.
The hypothesis `4 m ≤ 2^n` is `m ≤ 2^(n-2)` for `n ≥ 2`; for `n < 2` it has no solution with `m ≥ 1`.
Here `Delta π = max_{a ≠ 0, b} #{y | π y + π (y+a) = b}`, `Phi π = max_v #{y | y + π y = v}`,
`Cross π π' = max_{k, μ} #{q | π q + π' (q+k) = μ}`.
Probability forms: `delta_tail_prob`, `phi_tail_prob`, `cross_tail_prob`.
Numbers at `n = 128`: `delta_tail_128`, `phi_tail_128`, `cross_tail_128`.
Non-vacuity: `hyp_satisfiable`, `delta_tail_event_nonempty`, `phi_tail_event_nonempty`,
`cross_tail_event_nonempty`.
No hypothesis of the kind `def Name : Prop` is needed: every step is proved.
-/

open Finset

namespace HctrA

section Prescribed
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- The number of points outside a finset is `card V` minus its size. -/
theorem card_notmem {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V) :
    Fintype.card {y : V // y ∉ s} = Fintype.card V - s.card := by
  rw [Fintype.card_subtype]
  have : (univ.filter fun y : V => y ∉ s) = univ \ s := by ext; simp
  rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

/-- Permutations with prescribed values at `card ι` distinct points, with distinct prescribed
values: there are at most `(card V - card ι)!` of them. -/
theorem card_perm_prescribed {ι : Type*} [Fintype ι] (x z : ι → V)
    (hx : Function.Injective x) (hz : Function.Injective z) :
    (univ.filter fun π : Equiv.Perm V => ∀ j, π (x j) = z j).card
      ≤ (Fintype.card V - Fintype.card ι).factorial := by
  classical
  let sx : Finset V := univ.image x
  let sz : Finset V := univ.image z
  have hsx : sx.card = Fintype.card ι := by
    simp only [sx]; rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
  have hsz : sz.card = Fintype.card ι := by
    simp only [sz]; rw [Finset.card_image_of_injective _ hz, Finset.card_univ]
  let D := {y : V // y ∉ sx}
  let E := {v : V // v ∉ sz}
  have hD : Fintype.card D = Fintype.card V - Fintype.card ι := by
    simp only [D]; rw [card_notmem, hsx]
  have hE : Fintype.card E = Fintype.card V - Fintype.card ι := by
    simp only [E]; rw [card_notmem, hsz]
  -- restriction map
  let F : {π : Equiv.Perm V // ∀ j, π (x j) = z j} → (D ↪ E) := fun π =>
    ⟨fun d => ⟨π.1 d.1, by
      intro h
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      apply d.2
      have : π.1 d.1 = π.1 (x j) := by rw [π.2 j]; exact hj.symm
      have := π.1.injective this
      rw [this]; exact Finset.mem_image_of_mem _ (mem_univ _)⟩, by
      intro d e h
      apply Subtype.ext
      exact π.1.injective (congrArg Subtype.val h)⟩
  have hF : Function.Injective F := by
    intro π π' h
    apply Subtype.ext
    apply Equiv.ext
    intro y
    by_cases hy : y ∈ sx
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      rw [π.2 j, π'.2 j]
    · have := congrArg (fun e : D ↪ E => (e ⟨y, hy⟩).1) h
      exact this
  have h1 := Fintype.card_le_of_injective F hF
  rw [Fintype.card_subtype] at h1
  rw [Fintype.card_embedding_eq, hD, hE, Nat.descFactorial_self] at h1
  exact h1


end Prescribed

section Tuples
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- The `m` pairs `{f i, f i + a}` are pairwise disjoint. -/
def PairGood (a : V) {m : ℕ} (f : Fin m → V) : Prop :=
  ∀ i j, i ≠ j → f i ≠ f j ∧ f i ≠ f j + a

open Classical in
/-- Ordered tuples of points of `S` with pairwise disjoint pairs. -/
noncomputable def goodTuples (a : V) (S : Finset V) (m : ℕ) : Finset (Fin m → V) :=
  (Fintype.piFinset fun _ : Fin m => S).filter (PairGood a)

variable (h2 : ∀ v : V, v + v = 0)
include h2

/-- In characteristic two, `x = y + a ↔ y = x + a`. -/
theorem add_eq_iff (a x y : V) : x = y + a ↔ y = x + a := by
  constructor
  · rintro rfl; rw [add_assoc, h2, add_zero]
  · rintro rfl; rw [add_assoc, h2, add_zero]

/-- Extending a tuple of disjoint pairs by one point. -/
theorem pairGood_cons {m : ℕ} (a v : V) (g : Fin m → V) :
    PairGood a (Fin.cons v g : Fin (m + 1) → V) ↔ PairGood a g ∧ ∀ j, v ≠ g j ∧ v ≠ g j + a := by
  have e := add_eq_iff h2 a
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · have := h i.succ j.succ (fun h' => hij (Fin.succ_injective _ h'))
      simpa using this
    · have := h 0 j.succ (Fin.succ_ne_zero j).symm
      simpa using this
  · rintro ⟨hg, hv⟩ i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j' => simpa using hv j'
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        have := hv i'
        simp only [Fin.cons_succ, Fin.cons_zero]
        refine ⟨fun h => this.1 h.symm, fun h => this.2 ?_⟩
        exact ((e _ _).1 h)
      | succ j' =>
        have : i' ≠ j' := fun h => hij (by rw [h])
        simpa using hg i' j' this

/-- The number of ordered tuples of `m` points of `S` (a union of pairs `{y, y+a}`) with
pairwise disjoint pairs is `∏_{i<m} (|S| - 2 i)`. -/
theorem card_goodTuples (a : V) (ha : a ≠ 0) (S : Finset V) (hS : ∀ y ∈ S, y + a ∈ S) (m : ℕ) :
    (goodTuples a S m).card = ∏ i ∈ range m, (S.card - 2 * i) := by
  classical
  induction m with
  | zero =>
    have : ∀ f : Fin 0 → V, PairGood a f := fun f i => i.elim0
    simp [goodTuples, Finset.filter_true_of_mem (fun f _ => this f)]
  | succ m ih =>
    have key : ∀ g ∈ goodTuples a S m,
        (((goodTuples a S (m + 1)).filter fun f => Fin.tail f = g)).card = S.card - 2 * m := by
      intro g hg
      simp only [goodTuples, Finset.mem_filter, Fintype.mem_piFinset] at hg
      obtain ⟨hgS, hgg⟩ := hg
      let T : Finset V := S \ (univ.image g ∪ univ.image (fun i => g i + a))
      have hdisj : Disjoint (univ.image g) (univ.image (fun i => g i + a)) := by
        rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hv'
        by_cases hij : j = i
        · subst hij
          exact ha (by simpa using hj)
        · exact (hgg i j (Ne.symm hij)).2 hj.symm
      have hinj1 : Function.Injective g := by
        intro i j hij
        by_contra hne
        exact (hgg i j hne).1 hij
      have hinj2 : Function.Injective (fun i => g i + a) := by
        intro i j hij
        exact hinj1 (add_right_cancel hij)
      have hsub : (univ.image g ∪ univ.image (fun i => g i + a)) ⊆ S := by
        intro v hv
        rcases Finset.mem_union.1 hv with hv | hv
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv; exact hgS i
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv; exact hS _ (hgS i)
      have hTcard : T.card = S.card - 2 * m := by
        simp only [T]
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
        simp; ring_nf
      rw [← hTcard]
      symm
      apply Finset.card_bij (fun v _ => (Fin.cons v g : Fin (m + 1) → V))
      · intro v hv
        simp only [T, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, mem_univ, true_and,
          not_or, not_exists] at hv
        simp only [goodTuples, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hv.1
          · simpa using hgS j
        · rw [pairGood_cons h2]
          refine ⟨hgg, fun j => ⟨fun h => hv.2.1 j h.symm, fun h => hv.2.2 j h.symm⟩⟩
        · simp
      · intro v hv w hw h
        have := congrArg (fun f : Fin (m + 1) → V => f 0) h
        simpa using this
      · intro f hf
        simp only [goodTuples, Finset.mem_filter, Fintype.mem_piFinset] at hf
        obtain ⟨⟨hfS, hfg⟩, htail⟩ := hf
        have hf' : f = Fin.cons (f 0) g := by rw [← htail]; exact (Fin.cons_self_tail f).symm
        refine ⟨f 0, ?_, hf'.symm⟩
        rw [hf', pairGood_cons h2] at hfg
        simp only [T, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, mem_univ, true_and,
          not_or, not_exists]
        refine ⟨hfS 0, fun j hj => (hfg.2 j).1 hj.symm, fun j hj => (hfg.2 j).2 hj.symm⟩
    have hmem : ∀ f ∈ goodTuples a S (m + 1), Fin.tail f ∈ goodTuples a S m := by
      intro f hf
      simp only [goodTuples, Finset.mem_filter, Fintype.mem_piFinset] at hf ⊢
      obtain ⟨hfS, hfg⟩ := hf
      have hf' : f = Fin.cons (f 0) (Fin.tail f) := (Fin.cons_self_tail f).symm
      rw [hf', pairGood_cons h2] at hfg
      exact ⟨fun i => hfS i.succ, hfg.1⟩
    rw [Finset.card_eq_sum_card_fiberwise hmem, Finset.sum_congr rfl key, Finset.sum_const, smul_eq_mul,
      ih, Finset.prod_range_succ]

end Tuples

/-- `(∏_{i<m} (N - 2 i))^2 ≤ 2^m * N.descFactorial (2 m)` for `2 m ≤ N`. -/
theorem prod_sq_le (N m : ℕ) (hm : 2 * m ≤ N) :
    (∏ i ∈ range m, (N - 2 * i)) ^ 2 ≤ 2 ^ m * N.descFactorial (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (by omega)
    obtain ⟨r, hr⟩ : ∃ r, N = 2 * m + 2 + r := ⟨N - (2 * m + 2), by omega⟩
    have e1 : N - 2 * m = r + 2 := by omega
    have e2 : N - (2 * m + 1) = r + 1 := by omega
    have hd : N.descFactorial (2 * (m + 1)) = (r + 1) * ((r + 2) * N.descFactorial (2 * m)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.descFactorial_succ, e2,
        Nat.descFactorial_succ, e1]
    rw [Finset.prod_range_succ, hd, mul_pow, e1]
    set P := ∏ i ∈ range m, (N - 2 * i)
    set D := N.descFactorial (2 * m)
    calc P ^ 2 * (r + 2) ^ 2 ≤ (2 ^ m * D) * (r + 2) ^ 2 := Nat.mul_le_mul_right _ ih
      _ ≤ 2 ^ (m + 1) * ((r + 1) * ((r + 2) * D)) := by
        rw [pow_succ]
        have : (r + 2) ≤ 2 * (r + 1) := by omega
        calc 2 ^ m * D * (r + 2) ^ 2 = 2 ^ m * D * (r + 2) * (r + 2) := by ring
          _ ≤ 2 ^ m * D * (r + 2) * (2 * (r + 1)) := Nat.mul_le_mul_left _ this
          _ = 2 ^ m * 2 * ((r + 1) * ((r + 2) * D)) := by ring

/-- `2^m * m! ≤ ∏_{i<m} (s - 2 i)` for `2 m ≤ s`. -/
theorem two_pow_mul_factorial_le (m s : ℕ) (hs : 2 * m ≤ s) :
    2 ^ m * m.factorial ≤ ∏ i ∈ range m, (s - 2 * i) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ' _ m]
    have h1 := ih (s - 2) (by omega)
    have : ∏ i ∈ range m, (s - 2 * (i + 1)) = ∏ i ∈ range m, (s - 2 - 2 * i) := by
      apply Finset.prod_congr rfl; intro i _; omega
    rw [this, Nat.factorial_succ]
    calc 2 ^ (m + 1) * ((m + 1) * m.factorial) = (2 * (m + 1)) * (2 ^ m * m.factorial) := by ring
      _ ≤ s * ∏ i ∈ range m, (s - 2 - 2 * i) := Nat.mul_le_mul (by omega) h1
      _ = _ := by simp [mul_comm]


section Delta
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- `#{y | π y + π (y + a) = b}`. -/
def diffCount (π : Equiv.Perm V) (a b : V) : ℕ :=
  (univ.filter fun y => π y + π (y + a) = b).card

variable (h2 : ∀ v : V, v + v = 0)
include h2

/-- For fixed `a ≠ 0` and `b ≠ 0`, the permutations with at least `2m` solutions of
`π y + π (y+a) = b` number at most `(N)!/m!`, where `N = card V` and `2 m ≤ N`. -/
theorem card_delta_pair (a b : V) (ha : a ≠ 0) (hb : b ≠ 0) (m : ℕ)
    (hm : 2 * m ≤ Fintype.card V) :
    (univ.filter fun π : Equiv.Perm V => 2 * m ≤ diffCount π a b).card * m.factorial
      ≤ (Fintype.card V).factorial := by
  classical
  set N := Fintype.card V with hN
  let Y := goodTuples a (univ : Finset V) m
  let B := univ.filter fun π : Equiv.Perm V => 2 * m ≤ diffCount π a b
  let r : Equiv.Perm V → (Fin m → V) → Prop := fun π f => ∀ i, π (f i) + π (f i + a) = b
  have hYcard : Y.card = ∏ i ∈ range m, (N - 2 * i) := by
    simp only [Y]
    rw [card_goodTuples h2 a ha univ (fun _ _ => mem_univ _) m, Finset.card_univ]
  have hlow : ∀ π ∈ B, 2 ^ m * m.factorial ≤ #(Y.bipartiteAbove r π) := by
    intro π hπ
    simp only [B, Finset.mem_filter, mem_univ, true_and] at hπ
    let S : Finset V := univ.filter fun y => π y + π (y + a) = b
    have hSc : ∀ y ∈ S, y + a ∈ S := by
      intro y hy
      simp only [S, Finset.mem_filter, mem_univ, true_and] at hy ⊢
      rw [add_assoc, h2, add_zero, add_comm]; exact hy
    have hEq : Y.bipartiteAbove r π = goodTuples a S m := by
      ext f
      simp only [Y, Finset.bipartiteAbove, goodTuples, Finset.mem_filter, Fintype.mem_piFinset,
        mem_univ, implies_true, true_and, S, r]
      constructor
      · rintro ⟨hg, hr⟩
        exact ⟨fun i => hr i, hg⟩
      · rintro ⟨hr, hg⟩
        exact ⟨hg, fun i => hr i⟩
    rw [hEq, card_goodTuples h2 a ha S hSc m]
    exact two_pow_mul_factorial_le m _ hπ
  have hup : ∀ f ∈ Y, #(B.bipartiteBelow r f) ≤ (∏ i ∈ range m, (N - 2 * i)) * (N - 2 * m).factorial := by
    intro f hf
    simp only [Y, goodTuples, Finset.mem_filter, Fintype.mem_piFinset] at hf
    have hfg := hf.2
    let x : Fin m ⊕ Fin m → V := Sum.elim f (fun i => f i + a)
    have hx : Function.Injective x := by
      intro p q hpq
      rcases p with i | i <;> rcases q with j | j <;> simp only [x, Sum.elim_inl, Sum.elim_inr] at hpq
      · by_contra hne
        exact (hfg i j (fun h => hne (by rw [h]))).1 hpq
      · by_cases hij : i = j
        · subst hij; exact absurd (by simpa using hpq) ha
        · exact ((hfg i j hij).2 hpq).elim
      · by_cases hij : i = j
        · subst hij; exact absurd (by simpa using hpq.symm) ha
        · exact ((hfg j i (Ne.symm hij)).2 hpq.symm).elim
      · have := add_right_cancel hpq
        by_contra hne
        exact (hfg i j (fun h => hne (by rw [h]))).1 this
    have hsub : B.bipartiteBelow r f ⊆ (goodTuples b (univ : Finset V) m).biUnion
        (fun g => univ.filter fun π : Equiv.Perm V =>
          ∀ j, π (x j) = (Sum.elim g (fun i => g i + b) : Fin m ⊕ Fin m → V) j) := by
      intro π hπ
      simp only [Finset.bipartiteBelow, B, Finset.mem_filter, mem_univ, true_and, r] at hπ
      have hrel : ∀ i, π (f i + a) = π (f i) + b := by
        intro i
        have := hπ.2 i
        rw [← this, ← add_assoc, h2, zero_add]
      simp only [Finset.mem_biUnion]
      refine ⟨fun i => π (f i), ?_, ?_⟩
      · simp only [goodTuples, Finset.mem_filter, Fintype.mem_piFinset, mem_univ, implies_true,
          true_and]
        intro i j hij
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := π.injective h
          exact (hfg i j hij).1 this
        · have h' : π (f i) = π (f j + a) := by rw [hrel j]; exact h
          have := π.injective h'
          exact (hfg i j hij).2 this
      · simp only [Finset.mem_filter, mem_univ, true_and]
        intro j
        rcases j with i | i
        · rfl
        · exact hrel i
    calc #(B.bipartiteBelow r f)
        ≤ #((goodTuples b (univ : Finset V) m).biUnion
          (fun g => univ.filter fun π : Equiv.Perm V =>
            ∀ j, π (x j) = (Sum.elim g (fun i => g i + b) : Fin m ⊕ Fin m → V) j)) :=
          Finset.card_le_card hsub
      _ ≤ ∑ g ∈ goodTuples b (univ : Finset V) m, (N - 2 * m).factorial := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g hg => ?_)
          simp only [goodTuples, Finset.mem_filter, Fintype.mem_piFinset] at hg
          have hz : Function.Injective
              (Sum.elim g (fun i => g i + b) : Fin m ⊕ Fin m → V) := by
            intro p q hpq
            rcases p with i | i <;> rcases q with j | j <;>
              simp only [Sum.elim_inl, Sum.elim_inr] at hpq
            · by_contra hne
              exact (hg.2 i j (fun h => hne (by rw [h]))).1 hpq
            · by_cases hij : i = j
              · subst hij; exact absurd (by simpa using hpq) hb
              · exact ((hg.2 i j hij).2 hpq).elim
            · by_cases hij : i = j
              · subst hij; exact absurd (by simpa using hpq.symm) hb
              · exact ((hg.2 j i (Ne.symm hij)).2 hpq.symm).elim
            · have := add_right_cancel hpq
              by_contra hne
              exact (hg.2 i j (fun h => hne (by rw [h]))).1 this
          have := card_perm_prescribed x _ hx hz
          simpa [Fintype.card_sum, Fintype.card_fin, two_mul, hN] using this
      _ = (∏ i ∈ range m, (N - 2 * i)) * (N - 2 * m).factorial := by
          rw [Finset.sum_const, smul_eq_mul]
          congr 1
          rw [card_goodTuples h2 b hb univ (fun _ _ => mem_univ _) m, Finset.card_univ]
  have hdc := Finset.card_mul_le_card_mul r hlow hup
  have h3 : (∏ i ∈ range m, (N - 2 * i)) ^ 2 ≤ 2 ^ m * N.descFactorial (2 * m) := prod_sq_le N m hm
  have h4 : (N - 2 * m).factorial * N.descFactorial (2 * m) = N.factorial :=
    Nat.factorial_mul_descFactorial hm
  rw [hYcard] at hdc
  have h5 : #B * (2 ^ m * m.factorial) ≤ 2 ^ m * N.factorial := by
    calc #B * (2 ^ m * m.factorial)
        ≤ (∏ i ∈ range m, (N - 2 * i)) * ((∏ i ∈ range m, (N - 2 * i)) * (N - 2 * m).factorial) := hdc
      _ = (∏ i ∈ range m, (N - 2 * i)) ^ 2 * (N - 2 * m).factorial := by ring
      _ ≤ (2 ^ m * N.descFactorial (2 * m)) * (N - 2 * m).factorial :=
          Nat.mul_le_mul_right _ h3
      _ = 2 ^ m * N.factorial := by rw [← h4]; ring
  have h6 : 2 ^ m * (#B * m.factorial) ≤ 2 ^ m * N.factorial := by
    calc 2 ^ m * (#B * m.factorial) = #B * (2 ^ m * m.factorial) := by ring
      _ ≤ _ := h5
  exact Nat.le_of_mul_le_mul_left h6 (by positivity)

end Delta

section PhiCross
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- `#{y | y + π y = v}`. -/
def fixCount (π : Equiv.Perm V) (v : V) : ℕ :=
  (univ.filter fun y => y + π y = v).card

/-- `#{q | π q + π' (q + k) = μ}`. -/
def crossCount (π π' : Equiv.Perm V) (k μ : V) : ℕ :=
  (univ.filter fun q => π q + π' (q + k) = μ).card

/-- A finset with at least `m` points carries at least `m!` embeddings of `Fin m`. -/
theorem factorial_le_card_emb (S : Finset V) (m : ℕ) (hm : m ≤ S.card) :
    m.factorial ≤ (univ.filter fun e : Fin m ↪ V => ∀ i, e i ∈ S).card := by
  classical
  have h1 : Fintype.card (Fin m ↪ S) ≤ (univ.filter fun e : Fin m ↪ V => ∀ i, e i ∈ S).card := by
    apply Finset.card_le_card_of_injOn (fun e => e.trans (Function.Embedding.subtype _))
    · intro e _
      simp only [Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        Function.Embedding.trans_apply, Function.Embedding.coe_subtype]
      exact fun i => (e i).2
    · intro e _ e' _ h
      ext i
      have := congrArg (fun f : Fin m ↪ V => f i) h
      exact this
  refine le_trans ?_ h1
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hm)

variable (h2 : ∀ v : V, v + v = 0)
include h2

/-- For fixed `v`, the permutations with at least `m` points `y` with `y + π y = v` number at
most `N!/m!`. -/
theorem card_phi_pair (v : V) (m : ℕ) (hm : m ≤ Fintype.card V) :
    (univ.filter fun π : Equiv.Perm V => m ≤ fixCount π v).card * m.factorial
      ≤ (Fintype.card V).factorial := by
  classical
  set N := Fintype.card V with hN
  let Y : Finset (Fin m ↪ V) := univ
  let B := univ.filter fun π : Equiv.Perm V => m ≤ fixCount π v
  let r : Equiv.Perm V → (Fin m ↪ V) → Prop := fun π e => ∀ i, e i + π (e i) = v
  have hlow : ∀ π ∈ B, m.factorial ≤ #(Y.bipartiteAbove r π) := by
    intro π hπ
    simp only [B, Finset.mem_filter, mem_univ, true_and] at hπ
    have : Y.bipartiteAbove r π = univ.filter fun e : Fin m ↪ V =>
        ∀ i, e i ∈ (univ.filter fun y => y + π y = v) := by
      ext e; simp [Finset.bipartiteAbove, Y, r]
    rw [this]
    exact factorial_le_card_emb _ m hπ
  have hup : ∀ e ∈ Y, #(B.bipartiteBelow r e) ≤ (N - m).factorial := by
    intro e _
    have hsub : B.bipartiteBelow r e ⊆ univ.filter fun π : Equiv.Perm V =>
        ∀ j, π ((e : Fin m → V) j) = (fun i => e i + v) j := by
      intro π hπ
      simp only [Finset.bipartiteBelow, B, Finset.mem_filter, mem_univ, true_and, r] at hπ
      simp only [Finset.mem_filter, mem_univ, true_and]
      intro j
      have := hπ.2 j
      rw [← this, ← add_assoc, h2, zero_add]
    refine (Finset.card_le_card hsub).trans ?_
    have := card_perm_prescribed (V := V) (fun j => e j) (fun i => e i + v) e.injective
      (fun i j h => e.injective (add_right_cancel h))
    convert this using 2 <;> first | (ext; simp) | simp [hN]
  have hdc := Finset.card_mul_le_card_mul r hlow hup
  have hY : Y.card = N.descFactorial m := by
    simp [Y, Fintype.card_embedding_eq, hN]
  rw [hY] at hdc
  have h4 : (N - m).factorial * N.descFactorial m = N.factorial := Nat.factorial_mul_descFactorial hm
  calc #B * m.factorial ≤ N.descFactorial m * (N - m).factorial := hdc
    _ = N.factorial := by rw [← h4]; ring

/-- For fixed `k, μ`, the pairs of permutations with at least `m` points `q` with
`π q + π' (q+k) = μ` number at most `(N!)^2/m!`. -/
theorem card_cross_pair (k μ : V) (m : ℕ) (hm : m ≤ Fintype.card V) :
    (univ.filter fun p : Equiv.Perm V × Equiv.Perm V => m ≤ crossCount p.1 p.2 k μ).card
        * m.factorial ≤ (Fintype.card V).factorial * (Fintype.card V).factorial := by
  classical
  set N := Fintype.card V with hN
  let Y : Finset (Fin m ↪ V) := univ
  let B := univ.filter fun p : Equiv.Perm V × Equiv.Perm V => m ≤ crossCount p.1 p.2 k μ
  let r : Equiv.Perm V × Equiv.Perm V → (Fin m ↪ V) → Prop :=
    fun p e => ∀ i, p.1 (e i) + p.2 (e i + k) = μ
  have hlow : ∀ p ∈ B, m.factorial ≤ #(Y.bipartiteAbove r p) := by
    intro p hp
    simp only [B, Finset.mem_filter, mem_univ, true_and] at hp
    have : Y.bipartiteAbove r p = univ.filter fun e : Fin m ↪ V =>
        ∀ i, e i ∈ (univ.filter fun q => p.1 q + p.2 (q + k) = μ) := by
      ext e; simp [Finset.bipartiteAbove, Y, r]
    rw [this]
    exact factorial_le_card_emb _ m hp
  have hup : ∀ e ∈ Y, #(B.bipartiteBelow r e) ≤ N.factorial * (N - m).factorial := by
    intro e _
    have hsub : B.bipartiteBelow r e ⊆
        (univ : Finset (Equiv.Perm V)).biUnion fun π =>
          (univ.filter fun π' : Equiv.Perm V =>
            ∀ j, π' ((fun i => e i + k) j) = (fun i => π (e i) + μ) j).image fun π' => (π, π') := by
      intro p hp
      simp only [Finset.bipartiteBelow, B, Finset.mem_filter, mem_univ, true_and, r] at hp
      simp only [Finset.mem_biUnion, mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
      refine ⟨p.1, p.2, fun j => ?_, rfl⟩
      have := hp.2 j
      rw [← this, ← add_assoc, h2, zero_add]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ π : Equiv.Perm V, #((univ.filter fun π' : Equiv.Perm V =>
            ∀ j, π' ((fun i => e i + k) j) = (fun i => π (e i) + μ) j).image fun π' => (π, π'))
        ≤ ∑ π : Equiv.Perm V, (N - m).factorial := by
          refine Finset.sum_le_sum fun π _ => ?_
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.injEq _ _ _ _ ▸ h).2)]
          have := card_perm_prescribed (V := V) (fun i => e i + k) (fun i => π (e i) + μ)
            (fun i j h => e.injective (add_right_cancel h))
            (fun i j h => e.injective (π.injective (add_right_cancel h)))
          convert this using 2 <;> first | (ext; simp) | simp [hN]
      _ = N.factorial * (N - m).factorial := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
  have hdc := Finset.card_mul_le_card_mul r hlow hup
  have hY : Y.card = N.descFactorial m := by
    simp [Y, Fintype.card_embedding_eq, hN]
  rw [hY] at hdc
  have h4 : (N - m).factorial * N.descFactorial m = N.factorial := Nat.factorial_mul_descFactorial hm
  calc #B * m.factorial ≤ N.descFactorial m * (N.factorial * (N - m).factorial) := hdc
    _ = N.factorial * N.factorial := by rw [← h4]; ring

end PhiCross

/-! ### Main objects over `GF(2)^n` -/

/-- The vector space `GF(2)^n`. -/
abbrev Vec (n : ℕ) : Type := Fin n → ZMod 2

/-- `GF(2)^n` has `2^n` elements. -/
theorem vec_card (n : ℕ) : Fintype.card (Vec n) = 2 ^ n := by
  simp [Vec, ZMod.card]

/-- `GF(2)^n` has characteristic two. -/
theorem vec_two (n : ℕ) : ∀ v : Vec n, v + v = 0 := by
  intro v; funext i
  simp [CharTwo.add_self_eq_zero]

section Defs
variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- `Delta π = max over a ≠ 0 and b of #{y | π y + π (y + a) = b}`. -/
def Delta (π : Equiv.Perm V) : ℕ :=
  ((univ.filter fun a : V => a ≠ 0) ×ˢ (univ : Finset V)).sup fun p => diffCount π p.1 p.2

/-- `Phi π = max over v of #{y | y + π y = v}`. -/
def Phi (π : Equiv.Perm V) : ℕ := (univ : Finset V).sup fun v => fixCount π v

/-- `Cross π π' = max over k and μ of #{q | π q + π' (q + k) = μ}`. -/
def Cross (π π' : Equiv.Perm V) : ℕ :=
  ((univ : Finset V) ×ˢ (univ : Finset V)).sup fun p => crossCount π π' p.1 p.2

variable (h2 : ∀ v : V, v + v = 0)
include h2

/-- For `a ≠ 0` the equation `π y + π (y+a) = 0` has no solution. -/
theorem diffCount_zero_right (π : Equiv.Perm V) (a : V) (ha : a ≠ 0) : diffCount π a 0 = 0 := by
  unfold diffCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ h
  have h' : π y = π (y + a) := by
    have := congrArg (fun t => t + π (y + a)) h
    simp only [add_assoc, h2, add_zero, zero_add] at this
    exact this
  have := π.injective h'
  exact ha (by simpa using this.symm)

/-- Union bound over `(a, b)` for the differential. -/
theorem delta_tail_gen (m : ℕ) (hm1 : 1 ≤ m) (hm2 : 2 * m ≤ Fintype.card V) :
    (univ.filter fun π : Equiv.Perm V => 2 * m ≤ Delta π).card * m.factorial
      ≤ Fintype.card V * Fintype.card V * (Fintype.card V).factorial := by
  classical
  set N := Fintype.card V
  let I : Finset (V × V) := (univ.filter fun a : V => a ≠ 0) ×ˢ (univ.filter fun b : V => b ≠ 0)
  have hsub : (univ.filter fun π : Equiv.Perm V => 2 * m ≤ Delta π) ⊆
      I.biUnion fun p => univ.filter fun π : Equiv.Perm V => 2 * m ≤ diffCount π p.1 p.2 := by
    intro π hπ
    simp only [Finset.mem_filter, mem_univ, true_and] at hπ
    unfold Delta at hπ
    rw [Finset.le_sup_iff (by rw [bot_eq_zero]; omega)] at hπ
    obtain ⟨⟨a, b⟩, hab, hle⟩ := hπ
    simp only [Finset.mem_product, Finset.mem_filter, mem_univ, true_and] at hab
    simp only [Finset.mem_biUnion, I, Finset.mem_product, Finset.mem_filter, mem_univ, true_and]
    refine ⟨(a, b), ⟨hab.1, ?_⟩, hle⟩
    rintro rfl
    have := diffCount_zero_right h2 π a hab.1
    have hle' : 2 * m ≤ diffCount π a 0 := hle
    omega
  have hI : I.card ≤ N * N := by
    simp only [I, Finset.card_product]
    exact Nat.mul_le_mul (le_trans (Finset.card_filter_le _ _) (by simp [N]))
      (le_trans (Finset.card_filter_le _ _) (by simp [N]))
  calc _ ≤ (I.biUnion fun p => univ.filter fun π : Equiv.Perm V => 2 * m ≤ diffCount π p.1 p.2).card
        * m.factorial := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ p ∈ I, (univ.filter fun π : Equiv.Perm V => 2 * m ≤ diffCount π p.1 p.2).card)
        * m.factorial := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p ∈ I, (univ.filter fun π : Equiv.Perm V => 2 * m ≤ diffCount π p.1 p.2).card
        * m.factorial := Finset.sum_mul _ _ _
    _ ≤ ∑ p ∈ I, N.factorial := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [I, Finset.mem_product, Finset.mem_filter, mem_univ, true_and] at hp
        exact card_delta_pair h2 p.1 p.2 hp.1 hp.2 m hm2
    _ = I.card * N.factorial := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N * N * N.factorial := Nat.mul_le_mul_right _ hI

/-- Union bound for the fixed-point profile. -/
theorem phi_tail_gen (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ Fintype.card V) :
    (univ.filter fun π : Equiv.Perm V => m ≤ Phi π).card * m.factorial
      ≤ Fintype.card V * (Fintype.card V).factorial := by
  classical
  set N := Fintype.card V
  have hsub : (univ.filter fun π : Equiv.Perm V => m ≤ Phi π) ⊆
      (univ : Finset V).biUnion fun v => univ.filter fun π : Equiv.Perm V => m ≤ fixCount π v := by
    intro π hπ
    simp only [Finset.mem_filter, mem_univ, true_and] at hπ
    unfold Phi at hπ
    rw [Finset.le_sup_iff (by rw [bot_eq_zero]; omega)] at hπ
    obtain ⟨v, -, hle⟩ := hπ
    simp only [Finset.mem_biUnion, mem_univ, Finset.mem_filter, true_and]
    exact ⟨v, hle⟩
  calc _ ≤ ((univ : Finset V).biUnion fun v => univ.filter fun π : Equiv.Perm V => m ≤ fixCount π v).card
        * m.factorial := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ v : V, (univ.filter fun π : Equiv.Perm V => m ≤ fixCount π v).card) * m.factorial :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ v : V, (univ.filter fun π : Equiv.Perm V => m ≤ fixCount π v).card * m.factorial :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ v : V, N.factorial :=
        Finset.sum_le_sum fun v _ => card_phi_pair h2 v m hm2
    _ = N * N.factorial := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Union bound for the cross differential. -/
theorem cross_tail_gen (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ Fintype.card V) :
    (univ.filter fun p : Equiv.Perm V × Equiv.Perm V => m ≤ Cross p.1 p.2).card * m.factorial
      ≤ Fintype.card V * Fintype.card V * ((Fintype.card V).factorial * (Fintype.card V).factorial) := by
  classical
  set N := Fintype.card V
  have hsub : (univ.filter fun p : Equiv.Perm V × Equiv.Perm V => m ≤ Cross p.1 p.2) ⊆
      ((univ : Finset V) ×ˢ (univ : Finset V)).biUnion fun q =>
        univ.filter fun p : Equiv.Perm V × Equiv.Perm V => m ≤ crossCount p.1 p.2 q.1 q.2 := by
    intro p hp
    simp only [Finset.mem_filter, mem_univ, true_and] at hp
    unfold Cross at hp
    rw [Finset.le_sup_iff (by rw [bot_eq_zero]; omega)] at hp
    obtain ⟨q, -, hle⟩ := hp
    simp only [Finset.mem_biUnion, mem_univ, Finset.mem_filter, true_and, Finset.mem_product]
    exact ⟨q, hle⟩
  calc _ ≤ (((univ : Finset V) ×ˢ (univ : Finset V)).biUnion fun q =>
        univ.filter fun p : Equiv.Perm V × Equiv.Perm V => m ≤ crossCount p.1 p.2 q.1 q.2).card
        * m.factorial := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ q ∈ (univ : Finset V) ×ˢ (univ : Finset V),
          (univ.filter fun p : Equiv.Perm V × Equiv.Perm V => m ≤ crossCount p.1 p.2 q.1 q.2).card)
        * m.factorial := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ q ∈ (univ : Finset V) ×ˢ (univ : Finset V),
          (univ.filter fun p : Equiv.Perm V × Equiv.Perm V => m ≤ crossCount p.1 p.2 q.1 q.2).card
            * m.factorial := Finset.sum_mul _ _ _
    _ ≤ ∑ q ∈ (univ : Finset V) ×ˢ (univ : Finset V), N.factorial * N.factorial :=
        Finset.sum_le_sum fun q _ => card_cross_pair h2 q.1 q.2 m hm2
    _ = N * N * (N.factorial * N.factorial) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, smul_eq_mul]

end Defs

/-! ### Target statements -/

/-- Lemma 6, first claim. For a uniform permutation of `GF(2)^n` and `1 ≤ m ≤ 2^(n-2)`,
`Pr[Delta π ≥ 2m] ≤ 2^(2n) / m!`, as a count over all `(2^n)!` permutations:
`#{π | 2m ≤ Delta π} * m! ≤ 2^(2n) * (2^n)!`. -/
theorem delta_tail (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : 4 * m ≤ 2 ^ n) :
    (Finset.univ.filter fun π : Equiv.Perm (Vec n) => 2 * m ≤ Delta π).card * m.factorial
      ≤ 2 ^ (2 * n) * (2 ^ n).factorial := by
  have h := delta_tail_gen (vec_two n) m hm1 (by rw [vec_card]; omega)
  rw [vec_card] at h
  exact h.trans (le_of_eq (by rw [two_mul, pow_add]))

/-- Lemma 6, second claim: `Pr[Phi π ≥ m] ≤ 2^(n+m) / m!`, as
`#{π | m ≤ Phi π} * m! ≤ 2^(n+m) * (2^n)!`. -/
theorem phi_tail (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : 4 * m ≤ 2 ^ n) :
    (Finset.univ.filter fun π : Equiv.Perm (Vec n) => m ≤ Phi π).card * m.factorial
      ≤ 2 ^ (n + m) * (2 ^ n).factorial := by
  have h := phi_tail_gen (vec_two n) m hm1 (by rw [vec_card]; omega)
  rw [vec_card] at h
  refine h.trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))

/-- Lemma 6, third claim: for independent uniform permutations,
`Pr[X(π, π') ≥ m] ≤ 2^(2n+m) / m!`, as
`#{(π, π') | m ≤ Cross π π'} * m! ≤ 2^(2n+m) * ((2^n)!)^2`. -/
theorem cross_tail (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : 4 * m ≤ 2 ^ n) :
    (Finset.univ.filter fun p : Equiv.Perm (Vec n) × Equiv.Perm (Vec n) =>
        m ≤ Cross p.1 p.2).card * m.factorial
      ≤ 2 ^ (2 * n + m) * ((2 ^ n).factorial * (2 ^ n).factorial) := by
  have h := cross_tail_gen (vec_two n) m hm1 (by rw [vec_card]; omega)
  rw [vec_card] at h
  refine h.trans ?_
  rw [pow_add, two_mul, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))

/-! ### Non-vacuity -/

/-- The hypotheses `1 ≤ m` and `4 m ≤ 2^n` hold together, for instance for `n = 2`, `m = 1`. -/
theorem hyp_satisfiable : ∃ n m : ℕ, 1 ≤ m ∧ 4 * m ≤ 2 ^ n := ⟨2, 1, le_rfl, by norm_num⟩

theorem diffCount_one {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (h2 : ∀ v : V, v + v = 0) (a : V) : diffCount (1 : Equiv.Perm V) a a = Fintype.card V := by
  unfold diffCount
  rw [Finset.filter_true_of_mem, Finset.card_univ]
  intro y _
  show y + (y + a) = a
  rw [← add_assoc, h2, zero_add]

theorem fixCount_one {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (h2 : ∀ v : V, v + v = 0) : fixCount (1 : Equiv.Perm V) 0 = Fintype.card V := by
  unfold fixCount
  rw [Finset.filter_true_of_mem, Finset.card_univ]
  intro y _
  exact h2 y

theorem crossCount_one {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (h2 : ∀ v : V, v + v = 0) (k : V) :
    crossCount (1 : Equiv.Perm V) 1 k k = Fintype.card V := by
  unfold crossCount
  rw [Finset.filter_true_of_mem, Finset.card_univ]
  intro y _
  show y + (y + k) = k
  rw [← add_assoc, h2, zero_add]

/-- The event of `delta_tail` is nonempty (it contains the identity), so the bound is not a
statement about an empty set. -/
theorem delta_tail_event_nonempty (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : 4 * m ≤ 2 ^ n) :
    1 ≤ (Finset.univ.filter fun π : Equiv.Perm (Vec n) => 2 * m ≤ Delta π).card := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hm2; omega
    · exact h
  let a : Vec n := Pi.single ⟨0, hn⟩ 1
  have ha : a ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp [a] at this
  apply Finset.card_pos.2
  refine ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Delta
  rw [Finset.le_sup_iff (by rw [bot_eq_zero]; omega)]
  refine ⟨(a, a), ?_, ?_⟩
  · simp [ha]
  · show 2 * m ≤ diffCount (1 : Equiv.Perm (Vec n)) a a
    rw [diffCount_one (vec_two n), vec_card]; omega

/-- The event of `phi_tail` is nonempty (it contains the identity). -/
theorem phi_tail_event_nonempty (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : 4 * m ≤ 2 ^ n) :
    1 ≤ (Finset.univ.filter fun π : Equiv.Perm (Vec n) => m ≤ Phi π).card := by
  apply Finset.card_pos.2
  refine ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Phi
  rw [Finset.le_sup_iff (by rw [bot_eq_zero]; omega)]
  refine ⟨0, Finset.mem_univ _, ?_⟩
  rw [fixCount_one (vec_two n), vec_card]; omega

/-- The event of `cross_tail` is nonempty (it contains the pair of identities). -/
theorem cross_tail_event_nonempty (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : 4 * m ≤ 2 ^ n) :
    1 ≤ (Finset.univ.filter fun p : Equiv.Perm (Vec n) × Equiv.Perm (Vec n) =>
        m ≤ Cross p.1 p.2).card := by
  apply Finset.card_pos.2
  refine ⟨(1, 1), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Cross
  rw [Finset.le_sup_iff (by rw [bot_eq_zero]; omega)]
  refine ⟨(0, 0), Finset.mem_univ _, ?_⟩
  show m ≤ crossCount (1 : Equiv.Perm (Vec n)) 1 0 0
  rw [crossCount_one (vec_two n), vec_card]; omega

/-! ### Probability form -/

theorem card_perm_vec (n : ℕ) : Fintype.card (Equiv.Perm (Vec n)) = (2 ^ n).factorial := by
  rw [Fintype.card_perm, vec_card]

/-- Probability form of `delta_tail`. -/
theorem delta_tail_prob (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : 4 * m ≤ 2 ^ n) :
    ((Finset.univ.filter fun π : Equiv.Perm (Vec n) => 2 * m ≤ Delta π).card : ℚ)
        / Fintype.card (Equiv.Perm (Vec n)) ≤ 2 ^ (2 * n) / (m.factorial : ℚ) := by
  rw [card_perm_vec]
  have h := delta_tail n m hm1 hm2
  have hf : (0 : ℚ) < (2 ^ n).factorial := by exact_mod_cast Nat.factorial_pos _
  have hm : (0 : ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_div_iff₀ hf hm]
  exact_mod_cast h

/-- Probability form of `phi_tail`. -/
theorem phi_tail_prob (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : 4 * m ≤ 2 ^ n) :
    ((Finset.univ.filter fun π : Equiv.Perm (Vec n) => m ≤ Phi π).card : ℚ)
        / Fintype.card (Equiv.Perm (Vec n)) ≤ 2 ^ (n + m) / (m.factorial : ℚ) := by
  rw [card_perm_vec]
  have h := phi_tail n m hm1 hm2
  have hf : (0 : ℚ) < (2 ^ n).factorial := by exact_mod_cast Nat.factorial_pos _
  have hm : (0 : ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_div_iff₀ hf hm]
  exact_mod_cast h

/-- Probability form of `cross_tail`. -/
theorem cross_tail_prob (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : 4 * m ≤ 2 ^ n) :
    ((Finset.univ.filter fun p : Equiv.Perm (Vec n) × Equiv.Perm (Vec n) =>
        m ≤ Cross p.1 p.2).card : ℚ)
        / (Fintype.card (Equiv.Perm (Vec n)) * Fintype.card (Equiv.Perm (Vec n)))
      ≤ 2 ^ (2 * n + m) / (m.factorial : ℚ) := by
  rw [card_perm_vec]
  have h := cross_tail n m hm1 hm2
  have hf : (0 : ℚ) < (2 ^ n).factorial * (2 ^ n).factorial := by
    have := Nat.factorial_pos (2 ^ n); positivity
  have hm : (0 : ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_div_iff₀ hf hm]
  exact_mod_cast h

/-! ### Numbers at `n = 128` -/

theorem hyp_128 : 4 * 128 ≤ 2 ^ 128 := by norm_num

/-- Combining a count bound with a numerical tail bound. -/
theorem tail_numeric (c A B F S : ℕ) (hA : 0 < A) (h : c * F ≤ A * S) (ht : A * B < F) :
    c * B ≤ S := by
  have h1 : A * (c * B) ≤ A * S :=
    calc A * (c * B) = c * (A * B) := by ring
      _ ≤ c * F := Nat.mul_le_mul_left _ ht.le
      _ ≤ A * S := h
  exact Nat.le_of_mul_le_mul_left h1 hA

/-- At `n = m = 128`: the permutations with `Delta π ≥ 256` form a fraction below `2^(-460)`. -/
theorem delta_tail_128 :
    (Finset.univ.filter fun π : Equiv.Perm (Vec 128) => 2 * 128 ≤ Delta π).card * 2 ^ 460
      ≤ (2 ^ 128).factorial :=
  tail_numeric _ (2 ^ (2 * 128)) _ _ _ (by positivity)
    (delta_tail 128 128 (by norm_num) hyp_128) SimonHCTR.Tail.tail_delta

/-- At `n = m = 128`: the permutations with `Phi π ≥ 128` form a fraction below `2^(-460)`. -/
theorem phi_tail_128 :
    (Finset.univ.filter fun π : Equiv.Perm (Vec 128) => 128 ≤ Phi π).card * 2 ^ 460
      ≤ (2 ^ 128).factorial :=
  tail_numeric _ (2 ^ (128 + 128)) _ _ _ (by positivity)
    (phi_tail 128 128 (by norm_num) hyp_128)
    (by have h := SimonHCTR.Tail.tail_delta; rw [two_mul] at h; exact h)

/-- At `n = m = 128`: the pairs with `Cross ≥ 128` form a fraction below `2^(-330)`. -/
theorem cross_tail_128 :
    (Finset.univ.filter fun p : Equiv.Perm (Vec 128) × Equiv.Perm (Vec 128) =>
        128 ≤ Cross p.1 p.2).card * 2 ^ 330
      ≤ (2 ^ 128).factorial * (2 ^ 128).factorial :=
  tail_numeric _ (2 ^ (2 * 128 + 128)) _ _ _ (by positivity)
    (cross_tail 128 128 (by norm_num) hyp_128)
    (by have h := SimonHCTR.Tail.tail_cross
        rw [show 3 * 128 = 2 * 128 + 128 by norm_num] at h; exact h)


#print axioms card_perm_prescribed
#print axioms card_goodTuples
#print axioms card_delta_pair
#print axioms card_phi_pair
#print axioms card_cross_pair
#print axioms delta_tail
#print axioms phi_tail
#print axioms cross_tail
#print axioms delta_tail_prob
#print axioms phi_tail_prob
#print axioms cross_tail_prob
#print axioms delta_tail_128
#print axioms phi_tail_128
#print axioms cross_tail_128
#print axioms delta_tail_event_nonempty
#print axioms phi_tail_event_nonempty
#print axioms cross_tail_event_nonempty
#print axioms hyp_satisfiable

end HctrA
