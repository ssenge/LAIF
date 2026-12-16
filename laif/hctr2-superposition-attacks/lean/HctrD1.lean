import Mathlib
import HctrA
/-! Proposition 9, part 1: collision structure and D* bound


-- Statements:
--   hctrpp_equal_case_le_DStar : the equal-value case cc = cc' has at most D* values pp1
--   hctrpp_collision_le        : p(t) <= (D* + Gamma)/2^n as a count
--   hctrpp_DStar_tail          : D* < 4n except for a fraction < 2^-900 of the families (n = 128)
--   ppre_surjective / ppre_eq_iff : the affine map (b1,R) -> (pp1,re), onto, kernel S_1
-/
namespace HctrD1
open Finset
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- `#{y : pi y + pi (y + a) = b}`. -/
def diffCount (π : V → V) (a b : V) : ℕ := (univ.filter fun y => π y + π (y + a) = b).card

/-- `#{q : pi q + pi' (q + k) = mu}`. -/
def crossCount (π π' : V → V) (k μ : V) : ℕ := (univ.filter fun q => π q + π' (q + k) = μ).card

/-- `Delta(pi) = max_{a != 0, b} #{y : pi y + pi (y + a) = b}` (Lemma 6 of the written proof). -/
def Delta (π : V → V) : ℕ :=
  (univ.filter fun a : V => a ≠ 0).sup fun a => univ.sup fun b => diffCount π a b

/-- `X(pi,pi') = max_{k,mu} #{q : pi q + pi' (q + k) = mu}`. -/
def Xcross (π π' : V → V) : ℕ := univ.sup fun k => univ.sup fun μ => crossCount π π' k μ

/-- `D*`: the maximum of the counts `#{q : E_u q + E_u' (q + k) = mu}` over keys `u, u'`, and shifts
`k, mu` with `u != u'` or `k != 0` (the counts of the equal-value case). -/
def DStar (E : V → Equiv.Perm V) : ℕ :=
  univ.sup fun u => univ.sup fun u' => univ.sup fun k => univ.sup fun μ =>
    if u ≠ u' ∨ k ≠ 0 then crossCount (E u) (E u') k μ else 0

open Classical in
/-- `Gamma(KS)`: the number of `c` for which some `c' != c` has `KS c = KS c'`. -/
noncomputable def Gamma {W : Type*} (KS : V → W) : ℕ :=
  (univ.filter fun c : V => ∃ c', c' ≠ c ∧ KS c = KS c').card

/-- The middle value `cc = F re pp1 = E_{u(re)}(pp1 + v(re)) + v(re)` of the written proof, where
`(u,v)(r)` is the key and the offset produced by the rekeying value `r`. -/
def Fmid (E : V → Equiv.Perm V) (u v : V → V) (r p : V) : V := E (u r) (p + v r) + v r

/-- Characteristic two: `a + b = 0 iff a = b`. -/
theorem add_eq_zero_iff_eq' (h2 : ∀ x : V, x + x = 0) {a b : V} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have := h2 b
    calc a = a + b + b := by rw [add_assoc, h2, add_zero]
      _ = b := by rw [h, zero_add]
  · rintro rfl; exact h2 a

/-! ## Step 1: the condition `cc = cc'` as a differential equation -/

/-- With `q = pp1 + v`, `k = alpha + v + v'`: `cc = cc'` iff `E_u(q) + E_u'(q + k) = v + v'`. -/
theorem Fmid_eq_iff (h2 : ∀ x : V, x + x = 0) (E : V → Equiv.Perm V) (u v : V → V)
    (re β pp α : V) :
    Fmid E u v re pp = Fmid E u v (re + β) (pp + α) ↔
      E (u re) (pp + v re) + E (u (re + β)) ((pp + v re) + (α + v re + v (re + β))) =
        v re + v (re + β) := by
  have hq : (pp + v re) + (α + v re + v (re + β)) = pp + α + v (re + β) := by
    calc (pp + v re) + (α + v re + v (re + β))
        = pp + α + v (re + β) + (v re + v re) := by abel
      _ = _ := by rw [h2, add_zero]
  rw [hq, Fmid, Fmid, ← add_eq_zero_iff_eq' h2]
  constructor
  · intro h
    rw [← add_eq_zero_iff_eq' h2]
    rw [← h]; abel
  · intro h
    rw [← add_eq_zero_iff_eq' h2] at h
    rw [← h]; abel

/-- The count of the equal-value case, as a cross count (translation `q = pp + v`). -/
theorem equal_count_eq (h2 : ∀ x : V, x + x = 0) (E : V → Equiv.Perm V) (u v : V → V)
    (re β α : V) :
    (univ.filter fun pp => Fmid E u v re pp = Fmid E u v (re + β) (pp + α)).card =
      crossCount (E (u re)) (E (u (re + β))) (α + v re + v (re + β)) (v re + v (re + β)) := by
  unfold crossCount
  refine Finset.card_equiv (Equiv.addRight (v re)) ?_
  intro pp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight]
  exact Fmid_eq_iff h2 E u v re β pp α

/-- `F(re, .)` is a bijection. -/
theorem Fmid_injective (E : V → Equiv.Perm V) (u v : V → V) (r : V) :
    Function.Injective (Fmid E u v r) := by
  intro p p' h
  unfold Fmid at h
  have := (E (u r)).injective (add_right_cancel h)
  exact add_right_cancel this

theorem crossCount_le_DStar (E : V → Equiv.Perm V) {u u' k μ : V} (h : u ≠ u' ∨ k ≠ 0) :
    crossCount (E u) (E u') k μ ≤ DStar E := by
  unfold DStar
  refine le_trans ?_ (Finset.le_sup (f := fun u => univ.sup fun u' => univ.sup fun k =>
    univ.sup fun μ => if u ≠ u' ∨ k ≠ 0 then crossCount (E u) (E u') k μ else 0) (Finset.mem_univ u))
  refine le_trans ?_ (Finset.le_sup (f := fun u' => univ.sup fun k =>
    univ.sup fun μ => if u ≠ u' ∨ k ≠ 0 then crossCount (E u) (E u') k μ else 0) (Finset.mem_univ u'))
  refine le_trans ?_ (Finset.le_sup (f := fun k =>
    univ.sup fun μ => if u ≠ u' ∨ k ≠ 0 then crossCount (E u) (E u') k μ else 0) (Finset.mem_univ k))
  refine le_trans ?_ (Finset.le_sup (f := fun μ =>
    if u ≠ u' ∨ k ≠ 0 then crossCount (E u) (E u') k μ else 0) (Finset.mem_univ μ))
  simp [h]

/-- Equal-value case of the written proof: for a shift `(alpha, beta) != 0` and fixed `re`, at most
`D*` values `pp1` give `cc = cc'`, provided `r -> (u,v)(r)` is injective. -/
theorem hctrpp_equal_case_le_DStar (h2 : ∀ x : V, x + x = 0) (E : V → Equiv.Perm V) (u v : V → V)
    (huv : Function.Injective fun r => (u r, v r)) (re α β : V) (hab : α ≠ 0 ∨ β ≠ 0) :
    (univ.filter fun pp => Fmid E u v re pp = Fmid E u v (re + β) (pp + α)).card ≤ DStar E := by
  by_cases hβ : β = 0
  · subst hβ
    have hα : α ≠ 0 := hab.resolve_right (by simp)
    have : (univ.filter fun pp => Fmid E u v re pp = Fmid E u v (re + 0) (pp + α)) = ∅ := by
      ext pp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, add_zero]
      intro h
      have := Fmid_injective E u v re h
      exact hα (by simpa using this)
    rw [this]; simp
  · rw [equal_count_eq h2]
    have hne : re + β ≠ re := by
      intro h; apply hβ; simpa using h
    have hpair : (u (re + β), v (re + β)) ≠ (u re, v re) := fun h => hne (huv h)
    by_cases hc : u re ≠ u (re + β) ∨ α + v re + v (re + β) ≠ 0
    · exact crossCount_le_DStar E hc
    · push_neg at hc
      obtain ⟨hu, hk⟩ := hc
      have hv : v re + v (re + β) ≠ 0 := by
        intro h
        apply hpair
        rw [add_eq_zero_iff_eq' h2] at h
        exact Prod.ext hu.symm h.symm
      have : crossCount (E (u re)) (E (u (re + β))) (α + v re + v (re + β)) (v re + v (re + β)) = 0 := by
        unfold crossCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro q _ h
        rw [hk, add_zero, ← hu, h2] at h
        exact hv h.symm
      rw [this]; exact Nat.zero_le _

/-! ## Step 2: different values with the same keystream -/

open Classical in
/-- `p(t) <= (D* + Gamma)/2^n` as a count: the values `pp1` with `KS(cc) = KS(cc')` number at most
`D* + Gamma`. -/
theorem hctrpp_collision_le {W : Type*} (h2 : ∀ x : V, x + x = 0) (E : V → Equiv.Perm V)
    (u v : V → V) (huv : Function.Injective fun r => (u r, v r)) (KS : V → W) (re α β : V)
    (hab : α ≠ 0 ∨ β ≠ 0) :
    (univ.filter fun pp => KS (Fmid E u v re pp) = KS (Fmid E u v (re + β) (pp + α))).card ≤
      DStar E + Gamma KS := by
  set A := univ.filter fun pp => Fmid E u v re pp = Fmid E u v (re + β) (pp + α)
  set B := univ.filter fun pp => ∃ c', c' ≠ Fmid E u v re pp ∧
    KS (Fmid E u v re pp) = KS c'
  have hsub : (univ.filter fun pp => KS (Fmid E u v re pp) = KS (Fmid E u v (re + β) (pp + α))) ⊆
      A ∪ B := by
    intro pp hpp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpp
    by_cases hc : Fmid E u v re pp = Fmid E u v (re + β) (pp + α)
    · exact Finset.mem_union_left _ (by simp [A, hc])
    · exact Finset.mem_union_right _ (by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨_, fun h => hc h.symm, hpp⟩)
  have hA : A.card ≤ DStar E := hctrpp_equal_case_le_DStar h2 E u v huv re α β hab
  have hB : B.card ≤ Gamma KS := by
    unfold Gamma
    refine Finset.card_le_card_of_injOn (Fmid E u v re) ?_ (Fmid_injective E u v re).injOn
    intro pp hpp
    simp only [B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hpp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    obtain ⟨c', hc', h⟩ := hpp
    exact ⟨c', hc', h⟩
  calc _ ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hA hB

/-! ## The affine map `(b1, R) -> (pp1, re)` -/

section PPRE
variable {K : Type*} [AddCommGroup K]

/-- `(b1, R) -> (pp1, re)`, `x1 = c + Lam R`, `pp1 = b1 + x1.0`, `re = x1.1`. -/
def ppre (c : K × K) (Λ : K × K →+ K × K) (b : K) (R : K × K) : K × K :=
  (b + (c + Λ R).1, (c + Λ R).2)

/-- Fibres of the affine map: equal images iff the difference lies in
`{(b, R) : (Lam R).1 = -b ... }`, i.e. `(Lam (R - R')).2 = 0` and `b - b' = -(Lam (R - R')).1`. -/
theorem ppre_eq_iff (c : K × K) (Λ : K × K →+ K × K) (b b' : K) (R R' : K × K) :
    ppre c Λ b R = ppre c Λ b' R' ↔
      (Λ (R - R')).2 = 0 ∧ b - b' = -(Λ (R - R')).1 := by
  unfold ppre
  simp only [Prod.mk.injEq, map_sub, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := add_left_cancel h2
      rw [this]; abel
    · calc b - b' = (b + (c.1 + (Λ R).1)) - (b' + (c.1 + (Λ R).1)) := by abel
        _ = (b' + (c.1 + (Λ R').1)) - (b' + (c.1 + (Λ R).1)) := by rw [h1]
        _ = _ := by abel
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · calc b + (c.1 + (Λ R).1) = (b - b') + b' + (c.1 + (Λ R).1) := by abel
        _ = -((Λ R).1 - (Λ R').1) + b' + (c.1 + (Λ R).1) := by rw [h2]
        _ = _ := by abel
    · have : (Λ R).2 = (Λ R').2 := sub_eq_zero.mp h1
      rw [this]

/-- The map `(b1, R) -> (pp1, re)` is onto as soon as `R -> (Lam R).2` is onto (`w_1 != 0`). -/
theorem ppre_surjective (c : K × K) (Λ : K × K →+ K × K)
    (hΛ : Function.Surjective fun R => (Λ R).2) :
    Function.Surjective fun x : K × (K × K) => ppre c Λ x.1 x.2 := by
  rintro ⟨y1, y2⟩
  obtain ⟨R, hR⟩ := hΛ (y2 - c.2)
  refine ⟨(y1 - (c + Λ R).1, R), ?_⟩
  simp only [ppre, Prod.mk.injEq]
  refine ⟨by abel, ?_⟩
  simp only [Prod.snd_add]
  have : (Λ R).2 = y2 - c.2 := hR
  rw [this]; abel

end PPRE

/-! ## Step 3: `D* < 4n` outside a small set of families (Lemma 6 and union bounds) -/

section Fiber
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- One coordinate of a uniform family: the families whose `i`-th member satisfies `R`. -/
theorem card_fiber_single (i : ι) (R : α → Prop) [DecidablePred R] :
    (univ.filter fun F : ι → α => R (F i)).card * Fintype.card α =
      (univ.filter R).card * Fintype.card (ι → α) := by
  let e := Equiv.piSplitAt i (fun _ : ι => α)
  have h1 : (univ.filter fun F : ι → α => R (F i)).card =
      (univ.filter fun p : α × ({j // j ≠ i} → α) => R p.1).card :=
    Finset.card_equiv e (by intro F; simp [e, Equiv.piSplitAt_apply])
  have h2 : (univ.filter fun p : α × ({j // j ≠ i} → α) => R p.1) = (univ.filter R) ×ˢ univ := by
    ext p; simp
  have h3 : Fintype.card (ι → α) = Fintype.card α * Fintype.card ({j // j ≠ i} → α) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e
  rw [h1, h2, Finset.card_product, h3, Finset.card_univ]
  ring

/-- Two coordinates of a uniform family. -/
theorem card_fiber_pair (i j : ι) (hij : i ≠ j) (Q : α → α → Prop) [∀ a b, Decidable (Q a b)] :
    (univ.filter fun F : ι → α => Q (F i) (F j)).card * Fintype.card α ^ 2 =
      (univ.filter fun p : α × α => Q p.1 p.2).card * Fintype.card (ι → α) := by
  let e := Equiv.piSplitAt i (fun _ : ι => α)
  let j' : {j // j ≠ i} := ⟨j, hij.symm⟩
  have h1 : (univ.filter fun F : ι → α => Q (F i) (F j)).card =
      (univ.filter fun p : α × ({j // j ≠ i} → α) => Q p.1 (p.2 j')).card :=
    Finset.card_equiv e (by intro F; simp [e, Equiv.piSplitAt_apply, j'])
  have h3 : Fintype.card (ι → α) = Fintype.card α * Fintype.card ({j // j ≠ i} → α) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e
  have h4 : (univ.filter fun p : α × ({j // j ≠ i} → α) => Q p.1 (p.2 j')).card =
      ∑ a : α, (univ.filter fun F : {j // j ≠ i} → α => Q a (F j')).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Finset.card_filter]
  have h5 : ∀ a : α, (univ.filter fun F : {j // j ≠ i} → α => Q a (F j')).card * Fintype.card α =
      (univ.filter fun b => Q a b).card * Fintype.card ({j // j ≠ i} → α) :=
    fun a => card_fiber_single (ι := {j // j ≠ i}) (α := α) j' (Q a)
  have h6 : (univ.filter fun p : α × α => Q p.1 p.2).card =
      ∑ a : α, (univ.filter fun b => Q a b).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Finset.card_filter]
  rw [h1, h4, h3, h6, sq, ← mul_assoc, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h5 a]; ring

end Fiber

theorem diffCount_le_Delta (π : V → V) {a : V} (ha : a ≠ 0) (b : V) : diffCount π a b ≤ Delta π := by
  unfold Delta
  refine le_trans ?_ (Finset.le_sup (f := fun a => univ.sup fun b => diffCount π a b)
    (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩))
  exact Finset.le_sup (f := fun b => diffCount π a b) (Finset.mem_univ b)

theorem crossCount_le_Xcross (π π' : V → V) (k μ : V) : crossCount π π' k μ ≤ Xcross π π' := by
  unfold Xcross
  refine le_trans ?_ (Finset.le_sup (f := fun k => univ.sup fun μ => crossCount π π' k μ)
    (Finset.mem_univ k))
  exact Finset.le_sup (f := fun μ => crossCount π π' k μ) (Finset.mem_univ μ)

/-- If all `Delta(E_u) < 2m` and all `X(E_u, E_u') < m` (`u != u'`), then `D* < 2m`. -/
theorem DStar_lt_of_good (E : V → Equiv.Perm V) {m : ℕ} (hm : 1 ≤ m)
    (hΔ : ∀ u, Delta ⇑(E u) < 2 * m) (hX : ∀ u u', u ≠ u' → Xcross ⇑(E u) ⇑(E u') < m) :
    DStar E < 2 * m := by
  have hpos : (⊥ : ℕ) < 2 * m := by simp; omega
  unfold DStar
  rw [Finset.sup_lt_iff hpos]
  intro u _
  rw [Finset.sup_lt_iff hpos]
  intro u' _
  rw [Finset.sup_lt_iff hpos]
  intro k _
  rw [Finset.sup_lt_iff hpos]
  intro μ _
  by_cases hc : u ≠ u' ∨ k ≠ 0
  · rw [if_pos hc]
    by_cases hu : u = u'
    · subst hu
      have hk : k ≠ 0 := hc.resolve_left (by simp)
      exact lt_of_le_of_lt (diffCount_le_Delta _ hk μ) (hΔ u)
    · have := lt_of_le_of_lt (crossCount_le_Xcross ⇑(E u) ⇑(E u') k μ) (hX u u' hu)
      omega
  · rw [if_neg hc]; omega

section Tails
variable (h2 : ∀ x : V, x + x = 0)
include h2

/-- DEPENDENCY (HctrA, Lemma 6, first claim; `4m <= |V|` stands for `m <= 2^(n-2)`):
`Pr[Delta(pi) >= 2m] <= |V|^2 / m!` for a uniform permutation. -/
theorem dep_HctrA_delta_tail (m : ℕ) (hm : 1 ≤ m) (hmN : 4 * m ≤ Fintype.card V) :
    (univ.filter fun π : Equiv.Perm V => 2 * m ≤ Delta ⇑π).card * m.factorial ≤
      Fintype.card V ^ 2 * Fintype.card (Equiv.Perm V) := by
  have h := HctrA.delta_tail_gen h2 m hm (by omega)
  have hE : ∀ π : Equiv.Perm V, Delta ⇑π = HctrA.Delta π := fun π => by
    apply le_antisymm
    · unfold Delta
      refine Finset.sup_le fun a ha => Finset.sup_le fun b _ => ?_
      unfold HctrA.Delta
      exact Finset.le_sup (f := fun p : V × V => HctrA.diffCount π p.1 p.2) (b := (a, b))
        (Finset.mem_product.2 ⟨ha, Finset.mem_univ _⟩)
    · unfold HctrA.Delta
      refine Finset.sup_le fun p hp => ?_
      have ha := (Finset.mem_product.1 hp).1
      unfold Delta
      exact le_trans (le_of_eq rfl) (le_trans
        (Finset.le_sup (f := fun b => diffCount ⇑π p.1 b) (Finset.mem_univ p.2))
        (Finset.le_sup (f := fun a => univ.sup fun b => diffCount ⇑π a b) ha))
  simp only [hE]
  rw [Fintype.card_perm]
  simpa [sq] using h

/-- DEPENDENCY (HctrA, Lemma 6, third claim):
`Pr[X(pi,pi') >= m] <= |V|^2 2^m / m!` for independent uniform permutations. -/
theorem dep_HctrA_cross_tail (m : ℕ) (hm : 1 ≤ m) (hmN : 4 * m ≤ Fintype.card V) :
    (univ.filter fun p : Equiv.Perm V × Equiv.Perm V => m ≤ Xcross ⇑p.1 ⇑p.2).card *
        m.factorial ≤
      Fintype.card V ^ 2 * 2 ^ m * Fintype.card (Equiv.Perm V × Equiv.Perm V) := by
  have h := HctrA.cross_tail_gen h2 m hm (by omega)
  have hE : ∀ p : Equiv.Perm V × Equiv.Perm V, Xcross ⇑p.1 ⇑p.2 = HctrA.Cross p.1 p.2 := fun p => by
    apply le_antisymm
    · unfold Xcross
      refine Finset.sup_le fun k _ => Finset.sup_le fun μ _ => ?_
      unfold HctrA.Cross
      exact Finset.le_sup (f := fun q : V × V => HctrA.crossCount p.1 p.2 q.1 q.2) (b := (k, μ))
        (Finset.mem_product.2 ⟨Finset.mem_univ k, Finset.mem_univ μ⟩)
    · unfold HctrA.Cross
      refine Finset.sup_le fun q _ => ?_
      unfold Xcross
      exact le_trans
        (Finset.le_sup (f := fun μ => crossCount ⇑p.1 ⇑p.2 q.1 μ) (Finset.mem_univ q.2))
        (Finset.le_sup (f := fun k => univ.sup fun μ => crossCount ⇑p.1 ⇑p.2 k μ) (Finset.mem_univ q.1))
  simp only [hE]
  rw [Fintype.card_prod, Fintype.card_perm]
  calc _ ≤ _ := h
    _ ≤ _ := by
      rw [sq]
      calc Fintype.card V * Fintype.card V * ((Fintype.card V).factorial * (Fintype.card V).factorial)
          = Fintype.card V * Fintype.card V * 1 * ((Fintype.card V).factorial * (Fintype.card V).factorial) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_two_pow)) le_rfl

/-- Union bound over `|V|` keys for `Delta` and over `|V|^2` key pairs for `X`: the number of
families `E : V -> Perm V` with some `Delta(E_u) >= 2m` or some `X(E_u, E_u') >= m` (`u != u'`)
is at most `(|V|^3 + |V|^4 2^m) / m!` of all families. -/
theorem family_bad_le (m : ℕ) (hm : 1 ≤ m) (hmN : 4 * m ≤ Fintype.card V) :
    (univ.filter fun E : V → Equiv.Perm V =>
        (∃ u, 2 * m ≤ Delta ⇑(E u)) ∨ (∃ u u', u ≠ u' ∧ m ≤ Xcross ⇑(E u) ⇑(E u'))).card *
        m.factorial ≤
      (Fintype.card V ^ 3 + Fintype.card V ^ 4 * 2 ^ m) * Fintype.card (V → Equiv.Perm V) := by
  set N := Fintype.card V
  set P := Fintype.card (Equiv.Perm V)
  have hP : 0 < P := Fintype.card_pos
  have hfam : Fintype.card (V → Equiv.Perm V) = P ^ N := by simp [P, N]
  -- one key
  have hA : ∀ u : V, (univ.filter fun E : V → Equiv.Perm V => 2 * m ≤ Delta ⇑(E u)).card *
      m.factorial ≤ N ^ 2 * Fintype.card (V → Equiv.Perm V) := by
    intro u
    have h1 := card_fiber_single (ι := V) (α := Equiv.Perm V) u (fun π => 2 * m ≤ Delta ⇑π)
    have h2' := dep_HctrA_delta_tail h2 m hm hmN
    have : (univ.filter fun E : V → Equiv.Perm V => 2 * m ≤ Delta ⇑(E u)).card * m.factorial * P ≤
        N ^ 2 * Fintype.card (V → Equiv.Perm V) * P := by
      calc _ = ((univ.filter fun E : V → Equiv.Perm V => 2 * m ≤ Delta ⇑(E u)).card * P) *
            m.factorial := by ring
        _ = (univ.filter fun π : Equiv.Perm V => 2 * m ≤ Delta ⇑π).card *
            Fintype.card (V → Equiv.Perm V) * m.factorial := by rw [h1]
        _ = ((univ.filter fun π : Equiv.Perm V => 2 * m ≤ Delta ⇑π).card * m.factorial) *
            Fintype.card (V → Equiv.Perm V) := by ring
        _ ≤ (N ^ 2 * P) * Fintype.card (V → Equiv.Perm V) := Nat.mul_le_mul_right _ h2'
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hP
  -- two keys
  have hB : ∀ u u' : V, u ≠ u' →
      (univ.filter fun E : V → Equiv.Perm V => m ≤ Xcross ⇑(E u) ⇑(E u')).card * m.factorial ≤
        N ^ 2 * 2 ^ m * Fintype.card (V → Equiv.Perm V) := by
    intro u u' huu
    have h1 := card_fiber_pair (ι := V) (α := Equiv.Perm V) u u' huu
      (fun π π' => m ≤ Xcross ⇑π ⇑π')
    have h2' := dep_HctrA_cross_tail h2 m hm hmN
    have hPP : Fintype.card (Equiv.Perm V × Equiv.Perm V) = P ^ 2 := by simp [P, sq]
    rw [hPP] at h2'
    have : (univ.filter fun E : V → Equiv.Perm V => m ≤ Xcross ⇑(E u) ⇑(E u')).card *
        m.factorial * P ^ 2 ≤ N ^ 2 * 2 ^ m * Fintype.card (V → Equiv.Perm V) * P ^ 2 := by
      calc _ = ((univ.filter fun E : V → Equiv.Perm V => m ≤ Xcross ⇑(E u) ⇑(E u')).card * P ^ 2) *
            m.factorial := by ring
        _ = (univ.filter fun p : Equiv.Perm V × Equiv.Perm V => m ≤ Xcross ⇑p.1 ⇑p.2).card *
            Fintype.card (V → Equiv.Perm V) * m.factorial := by rw [h1]
        _ = ((univ.filter fun p : Equiv.Perm V × Equiv.Perm V => m ≤ Xcross ⇑p.1 ⇑p.2).card *
            m.factorial) * Fintype.card (V → Equiv.Perm V) := by ring
        _ ≤ (N ^ 2 * 2 ^ m * P ^ 2) * Fintype.card (V → Equiv.Perm V) :=
            Nat.mul_le_mul_right _ h2'
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  -- union
  have hsub : (univ.filter fun E : V → Equiv.Perm V =>
        (∃ u, 2 * m ≤ Delta ⇑(E u)) ∨ (∃ u u', u ≠ u' ∧ m ≤ Xcross ⇑(E u) ⇑(E u'))) ⊆
      (univ.biUnion fun u => univ.filter fun E : V → Equiv.Perm V => 2 * m ≤ Delta ⇑(E u)) ∪
      ((univ.filter fun p : V × V => p.1 ≠ p.2).biUnion fun p =>
        univ.filter fun E : V → Equiv.Perm V => m ≤ Xcross ⇑(E p.1) ⇑(E p.2)) := by
    intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
    rcases hE with ⟨u, hu⟩ | ⟨u, u', huu, hX⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, Finset.mem_univ _, by simpa using hu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(u, u'), by simpa using huu, by simpa using hX⟩)
  have hc1 : (univ.biUnion fun u => univ.filter fun E : V → Equiv.Perm V =>
      2 * m ≤ Delta ⇑(E u)).card * m.factorial ≤ N * (N ^ 2 * Fintype.card (V → Equiv.Perm V)) := by
    calc _ ≤ (∑ u : V, (univ.filter fun E : V → Equiv.Perm V => 2 * m ≤ Delta ⇑(E u)).card) *
          m.factorial := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ u : V, (univ.filter fun E : V → Equiv.Perm V => 2 * m ≤ Delta ⇑(E u)).card *
          m.factorial := Finset.sum_mul _ _ _
      _ ≤ ∑ _u : V, N ^ 2 * Fintype.card (V → Equiv.Perm V) := Finset.sum_le_sum fun u _ => hA u
      _ = _ := by simp [N]
  have hc2 : ((univ.filter fun p : V × V => p.1 ≠ p.2).biUnion fun p =>
      univ.filter fun E : V → Equiv.Perm V => m ≤ Xcross ⇑(E p.1) ⇑(E p.2)).card * m.factorial ≤
      N ^ 2 * (N ^ 2 * 2 ^ m * Fintype.card (V → Equiv.Perm V)) := by
    calc _ ≤ (∑ p ∈ univ.filter fun p : V × V => p.1 ≠ p.2,
          (univ.filter fun E : V → Equiv.Perm V => m ≤ Xcross ⇑(E p.1) ⇑(E p.2)).card) *
          m.factorial := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ p ∈ univ.filter fun p : V × V => p.1 ≠ p.2,
          (univ.filter fun E : V → Equiv.Perm V => m ≤ Xcross ⇑(E p.1) ⇑(E p.2)).card *
          m.factorial := Finset.sum_mul _ _ _
      _ ≤ ∑ _p ∈ univ.filter fun p : V × V => p.1 ≠ p.2,
          N ^ 2 * 2 ^ m * Fintype.card (V → Equiv.Perm V) :=
          Finset.sum_le_sum fun p hp => hB p.1 p.2 (by simpa using hp)
      _ = (univ.filter fun p : V × V => p.1 ≠ p.2).card *
          (N ^ 2 * 2 ^ m * Fintype.card (V → Equiv.Perm V)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (N ^ 2) * (N ^ 2 * 2 ^ m * Fintype.card (V → Equiv.Perm V)) := by
          refine Nat.mul_le_mul_right _ ?_
          calc _ ≤ (univ : Finset (V × V)).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = N ^ 2 := by simp [N, sq]
  calc _ ≤ ((univ.biUnion fun u => univ.filter fun E : V → Equiv.Perm V => 2 * m ≤ Delta ⇑(E u)) ∪
      ((univ.filter fun p : V × V => p.1 ≠ p.2).biUnion fun p =>
        univ.filter fun E : V → Equiv.Perm V => m ≤ Xcross ⇑(E p.1) ⇑(E p.2))).card *
        m.factorial := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ ((univ.biUnion fun u => univ.filter fun E : V → Equiv.Perm V => 2 * m ≤ Delta ⇑(E u)).card +
      ((univ.filter fun p : V × V => p.1 ≠ p.2).biUnion fun p =>
        univ.filter fun E : V → Equiv.Perm V => m ≤ Xcross ⇑(E p.1) ⇑(E p.2)).card) *
        m.factorial := Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
    _ ≤ _ := by
        rw [add_mul]
        calc _ ≤ N * (N ^ 2 * Fintype.card (V → Equiv.Perm V)) +
            N ^ 2 * (N ^ 2 * 2 ^ m * Fintype.card (V → Equiv.Perm V)) := Nat.add_le_add hc1 hc2
          _ = _ := by ring

/-- A family is not bad if `D* < 2m`: the contrapositive of the three-way split used for `D*`. -/
theorem DStar_ge_imp_bad (E : V → Equiv.Perm V) {m : ℕ} (hm : 1 ≤ m) (hD : 2 * m ≤ DStar E) :
    (∃ u, 2 * m ≤ Delta ⇑(E u)) ∨ (∃ u u', u ≠ u' ∧ m ≤ Xcross ⇑(E u) ⇑(E u')) := by
  by_contra hcon
  push_neg at hcon
  have := DStar_lt_of_good E hm (fun u => hcon.1 u)
    (fun u u' huu => hcon.2 u u' huu)
  omega

/-- Numeric tail for `n = 128`, `m = 2n`: `(2^(3n) + 2^(4n) 2^(2n)) 2^900 < (2n)!`. -/
theorem tail_numeric : ((2 ^ 128) ^ 3 + (2 ^ 128) ^ 4 * 2 ^ 256) * 2 ^ 900 < Nat.factorial 256 := by
  decide +kernel

/-- Proposition 9 (HCTR++), `D* < 4n` for `n = 128`: among all families `E : V -> Perm V` of
ideal-cipher permutations indexed by the `2^128` keys, fewer than a `2^-900` fraction have
`D* >= 4n = 512` (Lemma 6 with `m = 2n` and union bounds over `2^n` and `2^{2n}` keys). -/
theorem hctrpp_DStar_tail (hV : Fintype.card V = 2 ^ 128) :
    (univ.filter fun E : V → Equiv.Perm V => 4 * 128 ≤ DStar E).card * 2 ^ 900 <
      Fintype.card (V → Equiv.Perm V) := by
  have hmN : 4 * 256 ≤ Fintype.card V := by rw [hV]; norm_num
  have hb := family_bad_le h2 256 (by norm_num) hmN
  rw [hV] at hb
  have hsub : (univ.filter fun E : V → Equiv.Perm V => 4 * 128 ≤ DStar E) ⊆
      univ.filter fun E : V → Equiv.Perm V =>
        (∃ u, 2 * 256 ≤ Delta ⇑(E u)) ∨ (∃ u u', u ≠ u' ∧ 256 ≤ Xcross ⇑(E u) ⇑(E u')) := by
    intro E hE
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE ⊢
    exact DStar_ge_imp_bad h2 E (by norm_num) (by omega)
  have hfam : 0 < Fintype.card (V → Equiv.Perm V) := Fintype.card_pos
  set B := (univ.filter fun E : V → Equiv.Perm V => 4 * 128 ≤ DStar E).card
  set F := Fintype.card (V → Equiv.Perm V)
  have hB : B * Nat.factorial 256 ≤
      ((2 ^ 128) ^ 3 + (2 ^ 128) ^ 4 * 2 ^ 256) * F := by
    calc B * Nat.factorial 256 ≤ (univ.filter fun E : V → Equiv.Perm V =>
        (∃ u, 2 * 256 ≤ Delta ⇑(E u)) ∨ (∃ u u', u ≠ u' ∧ 256 ≤ Xcross ⇑(E u) ⇑(E u'))).card *
        Nat.factorial 256 := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ _ := by
        exact hb
  have hnum : ((2 ^ 128) ^ 3 + (2 ^ 128) ^ 4 * 2 ^ 256) * 2 ^ 900 < Nat.factorial 256 := by
    decide +kernel
  have : B * 2 ^ 900 * Nat.factorial 256 < F * Nat.factorial 256 := by
    calc B * 2 ^ 900 * Nat.factorial 256 = (B * Nat.factorial 256) * 2 ^ 900 := by ring
      _ ≤ (((2 ^ 128) ^ 3 + (2 ^ 128) ^ 4 * 2 ^ 256) * F) * 2 ^ 900 :=
          Nat.mul_le_mul_right _ hB
      _ = (((2 ^ 128) ^ 3 + (2 ^ 128) ^ 4 * 2 ^ 256) * 2 ^ 900) * F := by ring
      _ < Nat.factorial 256 * F := Nat.mul_lt_mul_of_pos_right hnum hfam
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right this

end Tails

/-! ## Non-vacuity -/

/-- The constant family `E_u = id` has `D* >= |V|`: the event `D* >= 4n` is not empty. -/
theorem DStar_refl_ge (h2 : ∀ x : V, x + x = 0) {k : V} (hk : k ≠ 0) :
    Fintype.card V ≤ DStar (fun _ => Equiv.refl V) := by
  have : crossCount (⇑(Equiv.refl V)) (⇑(Equiv.refl V)) k k = Fintype.card V := by
    unfold crossCount
    rw [Finset.filter_true_of_mem, Finset.card_univ]
    intro q _
    simp only [Equiv.refl_apply]
    calc q + (q + k) = (q + q) + k := by rw [add_assoc]
      _ = k := by rw [h2, zero_add]
  rw [← this]
  exact crossCount_le_DStar (fun _ => Equiv.refl V) (u := 0) (u' := 0) (k := k) (μ := k) (Or.inr hk)

/-- Content lemma for `hctrpp_DStar_tail`: the hypothesis `|V| = 2^128` is met by `F_2^128`,
and some family has `D* >= 4n`, so the tail statement is not about an empty event. -/
theorem hctrpp_DStar_tail_content :
    Fintype.card (Fin 128 → ZMod 2) = 2 ^ 128 ∧ (∀ x : Fin 128 → ZMod 2, x + x = 0) ∧
      ∃ E : (Fin 128 → ZMod 2) → Equiv.Perm (Fin 128 → ZMod 2), 4 * 128 ≤ DStar E := by
  refine ⟨by simp, fun x => ?_, ⟨fun _ => Equiv.refl _, ?_⟩⟩
  · funext i; simp [CharTwo.add_self_eq_zero]
  · have hk : (Pi.single 0 1 : Fin 128 → ZMod 2) ≠ 0 := by
      intro h
      have := congrFun h 0
      simp at this
    refine le_trans ?_ (DStar_refl_ge (fun x => ?_) hk)
    · simp
    · funext i; simp [CharTwo.add_self_eq_zero]

abbrev V8 := ZMod 2 × ZMod 2 × ZMod 2

theorem V8_h2 : ∀ x : V8, x + x = 0 := by decide

/-- Content lemma for `hctrpp_equal_case_le_DStar`: on `F_2^3`, with the injective
`r -> (u,v)(r) = (r, 0)` and the identity family, the hypotheses hold, the equal-value count is
positive, and the bound is satisfied. -/
theorem hctrpp_equal_case_content :
    ∃ (E : V8 → Equiv.Perm V8) (u v : V8 → V8), Function.Injective (fun r => (u r, v r)) ∧
      ∃ re α β : V8, (α ≠ 0 ∨ β ≠ 0) ∧
        0 < (univ.filter fun pp => Fmid E u v re pp = Fmid E u v (re + β) (pp + α)).card ∧
        (univ.filter fun pp => Fmid E u v re pp = Fmid E u v (re + β) (pp + α)).card ≤ DStar E := by
  have hinj : Function.Injective (fun r : V8 => ((fun r : V8 => r) r, (fun _ : V8 => (0 : V8)) r)) :=
    fun a b h => by simpa using congrArg Prod.fst h
  refine ⟨fun _ => Equiv.refl _, fun r => r, fun _ => 0, hinj, 0, 0, (1, 0, 0),
    Or.inr (by decide), ?_,
    hctrpp_equal_case_le_DStar V8_h2 _ _ _ hinj 0 0 (1, 0, 0) (Or.inr (by decide))⟩
  rw [Finset.card_pos]
  exact ⟨0, by simp [Fmid]⟩

/-- Content lemma for `hctrpp_collision_le`: with a constant keystream, `Gamma > 0` and the count
of colliding `pp1` is positive and bounded by `D* + Gamma`. -/
theorem hctrpp_collision_content :
    ∃ (E : V8 → Equiv.Perm V8) (u v : V8 → V8) (KS : V8 → Unit) (re α β : V8),
      Function.Injective (fun r => (u r, v r)) ∧ (α ≠ 0 ∨ β ≠ 0) ∧ 0 < Gamma KS ∧
      0 < (univ.filter fun pp => KS (Fmid E u v re pp) = KS (Fmid E u v (re + β) (pp + α))).card ∧
      (univ.filter fun pp => KS (Fmid E u v re pp) = KS (Fmid E u v (re + β) (pp + α))).card ≤
        DStar E + Gamma KS := by
  have hinj : Function.Injective (fun r : V8 => ((fun r : V8 => r) r, (fun _ : V8 => (0 : V8)) r)) :=
    fun a b h => by simpa using congrArg Prod.fst h
  have hβ : ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) ≠ (0 : V8) := by decide
  have hcol := hctrpp_collision_le V8_h2 (fun _ : V8 => Equiv.refl V8) (fun r => r) (fun _ => 0)
    hinj (fun _ => ()) 0 0 ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 2)) (Or.inr hβ)
  refine ⟨fun _ => Equiv.refl _, fun r => r, fun _ => 0, fun _ => (), 0, 0, (1, 0, 0),
    hinj, Or.inr hβ, ?_, ?_, by convert hcol⟩
  · unfold Gamma
    rw [Finset.card_pos]
    exact ⟨0, by simp; exact ⟨1, by decide⟩⟩
  · rw [Finset.card_pos]
    exact ⟨0, by simp⟩

/-- Content lemma for `ppre_surjective`: `Lam = id` satisfies the hypothesis and the map is onto;
for `Lam = 0` the hypothesis fails and the map is not onto. -/
theorem ppre_content :
    (Function.Surjective (fun R : ZMod 2 × ZMod 2 => ((AddMonoidHom.id (ZMod 2 × ZMod 2)) R).2) ∧
      Function.Surjective fun x : ZMod 2 × (ZMod 2 × ZMod 2) =>
        ppre (0, 0) (AddMonoidHom.id (ZMod 2 × ZMod 2)) x.1 x.2) ∧
    ¬ Function.Surjective fun x : ZMod 2 × (ZMod 2 × ZMod 2) =>
        ppre (0, 0) (0 : ZMod 2 × ZMod 2 →+ ZMod 2 × ZMod 2) x.1 x.2 := by
  have hs : Function.Surjective (fun R : ZMod 2 × ZMod 2 =>
      ((AddMonoidHom.id (ZMod 2 × ZMod 2)) R).2) := fun y => ⟨(0, y), rfl⟩
  refine ⟨⟨hs, ppre_surjective (0, 0) _ hs⟩, ?_⟩
  intro h
  obtain ⟨x, hx⟩ := h (0, 1)
  simp [ppre] at hx

#print axioms hctrpp_equal_case_le_DStar
#print axioms hctrpp_collision_le
#print axioms hctrpp_DStar_tail
#print axioms ppre_eq_iff
#print axioms ppre_surjective
#print axioms hctrpp_equal_case_content
#print axioms hctrpp_collision_content
#print axioms hctrpp_DStar_tail_content
#print axioms ppre_content

end HctrD1
