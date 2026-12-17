import LegF

/-!
# Comparing one character value

A comparison at `x` uses only the response at `x`. If two distinct shifts
agree on the entire image of a quadratic, their ratios inject that image
into the character kernel. The kernel and a disjoint translate omit zero,
whereas the quadratic has at least half the field as its image.
-/

open Finset Polynomial
noncomputable section
namespace U08Z

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The oracle with hidden shift `D`. -/
def oracle (χ : MulChar F ℂ) (h : F[X]) (D x : F) : ℂ := χ (h.eval x - D)

/-- The one comparison on a proposed shift `E` and an observed response. -/
def matchesAt (χ : MulChar F ℂ) (h : F[X]) (E x : F) (response : ℂ) : Prop :=
  response = χ (h.eval x - E)

/-- Agreement at every point characterizes the shift for any quadratic. -/
theorem comparison_iff (χ : MulChar F ℂ) (hχ : χ ≠ 1) (h : F[X])
    (hd : h.natDegree = 2) (D E : F) :
    (∀ x, matchesAt χ h E x (oracle χ h D x)) ↔ E = D := by
  constructor
  · intro hall
    by_contra hne
    let S := univ.image (fun x => h.eval x)
    have hsize : Fintype.card F ≤ S.card * 2 := by
      calc
        Fintype.card F = ∑ y ∈ S, (LegF.fibre h y).card := by
          rw [← card_univ]
          exact card_eq_sum_card_image (fun x => h.eval x) univ
        _ ≤ ∑ _y ∈ S, 2 := sum_le_sum fun y _ =>
          (LegF.fibre_card_le h (by omega) y).trans_eq hd
        _ = S.card * 2 := by simp
    have hag : ∀ y ∈ S, χ (y - D) = χ (y - E) := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact hall x
    have hn : ∀ y ∈ S, y - E ≠ 0 := by
      intro y hy he
      have hy' := hag y hy
      rw [he, χ.map_zero, sub_eq_zero.mp he] at hy'
      have hne' : χ (E - D) ≠ 0 :=
        MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      exact hne' hy'
    let f := fun y : F => (y - D) / (y - E)
    have hi : Set.InjOn f (S : Set F) := by
      intro y hy z hz he
      have heq := (div_eq_div_iff (hn y hy) (hn z hz)).mp he
      apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hne))
      linear_combination heq
    let T := S.image f
    have ht : ∀ z ∈ T, χ z = 1 := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      have hu : χ (y - E) ≠ 0 :=
        MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr (hn y hy))
      apply mul_right_cancel₀ hu
      rw [← map_mul, one_mul, show f y * (y - E) = y - D from div_mul_cancel₀ _ (hn y hy)]
      exact hag y hy
    obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
    let U := T.image (fun z => (u : F) * z)
    have hu' : ∀ z ∈ U, χ z = χ (u : F) := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      rw [map_mul, ht w hw, mul_one]
    have hdis : Disjoint T U :=
      disjoint_left.mpr fun z hz hz' => hu ((hu' z hz').symm.trans (ht z hz))
    have hzero : (0 : F) ∉ T ∪ U := by
      intro hz
      rcases mem_union.mp hz with h | h
      · exact zero_ne_one (χ.map_zero.symm.trans (ht 0 h))
      · have hnu : χ (u : F) ≠ 0 := MulChar.apply_ne_zero_iff.mpr u.isUnit
        exact hnu ((hu' 0 h).symm.trans χ.map_zero)
    have htcard : T.card = S.card := card_image_of_injOn hi
    have hucard : U.card = T.card :=
      card_image_of_injective (f := fun z => (u : F) * z) T (fun _ _ => mul_left_cancel₀ u.ne_zero)
    have hc := card_lt_univ_of_notMem hzero
    rw [card_union_of_disjoint hdis, hucard, htcard] at hc
    omega
  · rintro rfl x
    rfl

/-- Two distinct nonsquares give identical trivial character tables for `X²` over five elements. -/
theorem comparison_without_nontrivial :
    (3 : ZMod 5) ≠ 2 ∧ ∀ x : ZMod 5,
      matchesAt 1 (X ^ 2) 3 x (oracle 1 (X ^ 2) 2 x) := by
  refine ⟨by decide, fun x => ?_⟩
  have hn : ∀ t : ZMod 5, t ^ 2 - 2 ≠ 0 ∧ t ^ 2 - 3 ≠ 0 := by decide
  simp only [matchesAt, oracle, eval_pow, eval_X]
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (hn x).1),
    MulChar.one_apply (isUnit_iff_ne_zero.mpr (hn x).2)]

end U08Z
