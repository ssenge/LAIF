import U07P_Bound

/-!
# Proposition 8 for CHCTR

The two ciphers are independent uniform permutations of the binary field.
Their hash points are f(Eᵢ(0)) for a common injection f, including multiplication
by the inverse of x^128 for nonzero x. Equal points have probability 2^(-128).
The exceptional set also includes Δ(E₁) ≥ 256, Δ(E₂) ≥ 256 and Φ(E₂) ≥ 128.
Its complement gives the strict numerical bound simultaneously for every tweak.

The probabilities are uniform finite counts. No primitive costs enter.
-/

namespace U07P
open Finset SimonHCTR HctrE HctrG

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- Proposition 8. The deterministic estimate applies to every distinct pair
of hash points, including pairs in the exceptional set for the numerical estimate. -/
theorem prop8 (hcard : Fintype.card K = 2 ^ 128) {f : K → K} (hf : Function.Injective f) :
    ((univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => WConc f p.1 p.2)).card : ℝ) /
        Fintype.card (Equiv.Perm K × Equiv.Perm K) = 1 / 2 ^ 128 ∧
    ((HctrC.badC (WConc f)).card : ℝ) / Fintype.card (Equiv.Perm K × Equiv.Perm K) <
        1 / 2 ^ 127 ∧
    (2 * 128 + 2 * 128 ^ 2 : ℝ) / 2 ^ 128 < 1 / 2 ^ 112 ∧
    ∀ (π₁ π₂ : Equiv.Perm K) {l : ℕ} [NeZero l] (k₁ k₂ : HCTR2Key K l),
      (⇑π₁ = k₁.E) → (⇑π₂ = k₂.E) →
      k₁.lam = lamPoly l (f (π₁ 0)) → k₂.lam = lamPoly l (f (π₂ 0)) →
      (∀ s, k₁.X s 0 = k₁.E (s + 1)) → (∀ s, k₂.X s 0 = k₂.E (s + 1)) →
      (f (π₁ 0) ≠ f (π₂ 0) → epsilon k₁ k₂ ≤
        ((HctrC.deltaMax k₁.E : ℝ) + HctrC.phiMax k₂.E * HctrC.deltaMax k₂.E) / 2 ^ 128) ∧
      ((π₁, π₂) ∉ HctrC.badC (WConc f) →
        f (π₁ 0) ≠ f (π₂ 0) ∧
        epsilon k₁ k₂ < (2 * 128 + 2 * 128 ^ 2 : ℝ) / 2 ^ 128 ∧
        epsilon k₁ k₂ < 1 / 2 ^ 112) := by
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm K × Equiv.Perm K) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_, HctrC.chctr_eps_numeric, ?_⟩
  · have he := coincidence_count hf
    rw [hcard] at he
    rw [div_eq_div_iff hp.ne' (by positivity), one_mul]
    exact_mod_cast he
  · rw [div_lt_div_iff₀ hp (by positivity), one_mul]
    exact_mod_cast (U07P8.prop8_concrete hcard hf).1
  intro π₁ π₂ l hl k₁ k₂ h₁ h₂ hl₁ hl₂ hX₁ hX₂
  have hE₁ : Function.Injective k₁.E := h₁ ▸ π₁.injective
  have hE₂ : Function.Injective k₂.E := h₂ ▸ π₂.injective
  have hdet := fun hw : f (π₁ 0) ≠ f (π₂ 0) =>
    prop8_bound hcard hw k₁ k₂ hl₁ hl₂ hE₁ hE₂ hX₁ hX₂
  refine ⟨hdet, ?_⟩
  intro hg
  simp only [HctrC.badC, mem_filter, mem_univ, true_and, not_or, not_le] at hg
  obtain ⟨hd₁, hd₂, hp₂, hw⟩ := hg
  have h := hdet hw
  rw [← h₁, ← h₂] at h
  have hn : HctrC.deltaMax π₁ + HctrC.phiMax π₂ * HctrC.deltaMax π₂ <
      2 * 128 + 2 * 128 ^ 2 := by
    have hm := Nat.mul_le_mul hp₂.le hd₂.le
    omega
  have ht : epsilon k₁ k₂ < (2 * 128 + 2 * 128 ^ 2 : ℝ) / 2 ^ 128 := by
    refine h.trans_lt (div_lt_div_of_pos_right ?_ (by positivity))
    exact_mod_cast hn
  exact ⟨hw, ht, ht.trans HctrC.chctr_eps_numeric⟩

/-- On the field of order 2^128 the identity gives good pairs, whereas a constant
hash point puts every pair in the exceptional set. -/
theorem prop8_content :
    Fintype.card F128 = 2 ^ 128 ∧ Function.Injective (id : F128 → F128) ∧
    HctrC.badC (WConc (fun _ : F128 => 0)) = univ ∧
    ∃ (π₁ π₂ : Equiv.Perm F128) (k₁ k₂ : HCTR2Key F128 2),
      (⇑π₁ = k₁.E) ∧ (⇑π₂ = k₂.E) ∧
      k₁.lam = lamPoly 2 (π₁ 0) ∧ k₂.lam = lamPoly 2 (π₂ 0) ∧
      (∀ s, k₁.X s 0 = k₁.E (s + 1)) ∧ (∀ s, k₂.X s 0 = k₂.E (s + 1)) ∧
      (π₁, π₂) ∉ HctrC.badC (WConc id) ∧ π₁ 0 ≠ π₂ 0 ∧ epsilon k₁ k₂ < 1 / 2 ^ 112 := by
  obtain ⟨hi, ⟨p, q, k, k', hp, hq, hk, hk', hg, hx, hx', hw⟩, _⟩ :=
    U07P8.prop8_concrete_content card_F128
  have h := (prop8 card_F128 hi).2.2.2 p q k k' hp hq hk hk' hx hx'
  refine ⟨card_F128, hi, ?_, p, q, k, k', hp, hq, hk, hk', hx, hx', hg, hw, (h.2 hg).2.2⟩
  apply Finset.eq_univ_of_forall
  intro p
  simp [HctrC.badC, WConc]

noncomputable section Examples

/-- A fibre of x ↦ x(x+a) has at most two elements. -/
theorem quadratic_card (a b : K) :
    (univ.filter (fun x : K => x * (x + a) = b)).card ≤ 2 := by
  by_cases h : ∃ r : K, r * (r + a) = b
  · obtain ⟨r, hr⟩ := h
    refine le_trans (Finset.card_le_card ?_) (Finset.card_le_two (a := r) (b := r + a))
    intro x hx
    rw [mem_insert, mem_singleton]
    apply (quadratic_roots r (r + a) x).mp
    rw [SimonHCTR.add_add_cancel_left', hr, CharTwo.add_eq_zero, ← (mem_filter.mp hx).2]
    ring
  · have he : (univ.filter (fun x : K => x * (x + a) = b)) = ∅ :=
      filter_eq_empty_iff.mpr fun ⦃x⦄ _ hx => h ⟨x, hx⟩
    simp [he]

/-- Inversion followed by translation by c. -/
def invShift (c : K) : Equiv.Perm K where
  toFun x := x⁻¹ + c
  invFun y := (y - c)⁻¹
  left_inv x := by simp
  right_inv y := by simp

/-- Away from zero and a, a differential of inversion is a quadratic equation. -/
theorem invShift_delta (c : K) : HctrC.deltaMax (invShift c) ≤ 4 := by
  rw [HctrC.deltaMax, Finset.sup_le_iff]
  rintro ⟨a, b⟩ hab
  have ha : a ≠ 0 := (mem_filter.mp (mem_product.mp hab).1).2
  let s := univ.filter (fun x : K => x * (x + a) = a / b)
  have hc : (({0, a} : Finset K) ∪ s).card ≤ 4 :=
    (card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two (quadratic_card a (a / b)))
  refine (Finset.card_le_card ?_).trans hc
  intro x hx
  have he : x⁻¹ + c + ((x + a)⁻¹ + c) = b := (mem_filter.mp hx).2
  rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero] at he
  rw [mem_union, mem_insert, mem_singleton]
  by_cases hx₀ : x = 0
  · exact Or.inl (Or.inl hx₀)
  by_cases hxa : x = a
  · exact Or.inl (Or.inr hxa)
  have hn := SimonHCTR.add_ne_zero_of_ne hxa
  have hm : x * (x + a) * b = a := by
    calc
      _ = x * x⁻¹ * (x + a) + x * ((x + a) * (x + a)⁻¹) := by rw [← he]; ring
      _ = a := by
        rw [mul_inv_cancel₀ hx₀, mul_inv_cancel₀ hn, one_mul, mul_one, add_comm (x + a),
          SimonHCTR.add_add_cancel_left']
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hm
    exact ha hm.symm
  exact Or.inr (mem_filter.mpr ⟨mem_univ _, (eq_div_iff hb).mpr hm⟩)

/-- Each fibre of x ↦ x + x⁻¹ contains at most two nonzero elements. -/
theorem invShift_phi : HctrC.phiMax (invShift (0 : K)) ≤ 3 := by
  rw [HctrC.phiMax, Finset.sup_le_iff]
  intro v _
  let s := univ.filter (fun x : K => x * (x + v) = 1)
  have hc : (({0} : Finset K) ∪ s).card ≤ 3 := by
    refine (card_union_le _ _).trans ?_
    rw [card_singleton]
    exact Nat.add_le_add (le_refl 1) (quadratic_card v 1)
  refine (Finset.card_le_card ?_).trans hc
  intro x hx
  rw [mem_union, mem_singleton]
  by_cases hx₀ : x = 0
  · exact Or.inl hx₀
  have he : x + (x⁻¹ + 0) = v := (mem_filter.mp hx).2
  rw [add_zero] at he
  refine Or.inr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  rw [← he, SimonHCTR.add_add_cancel_left', mul_inv_cancel₀ hx₀]

/-- Two rest blocks with counters one and b, zero affine constant and f = id. -/
def exampleKey (c b : K) : HCTR2Key K 2 where
  E := invShift c
  Einv := (invShift c).symm
  L := invShift c 1
  X := fun s => ![invShift c (s + 1), invShift c (s + b)]
  c := 0
  lam := lamPoly 2 (invShift c 0)

/-- With inversion in both layers, the cascade is the identity. -/
theorem inversion_epsilon (b : K) : epsilon (exampleKey 0 b) (exampleKey 0 b) = 1 := by
  let k := exampleKey 0 b
  have hi : k.Einv = k.E := by
    funext x
    change (x - 0)⁻¹ = x⁻¹ + 0
    simp
  have hi' : ∀ x, k.Einv (k.E x) = x := (invShift (0 : K)).symm_apply_apply
  have he : ∀ u v, k.enc u v = k.dec u v := by
    intro u v
    simp only [HCTR2Key.enc, HCTR2Key.dec, hi, add_comm]
  have hg : ∀ x, HctrC.gC k k x = 0 := by
    rintro ⟨m, n⟩
    change k.enc (k.enc m n).1 (k.enc m n).2 + (m, n) = 0
    rw [he (k.enc m n).1 (k.enc m n).2, k.dec_enc hi', prod_add_self]
  have hp : ∀ t, HctrC.collProb (HctrC.gC k k) t = 1 := by
    intro t
    have hzero : HctrC.gC k k = fun _ => 0 := funext hg
    rw [hzero]
    exact HctrC.collProb_zero (fun _ : K × (Fin 2 → K) => (0 : K × (Fin 2 → K)))
  change epsilon k k = 1
  apply le_antisymm
  · exact (epsilon_le_iff k k 1).mpr fun t _ => (hp t).le
  · have h := (epsilon_le_iff k k _).mp le_rfl (1, 0) (one_shift_outside k k)
    rwa [hp] at h

abbrev F32 := GaloisField 2 5

local instance : Fintype F32 := Fintype.ofFinite _
local instance : DecidableEq F32 := Classical.decEq _

/-- Over the field of order 32 the hash points one and zero give a strict bound
below one. With two zero points the same estimate fails even at the shift (1,0). -/
theorem prop8_bound_content (b : F32) :
    let k := exampleKey 1 b
    let j := exampleKey 0 b
    Fintype.card F32 = 2 ^ 5 ∧
    k.E 0 ≠ j.E 0 ∧ k.lam = lamPoly 2 (k.E 0) ∧ j.lam = lamPoly 2 (j.E 0) ∧
    Function.Injective k.E ∧ Function.Injective j.E ∧
    (∀ s, k.X s 0 = k.E (s + 1)) ∧ (∀ s, j.X s 0 = j.E (s + 1)) ∧
    epsilon k j ≤ ((HctrC.deltaMax k.E : ℝ) + HctrC.phiMax j.E * HctrC.deltaMax j.E) / 2 ^ 5 ∧
    epsilon k j < 1 ∧
    WConc id (invShift (0 : F32)) (invShift 0) ∧ (1, 0) ∉ SC j j ∧
    epsilon j j = 1 ∧
    ¬ epsilon j j ≤ ((HctrC.deltaMax j.E : ℝ) + HctrC.phiMax j.E * HctrC.deltaMax j.E) / 2 ^ 5 := by
  let k := exampleKey 1 b
  let j := exampleKey 0 b
  have hc : Fintype.card F32 = 2 ^ 5 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 5 (by norm_num)
  have hw : k.E 0 ≠ j.E 0 := by
    change (0 : F32)⁻¹ + 1 ≠ (0 : F32)⁻¹ + 0
    simp
  have h₁ : Function.Injective k.E := (invShift (1 : F32)).injective
  have h₂ : Function.Injective j.E := (invShift (0 : F32)).injective
  have hd := prop8_bound hc hw k j rfl rfl h₁ h₂ (fun _ => rfl) (fun _ => rfl)
  have ht (c : F32) :
      ((HctrC.deltaMax (invShift c) : ℝ) + HctrC.phiMax j.E * HctrC.deltaMax j.E) / 2 ^ 5 < 1 := by
    have hn : HctrC.deltaMax (invShift c) + HctrC.phiMax j.E * HctrC.deltaMax j.E ≤ 16 :=
      Nat.add_le_add (invShift_delta c)
        (Nat.mul_le_mul (invShift_phi (K := F32)) (invShift_delta (0 : F32)))
    rw [div_lt_one (by positivity)]
    have hn' : (HctrC.deltaMax (invShift c) : ℝ) + HctrC.phiMax j.E * HctrC.deltaMax j.E ≤ 16 := by
      exact_mod_cast hn
    exact hn'.trans_lt (by norm_num)
  refine ⟨hc, hw, rfl, rfl, h₁, h₂, fun _ => rfl, fun _ => rfl, hd, hd.trans_lt (ht 1),
    rfl, one_shift_outside j j, inversion_epsilon b, ?_⟩
  exact not_le.mpr ((ht 0).trans_eq (inversion_epsilon b).symm)

end Examples
end U07P
