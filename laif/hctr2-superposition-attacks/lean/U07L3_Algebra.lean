import Mathlib

/-!
# HCTR++ Lemma 3: the explicit subgroup and its dimension

`F` is a field of characteristic two (in the application `GF(2^{2n})`), `K` is an additive
group (the `n`-bit halves, `GF(2^n)`), and `ι : F ≃+ K × K` cuts a `2n`-bit value into its
leading and trailing halves. For a hash key `w` the linear part of a rest of two hash blocks
`δ = (δ₁, δ₂)` is `lam w δ = δ₁ w² + δ₂ w`.

`SP w₁ w₂` is the set of `(a, δ)` with `lam w₁ δ = lam w₂ δ` and `ι (lam w₁ δ) = (a, 0)`.
-/

set_option linter.unusedSectionVars false

namespace U07L3

section Algebra

variable {K F : Type*} [AddCommGroup K] [Field F] [CharP F 2]

/-- Linear part of a two-block rest for the hash key `w`. -/
def lamHom (w : F) : F × F →+ F where
  toFun δ := δ.1 * w ^ 2 + δ.2 * w
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring

/-- Linear part of a one-block rest. -/
def lam1Hom (w : F) : F →+ F where
  toFun δ := δ * w
  map_zero' := by simp
  map_add' x y := by ring

theorem lamHom_apply (w : F) (δ : F × F) : lamHom w δ = δ.1 * w ^ 2 + δ.2 * w := rfl

variable (ι : F ≃+ K × K)

/-- The hidden subgroup of HCTR++ with a rest of two hash blocks. -/
def SP (w1 w2 : F) : AddSubgroup (K × F × F) where
  carrier := {s | lamHom w1 s.2 = lamHom w2 s.2 ∧ ι (lamHom w1 s.2) = (s.1, 0)}
  zero_mem' := by simp; rfl
  add_mem' := by
    rintro ⟨a, δ⟩ ⟨a', δ'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨?_, ?_⟩
    · simp only [Prod.snd_add, map_add]; simp only at h1 h1'; rw [h1, h1']
    · simp only [Prod.snd_add, Prod.fst_add, map_add] at *
      rw [h2, h2']; simp
  neg_mem' := by
    rintro ⟨a, δ⟩ ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp only [Prod.snd_neg, map_neg] at *; rw [h1]
    · simp only [Prod.snd_neg, Prod.fst_neg, map_neg] at *
      rw [h2]; simp

theorem mem_SP {w1 w2 : F} {a : K} {d1 d2 : F} :
    (a, d1, d2) ∈ SP ι w1 w2 ↔
      lamHom w1 (d1, d2) = lamHom w2 (d1, d2) ∧ ι (lamHom w1 (d1, d2)) = (a, 0) := Iff.rfl

/-- The one-block hidden subgroup. -/
def S1 (w : F) : AddSubgroup (K × F) where
  carrier := {s | ι (lam1Hom w s.2) = (s.1, 0)}
  zero_mem' := by simp; rfl
  add_mem' := by
    rintro ⟨a, δ⟩ ⟨a', δ'⟩ h h'
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.fst_add, map_add] at *
    rw [h, h']; simp
  neg_mem' := by
    rintro ⟨a, δ⟩ h
    simp only [Set.mem_ofPred_eq, Prod.snd_neg, Prod.fst_neg, map_neg] at *
    rw [h]; simp

theorem mem_S1 {w : F} {a : K} {d : F} :
    (a, d) ∈ S1 ι w ↔ ι (d * w) = (a, 0) := Iff.rfl

/-- `Λ₁ δ + Λ₂ δ = (w₁ + w₂) (δ₁ (w₁ + w₂) + δ₂)`. -/
theorem lam_sub (w1 w2 : F) (δ : F × F) :
    lamHom w1 δ - lamHom w2 δ = (w1 - w2) * (δ.1 * (w1 + w2) + δ.2) := by
  simp only [lamHom_apply]; ring

theorem lam_diag (w1 w2 d : F) :
    lamHom w1 (d, d * (w1 + w2)) = d * (w1 * w2) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp only [lamHom_apply]
  linear_combination (d * w1 ^ 2) * h2

/-- (A2): the description of the hidden subgroup when `w₁ ≠ w₂`. -/
theorem mem_SP_iff {w1 w2 : F} (hw : w1 ≠ w2) (a : K) (d1 d2 : F) :
    (a, d1, d2) ∈ SP ι w1 w2 ↔ d2 = d1 * (w1 + w2) ∧ ι (d1 * (w1 * w2)) = (a, 0) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hne : w1 - w2 ≠ 0 := sub_ne_zero.mpr hw
  rw [mem_SP]
  constructor
  · rintro ⟨h1, h3⟩
    have h := lam_sub w1 w2 (d1, d2)
    rw [h1, sub_self] at h
    have h' : d1 * (w1 + w2) + d2 = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left hne
    have hd2 : d2 = d1 * (w1 + w2) := by
      linear_combination h' - (d1 * (w1 + w2)) * h2
    subst hd2
    refine ⟨rfl, ?_⟩
    rw [← lam_diag w1 w2 d1]; exact h3
  · rintro ⟨hd, h3⟩
    subst hd
    refine ⟨?_, by rw [lam_diag]; exact h3⟩
    have h := lam_sub w1 w2 (d1, d1 * (w1 + w2))
    have : d1 * (w1 + w2) + d1 * (w1 + w2) = 0 := by
      linear_combination (d1 * (w1 + w2)) * h2
    simp only at h
    rw [this, mul_zero] at h
    exact sub_eq_zero.mp h

/-- (A3): `K` is isomorphic to the hidden subgroup when `w₁ ≠ w₂` and `w₁ w₂ ≠ 0`. -/
noncomputable def spEquiv {w1 w2 : F} (hw : w1 ≠ w2) (hp : w1 * w2 ≠ 0) : K ≃+ SP ι w1 w2 :=
  AddEquiv.ofBijective
    ({ toFun := fun a =>
         ⟨(a, ι.symm (a, 0) * (w1 * w2)⁻¹, ι.symm (a, 0) * (w1 * w2)⁻¹ * (w1 + w2)), by
           rw [mem_SP_iff ι hw]
           refine ⟨rfl, ?_⟩
           rw [mul_assoc, inv_mul_cancel₀ hp, mul_one]; simp⟩
       map_zero' := by
         apply Subtype.ext; simp
       map_add' := by
         intro a b
         apply Subtype.ext
         simp only [AddSubgroup.coe_add, Prod.mk_add_mk]
         have : ((a + b, (0 : K)) : K × K) = (a, 0) + (b, 0) := by simp
         rw [this, map_add]
         refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [Prod.snd_add, Prod.fst_add] <;> ring } : K →+ SP ι w1 w2)
    (by
      constructor
      · intro a b h
        have := congrArg (fun s : SP ι w1 w2 => s.1.1) h
        simpa using this
      · rintro ⟨⟨a, d1, d2⟩, hs⟩
        rw [mem_SP_iff ι hw] at hs
        obtain ⟨hd, h3⟩ := hs
        refine ⟨a, Subtype.ext ?_⟩
        have hd1 : ι.symm (a, 0) * (w1 * w2)⁻¹ = d1 := by
          rw [← h3, AddEquiv.symm_apply_apply, mul_assoc, mul_inv_cancel₀ hp, mul_one]
        show (a, ι.symm (a, 0) * (w1 * w2)⁻¹, ι.symm (a, 0) * (w1 * w2)⁻¹ * (w1 + w2)) = (a, d1, d2)
        rw [hd1, hd])

theorem spEquiv_apply_fst {w1 w2 : F} (hw : w1 ≠ w2) (hp : w1 * w2 ≠ 0) (a : K) :
    ((spEquiv ι hw hp a : SP ι w1 w2) : K × F × F).1 = a := by
  simp [spEquiv]

/-- Cardinality of the hidden subgroup for `w₁ ≠ w₂`, `w₁ w₂ ≠ 0`: `|S_P| = |K|`. -/
theorem card_SP_generic {w1 w2 : F} (hw : w1 ≠ w2) (hp : w1 * w2 ≠ 0) :
    Nat.card (SP ι w1 w2) = Nat.card K :=
  (Nat.card_congr (spEquiv ι hw hp).toEquiv).symm

theorem card_F (ι : F ≃+ K × K) : Nat.card F = Nat.card K ^ 2 := by
  rw [Nat.card_congr ι.toEquiv, Nat.card_prod, sq]

/-- (A3): nonzero elements. -/
theorem spEquiv_ne_zero {w1 w2 : F} (hw : w1 ≠ w2) (hp : w1 * w2 ≠ 0) {a : K} (ha : a ≠ 0) :
    spEquiv ι hw hp a ≠ 0 := by
  intro h
  apply ha
  have := congrArg (fun s : SP ι w1 w2 => s.1.1) h
  rwa [spEquiv_apply_fst] at this

/-- (A4)(i): exactly one of `w₁, w₂` is zero: `|S_P| = |K|²` (dimension `2n`). -/
theorem card_SP_one_zero {w1 w2 : F} (hw : w1 ≠ w2) (hp : w1 * w2 = 0) :
    Nat.card (SP ι w1 w2) = Nat.card K ^ 2 := by
  rw [← card_F ι]
  refine (Nat.card_congr (AddEquiv.ofBijective
    ({ toFun := fun s : SP ι w1 w2 => s.1.2.1
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : SP ι w1 w2 →+ F) ?_).toEquiv)
  constructor
  · rintro ⟨⟨a, d1, d2⟩, hs⟩ ⟨⟨a', d1', d2'⟩, hs'⟩ h
    rw [mem_SP_iff ι hw] at hs hs'
    have h : d1 = d1' := h
    subst h
    have ha : a = a' := by
      have e := hs.2; have e' := hs'.2
      rw [hp, mul_zero, map_zero] at e e'
      have := e.symm.trans e'
      exact (Prod.ext_iff.mp this).1
    subst ha
    have : d2 = d2' := hs.1.trans hs'.1.symm
    subst this; rfl
  · intro d
    refine ⟨⟨(0, d, d * (w1 + w2)), ?_⟩, rfl⟩
    rw [mem_SP_iff ι hw]
    refine ⟨rfl, ?_⟩
    rw [hp, mul_zero, map_zero]; rfl

/-- (A4)(ii): `w₁ = w₂ = w ≠ 0`: `|S_P| = |K|³` (dimension `3n`). -/
theorem card_SP_equal {w : F} (hw : w ≠ 0) :
    Nat.card (SP ι w w) = Nat.card K ^ 3 := by
  have hc : Nat.card (F × K) = Nat.card K ^ 3 := by
    rw [Nat.card_prod, card_F ι]; ring
  rw [← hc]
  refine (Nat.card_congr (AddEquiv.ofBijective
    ({ toFun := fun s : SP ι w w => (s.1.2.1, s.1.1)
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : SP ι w w →+ F × K) ?_).toEquiv)
  constructor
  · rintro ⟨⟨a, d1, d2⟩, hs⟩ ⟨⟨a', d1', d2'⟩, hs'⟩ h
    have h1 : d1 = d1' := congrArg Prod.fst h
    have h2 : a = a' := congrArg Prod.snd h
    subst h1; subst h2
    have e : ι (lamHom w (d1, d2)) = ι (lamHom w (d1, d2')) := hs.2.trans hs'.2.symm
    have e2 := ι.injective e
    have : d2 * w = d2' * w := by
      simp only [lamHom_apply] at e2; linear_combination e2
    have := mul_right_cancel₀ hw this
    subst this; rfl
  · rintro ⟨d1, a⟩
    refine ⟨⟨(a, d1, (ι.symm (a, 0) - d1 * w ^ 2) * w⁻¹), ?_⟩, rfl⟩
    refine ⟨rfl, ?_⟩
    have : lamHom w (d1, (ι.symm (a, 0) - d1 * w ^ 2) * w⁻¹) = ι.symm (a, 0) := by
      simp only [lamHom_apply]
      field_simp
      ring
    rw [this]; simp

/-- (A4)(iii): `w₁ = w₂ = 0`: `|S_P| = |K|⁴` (dimension `4n`). -/
theorem card_SP_zero :
    Nat.card (SP ι (0 : F) 0) = Nat.card K ^ 4 := by
  have hc : Nat.card (F × F) = Nat.card K ^ 4 := by
    rw [Nat.card_prod, card_F ι]; ring
  rw [← hc]
  refine (Nat.card_congr (AddEquiv.ofBijective
    ({ toFun := fun s : SP ι (0 : F) 0 => (s.1.2.1, s.1.2.2)
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : SP ι (0 : F) 0 →+ F × F) ?_).toEquiv)
  have key : ∀ a d1 d2, (a, d1, d2) ∈ SP ι (0 : F) 0 → a = 0 := by
    intro a d1 d2 h
    have := h.2
    simp only [lamHom_apply] at this
    simp at this
    exact (Prod.ext_iff.mp this.symm).1
  constructor
  · rintro ⟨⟨a, d1, d2⟩, hs⟩ ⟨⟨a', d1', d2'⟩, hs'⟩ h
    have h1 : d1 = d1' := congrArg Prod.fst h
    have h2 : d2 = d2' := congrArg Prod.snd h
    subst h1; subst h2
    exact Subtype.ext (Prod.ext ((key a d1 d2 hs).trans (key a' d1 d2 hs').symm) rfl)
  · rintro ⟨d1, d2⟩
    exact ⟨⟨(0, d1, d2), by refine ⟨rfl, ?_⟩; simp [lamHom_apply]; rfl⟩, rfl⟩

/-- For `w₁ = w₂ = w ≠ 0` the description of (A2) is false when `K` is nontrivial. -/
theorem description_fails_equal [Nontrivial K] {w : F} (hw : w ≠ 0) :
    ∃ s ∈ SP ι w w, s.2.2 ≠ s.2.1 * (w + w) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨a, ha⟩ := exists_ne (0 : K)
  have hz : ι.symm (a, 0) ≠ 0 := by
    intro h
    apply ha
    have := congrArg ι h
    simp at this
    exact this
  refine ⟨(a, 0, ι.symm (a, 0) * w⁻¹), ⟨rfl, ?_⟩, ?_⟩
  · simp only [lamHom_apply]; simp [mul_assoc, inv_mul_cancel₀ hw]
  · have : w + w = 0 := by linear_combination w * h2
    simp only [this, mul_zero]
    exact mul_ne_zero hz (inv_ne_zero hw)

/-! ### One hash block -/

/-- (B2): for `w ≠ 0`, `a ↦ (a, ι⁻¹(a,0)/w)` is an additive bijection `K → S₁`. -/
noncomputable def s1Equiv {w : F} (hw : w ≠ 0) : K ≃+ S1 ι w :=
  AddEquiv.ofBijective
    ({ toFun := fun a => ⟨(a, ι.symm (a, 0) * w⁻¹), by
          rw [mem_S1, mul_assoc, inv_mul_cancel₀ hw, mul_one]; simp⟩
       map_zero' := by apply Subtype.ext; simp
       map_add' := by
         intro a b
         apply Subtype.ext
         simp only [AddSubgroup.coe_add, Prod.mk_add_mk]
         have : ((a + b, (0 : K)) : K × K) = (a, 0) + (b, 0) := by simp
         rw [this, map_add]
         refine Prod.ext rfl ?_
         simp only [Prod.snd_add]; ring } : K →+ S1 ι w)
    (by
      constructor
      · intro a b h
        have := congrArg (fun s : S1 ι w => s.1.1) h
        exact this
      · rintro ⟨⟨a, d⟩, hs⟩
        rw [mem_S1] at hs
        refine ⟨a, Subtype.ext ?_⟩
        have hd : ι.symm (a, 0) * w⁻¹ = d := by
          rw [← hs, AddEquiv.symm_apply_apply, mul_assoc, mul_inv_cancel₀ hw, mul_one]
        show (a, ι.symm (a, 0) * w⁻¹) = (a, d)
        rw [hd])

theorem card_S1 {w : F} (hw : w ≠ 0) : Nat.card (S1 ι w) = Nat.card K :=
  (Nat.card_congr (s1Equiv ι hw).toEquiv).symm

/-- (B2): for `w = 0`, `S₁ = {0} × F`, of cardinality `|K|²` (dimension `2n`). -/
theorem card_S1_zero : Nat.card (S1 ι (0 : F)) = Nat.card K ^ 2 := by
  rw [← card_F ι]
  refine (Nat.card_congr (AddEquiv.ofBijective
    ({ toFun := fun s : S1 ι (0 : F) => s.1.2
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : S1 ι (0 : F) →+ F) ?_).toEquiv)
  have key : ∀ a d, (a, d) ∈ S1 ι (0 : F) → a = 0 := by
    intro a d h
    rw [mem_S1] at h
    simp at h
    exact (Prod.ext_iff.mp h.symm).1
  constructor
  · rintro ⟨⟨a, d⟩, hs⟩ ⟨⟨a', d'⟩, hs'⟩ h
    have h1 : d = d' := h
    subst h1
    exact Subtype.ext (Prod.ext ((key a d hs).trans (key a' d hs').symm) rfl)
  · intro d
    exact ⟨⟨(0, d), by rw [mem_S1]; simp; rfl⟩, rfl⟩

/-! ### Keys of HCTR++ -/

/-- For hash keys `h₁ = (E c₁, E c₂)`, `h₂ = (E c₃, E c₄)` built from an injective `E` and
constants with `c₁ ≠ c₂`, `c₁ ≠ c₃`, `c₃ ≠ c₄`, and any unit `u`, the scaled keys
`w_i = h_i u` satisfy `w₁ ≠ w₂`, `w₁ ≠ 0`, `w₂ ≠ 0`, hence `w₁ w₂ ≠ 0`. -/
theorem hctrpp_keys_good (E : K → K) (hE : Function.Injective E) {c1 c2 c3 c4 : K}
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h34 : c3 ≠ c4) {u : F} (hu : u ≠ 0) :
    ι.symm (E c1, E c2) * u ≠ ι.symm (E c3, E c4) * u ∧
    ι.symm (E c1, E c2) * u ≠ 0 ∧ ι.symm (E c3, E c4) * u ≠ 0 ∧
    ι.symm (E c1, E c2) * u * (ι.symm (E c3, E c4) * u) ≠ 0 := by
  have n1 : ι.symm (E c1, E c2) * u ≠ 0 := by
    refine mul_ne_zero ?_ hu
    intro h
    have := congrArg ι h
    simp only [AddEquiv.apply_symm_apply, map_zero] at this
    exact h12 (hE ((Prod.ext_iff.mp this).1.trans (Prod.ext_iff.mp this).2.symm))
  have n2 : ι.symm (E c3, E c4) * u ≠ 0 := by
    refine mul_ne_zero ?_ hu
    intro h
    have := congrArg ι h
    simp only [AddEquiv.apply_symm_apply, map_zero] at this
    exact h34 (hE ((Prod.ext_iff.mp this).1.trans (Prod.ext_iff.mp this).2.symm))
  refine ⟨?_, n1, n2, mul_ne_zero n1 n2⟩
  intro h
  have h' := mul_right_cancel₀ hu h
  have := congrArg ι h'
  simp only [AddEquiv.apply_symm_apply] at this
  exact h13 (hE (Prod.ext_iff.mp this).1)

end Algebra

end U07L3
