import Mathlib
import UnitriHSPMain

/-!
# Directions of subgroups of U₄(F_p)

The map `π(g) = (b1, c2)` is a homomorphism onto `F_p²` with kernel `K`. For a direction `δ`
the preimage `F_δ` of the line `F_p δ` is a subgroup. A subgroup `H` with `|π(H)| ≤ p`
has image `0` or a line `F_p δ0`, and then meets every `F_δ` of another direction exactly in `H ∩ K`.
-/

namespace UnitriHSP
variable {p : ℕ} [Fact p.Prime]

/-- The homomorphism `g ↦ (b1, c2)` to `F_p²`. -/
def proj : U4 p →* Multiplicative (ZMod p × ZMod p) where
  toFun g := Multiplicative.ofAdd (g.b1, g.c2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem proj_apply (g : U4 p) : (proj g).toAdd = (g.b1, g.c2) := rfl

/-- The kernel `K = {b1 = c2 = 0}`. -/
def Kgrp (p : ℕ) [Fact p.Prime] : Subgroup (U4 p) := (proj : U4 p →* _).ker

theorem mem_Kgrp (g : U4 p) : g ∈ Kgrp p ↔ g.b1 = 0 ∧ g.c2 = 0 := by
  unfold Kgrp
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have := congrArg Multiplicative.toAdd h
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rintro ⟨h1, h2⟩
    exact congrArg Multiplicative.ofAdd (Prod.ext h1 h2)

/-- `F_δ`: the preimage of the line through `δ`. -/
def Fsub (δ : ZMod p × ZMod p) : Subgroup (U4 p) where
  carrier := {g | ∃ t : ZMod p, (g.b1, g.c2) = t • δ}
  one_mem' := ⟨0, by change ((0 : ZMod p), (0 : ZMod p)) = (0 : ZMod p) • δ; simp⟩
  mul_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    have h1 : (mul a b).b1 = a.b1 + b.b1 := rfl
    have h2 : (mul a b).c2 = a.c2 + b.c2 := rfl
    change ((mul a b).b1, (mul a b).c2) = _
    rw [h1, h2, add_smul, ← hs, ← ht]; rfl
  inv_mem' := by
    rintro a ⟨s, hs⟩
    refine ⟨-s, ?_⟩
    change (-a.b1, -a.c2) = _
    rw [neg_smul, ← hs]; rfl

theorem mem_Fsub (δ : ZMod p × ZMod p) (g : U4 p) :
    g ∈ Fsub δ ↔ ∃ t : ZMod p, (g.b1, g.c2) = t • δ := Iff.rfl

/-- Lemma 1(b): `K ≤ F_δ`. -/
theorem Kgrp_le_Fsub (δ : ZMod p × ZMod p) : Kgrp p ≤ Fsub δ := by
  intro g hg
  rw [mem_Kgrp] at hg
  exact ⟨0, by simp [hg.1, hg.2]⟩

/-- `F_(1,s)` is the subgroup `line s` of the existing development. -/
theorem Fsub_one (s : ZMod p) : Fsub (1, s) = line s := by
  ext g
  rw [mem_Fsub, mem_line]
  constructor
  · rintro ⟨t, ht⟩
    have h1 : g.b1 = t := by simpa using congrArg Prod.fst ht
    have h2 : g.c2 = t * s := by simpa using congrArg Prod.snd ht
    change g.c2 = s * g.b1
    rw [h2, h1, mul_comm]
  · intro h
    exact ⟨g.b1, by ext <;> simp [show g.c2 = s * g.b1 from h, mul_comm]⟩

/-- A subgroup image of size at most `p` in `F_p²` is `0` or a line. -/
theorem image_zero_or_line {S : Set (ZMod p × ZMod p)}
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (h0 : (0 : ZMod p × ZMod p) ∈ S)
    (hcard : S.ncard ≤ p) :
    S = {0} ∨ ∃ δ0 : ZMod p × ZMod p, δ0 ≠ 0 ∧ S = {x | ∃ t : ZMod p, x = t • δ0} := by
  by_cases hS : S = {0}
  · exact Or.inl hS
  right
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ S, x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hS (Set.eq_singleton_iff_unique_mem.mpr ⟨h0, h⟩)
  refine ⟨x, hx0, ?_⟩
  have hnat : ∀ n : ℕ, n • x ∈ S := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [succ_nsmul]; exact hadd _ ih _ hx
  have hsub : {y | ∃ t : ZMod p, y = t • x} ⊆ S := by
    rintro _ ⟨t, rfl⟩
    have : t • x = (t.val) • x := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    rw [this]; exact hnat _
  have hL : {y | ∃ t : ZMod p, y = t • x} = Set.range (fun t : ZMod p => t • x) := by
    ext y; simp [eq_comm]
  have hLc : ({y | ∃ t : ZMod p, y = t • x}).ncard = p := by
    rw [hL, ← Set.image_univ, Set.ncard_image_of_injective _ (smul_left_injective (ZMod p) hx0),
      Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  symm
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hLc]; exact hcard) (Set.toFinite S)

/-- The image of `H` in `F_p²`. -/
def imgH (H : Subgroup (U4 p)) : Set (ZMod p × ZMod p) := (fun g : U4 p => (g.b1, g.c2)) '' (H : Set (U4 p))

theorem imgH_add {H : Subgroup (U4 p)} {x y : ZMod p × ZMod p} (hx : x ∈ imgH H) (hy : y ∈ imgH H) :
    x + y ∈ imgH H := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, H.mul_mem ha hb, rfl⟩

theorem imgH_zero (H : Subgroup (U4 p)) : (0 : ZMod p × ZMod p) ∈ imgH H :=
  ⟨1, H.one_mem, rfl⟩

/-- Lemma 2 (direction lemma). If `|π(H)| ≤ p` then either `H ≤ K`, or `π(H)` is a line `F_p δ0` and
`H ≤ F_δ0`, `H ⊄ K`, and `H ∩ F_δ = H ∩ K` for every direction `δ` not on that line. -/
theorem lemma2_direction (H : Subgroup (U4 p)) (hcard : (imgH H).ncard ≤ p) :
    H ≤ Kgrp p ∨ ∃ δ0 : ZMod p × ZMod p, δ0 ≠ 0 ∧ imgH H = {x | ∃ t : ZMod p, x = t • δ0} ∧
      H ≤ Fsub δ0 ∧ ¬ H ≤ Kgrp p ∧
      ∀ δ : ZMod p × ZMod p, (¬ ∃ t : ZMod p, δ0 = t • δ) → H ⊓ Fsub δ = H ⊓ Kgrp p := by
  rcases image_zero_or_line (fun x hx y hy => imgH_add hx hy) (imgH_zero H) hcard with h | ⟨δ0, hδ0, h⟩
  · left
    intro g hg
    have : (g.b1, g.c2) ∈ imgH H := ⟨g, hg, rfl⟩
    rw [h] at this
    rw [mem_Kgrp]
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · right
    refine ⟨δ0, hδ0, h, ?_, ?_, ?_⟩
    · intro g hg
      have : (g.b1, g.c2) ∈ imgH H := ⟨g, hg, rfl⟩
      rw [h] at this
      obtain ⟨t, ht⟩ := this
      exact ⟨t, ht⟩
    · intro hle
      have : δ0 ∈ imgH H := by rw [h]; exact ⟨1, by simp⟩
      obtain ⟨g, hg, hgδ⟩ := this
      have := (mem_Kgrp g).mp (hle hg)
      apply hδ0
      rw [← hgδ]
      exact Prod.ext this.1 this.2
    · intro δ hδ
      apply le_antisymm
      · rintro x ⟨hxH, hxF⟩
        refine ⟨hxH, ?_⟩
        have hx : (x.b1, x.c2) ∈ imgH H := ⟨x, hxH, rfl⟩
        rw [h] at hx
        obtain ⟨t0, ht0⟩ := hx
        obtain ⟨s, hs⟩ := hxF
        by_cases ht : t0 = 0
        · show x ∈ Kgrp p
          rw [mem_Kgrp]
          rw [ht, zero_smul] at ht0
          exact ⟨congrArg Prod.fst ht0, congrArg Prod.snd ht0⟩
        · exfalso
          apply hδ
          refine ⟨t0⁻¹ * s, ?_⟩
          have : t0 • δ0 = s • δ := ht0.symm.trans hs
          calc δ0 = t0⁻¹ • (t0 • δ0) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
            _ = (t0⁻¹ * s) • δ := by rw [this, smul_smul]
      · exact le_inf inf_le_left (inf_le_right.trans (Kgrp_le_Fsub δ))

/-- Cardinality of the image: `|H ∩ K| · |π(H)| = |H|`. -/
theorem card_inter_mul_card_img (H : Subgroup (U4 p)) :
    Nat.card (H ⊓ Kgrp p : Subgroup (U4 p)) * (imgH H).ncard = Nat.card H := by
  have h := Subgroup.card_ker_mul_card_range ((proj : U4 p →* _).domRestrict H)
  have e1 : Nat.card ((proj : U4 p →* _).domRestrict H).ker = Nat.card (H ⊓ Kgrp p : Subgroup (U4 p)) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, by
          have := x.2
          rw [MonoidHom.mem_ker] at this
          exact (MonoidHom.mem_ker).mpr this⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, by
          rw [MonoidHom.mem_ker]
          exact (MonoidHom.mem_ker).mp x.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  have e2 : Nat.card ((proj : U4 p →* _).domRestrict H).range = (imgH H).ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun m => ⟨Multiplicative.toAdd m.1, by
          obtain ⟨⟨x, hx⟩, hm⟩ := m.2
          exact ⟨x, hx, by rw [← hm]; rfl⟩⟩
        invFun := fun y => ⟨Multiplicative.ofAdd y.1, by
          obtain ⟨x, hx, hy⟩ := y.2
          exact ⟨⟨x, hx⟩, by rw [← hy]; rfl⟩⟩
        left_inv := fun m => rfl
        right_inv := fun y => rfl }
  rw [e1, e2] at h
  exact h

/-- Every element other than the identity has order `p` (`p ≥ 5`). -/
theorem orderOf_eq_p (hp : 5 ≤ p) {g : U4 p} (hg : g ≠ 1) : orderOf g = p :=
  orderOf_eq_prime (by rw [← pw_eq_pow]; exact pw_cast_zero hp g p (ZMod.natCast_self p)) hg

/-- Stage `Cyc`: `H ∩ K` trivial and `|H| ≤ p` give `|π(H)| ≤ p`. -/
theorem img_card_cyc (H : Subgroup (U4 p)) (hK : H ⊓ Kgrp p = ⊥) (hH : Nat.card H ≤ p) :
    (imgH H).ncard ≤ p := by
  have h := card_inter_mul_card_img H
  rw [hK, Subgroup.card_bot, one_mul] at h
  omega

/-- Stage `Pair`: `H ∩ K = ⟨h1⟩` with `h1 ≠ e` and `|H| ≤ p²` give `|π(H)| ≤ p`. -/
theorem img_card_pair (hp : 5 ≤ p) (H : Subgroup (U4 p)) {h1 : U4 p} (h1ne : h1 ≠ 1)
    (hK : H ⊓ Kgrp p = Subgroup.zpowers h1) (hH : Nat.card H ≤ p ^ 2) :
    (imgH H).ncard ≤ p := by
  have h := card_inter_mul_card_img H
  rw [hK, Nat.card_zpowers, orderOf_eq_p hp h1ne] at h
  have hp0 : 0 < p := by omega
  by_contra hc
  push Not at hc
  have : p * (p + 1) ≤ p * (imgH H).ncard := Nat.mul_le_mul_left p hc
  nlinarith

/-! ### Lemma 4: `F_δ` as a semidirect product `F_p⁴ ⋊ Z_p` -/

/-- The action `M_δ^k` on `v = (z, b2, c1, a)`, with `δ = (u, w)`. -/
def Mact (u w k : ZMod p) (v : V p) : V p :=
  (v.1, v.2.1 + k * u * v.1, v.2.2.1 - k * w * v.1,
    v.2.2.2 + k * u * v.2.2.1 - k * w * v.2.1 - k ^ 2 * u * w * v.1)

/-- The generator `d^k = I + kN`. -/
def dstep (u w k : ZMod p) : U4 p := ⟨k * u, 0, k * w, 0, 0, 0⟩

/-- The semidirect product law `(v,k)(w',l) = (v + M^k w', k + l)`. -/
def gmul (u w : ZMod p) (x y : V p × ZMod p) : V p × ZMod p := (x.1 + Mact u w x.2 y.1, x.2 + y.2)

/-- `Θ_δ(v,k) = κ(v) d^k`. -/
def Theta (u w : ZMod p) (x : V p × ZMod p) : U4 p := mul (block x.1) (dstep u w x.2)

theorem Mact_zero (u w : ZMod p) (v : V p) : Mact u w 0 v = v := by
  simp [Mact]

theorem Mact_add (u w k l : ZMod p) (v : V p) :
    Mact u w (k + l) v = Mact u w k (Mact u w l v) := by
  simp only [Mact, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> ring

theorem Mact_p (u w : ZMod p) (v : V p) : Mact u w (p : ZMod p) v = v := by
  rw [ZMod.natCast_self, Mact_zero]

theorem Mact_linear (u w k : ZMod p) (v v' : V p) :
    Mact u w k (v + v') = Mact u w k v + Mact u w k v' := by
  simp only [Mact, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring

theorem dstep_add (u w k l : ZMod p) : dstep u w (k + l) = mul (dstep u w k) (dstep u w l) := by
  ext <;> simp [dstep, mul] <;> ring

/-- Lemma 4(i): `d^k κ(v) = κ(M^k v) d^k`. -/
theorem dstep_conj (u w k : ZMod p) (v : V p) :
    mul (dstep u w k) (block v) = mul (block (Mact u w k v)) (dstep u w k) := by
  ext <;> simp [dstep, block, mul, Mact] <;> ring

theorem block_add (v v' : V p) : block (v + v') = mul (block v) (block v') := by
  ext <;> simp [block, mul]

/-- Lemma 4(ii): `Θ_δ` respects the product. -/
theorem Theta_mul (u w : ZMod p) (x y : V p × ZMod p) :
    Theta u w (gmul u w x y) = mul (Theta u w x) (Theta u w y) := by
  obtain ⟨⟨z, b2, c1, a⟩, k⟩ := x
  obtain ⟨⟨z', b2', c1', a'⟩, l⟩ := y
  ext <;> simp [Theta, gmul, mul, block, dstep, Mact] <;> ring

/-- Coordinates of `Θ_δ(v,k)`. -/
theorem Theta_coords (u w : ZMod p) (v : V p) (k : ZMod p) :
    Theta u w (v, k) = ⟨k * u, v.1, k * w, v.2.1, v.2.2.1 + v.1 * (k * w), v.2.2.2 + v.2.1 * (k * w)⟩ := by
  ext <;> simp [Theta, mul, block, dstep]

/-- For `δ ≠ 0`, `Θ_δ` is injective. -/
theorem Theta_injective (u w : ZMod p) (hδ : u ≠ 0 ∨ w ≠ 0) : Function.Injective (Theta u w) := by
  rintro ⟨⟨z, b2, c1, a⟩, k⟩ ⟨⟨z', b2', c1', a'⟩, l⟩ h
  rw [Theta_coords, Theta_coords] at h
  simp only [U4.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hk : k = l := by
    rcases hδ with hu | hw
    · exact mul_right_cancel₀ hu h1
    · exact mul_right_cancel₀ hw h3
  subst hk
  subst h2
  subst h4
  have h5' : c1 = c1' := by simpa using h5
  have h6' : a = a' := by simpa using h6
  subst h5'; subst h6'; rfl

/-- The image of `Θ_δ` is `F_δ` for `δ ∈ {(1,0),(0,1),(1,1)}`, more generally for `u = 1` or `w = 1`
or `u = w ≠ 0`; here for the three used directions. -/
theorem Theta_range (u w : ZMod p) (hδ : (u = 1 ∧ w = 0) ∨ (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 1))
    (g : U4 p) : g ∈ Fsub (u, w) ↔ ∃ x, Theta u w x = g := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 : g.b1 = t * u := by simpa using congrArg Prod.fst ht
    have h2 : g.c2 = t * w := by simpa using congrArg Prod.snd ht
    refine ⟨((g.z, g.b2, g.c1 - g.z * (t * w), g.a - g.b2 * (t * w)), t), ?_⟩
    rw [Theta_coords]
    ext <;> simp [h1, h2]
  · rintro ⟨⟨v, k⟩, rfl⟩
    rw [Theta_coords]
    exact ⟨k, by simp [mul_comm]⟩

/-! ### Lemma 5: the twisted parametrisation of `F_(1,r)` -/

/-- `Φ_r(v,k) = σ_r^{-1}(Θ_(1,1)(v,k))`. -/
def Phi (r : ZMod p) (x : V p × ZMod p) : U4 p :=
  ⟨x.2, x.1.1, r * x.2, x.1.2.1, r * (x.1.2.2.1 + x.1.1 * x.2), r * (x.1.2.2.2 + x.1.2.1 * x.2)⟩

theorem Phi_eq_sigma (r : ZMod p) (hr : r ≠ 0) (x : V p × ZMod p) :
    Phi r x = sigma (r⁻¹) (Theta 1 1 x) := by
  rw [Theta_coords]
  ext <;> simp [Phi, sigma, hr] <;> ring

theorem Phi_mul (r : ZMod p) (x y : V p × ZMod p) :
    Phi r (gmul 1 1 x y) = mul (Phi r x) (Phi r y) := by
  obtain ⟨⟨z, b2, c1, a⟩, k⟩ := x
  obtain ⟨⟨z', b2', c1', a'⟩, l⟩ := y
  ext <;> simp [Phi, gmul, mul, Mact] <;> ring

theorem Phi_injective (r : ZMod p) (hr : r ≠ 0) : Function.Injective (Phi r) := by
  rintro ⟨⟨z, b2, c1, a⟩, k⟩ ⟨⟨z', b2', c1', a'⟩, l⟩ h
  simp only [Phi, U4.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  subst h1; subst h2; subst h4
  have := mul_left_cancel₀ hr h5
  have := mul_left_cancel₀ hr h6
  simp_all

theorem Phi_range (r : ZMod p) (hr : r ≠ 0) (g : U4 p) : g ∈ line r ↔ ∃ x, Phi r x = g := by
  constructor
  · intro h
    have h' : g.c2 = r * g.b1 := h
    refine ⟨((g.z, g.b2, g.c1 / r - g.z * g.b1, g.a / r - g.b2 * g.b1), g.b1), ?_⟩
    ext <;> simp [Phi, h', hr] <;> field_simp
  · rintro ⟨x, rfl⟩
    exact rfl

/-- Hiding on a parametrised subgroup: if `ψ` is an injective multiplicative parametrisation of a
subgroup `A`, then `f ∘ ψ` is constant exactly on the cosets of `T = ψ⁻¹(H)`. -/
theorem hides_transfer {S X : Type} {f : U4 p → S} {H A : Subgroup (U4 p)} (hf : Hides f H)
    (ψ : X → U4 p) (gm : X → X → X) (hmul : ∀ x y, ψ (gm x y) = ψ x * ψ y)
    (hinj : Function.Injective ψ) (hrange : ∀ g, g ∈ A ↔ ∃ x, ψ x = g) (x y : X) :
    f (ψ x) = f (ψ y) ↔ ∃ t, ψ t ∈ H ∧ y = gm x t := by
  rw [hf]
  constructor
  · intro h
    have hA : (ψ x)⁻¹ * ψ y ∈ A :=
      A.mul_mem (A.inv_mem ((hrange _).mpr ⟨x, rfl⟩)) ((hrange _).mpr ⟨y, rfl⟩)
    obtain ⟨t, ht⟩ := (hrange _).mp hA
    refine ⟨t, by rw [ht]; exact h, hinj ?_⟩
    rw [hmul, ht]; group
  · rintro ⟨t, ht, rfl⟩
    rw [hmul, inv_mul_cancel_left]; exact ht

/-- The one-sided test: `f (ψ y) = f e` iff `ψ y ∈ H`. -/
theorem hides_origin {S : Type} {f : U4 p → S} {H : Subgroup (U4 p)} (hf : Hides f H) (x : U4 p) :
    f x = f 1 ↔ x ∈ H := by
  rw [hf, mul_one, inv_mem_iff]

end UnitriHSP
