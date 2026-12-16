import Mathlib
import HctrE
import HctrD1
import HctrD2
import HctrD3
import HctrA
import SimonHCTR.Shift
/-! # Proposition 9 for the concrete HCTR++ in the ideal cipher model

The key space is `Ω = K × (K → Perm K)`: the master key `K0` and a family of independent uniform
permutations (`E_u`, `u ∈ K`). The subkeys `h₁ = E_{K0}(1)‖E_{K0}(2)`, `h₂ = E_{K0}(3)‖E_{K0}(4)`,
`k̄ = E_{K0}(5)‖E_{K0}(6)` give the polynomial hashes over a field `F` with `ι : F ≃+ K × K`.
-/
open Finset
open scoped Nat
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace HctrF

open HctrD2

section Hash
variable {K F : Type} [CommRing K] [CharP K 2] [Field F] [CharP F 2]

/-- The model of the hash and of the block constants of HCTR++: block constants `1,...,6`
(`idx`, distinct, with `3 = 1 + 2`), a unit `ξ` (the factor `x^{-2n}` turning a key into the
polynomial point), the nonzero length block `lk` of the key hash, and the constant parts of the
hashes as functions of the polynomial point. -/
structure Model (K F : Type) [CommRing K] where
  idx : Fin 6 → K
  idx_inj : Function.Injective idx
  idx_sum : idx 2 = idx 0 + idx 1
  ξ : F
  lk : F
  cT : F → F
  cT2 : F → F

structure Model.Good [CommRing K] [CommRing F] (M : Model K F) : Prop where
  ξ_ne : M.ξ ≠ 0
  lk_ne : M.lk ≠ 0

variable (ι : F ≃+ K × K) (M : Model K F)

/-- An `n`-bit block as an element of `F` (first half). -/
def pad (x : K) : F := ι.symm (x, 0)

lemma pad_add (x y : K) : pad ι (x + y) = pad ι x + pad ι y := by
  unfold pad; rw [← map_add]; simp

lemma pad_inj : Function.Injective (pad (K := K) (F := F) ι) := by
  intro x y h
  have := ι.symm.injective h
  exact congrArg Prod.fst this

lemma pad_ne_zero {x : K} (hx : x ≠ 0) : pad ι x ≠ (0 : F) := by
  intro h
  apply hx
  have h0 : pad ι (0 : K) = 0 := by simp [pad]
  exact pad_inj ι (h.trans h0.symm)

/-- The polynomial point of a `2n`-bit key. -/
def wOf (k : K × K) : F := ι.symm k * M.ξ

/-- `(u,v)(r) = H_k(∅, r)`: length block, then `r`, as a polynomial in the point `w`. -/
def uvF (k : K × K) (r : K) : K × K := ι (M.lk * wOf ι M k ^ 2 + pad ι r * wOf ι M k)

/-- Linear part of `r ↦ uvF k r`. -/
def LF (k : K × K) : K →+ K × K :=
  AddMonoidHom.mk' (fun ρ => ι (pad ι ρ * wOf ι M k)) (by
    intro a b; rw [pad_add, add_mul, map_add])

/-- The hash `(r, j) = H_{h₁⊕h₂}(T, cc)` of the middle value. -/
def rjF (h : Fin 4 → K) (c : K) : K × K :=
  ι (M.cT2 ((ι.symm (h 0, h 1) + ι.symm (h 2, h 3)) * M.ξ) +
    pad ι c * ((ι.symm (h 0, h 1) + ι.symm (h 2, h 3)) * M.ξ))

/-- The abstract data of `HctrD2` for the concrete HCTR++. -/
def dataF : HctrD2.Data K where
  idx := M.idx
  uv := uvF ι M
  L := LF ι M
  rj := rjF ι M

omit [CharP K 2] in
lemma wOf_inj (hM : M.Good) : Function.Injective (wOf ι M) := by
  intro a b h
  exact ι.symm.injective (mul_right_cancel₀ hM.ξ_ne h)

lemma wOf_ne_zero (hM : M.Good) {k : K × K} (hk : k ≠ 0) : wOf ι M k ≠ 0 := by
  intro h
  apply hk
  have h0 : wOf ι M 0 = 0 := by simp [wOf]
  exact wOf_inj ι M hM (h.trans h0.symm)

lemma wOf_surj (hM : M.Good) (w : F) : ∃ k, wOf ι M k = w :=
  ⟨ι (w * M.ξ⁻¹), by simp [wOf, hM.ξ_ne]⟩

lemma char2F (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma uvF_add (k : K × K) (r s : K) : uvF ι M k r + uvF ι M k s = LF ι M k (r + s) := by
  unfold uvF LF
  simp only [AddMonoidHom.mk'_apply]
  rw [← map_add, pad_add]
  congr 1
  have := char2F (M.lk * wOf ι M k ^ 2)
  calc M.lk * wOf ι M k ^ 2 + pad ι r * wOf ι M k + (M.lk * wOf ι M k ^ 2 + pad ι s * wOf ι M k)
      = (M.lk * wOf ι M k ^ 2 + M.lk * wOf ι M k ^ 2) + (pad ι r * wOf ι M k + pad ι s * wOf ι M k) := by ring
    _ = _ := by rw [this, zero_add, add_mul]

lemma uvF_inj (hM : M.Good) (k : K × K) (hk : k.1 ≠ k.2) : Function.Injective (uvF ι M k) := by
  have hk0 : k ≠ 0 := by
    intro h; apply hk; rw [h]; rfl
  have hw := wOf_ne_zero ι M hM hk0
  intro r s h
  have h1 := ι.injective h
  have h2 : pad ι r * wOf ι M k = pad ι s * wOf ι M k := add_left_cancel h1
  exact pad_inj ι (mul_right_cancel₀ hw h2)

lemma uvF_deg2 (hM : M.Good) [DecidableEq K] [Fintype K] (r : K) (t : K × K) :
    (univ.filter (fun k : K × K => uvF ι M k r = t)).card ≤ 2 := by
  classical
  open Polynomial in
  let P : F[X] := C M.lk * X ^ 2 + C (pad ι r) * X + C (ι.symm t)
  have hP : P ≠ 0 := by
    intro h
    have := Polynomial.natDegree_quadratic (a := M.lk) (b := pad ι r) (c := ι.symm t) hM.lk_ne
    rw [show (C M.lk * X ^ 2 + C (pad ι r) * X + C (ι.symm t) : F[X]) = P from rfl, h] at this
    simp at this
  have hdeg : P.natDegree = 2 := Polynomial.natDegree_quadratic hM.lk_ne
  have hsub : (univ.filter (fun k : K × K => uvF ι M k r = t)).image (wOf ι M) ⊆ P.roots.toFinset := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hw
    have hk := (Finset.mem_filter.1 hk).2
    unfold uvF at hk
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    have h1 : M.lk * wOf ι M k ^ 2 + pad ι r * wOf ι M k = ι.symm t := by
      rw [← hk]; simp
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [h1]; exact char2F _
  calc (univ.filter (fun k : K × K => uvF ι M k r = t)).card
      = ((univ.filter (fun k : K × K => uvF ι M k r = t)).image (wOf ι M)).card :=
        (Finset.card_image_of_injective _ (wOf_inj ι M hM)).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = 2 := hdeg

lemma uvF_ker (hM : M.Good) [DecidableEq K] [Fintype K] (r : K) (hr : r ≠ 0) :
    (univ.filter (fun k : K × K => k.1 ≠ k.2 ∧ (LF ι M k r).1 = 0)).card ≤ Fintype.card K := by
  classical
  have hpr := pad_ne_zero ι hr
  refine le_trans (Finset.card_le_card_of_injOn (fun k => (LF ι M k r).2) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_) (by simp)
  intro k hk k' hk' h
  have hk1 := (Finset.mem_filter.1 hk).2.2
  have hk1' := (Finset.mem_filter.1 hk').2.2
  have : LF ι M k r = LF ι M k' r := Prod.ext (hk1.trans hk1'.symm) h
  unfold LF at this
  simp only [AddMonoidHom.mk'_apply] at this
  exact wOf_inj ι M hM (mul_left_cancel₀ hpr (ι.injective this))

lemma idx2_ne (hM : M.Good) : M.idx 2 ≠ 0 := by
  intro h
  rw [M.idx_sum, CharTwo.add_eq_zero] at h
  have := M.idx_inj h
  exact absurd this (by decide)

lemma excluded_le (hM : M.Good) [DecidableEq K] [Fintype K] :
    (univ.filter (fun k : K × K => LF ι M k (M.idx 2) = (0, M.idx 2))).card ≤ 4 := by
  classical
  have hpr := pad_ne_zero ι (idx2_ne M hM)
  have h1 : (univ.filter (fun k : K × K => LF ι M k (M.idx 2) = (0, M.idx 2))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k hk k' hk'
    have a := (Finset.mem_filter.1 hk).2
    have b := (Finset.mem_filter.1 hk').2
    have : LF ι M k (M.idx 2) = LF ι M k' (M.idx 2) := a.trans b.symm
    unfold LF at this
    simp only [AddMonoidHom.mk'_apply] at this
    exact wOf_inj ι M hM (mul_left_cancel₀ hpr (ι.injective this))
  omega

lemma rjF_inj (hM : M.Good) (h : Fin 4 → K) (hh : Function.Injective h) :
    Function.Injective (rjF ι M h) := by
  have hne : (ι.symm (h 0, h 1) + ι.symm (h 2, h 3)) * M.ξ ≠ 0 := by
    refine mul_ne_zero (fun h0 => ?_) hM.ξ_ne
    rw [CharTwo.add_eq_zero] at h0
    have := congrArg Prod.fst (ι.symm.injective h0)
    have := hh this
    exact absurd this (by decide)
  intro a b hab
  have h1 := ι.injective hab
  have h2 := add_left_cancel h1
  exact pad_inj ι (mul_right_cancel₀ hne h2)

end Hash


/-! ## The collision count of one HCTR++ instance -/
section Coll
open HctrE SimonHCTR
variable {K : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- The pair `(pp₁, re)` of an input `(b₁, R)`. -/
def fmap (k : HCTRppKey K 1) (x : K × (Fin 1 → K × K)) : K × K :=
  (x.1 + (k.c1 + k.Λ1 x.2).1, (k.c1 + k.Λ1 x.2).2)

lemma fmap_fiber (k : HCTRppKey K 1) {x x' : K × (Fin 1 → K × K)} (h : fmap k x = fmap k x') :
    x + x' ∈ S1 k := by
  obtain ⟨b, R⟩ := x
  obtain ⟨b', R'⟩ := x'
  simp only [fmap, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [mem_S1]
  refine ⟨R + R', ?_, ?_⟩
  · simp only [map_add, Prod.snd_add] at h2 ⊢
    char2_lc h2
  · simp only [Prod.mk_add_mk, map_add, Prod.fst_add] at h1 ⊢
    refine Prod.ext ?_ rfl
    simp only
    char2_lc h1

lemma card_fiber_le (k : HCTRppKey K 1) (y : K × K) :
    (univ.filter (fun x => fmap k x = y)).card ≤ Nat.card (S1 k) := by
  classical
  by_cases hne : ∃ x0, fmap k x0 = y
  · obtain ⟨x0, hx0⟩ := hne
    haveI : Fintype (S1 k) := Fintype.ofFinite _
    have hinj : Function.Injective (fun x : {x // fmap k x = y} =>
        (⟨x.1 + x0, fmap_fiber k (x.2.trans hx0.symm)⟩ : S1 k)) := by
      intro a b hab
      have := congrArg Subtype.val hab
      simp only at this
      exact Subtype.ext (add_right_cancel this)
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_subtype] at this
    rw [Nat.card_eq_fintype_card]
    exact this
  · push Not at hne
    have : (univ.filter (fun x => fmap k x = y)) = ∅ := by
      ext x; simp [hne x]
    rw [this]; simp


/-- `g = Enc + id` is the keystream of the middle value. -/
lemma gpp_eq (k : HCTRppKey K 1) (x : K × (Fin 1 → K × K)) :
    gpp k x = k.KS (k.F (k.c1 + k.Λ1 x.2).2 (x.1 + (k.c1 + k.Λ1 x.2).1)) := by
  obtain ⟨b, R⟩ := x
  show (k.enc b R).2 + R = _
  simp only [HCTRppKey.enc]
  calc _ = k.KS (k.F (k.c1 + k.Λ1 R).2 (b + (k.c1 + k.Λ1 R).1)) + (R + R) := by abel
    _ = _ := by rw [vec2_add_self, add_zero]

lemma fmap_shift (k : HCTRppKey K 1) (x : K × (Fin 1 → K × K)) (t : K × (Fin 1 → K × K)) :
    fmap k (x + t) = ((fmap k x).1 + (t.1 + (k.Λ1 t.2).1), (fmap k x).2 + (k.Λ1 t.2).2) := by
  obtain ⟨b, R⟩ := x
  obtain ⟨t1, δ⟩ := t
  simp only [fmap, Prod.mk_add_mk, map_add, Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
  constructor <;> ring

/-- The number of `pp` with a collision in the second coordinate fibre, summed over `re`. -/
lemma card_pairs_le (E : K → Equiv.Perm K) (u v : K → K)
    (huv : Function.Injective fun r => (u r, v r)) {W : Type} [DecidableEq W] (KS : K → W) (α β : K)
    (hab : α ≠ 0 ∨ β ≠ 0) :
    (univ.filter (fun y : K × K => KS (HctrD1.Fmid E u v y.2 y.1) =
        KS (HctrD1.Fmid E u v (y.2 + β) (y.1 + α)))).card ≤
      Fintype.card K * (HctrD1.DStar E + HctrD1.Gamma KS) := by
  classical
  have h2 : ∀ x : K, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := (univ : Finset K))
    (fun _ _ => Finset.mem_univ _)]
  calc _ ≤ ∑ _re : K, (HctrD1.DStar E + HctrD1.Gamma KS) := by
        refine Finset.sum_le_sum (fun re _ => ?_)
        refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun y hy => ?_) ?_)
          (HctrD1.hctrpp_collision_le h2 E u v huv KS re α β hab)
        · have := (Finset.mem_filter.1 (Finset.mem_coe.1 hy))
          have h3 := Finset.mem_filter.1 this.1
          have h4 := this.2
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← h4]; exact h3.2
        · intro y hy y' hy' h
          have a := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
          have b := (Finset.mem_filter.1 (Finset.mem_coe.1 hy')).2
          exact Prod.ext h (a.trans b.symm)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem collProb_le_gen (k : HCTRppKey K 1) (E : K → Equiv.Perm K) (u v : K → K)
    (hF : ∀ r p, k.F r p = HctrD1.Fmid E u v r p)
    (huv : Function.Injective fun r => (u r, v r))
    (hS : Nat.card (S1 k) = Fintype.card K) (t : K × (Fin 1 → K × K)) (ht : t ∉ S1 k) :
    HctrC.collProb (gpp k) t ≤
      ((HctrD1.DStar E : ℝ) + HctrD1.Gamma k.KS) / Fintype.card K := by
  classical
  obtain ⟨t1, δ⟩ := t
  set α : K := t1 + (k.Λ1 δ).1 with hα
  set β : K := (k.Λ1 δ).2 with hβ
  have hab : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply ht
    rw [mem_S1]
    refine ⟨δ, hcon.2, ?_⟩
    have := CharTwo.add_eq_zero.1 hcon.1
    rw [this]
  -- the event is a condition on `fmap`
  have hev : ∀ x : K × (Fin 1 → K × K),
      gpp k (x + (t1, δ)) = gpp k x ↔
        k.KS (HctrD1.Fmid E u v (fmap k x).2 (fmap k x).1) =
          k.KS (HctrD1.Fmid E u v ((fmap k x).2 + β) ((fmap k x).1 + α)) := by
    intro x
    have hg : ∀ y, gpp k y = k.KS (k.F (fmap k y).2 (fmap k y).1) := fun y => gpp_eq k y
    rw [hg, hg, fmap_shift k x (t1, δ)]
    simp only [hF]
    rw [eq_comm]
  set C : Finset (K × K) := univ.filter (fun y : K × K => k.KS (HctrD1.Fmid E u v y.2 y.1) =
        k.KS (HctrD1.Fmid E u v (y.2 + β) (y.1 + α))) with hC
  have hcnt : (univ.filter (fun x : K × (Fin 1 → K × K) => gpp k (x + (t1, δ)) = gpp k x)).card ≤
      Fintype.card K * (Fintype.card K * (HctrD1.DStar E + HctrD1.Gamma k.KS)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fmap k) (t := C) (fun x hx => by
      have := (hev x).1 (Finset.mem_filter.1 hx).2
      rw [Finset.mem_coe, hC, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, this⟩)]
    calc _ ≤ ∑ _y ∈ C, Fintype.card K := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          refine le_trans ?_ (hS ▸ card_fiber_le k y)
          refine Finset.card_le_card ?_
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.2
      _ = C.card * Fintype.card K := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Fintype.card K * (HctrD1.DStar E + HctrD1.Gamma k.KS)) * Fintype.card K :=
          Nat.mul_le_mul_right _ (card_pairs_le E u v huv k.KS α β hab)
      _ = _ := by ring
  unfold HctrC.collProb
  have hN : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hX : (Fintype.card (K × (Fin 1 → K × K)) : ℝ) = Fintype.card K * (Fintype.card K * Fintype.card K) := by
    simp [Fintype.card_prod, Fintype.card_fun]
  rw [hX, div_le_div_iff₀ (by positivity) hN]
  have : ((univ.filter (fun x : K × (Fin 1 → K × K) => gpp k (x + (t1, δ)) = gpp k x)).card : ℝ) ≤
      Fintype.card K * (Fintype.card K * ((HctrD1.DStar E : ℝ) + HctrD1.Gamma k.KS)) := by
    exact_mod_cast hcnt
  calc _ ≤ (Fintype.card K * (Fintype.card K * ((HctrD1.DStar E : ℝ) + HctrD1.Gamma k.KS))) * Fintype.card K := by
        exact mul_le_mul_of_nonneg_right this hN.le
    _ = _ := by ring

end Coll


/-! ## The ideal cipher key space and the concrete instance -/
section Conc
open HctrE SimonHCTR HctrD2
variable {K F : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] [Field F] [CharP F 2]
  (ι : F ≃+ K × K) (M : Model K F)

/-- The key space of the ideal cipher model: the master key and the family `E_u`, `u ∈ K`. -/
abbrev Omega (K : Type) [CommRing K] [Fintype K] [DecidableEq K] : Type := K × (K → Equiv.Perm K)

/-- The six cipher outputs `E_{K0}(1), ..., E_{K0}(6)`. -/
def sF (ω : Omega K) : Fin 6 → K := sOf (dataF ι M) ω.1 ω.2

/-- The point of the first hash key `h₁ = E(1)‖E(2)` (`w₁ = h₁ ξ`). -/
def w1F (ω : Omega K) : F := ι.symm (sF ι M ω 0, sF ι M ω 1) * M.ξ

/-- The point of the second hash key `h₂ = E(3)‖E(4)`. -/
def w2F (ω : Omega K) : F := ι.symm (sF ι M ω 2, sF ι M ω 3) * M.ξ

/-- The concrete HCTR++ instance (one-block rest, fixed tweak) of the key `ω`:
the hashes are polynomial hashes `polyHash` at `w₁`, `w₂`, the rekeyed cipher is
`F r p = E_{u(r)}(p ⊕ v(r)) ⊕ v(r)` with `(u,v) = uvF k̄`, `G` its inverse, and `KS cc` the first two
keystream blocks `F(r ⊕ i, j ⊕ i)`, `(r, j) = H_{h₁⊕h₂}(T, cc)`. -/
def keyOf (ω : Omega K) : HCTRppKey K 1 where
  c1 := ι (M.cT (w1F ι M ω))
  c2 := ι (M.cT (w2F ι M ω))
  Λ1 := polyHash ι 1 (w1F ι M ω)
  Λ2 := polyHash ι 1 (w2F ι M ω)
  F := fun r p => ω.2 (uvF ι M (kbar (sF ι M ω)) r).1 (p + (uvF ι M (kbar (sF ι M ω)) r).2) +
    (uvF ι M (kbar (sF ι M ω)) r).2
  G := fun r q => (ω.2 (uvF ι M (kbar (sF ι M ω)) r).1).symm (q + (uvF ι M (kbar (sF ι M ω)) r).2) +
    (uvF ι M (kbar (sF ι M ω)) r).2
  KS := fun cc _ => (ksAt (dataF ι M) (sF ι M ω) ω.2 cc (M.idx 0),
    ksAt (dataF ι M) (sF ι M ω) ω.2 cc (M.idx 1))

lemma keyOf_F (ω : Omega K) (r p : K) :
    (keyOf ι M ω).F r p = HctrD1.Fmid ω.2 (fun r => (uvF ι M (kbar (sF ι M ω)) r).1)
      (fun r => (uvF ι M (kbar (sF ι M ω)) r).2) r p := rfl

lemma sF_ne (ω : Omega K) {i j : Fin 6} (h : i ≠ j) : sF ι M ω i ≠ sF ι M ω j := by
  intro e
  have e' : (ω.2 ω.1) (M.idx i) = (ω.2 ω.1) (M.idx j) := e
  exact h (M.idx_inj ((ω.2 ω.1).injective e'))


lemma kbar_ne (ω : Omega K) : (kbar (sF ι M ω)).1 ≠ (kbar (sF ι M ω)).2 :=
  sF_ne ι M ω (by decide)

lemma huv_inj (hM : M.Good) (ω : Omega K) :
    Function.Injective fun r => ((uvF ι M (kbar (sF ι M ω)) r).1, (uvF ι M (kbar (sF ι M ω)) r).2) :=
  uvF_inj ι M hM _ (kbar_ne ι M ω)

lemma gamma_eq (ω : Omega K) :
    HctrD1.Gamma (keyOf ι M ω).KS = gamma (dataF ι M) ω.1 ω.2 := by
  classical
  unfold HctrD1.Gamma gamma
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c', hc', h⟩
    refine ⟨c', Ne.symm hc', ?_, ?_⟩
    · have := congrArg (fun f => (f 0).1) h
      exact this
    · have := congrArg (fun f => (f 0).2) h
      exact this
  · rintro ⟨c', hc', h1, h2⟩
    refine ⟨c', Ne.symm hc', ?_⟩
    funext i
    have : i = 0 := Subsingleton.elim _ _
    subst this
    exact Prod.ext h1 h2

lemma gamma_le_card (ω : Omega K) : HctrD1.Gamma (keyOf ι M ω).KS ≤ Fintype.card K := by
  classical
  unfold HctrD1.Gamma
  exact (Finset.card_le_univ _)

lemma phi_surj (hM : M.Good) (ω : Omega K) : Function.Surjective (phiPP (keyOf ι M ω)) := by
  intro y
  have hw : w1F ι M ω ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) hM.ξ_ne
    have h0 := ι.symm.injective (h.trans (map_zero ι.symm).symm)
    have a : sF ι M ω 0 = 0 := congrArg Prod.fst h0
    have b : sF ι M ω 1 = 0 := congrArg Prod.snd h0
    exact sF_ne ι M ω (i := 0) (j := 1) (by decide) (a.trans b.symm)
  refine ⟨fun _ => ι ((ι.symm (0, y)) * (w1F ι M ω)⁻¹), ?_⟩
  show ((polyHash ι 1 (w1F ι M ω)) _).2 = y
  rw [HctrE.polyHash_one_apply]
  simp [hw]


/-- `D*` of the family of ideal-cipher permutations. -/
def Dh (ω : Omega K) : ℕ := HctrD1.DStar ω.2

/-- The bound on `Gamma`: the number of colliding `c` on the keys that are not excluded, and the
trivial bound `|K|` on the excluded keys. -/
noncomputable def Gh (ω : Omega K) : ℕ :=
  if Good (dataF ι M) (sF ι M ω) then gamma (dataF ι M) ω.1 ω.2 else Fintype.card K

lemma gamma_le_Gh (ω : Omega K) : HctrD1.Gamma (keyOf ι M ω).KS ≤ Gh ι M ω := by
  unfold Gh
  split_ifs
  · exact (gamma_eq ι M ω).le
  · exact gamma_le_card ι M ω

/-- Proposition 9, part 1, for the concrete HCTR++: the collision bound `p(t) ≤ (D* + Γ)/2^n`. -/
theorem ppCollisionBound (hM : M.Good) (hcard : Fintype.card K = 2 ^ 128) :
    HctrE.PPCollisionBound (fun ω : Omega K => keyOf ι M ω) (Dh) (Gh ι M) := by
  intro ω t ht
  have hS : Nat.card (S1 (keyOf ι M ω)) = Fintype.card K := by
    have h1 := card_S1 (keyOf ι M ω) (phi_surj ι M hM ω)
    have hp : 0 < Fintype.card K := Fintype.card_pos
    refine Nat.eq_of_mul_eq_mul_right hp ?_
    rw [h1]; ring
  have h := collProb_le_gen (keyOf ι M ω) ω.2 _ _ (keyOf_F ι M ω) (huv_inj ι M hM ω) hS t ht
  refine h.trans ?_
  have hN : (Fintype.card K : ℝ) = 2 ^ (2 * 64) := by rw [hcard]; push_cast; norm_num
  rw [hN]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := gamma_le_Gh ι M ω
  unfold Dh
  have h' : ((HctrD1.Gamma (keyOf ι M ω).KS : ℕ) : ℝ) ≤ (Gh ι M ω : ℝ) := by exact_mod_cast this
  linarith


/-- Proposition 9, part 3 input: `D* < 4n` except with probability `2^-900` (Lemma 6). -/
theorem dstarTail (hcard : Fintype.card K = 2 ^ 128) :
    HctrD3.DstarTail (2 * 64) (Dh : Omega K → ℕ) := by
  classical
  have h2 : ∀ x : K, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have h := HctrD1.hctrpp_DStar_tail h2 hcard
  unfold HctrD3.DstarTail
  have hfilt : (univ.filter fun ω : Omega K => 4 * (2 * 64) ≤ Dh ω) =
      (univ : Finset K) ×ˢ (univ.filter fun E : K → Equiv.Perm K => 4 * 128 ≤ HctrD1.DStar E) := by
    ext ω
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    simp [Dh]
  rw [hfilt, Finset.card_product, Finset.card_univ]
  have hΩ : Fintype.card (Omega K) = Fintype.card K * Fintype.card (K → Equiv.Perm K) := by
    simp [Fintype.card_prod]
  rw [hΩ]
  have hpos : (0 : ℝ) < 2 ^ 900 := by positivity
  rw [le_div_iff₀ hpos]
  have : ((Fintype.card K * (univ.filter fun E : K → Equiv.Perm K => 4 * 128 ≤ HctrD1.DStar E).card) * 2 ^ 900 : ℕ) ≤
      Fintype.card K * Fintype.card (K → Equiv.Perm K) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h.le
  exact_mod_cast this


/-! ### The structural hypotheses of `HctrD2` for the concrete hash -/

lemma data_char2 : Char2 K := fun x => CharTwo.add_self_eq_zero x
lemma data_blockConsts : BlockConsts (dataF ι M) := ⟨M.idx_inj, M.idx_sum⟩
lemma data_uvAffine : UVAffine (dataF ι M) := fun k r s => uvF_add ι M k r s
lemma data_uvInj (hM : M.Good) : UVInj (dataF ι M) := fun k hk => uvF_inj ι M hM k hk
lemma data_hashInj (hM : M.Good) : HashInj (dataF ι M) := fun h hh => rjF_inj ι M hM h hh
lemma data_uvDeg2 (hM : M.Good) : UVDeg2 (dataF ι M) := fun r t => uvF_deg2 ι M hM r t
lemma data_kerProb (hM : M.Good) : KerProb (dataF ι M) := fun r hr => uvF_ker ι M hM r hr
lemma data_excluded (hM : M.Good) : ExcludedKeys (dataF ι M) := excluded_le ι M hM

lemma card_Omega : (Fintype.card (Omega K) : ℝ) = Nr K * Tr K := by
  simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Nr, Tr]

/-- Proposition 9, part 2 for the concrete HCTR++: `E[Γ] < 4` over the whole key space. -/
theorem expGammaLt4 (hM : M.Good) (hcard : Fintype.card K = 2 ^ 128) :
    HctrD3.ExpGammaLt4 (Gh ι M : Omega K → ℕ) := by
  classical
  have hN : 11 ≤ Fintype.card K := by rw [hcard]; norm_num
  have hNr : (11 : ℝ) ≤ Nr K := by exact_mod_cast hN
  have hTpos : (0 : ℝ) < Tr K := by
    have : 0 < (Fintype.card K)! ^ Fintype.card K := pow_pos (Nat.factorial_pos _) _
    exact_mod_cast this
  have hNpos : (0 : ℝ) < Nr K := by linarith
  have hA := expGamma_le (dataF ι M) (data_char2) (data_blockConsts ι M) (data_uvAffine ι M)
    (data_uvInj ι M hM) (data_hashInj ι M hM) (data_uvDeg2 ι M hM) (data_kerProb ι M hM) hN
  have hB := expect_excluded_le (dataF ι M) (data_blockConsts ι M) (data_excluded ι M hM) hN
  unfold expGamma at hA
  unfold HctrD2.expect at hB
  rw [div_le_iff₀ (by positivity)] at hA hB
  have hsum : (∑ ω : Omega K, (Gh ι M ω : ℝ)) =
      (∑ K0 : K, ∑ P : K → Equiv.Perm K, if Good (dataF ι M) (sOf (dataF ι M) K0 P) then
        (gamma (dataF ι M) K0 P : ℝ) else 0) +
      Nr K * ∑ K0 : K, ∑ P : K → Equiv.Perm K,
        (if Good (dataF ι M) (sOf (dataF ι M) K0 P) then (0 : ℝ) else 1) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun K0 _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    by_cases hg : Good (dataF ι M) (sOf (dataF ι M) K0 P)
    · simp [Gh, sF, hg]
    · simp [Gh, sF, hg, Nr]
  have hlt : expBound (Nr K) + Nr K * (4 * Nr K ^ 4 / (Nr K - 6) ^ 6) < 4 := by
    have h1 : Nr K = (2 : ℝ) ^ 128 := by simp [Nr, hcard]; norm_num
    have h2 := expBound_lt
    rw [h1]
    have h3 : (2 : ℝ) ^ 128 * (4 * ((2 : ℝ) ^ 128) ^ 4 / ((2 : ℝ) ^ 128 - 6) ^ 6) < 9 / 10 := by
      norm_num
    linarith
  unfold HctrD3.ExpGammaLt4
  have : (∑ ω : Omega K, (Gh ι M ω : ℝ)) < 4 * (Nr K * Tr K) := by
    rw [hsum]
    have hb : Nr K * (∑ K0 : K, ∑ P : K → Equiv.Perm K,
        (if Good (dataF ι M) (sOf (dataF ι M) K0 P) then (0 : ℝ) else 1)) ≤
        Nr K * (4 * Nr K ^ 4 / (Nr K - 6) ^ 6 * (Nr K * Tr K)) :=
      mul_le_mul_of_nonneg_left hB hNpos.le
    nlinarith [hA, hb, mul_pos hNpos hTpos, hlt]
  have h' : ((∑ ω : Omega K, Gh ι M ω : ℕ) : ℝ) < ((4 * Fintype.card (Omega K) : ℕ) : ℝ) := by
    push_cast
    rw [card_Omega]
    exact this
  exact_mod_cast h'


lemma w2F_ne (hM : M.Good) (ω : Omega K) : w2F ι M ω ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) hM.ξ_ne
  have h0 := ι.symm.injective (h.trans (map_zero ι.symm).symm)
  have a : sF ι M ω 2 = 0 := congrArg Prod.fst h0
  have b : sF ι M ω 3 = 0 := congrArg Prod.snd h0
  exact sF_ne ι M ω (i := 2) (j := 3) (by decide) (a.trans b.symm)

lemma phi_surj_swap (hM : M.Good) (ω : Omega K) :
    Function.Surjective (phiPP (keyOf ι M ω).swap) := by
  intro y
  have hw := w2F_ne ι M hM ω
  refine ⟨fun _ => ι ((ι.symm (0, y)) * (w2F ι M ω)⁻¹), ?_⟩
  show ((polyHash ι 1 (w2F ι M ω)) _).2 = y
  rw [HctrE.polyHash_one_apply]
  simp [hw]

/-- The same collision bound for the decryption (the instance with `h₁` and `h₂` exchanged has the
same cipher family and the same keystream, so the same `D*` and `Γ` bound it). -/
theorem ppCollisionBoundDec (hM : M.Good) (hcard : Fintype.card K = 2 ^ 128) :
    HctrE.PPCollisionBound (fun ω : Omega K => (keyOf ι M ω).swap) (Dh) (Gh ι M) := by
  intro ω t ht
  have hS : Nat.card (S1 (keyOf ι M ω).swap) = Fintype.card K := by
    have h1 := card_S1 (keyOf ι M ω).swap (phi_surj_swap ι M hM ω)
    have hp : 0 < Fintype.card K := Fintype.card_pos
    refine Nat.eq_of_mul_eq_mul_right hp ?_
    rw [h1]; ring
  have h := collProb_le_gen (keyOf ι M ω).swap ω.2 _ _ (keyOf_F ι M ω) (huv_inj ι M hM ω) hS t ht
  refine h.trans ?_
  have hN : (Fintype.card K : ℝ) = 2 ^ (2 * 64) := by rw [hcard]; push_cast; norm_num
  rw [hN]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := gamma_le_Gh ι M ω
  unfold Dh
  have h' : ((HctrD1.Gamma (keyOf ι M ω).swap.KS : ℕ) : ℝ) ≤ (Gh ι M ω : ℝ) := by exact_mod_cast this
  linarith


/-- The collision parameter `ε(ω) = (D* + Γ)/2^n` of the key `ω`, `n = 128`. -/
noncomputable def epsF (ω : Omega K) : ℝ := ((Dh ω : ℝ) + Gh ι M ω) / 2 ^ (2 * 64)

open SimonHCTR.Simon in
/-- **Theorem 1 for HCTR++, concrete** (`n = 128`, one-block rest, tweak fixed): in the ideal cipher
model (master key `K0` and independent uniform permutations `E_u`), with the subkeys read off from
`E_{K0}(1), ..., E_{K0}(6)` and the polynomial hashes of HCTR++, no hypothesis on `Γ`, on `D*` or
on the collisions is needed: they are proved.
(0) the collision bounds `p(t) ≤ ε(ω)` outside `S_1`, for the encryption and for the decryption;
(1) the keys with `ε(ω) > 2^(1-n/2)` are a fraction at most `2^(2-n/2) + 2^-900`, for encryption and
decryption alike (the exchange of `h₁` and `h₂` does not change `D*` and `Γ`);
(2) on a good key the procedure outputs exactly `S_1` with at most `258 = 2n + 2` expected samples,
for the encryption and for the decryption (exchanged instance). -/
theorem thm1_hctrpp_concrete (hM : M.Good) (hcard : Fintype.card K = 2 ^ 128) :
    (∀ ω : Omega K, ∀ t, t ∉ S1 (keyOf ι M ω) →
        HctrC.collProb (gpp (keyOf ι M ω)) t ≤ epsF ι M ω) ∧
    (∀ ω : Omega K, ∀ t, t ∉ S1 (keyOf ι M ω).swap →
        HctrC.collProb (gppDec (keyOf ι M ω)) t ≤ epsF ι M ω) ∧
    ((((Finset.univ.filter fun ω : Omega K => 2 / (2 : ℝ) ^ 64 < epsF ι M ω).card : ℕ) : ℝ)
        / Fintype.card (Omega K) ≤ 4 / 2 ^ 64 + 1 / 2 ^ 900) ∧
    (∀ ω : Omega K, epsF ι M ω ≤ 2 / 2 ^ 64 →
      ∀ e : (K × (Fin 1 → K × K)) ≃+ Vec 384,
        (∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (gpp (keyOf ι M ω))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S1 (keyOf ι M ω)) ∧
        Summable (HctrB.tailProb (bitFn e (gpp (keyOf ι M ω))) 256) ∧
        HctrB.expectedSamples (bitFn e (gpp (keyOf ι M ω))) 256 ≤ 258) ∧
    (∀ ω : Omega K, epsF ι M ω ≤ 2 / 2 ^ 64 →
      ∀ e : (K × (Fin 1 → K × K)) ≃+ Vec 384,
        (∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (gppDec (keyOf ι M ω))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S1 (keyOf ι M ω).swap) ∧
        Summable (HctrB.tailProb (bitFn e (gppDec (keyOf ι M ω))) 256) ∧
        HctrB.expectedSamples (bitFn e (gppDec (keyOf ι M ω))) 256 ≤ 258) := by
  have hc1 := ppCollisionBound ι M hM hcard
  have hc2 := ppCollisionBoundDec ι M hM hcard
  have hk : 8 * 64 ≤ 2 ^ 64 := by norm_num
  refine ⟨hc1, ?_, ?_, ?_, ?_⟩
  · intro ω t ht
    exact hc2 ω t ht
  · exact HctrD3.prop9_part3 64 hk (Gh ι M : Omega K → ℕ) (Dh : Omega K → ℕ) (epsF ι M)
      (expGammaLt4 ι M hM hcard) (dstarTail hcard) (fun _ => le_rfl)
  · intro ω hω e
    exact HctrE.pp_simon hcard (keyOf ι M ω) (phi_surj ι M hM ω) _ (by unfold epsF; positivity) hω
      (hc1 ω) e
  · intro ω hω e
    have h := HctrE.pp_simon hcard (keyOf ι M ω).swap (phi_surj_swap ι M hM ω) _
      (by unfold epsF; positivity) hω (hc2 ω) e
    have hf : gppDec (keyOf ι M ω) = gpp (keyOf ι M ω).swap := funext (gppDec_eq (keyOf ι M ω))
    rw [hf]
    exact h

end Conc


/-! ## Non-vacuity -/
section Content
open HctrE SimonHCTR.Simon

/-- The field with `2^256` elements. -/
abbrev F256 := GaloisField 2 256

noncomputable instance : Fintype F256 := Fintype.ofFinite _
noncomputable instance : DecidableEq F256 := Classical.decEq _

theorem card_F256 : Fintype.card F256 = 2 ^ 256 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 256 (by norm_num)

/-- The numbers `n < 8` as bit vectors (the block constants are `1, ..., 6`). -/
def bitsVec (n : ℕ) : Vec 128 := fun i => if n.testBit i then 1 else 0

lemma bitsVec_inj : ∀ a b : Fin 6, bitsVec (a.1 + 1) = bitsVec (b.1 + 1) → a = b := by
  decide +kernel

lemma bitsVec_sum : bitsVec (2 + 1) = bitsVec (0 + 1) + bitsVec (1 + 1) := by
  decide +kernel

/-- A model of the hash over `F128` and `F256` with the block constants `1, ..., 6` as bit
strings. -/
noncomputable def modelF128 (e : F128 ≃+ Vec 128) : Model F128 F256 where
  idx := fun t => e.symm (bitsVec (t.1 + 1))
  idx_inj := by
    intro a b h
    exact bitsVec_inj a b (e.symm.injective h)
  idx_sum := by
    show e.symm (bitsVec (2 + 1)) = e.symm (bitsVec (0 + 1)) + e.symm (bitsVec (1 + 1))
    rw [bitsVec_sum, map_add]
  ξ := 1
  lk := 1
  cT := fun _ => 0
  cT2 := fun _ => 0

set_option exponentiation.threshold 1000 in
/-- **Non-vacuity of `thm1_hctrpp_concrete`.** The hypotheses hold together in the case `n = 128`:
`K = GF(2^128)`, `F = GF(2^256)`, a bit identification `ι : F ≃+ K × K`, block constants `1..6`
as bit strings, and a nonzero unit and length block; the key space is nonempty, the failure
bound is below one, and the bit identification of the Simon domain exists. -/
theorem thm1_hctrpp_concrete_content :
    ∃ (ι : F256 ≃+ F128 × F128) (M : Model F128 F256), M.Good ∧
      Fintype.card F128 = 2 ^ 128 ∧ Nonempty (Omega F128) ∧
      (4 : ℝ) / 2 ^ 64 + 1 / 2 ^ 900 < 1 ∧
      Nonempty ((F128 × (Fin 1 → F128 × F128)) ≃+ Vec 384) := by
  obtain ⟨e128⟩ : Nonempty (F128 ≃+ Vec 128) :=
    exists_bitEquiv (fun x => CharTwo.add_self_eq_zero x) card_F128
  obtain ⟨e1⟩ : Nonempty (F256 ≃+ Vec 256) :=
    exists_bitEquiv (fun x => CharTwo.add_self_eq_zero x) card_F256
  obtain ⟨e2⟩ : Nonempty ((F128 × F128) ≃+ Vec 256) :=
    exists_bitEquiv (fun x => by ext <;> simp [CharTwo.add_self_eq_zero]) (by
      rw [Fintype.card_prod, card_F128, ← pow_add])
  refine ⟨e1.trans e2.symm, modelF128 e128, ⟨one_ne_zero, one_ne_zero⟩, card_F128,
    ⟨(0, fun _ => Equiv.refl _)⟩, ?_, ?_⟩
  · norm_num
  · exact exists_bitEquiv (fun x => by ext <;> simp [CharTwo.add_self_eq_zero]) (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, card_F128, Fintype.card_fin,
        pow_one, ← pow_add, ← pow_add])

/-- The hash hypotheses are not automatic: for `ξ = 0` the key hash is constant, so `r ↦ (u,v)(r)`
is not injective and the structural hypothesis `UVInj` of `HctrD2` fails. -/
theorem uvInj_fails_of_xi_zero {K F : Type} [CommRing K] [CharP K 2] [Nontrivial K] [Field F]
    [CharP F 2] (ι : F ≃+ K × K) (M : Model K F) (hξ : M.ξ = 0) : ¬ UVInj (dataF ι M) := by
  intro h
  have hk : ((0 : K), (1 : K)).1 ≠ ((0 : K), (1 : K)).2 := by simp
  have := h ((0 : K), (1 : K)) hk
  have h01 : uvF ι M (0, 1) 0 = uvF ι M (0, 1) 1 := by
    simp [uvF, wOf, hξ]
  exact zero_ne_one (this h01)

end Content

#print axioms thm1_hctrpp_concrete
#print axioms ppCollisionBound
#print axioms ppCollisionBoundDec
#print axioms expGammaLt4
#print axioms dstarTail
#print axioms thm1_hctrpp_concrete_content
#print axioms uvInj_fails_of_xi_zero

end HctrF
