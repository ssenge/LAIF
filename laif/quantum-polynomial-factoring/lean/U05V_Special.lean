import Mathlib
import PolyFactorMain
import U05V_Blocks

/-!
# The small part as an interval product modulo `f`

With `R = K[X] / (f)` and `r u = X ^ (q ^ u)` the product of all blocks, with the diagonal left
out, is the image of the product `smallProd K S T`, so the gcd with `f` of any lift is `smallPart f S T`.
-/

namespace U05V
open Polynomial Finset PolyFactor
open scoped Classical

/-- The element `X ^ (q ^ u)` of `K[X] / (f)`. -/
noncomputable def frobPow (K : Type*) [Field K] [Fintype K] (f : K[X]) (u : ℕ) : AdjoinRoot f :=
  AdjoinRoot.mk f (X ^ (Fintype.card K ^ u))

theorem D_full {R : Type*} [CommRing R] (r : ℕ → R) (s t : ℕ → ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    D r s t a 0 (a * b - 1) =
      ∏ l ∈ range b, ∏ j ∈ range a, (if s j = t l then (1 : R) else r (s j) - r (t l)) := by
  have e : Icc 0 (a * b - 1) = Ico (0 * a) (b * a) := by
    have : 0 < a * b := Nat.mul_pos ha hb
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; rw [Nat.mul_comm b a]; omega
  unfold D
  rw [e, prod_blocks _ a (Nat.zero_le b)]
  rw [← Finset.range_eq_Ico]
  refine Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun j hj => ?_
  exact gElt_block r s t (Finset.mem_range.1 hj)

/-- Every finite set of naturals has an injective enumeration of its elements by `j < |S|`. -/
theorem exists_enum (S : Finset ℕ) : ∃ s : ℕ → ℕ, Set.BijOn s (Set.Iio S.card) (S : Set ℕ) := by
  refine ⟨fun j => if h : j < S.card then S.orderEmbOfFin rfl ⟨j, h⟩ else 0, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j < S.card := hj
    simp only [hj', dif_pos]
    exact Finset.mem_coe.2 (Finset.orderEmbOfFin_mem S rfl _)
  · intro i hi j hj h
    have hi' : i < S.card := hi
    have hj' : j < S.card := hj
    simp only [hi', hj', dif_pos] at h
    have := (S.orderEmbOfFin rfl).injective h
    simpa using this
  · intro x hx
    have hx' : x ∈ S := hx
    obtain ⟨k, hk⟩ := (Finset.range_orderEmbOfFin S rfl ▸ (show x ∈ (S : Set ℕ) from hx') : x ∈ Set.range (S.orderEmbOfFin rfl))
    exact ⟨k, k.2, by simp [k.2, hk]⟩

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem map_smallProd (f : K[X]) (S T : Finset ℕ) :
    AdjoinRoot.mk f (smallProd K S T) =
      ∏ x ∈ S ×ˢ T, (if x.1 = x.2 then (1 : AdjoinRoot f) else frobPow K f x.1 - frobPow K f x.2) := by
  unfold smallProd
  rw [map_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases h : x.1 = x.2
  · simp [h]
  · simp [h, frobPow]

theorem D_full_eq_map (f : K[X]) (S T : Finset ℕ) {a b : ℕ} (s t : ℕ → ℕ)
    (ha : 0 < a) (hb : 0 < b)
    (hS : Set.BijOn s (Set.Iio a) (S : Set ℕ)) (hT : Set.BijOn t (Set.Iio b) (T : Set ℕ)) :
    D (frobPow K f) s t a 0 (a * b - 1) = AdjoinRoot.mk f (smallProd K S T) := by
  have h1 : D (frobPow K f) s t a 0 (a * b - 1) =
      ∏ x ∈ range a ×ˢ range b, (if s x.1 = t x.2 then (1 : AdjoinRoot f)
        else frobPow K f (s x.1) - frobPow K f (t x.2)) := by
    rw [D_full _ s t ha hb, Finset.prod_comm, Finset.prod_product]
  rw [h1, map_smallProd]
  refine Finset.prod_nbij (fun p => (s p.1, t p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_product]
    exact ⟨by exact_mod_cast hS.mapsTo (show p.1 ∈ Set.Iio a from hp.1),
           by exact_mod_cast hT.mapsTo (show p.2 ∈ Set.Iio b from hp.2)⟩
  · intro p hp q hq he
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (hS.injOn hp.1 hq.1 he.1) (hT.injOn hp.2 hq.2 he.2)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_product] at hx
    obtain ⟨j, hj, hjx⟩ := hS.surjOn (show x.1 ∈ (S : Set ℕ) from hx.1)
    obtain ⟨l, hl, hlx⟩ := hT.surjOn (show x.2 ∈ (T : Set ℕ) from hx.2)
    exact ⟨(j, l), by simpa using ⟨hj, hl⟩, Prod.ext hjx hlx⟩
  · intro p _; rfl

/-- The interval product over all blocks, computed in `K[X] / (f)` with `r u = X ^ (q ^ u)`, is the
image of `smallProd K S T`; hence the gcd with `f` of any lift of it is `smallPart f S T`. -/
theorem smallPart_via_blocks (f : K[X]) (hf : f.Monic) (S T : Finset ℕ) {a b : ℕ} (s t : ℕ → ℕ)
    (ha : 0 < a) (hb : 0 < b)
    (hS : Set.BijOn s (Set.Iio a) (S : Set ℕ)) (hT : Set.BijOn t (Set.Iio b) (T : Set ℕ))
    (g : K[X]) (hg : AdjoinRoot.mk f g = D (frobPow K f) s t a 0 (a * b - 1)) :
    smallPart f S T = gcd f g := by
  have _ := hf
  rw [D_full_eq_map f S T s t ha hb hS hT, AdjoinRoot.mk_eq_mk] at hg
  obtain ⟨c, hc⟩ := hg
  have hsp : smallProd K S T = g - f * c := by rw [← hc]; ring
  have hg' : g = smallProd K S T + f * c := by rw [hsp]; ring
  unfold smallPart
  have e1 : gcd f (smallProd K S T) ∣ f := gcd_dvd_left _ _
  have e2 : gcd f (smallProd K S T) ∣ smallProd K S T := gcd_dvd_right _ _
  have e3 : gcd f g ∣ f := gcd_dvd_left _ _
  have e4 : gcd f g ∣ g := gcd_dvd_right _ _
  have h1 : gcd f (smallProd K S T) ∣ gcd f g := by
    refine dvd_gcd e1 ?_
    rw [hg']
    exact dvd_add e2 (dvd_mul_of_dvd_left e1 c)
  have h2 : gcd f g ∣ gcd f (smallProd K S T) := by
    refine dvd_gcd e3 ?_
    rw [hsp]
    exact dvd_sub e4 (dvd_mul_of_dvd_left e3 c)
  exact dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _) h1 h2

/-- A reduced lift: the remainder of a lift modulo `f` has degree below `deg f`. -/
theorem smallPart_via_blocks_mod (f : K[X]) (hf : f.Monic) (S T : Finset ℕ) {a b : ℕ} (s t : ℕ → ℕ)
    (ha : 0 < a) (hb : 0 < b)
    (hS : Set.BijOn s (Set.Iio a) (S : Set ℕ)) (hT : Set.BijOn t (Set.Iio b) (T : Set ℕ)) :
    ∃ g : K[X], g.degree < f.degree ∧
      AdjoinRoot.mk f g = D (frobPow K f) s t a 0 (a * b - 1) ∧ smallPart f S T = gcd f g := by
  obtain ⟨g0, hg0⟩ := AdjoinRoot.mk_surjective (D (frobPow K f) s t a 0 (a * b - 1))
  have hmk : AdjoinRoot.mk f (g0 %ₘ f) = AdjoinRoot.mk f g0 := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨-(g0 /ₘ f), ?_⟩
    have := Polynomial.modByMonic_add_div g0 f
    linear_combination this
  have hdeg : (g0 %ₘ f).degree < f.degree := Polynomial.degree_modByMonic_lt g0 hf
  exact ⟨g0 %ₘ f, hdeg, hmk.trans hg0, smallPart_via_blocks f hf S T s t ha hb hS hT _ (hmk.trans hg0)⟩

/-- Every irreducible factor `p` of `f` whose degree divides `s j - t l` for a pair of the interval
(with `s j ≠ t l`) divides the gcd of `f` with any lift of the interval product. -/
theorem factor_dvd_interval_gcd (f : K[X]) {a b lo hi : ℕ} (s t : ℕ → ℕ) (ha : 0 < a)
    (g : K[X]) (hg : AdjoinRoot.mk f g = D (frobPow K f) s t a lo hi)
    (p : K[X]) (hp : Irreducible p) (hpf : p ∣ f) {j l : ℕ} (hj : j < a)
    (hlo : lo ≤ j + l * a) (hhi : j + l * a ≤ hi) (hne : s j ≠ t l)
    (hd : (p.natDegree : ℤ) ∣ (s j : ℤ) - (t l : ℤ)) :
    p ∣ gcd f g := by
  have hmem : j + l * a ∈ Icc lo hi := Finset.mem_Icc.2 ⟨hlo, hhi⟩
  have hdvd : gElt (frobPow K f) s t a (j + l * a) ∣ D (frobPow K f) s t a lo hi :=
    Finset.dvd_prod_of_mem _ hmem
  rw [gElt_block _ s t hj, if_neg hne] at hdvd
  set h : K[X] := X ^ (Fintype.card K ^ s j) - X ^ (Fintype.card K ^ t l) with hh
  have hmk : frobPow K f (s j) - frobPow K f (t l) = AdjoinRoot.mk f h := by
    simp [frobPow, hh]
  rw [hmk, ← hg] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨c', rfl⟩ := AdjoinRoot.mk_surjective c
  rw [← map_mul, AdjoinRoot.mk_eq_mk] at hc
  obtain ⟨e, he⟩ := hc
  have hpg : p ∣ g := by
    have : g = h * c' + f * e := by rw [← sub_eq_iff_eq_add'] at *; linear_combination he
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right (small_factor_divides p hp _ _ hd) _) (Dvd.dvd.mul_right hpf _)
  exact dvd_gcd hpf hpg

end U05V
