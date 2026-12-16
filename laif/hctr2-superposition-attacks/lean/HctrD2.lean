import Mathlib
import HctrD1
/-! # Proposition 9, part 2: the expectation of Gamma is below 4

HCTR++ with a one-block rest in the ideal cipher model. The master key `K0` is uniform and the
family `P : V -> Perm V` of independent uniform permutations is uniform. Let
`s = (P K0 1, ..., P K0 6)`, `h1 h2` and `kbar` the subkeys read off from `s`, and for `c` the
hash value `(r, j)`, the points `A = (u(r+1), j+1+v(r+1))` and `B = (u(r+2), j+2+v(r+2))` of the
ideal cipher. `Gamma` is the number of `c` for which some `c' != c` has the same first two
keystream blocks (a superset of the number for full keystreams).

-- Statements
--   `expGamma_le`          E[Gamma on non-excluded keys] <= (N/(N-10))^10 + 2 (N/(N-8))^8
--                          + 24 N^5/(N-6)^6    (all N >= 11)
--   `expGamma_lt_four`     E[Gamma on non-excluded keys] < 4 for N = 2^128
--   `expect_bad_le`        expected number of bad `c`: at most 24 N^5/(N-6)^6
--   `expect_pairs_le`      expected number of colliding ordered pairs with `c` not bad:
--                          at most (1+o(1)) [four distinct points] + 2 (1+o(1)) [B=A', B'=A]
--   `expect_ker_le`        E[2^kappa] <= 2 N^6/(N-6)^6
--   `expect_excluded_le`   probability of the excluded keys `L(3) = (0,3)`: <= 4 N^4/(N-6)^6
--   `expGamma_le_content`, `expGamma_fails_without_hashInj`: non-vacuity
-- Hypotheses (defs, never axioms): `Char2`, `BlockConsts`, `HashInj`, `UVAffine`, `UVInj`,
--   `UVDeg2`, `KerProb`, `ExcludedKeys`.
-/
open Finset
open scoped Nat
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace HctrD2

/-! ## Part 1: counting engine for the ideal cipher family -/
section Engine
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- A permutation of `V` with prescribed values on `X` : at most `(N - |X|)!` of them. -/
lemma card_perm_pinned_le (X : Finset V) (g : V → V) :
    (univ.filter (fun σ : Equiv.Perm V => ∀ x ∈ X, σ x = g x)).card
      ≤ (Fintype.card V - X.card)! := by
  classical
  by_cases h : ∃ σ0 : Equiv.Perm V, ∀ x ∈ X, σ0 x = g x
  · obtain ⟨σ0, h0⟩ := h
    let Y : Finset V := X.image σ0
    have key : ∀ σ : Equiv.Perm V, (∀ x ∈ X, σ x = g x) → ∀ a, a ∉ X ↔ σ a ∉ Y := by
      intro σ hσ a
      constructor
      · intro ha hy
        obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp hy
        have : σ a = σ x := by rw [hσ x hx, ← h0 x hx, hxa]
        exact ha (σ.injective this ▸ hx)
      · intro ha hx
        exact ha (Finset.mem_image.mpr ⟨a, hx, by rw [h0 a hx, hσ a hx]⟩)
    let phi : {σ : Equiv.Perm V // ∀ x ∈ X, σ x = g x} → ({a // a ∉ X} ≃ {b // b ∉ Y}) :=
      fun σ => Equiv.subtypeEquiv σ.1 (key σ.1 σ.2)
    have hinj : Function.Injective phi := by
      intro σ τ hστ
      apply Subtype.ext
      ext a
      by_cases ha : a ∈ X
      · rw [σ.2 a ha, τ.2 a ha]
      · have := congrArg (fun e => (e ⟨a, ha⟩ : {b // b ∉ Y}).1) hστ
        simpa [phi] using this
    have h1 : Fintype.card {σ : Equiv.Perm V // ∀ x ∈ X, σ x = g x} ≤
        Fintype.card ({a // a ∉ X} ≃ {b // b ∉ Y}) := Fintype.card_le_of_injective phi hinj
    have h2 : Fintype.card ({a // a ∉ X} ≃ {b // b ∉ Y}) = (Fintype.card {a // a ∉ X})! :=
      Fintype.card_equiv (phi ⟨σ0, h0⟩)
    have h3 : Fintype.card {a // a ∉ X} = Fintype.card V - X.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [Fintype.card_subtype] at h1
    rw [h2, h3] at h1
    exact h1
  · push Not at h
    have : (univ.filter (fun σ : Equiv.Perm V => ∀ x ∈ X, σ x = g x)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro σ _ hσ
      exact absurd hσ (by
        have := h σ
        simpa using this)
    rw [this]; simp

/-- Number of families of permutations (one per key) agreeing with `f` on the point set `F`,
times `(N-|F|)^|F|`, is at most the number `(N!)^N` of all families. -/
lemma card_family_pinned_le (F : Finset (V × V)) (f : V × V → V) :
    (univ.filter (fun P : V → Equiv.Perm V => ∀ p ∈ F, P p.1 p.2 = f p)).card
        * (Fintype.card V - F.card) ^ F.card ≤ ((Fintype.card V)!) ^ Fintype.card V := by
  classical
  let X : V → Finset V := fun u => univ.filter (fun x => (u, x) ∈ F)
  let t : V → Finset (Equiv.Perm V) := fun u =>
    univ.filter (fun σ => ∀ x ∈ X u, σ x = f (u, x))
  have hset : (univ.filter (fun P : V → Equiv.Perm V => ∀ p ∈ F, P p.1 p.2 = f p))
      = Fintype.piFinset t := by
    ext P
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, t, X]
    constructor
    · intro h u x hx
      exact h (u, x) (by simpa using hx)
    · intro h p hp
      exact h p.1 p.2 (by simpa using hp)
  have hFcard : F.card = ∑ u, (X u).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter] at hp
      simp only [X, mem_filter, mem_univ, true_and]
      rw [← hp.2]; exact hp.1
    · intro p hp q hq h
      simp only [mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
    · intro x hx
      simp only [X, mem_filter, mem_univ, true_and] at hx
      exact ⟨(u, x), by simpa using hx, rfl⟩
  rw [hset, Fintype.card_piFinset]
  have hper : ∀ u, (t u).card * (Fintype.card V - F.card) ^ (X u).card ≤ (Fintype.card V)! := by
    intro u
    have h1 : (t u).card ≤ (Fintype.card V - (X u).card)! :=
      card_perm_pinned_le (X u) (fun x => f (u, x))
    have hm : (X u).card ≤ Fintype.card V := Finset.card_le_univ _
    have hmF : (X u).card ≤ F.card := by
      rw [hFcard]; exact Finset.single_le_sum (f := fun u => (X u).card) (fun _ _ => Nat.zero_le _)
        (mem_univ u)
    have h2 : (Fintype.card V - F.card) ^ (X u).card ≤ (Fintype.card V).descFactorial (X u).card :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_sub_le_descFactorial _ _)
    calc (t u).card * (Fintype.card V - F.card) ^ (X u).card
        ≤ (Fintype.card V - (X u).card)! * (Fintype.card V).descFactorial (X u).card :=
          Nat.mul_le_mul h1 h2
      _ = (Fintype.card V)! := Nat.factorial_mul_descFactorial hm
  calc (∏ u, (t u).card) * (Fintype.card V - F.card) ^ F.card
      = ∏ u, ((t u).card * (Fintype.card V - F.card) ^ (X u).card) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hFcard]
    _ ≤ ∏ _u : V, (Fintype.card V)! := by
        gcongr with u hu
        exact hper u
    _ = ((Fintype.card V)!) ^ Fintype.card V := by simp

/-- Values of the family `P` at the points of `Q`. -/
def evalAt (Q : Finset (V × V)) (P : V → Equiv.Perm V) : Q → V := fun q => P q.1.1 q.1.2

lemma card_evalAt_mem_le (Q : Finset (V × V)) (Y : Finset (Q → V)) :
    (univ.filter (fun P : V → Equiv.Perm V => evalAt Q P ∈ Y)).card
        * (Fintype.card V - Q.card) ^ Q.card ≤ Y.card * ((Fintype.card V)!) ^ Fintype.card V := by
  classical
  have hsub : (univ.filter (fun P : V → Equiv.Perm V => evalAt Q P ∈ Y)) ⊆
      Y.biUnion (fun y => univ.filter (fun P : V → Equiv.Perm V =>
        ∀ p ∈ Q, P p.1 p.2 = (fun p => if h : p ∈ Q then y ⟨p, h⟩ else Classical.arbitrary V) p)) := by
    intro P hP
    simp only [mem_filter, mem_univ, true_and] at hP
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    refine ⟨evalAt Q P, hP, fun p hp => ?_⟩
    simp [evalAt, hp]
  calc (univ.filter (fun P : V → Equiv.Perm V => evalAt Q P ∈ Y)).card
        * (Fintype.card V - Q.card) ^ Q.card
      ≤ (∑ y ∈ Y, (univ.filter (fun P : V → Equiv.Perm V =>
        ∀ p ∈ Q, P p.1 p.2 = (fun p => if h : p ∈ Q then y ⟨p, h⟩ else Classical.arbitrary V) p)).card)
          * (Fintype.card V - Q.card) ^ Q.card :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ y ∈ Y, (univ.filter (fun P : V → Equiv.Perm V =>
        ∀ p ∈ Q, P p.1 p.2 = (fun p => if h : p ∈ Q then y ⟨p, h⟩ else Classical.arbitrary V) p)).card
          * (Fintype.card V - Q.card) ^ Q.card := Finset.sum_mul _ _ _
    _ ≤ ∑ _y ∈ Y, ((Fintype.card V)!) ^ Fintype.card V :=
        Finset.sum_le_sum (fun y _ => card_family_pinned_le Q _)
    _ = Y.card * ((Fintype.card V)!) ^ Fintype.card V := by simp

/-- Determinism lemma: if on an event `E` the values at `Dt` are determined by the values at
`Fr` (together with the pinned points `pins`), then the event is a union of at most `N^|Fr|`
value patterns on `Q = pins ∪ Dt ∪ Fr`. -/
lemma card_event_le (pins Dt Fr : Finset (V × V)) (E : (V → Equiv.Perm V) → Prop)
    [DecidablePred E]
    (hpins : ∀ P P', E P → E P' → ∀ p ∈ pins, P p.1 p.2 = P' p.1 p.2)
    (hdet : ∀ P P', E P → E P' → (∀ p ∈ Fr, P p.1 p.2 = P' p.1 p.2) → ∀ p ∈ Dt,
      P p.1 p.2 = P' p.1 p.2)
    (hdisj1 : Disjoint pins Dt) (hdisj2 : Disjoint pins Fr) (hdisj3 : Disjoint Dt Fr) :
    (univ.filter E).card * (Fintype.card V - (pins.card + Dt.card + Fr.card)) ^
        (pins.card + Dt.card + Fr.card)
      ≤ (Fintype.card V) ^ Fr.card * ((Fintype.card V)!) ^ Fintype.card V := by
  classical
  set Q : Finset (V × V) := pins ∪ Dt ∪ Fr with hQ
  have hQcard : Q.card = pins.card + Dt.card + Fr.card := by
    rw [hQ, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisj1]
    exact Finset.disjoint_union_left.mpr ⟨hdisj2, hdisj3⟩
  let Y : Finset (Q → V) := (univ.filter E).image (evalAt Q)
  have hY : Y.card ≤ (Fintype.card V) ^ Fr.card := by
    let rF : (Q → V) → (Fr → V) := fun y q => y ⟨q.1, by simp [hQ]⟩
    have hinj : Set.InjOn rF (Y : Set (Q → V)) := by
      intro y hy y' hy' hrr
      simp only [Y, coe_image, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and] at hy hy'
      obtain ⟨P, hP, rfl⟩ := hy
      obtain ⟨P', hP', rfl⟩ := hy'
      funext ⟨q, hq⟩
      have hfr : ∀ p ∈ Fr, P p.1 p.2 = P' p.1 p.2 := fun p hp => by
        have := congrFun hrr ⟨p, hp⟩
        simpa [rF, evalAt] using this
      have hq' : q ∈ pins ∨ q ∈ Dt ∨ q ∈ Fr := by simpa [hQ, or_assoc] using hq
      rcases hq' with h | h | h
      · exact hpins P P' hP hP' q h
      · exact hdet P P' hP hP' hfr q h
      · exact hfr q h
    calc Y.card ≤ (Finset.univ : Finset (Fr → V)).card :=
          Finset.card_le_card_of_injOn rF (fun _ _ => mem_univ _) hinj
      _ = (Fintype.card V) ^ Fr.card := by simp
  have hsub : (univ.filter E) ⊆ univ.filter (fun P => evalAt Q P ∈ Y) := by
    intro P hP
    simp only [mem_filter, mem_univ, true_and] at hP ⊢
    exact Finset.mem_image.mpr ⟨P, by simpa using hP, rfl⟩
  have := card_evalAt_mem_le Q Y
  rw [hQcard] at this
  calc (univ.filter E).card * (Fintype.card V - (pins.card + Dt.card + Fr.card)) ^
        (pins.card + Dt.card + Fr.card)
      ≤ (univ.filter (fun P => evalAt Q P ∈ Y)).card *
        (Fintype.card V - (pins.card + Dt.card + Fr.card)) ^ (pins.card + Dt.card + Fr.card) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ Y.card * ((Fintype.card V)!) ^ Fintype.card V := this
    _ ≤ _ := Nat.mul_le_mul_right _ hY

end Engine

/-! ## Part 2: the model of the README -/
section Model

/-- The abstract data of the HCTR++ one-block rest in the ideal cipher model
(Proposition 9 and the lemma on HCTR++):
`idx` are the block constants `1,...,6`;
`uv k r = (u(r), v(r))` is the hash `H_{kbar}(emptyset, r)` for the subkey `kbar = k`;
`L k` is its linear part (`uv k` is affine);
`rj h c = (r, j)` is the hash value of the middle value `c = cc` for the hash subkeys
`h = (h1, h2)` given by the first four cipher outputs. -/
structure Data (V : Type) [AddCommGroup V] where
  idx : Fin 6 → V
  uv : V × V → V → V × V
  L : V × V → V →+ V × V
  rj : (Fin 4 → V) → V → V × V

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- Hypothesis (blocks are bit strings): the group is an `F_2`-vector space (XOR). -/
def Char2 (V : Type) [AddCommGroup V] : Prop := ∀ x : V, x + x = 0

/-- Hypothesis (constants): the blocks `1,...,6` are distinct and `3 = 1 xor 2`.
Source: definition of HCTR++ ($h_1 = E(1)\|E(2)$, ..., $\bar k = E(5)\|E(6)$ and the
points $r \oplus 1, r \oplus 2, r\oplus 3$). -/
def BlockConsts (D : Data V) : Prop :=
  Function.Injective D.idx ∧ D.idx 2 = D.idx 0 + D.idx 1

/-- Hypothesis: for distinct hash subkeys, the hash of `cc` is injective in `cc`
("the hash of $cc$ is affine and injective ($w_1\ne w_2$)", proof of Proposition 9). -/
def HashInj (D : Data V) : Prop :=
  ∀ h : Fin 4 → V, Function.Injective h → Function.Injective (D.rj h)

/-- Hypothesis: `r -> (u,v)(r)` is affine with linear part `L k`. -/
def UVAffine (D : Data V) : Prop := ∀ k r s, D.uv k r + D.uv k s = D.L k (r + s)

/-- Hypothesis: `r -> (u,v)(r)` is injective for `kbar = k` with distinct halves
("injective affine, since $\bar k \ne 0$", proof of Proposition 9). -/
def UVInj (D : Data V) : Prop := ∀ k : V × V, k.1 ≠ k.2 → Function.Injective (D.uv k)

/-- Hypothesis: for fixed `r`, the value `(u,v)(r)` is a polynomial of degree two in `kbar` with
nonzero leading coefficient, so it takes each value for at most two `kbar`
(proof of Proposition 9, bad $c$). -/
def UVDeg2 (D : Data V) : Prop :=
  ∀ r t, (univ.filter (fun k : V × V => D.uv k r = t)).card ≤ 2

/-- Hypothesis: for `r != 0`, `Pr[(L_kbar r)_0 = 0] <= 1/(2^n - 1)` over distinct pairs `kbar`;
stated as a count of at most `N` pairs among `N (N-1)`
(proof of Proposition 9, expectation of $2^\kappa$). -/
def KerProb (D : Data V) : Prop :=
  ∀ r : V, r ≠ 0 →
    (univ.filter (fun k : V × V => k.1 ≠ k.2 ∧ (D.L k r).1 = 0)).card ≤ Fintype.card V

/-- Hypothesis: the excluded keys with `L_kbar(3) = (0,3)` are at most four
(probability below `2^(2-2n)`, proof of Proposition 9). -/
def ExcludedKeys (D : Data V) : Prop :=
  (univ.filter (fun k : V × V => D.L k (D.idx 2) = (0, D.idx 2))).card ≤ 4

variable (D : Data V)

/-- The six cipher outputs `E_{K0}(1..6)`. -/
def sOf (K0 : V) (P : V → Equiv.Perm V) : Fin 6 → V := fun t => P K0 (D.idx t)

/-- The subkey `kbar = E(5) || E(6)`. -/
def kbar (s : Fin 6 → V) : V × V := (s 4, s 5)

/-- The hash subkeys `h1 = E(1)||E(2)`, `h2 = E(3)||E(4)`. -/
def hOf (s : Fin 6 → V) : Fin 4 → V := fun i => s (Fin.castLE (by omega) i)

/-- The point `(u(r xor e), j xor e xor v(r xor e))` of the ideal cipher for `c` and the
constant `e`. (`e = 1` gives the point `A`, `e = 2` gives `B`.) -/
def uvAt (s : Fin 6 → V) (c e : V) : V × V := D.uv (kbar s) ((D.rj (hOf s) c).1 + e)

def ptAt (s : Fin 6 → V) (c e : V) : V × V :=
  ((uvAt D s c e).1, (D.rj (hOf s) c).2 + e + (uvAt D s c e).2)

/-- A keystream block of `c`: the cipher value at the point plus `v(r xor e)`. -/
def ksAt (s : Fin 6 → V) (P : V → Equiv.Perm V) (c e : V) : V :=
  P (ptAt D s c e).1 (ptAt D s c e).2 + (uvAt D s c e).2

/-- `c != c'` have the same first two keystream blocks. -/
def Collide (s : Fin 6 → V) (P : V → Equiv.Perm V) (c c' : V) : Prop :=
  c ≠ c' ∧ ksAt D s P c (D.idx 0) = ksAt D s P c' (D.idx 0) ∧
    ksAt D s P c (D.idx 1) = ksAt D s P c' (D.idx 1)

instance (s : Fin 6 → V) (P : V → Equiv.Perm V) (c c' : V) : Decidable (Collide D s P c c') := by
  unfold Collide; infer_instance

/-- The points `(K0, i)`, `1 <= i <= 6`, whose values are fixed by the subkeys. -/
def pinPts (K0 : V) : Finset (V × V) := univ.image (fun t : Fin 6 => (K0, D.idx t))

/-- `c` is bad: one of its points `A, B` is one of the points `(K0, i)`. -/
def Bad (K0 : V) (s : Fin 6 → V) (c : V) : Prop :=
  ptAt D s c (D.idx 0) ∈ pinPts D K0 ∨ ptAt D s c (D.idx 1) ∈ pinPts D K0

instance (K0 : V) (s : Fin 6 → V) (c : V) : Decidable (Bad D K0 s c) := by
  unfold Bad; infer_instance

/-- The key is not excluded: `L_kbar(3) != (0, 3)`. -/
def Good (s : Fin 6 → V) : Prop := D.L (kbar s) (D.idx 2) ≠ (0, D.idx 2)

instance (s : Fin 6 → V) : Decidable (Good D s) := by unfold Good; infer_instance

/-- `Gamma`, counted with the first two keystream blocks: the number of `c` for which some
`c' != c` has the same first two keystream blocks (this is at least the number for the full
keystreams). -/
noncomputable def gamma (K0 : V) (P : V → Equiv.Perm V) : ℕ :=
  (univ.filter (fun c => ∃ c', Collide D (sOf D K0 P) P c c')).card

/-- The expectation of `Gamma` over the master key `K0` and the ideal cipher family, restricted
to the keys that are not excluded (`L_kbar(3) != (0,3)`). -/
noncomputable def expGamma : ℝ :=
  (∑ K0 : V, ∑ P : V → Equiv.Perm V, if Good D (sOf D K0 P) then (gamma D K0 P : ℝ) else 0)
    / ((Fintype.card V : ℝ) * (((Fintype.card V)! ^ Fintype.card V : ℕ) : ℝ))

end Model

/-! ## Part 3: deterministic collision structure -/
section Alg
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

lemma c2_neg (hC : Char2 V) (x : V) : -x = x := neg_eq_of_add_eq_zero_right (hC x)

lemma c2_eq_iff (hC : Char2 V) {x y : V} : x = y ↔ x + y = 0 := by
  rw [add_eq_zero_iff_eq_neg, c2_neg hC]

/-- First step of the written proof: a collision needs distinct points `A != A'` (and
`B != B'`), since otherwise the first keystream blocks differ by `v(r+1) xor v(r'+1) != 0`. -/
lemma pt_ne_of_ks (hI : UVInj D) (hH : HashInj D) (s : Fin 6 → V)
    (hs : Function.Injective (hOf s)) (h45 : s 4 ≠ s 5) (P : V → Equiv.Perm V)
    {c c' : V} (hc : c ≠ c') (e : V) (hks : ksAt D s P c e = ksAt D s P c' e) :
    ptAt D s c e ≠ ptAt D s c' e := by
  intro hpt
  have hk : (kbar s).1 ≠ (kbar s).2 := h45
  unfold ksAt at hks
  rw [hpt] at hks
  have hv : (uvAt D s c e).2 = (uvAt D s c' e).2 := add_left_cancel hks
  have hu : (uvAt D s c e).1 = (uvAt D s c' e).1 := by
    have := congrArg Prod.fst hpt; exact this
  have huv : uvAt D s c e = uvAt D s c' e := Prod.ext hu hv
  unfold uvAt at huv
  have hr : (D.rj (hOf s) c).1 = (D.rj (hOf s) c').1 :=
    add_right_cancel (hI _ hk huv)
  have hj0 : (D.rj (hOf s) c).2 + e + (uvAt D s c e).2 =
      (D.rj (hOf s) c').2 + e + (uvAt D s c' e).2 := by
    have := congrArg Prod.snd hpt; exact this
  rw [hv] at hj0
  have hj : (D.rj (hOf s) c).2 = (D.rj (hOf s) c').2 := by
    have := add_right_cancel hj0
    exact add_right_cancel this
  exact hc (hH _ hs (Prod.ext hr hj))

/-- `A != B` for a key that is not excluded. -/
lemma ptA_ne_ptB (hC : Char2 V) (hB : BlockConsts D) (hA : UVAffine D) (s : Fin 6 → V)
    (hg : Good D s) (c : V) : ptAt D s c (D.idx 0) ≠ ptAt D s c (D.idx 1) := by
  intro hpt
  apply hg
  have hu : (uvAt D s c (D.idx 0)).1 = (uvAt D s c (D.idx 1)).1 := by
    have := congrArg Prod.fst hpt; exact this
  have hj0 : (D.rj (hOf s) c).2 + D.idx 0 + (uvAt D s c (D.idx 0)).2 =
      (D.rj (hOf s) c).2 + D.idx 1 + (uvAt D s c (D.idx 1)).2 := by
    have := congrArg Prod.snd hpt; exact this
  have hL : D.L (kbar s) (D.idx 2) = uvAt D s c (D.idx 0) + uvAt D s c (D.idx 1) := by
    unfold uvAt
    rw [hA, hB.2]
    congr 1
    have := hC (D.rj (hOf s) c).1
    calc D.idx 0 + D.idx 1 = ((D.rj (hOf s) c).1 + (D.rj (hOf s) c).1) + (D.idx 0 + D.idx 1) := by
          rw [this, zero_add]
      _ = _ := by abel
  rw [hL]
  refine Prod.ext ?_ ?_
  · show (uvAt D s c (D.idx 0)).1 + (uvAt D s c (D.idx 1)).1 = 0
    rw [← hu]; exact hC _
  · show (uvAt D s c (D.idx 0)).2 + (uvAt D s c (D.idx 1)).2 = D.idx 2
    rw [hB.2]
    have h1 : ((D.rj (hOf s) c).2 + D.idx 0 + (uvAt D s c (D.idx 0)).2) +
        ((D.rj (hOf s) c).2 + D.idx 1 + (uvAt D s c (D.idx 1)).2) = 0 := by
      rw [← hj0]; exact hC _
    have h2 : ((D.rj (hOf s) c).2 + (D.rj (hOf s) c).2) = 0 := hC _
    have h3 : (uvAt D s c (D.idx 0)).2 + (uvAt D s c (D.idx 1)).2 + (D.idx 0 + D.idx 1) = 0 := by
      calc _ = ((D.rj (hOf s) c).2 + D.idx 0 + (uvAt D s c (D.idx 0)).2) +
          ((D.rj (hOf s) c).2 + D.idx 1 + (uvAt D s c (D.idx 1)).2) -
          ((D.rj (hOf s) c).2 + (D.rj (hOf s) c).2) := by abel
        _ = 0 := by rw [h1, h2]; simp
    exact (c2_eq_iff hC).mpr h3

/-- The cross relation: `B(c) = A(c')` iff `L(r + r' + 3) = (0, j + j' + 3)`. -/
lemma cross_iff (hC : Char2 V) (hB : BlockConsts D) (hA : UVAffine D) (s : Fin 6 → V)
    (c c' : V) :
    ptAt D s c (D.idx 1) = ptAt D s c' (D.idx 0) ↔
      D.L (kbar s) ((D.rj (hOf s) c).1 + (D.rj (hOf s) c').1 + D.idx 2) =
        (0, (D.rj (hOf s) c).2 + (D.rj (hOf s) c').2 + D.idx 2) := by
  have hL : D.L (kbar s) ((D.rj (hOf s) c).1 + (D.rj (hOf s) c').1 + D.idx 2) =
      uvAt D s c (D.idx 1) + uvAt D s c' (D.idx 0) := by
    unfold uvAt
    rw [hA, hB.2]
    congr 1
    abel
  rw [hL, Prod.ext_iff, Prod.ext_iff]
  show _ ∧ _ ↔ (uvAt D s c (D.idx 1) + uvAt D s c' (D.idx 0)).1 = 0 ∧ _
  apply and_congr
  · show (uvAt D s c (D.idx 1)).1 = (uvAt D s c' (D.idx 0)).1 ↔ _
    rw [c2_eq_iff hC]; rfl
  · show (D.rj (hOf s) c).2 + D.idx 1 + (uvAt D s c (D.idx 1)).2 =
        (D.rj (hOf s) c').2 + D.idx 0 + (uvAt D s c' (D.idx 0)).2 ↔
      (uvAt D s c (D.idx 1)).2 + (uvAt D s c' (D.idx 0)).2 =
        (D.rj (hOf s) c).2 + (D.rj (hOf s) c').2 + D.idx 2
    rw [c2_eq_iff hC, c2_eq_iff hC (x := (uvAt D s c (D.idx 1)).2 + _), hB.2]
    constructor <;> intro h <;> rw [← h] <;> abel

/-- Classification of a collision (written proof: "either the four points are distinct, or
`B = A'` and `B' = A`"). -/
lemma classify (hC : Char2 V) (hB : BlockConsts D) (hA : UVAffine D) (hI : UVInj D)
    (hH : HashInj D) (s : Fin 6 → V) (hs : Function.Injective (hOf s)) (h45 : s 4 ≠ s 5)
    (hg : Good D s) (P : V → Equiv.Perm V) {c c' : V} (hcol : Collide D s P c c') :
    (ptAt D s c (D.idx 0) ≠ ptAt D s c (D.idx 1) ∧ ptAt D s c (D.idx 0) ≠ ptAt D s c' (D.idx 0) ∧
      ptAt D s c (D.idx 0) ≠ ptAt D s c' (D.idx 1) ∧ ptAt D s c (D.idx 1) ≠ ptAt D s c' (D.idx 0) ∧
      ptAt D s c (D.idx 1) ≠ ptAt D s c' (D.idx 1) ∧
      ptAt D s c' (D.idx 0) ≠ ptAt D s c' (D.idx 1)) ∨
    (ptAt D s c (D.idx 1) = ptAt D s c' (D.idx 0) ∧ ptAt D s c' (D.idx 1) = ptAt D s c (D.idx 0)) := by
  obtain ⟨hne, h1, h2⟩ := hcol
  have hAA := pt_ne_of_ks D hI hH s hs h45 P hne (D.idx 0) h1
  have hBB := pt_ne_of_ks D hI hH s hs h45 P hne (D.idx 1) h2
  have hAB := ptA_ne_ptB D hC hB hA s hg c
  have hAB' := ptA_ne_ptB D hC hB hA s hg c'
  have hx := cross_iff D hC hB hA s c c'
  have hy := cross_iff D hC hB hA s c' c
  have hsym : ptAt D s c (D.idx 1) = ptAt D s c' (D.idx 0) ↔
      ptAt D s c' (D.idx 1) = ptAt D s c (D.idx 0) := by
    rw [hx, hy, add_comm (D.rj (hOf s) c').1, add_comm (D.rj (hOf s) c').2]
  by_cases hcross : ptAt D s c (D.idx 1) = ptAt D s c' (D.idx 0)
  · exact Or.inr ⟨hcross, hsym.mp hcross⟩
  · refine Or.inl ⟨hAB, hAA, ?_, hcross, hBB, hAB'⟩
    intro h
    exact hcross (hsym.mpr h.symm)

/-- The set of kernel elements `{rho | (L_kbar rho)_0 = 0}` (the kernel of `r -> (L_kbar r)_0`;
`2^kappa` is its cardinality). -/
def kerSet (s : Fin 6 → V) : Finset V := univ.filter (fun ρ => (D.L (kbar s) ρ).1 = 0)

/-- Each `c` has at most `2^kappa` partners `c'` with `B = A'` and `B' = A`. -/
lemma partners_le (hC : Char2 V) (hB : BlockConsts D) (hA : UVAffine D) (hH : HashInj D)
    (s : Fin 6 → V) (hs : Function.Injective (hOf s)) (c : V) :
    (univ.filter (fun c' : V => c' ≠ c ∧ ptAt D s c (D.idx 1) = ptAt D s c' (D.idx 0) ∧
      ptAt D s c' (D.idx 1) = ptAt D s c (D.idx 0))).card ≤ (kerSet D s).card := by
  classical
  apply Finset.card_le_card_of_injOn
    (fun c' => (D.rj (hOf s) c).1 + (D.rj (hOf s) c').1 + D.idx 2)
  · intro c' hc'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc'
    have := (cross_iff D hC hB hA s c c').mp hc'.2.1
    simp only [coe_filter, kerSet, mem_filter, mem_univ, true_and]
    exact congrArg Prod.fst this
  · intro c' hc' c'' hc'' heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc' hc''
    have h1 := (cross_iff D hC hB hA s c c').mp hc'.2.1
    have h2 := (cross_iff D hC hB hA s c c'').mp hc''.2.1
    have hr : (D.rj (hOf s) c').1 = (D.rj (hOf s) c'').1 := by
      have := heq
      simp only at this
      exact add_left_cancel (add_right_cancel this)
    have hj : (D.rj (hOf s) c').2 = (D.rj (hOf s) c'').2 := by
      rw [← hr] at h2
      have := congrArg Prod.snd (h1.symm.trans h2)
      simp only at this
      exact add_left_cancel (add_right_cancel this)
    exact hH _ hs (Prod.ext hr hj)


end Alg

/-! ## Part 4: probability of the collision events for fixed subkeys -/
section Count
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

/-- The event: the first six cipher outputs at `K0` are `s`, and `c, c'` collide. -/
def Ev (K0 : V) (s : Fin 6 → V) (P : V → Equiv.Perm V) (c c' : V) : Prop :=
  (∀ t, P K0 (D.idx t) = s t) ∧ Collide D s P c c'

instance (K0 : V) (s : Fin 6 → V) (c c' : V) : DecidablePred (fun P => Ev D K0 s P c c') :=
  fun P => by unfold Ev; infer_instance

lemma mem_pinPts {K0 : V} {p : V × V} : p ∈ pinPts D K0 ↔ ∃ t, (K0, D.idx t) = p := by
  simp [pinPts]

lemma card_pinPts (hinj : Function.Injective D.idx) (K0 : V) : (pinPts D K0).card = 6 := by
  unfold pinPts
  rw [Finset.card_image_of_injective _ (fun a b h => hinj (by simpa using h))]
  simp

lemma Ev_pins {K0 : V} {s : Fin 6 → V} {P P' : V → Equiv.Perm V} {c c' : V}
    (h : Ev D K0 s P c c') (h' : Ev D K0 s P' c c') :
    ∀ p ∈ pinPts D K0, P p.1 p.2 = P' p.1 p.2 := by
  intro p hp
  obtain ⟨t, rfl⟩ := (mem_pinPts D).mp hp
  simp only
  rw [h.1 t, h'.1 t]

/-- Case of four distinct points: the number of `P` with the first six outputs `s` and a
collision of `c, c'` is at most `N^z T / (N-8-z)^(8+z)` with `z <= 2`. -/
lemma countD (hinj : Function.Injective D.idx) (K0 : V) (s : Fin 6 → V) (c c' : V)
    (hnb : ¬ Bad D K0 s c)
    (hAB : ptAt D s c (D.idx 0) ≠ ptAt D s c (D.idx 1))
    (hAA : ptAt D s c (D.idx 0) ≠ ptAt D s c' (D.idx 0))
    (hAB' : ptAt D s c (D.idx 0) ≠ ptAt D s c' (D.idx 1))
    (hBA : ptAt D s c (D.idx 1) ≠ ptAt D s c' (D.idx 0))
    (hBB : ptAt D s c (D.idx 1) ≠ ptAt D s c' (D.idx 1)) :
    ∃ z, z ≤ 2 ∧ (univ.filter (fun P => Ev D K0 s P c c')).card *
        (Fintype.card V - (8 + z)) ^ (8 + z) ≤ Fintype.card V ^ z * ((Fintype.card V)!) ^ Fintype.card V := by
  classical
  unfold Bad at hnb
  push Not at hnb
  obtain ⟨hnA, hnB⟩ := hnb
  set A := ptAt D s c (D.idx 0)
  set B := ptAt D s c (D.idx 1)
  set A' := ptAt D s c' (D.idx 0)
  set B' := ptAt D s c' (D.idx 1)
  set pins := pinPts D K0 with hpins
  have hp6 : pins.card = 6 := card_pinPts D hinj K0
  have hDt : ({A, B} : Finset (V × V)).card = 2 := Finset.card_pair hAB
  have hz : ({A', B'} \ pins : Finset (V × V)).card ≤ 2 :=
    (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_le_two)
  have hd1 : Disjoint pins ({A, B} : Finset (V × V)) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp only [mem_insert, mem_singleton] at hx2
    rcases hx2 with rfl | rfl
    · exact hnA hx
    · exact hnB hx
  have hd2 : Disjoint pins ({A', B'} \ pins : Finset (V × V)) := Finset.disjoint_sdiff
  have hd3 : Disjoint ({A, B} : Finset (V × V)) ({A', B'} \ pins : Finset (V × V)) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp only [mem_insert, mem_singleton, mem_sdiff] at hx hx2
    rcases hx with rfl | rfl <;> rcases hx2.1 with h | h
    · exact hAA h
    · exact hAB' h
    · exact hBA h
    · exact hBB h
  have hmain := card_event_le pins {A, B} ({A', B'} \ pins) (fun P => Ev D K0 s P c c')
    (fun P P' h h' => Ev_pins D h h') ?_ hd1 hd2 hd3
  · refine ⟨({A', B'} \ pins : Finset (V × V)).card, hz, ?_⟩
    rw [hp6, hDt] at hmain
    simpa [add_assoc] using hmain
  · intro P P' h h' hfr p hp
    have hpin := Ev_pins D h h'
    have hA'pin : P A'.1 A'.2 = P' A'.1 A'.2 := by
      by_cases hA'p : A' ∈ pins
      · exact hpin _ hA'p
      · exact hfr _ (by simp [hA'p])
    have hB'pin : P B'.1 B'.2 = P' B'.1 B'.2 := by
      by_cases hB'p : B' ∈ pins
      · exact hpin _ hB'p
      · exact hfr _ (by simp [hB'p])
    obtain ⟨_, _, h1, h2⟩ := h
    obtain ⟨_, _, h1', h2'⟩ := h'
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · unfold ksAt at h1 h1'
      have e1 := h1.trans (by rw [hA'pin]) |>.trans h1'.symm
      exact add_right_cancel e1
    · unfold ksAt at h2 h2'
      have e1 := h2.trans (by rw [hB'pin]) |>.trans h2'.symm
      exact add_right_cancel e1

/-- Case `B = A'`, `B' = A`: the first keystream equation reads `P(A) + P(B) = const`, so at most
`N T / (N-8)^8`. -/
lemma countX (hinj : Function.Injective D.idx) (K0 : V) (s : Fin 6 → V) (c c' : V)
    (hnb : ¬ Bad D K0 s c)
    (hAB : ptAt D s c (D.idx 0) ≠ ptAt D s c (D.idx 1))
    (hx : ptAt D s c (D.idx 1) = ptAt D s c' (D.idx 0)) :
    (univ.filter (fun P => Ev D K0 s P c c')).card * (Fintype.card V - 8) ^ 8
      ≤ Fintype.card V * ((Fintype.card V)!) ^ Fintype.card V := by
  classical
  unfold Bad at hnb
  push Not at hnb
  obtain ⟨hnA, hnB⟩ := hnb
  have hp6 : (pinPts D K0).card = 6 := card_pinPts D hinj K0
  have hd1 : Disjoint (pinPts D K0) ({ptAt D s c (D.idx 1)} : Finset (V × V)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_singleton] at hx2
    exact hnB (hx2 ▸ hx1)
  have hd2 : Disjoint (pinPts D K0) ({ptAt D s c (D.idx 0)} : Finset (V × V)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_singleton] at hx2
    exact hnA (hx2 ▸ hx1)
  have hd3 : Disjoint ({ptAt D s c (D.idx 1)} : Finset (V × V))
      ({ptAt D s c (D.idx 0)} : Finset (V × V)) := by
    rw [Finset.disjoint_singleton]; exact hAB.symm
  have hmain := card_event_le (pinPts D K0) {ptAt D s c (D.idx 1)} {ptAt D s c (D.idx 0)}
    (fun P => Ev D K0 s P c c') (fun P P' h h' => Ev_pins D h h') ?_ hd1 hd2 hd3
  · rw [hp6] at hmain
    simpa using hmain
  · intro P P' h h' hfr p hp
    obtain ⟨_, _, h1, _⟩ := h
    obtain ⟨_, _, h1', _⟩ := h'
    rw [mem_singleton] at hp
    subst hp
    have hA : P (ptAt D s c (D.idx 0)).1 (ptAt D s c (D.idx 0)).2 =
        P' (ptAt D s c (D.idx 0)).1 (ptAt D s c (D.idx 0)).2 := hfr _ (by simp)
    unfold ksAt at h1 h1'
    rw [← hx] at h1 h1'
    have e1 : P (ptAt D s c (D.idx 1)).1 (ptAt D s c (D.idx 1)).2 +
        (uvAt D s c' (D.idx 0)).2 =
        P' (ptAt D s c (D.idx 1)).1 (ptAt D s c (D.idx 1)).2 + (uvAt D s c' (D.idx 0)).2 := by
      rw [← h1, ← h1', hA]
    exact add_right_cancel e1

end Count

/-! ## Part 5: sums over the first six cipher outputs -/
section SumS
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

lemma hk_inj : Function.Injective (fun s : Fin 6 → V => (hOf s, kbar s)) := by
  intro s s' h
  have h1 : hOf s = hOf s' := (Prod.mk.inj h).1
  have h2 : kbar s = kbar s' := (Prod.mk.inj h).2
  have h4 : s 4 = s' 4 := congrArg Prod.fst h2
  have h5 : s 5 = s' 5 := congrArg Prod.snd h2
  funext i
  fin_cases i
  · exact congrFun h1 ⟨0, by omega⟩
  · exact congrFun h1 ⟨1, by omega⟩
  · exact congrFun h1 ⟨2, by omega⟩
  · exact congrFun h1 ⟨3, by omega⟩
  · exact h4
  · exact h5

lemma hk_bij : Function.Bijective (fun s : Fin 6 → V => (hOf s, kbar s)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hk_inj, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  ring

lemma sum_s (F : (Fin 4 → V) → V × V → ℝ) :
    ∑ s : Fin 6 → V, F (hOf s) (kbar s) = ∑ h : Fin 4 → V, ∑ k : V × V, F h k := by
  have := Equiv.sum_comp (Equiv.ofBijective (fun s : Fin 6 → V => (hOf s, kbar s)) (hk_bij (V := V)))
    (fun p : (Fin 4 → V) × (V × V) => F p.1 p.2)
  rw [Fintype.sum_prod_type'] at this
  simpa only [Equiv.ofBijective_apply] using this

lemma card_s_le (g : (Fin 4 → V) → V × V → Prop) [∀ h k, Decidable (g h k)] (m : ℕ)
    (hm : ∀ h, (univ.filter (fun k => g h k)).card ≤ m) :
    (univ.filter (fun s : Fin 6 → V => g (hOf s) (kbar s))).card ≤ Fintype.card V ^ 4 * m := by
  have h1 : ((univ.filter (fun s : Fin 6 → V => g (hOf s) (kbar s))).card : ℝ) =
      ∑ s : Fin 6 → V, (if g (hOf s) (kbar s) then (1:ℝ) else 0) := by
    rw [Finset.card_filter]; push_cast; rfl
  have h2 : ∀ h, ∑ k : V × V, (if g h k then (1:ℝ) else 0) ≤ m := by
    intro h
    have hh : ((univ.filter (fun k => g h k)).card : ℝ) ≤ m := by exact_mod_cast hm h
    rw [Finset.card_filter] at hh
    push_cast at hh
    exact hh
  have h3 : ((univ.filter (fun s : Fin 6 → V => g (hOf s) (kbar s))).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ 4 * m := by
    rw [h1, sum_s (fun h k => if g h k then (1:ℝ) else 0)]
    calc _ ≤ ∑ _h : Fin 4 → V, (m : ℝ) := Finset.sum_le_sum (fun h _ => h2 h)
      _ = _ := by simp [Fintype.card_fun]
  exact_mod_cast h3

end SumS

/-! ## Part 6: pinned values and bad points -/
section Bad
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

/-- The families `P` with `E_{K0}(i) = s_i` for `i = 1..6`. -/
def pinSet (K0 : V) (s : Fin 6 → V) : Finset (V → Equiv.Perm V) :=
  univ.filter (fun P => sOf D K0 P = s)

lemma card_pinSet_le (hinj : Function.Injective D.idx) (K0 : V) (s : Fin 6 → V) :
    (pinSet D K0 s).card * (Fintype.card V - 6) ^ 6 ≤ ((Fintype.card V)!) ^ Fintype.card V := by
  classical
  let f : V × V → V := fun p =>
    if h : ∃ t, (K0, D.idx t) = p then s h.choose else Classical.arbitrary V
  have hf : ∀ t, f (K0, D.idx t) = s t := by
    intro t
    have h : ∃ t', (K0, D.idx t') = (K0, D.idx t) := ⟨t, rfl⟩
    simp only [f]
    rw [dif_pos h]
    have := h.choose_spec
    have := hinj (Prod.mk.inj this).2
    rw [this]
  have key := card_family_pinned_le (pinPts D K0) f
  rw [card_pinPts D hinj K0] at key
  have hset : pinSet D K0 s =
      univ.filter (fun P : V → Equiv.Perm V => ∀ p ∈ pinPts D K0, P p.1 p.2 = f p) := by
    ext P
    simp only [pinSet, mem_filter, mem_univ, true_and]
    constructor
    · intro h p hp
      obtain ⟨t, rfl⟩ := (mem_pinPts D).mp hp
      rw [hf t]
      exact congrFun h t
    · intro h
      funext t
      have := h (K0, D.idx t) ((mem_pinPts D).mpr ⟨t, rfl⟩)
      rw [hf t] at this
      exact this
  rw [hset]
  exact key

lemma sum_P_eq_sum_s (K0 : V) (f : (Fin 6 → V) → (V → Equiv.Perm V) → ℝ) :
    ∑ P : V → Equiv.Perm V, f (sOf D K0 P) P =
      ∑ s : Fin 6 → V, ∑ P : V → Equiv.Perm V, if sOf D K0 P = s then f s P else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Finset.sum_ite_eq univ (sOf D K0 P) (fun s => f s P)]
  simp

lemma sOf_eq_iff (K0 : V) (P : V → Equiv.Perm V) (s : Fin 6 → V) :
    sOf D K0 P = s ↔ ∀ t, P K0 (D.idx t) = s t := by
  constructor
  · intro h t; exact congrFun h t
  · intro h; funext t; exact h t

/-- For fixed `c` and `e`, at most `2 N^4` of the `s` put the point of `c` at a given point. -/
lemma card_ptAt_eq_le (hD2 : UVDeg2 D) (c e : V) (q : V × V) :
    (univ.filter (fun s : Fin 6 → V => ptAt D s c e = q)).card ≤ Fintype.card V ^ 4 * 2 := by
  classical
  have key := card_s_le (fun (h : Fin 4 → V) (k : V × V) => D.uv k ((D.rj h c).1 + e) =
    (q.1, q.2 - (D.rj h c).2 - e)) 2 (fun h => hD2 _ _)
  refine le_trans (le_of_eq ?_) key
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  unfold ptAt uvAt
  rw [Prod.ext_iff, Prod.ext_iff]
  simp only
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [← h2]; abel
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2]; abel

lemma card_bad_s_le (hD2 : UVDeg2 D) (K0 c : V) :
    (univ.filter (fun s : Fin 6 → V => Bad D K0 s c)).card ≤ 24 * Fintype.card V ^ 4 := by
  classical
  have hsub : (univ.filter (fun s : Fin 6 → V => Bad D K0 s c)) ⊆
      (univ.biUnion (fun t : Fin 6 =>
        univ.filter (fun s : Fin 6 → V => ptAt D s c (D.idx 0) = (K0, D.idx t)))) ∪
      (univ.biUnion (fun t : Fin 6 =>
        univ.filter (fun s : Fin 6 → V => ptAt D s c (D.idx 1) = (K0, D.idx t)))) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and, Bad, mem_pinPts] at hs
    simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
    rcases hs with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨t, ht.symm⟩
    · exact Or.inr ⟨t, ht.symm⟩
  have hb : ∀ e : V, (univ.biUnion (fun t : Fin 6 =>
        univ.filter (fun s : Fin 6 → V => ptAt D s c e = (K0, D.idx t)))).card ≤
        6 * (Fintype.card V ^ 4 * 2) := by
    intro e
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ _t : Fin 6, Fintype.card V ^ 4 * 2 :=
          Finset.sum_le_sum (fun t _ => card_ptAt_eq_le D hD2 c e _)
      _ = _ := by simp
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 6 * (Fintype.card V ^ 4 * 2) + 6 * (Fintype.card V ^ 4 * 2) :=
        Nat.add_le_add (hb _) (hb _)
    _ = 24 * Fintype.card V ^ 4 := by ring

end Bad

/-! ## Part 7: real-number bounds -/
section Real

/-- From `a (n-q)^q <= b` to a real bound on `a`. -/
lemma real_of_nat_mul_le {a b n q : ℕ} (hq : q < n) (h : a * (n - q) ^ q ≤ b) :
    (a : ℝ) ≤ (b : ℝ) / ((n : ℝ) - q) ^ q := by
  have hpos : (0 : ℝ) < ((n : ℝ) - q) ^ q := by
    apply pow_pos; have : (q : ℝ) < n := by exact_mod_cast hq
    linarith
  rw [le_div_iff₀ hpos]
  have h' : ((a * (n - q) ^ q : ℕ) : ℝ) ≤ b := by exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq.le] at h'
  exact h'

/-- The four-point bound: `N^z / (N-8-z)^(8+z) <= N^(-8) (N/(N-10))^10` for `z <= 2`. -/
lemma real_ineq_D (N : ℝ) (hN : 11 ≤ N) (z : ℕ) (hz : z ≤ 2) :
    N ^ z / (N - ((8 + z : ℕ) : ℝ)) ^ (8 + z) ≤ 1 / N ^ 8 * (N / (N - 10)) ^ 10 := by
  have hN0 : 0 < N := by linarith
  have h10 : 0 < N - 10 := by linarith
  have hz' : (z : ℝ) ≤ 2 := by exact_mod_cast hz
  have hpos : 0 < N - ((8 + z : ℕ) : ℝ) := by push_cast; linarith
  rw [div_le_iff₀ (pow_pos hpos _)]
  have hX : 1 / N ^ 8 * (N / (N - 10)) ^ 10 * (N - ((8 + z : ℕ) : ℝ)) ^ (8 + z) =
      N ^ 10 * (N - ((8 + z : ℕ) : ℝ)) ^ (8 + z) / (N ^ 8 * (N - 10) ^ 10) := by
    field_simp
  rw [hX, le_div_iff₀ (by positivity)]
  have hle : N - 10 ≤ N - ((8 + z : ℕ) : ℝ) := by push_cast; linarith
  have key : (N - 10) ^ (8 + z) ≤ (N - ((8 + z : ℕ) : ℝ)) ^ (8 + z) :=
    pow_le_pow_left₀ h10.le hle _
  have key2 : (N - 10) ^ (2 - z) ≤ N ^ (2 - z) :=
    pow_le_pow_left₀ h10.le (by linarith) _
  have e1 : (N - 10) ^ 10 = (N - 10) ^ (8 + z) * (N - 10) ^ (2 - z) := by
    rw [← pow_add]; congr 1; omega
  have e2 : N ^ 10 = N ^ z * N ^ 8 * N ^ (2 - z) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hm := mul_le_mul key key2 (pow_nonneg h10.le _) (pow_nonneg hpos.le _)
  calc N ^ z * (N ^ 8 * (N - 10) ^ 10)
      = N ^ z * N ^ 8 * ((N - 10) ^ (8 + z) * (N - 10) ^ (2 - z)) := by rw [e1]; ring
    _ ≤ N ^ z * N ^ 8 * ((N - ((8 + z : ℕ) : ℝ)) ^ (8 + z) * N ^ (2 - z)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = N ^ 10 * (N - ((8 + z : ℕ) : ℝ)) ^ (8 + z) := by rw [e2]; ring

end Real

/-! ## Part 8: per-`s` bounds on the collision events -/
section Pair
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

/-- Bound for four distinct points (`T` is the number of families, `N` the block count). -/
noncomputable def bD (N T : ℝ) : ℝ := T * (1 / N ^ 8 * (N / (N - 10)) ^ 10)
/-- Bound for the case `B = A'`, `B' = A`. -/
noncomputable def bX (N T : ℝ) : ℝ := N * T / (N - 8) ^ 8
/-- Bound for the probability of fixed values of the six subkey blocks. -/
noncomputable def bP (N T : ℝ) : ℝ := T / (N - 6) ^ 6

lemma bD_nonneg {N T : ℝ} (hN : 11 ≤ N) (hT : 0 ≤ T) : 0 ≤ bD N T := by
  unfold bD
  have : 0 < N - 10 := by linarith
  have : 0 < N := by linarith
  positivity

lemma bX_nonneg {N T : ℝ} (hN : 11 ≤ N) (hT : 0 ≤ T) : 0 ≤ bX N T := by
  unfold bX
  have : 0 < N - 8 := by linarith
  have : 0 < N := by linarith
  positivity

lemma bP_nonneg {N T : ℝ} (hN : 11 ≤ N) (hT : 0 ≤ T) : 0 ≤ bP N T := by
  unfold bP
  have : 0 < N - 6 := by linarith
  positivity

lemma cnt_le_D (hinj : Function.Injective D.idx) (hN : 11 ≤ Fintype.card V) (K0 : V)
    (s : Fin 6 → V) (c c' : V) (hnb : ¬ Bad D K0 s c)
    (hAB : ptAt D s c (D.idx 0) ≠ ptAt D s c (D.idx 1))
    (hAA : ptAt D s c (D.idx 0) ≠ ptAt D s c' (D.idx 0))
    (hAB' : ptAt D s c (D.idx 0) ≠ ptAt D s c' (D.idx 1))
    (hBA : ptAt D s c (D.idx 1) ≠ ptAt D s c' (D.idx 0))
    (hBB : ptAt D s c (D.idx 1) ≠ ptAt D s c' (D.idx 1)) :
    ((univ.filter (fun P => Ev D K0 s P c c')).card : ℝ) ≤
      bD (Fintype.card V : ℝ) ((((Fintype.card V)! ^ Fintype.card V : ℕ)) : ℝ) := by
  obtain ⟨z, hz, h⟩ := countD D hinj K0 s c c' hnb hAB hAA hAB' hBA hBB
  have h1 := real_of_nat_mul_le (q := 8 + z) (by omega) h
  have h2 := real_ineq_D (Fintype.card V : ℝ) (by exact_mod_cast hN) z hz
  have hT : (0 : ℝ) ≤ (((Fintype.card V)! ^ Fintype.card V : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold bD
  refine h1.trans ?_
  push_cast
  calc (Fintype.card V : ℝ) ^ z * (((Fintype.card V)! : ℝ) ^ Fintype.card V) /
        ((Fintype.card V : ℝ) - (8 + (z : ℝ))) ^ (8 + z)
      = (((Fintype.card V)! : ℝ) ^ Fintype.card V) *
        ((Fintype.card V : ℝ) ^ z / ((Fintype.card V : ℝ) - (8 + (z : ℝ))) ^ (8 + z)) := by
        ring
    _ ≤ _ := by
        push_cast at h2 ⊢
        exact mul_le_mul_of_nonneg_left h2 (by positivity)

lemma cnt_le_X (hinj : Function.Injective D.idx) (hN : 11 ≤ Fintype.card V) (K0 : V)
    (s : Fin 6 → V) (c c' : V) (hnb : ¬ Bad D K0 s c)
    (hAB : ptAt D s c (D.idx 0) ≠ ptAt D s c (D.idx 1))
    (hx : ptAt D s c (D.idx 1) = ptAt D s c' (D.idx 0)) :
    ((univ.filter (fun P => Ev D K0 s P c c')).card : ℝ) ≤
      bX (Fintype.card V : ℝ) ((((Fintype.card V)! ^ Fintype.card V : ℕ)) : ℝ) := by
  have h := countX D hinj K0 s c c' hnb hAB hx
  have h1 := real_of_nat_mul_le (q := 8) (by omega) h
  unfold bX
  refine h1.trans (le_of_eq ?_)
  push_cast
  ring

end Pair

/-! ## Part 9: the pair bound -/
section PairBound
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

/-- The four points `A, B, A', B'` are pairwise distinct (the relevant five inequalities). -/
def IDp (s : Fin 6 → V) (c c' : V) : Prop :=
  ptAt D s c (D.idx 0) ≠ ptAt D s c (D.idx 1) ∧ ptAt D s c (D.idx 0) ≠ ptAt D s c' (D.idx 0) ∧
    ptAt D s c (D.idx 0) ≠ ptAt D s c' (D.idx 1) ∧ ptAt D s c (D.idx 1) ≠ ptAt D s c' (D.idx 0) ∧
    ptAt D s c (D.idx 1) ≠ ptAt D s c' (D.idx 1)

instance (s : Fin 6 → V) (c c' : V) : Decidable (IDp D s c c') := by unfold IDp; infer_instance

/-- The cross case `B = A'`, `B' = A`, `c' != c`. -/
def Xp (s : Fin 6 → V) (c c' : V) : Prop :=
  c' ≠ c ∧ ptAt D s c (D.idx 1) = ptAt D s c' (D.idx 0) ∧
    ptAt D s c' (D.idx 1) = ptAt D s c (D.idx 0)

instance (s : Fin 6 → V) (c c' : V) : Decidable (Xp D s c c') := by unfold Xp; infer_instance

lemma inj_of_Ev {K0 : V} {s : Fin 6 → V} {P : V → Equiv.Perm V}
    (hidx : Function.Injective D.idx) (h : ∀ t, P K0 (D.idx t) = s t) : Function.Injective s := by
  intro t t' htt
  apply hidx
  apply (P K0).injective
  rw [h t, h t']; exact htt

lemma pair_bound (hC : Char2 V) (hB : BlockConsts D) (hA : UVAffine D) (hI : UVInj D)
    (hH : HashInj D) (hN : 11 ≤ Fintype.card V) (K0 : V) (s : Fin 6 → V) (c c' : V)
    (hg : Good D s) (hnb : ¬ Bad D K0 s c) :
    ((univ.filter (fun P => Ev D K0 s P c c')).card : ℝ) ≤
      if Function.Injective s then
        ((if IDp D s c c' then bD (Fintype.card V : ℝ) ((((Fintype.card V)! ^ Fintype.card V : ℕ)) : ℝ) else 0) +
         (if Xp D s c c' then bX (Fintype.card V : ℝ) ((((Fintype.card V)! ^ Fintype.card V : ℕ)) : ℝ) else 0))
      else 0 := by
  classical
  have hT : (0 : ℝ) ≤ (((Fintype.card V)! ^ Fintype.card V : ℕ) : ℝ) := Nat.cast_nonneg _
  have hNr : (11 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hN
  have hbD := bD_nonneg hNr hT
  have hbX := bX_nonneg hNr hT
  by_cases hs : Function.Injective s
  · rw [if_pos hs]
    by_cases h0 : (univ.filter (fun P => Ev D K0 s P c c')).card = 0
    · rw [h0]; simp only [Nat.cast_zero]
      split_ifs <;> linarith
    · obtain ⟨P, hP⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      simp only [mem_filter, mem_univ, true_and] at hP
      have hhs : Function.Injective (hOf s) := hs.comp (Fin.castLE_injective _)
      have h45 : s 4 ≠ s 5 := fun h => absurd (hs h) (by decide)
      rcases classify D hC hB hA hI hH s hhs h45 hg P hP.2 with
        ⟨hAB, hAA, hAB', hBA, hBB, _⟩ | ⟨hx1, hx2⟩
      · have hID : IDp D s c c' := ⟨hAB, hAA, hAB', hBA, hBB⟩
        have := cnt_le_D D hB.1 hN K0 s c c' hnb hAB hAA hAB' hBA hBB
        rw [if_pos hID]
        split_ifs <;> linarith
      · have hX : Xp D s c c' := ⟨fun h => hP.2.1 h.symm, hx1, hx2⟩
        have hAB : ptAt D s c (D.idx 0) ≠ ptAt D s c (D.idx 1) := ptA_ne_ptB D hC hB hA s hg c
        have := cnt_le_X D hB.1 hN K0 s c c' hnb hAB hx1
        rw [if_pos hX]
        split_ifs <;> linarith
  · rw [if_neg hs]
    have : (univ.filter (fun P => Ev D K0 s P c c')) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro P _ hP
      exact hs (inj_of_Ev D hB.1 hP.1)
    rw [this]; simp

end PairBound

/-! ## Part 10: assembling the sums for a fixed master key -/
section Assemble
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

/-- The kernel of `r -> (L_k r)_0`; its size is `2^kappa`. -/
def kerK (k : V × V) : Finset V := univ.filter (fun ρ => (D.L k ρ).1 = 0)

lemma kerSet_eq (s : Fin 6 → V) : kerSet D s = kerK D (kbar s) := rfl

/-- `E[2^kappa] <= 2 + o(1)`, summed form: the sum of the kernel sizes over the pairs `k` with
distinct halves is at most `2 N^2`, and there are `N (N-1)` such pairs. -/
lemma sum_kerK_le (hK : KerProb D) :
    ∑ k : V × V, (if k.1 ≠ k.2 then ((kerK D k).card : ℝ) else 0) ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have h1 : ∀ k : V × V, (if k.1 ≠ k.2 then (kerK D k).card else 0) =
      ∑ ρ : V, if (k.1 ≠ k.2 ∧ (D.L k ρ).1 = 0) then 1 else 0 := by
    intro k
    unfold kerK
    rw [Finset.card_filter]
    by_cases h : k.1 ≠ k.2
    · simp [h]
    · simp [h]
  have h2 : ∑ k : V × V, (if k.1 ≠ k.2 then (kerK D k).card else 0) =
      ∑ ρ : V, (univ.filter (fun k : V × V => k.1 ≠ k.2 ∧ (D.L k ρ).1 = 0)).card := by
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [Finset.card_filter]
  have h3 : ∀ ρ : V, (univ.filter (fun k : V × V => k.1 ≠ k.2 ∧ (D.L k ρ).1 = 0)).card ≤
      Fintype.card V + (if ρ = 0 then Fintype.card V ^ 2 else 0) := by
    intro ρ
    by_cases h : ρ = 0
    · subst h
      simp only [if_true]
      have : (univ.filter (fun k : V × V => k.1 ≠ k.2 ∧ (D.L k 0).1 = 0)).card ≤
          Fintype.card (V × V) := Finset.card_le_univ _
      rw [Fintype.card_prod] at this
      nlinarith
    · simp only [h, if_false, add_zero]
      exact hK ρ h
  have h4 : ∑ k : V × V, (if k.1 ≠ k.2 then (kerK D k).card else 0) ≤ 2 * Fintype.card V ^ 2 := by
    rw [h2]
    calc _ ≤ ∑ ρ : V, (Fintype.card V + (if ρ = 0 then Fintype.card V ^ 2 else 0)) :=
          Finset.sum_le_sum (fun ρ _ => h3 ρ)
      _ = Fintype.card V * Fintype.card V + Fintype.card V ^ 2 := by
          rw [Finset.sum_add_distrib]; simp
      _ = _ := by ring
  have h5 : ((∑ k : V × V, (if k.1 ≠ k.2 then (kerK D k).card else 0) : ℕ) : ℝ) ≤
      ((2 * Fintype.card V ^ 2 : ℕ) : ℝ) := by exact_mod_cast h4
  push_cast at h5
  exact h5

end Assemble

section Assemble2
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

/-- Number of blocks `N` as a real. -/
noncomputable abbrev Nr (V : Type) [Fintype V] : ℝ := Fintype.card V
/-- Number `(N!)^N` of ideal cipher families as a real. -/
noncomputable abbrev Tr (V : Type) [Fintype V] : ℝ := (((Fintype.card V)! ^ Fintype.card V : ℕ) : ℝ)

lemma pair_eq (K0 c c' : V) :
    ∑ P : V → Equiv.Perm V, (if (Good D (sOf D K0 P) ∧ ¬ Bad D K0 (sOf D K0 P) c ∧
        Collide D (sOf D K0 P) P c c') then (1 : ℝ) else 0) =
      ∑ s : Fin 6 → V, (if (Good D s ∧ ¬ Bad D K0 s c) then
        ((univ.filter (fun P => Ev D K0 s P c c')).card : ℝ) else 0) := by
  classical
  rw [sum_P_eq_sum_s D K0 (fun s P => if (Good D s ∧ ¬ Bad D K0 s c ∧ Collide D s P c c')
    then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases hgb : Good D s ∧ ¬ Bad D K0 s c
  · rw [if_pos hgb, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun P _ => ?_)
    by_cases h1 : sOf D K0 P = s
    · have h2 : ∀ t, P K0 (D.idx t) = s t := (sOf_eq_iff D K0 P s).mp h1
      simp [h1, hgb.1, hgb.2, Ev, h2]
    · have : ¬ Ev D K0 s P c c' := fun h => h1 ((sOf_eq_iff D K0 P s).mpr h.1)
      simp [h1, this]
  · rw [if_neg hgb]
    apply Finset.sum_eq_zero
    intro P _
    by_cases h1 : sOf D K0 P = s
    · rw [if_pos h1, if_neg]
      rintro ⟨hg, hb, _⟩
      exact hgb ⟨hg, hb⟩
    · rw [if_neg h1]

end Assemble2

section Assemble3
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

lemma sum_G_le (hK : KerProb D) {b : ℝ} (hb : 0 ≤ b) :
    ∑ s : Fin 6 → V, (if (kbar s).1 ≠ (kbar s).2 then ((kerK D (kbar s)).card : ℝ) * b else 0)
      ≤ Nr V ^ 4 * (2 * Nr V ^ 2 * b) := by
  rw [sum_s (fun (_h : Fin 4 → V) (k : V × V) =>
    if k.1 ≠ k.2 then ((kerK D k).card : ℝ) * b else 0)]
  have h : ∑ k : V × V, (if k.1 ≠ k.2 then ((kerK D k).card : ℝ) * b else 0) ≤
      2 * Nr V ^ 2 * b := by
    have := mul_le_mul_of_nonneg_right (sum_kerK_le D hK) hb
    rw [Finset.sum_mul] at this
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> simp
  calc _ ≤ ∑ _h : Fin 4 → V, 2 * Nr V ^ 2 * b := Finset.sum_le_sum (fun _ _ => h)
    _ = _ := by simp [Fintype.card_fun]

lemma pairSum_le (hC : Char2 V) (hB : BlockConsts D) (hA : UVAffine D) (hI : UVInj D)
    (hH : HashInj D) (hK : KerProb D) (hN : 11 ≤ Fintype.card V) (K0 : V) :
    ∑ c : V, ∑ c' : V, ∑ P : V → Equiv.Perm V,
      (if (Good D (sOf D K0 P) ∧ ¬ Bad D K0 (sOf D K0 P) c ∧ Collide D (sOf D K0 P) P c c')
        then (1 : ℝ) else 0) ≤
    Nr V * (Nr V ^ 6 * (Nr V * bD (Nr V) (Tr V)) +
      bX (Nr V) (Tr V) * (Nr V ^ 4 * (2 * Nr V ^ 2))) := by
  classical
  have hT : (0 : ℝ) ≤ Tr V := Nat.cast_nonneg _
  have hNr : (11 : ℝ) ≤ Nr V := by exact_mod_cast hN
  have hbD := bD_nonneg hNr hT
  have hbX := bX_nonneg hNr hT
  let R : (Fin 6 → V) → V → V → ℝ := fun s c c' => if Function.Injective s then
      ((if IDp D s c c' then bD (Nr V) (Tr V) else 0) + (if Xp D s c c' then bX (Nr V) (Tr V) else 0))
      else 0
  have hR0 : ∀ s c c', 0 ≤ R s c c' := by
    intro s c c'; simp only [R]; split_ifs <;> linarith
  have hper : ∀ s c, ∑ c' : V, R s c c' ≤
      Nr V * bD (Nr V) (Tr V) + (if (kbar s).1 ≠ (kbar s).2 then
        ((kerK D (kbar s)).card : ℝ) * bX (Nr V) (Tr V) else 0) := by
    intro s c
    have hG : 0 ≤ (if (kbar s).1 ≠ (kbar s).2 then
        ((kerK D (kbar s)).card : ℝ) * bX (Nr V) (Tr V) else 0) := by
      split_ifs
      · positivity
      · exact le_refl _
    by_cases hs : Function.Injective s
    · have h45 : (kbar s).1 ≠ (kbar s).2 := fun h => absurd (hs h) (by decide)
      have hhs : Function.Injective (hOf s) := hs.comp (Fin.castLE_injective _)
      simp only [R, if_pos hs, if_pos h45]
      rw [Finset.sum_add_distrib]
      have e1 : ∑ c' : V, (if IDp D s c c' then bD (Nr V) (Tr V) else 0) ≤ Nr V * bD (Nr V) (Tr V) := by
        calc _ ≤ ∑ _c' : V, bD (Nr V) (Tr V) :=
              Finset.sum_le_sum (fun c' _ => by split_ifs <;> linarith)
          _ = _ := by simp
      have e2 : ∑ c' : V, (if Xp D s c c' then bX (Nr V) (Tr V) else 0) ≤
          ((kerK D (kbar s)).card : ℝ) * bX (Nr V) (Tr V) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hbX
        exact_mod_cast partners_le D hC hB hA hH s hhs c
      linarith
    · simp only [R, if_neg hs, Finset.sum_const_zero]
      have : 0 ≤ Nr V * bD (Nr V) (Tr V) := by positivity
      linarith
  have hc : ∀ c : V, ∑ c' : V, ∑ P : V → Equiv.Perm V,
      (if (Good D (sOf D K0 P) ∧ ¬ Bad D K0 (sOf D K0 P) c ∧ Collide D (sOf D K0 P) P c c')
        then (1 : ℝ) else 0) ≤
      Nr V ^ 6 * (Nr V * bD (Nr V) (Tr V)) + bX (Nr V) (Tr V) * (Nr V ^ 4 * (2 * Nr V ^ 2)) := by
    intro c
    calc _ = ∑ c' : V, ∑ s : Fin 6 → V, (if (Good D s ∧ ¬ Bad D K0 s c) then
            ((univ.filter (fun P => Ev D K0 s P c c')).card : ℝ) else 0) :=
          Finset.sum_congr rfl (fun c' _ => pair_eq D K0 c c')
      _ ≤ ∑ c' : V, ∑ s : Fin 6 → V, R s c c' := by
          refine Finset.sum_le_sum (fun c' _ => Finset.sum_le_sum (fun s _ => ?_))
          by_cases h : Good D s ∧ ¬ Bad D K0 s c
          · rw [if_pos h]
            exact pair_bound D hC hB hA hI hH hN K0 s c c' h.1 h.2
          · rw [if_neg h]; exact hR0 s c c'
      _ = ∑ s : Fin 6 → V, ∑ c' : V, R s c c' := Finset.sum_comm
      _ ≤ ∑ s : Fin 6 → V, (Nr V * bD (Nr V) (Tr V) + (if (kbar s).1 ≠ (kbar s).2 then
            ((kerK D (kbar s)).card : ℝ) * bX (Nr V) (Tr V) else 0)) :=
          Finset.sum_le_sum (fun s _ => hper s c)
      _ = Nr V ^ 6 * (Nr V * bD (Nr V) (Tr V)) + ∑ s : Fin 6 → V, (if (kbar s).1 ≠ (kbar s).2 then
            ((kerK D (kbar s)).card : ℝ) * bX (Nr V) (Tr V) else 0) := by
          rw [Finset.sum_add_distrib]; simp [Fintype.card_fun]
      _ ≤ _ := by
          have := sum_G_le D hK hbX
          linarith
  calc _ ≤ ∑ _c : V, (Nr V ^ 6 * (Nr V * bD (Nr V) (Tr V)) +
        bX (Nr V) (Tr V) * (Nr V ^ 4 * (2 * Nr V ^ 2))) := Finset.sum_le_sum (fun c _ => hc c)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Assemble3

section Assemble4
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

lemma gamma_pt (K0 : V) (P : V → Equiv.Perm V) :
    (if Good D (sOf D K0 P) then (gamma D K0 P : ℝ) else 0) ≤
      ∑ c : V, (if Bad D K0 (sOf D K0 P) c then (1 : ℝ) else 0) +
      ∑ c : V, ∑ c' : V, (if (Good D (sOf D K0 P) ∧ ¬ Bad D K0 (sOf D K0 P) c ∧
        Collide D (sOf D K0 P) P c c') then (1 : ℝ) else 0) := by
  classical
  have hnn : ∀ c : V, 0 ≤ ∑ c' : V, (if (Good D (sOf D K0 P) ∧ ¬ Bad D K0 (sOf D K0 P) c ∧
        Collide D (sOf D K0 P) P c c') then (1 : ℝ) else 0) :=
    fun c => Finset.sum_nonneg (fun c' _ => by split_ifs <;> norm_num)
  by_cases hg : Good D (sOf D K0 P)
  · rw [if_pos hg]
    unfold gamma
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun c _ => ?_)
    by_cases hb : Bad D K0 (sOf D K0 P) c
    · rw [if_pos hb]
      split_ifs <;> linarith [hnn c]
    · rw [if_neg hb]
      by_cases hex : ∃ c', Collide D (sOf D K0 P) P c c'
      · rw [if_pos hex]
        obtain ⟨c', hc'⟩ := hex
        have : (1 : ℝ) ≤ ∑ c'' : V, (if (Good D (sOf D K0 P) ∧ ¬ Bad D K0 (sOf D K0 P) c ∧
            Collide D (sOf D K0 P) P c c'') then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = (if (Good D (sOf D K0 P) ∧ ¬ Bad D K0 (sOf D K0 P) c ∧
              Collide D (sOf D K0 P) P c c') then (1 : ℝ) else 0) := by
                rw [if_pos ⟨hg, hb, hc'⟩]
            _ ≤ _ := Finset.single_le_sum (f := fun c'' => (if (Good D (sOf D K0 P) ∧
                ¬ Bad D K0 (sOf D K0 P) c ∧ Collide D (sOf D K0 P) P c c'')
                then (1 : ℝ) else 0)) (fun c'' _ => by split_ifs <;> norm_num) (mem_univ c')
        linarith
      · rw [if_neg hex]; linarith [hnn c]
  · rw [if_neg hg]
    have h1 : 0 ≤ ∑ c : V, (if Bad D K0 (sOf D K0 P) c then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun c _ => by split_ifs <;> norm_num)
    have h2 : 0 ≤ ∑ c : V, ∑ c' : V, (if (Good D (sOf D K0 P) ∧ ¬ Bad D K0 (sOf D K0 P) c ∧
        Collide D (sOf D K0 P) P c c') then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun c _ => hnn c)
    linarith

lemma badSum_le (hinj : Function.Injective D.idx) (hD2 : UVDeg2 D) (hN : 11 ≤ Fintype.card V)
    (K0 : V) :
    ∑ P : V → Equiv.Perm V, ∑ c : V, (if Bad D K0 (sOf D K0 P) c then (1 : ℝ) else 0) ≤
      Nr V * (24 * Nr V ^ 4 * bP (Nr V) (Tr V)) := by
  classical
  have hT : (0 : ℝ) ≤ Tr V := Nat.cast_nonneg _
  have hNr : (11 : ℝ) ≤ Nr V := by exact_mod_cast hN
  have hbP := bP_nonneg hNr hT
  have hpin : ∀ s : Fin 6 → V, ((pinSet D K0 s).card : ℝ) ≤ bP (Nr V) (Tr V) := by
    intro s
    have := real_of_nat_mul_le (q := 6) (by omega) (card_pinSet_le D hinj K0 s)
    unfold bP
    simpa using this
  rw [Finset.sum_comm]
  have hc : ∀ c : V, ∑ P : V → Equiv.Perm V, (if Bad D K0 (sOf D K0 P) c then (1 : ℝ) else 0) ≤
      24 * Nr V ^ 4 * bP (Nr V) (Tr V) := by
    intro c
    rw [sum_P_eq_sum_s D K0 (fun s _ => if Bad D K0 s c then (1 : ℝ) else 0)]
    have e1 : ∀ s : Fin 6 → V, (∑ P : V → Equiv.Perm V,
        (if sOf D K0 P = s then (if Bad D K0 s c then (1 : ℝ) else 0) else 0)) =
        if Bad D K0 s c then ((pinSet D K0 s).card : ℝ) else 0 := by
      intro s
      by_cases hb : Bad D K0 s c
      · simp only [hb, if_true]
        rw [pinSet, Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl (fun P _ => ?_)
        by_cases h : sOf D K0 P = s <;> simp [h]
      · simp [hb]
    simp_rw [e1]
    calc ∑ s : Fin 6 → V, (if Bad D K0 s c then ((pinSet D K0 s).card : ℝ) else 0)
        ≤ ∑ s : Fin 6 → V, (if Bad D K0 s c then bP (Nr V) (Tr V) else 0) := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          split_ifs
          · exact hpin s
          · exact le_refl _
      _ = ((univ.filter (fun s : Fin 6 → V => Bad D K0 s c)).card : ℝ) * bP (Nr V) (Tr V) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (24 * (Nr V) ^ 4) * bP (Nr V) (Tr V) := by
          apply mul_le_mul_of_nonneg_right _ hbP
          have := card_bad_s_le D hD2 K0 c
          exact_mod_cast this
  calc _ ≤ ∑ _c : V, 24 * Nr V ^ 4 * bP (Nr V) (Tr V) := Finset.sum_le_sum (fun c _ => hc c)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Assemble4

/-! ## Part 11: main results -/
section Main
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

/-- The explicit bound: `(1+o(1)) + 2 (1+o(1)) + O(2^-n)` for four distinct points, the case
`B = A', B' = A` and the bad `c`. -/
noncomputable def expBound (N : ℝ) : ℝ :=
  (N / (N - 10)) ^ 10 + 2 * (N / (N - 8)) ^ 8 + 24 * N ^ 5 / (N - 6) ^ 6

lemma bound_algebra {N T : ℝ} (hN : 11 ≤ N) (hT : 0 < T) :
    N * (24 * N ^ 4 * bP N T) + N * (N ^ 6 * (N * bD N T) + bX N T * (N ^ 4 * (2 * N ^ 2)))
      = T * expBound N := by
  have h6 : N - 6 ≠ 0 := by linarith
  have h8 : N - 8 ≠ 0 := by linarith
  have h10 : N - 10 ≠ 0 := by linarith
  have h0 : N ≠ 0 := by linarith
  unfold bP bD bX expBound
  field_simp
  ring

/-- **Proposition 9, `E[Gamma] < 4`, in the explicit form**: over the uniform master key `K0` and the
uniform family of independent permutations, the expectation of `Gamma` on the keys that are not
excluded is at most `(N/(N-10))^10 + 2 (N/(N-8))^8 + 24 N^5/(N-6)^6`. -/
theorem expGamma_le (hC : Char2 V) (hB : BlockConsts D) (hA : UVAffine D) (hI : UVInj D)
    (hH : HashInj D) (hD2 : UVDeg2 D) (hK : KerProb D) (hN : 11 ≤ Fintype.card V) :
    expGamma D ≤ expBound (Fintype.card V : ℝ) := by
  classical
  have hNr : (11 : ℝ) ≤ Nr V := by exact_mod_cast hN
  have hTpos : (0 : ℝ) < Tr V := by
    have : 0 < (Fintype.card V)! ^ Fintype.card V :=
      pow_pos (Nat.factorial_pos _) _
    exact_mod_cast this
  have hNpos : (0 : ℝ) < Nr V := by linarith
  have hperK : ∀ K0 : V, ∑ P : V → Equiv.Perm V,
      (if Good D (sOf D K0 P) then (gamma D K0 P : ℝ) else 0) ≤ Tr V * expBound (Nr V) := by
    intro K0
    calc _ ≤ ∑ P : V → Equiv.Perm V, (∑ c : V, (if Bad D K0 (sOf D K0 P) c then (1 : ℝ) else 0) +
          ∑ c : V, ∑ c' : V, (if (Good D (sOf D K0 P) ∧ ¬ Bad D K0 (sOf D K0 P) c ∧
          Collide D (sOf D K0 P) P c c') then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun P _ => gamma_pt D K0 P)
      _ = (∑ P : V → Equiv.Perm V, ∑ c : V, (if Bad D K0 (sOf D K0 P) c then (1 : ℝ) else 0)) +
          ∑ c : V, ∑ c' : V, ∑ P : V → Equiv.Perm V, (if (Good D (sOf D K0 P) ∧
          ¬ Bad D K0 (sOf D K0 P) c ∧ Collide D (sOf D K0 P) P c c') then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
      _ ≤ Nr V * (24 * Nr V ^ 4 * bP (Nr V) (Tr V)) +
          Nr V * (Nr V ^ 6 * (Nr V * bD (Nr V) (Tr V)) +
            bX (Nr V) (Tr V) * (Nr V ^ 4 * (2 * Nr V ^ 2))) :=
          add_le_add (badSum_le D hB.1 hD2 hN K0) (pairSum_le D hC hB hA hI hH hK hN K0)
      _ = _ := bound_algebra hNr hTpos
  unfold expGamma
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ _K0 : V, Tr V * expBound (Nr V) := by
        refine Finset.sum_le_sum (fun K0 _ => hperK K0)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Main

section Numeric
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

/-- For `N = 2^128` the explicit bound is below `3.1`. -/
lemma expBound_lt : expBound ((2 : ℝ) ^ 128) < 31 / 10 := by
  unfold expBound
  norm_num

/-- **Proposition 9 (part 2), `E[Gamma] < 4` for `n = 128`.** -/
theorem expGamma_lt_four (hC : Char2 V) (hB : BlockConsts D) (hA : UVAffine D) (hI : UVInj D)
    (hH : HashInj D) (hD2 : UVDeg2 D) (hK : KerProb D) (hcard : Fintype.card V = 2 ^ 128) :
    expGamma D < 4 := by
  have hN : 11 ≤ Fintype.card V := by rw [hcard]; norm_num
  have h := expGamma_le D hC hB hA hI hH hD2 hK hN
  have h2 : (Fintype.card V : ℝ) = (2 : ℝ) ^ 128 := by rw [hcard]; push_cast; ring
  rw [h2] at h
  exact lt_of_le_of_lt h (lt_trans expBound_lt (by norm_num))

end Numeric

/-! ## Part 12: the separate steps of the written proof -/
section Steps
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] (D : Data V)

/-- Expectation over the uniform master key `K0` and the uniform family of permutations. -/
noncomputable def expect (f : V → (V → Equiv.Perm V) → ℝ) : ℝ :=
  (∑ K0 : V, ∑ P : V → Equiv.Perm V, f K0 P) / (Nr V * Tr V)

lemma expect_le_of_forall {f : V → (V → Equiv.Perm V) → ℝ} {B : ℝ} (hN : 11 ≤ Fintype.card V)
    (h : ∀ K0, ∑ P : V → Equiv.Perm V, f K0 P ≤ Tr V * B) : expect f ≤ B := by
  have hNr : (11 : ℝ) ≤ Nr V := by exact_mod_cast hN
  have hTpos : (0 : ℝ) < Tr V := by
    have : 0 < (Fintype.card V)! ^ Fintype.card V := pow_pos (Nat.factorial_pos _) _
    exact_mod_cast this
  unfold expect
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ _K0 : V, Tr V * B := Finset.sum_le_sum (fun K0 _ => h K0)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Bad `c` (a point of `c` is one of the points `(K0, i)`, `i <= 6`, fixed by the subkeys):
the expected number is `O(2^-n)`, namely at most `24 N^5/(N-6)^6`. -/
theorem expect_bad_le (hB : BlockConsts D) (hD2 : UVDeg2 D) (hN : 11 ≤ Fintype.card V) :
    expect (fun K0 P => ∑ c : V, (if Bad D K0 (sOf D K0 P) c then (1 : ℝ) else 0)) ≤
      24 * Nr V ^ 5 / (Nr V - 6) ^ 6 := by
  have hNr : (11 : ℝ) ≤ Nr V := by exact_mod_cast hN
  have hTpos : (0 : ℝ) < Tr V := by
    have : 0 < (Fintype.card V)! ^ Fintype.card V := pow_pos (Nat.factorial_pos _) _
    exact_mod_cast this
  refine expect_le_of_forall hN (fun K0 => ?_)
  refine (badSum_le D hB.1 hD2 hN K0).trans (le_of_eq ?_)
  have h6 : Nr V - 6 ≠ 0 := by linarith
  unfold bP
  field_simp

/-- First and second case: the expected number of ordered colliding pairs `(c, c')` with `c` not
bad and the key not excluded is at most `(1+o(1)) + 2(1+o(1))`: four distinct points
(`(N/(N-10))^10`) and `B = A'`, `B' = A` with at most `2^kappa` partners (`2 (N/(N-8))^8`). -/
theorem expect_pairs_le (hC : Char2 V) (hB : BlockConsts D) (hA : UVAffine D) (hI : UVInj D)
    (hH : HashInj D) (hK : KerProb D) (hN : 11 ≤ Fintype.card V) :
    expect (fun K0 P => ∑ c : V, ∑ c' : V, (if (Good D (sOf D K0 P) ∧ ¬ Bad D K0 (sOf D K0 P) c ∧
        Collide D (sOf D K0 P) P c c') then (1 : ℝ) else 0)) ≤
      (Nr V / (Nr V - 10)) ^ 10 + 2 * (Nr V / (Nr V - 8)) ^ 8 := by
  have hNr : (11 : ℝ) ≤ Nr V := by exact_mod_cast hN
  have hTpos : (0 : ℝ) < Tr V := by
    have : 0 < (Fintype.card V)! ^ Fintype.card V := pow_pos (Nat.factorial_pos _) _
    exact_mod_cast this
  refine expect_le_of_forall hN (fun K0 => ?_)
  have h := pairSum_le D hC hB hA hI hH hK hN K0
  have e : ∑ P : V → Equiv.Perm V, ∑ c : V, ∑ c' : V, (if (Good D (sOf D K0 P) ∧
      ¬ Bad D K0 (sOf D K0 P) c ∧ Collide D (sOf D K0 P) P c c') then (1 : ℝ) else 0) =
      ∑ c : V, ∑ c' : V, ∑ P : V → Equiv.Perm V, (if (Good D (sOf D K0 P) ∧
      ¬ Bad D K0 (sOf D K0 P) c ∧ Collide D (sOf D K0 P) P c c') then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
  rw [e]
  refine h.trans (le_of_eq ?_)
  have h8 : Nr V - 8 ≠ 0 := by linarith
  have h10 : Nr V - 10 ≠ 0 := by linarith
  have h0 : Nr V ≠ 0 := by linarith
  unfold bD bX
  field_simp

/-- `E[2^kappa] <= 2 + o(1)`: the expected size of the kernel of `r -> (L_kbar r)_0` is at most
`2 N^6/(N-6)^6`. -/
theorem expect_ker_le (hB : BlockConsts D) (hK : KerProb D) (hN : 11 ≤ Fintype.card V) :
    expect (fun K0 P => ((kerK D (kbar (sOf D K0 P))).card : ℝ)) ≤
      2 * Nr V ^ 6 / (Nr V - 6) ^ 6 := by
  classical
  have hNr : (11 : ℝ) ≤ Nr V := by exact_mod_cast hN
  have hTpos : (0 : ℝ) < Tr V := by
    have : 0 < (Fintype.card V)! ^ Fintype.card V := pow_pos (Nat.factorial_pos _) _
    exact_mod_cast this
  have hT : (0 : ℝ) ≤ Tr V := hTpos.le
  have hbP := bP_nonneg hNr hT
  have hpin : ∀ K0 : V, ∀ s : Fin 6 → V, ((pinSet D K0 s).card : ℝ) ≤ bP (Nr V) (Tr V) := by
    intro K0 s
    have := real_of_nat_mul_le (q := 6) (by omega) (card_pinSet_le D hB.1 K0 s)
    unfold bP
    simpa using this
  refine expect_le_of_forall hN (fun K0 => ?_)
  have hdist : ∀ P : V → Equiv.Perm V, (kbar (sOf D K0 P)).1 ≠ (kbar (sOf D K0 P)).2 := by
    intro P h
    have h' : P K0 (D.idx 4) = P K0 (D.idx 5) := h
    have := hB.1 ((P K0).injective h')
    exact absurd this (by decide)
  have h1 : ∀ P : V → Equiv.Perm V, ((kerK D (kbar (sOf D K0 P))).card : ℝ) =
      (if (kbar (sOf D K0 P)).1 ≠ (kbar (sOf D K0 P)).2 then
        ((kerK D (kbar (sOf D K0 P))).card : ℝ) else 0) := fun P => by rw [if_pos (hdist P)]
  rw [Finset.sum_congr rfl (fun P _ => h1 P)]
  rw [sum_P_eq_sum_s D K0 (fun s _ => if (kbar s).1 ≠ (kbar s).2 then
    ((kerK D (kbar s)).card : ℝ) else 0)]
  have e1 : ∀ s : Fin 6 → V, (∑ P : V → Equiv.Perm V, (if sOf D K0 P = s then
      (if (kbar s).1 ≠ (kbar s).2 then ((kerK D (kbar s)).card : ℝ) else 0) else 0)) =
      (if (kbar s).1 ≠ (kbar s).2 then ((kerK D (kbar s)).card : ℝ) else 0) *
        ((pinSet D K0 s).card : ℝ) := by
    intro s
    rw [pinSet, Finset.card_filter]; push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    by_cases h : sOf D K0 P = s <;> simp [h]
  simp_rw [e1]
  calc ∑ s : Fin 6 → V, (if (kbar s).1 ≠ (kbar s).2 then ((kerK D (kbar s)).card : ℝ) else 0) *
        ((pinSet D K0 s).card : ℝ)
      ≤ ∑ s : Fin 6 → V, (if (kbar s).1 ≠ (kbar s).2 then ((kerK D (kbar s)).card : ℝ) * bP (Nr V) (Tr V)
          else 0) := by
        refine Finset.sum_le_sum (fun s _ => ?_)
        split_ifs
        · exact mul_le_mul_of_nonneg_left (hpin K0 s) (Nat.cast_nonneg _)
        · simp
    _ ≤ Nr V ^ 4 * (2 * Nr V ^ 2 * bP (Nr V) (Tr V)) := sum_G_le D hK hbP
    _ = Tr V * (2 * Nr V ^ 6 / (Nr V - 6) ^ 6) := by
        have h6 : Nr V - 6 ≠ 0 := by linarith
        unfold bP
        field_simp

/-- The excluded keys `L_kbar(3) = (0,3)` have probability at most `4 N^4/(N-6)^6`
(`< 2^(2-2n)` up to `1 + o(1)`). -/
theorem expect_excluded_le (hB : BlockConsts D) (hX : ExcludedKeys D) (hN : 11 ≤ Fintype.card V) :
    expect (fun K0 P => if Good D (sOf D K0 P) then (0 : ℝ) else 1) ≤
      4 * Nr V ^ 4 / (Nr V - 6) ^ 6 := by
  classical
  have hNr : (11 : ℝ) ≤ Nr V := by exact_mod_cast hN
  have hTpos : (0 : ℝ) < Tr V := by
    have : 0 < (Fintype.card V)! ^ Fintype.card V := pow_pos (Nat.factorial_pos _) _
    exact_mod_cast this
  have hT : (0 : ℝ) ≤ Tr V := hTpos.le
  have hbP := bP_nonneg hNr hT
  have hpin : ∀ K0 : V, ∀ s : Fin 6 → V, ((pinSet D K0 s).card : ℝ) ≤ bP (Nr V) (Tr V) := by
    intro K0 s
    have := real_of_nat_mul_le (q := 6) (by omega) (card_pinSet_le D hB.1 K0 s)
    unfold bP
    simpa using this
  refine expect_le_of_forall hN (fun K0 => ?_)
  rw [sum_P_eq_sum_s D K0 (fun s _ => if Good D s then (0 : ℝ) else 1)]
  have e1 : ∀ s : Fin 6 → V, (∑ P : V → Equiv.Perm V, (if sOf D K0 P = s then
      (if Good D s then (0 : ℝ) else 1) else 0)) =
      (if Good D s then (0 : ℝ) else 1) * ((pinSet D K0 s).card : ℝ) := by
    intro s
    rw [pinSet, Finset.card_filter]; push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    by_cases h : sOf D K0 P = s <;> simp [h]
  simp_rw [e1]
  have hcard : ((univ.filter (fun s : Fin 6 → V => ¬ Good D s)).card : ℝ) ≤ Nr V ^ 4 * 4 := by
    have := card_s_le (fun (_h : Fin 4 → V) (k : V × V) => D.L k (D.idx 2) = (0, D.idx 2)) 4
      (fun _ => hX)
    have h2 : (univ.filter (fun s : Fin 6 → V => ¬ Good D s)) =
        univ.filter (fun s : Fin 6 → V => D.L (kbar s) (D.idx 2) = (0, D.idx 2)) := by
      ext s; simp [Good]
    rw [h2]
    exact_mod_cast this
  calc ∑ s : Fin 6 → V, (if Good D s then (0 : ℝ) else 1) * ((pinSet D K0 s).card : ℝ)
      ≤ ∑ s : Fin 6 → V, (if Good D s then 0 else bP (Nr V) (Tr V)) := by
        refine Finset.sum_le_sum (fun s _ => ?_)
        split_ifs
        · simp
        · simpa using hpin K0 s
    _ = ((univ.filter (fun s : Fin 6 → V => ¬ Good D s)).card : ℝ) * bP (Nr V) (Tr V) := by
        rw [Finset.card_filter]; push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        split_ifs <;> simp
    _ ≤ Nr V ^ 4 * 4 * bP (Nr V) (Tr V) := mul_le_mul_of_nonneg_right hcard hbP
    _ = Tr V * (4 * Nr V ^ 4 / (Nr V - 6) ^ 6) := by
        unfold bP; ring

end Steps

/-! ## Part 13: non-vacuity -/
section Toy

/-- Toy block space `F_2^4` (16 blocks). -/
abbrev V₀ : Type := Fin 4 → ZMod 2

/-- Six distinct block constants with `3 = 1 xor 2`. -/
def toyIdx : Fin 6 → V₀ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 1]]

/-- A toy instance: `(u,v)(r) = (k_0 + r, k_1 + r)` is affine, injective, and takes each value for
one `k`; its linear part is `x -> (x, x)`; the hash of `c` is given by `rj`. -/
def toyData (rj : (Fin 4 → V₀) → V₀ → V₀ × V₀) : Data V₀ where
  idx := toyIdx
  uv := fun k r => (k.1 + r, k.2 + r)
  L := fun _ => AddMonoidHom.prod (AddMonoidHom.id V₀) (AddMonoidHom.id V₀)
  rj := rj

lemma toy_char2 : Char2 V₀ := by unfold Char2; decide

lemma toyIdx_inj : Function.Injective toyIdx := by unfold toyIdx; decide

lemma toyIdx_three : toyIdx 2 = toyIdx 0 + toyIdx 1 := by unfold toyIdx; decide

lemma toy_blockConsts (rj) : BlockConsts (toyData rj) := ⟨toyIdx_inj, toyIdx_three⟩

lemma toy_affine (rj) : UVAffine (toyData rj) := by
  intro k r s
  simp only [toyData, AddMonoidHom.prod_apply, AddMonoidHom.id_apply, Prod.mk_add_mk]
  have h1 := toy_char2 (k.1)
  have h2 := toy_char2 (k.2)
  congr 1
  · calc k.1 + r + (k.1 + s) = (k.1 + k.1) + (r + s) := by abel
      _ = r + s := by rw [h1, zero_add]
  · calc k.2 + r + (k.2 + s) = (k.2 + k.2) + (r + s) := by abel
      _ = r + s := by rw [h2, zero_add]

lemma toy_uvInj (rj) : UVInj (toyData rj) := by
  intro k _ r s h
  simp only [toyData, Prod.mk.injEq] at h
  exact add_left_cancel h.1

lemma toy_deg2 (rj) : UVDeg2 (toyData rj) := by
  intro r t
  refine le_trans ?_ (by norm_num : 1 ≤ 2)
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' : (a.1 + r, a.2 + r) = t := (Finset.mem_filter.mp ha).2
  have hb' : (b.1 + r, b.2 + r) = t := (Finset.mem_filter.mp hb).2
  have hh := ha'.trans hb'.symm
  have h1 : a.1 = b.1 := add_right_cancel (congrArg Prod.fst hh)
  have h2 : a.2 = b.2 := add_right_cancel (congrArg Prod.snd hh)
  exact Prod.ext h1 h2

lemma toy_ker (rj) : KerProb (toyData rj) := by
  intro r hr
  have : (univ.filter (fun k : V₀ × V₀ => k.1 ≠ k.2 ∧ ((toyData rj).L k r).1 = 0)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro k _ h
    exact hr (by simpa [toyData] using h.2)
  rw [this]; simp

lemma toy_excluded (rj) : ExcludedKeys (toyData rj) := by
  have : (univ.filter (fun k : V₀ × V₀ => (toyData rj).L k ((toyData rj).idx 2) =
      (0, (toyData rj).idx 2))) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro k _ h
    have := congrArg Prod.fst h
    revert this
    simp only [toyData, toyIdx, AddMonoidHom.prod_apply, AddMonoidHom.id_apply]
    decide +revert
  unfold ExcludedKeys
  rw [this]; simp

lemma toy_card : Fintype.card V₀ = 16 := by simp [V₀]

/-- The toy hash `c -> (c, c)` is injective. -/
def toyRj : (Fin 4 → V₀) → V₀ → V₀ × V₀ := fun _ c => (c, c)

lemma toy_hashInj : HashInj (toyData toyRj) := by
  intro h _ c c' hcc
  exact congrArg Prod.fst hcc

/-- Non-vacuity of `expGamma_le`: all hypotheses hold simultaneously on the toy instance, and the
theorem applies there. -/
theorem expGamma_le_content :
    (Char2 V₀ ∧ BlockConsts (toyData toyRj) ∧ UVAffine (toyData toyRj) ∧ UVInj (toyData toyRj) ∧
      HashInj (toyData toyRj) ∧ UVDeg2 (toyData toyRj) ∧ KerProb (toyData toyRj) ∧
      ExcludedKeys (toyData toyRj)) ∧
    expGamma (toyData toyRj) ≤ expBound (16 : ℝ) := by
  refine ⟨⟨toy_char2, toy_blockConsts _, toy_affine _, toy_uvInj _, toy_hashInj, toy_deg2 _,
    toy_ker _, toy_excluded _⟩, ?_⟩
  have := expGamma_le (toyData toyRj) toy_char2 (toy_blockConsts _) (toy_affine _) (toy_uvInj _)
    toy_hashInj (toy_deg2 _) (toy_ker _) (by rw [toy_card]; norm_num)
  rw [toy_card] at this
  simpa using this

end Toy

section ToyFail

/-- The toy instance with a constant hash (not injective). -/
def toyConst : Data V₀ := toyData (fun _ _ => (0, 0))

lemma toyConst_good (s : Fin 6 → V₀) : Good toyConst s := by
  intro h
  have := congrArg Prod.fst h
  revert this
  simp only [toyConst, toyData, toyIdx, AddMonoidHom.prod_apply, AddMonoidHom.id_apply]
  decide +revert

lemma toyConst_gamma (K0 : V₀) (P : V₀ → Equiv.Perm V₀) : gamma toyConst K0 P = 16 := by
  unfold gamma
  have : (univ.filter (fun c : V₀ => ∃ c', Collide toyConst (sOf toyConst K0 P) P c c')) = univ := by
    apply Finset.filter_true_of_mem
    intro c _
    refine ⟨c + toyIdx 0, ?_, ?_, ?_⟩
    · intro h
      have : toyIdx 0 = 0 := by
        have h' : c + 0 = c + toyIdx 0 := by rw [add_zero]; exact h
        exact (add_left_cancel h').symm
      revert this; unfold toyIdx; decide
    · simp [ksAt, ptAt, uvAt, toyConst, toyData]
    · simp [ksAt, ptAt, uvAt, toyConst, toyData]
  rw [this, Finset.card_univ, toy_card]

/-- Non-vacuity, second part: without the hypothesis `HashInj` (all others hold), the expectation of
`Gamma` is `16`, so the conclusion `E[Gamma] < 4` fails. -/
theorem expGamma_fails_without_hashInj :
    (Char2 V₀ ∧ BlockConsts toyConst ∧ UVAffine toyConst ∧ UVInj toyConst ∧ UVDeg2 toyConst ∧
      KerProb toyConst ∧ ExcludedKeys toyConst) ∧ ¬ HashInj toyConst ∧
    expGamma toyConst = 16 := by
  refine ⟨⟨toy_char2, toy_blockConsts _, toy_affine _, toy_uvInj _, toy_deg2 _, toy_ker _,
    toy_excluded _⟩, ?_, ?_⟩
  · intro h
    have hinj : Function.Injective (fun i : Fin 4 => toyIdx (Fin.castLE (by omega) i)) :=
      toyIdx_inj.comp (Fin.castLE_injective _)
    have h0 := h _ hinj (a₁ := 0) (a₂ := toyIdx 0) rfl
    revert h0; unfold toyIdx; decide
  · unfold expGamma
    have h : ∀ K0 : V₀, ∀ P : V₀ → Equiv.Perm V₀,
        (if Good toyConst (sOf toyConst K0 P) then (gamma toyConst K0 P : ℝ) else 0) = 16 := by
      intro K0 P
      rw [if_pos (toyConst_good _), toyConst_gamma]; norm_num
    simp only [h]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, toy_card]
    have hT : (0 : ℝ) < Tr V₀ := by
      have : 0 < (Fintype.card V₀)! ^ Fintype.card V₀ := pow_pos (Nat.factorial_pos _) _
      exact_mod_cast this
    have hc : Fintype.card (V₀ → Equiv.Perm V₀) = (16)! ^ 16 := by
      rw [Fintype.card_fun, Fintype.card_perm, toy_card]
    simp only [nsmul_eq_mul, toy_card, hc]
    have hpos : (0 : ℝ) < (((16)! ^ 16 : ℕ) : ℝ) := by positivity
    field_simp

end ToyFail

end HctrD2

#print axioms HctrD2.expGamma_le
#print axioms HctrD2.expGamma_lt_four
#print axioms HctrD2.expect_bad_le
#print axioms HctrD2.expect_pairs_le
#print axioms HctrD2.expect_ker_le
#print axioms HctrD2.expect_excluded_le
#print axioms HctrD2.expGamma_le_content
#print axioms HctrD2.expGamma_fails_without_hashInj
