import Mathlib

/-!
Cancellation of the cycle covers with several cycles in characteristic two.

Let `V` be a finite linearly ordered set with a special element `s`, `Lb` a finite set of labels and
`f u v Z` a weight of the arc `u → v` carrying the label set `Z`.  A labelled cover is a fixed point
free permutation `σ` of `V` together with a surjection `g : Lb → V`; its weight is
`∏ u, f u (σ u) (g⁻¹ u)`.  If `f u v Z = f v u Z` for `u, v ≠ s` and the ring has characteristic two,
the labelled covers whose permutation is not a single cycle contribute zero in total, because
reversing the first cycle that avoids `s` is a weight preserving involution without fixed points.
-/

open Finset Equiv Equiv.Perm
open scoped Classical

namespace U01C2

variable {R : Type*} [CommRing R] {V : Type*} [Fintype V] [LinearOrder V]
  {Lb : Type*} [Fintype Lb]

/-- Weight of a labelled cover. -/
def covWeight (f : V → V → Finset Lb → R) (σ : Perm V) (g : Lb → V) : R :=
  ∏ u, f u (σ u) (univ.filter fun l => g l = u)

/-- The permutation is a single cycle through `s`. -/
def IsHam (s : V) (σ : Perm V) : Prop := ∀ u, SameCycle σ s u

/-- Sum over labelled covers of the complete bidirected graph. -/
noncomputable def lam (f : V → V → Finset Lb → R) : R :=
  ∑ σ : Perm V, ∑ g : Lb → V,
    if (∀ u, σ u ≠ u) ∧ Function.Surjective g then covWeight f σ g else 0

/-- Sum over labelled covers consisting of a single cycle. -/
noncomputable def lamHam (f : V → V → Finset Lb → R) (s : V) : R :=
  ∑ σ : Perm V, ∑ g : Lb → V,
    if (∀ u, σ u ≠ u) ∧ IsHam s σ ∧ Function.Surjective g then covWeight f σ g else 0

/-- The permutation that inverts `σ` on a `σ`-stable set `K`. -/
noncomputable def revOn (σ : Perm V) (K : V → Prop) (hK : ∀ u, K (σ u) ↔ K u) : Perm V where
  toFun u := if K u then σ⁻¹ u else σ u
  invFun u := if K u then σ u else σ⁻¹ u
  left_inv u := by
    dsimp only
    by_cases h : K u
    · have h1 : K (σ⁻¹ u) := by rw [← hK]; simpa using h
      rw [if_pos h, if_pos h1]; simp
    · have h1 : ¬ K (σ u) := by rw [hK]; exact h
      rw [if_neg h, if_neg h1]; simp
  right_inv u := by
    dsimp only
    by_cases h : K u
    · have h1 : K (σ u) := by rw [hK]; exact h
      rw [if_pos h, if_pos h1]; simp
    · have h1 : ¬ K (σ⁻¹ u) := by
        intro h2; apply h
        have := (hK (σ⁻¹ u)).2 h2
        simpa using this
      rw [if_neg h, if_neg h1]; simp

theorem sameCycle_agree {σ τ : Perm V} (x : V) (h : ∀ u, SameCycle τ x u → σ u = τ u) (y : V) :
    SameCycle σ x y ↔ SameCycle τ x y := by
  have key : ∀ k : ℕ, (σ ^ k) x = (τ ^ k) x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact h _ ⟨(k : ℤ), by simp⟩
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    exact ⟨(k : ℤ), by simpa [key k] using hk⟩
  · intro ht
    obtain ⟨k, hk⟩ := ht.exists_nat_pow_eq
    exact ⟨(k : ℤ), by simpa [← key k] using hk⟩

/-- Vertices outside the cycle of `s`. -/
def outside (s : V) (σ : Perm V) : Finset V := univ.filter fun u => ¬ SameCycle σ s u

/-- The least vertex outside the cycle of `s`. -/
noncomputable def vOf (s : V) (σ : Perm V) : V :=
  if h : (outside s σ).Nonempty then (outside s σ).min' h else s

theorem vOf_mem {s : V} {σ : Perm V} (h : ¬ IsHam s σ) : ¬ SameCycle σ s (vOf s σ) := by
  have hn : (outside s σ).Nonempty := by
    unfold IsHam at h; push_neg at h
    obtain ⟨u, hu⟩ := h
    exact ⟨u, by simp [outside, hu]⟩
  rw [vOf, dif_pos hn]
  have := (outside s σ).min'_mem hn
  simpa [outside] using this

/-- Cycle of the least vertex outside the cycle of `s`. -/
def Kset (s : V) (σ : Perm V) (u : V) : Prop := SameCycle σ (vOf s σ) u

theorem Kset_closed (s : V) (σ : Perm V) (u : V) : Kset s σ (σ u) ↔ Kset s σ u :=
  sameCycle_apply_right

/-- Reverse the cycle of the least vertex outside the cycle of `s`. -/
noncomputable def rev (s : V) (σ : Perm V) : Perm V :=
  revOn σ (Kset s σ) (Kset_closed s σ)

theorem rev_apply_of (s : V) (σ : Perm V) {u : V} (h : Kset s σ u) : rev s σ u = σ⁻¹ u := by
  simp [rev, revOn, h]

theorem rev_apply_not (s : V) (σ : Perm V) {u : V} (h : ¬ Kset s σ u) : rev s σ u = σ u := by
  simp [rev, revOn, h]

theorem not_K_s {s : V} {σ : Perm V} (h : ¬ IsHam s σ) : ¬ Kset s σ s := by
  intro hk
  exact vOf_mem h hk.symm

/-- The cycle of `s` is unchanged by the reversal. -/
theorem rev_sameCycle_s {s : V} {σ : Perm V} (h : ¬ IsHam s σ) (y : V) :
    SameCycle (rev s σ) s y ↔ SameCycle σ s y := by
  apply sameCycle_agree
  intro u hu
  apply rev_apply_not
  intro hk
  exact vOf_mem h (hu.trans hk.symm)

/-- The cycle that is reversed is unchanged by the reversal. -/
theorem rev_vOf {s : V} {σ : Perm V} (h : ¬ IsHam s σ) : vOf s (rev s σ) = vOf s σ := by
  have hout : outside s (rev s σ) = outside s σ := by
    ext u; simp only [outside, mem_filter, mem_univ, true_and]
    rw [rev_sameCycle_s h]
  unfold vOf
  rw [hout]

theorem rev_K {s : V} {σ : Perm V} (h : ¬ IsHam s σ) (u : V) :
    Kset s (rev s σ) u ↔ Kset s σ u := by
  unfold Kset
  rw [rev_vOf h]
  have : SameCycle (rev s σ) (vOf s σ) u ↔ SameCycle σ⁻¹ (vOf s σ) u := by
    apply sameCycle_agree
    intro w hw
    apply rev_apply_of
    exact sameCycle_inv.1 hw
  rw [this, sameCycle_inv]

theorem rev_not_ham {s : V} {σ : Perm V} (h : ¬ IsHam s σ) : ¬ IsHam s (rev s σ) := by
  intro h1; apply h; intro u; exact (rev_sameCycle_s h u).1 (h1 u)

theorem rev_rev {s : V} {σ : Perm V} (h : ¬ IsHam s σ) : rev s (rev s σ) = σ := by
  ext u
  by_cases hk : Kset s σ u
  · have hk' : Kset s (rev s σ) u := (rev_K h u).2 hk
    rw [rev_apply_of _ _ hk']
    have e : rev s σ (σ u) = u := by
      rw [rev_apply_of _ _ ((Kset_closed s σ u).2 hk)]; simp
    rw [Perm.inv_eq_iff_eq]
    exact e.symm
  · have hk' : ¬ Kset s (rev s σ) u := fun h' => hk ((rev_K h u).1 h')
    rw [rev_apply_not _ _ hk', rev_apply_not _ _ hk]

theorem Kset_inv (s : V) (σ : Perm V) (u : V) : Kset s σ (σ⁻¹ u) ↔ Kset s σ u := by
  have := Kset_closed s σ (σ⁻¹ u)
  simpa using this.symm

/-- The labelling after reversing the cycle: labels on reversed arcs move to the new tails. -/
noncomputable def gRev (s : V) (σ : Perm V) (g : Lb → V) : Lb → V :=
  fun l => if Kset s σ (g l) then σ (g l) else g l

theorem gRev_def (s : V) (σ : Perm V) (g : Lb → V) (l : Lb) :
    gRev s σ g l = if Kset s σ (g l) then σ (g l) else g l := rfl

theorem gRev_surj {s : V} {σ : Perm V} {g : Lb → V} (hg : Function.Surjective g) :
    Function.Surjective (gRev s σ g) := by
  intro y
  by_cases hk : Kset s σ y
  · obtain ⟨l, hl⟩ := hg (σ⁻¹ y)
    have hk1 : Kset s σ (σ⁻¹ y) := (Kset_inv s σ y).2 hk
    refine ⟨l, ?_⟩
    simp only [gRev, hl, if_pos hk1]
    simp
  · obtain ⟨l, hl⟩ := hg y
    refine ⟨l, ?_⟩
    simp only [gRev, hl, if_neg hk]

theorem gRev_gRev {s : V} {σ : Perm V} (h : ¬ IsHam s σ) (g : Lb → V) :
    gRev s (rev s σ) (gRev s σ g) = g := by
  funext l
  by_cases hk : Kset s σ (g l)
  · have h1 : Kset s σ (σ (g l)) := (Kset_closed s σ _).2 hk
    have h2 : Kset s (rev s σ) (σ (g l)) := (rev_K h _).2 h1
    simp only [gRev, if_pos hk, if_pos h2]
    rw [rev_apply_of _ _ h1]; simp
  · have h2 : ¬ Kset s (rev s σ) (g l) := fun h' => hk ((rev_K h _).1 h')
    simp only [gRev, if_neg hk, if_neg h2]

theorem gRev_ne {s : V} {σ : Perm V} (hσ : ∀ u, σ u ≠ u) {g : Lb → V}
    (hg : Function.Surjective g) : gRev s σ g ≠ g := by
  intro h
  obtain ⟨l, hl⟩ := hg (vOf s σ)
  have := congrFun h l
  have hk : Kset s σ (vOf s σ) := SameCycle.refl _ _
  simp only [gRev, hl] at this
  rw [if_pos hk] at this
  exact hσ _ this

theorem fiber_not {s : V} {σ : Perm V} (g : Lb → V) {u : V} (hu : ¬ Kset s σ u) :
    (univ.filter fun l => gRev s σ g l = u) = univ.filter fun l => g l = u := by
  ext l
  simp only [mem_filter, mem_univ, true_and]
  rw [gRev_def]
  by_cases hk : Kset s σ (g l)
  · rw [if_pos hk]
    constructor
    · intro h; exfalso; apply hu; rw [← h]; exact (Kset_closed s σ _).2 hk
    · intro h; exfalso; apply hu; rw [← h]; exact hk
  · rw [if_neg hk]

theorem fiber_in {s : V} {σ : Perm V} (g : Lb → V) {u : V} (hu : Kset s σ u) :
    (univ.filter fun l => gRev s σ g l = u) = univ.filter fun l => g l = σ⁻¹ u := by
  ext l
  simp only [mem_filter, mem_univ, true_and]
  rw [gRev_def]
  by_cases hk : Kset s σ (g l)
  · rw [if_pos hk]
    rw [Perm.eq_inv_iff_eq]
  · rw [if_neg hk]
    constructor
    · intro h; exfalso; apply hk; rw [h]; exact hu
    · intro h; exfalso; apply hk; rw [h]; exact (Kset_inv s σ u).2 hu

theorem weight_rev {f : V → V → Finset Lb → R} {s : V}
    (hm : ∀ u v, u ≠ s → v ≠ s → ∀ Z, f u v Z = f v u Z)
    {σ : Perm V} (h : ¬ IsHam s σ) (g : Lb → V) :
    covWeight f (rev s σ) (gRev s σ g) = covWeight f σ g := by
  unfold covWeight
  rw [← Finset.prod_filter_mul_prod_filter_not univ (Kset s σ),
    ← Finset.prod_filter_mul_prod_filter_not univ (Kset s σ)
      (f := fun u => f u (σ u) (univ.filter fun l => g l = u))]
  congr 1
  · -- reversed cycle
    refine Finset.prod_nbij' (fun u => σ⁻¹ u) (fun u => σ u) ?_ ?_ ?_ ?_ ?_
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact (Kset_inv s σ u).2 hu
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact (Kset_closed s σ u).2 hu
    · intro u _; simp
    · intro u _; simp
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      rw [rev_apply_of _ _ hu, fiber_in g hu]
      have h1 : σ⁻¹ u ≠ s := fun e => not_K_s h (e ▸ (Kset_inv s σ u).2 hu)
      have h2 : u ≠ s := fun e => not_K_s h (e ▸ hu)
      have := hm u (σ⁻¹ u) h2 h1 (univ.filter fun l => g l = σ⁻¹ u)
      rw [this]
      simp
  · refine Finset.prod_congr rfl ?_
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    rw [rev_apply_not _ _ hu, fiber_not g hu]

theorem cond_rev {s : V} {σ : Perm V} {g : Lb → V}
    (hx : (∀ u, σ u ≠ u) ∧ ¬ IsHam s σ ∧ Function.Surjective g) :
    (∀ u, rev s σ u ≠ u) ∧ ¬ IsHam s (rev s σ) ∧ Function.Surjective (gRev s σ g) := by
  refine ⟨?_, rev_not_ham hx.2.1, gRev_surj hx.2.2⟩
  intro u
  by_cases hk : Kset s σ u
  · rw [rev_apply_of _ _ hk]
    intro e
    have := congrArg σ e
    simp at this
    exact hx.1 u this.symm
  · rw [rev_apply_not _ _ hk]; exact hx.1 u

/-- Cancellation (characteristic two): only single cycles survive. -/
theorem lam_eq_lamHam [CharP R 2] (f : V → V → Finset Lb → R) (s : V)
    (hm : ∀ u v, u ≠ s → v ≠ s → ∀ Z, f u v Z = f v u Z) : lam f = lamHam f s := by
  let C : Perm V × (Lb → V) → Prop := fun x =>
    (∀ u, x.1 u ≠ u) ∧ ¬ IsHam s x.1 ∧ Function.Surjective x.2
  let w : Perm V × (Lb → V) → R := fun x => if C x then covWeight f x.1 x.2 else 0
  let i : Perm V × (Lb → V) → Perm V × (Lb → V) := fun x =>
    if C x then (rev s x.1, gRev s x.1 x.2) else x
  have hbad : ∑ x : Perm V × (Lb → V), w x = 0 := by
    apply Finset.sum_ninvolution i
    · intro x
      by_cases hx : C x
      · have hx' : C (rev s x.1, gRev s x.1 x.2) := cond_rev hx
        have hi : i x = (rev s x.1, gRev s x.1 x.2) := if_pos hx
        rw [hi]
        simp only [w, if_pos hx, if_pos hx']
        rw [weight_rev hm hx.2.1, ← two_mul, show (2 : R) = 0 from CharP.cast_eq_zero R 2,
          zero_mul]
      · have hi : i x = x := if_neg hx
        rw [hi]; simp [w, hx]
    · intro x hx
      have hC : C x := by
        by_contra hn; apply hx; simp [w, hn]
      have hi : i x = (rev s x.1, gRev s x.1 x.2) := if_pos hC
      rw [hi]
      intro e
      exact gRev_ne hC.1 hC.2.2 (congrArg Prod.snd e)
    · intro x; exact mem_univ _
    · intro x
      by_cases hx : C x
      · have hx' : C (rev s x.1, gRev s x.1 x.2) := cond_rev hx
        have hi : i x = (rev s x.1, gRev s x.1 x.2) := if_pos hx
        have hi2 : i (i x) = (rev s (rev s x.1), gRev s (rev s x.1) (gRev s x.1 x.2)) := by
          rw [hi]; exact if_pos hx'
        rw [hi2]
        ext1
        · exact rev_rev hx.2.1
        · exact gRev_gRev hx.2.1 x.2
      · have hi : i x = x := if_neg hx
        rw [hi, hi]
  have hsplit : lam f = lamHam f s + ∑ x : Perm V × (Lb → V), w x := by
    rw [Fintype.sum_prod_type]
    unfold lam lamHam
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [w, C]
    by_cases h1 : ∀ u, σ u ≠ u <;> by_cases h2 : IsHam s σ <;>
      by_cases h3 : Function.Surjective g <;> simp [h1, h2, h3]
  rw [hsplit, hbad, add_zero]

end U01C2
