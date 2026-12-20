import Mathlib
import U01LA_Cancel

/-!
Degree bounds for the labelled cycle sum with real coefficients.

For a vertex set `S` the sum `lam (fy S)` is a polynomial in `Y` whose coefficients are polynomials
in the edge variables.  A nonzero labelled cover has fibres that are either sets of plain labels or
a single extra label, and this forces the total degree in the edge variables to be at most `n` and
the degree in `Y` to be at most `n` times the largest edge length.
-/

open Finset
open scoped Classical

namespace U01LA

variable {n : ℕ} [NeZero n]

/-- Every coefficient of a polynomial in `Y` has total degree at most `d` in the edge variables. -/
def XDeg (d : ℕ) (P : Rg n) : Prop := ∀ j, (P.coeff j).totalDegree ≤ d

theorem XDeg.mono {d d' : ℕ} {P : Rg n} (h : XDeg d P) (hd : d ≤ d') : XDeg d' P :=
  fun j => (h j).trans hd

theorem xdeg_zero (d : ℕ) : XDeg d (0 : Rg n) := fun j => by simp

theorem xdeg_add {d : ℕ} {P Q : Rg n} (hP : XDeg d P) (hQ : XDeg d Q) : XDeg d (P + Q) := fun j => by
  rw [Polynomial.coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hP j) (hQ j))

theorem xdeg_sum {ι : Type*} (s : Finset ι) (f : ι → Rg n) {d : ℕ} (h : ∀ i ∈ s, XDeg d (f i)) :
    XDeg d (∑ i ∈ s, f i) := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi j)

theorem xdeg_mul {d e : ℕ} {P Q : Rg n} (hP : XDeg d P) (hQ : XDeg e Q) : XDeg (d + e) (P * Q) := by
  intro j
  rw [Polynomial.coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hP _) (hQ _))

theorem xdeg_prod {ι : Type*} (s : Finset ι) (f : ι → Rg n) (d : ι → ℕ)
    (h : ∀ i ∈ s, XDeg (d i) (f i)) : XDeg (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact xdeg_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem xdeg_X_pow (k : ℕ) : XDeg 0 (Polynomial.X ^ k : Rg n) := by
  intro j
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem xdeg_C_X (i : Idx n) : XDeg 1 (Polynomial.C (MvPolynomial.X i : MvPolynomial (Idx n) (ZMod 2))) := by
  intro j
  rw [Polynomial.coeff_C]
  split_ifs
  · exact (MvPolynomial.totalDegree_X i).le
  · simp

theorem xdeg_ew (ℓ : Fin n → Fin n → ℕ) (s u v : Fin n) : XDeg 1 (ew ℓ s u v) := by
  have := xdeg_mul (xdeg_X_pow (n := n) (ℓ u v)) (xdeg_C_X (n := n) (Sum.inl (ar s u v)))
  simpa [ew, xv] using this

theorem xdeg_ewd (ℓ : Fin n → Fin n → ℕ) (s u v : Fin n) (d : Fin (U01C2.mLab n)) :
    XDeg 1 (ewd ℓ s u v d) := by
  have := xdeg_mul (xdeg_X_pow (n := n) (ℓ u v))
    (xdeg_C_X (n := n) (Sum.inr ((ar s u v).1, (ar s u v).2, d)))
  simpa [ewd, xd] using this

/-- The largest edge length. -/
def lmax (ℓ : Fin n → Fin n → ℕ) : ℕ := Finset.univ.sup fun p : Fin n × Fin n => ℓ p.1 p.2

theorem le_lmax (ℓ : Fin n → Fin n → ℕ) (u v : Fin n) : ℓ u v ≤ lmax ℓ :=
  Finset.le_sup (f := fun p : Fin n × Fin n => ℓ p.1 p.2) (mem_univ (u, v))

theorem natDegree_ew (ℓ : Fin n → Fin n → ℕ) (s u v : Fin n) : (ew ℓ s u v).natDegree ≤ lmax ℓ := by
  unfold ew
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (Polynomial.X ^ ℓ u v : Rg n).natDegree ≤ ℓ u v := Polynomial.natDegree_X_pow_le _
  have h2 : (xv s u v : Rg n).natDegree = 0 := by simp [xv]
  have := le_lmax ℓ u v
  omega

theorem natDegree_ewd (ℓ : Fin n → Fin n → ℕ) (s u v : Fin n) (d : Fin (U01C2.mLab n)) :
    (ewd ℓ s u v d).natDegree ≤ lmax ℓ := by
  unfold ewd
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (Polynomial.X ^ ℓ u v : Rg n).natDegree ≤ ℓ u v := Polynomial.natDegree_X_pow_le _
  have h2 : (xd s u v d : Rg n).natDegree = 0 := by simp [xd]
  have := le_lmax ℓ u v
  omega

theorem xdeg_walkProd (ℓ : Fin n → Fin n → ℕ) (s : Fin n) {k : ℕ} (p : Fin (k + 2) → Fin n) :
    XDeg (k + 1) (walkProd ℓ s p) := by
  have := xdeg_prod (univ : Finset (Fin (k + 1)))
    (fun i => ew ℓ s (p i.castSucc) (p i.succ)) (fun _ => 1) (fun i _ => xdeg_ew ℓ s _ _)
  simpa [walkProd] using this

theorem natDegree_walkProd (ℓ : Fin n → Fin n → ℕ) (s : Fin n) {k : ℕ} (p : Fin (k + 2) → Fin n) :
    (walkProd ℓ s p).natDegree ≤ (k + 1) * lmax ℓ := by
  unfold walkProd
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ i : Fin (k + 1), (ew ℓ s (p i.castSucc) (p i.succ)).natDegree
      ≤ ∑ _i : Fin (k + 1), lmax ℓ := Finset.sum_le_sum fun i _ => natDegree_ew ℓ s _ _
    _ = (k + 1) * lmax ℓ := by simp

theorem xdeg_pathSum (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (s : Fin n) (k : ℕ)
    (X : Finset (Fin n)) (u v : Fin n) : XDeg (k + 1) (pathSum G ℓ s k X u v) := by
  unfold pathSum
  refine xdeg_sum _ _ fun p _ => ?_
  split_ifs
  · exact xdeg_walkProd ℓ s p
  · exact xdeg_zero _

theorem natDegree_pathSum (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (s : Fin n) (k : ℕ)
    (X : Finset (Fin n)) (u v : Fin n) : (pathSum G ℓ s k X u v).natDegree ≤ (k + 1) * lmax ℓ := by
  unfold pathSum
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
  split_ifs
  · exact natDegree_walkProd ℓ s p
  · simp

/-- The degree budget of a label set. -/
def bz {S : Finset (Fin n)} (Z : Finset (Lb n S)) : ℕ := Z.card + if Z.toRight = ∅ then 1 else 0

theorem toRight_inr {S : Finset (Fin n)} (d : Fin (U01C2.mLab n)) :
    ({Sum.inr d} : Finset (Lb n S)).toRight = {d} := by ext; simp

theorem bz_inr {S : Finset (Fin n)} (d : Fin (U01C2.mLab n)) : bz ({Sum.inr d} : Finset (Lb n S)) = 1 := by
  simp [bz, toRight_inr]

theorem bz_isL {S : Finset (Fin n)} {Z : Finset (Lb n S)} (hZ : IsL Z) : bz Z = Z.toLeft.card + 1 := by
  simp [bz, hZ.1, card_of_isL hZ]

variable (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (S : Finset (Fin n))
  (u v : {x // x ∈ S}) (Z : Finset (Lb n S))

theorem xdeg_fy : XDeg (bz Z) (fy G ℓ S u v Z) := by
  by_cases h1 : IsL Z
  · rw [fy_isL G ℓ S u v Z h1, bz_isL h1]
    exact xdeg_pathSum G ℓ _ _ _ _ _
  by_cases h2 : ∃ d, Z = {Sum.inr d}
  · obtain ⟨d, rfl⟩ := h2
    rw [fy_inr, bz_inr]
    split_ifs
    · exact xdeg_ewd ℓ _ _ _ d
    · exact xdeg_zero _
  · push_neg at h2
    rw [fy_other G ℓ S u v Z h1 h2]
    exact xdeg_zero _

theorem natDegree_fy : (fy G ℓ S u v Z).natDegree ≤ bz Z * lmax ℓ := by
  by_cases h1 : IsL Z
  · rw [fy_isL G ℓ S u v Z h1, bz_isL h1]
    exact natDegree_pathSum G ℓ _ _ _ _ _
  by_cases h2 : ∃ d, Z = {Sum.inr d}
  · obtain ⟨d, rfl⟩ := h2
    rw [fy_inr, bz_inr]
    split_ifs
    · simpa using natDegree_ewd ℓ _ _ _ d
    · simp
  · push_neg at h2
    rw [fy_other G ℓ S u v Z h1 h2]
    simp

section cover

theorem card_V1_add_V2 : Fintype.card {x // x ∈ S} + Fintype.card {u : Fin n // u ∉ S} = n := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun x => x ∈ S)
  simpa using this

theorem covWeight_eq (σ : Equiv.Perm {x // x ∈ S}) (g : Lb n S → {x // x ∈ S}) :
    U01C2.covWeight (fy G ℓ S) σ g = ∏ u, fy G ℓ S u (σ u) (univ.filter fun l => g l = u) := by
  unfold U01C2.covWeight
  refine Finset.prod_congr rfl fun u _ => ?_
  congr 1
  ext l
  simp

theorem cover_bound (σ : Equiv.Perm {x // x ∈ S}) (g : Lb n S → {x // x ∈ S})
    (h : U01C2.covWeight (fy G ℓ S) σ g ≠ 0) :
    ∑ u, bz (univ.filter fun l => g l = u) ≤ n := by
  set F : {x // x ∈ S} → Finset (Lb n S) := fun u => univ.filter fun l => g l = u with hF
  have hshape : ∀ u, IsL (F u) ∨ ∃ d, F u = {Sum.inr d} := by
    intro u
    by_contra hc
    push_neg at hc
    apply h
    rw [covWeight_eq]
    exact Finset.prod_eq_zero (mem_univ u) (fy_other G ℓ S u (σ u) (F u) hc.1 hc.2)
  have hsum1 : ∑ u, (F u).card = Fintype.card (Lb n S) := by
    have := Finset.card_eq_sum_card_fiberwise (f := g) (s := (univ : Finset (Lb n S)))
      (t := (univ : Finset {x // x ∈ S})) (fun _ _ => mem_univ _)
    rw [Finset.card_univ] at this
    rw [this]
  have hB : U01C2.mLab n ≤ (univ.filter fun u => ¬ (F u).toRight = ∅).card := by
    have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin (U01C2.mLab n))))
      (t := univ.filter fun u => ¬ (F u).toRight = ∅) (fun d => g (Sum.inr d)) ?_ ?_
    · simpa using this
    · intro d _
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      intro he
      have : d ∈ (F (g (Sum.inr d))).toRight := by simp [hF]
      rw [he] at this; simp at this
    · intro d _ d' _ hdd
      rcases hshape (g (Sum.inr d)) with hL | ⟨e, he⟩
      · exfalso
        have : d ∈ (F (g (Sum.inr d))).toRight := by simp [hF]
        rw [hL.1] at this; simp at this
      · have h1 : Sum.inr d ∈ F (g (Sum.inr d)) := by simp [hF]
        have h2 : Sum.inr d' ∈ F (g (Sum.inr d)) := by simp [hF, ← hdd]
        rw [he] at h1 h2
        simp at h1 h2
        rw [h1, h2]
  have hAB := Finset.card_filter_add_card_filter_not (s := (univ : Finset {x // x ∈ S}))
    (fun u => (F u).toRight = ∅)
  have hV := card_V1_add_V2 S
  have hL : Fintype.card (Lb n S) = Fintype.card {u : Fin n // u ∉ S} + U01C2.mLab n := by simp
  have hsum2 : ∑ u, bz (F u) = ∑ u, (F u).card +
      (univ.filter fun u => (F u).toRight = ∅).card := by
    unfold bz
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    simp
  rw [hsum2, hsum1, hL]
  rw [Finset.card_univ] at hAB
  omega

theorem xdeg_covWeight (σ : Equiv.Perm {x // x ∈ S}) (g : Lb n S → {x // x ∈ S}) :
    XDeg n (U01C2.covWeight (fy G ℓ S) σ g) := by
  by_cases h : U01C2.covWeight (fy G ℓ S) σ g = 0
  · rw [h]; exact xdeg_zero _
  · rw [covWeight_eq]
    have := xdeg_prod (univ : Finset {x // x ∈ S})
      (fun u => fy G ℓ S u (σ u) (univ.filter fun l => g l = u))
      (fun u => bz (univ.filter fun l => g l = u)) (fun u _ => xdeg_fy G ℓ S u (σ u) _)
    exact this.mono (cover_bound G ℓ S σ g h)

theorem natDegree_covWeight (σ : Equiv.Perm {x // x ∈ S}) (g : Lb n S → {x // x ∈ S}) :
    (U01C2.covWeight (fy G ℓ S) σ g).natDegree ≤ n * lmax ℓ := by
  by_cases h : U01C2.covWeight (fy G ℓ S) σ g = 0
  · rw [h]; simp
  · rw [covWeight_eq]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc ∑ u, (fy G ℓ S u (σ u) (univ.filter fun l => g l = u)).natDegree
        ≤ ∑ u, bz (univ.filter fun l => g l = u) * lmax ℓ :=
          Finset.sum_le_sum fun u _ => natDegree_fy G ℓ S u (σ u) _
      _ = (∑ u, bz (univ.filter fun l => g l = u)) * lmax ℓ := by rw [Finset.sum_mul]
      _ ≤ n * lmax ℓ := Nat.mul_le_mul_right _ (cover_bound G ℓ S σ g h)

theorem xdeg_lam : XDeg n (U01C2.lam (fy G ℓ S)) := by
  unfold U01C2.lam
  refine xdeg_sum _ _ fun σ _ => xdeg_sum _ _ fun g _ => ?_
  split_ifs
  · exact xdeg_covWeight G ℓ S σ g
  · exact xdeg_zero _

/-- Each cycle cover uses `n` edges, each of length at most the largest length. -/
theorem lam_natDegree : (U01C2.lam (fy G ℓ S)).natDegree ≤ n * lmax ℓ := by
  unfold U01C2.lam
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun g _ => ?_
  split_ifs
  · exact natDegree_covWeight G ℓ S σ g
  · simp

end cover

/-- Coefficient families: a polynomial in `v` variables over `ZMod 2` for each vertex set and weight. -/
abbrev Coeff (n v : ℕ) := Finset (Fin n) → ℕ → MvPolynomial (Fin v) (ZMod 2)

/-- The real coefficients: the coefficient of `Y ^ j` in the labelled cycle sum for vertex sets of
the right size, with the edge variables renamed to `Fin (card (Idx n))`. -/
noncomputable def realCoeff (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) :
    Coeff n (Fintype.card (Idx n)) := fun S j =>
  if S.card = U01C2.nOne n then
    MvPolynomial.rename (Fintype.equivFin (Idx n)) ((U01C2.lam (fy G ℓ S)).coeff j)
  else 0

theorem realCoeff_deg (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (S : Finset (Fin n))
    (j : ℕ) : (realCoeff G ℓ S j).totalDegree ≤ n := by
  unfold realCoeff
  split_ifs
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans (xdeg_lam G ℓ S j)
  · simp

theorem realCoeff_ydeg (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (S : Finset (Fin n))
    (j : ℕ) (hj : n * (Finset.univ.sup fun p : Fin n × Fin n => ℓ p.1 p.2) < j) :
    (U01C2.lam (fy G ℓ S)).coeff j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((lam_natDegree G ℓ S).trans_lt hj)

theorem realCoeff_ydeg' (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (S : Finset (Fin n))
    (j : ℕ) (hj : n * (Finset.univ.sup fun p : Fin n × Fin n => ℓ p.1 p.2) < j) :
    realCoeff G ℓ S j = 0 := by
  unfold realCoeff
  split_ifs
  · rw [realCoeff_ydeg G ℓ S j hj]; simp
  · rfl

theorem realCoeff_of_card (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (S : Finset (Fin n))
    (j : ℕ) (h : S.card ≠ U01C2.nOne n) : realCoeff G ℓ S j = 0 := by
  unfold realCoeff; rw [if_neg h]

/-! ### One interior vertex -/

theorem pathSum_one (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (s u x v : Fin n)
    (hux : u ≠ x) (hxv : x ≠ v) (huv : u ≠ v) (h1 : G.Adj u x) (h2 : G.Adj x v) :
    pathSum G ℓ s 1 {x} u v = ew ℓ s u x * ew ℓ s x v := by
  unfold pathSum
  let p0 : Fin 3 → Fin n := ![u, x, v]
  rw [Finset.sum_eq_single p0]
  · have hc : Function.Injective p0 ∧ IsWalk G p0 u v ∧ inner p0 = {x} := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [p0, eq_comm]
      · refine ⟨rfl, rfl, ?_⟩
        intro i
        fin_cases i <;> simpa [p0] using ‹_›
      · ext y; simp [inner, p0]
    rw [if_pos hc]
    simp [walkProd, p0, Fin.prod_univ_two]
  · intro p _ hp
    rw [if_neg]
    rintro ⟨-, hw, hi⟩
    apply hp
    have hmem : p 1 ∈ inner p := mem_inner.2 ⟨0, rfl⟩
    rw [hi, mem_singleton] at hmem
    funext i
    fin_cases i
    · exact hw.1
    · exact hmem
    · exact hw.2.1
  · intro h; exact absurd (mem_univ _) h

theorem fy_one_interior (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (S : Finset (Fin n))
    (u v : {x // x ∈ S}) (x : {y : Fin n // y ∉ S}) (huv : u ≠ v) (h1 : G.Adj u x)
    (h2 : G.Adj x v) :
    fy G ℓ S u v {Sum.inl x} = ew ℓ (sOf S) u x * ew ℓ (sOf S) x v := by
  have hZ : IsL ({Sum.inl x} : Finset (Lb n S)) := ⟨by ext; simp, ⟨x, by simp⟩⟩
  have hl : leftSet ({Sum.inl x} : Finset (Lb n S)) = {x.1} := by ext; simp [leftSet, eq_comm]
  have hc : ({Sum.inl x} : Finset (Lb n S)).toLeft.card = 1 := by
    have : ({Sum.inl x} : Finset (Lb n S)).toLeft = {x} := by ext; simp
    rw [this]; simp
  rw [fy_isL G ℓ S u v _ hZ, hc, hl]
  exact pathSum_one G ℓ _ u x v (fun h => x.2 (h ▸ u.2)) (fun h => x.2 (h ▸ v.2))
    (fun h => huv (Subtype.ext h)) h1 h2

section nonvac

/-- The vertex set `{0, 1, 3}` of six vertices. -/
def S6 : Finset (Fin 6) := {0, 1, 3}

theorem S6_card : S6.card = U01C2.nOne 6 := by decide

theorem sOf_S6 : sOf S6 = 0 := by
  unfold sOf
  rw [dif_pos ⟨0, by simp [S6]⟩]
  exact le_antisymm (Finset.min'_le _ _ (by simp [S6])) (Fin.zero_le _)

/-- On the complete graph on six vertices with unit lengths, the arc `0 → 1` carrying the
label set `{2}` has the weight of the path `0, 2, 1`. -/
theorem fy_example :
    fy (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) S6 ⟨0, by simp [S6]⟩ ⟨1, by simp [S6]⟩
        {Sum.inl ⟨2, by simp [S6]⟩} =
      (Polynomial.X ^ 1 * Polynomial.C (MvPolynomial.X (Sum.inl ((0 : Fin 6), (2 : Fin 6))))) *
      (Polynomial.X ^ 1 * Polynomial.C (MvPolynomial.X (Sum.inl ((1 : Fin 6), (2 : Fin 6))))) := by
  rw [fy_one_interior _ _ _ _ _ _ (by simp [Subtype.ext_iff]) (by simp) (by simp)]
  simp [ew, xv, ar, sOf_S6]

/-- The hypothesis set of the existence statements is satisfiable: the data of the example. -/
theorem example_data : S6.card = U01C2.nOne 6 ∧ (∀ u v : Fin 6, (fun _ _ => 1 : Fin 6 → Fin 6 → ℕ) u v =
    (fun _ _ => 1 : Fin 6 → Fin 6 → ℕ) v u) :=
  ⟨S6_card, fun _ _ => rfl⟩

/-- An asymmetric length function. -/
def ellAsym : Fin 6 → Fin 6 → ℕ := fun u v => if u < v then 1 else 0

theorem ellAsym_not_symm : ¬ ∀ u v, ellAsym u v = ellAsym v u := by
  intro h
  have := h 0 1
  revert this
  decide

/-- Without symmetric lengths the mirror symmetry of the arc weights fails. -/
theorem fy_mirror_fails :
    fy (⊤ : SimpleGraph (Fin 6)) ellAsym S6 ⟨1, by simp [S6]⟩ ⟨3, by simp [S6]⟩
        {Sum.inl ⟨2, by simp [S6]⟩} ≠
      fy (⊤ : SimpleGraph (Fin 6)) ellAsym S6 ⟨3, by simp [S6]⟩ ⟨1, by simp [S6]⟩
        {Sum.inl ⟨2, by simp [S6]⟩} := by
  rw [fy_one_interior _ _ _ _ _ _ (by simp [Subtype.ext_iff]) (by simp) (by simp),
    fy_one_interior _ _ _ _ _ _ (by simp [Subtype.ext_iff]) (by simp) (by simp)]
  intro h
  have h0 := congrArg (fun P => P.eval 0) h
  simp [ew, xv, ar, sOf_S6, ellAsym] at h0

/-- The cancellation theorem on the example. -/
theorem lam_fy_ham_example :
    U01C2.lam (fy (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) S6) =
      U01C2.lamHam (fy (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) S6)
        ⟨S6.min' ⟨0, by simp [S6]⟩, S6.min'_mem ⟨0, by simp [S6]⟩⟩ :=
  lam_fy_ham _ _ (fun _ _ => rfl) S6 ⟨0, by simp [S6]⟩

/-- The extraction theorem on the example. -/
theorem coeff_gy_example :
    (U01C2.qpoly (gy (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) S6)).coeff (Fintype.card (Lb 6 S6)) =
      U01C2.lam (fy (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) S6) :=
  coeff_gy _ _ S6

/-- The walk weights are good weights on the example. -/
theorem gy_good_example :
    U01C2.GoodWeights (fy (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) S6)
      (gy (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) S6) :=
  gy_good _ _ S6

/-- The degree bound on the example. -/
theorem realCoeff_deg_example (j : ℕ) :
    (realCoeff (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) S6 j).totalDegree ≤ 6 :=
  realCoeff_deg _ _ S6 j

/-- The length bound on the example: all coefficients of `Y ^ j` with `j > 6 * 1` vanish. -/
theorem realCoeff_ydeg_example (j : ℕ) (hj : 6 < j) :
    (U01C2.lam (fy (⊤ : SimpleGraph (Fin 6)) (fun _ _ => 1) S6)).coeff j = 0 := by
  refine realCoeff_ydeg _ _ S6 j ?_
  have : (Finset.univ.sup fun p : Fin 6 × Fin 6 => (fun _ _ => 1 : Fin 6 → Fin 6 → ℕ) p.1 p.2) = 1 := by
    decide
  rw [this]; omega

end nonvac

end U01LA
