import Mathlib
import U01C3_Char2
import U01C3_Path
import U01C3_Cancel

/-!
# Evaluation of the run polynomial by a sum over subsets
-/

open Finset

namespace U01C3

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Labellings of `S` by `0, ..., m - 1`, equal to `m` off `S`, injective on `S`. -/
noncomputable def NIset (S : Finset (Fin k)) (m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => range (m + 1)).filter (NormInj S m)

theorem powerset_range_eq (m : ℕ) :
    (univ : Finset (Finset (Fin m))).image (fun I => I.map Fin.valEmbedding)
      = (range m).powerset := by
  ext I
  simp only [mem_image, mem_univ, true_and, mem_powerset]
  constructor
  · rintro ⟨I', rfl⟩ x hx
    simp only [mem_map, Fin.valEmbedding_apply] at hx
    obtain ⟨j, -, rfl⟩ := hx
    simp
  · intro hI
    refine ⟨univ.filter (fun j : Fin m => j.val ∈ I), ?_⟩
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx
      have := mem_range.1 (hI hx)
      exact ⟨⟨x, this⟩, hx, rfl⟩

theorem sum_compl_prod_NI {R : Type*} [CommRing R] [CharP R 2] (S : Finset (Fin k)) (m : ℕ)
    (hS : S.card = m) (y : Fin k → ℕ → R) :
    ∑ I ∈ (range m).powerset, ∏ i ∈ S, ∑ j ∈ range m \ I, y i j
      = ∑ f ∈ NIset S m, ∏ i ∈ S, y i (f i) := by
  have key := sum_compl_prod (X := ↥S) (J := Fin m) (by simp [hS]) (fun x j => y x j.val)
  have hinj : Function.Injective (fun I : Finset (Fin m) => I.map Fin.valEmbedding) :=
    Finset.map_injective _
  rw [← powerset_range_eq, Finset.sum_image (fun a _ b _ h => hinj h)]
  have hL : ∀ I' : Finset (Fin m), ∏ i ∈ S, ∑ j ∈ range m \ I'.map Fin.valEmbedding, y i j
      = ∏ x : ↥S, ∑ j ∈ I'ᶜ, y x j.val := by
    intro I'
    rw [Finset.prod_coe_sort S (fun i => ∑ j ∈ I'ᶜ, y i j.val)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : range m \ I'.map Fin.valEmbedding = (I'ᶜ).map Fin.valEmbedding := by
      ext x
      simp only [mem_sdiff, mem_range, mem_map, mem_compl, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨hx, hnot⟩
        exact ⟨⟨x, hx⟩, fun h => hnot ⟨⟨x, hx⟩, h, rfl⟩, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨j.2, ?_⟩
        rintro ⟨j', hj', hjj⟩
        exact hj (Fin.ext hjj ▸ hj')
    rw [this, Finset.sum_map]
    rfl
  rw [Finset.sum_congr rfl fun I' _ => hL I', key]
  refine Finset.sum_bij (fun f _ => fun i : Fin k => if h : i ∈ S then ((f ⟨i, h⟩ : Fin m) : ℕ) else m)
    (fun f hf => ?_) (fun f hf f' hf' h => ?_) (fun f' hf' => ?_) (fun f hf => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hf
    simp only [NIset, mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · by_cases hi : i ∈ S
      · simp only [hi, dif_pos]; have := (f ⟨i, hi⟩).2; omega
      · simp [hi]
    · intro i hi; simp [hi]
    · intro i hi; simp [hi]
    · intro a ha b hb hab
      simp only [Finset.mem_coe] at ha hb
      simp only [ha, hb, dif_pos] at hab
      have := hf.1 (Fin.ext hab)
      simpa using this
  · funext x
    have := congrFun h x.1
    simp only [x.2, dif_pos] at this
    exact Fin.ext this
  · simp only [NIset, mem_filter, Fintype.mem_piFinset, mem_range] at hf'
    obtain ⟨-, h1, h2, h3⟩ := hf'
    have hlt : ∀ x : ↥S, f' x < m := fun x => h1 x.1 x.2
    refine ⟨fun x => ⟨f' x, hlt x⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [hS]⟩
      intro a b hab
      have := h3 a.2 b.2 (by simpa using congrArg Fin.val hab)
      exact Subtype.ext this
    · funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, h2 i hi]
  · simp only [mem_filter, mem_univ, true_and] at hf
    refine Eq.trans ?_ (Finset.prod_coe_sort S (fun i => y i
      ((fun i : Fin k => if h : i ∈ S then ((f ⟨i, h⟩ : Fin m) : ℕ) else m) i)))
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [x.2]


theorem monomial_mu (F : Type*) [Field F] (V1 : Finset V) (w : Fin k → V) (f g : Fin k → ℕ) :
    MvPolynomial.monomial (mu V1 w f g) (1 : F) =
      (∏ i ∈ Steps k, (MvPolynomial.X (Sum.inl (edge w i)) : MvPolynomial (Var V) F)) *
      (∏ i ∈ Aset V1 w, (MvPolynomial.X (Sum.inr (Sum.inl (w i, f i))) : MvPolynomial (Var V) F)) *
      ∏ i ∈ Bset V1 w, (MvPolynomial.X (Sum.inr (Sum.inr (edge w i, g i))) :
        MvPolynomial (Var V) F) := by
  unfold mu
  have h1 : ∀ (a b : Var V →₀ ℕ), MvPolynomial.monomial (a + b) (1 : F) =
      MvPolynomial.monomial a 1 * MvPolynomial.monomial b 1 := by
    intro a b; rw [MvPolynomial.monomial_mul, one_mul]
  rw [h1, h1, MvPolynomial.monomial_sum_one, MvPolynomial.monomial_sum_one,
    MvPolynomial.monomial_sum_one]
  rfl


/-- The walks of the run: forbidden-free walks from `s` with `k1` positions in `V1` and `l2` steps
inside `V2`. -/
noncomputable def walkSet (G : SimpleGraph V) (s : V) (V1 : Finset V) (k k1 l2 : ℕ) :
    Finset (Fin k → V) :=
  univ.filter (fun w => IsWalk G s w ∧ FFree V1 w ∧ (Aset V1 w).card = k1 ∧
    (Bset V1 w).card = l2)

theorem sum_terms {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) (s : V) (V1 : Finset V)
    (k k1 l2 : ℕ) (Φ : Tm V k → M) :
    ∑ t ∈ terms G s V1 k k1 l2, Φ t =
      ∑ w ∈ walkSet G s V1 k k1 l2, ∑ f ∈ NIset (Aset V1 w) k1, ∑ g ∈ NIset (Bset V1 w) l2,
        Φ (w, f, g) := by
  have e1 : ∀ w ∈ walkSet G s V1 k k1 l2, ∑ f ∈ NIset (Aset V1 w) k1,
      ∑ g ∈ NIset (Bset V1 w) l2, Φ (w, f, g) =
      ∑ p ∈ NIset (Aset V1 w) k1 ×ˢ NIset (Bset V1 w) l2, Φ (w, p.1, p.2) := by
    intro w _; rw [Finset.sum_product]
  rw [Finset.sum_congr rfl e1, Finset.sum_sigma' (walkSet G s V1 k k1 l2)
    (fun w => NIset (Aset V1 w) k1 ×ˢ NIset (Bset V1 w) l2) (fun w p => Φ (w, p.1, p.2))]
  refine Finset.sum_bij (fun t _ => (⟨t.1, (t.2.1, t.2.2)⟩ : Σ _ : Fin k → V, (Fin k → ℕ) × (Fin k → ℕ)))
    (fun t ht => ?_) (fun t _ t' _ h => ?_) (fun x hx => ?_) (fun t _ => rfl)
  · have hv := mem_terms_iff.1 ht
    simp only [mem_sigma, walkSet, mem_filter, mem_univ, true_and, mem_product, NIset,
      Fintype.mem_piFinset, mem_range]
    refine ⟨⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩, ⟨⟨fun i => ?_, hv.2.2.2.2.1⟩, ⟨fun i => ?_,
      hv.2.2.2.2.2⟩⟩⟩
    · by_cases hi : i ∈ Aset V1 t.1
      · have := hv.2.2.2.2.1.1 i hi; omega
      · have := hv.2.2.2.2.1.2.1 i hi; omega
    · by_cases hi : i ∈ Bset V1 t.1
      · have := hv.2.2.2.2.2.1 i hi; omega
      · have := hv.2.2.2.2.2.2.1 i hi; omega
  · simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · obtain ⟨w, f, g⟩ := x
    simp only [mem_sigma, walkSet, mem_filter, mem_univ, true_and, mem_product, NIset,
      Fintype.mem_piFinset, mem_range] at hx
    obtain ⟨⟨h1, h2, h3, h4⟩, ⟨-, h5⟩, ⟨-, h6⟩⟩ := hx
    exact ⟨(w, f, g), mem_terms_iff.2 ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩


/-- The term of the run polynomial for the subsets `I ⊆ [k1]` and `J ⊆ [l2]`: the sum over
walks of the product of the edge variables, the sums `Y_I` over the `V1`-positions and the sums
`Z_J` over the steps inside `V2`. -/
noncomputable def DPpoly (F : Type*) [Field F] (G : SimpleGraph V) (s : V) (V1 : Finset V)
    (k k1 l2 : ℕ) (I J : Finset ℕ) : MvPolynomial (Var V) F :=
  ∑ w ∈ walkSet G s V1 k k1 l2,
    (∏ i ∈ Steps k, (MvPolynomial.X (Sum.inl (edge w i)) : MvPolynomial (Var V) F)) *
    (∏ i ∈ Aset V1 w, ∑ j ∈ range k1 \ I,
      (MvPolynomial.X (Sum.inr (Sum.inl (w i, j))) : MvPolynomial (Var V) F)) *
    ∏ i ∈ Bset V1 w, ∑ j ∈ range l2 \ J,
      (MvPolynomial.X (Sum.inr (Sum.inr (edge w i, j))) : MvPolynomial (Var V) F)

/-- The polynomial of a run is the sum over all subsets `I ⊆ [k1]`, `J ⊆ [l2]` of the sums over
walks (characteristic two). -/
theorem Rpoly_eq_sum_DP (F : Type*) [Field F] [CharP F 2] (G : SimpleGraph V) (s : V)
    (V1 : Finset V) (k k1 l2 : ℕ) :
    Rpoly F G s V1 k k1 l2 =
      ∑ I ∈ (range k1).powerset, ∑ J ∈ (range l2).powerset, DPpoly F G s V1 k k1 l2 I J := by
  unfold Rpoly DPpoly
  rw [sum_terms]
  simp only [monomial_mu]
  set X1 : Fin k → MvPolynomial (Var V) F → MvPolynomial (Var V) F := fun _ x => x with hX1
  have swap : ∀ T : Finset ℕ → Finset ℕ → (Fin k → V) → MvPolynomial (Var V) F,
      ∑ I ∈ (range k1).powerset, ∑ J ∈ (range l2).powerset, ∑ w ∈ walkSet G s V1 k k1 l2, T I J w
      = ∑ w ∈ walkSet G s V1 k k1 l2, ∑ I ∈ (range k1).powerset, ∑ J ∈ (range l2).powerset,
          T I J w := by
    intro T
    calc _ = ∑ I ∈ (range k1).powerset, ∑ w ∈ walkSet G s V1 k k1 l2,
            ∑ J ∈ (range l2).powerset, T I J w :=
          Finset.sum_congr rfl fun I _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [swap (fun I J w =>
    (∏ i ∈ Steps k, (MvPolynomial.X (Sum.inl (edge w i)) : MvPolynomial (Var V) F)) *
    (∏ i ∈ Aset V1 w, ∑ j ∈ range k1 \ I,
      (MvPolynomial.X (Sum.inr (Sum.inl (w i, j))) : MvPolynomial (Var V) F)) *
    ∏ i ∈ Bset V1 w, ∑ j ∈ range l2 \ J,
      (MvPolynomial.X (Sum.inr (Sum.inr (edge w i, j))) : MvPolynomial (Var V) F))]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' := hw
  simp only [walkSet, mem_filter, mem_univ, true_and] at hw'
  obtain ⟨-, -, hA, hB⟩ := hw'
  have eA := sum_compl_prod_NI (R := MvPolynomial (Var V) F) (Aset V1 w) k1 hA
    (fun i j => MvPolynomial.X (Sum.inr (Sum.inl (w i, j))))
  have eB := sum_compl_prod_NI (R := MvPolynomial (Var V) F) (Bset V1 w) l2 hB
    (fun i j => MvPolynomial.X (Sum.inr (Sum.inr (edge w i, j))))
  have expand : ∀ (x : MvPolynomial (Var V) F) (a : Finset ℕ → MvPolynomial (Var V) F)
      (b : Finset ℕ → MvPolynomial (Var V) F) (P Q : Finset (Finset ℕ)),
      ∑ I ∈ P, ∑ J ∈ Q, x * a I * b J = x * (∑ I ∈ P, a I) * (∑ J ∈ Q, b J) := by
    intro x a b P Q
    symm
    calc _ = (∑ I ∈ P, x * a I) * ∑ J ∈ Q, b J := by rw [← Finset.mul_sum]
      _ = _ := by rw [Finset.sum_mul_sum]
  have expand2 : ∀ (x : MvPolynomial (Var V) F) (a : (Fin k → ℕ) → MvPolynomial (Var V) F)
      (b : (Fin k → ℕ) → MvPolynomial (Var V) F) (P Q : Finset (Fin k → ℕ)),
      ∑ f ∈ P, ∑ g ∈ Q, x * a f * b g = x * (∑ f ∈ P, a f) * (∑ g ∈ Q, b g) := by
    intro x a b P Q
    symm
    calc _ = (∑ I ∈ P, x * a I) * ∑ J ∈ Q, b J := by rw [← Finset.mul_sum]
      _ = _ := by rw [Finset.sum_mul_sum]
  rw [expand2, expand (a := fun I => ∏ i ∈ Aset V1 w, ∑ j ∈ range k1 \ I,
      (MvPolynomial.X (Sum.inr (Sum.inl (w i, j))) : MvPolynomial (Var V) F))
      (b := fun J => ∏ i ∈ Bset V1 w, ∑ j ∈ range l2 \ J,
      (MvPolynomial.X (Sum.inr (Sum.inr (edge w i, j))) : MvPolynomial (Var V) F)), eA, eB]

end U01C3
