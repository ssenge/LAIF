import Mathlib
import U12A8_Round

/-!
# The coupling of the window coordinates with independent uniform variables

For a secret `s ≠ 0` whose ideal has small norm, the coefficients of `A s` in a half window are uniform. Adding
independent uniform variables for the zero secret and for the coefficients outside the window gives a probability
space on which the secret coefficients, the errors before rounding and the window coordinates form an independent
family with explicit laws.
-/

open MeasureTheory NumberField RingOfIntegers U12L13

namespace U12A8

open Classical

variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable (q : ℕ) [NeZero q] {d m : ℕ}

/-- The uniform measure on `ZMod q`. -/
noncomputable def uq : Measure (ZMod q) := Measure.uniformOfFinset (Finset.univ : Finset (ZMod q))

theorem uq_singleton (y : ZMod q) : uq q {y} = (q : ENNReal)⁻¹ := by
  unfold uq
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ y)]
  simp

instance uq_prob : IsProbabilityMeasure (uq q) := ⟨by
  unfold uq
  rw [Measure.uniformOfFinset_apply]
  simp only [Finset.mem_univ, Set.mem_univ, Finset.filter_true, Finset.card_univ, ZMod.card]
  exact ENNReal.div_self (by simp [NeZero.ne q]) (by simp)⟩

/-- The sites `(i, j)` of the coefficient arrays of `s` (left) and of `e'` (right). -/
abbrev Site (d m n : ℕ) := (Fin d ⊕ Fin m) × Fin n

/-- The laws of the coefficient of `s` (left) and of `e'` (right). -/
def lawR {n : ℕ} (laws_s : Fin d → Fin n → Measure ℤ) (laws_e : Fin m → Fin n → Measure ℤ) :
    Fin d ⊕ Fin m → Fin n → Measure ℤ := Sum.elim laws_s laws_e

variable (laws_s : Fin d → Fin (nn c K) → Measure ℤ) (laws_e : Fin m → Fin (nn c K) → Measure ℤ)

/-- The idealized probability space: independent sites, each carrying a coefficient with its law and an
independent uniform variable. -/
noncomputable def Mxc : Measure (Site d m (nn c K) → ℤ × ZMod q) :=
  Measure.pi fun s : Site d m (nn c K) => (lawR laws_s laws_e s.1 s.2).prod (uq q)

/-- The coupling space: the sample and independent uniform variables, one for every site. -/
noncomputable def Mhat : Measure ((Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q) × (Site d m (nn c K) → ZMod q)) ×
    ((Fin d → Fin (nn c K) → ℤ) × (Fin m → Fin (nn c K) → ℤ))) :=
  ((μA K q d m).prod (Measure.pi fun _ : Site d m (nn c K) => uq q)).prod
    ((Measure.pi fun i => Measure.pi fun j => laws_s i j).prod (Measure.pi fun i => Measure.pi fun j => laws_e i j))

/-- The map from the coupling space to the idealized space. On the sites of the window `J`, for a nonzero secret,
the uniform variable of an error site is replaced by the window coordinate of `A s`. -/
noncomputable def Phi (J : Finset (Fin (nn c K))) (p : (Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q) ×
    (Site d m (nn c K) → ZMod q)) × ((Fin d → Fin (nn c K) → ℤ) × (Fin m → Fin (nn c K) → ℤ))) :
    Site d m (nn c K) → ℤ × ZMod q :=
  fun s => match s with
    | (Sum.inl i, j) => (p.2.1 i j, p.1.2 (Sum.inl i, j))
    | (Sum.inr i, j) => (p.2.2 i j,
        if (∃ i' j', p.2.1 i' j' ≠ 0) ∧ j ∈ J then winOf c K q p.1.1 (fun l => ofCoef c K (p.2.1 l)) i j
        else p.1.2 (Sum.inr i, j))

theorem Upi_set (D : Site d m (nn c K) → Prop) (v : Site d m (nn c K) → ZMod q) :
    (Measure.pi fun _ : Site d m (nn c K) => uq q) {u | ∀ s, D s → u s = v s} =
      ∏ s : Site d m (nn c K), (if D s then (q : ENNReal)⁻¹ else 1) := by
  have : {u : Site d m (nn c K) → ZMod q | ∀ s, D s → u s = v s} =
      Set.pi Set.univ (fun s => if D s then {v s} else Set.univ) := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine forall_congr' fun s => ?_
    by_cases h : D s <;> simp [h]
  rw [this, Measure.pi_pi]
  refine Finset.prod_congr rfl fun s _ => ?_
  by_cases h : D s <;> simp [h, uq_singleton]

theorem Mxc_singleton (x : Site d m (nn c K) → ℤ × ZMod q) [∀ i j, IsProbabilityMeasure (laws_s i j)]
    [∀ i j, IsProbabilityMeasure (laws_e i j)] :
    Mxc c K q laws_s laws_e {x} =
      (∏ i : Fin d, ∏ j, laws_s i j {(x (Sum.inl i, j)).1}) * (∏ i : Fin m, ∏ j, laws_e i j {(x (Sum.inr i, j)).1}) *
        ((q : ENNReal)⁻¹) ^ ((d + m) * nn c K) := by
  unfold Mxc
  haveI : ∀ s : Site d m (nn c K), IsProbabilityMeasure (lawR laws_s laws_e s.1 s.2) := by
    rintro ⟨r | r, j⟩ <;> simp only [lawR, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  rw [Measure.pi_singleton]
  have h1 : ∀ s : Site d m (nn c K), ((lawR laws_s laws_e s.1 s.2).prod (uq q)) {x s} =
      lawR laws_s laws_e s.1 s.2 {(x s).1} * (q : ENNReal)⁻¹ := by
    intro s
    have : ({x s} : Set (ℤ × ZMod q)) = {(x s).1} ×ˢ {(x s).2} := by simp
    rw [this, Measure.prod_prod, uq_singleton]
  simp only [h1, Finset.prod_mul_distrib]
  rw [Fintype.prod_prod_type, Fintype.prod_sum_type]
  simp only [lawR, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fin]

theorem Ppi_singleton {a b : ℕ} (laws : Fin a → Fin b → Measure ℤ) [∀ i j, IsProbabilityMeasure (laws i j)]
    (f : Fin a → Fin b → ℤ) :
    (Measure.pi fun i => Measure.pi fun j => laws i j) {f} = ∏ i, ∏ j, laws i j {f i j} := by
  simp [Measure.pi_singleton]

theorem prod_ite_card (J : Finset (Fin (nn c K))) :
    (∏ j : Fin (nn c K), (if j ∈ J then (1 : ENNReal) else (q : ENNReal)⁻¹)) =
      ((q : ENNReal)⁻¹) ^ (nn c K - J.card) := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff_of_subset
    (Finset.subset_univ J)]
  simp

/-- Law of the coupled variables: the window coordinates of `A s` for a nonzero secret, and the independent uniform
variables otherwise, are uniform and independent of the coefficient arrays. -/
theorem law_Phi (J : Finset (Fin (nn c K))) [∀ i j, IsProbabilityMeasure (laws_s i j)]
    [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (hW : ∀ a : Fin d → Fin (nn c K) → ℤ, (Measure.pi fun i => Measure.pi fun j => laws_s i j) {a} ≠ 0 →
      (∃ i j, a i j ≠ 0) → ∀ w : Fin m → Fin (nn c K) → ZMod q,
        μA K q d m {A | ∀ i, ∀ j ∈ J, winOf c K q A (fun l => ofCoef c K (a l)) i j = w i j} =
          ((q : ENNReal)⁻¹) ^ (m * J.card)) :
    (Mhat c K q laws_s laws_e).map (Phi c K q J) = Mxc c K q laws_s laws_e := by
  haveI : IsProbabilityMeasure (μA K q d m) := by
    unfold μA
    refine ⟨?_⟩
    rw [Measure.uniformOfFinset_apply]
    simp only [Finset.mem_univ, Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast Finset.card_ne_zero.2 Finset.univ_nonempty) (by simp)
  refine Measure.ext_of_singleton (fun x => ?_)
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton x), Mxc_singleton]
  set a : Fin d → Fin (nn c K) → ℤ := fun i j => (x (Sum.inl i, j)).1 with ha
  set b : Fin m → Fin (nn c K) → ℤ := fun i j => (x (Sum.inr i, j)).1 with hb
  have hP : (Measure.pi fun i => Measure.pi fun j => laws_s i j) {a} = ∏ i, ∏ j, laws_s i j {(x (Sum.inl i, j)).1} :=
    Ppi_singleton laws_s a
  have hPe : (Measure.pi fun i => Measure.pi fun j => laws_e i j) {b} =
      ∏ i, ∏ j, laws_e i j {(x (Sum.inr i, j)).1} := Ppi_singleton laws_e b
  have hab : ({(a, b)} : Set ((Fin d → Fin (nn c K) → ℤ) × (Fin m → Fin (nn c K) → ℤ))) = {a} ×ˢ {b} := by simp
  by_cases hnz : ∃ i j, a i j ≠ 0
  · set C1 : Set (Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)) :=
      {A | ∀ i, ∀ j ∈ J, winOf c K q A (fun l => ofCoef c K (a l)) i j = (x (Sum.inr i, j)).2} with hC1
    set D : Site d m (nn c K) → Prop := fun s => match s with
      | (Sum.inl _, _) => True
      | (Sum.inr _, j) => j ∉ J with hD
    set C2 : Set (Site d m (nn c K) → ZMod q) := {u | ∀ s, D s → u s = (x s).2} with hC2
    have hpre : Phi c K q J ⁻¹' {x} = (C1 ×ˢ C2) ×ˢ ({a} ×ˢ {b}) := by
      ext ⟨⟨A, U⟩, ⟨s0, e0⟩⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, hC1, hC2, Set.mem_setOf_eq]
      constructor
      · intro h
        have hl : ∀ i j, s0 i j = a i j ∧ U (Sum.inl i, j) = (x (Sum.inl i, j)).2 := fun i j => by
          have := congrFun h (Sum.inl i, j)
          simpa [Phi, Prod.ext_iff] using this
        have hr : ∀ i j, e0 i j = b i j ∧ (if (∃ i' j', s0 i' j' ≠ 0) ∧ j ∈ J then
            winOf c K q A (fun l => ofCoef c K (s0 l)) i j else U (Sum.inr i, j)) = (x (Sum.inr i, j)).2 :=
          fun i j => by
            have := congrFun h (Sum.inr i, j)
            simpa [Phi, Prod.ext_iff] using this
        have hs0 : s0 = a := funext fun i => funext fun j => (hl i j).1
        have he0 : e0 = b := funext fun i => funext fun j => (hr i j).1
        subst hs0
        refine ⟨⟨fun i j hj => ?_, fun s => ?_⟩, rfl, he0⟩
        · have := (hr i j).2
          simpa [hnz, hj] using this
        · rcases s with ⟨r | r, j⟩
          · intro _; exact (hl r j).2
          · intro hj
            have := (hr r j).2
            rwa [if_neg (fun h => hj h.2)] at this
      · rintro ⟨⟨h1, h2⟩, rfl, rfl⟩
        funext s
        rcases s with ⟨r | r, j⟩
        · exact Prod.ext rfl (h2 (Sum.inl r, j) trivial)
        · simp only [Phi]
          refine Prod.ext rfl ?_
          by_cases hj : j ∈ J
          · simp only [hnz, hj, and_self, if_true]; exact h1 r j hj
          · simp only [hj, and_false, if_false]; exact h2 _ hj
    unfold Mhat
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hP, hPe]
    by_cases hz : (∏ i, ∏ j, laws_s i j {(x (Sum.inl i, j)).1}) = 0
    · simp [hz]
    · have hC1m : μA K q d m C1 = ((q : ENNReal)⁻¹) ^ (m * J.card) :=
        hW a (by rw [hP]; exact hz) hnz (fun i j => (x (Sum.inr i, j)).2)
      have hJ : J.card ≤ nn c K := by simpa using Finset.card_le_univ J
      have hC2m : (Measure.pi fun _ : Site d m (nn c K) => uq q) C2 =
          ((q : ENNReal)⁻¹) ^ (d * nn c K) * ((q : ENNReal)⁻¹) ^ (m * (nn c K - J.card)) := by
        rw [hC2, Upi_set, Fintype.prod_prod_type, Fintype.prod_sum_type]
        simp only [hD, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hp : (∏ x : Fin (nn c K), if x ∉ J then ((q : ENNReal)⁻¹) else 1) =
            ((q : ENNReal)⁻¹) ^ (nn c K - J.card) := by
          rw [← prod_ite_card c K q J]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases h : j ∈ J <;> simp [h]
        rw [hp, ← pow_mul, ← pow_mul, mul_comm (nn c K) d, mul_comm (nn c K - J.card) m]
      have hexp : m * J.card + (d * nn c K + m * (nn c K - J.card)) = (d + m) * nn c K := by
        zify [hJ]; ring
      have key : ((q : ENNReal)⁻¹) ^ (m * J.card) * (((q : ENNReal)⁻¹) ^ (d * nn c K) *
          ((q : ENNReal)⁻¹) ^ (m * (nn c K - J.card))) = ((q : ENNReal)⁻¹) ^ ((d + m) * nn c K) := by
        rw [← pow_add, ← pow_add, hexp]
      rw [hC1m, hC2m, ← key]
      ring
  · set C2 : Set (Site d m (nn c K) → ZMod q) := {u | ∀ s, True → u s = (x s).2} with hC2
    have hpre : Phi c K q J ⁻¹' {x} = (Set.univ ×ˢ C2) ×ˢ ({a} ×ˢ {b}) := by
      ext ⟨⟨A, U⟩, ⟨s0, e0⟩⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, hC2, Set.mem_setOf_eq, Set.mem_univ,
        true_and]
      constructor
      · intro h
        have hl : ∀ i j, s0 i j = a i j ∧ U (Sum.inl i, j) = (x (Sum.inl i, j)).2 := fun i j => by
          have := congrFun h (Sum.inl i, j)
          simpa [Phi, Prod.ext_iff] using this
        have hr : ∀ i j, e0 i j = b i j ∧ (if (∃ i' j', s0 i' j' ≠ 0) ∧ j ∈ J then
            winOf c K q A (fun l => ofCoef c K (s0 l)) i j else U (Sum.inr i, j)) = (x (Sum.inr i, j)).2 :=
          fun i j => by
            have := congrFun h (Sum.inr i, j)
            simpa [Phi, Prod.ext_iff] using this
        have hs0 : s0 = a := funext fun i => funext fun j => (hl i j).1
        have he0 : e0 = b := funext fun i => funext fun j => (hr i j).1
        subst hs0
        refine ⟨fun s _ => ?_, rfl, he0⟩
        rcases s with ⟨r | r, j⟩
        · exact (hl r j).2
        · have := (hr r j).2
          rwa [if_neg (fun h => hnz h.1)] at this
      · rintro ⟨h2, rfl, rfl⟩
        funext s
        rcases s with ⟨r | r, j⟩
        · exact Prod.ext rfl (h2 (Sum.inl r, j) trivial)
        · simp only [Phi]
          refine Prod.ext rfl ?_
          rw [if_neg (fun h => hnz h.1)]
          exact h2 _ trivial
    unfold Mhat
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hP, hPe, hC2, Upi_set, measure_univ]
    simp only [if_true, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring

end U12A8
