import LVUnique.Defs

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The law of an `S × S` matrix with independent `N(0, 1/S)` entries. -/
noncomputable def gaussMat (S : ℕ) : Measure (Fin S → Fin S → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 (1 / (S : NNReal))

noncomputable section

private abbrev Vec (S : ℕ) := Fin S → ℝ
private abbrev Mat (S : ℕ) := Fin S → Vec S
private abbrev Signs (S : ℕ) := Fin S → Bool
private abbrev entryLaw (S : ℕ) := gaussianReal 0 (1 / (S : NNReal))
private abbrev rowLaw (S : ℕ) : Measure (Vec S) := Measure.pi fun _ => entryLaw S

variable {S : ℕ}

private instance (S : ℕ) : IsProbabilityMeasure (gaussMat S) := by
  unfold gaussMat
  infer_instance

/-- Eigenvectors of the principal submatrix are extended by zero. -/
private def Mode (A : Finset (Fin S)) (G : Mat S) (u : ℝ) (x : Vec S) : Prop :=
  (∀ i ∈ A, G i ⬝ᵥ x = u * x i) ∧ (∀ i ∉ A, x i = 0)

private def blockM (A : Finset (Fin S)) (G : Mat S) : Matrix A A ℝ :=
  (Matrix.of G).submatrix Subtype.val Subtype.val

private def spec (A : Finset (Fin S)) (G : Mat S) : Finset ℝ :=
  (blockM A G).charpoly.roots.toFinset

private lemma spec_card (A : Finset (Fin S)) (G : Mat S) : (spec A G).card ≤ S := by
  apply le_trans (b := (blockM A G).charpoly.natDegree)
  · apply Polynomial.card_le_degree_of_subset_roots
    intro u hu
    exact Multiset.mem_toFinset.mp (show u ∈ spec A G from hu)
  · simpa using (Finset.card_le_univ A)

variable {A : Finset (Fin S)} {G : Mat S} {u : ℝ} {x y : Vec S}

private lemma Mode.restrict (h : Mode A G u x) (hx : x ≠ 0) :
    (fun i : A => x i) ≠ 0 ∧
    blockM A G *ᵥ (fun i : A => x i) = u • (fun i : A => x i) := by
  constructor
  · intro he
    apply hx
    funext j
    by_cases hj : j ∈ A
    · exact congrFun he ⟨j, hj⟩
    · exact h.2 j hj
  · funext i
    change (∑ j : A, G i j * x j) = u * x i
    rw [← h.1 i i.property]
    calc
      _ = ∑ j ∈ A, G i j * x j := Finset.sum_attach A (fun j => G i j * x j)
      _ = _ := Finset.sum_subset (Finset.subset_univ A) fun j _ hj => by rw [h.2 j hj, mul_zero]

private lemma Mode.root (h : Mode A G u x) (hx : x ≠ 0) : u ∈ spec A G := by
  obtain ⟨hne, hv⟩ := h.restrict hx
  unfold spec
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (blockM A G).charpoly_monic.ne_zero,
    Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨_, hne, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]⟩

private lemma Mode.singular {K : ℝ} (hK : 0 < K) (hu : 1 ≤ K * u)
    (h : Mode A G u x) (hx : x ≠ 0) :
    ∃ t ∈ Icc (0 : ℝ) K, (1 - t • blockM A G).det = 0 := by
  have hp : 0 < u := pos_of_mul_pos_right (zero_lt_one.trans_le hu) hK.le
  obtain ⟨hne, hv⟩ := h.restrict hx
  refine ⟨1 / u, ⟨by positivity, (div_le_iff₀ hp).mpr hu⟩, ?_⟩
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨_, hne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv, smul_smul,
    div_mul_cancel₀ _ hp.ne', one_smul, sub_self]

/-- A nonzero eigenvector on a smaller support cannot annihilate the omitted row. -/
private def Clean (A : Finset (Fin S)) (i : Fin S) (G : Mat S) : Prop :=
  ¬ ∃ u x, x ≠ 0 ∧ Mode A G u x ∧ G i ⬝ᵥ x = 0

private def Regular (A : Finset (Fin S)) (G : Mat S) : Prop :=
  ∀ b ∈ A, Clean (A.erase b) b G

private lemma Regular.coord (hr : Regular A G) (h : Mode A G u x) (hx : x ≠ 0)
    (b : Fin S) (hb : b ∈ A) : x b ≠ 0 := by
  intro hz
  apply hr b hb
  refine ⟨u, x, hx, ⟨fun j hj => h.1 j (Finset.mem_erase.mp hj).2, ?_⟩, ?_⟩
  · intro j hj
    by_cases he : j = b
    · rwa [he]
    · exact h.2 j (fun hj' => hj (Finset.mem_erase.mpr ⟨he, hj'⟩))
  · rw [h.1 b hb, hz, mul_zero]

private lemma Regular.multiple (hr : Regular A G) (h : Mode A G u x) (hx : x ≠ 0)
    (hy : Mode A G u y) (b : Fin S) (hb : b ∈ A) :
    y = (y b / x b) • x := by
  let c := y b / x b
  have hz : Mode A G u (y - c • x) := by
    constructor
    · intro j hj
      rw [dotProduct_sub, dotProduct_smul, hy.1 j hj, h.1 j hj, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    · intro j hj
      simp [hy.2 j hj, h.2 j hj]
  apply sub_eq_zero.mp
  by_contra hn
  apply hr.coord hz hn b hb
  change y b - c * x b = 0
  rw [show c = y b / x b from rfl, div_mul_cancel₀ _ (hr.coord h hx b hb), sub_self]

private def hit (K : ℝ) (A : Finset (Fin S)) : Set (Mat S) :=
  {G | ∃ u x, x ≠ 0 ∧ Mode A G u x ∧ 1 ≤ K * u ∧
    (∀ i ∈ A, 0 ≤ x i) ∧ ∀ i ∉ A, G i ⬝ᵥ x ≤ 0}

/-- Projection of the closed equations with an extra variable for the inverse norm. -/
private lemma measurable_modes (P : Mat S → ℝ → Vec S → Prop)
    (hp : IsClosed {z : Mat S × ℝ × Vec S × ℝ | P z.1 z.2.1 z.2.2.1}) :
    MeasurableSet {G | ∃ u x, x ≠ 0 ∧ Mode A G u x ∧ P G u x} := by
  let C := {z : Mat S × ℝ × Vec S × ℝ | ‖z.2.2.1‖ * z.2.2.2 = 1 ∧
    Mode A z.1 z.2.1 z.2.2.1 ∧ P z.1 z.2.1 z.2.2.1}
  have hc : IsClosed C := by
    unfold C Mode
    rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
    refine (isClosed_eq (by fun_prop) continuous_const).inter ((IsClosed.inter ?_ ?_).inter hp)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (by unfold dotProduct; fun_prop) (by fun_prop)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  have he : {G | ∃ u x, x ≠ 0 ∧ Mode A G u x ∧ P G u x} = Prod.fst '' C := by
    ext G
    constructor
    · rintro ⟨u, x, hx, hm, h⟩
      exact ⟨(G, u, x, ‖x‖⁻¹), ⟨mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), hm, h⟩, rfl⟩
    · rintro ⟨⟨G, u, x, r⟩, ⟨hh, hm, h⟩, rfl⟩
      exact ⟨u, x, fun hz => by simp [hz] at hh, hm, h⟩
  rw [he]
  have hs : IsSigmaCompact C := isSigmaCompact_univ.of_isClosed_subset hc (subset_univ _)
  obtain ⟨s, hs, he⟩ := hs.image continuous_fst
  rw [← he]
  exact MeasurableSet.iUnion fun n => (hs n).measurableSet

private lemma hit_meas (K : ℝ) (A : Finset (Fin S)) : MeasurableSet (hit K A) := by
  apply measurable_modes (A := A) (fun G u x =>
    1 ≤ K * u ∧ (∀ i ∈ A, 0 ≤ x i) ∧ ∀ i ∉ A, G i ⬝ᵥ x ≤ 0)
  rw [Set.ofPred_and, Set.ofPred_and]
  refine (isClosed_le continuous_const (by fun_prop)).inter (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (by unfold dotProduct; fun_prop) continuous_const

private lemma clean_meas (A : Finset (Fin S)) (i : Fin S) : MeasurableSet {G | Clean A i G} := by
  exact (measurable_modes (A := A) (fun G _ x => G i ⬝ᵥ x = 0)
    (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)).compl

/-- Replacing one coordinate by an independent copy preserves the product law. -/
private lemma ae_refresh {E : Type} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (i : Fin S) (P : (Fin S → E) → Prop)
    (hp : MeasurableSet {f | P f})
    (h : ∀ᵐ f ∂Measure.pi (fun _ : Fin S => μ), ∀ᵐ z ∂μ,
      P (fun j => if j = i then z else f j)) :
    ∀ᵐ f ∂Measure.pi (fun _ : Fin S => μ), P f := by
  let ν := Measure.pi (fun _ : Fin S => μ)
  let r := fun (j : Fin S) (z : E × E) => if j = i then z.2 else z.1
  have hr : ∀ j, MeasurePreserving (r j) (μ.prod μ) μ := by
    intro j
    by_cases hj : j = i
    · simpa [r, hj] using (show MeasurePreserving Prod.snd (μ.prod μ) μ from measurePreserving_snd)
    · simpa [r, hj] using (show MeasurePreserving Prod.fst (μ.prod μ) μ from measurePreserving_fst)
  let R := fun (z : (Fin S → E) × (Fin S → E)) (j : Fin S) =>
    if j = i then z.2 j else z.1 j
  have hR : MeasurePreserving R (ν.prod ν) ν :=
    (measurePreserving_pi (fun _ => μ.prod μ) (fun _ => μ) (f := r) hr).comp
      (measurePreserving_arrowProdEquivProdArrow E E (Fin S) (fun _ => μ) (fun _ => μ)).symm
  have hprod : ∀ᵐ z ∂ν.prod ν, P (R z) := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z => P (R z)) (hp.preimage hR.measurable)).mpr
    filter_upwards [h] with f hf
    have he : MeasurePreserving (Function.eval i) ν μ :=
      measurePreserving_eval (fun _ => μ) i
    have hz : ∀ᵐ g ∂ν, P (fun j => if j = i then g i else f j) := by
      apply ae_of_ae_map he.aemeasurable (p := fun z => P (fun j => if j = i then z else f j))
      rwa [he.map_eq]
    filter_upwards [hz] with g hg
    have eq : R (f, g) = (fun j => if j = i then g i else f j) := by
      funext j
      by_cases hj : j = i <;> simp [R, hj]
    rw [eq]
    exact hg
  have ha := (ae_map_iff hR.aemeasurable hp).mpr hprod
  rwa [hR.map_eq] at ha

private lemma ae_dot_ne (hS : 0 < S) (hx : x ≠ 0) :
    ∀ᵐ r ∂rowLaw S, r ⬝ᵥ x ≠ 0 := by
  obtain ⟨b, hb⟩ : ∃ b, x b ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let _ : NullSingletonClass (entryLaw S) :=
    nullSingletonClass_gaussianReal (by positivity)
  apply ae_refresh (entryLaw S) b (fun r => r ⬝ᵥ x ≠ 0)
  · exact (isClosed_eq (show Continuous (fun r : Vec S => r ⬝ᵥ x) by
      unfold dotProduct; fun_prop) continuous_const).measurableSet.compl
  filter_upwards with r
  let c := ∑ j ∈ Finset.univ.erase b, r j * x j
  filter_upwards [(entryLaw S).ae_ne (-c / x b)] with z hz
  intro he
  apply hz
  apply (eq_div_iff hb).mpr
  apply eq_neg_of_add_eq_zero_left
  unfold dotProduct at he
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at he
  have ht : (∑ j ∈ Finset.univ.erase b, (if j = b then z else r j) * x j) = c := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [ite_eq_right (Finset.mem_erase.mp hj).1]
  simpa only [eq_self, ite_true, ht] using he

private lemma ae_avoid_modes (hS : 0 < S) (hr : Regular A G) :
    ∀ᵐ r ∂rowLaw S, ∀ u x, x ≠ 0 → Mode A G u x → r ⬝ᵥ x ≠ 0 := by
  have hf : ∀ᵐ r ∂rowLaw S, ∀ u : spec A G, ∀ x, x ≠ 0 → Mode A G u x → r ⬝ᵥ x ≠ 0 := by
    apply ae_all_iff.mpr
    intro u
    by_cases he : ∃ x, x ≠ 0 ∧ Mode A G u x
    · obtain ⟨x, hx, hm⟩ := he
      obtain ⟨b, hb⟩ : A.Nonempty := by
        by_contra h
        exact hx (funext fun j => hm.2 j fun hj => h ⟨j, hj⟩)
      filter_upwards [ae_dot_ne hS hx] with r hrx
      intro y hy hn
      have hcy := hr.coord hn hy b hb
      rw [hr.multiple hm hx hn b hb, dotProduct_smul, smul_eq_mul]
      exact mul_ne_zero (div_ne_zero hcy (hr.coord hm hx b hb)) hrx
    · filter_upwards with r
      exact fun x hx hm => (he ⟨x, hx, hm⟩).elim
  filter_upwards [hf] with r hr'
  exact fun u x hx hm => hr' ⟨u, hm.root hx⟩ x hx hm

private lemma ae_clean (hS : 0 < S) (A : Finset (Fin S)) :
    ∀ i ∉ A, ∀ᵐ G ∂gaussMat S, Clean A i G := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro i hi
    have hr : ∀ᵐ G ∂gaussMat S, Regular A G := by
      unfold Regular
      exact ae_all_iff.mpr fun b => ae_all_iff.mpr fun hb =>
        ih (A.erase b) (Finset.erase_ssubset hb) b (Finset.notMem_erase _ _)
    apply ae_refresh (rowLaw S) i (Clean A i) (clean_meas A i)
    filter_upwards [hr] with G hG
    filter_upwards [ae_avoid_modes hS hG] with r hr'
    rintro ⟨u, x, hx, hm, he⟩
    have hmode : Mode A G u x := by
      refine ⟨?_, hm.2⟩
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa only [ite_eq_right hji] using hm.1 j hj
    exact hr' u x hx hmode (by simpa using he)

private lemma ae_generic (hS : 0 < S) (A : Finset (Fin S)) :
    ∀ᵐ G ∂gaussMat S, Regular A G ∧ ∀ i ∉ A, Clean A i G := by
  apply Filter.Eventually.and
  · unfold Regular
    exact ae_all_iff.mpr fun b => ae_all_iff.mpr fun _ =>
      ae_clean hS (A.erase b) b (Finset.notMem_erase _ _)
  · exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ae_clean hS A i hi

private def sg (d : Bool) : ℝ := if d then 1 else -1

private def flipG (d : Signs S) (G : Mat S) : Mat S :=
  fun i j => sg (d i) * sg (d j) * G i j

private lemma entry_symm (a b : Bool) :
    MeasurePreserving (fun z => sg a * sg b * z) (entryLaw S) (entryLaw S) := by
  refine ⟨by fun_prop, ?_⟩
  cases a <;> cases b <;> simp [sg, entryLaw, gaussianReal_map_neg]

private lemma flip_preserving (d : Signs S) :
    MeasurePreserving (flipG d) (gaussMat S) (gaussMat S) := by
  exact measurePreserving_pi (fun _ => rowLaw S) (fun _ => rowLaw S)
    (f := fun i r j => sg (d i) * sg (d j) * r j)
    (fun i => measurePreserving_pi (fun _ => entryLaw S) (fun _ => entryLaw S)
      (f := fun j z => sg (d i) * sg (d j) * z) (fun j => entry_symm (d i) (d j)))

private lemma sg_cancel (d : Bool) (x : ℝ) : sg d * (sg d * x) = x := by
  cases d <;> simp [sg]

private def Fits (A : Finset (Fin S)) (G : Mat S) (d : Signs S) (x : Vec S) : Prop :=
  (∀ i ∈ A, 0 ≤ sg (d i) * x i) ∧ ∀ i ∉ A, sg (d i) * (G i ⬝ᵥ x) ≤ 0

private lemma unflip {K : ℝ} {d : Signs S} (h : flipG d G ∈ hit K A) :
    ∃ u x, x ≠ 0 ∧ Mode A G u x ∧ 1 ≤ K * u ∧ Fits A G d x := by
  obtain ⟨u, y, hy, hm, hu, hp, hn⟩ := h
  let x : Vec S := fun i => sg (d i) * y i
  have he (i : Fin S) : G i ⬝ᵥ x = sg (d i) * (flipG d G i ⬝ᵥ y) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [flipG, x]
    cases hdi : d i <;> simp [sg]
  refine ⟨u, x, ?_, ⟨?_, ?_⟩, hu, ⟨?_, ?_⟩⟩
  · intro hx
    apply hy
    funext j
    calc
      y j = sg (d j) * x j := (sg_cancel _ _).symm
      _ = 0 := by rw [hx, Pi.zero_apply, mul_zero]
  · intro i hi
    rw [he, hm.1 i hi]
    dsimp [x]
    ring
  · intro i hi
    simp [x, hm.2 i hi]
  · intro i hi
    change 0 ≤ sg (d i) * (sg (d i) * y i)
    rw [sg_cancel]
    exact hp i hi
  · intro i hi
    rw [he, sg_cancel]
    exact hn i hi

private lemma sg_unique {a b : Bool} {v c : ℝ} (hc : 0 < c) (hv : v ≠ 0)
    (ha : 0 ≤ sg a * v) (hb : 0 ≤ sg b * (c * v)) : a = b := by
  have ht : 0 ≤ sg b * v := by
    rw [mul_left_comm] at hb
    exact nonneg_of_mul_nonneg_right hb hc
  cases a <;> cases b <;> simp [sg] at ha ht ⊢ <;> exact hv (le_antisymm (by assumption) (by assumption))

private lemma fits_unique (hr : Regular A G) (ho : ∀ i ∉ A, Clean A i G)
    {d e : Signs S} (hx : x ≠ 0) (hm : Mode A G u x) (hd : Fits A G d x)
    (hy : y ≠ 0) (hn : Mode A G u y) (he : Fits A G e y)
    (b : Fin S) (hb : b ∈ A) (heq : d b = e b) : d = e := by
  let c := y b / x b
  have hc : 0 < c := by
    have h1 := hd.1 b hb
    have h2 := he.1 b hb
    rw [← heq] at h2
    have h3 := hr.coord hm hx b hb
    have h4 := hr.coord hn hy b hb
    cases h : d b <;> rw [h] at h1 h2 <;> simp [sg] at h1 h2
    · exact div_pos_of_neg_of_neg (lt_of_le_of_ne h2 h4) (lt_of_le_of_ne h1 h3)
    · exact div_pos (lt_of_le_of_ne h2 (Ne.symm h4)) (lt_of_le_of_ne h1 (Ne.symm h3))
  have hyx : y = c • x := hr.multiple hm hx hn b hb
  funext i
  by_cases hi : i ∈ A
  · have h := he.1 i hi
    rw [hyx, Pi.smul_apply, smul_eq_mul] at h
    exact sg_unique hc (hr.coord hm hx i hi) (hd.1 i hi) h
  · have hz : G i ⬝ᵥ x ≠ 0 := fun h => ho i hi ⟨u, x, hx, hm, h⟩
    have h := he.2 i hi
    rw [hyx, dotProduct_smul, smul_eq_mul] at h
    apply sg_unique hc (neg_ne_zero.mpr hz)
    · rw [mul_neg, neg_nonneg]
      exact hd.2 i hi
    · rw [mul_neg, mul_neg, neg_nonneg]
      exact h

private def orbitEvent (K : ℝ) (A : Finset (Fin S)) : Set (Mat S) :=
  ⋃ d : Signs S, flipG d ⁻¹' hit K A

private lemma orbit_count (K : ℝ) (hA : A.Nonempty)
    (hr : Regular A G) (ho : ∀ i ∉ A, Clean A i G) :
    (∑ d : Signs S, (flipG d ⁻¹' hit K A).indicator (1 : Mat S → ℝ) G) ≤
      (orbitEvent K A).indicator (fun _ => 2 * (S : ℝ)) G := by
  classical
  by_cases hg : G ∈ orbitEvent K A
  · rw [Set.indicator_of_mem hg]
    let T := Finset.univ.filter (fun d : Signs S => G ∈ flipG d ⁻¹' hit K A)
    obtain ⟨b, hb⟩ := hA
    have hw (d : T) : ∃ u x, x ≠ 0 ∧ Mode A G u x ∧ 1 ≤ K * u ∧ Fits A G d x :=
      unflip (K := K) (A := A) (G := G) (d := d.val) (Finset.mem_filter.mp d.property).2
    choose l v hv hm _ hf using hw
    let f : T → Bool × ↥(spec A G) := fun d => (d.val b, ⟨l d, (hm d).root (hv d)⟩)
    have hi : Function.Injective f := by
      intro d e h
      have hb' : d.val b = e.val b := congrArg Prod.fst h
      have hl : l d = l e := congrArg (fun z : Bool × ↥(spec A G) => z.2.val) h
      exact Subtype.ext (fits_unique hr ho (hv d) (hm d) (hf d) (hv e)
        (hl.symm ▸ hm e) (hf e) b hb hb')
    have ht : T.card ≤ 2 * S := by
      have hh := Fintype.card_le_of_injective f hi
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hh
      exact hh.trans (Nat.mul_le_mul_left 2 (spec_card A G))
    simp only [Set.indicator, Pi.one_apply, Finset.sum_boole]
    change (T.card : ℝ) ≤ 2 * S
    exact_mod_cast ht
  · rw [Set.indicator_of_notMem hg]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro d _
    have hd : G ∉ flipG d ⁻¹' hit K A := fun h => hg (mem_iUnion.mpr ⟨d, h⟩)
    exact Set.indicator_of_notMem hd _

private lemma support_prob (hS : 0 < S) (K : ℝ) (hA : A.Nonempty) :
    (2 : ℝ) ^ S * (gaussMat S).real (hit K A) ≤
      2 * (S : ℝ) * (gaussMat S).real (orbitEvent K A) := by
  let μ := gaussMat S
  let E := fun d : Signs S => flipG d ⁻¹' hit K A
  have hm (d) : MeasurableSet (E d) := (hit_meas K A).preimage (flip_preserving d).measurable
  have hU : MeasurableSet (orbitEvent K A) := MeasurableSet.iUnion hm
  let F := fun d => (E d).indicator (1 : Mat S → ℝ)
  have hi (d) : Integrable (F d) μ := (integrable_const (1 : ℝ)).indicator (hm d)
  have he (d) : ∫ G, F d G ∂μ = μ.real (hit K A) :=
    (integral_indicator_one (hm d)).trans
      ((flip_preserving d).measureReal_preimage (hit_meas K A).nullMeasurableSet)
  calc
    _ = ∫ G, ∑ d : Signs S, F d G ∂μ := by
      rw [integral_finsetSum _ (fun d _ => hi d)]
      simp [he, Signs, μ]
    _ ≤ ∫ G, (orbitEvent K A).indicator (fun _ => 2 * (S : ℝ)) G ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun d _ => hi d))
        ((integrable_const _).indicator hU)
      filter_upwards [ae_generic hS A] with G hG
      exact orbit_count K hA hG.1 hG.2
    _ = _ := by rw [integral_indicator_const _ hU, smul_eq_mul, mul_comm]

private lemma homog_subset {K : ℝ} (hK : 0 < K) :
    {G : Mat S | Homog K (Matrix.of G)} ⊆ ⋃ A : Finset (Fin S), hit K A := by
  rintro G ⟨s, hs, x, hx, he⟩
  let t := s * K
  change ∀ i, x i = max 0 (t * (G i ⬝ᵥ x)) at he
  have hn (i) : 0 ≤ x i := (le_max_left _ _).trans_eq (he i).symm
  have ht : 0 < t := by
    have ht0 : 0 ≤ t := mul_nonneg hs.1 hK.le
    apply lt_of_le_of_ne ht0
    intro hz
    apply hx
    funext i
    rw [Pi.zero_apply, he i, ← hz, zero_mul, max_self]
  let A := Finset.univ.filter fun i => 0 < x i
  have ha (i) : i ∈ A ↔ 0 < x i := by simp [A]
  have hz (i) (hi : i ∉ A) : x i = 0 :=
    le_antisymm (le_of_not_gt (mt (ha i).mpr hi)) (hn i)
  apply mem_iUnion.mpr
  refine ⟨A, 1 / t, x, hx, ⟨?_, hz⟩, ?_, fun i _ => hn i, ?_⟩
  · intro i hi
    have hxi := (ha i).mp hi
    have heq : x i = t * (G i ⬝ᵥ x) := by
      rcases max_choice 0 (t * (G i ⬝ᵥ x)) with h | h
      · exact (hxi.ne' ((he i).trans h)).elim
      · exact (he i).trans h
    rw [heq, ← mul_assoc, div_mul_cancel₀ _ ht.ne', one_mul]
  · rw [← mul_div_assoc, mul_one, le_div_iff₀ ht, one_mul]
    exact mul_le_of_le_one_left hK.le hs.2
  · intro i hi
    have hv : t * (G i ⬝ᵥ x) ≤ 0 := (le_max_right _ _).trans_eq ((he i).symm.trans (hz i hi))
    exact nonpos_of_mul_nonpos_right hv ht

private lemma exp_support_sum (S : ℕ) (a : ℝ) :
    (∑ A : Finset (Fin S), Real.exp (4 * (a - 1 / 2) * ((A.card : ℝ) - a * S))) ≤
      (2 : ℝ) ^ S * Real.exp (-2 * (a - 1 / 2) ^ 2 * S) := by
  let d := a - 1 / 2
  let h := 4 * d
  have base : (1 + Real.exp h) * Real.exp (-h * a) ≤ 2 * Real.exp (-2 * d ^ 2) := by
    calc
      _ = 2 * Real.cosh (h / 2) * Real.exp (h / 2 - h * a) := by
        rw [Real.cosh_eq]
        have e1 : Real.exp (h / 2) * Real.exp (h / 2 - h * a) =
            Real.exp h * Real.exp (-h * a) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        have e2 : Real.exp (-(h / 2)) * Real.exp (h / 2 - h * a) = Real.exp (-h * a) := by
          rw [← Real.exp_add]
          congr 1
          ring
        linarith only [e1, e2]
      _ ≤ 2 * Real.exp ((h / 2) ^ 2 / 2) * Real.exp (h / 2 - h * a) := by
        gcongr
        exact Real.cosh_le_exp_half_sq _
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        have he : (h / 2) ^ 2 / 2 + (h / 2 - h * a) = -2 * d ^ 2 := by
          dsimp [h, d]
          ring
        rw [he]
  have hsum : (∑ A : Finset (Fin S), Real.exp h ^ A.card) = (1 + Real.exp h) ^ S := by
    simpa using (Finset.prod_one_add (f := fun _ : Fin S => Real.exp h) Finset.univ).symm
  calc
    _ = ∑ A : Finset (Fin S), Real.exp h ^ A.card * Real.exp (-h * a) ^ S := by
      apply Finset.sum_congr rfl
      intro A _
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      change Real.exp (h * _) = _
      congr 1
      ring
    _ = ((1 + Real.exp h) * Real.exp (-h * a)) ^ S := by
      rw [← Finset.sum_mul, hsum, mul_pow]
    _ ≤ (2 * Real.exp (-2 * d ^ 2)) ^ S := pow_le_pow_left₀ (by positivity) base _
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_comm (S : ℝ)]

theorem homog_prob {S : ℕ} (hS : 0 < S) {K a p : ℝ} (hK : 0 < K) (ha : 1 / 2 ≤ a) (hp0 : 0 ≤ p)
    (hp : ∀ A : Finset (Fin S), A.Nonempty → (A.card : ℝ) ≤ a * S →
      (gaussMat S).real {G | ∃ t ∈ Set.Icc (0 : ℝ) K,
        ((1 : Matrix A A ℝ) - t • (Matrix.of G).submatrix Subtype.val Subtype.val).det = 0} ≤ p) :
    (gaussMat S).real {G | Homog K (Matrix.of G)} ≤ 2 * S * (p + Real.exp (-2 * (a - 1 / 2) ^ 2 * S)) := by
  let w := fun A : Finset (Fin S) => Real.exp (4 * (a - 1 / 2) * ((A.card : ℝ) - a * S))
  have per (A : Finset (Fin S)) :
      (2 : ℝ) ^ S * (gaussMat S).real (hit K A) ≤ 2 * (S : ℝ) * (p + w A) := by
    have hw : 0 ≤ w A := (Real.exp_pos _).le
    by_cases hA : A.Nonempty
    · apply (support_prob hS K hA).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hsmall : (A.card : ℝ) ≤ a * S
      · refine le_trans ?_ (le_add_of_nonneg_right hw)
        apply le_trans _ (hp A hA hsmall)
        refine measureReal_mono ?_ (measure_ne_top (gaussMat S) _)
        intro G hg
        obtain ⟨d, hd⟩ := mem_iUnion.mp hg
        obtain ⟨u, x, hx, hm, hu, _⟩ := unflip (K := K) (A := A) (G := G) (d := d) hd
        exact hm.singular hK hu hx
      · apply measureReal_le_one.trans
        apply le_trans _ (le_add_of_nonneg_left hp0)
        exact Real.one_le_exp_iff.mpr
          (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ha))
            (sub_nonneg.mpr (le_of_not_ge hsmall)))
    · have he : hit K A = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro G ⟨u, x, hx, hm, _⟩
        exact hx (funext fun i => hm.2 i (fun hi => hA ⟨i, hi⟩))
      rw [he, measureReal_empty, mul_zero]
      positivity
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 ^ S by positivity)
  calc
    _ ≤ (2 : ℝ) ^ S * ∑ A : Finset (Fin S), (gaussMat S).real (hit K A) := by
      exact mul_le_mul_of_nonneg_left ((measureReal_mono (homog_subset hK)).trans
        (measureReal_iUnion_fintype_le (hit K))) (by positivity)
    _ ≤ ∑ A : Finset (Fin S), 2 * (S : ℝ) * (p + w A) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun A _ => per A
    _ = 2 * (S : ℝ) * (2 ^ S * p + ∑ A : Finset (Fin S), w A) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp [Fintype.card_finset]
    _ ≤ 2 * (S : ℝ) * (2 ^ S * p + 2 ^ S * Real.exp (-2 * (a - 1 / 2) ^ 2 * S)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (exp_support_sum S a) _) (by positivity)
    _ = _ := by ring

theorem homog_nonvacuous : ∃ G : Fin 1 → Fin 1 → ℝ, Homog 1 (Matrix.of G) ∧ ∃ G' : Fin 1 → Fin 1 → ℝ, ¬ Homog 1 (Matrix.of G') := by
  refine ⟨fun _ _ => 1, ⟨1, ⟨zero_le_one, le_rfl⟩, fun _ => 1, ?_, ?_⟩, fun _ _ => 0, ?_⟩
  · intro h
    exact one_ne_zero (congrFun h 0)
  · intro i
    simp [Matrix.mulVec, dotProduct]
  · rintro ⟨s, _, x, hx, he⟩
    exact hx (funext fun i => by simpa [Matrix.mulVec, dotProduct] using he i)

end

end LVUnique
