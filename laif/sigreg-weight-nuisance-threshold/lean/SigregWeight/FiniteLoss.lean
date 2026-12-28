import SigregWeight.Main

/-!
# Theorems 1 and 2 for every measurable encoder with a finite loss

A finite loss means that the invariance term is integrable, for a penalty that is integrable (`integrable_loss_iff`);
the normality test is bounded. For a law of the scene without atoms this does not give second moments of the embedding:
the part that depends on the scene alone cancels in the invariance term and can have heavy tails.

* `diff_memLp`: if the invariance term is integrable, differences of two views of a scene have second moments.
* `exists_shift`: the encoder has second moments after a function of the scene is subtracted.
* `one_test_per_view_finite_loss`, `one_test_all_views_finite_loss` and variants: Theorems 1 and 2, scenes without atoms.
* `admissible_of_integrable_inv`: for finite data a finite loss gives second moments.
* `heavyEnc`: an encoder with a finite loss and without a first moment, to which the theorems are applied.

If all views are global, the map for local views does not occur in the loss, so nothing is assumed on it.
-/

open MeasureTheory ProbabilityTheory Finset

namespace SigregWeight

/-! ## Differences of views -/

/-- The maps that occur in the loss: if all views are global, the map for local views is replaced. -/
def used {α : Type*} (G V : ℕ) (h : Bool → α) : Bool → α := fun b => if G < V then h b else h true

theorem used_ty {α : Type*} {G V : ℕ} (hG : G ≤ V) (h : Bool → α) (v : Fin V) :
    used G V h (ty G v) = h (ty G v) := by
  unfold used
  split_ifs with hl
  · rfl
  · have : ty G v = true := decide_eq_true (by have := v.isLt; omega)
    rw [this]

/-- Two different views, the first one global, the second one local if there are local views. -/
theorem exists_two {G V : ℕ} (hG0 : 0 < G) (hV : 2 ≤ V) :
    ∃ v v' : Fin V, v ≠ v' ∧ ty G v = true ∧ ∀ {α : Type*} (h : Bool → α), used G V h (ty G v') = used G V h false := by
  by_cases hl : G < V
  · refine ⟨⟨0, by omega⟩, ⟨G, hl⟩, fun e => hG0.ne (congrArg Fin.val e), decide_eq_true hG0, fun h => ?_⟩
    have : ty G (⟨G, hl⟩ : Fin V) = false := decide_eq_false (lt_irrefl G)
    rw [this]
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun e => zero_ne_one (congrArg Fin.val e), decide_eq_true hG0, fun h => ?_⟩
    simp only [used, if_neg hl]

/-- If the invariance term is integrable, the difference of two views of one scene has second moments. -/
theorem diff_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G N V d : ℕ} (hd : 0 < d)
    {x : Ω → Fin N × Fin V → E d} (hx : ∀ m, Measurable fun ω => x ω m) (hi : Integrable (fun ω => inv G (x ω)) P)
    (k : Fin N) (v v' : Fin V) : MemLp (fun ω => x ω (k, v) - x ω (k, v')) 2 P := by
  have hN' : (N : ℝ) ≠ 0 := by have := k.isLt; exact_mod_cast (by omega : N ≠ 0)
  have hV' : (V : ℝ) ≠ 0 := by have := v.isLt; exact_mod_cast (by omega : V ≠ 0)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hs : Integrable (fun ω => ∑ m, ‖x ω m - center G (fun v => x ω (m.1, v))‖ ^ 2) P := by
    refine (hi.mul_const (N * V * d : ℝ)).congr (ae_of_all _ fun ω => ?_)
    exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hN' hV') hd')
  have hc : ∀ m : Fin N × Fin V, Measurable fun ω => x ω m - center G (fun v => x ω (m.1, v)) := fun m => by
    have h1 : Measurable fun ω => ∑ v : Fin V with v.val < G, x ω (m.1, v) := Finset.measurable_sum _ fun v _ => hx _
    have h2 : Measurable fun ω => (G : ℝ)⁻¹ • ∑ v : Fin V with v.val < G, x ω (m.1, v) := h1.const_smul (G : ℝ)⁻¹
    exact (hx m).sub h2
  have hq : ∀ m : Fin N × Fin V, MemLp (fun ω => x ω m - center G (fun v => x ω (m.1, v))) 2 P := fun m => by
    refine (memLp_two_iff_integrable_sq_norm (hc m).aestronglyMeasurable).2 ?_
    refine hs.mono' ((hc m).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact single_le_sum (f := fun m => ‖x ω m - center G (fun v => x ω (m.1, v))‖ ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ m)
  have e : (fun ω => x ω (k, v) - x ω (k, v')) = (fun ω => x ω (k, v) - center G (fun v => x ω (k, v)))
      - fun ω => x ω (k, v') - center G (fun v => x ω (k, v)) :=
    funext fun ω => (sub_sub_sub_cancel_right _ _ _).symm
  rw [e]
  exact (hq (k, v)).sub (hq (k, v'))

/-! ## Scenes without atoms -/

section Atomless

variable {𝓢 𝓤 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓤] {ρ : Measure 𝓢} {ν : Measure 𝓤}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {G V N d : ℕ} {h : Bool → 𝓢 × 𝓤 → E d}

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] in
/-- With an integrable penalty the loss is finite if and only if the invariance term is integrable. -/
theorem integrable_loss_iff (lam : ℝ) {pen : (Fin N × Fin V → E d) → ℝ}
    (hpen : Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => pen (viewsC G h p.1 p.2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν))) :
    Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h p.1 p.2) + lam * pen (viewsC G h p.1 p.2))
        ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ↔
      Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h p.1 p.2))
        ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) := by
  refine ⟨fun hi => ?_, fun hi => hi.add (hpen.const_mul lam)⟩
  refine (hi.sub (hpen.const_mul lam)).congr (ae_of_all _ fun p => ?_)
  exact add_sub_cancel_right _ _

/-- The normality test on all views is integrable for every measurable encoder. -/
theorem integrable_test (hN0 : 0 < N) (hV0 : 0 < V) {ι : Type*} [Fintype ι] (ϑ : Measure (E d))
    [IsProbabilityMeasure ϑ] (t w : ι → ℝ) (hm : ∀ b, Measurable (h b)) :
    Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) =>
      test (M := Fin N × Fin V) ϑ t w (viewsC G h p.1 p.2)) ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) := by
  have : Nonempty (Fin N × Fin V) := ⟨(⟨0, hN0⟩, ⟨0, hV0⟩)⟩
  simp_rw [test_eq]
  exact (int_quad (kc_cont ϑ t w) (kc_cont ϑ t _) (kc_bdd ϑ t w) (kc_bdd ϑ t _) _ _
    (z := fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => viewsC G h p.1 p.2) fun m => viewsC_meas hm m).1

/-- If differences of a global and a local view of a scene have second moments, so has the encoder minus the local
embedding of the scene with one fixed nuisance. -/
theorem shift_of_diff (hm : ∀ b, Measurable (h b))
    (hf2 : MemLp (fun q : 𝓢 × 𝓤 × 𝓤 => h true (q.1, q.2.1) - h false (q.1, q.2.2)) 2 (ρ.prod (ν.prod ν))) :
    ∃ a : 𝓢 → E d, AdmissibleC ρ ν (shift a h) := by
  let f : 𝓢 × 𝓤 × 𝓤 → E d := fun q => h true (q.1, q.2.1) - h false (q.1, q.2.2)
  have hf : Measurable f := Sm_meas hm true false
  have hfi : Integrable (fun q => ‖f q‖ ^ 2) (ρ.prod (ν.prod ν)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf2
  have m1 : MeasurePreserving (fun q : 𝓤 × (𝓢 × 𝓤) => (q.2.1, q.2.2, q.1)) (ν.prod (ρ.prod ν)) (ρ.prod (ν.prod ν)) := by
    have a1 : MeasurePreserving (Prod.swap : 𝓤 × (𝓢 × 𝓤) → (𝓢 × 𝓤) × 𝓤) (ν.prod (ρ.prod ν)) ((ρ.prod ν).prod ν) :=
      Measure.measurePreserving_swap
    exact (measurePreserving_prodAssoc ρ ν ν).comp a1
  have m2 : MeasurePreserving (fun q : 𝓤 × (𝓢 × 𝓤) => (q.2.1, q.1, q.2.2)) (ν.prod (ρ.prod ν)) (ρ.prod (ν.prod ν)) := by
    have a1 : MeasurePreserving (Prod.swap : 𝓤 × 𝓤 → 𝓤 × 𝓤) (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
    exact ((MeasurePreserving.id ρ).prod a1).comp m1
  have h1 : ∀ᵐ u ∂ν, Integrable (fun p : 𝓢 × 𝓤 => ‖f (p.1, p.2, u)‖ ^ 2) (ρ.prod ν) :=
    (m1.integrable_comp_of_integrable hfi).prod_right_ae
  have h2 : ∀ᵐ u ∂ν, Integrable (fun p : 𝓢 × 𝓤 => ‖f (p.1, u, p.2)‖ ^ 2) (ρ.prod ν) :=
    (m2.integrable_comp_of_integrable hfi).prod_right_ae
  obtain ⟨u1, hu1⟩ := h2.exists
  have h3 : ∀ᵐ u ∂ν, Integrable (fun s : 𝓢 => ‖f (s, u1, u)‖ ^ 2) ρ := hu1.prod_left_ae
  obtain ⟨u0, hu0, hu0'⟩ := (h1.and h3).exists
  have g1 : MemLp (fun p : 𝓢 × 𝓤 => f (p.1, p.2, u0)) 2 (ρ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm (hf.comp (measurable_fst.prodMk
      (measurable_snd.prodMk measurable_const))).aestronglyMeasurable).2 hu0
  have g2 : MemLp (fun p : 𝓢 × 𝓤 => f (p.1, u1, p.2)) 2 (ρ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm (hf.comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd))).aestronglyMeasurable).2 hu1
  have g3 : MemLp (fun s : 𝓢 => f (s, u1, u0)) 2 ρ :=
    (memLp_two_iff_integrable_sq_norm (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).2 hu0'
  refine ⟨fun s => h false (s, u0), fun b => (hm b).sub ((hm false).comp (measurable_fst.prodMk measurable_const)),
    fun b => ?_⟩
  cases b
  · have e : shift (fun s => h false (s, u0)) h false
        = (fun p : 𝓢 × 𝓤 => f (p.1, u1, u0)) - fun p : 𝓢 × 𝓤 => f (p.1, u1, p.2) :=
      funext fun p => (sub_sub_sub_cancel_left _ _ _).symm
    rw [e]
    exact (g3.comp_fst ν).sub g2
  · exact g1

/-- **The reduction.** If the invariance term is integrable, the maps that occur in the loss have second moments after a
function of the scene is subtracted. -/
theorem exists_shift (hN0 : 0 < N) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d) (hm : ∀ b, Measurable (h b))
    (hinv : Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h p.1 p.2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν))) :
    ∃ g : Bool → 𝓢 × 𝓤 → E d, (∀ v : Fin V, g (ty G v) = h (ty G v)) ∧ (∀ b, Measurable (g b)) ∧
      (AdmissibleC ρ ν h → AdmissibleC ρ ν g) ∧ ∃ a : 𝓢 → E d, AdmissibleC ρ ν (shift a g) := by
  obtain ⟨v, v', hne, hv, hv'⟩ := exists_two (V := V) hG0 hV
  have gm : ∀ b, Measurable (used G V h b) := fun b => by unfold used; split_ifs <;> exact hm _
  refine ⟨used G V h, used_ty hG h, gm, fun ha => ⟨gm, fun b => by unfold used; split_ifs <;> exact ha.sq _⟩, ?_⟩
  refine shift_of_diff gm ?_
  let k : Fin N := ⟨0, hN0⟩
  have hk : ((k, v) : Fin N × Fin V) ≠ (k, v') := fun e => hne (Prod.mk.inj e).2
  have hD := diff_memLp hd (fun m => viewsC_meas hm m) hinv k v v'
  have m := mp_same ρ ν k hk
  rw [← m.map_eq]
  refine (memLp_map_measure_iff (Sm_meas gm true false).aestronglyMeasurable m.measurable.aemeasurable).2 ?_
  have e : ((fun q : 𝓢 × 𝓤 × 𝓤 => used G V h true (q.1, q.2.1) - used G V h false (q.1, q.2.2)) ∘
      fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => (p.1 k, p.2 (k, v), p.2 (k, v')))
      = fun p => viewsC G h p.1 p.2 (k, v) - viewsC G h p.1 p.2 (k, v') := funext fun p => by
    simp only [Function.comp, viewsC]
    rw [← hv' h, ← hv, used_ty hG, used_ty hG]
  rw [e]
  exact hD

/-- **Theorem 1, law of the scene without atoms, finite loss, general penalty.** `h` is measurable and its invariance
term is integrable. `F` is one function of the `N` embeddings of a view, integrable for the law of the embeddings of
each view. The invariant encoder `h'` has a finite loss, and second moments if `h` has them. -/
theorem one_test_per_view_finite_loss [StandardBorelSpace 𝓢] [NullSingletonClass ρ] (hN0 : 0 < N) (hG0 : 0 < G)
    (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) (F : (Fin N → E d) → ℝ)
    (hm : ∀ b, Measurable (h b))
    (hinv : Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h p.1 p.2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)))
    (hF : ∀ v : Fin V, Integrable F (Measure.pi fun _ : Fin N => (ρ.prod ν).map (h (ty G v))))
    (hni : ¬ InvariantC ρ ν G V h) :
    ∃ h' : Bool → 𝓢 × 𝓤 → E d, (∀ b, Measurable (h' b)) ∧ (AdmissibleC ρ ν h → AdmissibleC ρ ν h') ∧
      InvariantC ρ ν G V h' ∧
      Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h' p.1 p.2)
        + lam * perView (V := V) F (viewsC G h' p.1 p.2)) ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ∧
      lossC ρ ν G lam (perView (V := V) F) h' < lossC ρ ν G lam (perView (V := V) F) h := by
  obtain ⟨g, hgh, gm, ga, a, hg⟩ := exists_shift hN0 hG0 hG hV hd hm hinv
  have gni : ¬ InvariantC ρ ν G V g := by unfold InvariantC at hni ⊢; simpa only [hgh] using hni
  obtain ⟨φ, hφ, h2, hi, hl⟩ := one_test_per_view_atomless_aux hG0 hG hV hN0 hd hlam F gm hg
    (fun v => by rw [hgh]; exact hF v) gni
  have e : lossC ρ ν G lam (perView (N := N) (V := V) F) g = lossC ρ ν G lam (perView (V := V) F) h := by
    unfold lossC viewsC; simp only [hgh]
  rw [e] at hl
  exact ⟨fun _ p => φ p.1, fun _ => hφ.comp measurable_fst, fun ha => fun_admissible hφ (h2 (ga ha)), fun_invariant φ,
    hi, hl⟩

/-- **Theorem 1, law of the scene without atoms, finite loss**, one normality test per view, every `lam > 0`. -/
theorem one_test_per_view_sigreg_finite_loss [StandardBorelSpace 𝓢] [NullSingletonClass ρ] {ι : Type*} [Fintype ι]
    (hN0 : 0 < N) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d) (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ]
    (t w : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) (hm : ∀ b, Measurable (h b))
    (hinv : Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h p.1 p.2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)))
    (hni : ¬ InvariantC ρ ν G V h) :
    ∃ h' : Bool → 𝓢 × 𝓤 → E d, (∀ b, Measurable (h' b)) ∧ (AdmissibleC ρ ν h → AdmissibleC ρ ν h') ∧
      InvariantC ρ ν G V h' ∧
      Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h' p.1 p.2)
        + lam * perView (V := V) (test (M := Fin N) ϑ t w) (viewsC G h' p.1 p.2))
        ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ∧
      lossC ρ ν G lam (perView (V := V) (test (M := Fin N) ϑ t w)) h'
        < lossC ρ ν G lam (perView (V := V) (test (M := Fin N) ϑ t w)) h := by
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  refine one_test_per_view_finite_loss hN0 hG0 hG hV hd hlam _ hm hinv (fun v => ?_) hni
  have : IsProbabilityMeasure ((ρ.prod ν).map (h (ty G v))) := inferInstance
  have e : test (M := Fin N) ϑ t w = fun z => quad (kc ϑ t w) (kc ϑ t fun j => w j * gauss (t j))
      (Fintype.card (Fin N)) (Fintype.card (Fin N) * ∑ j, w j * gauss (t j) ^ 2) z := funext fun z => test_eq ϑ t w z
  rw [e]
  exact (int_quad (kc_cont ϑ t w) (kc_cont ϑ t _) (kc_bdd ϑ t w) (kc_bdd ϑ t _) _ _
    (z := fun (z : Fin N → E d) k => z k) fun k => measurable_pi_apply k).1

/-- **Theorem 2, law of the scene without atoms, finite loss**, uniform directions, general condition. `h` is measurable
and its invariance term is integrable. The invariant encoder `h'` has a finite loss, and second moments if `h` has them. -/
theorem one_test_all_views_finite_loss [StandardBorelSpace 𝓢] [NullSingletonClass ρ] {ι : Type*} [Fintype ι]
    (hN0 : 0 < N) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hcond : lam * curv t w ≤ min (((G : ℝ) - 2 + V / G) / (G * (V - 1))) (1 / ((V : ℝ) - 1)))
    (hm : ∀ b, Measurable (h b))
    (hinv : Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h p.1 p.2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)))
    (hni : ¬ InvariantC ρ ν G V h) :
    ∃ h' : Bool → 𝓢 × 𝓤 → E d, (∀ b, Measurable (h' b)) ∧ (AdmissibleC ρ ν h → AdmissibleC ρ ν h') ∧
      InvariantC ρ ν G V h' ∧
      Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h' p.1 p.2)
        + lam * test (M := Fin N × Fin V) (sphereLaw d) t w (viewsC G h' p.1 p.2))
        ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ∧
      lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h'
        < lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h := by
  have hV2 : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hV1 : (0 : ℝ) < V - 1 := by linarith
  have hg' : (0 : ℝ) < G := by exact_mod_cast hG0
  obtain ⟨g, hgh, gm, ga, a, hg⟩ := exists_shift hN0 hG0 hG hV hd hm hinv
  have gni : ¬ InvariantC ρ ν G V g := by unfold InvariantC at hni ⊢; simpa only [hgh] using hni
  obtain ⟨φ, hφ, h2, hi, hl⟩ := one_test_all_views_atomless_shift (N := N) hN0 hG0 hG hV hd
    (sphereLaw_isDirectionLaw hd) t hw hlam ((le_div_iff₀ (mul_pos hg' hV1)).1 (hcond.trans (min_le_left _ _)))
    (Or.inr ((le_div_iff₀ hV1).1 (hcond.trans (min_le_right _ _)))) gm hg gni
  have e : lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) g
      = lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h := by
    unfold lossC viewsC; simp only [hgh]
  rw [e] at hl
  exact ⟨fun _ p => φ p.1, fun _ => hφ.comp measurable_fst, fun ha => fun_admissible hφ (h2 (ga ha)), fun_invariant φ,
    hi, hl⟩

/-- For at most half of the views global the general condition is `x ≤ 1 / (V - 1)`. -/
theorem cond_half (hG0 : 0 < G) (hG : 2 * G ≤ V) {x : ℝ} (hx : x ≤ 1 / ((V : ℝ) - 1)) :
    x ≤ min (((G : ℝ) - 2 + V / G) / (G * (V - 1))) (1 / ((V : ℝ) - 1)) := by
  have hg : (1 : ℝ) ≤ G := by exact_mod_cast hG0
  have hgv : 2 * (G : ℝ) ≤ V := by exact_mod_cast hG
  have hV1 : (0 : ℝ) < V - 1 := by linarith
  refine le_min ?_ hx
  rw [le_div_iff₀ (mul_pos (by linarith) hV1)]
  have h2 : 2 ≤ (V : ℝ) / G := (le_div_iff₀ (by linarith)).2 hgv
  have h3 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hV1).1 hx) (show (0 : ℝ) ≤ G by linarith)
  linarith

/-- For only global views the general condition is `x ≤ 1 / V`. -/
theorem cond_global (hV : 2 ≤ V) {x : ℝ} (hx : x ≤ 1 / (V : ℝ)) :
    x ≤ min (((V : ℝ) - 2 + V / V) / (V * (V - 1))) (1 / ((V : ℝ) - 1)) := by
  have hv : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hV1 : (0 : ℝ) < V - 1 := by linarith
  refine le_min ?_ (hx.trans (one_div_le_one_div_of_le hV1 (by linarith)))
  rw [le_div_iff₀ (mul_pos (by linarith) hV1), div_self (by linarith)]
  have h3 := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith)).1 hx) hV1.le
  linarith

/-- **Theorem 2, law of the scene without atoms, finite loss**, at most half of the views global. -/
theorem one_test_all_views_half_finite_loss [StandardBorelSpace 𝓢] [NullSingletonClass ρ] {ι : Type*} [Fintype ι]
    (hN0 : 0 < N) (hG0 : 0 < G) (hG : 2 * G ≤ V) (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    {lam : ℝ} (hlam : 0 ≤ lam) (hcond : lam * curv t w ≤ 1 / ((V : ℝ) - 1)) (hm : ∀ b, Measurable (h b))
    (hinv : Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h p.1 p.2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)))
    (hni : ¬ InvariantC ρ ν G V h) :
    ∃ h' : Bool → 𝓢 × 𝓤 → E d, (∀ b, Measurable (h' b)) ∧ (AdmissibleC ρ ν h → AdmissibleC ρ ν h') ∧
      InvariantC ρ ν G V h' ∧
      Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h' p.1 p.2)
        + lam * test (M := Fin N × Fin V) (sphereLaw d) t w (viewsC G h' p.1 p.2))
        ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ∧
      lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h'
        < lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h :=
  one_test_all_views_finite_loss hN0 hG0 (by omega) (by omega) hd t hw hlam (cond_half hG0 hG hcond) hm hinv hni

/-- **Theorem 2, law of the scene without atoms, finite loss**, only global views. -/
theorem one_test_all_views_global_finite_loss [StandardBorelSpace 𝓢] [NullSingletonClass ρ] {ι : Type*} [Fintype ι]
    (hN0 : 0 < N) (hV : 2 ≤ V) (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    {lam : ℝ} (hlam : 0 ≤ lam) (hcond : lam * curv t w ≤ 1 / (V : ℝ)) (hm : ∀ b, Measurable (h b))
    (hinv : Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv V (viewsC V h p.1 p.2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)))
    (hni : ¬ InvariantC ρ ν V V h) :
    ∃ h' : Bool → 𝓢 × 𝓤 → E d, (∀ b, Measurable (h' b)) ∧ (AdmissibleC ρ ν h → AdmissibleC ρ ν h') ∧
      InvariantC ρ ν V V h' ∧
      Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv V (viewsC V h' p.1 p.2)
        + lam * test (M := Fin N × Fin V) (sphereLaw d) t w (viewsC V h' p.1 p.2))
        ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ∧
      lossC ρ ν V lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h'
        < lossC ρ ν V lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h :=
  one_test_all_views_finite_loss hN0 (by omega) le_rfl hV hd t hw hlam (cond_global hV hcond) hm hinv hni

end Atomless

/-! ## Finite data -/

section Finite

variable {𝓤 : Type*} [MeasurableSpace 𝓤] {ν : Measure 𝓤} [IsProbabilityMeasure ν] {G V N n d : ℕ}
  {h : Bool → Fin n → 𝓤 → E d}

/-- For finite data a finite loss gives second moments of the maps that occur in the loss. -/
theorem admissible_of_integrable_inv (hN0 : 0 < N) (hN : N ≤ n) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d)
    (hm : ∀ b i, Measurable (h b i))
    (hinv : ∀ σ : Fin N ↪ Fin n, Integrable (fun u : Fin N × Fin V → 𝓤 => inv G (views G h σ u))
      (Measure.pi fun _ => ν)) : Admissible ν (used G V h) := by
  obtain ⟨v, v', hne, hv, hv'⟩ := exists_two (V := V) hG0 hV
  have gm : ∀ b i, Measurable (used G V h b i) := fun b i => by unfold used; split_ifs <;> exact hm _ _
  have key : ∀ i, MemLp (used G V h true i) 2 ν ∧ MemLp (used G V h false i) 2 ν := fun i => by
    let k : Fin N := ⟨0, hN0⟩
    let σ : Fin N ↪ Fin n := ⟨fun x => Equiv.swap (Fin.castLE hN k) i (Fin.castLE hN x),
      (Equiv.injective _).comp (Fin.castLE_injective hN)⟩
    have hσ : σ k = i := by
      change Equiv.swap (Fin.castLE hN k) i (Fin.castLE hN k) = i
      exact Equiv.swap_apply_left _ _
    have hk : ((k, v) : Fin N × Fin V) ≠ (k, v') := fun e => hne (Prod.mk.inj e).2
    have hD := diff_memLp hd (x := fun u => views G h σ u) (fun m => (hm _ _).comp (measurable_pi_apply m)) (hinv σ) k v v'
    have m := mp_pair ν hk
    have fm : Measurable fun q : 𝓤 × 𝓤 => used G V h true i q.1 - used G V h false i q.2 :=
      ((gm _ _).comp measurable_fst).sub ((gm _ _).comp measurable_snd)
    have hf2 : MemLp (fun q : 𝓤 × 𝓤 => used G V h true i q.1 - used G V h false i q.2) 2 (ν.prod ν) := by
      rw [← m.map_eq]
      refine (memLp_map_measure_iff fm.aestronglyMeasurable m.measurable.aemeasurable).2 ?_
      have e : ((fun q : 𝓤 × 𝓤 => used G V h true i q.1 - used G V h false i q.2) ∘
          fun u : Fin N × Fin V → 𝓤 => (u (k, v), u (k, v')))
          = fun u => views G h σ u (k, v) - views G h σ u (k, v') := funext fun u => by
        simp only [Function.comp, views, hσ]
        rw [← hv' h, ← hv, used_ty hG, used_ty hG]
      rw [e]
      exact hD
    have hfi := (memLp_two_iff_integrable_sq_norm fm.aestronglyMeasurable).1 hf2
    obtain ⟨u0, hu0⟩ := hfi.prod_left_ae.exists
    obtain ⟨u1, hu1⟩ := hfi.prod_right_ae.exists
    have g1 : MemLp (fun u => used G V h true i u - used G V h false i u0) 2 ν :=
      (memLp_two_iff_integrable_sq_norm ((gm _ _).sub_const _).aestronglyMeasurable).2 hu0
    have g2 : MemLp (fun u => used G V h true i u1 - used G V h false i u) 2 ν :=
      (memLp_two_iff_integrable_sq_norm ((gm _ _).const_sub _).aestronglyMeasurable).2 hu1
    constructor
    · have e : used G V h true i = (fun u => used G V h true i u - used G V h false i u0) + fun _ => used G V h false i u0 :=
        funext fun u => (sub_add_cancel _ _).symm
      rw [e]
      exact g1.add (memLp_const _)
    · have e : used G V h false i = (fun _ => used G V h true i u1) - fun u => used G V h true i u1 - used G V h false i u :=
        funext fun u => (sub_sub_cancel _ _).symm
      rw [e]
      exact (memLp_const _).sub g2
  exact ⟨gm, fun b i => by cases b; exacts [(key i).2, (key i).1]⟩

/-- **Theorem 1, finite data, finite loss, general penalty.** -/
theorem one_test_per_view_finite_data_finite_loss (hN0 : 0 < N) (hN : N ≤ n) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V)
    (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) (F : (Fin N → E d) → ℝ) (hm : ∀ b i, Measurable (h b i))
    (hinv : ∀ σ : Fin N ↪ Fin n, Integrable (fun u : Fin N × Fin V → 𝓤 => inv G (views G h σ u))
      (Measure.pi fun _ => ν))
    (hF : ∀ (v : Fin V) (σ : Fin N ↪ Fin n),
      Integrable (fun u : Fin N → 𝓤 => F fun k => h (ty G v) (σ k) (u k)) (Measure.pi fun _ => ν))
    (hni : ¬ Invariant ν G V h) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν G V h' ∧
      loss ν G lam (perView (V := V) F) h' < loss ν G lam (perView (V := V) F) h := by
  have hu := used_ty hG h
  have e : loss ν G lam (perView (N := N) (V := V) F) (used G V h) = loss ν G lam (perView (V := V) F) h := by
    unfold loss views; simp only [hu]
  rw [← e]
  refine one_test_per_view hN0 hN hG0 hG hV hd hlam F (admissible_of_integrable_inv hN0 hN hG0 hG hV hd hm hinv)
    (fun v σ => by rw [hu]; exact hF v σ) ?_
  unfold Invariant at hni ⊢
  simpa only [hu] using hni

/-- **Theorem 2, finite data, finite loss**, uniform directions, general condition. -/
theorem one_test_all_views_finite_data_finite_loss {ι : Type*} [Fintype ι] (hN0 : 0 < N) (hN : N ≤ n) (hG0 : 0 < G)
    (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (hcond : lam * curv t w ≤ min (((G : ℝ) - 2 + V / G) / (G * (V - 1))) (1 / ((V : ℝ) - 1)))
    (hm : ∀ b i, Measurable (h b i))
    (hinv : ∀ σ : Fin N ↪ Fin n, Integrable (fun u : Fin N × Fin V → 𝓤 => inv G (views G h σ u))
      (Measure.pi fun _ => ν))
    (hni : ¬ Invariant ν G V h) :
    ∃ h' : Bool → Fin n → 𝓤 → E d, Admissible ν h' ∧ Invariant ν G V h' ∧
      loss ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h'
        < loss ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h := by
  have hu := used_ty hG h
  have e : loss ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) (used G V h)
      = loss ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h := by
    unfold loss views; simp only [hu]
  rw [← e]
  refine one_test_all_views_sphere hN0 hN hG0 hG hV hd t hw hlam hcond
    (admissible_of_integrable_inv hN0 hN hG0 hG hV hd hm hinv) ?_
  unfold Invariant at hni ⊢
  simpa only [hu] using hni

end Finite

/-! ## An encoder with a finite loss and without a first moment -/

/-- The scene `s`, uniform in `[0, 1]`, enters as `-1/s` in the first coordinate, the coin is added. -/
noncomputable def heavyEnc : Bool → unitInterval × Bool → E 2 :=
  shift (fun s : unitInterval => EuclideanSpace.single 0 ((s : ℝ)⁻¹)) coinEncC

theorem heavy_part_meas : Measurable fun s : unitInterval => (EuclideanSpace.single 0 ((s : ℝ)⁻¹) : E 2) := by
  have h1 : Continuous fun x : ℝ => (EuclideanSpace.single 0 x : E 2) :=
    (Isometry.of_dist_eq fun x y => PiLp.dist_single_same 2 (fun _ : Fin 2 => ℝ) 0 x y).continuous
  exact h1.measurable.comp measurable_subtype_coe.inv

theorem heavyEnc_meas (b : Bool) : Measurable (heavyEnc b) :=
  (coinEncC_admissible.meas b).sub (heavy_part_meas.comp measurable_fst)

/-- The embedding is not integrable, so it has no second moment. -/
theorem heavyEnc_not_integrable (b : Bool) : ¬ Integrable (heavyEnc b) ((volume : Measure unitInterval).prod coin) := by
  intro hi
  have h1 : Integrable (fun p : unitInterval × Bool => (EuclideanSpace.single 0 ((p.1 : ℝ)⁻¹) : E 2))
      ((volume : Measure unitInterval).prod coin) := by
    refine (((coinEncC_admissible.sq b).integrable one_le_two).sub hi).congr (ae_of_all _ fun p => ?_)
    exact sub_sub_cancel _ _
  have h2 : Integrable (fun s : unitInterval => (EuclideanSpace.single 0 ((s : ℝ)⁻¹) : E 2)) volume :=
    (measurePreserving_fst.integrable_comp heavy_part_meas.aestronglyMeasurable).1 h1
  have h3 : Integrable (fun s : unitInterval => ((s : ℝ)⁻¹)) volume := by
    refine h2.norm.congr (ae_of_all _ fun s => ?_)
    beta_reduce
    exact (PiLp.norm_single 2 (fun _ : Fin 2 => ℝ) 0 _).trans (Real.norm_of_nonneg (inv_nonneg.2 s.2.1))
  have h4 : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Icc 0 1) volume :=
    (unitInterval.measurePreserving_coe.integrable_comp measurable_inv.aestronglyMeasurable).1 h3
  have h5 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (h4.mono_set Set.Ioc_subset_Icc_self)
  rcases intervalIntegrable_inv_iff.1 h5 with h6 | h6
  · exact zero_ne_one h6
  · exact h6 Set.left_mem_uIcc

theorem heavyEnc_not_admissible : ¬ AdmissibleC (volume : Measure unitInterval) coin heavyEnc := fun h =>
  heavyEnc_not_integrable true ((h.sq true).integrable one_le_two)

theorem heavyEnc_inv {G V : ℕ} (N : ℕ) (hG0 : 0 < G) (hG : G ≤ V) :
    Integrable (fun p : (Fin N → unitInterval) × (Fin N × Fin V → Bool) => inv G (viewsC G heavyEnc p.1 p.2))
      ((Measure.pi fun _ => (volume : Measure unitInterval)).prod (Measure.pi fun _ => coin)) := by
  unfold heavyEnc
  simp only [inv_shift hG0 hG]
  exact (int_invC coinEncC_admissible hG0 hG).1

theorem coinEnc_not_invariant_global : ¬ Invariant coin 2 2 coinEnc := by
  intro h
  have h1 := h 0
  rw [ae_iff_of_countable] at h1
  have h2 := h1 (fun v => decide (v = 0)) (by
    rw [Measure.pi_singleton]
    exact prod_ne_zero_iff.2 fun v _ => coin_pos _) 0 1
  have h3 : (EuclideanSpace.single 0 1 : E 2) = 0 := by simpa [coinEnc] using h2
  have h4 := congrArg norm h3
  simp at h4

theorem heavyEnc_not_invariant : ¬ InvariantC (volume : Measure unitInterval) coin 2 8 heavyEnc :=
  mt (invariantC_shift _).1 coinEncC_not_invariant

theorem heavyEnc_not_invariant_global : ¬ InvariantC (volume : Measure unitInterval) coin 2 2 heavyEnc := by
  refine mt (invariantC_shift _).1 fun h => ?_
  obtain ⟨_, hs⟩ := (Measure.ae_ae_of_ae_prod h).exists
  exact coinEnc_not_invariant_global fun _ => hs

/-- Theorem 1 without atoms for `heavyEnc`: `2 + 6` views, batches of two, one node `t = 1` of weight `1`, `lam = 100`. -/
theorem instance_per_view_finite_loss :
    ¬ AdmissibleC (volume : Measure unitInterval) coin heavyEnc ∧
    ∃ h' : Bool → unitInterval × Bool → E 2, (∀ b, Measurable (h' b)) ∧
      InvariantC (volume : Measure unitInterval) coin 2 8 h' ∧
      lossC volume coin 2 100 (perView (V := 8) (test (M := Fin 2) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1)) h'
        < lossC volume coin 2 100 (perView (V := 8) (test (M := Fin 2) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1))
          heavyEnc := by
  have := sphereLaw_prob (d := 2) (by norm_num)
  obtain ⟨h', h1, -, h2, -, h3⟩ := one_test_per_view_sigreg_finite_loss (N := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (sphereLaw 2) (fun _ : Fin 1 => 1) (fun _ => 1)
    (show (0 : ℝ) < 100 by norm_num) heavyEnc_meas (heavyEnc_inv 2 (by norm_num) (by norm_num)) heavyEnc_not_invariant
  exact ⟨heavyEnc_not_admissible, h', h1, h2, h3⟩

/-- Theorem 2 without atoms for `heavyEnc`: `2 + 6` views, `lam = 1/7`, the largest weight allowed. -/
theorem instance_all_views_finite_loss :
    ¬ AdmissibleC (volume : Measure unitInterval) coin heavyEnc ∧
    ∃ h' : Bool → unitInterval × Bool → E 2, (∀ b, Measurable (h' b)) ∧
      InvariantC (volume : Measure unitInterval) coin 2 8 h' ∧
      lossC volume coin 2 (1 / 7) (test (M := Fin 2 × Fin 8) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1) h'
        < lossC volume coin 2 (1 / 7) (test (M := Fin 2 × Fin 8) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1)
          heavyEnc := by
  obtain ⟨h', h1, -, h2, -, h3⟩ := one_test_all_views_half_finite_loss (N := 2) (V := 8) (G := 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ : Fin 1 => 1) (w := fun _ => 1) (fun _ => zero_le_one)
    (show (0 : ℝ) ≤ 1 / 7 by norm_num) (by norm_num [curv]) heavyEnc_meas (heavyEnc_inv 2 (by norm_num) (by norm_num))
    heavyEnc_not_invariant
  exact ⟨heavyEnc_not_admissible, h', h1, h2, h3⟩

/-- Theorem 2 without atoms and without local views for `heavyEnc`: two global views, `lam = 1/2`, the largest weight
allowed. -/
theorem instance_global_finite_loss :
    ¬ AdmissibleC (volume : Measure unitInterval) coin heavyEnc ∧
    ∃ h' : Bool → unitInterval × Bool → E 2, (∀ b, Measurable (h' b)) ∧
      InvariantC (volume : Measure unitInterval) coin 2 2 h' ∧
      lossC volume coin 2 (1 / 2) (test (M := Fin 2 × Fin 2) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1) h'
        < lossC volume coin 2 (1 / 2) (test (M := Fin 2 × Fin 2) (sphereLaw 2) (fun _ : Fin 1 => 1) fun _ => 1)
          heavyEnc := by
  obtain ⟨h', h1, -, h2, -, h3⟩ := one_test_all_views_global_finite_loss (N := 2) (V := 2) (by norm_num)
    (by norm_num) (by norm_num) (fun _ : Fin 1 => 1) (w := fun _ => 1) (fun _ => zero_le_one)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num [curv]) heavyEnc_meas (heavyEnc_inv 2 (by norm_num) le_rfl)
    heavyEnc_not_invariant_global
  exact ⟨heavyEnc_not_admissible, h', h1, h2, h3⟩

end SigregWeight
