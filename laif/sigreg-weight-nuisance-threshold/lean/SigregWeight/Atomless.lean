import SigregWeight.Finite
import SigregWeight.Sphere
import SigregWeight.Transport

/-!
# Theorems 1 and 2 for a law of the scene without atoms

The `N` scenes of a batch are drawn independently from a law `ρ` without atoms on a standard Borel space. In place of
one draw per scene the invariant encoder is a measurable function `φ` of the scene with a prescribed law
(`exists_map_eq`).
-/

open MeasureTheory ProbabilityTheory Finset

namespace SigregWeight

variable {𝓢 𝓤 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓤]

/-- The embeddings of a batch with scenes `s` and nuisances `u`. The encoder is one map per view type. -/
def viewsC (G : ℕ) {N V d : ℕ} (h : Bool → 𝓢 × 𝓤 → E d) (s : Fin N → 𝓢) (u : Fin N × Fin V → 𝓤) :
    Fin N × Fin V → E d :=
  fun m => h (ty G m.2) (s m.1, u m)

/-- The expected loss with penalty `pen`, scenes independent of law `ρ`, nuisances independent of law `ν`. -/
noncomputable def lossC (ρ : Measure 𝓢) (ν : Measure 𝓤) (G : ℕ) {N V d : ℕ} (lam : ℝ)
    (pen : (Fin N × Fin V → E d) → ℝ) (h : Bool → 𝓢 × 𝓤 → E d) : ℝ :=
  ∫ p, (inv G (viewsC G h p.1 p.2) + lam * pen (viewsC G h p.1 p.2))
    ∂((Measure.pi fun _ : Fin N => ρ).prod (Measure.pi fun _ : Fin N × Fin V => ν))

/-- Measurable encoders with finite second moments. -/
structure AdmissibleC (ρ : Measure 𝓢) (ν : Measure 𝓤) {d : ℕ} (h : Bool → 𝓢 × 𝓤 → E d) : Prop where
  meas : ∀ b, Measurable (h b)
  sq : ∀ b, MemLp (h b) 2 (ρ.prod ν)

/-- An encoder is invariant if almost surely all views of a scene have the same embedding. -/
def InvariantC (ρ : Measure 𝓢) (ν : Measure 𝓤) (G V : ℕ) {d : ℕ} (h : Bool → 𝓢 × 𝓤 → E d) : Prop :=
  ∀ᵐ p ∂(ρ.prod (Measure.pi fun _ : Fin V => ν)), ∀ v v' : Fin V,
    h (ty G v) (p.1, p.2 v) = h (ty G v') (p.1, p.2 v')

/-- The mean of `K (h_v - h_v')` for two views of types `b`, `b'` of one scene. -/
noncomputable def Sm (ρ : Measure 𝓢) (ν : Measure 𝓤) {d : ℕ} (h : Bool → 𝓢 × 𝓤 → E d) (K : E d → ℝ)
    (b b' : Bool) : ℝ :=
  ∫ q : 𝓢 × 𝓤 × 𝓤, K (h b (q.1, q.2.1) - h b' (q.1, q.2.2)) ∂(ρ.prod (ν.prod ν))

variable {ρ : Measure 𝓢} {ν : Measure 𝓤} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {G V N d : ℕ}
  {h : Bool → 𝓢 × 𝓤 → E d}

theorem Sm_meas (hm : ∀ b, Measurable (h b)) (b b' : Bool) :
    Measurable fun q : 𝓢 × 𝓤 × 𝓤 => h b (q.1, q.2.1) - h b' (q.1, q.2.2) :=
  ((hm b).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
    ((hm b').comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem Sm_sq_int (hm : AdmissibleC ρ ν h) (b b' : Bool) :
    Integrable (fun q : 𝓢 × 𝓤 × 𝓤 => ‖h b (q.1, q.2.1) - h b' (q.1, q.2.2)‖ ^ 2) (ρ.prod (ν.prod ν)) := by
  have m1 : MeasurePreserving (fun q : 𝓢 × 𝓤 × 𝓤 => (q.1, q.2.1)) (ρ.prod (ν.prod ν)) (ρ.prod ν) :=
    (MeasurePreserving.id ρ).prod measurePreserving_fst
  have m2 : MeasurePreserving (fun q : 𝓢 × 𝓤 × 𝓤 => (q.1, q.2.2)) (ρ.prod (ν.prod ν)) (ρ.prod ν) :=
    (MeasurePreserving.id ρ).prod measurePreserving_snd
  have hL : MemLp (fun q : 𝓢 × 𝓤 × 𝓤 => h b (q.1, q.2.1) - h b' (q.1, q.2.2)) 2 (ρ.prod (ν.prod ν)) :=
    ((hm.sq b).comp_measurePreserving m1).sub ((hm.sq b').comp_measurePreserving m2)
  exact (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL

theorem Sm_sq_eq (hm : AdmissibleC ρ ν h) (b b' : Bool) :
    Sm ρ ν h (fun y => ‖y‖ ^ 2) b b'
      = ∫ s, Psi ν (fun y => ‖y‖ ^ 2) (fun u => h b (s, u)) (fun u => h b' (s, u)) ∂ρ :=
  integral_prod _ (Sm_sq_int hm b b')

theorem slice_int (hm : AdmissibleC ρ ν h) (b b' : Bool) :
    Integrable (fun s => Psi ν (fun y => ‖y‖ ^ 2) (fun u => h b (s, u)) (fun u => h b' (s, u))) ρ :=
  (Sm_sq_int hm b b').integral_prod_left

theorem slice_memLp (hm : AdmissibleC ρ ν h) (b : Bool) : ∀ᵐ s ∂ρ, MemLp (fun u => h b (s, u)) 2 ν := by
  have h1 := ((memLp_two_iff_integrable_sq_norm (hm.sq b).aestronglyMeasurable).1 (hm.sq b)).prod_right_ae
  filter_upwards [h1] with s hs
  exact (memLp_two_iff_integrable_sq_norm
    ((hm.meas b).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hs

theorem Sm_nonneg (b b' : Bool) : 0 ≤ Sm ρ ν h (fun y => ‖y‖ ^ 2) b b' :=
  integral_nonneg fun _ => sq_nonneg _

theorem Sm_symm (hm : AdmissibleC ρ ν h) (b b' : Bool) :
    Sm ρ ν h (fun y => ‖y‖ ^ 2) b b' = Sm ρ ν h (fun y => ‖y‖ ^ 2) b' b := by
  rw [Sm_sq_eq hm, Sm_sq_eq hm]
  refine integral_congr_ae ?_
  filter_upwards [slice_memLp hm b, slice_memLp hm b'] with s h1 h2
  exact Phi_symm ν h1 h2

theorem Sm_two (hm : AdmissibleC ρ ν h) (b b' : Bool) :
    Sm ρ ν h (fun y => ‖y‖ ^ 2) b b + Sm ρ ν h (fun y => ‖y‖ ^ 2) b' b'
      ≤ 2 * Sm ρ ν h (fun y => ‖y‖ ^ 2) b b' := by
  rw [Sm_sq_eq hm, Sm_sq_eq hm, Sm_sq_eq hm, ← integral_add (slice_int hm b b) (slice_int hm b' b'),
    ← integral_const_mul]
  refine integral_mono_ae ((slice_int hm b b).add (slice_int hm b' b')) ((slice_int hm b b').const_mul 2) ?_
  filter_upwards [slice_memLp hm b, slice_memLp hm b'] with s h1 h2
  exact Phi_two ν h1 h2

/-! ## The batch -/

/-- One view of every scene of the batch gives independent pairs (scene, nuisance). -/
theorem mp_row (ρ : Measure 𝓢) (ν : Measure 𝓤) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (c : Fin N → Fin V) :
    MeasurePreserving (fun (p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤)) (k : Fin N) => (p.1 k, p.2 (k, c k)))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ρ.prod ν) := by
  have hinj : Function.Injective fun k : Fin N => (k, c k) := fun a b e => (Prod.mk.inj e).1
  have m1 := (measurePreserving_arrowProdEquivProdArrow 𝓢 𝓤 (Fin N) (fun _ => ρ) fun _ => ν).symm
  exact m1.comp ((MeasurePreserving.id (Measure.pi fun _ : Fin N => ρ)).prod (mp_precomp ν hinj))

theorem mp_same (ρ : Measure 𝓢) (ν : Measure 𝓤) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (k : Fin N) {a b : Fin N × Fin V} (hab : a ≠ b) :
    MeasurePreserving (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => (p.1 k, p.2 a, p.2 b))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) (ρ.prod (ν.prod ν)) :=
  (measurePreserving_eval (fun _ : Fin N => ρ) k).prod (mp_pair ν hab)

theorem viewsC_meas (hm : ∀ b, Measurable (h b)) (m : Fin N × Fin V) :
    Measurable fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => viewsC G h p.1 p.2 m :=
  (hm _).comp (((measurable_pi_apply m.1).comp measurable_fst).prodMk
    ((measurable_pi_apply m).comp measurable_snd))

theorem distC_int (hm : AdmissibleC ρ ν h) (k : Fin N) (v v' : Fin V) :
    Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) =>
      ‖viewsC G h p.1 p.2 (k, v) - viewsC G h p.1 p.2 (k, v')‖ ^ 2)
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ∧
    ∫ p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤), ‖viewsC G h p.1 p.2 (k, v) - viewsC G h p.1 p.2 (k, v')‖ ^ 2
      ∂((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν))
      = if v = v' then 0 else Sm ρ ν h (fun y => ‖y‖ ^ 2) (ty G v) (ty G v') := by
  by_cases hv : v = v'
  · subst hv; simp
  · have hne : ((k, v) : Fin N × Fin V) ≠ (k, v') := fun e => hv (Prod.mk.inj e).2
    rw [if_neg hv]
    have hi := Sm_sq_int hm (ty G v) (ty G v')
    exact ⟨(mp_same ρ ν k hne).integrable_comp_of_integrable hi,
      mp_int (mp_same ρ ν k hne) hi.aestronglyMeasurable⟩

/-- The invariance term, summed over the views of a scene. -/
noncomputable def IC (ρ : Measure 𝓢) (ν : Measure 𝓤) (G V : ℕ) (h : Bool → 𝓢 × 𝓤 → E d) : ℝ :=
  Ival G V (Sm ρ ν h (fun y => ‖y‖ ^ 2) true true) (Sm ρ ν h (fun y => ‖y‖ ^ 2) false true)

theorem int_invC (hm : AdmissibleC ρ ν h) (hG0 : 0 < G) (hG : G ≤ V) :
    Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h p.1 p.2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ∧
    ∫ p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤), inv G (viewsC G h p.1 p.2)
      ∂((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) = (N * IC ρ ν G V h) / (N * V * d) := by
  have hs := fun k : Fin N => int_scene_gen
    (P := (Measure.pi fun _ : Fin N => ρ).prod (Measure.pi fun _ : Fin N × Fin V => ν)) hG0 hG
    (x := fun p v => viewsC G h p.1 p.2 (k, v)) (Φ := Sm ρ ν h fun y => ‖y‖ ^ 2)
    (fun v v' => (distC_int hm k v v').1) fun v v' => (distC_int hm k v v').2
  have e : ∀ p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤), inv G (viewsC G h p.1 p.2)
      = (∑ k, ∑ v, ‖viewsC G h p.1 p.2 (k, v) - center G (fun v => viewsC G h p.1 p.2 (k, v))‖ ^ 2) / (N * V * d) :=
    fun p => by unfold inv; rw [Fintype.sum_prod_type]
  simp_rw [e]
  refine ⟨(integrable_finsetSum _ fun k _ => (hs k).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun k _ => (hs k).1, sum_congr rfl fun k _ => (hs k).2]
  simp [IC]

/-- The sum over pairs of different views of the mean squared distance. -/
noncomputable def SC (ρ : Measure 𝓢) (ν : Measure 𝓤) (G V : ℕ) (h : Bool → 𝓢 × 𝓤 → E d) : ℝ :=
  ∑ v : Fin V, ∑ v' : Fin V, if v = v' then 0 else Sm ρ ν h (fun y => ‖y‖ ^ 2) (ty G v) (ty G v')

theorem SC_eq (hm : AdmissibleC ρ ν h) (hG : G ≤ V) :
    SC ρ ν G V h = G * (G - 1) * Sm ρ ν h (fun y => ‖y‖ ^ 2) true true
      + G * (V - G) * (Sm ρ ν h (fun y => ‖y‖ ^ 2) false true + Sm ρ ν h (fun y => ‖y‖ ^ 2) false true)
      + (V - G) * (V - G - 1) * Sm ρ ν h (fun y => ‖y‖ ^ 2) false false := by
  rw [SC, off_sum hG, Sm_symm hm true false]

theorem existsC_of_not_invariant (hm : AdmissibleC ρ ν h) (hni : ¬ InvariantC ρ ν G V h) :
    ∃ v v' : Fin V, v ≠ v' ∧ 0 < Sm ρ ν h (fun y => ‖y‖ ^ 2) (ty G v) (ty G v') := by
  by_contra hcon
  push_neg at hcon
  refine hni ?_
  unfold InvariantC
  rw [ae_all_iff]
  intro v
  rw [ae_all_iff]
  intro v'
  by_cases hv : v = v'
  · subst hv; exact ae_of_all _ fun _ => rfl
  · have h0 := le_antisymm (hcon v v' hv) (Sm_nonneg _ _)
    have h1 := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) (Sm_sq_int hm (ty G v) (ty G v'))).1 h0
    have h2 : ∀ᵐ q ∂(ρ.prod (ν.prod ν)), h (ty G v) (q.1, q.2.1) = h (ty G v') (q.1, q.2.2) := by
      filter_upwards [h1] with q hq
      have hq' : ‖h (ty G v) (q.1, q.2.1) - h (ty G v') (q.1, q.2.2)‖ ^ 2 = 0 := hq
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hq'))
    exact ((MeasurePreserving.id ρ).prod (mp_pair ν hv)).quasiMeasurePreserving.ae h2

theorem SC_pos {v v' : Fin V} (hv : v ≠ v') (hp : 0 < Sm ρ ν h (fun y => ‖y‖ ^ 2) (ty G v) (ty G v')) :
    0 < SC ρ ν G V h := by
  have h0 : ∀ a a' : Fin V, 0 ≤ if a = a' then 0 else Sm ρ ν h (fun y => ‖y‖ ^ 2) (ty G a) (ty G a') :=
    fun a a' => by
      split_ifs
      · exact le_rfl
      · exact Sm_nonneg _ _
  refine sum_pos' (fun a _ => sum_nonneg fun a' _ => h0 a a') ⟨v, mem_univ _, ?_⟩
  exact sum_pos' (fun a' _ => h0 v a') ⟨v', mem_univ _, by rw [if_neg hv]; exact hp⟩

theorem IC_ge (hm : AdmissibleC ρ ν h) (hG0 : 0 < G) (hG : G ≤ V) {x : ℝ} (hx : 0 ≤ x)
    (h1 : x * (G * (V - 1)) ≤ G - 2 + V / G) (h2 : G = V ∨ x * (V - 1) ≤ 1) :
    x / 2 * SC ρ ν G V h ≤ IC ρ ν G V h := by
  have hgv : (G : ℝ) + ((V : ℝ) - G) = V := by ring
  have hc := core_le (g := G) (L := V - G) (x := x) (by exact_mod_cast hG0) (local_cases hG)
    (Sm_nonneg (ρ := ρ) (ν := ν) (h := h) true true) (Sm_nonneg (ρ := ρ) (ν := ν) (h := h) false false)
    (c := Sm ρ ν h (fun y => ‖y‖ ^ 2) false true)
    (by have := Sm_two hm false true; linarith) hx
    (by rw [hgv]; exact h1) (by
      rcases h2 with e | e
      · left; rw [e]; ring
      · right; rw [hgv]; exact e)
  rw [hgv] at hc
  rw [SC_eq hm hG, IC, Ival]
  exact hc

theorem IC_pos (hm : AdmissibleC ρ ν h) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V)
    (hS : 0 < SC ρ ν G V h) : 0 < IC ρ ν G V h := by
  rw [SC_eq hm hG] at hS
  have hgv : (G : ℝ) + ((V : ℝ) - G) = V := by ring
  have hV2 : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hc := core_pos (g := G) (L := V - G) (by exact_mod_cast hG0) (local_cases hG) (by linarith)
    (Sm_nonneg (ρ := ρ) (ν := ν) (h := h) true true) (Sm_nonneg (ρ := ρ) (ν := ν) (h := h) false false)
    (c := Sm ρ ν h (fun y => ‖y‖ ^ 2) false true)
    (by have := Sm_two hm false true; linarith) hS
  rw [hgv] at hc
  rw [IC, Ival]
  exact hc

/-! ## Subtracting a function of the scene

Differences of two views of a scene, and with them the invariance term, do not change. -/

/-- The encoder minus a function of the scene. -/
def shift (a : 𝓢 → E d) (h : Bool → 𝓢 × 𝓤 → E d) : Bool → 𝓢 × 𝓤 → E d := fun b p => h b p - a p.1

theorem shift_zero : shift 0 h = h := funext fun _ => funext fun _ => sub_zero _

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] in
theorem Sm_shift (a : 𝓢 → E d) (K : E d → ℝ) (b b' : Bool) : Sm ρ ν (shift a h) K b b' = Sm ρ ν h K b b' := by
  unfold Sm shift
  simp only [sub_sub_sub_cancel_right]

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] in
theorem invariantC_shift (a : 𝓢 → E d) : InvariantC ρ ν G V (shift a h) ↔ InvariantC ρ ν G V h := by
  unfold InvariantC shift
  simp only [sub_left_inj]

theorem inv_shift (hG0 : 0 < G) (hG : G ≤ V) (a : 𝓢 → E d) (s : Fin N → 𝓢) (u : Fin N × Fin V → 𝓤) :
    inv G (viewsC G (shift a h) s u) = inv G (viewsC G h s u) := by
  have hG' : (G : ℝ) ≠ 0 := by positivity
  have hc : ∀ k : Fin N, center G (fun v : Fin V => viewsC G (shift a h) s u (k, v))
      = center G (fun v : Fin V => viewsC G h s u (k, v)) - a (s k) := fun k => by
    have e : (∑ v : Fin V with v.val < G, a (s k)) = (G : ℝ) • a (s k) := by
      rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, card_glob hG]
    change (G : ℝ)⁻¹ • (∑ v : Fin V with v.val < G, (viewsC G h s u (k, v) - a (s k)))
      = (G : ℝ)⁻¹ • (∑ v : Fin V with v.val < G, viewsC G h s u (k, v)) - a (s k)
    rw [sum_sub_distrib, e, smul_sub, smul_smul, inv_mul_cancel₀ hG', one_smul]
  have hz : ∀ m : Fin N × Fin V, viewsC G (shift a h) s u m = viewsC G h s u m - a (s m.1) := fun _ => rfl
  unfold inv
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [hc, hz, sub_sub_sub_cancel_right]

/-! ## Encoders that are functions of the scene -/

theorem fun_admissible {φ : 𝓢 → E d} (hφ : Measurable φ) (hφ2 : MemLp φ 2 ρ) :
    AdmissibleC ρ ν fun _ p => φ p.1 :=
  ⟨fun _ => hφ.comp measurable_fst, fun _ => hφ2.comp_fst ν⟩

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] in
theorem fun_invariant (φ : 𝓢 → E d) : InvariantC ρ ν G V fun _ p => φ p.1 :=
  ae_of_all _ fun _ _ _ => rfl

/-- The integrand of the loss for a function of the scene. -/
theorem integrand_fun (hG0 : 0 < G) (hG : G ≤ V) (lam : ℝ) (pen : (Fin N × Fin V → E d) → ℝ) (φ : 𝓢 → E d)
    (p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤)) :
    inv G (viewsC G (fun _ p => φ p.1) p.1 p.2) + lam * pen (viewsC G (fun _ p => φ p.1) p.1 p.2)
      = lam * pen fun m => φ (p.1 m.1) := by
  have hG' : (G : ℝ) ≠ 0 := by positivity
  have hc : ∀ y : E d, center G (fun _ : Fin V => y) = y := fun y => by
    unfold center
    rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, card_glob hG, smul_smul, inv_mul_cancel₀ hG', one_smul]
  have hi : inv G (V := V) (fun m : Fin N × Fin V => φ (p.1 m.1)) = 0 := by
    unfold inv
    simp [hc]
  change inv G (V := V) (fun m : Fin N × Fin V => φ (p.1 m.1)) + _ = _
  rw [hi, zero_add]
  rfl

theorem integrable_fun (hG0 : 0 < G) (hG : G ≤ V) (lam : ℝ) {pen : (Fin N × Fin V → E d) → ℝ} {φ : 𝓢 → E d}
    (hpen : Integrable (fun s : Fin N → 𝓢 => pen fun m => φ (s m.1)) (Measure.pi fun _ => ρ)) :
    Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G (fun _ p => φ p.1) p.1 p.2)
      + lam * pen (viewsC G (fun _ p => φ p.1) p.1 p.2)) ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) := by
  simp_rw [integrand_fun hG0 hG]
  exact (measurePreserving_fst.integrable_comp_of_integrable hpen).const_mul lam

theorem lossC_fun (hG0 : 0 < G) (hG : G ≤ V) (lam : ℝ) {pen : (Fin N × Fin V → E d) → ℝ} {φ : 𝓢 → E d}
    (hpen : AEStronglyMeasurable (fun s : Fin N → 𝓢 => pen fun m => φ (s m.1)) (Measure.pi fun _ => ρ)) :
    lossC ρ ν G lam pen (fun _ p => φ p.1) = lam * ∫ s : Fin N → 𝓢, pen (fun m => φ (s m.1)) ∂(Measure.pi fun _ => ρ) := by
  unfold lossC
  simp_rw [integrand_fun hG0 hG]
  rw [integral_const_mul]
  congr 1
  exact mp_int measurePreserving_fst hpen

theorem memLp_of_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {μ' : Measure B}
    {φ : A → E d} {F : B → E d} (hφ : Measurable φ) (hF : Measurable F) (he : μ.map φ = μ'.map F)
    (hF2 : MemLp F 2 μ') : MemLp φ 2 μ := by
  have h1 : MemLp (id : E d → E d) 2 (μ'.map F) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hF.aemeasurable).2 hF2
  rw [← he] at h1
  exact (memLp_map_measure_iff aestronglyMeasurable_id hφ.aemeasurable).1 h1

/-- Theorem 1 for an encoder that has second moments after a function of the scene is subtracted. -/
theorem one_test_per_view_atomless_aux [StandardBorelSpace 𝓢] [NullSingletonClass ρ] (hG0 : 0 < G)
    (hG : G ≤ V) (hV : 2 ≤ V) (hN0 : 0 < N) (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) (F : (Fin N → E d) → ℝ)
    (hm : ∀ b, Measurable (h b)) {a : 𝓢 → E d} (hg : AdmissibleC ρ ν (shift a h))
    (hF : ∀ v : Fin V, Integrable F (Measure.pi fun _ : Fin N => (ρ.prod ν).map (h (ty G v))))
    (hni : ¬ InvariantC ρ ν G V h) :
    ∃ φ : 𝓢 → E d, Measurable φ ∧ (AdmissibleC ρ ν h → MemLp φ 2 ρ) ∧
      Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G (fun _ p => φ p.1) p.1 p.2)
        + lam * perView (V := V) F (viewsC G (fun _ p => φ p.1) p.1 p.2))
        ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ∧
      lossC ρ ν G lam (perView (V := V) F) (fun _ p => φ p.1) < lossC ρ ν G lam (perView (V := V) F) h := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  have hNe : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hpr : ∀ v : Fin V, IsProbabilityMeasure ((ρ.prod ν).map (h (ty G v))) := fun v =>
    inferInstance
  let R : Fin V → ℝ := fun v => ∫ z, F z ∂(Measure.pi fun _ : Fin N => (ρ.prod ν).map (h (ty G v)))
  obtain ⟨w, -, hw⟩ := exists_min_image univ R univ_nonempty
  obtain ⟨φ, hφ, hφe⟩ := exists_map_eq ρ ((ρ.prod ν).map (h (ty G w)))
  have mv : ∀ v : Fin V, MeasurePreserving
      (fun (p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤)) (k : Fin N) => viewsC G h p.1 p.2 (k, v))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν))
      (Measure.pi fun _ : Fin N => (ρ.prod ν).map (h (ty G v))) := fun v =>
    (measurePreserving_pi (fun _ : Fin N => ρ.prod ν) (fun _ => (ρ.prod ν).map (h (ty G v)))
      (f := fun _ => h (ty G v)) fun _ => ⟨hm _, rfl⟩).comp (mp_row ρ ν fun _ => v)
  have p1 : ∀ v, Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => F fun k => viewsC G h p.1 p.2 (k, v))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) := fun v => (mv v).integrable_comp_of_integrable (hF v)
  have p2 : ∀ v, ∫ p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤), F (fun k => viewsC G h p.1 p.2 (k, v))
      ∂((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) = R v := fun v =>
    mp_int (mv v) (hF v).aestronglyMeasurable
  have q1 : Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => perView (V := V) F (viewsC G h p.1 p.2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) :=
    (integrable_finsetSum _ fun v _ => p1 v).div_const _
  have q2 : ∫ p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤), perView (V := V) F (viewsC G h p.1 p.2)
      ∂((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) = (∑ v, R v) / V := by
    unfold perView
    rw [integral_div, integral_finsetSum _ fun v _ => p1 v]
    exact congrArg (· / (V : ℝ)) (sum_congr rfl fun v _ => p2 v)
  have c1 : ∀ x : Fin N → E d, perView F (fun m : Fin N × Fin V => x m.1) = F x := fun x => by
    change (∑ _v : Fin V, F x) / (V : ℝ) = F x
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hV0.ne']
  have mφ : MeasurePreserving (fun (s : Fin N → 𝓢) (k : Fin N) => φ (s k)) (Measure.pi fun _ => ρ)
      (Measure.pi fun _ : Fin N => (ρ.prod ν).map (h (ty G w))) :=
    measurePreserving_pi (fun _ : Fin N => ρ) (fun _ => (ρ.prod ν).map (h (ty G w))) (f := fun _ => φ)
      fun _ => ⟨hφ, hφe⟩
  have ce : (fun s : Fin N → 𝓢 => perView F fun m : Fin N × Fin V => φ (s m.1)) = fun s => F fun k => φ (s k) :=
    funext fun s => c1 fun k => φ (s k)
  have d1 : ∫ s : Fin N → 𝓢, perView F (fun m : Fin N × Fin V => φ (s m.1)) ∂(Measure.pi fun _ => ρ) = R w := by
    rw [ce]
    exact mp_int mφ (hF w).aestronglyMeasurable
  have i0 : Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h p.1 p.2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ∧
      ∫ p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤), inv G (viewsC G h p.1 p.2)
        ∂((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) = (N * IC ρ ν G V (shift a h)) / (N * V * d) := by
    have := int_invC (N := N) hg hG0 hG
    simp only [inv_shift hG0 hG] at this
    exact this
  have d0 : Integrable (fun s : Fin N → 𝓢 => perView F fun m : Fin N × Fin V => φ (s m.1)) (Measure.pi fun _ => ρ) := by
    rw [ce]
    exact mφ.integrable_comp_of_integrable (hF w)
  refine ⟨φ, hφ, fun h2 => memLp_of_map hφ (hm _) hφe (h2.sq _), integrable_fun hG0 hG lam d0, ?_⟩
  rw [lossC_fun hG0 hG lam d0.aestronglyMeasurable, d1]
  unfold lossC
  rw [integral_add i0.1 (q1.const_mul lam), i0.2, integral_const_mul, q2]
  have m1 : R w ≤ (∑ v, R v) / V := by
    rw [le_div_iff₀ hV0]
    calc R w * V = ∑ _v : Fin V, R w := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun v _ => hw v (mem_univ v)
  obtain ⟨v, v', hv, hp⟩ := existsC_of_not_invariant hg (mt (invariantC_shift a).1 hni)
  have m2 : 0 < (N * IC ρ ν G V (shift a h)) / (N * V * d) := by
    have := IC_pos hg hG0 hG hV (SC_pos hv hp)
    positivity
  have := mul_le_mul_of_nonneg_left m1 hlam.le
  linarith

/-- **Theorem 1, law of the scene without atoms, general penalty.** `F` is one function of the `N` embeddings of a
view, integrable for the law of the embeddings of each view. -/
theorem one_test_per_view_atomless [StandardBorelSpace 𝓢] [NullSingletonClass ρ] (hN0 : 0 < N) (hG0 : 0 < G)
    (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) (F : (Fin N → E d) → ℝ)
    (hm : AdmissibleC ρ ν h)
    (hF : ∀ v : Fin V, Integrable F (Measure.pi fun _ : Fin N => (ρ.prod ν).map (h (ty G v))))
    (hni : ¬ InvariantC ρ ν G V h) :
    ∃ h' : Bool → 𝓢 × 𝓤 → E d, AdmissibleC ρ ν h' ∧ InvariantC ρ ν G V h' ∧
      lossC ρ ν G lam (perView (V := V) F) h' < lossC ρ ν G lam (perView (V := V) F) h := by
  obtain ⟨φ, hφ, h2, -, hl⟩ := one_test_per_view_atomless_aux (a := 0) hG0 hG hV hN0 hd hlam F hm.meas
    (by rw [shift_zero]; exact hm) hF hni
  exact ⟨fun _ p => φ p.1, fun_admissible hφ (h2 hm), fun_invariant φ, hl⟩

/-- **Theorem 1, law of the scene without atoms**, one normality test per view, every `lam > 0`. -/
theorem one_test_per_view_sigreg_atomless [StandardBorelSpace 𝓢] [NullSingletonClass ρ] {ι : Type*} [Fintype ι]
    (hN0 : 0 < N) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d) (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ]
    (t w : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) (hm : AdmissibleC ρ ν h) (hni : ¬ InvariantC ρ ν G V h) :
    ∃ h' : Bool → 𝓢 × 𝓤 → E d, AdmissibleC ρ ν h' ∧ InvariantC ρ ν G V h' ∧
      lossC ρ ν G lam (perView (V := V) (test (M := Fin N) ϑ t w)) h'
        < lossC ρ ν G lam (perView (V := V) (test (M := Fin N) ϑ t w)) h := by
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  refine one_test_per_view_atomless hN0 hG0 hG hV hd hlam _ hm (fun v => ?_) hni
  have : IsProbabilityMeasure ((ρ.prod ν).map (h (ty G v))) :=
    inferInstance
  have e : test (M := Fin N) ϑ t w = fun z => quad (kc ϑ t w) (kc ϑ t fun j => w j * gauss (t j))
      (Fintype.card (Fin N)) (Fintype.card (Fin N) * ∑ j, w j * gauss (t j) ^ 2) z := funext fun z => test_eq ϑ t w z
  rw [e]
  exact (int_quad (kc_cont ϑ t w) (kc_cont ϑ t _) (kc_bdd ϑ t w) (kc_bdd ϑ t _) _ _
    (z := fun (z : Fin N → E d) k => z k) fun k => measurable_pi_apply k).1

/-! ## One test on all views -/

/-- A view of uniform type and its input. -/
def mixEnc (G V : ℕ) (h : Bool → 𝓢 × 𝓤 → E d) (p : Fin V × 𝓢 × 𝓤) : E d := h (ty G p.1) p.2

theorem mixEnc_meas (hm : ∀ b, Measurable (h b)) : Measurable (mixEnc G V h) :=
  measurable_from_prod_countable_right fun a => hm (ty G a)

theorem mixEnc_sq (hm : AdmissibleC ρ ν h) (hV : 0 < V) : MemLp (mixEnc G V h) 2 (mix V (ρ.prod ν)) := by
  have := mix_prob (ν := ρ.prod ν) hV
  rw [memLp_two_iff_integrable_sq_norm (mixEnc_meas hm.meas).aestronglyMeasurable]
  unfold mix
  rw [integrable_prod_iff ((mixEnc_meas hm.meas).norm.pow_const 2).aestronglyMeasurable]
  exact ⟨ae_of_all _ fun a => (memLp_two_iff_integrable_sq_norm (hm.sq (ty G a)).aestronglyMeasurable).1 (hm.sq (ty G a)), .of_finite⟩

/-- The mean penalty of a function `φ` of the scene with the law of the embedding of a uniform view. -/
theorem frozen_quadC (hV : 0 < V) (hm : ∀ b, Measurable (h b)) {φ : 𝓢 → E d} (hφ : Measurable φ)
    (hφe : ρ.map φ = (mix V (ρ.prod ν)).map (mixEnc G V h)) {K ℓ : E d → ℝ} (hK : Continuous K) (hℓ : Continuous ℓ)
    {B B' : ℝ} (hB : ∀ y, |K y| ≤ B) (hB' : ∀ y, |ℓ y| ≤ B') (m c : ℝ) :
    ∫ s : Fin N → 𝓢, quad K ℓ m c (fun a : Fin N × Fin V => φ (s a.1)) ∂(Measure.pi fun _ => ρ)
      = ∫ p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤), quad K ℓ m c (viewsC G h p.1 p.2)
          ∂((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν))
        + (N * ∑ v : Fin V, ∑ v' : Fin V, if v = v' then 0 else K 0 - Sm ρ ν h K (ty G v) (ty G v')) / m := by
  have := mix_prob (ν := ρ.prod ν) hV
  have hV' : (V : ℝ) ≠ 0 := by positivity
  have mF := mixEnc_meas (G := G) (V := V) hm
  have pφ : MeasurePreserving φ ρ ((mix V (ρ.prod ν)).map (mixEnc G V h)) := ⟨hφ, hφe⟩
  have pF : MeasurePreserving (mixEnc G V h) (mix V (ρ.prod ν)) ((mix V (ρ.prod ν)).map (mixEnc G V h)) := ⟨mF, rfl⟩
  have pr : IsProbabilityMeasure ((mix V (ρ.prod ν)).map (mixEnc G V h)) :=
    inferInstance
  rw [(int_quad (P := Measure.pi fun _ : Fin N => ρ) hK hℓ hB hB' m c
      (z := fun (s : Fin N → 𝓢) (a : Fin N × Fin V) => φ (s a.1)) fun a => hφ.comp (measurable_pi_apply a.1)).2,
    (int_quad (P := (Measure.pi fun _ : Fin N => ρ).prod (Measure.pi fun _ : Fin N × Fin V => ν)) hK hℓ hB hB' m c
      (z := fun p => viewsC G h p.1 p.2) fun a => viewsC_meas hm a).2]
  have hKs : AEStronglyMeasurable (fun p : E d × E d => K (p.1 - p.2))
      (((mix V (ρ.prod ν)).map (mixEnc G V h)).prod ((mix V (ρ.prod ν)).map (mixEnc G V h))) :=
    (hK.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hpsi : Psi ρ K φ φ = (∑ v : Fin V, (∑ v' : Fin V, Psi (ρ.prod ν) K (h (ty G v)) (h (ty G v'))) / V) / V := by
    rw [← mix_pair hV hK hB (fun v => hm (ty G v)) fun v => hm (ty G v)]
    exact (mp_int (pφ.prod pφ) hKs).trans (mp_int (pF.prod pF) hKs).symm
  let P : Fin V → Fin N → Fin V → Fin N → ℝ := fun v k v' k' =>
    if k = k' then Sm ρ ν h K (ty G v) (ty G v') else Psi (ρ.prod ν) K (h (ty G v)) (h (ty G v'))
  have e1 : ∀ a b : Fin N × Fin V, ∫ s : Fin N → 𝓢, K (φ (s a.1) - φ (s b.1)) ∂(Measure.pi fun _ => ρ)
      = if a.1 = b.1 then K 0 else (∑ v, (∑ v', P v a.1 v' b.1) / V) / V := by
    intro a b
    by_cases hab : a.1 = b.1
    · rw [if_pos hab, hab]; simp
    · rw [if_neg hab]
      simp only [P, if_neg hab]
      rw [← hpsi]
      exact int_pair ρ hK hφ hφ hab
  have e2 : ∀ a b : Fin N × Fin V, ∫ p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤),
      K (viewsC G h p.1 p.2 a - viewsC G h p.1 p.2 b) ∂((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν))
      = if a = b then K 0 else P a.2 a.1 b.2 b.1 := by
    intro a b
    by_cases hab : a = b
    · rw [if_pos hab, hab]; simp
    · rw [if_neg hab]
      by_cases hk : a.1 = b.1
      · simp only [P, if_pos hk]
        have hs := mp_int (mp_same ρ ν a.1 hab)
          (φ := fun q : 𝓢 × 𝓤 × 𝓤 => K (h (ty G a.2) (q.1, q.2.1) - h (ty G b.2) (q.1, q.2.2)))
          (hK.measurable.comp (Sm_meas hm _ _)).aestronglyMeasurable
        refine Eq.trans ?_ hs
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [viewsC, hk]
      · simp only [P, if_neg hk]
        have hs := mp_int ((mp_pair (ρ.prod ν) hk).comp (mp_row ρ ν fun k => if k = a.1 then a.2 else b.2))
          (φ := fun q : (𝓢 × 𝓤) × (𝓢 × 𝓤) => K (h (ty G a.2) q.1 - h (ty G b.2) q.2))
          (hK.measurable.comp (((hm _).comp measurable_fst).sub
            ((hm _).comp measurable_snd))).aestronglyMeasurable
        refine Eq.trans ?_ hs
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        have hk' : ¬ b.1 = a.1 := fun e => hk e.symm
        simp [viewsC, hk']
  have hℓs : AEStronglyMeasurable ℓ ((mix V (ρ.prod ν)).map (mixEnc G V h)) := hℓ.aestronglyMeasurable
  have l1 : ∀ a : Fin N × Fin V, ∫ s : Fin N → 𝓢, ℓ (φ (s a.1)) ∂(Measure.pi fun _ => ρ)
      = (∑ v : Fin V, ∫ q, ℓ (h (ty G v) q) ∂(ρ.prod ν)) / V := by
    intro a
    rw [int_one ρ hℓ hφ a.1, mp_int pφ hℓs, ← mp_int pF hℓs, mix_int hV (bdd_int hℓ hB' mF)]
    rfl
  have l2 : ∀ a : Fin N × Fin V, ∫ p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤), ℓ (viewsC G h p.1 p.2 a)
      ∂((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) = ∫ q, ℓ (h (ty G a.2) q) ∂(ρ.prod ν) := fun a =>
    mp_int ((measurePreserving_eval (fun _ : Fin N => ρ) a.1).prod
      (measurePreserving_eval (fun _ : Fin N × Fin V => ν) a)) (φ := fun q : 𝓢 × 𝓤 => ℓ (h (ty G a.2) q))
      (hℓ.measurable.comp (hm _)).aestronglyMeasurable
  have l3 : ∑ _a : Fin N × Fin V, (∑ v : Fin V, ∫ q, ℓ (h (ty G v) q) ∂(ρ.prod ν)) / V
      = ∑ a : Fin N × Fin V, ∫ q, ℓ (h (ty G a.2) q) ∂(ρ.prod ν) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hV'
  have g := gap_blocks hV (Function.Embedding.refl (Fin N)) (K 0) P
  simp only [Function.Embedding.refl_apply] at g
  have g3 : ∑ k : Fin N, ∑ v : Fin V, ∑ v' : Fin V, (if v = v' then 0 else K 0 - P v k v' k)
      = N * ∑ v : Fin V, ∑ v' : Fin V, if v = v' then 0 else K 0 - Sm ρ ν h K (ty G v) (ty G v') := by
    simp only [P, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [e1, e2, l1, l2, l3]
  rw [g, g3, add_div]
  ring

/-- Theorem 2 for an encoder that has second moments after a function of the scene is subtracted. -/
theorem one_test_all_views_atomless_shift [StandardBorelSpace 𝓢] [NullSingletonClass ρ] {ι : Type*} [Fintype ι]
    (hN0 : 0 < N) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d) {ϑ : Measure (E d)} (hϑ : IsDirectionLaw ϑ)
    (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (h1 : lam * curv t w * (G * (V - 1)) ≤ G - 2 + V / G) (h2 : G = V ∨ lam * curv t w * (V - 1) ≤ 1)
    (hm : ∀ b, Measurable (h b)) {a : 𝓢 → E d} (hg : AdmissibleC ρ ν (shift a h)) (hni : ¬ InvariantC ρ ν G V h) :
    ∃ φ : 𝓢 → E d, Measurable φ ∧ (AdmissibleC ρ ν h → MemLp φ 2 ρ) ∧
      Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G (fun _ p => φ p.1) p.1 p.2)
        + lam * test (M := Fin N × Fin V) ϑ t w (viewsC G (fun _ p => φ p.1) p.1 p.2))
        ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ∧
      lossC ρ ν G lam (test (M := Fin N × Fin V) ϑ t w) (fun _ p => φ p.1)
        < lossC ρ ν G lam (test (M := Fin N × Fin V) ϑ t w) h := by
  have := hϑ.prob
  have hVp : 0 < V := by omega
  have := mix_prob (ν := ρ.prod ν) hVp
  have : Nonempty (Fin N × Fin V) := ⟨(⟨0, hN0⟩, ⟨0, hVp⟩)⟩
  have hC : 0 ≤ curv t w := sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  have hKc := kc_cont ϑ t w
  have hKb := kc_bdd ϑ t w
  have hLc := kc_cont ϑ t fun j => w j * gauss (t j)
  have hLb := kc_bdd ϑ t fun j => w j * gauss (t j)
  have mF := mixEnc_meas (G := G) (V := V) hm
  have pr : IsProbabilityMeasure ((mix V (ρ.prod ν)).map (mixEnc G V h)) :=
    inferInstance
  obtain ⟨φ, hφ, hφe⟩ := exists_map_eq ρ ((mix V (ρ.prod ν)).map (mixEnc G V h))
  have hcard : ((Fintype.card (Fin N × Fin V) : ℕ) : ℝ) = N * V := by simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hV' : (0 : ℝ) < V := by exact_mod_cast hVp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨v, v', hv, hp⟩ := existsC_of_not_invariant hg (mt (invariantC_shift a).1 hni)
  have hS := SC_pos hv hp
  let J : ℝ := ∑ v : Fin V, ∑ v' : Fin V,
    if v = v' then 0 else kc ϑ t w 0 - Sm ρ ν h (kc ϑ t w) (ty G v) (ty G v')
  have hle : ∀ x x' : Fin V, (if x = x' then 0 else kc ϑ t w 0 - Sm ρ ν h (kc ϑ t w) (ty G x) (ty G x'))
      ≤ curv t w / (2 * d) * if x = x' then 0 else Sm ρ ν (shift a h) (fun y => ‖y‖ ^ 2) (ty G x) (ty G x') := fun x x' => by
    split_ifs
    · simp
    · rw [← Sm_shift (h := h) a (kc ϑ t w)]
      exact gap_le_gen hKc hKb (kc_le hϑ hd t hw) (Sm_meas hg.meas _ _) (Sm_sq_int hg _ _)
  have hJ : J ≤ curv t w / (2 * d) * SC ρ ν G V (shift a h) := by
    simp only [J, SC, mul_sum]
    exact sum_le_sum fun x _ => sum_le_sum fun x' _ => hle x x'
  have hJ' : 0 < curv t w → J < curv t w / (2 * d) * SC ρ ν G V (shift a h) := fun hCp => by
    simp only [J, SC, mul_sum]
    refine sum_lt_sum (fun x _ => sum_le_sum fun x' _ => hle x x') ⟨v, mem_univ _, ?_⟩
    refine sum_lt_sum (fun a' _ => hle v a') ⟨v', mem_univ _, ?_⟩
    rw [if_neg hv, if_neg hv, ← Sm_shift (h := h) a (kc ϑ t w)]
    exact gap_lt_gen hKc hKb (kc_le hϑ hd t hw) (kc_lt hϑ hd hw hCp) (Sm_meas hg.meas _ _) (Sm_sq_int hg _ _) hp
  have hx : 0 ≤ lam * curv t w := mul_nonneg hlam hC
  have hI := IC_ge hg hG0 hG hx h1 h2
  have key : ∀ S : ℝ, lam * (curv t w / (2 * d) * S) = lam * curv t w / 2 * S / d := fun S => by
    field_simp <;> ring
  have q1 : lam * J < IC ρ ν G V (shift a h) / d := by
    rcases hx.eq_or_lt with h0 | h0
    · refine (mul_le_mul_of_nonneg_left hJ hlam).trans_lt ?_
      rw [key, ← h0]
      simp only [zero_div, zero_mul]
      exact div_pos (IC_pos hg hG0 hG hV hS) hd'
    · have hl : 0 < lam := hlam.lt_of_ne fun e => by simp [← e] at h0
      have hCp : 0 < curv t w := hC.lt_of_ne fun e => by simp [← e] at h0
      refine (mul_lt_mul_of_pos_left (hJ' hCp) hl).trans_le ?_
      rw [key]
      exact div_le_div_of_nonneg_right hI hd'.le
  have te : (test (M := Fin N × Fin V) ϑ t w) = fun z => quad (kc ϑ t w) (kc ϑ t fun j => w j * gauss (t j))
      (N * V) (N * V * ∑ j, w j * gauss (t j) ^ 2) z := funext fun z => by rw [test_eq, hcard]
  have i1 := (int_quad (P := Measure.pi fun _ : Fin N => ρ) hKc hLc hKb hLb (N * V)
    (N * V * ∑ j, w j * gauss (t j) ^ 2) (z := fun (s : Fin N → 𝓢) (a : Fin N × Fin V) => φ (s a.1))
    fun a => hφ.comp (measurable_pi_apply a.1)).1
  have i2 := (int_quad (P := (Measure.pi fun _ : Fin N => ρ).prod (Measure.pi fun _ : Fin N × Fin V => ν)) hKc hLc hKb
    hLb (N * V) (N * V * ∑ j, w j * gauss (t j) ^ 2) (z := fun p => viewsC G h p.1 p.2) fun a => viewsC_meas hm a).1
  have i0 : Integrable (fun p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤) => inv G (viewsC G h p.1 p.2))
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) ∧
      ∫ p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤), inv G (viewsC G h p.1 p.2)
        ∂((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν)) = (N * IC ρ ν G V (shift a h)) / (N * V * d) := by
    have := int_invC (N := N) hg hG0 hG
    simp only [inv_shift hG0 hG] at this
    exact this
  rw [te]
  refine ⟨φ, hφ, fun h2 => memLp_of_map hφ mF hφe (mixEnc_sq h2 hVp), integrable_fun hG0 hG lam i1, ?_⟩
  rw [lossC_fun hG0 hG lam i1.aestronglyMeasurable, frozen_quadC hVp hm hφ hφe hKc hLc hKb hLb]
  unfold lossC
  rw [integral_add i0.1 (i2.const_mul lam), i0.2, integral_const_mul]
  have alg : ∀ A Q Jt : ℝ, N * A / (N * V * d) + lam * Q - lam * (Q + N * Jt / (N * V)) = (A / d - lam * Jt) / V := by
    intro A Q Jt
    field_simp <;> ring
  have pos : 0 < (IC ρ ν G V (shift a h) / d - lam * J) / V := div_pos (sub_pos.2 q1) hV'
  rw [← alg _ (∫ p : (Fin N → 𝓢) × (Fin N × Fin V → 𝓤), quad (kc ϑ t w) (kc ϑ t fun j => w j * gauss (t j))
      (N * V) (N * V * ∑ j, w j * gauss (t j) ^ 2) (viewsC G h p.1 p.2)
        ∂((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ν))) J] at pos
  exact sub_pos.1 pos

/-- **Theorem 2, law of the scene without atoms, both conditions separately.** -/
theorem one_test_all_views_atomless_aux [StandardBorelSpace 𝓢] [NullSingletonClass ρ] {ι : Type*} [Fintype ι]
    (hN0 : 0 < N) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d) {ϑ : Measure (E d)} (hϑ : IsDirectionLaw ϑ)
    (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) {lam : ℝ} (hlam : 0 ≤ lam)
    (h1 : lam * curv t w * (G * (V - 1)) ≤ G - 2 + V / G) (h2 : G = V ∨ lam * curv t w * (V - 1) ≤ 1)
    (hm : AdmissibleC ρ ν h) (hni : ¬ InvariantC ρ ν G V h) :
    ∃ h' : Bool → 𝓢 × 𝓤 → E d, AdmissibleC ρ ν h' ∧ InvariantC ρ ν G V h' ∧
      lossC ρ ν G lam (test (M := Fin N × Fin V) ϑ t w) h'
        < lossC ρ ν G lam (test (M := Fin N × Fin V) ϑ t w) h := by
  obtain ⟨φ, hφ, hs, -, hl⟩ := one_test_all_views_atomless_shift (a := 0) hN0 hG0 hG hV hd hϑ t hw hlam h1 h2 hm.meas
    (by rw [shift_zero]; exact hm) hni
  exact ⟨fun _ p => φ p.1, fun_admissible hφ (hs hm), fun_invariant φ, hl⟩

/-- **Theorem 2, law of the scene without atoms**, uniform directions, general condition. -/
theorem one_test_all_views_atomless [StandardBorelSpace 𝓢] [NullSingletonClass ρ] {ι : Type*} [Fintype ι]
    (hN0 : 0 < N) (hG0 : 0 < G) (hG : G ≤ V) (hV : 2 ≤ V) (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hcond : lam * curv t w ≤ min (((G : ℝ) - 2 + V / G) / (G * (V - 1))) (1 / ((V : ℝ) - 1)))
    (hm : AdmissibleC ρ ν h) (hni : ¬ InvariantC ρ ν G V h) :
    ∃ h' : Bool → 𝓢 × 𝓤 → E d, AdmissibleC ρ ν h' ∧ InvariantC ρ ν G V h' ∧
      lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h'
        < lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h := by
  have hV2 : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hV1 : (0 : ℝ) < V - 1 := by linarith
  have hg : (0 : ℝ) < G := by exact_mod_cast hG0
  exact one_test_all_views_atomless_aux hN0 hG0 hG hV hd (sphereLaw_isDirectionLaw hd) t hw hlam
    ((le_div_iff₀ (mul_pos hg hV1)).1 (hcond.trans (min_le_left _ _)))
    (Or.inr ((le_div_iff₀ hV1).1 (hcond.trans (min_le_right _ _)))) hm hni

/-- **Theorem 2, law of the scene without atoms**, uniform directions, at most half of the views global. -/
theorem one_test_all_views_half_atomless [StandardBorelSpace 𝓢] [NullSingletonClass ρ] {ι : Type*} [Fintype ι]
    (hN0 : 0 < N) (hG0 : 0 < G) (hG : 2 * G ≤ V) (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    {lam : ℝ} (hlam : 0 ≤ lam) (hcond : lam * curv t w ≤ 1 / ((V : ℝ) - 1))
    (hm : AdmissibleC ρ ν h) (hni : ¬ InvariantC ρ ν G V h) :
    ∃ h' : Bool → 𝓢 × 𝓤 → E d, AdmissibleC ρ ν h' ∧ InvariantC ρ ν G V h' ∧
      lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h'
        < lossC ρ ν G lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h := by
  have hg : (1 : ℝ) ≤ G := by exact_mod_cast hG0
  have hgv : 2 * (G : ℝ) ≤ V := by exact_mod_cast hG
  have hV1 : (0 : ℝ) < V - 1 := by linarith
  have h2 := (le_div_iff₀ hV1).1 hcond
  refine one_test_all_views_atomless_aux hN0 hG0 (by omega) (by omega) hd (sphereLaw_isDirectionLaw hd) t hw hlam ?_
    (Or.inr h2) hm hni
  have : 2 ≤ (V : ℝ) / G := (le_div_iff₀ (by linarith)).2 hgv
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ G by linarith)
  linarith

/-- **Theorem 2, law of the scene without atoms**, uniform directions, only global views. -/
theorem one_test_all_views_global_atomless [StandardBorelSpace 𝓢] [NullSingletonClass ρ] {ι : Type*} [Fintype ι]
    (hN0 : 0 < N) (hV : 2 ≤ V) (hd : 0 < d) (t : ι → ℝ) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    {lam : ℝ} (hlam : 0 ≤ lam) (hcond : lam * curv t w ≤ 1 / (V : ℝ))
    (hm : AdmissibleC ρ ν h) (hni : ¬ InvariantC ρ ν V V h) :
    ∃ h' : Bool → 𝓢 × 𝓤 → E d, AdmissibleC ρ ν h' ∧ InvariantC ρ ν V V h' ∧
      lossC ρ ν V lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h'
        < lossC ρ ν V lam (test (M := Fin N × Fin V) (sphereLaw d) t w) h := by
  have hv : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hV0 : (0 : ℝ) < V := by linarith
  refine one_test_all_views_atomless_aux hN0 (by omega) le_rfl hV hd (sphereLaw_isDirectionLaw hd) t hw hlam ?_
    (Or.inl rfl) hm hni
  have := (le_div_iff₀ hV0).1 hcond
  rw [div_self hV0.ne']
  have h3 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ V - 1 by linarith)
  linarith

end SigregWeight
