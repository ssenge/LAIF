import Mathlib
import MlweK
/-!
# A world of Lemma 8 with a distinguisher of constant advantage

The torus is `U → F` with `ι` the identity.  The noise law `nuL` puts the mass `1/2` on `0` and
spreads the remaining mass `1/2` uniformly over the other points.  The test "some sample equals
`(0, 0)`" accepts a real instance with probability `1 - (1 - |A|⁻¹/2)^m`, where `|A|` is the
number of vectors `a`, and a uniform instance with probability `1 - (1 - (|A| n)⁻¹)^m`, where `n`
is the size of the torus.  For `m = |A|` the two differ by at least `1/4` once `n ≥ 12`.
-/
open Real MlweC MlweE MlweH

namespace MlweI

lemma sum_pi_prodL {Q : Type} [Fintype Q] (w : Q → ℝ) (m : ℕ) :
    ∑ qs : Fin m → Q, ∏ i, w (qs i) = (∑ q, w q) ^ m := by
  have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Q)) (fun _ x => w x)
  rw [Fintype.piFinset_univ] at this
  simp at this; exact this.symm

lemma card_T_ge2 (c q : ℕ) : 2 ≤ Fintype.card (Ufam c → ZMod (pr q)) := card_T_gt c q

/-- The noise law of the new world. -/
noncomputable def nuL (c q : ℕ) (_α : ℝ) (t : Ufam c → ZMod (pr q)) : ℝ :=
  (1 : ℝ) / (2 * ((Fintype.card (Ufam c → ZMod (pr q)) : ℝ) - 1)) +
    if t = 0 then (1 : ℝ) / 2 - (1 : ℝ) / (2 * ((Fintype.card (Ufam c → ZMod (pr q)) : ℝ) - 1))
    else 0

lemma nuL_aux (c q : ℕ) : (1 : ℝ) ≤ (Fintype.card (Ufam c → ZMod (pr q)) : ℝ) - 1 := by
  have := card_T_ge2 c q
  have h : (2 : ℝ) ≤ Fintype.card (Ufam c → ZMod (pr q)) := by exact_mod_cast this
  linarith

lemma nuL_pos (c q : ℕ) (α : ℝ) (t : Ufam c → ZMod (pr q)) : 0 < nuL c q α t := by
  have h := nuL_aux c q
  have h1 : (0 : ℝ) < 1 / (2 * ((Fintype.card (Ufam c → ZMod (pr q)) : ℝ) - 1)) := by positivity
  have h2 : 1 / (2 * ((Fintype.card (Ufam c → ZMod (pr q)) : ℝ) - 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  unfold nuL
  split_ifs <;> linarith

lemma nuL_sum (c q : ℕ) (α : ℝ) : ∑ t, nuL c q α t = 1 := by
  unfold nuL
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  have h := nuL_aux c q
  have : (0 : ℝ) < (Fintype.card (Ufam c → ZMod (pr q)) : ℝ) - 1 := by linarith
  field_simp
  ring

lemma nuL_sigma (c q : ℕ) (α : ℝ) (t : Ufam c) (x : Ufam c → ZMod (pr q)) :
    nuL c q α (σEquiv (F := ZMod (pr q)) (U := Ufam c) t x) = nuL c q α x := by
  have h : σEquiv (F := ZMod (pr q)) (U := Ufam c) t x = 0 ↔ x = 0 :=
    map_eq_zero_iff (σEquiv (F := ZMod (pr q)) (U := Ufam c) t) (σEquiv t).injective
  unfold nuL
  by_cases hx : x = 0
  · simp [hx]
  · have : ¬ σEquiv (F := ZMod (pr q)) (U := Ufam c) t x = 0 := fun h' => hx (h.1 h')
    simp [hx, this]


/-- The algebra: as `alg8`, with the noise law `nuL`. -/
noncomputable def algL (c q : ℕ) : Alg8 c q :=
  { alg8 c q with
    ν := nuL c q
    hν0 := fun α x => (nuL_pos c q α x).le
    hνpos := nuL_pos c q
    hν1 := nuL_sum c q
    hνσ := fun α t x => nuL_sigma c q α t x }

noncomputable def instL : Data8 where
  A := algL
  DG := fun c k q m α x => (Fintype.card (Fin k → (algL c q).U → (algL c q).F) : ℝ)⁻¹ *
    wSmp ((algL c q).ν α) x.2
  Y := fun _ _ => 1
  OutW := fun _ _ _ f => 0 ≤ f

lemma instL_DG (c k q m : ℕ) (α' α : ℝ) : instL.toW.DG c k q m α' = instL.toW.DS c k q m α := rfl

lemma instL_Pnu (c q : ℕ) (α : ℝ) :
    Pnu (algL c q).ι ((algL c q).ν α) = fun _ => (Fintype.card (algL c q).T : ℝ)⁻¹ := by
  funext (b : Ufam c → ZMod (pr q))
  show ∑ y : Ufam c → ZMod (pr q), (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹ *
    nuL c q α (b - y) = (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹
  rw [← Finset.mul_sum]
  have h : ∑ y : Ufam c → ZMod (pr q), nuL c q α (b - y) = ∑ x, nuL c q α x :=
    Equiv.sum_comp (Equiv.subLeft b) (nuL c q α)
  rw [h, nuL_sum, mul_one]

section Dist
variable {F U T : Type} [Field F] [Fintype F] [DecidableEq F] [CommGroup U] [Fintype U]
  [DecidableEq U] [AddCommGroup T] [Fintype T] [DecidableEq T] {k : ℕ}

/-- The test "no sample equals `(0, 0)`". -/
noncomputable def noHit {m : ℕ} (x : Fin m → XX F U T k) : ℝ :=
  open Classical in ∏ i, (if x i = 0 then (0 : ℝ) else 1)

lemma noHit_mem {m : ℕ} (x : Fin m → XX F U T k) : 0 ≤ noHit x ∧ noHit x ≤ 1 := by
  classical
  unfold noHit
  refine ⟨Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num, ?_⟩
  calc _ ≤ ∏ _i : Fin m, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> norm_num) fun i _ => by split_ifs <;> norm_num
    _ = 1 := by simp

lemma real_noHit (ι : (U → F) →+ T) (ν : T → ℝ) (h1 : ∑ e, ν e = 1) (m : ℕ) :
    mean (pushW (wR ν k m) (instV ι (∅ : Finset U) m)) noHit =
      (1 - (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ν 0) ^ m := by
  classical
  rw [mean_pushW]
  unfold wR
  rw [Fintype.sum_prod_type]
  have hs : ∀ sec : Fin k → U → F,
      ∑ qs : Fin m → QS F U T k, ((Fintype.card (Fin k → U → F) : ℝ)⁻¹ *
        ∏ i, wS ν k (qs i)) * noHit (instV ι (∅ : Finset U) m (sec, qs)) =
      (Fintype.card (Fin k → U → F) : ℝ)⁻¹ *
        (1 - (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ν 0) ^ m := by
    intro sec
    have h := sum_pi_prodL (fun q : QS F U T k => wS ν k q *
      (if transV ι (∅ : Finset U) sec q.1.1 q.1.2 q.2.2 = 0 then (0 : ℝ) else 1)) m
    have h2 : ∑ q : QS F U T k, wS ν k q *
        (if transV ι (∅ : Finset U) sec q.1.1 q.1.2 q.2.2 = 0 then (0 : ℝ) else 1) =
        1 - (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ν 0 := by
      have e : ∀ q : QS F U T k, wS ν k q *
          (if transV ι (∅ : Finset U) sec q.1.1 q.1.2 q.2.2 = 0 then (0 : ℝ) else 1) =
          wS ν k q - wS ν k q *
            (if transV ι (∅ : Finset U) sec q.1.1 q.1.2 q.2.2 = 0 then (1 : ℝ) else 0) := by
        intro q; split_ifs <;> ring
      simp_rw [e]
      rw [Finset.sum_sub_distrib, sum_wS ν h1, wS_test]
    rw [h2] at h
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    rw [← h]
    refine Finset.sum_congr rfl fun qs _ => ?_
    unfold noHit instV
    rw [← Finset.prod_mul_distrib]
  simp_rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
  field_simp

lemma unif_noHit (m : ℕ) :
    mean (fun x : Fin m → XX F U T k => ∏ i, unif1 F U T k (x i)) noHit =
      (1 - (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹) ^ m := by
  classical
  unfold mean
  have h := sum_pi_prodL (fun x : XX F U T k =>
    unif1 F U T k x * (if x = 0 then (0 : ℝ) else 1)) m
  have h2 : ∑ x : XX F U T k, unif1 F U T k x * (if x = 0 then (0 : ℝ) else 1) =
      1 - (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹ := by
    have e : ∀ x : XX F U T k, unif1 F U T k x * (if x = 0 then (0 : ℝ) else 1) =
        unif1 F U T k x - (if x = 0 then unif1 F U T k x else 0) := by
      intro x; split_ifs <;> ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, (isLaw_unif1 (F := F) (U := U) (T := T) (k := k)).2]
    simp [unif1]
  rw [h2] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold noHit
  rw [Finset.prod_mul_distrib]

end Dist

/-- **A `1/4`-distinguisher in `instL`**: with `m` equal to the number of vectors `a` and a torus
of at least `12` points, the test "no sample equals `(0,0)`" separates the real and the uniform
instances by at least `1/4`. -/
theorem instL_dist_hit (c k q : ℕ) (α : ℝ)
    (hn : 12 ≤ Fintype.card (Ufam c → ZMod (pr q))) :
    instL.toW.Dist c k q α (Fintype.card (Fin k → Ufam c → ZMod (pr q))) (1 / 4) := by
  set a : ℕ := Fintype.card (Fin k → Ufam c → ZMod (pr q)) with ha
  set n : ℕ := Fintype.card (Ufam c → ZMod (pr q)) with hnn
  have a1 : (0 : ℝ) < a := Nat.cast_pos.2 Fintype.card_pos
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨noHit, noHit_mem, trivial, ?_⟩
  have h1 := real_noHit (F := (algL c q).F) (U := (algL c q).U) (T := (algL c q).T) (k := k)
    (algL c q).ι ((algL c q).ν α) ((algL c q).hν1 α) a
  have h2 := unif_noHit (F := (algL c q).F) (U := (algL c q).U) (T := (algL c q).T) (k := k) a
  have e1 : mean (instL.toW.Dreal c k q a α) noHit = _ := h1
  have e2 : mean (instL.toW.Dunif c k q a) noHit = _ := h2
  rw [e1, e2]
  have hν0 : nuL c q α 0 = 1 / 2 := by unfold nuL; simp
  change 1 / 4 ≤ |(1 - (a : ℝ)⁻¹ * nuL c q α 0) ^ a - (1 - (a : ℝ)⁻¹ * (n : ℝ)⁻¹) ^ a|
  rw [hν0]
  -- Bernoulli lower bound for the uniform acceptance
  have hr : (-(a : ℝ)⁻¹ * (n : ℝ)⁻¹) ≥ -1 := by
    have : (a : ℝ)⁻¹ * (n : ℝ)⁻¹ ≤ 1 := by
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast Fintype.card_pos (α := Fin k → Ufam c → ZMod (pr q))
      have : (a : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
      have h' : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [inv_nonneg.2 a1.le, inv_nonneg.2 (by linarith : (0:ℝ) ≤ n)]
    linarith
  have hB : 1 + (a : ℝ) * (-(a : ℝ)⁻¹ * (n : ℝ)⁻¹) ≤ (1 + (-(a : ℝ)⁻¹ * (n : ℝ)⁻¹)) ^ a :=
    one_add_mul_le_pow (by linarith) a
  have hB' : 1 - (n : ℝ)⁻¹ ≤ (1 - (a : ℝ)⁻¹ * (n : ℝ)⁻¹) ^ a := by
    have e : (a : ℝ) * (-(a : ℝ)⁻¹ * (n : ℝ)⁻¹) = -(n : ℝ)⁻¹ := by field_simp
    rw [e] at hB
    have e2 : (1 + (-(a : ℝ)⁻¹ * (n : ℝ)⁻¹)) = 1 - (a : ℝ)⁻¹ * (n : ℝ)⁻¹ := by ring
    rw [e2] at hB; linarith
  -- upper bound of the real acceptance
  have hp0 : 0 ≤ 1 - (a : ℝ)⁻¹ * (1 / 2) := by
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast Fintype.card_pos (α := Fin k → Ufam c → ZMod (pr q))
    have : (a : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
    nlinarith [inv_nonneg.2 a1.le]
  have hU : (1 - (a : ℝ)⁻¹ * (1 / 2)) ^ a ≤ Real.exp (-(1 / 2)) := by
    have h := Real.add_one_le_exp (-((a : ℝ)⁻¹ * (1 / 2)))
    have h' : 1 - (a : ℝ)⁻¹ * (1 / 2) ≤ Real.exp (-((a : ℝ)⁻¹ * (1 / 2))) := by linarith
    calc (1 - (a : ℝ)⁻¹ * (1 / 2)) ^ a ≤ (Real.exp (-((a : ℝ)⁻¹ * (1 / 2)))) ^ a :=
          pow_le_pow_left₀ hp0 h' a
      _ = Real.exp (-(1 / 2)) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hexp : Real.exp (-(1 / 2)) ≤ 2 / 3 := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    rw [Real.exp_neg]
    have hpos := Real.exp_pos (1 / 2 : ℝ)
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hinv : (n : ℝ)⁻¹ ≤ 1 / 12 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  linarith


theorem exists_world8_hit (hPins : ∀ (Ω : Type) [Fintype Ω], Pinsker Ω) :
    ∃ (X : Data8) (Ce : ℝ), 0 < Ce ∧ X.toW.WorldOK ∧ X.toW.PinskerAll ∧ X.toW.GaussKL ∧
      X.toW.OutMonoW ∧ X.toW.InitOut ∧ X.toW.Prop22 Ce ∧ Smooth8 X ∧
      ∀ (c k q : ℕ) (α : ℝ), 12 ≤ Fintype.card (Ufam c → ZMod (pr q)) →
        X.toW.Dist c k q α (Fintype.card (Fin k → Ufam c → ZMod (pr q))) (1 / 4) := by
  refine ⟨instL, 1, one_pos, ?_, fun c k q m => hPins _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c P _
    exact ⟨toW_DS_isLaw instL c P.k P.q P.m _, toW_DS_isLaw instL c P.k P.q P.m _,
      toW_DS_pos instL c P.k P.q P.m _, one_pos⟩
  · intro c P _
    rw [instL_DG c P.k P.q P.m (sphPar P).α P.α]
    refine le_trans (le_of_eq (kl_self _ (toW_DS_pos instL c P.k P.q P.m P.α))) ?_
    show (0 : ℝ) ≤ 1 * (1 - 1 / (1 + P.δ / (50 * sqrt 1))) ^ 2 / 2
    positivity
  · intro c d ε₁ ε₂ f₁ f₂ _ hf h
    exact le_trans h hf
  · intro c d ε
    exact ⟨1, one_pos, zero_le_one⟩
  · intro c P _ s _ _ _ r sw _ hsw _ _
    exact (one_div_pos.2 hsw).le
  · intro c N k m q α δ _ _ _ _ _ hm _ _ hδ0 _ _
    have hP := instL_Pnu c q α
    show tv (Pnu (algL c q).ι ((algL c q).ν α)) (fun _ => (Fintype.card (algL c q).T : ℝ)⁻¹) ≤ _
    rw [hP]
    have : tv (fun _ : (algL c q).T => (Fintype.card (algL c q).T : ℝ)⁻¹)
        (fun _ : (algL c q).T => (Fintype.card (algL c q).T : ℝ)⁻¹) = 0 := by simp [tv]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [this]
    positivity
  · intro c k q α hn
    exact instL_dist_hit c k q α hn

/-- The world of `instL` with an arbitrary output predicate `O`. -/
noncomputable def instO (O : ℕ → ℕ → ℝ → ℝ → Prop) : Data8 := { instL with OutW := O }

lemma instO_DG (O) (c k q m : ℕ) (α' α : ℝ) :
    (instO O).toW.DG c k q m α' = (instO O).toW.DS c k q m α := rfl

lemma instO_worldOK (O) : (instO O).toW.WorldOK := by
  intro c P _
  exact ⟨toW_DS_isLaw (instO O) c P.k P.q P.m _, toW_DS_isLaw (instO O) c P.k P.q P.m _,
    toW_DS_pos (instO O) c P.k P.q P.m _, one_pos⟩

lemma instO_gaussKL (O) : (instO O).toW.GaussKL := by
  intro c P _
  rw [instO_DG O c P.k P.q P.m (sphPar P).α P.α]
  refine le_trans (le_of_eq (kl_self _ (toW_DS_pos (instO O) c P.k P.q P.m P.α))) ?_
  show (0 : ℝ) ≤ 1 * (1 - 1 / (1 + P.δ / (50 * sqrt 1))) ^ 2 / 2
  positivity

lemma instO_smooth (O) : Smooth8 (instO O) := by
  intro c N k m q α δ _ _ _ _ _ hm _ _ hδ0 _ _
  have hP := instL_Pnu c q α
  show tv (Pnu (algL c q).ι ((algL c q).ν α)) (fun _ => (Fintype.card (algL c q).T : ℝ)⁻¹) ≤ _
  rw [hP]
  have : tv (fun _ : (algL c q).T => (Fintype.card (algL c q).T : ℝ)⁻¹)
      (fun _ : (algL c q).T => (Fintype.card (algL c q).T : ℝ)⁻¹) = 0 := by simp [tv]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [this]
  positivity

lemma instO_dist (O) (c k q : ℕ) (α : ℝ) (hn : 12 ≤ Fintype.card (Ufam c → ZMod (pr q))) :
    (instO O).toW.Dist c k q α (Fintype.card (Fin k → Ufam c → ZMod (pr q))) (1 / 4) :=
  instL_dist_hit c k q α hn

lemma instO_prop22_trivial (Ce : ℝ) : (instO (fun _ _ _ f => 0 ≤ f)).toW.Prop22 Ce := by
  intro c P _ s _ _ _ r sw _ hsw _ _
  exact (one_div_pos.2 hsw).le

end MlweI

#print axioms MlweI.real_noHit
#print axioms MlweI.unif_noHit
#print axioms MlweI.instL_dist_hit
#print axioms MlweI.exists_world8_hit#print axioms MlweI.instO_worldOK
#print axioms MlweI.instO_gaussKL
#print axioms MlweI.instO_smooth
#print axioms MlweI.instO_dist
#print axioms MlweI.instO_prop22_trivial
