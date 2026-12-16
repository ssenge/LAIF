import Mathlib
import MlweI
/-!
# A world of Lemma 8 in which the distinguisher premise `Dist` holds

`MlweI.inst8` has uniform noise, so `Dist` with `δ > 0` fails there.  Here the torus is `U → F`,
`ι` is the identity (so `Pnu` is exactly uniform for every noise law and the smoothing hypothesis
`Smooth8` holds), and the noise law `ν` puts the mass `2/(n+1)` on `0` and `1/(n+1)` on every other
point (`n` the size of the torus).  The test "first sample is `(0,0)`" then has acceptance
`|A|⁻¹ ν(0)` on real samples and `|A|⁻¹ n⁻¹` on uniform samples, a gap `|A|⁻¹ (ν 0 - n⁻¹) > 0`.
-/
open Real MlweC MlweE MlweH

namespace MlweI

lemma sum_pi_succ_g {Q : Type} [Fintype Q] (w g : Q → ℝ) (n : ℕ) :
    ∑ qs : Fin (n+1) → Q, (∏ i, w (qs i)) * g (qs 0) = (∑ q, w q)^n * ∑ q, w q * g q := by
  have h := (Fin.consEquiv (fun _ : Fin (n+1) => Q)).sum_comp
    (fun qs : Fin (n+1) → Q => (∏ i, w (qs i)) * g (qs 0))
  rw [← h]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h2 : ∑ p : Q × (Fin n → Q), (w p.1 * ∏ i, w (p.2 i)) * g p.1 =
      ∑ q, ∑ r : Fin n → Q, (w q * g q) * ∏ i, w (r i) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
  rw [h2]
  simp_rw [← Finset.mul_sum]
  have h3 : ∑ r : Fin n → Q, ∏ i, w (r i) = (∑ q, w q)^n := by
    have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Q)) (fun _ x => w x)
    rw [Fintype.piFinset_univ] at this
    simp at this; exact this.symm
  rw [h3, ← Finset.sum_mul]; ring

/-- The noise law of the new world. -/
noncomputable def nuK (c q : ℕ) (_α : ℝ) (t : Ufam c → ZMod (pr q)) : ℝ :=
  (1 : ℝ) / ((Fintype.card (Ufam c → ZMod (pr q)) : ℝ) + 1) +
    if t = 0 then (1 : ℝ) / ((Fintype.card (Ufam c → ZMod (pr q)) : ℝ) + 1) else 0

lemma nuK_pos (c q : ℕ) (α : ℝ) (t : Ufam c → ZMod (pr q)) : 0 < nuK c q α t := by
  unfold nuK
  have : (0 : ℝ) < Fintype.card (Ufam c → ZMod (pr q)) := Nat.cast_pos.2 Fintype.card_pos
  split_ifs <;> positivity

lemma nuK_sum (c q : ℕ) (α : ℝ) : ∑ t, nuK c q α t = 1 := by
  unfold nuK
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  have : (0 : ℝ) < Fintype.card (Ufam c → ZMod (pr q)) := Nat.cast_pos.2 Fintype.card_pos
  field_simp

lemma nuK_sigma (c q : ℕ) (α : ℝ) (t : Ufam c) (x : Ufam c → ZMod (pr q)) :
    nuK c q α (σEquiv (F := ZMod (pr q)) (U := Ufam c) t x) = nuK c q α x := by
  have h : σEquiv (F := ZMod (pr q)) (U := Ufam c) t x = 0 ↔ x = 0 :=
    map_eq_zero_iff (σEquiv (F := ZMod (pr q)) (U := Ufam c) t) (σEquiv t).injective
  unfold nuK
  by_cases hx : x = 0
  · simp [hx]
  · have : ¬ σEquiv (F := ZMod (pr q)) (U := Ufam c) t x = 0 := fun h' => hx (h.1 h')
    simp [hx, this]

/-- The algebra: as `alg8`, with the noise law `nuK`. -/
noncomputable def algK (c q : ℕ) : Alg8 c q :=
  { alg8 c q with
    ν := nuK c q
    hν0 := fun α x => (nuK_pos c q α x).le
    hνpos := nuK_pos c q
    hν1 := nuK_sum c q
    hνσ := fun α t x => nuK_sigma c q α t x }

noncomputable def instK : Data8 where
  A := algK
  DG := fun c k q m α x => (Fintype.card (Fin k → (algK c q).U → (algK c q).F) : ℝ)⁻¹ *
    wSmp ((algK c q).ν α) x.2
  Y := fun _ _ => 1
  OutW := fun _ _ _ f => 0 ≤ f

lemma instK_DG (c k q m : ℕ) (α' α : ℝ) : instK.toW.DG c k q m α' = instK.toW.DS c k q m α := rfl

lemma instK_Pnu (c q : ℕ) (α : ℝ) :
    Pnu (algK c q).ι ((algK c q).ν α) = fun _ => (Fintype.card (algK c q).T : ℝ)⁻¹ := by
  funext (b : Ufam c → ZMod (pr q))
  show ∑ y : Ufam c → ZMod (pr q), (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹ *
    nuK c q α (b - y) = (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹
  rw [← Finset.mul_sum]
  have h : ∑ y : Ufam c → ZMod (pr q), nuK c q α (b - y) = ∑ x, nuK c q α x :=
    Equiv.sum_comp (Equiv.subLeft b) (nuK c q α)
  rw [h, nuK_sum, mul_one]
section Dist
variable {F U T : Type} [Field F] [Fintype F] [DecidableEq F] [CommGroup U] [Fintype U]
  [DecidableEq U] [AddCommGroup T] [Fintype T] [DecidableEq T] {k : ℕ}

/-- The test "the first sample is `(0, 0)`". -/
noncomputable def test0 {n : ℕ} (x : Fin (n + 1) → XX F U T k) : ℝ :=
  open Classical in if x 0 = 0 then 1 else 0

lemma wS_test (ι : (U → F) →+ T) (ν : T → ℝ) (sec : Fin k → U → F) :
    ∑ q : QS F U T k, wS ν k q *
      (open Classical in if transV ι (∅ : Finset U) sec q.1.1 q.1.2 q.2.2 = 0 then (1 : ℝ) else 0)
      = (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ν 0 := by
  classical
  have h : ∀ q : QS F U T k, wS ν k q *
      (if transV ι (∅ : Finset U) sec q.1.1 q.1.2 q.2.2 = 0 then (1 : ℝ) else 0) =
      (if q.1.1 = 0 then (if q.1.2 = 0 then
        ((Fintype.card (Fin k → U → F) : ℝ) * Fintype.card F * Fintype.card (U → F))⁻¹ * ν 0
        else 0) else 0) := by
    rintro ⟨⟨a, e⟩, w, y0⟩
    have hm : mask (∅ : Finset U) y0 = 0 := by funext u; simp [mask]
    unfold wS transV
    by_cases ha : a = 0
    · subst ha
      by_cases he : e = 0
      · subst he; simp [ip, hm]
      · simp [ip, hm, he]
    · have : ¬ ((a, ι (ip a sec + mask (∅ : Finset U) y0) + e) : XX F U T k) = 0 := by
        intro h0; exact ha (congrArg Prod.fst h0)
      simp [ha, this]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq', Finset.sum_ite_irrel]
  have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
  have a2 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have a3 : (0 : ℝ) < Fintype.card (U → F) := Nat.cast_pos.2 Fintype.card_pos
  field_simp

lemma real_test (ι : (U → F) →+ T) (ν : T → ℝ) (h1 : ∑ e, ν e = 1) (n : ℕ) :
    mean (pushW (wR ν k (n + 1)) (instV ι (∅ : Finset U) (n + 1))) test0 =
      (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ν 0 := by
  classical
  rw [mean_pushW]
  unfold wR
  rw [Fintype.sum_prod_type]
  have hs : ∀ sec : Fin k → U → F,
      ∑ qs : Fin (n + 1) → QS F U T k, ((Fintype.card (Fin k → U → F) : ℝ)⁻¹ *
        ∏ i, wS ν k (qs i)) * test0 (instV ι (∅ : Finset U) (n + 1) (sec, qs)) =
      (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ν 0 := by
    intro sec
    have h := sum_pi_succ_g (wS (F := F) (U := U) (T := T) ν k)
      (fun q => if transV ι (∅ : Finset U) sec q.1.1 q.1.2 q.2.2 = 0 then (1 : ℝ) else 0) n
    rw [sum_wS ν h1, one_pow, one_mul, wS_test] at h
    calc _ = (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * ∑ qs : Fin (n + 1) → QS F U T k,
          (∏ i, wS ν k (qs i)) * (if transV ι (∅ : Finset U) sec (qs 0).1.1 (qs 0).1.2
            (qs 0).2.2 = 0 then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun qs _ => ?_
          unfold test0 instV
          rw [mul_assoc]
      _ = _ := by rw [h]; ring
  simp_rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
  field_simp

lemma unif_test (n : ℕ) :
    mean (fun x : Fin (n + 1) → XX F U T k => ∏ i, unif1 F U T k (x i)) test0 =
      (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹ := by
  classical
  unfold mean
  have h := sum_pi_succ_g (unif1 F U T k) (fun x : XX F U T k => if x = 0 then (1 : ℝ) else 0) n
  rw [(isLaw_unif1 (F := F) (U := U) (T := T) (k := k)).2, one_pow, one_mul] at h
  have h2 : ∑ x : XX F U T k, unif1 F U T k x * (if x = 0 then (1 : ℝ) else 0) =
      (Fintype.card (Fin k → U → F) : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹ := by
    simp [unif1]
  rw [h2] at h
  exact h

end Dist

/-! ## The world `instK` -/

lemma card_T_gt (c q : ℕ) : 1 < Fintype.card (Ufam c → ZMod (pr q)) := by
  rw [Fintype.one_lt_card_iff_nontrivial]
  infer_instance

lemma instK_test_gap (c k q n : ℕ) (α : ℝ) :
    mean (instK.toW.Dreal c k q (n + 1) α) test0 - mean (instK.toW.Dunif c k q (n + 1)) test0 =
      (Fintype.card (Fin k → Ufam c → ZMod (pr q)) : ℝ)⁻¹ *
        (nuK c q α 0 - (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹) := by
  have h1 := real_test (F := (algK c q).F) (U := (algK c q).U) (T := (algK c q).T) (k := k)
    (algK c q).ι ((algK c q).ν α) ((algK c q).hν1 α) n
  have h2 := unif_test (F := (algK c q).F) (U := (algK c q).U) (T := (algK c q).T) (k := k) n
  have e1 : mean (instK.toW.Dreal c k q (n + 1) α) test0 = _ := h1
  have e2 : mean (instK.toW.Dunif c k q (n + 1)) test0 = _ := h2
  rw [e1, e2]
  show (Fintype.card (Fin k → Ufam c → ZMod (pr q)) : ℝ)⁻¹ * nuK c q α 0 -
    (Fintype.card (Fin k → Ufam c → ZMod (pr q)) : ℝ)⁻¹ *
      (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹ = _
  ring

/-- **The premise `Dist` holds in `instK`**: for all parameters (with `m ≥ 1`) there is `δ > 0`,
`δ ≤ 1`, and a `δ`-distinguisher. -/
theorem instK_dist (c k q m : ℕ) (α : ℝ) (hm : 1 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ instK.toW.Dist c k q α m δ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set g := (Fintype.card (Fin k → Ufam c → ZMod (pr q)) : ℝ)⁻¹ *
    (nuK c q α 0 - (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹) with hg
  have hT : (1 : ℝ) < Fintype.card (Ufam c → ZMod (pr q)) := by exact_mod_cast card_T_gt c q
  have hgpos : 0 < g := by
    have a1 : (0 : ℝ) < Fintype.card (Fin k → Ufam c → ZMod (pr q)) :=
      Nat.cast_pos.2 Fintype.card_pos
    refine mul_pos (inv_pos.2 a1) ?_
    have : nuK c q α 0 = 2 / ((Fintype.card (Ufam c → ZMod (pr q)) : ℝ) + 1) := by
      unfold nuK; simp; ring
    rw [this, sub_pos, inv_eq_one_div, div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  refine ⟨min g 1, lt_min hgpos one_pos, min_le_right _ _, test0, ?_, trivial, ?_⟩
  · intro x
    unfold test0
    split_ifs <;> simp
  · have := instK_test_gap c k q n α
    rw [← hg] at this
    rw [this, abs_of_pos hgpos]
    exact min_le_left _ _

/-- In `inst8` (uniform noise) the test `test0` has no advantage; the new world differs exactly in
the noise law. -/
lemma inst8_test_gap (c k q n : ℕ) (α : ℝ) :
    mean (inst8.toW.Dreal c k q (n + 1) α) test0 - mean (inst8.toW.Dunif c k q (n + 1)) test0 = 0 := by
  have h1 := real_test (F := (alg8 c q).F) (U := (alg8 c q).U) (T := (alg8 c q).T) (k := k)
    (alg8 c q).ι ((alg8 c q).ν α) ((alg8 c q).hν1 α) n
  have h2 := unif_test (F := (alg8 c q).F) (U := (alg8 c q).U) (T := (alg8 c q).T) (k := k) n
  have e1 : mean (inst8.toW.Dreal c k q (n + 1) α) test0 = _ := h1
  have e2 : mean (inst8.toW.Dunif c k q (n + 1)) test0 = _ := h2
  rw [e1, e2]
  show (Fintype.card (Fin k → Ufam c → ZMod (pr q)) : ℝ)⁻¹ *
      (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹ -
    (Fintype.card (Fin k → Ufam c → ZMod (pr q)) : ℝ)⁻¹ *
      (Fintype.card (Ufam c → ZMod (pr q)) : ℝ)⁻¹ = 0
  ring

/-- **Non-vacuity of `theorem7_model` including the premise `Dist`**: in `instK` all cited
hypotheses of `theorem7_model` hold together (given Pinsker's inequality on finite spaces), and for
all parameters with `m ≥ 1` a `δ`-distinguisher with `0 < δ ≤ 1` exists. -/
theorem exists_world8_dist (hPins : ∀ (Ω : Type) [Fintype Ω], Pinsker Ω) :
    ∃ (X : Data8) (Ce : ℝ), 0 < Ce ∧ X.toW.WorldOK ∧ X.toW.PinskerAll ∧ X.toW.GaussKL ∧
      X.toW.OutMonoW ∧ X.toW.InitOut ∧ X.toW.Prop22 Ce ∧ Smooth8 X ∧
      ∀ (c k q m : ℕ) (α : ℝ), 1 ≤ m → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ X.toW.Dist c k q α m δ := by
  refine ⟨instK, 1, one_pos, ?_, fun c k q m => hPins _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c P _
    exact ⟨toW_DS_isLaw instK c P.k P.q P.m _, toW_DS_isLaw instK c P.k P.q P.m _,
      toW_DS_pos instK c P.k P.q P.m _, one_pos⟩
  · intro c P _
    rw [instK_DG c P.k P.q P.m (sphPar P).α P.α]
    refine le_trans (le_of_eq (kl_self _ (toW_DS_pos instK c P.k P.q P.m P.α))) ?_
    show (0 : ℝ) ≤ 1 * (1 - 1 / (1 + P.δ / (50 * sqrt 1))) ^ 2 / 2
    positivity
  · intro c d ε₁ ε₂ f₁ f₂ _ hf h
    exact le_trans h hf
  · intro c d ε
    exact ⟨1, one_pos, zero_le_one⟩
  · intro c P _ s _ _ _ r sw _ hsw _ _
    exact (one_div_pos.2 hsw).le
  · intro c N k m q α δ _ _ _ _ _ hm _ _ hδ0 _ _
    have hP := instK_Pnu c q α
    show tv (Pnu (algK c q).ι ((algK c q).ν α)) (fun _ => (Fintype.card (algK c q).T : ℝ)⁻¹) ≤ _
    rw [hP]
    have : tv (fun _ : (algK c q).T => (Fintype.card (algK c q).T : ℝ)⁻¹)
        (fun _ : (algK c q).T => (Fintype.card (algK c q).T : ℝ)⁻¹) = 0 := by simp [tv]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [this]
    positivity
  · intro c k q m α hm
    exact instK_dist c k q m α hm

end MlweI

#print axioms MlweI.instK_dist
#print axioms MlweI.instK_test_gap
#print axioms MlweI.inst8_test_gap
#print axioms MlweI.exists_world8_dist
