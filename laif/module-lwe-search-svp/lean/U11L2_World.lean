import Mathlib
import MlweK
import U11L2_Torus
/-!
# The solver world of the cyclotomic torus

The algebra `algT` of `U11L2_Torus` (finite grid torus at precision `p`, map `x ↦ x / q`, product
Gaussian weights) gives a world of the search-to-decision reduction.  At precision `0` the map
`ι` is a bijection, so the single-sample smoothing bound holds exactly; the noise is non-uniform
for every rate `α ≠ 0`, and a distinguisher with positive advantage exists.
-/
open Real MlweC MlweE MlweH Finset

namespace U11L2
open MlweI

/-- The data of the world at precision `p` with output predicate `O`. -/
noncomputable def dataT (p : ℕ) (O : ℕ → ℕ → ℝ → ℝ → Prop) : Data8 where
  A := fun c q => algT c q p
  DG := fun c k q m α x => (Fintype.card (Fin k → (algT c q p).U → (algT c q p).F) : ℝ)⁻¹ *
    wSmp ((algT c q p).ν α) x.2
  Y := fun _ _ => 1
  OutW := O

lemma card_dom (c q : ℕ) : Fintype.card (Ufam c → ZMod (pr q)) = pr q ^ Fintype.card (Ufam c) := by
  simp [Fintype.card_pi, ZMod.card]

lemma card_tor (c q p : ℕ) :
    Fintype.card (Tor c q p) = modT q p ^ Fintype.card (Ufam c) := by
  simp [Fintype.card_pi, ZMod.card]

/-- At precision `0` the map `ι` is a bijection onto the torus. -/
lemma ιT_bijective_zero (c q : ℕ) : Function.Bijective (ιT c q 0) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨ιT_injective c q 0, ?_⟩
  rw [card_dom, card_tor]
  simp [modT]

/-- If `ι` is bijective, then `Pnu` is uniform. -/
lemma Pnu_uniform {F U T : Type} [Field F] [Fintype F] [DecidableEq F] [CommGroup U] [Fintype U]
    [DecidableEq U] [AddCommGroup T] [Fintype T] [DecidableEq T] (ι : (U → F) →+ T)
    (hι : Function.Bijective ι) (ν : T → ℝ) (h1 : ∑ x, ν x = 1) :
    Pnu ι ν = fun _ => (Fintype.card T : ℝ)⁻¹ := by
  funext b
  unfold Pnu
  rw [← Finset.mul_sum]
  have hc : Fintype.card (U → F) = Fintype.card T := Fintype.card_of_bijective hι
  have : ∑ y : U → F, ν (b - ι y) = ∑ x, ν x := by
    have h := (Equiv.ofBijective ι hι).sum_comp (fun t => ν (b - t))
    exact h.trans (Equiv.sum_comp (Equiv.subLeft b) ν)
  rw [this, h1, mul_one, hc]

/-- The smoothing bound `Smooth8` holds exactly at precision `0`. -/
theorem smooth_zero (O : ℕ → ℕ → ℝ → ℝ → Prop) : Smooth8 (dataT 0 O) := by
  intro c N k m q α δ _ _ _ _ _ hm _ _ hδ0 _ _
  have hP := Pnu_uniform (algT c q 0).ι (ιT_bijective_zero c q) ((algT c q 0).ν α)
    ((algT c q 0).hν1 α)
  show tv (Pnu (algT c q 0).ι ((algT c q 0).ν α)) (fun _ => (Fintype.card (algT c q 0).T : ℝ)⁻¹) ≤ _
  rw [hP]
  have : tv (fun _ : (algT c q 0).T => (Fintype.card (algT c q 0).T : ℝ)⁻¹)
      (fun _ : (algT c q 0).T => (Fintype.card (algT c q 0).T : ℝ)⁻¹) = 0 := by simp [tv]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [this]
  positivity


/-! ### A distinguisher with positive advantage -/

lemma gw_zero (q p : ℕ) (α : ℝ) : gw q p α 0 = 1 := by simp [gw]

lemma gw_lt_one (q p : ℕ) {α : ℝ} (hα : α ≠ 0) {y : ZMod (modT q p)} (hy : y ≠ 0) :
    gw q p α y < 1 := by
  unfold gw
  rw [← Real.exp_zero, Real.exp_lt_exp]
  have hv : ((ZMod.valMinAbs y : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (mt (ZMod.valMinAbs_eq_zero _).1 hy)
  have hM : (0 : ℝ) < (modT q p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hx : (((ZMod.valMinAbs y : ℤ) : ℝ) / (modT q p : ℝ) / α) ≠ 0 :=
    div_ne_zero (div_ne_zero hv hM.ne') hα
  have h2 : 0 < ((((ZMod.valMinAbs y : ℤ) : ℝ) / (modT q p : ℝ) / α)) ^ 2 := by positivity
  nlinarith [Real.pi_pos]

lemma sum_gw_lt (q p : ℕ) {α : ℝ} (hα : α ≠ 0) :
    ∑ y, gw q p α y < (modT q p : ℝ) := by
  have h1 : ∑ y : ZMod (modT q p), gw q p α y < ∑ y : ZMod (modT q p), (1 : ℝ) := by
    refine Finset.sum_lt_sum (fun y _ => gw_le_one q p α y) ⟨1, Finset.mem_univ _, ?_⟩
    refine gw_lt_one q p hα ?_
    have : Fact (1 < modT q p) := ⟨by
      have h2 := (pr_fact q).out.two_le
      have h3 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      unfold modT; nlinarith⟩
    exact one_ne_zero
  simpa [ZMod.card] using h1


lemma nuT_zero (c q p : ℕ) (α : ℝ) :
    nuT c q p α 0 = 1 / (∑ y, gw q p α y) ^ Fintype.card (Ufam c) := by
  unfold nuT prodLaw
  simp [gw_zero]

lemma nuT_zero_gt (c q p : ℕ) {α : ℝ} (hα : α ≠ 0) :
    (Fintype.card (Tor c q p) : ℝ)⁻¹ < nuT c q p α 0 := by
  have hM : (0 : ℝ) < (modT q p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hZ : 0 < ∑ y, gw q p α y := Finset.sum_pos (fun y _ => gw_pos q p α y) Finset.univ_nonempty
  have hlt := sum_gw_lt q p hα
  have hn : Fintype.card (Ufam c) ≠ 0 := by rw [card_Ufam]; omega
  rw [nuT_zero, card_tor, Nat.cast_pow, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (pow_pos hZ _) (pow_lt_pow_left₀ hlt hZ.le hn)

/-- **The distinguisher premise holds** in the world at precision `0`: for every rate `α ≠ 0` and
`m ≥ 1`, some `δ ∈ (0, 1]` and a `δ`-distinguisher exist. -/
theorem dist_zero (O : ℕ → ℕ → ℝ → ℝ → Prop) (c k q m : ℕ) {α : ℝ} (hα : α ≠ 0) (hm : 1 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (dataT 0 O).toW.Dist c k q α m δ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set g := (Fintype.card (Fin k → Ufam c → ZMod (pr q)) : ℝ)⁻¹ *
    (nuT c q 0 α 0 - (Fintype.card (Tor c q 0) : ℝ)⁻¹) with hg
  have hgpos : 0 < g := by
    have a1 : (0 : ℝ) < Fintype.card (Fin k → Ufam c → ZMod (pr q)) :=
      Nat.cast_pos.2 Fintype.card_pos
    exact mul_pos (inv_pos.2 a1) (sub_pos.2 (nuT_zero_gt c q 0 hα))
  have h1 := real_test (F := (algT c q 0).F) (U := (algT c q 0).U) (T := (algT c q 0).T) (k := k)
    (algT c q 0).ι ((algT c q 0).ν α) ((algT c q 0).hν1 α) n
  have h2 := unif_test (F := (algT c q 0).F) (U := (algT c q 0).U) (T := (algT c q 0).T) (k := k) n
  have e1 : mean ((dataT 0 O).toW.Dreal c k q (n + 1) α) test0 = _ := h1
  have e2 : mean ((dataT 0 O).toW.Dunif c k q (n + 1)) test0 = _ := h2
  refine ⟨min g 1, lt_min hgpos one_pos, min_le_right _ _, test0, ?_, trivial, ?_⟩
  · intro x
    unfold test0
    split_ifs <;> simp
  · rw [e1, e2]
    have : (Fintype.card (Fin k → Ufam c → ZMod (pr q)) : ℝ)⁻¹ * nuT c q 0 α 0 -
        (Fintype.card (Fin k → Ufam c → ZMod (pr q)) : ℝ)⁻¹ * (Fintype.card (Tor c q 0) : ℝ)⁻¹ = g := by
      rw [hg]; ring
    have h3 : |(Fintype.card (Fin k → (algT c q 0).U → (algT c q 0).F) : ℝ)⁻¹ * (algT c q 0).ν α 0 -
        (Fintype.card (Fin k → (algT c q 0).U → (algT c q 0).F) : ℝ)⁻¹ *
          (Fintype.card (algT c q 0).T : ℝ)⁻¹| = g := by
      rw [← abs_of_pos hgpos]
      exact congrArg _ this
    rw [h3]
    exact min_le_left _ _

end U11L2
