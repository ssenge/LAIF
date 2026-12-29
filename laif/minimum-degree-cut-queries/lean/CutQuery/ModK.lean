import CutQuery.SimpleMod4
import CutQuery.Walsh
import CutQuery.Hybrid
import CutQuery.Turan

/-!
# Simple graphs with cut answers modulo `K` (README Section 12, Theorem 10)

The hard family is the one of Section 11. The Walsh coefficient of the averaged acceptance probability at a set
`S` of diagonal bits is bounded by expanding the final state over histories of labels and bounding the average of
the phase product over the bits indexed by `S`.
-/

open Finset

namespace CutQuery

local notation "ω" => ZMod.stdAddChar

section History

variable {n T : ℕ} {S : Type*} [Fintype S] [DecidableEq S] {Lab : Type*} [Fintype Lab] [DecidableEq Lab]
  (q : QAlg n T S) (lam : S → Lab) (g : S → ℂ)

/-- The part of the state that follows the label history `h`, without the label phases. -/
noncomputable def hist : (t : ℕ) → t ≤ T → (Fin t → Lab) → S → ℂ
  | 0, _, _ => (q.U ⟨0, Nat.succ_pos T⟩ : Matrix S S ℂ).mulVec (Pi.single q.init 1)
  | t + 1, ht, h => (q.U ⟨t + 1, Nat.succ_lt_succ ht⟩ : Matrix S S ℂ).mulVec
      fun s => if lam s = h (Fin.last t) then g s * hist t (Nat.le_of_succ_le ht) (Fin.init h) s else 0

theorem sum_snoc {t : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin (t + 1) → Lab) → M) :
    ∑ h, f h = ∑ h : Fin t → Lab, ∑ l : Lab, f (Fin.snoc h l) := by
  rw [← (Fin.snocEquiv fun _ : Fin (t + 1) => Lab).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

theorem state_eq_hist (N : ℕ) (A : Weights n) (φ : Lab → ℂ)
    (hph : ∀ s, q.phase N A s = g s * φ (lam s)) :
    ∀ (t : ℕ) (ht : t ≤ T) (s : S),
      q.state N A t ht s = ∑ h : Fin t → Lab, (∏ i, φ (h i)) * hist q lam g t ht h s := by
  intro t
  induction t with
  | zero =>
    intro ht s
    simp [QAlg.state, hist]
  | succ t ih =>
    intro ht s
    have hL : q.state N A (t + 1) ht s = ∑ s', (q.U ⟨t + 1, Nat.succ_lt_succ ht⟩ : Matrix S S ℂ) s s'
        * (q.phase N A s' * q.state N A t (Nat.le_of_succ_le ht) s') := rfl
    have hR : ∀ h : Fin (t + 1) → Lab, hist q lam g (t + 1) ht h s
        = ∑ s', (q.U ⟨t + 1, Nat.succ_lt_succ ht⟩ : Matrix S S ℂ) s s'
          * (if lam s' = h (Fin.last t) then g s' * hist q lam g t (Nat.le_of_succ_le ht) (Fin.init h) s'
              else 0) := fun h => rfl
    rw [hL]
    simp_rw [hR, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun s' _ => ?_
    rw [sum_snoc]
    simp only [Fin.snoc_last, Fin.init_snoc, Fin.prod_univ_castSucc, Fin.snoc_castSucc]
    rw [ih, hph, mul_sum, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_eq_single (lam s')]
    · rw [if_pos rfl]
      ring
    · intro l _ hl
      rw [if_neg (Ne.symm hl)]
      ring
    · simp

theorem sum_normSq_hist (hg : ∀ s, ‖g s‖ = 1) :
    ∀ (t : ℕ) (ht : t ≤ T), ∑ h : Fin t → Lab, ∑ s, Complex.normSq (hist q lam g t ht h s) = 1 := by
  intro t
  induction t with
  | zero =>
    intro ht
    rw [Fintype.sum_unique]
    simp only [hist]
    rw [sum_normSq_mulVec, sum_eq_single q.init]
    · simp
    · intro s _ hs
      simp [Pi.single_eq_of_ne hs]
    · simp
  | succ t ih =>
    intro ht
    rw [sum_snoc, ← ih (Nat.le_of_succ_le ht)]
    refine sum_congr rfl fun h _ => ?_
    simp only [hist, Fin.snoc_last, Fin.init_snoc, sum_normSq_mulVec]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (lam s)]
    · rw [if_pos rfl, map_mul, Complex.normSq_eq_norm_sq (g s), hg]
      simp
    · intro l _ hl
      rw [if_neg (Ne.symm hl), map_zero]
    · simp

/-- If every input of a family changes the phases only through the label, then a signed sum of acceptance
probabilities is at most `|Lab|^T` times the largest signed sum over a pair of label histories. -/
theorem abs_sum_acc_le {Ξ : Type*} [Fintype Ξ] (N : ℕ) (A : Ξ → Weights n) (φ : Ξ → Lab → ℂ) (d : ℤ)
    (hg : ∀ s, ‖g s‖ = 1) (hph : ∀ ξ s, q.phase N (A ξ) s = g s * φ ξ (lam s)) (c : Ξ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hκ : ∀ h h' : Fin T → Lab,
      ‖∑ ξ, (c ξ : ℂ) * ((∏ i, φ ξ (h i)) * (starRingEnd ℂ) (∏ i, φ ξ (h' i)))‖ ≤ B) :
    |∑ ξ, c ξ * q.acc N (A ξ) d| ≤ (Fintype.card Lab : ℝ) ^ T * B := by
  classical
  set b := hist q lam g T le_rfl with hb
  let Φ : Ξ → (Fin T → Lab) → ℂ := fun ξ h => ∏ i, φ ξ (h i)
  let M : (Fin T → Lab) → (Fin T → Lab) → ℂ := fun h h' =>
    ∑ s, if q.out s = d then b h s * (starRingEnd ℂ) (b h' s) else 0
  let κ : (Fin T → Lab) → (Fin T → Lab) → ℂ := fun h h' =>
    ∑ ξ, (c ξ : ℂ) * (Φ ξ h * (starRingEnd ℂ) (Φ ξ h'))
  have hacc : ∀ ξ, (q.acc N (A ξ) d : ℂ)
      = ∑ h, ∑ h', Φ ξ h * (starRingEnd ℂ) (Φ ξ h') * M h h' := by
    intro ξ
    have hs : ∀ s, ((if q.out s = d then Complex.normSq (q.state N (A ξ) T le_rfl s) else 0 : ℝ) : ℂ)
        = ∑ h, ∑ h', Φ ξ h * (starRingEnd ℂ) (Φ ξ h')
          * (if q.out s = d then b h s * (starRingEnd ℂ) (b h' s) else 0) := by
      intro s
      by_cases ho : q.out s = d
      · simp only [ho, if_true]
        rw [Complex.normSq_eq_conj_mul_self, state_eq_hist q lam g N (A ξ) (φ ξ) (hph ξ), map_sum, mul_comm,
          sum_mul_sum]
        refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
        rw [map_mul]
        simp only [Φ, hb]
        ring
      · simp [ho]
    unfold QAlg.acc
    rw [Complex.ofReal_sum]
    simp_rw [hs]
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    simp only [M, mul_sum]
  have hsum : ((∑ ξ, c ξ * q.acc N (A ξ) d : ℝ) : ℂ) = ∑ h, ∑ h', κ h h' * M h h' := by
    push_cast
    simp_rw [hacc, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    simp only [κ, sum_mul]
    exact sum_congr rfl fun ξ _ => by ring
  let w : (Fin T → Lab) → ℝ := fun h => nrm (b h)
  have hM : ∀ h h', ‖M h h'‖ ≤ w h * w h' := by
    intro h h'
    have h1 : ‖M h h'‖ ≤ ∑ s, ‖b h s‖ * ‖b h' s‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
      split_ifs
      · rw [norm_mul, Complex.norm_conj]
      · rw [norm_zero]
        positivity
    have h2 := sum_mul_sq_le_sq_mul_sq univ (fun s => ‖b h s‖) (fun s => ‖b h' s‖)
    have h3 : ∀ h₀, ∑ s, ‖b h₀ s‖ ^ 2 = w h₀ ^ 2 := by
      intro h₀
      simp only [w, nrm_sq, Complex.sq_norm]
    rw [h3, h3, ← mul_pow] at h2
    exact h1.trans ((pow_le_pow_iff_left₀ (sum_nonneg fun _ _ => by positivity)
      (mul_nonneg (nrm_nonneg _) (nrm_nonneg _)) two_ne_zero).mp h2)
  have hw : (∑ h, w h) ^ 2 ≤ (Fintype.card Lab : ℝ) ^ T := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin T → Lab))) (f := w)
    have h2 : ∑ h, w h ^ 2 = 1 := by
      simp only [w, nrm_sq, hb]
      exact sum_normSq_hist q lam g hg T le_rfl
    rw [h2, mul_one, card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    exact_mod_cast h1
  have h1 : ‖∑ h, ∑ h', κ h h' * M h h'‖ ≤ B * (∑ h, w h) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun h' _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (hκ h h') (hM h h') (norm_nonneg _) hB
  rw [← hsum, Complex.norm_real, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hw hB

end History

section Circle

variable {K : ℕ} [NeZero K]

theorem norm_one_add_char_le (hK : 2 ≤ K) (w : ZMod K) (hw : w ≠ 0) :
    ‖1 + (ω w : ℂ)‖ ≤ 2 * Real.exp (-(2 / (K : ℝ) ^ 2)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hπ := Real.pi_pos
  set j := w.val with hj
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h => hw ((ZMod.val_eq_zero w).mp h)
  have hjK : j + 1 ≤ K := ZMod.val_lt w
  set a : ℝ := Real.pi * j / K with ha
  have hchar : (ω w : ℂ) = Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((a : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← hj]
    congr 1
    rw [ha]
    push_cast
    ring
  have hfac : (1 : ℂ) + ω w = Complex.exp ((a : ℂ) * Complex.I) * (2 * (Real.cos a : ℂ)) := by
    rw [hchar, Complex.ofReal_cos, Complex.two_cos, mul_add, ← Complex.exp_add (a * Complex.I),
      ← Complex.exp_add (a * Complex.I)]
    have : (a : ℂ) * Complex.I + -(a : ℂ) * Complex.I = 0 := by ring
    rw [this, Complex.exp_zero, Complex.exp_add]
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    RCLike.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hb : Real.pi / K ≤ a := by
    rw [ha]
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    gcongr
    nlinarith
  have hb' : a ≤ Real.pi - Real.pi / K := by
    have : (j : ℝ) + 1 ≤ K := by exact_mod_cast hjK
    have e : Real.pi - Real.pi / K = Real.pi * (K - 1) / K := by field_simp
    rw [e, ha]
    gcongr
    linarith
  have hb0 : 0 ≤ Real.pi / K := by positivity
  have hbπ : Real.pi / K ≤ Real.pi := by
    refine div_le_self hπ.le ?_
    exact_mod_cast (by omega : 1 ≤ K)
  have h1 : |Real.cos a| ≤ Real.cos (Real.pi / K) := by
    rw [abs_le]
    constructor
    · have := Real.cos_le_cos_of_nonneg_of_le_pi (x := a) (y := Real.pi - Real.pi / K)
        (hb0.trans hb) (by linarith) hb'
      rw [Real.cos_pi_sub] at this
      linarith
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hb0 (by linarith) hb
  have h2 := Real.cos_le_one_sub_mul_cos_sq (x := Real.pi / K) (by rw [abs_of_nonneg hb0]; exact hbπ)
  have h3 : 2 / Real.pi ^ 2 * (Real.pi / K) ^ 2 = 2 / (K : ℝ) ^ 2 := by
    field_simp
  rw [h3] at h2
  have h4 := Real.add_one_le_exp (-(2 / (K : ℝ) ^ 2))
  linarith

theorem norm_one_sub_char_le (a : ZMod K) : ‖1 - (ω a : ℂ)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_char]
  norm_num

theorem norm_one_add_char_le_two (a : ZMod K) : ‖1 + (ω a : ℂ)‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_char]
  norm_num

end Circle

section Family

variable {k L : ℕ} (hL : 3 * L ≤ k + 3)

/-- The index set of the bits: the diagonal bits and the bits indexed by pairs. -/
abbrev Bits (L : ℕ) := Fin L ⊕ (Fin L × Fin L)

/-- The graph of the family with bits `V`. -/
def famV (V : Bits L → Bool) : Weights (k + 3) := tri hL (mkU (V ∘ Sum.inl) (V ∘ Sum.inr))

/-- The coefficient of the bit `i` in the cut, for vertex values `y` of `Y` and `p` of `Q`. -/
def Eco (y p : Fin L → ℤ) : Bits L → ℤ
  | .inl ℓ => 2 * (y ℓ * p ℓ)
  | .inr o => if o.1 < o.2 then 2 * (y o.1 * p o.2) else 0

theorem cut_famV (V : Bits L → Bool) (x : Fin (k + 3) → Bool) :
    cut (famV hL V) x = cut (base k L) x + ∑ i, bitZ (V i) * Eco (Yv hL x) (Qv hL x) i := by
  unfold famV
  rw [cut_tri, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ℓ _ => ?_
  have h : ∀ m, coef (mkU (V ∘ Sum.inl) (V ∘ Sum.inr)) ℓ m * cut (gad hL ℓ m) x
      = (if ℓ = m then bitZ (V (.inl ℓ)) * (2 * (Yv hL x ℓ * Qv hL x ℓ)) else 0)
        + bitZ (V (.inr (ℓ, m))) * Eco (Yv hL x) (Qv hL x) (.inr (ℓ, m)) := by
    intro m
    rw [cut_gad]
    change _ * (2 * (Yv hL x ℓ * Qv hL x m)) = _
    rcases lt_trichotomy ℓ m with h | h | h
    · simp [coef, mkU, Eco, h, h.le, h.ne]
    · subst h
      simp [coef, mkU, Eco]
    · simp [coef, Eco, not_le.mpr h, not_lt.mpr h.le, h.ne']
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq univ ℓ]
  simp [Eco]

/-- The bits that belong to the set `D` of indices. -/
def inD (D : Finset (Fin L)) : Bits L → Prop
  | .inl ℓ => ℓ ∈ D
  | .inr o => o.1 ∈ D ∧ o.2 ∈ D

instance (D : Finset (Fin L)) : DecidablePred (inD D) := fun i => by
  cases i <;> unfold inD <;> infer_instance

/-- The bits of a label: the values at the vertices `v_ℓ, a_ℓ, c_ℓ` for `ℓ ∈ D`. -/
abbrev LabD (D : Finset (Fin L)) (K : ℕ) := (D → Bool × Bool × Bool) × ZMod K

def labY (D : Finset (Fin L)) (b : D → Bool × Bool × Bool) (ℓ : Fin L) : ℤ :=
  if h : ℓ ∈ D then bitZ (b ⟨ℓ, h⟩).1 - bitZ (b ⟨ℓ, h⟩).2.1 else 0

def labQ (D : Finset (Fin L)) (b : D → Bool × Bool × Bool) (ℓ : Fin L) : ℤ :=
  if h : ℓ ∈ D then bitZ (b ⟨ℓ, h⟩).1 - bitZ (b ⟨ℓ, h⟩).2.2 else 0

variable {K : ℕ} [NeZero K] {R : Type*} [Fintype R] [DecidableEq R]

/-- The matrix `∑_t c_t Y^t (Q^t)^T` modulo `K`. -/
def Wmat (c : R → ZMod K) (y p : R → Fin L → ℤ) (ℓ m : Fin L) : ZMod K :=
  ∑ t, c t * ((y t ℓ : ZMod K) * (p t m : ZMod K))

/-- An independent set of a matrix with nonzero diagonal has at most `R log₂ K` elements. -/
theorem two_pow_card_le (c : R → ZMod K) (y p : R → Fin L → ℤ) (A : Finset (Fin L))
    (hdiag : ∀ ℓ ∈ A, Wmat c y p ℓ ℓ ≠ 0) (hind : ∀ ℓ ∈ A, ∀ m ∈ A, ℓ < m → Wmat c y p ℓ m = 0) :
    2 ^ A.card ≤ K ^ Fintype.card R := by
  classical
  let F : Finset (Fin L) → (A → ZMod K) := fun C m => ∑ ℓ ∈ C, Wmat c y p ℓ m
  let G : (R → ZMod K) → (A → ZMod K) := fun μ m => ∑ t, μ t * (c t * (p t m : ZMod K))
  have hsub : A.powerset.image F ⊆ univ.image G := by
    intro v hv
    obtain ⟨C, -, rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨fun t => ∑ ℓ ∈ C, (y t ℓ : ZMod K), mem_univ _, funext fun m => ?_⟩
    simp only [F, G, Wmat]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun ℓ _ => by ring
  have hinj : Set.InjOn F A.powerset := by
    intro C hC C' hC' h
    rw [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hC hC'
    by_contra hne
    have hD : ((C \ C') ∪ (C' \ C)).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rw [union_eq_empty, sdiff_eq_empty_iff_subset, sdiff_eq_empty_iff_subset] at he
      exact hne (he.1.antisymm he.2)
    set ℓ := ((C \ C') ∪ (C' \ C)).max' hD with hℓ
    have hmem := ((C \ C') ∪ (C' \ C)).max'_mem hD
    rw [← hℓ] at hmem
    have key : ∀ C C' : Finset (Fin L), C ⊆ A → C' ⊆ A → ℓ ∈ C → ℓ ∉ C' →
        (∀ j, ℓ < j → (j ∈ C ↔ j ∈ C')) → ∑ j ∈ C, Wmat c y p j ℓ ≠ ∑ j ∈ C', Wmat c y p j ℓ := by
      intro C C' hC hC' h1 h2 h3 heq
      have hℓA := hC h1
      have hsplit : ∀ E : Finset (Fin L), E ⊆ A → ∑ j ∈ E, Wmat c y p j ℓ
          = (if ℓ ∈ E then Wmat c y p ℓ ℓ else 0) + ∑ j ∈ E.filter (fun j => ℓ < j), Wmat c y p j ℓ := by
        intro E hE
        rw [← sum_ite_eq' E ℓ (fun j => Wmat c y p j ℓ), sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        rcases lt_trichotomy j ℓ with h | h | h
        · rw [if_neg h.ne, if_neg (not_lt.mpr h.le), add_zero]
          exact hind j (hE hj) ℓ hℓA h
        · rw [h, if_pos rfl, if_neg (lt_irrefl _), add_zero]
        · rw [if_neg h.ne', if_pos h, zero_add]
      have hf : C.filter (fun j => ℓ < j) = C'.filter (fun j => ℓ < j) := by
        ext j
        simp only [mem_filter]
        exact ⟨fun h => ⟨(h3 j h.2).mp h.1, h.2⟩, fun h => ⟨(h3 j h.2).mpr h.1, h.2⟩⟩
      rw [hsplit C hC, hsplit C' hC', if_pos h1, if_neg h2, hf] at heq
      exact hdiag ℓ hℓA (add_right_cancel heq)
    have hagree : ∀ j, ℓ < j → (j ∈ C ↔ j ∈ C') := by
      intro j hj
      by_contra hcon
      have : j ∈ (C \ C') ∪ (C' \ C) := by
        rw [mem_union, mem_sdiff, mem_sdiff]
        tauto
      exact absurd (le_max' _ j this) (not_le.mpr hj)
    have hℓA : ℓ ∈ A := by
      rcases mem_union.mp hmem with h | h
      · exact hC (mem_sdiff.mp h).1
      · exact hC' (mem_sdiff.mp h).1
    have heq := congrFun h ⟨ℓ, hℓA⟩
    rcases mem_union.mp hmem with h | h
    · exact key C C' hC hC' (mem_sdiff.mp h).1 (mem_sdiff.mp h).2 hagree heq
    · exact key C' C hC' hC (mem_sdiff.mp h).1 (mem_sdiff.mp h).2 (fun j hj => (hagree j hj).symm) heq.symm
  calc 2 ^ A.card = (A.powerset.image F).card := by rw [card_image_of_injOn hinj, card_powerset]
    _ ≤ (univ.image G).card := card_le_card hsub
    _ ≤ (univ : Finset (R → ZMod K)).card := card_image_le
    _ = K ^ Fintype.card R := by rw [card_univ, Fintype.card_fun, ZMod.card]

/-- The average over the bits of the signed phase product. -/
theorem norm_sum_sign_char_le (hK : 2 ≤ K) (D : Finset (Fin L)) (α : ℕ) (hα : 1 ≤ α)
    (c : R → ZMod K) (y p : R → Fin L → ℤ) (hαR : K ^ Fintype.card R < 2 ^ (α + 1)) (v : Bits L → ZMod K)
    (hv : ∀ i, v i = if inD D i then ∑ t, c t * ((Eco (y t) (p t) i : ℤ) : ZMod K) else 0)
    (c₂ : R → ZMod K) (hc : ∀ t, c₂ t = 2 * c t) :
    ‖∑ ξ : Bits L → Bool, (chi D (ξ ∘ Sum.inl) : ℂ) * ∏ i, (ω (if ξ i then v i else 0) : ℂ)‖
      ≤ (2 : ℝ) ^ Fintype.card (Bits L)
        * Real.exp (-(((D.card : ℝ) ^ 2 / α - D.card) / (K : ℝ) ^ 2)) := by
  classical
  let σ : Bits L → Bool → ℂ := fun i b =>
    Sum.elim (fun ℓ => if ℓ ∈ D then (sgnR b : ℂ) else 1) (fun _ => 1) i
  have hfac : ∑ ξ : Bits L → Bool, (chi D (ξ ∘ Sum.inl) : ℂ) * ∏ i, (ω (if ξ i then v i else 0) : ℂ)
      = ∏ i, (σ i true * ω (v i) + σ i false) := by
    have h1 : ∀ ξ : Bits L → Bool, (chi D (ξ ∘ Sum.inl) : ℂ) = ∏ i, σ i (ξ i) := by
      intro ξ
      rw [Fintype.prod_sum_type]
      simp only [σ, Sum.elim_inl, Sum.elim_inr, prod_const_one, mul_one, chi, Complex.ofReal_prod,
        Function.comp]
      rw [prod_ite_mem, univ_inter]
    have h2 := Finset.prod_univ_sum (fun _ : Bits L => (univ : Finset Bool))
      (fun i b => σ i b * (ω (if b then v i else 0) : ℂ))
    rw [Fintype.piFinset_univ] at h2
    simp_rw [h1, ← prod_mul_distrib]
    rw [← h2]
    refine prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp
  rw [hfac, norm_prod]
  set W := Wmat c₂ y p with hW
  have hWd : ∀ ℓ ∈ D, v (.inl ℓ) = W ℓ ℓ := by
    intro ℓ hℓ
    rw [hv, if_pos (show inD D (.inl ℓ) from hℓ), hW]
    refine sum_congr rfl fun t _ => ?_
    rw [hc]
    simp only [Eco]
    push_cast
    ring
  have hWo : ∀ ℓ ∈ D, ∀ m ∈ D, ℓ < m → v (.inr (ℓ, m)) = W ℓ m := by
    intro ℓ hℓ m hm hlm
    rw [hv, if_pos (show inD D (.inr (ℓ, m)) from ⟨hℓ, hm⟩), hW]
    refine sum_congr rfl fun t _ => ?_
    rw [hc]
    simp only [Eco, if_pos hlm]
    push_cast
    ring
  have hle : ∀ i, ‖σ i true * ω (v i) + σ i false‖ ≤ 2 := by
    intro i
    rcases i with ℓ | o
    · simp only [σ, Sum.elim_inl]
      split_ifs
      · have : (sgnR true : ℂ) * ω (v (.inl ℓ)) + (sgnR false : ℂ) = 1 - ω (v (.inl ℓ)) := by
          simp [sgnR]
          ring
        rw [this]
        exact norm_one_sub_char_le _
      · rw [one_mul, add_comm]
        exact norm_one_add_char_le_two _
    · simp only [σ, Sum.elim_inr, one_mul]
      rw [add_comm]
      exact norm_one_add_char_le_two _
  by_cases hdiag : ∀ ℓ ∈ D, W ℓ ℓ ≠ 0
  swap
  · push Not at hdiag
    obtain ⟨ℓ, hℓ, h0⟩ := hdiag
    rw [prod_eq_zero (mem_univ (Sum.inl ℓ : Bits L))]
    · positivity
    · rw [norm_eq_zero]
      simp only [σ, Sum.elim_inl, if_pos hℓ, hWd ℓ hℓ, h0, AddChar.map_zero_eq_one]
      simp [sgnR]
  set E := edgesIn (fun ℓ m => W ℓ m ≠ 0) D with hE
  have hbound : ∏ i, ‖σ i true * ω (v i) + σ i false‖
      ≤ (2 : ℝ) ^ Fintype.card (Bits L) * Real.exp (-(2 / (K : ℝ) ^ 2)) ^ E.card := by
    let I : Finset (Bits L) := E.image Sum.inr
    have h1 : ∀ i, ‖σ i true * ω (v i) + σ i false‖
        ≤ 2 * (if i ∈ I then Real.exp (-(2 / (K : ℝ) ^ 2)) else 1) := by
      intro i
      split_ifs with hi
      · obtain ⟨o, ho, rfl⟩ := mem_image.mp hi
        obtain ⟨hmem, hlt, hne⟩ := by
          simpa only [hE, edgesIn, mem_filter, mem_product] using ho
        simp only [σ, Sum.elim_inr, one_mul]
        rw [add_comm, hWo o.1 hmem.1 o.2 hmem.2 hlt]
        exact norm_one_add_char_le hK _ hne
      · rw [mul_one]
        exact hle i
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h1 i).trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const,
      card_image_of_injective _ Sum.inr_injective]
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hturan := sq_le_edges (fun ℓ m => W ℓ m ≠ 0) α hα D (fun A hAD hAi => by
    have h := two_pow_card_le c₂ y p A (fun ℓ hℓ => hdiag ℓ (hAD hℓ))
      (fun ℓ hℓ m hm hlm => not_not.mp (hAi ℓ hℓ m hm hlm))
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (h.trans_lt hαR)
    omega)
  rw [← hE] at hturan
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα
  have h2 : (D.card : ℝ) ^ 2 / α - D.card ≤ 2 * E.card := by
    have h3 : (D.card : ℝ) ^ 2 / α - D.card = ((D.card : ℝ) ^ 2 - α * D.card) / α := by
      field_simp
    rw [h3, div_le_iff₀ hα0]
    nlinarith
  have h4 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2)
  have h5 : (E.card : ℝ) * -(2 / (K : ℝ) ^ 2) = -(2 * E.card / (K : ℝ) ^ 2) := by ring
  rw [h5]
  exact neg_le_neg h4

variable {T : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- The bound on the signed average of the acceptance probability over the bits of `D`. -/
theorem abs_sum_inner_le (hK : 2 ≤ K) (q : QAlg (k + 3) T S) (d : ℤ) (D : Finset (Fin L)) (α : ℕ) (hα : 1 ≤ α)
    (hαR : K ^ (2 * T) < 2 ^ (α + 1)) (V : Bits L → Bool) :
    |∑ ξ : Bits L → Bool, chi D (ξ ∘ Sum.inl) * q.acc K (famV hL (mergeB (inD D) ξ V)) d|
      ≤ ((8 : ℝ) ^ D.card * K) ^ T * ((2 : ℝ) ^ Fintype.card (Bits L)
        * Real.exp (-(((D.card : ℝ) ^ 2 / α - D.card) / (K : ℝ) ^ 2))) := by
  classical
  let lam : S → LabD D K := fun s =>
    (fun ℓ => (q.x s (vV hL ℓ.1), q.x s (vA hL ℓ.1), q.x s (vC hL ℓ.1)), (q.z s : ZMod K))
  let g : S → ℂ := fun s => ω ((q.z s * (cut (base k L) (q.x s)
    + ∑ i, (if inD D i then 0 else bitZ (V i) * Eco (Yv hL (q.x s)) (Qv hL (q.x s)) i)) : ℤ) : ZMod K)
  let vec : LabD D K → Bits L → ZMod K := fun l i =>
    if inD D i then l.2 * ((Eco (labY D l.1) (labQ D l.1) i : ℤ) : ZMod K) else 0
  let φ : (Bits L → Bool) → LabD D K → ℂ := fun ξ l => ∏ i, ω (if ξ i then vec l i else 0)
  have hchar : ∀ {ι : Type _} [Fintype ι] (f : ι → ZMod K), (ω (∑ i, f i) : ℂ) = ∏ i, (ω (f i) : ℂ) := by
    intro ι _ f
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]
  have hYQ : ∀ s i, inD D i → Eco (labY D (lam s).1) (labQ D (lam s).1) i
      = Eco (Yv hL (q.x s)) (Qv hL (q.x s)) i := by
    intro s i hi
    have h1 : ∀ ℓ ∈ D, labY D (lam s).1 ℓ = Yv hL (q.x s) ℓ ∧ labQ D (lam s).1 ℓ = Qv hL (q.x s) ℓ := by
      intro ℓ hℓ
      simp [labY, labQ, hℓ, lam, Yv, Qv]
    rcases i with ℓ | o
    · simp only [Eco, (h1 ℓ hi).1, (h1 ℓ hi).2]
    · simp only [Eco, (h1 o.1 hi.1).1, (h1 o.2 hi.2).2]
  have hph : ∀ ξ s, q.phase K (famV hL (mergeB (inD D) ξ V)) s = g s * φ ξ (lam s) := by
    intro ξ s
    rw [q.phase_eq_char]
    simp only [g, φ]
    rw [← hchar, ← AddChar.map_add_eq_mul]
    congr 1
    have h1 : ∀ i, (if ξ i then vec (lam s) i else 0)
        = (((q.z s * (if inD D i then bitZ (ξ i) * Eco (Yv hL (q.x s)) (Qv hL (q.x s)) i else 0)) : ℤ)
          : ZMod K) := by
      intro i
      simp only [vec]
      by_cases hi : inD D i
      · rw [if_pos hi, if_pos hi, hYQ s i hi]
        cases ξ i <;> simp [bitZ, lam]
      · simp [hi]
    simp_rw [h1]
    have h2 : cut (famV hL (mergeB (inD D) ξ V)) (q.x s)
        = (cut (base k L) (q.x s)
            + ∑ i, (if inD D i then 0 else bitZ (V i) * Eco (Yv hL (q.x s)) (Qv hL (q.x s)) i))
          + ∑ i, (if inD D i then bitZ (ξ i) * Eco (Yv hL (q.x s)) (Qv hL (q.x s)) i else 0) := by
      rw [cut_famV, add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : inD D i <;> simp [mergeB, hi]
    rw [h2, mul_add, Int.cast_add, mul_sum univ, Int.cast_sum univ (fun i => q.z s * _)]
  have hcard : (Fintype.card (LabD D K) : ℝ) = (8 : ℝ) ^ D.card * K := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe]
    simp
  rw [← hcard]
  refine abs_sum_acc_le q lam g K _ φ d (fun s => norm_char _) hph _ _ (by positivity) fun h h' => ?_
  let c : Fin T ⊕ Fin T → ZMod K := Sum.elim (fun t => (h t).2) (fun t => - (h' t).2)
  let y : Fin T ⊕ Fin T → Fin L → ℤ := Sum.elim (fun t => labY D (h t).1) (fun t => labY D (h' t).1)
  let p : Fin T ⊕ Fin T → Fin L → ℤ := Sum.elim (fun t => labQ D (h t).1) (fun t => labQ D (h' t).1)
  let v : Bits L → ZMod K := fun i =>
    if inD D i then ∑ t, c t * ((Eco (y t) (p t) i : ℤ) : ZMod K) else 0
  have hprod : ∀ ξ, (∏ t, φ ξ (h t)) * (starRingEnd ℂ) (∏ t, φ ξ (h' t))
      = ∏ i, (ω (if ξ i then v i else 0) : ℂ) := by
    intro ξ
    simp only [φ]
    simp_rw [← hchar]
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    rw [sum_comm, sum_comm (f := fun t i => if ξ i then vec (h' t) i else 0), ← sum_neg_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hξ : ξ i
    · simp only [hξ, if_true, vec, v]
      by_cases hi : inD D i
      · simp only [if_pos hi, Fintype.sum_sum_type, c, y, p, Sum.elim_inl, Sum.elim_inr, neg_mul,
          sum_neg_distrib]
      · simp [hi]
    · simp [hξ]
  simp_rw [hprod]
  refine norm_sum_sign_char_le hK D α hα c y p ?_ v (fun i => rfl) (fun t => 2 * c t) fun t => rfl
  rwa [Fintype.card_sum, Fintype.card_fin, ← two_mul]

/-- The acceptance probability of `d` averaged over the bits above the diagonal. -/
noncomputable def avgAcc (q : QAlg (k + 3) T S) (K : ℕ) (d : ℤ) (h : Fin L → Bool) : ℝ :=
  ((2 : ℝ) ^ Fintype.card (Fin L × Fin L))⁻¹ * ∑ a : Fin L × Fin L → Bool, q.acc K (tri hL (mkU h a)) d

/-- **Walsh coefficient bound.** -/
theorem abs_walsh_le (hK : 2 ≤ K) (q : QAlg (k + 3) T S) (d : ℤ) (D : Finset (Fin L)) (α : ℕ) (hα : 1 ≤ α)
    (hαR : K ^ (2 * T) < 2 ^ (α + 1)) :
    |walsh (avgAcc hL q K d) D| ≤ ((8 : ℝ) ^ D.card * K) ^ T
      * Real.exp (-(((D.card : ℝ) ^ 2 / α - D.card) / (K : ℝ) ^ 2)) := by
  classical
  set B : ℝ := ((8 : ℝ) ^ D.card * K) ^ T
    * Real.exp (-(((D.card : ℝ) ^ 2 / α - D.card) / (K : ℝ) ^ 2)) with hB
  set N : ℝ := (2 : ℝ) ^ Fintype.card (Bits L) with hN
  have hN0 : 0 < N := by positivity
  let f : (Bits L → Bool) → ℝ := fun U => chi D (U ∘ Sum.inl) * q.acc K (famV hL U) d
  have hw : walsh (avgAcc hL q K d) D = N⁻¹ * ∑ U, f U := by
    have h1 : ∑ U, f U = ∑ h : Fin L → Bool, ∑ a : Fin L × Fin L → Bool,
        chi D h * q.acc K (tri hL (mkU h a)) d := by
      rw [← (Equiv.sumArrowEquivProdArrow (Fin L) (Fin L × Fin L) Bool).symm.sum_comp,
        Fintype.sum_prod_type]
      rfl
    have h2 : N = (2 : ℝ) ^ L * (2 : ℝ) ^ Fintype.card (Fin L × Fin L) := by
      rw [hN, Fintype.card_sum, Fintype.card_fin, pow_add]
    rw [h1, h2, mul_inv]
    unfold walsh avgAcc
    rw [mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [← mul_sum]
    ring
  have hmerge := sum_mergeB (inD D) f
  have hin : ∀ V, |∑ ξ, f (mergeB (inD D) ξ V)| ≤ N * B := by
    intro V
    have h1 : ∀ ξ, f (mergeB (inD D) ξ V)
        = chi D (ξ ∘ Sum.inl) * q.acc K (famV hL (mergeB (inD D) ξ V)) d := by
      intro ξ
      have : chi D (mergeB (inD D) ξ V ∘ Sum.inl) = chi D (ξ ∘ Sum.inl) := by
        refine prod_congr rfl fun ℓ hℓ => ?_
        simp [mergeB, inD, hℓ]
      simp only [f, this]
    simp_rw [h1]
    refine (abs_sum_inner_le hL hK q d D α hα hαR V).trans (le_of_eq ?_)
    rw [hB]
    ring
  have h3 : N * |∑ U, f U| ≤ N * (N * B) := by
    have h4 : |∑ V, ∑ ξ, f (mergeB (inD D) ξ V)| ≤ N * (N * B) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun V _ => hin V).trans (le_of_eq ?_))
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, hN]
      push_cast
      ring
    rwa [hmerge, ← hN, abs_mul, abs_of_pos hN0] at h4
  have h5 := le_of_mul_le_mul_left h3 hN0
  rw [hw, abs_mul, abs_inv, abs_of_pos hN0, inv_mul_le_iff₀ hN0]
  exact h5

end Family

section Main

variable {k L : ℕ} (hL : 3 * L ≤ k + 3) {T : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- The truncation level. -/
def levelD (T L K : ℕ) : ℕ := 2 * (T + 1) * Nat.clog 2 K * K ^ 2 * (Nat.clog 2 L + 6 + 4 * T)

theorem log_le_clog (m : ℕ) (hm : 1 ≤ m) : Real.log m ≤ Nat.clog 2 m := by
  have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  have h2 : (m : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 m := by exact_mod_cast h1
  have h3 := Real.log_le_log (by exact_mod_cast hm) h2
  rw [Real.log_pow] at h3
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    linarith
  have h5 : (0 : ℝ) ≤ Nat.clog 2 m := by positivity
  exact h3.trans (mul_le_of_le_one_right h5 h4)

include hL in
/-- An algorithm correct on simple graphs with answers modulo `K` gives an approximation of `AND_L` of degree at
most `3 levelD`. -/
theorem exists_and_approx_modK [NeZero (k + 3)] (K : ℕ) [NeZero K] (hK : 3 ≤ K) (q : QAlg (k + 3) T S)
    (hL2 : 2 ≤ L) (herr : ∀ A : Weights (k + 3), IsSimple A → q.errAt K A (minDegree A) ≤ 1 / 3) :
    ∃ r : MvPolynomial (Fin L) ℝ, r.totalDegree ≤ 3 * levelD T L K ∧
      ∀ x : Fin L → Bool,
        |MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) r - andBool x| ≤ 1 / 3 := by
  let d : ℤ := (L : ℤ) - 1
  set κg := Nat.clog 2 K with hκ
  set ℓg := Nat.clog 2 L with hℓ
  set α := 2 * (T + 1) * κg with hα
  set M := ℓg + 6 + 4 * T with hM
  have hK2 : 2 ≤ K := by omega
  have hκ1 : 1 ≤ κg := Nat.clog_pos (by norm_num) hK2
  have hα1 : 1 ≤ α := by
    have : 0 < α := by positivity
    omega
  have hD : levelD T L K = α * K ^ 2 * M := rfl
  have hD1 : 1 ≤ levelD T L K := by
    have : 0 < levelD T L K := by
      rw [hD]
      have : 0 < K := by omega
      positivity
    omega
  have hαR : K ^ (2 * T) < 2 ^ (α + 1) := by
    have h1 : K ≤ 2 ^ κg := Nat.le_pow_clog (by norm_num) K
    calc K ^ (2 * T) ≤ (2 ^ κg) ^ (2 * T) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (κg * (2 * T)) := (pow_mul _ _ _).symm
      _ < 2 ^ (α + 1) := by
          refine Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_of_le ?_)
          rw [hα]
          nlinarith
  have hdecay : ∀ D : Finset (Fin L), levelD T L K ≤ D.card →
      |walsh (avgAcc hL q K d) D| ≤ (1 / (200 * L) : ℝ) ^ D.card := by
    intro D hDc
    refine (abs_walsh_le hL hK2 q d D α hα1 hαR).trans ?_
    set m : ℝ := (D.card : ℝ) with hm
    have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hα0 : (0 : ℝ) < α := by exact_mod_cast hα1
    have hm0 : 0 ≤ m := by positivity
    have hDm : (α : ℝ) * (K : ℝ) ^ 2 * M ≤ m := by
      rw [hm]
      exact_mod_cast (hD ▸ hDc)
    have hlogK : Real.log K ≤ m := by
      refine (log_le_clog K (by omega)).trans ?_
      rw [← hκ, hm]
      have h1 : κg ≤ α * K ^ 2 * M := by
        have h2 : κg ≤ α := by
          rw [hα]
          exact Nat.le_mul_of_pos_left _ (by positivity)
        have h3 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ (by omega)
        have h4 : 1 ≤ M := by omega
        calc κg ≤ α * 1 * 1 := by simpa using h2
          _ ≤ α * K ^ 2 * M := Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4
      exact_mod_cast h1.trans (hD ▸ hDc)
    have h8 : Real.log 8 ≤ 21 / 10 := by
      have : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [this, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have h200 : Real.log (200 * L) ≤ 58 / 10 + ℓg := by
      rw [Real.log_mul (by norm_num) hL0.ne']
      have h1 : Real.log 200 ≤ 8 * Real.log 2 := by
        have : (200 : ℝ) ≤ 2 ^ 8 := by norm_num
        have h := Real.log_le_log (by norm_num) this
        rwa [Real.log_pow] at h
      have h2 := Real.log_two_lt_d9
      have h3 := log_le_clog L (by omega)
      rw [← hℓ] at h3
      linarith
    have hK9 : 1 / (K : ℝ) ^ 2 ≤ 1 / 9 := by
      have : (3 : ℝ) ≤ K := by exact_mod_cast hK
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hmain : m * M ≤ m ^ 2 / α / (K : ℝ) ^ 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hDm hm0]
    have hlhs : ((8 : ℝ) ^ D.card * K) ^ T = Real.exp (m * T * Real.log 8 + T * Real.log K) := by
      rw [Real.exp_add, mul_pow, ← pow_mul]
      congr 1
      · rw [hm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      · rw [Real.exp_nat_mul, Real.exp_log hK0]
    have hrhs : (1 / (200 * L) : ℝ) ^ D.card = Real.exp (-(m * Real.log (200 * L))) := by
      rw [one_div, inv_pow, Real.exp_neg, hm, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hlhs, hrhs, ← Real.exp_add, Real.exp_le_exp]
    have hsplit : (m ^ 2 / α - m) / (K : ℝ) ^ 2 = m ^ 2 / α / (K : ℝ) ^ 2 - m * (1 / (K : ℝ) ^ 2) := by
      ring
    rw [hsplit]
    have hT0 : (0 : ℝ) ≤ T := by positivity
    have hMr : (M : ℝ) = ℓg + 6 + 4 * T := by rw [hM]; push_cast; ring
    have e1 : m * T * Real.log 8 ≤ m * T * (21 / 10) := mul_le_mul_of_nonneg_left h8 (by positivity)
    have e2 : (T : ℝ) * Real.log K ≤ T * m := mul_le_mul_of_nonneg_left hlogK hT0
    have e3 : m * (1 / (K : ℝ) ^ 2) ≤ m * (1 / 9) := mul_le_mul_of_nonneg_left hK9 hm0
    have e4 : m * Real.log (200 * L) ≤ m * (58 / 10 + ℓg) := mul_le_mul_of_nonneg_left h200 hm0
    rw [hMr] at hmain
    have e5 : 0 ≤ m * T := by positivity
    have e6 : 0 ≤ m * (ℓg : ℝ) := by positivity
    nlinarith
  obtain ⟨Q, hQd, hQ⟩ := exists_poly_truncate (avgAcc hL q K d) (levelD T L K) hD1 (by omega) hdecay
  have hcard : ∑ _a : Fin L × Fin L → Bool, ((2 : ℝ) ^ Fintype.card (Fin L × Fin L))⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  have havg : ∀ (h : Fin L → Bool) (c : ℝ), (∀ a, c ≤ q.acc K (tri hL (mkU h a)) d) →
      c ≤ avgAcc hL q K d h := by
    intro h c hc
    unfold avgAcc
    rw [mul_sum]
    calc c = ∑ _a : Fin L × Fin L → Bool, ((2 : ℝ) ^ Fintype.card (Fin L × Fin L))⁻¹ * c := by
          rw [← sum_mul, hcard, one_mul]
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hc a) (by positivity)
  have havg' : ∀ (h : Fin L → Bool) (c : ℝ), (∀ a, q.acc K (tri hL (mkU h a)) d ≤ c) →
      avgAcc hL q K d h ≤ c := by
    intro h c hc
    unfold avgAcc
    rw [mul_sum]
    calc _ ≤ ∑ _a : Fin L × Fin L → Bool, ((2 : ℝ) ^ Fintype.card (Fin L × Fin L))⁻¹ * c :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hc a) (by positivity)
      _ = c := by rw [← sum_mul, hcard, one_mul]
  have hP0 : ∀ h, 0 ≤ avgAcc hL q K d h := fun h => havg h 0 fun a => q.acc_nonneg _ _ _
  have hP1 : ∀ h, avgAcc hL q K d h ≤ 1 := fun h => havg' h 1 fun a => q.acc_le_one _ _ _
  have hPlow : ∀ h (ℓ : Fin L), h ℓ = false → 2 / 3 ≤ avgAcc hL q K d h := by
    intro h ℓ hℓ'
    refine havg h _ fun a => ?_
    have hm : minDegree (tri hL (mkU h a)) = d := minDegree_low hL _ ℓ (by simp [mkU, hℓ']) hL2
    have he := herr (tri hL (mkU h a)) (isSimple_tri hL _)
    rw [hm] at he
    have hs := q.acc_add_errAt K (tri hL (mkU h a)) d
    linarith
  have hPhigh : avgAcc hL q K d (fun _ => true) ≤ 1 / 3 := by
    refine havg' _ _ fun a => ?_
    have hm : minDegree (tri hL (mkU (fun _ => true) a)) = (L : ℤ) + 1 :=
      minDegree_high hL _ (fun ℓ => by simp [mkU]) hL2
    have he := herr (tri hL (mkU (fun _ => true) a)) (isSimple_tri hL _)
    rw [hm] at he
    exact (q.acc_le_errAt K _ (d := d) (d' := (L : ℤ) + 1) (by simp only [d]; omega)).trans he
  let t : MvPolynomial (Fin L) ℝ := MvPolynomial.C (50 / 51) * (MvPolynomial.C (101 / 100) - Q)
  have ht : t.totalDegree ≤ levelD T L K := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hQd)
  refine ⟨MvPolynomial.C 3 * t ^ 2 - MvPolynomial.C 2 * t ^ 3, ?_, fun x => ?_⟩
  · have hpow : ∀ (c : ℝ) (e : ℕ), e ≤ 3 → (MvPolynomial.C c * t ^ e).totalDegree ≤ 3 * levelD T L K := by
      intro c e he
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul he ht)
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hpow 3 2 (by norm_num)) (hpow 2 3 le_rfl))
  · have hev : MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0)
        (MvPolynomial.C 3 * t ^ 2 - MvPolynomial.C 2 * t ^ 3)
        = smooth (MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) t) := by
      simp only [smooth, map_sub, map_mul, map_pow, MvPolynomial.eval_C]
    have htv : MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) t
        = 50 / 51 * (101 / 100 - MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) Q) := by
      simp only [t, map_mul, map_sub, MvPolynomial.eval_C]
    have hq := abs_le.mp (hQ x)
    have h0 := hP0 x
    have h1 := hP1 x
    rw [hev, htv]
    by_cases hall : ∀ i, x i = true
    · have hxe : x = fun _ => true := funext hall
      have hand : andBool x = 1 := by simp [andBool, hall]
      have hP := hPhigh
      rw [← hxe] at hP
      set s := 50 / 51 * (101 / 100 - MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) Q) with hs
      have s1 : 11 / 17 ≤ s := by rw [hs]; linarith [hq.1, hq.2]
      have s2 : s ≤ 1 := by rw [hs]; linarith [hq.1, hq.2]
      have a1 := two_thirds_le_smooth s1 s2
      have a2 := smooth_le_one (t := s) (by linarith)
      rw [hand, abs_le]
      constructor <;> linarith
    · have hand : andBool x = 0 := by simp only [andBool, hall, ↓reduceIte]
      push Not at hall
      obtain ⟨ℓ, hℓ'⟩ := hall
      have hP := hPlow x ℓ (by simpa using hℓ')
      set s := 50 / 51 * (101 / 100 - MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) Q) with hs
      have s1 : 0 ≤ s := by rw [hs]; linarith [hq.1, hq.2]
      have s2 : s ≤ 6 / 17 := by rw [hs]; linarith [hq.1, hq.2]
      have a1 := smooth_le_one_third s1 s2
      have a2 := smooth_nonneg (t := s) (by linarith)
      rw [hand, sub_zero, abs_le]
      constructor <;> linarith

end Main

/-- On two or more vertices no algorithm without queries computes the minimum degree of all simple graphs. -/
theorem queries_pos {n T : ℕ} [NeZero n] (hn : 2 ≤ n) {S : Type*} [Fintype S] [DecidableEq S]
    (q : QAlg n T S) (N : ℕ) [NeZero N]
    (herr : ∀ A : Weights n, IsSimple A → q.errAt N A (minDegree A) ≤ 1 / 3) : 1 ≤ T := by
  by_contra h
  obtain rfl : T = 0 := by omega
  have h0 : minDegree (fun _ => 0 : Weights n) = 0 := by
    have : ∀ v, degree (fun _ => 0 : Weights n) v = 0 := fun v => by simp [degree]
    exact le_antisymm ((inf'_le _ (mem_univ 0)).trans_eq (this 0)) (le_inf' _ _ fun v _ => (this v).ge)
  have h1 : 1 ≤ minDegree (fun _ => 1 : Weights n) := by
    refine le_inf' _ _ fun v _ => ?_
    have hex : ∃ e : Edge n, e.1.1 = v ∨ e.1.2 = v := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      obtain ⟨u, hu⟩ := exists_ne v
      rcases lt_or_gt_of_ne hu with h | h
      · exact ⟨⟨(u, v), h⟩, Or.inr rfl⟩
      · exact ⟨⟨(v, u), h⟩, Or.inl rfl⟩
    obtain ⟨e, he⟩ := hex
    unfold degree
    have := single_le_sum (f := fun e : Edge n => if e.1.1 = v ∨ e.1.2 = v then (1 : ℤ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (mem_univ e)
    simpa [he] using this
  have e0 := herr (fun _ => 0) (fun _ => Or.inl rfl)
  have e1 := herr (fun _ => 1) (fun _ => Or.inr rfl)
  set d := minDegree (fun _ => 1 : Weights n) with hd
  rw [h0] at e0
  have hs : q.acc N (fun _ => 0) d = q.acc N (fun _ => 1) d := rfl
  have h3 := q.acc_le_errAt N (fun _ => 0) (d := d) (d' := 0) (by omega)
  have h4 := q.acc_add_errAt N (fun _ => 1) d
  linarith

/-- **Theorem 10 (README Section 12).** A quantum algorithm that computes the minimum degree of every `n`-vertex
simple graph with error at most `1/3`, where each query returns the cut modulo `K ≥ 3`, makes `T` queries with
`T (T + ln n) K² ln K = Ω(√n)`. -/
theorem modK_bound (hA : AndApproxDegree) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (K : ℕ) [NeZero K], 3 ≤ K →
    ∀ (T : ℕ) (S : Type) [Fintype S] [DecidableEq S] (q : QAlg n T S),
    (∀ A : Weights n, IsSimple A → q.errAt K A (minDegree A) ≤ 1 / 3) →
    c₀ * Real.sqrt n ≤ T * (T + Real.log n) * (K : ℝ) ^ 2 * Real.log K := by
  obtain ⟨c, hc, hdeg⟩ := hA
  refine ⟨min (c / 720) (1 / 3), by positivity, ?_⟩
  intro n _ hn K _ hK T S _ _ q herr
  have hT := queries_pos hn q K herr
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hl2 : 0.69 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlnK : 1 ≤ Real.log K := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlnn : 0.69 < Real.log n := by
    have : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
    linarith
  have hsq0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  set X : ℝ := T * (T + Real.log n) * (K : ℝ) ^ 2 * Real.log K with hX
  have hX9 : 9 ≤ X := by
    have h1 : 1 ≤ (T : ℝ) * (T + Real.log n) := by nlinarith
    have h2 : 9 ≤ (K : ℝ) ^ 2 := by nlinarith
    have h3 : 9 ≤ (T : ℝ) * (T + Real.log n) * (K : ℝ) ^ 2 := by nlinarith
    rw [hX]
    nlinarith
  by_cases hn6 : n < 6
  · have h1 : Real.sqrt n ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (n : ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
      linarith
    have h2 : min (c / 720) (1 / 3) * Real.sqrt n ≤ (1 / 3) * 3 :=
      mul_le_mul (min_le_right _ _) h1 hsq0 (by norm_num)
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    let L := (k + 3) / 3
    have hL : 3 * L ≤ k + 3 := Nat.mul_div_le _ _
    have hL2 : 2 ≤ L := by
      have : 2 * 3 ≤ k + 3 := by omega
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr this
    obtain ⟨r, hrd, hr⟩ := exists_and_approx_modK hL K hK q hL2 herr
    have h1 := hdeg L r hr
    have h2 : (r.totalDegree : ℝ) ≤ 3 * levelD T L K := by exact_mod_cast hrd
    have hnL : ((k + 3 : ℕ) : ℝ) ≤ 4 * L := by
      have : k + 3 ≤ 4 * L := by omega
      exact_mod_cast this
    have hs : Real.sqrt ((k + 3 : ℕ) : ℝ) ≤ 2 * Real.sqrt L := by
      calc Real.sqrt ((k + 3 : ℕ) : ℝ) ≤ Real.sqrt (4 * L) := Real.sqrt_le_sqrt hnL
        _ = 2 * Real.sqrt L := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hclog : ∀ m : ℕ, 2 ≤ m → (Nat.clog 2 m : ℝ) * Real.log 2 ≤ Real.log m + Real.log 2 := by
      intro m hm
      have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m)
      have h' : (2 : ℝ) ^ (Nat.clog 2 m).pred ≤ m := by exact_mod_cast h.le
      have h'' := Real.log_le_log (by positivity) h'
      rw [Real.log_pow] at h''
      have h0 : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hm
      have e : ((Nat.clog 2 m).pred : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
        rw [Nat.pred_eq_sub_one, Nat.cast_sub (by omega)]
        simp
      rw [e] at h''
      linarith
    have hκ : (Nat.clog 2 K : ℝ) ≤ 3 * Real.log K := by
      have h := hclog K (by omega)
      have h0 : (0 : ℝ) ≤ Nat.clog 2 K := by positivity
      have h1 : Real.log 2 ≤ 0.7 := by
        have := Real.log_two_lt_d9
        linarith
      nlinarith
    have hℓ : (Nat.clog 2 L : ℝ) ≤ 3 * Real.log ((k + 3 : ℕ) : ℝ) := by
      have h := hclog L hL2
      have h0 : (0 : ℝ) ≤ Nat.clog 2 L := by positivity
      have h1 : Real.log L ≤ Real.log ((k + 3 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < L)) (by exact_mod_cast (by omega : L ≤ k + 3))
      have h2 : Real.log 2 ≤ Real.log ((k + 3 : ℕ) : ℝ) :=
        Real.log_le_log two_pos (by exact_mod_cast (by omega : 2 ≤ k + 3))
      nlinarith
    have hD : (levelD T L K : ℝ) ≤ 120 * X := by
      have e : (levelD T L K : ℝ) = 2 * (T + 1) * Nat.clog 2 K * (K : ℝ) ^ 2 * (Nat.clog 2 L + 6 + 4 * T) := by
        unfold levelD
        push_cast
        ring
      have h1 : 2 * ((T : ℝ) + 1) ≤ 4 * T := by linarith
      have h2 : (Nat.clog 2 L : ℝ) + 6 + 4 * T ≤ 10 * (T + Real.log ((k + 3 : ℕ) : ℝ)) := by
        linarith
      have h3 : 2 * ((T : ℝ) + 1) * Nat.clog 2 K * (K : ℝ) ^ 2 * (Nat.clog 2 L + 6 + 4 * T)
          ≤ (4 * T) * (3 * Real.log K) * (K : ℝ) ^ 2 * (10 * (T + Real.log ((k + 3 : ℕ) : ℝ))) := by
        gcongr
      rw [e, hX]
      refine h3.trans (le_of_eq ?_)
      ring
    have h3 : min (c / 720) (1 / 3) * Real.sqrt ((k + 3 : ℕ) : ℝ) ≤ (c / 720) * (2 * Real.sqrt L) :=
      mul_le_mul (min_le_left _ _) hs hsq0 (by positivity)
    have h4 : c * Real.sqrt L ≤ 360 * X := by linarith
    linarith

/-- Theorem 10, second form: `T = Ω(min{n^{1/4}/(K √(ln K)), √n/(K² ln K ln n)})`. -/
theorem modK_bound_min (hA : AndApproxDegree) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (K : ℕ) [NeZero K], 3 ≤ K →
    ∀ (T : ℕ) (S : Type) [Fintype S] [DecidableEq S] (q : QAlg n T S),
    (∀ A : Weights n, IsSimple A → q.errAt K A (minDegree A) ≤ 1 / 3) →
    c₁ * min (Real.sqrt (Real.sqrt n) / (K * Real.sqrt (Real.log K)))
      (Real.sqrt n / ((K : ℝ) ^ 2 * Real.log K * Real.log n)) ≤ T := by
  obtain ⟨c, hc, h⟩ := modK_bound hA
  refine ⟨min (Real.sqrt (c / 2)) (c / 2), lt_min (Real.sqrt_pos.mpr (by linarith)) (by linarith), ?_⟩
  intro n _ hn K _ hK T S _ _ q herr
  have h1 := h n hn K hK T S q herr
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hlnK : 0 < Real.log K := Real.log_pos (by linarith)
  have hlnn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hT : (0 : ℝ) ≤ T := by positivity
  set s := Real.sqrt n with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set Y : ℝ := (K : ℝ) ^ 2 * Real.log K with hY
  have hY0 : 0 < Y := by positivity
  have h2 : c * s ≤ (T : ℝ) ^ 2 * Y + T * Real.log n * Y := by
    refine h1.trans (le_of_eq ?_)
    rw [hY]
    ring
  have hm0 : 0 ≤ min (Real.sqrt s / (K * Real.sqrt (Real.log K))) (s / (Y * Real.log n)) :=
    le_min (by positivity) (by positivity)
  rcases le_or_gt (c / 2 * s) ((T : ℝ) ^ 2 * Y) with h3 | h3
  · have h4 : Real.sqrt (c / 2) * (Real.sqrt s / (K * Real.sqrt (Real.log K))) ≤ T := by
      have e : Real.sqrt Y = K * Real.sqrt (Real.log K) := by
        rw [hY, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have h5 := Real.sqrt_le_sqrt h3
      rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by positivity), Real.sqrt_sq hT, e] at h5
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      exact h5
    exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) hm0 (Real.sqrt_nonneg _)).trans h4
  · have h4 : c / 2 * (s / (Y * Real.log n)) ≤ T := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact (mul_le_mul (min_le_right _ _) (min_le_right _ _) hm0 (by linarith)).trans h4

end CutQuery
