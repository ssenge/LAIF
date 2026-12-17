import Mathlib
import U04T1_Model
namespace U04T1

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

variable {D : ℕ} {L : AddSubgroup (Fin D → ℤ)} {δ ρ : ℝ}

/-- The joint weight on (coset, outcome) pairs. -/
noncomputable def jointW (S : QSampler D L δ ρ) (p : S.Cτ × S.Out) : ℝ := S.joint p.1 p.2

lemma jointW_nonneg (S : QSampler D L δ ρ) (p : S.Cτ × S.Out) : 0 ≤ jointW S p := S.nonneg _ _

lemma jointW_sum (S : QSampler D L δ ρ) : ∑ p, jointW S p = 1 := by
  unfold jointW
  rw [Fintype.sum_prod_type]
  simp_rw [S.marg]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h : (Fintype.card S.Cτ : ℝ) ≠ 0 := by exact_mod_cast S.card_pos.ne'
  field_simp

lemma runProb_snd (S : QSampler D L δ ρ) (m : ℕ) (A : (Fin m → S.Out) → Prop) :
    runProb m (jointW S) (fun ω => A (fun j => (ω j).2)) = runProb m S.q A := by
  unfold runProb runW
  beta_reduce
  rw [← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => S.Cτ) (fun _ => S.Out)).symm
    (fun x => if A x.2 then ∏ j, jointW S (x.1 j, x.2 j) else 0)
    (fun ω => if A (fun j => (ω j).2) then ∏ j, jointW S (ω j) else 0) (fun x => rfl)]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hA : A w
  · simp only [hA, if_true]
    have := sum_prod_eq (fun (j : Fin m) (c : S.Cτ) => S.joint c (w j))
    simpa [jointW, QSampler.q] using this
  · simp [hA]

lemma runProb_fst_gen (S : QSampler D L δ ρ) (m : ℕ) (P : (Fin m → S.Cτ) → Prop) :
    runProb m (jointW S) (fun ω => P (fun j => (ω j).1)) =
      ∑ v : Fin m → S.Cτ, if P v then (1 / (Fintype.card S.Cτ : ℝ)) ^ m else 0 := by
  unfold runProb runW
  beta_reduce
  rw [← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => S.Cτ) (fun _ => S.Out)).symm
    (fun x => if P x.1 then ∏ j, jointW S (x.1 j, x.2 j) else 0)
    (fun ω => if P (fun j => (ω j).1) then ∏ j, jointW S (ω j) else 0) (fun x => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : P v
  · simp only [hv, if_true]
    have := sum_prod_eq (fun (j : Fin m) (o : S.Out) => S.joint (v j) o)
    simp only [S.marg, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    simpa [jointW] using this
  · simp [hv]

lemma runProb_fst (S : QSampler D L δ ρ) (m : ℕ) (EV : Finset (Fin m → S.Cτ)) :
    runProb m (jointW S) (fun ω => (fun j => (ω j).1) ∈ EV) =
      (EV.card : ℝ) / (Fintype.card S.Cτ : ℝ) ^ m := by
  rw [runProb_fst_gen S m (fun v => v ∈ EV)]
  have e : (∑ v : Fin m → S.Cτ, if v ∈ EV then (1 / (Fintype.card S.Cτ : ℝ)) ^ m else 0) =
      ∑ v ∈ EV, (1 / (Fintype.card S.Cτ : ℝ)) ^ m := by
    rw [← Finset.sum_filter]; congr 1; ext v; simp
  calc _ = ∑ v ∈ EV, (1 / (Fintype.card S.Cτ : ℝ)) ^ m := by convert e
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv]

lemma runProb_split {ι : Type*} [Fintype ι] {m : ℕ} (q : ι → ℝ) (hq : ∀ p, 0 ≤ q p)
    (A B : (Fin m → ι) → Prop) :
    runProb m q A ≤ runProb m q (fun ω => A ω ∧ B ω) + runProb m q (fun ω => ¬ B ω) := by
  unfold runProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hW : 0 ≤ runW q ω := Finset.prod_nonneg fun j _ => hq _
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, hW]

/-- On a lattice with a basis of vectors of norm at most `T`, every sublattice containing all vectors
of norm at most `T` is the whole lattice. -/
lemma sub_eq_of_short {L Λ : AddSubgroup (Fin D → ℤ)} {T : ℝ}
    (hshort : HasShortBasis D (fun v => v ∈ L) T) (hΛ : ∀ ℓ ∈ L, enorm ℓ ≤ T → ℓ ∈ Λ) :
    L ≤ Λ := by
  obtain ⟨g, hg1, hg2, hg3⟩ := hshort
  intro v hv
  obtain ⟨c, rfl⟩ := hg3 v hv
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  exact AddSubgroup.zsmul_mem _ (hΛ _ (hg1 i) (by simpa [enorm] using hg2 i)) _

/-- One run succeeds with probability at least `1/4 - mρ`: the basis computed from the `m` samples
generates the whole lattice. -/
theorem inner_success
    (post : (D m : ℕ) → ℝ → ℝ → (Fin m → Fin D → ℝ) → Option (List (Fin D → ℤ)))
    (hP : R9Post post) (S : QSampler D L δ ρ) (m : ℕ) (T δ' : ℝ) (hm : D + 4 ≤ m) (hδ' : 0 < δ')
    (hT : 0 < T) (hidx : L.index ≠ 0) (hdet : (L.index : ℝ) < 2 ^ (D ^ 2))
    (hineq : 2 ^ (((D : ℝ) + m) / 2) * Real.sqrt ((D : ℝ) + m) * Real.sqrt ((m : ℝ) + 1) * T <
        δ'⁻¹ * ((4 * (L.index : ℝ)) ^ (-(1 / (m : ℝ)))) / 6)
    (hδδ : δ ≤ δ') (hshort : HasShortBasis D (fun v => v ∈ L) T) :
    1 / 4 - m * ρ ≤ runProb m S.q (fun ω => ∃ Bl : List (Fin D → ℤ),
      post D m T δ' (fun j => S.dec (ω j)) = some Bl ∧ IsLatBasis Bl L) := by
  obtain ⟨EV, hEVcard, hEV⟩ := hP D m T δ' L hm hδ' hT hidx hdet hineq S.Cτ S.emb S.transversal
  set A : (Fin m → S.Out) → Prop := fun w => ∃ Bl : List (Fin D → ℤ),
      post D m T δ' (fun j => S.dec (w j)) = some Bl ∧ IsLatBasis Bl L with hA
  rw [← runProb_snd S m A]
  set X : (Fin m → S.Cτ × S.Out) → Prop := fun ω => (fun j => (ω j).1) ∈ EV with hX
  set Y : (Fin m → S.Cτ × S.Out) → Prop := fun ω => ∀ j, NearMod δ (S.dec (ω j).2) (S.emb (ω j).1)
    with hY
  have hsub : ∀ ω, (X ω ∧ Y ω) → A (fun j => (ω j).2) := by
    rintro ω ⟨hx, hy⟩
    obtain ⟨Bl, Λ, hpost, hbas, hΛL, hΛshort⟩ := hEV _ hx (fun j => S.dec (ω j).2)
      (fun j => (hy j).mono hδδ)
    have hLΛ : L ≤ Λ := sub_eq_of_short hshort hΛshort
    have : Λ = L := le_antisymm hΛL hLΛ
    subst this
    exact ⟨Bl, hpost, hbas⟩
  have h1 : runProb m (jointW S) (fun ω => X ω ∧ Y ω) ≤ runProb m (jointW S)
      (fun ω => A (fun j => (ω j).2)) := runProb_mono _ (jointW_nonneg S) hsub
  have h2 := runProb_split (m := m) (jointW S) (jointW_nonneg S) X Y
  have h3 : runProb m (jointW S) X = (EV.card : ℝ) / (Fintype.card S.Cτ : ℝ) ^ m := runProb_fst S m EV
  have h4 : 1 / 4 ≤ (EV.card : ℝ) / (Fintype.card S.Cτ : ℝ) ^ m := by
    have hc : (0 : ℝ) < (Fintype.card S.Cτ : ℝ) ^ m := by
      have : (0 : ℝ) < Fintype.card S.Cτ := by exact_mod_cast S.card_pos
      positivity
    rw [le_div_iff₀ hc]
    have : ((Fintype.card S.Cτ : ℝ)) ^ m ≤ 4 * EV.card := by exact_mod_cast hEVcard
    linarith
  have h5 : runProb m (jointW S) (fun ω => ¬ Y ω) ≤ m * ρ := by
    have e : (fun ω : Fin m → S.Cτ × S.Out => ¬ Y ω) =
        fun ω => ∃ j, ¬ NearMod δ (S.dec (ω j).2) (S.emb (ω j).1) := by
      funext ω; simp [hY]
    rw [e]
    refine (runProb_exists_bad (jointW S) (jointW_nonneg S) (jointW_sum S)
      (fun p => ¬ NearMod δ (S.dec p.2) (S.emb p.1))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
    refine le_trans (le_of_eq ?_) S.fail_le
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
    simp [jointW]
  linarith

end U04T1
