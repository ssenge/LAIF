import Mathlib
import MlweH1
import MlweH2b
import MlweH3a
import MlweH3b
/-! Lemma 8, algebraic instantiation of the abstract probabilistic core (part of `MlweH`). -/
open Finset MeasureTheory

namespace MlweH

section Inst
variable {F U T : Type} [Field F] [Fintype F] [DecidableEq F] [CommGroup U] [Fintype U]
  [DecidableEq U] [AddCommGroup T] [Fintype T] [DecidableEq T] {k m : ℕ}

instance instMSQR : MeasurableSpace (QR F U T k m) := ⊤
instance instDMQR : DiscreteMeasurableSpace (QR F U T k m) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

lemma wR_nonneg (ν : T → ℝ) (hν : ∀ e, 0 ≤ ν e) (q : QR F U T k m) : 0 ≤ wR ν k m q := by
  unfold wR wS
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => mul_nonneg (by positivity) (hν _))

lemma sum_wS (ν : T → ℝ) (h1 : ∑ e, ν e = 1) : ∑ x : QS F U T k, wS ν k x = 1 := by
  unfold wS
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, h1, Fintype.card_prod, Nat.cast_mul]
  have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
  have a2 : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have a3 : (0 : ℝ) < Fintype.card (U → F) := Nat.cast_pos.2 Fintype.card_pos
  field_simp


lemma sum_wR (ν : T → ℝ) (h1 : ∑ e, ν e = 1) : ∑ q : QR F U T k m, wR ν k m q = 1 := by
  unfold wR
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  have hp : ∑ qs : Fin m → QS F U T k, ∏ i, wS ν k (qs i) = 1 := by
    have := (Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (QS F U T k)))
      (fun _ x => wS ν k x)).symm
    rw [Fintype.piFinset_univ] at this
    rw [this]; simp [sum_wS ν h1]
  simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have a1 : (0 : ℝ) < Fintype.card (Fin k → U → F) := Nat.cast_pos.2 Fintype.card_pos
  field_simp

/-- The law of one run. -/
noncomputable def lawQ (ν : T → ℝ) (hν : ∀ e, 0 ≤ ν e) (h1 : ∑ e, ν e = 1) :
    Measure (QR F U T k m) :=
  lawMeasure (wR ν k m) (wR_nonneg ν hν) (sum_wR ν h1)

instance (ν : T → ℝ) (hν : ∀ e, 0 ≤ ν e) (h1 : ∑ e, ν e = 1) :
    IsProbabilityMeasure (lawQ (F := F) (U := U) (k := k) (m := m) ν hν h1) := by
  unfold lawQ; infer_instance

lemma integral_lawQ (ν : T → ℝ) (hν : ∀ e, 0 ≤ ν e) (h1 : ∑ e, ν e = 1)
    (f : QR F U T k m → ℝ) :
    ∫ x, f x ∂(lawQ ν hν h1) = ∑ q, wR ν k m q * f q :=
  integral_lawMeasure _ _ _ f

/-! ### Hybrid sets -/

variable {N : ℕ} (e : Fin N ≃ U)

/-- `S_i = {u_1, ..., u_i}`. -/
def Sset (i : ℕ) : Finset U := Finset.univ.filter fun u => ((e.symm u : Fin N) : ℕ) < i

lemma Sset_zero : Sset e 0 = ∅ := by
  ext u; simp [Sset]

lemma Sset_N : Sset e N = Finset.univ := by
  ext u; simp [Sset]

lemma Sset_succ (i : Fin N) : insert (e i) (Sset e i) = Sset e (i + 1) := by
  ext u
  simp only [Sset, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h)
    · subst h; simp
    · omega
  · intro h
    by_cases hu : u = e i
    · exact Or.inl hu
    · right
      have : (e.symm u : Fin N) ≠ i := fun h' => hu (by rw [← h']; simp)
      have : ((e.symm u : Fin N) : ℕ) ≠ i := fun h' => this (Fin.ext h')
      omega

lemma e_not_mem (i : Fin N) : e i ∉ Sset e i := by
  simp [Sset]

/-- The class of the secret `s` at slot `a` and coordinate `l`. -/
def clsF (s : Fin k → U → F) (a : Fin N) (l : Fin k) : F := s l (e a)

lemma clsF_inj : Function.Injective (clsF (F := F) (k := k) e) := by
  intro s s' h
  funext l u
  have := congrFun (congrFun h (e.symm u)) l
  simpa [clsF] using this


section Main
variable (σ : U → T ≃+ T) (ι : (U → F) →+ T) (ν : T → ℝ)

/-- Value seen by `D` in a run of the first kind (hybrid `S_i`). -/
def XvA (D : (Fin m → (Fin k → U → F) × T) → ℝ) (i : Fin (N + 1)) (q : QR F U T k m) : ℝ :=
  D (instV ι (Sset e i) m q)

/-- Value seen by `D` in a run of the second kind (hybrid index `i`, slot `a`, coordinate `l`,
class `g`). -/
def XpA (D : (Fin m → (Fin k → U → F) × T) → ℝ) (s0 : Fin k → U → F) (i : Fin N)
    (j : Fin N × Fin k × F) (q : QR F U T k m) : ℝ :=
  D (instP σ ι (Sset e i) (e i * (e j.1)⁻¹) (e i) j.2.1 j.2.2 s0 m q)

/-- Acceptance probability of `D` on the hybrid `H(S_i)`. -/
noncomputable def vA (D : (Fin m → (Fin k → U → F) × T) → ℝ) (i : ℕ) : ℝ :=
  ∑ q : QR F U T k m, wR ν k m q * D (instV ι (Sset e i) m q)

variable (hσ : ∀ t x, σ t (ι x) = ι (σV t x)) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
  (hνσ : ∀ t x, ν (σ t x) = ν x)

include hσ hνσ in
/-- **Lemma 8 (algebraic instantiation)**: the circuit finds the secret `s0` with probability at
least `3/4` in the product space of its runs. -/
theorem lemma8_alg {q : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 2 ≤ q)
    (hF : Fintype.card F = q) (hm : 0 < m) (hδ : 0 < δ)
    (D : (Fin m → (Fin k → U → F) × T) → ℝ) (hD : ∀ x, D x ∈ Set.Icc (0 : ℝ) 1)
    (s0 : Fin k → U → F) (u : ℝ) (hdist : δ ≤ |vA e ι ν D 0 - u|)
    (hclose : |vA e ι ν D N - u| ≤ m * (δ / (20 * m) / 2)) :
    3 / 4 ≤ ((Measure.pi (fun _ : JV N k q δ => lawQ (F := F) (U := U) (k := k) (m := m) ν hν0 hν1)).prod
        (Measure.pi (fun _ : JP N k q δ F => lawQ (F := F) (U := U) (k := k) (m := m) ν hν0 hν1))).real
      {ω | decode (clsF e) (avgV (XvA e ι D) ω.1 (idxOf hN (avgV (XvA e ι D) ω.1)))
        (avgV (XvA e ι D) ω.1 (idxOf hN (avgV (XvA e ι D) ω.1) + 1))
        (avgP hN (XvA e ι D) (XpA e σ ι D s0) ω) = s0} := by
  refine lemma8_abstract (lawQ ν hν0 hν1) hN hk hq hm hδ hF (clsF e) (clsF_inj e) s0
    (XvA e ι D) (fun i x => hD _) (XpA e σ ι D s0) (fun i j x => hD _) (vA e ι ν D) ?_ u hdist hclose ?_
  · intro i
    rw [integral_lawQ]; rfl
  · intro i a l g
    rw [integral_lawQ]
    have ht : (e i * (e a)⁻¹) * e a = e i := by group
    by_cases hg : g = clsF e s0 a l
    · rw [if_pos hg]
      exact exp_correct k σ ι hσ m ν hνσ D _ _ (e a) ht l g (Sset e i) s0 hg
    · rw [if_neg hg]
      have := exp_incorrect k σ ι hσ m ν hνσ D _ _ (e a) ht l g (Sset e i) (e_not_mem e i) s0 hg
      unfold XpA vA
      rw [← Sset_succ e i]
      exact this

end Main
end Inst
end MlweH
